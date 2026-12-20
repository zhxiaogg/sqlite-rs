//! Scan operators: `EmptyRowOp`, `TableScanOp` (`scan_table`), and `RowidLookupOp` (`lookup_table`).

use std::vec::IntoIter;

use vsqlite_core::{lookup_table, scan_table, BTreePageStore, KeyBound, PageNo};

use crate::binder::{BoundExpr, BoundTable};
use crate::exec::{decode_table_row, ExecRow, Operator};
use crate::expr::{eval_expr, RowContext};
use crate::value::Value;
use crate::SqlError;

/// Yields exactly one empty row (used for `SELECT 1 + 2` without a `FROM` clause).
pub struct EmptyRowOp {
    done: bool,
}

impl EmptyRowOp {
    pub fn new() -> Self {
        Self { done: false }
    }
}

impl Default for EmptyRowOp {
    fn default() -> Self {
        Self::new()
    }
}

impl Operator for EmptyRowOp {
    fn next(&mut self) -> Result<Option<ExecRow>, SqlError> {
        if self.done {
            Ok(None)
        } else {
            self.done = true;
            Ok(Some(ExecRow {
                rowid: None,
                table_rowids: Vec::new(),
                values: Vec::new(),
            }))
        }
    }
}

/// Full ascending B-tree table scan backed by `vsqlite_core::scan_table`.
pub struct TableScanOp {
    rows: IntoIter<ExecRow>,
}

impl TableScanOp {
    pub fn new<S: BTreePageStore>(store: &mut S, table: &BoundTable) -> Result<Self, SqlError> {
        let root = PageNo::new(table.rootpage)
            .map_err(|e| SqlError::Corrupt(format!("invalid rootpage {}: {e:?}", table.rootpage)))?;
        let raw_rows = scan_table(store, root, KeyBound::Unbounded, KeyBound::Unbounded)?;
        let mut decoded = Vec::with_capacity(raw_rows.len());
        for (rowid, payload) in raw_rows {
            let values = decode_table_row(table, rowid, &payload)?;
            decoded.push(ExecRow {
                rowid: Some(rowid),
                table_rowids: vec![Some(rowid)],
                values,
            });
        }
        Ok(Self {
            rows: decoded.into_iter(),
        })
    }
}

impl Operator for TableScanOp {
    fn next(&mut self) -> Result<Option<ExecRow>, SqlError> {
        Ok(self.rows.next())
    }
}

/// Point lookup by `rowid` / `INTEGER PRIMARY KEY` backed by `vsqlite_core::lookup_table`.
pub struct RowidLookupOp {
    row: Option<ExecRow>,
}

impl RowidLookupOp {
    pub fn new<S: BTreePageStore>(
        store: &mut S,
        table: &BoundTable,
        rowid_expr: &BoundExpr,
        params: &[Value],
    ) -> Result<Self, SqlError> {
        let ctx = RowContext::empty(params);
        let key_val = eval_expr(rowid_expr, &ctx)?;
        let Some(rowid) = value_as_exact_rowid(&key_val) else {
            return Ok(Self { row: None });
        };

        let root = PageNo::new(table.rootpage)
            .map_err(|e| SqlError::Corrupt(format!("invalid rootpage {}: {e:?}", table.rootpage)))?;
        let found = lookup_table(store, root, rowid)?;
        let row = match found {
            Some(payload) => {
                let values = decode_table_row(table, rowid, &payload)?;
                Some(ExecRow {
                    rowid: Some(rowid),
                    table_rowids: vec![Some(rowid)],
                    values,
                })
            }
            None => None,
        };
        Ok(Self { row })
    }
}

impl Operator for RowidLookupOp {
    fn next(&mut self) -> Result<Option<ExecRow>, SqlError> {
        Ok(self.row.take())
    }
}

/// Converts a lookup key value to an exact `i64` rowid if it can equal an integer rowid
/// under SQLite comparison semantics (INTEGER, exact integral REAL, or integral TEXT).
fn value_as_exact_rowid(v: &Value) -> Option<i64> {
    match v {
        Value::Integer(i) => Some(*i),
        Value::Real(r) => {
            if !r.is_finite() || r.fract() != 0.0 {
                return None;
            }
            const MIN_F: f64 = -9223372036854775808.0;
            const MAX_EXCL_F: f64 = 9223372036854775808.0;
            if !(MIN_F..MAX_EXCL_F).contains(r) {
                return None;
            }
            let i = *r as i64;
            if (i as f64) == *r {
                Some(i)
            } else {
                None
            }
        }
        Value::Null | Value::Text(_) | Value::Blob(_) => None,
    }
}
