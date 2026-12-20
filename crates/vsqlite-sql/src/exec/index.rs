//! Secondary index key encoding, `UNIQUE` constraint probing, and
//! index-driven scan operators (`IndexScanOp`, `IndexRangeScanOp`, `BookmarkLookupOp`).

use std::cmp::Ordering;
use std::vec::IntoIter;

use vsqlite_core::{
    compare_record_binary, encode_record, lookup_table, scan_index_binary, BTreePageStore,
    KeyBound, PageNo, RecordValue,
};

use crate::binder::{BoundExpr, BoundIndex, BoundIndexColumn, BoundTable};
use crate::exec::{decode_table_row, ExecRow, Operator};
use crate::expr::{eval_expr, RowContext};
use crate::plan::IndexColumnBound;
use crate::value::Value;
use crate::SqlError;

/// Builds the SQLite3 standard index key record values `[col_0, ..., col_{k-1}, rowid]`.
pub fn build_index_key_values(
    columns: &[BoundIndexColumn],
    rowid: i64,
    row_values: &[Value],
) -> Vec<RecordValue> {
    let mut vals = Vec::with_capacity(columns.len() + 1);
    for col in columns {
        let v = match col.col_index {
            Some(idx) => row_values.get(idx).cloned().unwrap_or(Value::Null),
            None => Value::Integer(rowid),
        };
        vals.push(v.to_record_value());
    }
    vals.push(RecordValue::Integer(rowid));
    vals
}

/// Encodes the SQLite3 standard index key `[col_0, ..., col_{k-1}, rowid]` as a
/// binary SQLite3 record payload (matching C `sqlite3` `PRAGMA integrity_check`).
pub fn encode_index_key(
    columns: &[BoundIndexColumn],
    rowid: i64,
    row_values: &[Value],
) -> Result<Vec<u8>, SqlError> {
    let vals = build_index_key_values(columns, rowid, row_values);
    Ok(encode_record(&vals)?)
}

/// Probes a `UNIQUE` secondary index for an existing row with identical indexed
/// column values and a different `rowid`.
///
/// Follows SQLite3 `UNIQUE` semantics: if **any** indexed column value is `NULL`,
/// no uniqueness conflict can occur and `Ok(None)` is returned immediately.
pub fn find_unique_conflict<S: BTreePageStore>(
    store: &mut S,
    index: &BoundIndex,
    rowid: i64,
    row_values: &[Value],
) -> Result<Option<i64>, SqlError> {
    if !index.unique {
        return Ok(None);
    }

    let mut prefix = Vec::with_capacity(index.columns.len());
    for col in &index.columns {
        let v = match col.col_index {
            Some(idx) => row_values.get(idx).cloned().unwrap_or(Value::Null),
            None => Value::Integer(rowid),
        };
        if v.is_null() {
            // SQLite3: NULL values are distinct for UNIQUE constraints.
            return Ok(None);
        }
        prefix.push(v.to_record_value());
    }

    let mut lo = prefix.clone();
    lo.push(RecordValue::Integer(i64::MIN));
    let mut hi = prefix.clone();
    hi.push(RecordValue::Integer(i64::MAX));

    let root = PageNo::new(index.rootpage)
        .map_err(|e| SqlError::Corrupt(format!("invalid index rootpage {}: {e:?}", index.rootpage)))?;
    let matches = scan_index_binary(
        store,
        root,
        KeyBound::Included(lo.as_slice()),
        KeyBound::Included(hi.as_slice()),
    )?;

    for (entry_key, _) in matches {
        if entry_key.len() == index.columns.len() + 1 {
            if let Some(RecordValue::Integer(existing_rowid)) = entry_key.last() {
                if *existing_rowid != rowid {
                    return Ok(Some(*existing_rowid));
                }
            }
        }
    }

    Ok(None)
}

/// Full ascending scan of a secondary index B-tree, yielding `rowid`s.
pub struct IndexScanOp {
    rows: IntoIter<ExecRow>,
}

impl IndexScanOp {
    pub fn new<S: BTreePageStore>(store: &mut S, index: &BoundIndex) -> Result<Self, SqlError> {
        let root = PageNo::new(index.rootpage).map_err(|e| {
            SqlError::Corrupt(format!("invalid index rootpage {}: {e:?}", index.rootpage))
        })?;
        let entries = scan_index_binary(store, root, KeyBound::Unbounded, KeyBound::Unbounded)?;
        let mut out = Vec::with_capacity(entries.len());
        for (key, _) in entries {
            let rowid = extract_index_rowid(&key, &index.name)?;
            out.push(ExecRow {
                rowid: Some(rowid),
                table_rowids: vec![Some(rowid)],
                values: Vec::new(),
            });
        }
        Ok(Self {
            rows: out.into_iter(),
        })
    }
}

impl Operator for IndexScanOp {
    fn next(&mut self) -> Result<Option<ExecRow>, SqlError> {
        Ok(self.rows.next())
    }
}

/// Range / point scan over a secondary index B-tree, yielding matching `rowid`s.
pub struct IndexRangeScanOp {
    rows: IntoIter<ExecRow>,
}

impl IndexRangeScanOp {
    pub fn new<S: BTreePageStore>(
        store: &mut S,
        index: &BoundIndex,
        eq_prefix: &[BoundExpr],
        lower: Option<&IndexColumnBound>,
        upper: Option<&IndexColumnBound>,
        params: &[Value],
    ) -> Result<Self, SqlError> {
        let ctx = RowContext::empty(params);

        // Evaluate equality prefix; any NULL means 0 matches under SQL 3VL.
        let mut eq_vals = Vec::with_capacity(eq_prefix.len());
        for (i, expr) in eq_prefix.iter().enumerate() {
            let raw = eval_expr(expr, &ctx)?;
            if raw.is_null() {
                return Ok(Self {
                    rows: Vec::new().into_iter(),
                });
            }
            let coerced = index
                .columns
                .get(i)
                .map(|c| c.affinity.apply(raw.clone()))
                .unwrap_or(raw);
            eq_vals.push(coerced.to_record_value());
        }

        let range_col_affinity = index.columns.get(eq_vals.len()).map(|c| c.affinity);

        let lower_val = match lower {
            Some(lo) => {
                let raw = eval_expr(&lo.expr, &ctx)?;
                if raw.is_null() {
                    return Ok(Self {
                        rows: Vec::new().into_iter(),
                    });
                }
                let coerced = range_col_affinity
                    .map(|a| a.apply(raw.clone()))
                    .unwrap_or(raw);
                Some((coerced.to_record_value(), lo.inclusive))
            }
            None => None,
        };

        let upper_val = match upper {
            Some(hi) => {
                let raw = eval_expr(&hi.expr, &ctx)?;
                if raw.is_null() {
                    return Ok(Self {
                        rows: Vec::new().into_iter(),
                    });
                }
                let coerced = range_col_affinity
                    .map(|a| a.apply(raw.clone()))
                    .unwrap_or(raw);
                Some((coerced.to_record_value(), hi.inclusive))
            }
            None => None,
        };

        // Construct B-tree lower bound key.
        let lo_key_vec: Option<Vec<RecordValue>> = if let Some((ref lv, _)) = lower_val {
            let mut k = eq_vals.clone();
            k.push(lv.clone());
            Some(k)
        } else if !eq_vals.is_empty() {
            Some(eq_vals.clone())
        } else {
            None
        };

        // Construct B-tree upper bound key when tight.
        let hi_key_spec: Option<(Vec<RecordValue>, bool)> = if let Some((ref hv, incl)) = upper_val
        {
            if !incl {
                // Any full record with prefix `[eq..., hv, ...]` is strictly greater than `[eq..., hv]`.
                let mut k = eq_vals.clone();
                k.push(hv.clone());
                Some((k, false))
            } else if eq_vals.len() + 1 == index.columns.len() {
                let mut k = eq_vals.clone();
                k.push(hv.clone());
                k.push(RecordValue::Integer(i64::MAX));
                Some((k, true))
            } else {
                None
            }
        } else if lower_val.is_none() && eq_vals.len() == index.columns.len() {
            let mut k = eq_vals.clone();
            k.push(RecordValue::Integer(i64::MAX));
            Some((k, true))
        } else {
            None
        };

        let btree_lo = match &lo_key_vec {
            Some(k) => KeyBound::Included(k.as_slice()),
            None => KeyBound::Unbounded,
        };
        let btree_hi = match &hi_key_spec {
            Some((k, true)) => KeyBound::Included(k.as_slice()),
            Some((k, false)) => KeyBound::Excluded(k.as_slice()),
            None => KeyBound::Unbounded,
        };

        let root = PageNo::new(index.rootpage).map_err(|e| {
            SqlError::Corrupt(format!("invalid index rootpage {}: {e:?}", index.rootpage))
        })?;
        let entries = scan_index_binary(store, root, btree_lo, btree_hi)?;

        let mut out = Vec::new();
        for (key, _) in entries {
            if key.len() < eq_vals.len() + 1 {
                continue;
            }

            // Verify equality prefix.
            if !eq_vals.is_empty() {
                let cmp = compare_record_binary(&key[..eq_vals.len()], &eq_vals);
                if cmp == Ordering::Greater {
                    break;
                }
                if cmp != Ordering::Equal {
                    continue;
                }
            }

            // Verify range column bounds.
            if let Some(range_cell) = key.get(eq_vals.len()) {
                if let Some((ref lv, incl)) = lower_val {
                    let cmp = compare_record_binary(std::slice::from_ref(range_cell), std::slice::from_ref(lv));
                    if cmp == Ordering::Less || (!incl && cmp == Ordering::Equal) {
                        continue;
                    }
                }
                if let Some((ref hv, incl)) = upper_val {
                    let cmp = compare_record_binary(std::slice::from_ref(range_cell), std::slice::from_ref(hv));
                    if cmp == Ordering::Greater || (!incl && cmp == Ordering::Equal) {
                        break;
                    }
                }
            }

            let rowid = extract_index_rowid(&key, &index.name)?;
            out.push(ExecRow {
                rowid: Some(rowid),
                table_rowids: vec![Some(rowid)],
                values: Vec::new(),
            });
        }

        Ok(Self {
            rows: out.into_iter(),
        })
    }
}

impl Operator for IndexRangeScanOp {
    fn next(&mut self) -> Result<Option<ExecRow>, SqlError> {
        Ok(self.rows.next())
    }
}

/// Fetches full table rows from the Table B+Tree for each `rowid` produced by an
/// index scan operator (`IndexScanOp` or `IndexRangeScanOp`).
pub struct BookmarkLookupOp {
    rows: IntoIter<ExecRow>,
}

impl BookmarkLookupOp {
    pub fn new<S: BTreePageStore>(
        store: &mut S,
        mut input: Box<dyn Operator>,
        table: &BoundTable,
    ) -> Result<Self, SqlError> {
        let root = PageNo::new(table.rootpage)
            .map_err(|e| SqlError::Corrupt(format!("invalid rootpage {}: {e:?}", table.rootpage)))?;

        let mut out = Vec::new();
        while let Some(idx_row) = input.next()? {
            let Some(rowid) = idx_row.rowid else {
                continue;
            };
            if let Some(payload) = lookup_table(store, root, rowid)? {
                let values = decode_table_row(table, rowid, &payload)?;
                out.push(ExecRow {
                    rowid: Some(rowid),
                    table_rowids: vec![Some(rowid)],
                    values,
                });
            }
        }

        Ok(Self {
            rows: out.into_iter(),
        })
    }
}

impl Operator for BookmarkLookupOp {
    fn next(&mut self) -> Result<Option<ExecRow>, SqlError> {
        Ok(self.rows.next())
    }
}

fn extract_index_rowid(key: &[RecordValue], index_name: &str) -> Result<i64, SqlError> {
    match key.last() {
        Some(RecordValue::Integer(id)) => Ok(*id),
        other => Err(SqlError::Corrupt(format!(
            "index '{index_name}' entry missing trailing integer rowid (found {other:?})"
        ))),
    }
}
