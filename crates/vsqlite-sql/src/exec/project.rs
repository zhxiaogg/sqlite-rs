//! `ProjectOp` and `DistinctOp` — projection evaluation and `SELECT DISTINCT` deduplication.

use std::collections::HashSet;

use crate::binder::BoundProjection;
use crate::exec::{ExecRow, Operator};
use crate::expr::{eval_expr, RowContext};
use crate::value::{Value, ValueKey};
use crate::SqlError;

/// Evaluates the `SELECT` projection list on each input row.
pub struct ProjectOp {
    input: Box<dyn Operator>,
    projections: Vec<BoundProjection>,
    params: Vec<Value>,
}

impl ProjectOp {
    pub fn new(
        input: Box<dyn Operator>,
        projections: Vec<BoundProjection>,
        params: Vec<Value>,
    ) -> Self {
        Self {
            input,
            projections,
            params,
        }
    }
}

impl Operator for ProjectOp {
    fn next(&mut self) -> Result<Option<ExecRow>, SqlError> {
        let Some(row) = self.input.next()? else {
            return Ok(None);
        };
        let ctx = RowContext {
            rowid: row.rowid,
            table_rowids: &row.table_rowids,
            values: &row.values,
            params: &self.params,
        };
        let mut out = Vec::with_capacity(self.projections.len());
        for proj in &self.projections {
            out.push(eval_expr(&proj.expr, &ctx)?);
        }
        Ok(Some(ExecRow {
            rowid: row.rowid,
            table_rowids: row.table_rowids,
            values: out,
        }))
    }
}

/// Deduplicates identical output rows using SQLite `IS` equality (where `NULL IS NULL`
/// is true), preserving the order of first appearance via O(1) hash lookup.
pub struct DistinctOp {
    input: Box<dyn Operator>,
    seen: HashSet<Vec<ValueKey>>,
}

impl DistinctOp {
    pub fn new(input: Box<dyn Operator>) -> Self {
        Self {
            input,
            seen: HashSet::new(),
        }
    }
}

impl Operator for DistinctOp {
    fn next(&mut self) -> Result<Option<ExecRow>, SqlError> {
        while let Some(row) = self.input.next()? {
            let key: Vec<ValueKey> = row.values.iter().map(ValueKey::from_value).collect();
            if self.seen.insert(key) {
                return Ok(Some(row));
            }
        }
        Ok(None)
    }
}
