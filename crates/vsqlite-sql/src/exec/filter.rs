//! `FilterOp` — evaluates a `WHERE` predicate using SQLite 3-valued logic (`TriBool::is_true`).

use crate::binder::BoundExpr;
use crate::exec::{ExecRow, Operator};
use crate::expr::{eval_expr, RowContext};
use crate::value::{TriBool, Value};
use crate::SqlError;

/// Pull-based filter operator retaining only rows where `predicate` evaluates to `TRUE`.
pub struct FilterOp {
    input: Box<dyn Operator>,
    predicate: BoundExpr,
    params: Vec<Value>,
}

impl FilterOp {
    pub fn new(input: Box<dyn Operator>, predicate: BoundExpr, params: Vec<Value>) -> Self {
        Self {
            input,
            predicate,
            params,
        }
    }
}

impl Operator for FilterOp {
    fn next(&mut self) -> Result<Option<ExecRow>, SqlError> {
        while let Some(row) = self.input.next()? {
            let ctx = RowContext {
                rowid: row.rowid,
                table_rowids: &row.table_rowids,
                values: &row.values,
                params: &self.params,
            };
            let val = eval_expr(&self.predicate, &ctx)?;
            if TriBool::from_value(&val).is_true() {
                return Ok(Some(row));
            }
        }
        Ok(None)
    }
}
