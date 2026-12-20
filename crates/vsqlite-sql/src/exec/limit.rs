//! `LimitOp` — applies SQLite `LIMIT` and `OFFSET` cardinality bounds.

use crate::binder::BoundExpr;
use crate::exec::{ExecRow, Operator};
use crate::expr::{eval_expr, RowContext};
use crate::value::Value;
use crate::SqlError;

/// Pull-based `LIMIT` / `OFFSET` operator.
///
/// Mirrors SQLite semantics:
/// - Negative `LIMIT` means unlimited.
/// - Negative `OFFSET` is treated as `0`.
/// - Non-negative `LIMIT n` guarantees at most `n` rows are yielded.
pub struct LimitOp {
    input: Box<dyn Operator>,
    remaining: Option<u64>,
    offset_left: u64,
}

impl LimitOp {
    pub fn new(
        input: Box<dyn Operator>,
        limit: Option<&BoundExpr>,
        offset: Option<&BoundExpr>,
        params: &[Value],
    ) -> Result<Self, SqlError> {
        let ctx = RowContext::empty(params);
        let remaining = match limit {
            None => None,
            Some(expr) => {
                let v = eval_expr(expr, &ctx)?;
                let n = value_to_limit_i64(&v, "LIMIT")?;
                if n < 0 {
                    None
                } else {
                    Some(n as u64)
                }
            }
        };
        let offset_left = match offset {
            None => 0,
            Some(expr) => {
                let v = eval_expr(expr, &ctx)?;
                let n = value_to_limit_i64(&v, "OFFSET")?;
                if n <= 0 {
                    0
                } else {
                    n as u64
                }
            }
        };
        Ok(Self {
            input,
            remaining,
            offset_left,
        })
    }
}

fn value_to_limit_i64(v: &Value, clause: &str) -> Result<i64, SqlError> {
    match v {
        Value::Integer(i) => Ok(*i),
        Value::Real(r) if r.is_finite() && r.fract() == 0.0 => Ok(*r as i64),
        Value::Text(s) => s
            .trim()
            .parse::<i64>()
            .map_err(|_| SqlError::Exec(format!("datatype mismatch in {clause} clause"))),
        _ => Err(SqlError::Exec(format!(
            "datatype mismatch in {clause} clause"
        ))),
    }
}

impl Operator for LimitOp {
    fn next(&mut self) -> Result<Option<ExecRow>, SqlError> {
        if let Some(0) = self.remaining {
            return Ok(None);
        }
        while self.offset_left > 0 {
            match self.input.next()? {
                Some(_) => self.offset_left -= 1,
                None => return Ok(None),
            }
        }
        match self.input.next()? {
            Some(row) => {
                if let Some(rem) = self.remaining.as_mut() {
                    *rem = rem.saturating_sub(1);
                }
                Ok(Some(row))
            }
            None => Ok(None),
        }
    }
}
