//! Multi-table join operators: `NestedLoopJoinOp` and `HashJoinOp` supporting
//! `INNER JOIN`, `LEFT [OUTER] JOIN`, and `CROSS JOIN`.

use std::collections::HashMap;
use std::vec::IntoIter;

use crate::ast::JoinKind;
use crate::binder::BoundExpr;
use crate::exec::{ExecRow, Operator};
use crate::expr::{eval_expr, RowContext};
use crate::value::{sql_eq, TriBool, Value};
use crate::SqlError;

/// Canonical hashable atom matching SQLite3 equality semantics (including
/// exact `Integer(i) == Real(i as f64)` equivalence).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum JoinKeyAtom {
    Int(i64),
    Real(u64),
    Text(String),
    Blob(Vec<u8>),
}

impl JoinKeyAtom {
    /// Converts a [`Value`] into a hashable atom, returning `None` for `NULL`
    /// (and `NaN`), since `NULL = NULL` is `UNKNOWN` in SQL equi-joins.
    fn from_value(v: &Value) -> Option<Self> {
        match v {
            Value::Null => None,
            Value::Integer(i) => Some(JoinKeyAtom::Int(*i)),
            Value::Real(r) => {
                if r.is_nan() {
                    return None;
                }
                let norm = if *r == 0.0 { 0.0 } else { *r };
                if norm.is_finite() && norm.fract() == 0.0 {
                    const MIN_F: f64 = -9223372036854775808.0;
                    const MAX_EXCL_F: f64 = 9223372036854775808.0;
                    if (MIN_F..MAX_EXCL_F).contains(&norm) {
                        let i = norm as i64;
                        if (i as f64) == norm {
                            return Some(JoinKeyAtom::Int(i));
                        }
                    }
                }
                Some(JoinKeyAtom::Real(norm.to_bits()))
            }
            Value::Text(s) => Some(JoinKeyAtom::Text(s.clone())),
            Value::Blob(b) => Some(JoinKeyAtom::Blob(b.clone())),
        }
    }
}

/// Nested-loop join operator (`INNER`, `LEFT`, `CROSS`, or non-equi `ON`).
pub struct NestedLoopJoinOp {
    rows: IntoIter<ExecRow>,
}

impl NestedLoopJoinOp {
    pub fn new(
        mut left: Box<dyn Operator>,
        mut right: Box<dyn Operator>,
        kind: JoinKind,
        on: Option<BoundExpr>,
        right_col_count: usize,
        params: Vec<Value>,
    ) -> Result<Self, SqlError> {
        let mut right_rows = Vec::new();
        while let Some(r) = right.next()? {
            right_rows.push(r);
        }

        let is_left = matches!(kind, JoinKind::Left | JoinKind::NaturalLeft);
        let right_table_count = right_rows
            .first()
            .map(|r| effective_table_rowids(r).len())
            .unwrap_or(1);

        let mut out = Vec::new();
        while let Some(lrow) = left.next()? {
            let mut matched = false;
            for rrow in &right_rows {
                let combined = combine_rows(&lrow, rrow);
                let pass = match &on {
                    None => true,
                    Some(pred) => {
                        let ctx = RowContext {
                            rowid: combined.rowid,
                            table_rowids: &combined.table_rowids,
                            values: &combined.values,
                            params: &params,
                        };
                        let pv = eval_expr(pred, &ctx)?;
                        TriBool::from_value(&pv).is_true()
                    }
                };
                if pass {
                    matched = true;
                    out.push(combined);
                }
            }
            if is_left && !matched {
                out.push(null_pad_left(&lrow, right_col_count, right_table_count));
            }
        }

        Ok(Self {
            rows: out.into_iter(),
        })
    }
}

impl Operator for NestedLoopJoinOp {
    fn next(&mut self) -> Result<Option<ExecRow>, SqlError> {
        Ok(self.rows.next())
    }
}

/// Equi-join operator backed by an in-memory hash table over the right child.
pub struct HashJoinOp {
    rows: IntoIter<ExecRow>,
}

impl HashJoinOp {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        mut left: Box<dyn Operator>,
        mut right: Box<dyn Operator>,
        kind: JoinKind,
        left_keys: Vec<BoundExpr>,
        right_keys: Vec<BoundExpr>,
        residual_on: Option<BoundExpr>,
        right_col_count: usize,
        params: Vec<Value>,
    ) -> Result<Self, SqlError> {
        let mut right_rows = Vec::new();
        let mut right_table_count = 1usize;
        let mut buckets: HashMap<Vec<JoinKeyAtom>, Vec<(usize, Vec<Value>)>> = HashMap::new();

        while let Some(rrow) = right.next()? {
            if right_rows.is_empty() {
                right_table_count = effective_table_rowids(&rrow).len();
            }
            let r_ctx = RowContext {
                rowid: rrow.rowid,
                table_rowids: &rrow.table_rowids,
                values: &rrow.values,
                params: &params,
            };
            let mut key_vals = Vec::with_capacity(right_keys.len());
            let mut hash_key = Vec::with_capacity(right_keys.len());
            let mut has_null = false;
            for rk in &right_keys {
                let v = eval_expr(rk, &r_ctx)?;
                match JoinKeyAtom::from_value(&v) {
                    Some(atom) => {
                        hash_key.push(atom);
                        key_vals.push(v);
                    }
                    None => {
                        has_null = true;
                        break;
                    }
                }
            }
            let idx = right_rows.len();
            right_rows.push(rrow);
            if !has_null {
                buckets.entry(hash_key).or_default().push((idx, key_vals));
            }
        }

        let is_left = matches!(kind, JoinKind::Left | JoinKind::NaturalLeft);
        let mut out = Vec::new();

        while let Some(lrow) = left.next()? {
            let l_ctx = RowContext {
                rowid: lrow.rowid,
                table_rowids: &lrow.table_rowids,
                values: &lrow.values,
                params: &params,
            };
            let mut l_vals = Vec::with_capacity(left_keys.len());
            let mut hash_key = Vec::with_capacity(left_keys.len());
            let mut has_null = false;
            for lk in &left_keys {
                let v = eval_expr(lk, &l_ctx)?;
                match JoinKeyAtom::from_value(&v) {
                    Some(atom) => {
                        hash_key.push(atom);
                        l_vals.push(v);
                    }
                    None => {
                        has_null = true;
                        break;
                    }
                }
            }

            let mut matched = false;
            if !has_null {
                if let Some(candidates) = buckets.get(&hash_key) {
                    for (r_idx, r_vals) in candidates {
                        let keys_eq = l_vals
                            .iter()
                            .zip(r_vals.iter())
                            .all(|(lv, rv)| sql_eq(lv, rv).is_true());
                        if !keys_eq {
                            continue;
                        }
                        let combined = combine_rows(&lrow, &right_rows[*r_idx]);
                        let pass = match &residual_on {
                            None => true,
                            Some(pred) => {
                                let ctx = RowContext {
                                    rowid: combined.rowid,
                                    table_rowids: &combined.table_rowids,
                                    values: &combined.values,
                                    params: &params,
                                };
                                let pv = eval_expr(pred, &ctx)?;
                                TriBool::from_value(&pv).is_true()
                            }
                        };
                        if pass {
                            matched = true;
                            out.push(combined);
                        }
                    }
                }
            }

            if is_left && !matched {
                out.push(null_pad_left(&lrow, right_col_count, right_table_count));
            }
        }

        Ok(Self {
            rows: out.into_iter(),
        })
    }
}

impl Operator for HashJoinOp {
    fn next(&mut self) -> Result<Option<ExecRow>, SqlError> {
        Ok(self.rows.next())
    }
}

fn effective_table_rowids(row: &ExecRow) -> Vec<Option<i64>> {
    if row.table_rowids.is_empty() {
        vec![row.rowid]
    } else {
        row.table_rowids.clone()
    }
}

fn combine_rows(left: &ExecRow, right: &ExecRow) -> ExecRow {
    let mut values = Vec::with_capacity(left.values.len() + right.values.len());
    values.extend_from_slice(&left.values);
    values.extend_from_slice(&right.values);

    let mut table_rowids = effective_table_rowids(left);
    table_rowids.extend(effective_table_rowids(right));

    ExecRow {
        rowid: left.rowid,
        table_rowids,
        values,
    }
}

fn null_pad_left(left: &ExecRow, right_col_count: usize, right_table_count: usize) -> ExecRow {
    let mut values = Vec::with_capacity(left.values.len() + right_col_count);
    values.extend_from_slice(&left.values);
    values.resize(left.values.len() + right_col_count, Value::Null);

    let mut table_rowids = effective_table_rowids(left);
    table_rowids.resize(table_rowids.len() + right_table_count, None);

    ExecRow {
        rowid: left.rowid,
        table_rowids,
        values,
    }
}
