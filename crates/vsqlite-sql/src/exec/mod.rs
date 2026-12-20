//! Pull-based typed relational operator tree and DML/DDL executors over
//! `vsqlite-core` Phase 2 B-Tree cursors and mutations.

pub mod agg;
pub mod batch;
pub mod compound;
pub mod ddl;
pub mod dml;
pub mod filter;
pub mod index;
pub mod join;
pub mod limit;
pub mod project;
pub mod scan;
pub mod sort;

use vsqlite_core::{decode_record, encode_record, BTreePageStore, RecordValue};

use crate::binder::{
    BoundAggCall, BoundAggregate, BoundExpr, BoundOrderBy, BoundProjection, BoundTable,
};
use crate::plan::{plan_select, IndexColumnBound, QueryPlan};
use crate::value::Value;
use crate::SqlError;

use agg::{HashAggregateOp, StreamAggregateOp};
use batch::{build_batched_operator, is_batch_eligible, DEFAULT_BATCH_SIZE};
use compound::CompoundQueryOp;
use filter::FilterOp;
use index::{BookmarkLookupOp, IndexRangeScanOp, IndexScanOp};
use join::{HashJoinOp, NestedLoopJoinOp};
use limit::LimitOp;
use project::{DistinctOp, ProjectOp};
use scan::{EmptyRowOp, RowidLookupOp, TableScanOp};
use sort::SortOp;

/// A single row flowing through the pull-based relational operator pipeline.
#[derive(Debug, Clone, PartialEq)]
pub struct ExecRow {
    pub rowid: Option<i64>,
    pub table_rowids: Vec<Option<i64>>,
    pub values: Vec<Value>,
}

/// Pull-based relational operator trait.
pub trait Operator {
    /// Pulls the next [`ExecRow`], or `Ok(None)` when the operator is exhausted.
    fn next(&mut self) -> Result<Option<ExecRow>, SqlError>;
}

/// Builds and executes a [`QueryPlan`] against a [`BTreePageStore`], automatically
/// using the mini-batch (`RowBatch`) fast path for eligible scan/filter/aggregate plans.
pub fn execute_plan<S: BTreePageStore>(
    plan: &QueryPlan,
    store: &mut S,
    params: &[Value],
) -> Result<Vec<Vec<Value>>, SqlError> {
    if is_batch_eligible(plan) {
        execute_plan_batched(plan, store, params, DEFAULT_BATCH_SIZE)
    } else {
        execute_plan_row_by_row(plan, store, params)
    }
}

/// Executes a [`QueryPlan`] strictly through the pull-based row-by-row [`Operator`] pipeline.
pub fn execute_plan_row_by_row<S: BTreePageStore>(
    plan: &QueryPlan,
    store: &mut S,
    params: &[Value],
) -> Result<Vec<Vec<Value>>, SqlError> {
    let mut op = build_operator(plan, store, params)?;
    let mut rows = Vec::new();
    while let Some(row) = op.next()? {
        rows.push(row.values);
    }
    Ok(rows)
}

/// Executes a [`QueryPlan`] using the mini-batch (`RowBatch`) pipeline with explicit `batch_size`.
pub fn execute_plan_batched<S: BTreePageStore>(
    plan: &QueryPlan,
    store: &mut S,
    params: &[Value],
    batch_size: usize,
) -> Result<Vec<Vec<Value>>, SqlError> {
    let mut op = build_batched_operator(plan, store, params, batch_size)?;
    let mut rows = Vec::new();
    while let Some(row) = op.next()? {
        rows.push(row.values);
    }
    Ok(rows)
}

/// Recursively materializes a [`QueryPlan`] into a boxed pull-based [`Operator`] tree,
/// resolving any uncorrelated scalar/`IN`/`EXISTS` subqueries along the way.
pub fn build_operator<S: BTreePageStore>(
    plan: &QueryPlan,
    store: &mut S,
    params: &[Value],
) -> Result<Box<dyn Operator>, SqlError> {
    match plan {
        QueryPlan::EmptyRow => Ok(Box::new(EmptyRowOp::new())),
        QueryPlan::TableScan { table } => Ok(Box::new(TableScanOp::new(store, table)?)),
        QueryPlan::RowidLookup { table, rowid_expr } => {
            let resolved = resolve_subqueries_in_expr(rowid_expr, store, params)?;
            Ok(Box::new(RowidLookupOp::new(store, table, &resolved, params)?))
        }
        QueryPlan::IndexScan { index, .. } => Ok(Box::new(IndexScanOp::new(store, index)?)),
        QueryPlan::IndexRangeScan {
            index,
            eq_prefix,
            lower,
            upper,
            ..
        } => {
            let mut res_eq = Vec::with_capacity(eq_prefix.len());
            for e in eq_prefix {
                res_eq.push(resolve_subqueries_in_expr(e, store, params)?);
            }
            let res_lo = match lower {
                Some(b) => Some(IndexColumnBound {
                    expr: resolve_subqueries_in_expr(&b.expr, store, params)?,
                    inclusive: b.inclusive,
                }),
                None => None,
            };
            let res_hi = match upper {
                Some(b) => Some(IndexColumnBound {
                    expr: resolve_subqueries_in_expr(&b.expr, store, params)?,
                    inclusive: b.inclusive,
                }),
                None => None,
            };
            Ok(Box::new(IndexRangeScanOp::new(
                store,
                index,
                &res_eq,
                res_lo.as_ref(),
                res_hi.as_ref(),
                params,
            )?))
        }
        QueryPlan::BookmarkLookup { input, table } => {
            let child = build_operator(input, store, params)?;
            Ok(Box::new(BookmarkLookupOp::new(store, child, table)?))
        }
        QueryPlan::SubqueryScan { plan } => build_operator(plan, store, params),
        QueryPlan::NestedLoopJoin {
            left,
            right,
            kind,
            on,
            right_col_count,
        } => {
            let l_op = build_operator(left, store, params)?;
            let r_op = build_operator(right, store, params)?;
            let res_on = on
                .as_ref()
                .map(|e| resolve_subqueries_in_expr(e, store, params))
                .transpose()?;
            Ok(Box::new(NestedLoopJoinOp::new(
                l_op,
                r_op,
                *kind,
                res_on,
                *right_col_count,
                params.to_vec(),
            )?))
        }
        QueryPlan::HashJoin {
            left,
            right,
            kind,
            left_keys,
            right_keys,
            residual_on,
            right_col_count,
        } => {
            let l_op = build_operator(left, store, params)?;
            let r_op = build_operator(right, store, params)?;
            let mut res_lk = Vec::with_capacity(left_keys.len());
            for e in left_keys {
                res_lk.push(resolve_subqueries_in_expr(e, store, params)?);
            }
            let mut res_rk = Vec::with_capacity(right_keys.len());
            for e in right_keys {
                res_rk.push(resolve_subqueries_in_expr(e, store, params)?);
            }
            let res_on = residual_on
                .as_ref()
                .map(|e| resolve_subqueries_in_expr(e, store, params))
                .transpose()?;
            Ok(Box::new(HashJoinOp::new(
                l_op,
                r_op,
                *kind,
                res_lk,
                res_rk,
                res_on,
                *right_col_count,
                params.to_vec(),
            )?))
        }
        QueryPlan::Filter { input, predicate } => {
            let child = build_operator(input, store, params)?;
            let resolved = resolve_subqueries_in_expr(predicate, store, params)?;
            Ok(Box::new(FilterOp::new(child, resolved, params.to_vec())))
        }
        QueryPlan::StreamAggregate { input, aggregate } => {
            let child = build_operator(input, store, params)?;
            let resolved = resolve_aggregate_subqueries(aggregate, store, params)?;
            Ok(Box::new(StreamAggregateOp::new(
                child,
                resolved,
                params.to_vec(),
            )?))
        }
        QueryPlan::HashAggregate { input, aggregate } => {
            let child = build_operator(input, store, params)?;
            let resolved = resolve_aggregate_subqueries(aggregate, store, params)?;
            Ok(Box::new(HashAggregateOp::new(
                child,
                resolved,
                params.to_vec(),
            )?))
        }
        QueryPlan::Compound { left, op, right } => {
            let l_op = build_operator(left, store, params)?;
            let r_op = build_operator(right, store, params)?;
            Ok(Box::new(CompoundQueryOp::new(l_op, *op, r_op)?))
        }
        QueryPlan::Sort { input, order_by } => {
            let child = build_operator(input, store, params)?;
            let mut resolved = Vec::with_capacity(order_by.len());
            for item in order_by {
                resolved.push(BoundOrderBy {
                    expr: resolve_subqueries_in_expr(&item.expr, store, params)?,
                    order: item.order,
                    nulls: item.nulls,
                });
            }
            Ok(Box::new(SortOp::new(child, resolved, params.to_vec())))
        }
        QueryPlan::Project { input, projections } => {
            let child = build_operator(input, store, params)?;
            let mut resolved = Vec::with_capacity(projections.len());
            for p in projections {
                resolved.push(BoundProjection {
                    name: p.name.clone(),
                    expr: resolve_subqueries_in_expr(&p.expr, store, params)?,
                });
            }
            Ok(Box::new(ProjectOp::new(child, resolved, params.to_vec())))
        }
        QueryPlan::Distinct { input } => {
            let child = build_operator(input, store, params)?;
            Ok(Box::new(DistinctOp::new(child)))
        }
        QueryPlan::Limit {
            input,
            limit,
            offset,
        } => {
            let child = build_operator(input, store, params)?;
            let res_lim = limit
                .as_ref()
                .map(|e| resolve_subqueries_in_expr(e, store, params))
                .transpose()?;
            let res_off = offset
                .as_ref()
                .map(|e| resolve_subqueries_in_expr(e, store, params))
                .transpose()?;
            Ok(Box::new(LimitOp::new(
                child,
                res_lim.as_ref(),
                res_off.as_ref(),
                params,
            )?))
        }
    }
}

/// Evaluates uncorrelated scalar, `IN (SELECT ...)`, and `EXISTS (SELECT ...)`
/// subqueries inside a [`BoundExpr`], substituting their materialized values.
pub fn resolve_subqueries_in_expr<S: BTreePageStore>(
    expr: &BoundExpr,
    store: &mut S,
    params: &[Value],
) -> Result<BoundExpr, SqlError> {
    match expr {
        BoundExpr::Literal(_) | BoundExpr::Column(_) | BoundExpr::Param(_) => Ok(expr.clone()),
        BoundExpr::ScalarSubquery(sub) => {
            let sub_plan = plan_select(sub);
            let rows = execute_plan(&sub_plan, store, params)?;
            let val = rows
                .into_iter()
                .next()
                .and_then(|mut r| r.drain(..).next())
                .unwrap_or(Value::Null);
            Ok(BoundExpr::Literal(val))
        }
        BoundExpr::InSubquery {
            expr,
            subquery,
            negated,
        } => {
            let resolved_lhs = resolve_subqueries_in_expr(expr, store, params)?;
            let sub_plan = plan_select(subquery);
            let rows = execute_plan(&sub_plan, store, params)?;
            let list = rows
                .into_iter()
                .map(|mut r| BoundExpr::Literal(r.drain(..).next().unwrap_or(Value::Null)))
                .collect();
            Ok(BoundExpr::InList {
                expr: Box::new(resolved_lhs),
                list,
                negated: *negated,
            })
        }
        BoundExpr::Exists { subquery, negated } => {
            let sub_plan = plan_select(subquery);
            let rows = execute_plan(&sub_plan, store, params)?;
            let exists = !rows.is_empty();
            let res = if *negated { !exists } else { exists };
            Ok(BoundExpr::Literal(Value::Integer(if res { 1 } else { 0 })))
        }
        BoundExpr::UnaryOp { op, expr } => Ok(BoundExpr::UnaryOp {
            op: *op,
            expr: Box::new(resolve_subqueries_in_expr(expr, store, params)?),
        }),
        BoundExpr::BinaryOp { left, op, right } => Ok(BoundExpr::BinaryOp {
            left: Box::new(resolve_subqueries_in_expr(left, store, params)?),
            op: *op,
            right: Box::new(resolve_subqueries_in_expr(right, store, params)?),
        }),
        BoundExpr::IsNull { expr, negated } => Ok(BoundExpr::IsNull {
            expr: Box::new(resolve_subqueries_in_expr(expr, store, params)?),
            negated: *negated,
        }),
        BoundExpr::Between {
            expr,
            low,
            high,
            negated,
        } => Ok(BoundExpr::Between {
            expr: Box::new(resolve_subqueries_in_expr(expr, store, params)?),
            low: Box::new(resolve_subqueries_in_expr(low, store, params)?),
            high: Box::new(resolve_subqueries_in_expr(high, store, params)?),
            negated: *negated,
        }),
        BoundExpr::InList {
            expr,
            list,
            negated,
        } => {
            let res_lhs = resolve_subqueries_in_expr(expr, store, params)?;
            let mut res_list = Vec::with_capacity(list.len());
            for item in list {
                res_list.push(resolve_subqueries_in_expr(item, store, params)?);
            }
            Ok(BoundExpr::InList {
                expr: Box::new(res_lhs),
                list: res_list,
                negated: *negated,
            })
        }
        BoundExpr::Like {
            expr,
            pattern,
            escape,
            negated,
        } => Ok(BoundExpr::Like {
            expr: Box::new(resolve_subqueries_in_expr(expr, store, params)?),
            pattern: Box::new(resolve_subqueries_in_expr(pattern, store, params)?),
            escape: escape
                .as_ref()
                .map(|e| resolve_subqueries_in_expr(e, store, params).map(Box::new))
                .transpose()?,
            negated: *negated,
        }),
        BoundExpr::Glob {
            expr,
            pattern,
            negated,
        } => Ok(BoundExpr::Glob {
            expr: Box::new(resolve_subqueries_in_expr(expr, store, params)?),
            pattern: Box::new(resolve_subqueries_in_expr(pattern, store, params)?),
            negated: *negated,
        }),
        BoundExpr::Case {
            operand,
            when_clauses,
            else_clause,
        } => {
            let res_op = operand
                .as_ref()
                .map(|e| resolve_subqueries_in_expr(e, store, params).map(Box::new))
                .transpose()?;
            let mut res_whens = Vec::with_capacity(when_clauses.len());
            for (w, t) in when_clauses {
                res_whens.push((
                    resolve_subqueries_in_expr(w, store, params)?,
                    resolve_subqueries_in_expr(t, store, params)?,
                ));
            }
            let res_else = else_clause
                .as_ref()
                .map(|e| resolve_subqueries_in_expr(e, store, params).map(Box::new))
                .transpose()?;
            Ok(BoundExpr::Case {
                operand: res_op,
                when_clauses: res_whens,
                else_clause: res_else,
            })
        }
        BoundExpr::Cast {
            expr,
            affinity,
            target_type,
        } => Ok(BoundExpr::Cast {
            expr: Box::new(resolve_subqueries_in_expr(expr, store, params)?),
            affinity: *affinity,
            target_type: target_type.clone(),
        }),
        BoundExpr::AffinityCoerce { expr, affinity } => Ok(BoundExpr::AffinityCoerce {
            expr: Box::new(resolve_subqueries_in_expr(expr, store, params)?),
            affinity: *affinity,
        }),
        BoundExpr::FunctionCall {
            name,
            args,
            is_wildcard,
            distinct,
        } => {
            let mut res_args = Vec::with_capacity(args.len());
            for a in args {
                res_args.push(resolve_subqueries_in_expr(a, store, params)?);
            }
            Ok(BoundExpr::FunctionCall {
                name: name.clone(),
                args: res_args,
                is_wildcard: *is_wildcard,
                distinct: *distinct,
            })
        }
    }
}

/// Resolves any uncorrelated subqueries inside a [`BoundAggregate`]'s `group_by` and
/// aggregate argument expressions.
pub fn resolve_aggregate_subqueries<S: BTreePageStore>(
    agg: &BoundAggregate,
    store: &mut S,
    params: &[Value],
) -> Result<BoundAggregate, SqlError> {
    let mut group_by = Vec::with_capacity(agg.group_by.len());
    for g in &agg.group_by {
        group_by.push(resolve_subqueries_in_expr(g, store, params)?);
    }
    let mut aggregates = Vec::with_capacity(agg.aggregates.len());
    for call in &agg.aggregates {
        aggregates.push(BoundAggCall {
            func: call.func,
            arg: call
                .arg
                .as_ref()
                .map(|e| resolve_subqueries_in_expr(e, store, params))
                .transpose()?,
            separator: call
                .separator
                .as_ref()
                .map(|e| resolve_subqueries_in_expr(e, store, params))
                .transpose()?,
            distinct: call.distinct,
        });
    }
    Ok(BoundAggregate {
        group_by,
        aggregates,
        input_col_count: agg.input_col_count,
    })
}

/// Decodes a B-tree table cell payload into a full `Vec<Value>` matching `table.columns`,
/// substituting `Value::Integer(rowid)` for an `INTEGER PRIMARY KEY` column when stored
/// as `NULL` (SQLite3 file format convention) and padding trailing missing columns with
/// `NULL` (matching `ALTER TABLE ADD COLUMN` compatibility).
pub fn decode_table_row(
    table: &BoundTable,
    rowid: i64,
    payload: &[u8],
) -> Result<Vec<Value>, SqlError> {
    let raw = decode_record(payload).map_err(|e| {
        SqlError::Corrupt(format!(
            "corrupt record in table '{}' at rowid {rowid}: {e:?}",
            table.name
        ))
    })?;

    let mut values = Vec::with_capacity(table.columns.len());
    for (idx, col) in table.columns.iter().enumerate() {
        let mut val = match raw.get(idx) {
            Some(rv) => Value::from_record_value(rv)?,
            None => Value::Null,
        };
        if col.is_integer_primary_key && val.is_null() {
            val = Value::Integer(rowid);
        } else if col.affinity == crate::value::Affinity::Real {
            if let Value::Integer(i) = val {
                val = Value::Real(i as f64);
            }
        }
        values.push(val);
    }
    Ok(values)
}

/// Encodes a row's column values into a SQLite3 binary record payload for `table`,
/// storing `RecordValue::Null` in the `INTEGER PRIMARY KEY` slot (matching SQLite3's
/// canonical on-disk format so C `sqlite3` `PRAGMA integrity_check` passes).
pub fn encode_table_row(table: &BoundTable, values: &[Value]) -> Result<Vec<u8>, SqlError> {
    let mut record_vals = Vec::with_capacity(table.columns.len());
    for (idx, col) in table.columns.iter().enumerate() {
        if col.is_integer_primary_key {
            record_vals.push(RecordValue::Null);
        } else {
            let v = values.get(idx).cloned().unwrap_or(Value::Null);
            record_vals.push(v.to_record_value());
        }
    }
    Ok(encode_record(&record_vals)?)
}
