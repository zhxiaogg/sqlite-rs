//! Pull-based typed relational operator tree and DML/DDL executors over
//! `vsqlite-core` Phase 2 B-Tree cursors and mutations.

pub mod ddl;
pub mod dml;
pub mod filter;
pub mod limit;
pub mod project;
pub mod scan;
pub mod sort;

use vsqlite_core::{decode_record, encode_record, BTreePageStore, RecordValue};

use crate::binder::BoundTable;
use crate::plan::QueryPlan;
use crate::value::Value;
use crate::SqlError;

use filter::FilterOp;
use limit::LimitOp;
use project::{DistinctOp, ProjectOp};
use scan::{EmptyRowOp, RowidLookupOp, TableScanOp};
use sort::SortOp;

/// A single row flowing through the pull-based relational operator pipeline.
#[derive(Debug, Clone, PartialEq)]
pub struct ExecRow {
    pub rowid: Option<i64>,
    pub values: Vec<Value>,
}

/// Pull-based relational operator trait.
pub trait Operator {
    /// Pulls the next [`ExecRow`], or `Ok(None)` when the operator is exhausted.
    fn next(&mut self) -> Result<Option<ExecRow>, SqlError>;
}

/// Builds and executes a [`QueryPlan`] against a [`BTreePageStore`], collecting
/// all projected output rows.
pub fn execute_plan<S: BTreePageStore>(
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

/// Recursively materializes a [`QueryPlan`] into a boxed pull-based [`Operator`] tree.
pub fn build_operator<S: BTreePageStore>(
    plan: &QueryPlan,
    store: &mut S,
    params: &[Value],
) -> Result<Box<dyn Operator>, SqlError> {
    match plan {
        QueryPlan::EmptyRow => Ok(Box::new(EmptyRowOp::new())),
        QueryPlan::TableScan { table } => Ok(Box::new(TableScanOp::new(store, table)?)),
        QueryPlan::RowidLookup { table, rowid_expr } => {
            Ok(Box::new(RowidLookupOp::new(store, table, rowid_expr, params)?))
        }
        QueryPlan::Filter { input, predicate } => {
            let child = build_operator(input, store, params)?;
            Ok(Box::new(FilterOp::new(
                child,
                predicate.clone(),
                params.to_vec(),
            )))
        }
        QueryPlan::Sort { input, order_by } => {
            let child = build_operator(input, store, params)?;
            Ok(Box::new(SortOp::new(
                child,
                order_by.clone(),
                params.to_vec(),
            )))
        }
        QueryPlan::Project { input, projections } => {
            let child = build_operator(input, store, params)?;
            Ok(Box::new(ProjectOp::new(
                child,
                projections.clone(),
                params.to_vec(),
            )))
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
            Ok(Box::new(LimitOp::new(
                child,
                limit.as_ref(),
                offset.as_ref(),
                params,
            )?))
        }
    }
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
