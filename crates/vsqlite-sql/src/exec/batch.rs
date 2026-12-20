//! Mini-batch (`RowBatch`) hot-path execution engine (default 128 rows/batch).
//!
//! Reduces per-row virtual dispatch and intermediate `ExecRow` allocation overhead
//! on table scans, filter pipelines, and scalar/hash aggregations while preserving
//! bit-for-bit equivalence with the pull-based row-by-row [`Operator`] pipeline.

use std::collections::HashMap;
use std::vec::IntoIter;

use vsqlite_core::{scan_table, BTreePageStore, KeyBound, PageNo};

use crate::binder::{BoundAggregate, BoundExpr, BoundOrderBy, BoundProjection, BoundTable};
use crate::exec::agg::AggAccumulator;
use crate::exec::filter::FilterOp;
use crate::exec::limit::LimitOp;
use crate::exec::project::{DistinctOp, ProjectOp};
use crate::exec::sort::SortOp;
use crate::exec::{
    decode_table_row, resolve_aggregate_subqueries, resolve_subqueries_in_expr, ExecRow, Operator,
};
use crate::expr::{eval_expr, RowContext};
use crate::plan::QueryPlan;
use crate::value::{TriBool, Value, ValueKey};
use crate::SqlError;

/// Default mini-batch size (within the 64–256 row L1-cache-friendly sweet spot).
pub const DEFAULT_BATCH_SIZE: usize = 128;

/// A horizontal mini-batch of decoded rows with an optional selection vector.
#[derive(Debug, Clone)]
pub struct RowBatch {
    pub rowids: Vec<Option<i64>>,
    pub rows: Vec<Vec<Value>>,
    /// Active row indices into `rows`/`rowids`, or `None` when all rows `0..rows.len()` are active.
    pub selection: Option<Vec<usize>>,
}

impl RowBatch {
    /// Returns the number of active rows in this batch.
    pub fn active_len(&self) -> usize {
        match &self.selection {
            Some(sel) => sel.len(),
            None => self.rows.len(),
        }
    }

    /// Returns `true` if no active rows remain in this batch.
    pub fn is_empty(&self) -> bool {
        self.active_len() == 0
    }
}

/// Pull-based mini-batch operator trait yielding up to `batch_size` rows per call.
pub trait BatchOperator {
    fn next_batch(&mut self, batch_size: usize) -> Result<Option<RowBatch>, SqlError>;
}

/// Batched full table B+Tree scan decoding up to `batch_size` records per batch.
pub struct BatchTableScanOp {
    table: BoundTable,
    raw_rows: Vec<(i64, Vec<u8>)>,
    cursor: usize,
}

impl BatchTableScanOp {
    pub fn new<S: BTreePageStore>(store: &mut S, table: &BoundTable) -> Result<Self, SqlError> {
        let root = PageNo::new(table.rootpage)
            .map_err(|e| SqlError::Corrupt(format!("invalid rootpage {}: {e:?}", table.rootpage)))?;
        let raw_rows = scan_table(store, root, KeyBound::Unbounded, KeyBound::Unbounded)?;
        Ok(Self {
            table: table.clone(),
            raw_rows,
            cursor: 0,
        })
    }
}

impl BatchOperator for BatchTableScanOp {
    fn next_batch(&mut self, batch_size: usize) -> Result<Option<RowBatch>, SqlError> {
        if self.cursor >= self.raw_rows.len() {
            return Ok(None);
        }
        let step = batch_size.max(1);
        let end = (self.cursor + step).min(self.raw_rows.len());
        let count = end - self.cursor;
        let mut rowids = Vec::with_capacity(count);
        let mut rows = Vec::with_capacity(count);
        for (rowid, payload) in &self.raw_rows[self.cursor..end] {
            rowids.push(Some(*rowid));
            rows.push(decode_table_row(&self.table, *rowid, payload)?);
        }
        self.cursor = end;
        Ok(Some(RowBatch {
            rowids,
            rows,
            selection: None,
        }))
    }
}

/// Batched predicate filter populating a compact selection vector without cloning rows.
pub struct BatchFilterOp {
    input: Box<dyn BatchOperator>,
    predicate: BoundExpr,
    params: Vec<Value>,
}

impl BatchFilterOp {
    pub fn new(input: Box<dyn BatchOperator>, predicate: BoundExpr, params: Vec<Value>) -> Self {
        Self {
            input,
            predicate,
            params,
        }
    }
}

impl BatchOperator for BatchFilterOp {
    fn next_batch(&mut self, batch_size: usize) -> Result<Option<RowBatch>, SqlError> {
        while let Some(mut batch) = self.input.next_batch(batch_size)? {
            let mut next_sel = Vec::with_capacity(batch.active_len());
            match &batch.selection {
                None => {
                    for idx in 0..batch.rows.len() {
                        let ctx = RowContext::single(
                            batch.rowids[idx],
                            &batch.rows[idx],
                            &self.params,
                        );
                        let val = eval_expr(&self.predicate, &ctx)?;
                        if TriBool::from_value(&val).is_true() {
                            next_sel.push(idx);
                        }
                    }
                }
                Some(prev_sel) => {
                    for &idx in prev_sel {
                        let ctx = RowContext::single(
                            batch.rowids[idx],
                            &batch.rows[idx],
                            &self.params,
                        );
                        let val = eval_expr(&self.predicate, &ctx)?;
                        if TriBool::from_value(&val).is_true() {
                            next_sel.push(idx);
                        }
                    }
                }
            }
            if !next_sel.is_empty() {
                batch.selection = Some(next_sel);
                return Ok(Some(batch));
            }
        }
        Ok(None)
    }
}

/// Adapter that exposes a [`BatchOperator`] as a pull-based row [`Operator`].
pub struct BatchToRowAdapter {
    input: Box<dyn BatchOperator>,
    batch_size: usize,
    buffered: IntoIter<ExecRow>,
}

impl BatchToRowAdapter {
    pub fn new(input: Box<dyn BatchOperator>, batch_size: usize) -> Self {
        Self {
            input,
            batch_size: batch_size.max(1),
            buffered: Vec::new().into_iter(),
        }
    }
}

impl Operator for BatchToRowAdapter {
    fn next(&mut self) -> Result<Option<ExecRow>, SqlError> {
        loop {
            if let Some(row) = self.buffered.next() {
                return Ok(Some(row));
            }
            let Some(batch) = self.input.next_batch(self.batch_size)? else {
                return Ok(None);
            };
            let mut out = Vec::with_capacity(batch.active_len());
            match batch.selection {
                None => {
                    for (rowid, values) in batch.rowids.into_iter().zip(batch.rows) {
                        out.push(ExecRow {
                            rowid,
                            table_rowids: Vec::new(),
                            values,
                        });
                    }
                }
                Some(sel) => {
                    for idx in sel {
                        out.push(ExecRow {
                            rowid: batch.rowids[idx],
                            table_rowids: Vec::new(),
                            values: batch.rows[idx].clone(),
                        });
                    }
                }
            }
            self.buffered = out.into_iter();
        }
    }
}

/// Batched ungrouped scalar aggregate operator consuming [`RowBatch`]es directly.
pub struct BatchStreamAggregateOp {
    emitted: bool,
    row: Option<ExecRow>,
}

impl BatchStreamAggregateOp {
    pub fn new(
        mut input: Box<dyn BatchOperator>,
        aggregate: BoundAggregate,
        params: Vec<Value>,
        batch_size: usize,
    ) -> Result<Self, SqlError> {
        let mut accs: Vec<AggAccumulator> = aggregate
            .aggregates
            .iter()
            .map(AggAccumulator::new)
            .collect();
        let mut rep_rowid: Option<i64> = None;
        let mut rep_values: Option<Vec<Value>> = None;

        while let Some(batch) = input.next_batch(batch_size)? {
            match &batch.selection {
                None => {
                    for idx in 0..batch.rows.len() {
                        let ctx = RowContext::single(batch.rowids[idx], &batch.rows[idx], &params);
                        for (acc, call) in accs.iter_mut().zip(&aggregate.aggregates) {
                            acc.step(call, &ctx)?;
                        }
                        if rep_values.is_none() {
                            rep_rowid = batch.rowids[idx];
                            rep_values = Some(batch.rows[idx].clone());
                        }
                    }
                }
                Some(sel) => {
                    for &idx in sel {
                        let ctx = RowContext::single(batch.rowids[idx], &batch.rows[idx], &params);
                        for (acc, call) in accs.iter_mut().zip(&aggregate.aggregates) {
                            acc.step(call, &ctx)?;
                        }
                        if rep_values.is_none() {
                            rep_rowid = batch.rowids[idx];
                            rep_values = Some(batch.rows[idx].clone());
                        }
                    }
                }
            }
        }

        let mut out_values = rep_values
            .unwrap_or_else(|| vec![Value::Null; aggregate.input_col_count]);
        if out_values.len() < aggregate.input_col_count {
            out_values.resize(aggregate.input_col_count, Value::Null);
        }
        for acc in &accs {
            out_values.push(acc.finalize());
        }

        Ok(Self {
            emitted: false,
            row: Some(ExecRow {
                rowid: rep_rowid,
                table_rowids: Vec::new(),
                values: out_values,
            }),
        })
    }
}

impl Operator for BatchStreamAggregateOp {
    fn next(&mut self) -> Result<Option<ExecRow>, SqlError> {
        if self.emitted {
            return Ok(None);
        }
        self.emitted = true;
        Ok(self.row.take())
    }
}

struct BatchGroupEntry {
    rowid: Option<i64>,
    rep_values: Vec<Value>,
    accs: Vec<AggAccumulator>,
}

/// Batched hash-grouped aggregate operator consuming [`RowBatch`]es directly.
pub struct BatchHashAggregateOp {
    rows: IntoIter<ExecRow>,
}

impl BatchHashAggregateOp {
    pub fn new(
        mut input: Box<dyn BatchOperator>,
        aggregate: BoundAggregate,
        params: Vec<Value>,
        batch_size: usize,
    ) -> Result<Self, SqlError> {
        let mut group_index: HashMap<Vec<ValueKey>, usize> = HashMap::new();
        let mut groups: Vec<BatchGroupEntry> = Vec::new();

        while let Some(batch) = input.next_batch(batch_size)? {
            let mut process_row = |idx: usize| -> Result<(), SqlError> {
                let ctx = RowContext::single(batch.rowids[idx], &batch.rows[idx], &params);
                let mut key = Vec::with_capacity(aggregate.group_by.len());
                for gb in &aggregate.group_by {
                    let v = eval_expr(gb, &ctx)?;
                    key.push(ValueKey::from_value(&v));
                }
                let entry_idx = if let Some(&existing) = group_index.get(&key) {
                    existing
                } else {
                    let next_idx = groups.len();
                    group_index.insert(key, next_idx);
                    let accs = aggregate
                        .aggregates
                        .iter()
                        .map(AggAccumulator::new)
                        .collect();
                    groups.push(BatchGroupEntry {
                        rowid: batch.rowids[idx],
                        rep_values: batch.rows[idx].clone(),
                        accs,
                    });
                    next_idx
                };
                let entry = &mut groups[entry_idx];
                for (acc, call) in entry.accs.iter_mut().zip(&aggregate.aggregates) {
                    acc.step(call, &ctx)?;
                }
                Ok(())
            };

            match &batch.selection {
                None => {
                    for idx in 0..batch.rows.len() {
                        process_row(idx)?;
                    }
                }
                Some(sel) => {
                    for &idx in sel {
                        process_row(idx)?;
                    }
                }
            }
        }

        let mut out_rows = Vec::with_capacity(groups.len());
        for mut g in groups {
            if g.rep_values.len() < aggregate.input_col_count {
                g.rep_values.resize(aggregate.input_col_count, Value::Null);
            }
            for acc in &g.accs {
                g.rep_values.push(acc.finalize());
            }
            out_rows.push(ExecRow {
                rowid: g.rowid,
                table_rowids: Vec::new(),
                values: g.rep_values,
            });
        }

        Ok(Self {
            rows: out_rows.into_iter(),
        })
    }
}

impl Operator for BatchHashAggregateOp {
    fn next(&mut self) -> Result<Option<ExecRow>, SqlError> {
        Ok(self.rows.next())
    }
}

/// Returns `true` if `plan` is a batch-eligible scan / filter subtree.
fn is_batch_source(plan: &QueryPlan) -> bool {
    match plan {
        QueryPlan::TableScan { .. } => true,
        QueryPlan::Filter { input, .. } => is_batch_source(input),
        _ => false,
    }
}

/// Returns `true` if `plan` can utilize the mini-batch hot path.
pub fn is_batch_eligible(plan: &QueryPlan) -> bool {
    match plan {
        QueryPlan::TableScan { .. } => true,
        QueryPlan::Filter { input, .. } => is_batch_eligible(input),
        QueryPlan::StreamAggregate { input, .. } | QueryPlan::HashAggregate { input, .. } => {
            is_batch_source(input)
        }
        QueryPlan::Sort { input, .. }
        | QueryPlan::Project { input, .. }
        | QueryPlan::Distinct { input }
        | QueryPlan::Limit { input, .. } => is_batch_eligible(input),
        _ => false,
    }
}

fn build_batch_source<S: BTreePageStore>(
    plan: &QueryPlan,
    store: &mut S,
    params: &[Value],
) -> Result<Box<dyn BatchOperator>, SqlError> {
    match plan {
        QueryPlan::TableScan { table } => Ok(Box::new(BatchTableScanOp::new(store, table)?)),
        QueryPlan::Filter { input, predicate } => {
            let child = build_batch_source(input, store, params)?;
            let resolved = resolve_subqueries_in_expr(predicate, store, params)?;
            Ok(Box::new(BatchFilterOp::new(child, resolved, params.to_vec())))
        }
        _ => Err(SqlError::Exec(
            "non-batchable plan reached build_batch_source".into(),
        )),
    }
}

/// Builds a mini-batch-accelerated [`Operator`] tree for an eligible [`QueryPlan`].
pub fn build_batched_operator<S: BTreePageStore>(
    plan: &QueryPlan,
    store: &mut S,
    params: &[Value],
    batch_size: usize,
) -> Result<Box<dyn Operator>, SqlError> {
    let bsz = batch_size.max(1);
    match plan {
        QueryPlan::TableScan { .. } => {
            let src = build_batch_source(plan, store, params)?;
            Ok(Box::new(BatchToRowAdapter::new(src, bsz)))
        }
        QueryPlan::Filter { input, predicate } => {
            if is_batch_source(plan) {
                let src = build_batch_source(plan, store, params)?;
                Ok(Box::new(BatchToRowAdapter::new(src, bsz)))
            } else {
                // Post-aggregate HAVING filter
                let child = build_batched_operator(input, store, params, bsz)?;
                let resolved = resolve_subqueries_in_expr(predicate, store, params)?;
                Ok(Box::new(FilterOp::new(child, resolved, params.to_vec())))
            }
        }
        QueryPlan::StreamAggregate { input, aggregate } => {
            let src = build_batch_source(input, store, params)?;
            let res_agg = resolve_aggregate_subqueries(aggregate, store, params)?;
            Ok(Box::new(BatchStreamAggregateOp::new(
                src,
                res_agg,
                params.to_vec(),
                bsz,
            )?))
        }
        QueryPlan::HashAggregate { input, aggregate } => {
            let src = build_batch_source(input, store, params)?;
            let res_agg = resolve_aggregate_subqueries(aggregate, store, params)?;
            Ok(Box::new(BatchHashAggregateOp::new(
                src,
                res_agg,
                params.to_vec(),
                bsz,
            )?))
        }
        QueryPlan::Sort { input, order_by } => {
            let child = build_batched_operator(input, store, params, bsz)?;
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
            let child = build_batched_operator(input, store, params, bsz)?;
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
            let child = build_batched_operator(input, store, params, bsz)?;
            Ok(Box::new(DistinctOp::new(child)))
        }
        QueryPlan::Limit {
            input,
            limit,
            offset,
        } => {
            let child = build_batched_operator(input, store, params, bsz)?;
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
        _ => crate::exec::build_operator(plan, store, params),
    }
}
