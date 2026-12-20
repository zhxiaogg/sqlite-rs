//! Logical/physical pull-based relational query plan builder for `vsqlite-sql`.
//!
//! Includes rule-based index selection (`RowidLookup`, `IndexScan`, `IndexRangeScan` +
//! `BookmarkLookup`), join planning (`HashJoin` for equi-joins, `NestedLoopJoin` fallback),
//! derived-table subqueries, and `EXPLAIN QUERY PLAN` formatting.

use crate::ast::{BinaryOp, CompoundOp, JoinKind};
use crate::binder::{
    BoundAggregate, BoundExpr, BoundIndex, BoundOrderBy, BoundProjection, BoundSelect, BoundTable,
    BoundTableSource, ColumnTarget,
};
use crate::value::Value;

/// One-sided bound on a single indexed column for [`QueryPlan::IndexRangeScan`].
#[derive(Debug, Clone, PartialEq)]
pub struct IndexColumnBound {
    pub expr: BoundExpr,
    pub inclusive: bool,
}

/// Pull-based relational operator plan tree for `SELECT` queries.
#[derive(Debug, Clone, PartialEq)]
pub enum QueryPlan {
    /// Yields a single empty row (for `SELECT` without a `FROM` clause).
    EmptyRow,
    /// Full ascending B-tree table scan (`scan_table`).
    TableScan { table: BoundTable },
    /// Direct point lookup by `rowid` / `INTEGER PRIMARY KEY` (`lookup_table`).
    RowidLookup {
        table: BoundTable,
        rowid_expr: BoundExpr,
    },
    /// Full ascending scan of a secondary index B-tree, yielding rowids.
    IndexScan {
        table: BoundTable,
        index: BoundIndex,
    },
    /// Range / point scan of a secondary index B-tree using leading equality
    /// predicates and/or an optional range bound on the next leading column.
    IndexRangeScan {
        table: BoundTable,
        index: BoundIndex,
        /// Equality expressions for leading index columns `0..eq_prefix.len()`.
        eq_prefix: Vec<BoundExpr>,
        /// Optional lower bound on column `eq_prefix.len()`.
        lower: Option<IndexColumnBound>,
        /// Optional upper bound on column `eq_prefix.len()`.
        upper: Option<IndexColumnBound>,
    },
    /// Fetches full table rows from the Table B+Tree by `rowid` yielded by an
    /// `IndexScan` or `IndexRangeScan`.
    BookmarkLookup {
        input: Box<QueryPlan>,
        table: BoundTable,
    },
    /// Derived-table subquery scan (`FROM (SELECT ...) AS alias`).
    SubqueryScan { plan: Box<QueryPlan> },
    /// Nested-loop join (`INNER`, `LEFT`, `CROSS`, or non-equi `ON`).
    NestedLoopJoin {
        left: Box<QueryPlan>,
        right: Box<QueryPlan>,
        kind: JoinKind,
        on: Option<BoundExpr>,
        right_col_count: usize,
    },
    /// Equi-join executed via an in-memory hash table on the right child.
    HashJoin {
        left: Box<QueryPlan>,
        right: Box<QueryPlan>,
        kind: JoinKind,
        left_keys: Vec<BoundExpr>,
        right_keys: Vec<BoundExpr>,
        residual_on: Option<BoundExpr>,
        right_col_count: usize,
    },
    /// Filters rows where `predicate` evaluates to SQLite `TRUE`.
    Filter {
        input: Box<QueryPlan>,
        predicate: BoundExpr,
    },
    /// Ungrouped scalar aggregate (`group_by` is empty); always emits 1 row even on empty input.
    StreamAggregate {
        input: Box<QueryPlan>,
        aggregate: BoundAggregate,
    },
    /// Hash-based grouped aggregate (`GROUP BY`); emits 0 rows on empty input.
    HashAggregate {
        input: Box<QueryPlan>,
        aggregate: BoundAggregate,
    },
    /// Compound set operation (`UNION`, `UNION ALL`, `INTERSECT`, `EXCEPT`).
    Compound {
        left: Box<QueryPlan>,
        op: CompoundOp,
        right: Box<QueryPlan>,
    },
    /// Materializes and sorts rows according to `order_by` keys.
    Sort {
        input: Box<QueryPlan>,
        order_by: Vec<BoundOrderBy>,
    },
    /// Evaluates the `SELECT` projection list.
    Project {
        input: Box<QueryPlan>,
        projections: Vec<BoundProjection>,
    },
    /// Deduplicates identical output rows while preserving order (`SELECT DISTINCT`).
    Distinct { input: Box<QueryPlan> },
    /// Applies `LIMIT` and `OFFSET`.
    Limit {
        input: Box<QueryPlan>,
        limit: Option<BoundExpr>,
        offset: Option<BoundExpr>,
    },
}

/// Builds a [`QueryPlan`] from a [`BoundSelect`], applying rule-based index
/// selection (`RowidLookup` > `IndexRangeScan`+`BookmarkLookup` > `TableScan`)
/// and equi-join detection (`HashJoin` > `NestedLoopJoin`).
pub fn plan_select(select: &BoundSelect) -> QueryPlan {
    if !select.compound.is_empty() {
        let mut left_core = select.clone();
        left_core.compound.clear();
        left_core.order_by.clear();
        left_core.limit = None;
        left_core.offset = None;
        let mut plan = plan_select_single(&left_core);
        for branch in &select.compound {
            let right_plan = plan_select(&branch.select);
            plan = QueryPlan::Compound {
                left: Box::new(plan),
                op: branch.op,
                right: Box::new(right_plan),
            };
        }
        if !select.order_by.is_empty() {
            plan = QueryPlan::Sort {
                input: Box::new(plan),
                order_by: select.order_by.clone(),
            };
        }
        if select.limit.is_some() || select.offset.is_some() {
            plan = QueryPlan::Limit {
                input: Box::new(plan),
                limit: select.limit.clone(),
                offset: select.offset.clone(),
            };
        }
        return plan;
    }

    plan_select_single(select)
}

fn plan_select_single(select: &BoundSelect) -> QueryPlan {
    let mut remaining_filter = select.where_clause.clone();

    let mut plan = match &select.from {
        None => QueryPlan::EmptyRow,
        Some(from) => {
            if let Some(table) = from.single_table() {
                if let Some(ref pred) = select.where_clause {
                    if let Some((rowid_expr, residual)) = extract_rowid_eq(pred) {
                        remaining_filter = residual;
                        QueryPlan::RowidLookup {
                            table: table.clone(),
                            rowid_expr,
                        }
                    } else if let Some(idx_plan) = select_best_index_plan(table, pred) {
                        // Keep full `where_clause` as residual filter above BookmarkLookup
                        // to preserve exact SQLite3 3VL and affinity semantics.
                        idx_plan
                    } else {
                        QueryPlan::TableScan {
                            table: table.clone(),
                        }
                    }
                } else {
                    QueryPlan::TableScan {
                        table: table.clone(),
                    }
                }
            } else {
                let mut left_plan = plan_table_source(&from.base);
                let mut left_col_count = from.base.col_count();

                for (idx, join) in from.joins.iter().enumerate() {
                    let left_table_count = idx + 1;
                    let right_plan = plan_table_source(&join.source);
                    let right_col_count = join.source.col_count();

                    left_plan = plan_join(
                        left_plan,
                        right_plan,
                        join.kind,
                        join.on.as_ref(),
                        left_col_count,
                        left_table_count,
                        right_col_count,
                    );
                    left_col_count += right_col_count;
                }
                left_plan
            }
        }
    };

    if let Some(predicate) = remaining_filter {
        plan = QueryPlan::Filter {
            input: Box::new(plan),
            predicate,
        };
    }

    if let Some(ref agg) = select.aggregate {
        if agg.group_by.is_empty() {
            plan = QueryPlan::StreamAggregate {
                input: Box::new(plan),
                aggregate: agg.clone(),
            };
        } else {
            plan = QueryPlan::HashAggregate {
                input: Box::new(plan),
                aggregate: agg.clone(),
            };
        }
    }

    if let Some(ref having) = select.having {
        plan = QueryPlan::Filter {
            input: Box::new(plan),
            predicate: having.clone(),
        };
    }

    if !select.order_by.is_empty() {
        plan = QueryPlan::Sort {
            input: Box::new(plan),
            order_by: select.order_by.clone(),
        };
    }

    plan = QueryPlan::Project {
        input: Box::new(plan),
        projections: select.projections.clone(),
    };

    if select.distinct {
        plan = QueryPlan::Distinct {
            input: Box::new(plan),
        };
    }

    if select.limit.is_some() || select.offset.is_some() {
        plan = QueryPlan::Limit {
            input: Box::new(plan),
            limit: select.limit.clone(),
            offset: select.offset.clone(),
        };
    }

    plan
}

fn plan_table_source(src: &BoundTableSource) -> QueryPlan {
    match src {
        BoundTableSource::Table(table) => QueryPlan::TableScan {
            table: table.clone(),
        },
        BoundTableSource::Subquery { query, .. } => QueryPlan::SubqueryScan {
            plan: Box::new(plan_select(query)),
        },
    }
}

fn plan_join(
    left: QueryPlan,
    right: QueryPlan,
    kind: JoinKind,
    on: Option<&BoundExpr>,
    left_col_count: usize,
    left_table_count: usize,
    right_col_count: usize,
) -> QueryPlan {
    if matches!(kind, JoinKind::Inner | JoinKind::Left) {
        if let Some(on_expr) = on {
            let (left_keys, right_keys, residual_on) =
                extract_equijoin_keys(on_expr, left_col_count, left_table_count);
            if !left_keys.is_empty() {
                return QueryPlan::HashJoin {
                    left: Box::new(left),
                    right: Box::new(right),
                    kind,
                    left_keys,
                    right_keys,
                    residual_on,
                    right_col_count,
                };
            }
        }
    }

    QueryPlan::NestedLoopJoin {
        left: Box::new(left),
        right: Box::new(right),
        kind,
        on: on.cloned(),
        right_col_count,
    }
}

/// Splits an `ON` expression into equi-join `(left_keys, right_keys)` and any
/// non-equi `residual_on` conjuncts. Right-side column references in `right_keys`
/// are shifted down by `left_col_count` (and `left_table_count`) so they can be
/// evaluated directly against right-child rows.
fn extract_equijoin_keys(
    on_expr: &BoundExpr,
    left_col_count: usize,
    left_table_count: usize,
) -> (Vec<BoundExpr>, Vec<BoundExpr>, Option<BoundExpr>) {
    let mut conjuncts = Vec::new();
    flatten_and(on_expr, &mut conjuncts);

    let mut left_keys = Vec::new();
    let mut right_keys = Vec::new();
    let mut residuals = Vec::new();

    for c in conjuncts {
        if let BoundExpr::BinaryOp {
            left,
            op: BinaryOp::Eq,
            right,
        } = c
        {
            if expr_only_left(left, left_col_count, left_table_count)
                && expr_only_right(right, left_col_count, left_table_count)
            {
                left_keys.push((**left).clone());
                right_keys.push(shift_expr_slots(right, left_col_count, left_table_count));
                continue;
            }
            if expr_only_right(left, left_col_count, left_table_count)
                && expr_only_left(right, left_col_count, left_table_count)
            {
                left_keys.push((**right).clone());
                right_keys.push(shift_expr_slots(left, left_col_count, left_table_count));
                continue;
            }
        }
        residuals.push(c.clone());
    }

    let residual_on = combine_and(residuals);
    (left_keys, right_keys, residual_on)
}

fn expr_only_left(expr: &BoundExpr, left_col_count: usize, left_table_count: usize) -> bool {
    let mut saw_col = false;
    let ok = visit_targets(expr, &mut |t| {
        saw_col = true;
        match *t {
            ColumnTarget::Slot(i) => i < left_col_count,
            ColumnTarget::Rowid => true,
            ColumnTarget::TableRowid(ti) => ti < left_table_count,
        }
    });
    ok && saw_col
}

fn expr_only_right(expr: &BoundExpr, left_col_count: usize, left_table_count: usize) -> bool {
    let mut saw_col = false;
    let ok = visit_targets(expr, &mut |t| {
        saw_col = true;
        match *t {
            ColumnTarget::Slot(i) => i >= left_col_count,
            ColumnTarget::Rowid => false,
            ColumnTarget::TableRowid(ti) => ti >= left_table_count,
        }
    });
    ok && saw_col
}

fn visit_targets<F: FnMut(&ColumnTarget) -> bool>(expr: &BoundExpr, f: &mut F) -> bool {
    match expr {
        BoundExpr::Literal(_) | BoundExpr::Param(_) => true,
        BoundExpr::Column(t) => f(t),
        BoundExpr::UnaryOp { expr, .. }
        | BoundExpr::IsNull { expr, .. }
        | BoundExpr::Cast { expr, .. }
        | BoundExpr::AffinityCoerce { expr, .. } => visit_targets(expr, f),
        BoundExpr::BinaryOp { left, right, .. } => {
            visit_targets(left, f) && visit_targets(right, f)
        }
        BoundExpr::Between {
            expr, low, high, ..
        } => visit_targets(expr, f) && visit_targets(low, f) && visit_targets(high, f),
        BoundExpr::InList { expr, list, .. } => {
            visit_targets(expr, f) && list.iter().all(|e| visit_targets(e, f))
        }
        BoundExpr::InSubquery { expr, .. } => visit_targets(expr, f),
        BoundExpr::ScalarSubquery(_) | BoundExpr::Exists { .. } => true,
        BoundExpr::Like {
            expr,
            pattern,
            escape,
            ..
        } => {
            visit_targets(expr, f)
                && visit_targets(pattern, f)
                && escape.as_deref().is_none_or(|e| visit_targets(e, f))
        }
        BoundExpr::Glob { expr, pattern, .. } => visit_targets(expr, f) && visit_targets(pattern, f),
        BoundExpr::Case {
            operand,
            when_clauses,
            else_clause,
        } => {
            operand.as_deref().is_none_or(|e| visit_targets(e, f))
                && when_clauses
                    .iter()
                    .all(|(w, t)| visit_targets(w, f) && visit_targets(t, f))
                && else_clause.as_deref().is_none_or(|e| visit_targets(e, f))
        }
        BoundExpr::FunctionCall { args, .. } => args.iter().all(|e| visit_targets(e, f)),
    }
}

fn shift_expr_slots(
    expr: &BoundExpr,
    slot_shift: usize,
    table_shift: usize,
) -> BoundExpr {
    match expr {
        BoundExpr::Literal(v) => BoundExpr::Literal(v.clone()),
        BoundExpr::Param(i) => BoundExpr::Param(*i),
        BoundExpr::Column(t) => BoundExpr::Column(match *t {
            ColumnTarget::Slot(i) => ColumnTarget::Slot(i.saturating_sub(slot_shift)),
            ColumnTarget::Rowid => ColumnTarget::Rowid,
            ColumnTarget::TableRowid(ti) => {
                ColumnTarget::TableRowid(ti.saturating_sub(table_shift))
            }
        }),
        BoundExpr::UnaryOp { op, expr } => BoundExpr::UnaryOp {
            op: *op,
            expr: Box::new(shift_expr_slots(expr, slot_shift, table_shift)),
        },
        BoundExpr::BinaryOp { left, op, right } => BoundExpr::BinaryOp {
            left: Box::new(shift_expr_slots(left, slot_shift, table_shift)),
            op: *op,
            right: Box::new(shift_expr_slots(right, slot_shift, table_shift)),
        },
        BoundExpr::IsNull { expr, negated } => BoundExpr::IsNull {
            expr: Box::new(shift_expr_slots(expr, slot_shift, table_shift)),
            negated: *negated,
        },
        BoundExpr::Between {
            expr,
            low,
            high,
            negated,
        } => BoundExpr::Between {
            expr: Box::new(shift_expr_slots(expr, slot_shift, table_shift)),
            low: Box::new(shift_expr_slots(low, slot_shift, table_shift)),
            high: Box::new(shift_expr_slots(high, slot_shift, table_shift)),
            negated: *negated,
        },
        BoundExpr::InList {
            expr,
            list,
            negated,
        } => BoundExpr::InList {
            expr: Box::new(shift_expr_slots(expr, slot_shift, table_shift)),
            list: list
                .iter()
                .map(|e| shift_expr_slots(e, slot_shift, table_shift))
                .collect(),
            negated: *negated,
        },
        BoundExpr::InSubquery {
            expr,
            subquery,
            negated,
        } => BoundExpr::InSubquery {
            expr: Box::new(shift_expr_slots(expr, slot_shift, table_shift)),
            subquery: subquery.clone(),
            negated: *negated,
        },
        BoundExpr::ScalarSubquery(s) => BoundExpr::ScalarSubquery(s.clone()),
        BoundExpr::Exists { subquery, negated } => BoundExpr::Exists {
            subquery: subquery.clone(),
            negated: *negated,
        },
        BoundExpr::Like {
            expr,
            pattern,
            escape,
            negated,
        } => BoundExpr::Like {
            expr: Box::new(shift_expr_slots(expr, slot_shift, table_shift)),
            pattern: Box::new(shift_expr_slots(pattern, slot_shift, table_shift)),
            escape: escape
                .as_ref()
                .map(|e| Box::new(shift_expr_slots(e, slot_shift, table_shift))),
            negated: *negated,
        },
        BoundExpr::Glob {
            expr,
            pattern,
            negated,
        } => BoundExpr::Glob {
            expr: Box::new(shift_expr_slots(expr, slot_shift, table_shift)),
            pattern: Box::new(shift_expr_slots(pattern, slot_shift, table_shift)),
            negated: *negated,
        },
        BoundExpr::Case {
            operand,
            when_clauses,
            else_clause,
        } => BoundExpr::Case {
            operand: operand
                .as_ref()
                .map(|e| Box::new(shift_expr_slots(e, slot_shift, table_shift))),
            when_clauses: when_clauses
                .iter()
                .map(|(w, t)| {
                    (
                        shift_expr_slots(w, slot_shift, table_shift),
                        shift_expr_slots(t, slot_shift, table_shift),
                    )
                })
                .collect(),
            else_clause: else_clause
                .as_ref()
                .map(|e| Box::new(shift_expr_slots(e, slot_shift, table_shift))),
        },
        BoundExpr::Cast {
            expr,
            affinity,
            target_type,
        } => BoundExpr::Cast {
            expr: Box::new(shift_expr_slots(expr, slot_shift, table_shift)),
            affinity: *affinity,
            target_type: target_type.clone(),
        },
        BoundExpr::AffinityCoerce { expr, affinity } => BoundExpr::AffinityCoerce {
            expr: Box::new(shift_expr_slots(expr, slot_shift, table_shift)),
            affinity: *affinity,
        },
        BoundExpr::FunctionCall {
            name,
            args,
            is_wildcard,
            distinct,
        } => BoundExpr::FunctionCall {
            name: name.clone(),
            args: args
                .iter()
                .map(|e| shift_expr_slots(e, slot_shift, table_shift))
                .collect(),
            is_wildcard: *is_wildcard,
            distinct: *distinct,
        },
    }
}

/// Rule-based index selector: evaluates all secondary indexes on `table` against
/// top-level `AND` conjuncts of `pred` and selects the highest-scoring
/// `IndexRangeScan` wrapped in `BookmarkLookup`.
fn select_best_index_plan(table: &BoundTable, pred: &BoundExpr) -> Option<QueryPlan> {
    if table.indexes.is_empty() {
        return None;
    }

    let mut conjuncts = Vec::new();
    flatten_and(pred, &mut conjuncts);

    let mut best_score = 0usize;
    let mut best_plan: Option<QueryPlan> = None;

    for idx in &table.indexes {
        if idx.columns.is_empty() {
            continue;
        }
        let mut eq_prefix = Vec::new();
        let mut lower: Option<IndexColumnBound> = None;
        let mut upper: Option<IndexColumnBound> = None;

        for idx_col in &idx.columns {
            let target = index_col_target(table, idx_col.col_index);
            if let Some(eq_val) = find_col_equality(&conjuncts, &target) {
                eq_prefix.push(eq_val);
            } else {
                let (lo, hi) = find_col_range(&conjuncts, &target);
                lower = lo;
                upper = hi;
                break;
            }
        }

        if eq_prefix.is_empty() && lower.is_none() && upper.is_none() {
            continue;
        }

        // Scoring: equality columns weigh most, unique full match gets a bonus, then range bounds.
        let mut score = eq_prefix.len() * 10;
        if idx.unique && eq_prefix.len() == idx.columns.len() {
            score += 5;
        }
        if lower.is_some() {
            score += 3;
        }
        if upper.is_some() {
            score += 3;
        }

        if score > best_score {
            best_score = score;
            let scan = QueryPlan::IndexRangeScan {
                table: table.clone(),
                index: idx.clone(),
                eq_prefix,
                lower,
                upper,
            };
            best_plan = Some(QueryPlan::BookmarkLookup {
                input: Box::new(scan),
                table: table.clone(),
            });
        }
    }

    best_plan
}

fn index_col_target(table: &BoundTable, col_index: Option<usize>) -> ColumnTarget {
    match col_index {
        None => ColumnTarget::Rowid,
        Some(idx) => {
            if table.ipk_index == Some(idx) {
                ColumnTarget::Rowid
            } else {
                ColumnTarget::Slot(idx)
            }
        }
    }
}

fn find_col_equality(conjuncts: &[&BoundExpr], target: &ColumnTarget) -> Option<BoundExpr> {
    for c in conjuncts {
        if let BoundExpr::BinaryOp {
            left,
            op: BinaryOp::Eq,
            right,
        } = c
        {
            if matches!(left.as_ref(), BoundExpr::Column(t) if t == target)
                && !expr_references_column(right)
            {
                return Some((**right).clone());
            }
            if matches!(right.as_ref(), BoundExpr::Column(t) if t == target)
                && !expr_references_column(left)
            {
                return Some((**left).clone());
            }
        }
    }
    None
}

fn find_col_range(
    conjuncts: &[&BoundExpr],
    target: &ColumnTarget,
) -> (Option<IndexColumnBound>, Option<IndexColumnBound>) {
    let mut lower: Option<IndexColumnBound> = None;
    let mut upper: Option<IndexColumnBound> = None;

    for c in conjuncts {
        match c {
            BoundExpr::BinaryOp { left, op, right } => {
                if matches!(left.as_ref(), BoundExpr::Column(t) if t == target)
                    && !expr_references_column(right)
                {
                    match op {
                        BinaryOp::Gt => {
                            lower = Some(IndexColumnBound {
                                expr: (**right).clone(),
                                inclusive: false,
                            });
                        }
                        BinaryOp::Ge => {
                            lower = Some(IndexColumnBound {
                                expr: (**right).clone(),
                                inclusive: true,
                            });
                        }
                        BinaryOp::Lt => {
                            upper = Some(IndexColumnBound {
                                expr: (**right).clone(),
                                inclusive: false,
                            });
                        }
                        BinaryOp::Le => {
                            upper = Some(IndexColumnBound {
                                expr: (**right).clone(),
                                inclusive: true,
                            });
                        }
                        _ => {}
                    }
                } else if matches!(right.as_ref(), BoundExpr::Column(t) if t == target)
                    && !expr_references_column(left)
                {
                    match op {
                        BinaryOp::Lt => {
                            lower = Some(IndexColumnBound {
                                expr: (**left).clone(),
                                inclusive: false,
                            });
                        }
                        BinaryOp::Le => {
                            lower = Some(IndexColumnBound {
                                expr: (**left).clone(),
                                inclusive: true,
                            });
                        }
                        BinaryOp::Gt => {
                            upper = Some(IndexColumnBound {
                                expr: (**left).clone(),
                                inclusive: false,
                            });
                        }
                        BinaryOp::Ge => {
                            upper = Some(IndexColumnBound {
                                expr: (**left).clone(),
                                inclusive: true,
                            });
                        }
                        _ => {}
                    }
                }
            }
            BoundExpr::Between {
                expr,
                low,
                high,
                negated: false,
            } if matches!(expr.as_ref(), BoundExpr::Column(t) if t == target)
                && !expr_references_column(low)
                && !expr_references_column(high) =>
            {
                lower = Some(IndexColumnBound {
                    expr: (**low).clone(),
                    inclusive: true,
                });
                upper = Some(IndexColumnBound {
                    expr: (**high).clone(),
                    inclusive: true,
                });
            }
            _ => {}
        }
    }

    (lower, upper)
}

fn flatten_and<'a>(expr: &'a BoundExpr, out: &mut Vec<&'a BoundExpr>) {
    if let BoundExpr::BinaryOp {
        left,
        op: BinaryOp::And,
        right,
    } = expr
    {
        flatten_and(left, out);
        flatten_and(right, out);
    } else {
        out.push(expr);
    }
}

fn combine_and(exprs: Vec<BoundExpr>) -> Option<BoundExpr> {
    let mut iter = exprs.into_iter();
    let first = iter.next()?;
    Some(iter.fold(first, |acc, e| BoundExpr::BinaryOp {
        left: Box::new(acc),
        op: BinaryOp::And,
        right: Box::new(e),
    }))
}

/// Attempts to extract a constant/parameter `rowid = <expr>` lookup from a `WHERE`
/// predicate (including top-level `AND` conjunctions).
fn extract_rowid_eq(expr: &BoundExpr) -> Option<(BoundExpr, Option<BoundExpr>)> {
    if let BoundExpr::BinaryOp { left, op, right } = expr {
        match op {
            BinaryOp::Eq => {
                if matches!(left.as_ref(), BoundExpr::Column(ColumnTarget::Rowid))
                    && !expr_references_column(right)
                {
                    return Some((*right.clone(), None));
                }
                if matches!(right.as_ref(), BoundExpr::Column(ColumnTarget::Rowid))
                    && !expr_references_column(left)
                {
                    return Some((*left.clone(), None));
                }
            }
            BinaryOp::And => {
                if let Some((rowid_expr, left_rem)) = extract_rowid_eq(left) {
                    let residual = match left_rem {
                        Some(rem) => Some(BoundExpr::BinaryOp {
                            left: Box::new(rem),
                            op: BinaryOp::And,
                            right: right.clone(),
                        }),
                        None => Some(*right.clone()),
                    };
                    return Some((rowid_expr, residual));
                }
                if let Some((rowid_expr, right_rem)) = extract_rowid_eq(right) {
                    let residual = match right_rem {
                        Some(rem) => Some(BoundExpr::BinaryOp {
                            left: left.clone(),
                            op: BinaryOp::And,
                            right: Box::new(rem),
                        }),
                        None => Some(*left.clone()),
                    };
                    return Some((rowid_expr, residual));
                }
            }
            _ => {}
        }
    }
    None
}

fn expr_references_column(expr: &BoundExpr) -> bool {
    match expr {
        BoundExpr::Literal(_) | BoundExpr::Param(_) => false,
        BoundExpr::Column(_) => true,
        BoundExpr::UnaryOp { expr, .. }
        | BoundExpr::IsNull { expr, .. }
        | BoundExpr::Cast { expr, .. }
        | BoundExpr::AffinityCoerce { expr, .. } => expr_references_column(expr),
        BoundExpr::BinaryOp { left, right, .. } => {
            expr_references_column(left) || expr_references_column(right)
        }
        BoundExpr::Between {
            expr, low, high, ..
        } => {
            expr_references_column(expr)
                || expr_references_column(low)
                || expr_references_column(high)
        }
        BoundExpr::InList { expr, list, .. } => {
            expr_references_column(expr) || list.iter().any(expr_references_column)
        }
        BoundExpr::InSubquery { expr, .. } => expr_references_column(expr),
        BoundExpr::ScalarSubquery(_) | BoundExpr::Exists { .. } => false,
        BoundExpr::Like {
            expr,
            pattern,
            escape,
            ..
        } => {
            expr_references_column(expr)
                || expr_references_column(pattern)
                || escape.as_deref().is_some_and(expr_references_column)
        }
        BoundExpr::Glob { expr, pattern, .. } => {
            expr_references_column(expr) || expr_references_column(pattern)
        }
        BoundExpr::Case {
            operand,
            when_clauses,
            else_clause,
        } => {
            operand.as_deref().is_some_and(expr_references_column)
                || when_clauses
                    .iter()
                    .any(|(w, t)| expr_references_column(w) || expr_references_column(t))
                || else_clause.as_deref().is_some_and(expr_references_column)
        }
        BoundExpr::FunctionCall { args, .. } => args.iter().any(expr_references_column),
    }
}

/// Formats a [`QueryPlan`] into SQLite3-compatible `EXPLAIN QUERY PLAN` rows
/// (`id`, `parent`, `notused`, `detail`).
pub fn explain_query_plan(plan: &QueryPlan) -> Vec<Vec<Value>> {
    let mut rows = Vec::new();
    let mut next_id = 1i64;
    collect_explain_rows(plan, 0, &mut next_id, &mut rows);
    rows
}

fn push_explain(rows: &mut Vec<Vec<Value>>, id: i64, parent: i64, detail: String) {
    rows.push(vec![
        Value::Integer(id),
        Value::Integer(parent),
        Value::Integer(0),
        Value::Text(detail),
    ]);
}

fn collect_explain_rows(
    plan: &QueryPlan,
    parent: i64,
    next_id: &mut i64,
    rows: &mut Vec<Vec<Value>>,
) {
    match plan {
        QueryPlan::EmptyRow => {
            let id = *next_id;
            *next_id += 1;
            push_explain(rows, id, parent, "SCAN CONSTANT ROW".into());
        }
        QueryPlan::TableScan { table } => {
            let id = *next_id;
            *next_id += 1;
            push_explain(rows, id, parent, format!("SCAN {}", table.name));
        }
        QueryPlan::RowidLookup { table, .. } => {
            let id = *next_id;
            *next_id += 1;
            push_explain(
                rows,
                id,
                parent,
                format!(
                    "SEARCH {} USING INTEGER PRIMARY KEY (rowid=?)",
                    table.name
                ),
            );
        }
        QueryPlan::IndexScan { table, index } => {
            let id = *next_id;
            *next_id += 1;
            push_explain(
                rows,
                id,
                parent,
                format!("SCAN {} USING INDEX {}", table.name, index.name),
            );
        }
        QueryPlan::IndexRangeScan {
            table,
            index,
            eq_prefix,
            lower,
            upper,
        } => {
            let id = *next_id;
            *next_id += 1;
            let mut parts = Vec::new();
            for i in 0..eq_prefix.len() {
                if let Some(col) = index.columns.get(i) {
                    parts.push(format!("{}=?", col.name));
                }
            }
            if let Some(col) = index.columns.get(eq_prefix.len()) {
                if let Some(lo) = lower {
                    let op = if lo.inclusive { ">=" } else { ">" };
                    parts.push(format!("{}{op}?", col.name));
                }
                if let Some(hi) = upper {
                    let op = if hi.inclusive { "<=" } else { "<" };
                    parts.push(format!("{}{op}?", col.name));
                }
            }
            push_explain(
                rows,
                id,
                parent,
                format!(
                    "SEARCH {} USING INDEX {} ({})",
                    table.name,
                    index.name,
                    parts.join(" AND ")
                ),
            );
        }
        QueryPlan::BookmarkLookup { input, .. } => {
            collect_explain_rows(input, parent, next_id, rows);
        }
        QueryPlan::SubqueryScan { plan } => {
            let id = *next_id;
            *next_id += 1;
            push_explain(rows, id, parent, "SCAN SUBQUERY".into());
            collect_explain_rows(plan, id, next_id, rows);
        }
        QueryPlan::HashJoin {
            left, right, kind, ..
        } => {
            let id = *next_id;
            *next_id += 1;
            push_explain(
                rows,
                id,
                parent,
                format!("HASH JOIN ({})", join_kind_label(*kind)),
            );
            collect_explain_rows(left, id, next_id, rows);
            collect_explain_rows(right, id, next_id, rows);
        }
        QueryPlan::NestedLoopJoin {
            left, right, kind, ..
        } => {
            let id = *next_id;
            *next_id += 1;
            push_explain(
                rows,
                id,
                parent,
                format!("NESTED LOOP JOIN ({})", join_kind_label(*kind)),
            );
            collect_explain_rows(left, id, next_id, rows);
            collect_explain_rows(right, id, next_id, rows);
        }
        QueryPlan::Filter { input, .. }
        | QueryPlan::Project { input, .. }
        | QueryPlan::Limit { input, .. } => {
            collect_explain_rows(input, parent, next_id, rows);
        }
        QueryPlan::StreamAggregate { input, .. } => {
            collect_explain_rows(input, parent, next_id, rows);
            let id = *next_id;
            *next_id += 1;
            push_explain(rows, id, parent, "STREAM AGGREGATE".into());
        }
        QueryPlan::HashAggregate { input, .. } => {
            collect_explain_rows(input, parent, next_id, rows);
            let id = *next_id;
            *next_id += 1;
            push_explain(rows, id, parent, "USE TEMP B-TREE FOR GROUP BY".into());
        }
        QueryPlan::Compound { left, op, right } => {
            let id = *next_id;
            *next_id += 1;
            let label = match op {
                CompoundOp::Union => "COMPOUND QUERY (UNION)",
                CompoundOp::UnionAll => "COMPOUND QUERY (UNION ALL)",
                CompoundOp::Intersect => "COMPOUND QUERY (INTERSECT)",
                CompoundOp::Except => "COMPOUND QUERY (EXCEPT)",
            };
            push_explain(rows, id, parent, label.into());
            collect_explain_rows(left, id, next_id, rows);
            collect_explain_rows(right, id, next_id, rows);
        }
        QueryPlan::Sort { input, .. } => {
            collect_explain_rows(input, parent, next_id, rows);
            let id = *next_id;
            *next_id += 1;
            push_explain(rows, id, parent, "USE TEMP B-TREE FOR ORDER BY".into());
        }
        QueryPlan::Distinct { input } => {
            collect_explain_rows(input, parent, next_id, rows);
            let id = *next_id;
            *next_id += 1;
            push_explain(rows, id, parent, "USE TEMP B-TREE FOR DISTINCT".into());
        }
    }
}

fn join_kind_label(kind: JoinKind) -> &'static str {
    match kind {
        JoinKind::Inner | JoinKind::NaturalInner => "INNER",
        JoinKind::Left | JoinKind::NaturalLeft => "LEFT",
        JoinKind::Cross => "CROSS",
    }
}
