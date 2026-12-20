//! Logical/physical pull-based relational query plan builder for `vsqlite-sql`.

use crate::ast::BinaryOp;
use crate::binder::{
    BoundExpr, BoundOrderBy, BoundProjection, BoundSelect, BoundTable, ColumnTarget,
};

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
    /// Filters rows where `predicate` evaluates to SQLite `TRUE`.
    Filter {
        input: Box<QueryPlan>,
        predicate: BoundExpr,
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

/// Builds a [`QueryPlan`] from a [`BoundSelect`], automatically selecting
/// [`QueryPlan::RowidLookup`] when the `WHERE` predicate isolates an exact
/// `rowid = <const_or_param>` equality.
pub fn plan_select(select: &BoundSelect) -> QueryPlan {
    let mut remaining_filter = select.where_clause.clone();

    let mut plan = match &select.from {
        None => QueryPlan::EmptyRow,
        Some(table) => {
            if let Some(ref pred) = select.where_clause {
                if let Some((rowid_expr, residual)) = extract_rowid_eq(pred) {
                    remaining_filter = residual;
                    QueryPlan::RowidLookup {
                        table: table.clone(),
                        rowid_expr,
                    }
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
        }
    };

    if let Some(predicate) = remaining_filter {
        plan = QueryPlan::Filter {
            input: Box::new(plan),
            predicate,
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

/// Attempts to extract a constant/parameter `rowid = <expr>` lookup from a `WHERE`
/// predicate (including top-level `AND` conjunctions).
fn extract_rowid_eq(expr: &BoundExpr) -> Option<(BoundExpr, Option<BoundExpr>)> {
    match expr {
        BoundExpr::BinaryOp {
            left,
            op: BinaryOp::Eq,
            right,
        } => {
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
            None
        }
        BoundExpr::BinaryOp {
            left,
            op: BinaryOp::And,
            right,
        } => {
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
            None
        }
        _ => None,
    }
}

fn expr_references_column(expr: &BoundExpr) -> bool {
    match expr {
        BoundExpr::Literal(_) | BoundExpr::Param(_) => false,
        BoundExpr::Column(_) => true,
        BoundExpr::UnaryOp { expr, .. }
        | BoundExpr::IsNull { expr, .. }
        | BoundExpr::Cast { expr, .. } => expr_references_column(expr),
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
