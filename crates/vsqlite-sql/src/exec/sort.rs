//! `SortOp` — materializes input rows and sorts stably using `compare_value`.

use std::cmp::Ordering;
use std::vec::IntoIter;

use crate::ast::{NullsOrder, SortOrder};
use crate::binder::BoundOrderBy;
use crate::exec::{ExecRow, Operator};
use crate::expr::{eval_expr, RowContext};
use crate::value::{compare_value, Value};
use crate::SqlError;

/// Pull-based sort operator (`ORDER BY ... ASC/DESC [NULLS FIRST|LAST]`).
pub struct SortOp {
    input: Option<Box<dyn Operator>>,
    order_by: Vec<BoundOrderBy>,
    params: Vec<Value>,
    sorted: Option<IntoIter<ExecRow>>,
}

impl SortOp {
    pub fn new(
        input: Box<dyn Operator>,
        order_by: Vec<BoundOrderBy>,
        params: Vec<Value>,
    ) -> Self {
        Self {
            input: Some(input),
            order_by,
            params,
            sorted: None,
        }
    }

    fn materialize(&mut self) -> Result<(), SqlError> {
        let Some(mut input) = self.input.take() else {
            return Ok(());
        };
        let mut keyed: Vec<(Vec<Value>, ExecRow)> = Vec::new();
        while let Some(row) = input.next()? {
            let ctx = RowContext {
                rowid: row.rowid,
                table_rowids: &row.table_rowids,
                values: &row.values,
                params: &self.params,
            };
            let mut keys = Vec::with_capacity(self.order_by.len());
            for item in &self.order_by {
                keys.push(eval_expr(&item.expr, &ctx)?);
            }
            keyed.push((keys, row));
        }

        let order_by = &self.order_by;
        keyed.sort_by(|(ka, _), (kb, _)| compare_sort_keys(ka, kb, order_by));

        let rows: Vec<ExecRow> = keyed.into_iter().map(|(_, r)| r).collect();
        self.sorted = Some(rows.into_iter());
        Ok(())
    }
}

fn compare_sort_keys(a: &[Value], b: &[Value], order_by: &[BoundOrderBy]) -> Ordering {
    for (idx, item) in order_by.iter().enumerate() {
        let va = &a[idx];
        let vb = &b[idx];
        let a_null = va.is_null();
        let b_null = vb.is_null();
        if a_null || b_null {
            if a_null && b_null {
                continue;
            }
            let nulls_first = match item.nulls {
                Some(NullsOrder::First) => true,
                Some(NullsOrder::Last) => false,
                None => item.order == SortOrder::Asc,
            };
            return if a_null {
                if nulls_first {
                    Ordering::Less
                } else {
                    Ordering::Greater
                }
            } else if nulls_first {
                Ordering::Greater
            } else {
                Ordering::Less
            };
        }
        let ord = compare_value(va, vb);
        let directed = match item.order {
            SortOrder::Asc => ord,
            SortOrder::Desc => ord.reverse(),
        };
        if directed != Ordering::Equal {
            return directed;
        }
    }
    Ordering::Equal
}

impl Operator for SortOp {
    fn next(&mut self) -> Result<Option<ExecRow>, SqlError> {
        if self.sorted.is_none() {
            self.materialize()?;
        }
        Ok(self.sorted.as_mut().and_then(Iterator::next))
    }
}
