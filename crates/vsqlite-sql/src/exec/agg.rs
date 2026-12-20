//! Aggregate operators: `StreamAggregateOp` (ungrouped scalar aggregates) and
//! `HashAggregateOp` (`GROUP BY` hash aggregation) implementing exact SQLite3
//! `NULL`, empty-group, numeric coercion, and `DISTINCT` aggregate semantics.

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::vec::IntoIter;

use crate::binder::{AggFunc, BoundAggCall, BoundAggregate};
use crate::exec::{ExecRow, Operator};
use crate::expr::{eval_expr, to_number, value_to_string, Num, RowContext};
use crate::value::{compare_value, Value, ValueKey};
use crate::SqlError;

/// Per-group accumulator state for a single aggregate function call.
pub(crate) struct AggAccumulator {
    func: AggFunc,
    distinct: bool,
    seen: Option<HashSet<ValueKey>>,
    count: u64,
    seen_any: bool,
    is_real: bool,
    int_sum: i64,
    real_sum: f64,
    extremum: Option<Value>,
    concat_buf: Option<String>,
}

impl AggAccumulator {
    pub(crate) fn new(call: &BoundAggCall) -> Self {
        Self {
            func: call.func,
            distinct: call.distinct,
            seen: if call.distinct {
                Some(HashSet::new())
            } else {
                None
            },
            count: 0,
            seen_any: false,
            is_real: false,
            int_sum: 0,
            real_sum: 0.0,
            extremum: None,
            concat_buf: None,
        }
    }

    /// Feeds one input row (evaluated in `ctx`) into this accumulator.
    pub(crate) fn step(
        &mut self,
        call: &BoundAggCall,
        ctx: &RowContext<'_>,
    ) -> Result<(), SqlError> {
        if self.func == AggFunc::CountStar {
            self.count += 1;
            return Ok(());
        }

        let Some(ref arg_expr) = call.arg else {
            return Ok(());
        };
        let val = eval_expr(arg_expr, ctx)?;
        if val.is_null() {
            return Ok(());
        }

        if self.distinct {
            if let Some(ref mut set) = self.seen {
                if !set.insert(ValueKey::from_value(&val)) {
                    return Ok(());
                }
            }
        }

        match self.func {
            AggFunc::CountStar => unreachable!(),
            AggFunc::Count => {
                self.count += 1;
            }
            AggFunc::Sum => {
                self.seen_any = true;
                match to_number(&val) {
                    Num::Int(i) => {
                        if !self.is_real {
                            if let Some(next) = self.int_sum.checked_add(i) {
                                self.int_sum = next;
                            } else {
                                self.is_real = true;
                                self.real_sum = (self.int_sum as f64) + (i as f64);
                            }
                        } else {
                            self.real_sum += i as f64;
                        }
                    }
                    Num::Real(r) => {
                        if !self.is_real {
                            self.is_real = true;
                            self.real_sum = self.int_sum as f64;
                        }
                        self.real_sum += r;
                    }
                }
            }
            AggFunc::Total => {
                let n = match to_number(&val) {
                    Num::Int(i) => i as f64,
                    Num::Real(r) => r,
                };
                self.real_sum += n;
            }
            AggFunc::Avg => {
                self.count += 1;
                let n = match to_number(&val) {
                    Num::Int(i) => i as f64,
                    Num::Real(r) => r,
                };
                self.real_sum += n;
            }
            AggFunc::Min => {
                let replace = match &self.extremum {
                    None => true,
                    Some(cur) => compare_value(&val, cur) == Ordering::Less,
                };
                if replace {
                    self.extremum = Some(val);
                }
            }
            AggFunc::Max => {
                let replace = match &self.extremum {
                    None => true,
                    Some(cur) => compare_value(&val, cur) == Ordering::Greater,
                };
                if replace {
                    self.extremum = Some(val);
                }
            }
            AggFunc::GroupConcat => {
                let sep = if let Some(ref sep_expr) = call.separator {
                    let sv = eval_expr(sep_expr, ctx)?;
                    if sv.is_null() {
                        return Ok(());
                    }
                    value_to_string(&sv)
                } else {
                    ",".to_string()
                };
                let piece = value_to_string(&val);
                match &mut self.concat_buf {
                    None => self.concat_buf = Some(piece),
                    Some(buf) => {
                        buf.push_str(&sep);
                        buf.push_str(&piece);
                    }
                }
            }
        }
        Ok(())
    }

    /// Produces the final SQLite3 [`Value`] for this group.
    pub(crate) fn finalize(&self) -> Value {
        match self.func {
            AggFunc::CountStar | AggFunc::Count => Value::Integer(self.count as i64),
            AggFunc::Sum => {
                if !self.seen_any {
                    Value::Null
                } else if self.is_real {
                    Value::from_f64(self.real_sum)
                } else {
                    Value::Integer(self.int_sum)
                }
            }
            AggFunc::Total => Value::from_f64(self.real_sum),
            AggFunc::Avg => {
                if self.count == 0 {
                    Value::Null
                } else {
                    Value::from_f64(self.real_sum / (self.count as f64))
                }
            }
            AggFunc::Min | AggFunc::Max => self.extremum.clone().unwrap_or(Value::Null),
            AggFunc::GroupConcat => match &self.concat_buf {
                Some(s) => Value::Text(s.clone()),
                None => Value::Null,
            },
        }
    }
}

/// Ungrouped scalar aggregate operator (`GROUP BY` is empty).
///
/// Matches SQLite3 semantics: always emits exactly 1 row even when the input
/// stream is empty (`COUNT(*) = 0`, `SUM = NULL`, `TOTAL = 0.0`, `AVG/MIN/MAX = NULL`).
pub struct StreamAggregateOp {
    emitted: bool,
    row: Option<ExecRow>,
}

impl StreamAggregateOp {
    pub fn new(
        mut input: Box<dyn Operator>,
        aggregate: BoundAggregate,
        params: Vec<Value>,
    ) -> Result<Self, SqlError> {
        let mut accs: Vec<AggAccumulator> = aggregate
            .aggregates
            .iter()
            .map(AggAccumulator::new)
            .collect();
        let mut rep_rowid: Option<i64> = None;
        let mut rep_table_rowids: Vec<Option<i64>> = Vec::new();
        let mut rep_values: Option<Vec<Value>> = None;

        while let Some(row) = input.next()? {
            let ctx = RowContext {
                rowid: row.rowid,
                table_rowids: &row.table_rowids,
                values: &row.values,
                params: &params,
            };
            for (acc, call) in accs.iter_mut().zip(&aggregate.aggregates) {
                acc.step(call, &ctx)?;
            }
            if rep_values.is_none() {
                rep_rowid = row.rowid;
                rep_table_rowids = row.table_rowids;
                rep_values = Some(row.values);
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
                table_rowids: rep_table_rowids,
                values: out_values,
            }),
        })
    }
}

impl Operator for StreamAggregateOp {
    fn next(&mut self) -> Result<Option<ExecRow>, SqlError> {
        if self.emitted {
            return Ok(None);
        }
        self.emitted = true;
        Ok(self.row.take())
    }
}

struct GroupEntry {
    rowid: Option<i64>,
    table_rowids: Vec<Option<i64>>,
    rep_values: Vec<Value>,
    accs: Vec<AggAccumulator>,
}

/// Hash-based `GROUP BY` aggregate operator.
///
/// Matches SQLite3 semantics: emits 0 rows on empty input, treats `NULL == NULL`
/// and `Integer(i) == Real(i as f64)` as identical group keys via [`ValueKey`].
pub struct HashAggregateOp {
    rows: IntoIter<ExecRow>,
}

impl HashAggregateOp {
    pub fn new(
        mut input: Box<dyn Operator>,
        aggregate: BoundAggregate,
        params: Vec<Value>,
    ) -> Result<Self, SqlError> {
        let mut group_index: HashMap<Vec<ValueKey>, usize> = HashMap::new();
        let mut groups: Vec<GroupEntry> = Vec::new();

        while let Some(row) = input.next()? {
            let ctx = RowContext {
                rowid: row.rowid,
                table_rowids: &row.table_rowids,
                values: &row.values,
                params: &params,
            };
            let mut key = Vec::with_capacity(aggregate.group_by.len());
            for gb in &aggregate.group_by {
                let v = eval_expr(gb, &ctx)?;
                key.push(ValueKey::from_value(&v));
            }

            let entry_idx = if let Some(&idx) = group_index.get(&key) {
                idx
            } else {
                let idx = groups.len();
                group_index.insert(key, idx);
                let accs = aggregate
                    .aggregates
                    .iter()
                    .map(AggAccumulator::new)
                    .collect();
                groups.push(GroupEntry {
                    rowid: row.rowid,
                    table_rowids: row.table_rowids.clone(),
                    rep_values: row.values.clone(),
                    accs,
                });
                idx
            };

            let entry = &mut groups[entry_idx];
            for (acc, call) in entry.accs.iter_mut().zip(&aggregate.aggregates) {
                acc.step(call, &ctx)?;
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
                table_rowids: g.table_rowids,
                values: g.rep_values,
            });
        }

        Ok(Self {
            rows: out_rows.into_iter(),
        })
    }
}

impl Operator for HashAggregateOp {
    fn next(&mut self) -> Result<Option<ExecRow>, SqlError> {
        Ok(self.rows.next())
    }
}
