//! Compound query set operator (`UNION`, `UNION ALL`, `INTERSECT`, `EXCEPT`).

use std::collections::HashSet;
use std::vec::IntoIter;

use crate::ast::CompoundOp;
use crate::exec::{ExecRow, Operator};
use crate::value::{Value, ValueKey};
use crate::SqlError;

fn row_key(values: &[Value]) -> Vec<ValueKey> {
    values.iter().map(ValueKey::from_value).collect()
}

/// Pull-based compound set operator combining two child [`Operator`] streams.
pub struct CompoundQueryOp {
    rows: IntoIter<ExecRow>,
}

impl CompoundQueryOp {
    pub fn new(
        mut left: Box<dyn Operator>,
        op: CompoundOp,
        mut right: Box<dyn Operator>,
    ) -> Result<Self, SqlError> {
        let mut out = Vec::new();
        match op {
            CompoundOp::UnionAll => {
                while let Some(r) = left.next()? {
                    out.push(ExecRow {
                        rowid: None,
                        table_rowids: Vec::new(),
                        values: r.values,
                    });
                }
                while let Some(r) = right.next()? {
                    out.push(ExecRow {
                        rowid: None,
                        table_rowids: Vec::new(),
                        values: r.values,
                    });
                }
            }
            CompoundOp::Union => {
                let mut seen: HashSet<Vec<ValueKey>> = HashSet::new();
                while let Some(r) = left.next()? {
                    if seen.insert(row_key(&r.values)) {
                        out.push(ExecRow {
                            rowid: None,
                            table_rowids: Vec::new(),
                            values: r.values,
                        });
                    }
                }
                while let Some(r) = right.next()? {
                    if seen.insert(row_key(&r.values)) {
                        out.push(ExecRow {
                            rowid: None,
                            table_rowids: Vec::new(),
                            values: r.values,
                        });
                    }
                }
            }
            CompoundOp::Intersect => {
                let mut right_set: HashSet<Vec<ValueKey>> = HashSet::new();
                while let Some(r) = right.next()? {
                    right_set.insert(row_key(&r.values));
                }
                let mut emitted: HashSet<Vec<ValueKey>> = HashSet::new();
                while let Some(r) = left.next()? {
                    let k = row_key(&r.values);
                    if right_set.contains(&k) && emitted.insert(k) {
                        out.push(ExecRow {
                            rowid: None,
                            table_rowids: Vec::new(),
                            values: r.values,
                        });
                    }
                }
            }
            CompoundOp::Except => {
                let mut right_set: HashSet<Vec<ValueKey>> = HashSet::new();
                while let Some(r) = right.next()? {
                    right_set.insert(row_key(&r.values));
                }
                let mut emitted: HashSet<Vec<ValueKey>> = HashSet::new();
                while let Some(r) = left.next()? {
                    let k = row_key(&r.values);
                    if !right_set.contains(&k) && emitted.insert(k) {
                        out.push(ExecRow {
                            rowid: None,
                            table_rowids: Vec::new(),
                            values: r.values,
                        });
                    }
                }
            }
        }
        Ok(Self {
            rows: out.into_iter(),
        })
    }
}

impl Operator for CompoundQueryOp {
    fn next(&mut self) -> Result<Option<ExecRow>, SqlError> {
        Ok(self.rows.next())
    }
}
