//! DML executors: `INSERT`, Halloween-safe `UPDATE`, and `DELETE` over
//! `vsqlite-core` Phase 2 B-Tree mutation primitives (`insert_table`, `delete_table`).

use vsqlite_core::{
    delete_table, insert_table, lookup_table, scan_table, BTreePageStoreMut, FreelistState,
    KeyBound, PageNo,
};

use crate::ast::ConflictAction;
use crate::binder::{
    BoundDelete, BoundInsert, BoundInsertSource, BoundTable, BoundUpdate, ColumnTarget,
    InsertTarget,
};
use crate::exec::{decode_table_row, encode_table_row, execute_plan};
use crate::expr::{eval_expr, RowContext};
use crate::plan::plan_select;
use crate::value::{TriBool, Value};
use crate::SqlError;

/// Summary returned by DML execution (`INSERT`, `UPDATE`, `DELETE`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DmlOutcome {
    pub rows_affected: u64,
    pub last_insert_rowid: Option<i64>,
}

/// Executes a bound `INSERT` statement.
pub fn exec_insert<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    stmt: &BoundInsert,
    params: &[Value],
) -> Result<DmlOutcome, SqlError> {
    let table = &stmt.table;
    let root = PageNo::new(table.rootpage)
        .map_err(|e| SqlError::Corrupt(format!("invalid rootpage {}: {e:?}", table.rootpage)))?;

    // Materialize source rows first (so `INSERT INTO t SELECT * FROM t` is Halloween-safe!).
    let source_rows: Vec<Vec<Value>> = match &stmt.source {
        BoundInsertSource::DefaultValues => vec![Vec::new()],
        BoundInsertSource::Values(rows) => {
            let ctx = RowContext::empty(params);
            let mut out = Vec::with_capacity(rows.len());
            for row_exprs in rows {
                let mut vals = Vec::with_capacity(row_exprs.len());
                for expr in row_exprs {
                    vals.push(eval_expr(expr, &ctx)?);
                }
                out.push(vals);
            }
            out
        }
        BoundInsertSource::Select(sel) => {
            let plan = plan_select(sel);
            execute_plan(&plan, store, params)?
        }
    };

    // Determine current max rowid for auto-rowid generation.
    let mut max_rowid = find_max_rowid(store, root)?;
    let mut rows_affected = 0u64;
    let mut last_insert_rowid = None;
    let empty_ctx = RowContext::empty(params);

    for src_row in source_rows {
        // Initialize row with column DEFAULTs (or NULL).
        let mut values = Vec::with_capacity(table.columns.len());
        for col in &table.columns {
            let def = match &col.default_expr {
                Some(expr) => eval_expr(expr, &empty_ctx)?,
                None => Value::Null,
            };
            values.push(def);
        }

        let mut explicit_rowid: Option<Value> = None;

        if !matches!(stmt.source, BoundInsertSource::DefaultValues) {
            for (target, val) in stmt.targets.iter().zip(src_row) {
                match *target {
                    InsertTarget::Column(idx) => {
                        if table.ipk_index == Some(idx) {
                            explicit_rowid = Some(val);
                        } else {
                            values[idx] = val;
                        }
                    }
                    InsertTarget::Rowid => {
                        explicit_rowid = Some(val);
                    }
                }
            }
        } else if let Some(ipk_idx) = table.ipk_index {
            if !values[ipk_idx].is_null() {
                explicit_rowid = Some(values[ipk_idx].clone());
            }
        }

        // Resolve final rowid (explicit or auto-assigned).
        let rowid = match explicit_rowid {
            None | Some(Value::Null) => next_auto_rowid(&mut max_rowid)?,
            Some(v) => {
                let id = coerce_to_rowid(&v)?;
                if max_rowid.is_none_or(|m| id > m) {
                    max_rowid = Some(id);
                }
                id
            }
        };

        if let Some(ipk_idx) = table.ipk_index {
            values[ipk_idx] = Value::Integer(rowid);
        }

        // Apply column affinities and validate NOT NULL constraints.
        for (idx, col) in table.columns.iter().enumerate() {
            if !col.is_integer_primary_key {
                let coerced = col.affinity.apply(values[idx].clone());
                if col.not_null && coerced.is_null() {
                    if stmt.or_action == Some(ConflictAction::Ignore) {
                        values.clear();
                        break;
                    }
                    return Err(SqlError::Constraint(format!(
                        "NOT NULL constraint failed: {}.{}",
                        table.name, col.name
                    )));
                }
                values[idx] = coerced;
            }
        }
        if values.is_empty() {
            // Skipped due to OR IGNORE on NOT NULL
            continue;
        }

        // Check rowid uniqueness.
        if lookup_table(store, root, rowid)?.is_some() {
            match stmt.or_action {
                Some(ConflictAction::Ignore) => continue,
                Some(ConflictAction::Replace) => {}
                _ => {
                    return Err(SqlError::Constraint(format!(
                        "UNIQUE constraint failed: {}.rowid ({rowid})",
                        table.name
                    )));
                }
            }
        }

        let payload = encode_table_row(table, &values)?;
        insert_table(store, freelist, root, rowid, &payload)?;
        rows_affected += 1;
        last_insert_rowid = Some(rowid);
    }

    Ok(DmlOutcome {
        rows_affected,
        last_insert_rowid,
    })
}

/// Executes a bound `UPDATE` statement using a Halloween-safe materialize-then-mutate strategy.
pub fn exec_update<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    stmt: &BoundUpdate,
    params: &[Value],
) -> Result<DmlOutcome, SqlError> {
    let table = &stmt.table;
    let root = PageNo::new(table.rootpage)
        .map_err(|e| SqlError::Corrupt(format!("invalid rootpage {}: {e:?}", table.rootpage)))?;

    // Phase 1: Scan & materialize all matching updates BEFORE any B-tree mutation
    // (guarantees immunity to the Halloween problem, e.g. `UPDATE t SET id = id + 100`).
    let raw_rows = scan_table(store, root, KeyBound::Unbounded, KeyBound::Unbounded)?;
    let mut pending: Vec<(i64, i64, Vec<u8>)> = Vec::new();

    for (old_rowid, payload) in raw_rows {
        let orig_values = decode_table_row(table, old_rowid, &payload)?;
        let ctx = RowContext {
            rowid: Some(old_rowid),
            values: &orig_values,
            params,
        };
        if let Some(ref pred) = stmt.where_clause {
            let pv = eval_expr(pred, &ctx)?;
            if !TriBool::from_value(&pv).is_true() {
                continue;
            }
        }

        let mut new_rowid = old_rowid;
        let mut new_values = orig_values.clone();
        let mut skip_row = false;

        for assign in &stmt.assignments {
            let val = eval_expr(&assign.expr, &ctx)?;
            match assign.target {
                ColumnTarget::Rowid => {
                    if val.is_null() {
                        if stmt.or_action == Some(ConflictAction::Ignore) {
                            skip_row = true;
                            break;
                        }
                        return Err(SqlError::Constraint(format!(
                            "NOT NULL constraint failed: {}.rowid",
                            table.name
                        )));
                    }
                    new_rowid = coerce_to_rowid(&val)?;
                    if let Some(ipk_idx) = table.ipk_index {
                        new_values[ipk_idx] = Value::Integer(new_rowid);
                    }
                }
                ColumnTarget::Slot(idx) => {
                    let coerced = assign.affinity.apply(val);
                    new_values[idx] = coerced;
                }
            }
        }
        if skip_row {
            continue;
        }

        // Validate NOT NULL constraints on updated row.
        for (idx, col) in table.columns.iter().enumerate() {
            if !col.is_integer_primary_key && col.not_null && new_values[idx].is_null() {
                if stmt.or_action == Some(ConflictAction::Ignore) {
                    skip_row = true;
                    break;
                }
                return Err(SqlError::Constraint(format!(
                    "NOT NULL constraint failed: {}.{}",
                    table.name, col.name
                )));
            }
        }
        if skip_row {
            continue;
        }

        let new_payload = encode_table_row(table, &new_values)?;
        pending.push((old_rowid, new_rowid, new_payload));
    }

    // Phase 2: Apply each materialized update row-by-row, enforcing SQLite's
    // immediate PRIMARY KEY / rowid uniqueness check (while remaining Halloween-safe
    // because all target rows were materialized in Phase 1).
    let mut rows_affected = 0u64;
    for (old_rowid, new_rowid, new_payload) in pending {
        if new_rowid != old_rowid {
            if lookup_table(store, root, new_rowid)?.is_some() {
                match stmt.or_action {
                    Some(ConflictAction::Ignore) => continue,
                    Some(ConflictAction::Replace) => {}
                    _ => {
                        return Err(SqlError::Constraint(format!(
                            "UNIQUE constraint failed: {}.rowid ({new_rowid})",
                            table.name
                        )));
                    }
                }
            }
            delete_table(store, freelist, root, old_rowid)?;
        }
        insert_table(store, freelist, root, new_rowid, &new_payload)?;
        rows_affected += 1;
    }

    Ok(DmlOutcome {
        rows_affected,
        last_insert_rowid: None,
    })
}

/// Executes a bound `DELETE` statement.
pub fn exec_delete<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    stmt: &BoundDelete,
    params: &[Value],
) -> Result<DmlOutcome, SqlError> {
    let table = &stmt.table;
    let root = PageNo::new(table.rootpage)
        .map_err(|e| SqlError::Corrupt(format!("invalid rootpage {}: {e:?}", table.rootpage)))?;

    // Materialize matching rowids first.
    let raw_rows = scan_table(store, root, KeyBound::Unbounded, KeyBound::Unbounded)?;
    let mut to_delete = Vec::new();

    for (rowid, payload) in raw_rows {
        if let Some(ref pred) = stmt.where_clause {
            let values = decode_table_row(table, rowid, &payload)?;
            let ctx = RowContext {
                rowid: Some(rowid),
                values: &values,
                params,
            };
            let pv = eval_expr(pred, &ctx)?;
            if !TriBool::from_value(&pv).is_true() {
                continue;
            }
        }
        to_delete.push(rowid);
    }

    let mut rows_affected = 0u64;
    for rowid in to_delete {
        let outcome = delete_table(store, freelist, root, rowid)?;
        if outcome.deleted {
            rows_affected += 1;
        }
    }

    Ok(DmlOutcome {
        rows_affected,
        last_insert_rowid: None,
    })
}

fn find_max_rowid<S: BTreePageStoreMut>(
    store: &mut S,
    root: PageNo,
) -> Result<Option<i64>, SqlError> {
    let rows = scan_table(store, root, KeyBound::Unbounded, KeyBound::Unbounded)?;
    Ok(rows.last().map(|(rowid, _)| *rowid))
}

fn next_auto_rowid(max_rowid: &mut Option<i64>) -> Result<i64, SqlError> {
    let next = match *max_rowid {
        None => 1,
        Some(m) if m < 0 => 1,
        Some(i64::MAX) => {
            return Err(SqlError::Exec(
                "database or disk is full (rowid overflow)".into(),
            ));
        }
        Some(m) => m + 1,
    };
    *max_rowid = Some(next);
    Ok(next)
}

fn coerce_to_rowid(v: &Value) -> Result<i64, SqlError> {
    match v {
        Value::Integer(i) => Ok(*i),
        Value::Real(r) => {
            if r.is_finite() && r.fract() == 0.0 {
                const MIN_F: f64 = -9223372036854775808.0;
                const MAX_EXCL_F: f64 = 9223372036854775808.0;
                if (MIN_F..MAX_EXCL_F).contains(r) {
                    let i = *r as i64;
                    if (i as f64) == *r {
                        return Ok(i);
                    }
                }
            }
            Err(SqlError::Constraint(
                "datatype mismatch (INTEGER PRIMARY KEY requires integer)".into(),
            ))
        }
        Value::Text(s) => s.trim().parse::<i64>().map_err(|_| {
            SqlError::Constraint(
                "datatype mismatch (INTEGER PRIMARY KEY requires integer)".into(),
            )
        }),
        _ => Err(SqlError::Constraint(
            "datatype mismatch (INTEGER PRIMARY KEY requires integer)".into(),
        )),
    }
}

/// Helper exposed for testing / validation: verifies a row has the expected column arity.
pub fn validate_row_arity(table: &BoundTable, values: &[Value]) -> Result<(), SqlError> {
    if values.len() != table.columns.len() {
        return Err(SqlError::Corrupt(format!(
            "row arity mismatch for table '{}': expected {}, got {}",
            table.name,
            table.columns.len(),
            values.len()
        )));
    }
    Ok(())
}
