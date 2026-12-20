//! DML executors: `INSERT`, Halloween-safe `UPDATE`, and `DELETE` over
//! `vsqlite-core` Phase 2 B-Tree mutation primitives (`insert_table`, `delete_table`,
//! `insert_index_binary`, `delete_index_binary`) with atomic secondary-index
//! maintenance and `UNIQUE` constraint enforcement.

use vsqlite_core::{
    delete_index_binary, delete_table, insert_index_binary, insert_table, lookup_table, scan_table,
    BTreePageStoreMut, FreelistState, KeyBound, PageNo,
};

use crate::ast::ConflictAction;
use crate::binder::{
    BoundDelete, BoundInsert, BoundInsertSource, BoundTable, BoundUpdate, ColumnTarget,
    InsertTarget,
};
use crate::exec::index::{build_index_key_values, encode_index_key, find_unique_conflict};
use crate::exec::{decode_table_row, encode_table_row, execute_plan, resolve_subqueries_in_expr};
use crate::expr::{eval_expr, RowContext};
use crate::plan::plan_select;
use crate::value::{sql_eq, TriBool, Value};
use crate::SqlError;

/// Summary returned by DML execution (`INSERT`, `UPDATE`, `DELETE`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DmlOutcome {
    pub rows_affected: u64,
    pub last_insert_rowid: Option<i64>,
}

/// Inserts a row's keys into every secondary index belonging to `table`.
fn insert_all_index_entries<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    table: &BoundTable,
    rowid: i64,
    values: &[Value],
) -> Result<(), SqlError> {
    for idx in &table.indexes {
        let idx_root = PageNo::new(idx.rootpage).map_err(|e| {
            SqlError::Corrupt(format!("invalid index rootpage {}: {e:?}", idx.rootpage))
        })?;
        let key_bytes = encode_index_key(&idx.columns, rowid, values)?;
        insert_index_binary(store, freelist, idx_root, &key_bytes)?;
    }
    Ok(())
}

/// Deletes a row's keys from every secondary index belonging to `table`.
fn delete_all_index_entries<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    table: &BoundTable,
    rowid: i64,
    values: &[Value],
) -> Result<(), SqlError> {
    for idx in &table.indexes {
        let idx_root = PageNo::new(idx.rootpage).map_err(|e| {
            SqlError::Corrupt(format!("invalid index rootpage {}: {e:?}", idx.rootpage))
        })?;
        let key_vals = build_index_key_values(&idx.columns, rowid, values);
        delete_index_binary(store, freelist, idx_root, &key_vals)?;
    }
    Ok(())
}

/// Deletes an existing row by `rowid` from both the table B-tree and all of its
/// secondary indexes (used by `OR REPLACE` and `DELETE`).
fn delete_row_and_indexes<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    table: &BoundTable,
    table_root: PageNo,
    rowid: i64,
) -> Result<bool, SqlError> {
    let Some(payload) = lookup_table(store, table_root, rowid)? else {
        return Ok(false);
    };
    if !table.indexes.is_empty() {
        let old_values = decode_table_row(table, rowid, &payload)?;
        delete_all_index_entries(store, freelist, table, rowid, &old_values)?;
    }
    let outcome = delete_table(store, freelist, table_root, rowid)?;
    Ok(outcome.deleted)
}

/// Checks table-level and column-level `UNIQUE` / non-IPK `PRIMARY KEY` constraints
/// declared in `CREATE TABLE` (matching SQLite's rule that any `NULL` in the key tuple
/// never conflicts with another row).
///
/// Returns `Ok(true)` if the row should be skipped (`OR IGNORE`), `Ok(false)` to
/// proceed (after deleting any replaced rows for `OR REPLACE`), or `Err(Constraint)`.
fn enforce_table_unique_constraints<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    table: &BoundTable,
    table_root: PageNo,
    skip_rowids: &[i64],
    values: &[Value],
    or_action: Option<ConflictAction>,
) -> Result<bool, SqlError> {
    if table.unique_constraints.is_empty() {
        return Ok(false);
    }
    // Check if any constraint has all non-NULL values in `values`.
    let active: Vec<&Vec<usize>> = table
        .unique_constraints
        .iter()
        .filter(|cols| cols.iter().all(|&c| !values[c].is_null()))
        .collect();
    if active.is_empty() {
        return Ok(false);
    }

    let existing_rows = scan_table(store, table_root, KeyBound::Unbounded, KeyBound::Unbounded)?;
    let mut conflicts: Vec<i64> = Vec::new();
    for (existing_rowid, payload) in existing_rows {
        if skip_rowids.contains(&existing_rowid) {
            continue;
        }
        let row_vals = decode_table_row(table, existing_rowid, &payload)?;
        let is_conflict = active.iter().any(|cols| {
            cols.iter()
                .all(|&c| !row_vals[c].is_null() && sql_eq(&row_vals[c], &values[c]).is_true())
        });
        if is_conflict {
            conflicts.push(existing_rowid);
        }
    }

    for conflict_rowid in conflicts {
        match or_action {
            Some(ConflictAction::Ignore) => return Ok(true),
            Some(ConflictAction::Replace) => {
                delete_row_and_indexes(store, freelist, table, table_root, conflict_rowid)?;
            }
            _ => {
                return Err(SqlError::Constraint(format!(
                    "UNIQUE constraint failed: table '{}'",
                    table.name
                )));
            }
        }
    }
    Ok(false)
}

/// Checks `UNIQUE` secondary indexes for a candidate `(rowid, values)` row.
/// Returns `Ok(true)` if the row should be skipped (`OR IGNORE`), `Ok(false)` to
/// proceed (after deleting any replaced rows for `OR REPLACE`), or `Err(Constraint)`.
fn enforce_unique_indexes<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    table: &BoundTable,
    table_root: PageNo,
    rowid: i64,
    values: &[Value],
    or_action: Option<ConflictAction>,
) -> Result<bool, SqlError> {
    for idx in &table.indexes {
        if !idx.unique {
            continue;
        }
        while let Some(conflict_rowid) = find_unique_conflict(store, idx, rowid, values)? {
            match or_action {
                Some(ConflictAction::Ignore) => return Ok(true),
                Some(ConflictAction::Replace) => {
                    delete_row_and_indexes(store, freelist, table, table_root, conflict_rowid)?;
                }
                _ => {
                    return Err(SqlError::Constraint(format!(
                        "UNIQUE constraint failed: index '{}' on table '{}'",
                        idx.name, table.name
                    )));
                }
            }
        }
    }
    Ok(false)
}

/// Executes a bound `INSERT` statement with atomic secondary-index maintenance.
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
            let mut out = Vec::with_capacity(rows.len());
            for row_exprs in rows {
                let mut vals = Vec::with_capacity(row_exprs.len());
                for expr in row_exprs {
                    let resolved = resolve_subqueries_in_expr(expr, store, params)?;
                    let ctx = RowContext::empty(params);
                    vals.push(eval_expr(&resolved, &ctx)?);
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
        if let Some(existing_payload) = lookup_table(store, root, rowid)? {
            match stmt.or_action {
                Some(ConflictAction::Ignore) => continue,
                Some(ConflictAction::Replace) => {
                    if !table.indexes.is_empty() {
                        let old_vals = decode_table_row(table, rowid, &existing_payload)?;
                        delete_all_index_entries(store, freelist, table, rowid, &old_vals)?;
                    }
                }
                _ => {
                    return Err(SqlError::Constraint(format!(
                        "UNIQUE constraint failed: {}.rowid ({rowid})",
                        table.name
                    )));
                }
            }
        }

        // Check UNIQUE secondary indexes and table-level UNIQUE/PK constraints before inserting.
        if enforce_unique_indexes(store, freelist, table, root, rowid, &values, stmt.or_action)? {
            continue;
        }
        if enforce_table_unique_constraints(
            store,
            freelist,
            table,
            root,
            &[rowid],
            &values,
            stmt.or_action,
        )? {
            continue;
        }

        let payload = encode_table_row(table, &values)?;
        insert_table(store, freelist, root, rowid, &payload)?;
        insert_all_index_entries(store, freelist, table, rowid, &values)?;
        rows_affected += 1;
        last_insert_rowid = Some(rowid);
    }

    Ok(DmlOutcome {
        rows_affected,
        last_insert_rowid,
    })
}

/// Executes a bound `UPDATE` statement using a Halloween-safe materialize-then-mutate
/// strategy with atomic secondary-index maintenance.
pub fn exec_update<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    stmt: &BoundUpdate,
    params: &[Value],
) -> Result<DmlOutcome, SqlError> {
    let table = &stmt.table;
    let root = PageNo::new(table.rootpage)
        .map_err(|e| SqlError::Corrupt(format!("invalid rootpage {}: {e:?}", table.rootpage)))?;

    // Resolve any uncorrelated subqueries in WHERE and SET expressions once.
    let resolved_where = stmt
        .where_clause
        .as_ref()
        .map(|e| resolve_subqueries_in_expr(e, store, params))
        .transpose()?;
    let mut resolved_assigns = Vec::with_capacity(stmt.assignments.len());
    for assign in &stmt.assignments {
        resolved_assigns.push((
            assign.target.clone(),
            assign.affinity,
            resolve_subqueries_in_expr(&assign.expr, store, params)?,
        ));
    }

    // Phase 1: Scan & materialize all matching updates BEFORE any B-tree mutation
    // (guarantees immunity to the Halloween problem, e.g. `UPDATE t SET id = id + 100`).
    struct PendingUpdate {
        old_rowid: i64,
        orig_values: Vec<Value>,
        new_rowid: i64,
        new_values: Vec<Value>,
        new_payload: Vec<u8>,
    }
    let raw_rows = scan_table(store, root, KeyBound::Unbounded, KeyBound::Unbounded)?;
    let mut pending: Vec<PendingUpdate> = Vec::new();

    for (old_rowid, payload) in raw_rows {
        let orig_values = decode_table_row(table, old_rowid, &payload)?;
        let ctx = RowContext::single(Some(old_rowid), &orig_values, params);
        if let Some(ref pred) = resolved_where {
            let pv = eval_expr(pred, &ctx)?;
            if !TriBool::from_value(&pv).is_true() {
                continue;
            }
        }

        let mut new_rowid = old_rowid;
        let mut new_values = orig_values.clone();
        let mut skip_row = false;

        for (target, affinity, expr) in &resolved_assigns {
            let val = eval_expr(expr, &ctx)?;
            match target {
                ColumnTarget::Rowid | ColumnTarget::TableRowid(_) => {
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
                    let coerced = affinity.apply(val);
                    new_values[*idx] = coerced;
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
        pending.push(PendingUpdate {
            old_rowid,
            orig_values,
            new_rowid,
            new_values,
            new_payload,
        });
    }

    // Phase 2: Apply each materialized update row-by-row, maintaining table + secondary indexes.
    let mut rows_affected = 0u64;
    for PendingUpdate {
        old_rowid,
        orig_values,
        new_rowid,
        new_values,
        new_payload,
    } in pending
    {
        if new_rowid != old_rowid {
            if let Some(existing_payload) = lookup_table(store, root, new_rowid)? {
                match stmt.or_action {
                    Some(ConflictAction::Ignore) => continue,
                    Some(ConflictAction::Replace) => {
                        if !table.indexes.is_empty() {
                            let conflict_vals =
                                decode_table_row(table, new_rowid, &existing_payload)?;
                            delete_all_index_entries(
                                store,
                                freelist,
                                table,
                                new_rowid,
                                &conflict_vals,
                            )?;
                        }
                    }
                    _ => {
                        return Err(SqlError::Constraint(format!(
                            "UNIQUE constraint failed: {}.rowid ({new_rowid})",
                            table.name
                        )));
                    }
                }
            }
        }

        // Remove old secondary index entries before checking UNIQUE constraints on the new row,
        // so updating a row to keep its own unique key does not self-conflict.
        delete_all_index_entries(store, freelist, table, old_rowid, &orig_values)?;

        if enforce_unique_indexes(
            store,
            freelist,
            table,
            root,
            new_rowid,
            &new_values,
            stmt.or_action,
        )? || enforce_table_unique_constraints(
            store,
            freelist,
            table,
            root,
            &[new_rowid, old_rowid],
            &new_values,
            stmt.or_action,
        )? {
            // OR IGNORE: restore old index entries and leave this row unchanged.
            insert_all_index_entries(store, freelist, table, old_rowid, &orig_values)?;
            continue;
        }

        if new_rowid != old_rowid {
            delete_table(store, freelist, root, old_rowid)?;
        }
        insert_table(store, freelist, root, new_rowid, &new_payload)?;
        insert_all_index_entries(store, freelist, table, new_rowid, &new_values)?;
        rows_affected += 1;
    }

    Ok(DmlOutcome {
        rows_affected,
        last_insert_rowid: None,
    })
}

/// Executes a bound `DELETE` statement with atomic secondary-index maintenance.
pub fn exec_delete<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    stmt: &BoundDelete,
    params: &[Value],
) -> Result<DmlOutcome, SqlError> {
    let table = &stmt.table;
    let root = PageNo::new(table.rootpage)
        .map_err(|e| SqlError::Corrupt(format!("invalid rootpage {}: {e:?}", table.rootpage)))?;

    let resolved_where = stmt
        .where_clause
        .as_ref()
        .map(|e| resolve_subqueries_in_expr(e, store, params))
        .transpose()?;

    // Materialize matching rows first.
    let raw_rows = scan_table(store, root, KeyBound::Unbounded, KeyBound::Unbounded)?;
    let mut to_delete: Vec<(i64, Vec<Value>)> = Vec::new();

    for (rowid, payload) in raw_rows {
        let values = decode_table_row(table, rowid, &payload)?;
        if let Some(ref pred) = resolved_where {
            let ctx = RowContext::single(Some(rowid), &values, params);
            let pv = eval_expr(pred, &ctx)?;
            if !TriBool::from_value(&pv).is_true() {
                continue;
            }
        }
        to_delete.push((rowid, values));
    }

    let mut rows_affected = 0u64;
    for (rowid, values) in to_delete {
        delete_all_index_entries(store, freelist, table, rowid, &values)?;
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
