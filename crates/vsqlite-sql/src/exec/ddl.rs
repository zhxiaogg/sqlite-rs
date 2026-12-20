//! DDL executors: `CREATE TABLE`, `DROP TABLE`, `CREATE [UNIQUE] INDEX`, and
//! `DROP INDEX` backed by `vsqlite-core` Phase 2.3 freelist allocation/reclamation
//! and page-1 `sqlite_schema` B-tree mutations.

use std::collections::BTreeSet;

use vsqlite_core::{
    alloc_page, decode_page, delete_table, encode_page, encode_record, free_page,
    insert_index_binary, insert_table, page_id, parse_cell, scan_table, BTreePageStoreMut,
    FreelistState, KeyBound, PageConfig, PageKind, PageNo, ParsedCell, RecordValue, SlottedPage,
};

use crate::binder::{
    BoundCreateIndex, BoundCreateTable, BoundCreateView, BoundDropIndex, BoundDropTable,
    BoundDropView, BoundIndex,
};
use crate::exec::decode_table_row;
use crate::exec::index::{encode_index_key, find_unique_conflict};
use crate::SqlError;

/// Executes `CREATE TABLE [IF NOT EXISTS]`, allocating a fresh leaf table B-tree
/// root page via Phase 2.3 `alloc_page` and inserting the 5-column catalog entry
/// into page-1 `sqlite_schema`.
///
/// Returns `Ok(true)` if the table was created (schema changed), or `Ok(false)`
/// if `IF NOT EXISTS` was a no-op.
pub fn exec_create_table<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    stmt: &BoundCreateTable,
    canonical_sql: &str,
) -> Result<bool, SqlError> {
    if stmt.already_exists {
        if stmt.stmt.if_not_exists {
            return Ok(false);
        }
        return Err(SqlError::Bind(format!(
            "table {} already exists",
            stmt.stmt.name
        )));
    }

    let page_size = store.page_size();
    let reserved_bytes = store.reserved_bytes();

    // 1. Allocate a fresh page via Phase 2.3 freelist.
    let alloc = alloc_page(store, freelist)?;
    let rootpage = alloc.page;

    // 2. Initialize the new page as an empty Leaf Table B-tree (`0x0D`).
    init_empty_btree_page(store, rootpage, PageKind::LeafTable, page_size, reserved_bytes)?;

    // 3. Insert 5-column `sqlite_schema` record into page 1.
    insert_schema_row(
        store,
        freelist,
        "table",
        &stmt.stmt.name,
        &stmt.stmt.name,
        rootpage.get(),
        canonical_sql,
    )?;

    Ok(true)
}

/// Executes `DROP TABLE [IF EXISTS]`, reclaiming all B-tree and overflow pages
/// owned by the table and its associated secondary indexes via Phase 2.3 `free_page`,
/// and deleting their `sqlite_schema` rows from page 1.
///
/// Returns `Ok(true)` if the table was dropped (schema changed), or `Ok(false)`
/// if `IF EXISTS` was a no-op.
pub fn exec_drop_table<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    stmt: &BoundDropTable,
) -> Result<bool, SqlError> {
    let Some(ref schema) = stmt.existing else {
        if stmt.if_exists {
            return Ok(false);
        }
        return Err(SqlError::Bind(format!("no such table: {}", stmt.name)));
    };
    let schema_rowid = stmt.schema_rowid.ok_or_else(|| {
        SqlError::Corrupt(format!(
            "table '{}' missing from sqlite_schema entries",
            schema.name
        ))
    })?;

    // 1. Collect all physical pages owned by this table and all its secondary indexes.
    let mut owned_pages = BTreeSet::new();
    if schema.rootpage > 1 {
        collect_tree_pages(store, schema.rootpage, &mut owned_pages)?;
    }
    for &(_, idx_root) in &stmt.associated_indexes {
        if idx_root > 1 {
            collect_tree_pages(store, idx_root, &mut owned_pages)?;
        }
    }

    // 2. Delete the table's and its indexes' entries from page-1 `sqlite_schema`.
    let page1 = PageNo::new(1)?;
    for &(idx_schema_rowid, _) in &stmt.associated_indexes {
        delete_table(store, freelist, page1, idx_schema_rowid)?;
    }
    delete_table(store, freelist, page1, schema_rowid)?;

    // 3. Reclaim every owned page via Phase 2.3 `free_page`.
    for pg in owned_pages {
        if pg > 1 {
            let pid = page_id(pg)?;
            free_page(store, freelist, pid)?;
        }
    }

    Ok(true)
}

/// Executes `CREATE [UNIQUE] INDEX [IF NOT EXISTS]`, allocating a fresh leaf
/// index B-tree (`0x0A`) root page via Phase 2.3 `alloc_page`, backfilling all
/// existing table rows using SQLite3 standard index key encoding `(cols..., rowid)`
/// (enforcing `UNIQUE` if requested), and inserting the `sqlite_schema` entry.
pub fn exec_create_index<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    stmt: &BoundCreateIndex,
    canonical_sql: &str,
) -> Result<bool, SqlError> {
    if stmt.already_exists {
        if stmt.stmt.if_not_exists {
            return Ok(false);
        }
        return Err(SqlError::Bind(format!(
            "index {} already exists",
            stmt.stmt.name
        )));
    }

    let table = stmt.table.as_ref().ok_or_else(|| {
        SqlError::Bind(format!("no such table: {}", stmt.stmt.table))
    })?;

    let page_size = store.page_size();
    let reserved_bytes = store.reserved_bytes();

    // 1. Allocate a fresh page via Phase 2.3 freelist.
    let alloc = alloc_page(store, freelist)?;
    let idx_root = alloc.page;

    // 2. Initialize the new page as an empty Leaf Index B-tree (`0x0A`).
    init_empty_btree_page(store, idx_root, PageKind::LeafIndex, page_size, reserved_bytes)?;

    // 3. Backfill all existing rows from the table into the new index B-tree.
    let bound_index = BoundIndex {
        name: stmt.stmt.name.clone(),
        table_name: table.name.clone(),
        rootpage: idx_root.get(),
        unique: stmt.stmt.unique,
        columns: stmt.columns.clone(),
    };

    let tbl_root = PageNo::new(table.rootpage)
        .map_err(|e| SqlError::Corrupt(format!("invalid rootpage {}: {e:?}", table.rootpage)))?;
    let existing_rows = scan_table(store, tbl_root, KeyBound::Unbounded, KeyBound::Unbounded)?;

    for (rowid, payload) in existing_rows {
        let values = decode_table_row(table, rowid, &payload)?;
        if bound_index.unique
            && find_unique_conflict(store, &bound_index, rowid, &values)?.is_some()
        {
            return Err(SqlError::Constraint(format!(
                "UNIQUE constraint failed: index '{}' on table '{}'",
                bound_index.name, table.name
            )));
        }
        let key_bytes = encode_index_key(&bound_index.columns, rowid, &values)?;
        insert_index_binary(store, freelist, idx_root, &key_bytes)?;
    }

    // 4. Insert 5-column `sqlite_schema` record into page 1.
    insert_schema_row(
        store,
        freelist,
        "index",
        &stmt.stmt.name,
        &table.name,
        idx_root.get(),
        canonical_sql,
    )?;

    Ok(true)
}

/// Executes `DROP INDEX [IF EXISTS]`, reclaiming all B-tree and overflow pages
/// owned by the index via Phase 2.3 `free_page` and deleting its `sqlite_schema`
/// row from page 1.
pub fn exec_drop_index<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    stmt: &BoundDropIndex,
) -> Result<bool, SqlError> {
    let Some(ref schema) = stmt.existing else {
        if stmt.if_exists {
            return Ok(false);
        }
        return Err(SqlError::Bind(format!("no such index: {}", stmt.name)));
    };
    let schema_rowid = stmt.schema_rowid.ok_or_else(|| {
        SqlError::Corrupt(format!(
            "index '{}' missing from sqlite_schema entries",
            schema.name
        ))
    })?;

    // 1. Collect all physical pages owned by this index's B-tree.
    let mut owned_pages = BTreeSet::new();
    if schema.rootpage > 1 {
        collect_tree_pages(store, schema.rootpage, &mut owned_pages)?;
    }

    // 2. Delete the index's entry from page-1 `sqlite_schema`.
    let page1 = PageNo::new(1)?;
    delete_table(store, freelist, page1, schema_rowid)?;

    // 3. Reclaim every owned page via Phase 2.3 `free_page`.
    for pg in owned_pages {
        if pg > 1 {
            let pid = page_id(pg)?;
            free_page(store, freelist, pid)?;
        }
    }

    Ok(true)
}

/// Executes `CREATE VIEW [IF NOT EXISTS]`, inserting a 5-column `view` entry
/// with `rootpage = 0` into page-1 `sqlite_schema`.
pub fn exec_create_view<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    stmt: &BoundCreateView,
) -> Result<bool, SqlError> {
    if stmt.already_exists {
        if stmt.stmt.if_not_exists {
            return Ok(false);
        }
        return Err(SqlError::Bind(format!(
            "view {} already exists",
            stmt.stmt.name
        )));
    }

    insert_schema_row(
        store,
        freelist,
        "view",
        &stmt.stmt.name,
        &stmt.stmt.name,
        0,
        &stmt.stmt.raw_sql,
    )?;

    Ok(true)
}

/// Executes `DROP VIEW [IF EXISTS]`, deleting the view's `sqlite_schema` entry
/// from page 1.
pub fn exec_drop_view<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    stmt: &BoundDropView,
) -> Result<bool, SqlError> {
    let Some(ref schema) = stmt.existing else {
        if stmt.if_exists {
            return Ok(false);
        }
        return Err(SqlError::Bind(format!("no such view: {}", stmt.name)));
    };
    let schema_rowid = stmt.schema_rowid.ok_or_else(|| {
        SqlError::Corrupt(format!(
            "view '{}' missing from sqlite_schema entries",
            schema.name
        ))
    })?;

    let page1 = PageNo::new(1)?;
    delete_table(store, freelist, page1, schema_rowid)?;
    Ok(true)
}

fn init_empty_btree_page<S: BTreePageStoreMut>(
    store: &mut S,
    rootpage: PageNo,
    kind: PageKind,
    page_size: u32,
    reserved_bytes: u8,
) -> Result<(), SqlError> {
    let cfg = PageConfig::new(page_size, reserved_bytes, false)?;
    let empty_leaf = SlottedPage {
        cfg,
        kind,
        cell_content_start: cfg.usable_size() as u32,
        right_most_child: None,
        page_one_header: Vec::new(),
        reserved_trailer: vec![0u8; reserved_bytes as usize],
        freeblocks: Vec::new(),
        fragmented_free_bytes: 0,
        cells: Vec::new(),
    };
    let encoded_page = encode_page(&empty_leaf)?;
    store.write_btree_page(rootpage.get(), &encoded_page)?;
    Ok(())
}

fn insert_schema_row<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    obj_type: &str,
    name: &str,
    tbl_name: &str,
    rootpage: u32,
    canonical_sql: &str,
) -> Result<(), SqlError> {
    let page1 = PageNo::new(1)?;
    let existing_schema = scan_table(store, page1, KeyBound::Unbounded, KeyBound::Unbounded)?;
    let next_rowid = existing_schema
        .last()
        .map(|(id, _)| id.saturating_add(1))
        .unwrap_or(1);

    let clean_sql = canonical_sql.trim().trim_end_matches(';').trim();
    let record_vals = [
        RecordValue::Text(obj_type.as_bytes().to_vec()),
        RecordValue::Text(name.as_bytes().to_vec()),
        RecordValue::Text(tbl_name.as_bytes().to_vec()),
        RecordValue::Integer(i64::from(rootpage)),
        RecordValue::Text(clean_sql.as_bytes().to_vec()),
    ];
    let payload = encode_record(&record_vals)?;
    insert_table(store, freelist, page1, next_rowid, &payload)?;
    Ok(())
}

/// Iteratively collects all B-tree pages and overflow-chain pages reachable from `rootpage`.
fn collect_tree_pages<S: BTreePageStoreMut>(
    store: &mut S,
    rootpage: u32,
    out: &mut BTreeSet<u32>,
) -> Result<(), SqlError> {
    let page_size = store.page_size();
    let reserved_bytes = store.reserved_bytes();
    let usable_size = page_size.saturating_sub(u32::from(reserved_bytes)) as usize;
    let page_count = vsqlite_core::BTreePageStore::page_count(store);

    let mut stack = vec![rootpage];
    while let Some(pg) = stack.pop() {
        if pg <= 1 || pg > page_count || !out.insert(pg) {
            continue;
        }
        let raw = store.read_btree_page(pg)?;
        let cfg = PageConfig::new(page_size, reserved_bytes, false)?;
        let slotted = decode_page(cfg, &raw)?;
        for slot in &slotted.cells {
            let parsed = parse_cell(slotted.kind, usable_size, &slot.data)?;
            match parsed {
                ParsedCell::InteriorTable { left_child, .. } => {
                    stack.push(left_child);
                }
                ParsedCell::LeafTable { overflow_page, .. } => {
                    if let Some(first_ovf) = overflow_page {
                        collect_overflow_chain(store, first_ovf, page_count, out)?;
                    }
                }
                ParsedCell::InteriorIndex {
                    left_child,
                    overflow_page,
                    ..
                } => {
                    stack.push(left_child);
                    if let Some(first_ovf) = overflow_page {
                        collect_overflow_chain(store, first_ovf, page_count, out)?;
                    }
                }
                ParsedCell::LeafIndex { overflow_page, .. } => {
                    if let Some(first_ovf) = overflow_page {
                        collect_overflow_chain(store, first_ovf, page_count, out)?;
                    }
                }
            }
        }
        if let Some(rmc) = slotted.right_most_child {
            stack.push(rmc);
        }
    }
    Ok(())
}

fn collect_overflow_chain<S: BTreePageStoreMut>(
    store: &mut S,
    first_page: u32,
    page_count: u32,
    out: &mut BTreeSet<u32>,
) -> Result<(), SqlError> {
    let mut cur = first_page;
    let mut fuel = page_count as usize;
    while cur != 0 {
        if fuel == 0 || cur == 1 || cur > page_count || !out.insert(cur) {
            return Err(SqlError::Corrupt(format!(
                "corrupt overflow chain at page {cur}"
            )));
        }
        fuel -= 1;
        let raw = store.read_btree_page(cur)?;
        if raw.len() < 4 {
            return Err(SqlError::Corrupt("short overflow page".into()));
        }
        cur = u32::from_be_bytes([raw[0], raw[1], raw[2], raw[3]]);
    }
    Ok(())
}
