//! Total, panic-free loader for SQLite3 page-1 `sqlite_schema` B-tree.
//!
//! Reads the page-1 Table B+Tree via `vsqlite-core`'s verified `validate_tree_binary`,
//! `scan_table`, and `decode_record`, validating every 5-column schema row and
//! parsing table/index/view DDL into strongly typed catalog metadata.

use std::collections::BTreeMap;

use vsqlite_core::{
    decode_header, decode_record, scan_table, validate_tree_binary, BTreePageStore, KeyBound,
    PageNo, PageSliceStore, RecordValue, TreeKind, SQLITE_HEADER_SIZE,
};

use crate::ast::{ColumnConstraint, CreateIndexStmt, CreateTableStmt, CreateViewStmt, Statement};
use crate::parser::parse_statement;
use crate::value::Affinity;
use crate::SqlError;

/// Kind of object recorded in `sqlite_schema.type`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SchemaObjectKind {
    Table,
    Index,
    View,
    Trigger,
}

impl SchemaObjectKind {
    /// Parses the canonical lowercase `sqlite_schema.type` string.
    pub fn parse(s: &str) -> Result<Self, SqlError> {
        match s {
            "table" => Ok(SchemaObjectKind::Table),
            "index" => Ok(SchemaObjectKind::Index),
            "view" => Ok(SchemaObjectKind::View),
            "trigger" => Ok(SchemaObjectKind::Trigger),
            other => Err(SqlError::Corrupt(format!(
                "unknown sqlite_schema.type '{other}'"
            ))),
        }
    }
}

/// A validated raw row from page-1 `sqlite_schema`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SchemaEntry {
    pub rowid: i64,
    pub kind: SchemaObjectKind,
    pub name: String,
    pub tbl_name: String,
    pub rootpage: u32,
    pub sql: Option<String>,
}

/// Resolved column metadata for a table in the [`Catalog`].
#[derive(Debug, Clone, PartialEq)]
pub struct SchemaColumn {
    pub name: String,
    pub type_name: Option<String>,
    pub affinity: Affinity,
    pub is_primary_key: bool,
    pub is_integer_primary_key: bool,
    pub not_null: bool,
    pub unique: bool,
}

/// Resolved table metadata in the [`Catalog`].
#[derive(Debug, Clone, PartialEq)]
pub struct TableSchema {
    pub name: String,
    pub rootpage: u32,
    pub columns: Vec<SchemaColumn>,
    pub without_rowid: bool,
    pub sql: String,
    pub ddl: CreateTableStmt,
}

/// Resolved index metadata in the [`Catalog`].
#[derive(Debug, Clone, PartialEq)]
pub struct IndexSchema {
    pub name: String,
    pub table_name: String,
    pub rootpage: u32,
    pub unique: bool,
    pub sql: Option<String>,
    pub ddl: Option<CreateIndexStmt>,
}

/// Resolved view metadata in the [`Catalog`].
#[derive(Debug, Clone, PartialEq)]
pub struct ViewSchema {
    pub name: String,
    pub sql: String,
    pub ddl: CreateViewStmt,
}

/// In-memory database schema catalog loaded from page-1 `sqlite_schema`.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Catalog {
    entries: Vec<SchemaEntry>,
    tables: BTreeMap<String, TableSchema>,
    indexes: BTreeMap<String, IndexSchema>,
    views: BTreeMap<String, ViewSchema>,
}

impl Catalog {
    /// Returns all raw `sqlite_schema` entries in ascending `rowid` order.
    pub fn entries(&self) -> &[SchemaEntry] {
        &self.entries
    }

    /// Looks up a table by name (ASCII case-insensitive, matching SQLite).
    pub fn table(&self, name: &str) -> Option<&TableSchema> {
        self.tables.get(&name.to_ascii_lowercase())
    }

    /// Looks up an index by name (ASCII case-insensitive).
    pub fn index(&self, name: &str) -> Option<&IndexSchema> {
        self.indexes.get(&name.to_ascii_lowercase())
    }

    /// Looks up a view by name (ASCII case-insensitive).
    pub fn view(&self, name: &str) -> Option<&ViewSchema> {
        self.views.get(&name.to_ascii_lowercase())
    }

    /// Returns all tables in the catalog.
    pub fn tables(&self) -> impl Iterator<Item = &TableSchema> {
        self.tables.values()
    }

    /// Returns all indexes in the catalog.
    pub fn indexes(&self) -> impl Iterator<Item = &IndexSchema> {
        self.indexes.values()
    }

    /// Returns all indexes belonging to `table_name` (ASCII case-insensitive).
    pub fn indexes_for_table<'a>(&'a self, table_name: &'a str) -> Vec<&'a IndexSchema> {
        self.indexes
            .values()
            .filter(|idx| idx.table_name.eq_ignore_ascii_case(table_name))
            .collect()
    }

    /// Returns all views in the catalog.
    pub fn views(&self) -> impl Iterator<Item = &ViewSchema> {
        self.views.values()
    }
}

/// Loads and validates the `sqlite_schema` catalog from raw SQLite3 database bytes.
///
/// An empty byte slice (`&[]`) yields an empty [`Catalog`]. Any non-empty image with
/// a corrupt header, corrupt page-1 B-tree, or malformed `sqlite_schema` row returns
/// `Err(SqlError::Corrupt(_))` without panicking.
pub fn load_catalog_from_bytes(db_bytes: &[u8]) -> Result<Catalog, SqlError> {
    if db_bytes.is_empty() {
        return Ok(Catalog::default());
    }
    if db_bytes.len() < SQLITE_HEADER_SIZE {
        return Err(SqlError::Corrupt(
            "database image smaller than 100-byte SQLite header".into(),
        ));
    }
    let header = decode_header(&db_bytes[..SQLITE_HEADER_SIZE])
        .map_err(|e| SqlError::Corrupt(format!("invalid SQLite header: {e:?}")))?;
    let page_size = header.page_size as usize;
    let usable_size = page_size
        .checked_sub(header.reserved_space as usize)
        .ok_or_else(|| SqlError::Corrupt("reserved_space exceeds page_size".into()))?;
    if db_bytes.len() < page_size {
        return Err(SqlError::Corrupt(
            "database image smaller than one full page".into(),
        ));
    }
    let mut store = PageSliceStore::new(db_bytes, page_size, usable_size)
        .map_err(|e| SqlError::Corrupt(format!("invalid page slice store: {e:?}")))?;
    load_catalog(&mut store)
}

/// Loads and validates the page-1 `sqlite_schema` catalog from any [`BTreePageStore`].
pub fn load_catalog<S: BTreePageStore>(store: &mut S) -> Result<Catalog, SqlError> {
    if store.page_count() == 0 {
        return Ok(Catalog::default());
    }
    let root = PageNo::new(1)
        .map_err(|e| SqlError::Corrupt(format!("invalid page 1: {e:?}")))?;
    let _validated = validate_tree_binary(store, root, TreeKind::Table)
        .map_err(|e| SqlError::Corrupt(format!("page-1 sqlite_schema B-tree corrupt: {e:?}")))?;

    let rows = scan_table(store, root, KeyBound::Unbounded, KeyBound::Unbounded)
        .map_err(|e| SqlError::Corrupt(format!("failed to scan sqlite_schema: {e:?}")))?;

    let mut catalog = Catalog::default();
    let page_count = store.page_count();

    for (rowid, payload) in rows {
        let record = decode_record(&payload).map_err(|e| {
            SqlError::Corrupt(format!(
                "corrupt sqlite_schema record at rowid {rowid}: {e:?}"
            ))
        })?;
        let entry = parse_schema_entry(rowid, &record, page_count)?;
        register_entry(&mut catalog, entry)?;
    }

    Ok(catalog)
}

fn parse_schema_entry(
    rowid: i64,
    record: &[RecordValue],
    page_count: u32,
) -> Result<SchemaEntry, SqlError> {
    if record.len() != 5 {
        return Err(SqlError::Corrupt(format!(
            "sqlite_schema rowid {rowid} has {} columns (expected 5)",
            record.len()
        )));
    }

    let kind_str = expect_text(&record[0], "type", rowid)?;
    let kind = SchemaObjectKind::parse(&kind_str)?;
    let name = expect_text(&record[1], "name", rowid)?;
    let tbl_name = expect_text(&record[2], "tbl_name", rowid)?;

    let rootpage_i64 = match &record[3] {
        RecordValue::Integer(n) => *n,
        other => {
            return Err(SqlError::Corrupt(format!(
                "sqlite_schema rowid {rowid} rootpage must be INTEGER, found {other:?}"
            )));
        }
    };
    let rootpage = u32::try_from(rootpage_i64).map_err(|_| {
        SqlError::Corrupt(format!(
            "sqlite_schema rowid {rowid} rootpage {rootpage_i64} out of u32 range"
        ))
    })?;
    if rootpage > page_count {
        return Err(SqlError::Corrupt(format!(
            "sqlite_schema rowid {rowid} rootpage {rootpage} exceeds page_count {page_count}"
        )));
    }

    let sql = match &record[4] {
        RecordValue::Null => None,
        RecordValue::Text(bytes) => {
            let s = std::str::from_utf8(bytes).map_err(|_| {
                SqlError::Corrupt(format!(
                    "sqlite_schema rowid {rowid} sql contains invalid UTF-8"
                ))
            })?;
            Some(s.to_owned())
        }
        other => {
            return Err(SqlError::Corrupt(format!(
                "sqlite_schema rowid {rowid} sql must be TEXT or NULL, found {other:?}"
            )));
        }
    };

    Ok(SchemaEntry {
        rowid,
        kind,
        name,
        tbl_name,
        rootpage,
        sql,
    })
}

fn expect_text(rv: &RecordValue, col_name: &str, rowid: i64) -> Result<String, SqlError> {
    match rv {
        RecordValue::Text(bytes) => std::str::from_utf8(bytes)
            .map(|s| s.to_owned())
            .map_err(|_| {
                SqlError::Corrupt(format!(
                    "sqlite_schema rowid {rowid} column '{col_name}' contains invalid UTF-8"
                ))
            }),
        other => Err(SqlError::Corrupt(format!(
            "sqlite_schema rowid {rowid} column '{col_name}' must be TEXT, found {other:?}"
        ))),
    }
}

fn register_entry(catalog: &mut Catalog, entry: SchemaEntry) -> Result<(), SqlError> {
    let key = entry.name.to_ascii_lowercase();
    match entry.kind {
        SchemaObjectKind::Table => {
            if let Some(ref sql) = entry.sql {
                match parse_statement(sql) {
                    Ok(Statement::CreateTable(ddl)) => {
                        let columns = build_schema_columns(&ddl);
                        let without_rowid = ddl.without_rowid;
                        let table = TableSchema {
                            name: entry.name.clone(),
                            rootpage: entry.rootpage,
                            columns,
                            without_rowid,
                            sql: sql.clone(),
                            ddl,
                        };
                        catalog.tables.insert(key, table);
                    }
                    Ok(_) => {
                        return Err(SqlError::Corrupt(format!(
                            "sqlite_schema table '{}' sql is not a CREATE TABLE statement",
                            entry.name
                        )));
                    }
                    Err(e) => {
                        return Err(SqlError::Corrupt(format!(
                            "sqlite_schema table '{}' has malformed DDL: {e}",
                            entry.name
                        )));
                    }
                }
            } else {
                return Err(SqlError::Corrupt(format!(
                    "sqlite_schema table '{}' has NULL sql",
                    entry.name
                )));
            }
        }
        SchemaObjectKind::Index => {
            let (unique, ddl) = if let Some(ref sql) = entry.sql {
                match parse_statement(sql) {
                    Ok(Statement::CreateIndex(idx_ddl)) => (idx_ddl.unique, Some(idx_ddl)),
                    Ok(_) => {
                        return Err(SqlError::Corrupt(format!(
                            "sqlite_schema index '{}' sql is not a CREATE INDEX statement",
                            entry.name
                        )));
                    }
                    Err(e) => {
                        return Err(SqlError::Corrupt(format!(
                            "sqlite_schema index '{}' has malformed DDL: {e}",
                            entry.name
                        )));
                    }
                }
            } else {
                // Auto-indexes created by SQLite for UNIQUE / PRIMARY KEY constraints have sql = NULL.
                (true, None)
            };
            let idx = IndexSchema {
                name: entry.name.clone(),
                table_name: entry.tbl_name.clone(),
                rootpage: entry.rootpage,
                unique,
                sql: entry.sql.clone(),
                ddl,
            };
            catalog.indexes.insert(key, idx);
        }
        SchemaObjectKind::View => {
            let sql = entry.sql.as_ref().ok_or_else(|| {
                SqlError::Corrupt(format!("sqlite_schema view '{}' has NULL sql", entry.name))
            })?;
            match parse_statement(sql) {
                Ok(Statement::CreateView(view_ddl)) => {
                    let view = ViewSchema {
                        name: entry.name.clone(),
                        sql: sql.clone(),
                        ddl: view_ddl,
                    };
                    catalog.views.insert(key, view);
                }
                Ok(_) => {
                    return Err(SqlError::Corrupt(format!(
                        "sqlite_schema view '{}' sql is not a CREATE VIEW statement",
                        entry.name
                    )));
                }
                Err(e) => {
                    return Err(SqlError::Corrupt(format!(
                        "sqlite_schema view '{}' has malformed DDL: {e}",
                        entry.name
                    )));
                }
            }
        }
        SchemaObjectKind::Trigger => {
            // Triggers are recorded in `catalog.entries` verbatim.
        }
    }
    catalog.entries.push(entry);
    Ok(())
}

fn build_schema_columns(ddl: &CreateTableStmt) -> Vec<SchemaColumn> {
    ddl.columns
        .iter()
        .map(|col| {
            let affinity = col
                .type_name
                .as_deref()
                .map(Affinity::from_type_name)
                .unwrap_or(Affinity::Blob);
            let is_primary_key = col
                .constraints
                .iter()
                .any(|c| matches!(c, ColumnConstraint::PrimaryKey { .. }));
            let is_integer_primary_key = is_primary_key
                && !ddl.without_rowid
                && col
                    .type_name
                    .as_deref()
                    .map(|t| t.trim().eq_ignore_ascii_case("INTEGER"))
                    .unwrap_or(false);
            let not_null = col
                .constraints
                .iter()
                .any(|c| matches!(c, ColumnConstraint::NotNull));
            let unique = col
                .constraints
                .iter()
                .any(|c| matches!(c, ColumnConstraint::Unique));

            SchemaColumn {
                name: col.name.clone(),
                type_name: col.type_name.clone(),
                affinity,
                is_primary_key,
                is_integer_primary_key,
                not_null,
                unique,
            }
        })
        .collect()
}
