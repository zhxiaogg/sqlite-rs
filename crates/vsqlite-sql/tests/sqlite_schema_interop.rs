use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use vsqlite_core::{
    alloc_cell, encode_header, encode_leaf_table_cell, encode_page, encode_record, DatabaseHeader,
    PageConfig, PageKind, RecordValue, SlottedPage, SQLITE_HEADER_SIZE,
};
use vsqlite_sql::{load_catalog_from_bytes, Affinity, SchemaObjectKind, SqlError};

static NEXT_TEMP_ID: AtomicUsize = AtomicUsize::new(0);

struct TempDb {
    path: PathBuf,
}

impl TempDb {
    fn new(name: &str) -> Self {
        let id = NEXT_TEMP_ID.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("vsqlite_sql_{name}_{pid}_{id}.db"));
        let _ = std::fs::remove_file(&path);
        Self { path }
    }

    fn exec_sql(&self, sql: &str) -> Vec<u8> {
        let output = Command::new("sqlite3")
            .arg(&self.path)
            .arg(sql)
            .output()
            .expect("failed to execute sqlite3 CLI");
        assert!(
            output.status.success(),
            "sqlite3 failed (status={}): stdout={} stderr={}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        std::fs::read(&self.path).expect("failed to read generated sqlite3 db file")
    }
}

impl Drop for TempDb {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

fn default_header(page_size: u32, database_size_pages: u32) -> DatabaseHeader {
    DatabaseHeader {
        page_size,
        write_version: 1,
        read_version: 1,
        reserved_space: 0,
        file_change_counter: 1,
        database_size_pages,
        first_freelist_trunk_page: 0,
        total_freelist_pages: 0,
        schema_cookie: 1,
        schema_format: 4,
        default_page_cache_size: 0,
        largest_root_btree_page: 0,
        text_encoding: 1,
        user_version: 0,
        incremental_vacuum_mode: 0,
        application_id: 0,
        version_valid_for: 1,
        sqlite_version_number: 3051000,
    }
}

fn build_single_page_schema_db(page_size: u32, rows: &[(i64, Vec<RecordValue>)]) -> Vec<u8> {
    let mut header_bytes = [0u8; SQLITE_HEADER_SIZE];
    encode_header(&default_header(page_size, 1), &mut header_bytes).expect("encode_header");

    let cfg = PageConfig::new(page_size, 0, true).expect("PageConfig::new");
    let mut page = SlottedPage::new_empty(cfg, PageKind::LeafTable, None).expect("new_empty");
    page.page_one_header = header_bytes.to_vec();

    let usable = cfg.usable_size();
    for (idx, (rowid, values)) in rows.iter().enumerate() {
        let payload = encode_record(values).expect("encode_record");
        let cell = encode_leaf_table_cell(usable, payload.len() as u64, *rowid, &payload, None)
            .expect("encode_leaf_table_cell");
        page = alloc_cell(&page, idx, &cell).expect("alloc_cell");
    }

    encode_page(&page).expect("encode_page")
}

#[test]
fn empty_bytes_yields_empty_catalog() {
    let catalog = load_catalog_from_bytes(&[]).expect("empty db should succeed");
    assert!(catalog.entries().is_empty());
    assert_eq!(catalog.tables().count(), 0);
    assert_eq!(catalog.indexes().count(), 0);
    assert_eq!(catalog.views().count(), 0);
    assert!(catalog.table("anything").is_none());
}

#[test]
fn rich_schema_sqlite3_interop() {
    let db = TempDb::new("rich_schema");
    let bytes = db.exec_sql(
        r#"
        CREATE TABLE Users (
            id INTEGER PRIMARY KEY,
            email VARCHAR(100) NOT NULL UNIQUE,
            avatar BLOB,
            score REAL,
            rating DOUBLE PRECISION,
            balance DECIMAL(10, 2) NOT NULL,
            misc
        );
        CREATE TABLE Orders (
            order_id INTEGER PRIMARY KEY,
            user_id INTEGER NOT NULL,
            note TEXT
        );
        CREATE INDEX idx_orders_user ON Orders(user_id);
        CREATE UNIQUE INDEX idx_orders_user_note ON Orders(user_id, note) WHERE note IS NOT NULL;
        CREATE VIEW ActiveUsers AS SELECT id, email FROM Users WHERE score > 0;
        CREATE TRIGGER trg_users_insert AFTER INSERT ON Users BEGIN SELECT 1; END;
        "#,
    );

    let catalog = load_catalog_from_bytes(&bytes).expect("valid rich schema must load");

    // Verify table lookup is ASCII case-insensitive.
    let users = catalog.table("users").expect("Users table present");
    assert_eq!(users.name, "Users");
    assert_eq!(catalog.table("USERS"), Some(users));
    assert!(users.rootpage > 0);
    assert!(!users.without_rowid);

    // Verify column metadata and SQLite affinities.
    assert_eq!(users.columns.len(), 7);

    let id = &users.columns[0];
    assert_eq!(id.name, "id");
    assert_eq!(id.affinity, Affinity::Integer);
    assert!(id.is_primary_key);
    assert!(id.is_integer_primary_key);

    let email = &users.columns[1];
    assert_eq!(email.name, "email");
    assert_eq!(email.affinity, Affinity::Text);
    assert!(email.not_null);
    assert!(email.unique);
    assert!(!email.is_primary_key);

    let avatar = &users.columns[2];
    assert_eq!(avatar.name, "avatar");
    assert_eq!(avatar.affinity, Affinity::Blob);

    let score = &users.columns[3];
    assert_eq!(score.name, "score");
    assert_eq!(score.affinity, Affinity::Real);

    let rating = &users.columns[4];
    assert_eq!(rating.name, "rating");
    assert_eq!(rating.affinity, Affinity::Real);

    let balance = &users.columns[5];
    assert_eq!(balance.name, "balance");
    assert_eq!(balance.affinity, Affinity::Numeric);
    assert!(balance.not_null);

    let misc = &users.columns[6];
    assert_eq!(misc.name, "misc");
    assert_eq!(misc.type_name, None);
    assert_eq!(misc.affinity, Affinity::Blob);

    // UNIQUE constraint generates an autoindex with sql = NULL.
    let user_indexes = catalog.indexes_for_table("USERS");
    assert_eq!(user_indexes.len(), 1);
    assert!(user_indexes[0].name.starts_with("sqlite_autoindex_Users_"));
    assert!(user_indexes[0].unique);
    assert!(user_indexes[0].sql.is_none());
    assert!(user_indexes[0].ddl.is_none());
    assert!(user_indexes[0].rootpage > 0);

    // Explicit indexes on Orders (including partial unique index).
    let order_indexes = catalog.indexes_for_table("orders");
    assert_eq!(order_indexes.len(), 2);

    let idx_plain = catalog
        .index("IDX_ORDERS_USER")
        .expect("idx_orders_user present");
    assert!(!idx_plain.unique);
    assert!(idx_plain.sql.is_some());
    assert!(idx_plain.ddl.is_some());
    assert!(idx_plain.rootpage > 0);

    let idx_partial = catalog
        .index("idx_orders_user_note")
        .expect("idx_orders_user_note present");
    assert!(idx_partial.unique);
    let partial_ddl = idx_partial.ddl.as_ref().expect("partial index DDL parsed");
    assert!(partial_ddl.where_clause.is_some());

    // View lookup is ASCII case-insensitive.
    let view = catalog
        .view("activeusers")
        .expect("ActiveUsers view present");
    assert_eq!(view.name, "ActiveUsers");
    assert!(view.sql.contains("SELECT"));

    // Trigger is recorded in raw entries.
    assert!(catalog.entries().iter().any(|e| {
        e.kind == SchemaObjectKind::Trigger
            && e.name == "trg_users_insert"
            && e.tbl_name == "Users"
    }));
}

#[test]
fn without_rowid_and_autoincrement_sqlite3_interop() {
    let db = TempDb::new("without_rowid_autoinc");
    let bytes = db.exec_sql(
        r#"
        CREATE TABLE kv (
            k TEXT PRIMARY KEY,
            v BLOB NOT NULL
        ) WITHOUT ROWID;
        CREATE TABLE events (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            payload TEXT
        );
        "#,
    );

    let catalog = load_catalog_from_bytes(&bytes).expect("schema with WITHOUT ROWID/AUTOINCREMENT");

    let kv = catalog.table("kv").expect("kv table present");
    assert!(kv.without_rowid);
    assert!(kv.rootpage > 0);
    assert_eq!(kv.columns.len(), 2);
    assert!(kv.columns[0].is_primary_key);
    assert!(!kv.columns[0].is_integer_primary_key);
    assert!(kv.columns[1].not_null);

    let events = catalog.table("events").expect("events table present");
    assert!(!events.without_rowid);
    assert!(events.rootpage > 0);
    assert!(events.columns[0].is_integer_primary_key);

    // SQLite creates `sqlite_sequence` automatically for AUTOINCREMENT tables.
    let seq = catalog
        .table("sqlite_sequence")
        .expect("sqlite_sequence table present");
    assert!(seq.rootpage > 0);
    assert_eq!(seq.columns.len(), 2);
}

#[test]
fn overflow_sized_ddl_on_512_byte_page() {
    let db = TempDb::new("overflow_ddl");
    let cols: Vec<String> = (0..45)
        .map(|i| format!("column_with_a_long_descriptive_name_{i:02} VARCHAR(128) NOT NULL"))
        .collect();
    let sql = format!(
        "PRAGMA page_size = 512;\nCREATE TABLE wide_table ({});",
        cols.join(", ")
    );
    let bytes = db.exec_sql(&sql);
    assert!(
        bytes.len() > 512 * 2,
        "expected overflow pages beyond page 1, got {} bytes",
        bytes.len()
    );

    let catalog = load_catalog_from_bytes(&bytes).expect("overflow sqlite_schema must load");
    let wide = catalog.table("wide_table").expect("wide_table present");
    assert_eq!(wide.columns.len(), 45);
    assert!(wide.rootpage > 0);
    assert!(wide.sql.len() > 512);
}

#[test]
fn corrupt_header_and_truncated_image() {
    // Truncated header (< 100 bytes).
    let err = load_catalog_from_bytes(&[0u8; 50]).expect_err("truncated header must fail");
    assert!(matches!(err, SqlError::Corrupt(_)), "got {err:?}");

    // Corrupt magic header.
    let mut bad_magic = build_single_page_schema_db(4096, &[]);
    bad_magic[0] = b'X';
    let err = load_catalog_from_bytes(&bad_magic).expect_err("corrupt magic must fail");
    assert!(matches!(err, SqlError::Corrupt(_)), "got {err:?}");

    // Valid header claiming 4096-byte page, truncated file.
    let valid = build_single_page_schema_db(4096, &[]);
    let err = load_catalog_from_bytes(&valid[..500]).expect_err("truncated page must fail");
    assert!(matches!(err, SqlError::Corrupt(_)), "got {err:?}");
}

#[test]
fn malformed_sqlite_schema_rows_return_corrupt() {
    let cases: &[(&str, Vec<RecordValue>)] = &[
        (
            "wrong column count (3 instead of 5)",
            vec![
                RecordValue::Text(b"table".to_vec()),
                RecordValue::Text(b"t".to_vec()),
                RecordValue::Text(b"t".to_vec()),
            ],
        ),
        (
            "unknown type",
            vec![
                RecordValue::Text(b"bogus".to_vec()),
                RecordValue::Text(b"t".to_vec()),
                RecordValue::Text(b"t".to_vec()),
                RecordValue::Integer(1),
                RecordValue::Null,
            ],
        ),
        (
            "non-TEXT name",
            vec![
                RecordValue::Text(b"table".to_vec()),
                RecordValue::Integer(42),
                RecordValue::Text(b"t".to_vec()),
                RecordValue::Integer(1),
                RecordValue::Text(b"CREATE TABLE t (a INT)".to_vec()),
            ],
        ),
        (
            "negative rootpage",
            vec![
                RecordValue::Text(b"table".to_vec()),
                RecordValue::Text(b"t".to_vec()),
                RecordValue::Text(b"t".to_vec()),
                RecordValue::Integer(-1),
                RecordValue::Text(b"CREATE TABLE t (a INT)".to_vec()),
            ],
        ),
        (
            "rootpage exceeds page_count",
            vec![
                RecordValue::Text(b"table".to_vec()),
                RecordValue::Text(b"t".to_vec()),
                RecordValue::Text(b"t".to_vec()),
                RecordValue::Integer(99),
                RecordValue::Text(b"CREATE TABLE t (a INT)".to_vec()),
            ],
        ),
        (
            "invalid UTF-8 in sql",
            vec![
                RecordValue::Text(b"table".to_vec()),
                RecordValue::Text(b"t".to_vec()),
                RecordValue::Text(b"t".to_vec()),
                RecordValue::Integer(1),
                RecordValue::Text(vec![0xFF, 0xFE, 0xFD]),
            ],
        ),
        (
            "malformed DDL SQL",
            vec![
                RecordValue::Text(b"table".to_vec()),
                RecordValue::Text(b"t".to_vec()),
                RecordValue::Text(b"t".to_vec()),
                RecordValue::Integer(1),
                RecordValue::Text(b"CREATE TABLE (((".to_vec()),
            ],
        ),
    ];

    for (label, row) in cases {
        let db = build_single_page_schema_db(4096, &[(1, row.clone())]);
        let err = load_catalog_from_bytes(&db)
            .expect_err(&format!("case '{label}' must return Err(Corrupt)"));
        assert!(
            matches!(err, SqlError::Corrupt(_)),
            "case '{label}' returned unexpected error: {err:?}"
        );
    }
}

#[test]
fn deterministic_byte_mutation_fuzz_never_panics() {
    let db = TempDb::new("fuzz_seed");
    let seed = db.exec_sql(
        r#"
        CREATE TABLE items (id INTEGER PRIMARY KEY, name TEXT NOT NULL UNIQUE, price REAL);
        CREATE INDEX idx_items_price ON items(price);
        CREATE VIEW v_items AS SELECT id, name FROM items;
        "#,
    );
    assert!(load_catalog_from_bytes(&seed).is_ok());

    // Flip every byte across the 100-byte header and the first page (up to page size).
    let page_limit = seed.len().min(4096);
    let mut buf = seed.clone();
    for i in 0..page_limit {
        for xor in [0x01u8, 0x55, 0xFF] {
            let orig = buf[i];
            buf[i] = orig ^ xor;
            let _ = load_catalog_from_bytes(&buf);
            buf[i] = orig;
        }
    }

    // Also test a deterministic xorshift64 multi-byte mutation pass.
    let mut state: u64 = 0xDEAD_BEEF_CAFE_BABE;
    let mut next_u64 = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for _ in 0..500 {
        let mut mutated = seed.clone();
        let flips = (next_u64() % 5) + 1;
        for _ in 0..flips {
            let pos = (next_u64() as usize) % mutated.len();
            mutated[pos] ^= (next_u64() & 0xFF) as u8;
        }
        let _ = load_catalog_from_bytes(&mutated);
    }
}
