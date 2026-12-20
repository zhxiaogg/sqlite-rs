//! Adversarial SQL and corrupted `.db`/`.db-wal` fuzz corpus for `vsqlite-sql`.
//!
//! Exercises the lexer (`tokenize`), parser (`parse_sql`), connection open/recovery
//! paths (`Connection::open_from_bytes`, `Connection::open_files`), and SQL
//! execution (`Connection::execute`) against hundreds of malformed, extreme,
//! deeply nested, seeded random, and structurally corrupted inputs.
//!
//! Every case must terminate cleanly with `Ok(_)` or `Err(_)` — zero panics
//! and zero hangs.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::time::{Duration, Instant};

use vsqlite_core::vfs::DiskFile;
use vsqlite_core::{
    encode_header, encode_page, DatabaseHeader, PageConfig, PageKind, SlottedPage,
    SQLITE_HEADER_SIZE,
};
use vsqlite_sql::{parse_sql, tokenize, Connection, SharedSimDisk, MAX_PARSE_DEPTH};

/// Simple deterministic xorshift64 PRNG so fuzz corpora are 100% reproducible.
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0x9E37_79B9_7F4A_7C15
        } else {
            seed
        })
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn next_usize(&mut self, upper: usize) -> usize {
        if upper == 0 {
            0
        } else {
            (self.next_u64() as usize) % upper
        }
    }

    fn next_u8(&mut self) -> u8 {
        self.next_u64() as u8
    }

    fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.next_usize(items.len())]
    }
}

/// Helper to build a nested wrapper like `((...expr...))`.
fn wrap_nested(open: &str, inner: &str, close: &str, depth: usize) -> String {
    let mut s = String::with_capacity(open.len() * depth + inner.len() + close.len() * depth);
    for _ in 0..depth {
        s.push_str(open);
    }
    s.push_str(inner);
    for _ in 0..depth {
        s.push_str(close);
    }
    s
}

/// Helper to repeat a prefix token `depth` times followed by `inner`.
fn repeat_prefix(prefix: &str, inner: &str, depth: usize) -> String {
    let mut s = String::with_capacity(prefix.len() * depth + inner.len());
    for _ in 0..depth {
        s.push_str(prefix);
    }
    s.push_str(inner);
    s
}

/// Initializes a minimal valid 4 KiB SQLite3 database header + empty page 1.
fn init_empty_sim_db(file: &mut SharedSimDisk) {
    let page_size = 4096u32;
    let header = DatabaseHeader {
        page_size,
        write_version: 2,
        read_version: 2,
        reserved_space: 0,
        file_change_counter: 1,
        database_size_pages: 1,
        first_freelist_trunk_page: 0,
        total_freelist_pages: 0,
        schema_cookie: 0,
        schema_format: 4,
        default_page_cache_size: 0,
        largest_root_btree_page: 0,
        text_encoding: 1,
        user_version: 0,
        incremental_vacuum_mode: 0,
        application_id: 0,
        version_valid_for: 1,
        sqlite_version_number: 3_051_000,
    };
    let mut hdr_bytes = [0u8; SQLITE_HEADER_SIZE];
    encode_header(&header, &mut hdr_bytes).expect("encode header");

    let cfg = PageConfig::new(page_size, 0, true).expect("page config");
    let page1 = SlottedPage {
        cfg,
        kind: PageKind::LeafTable,
        cell_content_start: cfg.usable_size() as u32,
        right_most_child: None,
        page_one_header: hdr_bytes.to_vec(),
        reserved_trailer: Vec::new(),
        freeblocks: Vec::new(),
        fragmented_free_bytes: 0,
        cells: Vec::new(),
    };
    let encoded = encode_page(&page1).expect("encode page 1");
    file.write_at(0, &encoded).expect("write page 1");
    file.sync().expect("sync page 1");
}

/// Builds a valid, populated SQLite3 `.db` file (checkpointed) and a separate
/// valid `.db` + `.db-wal` pair (with uncheckpointed WAL frames).
fn build_valid_db_and_wal() -> (Vec<u8>, Vec<u8>, Vec<u8>) {
    // 1. Checkpointed DB with tables, indexes, views, and rows.
    let mut db_chk = SharedSimDisk::new();
    init_empty_sim_db(&mut db_chk);
    let wal_chk = SharedSimDisk::new();
    {
        let mut conn = Connection::open_files(db_chk.clone(), wal_chk.clone(), wal_chk.clone())
            .expect("open valid db");
        conn.execute(
            "CREATE TABLE users (id INTEGER PRIMARY KEY, name TEXT NOT NULL, score REAL, tag BLOB)",
        )
        .expect("create users");
        conn.execute("CREATE INDEX idx_users_name ON users (name)")
            .expect("create index");
        conn.execute("CREATE VIEW v_users AS SELECT id, name FROM users WHERE id >= 1")
            .expect("create view");
        for i in 1..=25 {
            let sql = format!(
                "INSERT INTO users (id, name, score, tag) VALUES ({i}, 'user_{i}', {}.5, X'DEADBEEF')",
                i * 3
            );
            conn.execute(&sql).expect("insert user");
        }
        conn.execute("CREATE TABLE items (k INTEGER PRIMARY KEY, v TEXT)")
            .expect("create items");
        for i in 1..=15 {
            let sql = format!("INSERT INTO items (k, v) VALUES ({i}, 'val_{i}')");
            conn.execute(&sql).expect("insert item");
        }
        conn.checkpoint().expect("checkpoint db");
    }
    let checkpointed_db = db_chk.durable_bytes();

    // 2. Active DB + uncheckpointed WAL pair.
    let mut db_wal = SharedSimDisk::new();
    init_empty_sim_db(&mut db_wal);
    let wal_wal = SharedSimDisk::new();
    {
        let mut conn = Connection::open_files(db_wal.clone(), wal_wal.clone(), wal_wal.clone())
            .expect("open valid db+wal");
        conn.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, payload TEXT)")
            .expect("create t");
        conn.execute("CREATE INDEX idx_t_payload ON t (payload)")
            .expect("create idx_t");
        conn.execute("CREATE VIEW vt AS SELECT id, payload FROM t")
            .expect("create vt");
        for i in 1..=10 {
            let sql = format!("INSERT INTO t (id, payload) VALUES ({i}, 'row_{i}')");
            conn.execute(&sql).expect("insert t");
        }
        conn.checkpoint().expect("checkpoint base");
        // Write additional rows so WAL contains valid committed frames.
        for i in 11..=20 {
            let sql = format!("INSERT INTO t (id, payload) VALUES ({i}, 'wal_row_{i}')");
            conn.execute(&sql).expect("insert wal t");
        }
        conn.execute("UPDATE t SET payload = 'updated' WHERE id = 11")
            .expect("update wal t");
    }
    let base_db = db_wal.durable_bytes();
    let wal_bytes = wal_wal.durable_bytes();

    (checkpointed_db, base_db, wal_bytes)
}

/// Generates >= 300 distinct adversarial & malformed SQL strings.
fn build_adversarial_sql_corpus() -> Vec<String> {
    let mut seen = BTreeSet::new();
    let mut corpus = Vec::new();
    let mut push = |s: String| {
        if seen.insert(s.clone()) {
            corpus.push(s);
        }
    };

    // 1. Empty, whitespace-only, semicolons-only.
    for s in [
        "",
        " ",
        "\t\n\r ",
        ";",
        ";;;;;",
        " ; ; ; ",
        "-- comment only",
        "-- comment\n",
        "/* block comment */",
        "SELECT ; SELECT ;",
        "SELECT 1;;SELECT 2;;",
    ] {
        push(s.to_string());
    }

    // 2. Deeply nested parentheses (below, at, and far above MAX_PARSE_DEPTH).
    let below = MAX_PARSE_DEPTH.saturating_sub(2).max(1);
    for depth in [
        below,
        MAX_PARSE_DEPTH,
        MAX_PARSE_DEPTH + 1,
        MAX_PARSE_DEPTH + 16,
        MAX_PARSE_DEPTH * 2,
        MAX_PARSE_DEPTH * 4,
    ] {
        push(format!("SELECT {}", wrap_nested("(", "1", ")", depth)));
        push(format!("SELECT {}", wrap_nested("(", "1+2", ")", depth)));
        push(format!("SELECT {}", wrap_nested("(", "SELECT 1", ")", depth)));
        push(wrap_nested("(", "1", ")", depth));
        // Unbalanced open/close parens.
        push(format!("SELECT {}", "(".repeat(depth)));
        push(format!("SELECT 1{}", ")".repeat(depth)));
    }

    // 3. Deeply nested unary ops (`-`, `+`, `~`, `NOT`).
    for depth in [below, MAX_PARSE_DEPTH, MAX_PARSE_DEPTH + 10, MAX_PARSE_DEPTH * 2] {
        push(format!("SELECT {}1", repeat_prefix("-", "", depth)));
        push(format!("SELECT {}1", repeat_prefix("+", "", depth)));
        push(format!("SELECT {}1", repeat_prefix("~", "", depth)));
        push(format!("SELECT {}1", repeat_prefix("NOT ", "", depth)));
        push(format!("SELECT {}NULL", repeat_prefix("NOT ", "", depth)));
        push(format!("SELECT {}1", repeat_prefix("-+", "", depth)));
    }

    // 4. Deeply nested CASE WHEN ... THEN ... END, SELECT subqueries, UNION chains.
    for depth in [10, 40, MAX_PARSE_DEPTH + 5] {
        push(format!(
            "SELECT {}",
            wrap_nested("CASE WHEN 1 THEN ", "1", " ELSE 0 END", depth)
        ));
        push(format!(
            "SELECT {}",
            wrap_nested("(SELECT ", "1", ")", depth)
        ));
        let mut union_sql = String::from("SELECT 1");
        for _ in 0..depth {
            union_sql.push_str(" UNION SELECT 1");
        }
        push(union_sql);
        let mut union_all_sql = String::from("SELECT 1");
        for _ in 0..depth {
            union_all_sql.push_str(" UNION ALL SELECT 2");
        }
        push(union_all_sql);
    }

    // 5. Unclosed literals, identifiers, hex blobs, and block comments.
    for s in [
        "SELECT 'unclosed",
        "SELECT 'escaped '' quote",
        "SELECT '",
        "SELECT '''",
        "SELECT \"unclosed",
        "SELECT \"escaped \"\" ident",
        "SELECT `unclosed",
        "SELECT `escaped `` ident",
        "SELECT [unclosed",
        "SELECT [nested [ident",
        "SELECT X'ABCD",
        "SELECT X'",
        "SELECT x'ab",
        "SELECT X'ABC'",
        "SELECT X'A'",
        "SELECT X'ZZZZ'",
        "SELECT X'12GG'",
        "SELECT X'  '",
        "SELECT X'00\0FF'",
        "SELECT /* unclosed comment",
        "SELECT /* nested /* comment */",
        "SELECT 1 /* unclosed",
        "SELECT */",
        "CREATE TABLE 'unclosed (a INT)",
        "CREATE TABLE \"unclosed (a INT)",
        "CREATE TABLE [unclosed (a INT)",
    ] {
        push(s.to_string());
    }

    // 6. Extreme numbers & arithmetic edge cases.
    for s in [
        "SELECT 9223372036854775807",
        "SELECT -9223372036854775808",
        "SELECT 9223372036854775808",
        "SELECT -9223372036854775809",
        "SELECT 18446744073709551615",
        "SELECT 999999999999999999999999999999999",
        "SELECT -999999999999999999999999999999999",
        "SELECT 1e999",
        "SELECT -1e999",
        "SELECT 1e-999",
        "SELECT 1e+",
        "SELECT 1e-",
        "SELECT 1e",
        "SELECT 0x",
        "SELECT 0X",
        "SELECT 0xFFFFFFFFFFFFFFFF",
        "SELECT 0x1FFFFFFFFFFFFFFFF",
        "SELECT 0xZZZZ",
        "SELECT 1.2.3.4",
        "SELECT .",
        "SELECT ..",
        "SELECT 1.",
        "SELECT .1",
        "SELECT 1 / 0",
        "SELECT 1.0 / 0.0",
        "SELECT 1 % 0",
        "SELECT 0 / 0",
        "SELECT 0 % 0",
        "SELECT -9223372036854775808 / -1",
        "SELECT -9223372036854775808 % -1",
        "SELECT -(-9223372036854775808)",
        "SELECT -9223372036854775808 - 1",
        "SELECT 9223372036854775807 + 1",
        "SELECT 9223372036854775807 * 9223372036854775807",
        "SELECT -9223372036854775808 * -1",
        "SELECT ABS(-9223372036854775808)",
        "SELECT ABS(9223372036854775807)",
        "SELECT ABS(NULL)",
        "SELECT ABS('not_a_num')",
        "SELECT 1 << 64",
        "SELECT 1 << -1",
        "SELECT -1 >> 65",
        "SELECT 1 & NULL",
        "SELECT 1 | NULL",
        "SELECT ~(-9223372036854775808)",
    ] {
        push(s.to_string());
    }

    // 7. Weird/invalid tokens: NUL, control chars, non-ASCII/emoji, huge identifiers, 1000-col SELECT/VALUES.
    let huge_ident = "a".repeat(2048);
    let huge_str = "x".repeat(4096);
    let cols_1000 = (0..1000)
        .map(|i| i.to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let vals_1000 = (0..1000)
        .map(|i| format!("'{i}'"))
        .collect::<Vec<_>>()
        .join(", ");

    for s in [
        "SELECT 1\0; DROP TABLE t;",
        "\0\0\0\0",
        "SELECT '\0\x01\x02\x07\x08\x0b\x0c\x1f\x7f'",
        "\x01\x02\x03\x04SELECT 1",
        "SELECT '🔥🚀数据库测试 café naïve 日本語'",
        "CREATE TABLE \"🔥\" (\"λ\" INT, \"表\" TEXT)",
        "SELECT 🔥 FROM 🚀",
        "SELECT @param, $var, :named, ?1, ?0, ?999999, ?",
        "SELECT $",
        "SELECT :",
        "SELECT @",
        "SELECT \\",
        "SELECT `",
        "SELECT !",
        "SELECT !=!",
        "SELECT <==>",
        "SELECT ||||",
        "SELECT ---",
        "SELECT 1e999999999999999999999",
    ] {
        push(s.to_string());
    }
    push(format!("SELECT 1 AS {huge_ident}"));
    push(format!("CREATE TABLE {huge_ident} (c INT)"));
    push(format!("SELECT '{huge_str}'"));
    push(format!("SELECT {cols_1000}"));
    push(format!("VALUES ({vals_1000})"));
    push(format!("SELECT {cols_1000} FROM t"));

    // 8. Circular views & self-referencing views.
    for s in [
        "CREATE VIEW v_self AS SELECT * FROM v_self; SELECT * FROM v_self;",
        "CREATE VIEW v1 AS SELECT * FROM v2; CREATE VIEW v2 AS SELECT * FROM v1; SELECT * FROM v1;",
        "CREATE VIEW va AS SELECT * FROM vb; CREATE VIEW vb AS SELECT * FROM vc; CREATE VIEW vc AS SELECT * FROM va; SELECT * FROM va;",
        "CREATE VIEW v_self2 AS SELECT (SELECT * FROM v_self2); SELECT * FROM v_self2;",
        "SELECT * FROM v_self",
        "SELECT * FROM v1",
    ] {
        push(s.to_string());
    }

    // 9. Type/arity mismatches, unknown functions, invalid CAST/LIKE/PRAGMA/LIMIT/ZEROBLOB/SUBSTR.
    for s in [
        "SELECT NO_SUCH_FUNC(1, 2, 3)",
        "SELECT COALESCE()",
        "SELECT LENGTH()",
        "SELECT LENGTH(1, 2, 3)",
        "SELECT UPPER()",
        "SELECT LOWER(1, 2)",
        "SELECT ABS()",
        "SELECT ABS(1, 2)",
        "SELECT SUBSTR('abc')",
        "SELECT SUBSTR('abc', -9223372036854775808, 9223372036854775807)",
        "SELECT SUBSTR('abc', 9223372036854775807, -9223372036854775808)",
        "SELECT SUBSTR('abc', -9223372036854775808, -9223372036854775808)",
        "SELECT SUBSTR('abc', 0, -5)",
        "SELECT SUBSTR(X'010203', -9223372036854775808, 10)",
        "SELECT CAST(1 AS NO_SUCH_TYPE)",
        "SELECT CAST('abc' AS )",
        "SELECT CAST( AS INTEGER)",
        "SELECT CAST(X'010203' AS REAL)",
        "SELECT CAST(1e999 AS INTEGER)",
        "SELECT 'abc' LIKE 'a%' ESCAPE 'ab'",
        "SELECT 'abc' LIKE 'a%' ESCAPE ''",
        "SELECT 'abc' LIKE 'a%' ESCAPE NULL",
        "SELECT 'abc' LIKE 'a%' ESCAPE 123",
        "SELECT 'abc' LIKE '%a%b%c%'",
        "SELECT 'abc' GLOB '[a-z'",
        "SELECT 'abc' GLOB '*'",
        "PRAGMA",
        "PRAGMA nonexistent_pragma",
        "PRAGMA nonexistent_pragma = 42",
        "PRAGMA table_info()",
        "PRAGMA table_info(no_such_table)",
        "PRAGMA integrity_check = 'bogus'",
        "PRAGMA page_size = -1",
        "PRAGMA page_size = 0",
        "PRAGMA user_version = 'not_an_int'",
        "SELECT 1 LIMIT -1",
        "SELECT 1 LIMIT 0 OFFSET -1",
        "SELECT 1 LIMIT -9223372036854775808 OFFSET 9223372036854775807",
        "SELECT 1 LIMIT 'abc'",
        "SELECT 1 OFFSET 'xyz'",
        "SELECT 1 LIMIT 1, -5",
        "SELECT ZEROBLOB(-5)",
        "SELECT ZEROBLOB(-9223372036854775808)",
        "SELECT ZEROBLOB(999999999999)",
        "SELECT ZEROBLOB(9223372036854775807)",
        "SELECT ZEROBLOB('abc')",
        "SELECT ZEROBLOB()",
        "SELECT HEX(ZEROBLOB(0))",
        "SELECT RANDOMBLOB(-1)",
        "SELECT RANDOMBLOB(999999999999)",
        "SELECT TYPEOF()",
        "SELECT IFNULL(1)",
        "SELECT IFNULL(1, 2, 3)",
        "SELECT NULLIF(1)",
        "SELECT NULLIF(1, 2, 3)",
        "SELECT REPLACE('a', 'b')",
        "SELECT TRIM()",
        "SELECT INSTR('a')",
        "SELECT ROUND(1.5, -100)",
        "SELECT ROUND(1.5, 999999999999)",
        "INSERT INTO no_such_table VALUES (1)",
        "INSERT INTO t (id) VALUES (1, 2, 3)",
        "INSERT INTO t (id, id) VALUES (1, 2)",
        "INSERT INTO t VALUES (1)",
        "UPDATE t SET no_such_col = 1",
        "UPDATE no_such_table SET a = 1",
        "DELETE FROM no_such_table WHERE 1 = 1",
        "SELECT * FROM t ORDER BY 0",
        "SELECT * FROM t ORDER BY 999999",
        "SELECT * FROM t ORDER BY -1",
        "SELECT * FROM t GROUP BY 999999",
        "SELECT * FROM t HAVING COUNT(*) > 0",
        "SELECT COUNT(DISTINCT 1, 2)",
        "SELECT SUM('abc')",
        "SELECT AVG(X'0102')",
        "SELECT 1 IN ()",
        "SELECT 1 IN (SELECT 1, 2)",
        "SELECT 1 BETWEEN 2",
        "SELECT CASE WHEN THEN 1 END",
        "SELECT CASE 1 WHEN 1 THEN END",
        "SELECT CASE END",
        "CREATE TABLE (a INT)",
        "CREATE TABLE t2 ()",
        "CREATE TABLE t2 (a INT, b INT, PRIMARY KEY (no_such_col))",
        "CREATE TABLE t2 (a INT PRIMARY KEY, b INT PRIMARY KEY)",
        "CREATE INDEX idx_bad ON no_such_table (a)",
        "CREATE INDEX idx_bad ON t (no_such_col)",
        "CREATE INDEX idx_bad ON t ()",
        "DROP TABLE",
        "DROP TABLE no_such_table",
        "DROP INDEX no_such_index",
        "DROP VIEW no_such_view",
        "BEGIN; BEGIN; COMMIT; COMMIT; ROLLBACK; ROLLBACK;",
        "SAVEPOINT sp1; ROLLBACK TO sp2; RELEASE sp3;",
        "ALTER TABLE no_such_table ADD COLUMN c INT",
        "WITH cte AS (SELECT * FROM cte) SELECT * FROM cte",
        "SELECT * FROM (SELECT 1) AS a JOIN (SELECT 2) AS b ON a.x = b.y",
        "SELECT a.b.c.d.e FROM f.g.h",
    ] {
        push(s.to_string());
    }

    // 10. Deterministic seeded random SQL token-soup generator (200 inputs).
    const TOKENS: &[&str] = &[
        "SELECT", "FROM", "WHERE", "INSERT", "INTO", "VALUES", "UPDATE", "SET", "DELETE",
        "CREATE", "TABLE", "INDEX", "VIEW", "DROP", "BEGIN", "COMMIT", "ROLLBACK", "PRAGMA",
        "AS", "ON", "JOIN", "LEFT", "INNER", "CROSS", "UNION", "ALL", "INTERSECT", "EXCEPT",
        "ORDER", "BY", "GROUP", "HAVING", "LIMIT", "OFFSET", "DISTINCT", "ASC", "DESC",
        "AND", "OR", "NOT", "IS", "NULL", "IN", "LIKE", "GLOB", "ESCAPE", "BETWEEN", "EXISTS",
        "CASE", "WHEN", "THEN", "ELSE", "END", "CAST", "INTEGER", "TEXT", "REAL", "BLOB",
        "PRIMARY", "KEY", "UNIQUE", "DEFAULT", "CHECK", "COLLATE", "NOCASE", "AUTOINCREMENT",
        "COUNT", "SUM", "AVG", "MIN", "MAX", "ABS", "SUBSTR", "LENGTH", "COALESCE", "IFNULL",
        "ZEROBLOB", "TYPEOF", "sqlite_schema", "t", "u", "v", "a", "b", "c", "*", ",", ".",
        ";", "(", ")", "[", "]", "+", "-", "/", "%", "=", "==", "!=", "<>", "<", "<=", ">",
        ">=", "||", "&", "|", "~", "<<", ">>", "0", "1", "-1", "99999999999999999999", "1e999",
        "'abc'", "'O''Brien'", "X'DEAD'", "X'AB'", "?", "?1", ":x", "$y", "@z", "\"id\"",
    ];
    let mut rng = Rng::new(0x517C_C1B7_2722_0A95);
    let mut generated = 0usize;
    while generated < 200 {
        let len = 1 + rng.next_usize(24);
        let mut s = String::new();
        for i in 0..len {
            if i > 0 {
                s.push(' ');
            }
            s.push_str(rng.pick(TOKENS));
        }
        // Occasionally inject random punctuation or truncation.
        if rng.next_usize(4) == 0 && s.len() > 2 {
            let cut = 1 + rng.next_usize(s.len() - 1);
            s.truncate(cut);
        }
        if seen.insert(s.clone()) {
            corpus.push(s);
            generated += 1;
        }
    }

    assert!(
        corpus.len() >= 300,
        "expected >= 300 distinct adversarial SQL strings, got {}",
        corpus.len()
    );
    corpus
}

#[test]
fn adversarial_sql_corpus_never_panics_or_hangs() {
    let corpus = build_adversarial_sql_corpus();
    let start = Instant::now();
    let budget = Duration::from_secs(30);

    let mut conn = Connection::open_in_memory().expect("open in-memory connection");
    conn.execute("CREATE TABLE t (id INTEGER PRIMARY KEY, a TEXT, b INTEGER)")
        .expect("seed table t");
    conn.execute("INSERT INTO t (id, a, b) VALUES (1, 'hello', 42)")
        .expect("seed row");

    for (idx, sql) in corpus.iter().enumerate() {
        assert!(
            start.elapsed() < budget,
            "SQL fuzz corpus exceeded time budget at index {idx}: {sql:?}"
        );

        // 1. Lexer must never panic.
        let _ = tokenize(sql);

        // 2. Parser must never panic.
        let _ = parse_sql(sql);

        // 3. Executor must never panic.
        let _ = conn.execute(sql);

        // Ensure we don't leave a dangling open transaction that blocks later cases.
        let _ = conn.execute("ROLLBACK");
    }

    assert!(
        corpus.len() >= 300,
        "corpus size check: {}",
        corpus.len()
    );
}

/// Builds >= 150 corrupted `.db` and `.db-wal` test cases derived from valid images.
fn build_corrupted_db_and_wal_corpus(
    checkpointed_db: &[u8],
    base_db: &[u8],
    wal_bytes: &[u8],
) -> Vec<(String, Vec<u8>, Option<Vec<u8>>)> {
    let mut cases: Vec<(String, Vec<u8>, Option<Vec<u8>>)> = Vec::new();
    let page_size = 4096usize;

    // 1. Truncated `.db` at many offsets.
    let trunc_offsets = [
        0usize, 1, 2, 15, 16, 17, 50, 99, 100, 101, 512, 1024, 4095, 4096, 4097, 8191, 8192,
        12287,
    ];
    for &off in &trunc_offsets {
        if off <= checkpointed_db.len() {
            cases.push((
                format!("db_trunc_{off}"),
                checkpointed_db[..off].to_vec(),
                None,
            ));
        }
    }

    // 2. Corrupted magic header bytes.
    for (label, magic) in [
        ("bad_magic_zeros", [0u8; 16]),
        ("bad_magic_ff", [0xFFu8; 16]),
        ("bad_magic_ascii", *b"Not SQLite 3!\0\0\0"),
    ] {
        let mut img = checkpointed_db.to_vec();
        img[..16].copy_from_slice(&magic);
        cases.push((label.to_string(), img, None));
    }

    // 3. Invalid page_size values (bytes 16..18 big-endian).
    for ps in [0u16, 1, 2, 256, 511, 513, 1023, 3000, 65535] {
        let mut img = checkpointed_db.to_vec();
        img[16..18].copy_from_slice(&ps.to_be_bytes());
        cases.push((format!("bad_page_size_{ps}"), img, None));
    }

    // 4. Invalid reserved_space (byte 20), write/read format versions (bytes 18..20).
    for res in [1u8, 64, 200, 255] {
        let mut img = checkpointed_db.to_vec();
        img[20] = res;
        cases.push((format!("bad_reserved_{res}"), img, None));
    }
    for (idx, val) in [(18, 0u8), (18, 9), (19, 0), (19, 9), (21, 0), (22, 0), (23, 0)] {
        let mut img = checkpointed_db.to_vec();
        img[idx] = val;
        cases.push((format!("bad_hdr_byte_{idx}_{val}"), img, None));
    }

    // 5. Invalid freelist trunk pointer & count (bytes 32..40).
    for (label, trunk, count) in [
        ("freelist_trunk_oom", u32::MAX, 1u32),
        ("freelist_trunk_self", 1u32, 10u32),
        ("freelist_count_huge", 2u32, u32::MAX),
        ("freelist_zero_trunk_nonzero_cnt", 0u32, 5u32),
    ] {
        let mut img = checkpointed_db.to_vec();
        img[32..36].copy_from_slice(&trunk.to_be_bytes());
        img[36..40].copy_from_slice(&count.to_be_bytes());
        cases.push((label.to_string(), img, None));
    }

    // 6. Invalid B-Tree page types on page 1 (offset 100) and page 2 (offset 4096).
    for ptype in [0x00u8, 0x01, 0x03, 0x04, 0x06, 0x0F, 0xFF] {
        let mut img1 = checkpointed_db.to_vec();
        img1[SQLITE_HEADER_SIZE] = ptype;
        cases.push((format!("p1_bad_btree_type_{ptype:#x}"), img1, None));

        if checkpointed_db.len() > page_size {
            let mut img2 = checkpointed_db.to_vec();
            img2[page_size] = ptype;
            cases.push((format!("p2_bad_btree_type_{ptype:#x}"), img2, None));
        }
    }

    // 7. Invalid cell counts & content area offsets on page 1 and page 2.
    for count in [0xFFFFu16, 0x8000, 5000] {
        let mut img = checkpointed_db.to_vec();
        img[SQLITE_HEADER_SIZE + 3..SQLITE_HEADER_SIZE + 5]
            .copy_from_slice(&count.to_be_bytes());
        cases.push((format!("p1_bad_cell_count_{count}"), img, None));
    }
    for off in [0u16, 1, 50, 100, 4095, 65535] {
        let mut img = checkpointed_db.to_vec();
        img[SQLITE_HEADER_SIZE + 5..SQLITE_HEADER_SIZE + 7]
            .copy_from_slice(&off.to_be_bytes());
        cases.push((format!("p1_bad_cell_content_off_{off}"), img, None));
    }

    // 8. Overlapping / out-of-bounds cell pointers on page 1.
    for ptr in [0u16, 10, 100, 4095, 4096, 65535] {
        let mut img = checkpointed_db.to_vec();
        // First cell pointer for leaf table page starts at header_size + 8.
        img[SQLITE_HEADER_SIZE + 8..SQLITE_HEADER_SIZE + 10]
            .copy_from_slice(&ptr.to_be_bytes());
        cases.push((format!("p1_bad_cell_ptr_{ptr}"), img, None));
    }
    {
        // Corrupt all bytes in page 1 payload area (varints / record headers / sqlite_schema SQL).
        let mut img = checkpointed_db.to_vec();
        for b in &mut img[SQLITE_HEADER_SIZE + 20..page_size] {
            *b = 0xFF;
        }
        cases.push(("p1_all_ff_payload".to_string(), img, None));
    }
    {
        // Zero out sqlite_schema payload on page 1 (NULL rootpage / empty SQL).
        let mut img = checkpointed_db.to_vec();
        for b in &mut img[SQLITE_HEADER_SIZE + 12..page_size] {
            *b = 0x00;
        }
        cases.push(("p1_zeroed_schema_payload".to_string(), img, None));
    }
    {
        // Cycle in interior B-Tree page: set page 2 to interior table pointing to itself.
        if checkpointed_db.len() >= page_size * 2 {
            let mut img = checkpointed_db.to_vec();
            let base = page_size;
            img[base] = 0x05; // interior table page
            img[base + 3..base + 5].copy_from_slice(&1u16.to_be_bytes()); // 1 cell
            img[base + 5..base + 7].copy_from_slice(&4090u16.to_be_bytes()); // content start
            img[base + 8..base + 12].copy_from_slice(&2u32.to_be_bytes()); // right child = self
            img[base + 12..base + 14].copy_from_slice(&4090u16.to_be_bytes()); // cell ptr
            img[base + 4090..base + 4094].copy_from_slice(&2u32.to_be_bytes()); // left child = self
            img[base + 4094] = 1; // key = 1
            cases.push(("p2_interior_self_cycle".to_string(), img, None));
        }
    }

    // 9. Corrupt page_count in header (bytes 28..32).
    for pc in [0u32, 1, 999999, u32::MAX] {
        let mut img = checkpointed_db.to_vec();
        img[28..32].copy_from_slice(&pc.to_be_bytes());
        cases.push((format!("bad_page_count_{pc}"), img, None));
    }

    // 10. Corrupted `.db-wal` images paired with valid `base_db`.
    // 10a. Truncated WAL header and torn frames.
    for trunc in [0usize, 1, 15, 16, 31, 32, 33, 55, 56, 100, 4151, 4152] {
        if trunc <= wal_bytes.len() {
            cases.push((
                format!("wal_trunc_{trunc}"),
                base_db.to_vec(),
                Some(wal_bytes[..trunc].to_vec()),
            ));
        }
    }
    if wal_bytes.len() > 32 {
        // 10b. Bad WAL magic.
        for magic in [0u32, 0xDEAD_BEEF, 0x377F_0680] {
            let mut w = wal_bytes.to_vec();
            w[0..4].copy_from_slice(&magic.to_be_bytes());
            cases.push((format!("wal_bad_magic_{magic:#x}"), base_db.to_vec(), Some(w)));
        }
        // 10c. Bad WAL page_size.
        for ps in [0u32, 511, 65536, u32::MAX] {
            let mut w = wal_bytes.to_vec();
            w[8..12].copy_from_slice(&ps.to_be_bytes());
            cases.push((format!("wal_bad_page_size_{ps}"), base_db.to_vec(), Some(w)));
        }
        // 10d. Flipped WAL header checksum.
        let mut w_hdr_ck = wal_bytes.to_vec();
        w_hdr_ck[24] ^= 0xFF;
        cases.push(("wal_bad_hdr_checksum".to_string(), base_db.to_vec(), Some(w_hdr_ck)));
    }
    if wal_bytes.len() >= 32 + 24 {
        // 10e. Corrupt frame page number (0, u32::MAX) and frame checksums.
        for pgno in [0u32, u32::MAX, 999999] {
            let mut w = wal_bytes.to_vec();
            w[32..36].copy_from_slice(&pgno.to_be_bytes());
            cases.push((
                format!("wal_frame_bad_pgno_{pgno}"),
                base_db.to_vec(),
                Some(w),
            ));
        }
        let mut w_fr_ck = wal_bytes.to_vec();
        w_fr_ck[32 + 16] ^= 0xAA;
        cases.push(("wal_frame_bad_checksum".to_string(), base_db.to_vec(), Some(w_fr_ck)));

        // 10f. Corrupt frame payload.
        if wal_bytes.len() >= 32 + 24 + page_size {
            let mut w_fr_pay = wal_bytes.to_vec();
            w_fr_pay[32 + 24] = 0xFF;
            w_fr_pay[32 + 24 + 1] = 0xFF;
            cases.push(("wal_frame_bad_payload".to_string(), base_db.to_vec(), Some(w_fr_pay)));
        }
    }

    // 11. Deterministic seeded random byte-flip corruptions across `.db` and `.db-wal`.
    let mut rng = Rng::new(0xCAFE_BABE_1234_5678);
    for i in 0..45 {
        let mut img = checkpointed_db.to_vec();
        let flips = 1 + rng.next_usize(12);
        for _ in 0..flips {
            let idx = rng.next_usize(img.len());
            img[idx] ^= 1u8.wrapping_shl(rng.next_usize(8) as u32);
        }
        cases.push((format!("rand_db_flip_{i}"), img, None));
    }
    for i in 0..35 {
        let mut w = wal_bytes.to_vec();
        if !w.is_empty() {
            let flips = 1 + rng.next_usize(8);
            for _ in 0..flips {
                let idx = rng.next_usize(w.len());
                w[idx] ^= rng.next_u8() | 1;
            }
        }
        cases.push((format!("rand_wal_flip_{i}"), base_db.to_vec(), Some(w)));
    }
    for i in 0..20 {
        let mut img = base_db.to_vec();
        let mut w = wal_bytes.to_vec();
        if !img.is_empty() {
            let idx = rng.next_usize(img.len());
            img[idx] ^= rng.next_u8() | 1;
        }
        if !w.is_empty() {
            let idx = rng.next_usize(w.len());
            w[idx] ^= rng.next_u8() | 1;
        }
        cases.push((format!("rand_db_and_wal_flip_{i}"), img, Some(w)));
    }

    assert!(
        cases.len() >= 150,
        "expected >= 150 corrupted database images, got {}",
        cases.len()
    );
    cases
}

#[test]
fn corrupted_db_and_wal_corpus_never_panics_or_hangs() {
    let (checkpointed_db, base_db, wal_bytes) = build_valid_db_and_wal();
    let cases = build_corrupted_db_and_wal_corpus(&checkpointed_db, &base_db, &wal_bytes);

    let start = Instant::now();
    let budget = Duration::from_secs(30);

    for (label, db_bytes, maybe_wal) in &cases {
        assert!(
            start.elapsed() < budget,
            "corrupted db/wal corpus exceeded time budget at {label}"
        );

        let open_res = match maybe_wal {
            None => Connection::open_from_bytes(db_bytes),
            Some(wal_data) => {
                let db_disk = SharedSimDisk::from_bytes(db_bytes);
                let wal_disk = SharedSimDisk::from_bytes(wal_data);
                // Sanity-check DiskFile trait usage.
                let _ = db_disk.file_size();
                Connection::open_files(db_disk, wal_disk.clone(), wal_disk)
            }
        };

        if let Ok(mut conn) = open_res {
            let _ = conn.execute("SELECT * FROM sqlite_schema");
            let _ = conn.execute("PRAGMA integrity_check");
            let _ = conn.execute("SELECT * FROM users");
            let _ = conn.execute("SELECT * FROM t");
            let _ = conn.execute("INSERT INTO t (id, payload) VALUES (999, 'fuzz')");
        }
    }

    assert!(cases.len() >= 150, "case count check: {}", cases.len());
}
