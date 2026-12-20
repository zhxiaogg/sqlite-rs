//! Empirical validation & differential tests for Phase 2.4
//! (`vsqlite_core::btree::{key, tree, cursor}`):
//! 1. Empty table & empty secondary index validation, lookup, and scan
//! 2. Multi-level rowid Table B+Tree (`page_size = 512` and `4096`) with extreme rowids
//!    (`i64::MIN`, negative, `0`, `i64::MAX`) and overflow payloads vs C `sqlite3` oracle
//! 3. Multi-level Secondary Index B-Tree with interior index entries, duplicate prefixes
//!    disambiguated by rowid suffix, mixed SQLite3 storage classes (`NULL`, `INT`, `REAL`,
//!    `TEXT`, `BLOB`), and overflow index entries vs C `sqlite3` `ORDER BY`
//! 4. WAL-first Pager integration (`Pager::open_and_recover` + `PagerPageStore`) reading
//!    uncheckpointed committed WAL frames
//! 5. Adversarial corrupt page graphs (self-loop, multi-page cycle, shared child DAG,
//!    bad interior separator, unsorted leaf keys, unequal leaf depths, wrong page kind,
//!    corrupt/colliding overflow chain) all returning `Err(Error::Corrupt)` with 0 panics

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use vsqlite_core::{
    alloc_cell, decode_header, decode_page, decode_record, encode_interior_index_cell,
    encode_interior_table_cell, encode_leaf_index_cell, encode_leaf_table_cell, encode_page,
    encode_record, lookup_index_binary, lookup_table, parse_cell, scan_index_binary, scan_table,
    split_cell_payload, validate_tree_binary, BTreePageStore, Error, KeyBound, PageConfig,
    PageKind, PageNo, PageSliceStore, Pager, PagerPageStore, ParsedCell, RecordValue, SlottedPage,
    TreeKind, VecPageStore,
};
use vsqlite_vfs::PosixFile;

// ---------------------------------------------------------------------------
// Helpers: TempDir, sqlite3 runner, hex encoding, sqlite_master lookup
// ---------------------------------------------------------------------------

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("vsqlite-btree-read-{prefix}-{pid}-{id}"));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn run_sqlite3(db_path: &Path, sql: &str) -> String {
    let mut child = Command::new("sqlite3")
        .arg(db_path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn local sqlite3 binary");

    child
        .stdin
        .as_mut()
        .expect("open stdin")
        .write_all(sql.as_bytes())
        .expect("write sql to sqlite3 stdin");

    let output = child.wait_with_output().expect("wait for sqlite3");
    assert!(
        output.status.success(),
        "sqlite3 failed: stdout={} stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8_lossy(&output.stdout).into_owned()
}

fn page_no(n: u32) -> PageNo {
    PageNo::new(n).expect("non-zero PageNo")
}

fn to_hex_upper(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789ABCDEF";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0F) as usize] as char);
    }
    out
}

fn from_hex(s: &str) -> Vec<u8> {
    let bytes = s.trim().as_bytes();
    assert!(
        bytes.len().is_multiple_of(2),
        "hex string must have even length"
    );
    let nibble = |c: u8| match c {
        b'0'..=b'9' => c - b'0',
        b'A'..=b'F' => c - b'A' + 10,
        b'a'..=b'f' => c - b'a' + 10,
        _ => panic!("invalid hex char: {c}"),
    };
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for chunk in bytes.as_chunks::<2>().0 {
        out.push((nibble(chunk[0]) << 4) | nibble(chunk[1]));
    }
    out
}

fn rootpage_of(db_path: &Path, obj_type: &str, name: &str) -> PageNo {
    let out = run_sqlite3(
        db_path,
        &format!(
            "SELECT rootpage FROM sqlite_master WHERE type = '{obj_type}' AND name = '{name}';\n"
        ),
    );
    let raw: u32 = out.trim().parse().expect("parse rootpage integer");
    page_no(raw)
}

fn open_slice_store(db_bytes: &[u8]) -> (u32, u8, PageSliceStore<'_>) {
    let hdr = decode_header(&db_bytes[..100]).expect("decode db header");
    let usable = (hdr.page_size - u32::from(hdr.reserved_space)) as usize;
    let store = PageSliceStore::new(db_bytes, hdr.page_size as usize, usable)
        .expect("create PageSliceStore");
    (hdr.page_size, hdr.reserved_space, store)
}

fn build_slotted_page(
    page_size: u32,
    kind: PageKind,
    right_most_child: Option<u32>,
    cells: &[Vec<u8>],
) -> Vec<u8> {
    let cfg = PageConfig::new(page_size, 0, false).expect("valid PageConfig");
    let mut page = SlottedPage::new_empty(cfg, kind, right_most_child).expect("new_empty page");
    for (idx, cell) in cells.iter().enumerate() {
        page = alloc_cell(&page, idx, cell).expect("alloc_cell fits in page");
    }
    encode_page(&page).expect("encode_page")
}

/// Collects which index keys live on interior pages vs leaf pages for verification.
fn collect_index_page_locations<S: BTreePageStore>(
    store: &mut S,
    root: PageNo,
) -> (Vec<Vec<RecordValue>>, Vec<Vec<RecordValue>>) {
    let ps = store.page_size();
    let res = store.reserved_bytes();
    let usable = (ps - u32::from(res)) as usize;
    let mut interior_keys = Vec::new();
    let mut leaf_keys = Vec::new();
    let mut stack = vec![root.get()];
    let mut seen = BTreeSet::new();

    while let Some(pno) = stack.pop() {
        if !seen.insert(pno) {
            continue;
        }
        let cfg = PageConfig::new(ps, res, pno == 1).expect("cfg");
        let raw = store.read_btree_page(pno).expect("read_btree_page");
        let page = decode_page(cfg, &raw).expect("decode_page");
        for slot in &page.cells {
            let parsed = parse_cell(page.kind, usable, &slot.data).expect("parse_cell");
            if let ParsedCell::InteriorIndex { left_child, .. } = parsed {
                stack.push(left_child);
            }
            let (payload, _ov) = vsqlite_core::materialize_cell_payload(store, &parsed)
                .expect("materialize_cell_payload");
            let rec = decode_record(&payload).expect("decode_record");
            if page.kind.is_interior() {
                interior_keys.push(rec);
            } else {
                leaf_keys.push(rec);
            }
        }
        if let Some(rc) = page.right_most_child {
            stack.push(rc);
        }
    }

    (interior_keys, leaf_keys)
}

// ===========================================================================
// Test 1: Empty table & empty secondary index
// ===========================================================================

#[test]
fn interop_empty_table_and_index() {
    let dir = TempDir::new("empty");
    let db_path = dir.path.join("empty.db");

    run_sqlite3(
        &db_path,
        "PRAGMA page_size = 512;\n\
         CREATE TABLE t (id INTEGER PRIMARY KEY, k TEXT, v BLOB);\n\
         CREATE INDEX idx_k ON t (k);\n",
    );

    let table_root = rootpage_of(&db_path, "table", "t");
    let index_root = rootpage_of(&db_path, "index", "idx_k");

    let db_bytes = fs::read(&db_path).expect("read db");
    let (_ps, _res, mut store) = open_slice_store(&db_bytes);

    let tv = validate_tree_binary(&mut store, table_root, TreeKind::Table)
        .expect("validate empty table");
    assert_eq!(tv.kind, TreeKind::Table);
    assert_eq!(tv.height, 0);
    assert_eq!(tv.entry_count, 0);
    assert_eq!(tv.btree_pages, vec![table_root]);
    assert!(tv.overflow_pages.is_empty());

    assert_eq!(lookup_table(&mut store, table_root, 0).unwrap(), None);
    assert_eq!(lookup_table(&mut store, table_root, i64::MIN).unwrap(), None);
    assert_eq!(lookup_table(&mut store, table_root, i64::MAX).unwrap(), None);
    assert!(scan_table(&mut store, table_root, KeyBound::Unbounded, KeyBound::Unbounded)
        .unwrap()
        .is_empty());

    let iv = validate_tree_binary(&mut store, index_root, TreeKind::Index)
        .expect("validate empty index");
    assert_eq!(iv.kind, TreeKind::Index);
    assert_eq!(iv.height, 0);
    assert_eq!(iv.entry_count, 0);
    assert_eq!(iv.btree_pages, vec![index_root]);
    assert!(iv.overflow_pages.is_empty());

    let probe_key = vec![RecordValue::Text(b"missing".to_vec()), RecordValue::Integer(1)];
    assert_eq!(lookup_index_binary(&mut store, index_root, &probe_key).unwrap(), None);
    assert!(scan_index_binary(
        &mut store,
        index_root,
        KeyBound::Unbounded,
        KeyBound::Unbounded
    )
    .unwrap()
    .is_empty());
}

// ===========================================================================
// Test 2: Multi-level rowid Table B+Tree with extreme rowids & overflow
// ===========================================================================

#[test]
fn interop_multilevel_table_btree_with_extremes_and_overflow() {
    for &page_size in &[512u32, 4096u32] {
        let dir = TempDir::new(&format!("tbl-ps{page_size}"));
        let db_path = dir.path.join("table.db");

        // Build rowid set covering i64::MIN, negative values, 0, sequential interior-forcing
        // rows, and i64::MAX.
        let mut rowids: Vec<i64> = vec![
            i64::MIN,
            i64::MIN + 1,
            -1_000_000_000_000,
            -100,
            -1,
            0,
            1,
        ];
        let bulk_count: i64 = if page_size == 512 { 450 } else { 180 };
        for i in 2..=bulk_count {
            rowids.push(i * 10);
        }
        rowids.push(i64::MAX - 1);
        rowids.push(i64::MAX);

        let mut sql = format!(
            "PRAGMA page_size = {page_size};\n\
             PRAGMA auto_vacuum = NONE;\n\
             CREATE TABLE t (id INTEGER PRIMARY KEY, label TEXT NOT NULL, data BLOB NOT NULL);\n\
             BEGIN;\n"
        );
        for (idx, &id) in rowids.iter().enumerate() {
            // Mix small inline rows with multi-page overflow payloads.
            let blob_len = if idx % 17 == 0 {
                (page_size as usize) * 2 + 37
            } else if page_size == 512 {
                120
            } else {
                220
            };
            let fill = (idx % 251) as u8;
            let blob = vec![fill; blob_len];
            let label = format!("row-{idx:04}");
            sql.push_str(&format!(
                "INSERT INTO t (id, label, data) VALUES ({id}, '{label}', X'{}');\n",
                to_hex_upper(&blob)
            ));
        }
        sql.push_str("COMMIT;\n");
        run_sqlite3(&db_path, &sql);

        // Build oracle BTreeMap<i64, Vec<RecordValue>> from C sqlite3.
        let dump = run_sqlite3(
            &db_path,
            "SELECT id, label, hex(data) FROM t ORDER BY id ASC;\n",
        );
        let mut oracle: BTreeMap<i64, Vec<RecordValue>> = BTreeMap::new();
        for line in dump.lines() {
            let parts: Vec<&str> = line.split('|').collect();
            assert_eq!(parts.len(), 3, "unexpected row format: {line}");
            let id: i64 = parts[0].parse().unwrap();
            let label = parts[1].as_bytes().to_vec();
            let data = from_hex(parts[2]);
            // INTEGER PRIMARY KEY is stored as NULL in column 0 of the SQLite record payload.
            oracle.insert(
                id,
                vec![
                    RecordValue::Null,
                    RecordValue::Text(label),
                    RecordValue::Blob(data),
                ],
            );
        }
        assert_eq!(oracle.len(), rowids.len());

        let count_str = run_sqlite3(&db_path, "SELECT COUNT(*) FROM t;\n");
        let expected_count: usize = count_str.trim().parse().unwrap();
        assert_eq!(expected_count, oracle.len());

        let table_root = rootpage_of(&db_path, "table", "t");
        let db_bytes = fs::read(&db_path).expect("read db");
        let (_ps, _res, mut store) = open_slice_store(&db_bytes);

        let vt = validate_tree_binary(&mut store, table_root, TreeKind::Table)
            .unwrap_or_else(|e| panic!("ps={page_size}: validate_tree_binary failed: {e:?}"));
        assert_eq!(vt.kind, TreeKind::Table);
        assert!(
            vt.height >= 1,
            "ps={page_size}: expected multi-level tree (height >= 1), got {}",
            vt.height
        );
        if page_size == 512 {
            assert!(
                vt.height >= 2,
                "ps=512: expected height >= 2, got {}",
                vt.height
            );
        }
        assert_eq!(vt.entry_count, expected_count);
        assert!(
            !vt.overflow_pages.is_empty(),
            "ps={page_size}: expected overflow pages in table"
        );

        // Point lookups: every present rowid + several absent rowids.
        for (&id, expected_rec) in &oracle {
            let got = lookup_table(&mut store, table_root, id)
                .unwrap_or_else(|e| panic!("ps={page_size} id={id}: lookup_table failed: {e:?}"))
                .unwrap_or_else(|| panic!("ps={page_size} id={id}: expected Some"));
            let decoded = decode_record(&got).expect("decode_record");
            assert_eq!(&decoded, expected_rec, "ps={page_size} id={id}: record mismatch");
        }
        for absent in [
            i64::MIN + 2,
            -999,
            -2,
            5,
            15,
            999_999,
            i64::MAX - 2,
        ] {
            assert!(
                !oracle.contains_key(&absent),
                "test bug: {absent} should be absent"
            );
            assert_eq!(
                lookup_table(&mut store, table_root, absent).unwrap(),
                None,
                "ps={page_size}: absent rowid {absent} should return None"
            );
        }

        // Full scan matches oracle order and contents.
        let full = scan_table(&mut store, table_root, KeyBound::Unbounded, KeyBound::Unbounded)
            .expect("full scan_table");
        assert_eq!(full.len(), oracle.len());
        for ((got_id, got_payload), (&exp_id, exp_rec)) in full.iter().zip(oracle.iter()) {
            assert_eq!(got_id, &exp_id);
            let dec = decode_record(got_payload).expect("decode_record");
            assert_eq!(&dec, exp_rec);
        }

        // Bounded range scans: empty, single-key, Included/Excluded, cross-leaf.
        let range_cases: Vec<(KeyBound<i64>, KeyBound<i64>)> = vec![
            // Empty ranges
            (KeyBound::Included(50), KeyBound::Included(45)),
            (KeyBound::Excluded(100), KeyBound::Excluded(100)),
            (KeyBound::Included(5), KeyBound::Included(9)),
            // Single-key range
            (KeyBound::Included(0), KeyBound::Included(0)),
            (KeyBound::Included(i64::MIN), KeyBound::Included(i64::MIN)),
            (KeyBound::Included(i64::MAX), KeyBound::Included(i64::MAX)),
            // Cross-leaf Included / Excluded mixes
            (KeyBound::Included(-100), KeyBound::Included(250)),
            (KeyBound::Excluded(-100), KeyBound::Excluded(250)),
            (KeyBound::Included(50), KeyBound::Unbounded),
            (KeyBound::Unbounded, KeyBound::Excluded(100)),
            (KeyBound::Excluded(i64::MIN), KeyBound::Excluded(i64::MAX)),
        ];

        for (lower, upper) in range_cases {
            let got = scan_table(&mut store, table_root, lower, upper)
                .unwrap_or_else(|e| panic!("ps={page_size} bounds=({lower:?},{upper:?}): {e:?}"));
            let expected: Vec<i64> = oracle
                .keys()
                .copied()
                .filter(|&k| {
                    let lo_ok = match lower {
                        KeyBound::Unbounded => true,
                        KeyBound::Included(l) => k >= l,
                        KeyBound::Excluded(l) => k > l,
                    };
                    let hi_ok = match upper {
                        KeyBound::Unbounded => true,
                        KeyBound::Included(h) => k <= h,
                        KeyBound::Excluded(h) => k < h,
                    };
                    lo_ok && hi_ok
                })
                .collect();
            let got_ids: Vec<i64> = got.iter().map(|(id, _)| *id).collect();
            assert_eq!(
                got_ids, expected,
                "ps={page_size}: range ({lower:?}, {upper:?}) mismatch"
            );
        }
    }
}

// ===========================================================================
// Test 3: Multi-level Secondary Index B-Tree (interior entries, mixed types,
//         duplicate prefixes + rowid tie-break, overflow index entries)
// ===========================================================================

#[test]
fn interop_multilevel_secondary_index_mixed_types_and_overflow() {
    let dir = TempDir::new("idx-multi");
    let db_path = dir.path.join("index.db");

    let mut sql = String::from(
        "PRAGMA page_size = 512;\n\
         PRAGMA auto_vacuum = NONE;\n\
         CREATE TABLE t (id INTEGER PRIMARY KEY, k);\n\
         CREATE INDEX idx_k ON t (k);\n\
         BEGIN;\n",
    );

    let mut rowid: i64 = 1;
    let mut insert_val = |expr: &str| {
        sql.push_str(&format!("INSERT INTO t (id, k) VALUES ({rowid}, {expr});\n"));
        let id = rowid;
        rowid += 1;
        id
    };

    // NULLs (duplicate prefix disambiguated by rowid suffix)
    for _ in 0..8 {
        insert_val("NULL");
    }
    // Integers & Reals (interleaved numeric storage class)
    insert_val("-9223372036854775808");
    insert_val("-100.5");
    insert_val("-10");
    insert_val("-0.25");
    insert_val("0");
    insert_val("0.0");
    insert_val("0.5");
    insert_val("1");
    insert_val("1"); // duplicate INT
    insert_val("1.0"); // duplicate numeric value, distinct rowid
    insert_val("2");
    insert_val("42.75");
    insert_val("9223372036854775807");

    // TEXT values including duplicate prefixes and an overflow-sized TEXT key
    for _ in 0..10 {
        insert_val("'dup_prefix'");
    }
    for i in 0..45 {
        insert_val(&format!("'txt_{i:03}_padding_to_split_pages'"));
    }
    let long_text = "L".repeat(700);
    insert_val(&format!("'{long_text}'"));

    // BLOB values including duplicate prefixes and overflow-sized BLOB keys
    for _ in 0..6 {
        insert_val("X'00112233'");
    }
    for i in 0..10u8 {
        let blob = vec![i.wrapping_mul(17); 60];
        insert_val(&format!("X'{}'", to_hex_upper(&blob)));
    }
    let long_blob = vec![0xABu8; 720];
    insert_val(&format!("X'{}'", to_hex_upper(&long_blob)));

    sql.push_str("COMMIT;\n");
    run_sqlite3(&db_path, &sql);

    // Fetch exact SQLite3 ORDER BY output as differential oracle.
    let dump = run_sqlite3(
        &db_path,
        "SELECT typeof(k), \
         CASE typeof(k) \
           WHEN 'null' THEN '' \
           WHEN 'integer' THEN CAST(k AS TEXT) \
           WHEN 'real' THEN printf('%.17g', k) \
           WHEN 'text' THEN k \
           WHEN 'blob' THEN hex(k) \
         END, \
         id \
         FROM t \
         ORDER BY k ASC, id ASC;\n",
    );

    let mut oracle_rows: Vec<(String, String, i64)> = Vec::new();
    for line in dump.lines() {
        let parts: Vec<&str> = line.split('|').collect();
        assert_eq!(parts.len(), 3, "unexpected index oracle line: {line}");
        oracle_rows.push((
            parts[0].to_string(),
            parts[1].to_string(),
            parts[2].parse().unwrap(),
        ));
    }

    let index_root = rootpage_of(&db_path, "index", "idx_k");
    let db_bytes = fs::read(&db_path).expect("read db");
    let (_ps, _res, mut store) = open_slice_store(&db_bytes);

    let vi = validate_tree_binary(&mut store, index_root, TreeKind::Index)
        .expect("validate_tree_binary(Index)");
    assert_eq!(vi.kind, TreeKind::Index);
    assert!(
        vi.height >= 1,
        "expected multi-level index tree (height >= 1), got {}",
        vi.height
    );
    assert_eq!(vi.entry_count, oracle_rows.len());
    assert!(
        !vi.overflow_pages.is_empty(),
        "expected overflow pages in index tree"
    );

    // Collect keys residing on interior vs leaf pages.
    let (interior_keys, leaf_keys) = collect_index_page_locations(&mut store, index_root);
    assert!(
        !interior_keys.is_empty(),
        "expected at least one interior index entry"
    );
    assert!(!leaf_keys.is_empty(), "expected leaf index entries");

    // Verify lookup_index_binary finds entries on BOTH interior AND leaf pages.
    for key in &interior_keys {
        let found = lookup_index_binary(&mut store, index_root, key)
            .expect("lookup interior index key")
            .expect("interior index key must be found");
        assert_eq!(decode_record(&found).unwrap(), *key);
    }
    for key in leaf_keys.iter().take(25) {
        let found = lookup_index_binary(&mut store, index_root, key)
            .expect("lookup leaf index key")
            .expect("leaf index key must be found");
        assert_eq!(decode_record(&found).unwrap(), *key);
    }
    // Absent keys return Ok(None).
    let absent_keys = vec![
        vec![RecordValue::Text(b"zzz_absent".to_vec()), RecordValue::Integer(99999)],
        vec![RecordValue::Integer(123456), RecordValue::Integer(1)],
        vec![RecordValue::Blob(vec![0xFF; 10]), RecordValue::Integer(1)],
    ];
    for key in &absent_keys {
        assert_eq!(lookup_index_binary(&mut store, index_root, key).unwrap(), None);
    }

    // Full scan matches C sqlite3's exact ORDER BY (k ASC, id ASC).
    let full = scan_index_binary(
        &mut store,
        index_root,
        KeyBound::Unbounded,
        KeyBound::Unbounded,
    )
    .expect("full scan_index_binary");
    assert_eq!(full.len(), oracle_rows.len());

    let rowid_of = |rec: &[RecordValue]| -> i64 {
        match rec.last().expect("rowid suffix") {
            RecordValue::Integer(r) => *r,
            other => panic!("expected integer rowid suffix, got {other:?}"),
        }
    };

    for ((rec, _raw), (exp_type, exp_val, exp_id)) in full.iter().zip(oracle_rows.iter()) {
        assert_eq!(rec.len(), 2, "expected [k, rowid] index record");
        assert_eq!(rowid_of(rec), *exp_id, "ORDER BY rowid mismatch");
        match exp_type.as_str() {
            "null" => assert_eq!(rec[0], RecordValue::Null),
            "integer" => assert_eq!(rec[0], RecordValue::Integer(exp_val.parse().unwrap())),
            "real" => match rec[0] {
                RecordValue::Real(bits) => {
                    let got = f64::from_bits(bits);
                    let exp: f64 = exp_val.parse().unwrap();
                    assert_eq!(got, exp);
                }
                ref other => panic!("expected Real, got {other:?}"),
            },
            "text" => assert_eq!(rec[0], RecordValue::Text(exp_val.as_bytes().to_vec())),
            "blob" => assert_eq!(rec[0], RecordValue::Blob(from_hex(exp_val))),
            other => panic!("unexpected typeof: {other}"),
        }
    }

    // Bounded sub-range scans with Included / Excluded bounds.
    let lo_dup = vec![
        RecordValue::Text(b"dup_prefix".to_vec()),
        RecordValue::Integer(0),
    ];
    let hi_dup = vec![
        RecordValue::Text(b"dup_prefix".to_vec()),
        RecordValue::Integer(i64::MAX),
    ];
    let dup_slice = scan_index_binary(
        &mut store,
        index_root,
        KeyBound::Included(&lo_dup),
        KeyBound::Included(&hi_dup),
    )
    .expect("scan dup_prefix");
    assert_eq!(dup_slice.len(), 10);
    let dup_rowids: Vec<i64> = dup_slice.iter().map(|(r, _)| rowid_of(r)).collect();
    let mut sorted = dup_rowids.clone();
    sorted.sort();
    assert_eq!(dup_rowids, sorted, "duplicate prefix must be ordered by rowid");

    // Excluded bounds on an exact interior entry.
    let mid_key = &full[full.len() / 2].0;
    let hi_key = &full[full.len() / 2 + 5].0;
    let excl = scan_index_binary(
        &mut store,
        index_root,
        KeyBound::Excluded(mid_key.as_slice()),
        KeyBound::Excluded(hi_key.as_slice()),
    )
    .expect("excluded range scan");
    assert_eq!(excl.len(), 4);
    for i in 0..4 {
        assert_eq!(excl[i].0, full[full.len() / 2 + 1 + i].0);
    }
}

// ===========================================================================
// Test 4: WAL-first Pager integration (uncheckpointed committed WAL frames)
// ===========================================================================

#[test]
fn interop_wal_first_pager_btree_read() {
    let dir = TempDir::new("wal-pager");
    let db_path = dir.path.join("wal.db");
    let wal_path = dir.path.join("wal.db-wal");

    // Initial base DB in WAL mode, checkpointed.
    run_sqlite3(
        &db_path,
        "PRAGMA page_size = 4096;\n\
         PRAGMA journal_mode = WAL;\n\
         PRAGMA wal_autocheckpoint = 0;\n\
         CREATE TABLE kv (id INTEGER PRIMARY KEY, val TEXT NOT NULL);\n\
         INSERT INTO kv VALUES (1, 'base-1'), (2, 'base-2'), (3, 'base-3');\n\
         PRAGMA wal_checkpoint(TRUNCATE);\n",
    );

    // Second transaction left uncheckpointed in `.db-wal` by capturing `.db` and `.db-wal`
    // while the sqlite3 connection is still open (before last-connection-close checkpoint).
    let snap_db = dir.path.join("snap.db");
    let snap_wal = dir.path.join("snap.db-wal");
    let shm_path = dir.path.join("wal.db-shm");
    let table_root = rootpage_of(&db_path, "table", "kv");
    let dump = run_sqlite3(
        &db_path,
        &format!(
            "PRAGMA wal_autocheckpoint = 0;\n\
             UPDATE kv SET val = 'wal-updated-2' WHERE id = 2;\n\
             INSERT INTO kv VALUES (4, 'wal-inserted-4'), (5, 'wal-inserted-5');\n\
             DELETE FROM kv WHERE id = 1;\n\
             SELECT id, val FROM kv ORDER BY id;\n\
             .shell cp '{}' '{}'\n\
             .shell cp '{}' '{}'\n",
            db_path.display(),
            snap_db.display(),
            wal_path.display(),
            snap_wal.display(),
        ),
    );
    let _ = fs::remove_file(&shm_path);
    fs::rename(&snap_db, &db_path).expect("restore captured .db");
    fs::rename(&snap_wal, &wal_path).expect("restore captured .db-wal");
    assert!(
        fs::metadata(&wal_path).expect("wal metadata").len() > 32,
        "expected uncheckpointed committed frames in .db-wal"
    );

    let mut oracle: BTreeMap<i64, Vec<u8>> = BTreeMap::new();
    for line in dump.lines() {
        let Some((id_s, val_s)) = line.split_once('|') else {
            continue;
        };
        oracle.insert(id_s.parse().unwrap(), val_s.as_bytes().to_vec());
    }
    assert_eq!(oracle.len(), 4);
    assert!(!oracle.contains_key(&1));
    assert_eq!(oracle[&2], b"wal-updated-2");
    assert_eq!(oracle[&4], b"wal-inserted-4");
    assert_eq!(oracle[&5], b"wal-inserted-5");

    // Determine usable_size and page_count from DB header.
    let db_bytes = fs::read(&db_path).expect("read base db");
    let hdr = decode_header(&db_bytes[..100]).expect("decode header");
    let page_size = hdr.page_size as usize;
    let usable_size = page_size - hdr.reserved_space as usize;
    let base_page_count = (db_bytes.len() / page_size) as u32;

    let db_file = PosixFile::open(&db_path).expect("open db file");
    let wal_file = PosixFile::open(&wal_path).expect("open wal file");
    let mut pager = Pager::open_and_recover(db_file, wal_file, page_size, 16)
        .expect("Pager::open_and_recover");

    pager.begin_read().expect("begin_read");
    let mut store = PagerPageStore::new(&mut pager, base_page_count, usable_size)
        .expect("PagerPageStore::new");

    let vt = validate_tree_binary(&mut store, table_root, TreeKind::Table)
        .expect("validate_tree_binary over WAL-first PagerPageStore");
    assert_eq!(vt.entry_count, 4);

    // Deleted rowid 1 must not be visible.
    assert_eq!(lookup_table(&mut store, table_root, 1).unwrap(), None);

    // Updated & newly inserted WAL rows must be visible.
    for (&id, exp_val) in &oracle {
        let raw = lookup_table(&mut store, table_root, id)
            .unwrap()
            .expect("WAL row must exist");
        let rec = decode_record(&raw).expect("decode_record");
        assert_eq!(
            rec,
            vec![RecordValue::Null, RecordValue::Text(exp_val.clone())]
        );
    }

    let scanned = scan_table(&mut store, table_root, KeyBound::Unbounded, KeyBound::Unbounded)
        .expect("scan_table over WAL-first PagerPageStore");
    assert_eq!(scanned.len(), oracle.len());
    for ((got_id, got_raw), (&exp_id, exp_val)) in scanned.iter().zip(oracle.iter()) {
        assert_eq!(got_id, &exp_id);
        assert_eq!(
            decode_record(got_raw).unwrap(),
            vec![RecordValue::Null, RecordValue::Text(exp_val.clone())]
        );
    }
    pager.rollback().expect("end read");
}

// ===========================================================================
// Test 5: Adversarial corrupt page graphs (all must return Err(Error::Corrupt))
// ===========================================================================

fn make_table_leaf_cell(rowid: i64, payload: &[u8]) -> Vec<u8> {
    let (inline, _) = split_cell_payload(PageKind::LeafTable, 512, payload).unwrap();
    encode_leaf_table_cell(512, payload.len() as u64, rowid, inline, None).unwrap()
}

fn make_index_leaf_cell(key: &[RecordValue]) -> Vec<u8> {
    let payload = encode_record(key).unwrap();
    let (inline, _) = split_cell_payload(PageKind::LeafIndex, 512, &payload).unwrap();
    encode_leaf_index_cell(512, payload.len() as u64, inline, None).unwrap()
}

#[test]
fn adversarial_self_loop_cycle() {
    let ps = 512u32;
    let p1 = build_slotted_page(
        ps,
        PageKind::InteriorTable,
        Some(1), // right_most_child points to self
        &[encode_interior_table_cell(1, 10)],
    );
    let mut store = VecPageStore::from_pages(vec![p1], ps as usize).unwrap();
    assert_eq!(
        validate_tree_binary(&mut store, page_no(1), TreeKind::Table),
        Err(Error::Corrupt)
    );
    assert_eq!(lookup_table(&mut store, page_no(1), 5), Err(Error::Corrupt));
}

#[test]
fn adversarial_multipage_cycle() {
    let ps = 512u32;
    // Page 1 -> Page 2 -> Page 1
    let p1 = build_slotted_page(
        ps,
        PageKind::InteriorTable,
        Some(2),
        &[encode_interior_table_cell(2, 10)],
    );
    let p2 = build_slotted_page(
        ps,
        PageKind::InteriorTable,
        Some(1),
        &[encode_interior_table_cell(1, 5)],
    );
    let mut store = VecPageStore::from_pages(vec![p1, p2], ps as usize).unwrap();
    assert_eq!(
        validate_tree_binary(&mut store, page_no(1), TreeKind::Table),
        Err(Error::Corrupt)
    );
    assert_eq!(lookup_table(&mut store, page_no(1), 5), Err(Error::Corrupt));
}

#[test]
fn adversarial_shared_child_dag() {
    let ps = 512u32;
    let p1 = build_slotted_page(
        ps,
        PageKind::InteriorTable,
        Some(2), // right_most_child aliases left child page 2
        &[encode_interior_table_cell(2, 10)],
    );
    let p2 = build_slotted_page(
        ps,
        PageKind::LeafTable,
        None,
        &[make_table_leaf_cell(5, &encode_record(&[RecordValue::Integer(1)]).unwrap())],
    );
    let mut store = VecPageStore::from_pages(vec![p1, p2], ps as usize).unwrap();
    assert_eq!(
        validate_tree_binary(&mut store, page_no(1), TreeKind::Table),
        Err(Error::Corrupt)
    );
}

#[test]
fn adversarial_bad_interior_separator() {
    let ps = 512u32;
    let p1 = build_slotted_page(
        ps,
        PageKind::InteriorTable,
        Some(3),
        &[encode_interior_table_cell(2, 10)], // left child must have keys <= 10
    );
    let payload = encode_record(&[RecordValue::Integer(99)]).unwrap();
    // Violates separator: 15 > 10
    let p2 = build_slotted_page(ps, PageKind::LeafTable, None, &[make_table_leaf_cell(15, &payload)]);
    let p3 = build_slotted_page(ps, PageKind::LeafTable, None, &[make_table_leaf_cell(20, &payload)]);
    let mut store = VecPageStore::from_pages(vec![p1, p2, p3], ps as usize).unwrap();
    assert_eq!(
        validate_tree_binary(&mut store, page_no(1), TreeKind::Table),
        Err(Error::Corrupt)
    );
}

#[test]
fn adversarial_unsorted_leaf_keys() {
    let ps = 512u32;
    let payload = encode_record(&[RecordValue::Text(b"x".to_vec())]).unwrap();
    // Table leaf with descending keys 20, 10
    let tp = build_slotted_page(
        ps,
        PageKind::LeafTable,
        None,
        &[make_table_leaf_cell(20, &payload), make_table_leaf_cell(10, &payload)],
    );
    let mut tstore = VecPageStore::from_pages(vec![tp], ps as usize).unwrap();
    assert_eq!(
        validate_tree_binary(&mut tstore, page_no(1), TreeKind::Table),
        Err(Error::Corrupt)
    );

    // Index leaf with descending keys
    let k1 = vec![RecordValue::Text(b"b".to_vec()), RecordValue::Integer(1)];
    let k2 = vec![RecordValue::Text(b"a".to_vec()), RecordValue::Integer(2)];
    let ip = build_slotted_page(
        ps,
        PageKind::LeafIndex,
        None,
        &[make_index_leaf_cell(&k1), make_index_leaf_cell(&k2)],
    );
    let mut istore = VecPageStore::from_pages(vec![ip], ps as usize).unwrap();
    assert_eq!(
        validate_tree_binary(&mut istore, page_no(1), TreeKind::Index),
        Err(Error::Corrupt)
    );
}

#[test]
fn adversarial_unequal_leaf_depths() {
    let ps = 512u32;
    let payload = encode_record(&[RecordValue::Integer(1)]).unwrap();
    // Root (depth 0): left child page 2 (Leaf, depth 1), right child page 3 (Interior, depth 1)
    let p1 = build_slotted_page(
        ps,
        PageKind::InteriorTable,
        Some(3),
        &[encode_interior_table_cell(2, 10)],
    );
    let p2 = build_slotted_page(
        ps,
        PageKind::LeafTable,
        None,
        &[make_table_leaf_cell(5, &payload)],
    );
    let p3 = build_slotted_page(
        ps,
        PageKind::InteriorTable,
        Some(5),
        &[encode_interior_table_cell(4, 20)],
    );
    let p4 = build_slotted_page(
        ps,
        PageKind::LeafTable,
        None,
        &[make_table_leaf_cell(15, &payload)],
    );
    let p5 = build_slotted_page(
        ps,
        PageKind::LeafTable,
        None,
        &[make_table_leaf_cell(25, &payload)],
    );
    let mut store = VecPageStore::from_pages(vec![p1, p2, p3, p4, p5], ps as usize).unwrap();
    assert_eq!(
        validate_tree_binary(&mut store, page_no(1), TreeKind::Table),
        Err(Error::Corrupt)
    );
}

#[test]
fn adversarial_wrong_page_kind() {
    let ps = 512u32;
    let idx_key = vec![RecordValue::Integer(1), RecordValue::Integer(1)];
    let idx_leaf = build_slotted_page(ps, PageKind::LeafIndex, None, &[make_index_leaf_cell(&idx_key)]);
    let tbl_leaf = build_slotted_page(
        ps,
        PageKind::LeafTable,
        None,
        &[make_table_leaf_cell(1, &encode_record(&[RecordValue::Integer(1)]).unwrap())],
    );

    // Table root pointing to an Index leaf
    let bad_tbl_root = build_slotted_page(
        ps,
        PageKind::InteriorTable,
        Some(2),
        &[encode_interior_table_cell(2, 10)],
    );
    let mut tstore =
        VecPageStore::from_pages(vec![bad_tbl_root, idx_leaf.clone()], ps as usize).unwrap();
    assert_eq!(
        validate_tree_binary(&mut tstore, page_no(1), TreeKind::Table),
        Err(Error::Corrupt)
    );

    // Index root pointing to a Table leaf
    let sep = encode_record(&idx_key).unwrap();
    let (sep_inline, _) = split_cell_payload(PageKind::InteriorIndex, ps as usize, &sep).unwrap();
    let bad_idx_root = build_slotted_page(
        ps,
        PageKind::InteriorIndex,
        Some(2),
        &[encode_interior_index_cell(ps as usize, 2, sep.len() as u64, sep_inline, None).unwrap()],
    );
    let mut istore =
        VecPageStore::from_pages(vec![bad_idx_root, tbl_leaf], ps as usize).unwrap();
    assert_eq!(
        validate_tree_binary(&mut istore, page_no(1), TreeKind::Index),
        Err(Error::Corrupt)
    );
}

#[test]
fn adversarial_colliding_overflow_chain() {
    let ps = 512u32;
    // Build a table leaf cell whose overflow pointer aliases page 1 (the B-tree root itself).
    let big_payload = encode_record(&[RecordValue::Blob(vec![0x42; 700])]).unwrap();
    let (inline, ov_tail) = split_cell_payload(PageKind::LeafTable, ps as usize, &big_payload).unwrap();
    assert!(!ov_tail.is_empty());

    let cell = encode_leaf_table_cell(
        ps as usize,
        big_payload.len() as u64,
        1,
        inline,
        Some(1), // aliases the B-tree leaf page 1 itself!
    )
    .unwrap();
    let p1 = build_slotted_page(ps, PageKind::LeafTable, None, &[cell]);
    let mut store = VecPageStore::from_pages(vec![p1], ps as usize).unwrap();
    assert_eq!(
        validate_tree_binary(&mut store, page_no(1), TreeKind::Table),
        Err(Error::Corrupt)
    );
}
