//! Empirical validation & differential tests for Phase 2.5 B-Tree insertion
//! (`vsqlite_core::btree::insert`):
//! 1. Randomized `BTreeMap` oracle property tests for Table B+Trees (`page_size = 512` & `4096`):
//!    sequential ascending, reverse descending, deterministic PRNG random inserts, replacement
//!    (small -> overflow and overflow -> small reclaiming/reusing freelist pages), extreme rowids
//!    (`i64::MIN`, `-1`, `0`, `1`, `i64::MAX`), and multi-level cascading splits (`height >= 2`).
//! 2. Randomized `BTreeMap` oracle property tests for Index B-Trees (`page_size = 512` & `4096`):
//!    sequential, reverse, PRNG random, duplicate-prefix keys disambiguated by rowid suffix,
//!    mixed SQLite3 storage classes (`NULL`, `INT`, `REAL`, `TEXT`, `BLOB`), overflow index keys +
//!    freelist reuse, replacement (leaf and interior entries), and multi-level cascading splits
//!    (`height >= 2`).
//! 3. Bidirectional C `sqlite3` `.db` interop tests (`page_size = 512` & `4096`):
//!    create real `.db` via `sqlite3`, insert & replace rows/index entries with `vsqlite_core`,
//!    update header & write back, verify `PRAGMA integrity_check == "ok"` and query results via C
//!    `sqlite3`, then mutate further with C `sqlite3` and re-validate with `vsqlite_core`.
//! 4. Transactional rollback error atomicity over `Pager` (`insert_table_tx` /
//!    `insert_index_tx_binary`): verify errors return `Err(Error::Corrupt)`, roll `Pager` back to
//!    `TxMode::Idle`, restore `FreelistState`, and leave all pages untouched.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use vsqlite_core::{
    alloc_cell, compare_record_binary, decode_header, decode_page, decode_record,
    default_freelist_fuel, encode_header, encode_page, encode_record, insert_index_binary,
    insert_index_tx_binary, insert_table, insert_table_tx, lookup_index_binary, lookup_table,
    parse_cell, scan_index_binary, scan_table, validate_freelist, validate_tree_binary,
    BTreePageStore, Error, FreelistState, KeyBound, PageConfig, PageKind, PageNo, Pager,
    PagerPageStore, ParsedCell, RecordValue, SlottedPage, TreeKind, TxMode, VecPageStore,
};
use vsqlite_vfs::SimDisk;

// ---------------------------------------------------------------------------
// Helpers: TempDir, sqlite3 runner, deterministic PRNG, store setup
// ---------------------------------------------------------------------------

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("vsqlite-btree-insert-{prefix}-{pid}-{id}"));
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

/// Deterministic xorshift64 PRNG for reproducible property tests.
#[derive(Clone)]
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(if seed == 0 { 0x9E37_79B9_7F4A_7C15 } else { seed })
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn gen_range(&mut self, upper: usize) -> usize {
        (self.next_u64() as usize) % upper
    }
}

/// Wrapper implementing `Ord` via SQLite3's binary collation (`compare_record_binary`)
/// so a standard `BTreeMap<IndexKey, Vec<u8>>` acts as an exact oracle.
#[derive(Clone, Debug)]
struct IndexKey(Vec<RecordValue>);

impl PartialEq for IndexKey {
    fn eq(&self, other: &Self) -> bool {
        compare_record_binary(&self.0, &other.0) == std::cmp::Ordering::Equal
    }
}

impl Eq for IndexKey {}

impl PartialOrd for IndexKey {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for IndexKey {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        compare_record_binary(&self.0, &other.0)
    }
}

fn new_empty_tree_store(page_size: u32, kind: PageKind) -> (VecPageStore, FreelistState, PageNo) {
    let cfg_p1 = PageConfig::new(page_size, 0, true).expect("page 1 config");
    let cfg = PageConfig::new(page_size, 0, false).expect("page config");
    let p1 = SlottedPage::new_empty(cfg_p1, PageKind::LeafTable, None).expect("empty p1");
    let root_page = SlottedPage::new_empty(cfg, kind, None).expect("empty root");
    let pages = vec![
        encode_page(&p1).expect("encode p1"),
        encode_page(&root_page).expect("encode root"),
    ];
    let store = VecPageStore::from_pages(pages, page_size as usize).expect("VecPageStore");
    let freelist = FreelistState::new(0, 0, 2);
    (store, freelist, page_no(2))
}

fn make_table_payload(tag: u64, size: usize) -> Vec<u8> {
    let fill = (tag % 251) as u8;
    let blob = vec![fill; size];
    encode_record(&[
        RecordValue::Null,
        RecordValue::Text(format!("row-{tag:06}").into_bytes()),
        RecordValue::Blob(blob),
    ])
    .expect("encode table payload")
}

fn assert_table_matches_oracle(
    store: &mut VecPageStore,
    freelist: &FreelistState,
    root: PageNo,
    oracle: &BTreeMap<i64, Vec<u8>>,
    min_height: usize,
    ctx: &str,
) {
    let vt = validate_tree_binary(store, root, TreeKind::Table)
        .unwrap_or_else(|e| panic!("{ctx}: validate_tree_binary failed: {e:?}"));
    assert_eq!(vt.entry_count, oracle.len(), "{ctx}: entry count mismatch");
    assert!(
        vt.height >= min_height,
        "{ctx}: expected height >= {min_height}, got {}",
        vt.height
    );

    let mut reserved: BTreeSet<u32> = BTreeSet::new();
    reserved.insert(1);
    for p in &vt.btree_pages {
        reserved.insert(p.get());
    }
    for p in &vt.overflow_pages {
        reserved.insert(p.get());
    }
    let fuel = default_freelist_fuel(freelist.page_count);
    let vf = validate_freelist(store, freelist.first_trunk, freelist.total_free, &reserved, fuel)
        .unwrap_or_else(|e| panic!("{ctx}: validate_freelist failed: {e:?}"));
    assert_eq!(vf.total_free, freelist.total_free, "{ctx}: free count mismatch");

    let scanned = scan_table(store, root, KeyBound::Unbounded, KeyBound::Unbounded)
        .unwrap_or_else(|e| panic!("{ctx}: scan_table failed: {e:?}"));
    assert_eq!(scanned.len(), oracle.len(), "{ctx}: scan len mismatch");
    for ((got_id, got_payload), (&exp_id, exp_payload)) in scanned.iter().zip(oracle.iter()) {
        assert_eq!(got_id, &exp_id, "{ctx}: scan rowid mismatch");
        assert_eq!(got_payload, exp_payload, "{ctx}: scan payload mismatch for {exp_id}");
    }

    for (&id, exp_payload) in oracle {
        let got = lookup_table(store, root, id)
            .unwrap_or_else(|e| panic!("{ctx}: lookup_table({id}) failed: {e:?}"));
        assert_eq!(got.as_deref(), Some(exp_payload.as_slice()), "{ctx}: lookup({id}) mismatch");
    }
}

fn assert_index_matches_oracle(
    store: &mut VecPageStore,
    freelist: &FreelistState,
    root: PageNo,
    oracle: &BTreeMap<IndexKey, Vec<u8>>,
    min_height: usize,
    ctx: &str,
) {
    let vi = validate_tree_binary(store, root, TreeKind::Index)
        .unwrap_or_else(|e| panic!("{ctx}: validate_tree_binary failed: {e:?}"));
    assert_eq!(vi.entry_count, oracle.len(), "{ctx}: index entry count mismatch");
    assert!(
        vi.height >= min_height,
        "{ctx}: expected index height >= {min_height}, got {}",
        vi.height
    );

    let mut reserved: BTreeSet<u32> = BTreeSet::new();
    reserved.insert(1);
    for p in &vi.btree_pages {
        reserved.insert(p.get());
    }
    for p in &vi.overflow_pages {
        reserved.insert(p.get());
    }
    let fuel = default_freelist_fuel(freelist.page_count);
    let vf = validate_freelist(store, freelist.first_trunk, freelist.total_free, &reserved, fuel)
        .unwrap_or_else(|e| panic!("{ctx}: validate_freelist failed: {e:?}"));
    assert_eq!(vf.total_free, freelist.total_free, "{ctx}: free count mismatch");

    let scanned = scan_index_binary(store, root, KeyBound::Unbounded, KeyBound::Unbounded)
        .unwrap_or_else(|e| panic!("{ctx}: scan_index_binary failed: {e:?}"));
    assert_eq!(scanned.len(), oracle.len(), "{ctx}: index scan len mismatch");
    for ((_got_vals, got_rec), exp_payload) in scanned.iter().zip(oracle.values()) {
        assert_eq!(got_rec, exp_payload, "{ctx}: index scan record bytes mismatch");
    }

    for (key, exp_payload) in oracle {
        let got = lookup_index_binary(store, root, &key.0)
            .unwrap_or_else(|e| panic!("{ctx}: lookup_index_binary failed: {e:?}"));
        assert_eq!(got.as_deref(), Some(exp_payload.as_slice()), "{ctx}: index lookup mismatch");
    }
}

fn collect_index_locations(
    store: &mut VecPageStore,
    root: PageNo,
) -> (Vec<Vec<RecordValue>>, Vec<Vec<RecordValue>>) {
    let ps = store.page_size();
    let res = store.reserved_bytes();
    let usable = (ps - u32::from(res)) as usize;
    let mut interior = Vec::new();
    let mut leaf = Vec::new();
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
            let (payload, _) =
                vsqlite_core::materialize_cell_payload(store, &parsed).expect("materialize");
            let rec = decode_record(&payload).expect("decode_record");
            if page.kind.is_interior() {
                interior.push(rec);
            } else {
                leaf.push(rec);
            }
        }
        if let Some(rc) = page.right_most_child {
            stack.push(rc);
        }
    }
    (interior, leaf)
}

fn read_db_into_vec_store(db_bytes: &[u8], page_size: u32, reserved_space: u8) -> VecPageStore {
    let ps = page_size as usize;
    let usable = (page_size - u32::from(reserved_space)) as usize;
    assert_eq!(db_bytes.len() % ps, 0, "db file length must be multiple of page_size");
    let pages: Vec<Vec<u8>> = db_bytes.chunks_exact(ps).map(|c| c.to_vec()).collect();
    VecPageStore::from_pages(pages, usable).expect("VecPageStore::from_pages")
}

fn write_vec_store_to_bytes(store: &VecPageStore, page_size: u32) -> Vec<u8> {
    let ps = page_size as usize;
    let mut out = Vec::with_capacity(store.pages().len() * ps);
    for p in store.pages() {
        if p.len() == ps {
            out.extend_from_slice(p);
        } else {
            assert!(p.len() < ps, "page buffer larger than page_size");
            out.extend_from_slice(p);
            out.resize(out.len() + (ps - p.len()), 0);
        }
    }
    out
}

// ===========================================================================
// Test 1: Randomized BTreeMap oracle property tests for Table B+Trees
// ===========================================================================

#[test]
fn table_btree_oracle_seq_rev_rand_replace_and_overflow() {
    for &page_size in &[512u32, 4096u32] {
        let (seq_count, min_h) = if page_size == 512 { (400i64, 2usize) } else { (600i64, 1usize) };

        // --- Pattern A: Sequential ascending + cascading splits ---
        let (mut store, mut fl, root) = new_empty_tree_store(page_size, PageKind::LeafTable);
        let mut oracle: BTreeMap<i64, Vec<u8>> = BTreeMap::new();
        for i in 1..=seq_count {
            let payload = make_table_payload(i as u64, if page_size == 512 { 80 } else { 140 });
            let out = insert_table(&mut store, &mut fl, root, i, &payload).expect("seq insert");
            assert!(!out.replaced);
            oracle.insert(i, payload);
        }
        assert_table_matches_oracle(
            &mut store,
            &fl,
            root,
            &oracle,
            min_h,
            &format!("table seq ps={page_size}"),
        );

        // --- Pattern B: Reverse descending ---
        let (mut store, mut fl, root) = new_empty_tree_store(page_size, PageKind::LeafTable);
        let mut oracle: BTreeMap<i64, Vec<u8>> = BTreeMap::new();
        for i in (1..=seq_count).rev() {
            let payload = make_table_payload((i * 3) as u64, if page_size == 512 { 80 } else { 140 });
            let out = insert_table(&mut store, &mut fl, root, i, &payload).expect("rev insert");
            assert!(!out.replaced);
            oracle.insert(i, payload);
        }
        assert_table_matches_oracle(
            &mut store,
            &fl,
            root,
            &oracle,
            min_h,
            &format!("table rev ps={page_size}"),
        );

        // --- Pattern C: PRNG random + extreme rowids + small<->overflow replacement + freelist reuse ---
        let (mut store, mut fl, root) = new_empty_tree_store(page_size, PageKind::LeafTable);
        let mut oracle: BTreeMap<i64, Vec<u8>> = BTreeMap::new();
        let mut rng = Rng::new(0xDEAD_BEEF_CAFE_0000 ^ (page_size as u64));

        // Seed extreme rowids first.
        let extremes = [i64::MIN, i64::MIN + 1, -1_000_000, -1, 0, 1, i64::MAX - 1, i64::MAX];
        for (idx, &rid) in extremes.iter().enumerate() {
            let payload = make_table_payload(9000 + idx as u64, 48);
            let out = insert_table(&mut store, &mut fl, root, rid, &payload).expect("extreme insert");
            assert!(!out.replaced);
            oracle.insert(rid, payload);
        }

        // Insert 300 random rowids with mixed inline & overflow sizes.
        let key_space = if page_size == 512 { 350 } else { 450 };
        let mut saw_overflow_reclaim = false;
        let mut saw_freelist_reuse = false;
        let mut prev_free = fl.total_free;

        for step in 0..380u64 {
            let rid = (rng.gen_range(key_space) as i64) * 7 - 500;
            let size = match step % 5 {
                0 => (page_size as usize) * 2 + 29, // multi-page overflow
                1 => (page_size as usize) + 17,     // single-page overflow
                _ => 32 + rng.gen_range(64),        // small inline
            };
            let payload = make_table_payload(step + 1, size);
            let existed = oracle.contains_key(&rid);
            let out = insert_table(&mut store, &mut fl, root, rid, &payload).expect("rand insert");
            assert_eq!(out.replaced, existed, "ps={page_size} step={step} rid={rid}");
            oracle.insert(rid, payload);

            if fl.total_free > prev_free {
                saw_overflow_reclaim = true;
            } else if fl.total_free < prev_free {
                saw_freelist_reuse = true;
            }
            prev_free = fl.total_free;
        }

        // Explicitly replace an existing rowid small -> overflow -> small.
        let big = make_table_payload(77_001, (page_size as usize) * 3 + 5);
        assert!(insert_table(&mut store, &mut fl, root, i64::MIN, &big).unwrap().replaced);
        oracle.insert(i64::MIN, big);
        let free_before_shrink = fl.total_free;

        let small = make_table_payload(77_002, 16);
        assert!(insert_table(&mut store, &mut fl, root, i64::MIN, &small).unwrap().replaced);
        oracle.insert(i64::MIN, small);
        assert!(
            fl.total_free > free_before_shrink,
            "ps={page_size}: shrinking overflow payload must return pages to freelist"
        );
        assert!(saw_overflow_reclaim || fl.total_free > free_before_shrink);

        // Allocate more overflow rows to consume reclaimed freelist pages.
        let free_before_reuse = fl.total_free;
        for extra in 0..8u64 {
            let rid = 50_000 + extra as i64;
            let payload = make_table_payload(88_000 + extra, (page_size as usize) * 2 + 11);
            let out = insert_table(&mut store, &mut fl, root, rid, &payload).expect("reuse insert");
            assert!(!out.replaced);
            oracle.insert(rid, payload);
        }
        if fl.total_free < free_before_reuse {
            saw_freelist_reuse = true;
        }

        assert!(saw_overflow_reclaim, "ps={page_size}: expected overflow reclaim");
        assert!(saw_freelist_reuse, "ps={page_size}: expected freelist reuse");

        assert_table_matches_oracle(
            &mut store,
            &fl,
            root,
            &oracle,
            min_h,
            &format!("table rand+replace+overflow ps={page_size}"),
        );
    }
}

// ===========================================================================
// Test 2: Randomized BTreeMap oracle property tests for Index B-Trees
// ===========================================================================

#[test]
fn index_btree_oracle_seq_rev_rand_mixed_types_and_replace() {
    for &page_size in &[512u32, 4096u32] {
        let (count, min_h) = if page_size == 512 { (260i64, 2usize) } else { (420i64, 1usize) };

        // --- Pattern A: Sequential ascending + cascading splits ---
        let (mut store, mut fl, root) = new_empty_tree_store(page_size, PageKind::LeafIndex);
        let mut oracle: BTreeMap<IndexKey, Vec<u8>> = BTreeMap::new();
        for i in 1..=count {
            let key = vec![
                RecordValue::Text(format!("key-{i:05}-padding-abcdefgh").into_bytes()),
                RecordValue::Integer(i),
            ];
            let bytes = encode_record(&key).expect("encode index key");
            let out = insert_index_binary(&mut store, &mut fl, root, &bytes).expect("seq idx");
            assert!(!out.replaced);
            oracle.insert(IndexKey(key), bytes);
        }
        assert_index_matches_oracle(
            &mut store,
            &fl,
            root,
            &oracle,
            min_h,
            &format!("index seq ps={page_size}"),
        );

        // --- Pattern B: Reverse descending ---
        let (mut store, mut fl, root) = new_empty_tree_store(page_size, PageKind::LeafIndex);
        let mut oracle: BTreeMap<IndexKey, Vec<u8>> = BTreeMap::new();
        for i in (1..=count).rev() {
            let key = vec![
                RecordValue::Text(format!("rev-{i:05}-padding-abcdefgh").into_bytes()),
                RecordValue::Integer(i),
            ];
            let bytes = encode_record(&key).expect("encode index key");
            let out = insert_index_binary(&mut store, &mut fl, root, &bytes).expect("rev idx");
            assert!(!out.replaced);
            oracle.insert(IndexKey(key), bytes);
        }
        assert_index_matches_oracle(
            &mut store,
            &fl,
            root,
            &oracle,
            min_h,
            &format!("index rev ps={page_size}"),
        );

        // --- Pattern C: PRNG random + mixed SQLite3 types + duplicate prefixes + overflow ---
        let (mut store, mut fl, root) = new_empty_tree_store(page_size, PageKind::LeafIndex);
        let mut oracle: BTreeMap<IndexKey, Vec<u8>> = BTreeMap::new();
        let mut rng = Rng::new(0x1234_5678_9ABC_DEF0 ^ (page_size as u64));

        // Duplicate prefixes disambiguated by rowid suffix.
        for rid in 1..=25i64 {
            let key = vec![
                RecordValue::Text(b"dup-prefix".to_vec()),
                RecordValue::Integer(rid),
            ];
            let bytes = encode_record(&key).expect("encode dup prefix");
            assert!(!insert_index_binary(&mut store, &mut fl, root, &bytes).unwrap().replaced);
            oracle.insert(IndexKey(key), bytes);
        }

        // Mixed storage classes: NULL, INT, REAL, TEXT, BLOB.
        for step in 0..220u64 {
            let rid = (rng.gen_range(260) as i64) + 100;
            let k0 = match step % 6 {
                0 => RecordValue::Null,
                1 => RecordValue::Integer((rng.gen_range(50) as i64) - 25),
                2 => RecordValue::Real(((rng.gen_range(100) as f64) * 0.5 - 25.0).to_bits()),
                3 => RecordValue::Text(format!("t-{:03}", rng.gen_range(40)).into_bytes()),
                4 => RecordValue::Blob(vec![(rng.gen_range(250)) as u8; 16 + rng.gen_range(24)]),
                _ => {
                    // Overflow index key.
                    let len = (page_size as usize) + 33;
                    RecordValue::Blob(vec![(step % 251) as u8; len])
                }
            };
            let key = vec![k0, RecordValue::Integer(rid)];
            let bytes = encode_record(&key).expect("encode mixed key");
            let ik = IndexKey(key);
            let existed = oracle.contains_key(&ik);
            let out = insert_index_binary(&mut store, &mut fl, root, &bytes).expect("mixed idx");
            assert_eq!(out.replaced, existed, "ps={page_size} step={step}");
            oracle.insert(ik, bytes);
        }

        // Explicitly replace an existing interior key and an existing leaf key.
        let (interior_keys, leaf_keys) = collect_index_locations(&mut store, root);
        assert!(!interior_keys.is_empty(), "ps={page_size}: expected interior index keys");
        assert!(!leaf_keys.is_empty(), "ps={page_size}: expected leaf index keys");

        for target in [interior_keys[0].clone(), leaf_keys[0].clone()] {
            let bytes = encode_record(&target).expect("encode replacement key");
            let out = insert_index_binary(&mut store, &mut fl, root, &bytes).expect("replace idx");
            assert!(out.replaced, "ps={page_size}: expected replaced=true");
            oracle.insert(IndexKey(target), bytes);
        }

        assert_index_matches_oracle(
            &mut store,
            &fl,
            root,
            &oracle,
            min_h,
            &format!("index rand+mixed+replace+overflow ps={page_size}"),
        );
    }
}

// ===========================================================================
// Test 3: Bidirectional C sqlite3 .db interop (page_size = 512 and 4096)
// ===========================================================================

#[test]
fn bidirectional_sqlite3_interop_table_and_index() {
    for &page_size in &[512u32, 4096u32] {
        let dir = TempDir::new(&format!("bidi-ps{page_size}"));
        let db_path = dir.path.join("interop.db");

        // 1. Create real SQLite3 .db with table + secondary index + seed rows.
        run_sqlite3(
            &db_path,
            &format!(
                "PRAGMA page_size = {page_size};\n\
                 PRAGMA auto_vacuum = NONE;\n\
                 CREATE TABLE items(id INTEGER PRIMARY KEY, name TEXT, data BLOB);\n\
                 CREATE INDEX idx_items_name ON items(name);\n\
                 INSERT INTO items(id, name, data) VALUES (1, 'seed-001', X'01020304');\n\
                 INSERT INTO items(id, name, data) VALUES (2, 'seed-002', X'05060708');\n\
                 INSERT INTO items(id, name, data) VALUES (3, 'seed-003', X'090A0B0C');\n"
            ),
        );

        let table_root = rootpage_of(&db_path, "table", "items");
        let index_root = rootpage_of(&db_path, "index", "idx_items_name");

        let db_bytes = fs::read(&db_path).expect("read initial db");
        let mut hdr = decode_header(&db_bytes[..100]).expect("decode header");
        assert_eq!(hdr.page_size, page_size);

        let mut store = read_db_into_vec_store(&db_bytes, page_size, hdr.reserved_space);
        let mut fl = FreelistState::new(
            hdr.first_freelist_trunk_page,
            hdr.total_freelist_pages,
            store.pages().len() as u32,
        );

        // Track expected rows (id -> (name, data_len)).
        let mut expected_rows: BTreeMap<i64, (String, usize)> = BTreeMap::new();
        expected_rows.insert(1, ("seed-001".to_string(), 4));
        expected_rows.insert(2, ("seed-002".to_string(), 4));
        expected_rows.insert(3, ("seed-003".to_string(), 4));

        // 2. Replace existing row 2 (keeps name 'seed-002' so index remains consistent).
        let replaced_blob = vec![0xABu8; 64];
        let replaced_payload = encode_record(&[
            RecordValue::Null,
            RecordValue::Text(b"seed-002".to_vec()),
            RecordValue::Blob(replaced_blob.clone()),
        ])
        .expect("encode replaced row");
        let rep_out = insert_table(&mut store, &mut fl, table_root, 2, &replaced_payload)
            .expect("replace row 2");
        assert!(rep_out.replaced);
        expected_rows.insert(2, ("seed-002".to_string(), replaced_blob.len()));

        // 3. Insert many new rows + index entries to force leaf splits, interior splits,
        //    root growth, and overflow pages.
        let insert_count = if page_size == 512 { 160i64 } else { 600i64 };
        let mut table_splits = 0usize;
        let mut index_splits = 0usize;
        for i in 10..10 + insert_count {
            let name = format!("item-{:04}", (i * 37) % 1000);
            let data_len = if i % 19 == 0 {
                (page_size as usize) * 2 + 13
            } else {
                48
            };
            let data = vec![(i % 251) as u8; data_len];

            let t_payload = encode_record(&[
                RecordValue::Null,
                RecordValue::Text(name.as_bytes().to_vec()),
                RecordValue::Blob(data),
            ])
            .expect("encode table row");
            let t_out = insert_table(&mut store, &mut fl, table_root, i, &t_payload)
                .expect("insert_table");
            assert!(!t_out.replaced);
            table_splits += t_out.splits;

            let idx_payload = encode_record(&[
                RecordValue::Text(name.as_bytes().to_vec()),
                RecordValue::Integer(i),
            ])
            .expect("encode index entry");
            let i_out = insert_index_binary(&mut store, &mut fl, index_root, &idx_payload)
                .expect("insert_index_binary");
            assert!(!i_out.replaced);
            index_splits += i_out.splits;

            expected_rows.insert(i, (name, data_len));
        }

        assert!(table_splits >= 2, "ps={page_size}: expected table splits, got {table_splits}");
        assert!(index_splits >= 2, "ps={page_size}: expected index splits, got {index_splits}");

        // 4. Update page 1's 100-byte SQLite3 header and write back to disk.
        hdr.database_size_pages = fl.page_count;
        hdr.first_freelist_trunk_page = fl.first_trunk;
        hdr.total_freelist_pages = fl.total_free;
        hdr.file_change_counter = hdr.file_change_counter.wrapping_add(1);
        hdr.version_valid_for = hdr.file_change_counter;

        let mut encoded_hdr = [0u8; 100];
        encode_header(&hdr, &mut encoded_hdr).expect("encode_header");
        store.page_mut(1).expect("page 1")[..100].copy_from_slice(&encoded_hdr);
        let updated_bytes = write_vec_store_to_bytes(&store, page_size);
        fs::write(&db_path, &updated_bytes).expect("write updated db");

        // 5. Verify with C sqlite3 PRAGMA integrity_check!
        let check = run_sqlite3(&db_path, "PRAGMA integrity_check;\n");
        assert_eq!(
            check.trim(),
            "ok",
            "ps={page_size}: sqlite3 integrity_check failed: {check}"
        );

        // 6. Verify table & index queries via C sqlite3 match 100%.
        let table_dump = run_sqlite3(
            &db_path,
            "SELECT id, name, length(data) FROM items ORDER BY id;\n",
        );
        let mut got_table: BTreeMap<i64, (String, usize)> = BTreeMap::new();
        for line in table_dump.lines() {
            let parts: Vec<&str> = line.split('|').collect();
            assert_eq!(parts.len(), 3);
            let id: i64 = parts[0].parse().unwrap();
            let name = parts[1].to_string();
            let len: usize = parts[2].parse().unwrap();
            got_table.insert(id, (name, len));
        }
        assert_eq!(got_table, expected_rows, "ps={page_size}: table query mismatch");

        let index_dump = run_sqlite3(&db_path, "SELECT name, id FROM items ORDER BY name, id;\n");
        let mut expected_index: Vec<(String, i64)> = expected_rows
            .iter()
            .map(|(&id, (name, _))| (name.clone(), id))
            .collect();
        expected_index.sort();
        let got_index: Vec<(String, i64)> = index_dump
            .lines()
            .map(|line| {
                let parts: Vec<&str> = line.split('|').collect();
                assert_eq!(parts.len(), 2);
                (parts[0].to_string(), parts[1].parse().unwrap())
            })
            .collect();
        assert_eq!(got_index, expected_index, "ps={page_size}: index query mismatch");

        // 7. Let C sqlite3 insert MORE rows and update/delete some rows, re-check integrity,
        //    and re-validate both trees with vsqlite_core::validate_tree_binary.
        let mut more_sql = String::from("BEGIN;\n");
        for i in 1000..1030i64 {
            let blob = vec![0x5Au8; if i % 7 == 0 { page_size as usize + 10 } else { 20 }];
            more_sql.push_str(&format!(
                "INSERT INTO items(id, name, data) VALUES ({i}, 'c-added-{i}', X'{}');\n",
                to_hex_upper(&blob)
            ));
        }
        more_sql.push_str("UPDATE items SET name = 'updated-10', data = X'AABBCC' WHERE id = 10;\n");
        more_sql.push_str("DELETE FROM items WHERE id IN (1, 15, 20, 25);\n");
        more_sql.push_str("COMMIT;\n");
        run_sqlite3(&db_path, &more_sql);

        let check2 = run_sqlite3(&db_path, "PRAGMA integrity_check;\n");
        assert_eq!(
            check2.trim(),
            "ok",
            "ps={page_size}: post-sqlite3-mutation integrity_check failed: {check2}"
        );

        let final_bytes = fs::read(&db_path).expect("read final db");
        let mut final_store = read_db_into_vec_store(&final_bytes, page_size, hdr.reserved_space);
        let final_count: usize = run_sqlite3(&db_path, "SELECT COUNT(*) FROM items;\n")
            .trim()
            .parse()
            .unwrap();

        let vt = validate_tree_binary(&mut final_store, table_root, TreeKind::Table)
            .expect("validate final table tree");
        let vi = validate_tree_binary(&mut final_store, index_root, TreeKind::Index)
            .expect("validate final index tree");
        assert_eq!(vt.entry_count, final_count);
        assert_eq!(vi.entry_count, final_count);
    }
}

// ===========================================================================
// Test 4: Transactional rollback error atomicity over Pager
// ===========================================================================

#[test]
fn pager_tx_insert_rollback_atomicity_on_corrupt_tree() {
    let page_size = 4096usize;
    let page_size_u32 = 4096u32;
    let cfg_p1 = PageConfig::new(page_size_u32, 0, true).unwrap();
    let cfg = PageConfig::new(page_size_u32, 0, false).unwrap();

    // Build a 3-page DB:
    //   Page 1: empty placeholder
    //   Page 2: corrupt Table root (InteriorTable whose child loops back to page 2)
    //   Page 3: corrupt Index root (wrong page kind: LeafTable instead of LeafIndex)
    let p1 = SlottedPage::new_empty(cfg_p1, PageKind::LeafTable, None).unwrap();
    let mut p2 = SlottedPage::new_empty(cfg, PageKind::InteriorTable, Some(2)).unwrap();
    let loop_cell = vsqlite_core::encode_interior_table_cell(2, 100);
    p2 = alloc_cell(&p2, 0, &loop_cell).unwrap();
    let p3 = SlottedPage::new_empty(cfg, PageKind::LeafTable, None).unwrap();

    let mut image = Vec::with_capacity(3 * page_size);
    image.extend_from_slice(&encode_page(&p1).unwrap());
    image.extend_from_slice(&encode_page(&p2).unwrap());
    image.extend_from_slice(&encode_page(&p3).unwrap());
    let original_image = image.clone();

    let disk = SimDisk::from_bytes(&image);
    let mut pager = Pager::new(disk, page_size, 16).expect("create pager");
    let mut fl = FreelistState::new(0, 0, 3);
    let initial_fl = fl;

    // 1. Corrupt table tree (cycle): insert_table_tx returns Err(Error::Corrupt) and rolls back.
    let payload = make_table_payload(1, 32);
    let err = insert_table_tx(&mut pager, &mut fl, page_size, page_no(2), 50, &payload)
        .expect_err("expected corrupt error on cyclic table tree");
    assert_eq!(err, Error::Corrupt);
    assert_eq!(pager.mode(), TxMode::Idle);
    assert_eq!(fl, initial_fl);

    // 2. Corrupt index tree (bad page kind): insert_index_tx_binary returns Err(Error::Corrupt).
    let rec = encode_record(&[RecordValue::Text(b"k".to_vec()), RecordValue::Integer(1)]).unwrap();
    let err = insert_index_tx_binary(&mut pager, &mut fl, page_size, page_no(3), &rec)
        .expect_err("expected corrupt error on wrong page kind");
    assert_eq!(err, Error::Corrupt);
    assert_eq!(pager.mode(), TxMode::Idle);
    assert_eq!(fl, initial_fl);

    // 3. Invalid record bytes on valid empty index root: rollback leaves everything untouched.
    let bad_record = [0xFFu8, 0xFF, 0xFF];
    let err = insert_index_tx_binary(&mut pager, &mut fl, page_size, page_no(3), &bad_record)
        .expect_err("expected error on invalid record bytes");
    assert!(matches!(err, Error::Corrupt | Error::UnexpectedEof));
    assert_eq!(pager.mode(), TxMode::Idle);
    assert_eq!(fl, initial_fl);

    // 4. Verify all pages remain byte-for-byte identical to original image.
    pager.begin_read().unwrap();
    {
        let mut store = PagerPageStore::new(&mut pager, 3, page_size).unwrap();
        for pno in 1..=3u32 {
            let got = store.read_btree_page(pno).unwrap();
            let start = (pno as usize - 1) * page_size;
            let end = start + page_size;
            assert_eq!(got, &original_image[start..end], "page {pno} modified after rollback");
        }
    }
    pager.rollback().unwrap();
}
