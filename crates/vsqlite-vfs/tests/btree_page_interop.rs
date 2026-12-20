//! Empirical validation tests for `vsqlite_core::btree` slotted-page codec:
//! 1. Real C `sqlite3` (3.51.0) golden-page interoperability tests
//! 2. Deterministic xorshift64 mutation & random-buffer fuzzing
//! 3. Randomized allocation & defragmentation trace vs. `Vec<Vec<u8>>` cell-list oracle

use std::collections::BTreeSet;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use vsqlite_core::btree::MAX_FRAGMENTED_FREE_BYTES;
use vsqlite_core::{
    alloc_cell, decode_header, decode_page, defrag, encode_interior_index_cell,
    encode_interior_table_cell, encode_leaf_index_cell, encode_leaf_table_cell, encode_page,
    inline_payload_len, AllocError, CellSlot, Error, Freeblock, PageConfig, PageKind, ParsedCell,
    SlottedPage,
};

// ---------------------------------------------------------------------------
// Helpers: TempDir, sqlite3 runner, deterministic xorshift64 PRNG
// ---------------------------------------------------------------------------

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("vsqlite-btree-{prefix}-{pid}-{id}"));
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

fn query_btree_pages(db_path: &Path) -> BTreeSet<u32> {
    let out = run_sqlite3(
        db_path,
        "SELECT DISTINCT pageno FROM dbstat WHERE pagetype IN ('leaf', 'internal') ORDER BY pageno;\n",
    );
    let mut set = BTreeSet::new();
    for line in out.lines() {
        let trimmed = line.trim();
        if !trimmed.is_empty() {
            let pno: u32 = trimmed.parse().expect("parse pageno from dbstat");
            set.insert(pno);
        }
    }
    set
}

fn page_slice(db_bytes: &[u8], page_size: u32, page_no: u32) -> &[u8] {
    let ps = page_size as usize;
    let start = (page_no as usize - 1) * ps;
    &db_bytes[start..start + ps]
}

fn assert_page_roundtrip(page: &SlottedPage) {
    assert!(
        page.check_inv(),
        "page invariant failed for {:?} {:?}",
        page.cfg,
        page.kind
    );
    let encoded = encode_page(page).expect("encode valid SlottedPage");
    let redecoded = decode_page(page.cfg, &encoded).expect("re-decode encoded SlottedPage");
    assert_eq!(redecoded, *page, "round-trip mismatch for {:?} {:?}", page.cfg, page.kind);
}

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

    fn next_u8(&mut self) -> u8 {
        self.next_u64() as u8
    }

    fn next_u16(&mut self) -> u16 {
        self.next_u64() as u16
    }

    fn next_u32(&mut self) -> u32 {
        self.next_u64() as u32
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        if bound == 0 {
            0
        } else {
            (self.next_u64() as usize) % bound
        }
    }

    fn fill_bytes(&mut self, buf: &mut [u8]) {
        for b in buf.iter_mut() {
            *b = self.next_u8();
        }
    }
}

fn make_valid_cell(
    rng: &mut Rng,
    kind: PageKind,
    usable_size: usize,
    allow_overflow: bool,
) -> Vec<u8> {
    let rowid = (rng.next_u64() & 0x00FF_FFFF_FFFF) as i64;
    let left_child = (rng.next_u32() & 0x00FF_FFFF).max(2);
    match kind {
        PageKind::InteriorTable => encode_interior_table_cell(left_child, rowid),
        PageKind::LeafTable => {
            let max_local = usable_size - 35;
            let total_len: u64 = if allow_overflow && rng.next_usize(10) == 0 {
                (max_local + 1 + rng.next_usize(400)) as u64
            } else {
                let cap = max_local.min(64);
                rng.next_usize(cap + 1) as u64
            };
            let (inline_len, has_ov) = inline_payload_len(kind, usable_size, total_len).unwrap();
            let mut payload = vec![0u8; inline_len];
            rng.fill_bytes(&mut payload);
            let ov = if has_ov { Some(left_child) } else { None };
            encode_leaf_table_cell(usable_size, total_len, rowid, &payload, ov).unwrap()
        }
        PageKind::LeafIndex => {
            let max_local = ((usable_size - 12) * 64 / 255) - 23;
            let total_len: u64 = if allow_overflow && rng.next_usize(10) == 0 {
                (max_local + 1 + rng.next_usize(300)) as u64
            } else {
                let cap = max_local.min(48);
                rng.next_usize(cap + 1) as u64
            };
            let (inline_len, has_ov) = inline_payload_len(kind, usable_size, total_len).unwrap();
            let mut payload = vec![0u8; inline_len];
            rng.fill_bytes(&mut payload);
            let ov = if has_ov { Some(left_child) } else { None };
            encode_leaf_index_cell(usable_size, total_len, &payload, ov).unwrap()
        }
        PageKind::InteriorIndex => {
            let max_local = ((usable_size - 12) * 64 / 255) - 23;
            let total_len: u64 = if allow_overflow && rng.next_usize(10) == 0 {
                (max_local + 1 + rng.next_usize(300)) as u64
            } else {
                let cap = max_local.min(48);
                rng.next_usize(cap + 1) as u64
            };
            let (inline_len, has_ov) = inline_payload_len(kind, usable_size, total_len).unwrap();
            let mut payload = vec![0u8; inline_len];
            rng.fill_bytes(&mut payload);
            let ov = if has_ov { Some(left_child) } else { None };
            encode_interior_index_cell(usable_size, left_child, total_len, &payload, ov).unwrap()
        }
    }
}

fn build_seeded_page_with_freeblocks(
    cfg: PageConfig,
    kind: PageKind,
    freeblock_sizes: &[u16],
    initial_frag: u8,
) -> SlottedPage {
    let rmc = if kind.is_interior() { Some(7) } else { None };
    let mut page = SlottedPage::new_empty(cfg, kind, rmc).unwrap();
    let usable = cfg.usable_size();
    let mut rng = Rng::new(0xABCD_1234_5678_90EF ^ (usable as u64));

    let mut cursor = usable;
    let mut cells = Vec::new();
    let mut freeblocks = Vec::new();

    // Place a couple of small cells alternating with freeblocks from the end of the page downward.
    for &fb_sz in freeblock_sizes {
        let cell = make_valid_cell(&mut rng, kind, usable, false);
        cursor -= cell.len();
        cells.push(CellSlot {
            offset: cursor as u16,
            data: cell,
        });
        cursor -= fb_sz as usize;
        freeblocks.push(Freeblock {
            offset: cursor as u16,
            size: fb_sz,
        });
    }
    // Sort freeblocks in strictly increasing offset order as required by PageInv.
    freeblocks.sort_by_key(|fb| fb.offset);

    page.cells = cells;
    page.freeblocks = freeblocks;
    page.cell_content_start = cursor as u32;
    page.fragmented_free_bytes = initial_frag;
    assert!(page.check_inv(), "seeded page must satisfy PageInv");
    page
}

// ===========================================================================
// Group 1: Real C sqlite3 (3.51.0) golden-page interop tests
// ===========================================================================

#[test]
fn interop_sqlite3_all_four_page_kinds_and_page_one() {
    let dir = TempDir::new("all-kinds");
    let db_path = dir.path.join("all_kinds.db");

    let sql = "\
PRAGMA page_size = 512;
PRAGMA auto_vacuum = NONE;
CREATE TABLE t (id INTEGER PRIMARY KEY, k TEXT NOT NULL, v TEXT NOT NULL);
CREATE INDEX idx_k ON t (k);
WITH RECURSIVE seq(x) AS (
    SELECT 1
    UNION ALL
    SELECT x + 1 FROM seq WHERE x < 300
)
INSERT INTO t (id, k, v)
SELECT x, printf('key-%05d-%050d', x, x * 17), printf('val-%05d-%030d', x, x * 31)
FROM seq;
";
    run_sqlite3(&db_path, sql);

    let db_bytes = fs::read(&db_path).expect("read sqlite3 db");
    let hdr = decode_header(&db_bytes[..100]).expect("decode db header");
    assert_eq!(hdr.page_size, 512);
    assert_eq!(db_bytes.len() % hdr.page_size as usize, 0);
    let page_count = (db_bytes.len() / hdr.page_size as usize) as u32;
    assert!(page_count >= 10, "expected many 512-byte pages, got {page_count}");

    let mut seen_interior_index = false;
    let mut seen_interior_table = false;
    let mut seen_leaf_index = false;
    let mut seen_leaf_table = false;

    for pno in 1..=page_count {
        let cfg = PageConfig::new(hdr.page_size, hdr.reserved_space, pno == 1).unwrap();
        let raw = page_slice(&db_bytes, hdr.page_size, pno);
        let page = decode_page(cfg, raw)
            .unwrap_or_else(|e| panic!("failed to decode page {pno}: {e:?}"));
        assert_page_roundtrip(&page);

        if pno == 1 {
            assert_eq!(page.page_one_header.len(), 100);
            assert_eq!(&page.page_one_header[..16], b"SQLite format 3\0");
        } else {
            assert!(page.page_one_header.is_empty());
        }

        let parsed = page
            .parsed_cells()
            .unwrap_or_else(|e| panic!("parsed_cells failed on page {pno}: {e:?}"));
        assert_eq!(parsed.len(), page.cells.len());

        match page.kind {
            PageKind::InteriorIndex => {
                seen_interior_index = true;
                assert!(page.right_most_child.is_some());
            }
            PageKind::InteriorTable => {
                seen_interior_table = true;
                assert!(page.right_most_child.is_some());
            }
            PageKind::LeafIndex => {
                seen_leaf_index = true;
                assert!(page.right_most_child.is_none());
            }
            PageKind::LeafTable => {
                seen_leaf_table = true;
                assert!(page.right_most_child.is_none());
            }
        }
    }

    assert!(seen_interior_index, "did not observe InteriorIndex (0x02)");
    assert!(seen_interior_table, "did not observe InteriorTable (0x05)");
    assert!(seen_leaf_index, "did not observe LeafIndex (0x0A)");
    assert!(seen_leaf_table, "did not observe LeafTable (0x0D)");
}

#[test]
fn interop_sqlite3_65536_empty_and_populated() {
    let dir = TempDir::new("page65536");
    let db_path = dir.path.join("big.db");

    // Step 1: Create DB with 65536-byte pages and an empty table root page.
    let init_sql = "\
PRAGMA page_size = 65536;
CREATE TABLE empty_t (id INTEGER PRIMARY KEY, val TEXT);
";
    run_sqlite3(&db_path, init_sql);

    let db_bytes = fs::read(&db_path).expect("read 65536 db (empty)");
    let hdr = decode_header(&db_bytes[..100]).expect("decode header");
    assert_eq!(hdr.page_size, 65536);
    assert_eq!(db_bytes.len(), 2 * 65536);
    let usable64 = (hdr.page_size - hdr.reserved_space as u32) as usize;

    let cfg1 = PageConfig::new(65536, hdr.reserved_space, true).unwrap();
    let page1 = decode_page(cfg1, page_slice(&db_bytes, 65536, 1)).expect("decode 65536 page 1");
    assert_eq!(page1.kind, PageKind::LeafTable);
    assert_page_roundtrip(&page1);

    let cfg2 = PageConfig::new(65536, hdr.reserved_space, false).unwrap();
    let raw_p2 = page_slice(&db_bytes, 65536, 2);
    let page2 = decode_page(cfg2, raw_p2).expect("decode empty 65536 page 2");
    assert_eq!(page2.kind, PageKind::LeafTable);
    assert!(page2.cells.is_empty());
    assert_eq!(page2.cell_content_start, usable64 as u32);
    assert_page_roundtrip(&page2);

    // Also verify on-disk `0 => 65536` encoding for an empty 65536-byte page with reserved_bytes=0.
    let cfg2_zero_res = PageConfig::new(65536, 0, false).unwrap();
    let empty_zero_res = SlottedPage::new_empty(cfg2_zero_res, PageKind::LeafTable, None).unwrap();
    assert_eq!(empty_zero_res.cell_content_start, 65_536);
    let encoded_zero_res = encode_page(&empty_zero_res).expect("encode empty 65536 page");
    assert_eq!(
        &encoded_zero_res[5..7],
        &[0x00, 0x00],
        "empty 65536-byte page with 0 reserved bytes must encode cell_content_start as 0 on disk"
    );
    assert_eq!(
        decode_page(cfg2_zero_res, &encoded_zero_res).unwrap(),
        empty_zero_res
    );

    // Step 2: Populate page 2 and verify decoded populated 65536-byte page.
    let pop_sql = "\
WITH RECURSIVE seq(x) AS (
    SELECT 1
    UNION ALL
    SELECT x + 1 FROM seq WHERE x < 12
)
INSERT INTO empty_t (id, val)
SELECT x, printf('row-%04d-payload-%040d', x, x * 7) FROM seq;
";
    run_sqlite3(&db_path, pop_sql);

    let db_bytes2 = fs::read(&db_path).expect("read 65536 db (populated)");
    let page2_pop = decode_page(cfg2, page_slice(&db_bytes2, 65536, 2))
        .expect("decode populated 65536 page 2");
    assert_eq!(page2_pop.kind, PageKind::LeafTable);
    assert_eq!(page2_pop.cells.len(), 12);
    assert!(page2_pop.cell_content_start < 65_536);
    assert_eq!(page2_pop.parsed_cells().unwrap().len(), 12);
    assert_page_roundtrip(&page2_pop);
}

#[test]
fn interop_sqlite3_freeblocks_and_defrag() {
    let dir = TempDir::new("freeblocks");
    let db_path = dir.path.join("freeblocks.db");

    let sql = "\
PRAGMA page_size = 512;
PRAGMA auto_vacuum = NONE;
CREATE TABLE fb (id INTEGER PRIMARY KEY, payload TEXT NOT NULL);
WITH RECURSIVE seq(x) AS (
    SELECT 1
    UNION ALL
    SELECT x + 1 FROM seq WHERE x < 150
)
INSERT INTO fb (id, payload)
SELECT x, printf('p-%04d-%040d', x, x * 13) FROM seq;
DELETE FROM fb WHERE id % 2 = 0;
";
    run_sqlite3(&db_path, sql);

    let db_bytes = fs::read(&db_path).expect("read freeblocks db");
    let hdr = decode_header(&db_bytes[..100]).expect("decode header");
    assert_eq!(hdr.page_size, 512);
    let btree_pages = query_btree_pages(&db_path);
    assert!(!btree_pages.is_empty());

    let mut pages_with_freeblocks = 0usize;
    for pno in btree_pages {
        let cfg = PageConfig::new(hdr.page_size, hdr.reserved_space, pno == 1).unwrap();
        let page = decode_page(cfg, page_slice(&db_bytes, hdr.page_size, pno))
            .unwrap_or_else(|e| panic!("decode page {pno} failed: {e:?}"));
        assert_page_roundtrip(&page);

        if !page.freeblocks.is_empty() {
            pages_with_freeblocks += 1;
            let orig_seq: Vec<Vec<u8>> = page.cell_seq().into_iter().map(|s| s.to_vec()).collect();
            let d = defrag(&page);
            assert!(d.check_inv(), "defragged page {pno} violated PageInv");
            assert!(d.freeblocks.is_empty(), "defrag must clear freeblocks");
            assert_eq!(
                d.fragmented_free_bytes, 0,
                "defrag must clear fragmented_free_bytes"
            );
            let new_seq: Vec<Vec<u8>> = d.cell_seq().into_iter().map(|s| s.to_vec()).collect();
            assert_eq!(new_seq, orig_seq, "defrag must preserve logical cell order");
            assert_page_roundtrip(&d);
        }
    }

    assert!(
        pages_with_freeblocks >= 1,
        "expected at least one page with freeblocks after deleting every other row"
    );
}

#[test]
fn interop_sqlite3_overflow_cells() {
    let dir = TempDir::new("overflow");
    let db_path = dir.path.join("overflow.db");

    let sql = "\
PRAGMA page_size = 512;
CREATE TABLE ov (id INTEGER PRIMARY KEY, big_text TEXT NOT NULL, big_blob BLOB NOT NULL);
CREATE INDEX idx_ov_text ON ov (big_text);
INSERT INTO ov (id, big_text, big_blob) VALUES (1, printf('%01200d', 1), zeroblob(1500));
INSERT INTO ov (id, big_text, big_blob) VALUES (2, printf('%0900d', 2), zeroblob(1100));
INSERT INTO ov (id, big_text, big_blob) VALUES (3, printf('%0700d', 3), zeroblob(800));
";
    run_sqlite3(&db_path, sql);

    let db_bytes = fs::read(&db_path).expect("read overflow db");
    let hdr = decode_header(&db_bytes[..100]).expect("decode header");
    assert_eq!(hdr.page_size, 512);
    let btree_pages = query_btree_pages(&db_path);

    let mut saw_table_overflow = false;
    let mut saw_index_overflow = false;

    for pno in btree_pages {
        let cfg = PageConfig::new(hdr.page_size, hdr.reserved_space, pno == 1).unwrap();
        let page = decode_page(cfg, page_slice(&db_bytes, hdr.page_size, pno))
            .unwrap_or_else(|e| panic!("decode btree page {pno} failed: {e:?}"));
        assert_page_roundtrip(&page);

        for parsed in page.parsed_cells().unwrap() {
            match parsed {
                ParsedCell::LeafTable {
                    overflow_page: Some(ov_pg),
                    total_payload_len,
                    ..
                } => {
                    assert!(ov_pg >= 1);
                    assert!(total_payload_len > (512 - 35) as u64);
                    saw_table_overflow = true;
                }
                ParsedCell::LeafIndex {
                    overflow_page: Some(ov_pg),
                    ..
                }
                | ParsedCell::InteriorIndex {
                    overflow_page: Some(ov_pg),
                    ..
                } => {
                    assert!(ov_pg >= 1);
                    saw_index_overflow = true;
                }
                _ => {}
            }
        }
    }

    assert!(saw_table_overflow, "expected at least one LeafTable overflow cell");
    assert!(saw_index_overflow, "expected at least one Index overflow cell");
}

#[test]
fn interop_sqlite3_reserved_bytes() {
    // Part A: Real sqlite3 database patched to reserved_bytes = 32 before inserting rows.
    let dir = TempDir::new("reserved");
    let db_path = dir.path.join("reserved.db");

    run_sqlite3(
        &db_path,
        "PRAGMA page_size = 512; CREATE TABLE seed (x); DROP TABLE seed; VACUUM;\n",
    );
    let mut init_bytes = fs::read(&db_path).expect("read initial db");
    assert_eq!(init_bytes.len(), 512);
    // Confirm page 1 has 0 cells in sqlite_schema before patching reserved bytes.
    let cell_count = u16::from_be_bytes([init_bytes[103], init_bytes[104]]);
    assert_eq!(cell_count, 0, "expected empty sqlite_schema page 1");
    // Patch byte 20 (reserved bytes per page) = 32, and cell_content_start = 512 - 32 = 480.
    init_bytes[20] = 32;
    let new_start: u16 = 512 - 32;
    init_bytes[105..107].copy_from_slice(&new_start.to_be_bytes());
    // Bump file change counter? SQLite3 accepts it cleanly on open.
    fs::write(&db_path, &init_bytes).expect("write patched db");

    run_sqlite3(
        &db_path,
        "\
CREATE TABLE r (id INTEGER PRIMARY KEY, data TEXT NOT NULL);
WITH RECURSIVE seq(x) AS (
    SELECT 1 UNION ALL SELECT x + 1 FROM seq WHERE x < 40
)
INSERT INTO r (id, data) SELECT x, printf('res-%03d-%030d', x, x) FROM seq;
",
    );

    let db_bytes = fs::read(&db_path).expect("read reserved db");
    let hdr = decode_header(&db_bytes[..100]).expect("decode reserved db header");
    assert_eq!(hdr.page_size, 512);
    assert_eq!(hdr.reserved_space, 32);

    let btree_pages = query_btree_pages(&db_path);
    assert!(btree_pages.len() >= 2);
    for pno in btree_pages {
        let cfg = PageConfig::new(512, 32, pno == 1).unwrap();
        let page = decode_page(cfg, page_slice(&db_bytes, 512, pno))
            .unwrap_or_else(|e| panic!("decode reserved page {pno} failed: {e:?}"));
        assert_eq!(page.reserved_trailer.len(), 32);
        assert_page_roundtrip(&page);
    }

    // Part B: Synthetic pages with non-zero reserved trailers for both page-1 and non-page-1.
    for (page_size, reserved, is_p1) in [(512u32, 32u8, true), (4096u32, 48u8, false)] {
        let cfg = PageConfig::new(page_size, reserved, is_p1).unwrap();
        let mut page = build_seeded_page_with_freeblocks(cfg, PageKind::LeafTable, &[16, 8], 3);
        page.reserved_trailer = (0..reserved)
            .map(|i| 0xA0u8.wrapping_add(i.wrapping_mul(3)))
            .collect();
        if is_p1 {
            page.page_one_header[..16].copy_from_slice(b"SQLite format 3\0");
        }
        assert_page_roundtrip(&page);

        let d = defrag(&page);
        assert_eq!(d.reserved_trailer, page.reserved_trailer);
        assert_eq!(d.page_one_header, page.page_one_header);
        assert_page_roundtrip(&d);
    }
}

// ===========================================================================
// Group 2: Deterministic xorshift64 mutation & random-buffer fuzzing
// ===========================================================================

fn build_fuzz_seeds() -> Vec<(PageConfig, Vec<u8>)> {
    let mut seeds = Vec::new();
    let specs = [
        (512u32, 0u8, false, PageKind::LeafTable),
        (512, 0, true, PageKind::LeafTable),
        (512, 32, false, PageKind::InteriorTable),
        (1024, 0, false, PageKind::LeafIndex),
        (1024, 16, true, PageKind::InteriorIndex),
        (4096, 32, false, PageKind::LeafTable),
        (65536, 0, false, PageKind::LeafTable),
    ];

    for (ps, res, is_p1, kind) in specs {
        let cfg = PageConfig::new(ps, res, is_p1).unwrap();
        let page = build_seeded_page_with_freeblocks(cfg, kind, &[24, 12], 5);
        seeds.push((cfg, encode_page(&page).unwrap()));
    }

    // Also include empty 65536 page with on-disk cell_content_start == 0.
    let cfg64 = PageConfig::new(65536, 0, false).unwrap();
    let empty64 = SlottedPage::new_empty(cfg64, PageKind::LeafIndex, None).unwrap();
    seeds.push((cfg64, encode_page(&empty64).unwrap()));

    seeds
}

#[test]
fn fuzz_targeted_malformed_pages_return_corrupt() {
    let cfg = PageConfig::new(512, 0, false).unwrap();
    let valid_page = build_seeded_page_with_freeblocks(cfg, PageKind::LeafTable, &[16, 12], 0);
    let valid_bytes = encode_page(&valid_page).unwrap();

    // Truncated & extended buffers
    for bad_len in [0usize, 1, 7, 100, 511, 513] {
        let buf = if bad_len <= valid_bytes.len() {
            valid_bytes[..bad_len].to_vec()
        } else {
            vec![0u8; bad_len]
        };
        assert_eq!(decode_page(cfg, &buf), Err(Error::Corrupt), "bad_len={bad_len}");
    }

    // Invalid page kind byte
    let mut bad = valid_bytes.clone();
    bad[0] = 0x07;
    assert_eq!(decode_page(cfg, &bad), Err(Error::Corrupt));

    // cell_content_start > usable
    let mut bad = valid_bytes.clone();
    bad[5..7].copy_from_slice(&600u16.to_be_bytes());
    assert_eq!(decode_page(cfg, &bad), Err(Error::Corrupt));

    // cell_count too large (pointer array overlaps cell_content_start)
    let mut bad = valid_bytes.clone();
    bad[3..5].copy_from_slice(&250u16.to_be_bytes());
    assert_eq!(decode_page(cfg, &bad), Err(Error::Corrupt));

    // Overlapping cell pointers (point cell 1 at cell 0)
    let mut bad = valid_bytes.clone();
    let ptr0 = [bad[8], bad[9]];
    bad[10..12].copy_from_slice(&ptr0);
    assert_eq!(decode_page(cfg, &bad), Err(Error::Corrupt));

    // Cell pointer < cell_content_start
    let mut bad = valid_bytes.clone();
    bad[8..10].copy_from_slice(&20u16.to_be_bytes());
    assert_eq!(decode_page(cfg, &bad), Err(Error::Corrupt));

    // Freeblock size < 4
    let mut bad = valid_bytes.clone();
    let fb0 = valid_page.freeblocks[0].offset as usize;
    bad[fb0 + 2..fb0 + 4].copy_from_slice(&3u16.to_be_bytes());
    assert_eq!(decode_page(cfg, &bad), Err(Error::Corrupt));

    // Self-cyclic freeblock (fb0 -> fb0)
    let mut bad = valid_bytes.clone();
    bad[fb0..fb0 + 2].copy_from_slice(&(fb0 as u16).to_be_bytes());
    assert_eq!(decode_page(cfg, &bad), Err(Error::Corrupt));

    // Two-node cyclic freeblock (fb1 -> fb0)
    let mut bad = valid_bytes.clone();
    let fb1 = valid_page.freeblocks[1].offset as usize;
    bad[fb1..fb1 + 2].copy_from_slice(&(fb0 as u16).to_be_bytes());
    assert_eq!(decode_page(cfg, &bad), Err(Error::Corrupt));

    // Freeblock extending past usable_size
    let mut bad = valid_bytes.clone();
    bad[fb1 + 2..fb1 + 4].copy_from_slice(&500u16.to_be_bytes());
    assert_eq!(decode_page(cfg, &bad), Err(Error::Corrupt));

    // Freeblock overlapping a cell
    let mut bad = valid_bytes.clone();
    let cell0_off = valid_page.cells[0].offset;
    bad[1..3].copy_from_slice(&cell0_off.to_be_bytes());
    bad[cell0_off as usize..cell0_off as usize + 2].copy_from_slice(&0u16.to_be_bytes());
    bad[cell0_off as usize + 2..cell0_off as usize + 4].copy_from_slice(&8u16.to_be_bytes());
    assert_eq!(decode_page(cfg, &bad), Err(Error::Corrupt));
}

#[test]
fn fuzz_mutation_and_random_buffers_2500_iterations() {
    let seeds = build_fuzz_seeds();
    let mut rng = Rng::new(0xDEAD_BEEF_CAFE_BABE);
    let mut ok_count = 0usize;
    let mut err_count = 0usize;

    // 1,500 mutations of valid seed pages
    for iter in 0..1500usize {
        let (cfg, base) = &seeds[iter % seeds.len()];
        let hdr_off = cfg.header_offset();
        let usable = cfg.usable_size();
        let mut buf = base.clone();

        match rng.next_usize(6) {
            0 => {
                // Random byte flips across the buffer
                let flips = 1 + rng.next_usize(4);
                for _ in 0..flips {
                    let pos = rng.next_usize(buf.len());
                    buf[pos] ^= 1u8 << rng.next_usize(8);
                }
            }
            1 => {
                // Header byte corruption
                let pos = hdr_off + rng.next_usize(12.min(buf.len() - hdr_off));
                buf[pos] = rng.next_u8();
            }
            2 => {
                // Cell pointer corruption
                let ptr_off = hdr_off + 12 + rng.next_usize(8);
                if ptr_off + 2 <= buf.len() {
                    let v = rng.next_u16();
                    buf[ptr_off..ptr_off + 2].copy_from_slice(&v.to_be_bytes());
                }
            }
            3 => {
                // Freeblock pointer/size corruption
                if hdr_off + 3 <= buf.len() {
                    let off = (rng.next_usize(usable.saturating_sub(4))).max(hdr_off + 8) as u16;
                    buf[hdr_off + 1..hdr_off + 3].copy_from_slice(&off.to_be_bytes());
                    let off_u = off as usize;
                    if off_u + 4 <= buf.len() {
                        let next = if rng.next_usize(2) == 0 {
                            off
                        } else {
                            rng.next_u16()
                        };
                        let sz = rng.next_u16();
                        buf[off_u..off_u + 2].copy_from_slice(&next.to_be_bytes());
                        buf[off_u + 2..off_u + 4].copy_from_slice(&sz.to_be_bytes());
                    }
                }
            }
            4 => {
                // Truncated buffer
                let trunc_len = rng.next_usize(buf.len());
                buf.truncate(trunc_len);
            }
            _ => {
                // Overwrite cell body region
                let start = usable.saturating_sub(32);
                let pos = start + rng.next_usize(usable - start);
                buf[pos] = rng.next_u8();
            }
        }

        match decode_page(*cfg, &buf) {
            Ok(p) => {
                ok_count += 1;
                assert_page_roundtrip(&p);
            }
            Err(e) => {
                err_count += 1;
                assert_eq!(e, Error::Corrupt);
            }
        }
    }

    // 1,000 completely random buffers across 512 / 1024 / 4096 page sizes
    let rand_cfgs = [
        PageConfig::new(512, 0, false).unwrap(),
        PageConfig::new(512, 32, true).unwrap(),
        PageConfig::new(1024, 0, false).unwrap(),
        PageConfig::new(4096, 16, true).unwrap(),
    ];
    for iter in 0..1000usize {
        let cfg = rand_cfgs[iter % rand_cfgs.len()];
        let mut buf = vec![0u8; cfg.page_size as usize];
        rng.fill_bytes(&mut buf);
        match decode_page(cfg, &buf) {
            Ok(p) => {
                ok_count += 1;
                assert_page_roundtrip(&p);
            }
            Err(e) => {
                err_count += 1;
                assert_eq!(e, Error::Corrupt);
            }
        }
    }

    assert_eq!(ok_count + err_count, 2500);
    assert!(
        err_count >= 1000,
        "expected many mutated/random inputs to be rejected, got err={err_count} ok={ok_count}"
    );
    assert!(ok_count >= 1, "expected some benign payload-byte mutations to stay valid");
}

// ===========================================================================
// Group 3: Allocation & defragmentation trace vs. Vec<Vec<u8>> oracle
// ===========================================================================

#[test]
fn alloc_branches_exact_split_frag_bump_defrag_and_errors() {
    let cfg = PageConfig::new(512, 0, false).unwrap();
    let usable = cfg.usable_size();

    // 1. Exact freeblock reuse (rem == 0)
    let exact_cell = encode_interior_table_cell(10, 42); // 5 bytes (4 + 1-byte varint)
    assert_eq!(exact_cell.len(), 5);
    let p_exact = build_seeded_page_with_freeblocks(cfg, PageKind::InteriorTable, &[5], 0);
    let after_exact = alloc_cell(&p_exact, 0, &exact_cell).expect("exact reuse should succeed");
    assert!(after_exact.freeblocks.is_empty());
    assert_eq!(after_exact.fragmented_free_bytes, 0);
    assert_eq!(after_exact.cells[0].offset, p_exact.freeblocks[0].offset);
    assert_page_roundtrip(&after_exact);

    // 2. Freeblock split (rem >= 4)
    let p_split = build_seeded_page_with_freeblocks(cfg, PageKind::InteriorTable, &[12], 0);
    let after_split = alloc_cell(&p_split, 0, &exact_cell).expect("split reuse should succeed");
    assert_eq!(after_split.freeblocks.len(), 1);
    assert_eq!(after_split.freeblocks[0].size, 7);
    assert_eq!(
        after_split.cells[0].offset,
        p_split.freeblocks[0].offset + 7
    );
    assert_page_roundtrip(&after_split);

    // 3. Fragmented freeblock reuse (1 <= rem <= 3)
    let p_frag = build_seeded_page_with_freeblocks(cfg, PageKind::InteriorTable, &[7], 10);
    let after_frag = alloc_cell(&p_frag, 0, &exact_cell).expect("frag reuse should succeed");
    assert!(after_frag.freeblocks.is_empty());
    assert_eq!(after_frag.fragmented_free_bytes, 12);
    assert_page_roundtrip(&after_frag);

    // 4. Fragmentation cap reached -> falls through to bump-down (or defrag)
    let p_frag_cap = build_seeded_page_with_freeblocks(
        cfg,
        PageKind::InteriorTable,
        &[7],
        MAX_FRAGMENTED_FREE_BYTES,
    );
    let after_cap = alloc_cell(&p_frag_cap, 0, &exact_cell).expect("should bump-down instead");
    assert_eq!(after_cap.freeblocks.len(), 1, "capped freeblock must not be consumed");
    assert!(after_cap.cell_content_start < p_frag_cap.cell_content_start);
    assert_page_roundtrip(&after_cap);

    // 5. Defrag-then-bump: fill gap so direct bump fails and no single freeblock fits,
    //    but total free space after defrag suffices.
    let mut p_defrag = SlottedPage::new_empty(cfg, PageKind::LeafTable, None).unwrap();
    let mut rng = Rng::new(0x1122_3344_5566_7788);
    let cell_a = make_valid_cell(&mut rng, PageKind::LeafTable, usable, false);
    let off_a = usable - cell_a.len();
    // Place two freeblocks of size 20 separated by cell_a, leaving a small gap above ptr array.
    // Leave 12 bytes of slack for cell_b's varint header so `cell_b` fits cleanly with a tiny gap.
    let fb1_off = off_a - 20;
    let filler_len = fb1_off - (p_defrag.header_and_pointer_end() + 2 + 4 + 20 + 12);
    let big_payload = vec![0x5Au8; filler_len];
    let cell_b = encode_leaf_table_cell(usable, big_payload.len() as u64, 99, &big_payload, None)
        .unwrap();
    let cell_b_off = fb1_off - cell_b.len();
    let fb0_off = cell_b_off - 20;
    p_defrag.cells = vec![
        CellSlot {
            offset: cell_b_off as u16,
            data: cell_b,
        },
        CellSlot {
            offset: off_a as u16,
            data: cell_a,
        },
    ];
    p_defrag.freeblocks = vec![
        Freeblock {
            offset: fb0_off as u16,
            size: 20,
        },
        Freeblock {
            offset: fb1_off as u16,
            size: 20,
        },
    ];
    p_defrag.cell_content_start = fb0_off as u32;
    assert!(p_defrag.check_inv());

    let fit_payload = vec![0x33u8; 24];
    let need_defrag_cell =
        encode_leaf_table_cell(usable, fit_payload.len() as u64, 123, &fit_payload, None).unwrap();
    let after_defrag =
        alloc_cell(&p_defrag, 1, &need_defrag_cell).expect("defrag-then-bump should succeed");
    assert!(after_defrag.freeblocks.is_empty());
    assert_eq!(after_defrag.fragmented_free_bytes, 0);
    assert_eq!(after_defrag.cells[1].data, need_defrag_cell);
    assert_page_roundtrip(&after_defrag);

    // 6. AllocError variants: PageFull, InvalidIndex, InvalidCell, CorruptPage
    let too_big_payload = vec![0x11u8; usable - 35];
    let huge_cell =
        encode_leaf_table_cell(usable, too_big_payload.len() as u64, 1, &too_big_payload, None)
            .unwrap();
    assert_eq!(alloc_cell(&after_defrag, 0, &huge_cell), Err(AllocError::PageFull));
    assert_eq!(alloc_cell(&after_defrag, 99, &need_defrag_cell), Err(AllocError::InvalidIndex));
    assert_eq!(alloc_cell(&after_defrag, 0, &[]), Err(AllocError::InvalidCell));
    let mut corrupt = after_defrag.clone();
    corrupt.cell_content_start = 1;
    assert_eq!(alloc_cell(&corrupt, 0, &need_defrag_cell), Err(AllocError::CorruptPage));
}

#[test]
fn alloc_and_defrag_trace_matches_cell_list_oracle() {
    let configs = [
        (512u32, 0u8, false, 60usize),
        (512, 32, true, 60),
        (1024, 0, true, 80),
        (4096, 32, false, 120),
        (65536, 0, false, 24),
    ];
    let kinds = [
        PageKind::LeafTable,
        PageKind::InteriorTable,
        PageKind::LeafIndex,
        PageKind::InteriorIndex,
    ];

    let mut rng = Rng::new(0xCAFE_F00D_1234_5678);
    let mut total_steps = 0usize;
    let mut total_full = 0usize;
    let mut total_defrags = 0usize;

    for &(ps, res, is_p1, max_steps) in &configs {
        let cfg = PageConfig::new(ps, res, is_p1).unwrap();
        let usable = cfg.usable_size();

        for &kind in &kinds {
            let mut page = build_seeded_page_with_freeblocks(cfg, kind, &[24, 14, 7], 4);
            let mut oracle: Vec<Vec<u8>> = page.cell_seq().into_iter().map(|s| s.to_vec()).collect();

            for step in 0..max_steps {
                total_steps += 1;

                // Periodically defragment mid-trace and verify oracle equality.
                if step > 0 && step % 9 == 0 {
                    total_defrags += 1;
                    page = defrag(&page);
                    assert!(page.freeblocks.is_empty());
                    assert_eq!(page.fragmented_free_bytes, 0);
                    let got: Vec<Vec<u8>> =
                        page.cell_seq().into_iter().map(|s| s.to_vec()).collect();
                    assert_eq!(got, oracle);
                    assert_page_roundtrip(&page);
                }

                let cell = make_valid_cell(&mut rng, kind, usable, true);
                let idx = rng.next_usize(oracle.len() + 1);

                match alloc_cell(&page, idx, &cell) {
                    Ok(next) => {
                        oracle.insert(idx, cell);
                        page = next;
                        let got: Vec<Vec<u8>> =
                            page.cell_seq().into_iter().map(|s| s.to_vec()).collect();
                        assert_eq!(
                            got, oracle,
                            "oracle mismatch for cfg={cfg:?} kind={kind:?} step={step}"
                        );
                        assert_page_roundtrip(&page);
                    }
                    Err(AllocError::PageFull) => {
                        total_full += 1;
                        let d = defrag(&page);
                        let needed = d.header_and_pointer_end() + 2 + cell.len();
                        assert!(
                            needed > d.cell_content_start as usize,
                            "PageFull returned when defragged page actually had room"
                        );
                        let got: Vec<Vec<u8>> =
                            page.cell_seq().into_iter().map(|s| s.to_vec()).collect();
                        assert_eq!(got, oracle);
                    }
                    Err(e) => panic!("unexpected AllocError {e:?} at step {step}"),
                }
            }
        }
    }

    assert!(total_steps >= 1000);
    assert!(total_defrags >= 50);
    assert!(total_full >= 1, "expected trace to exercise PageFull");
}
