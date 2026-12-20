//! SQL-level Power-Loss Crash-Consistency Deterministic Simulation Testing (DST).
//!
//! Wires `vsqlite_sql::Connection` over `vsqlite_vfs::SimDisk` with per-I/O
//! pre-sync snapshot recording so deterministic power-loss crashes (arbitrary
//! subset persistence, write reordering between `fsync` barriers, and torn WAL
//! frames) can be injected at every step of SQL workloads:
//! - `CREATE TABLE`, `CREATE [UNIQUE] INDEX`, `CREATE VIEW`
//! - `INSERT`, `UPDATE`, `DELETE` (including secondary index maintenance)
//! - `DROP INDEX`, `DROP TABLE`, `DROP VIEW`
//! - Explicit `BEGIN` / `COMMIT` / `ROLLBACK`
//! - `CHECKPOINT`
//! - Chained multi-crash recovery (crash → recover → transact → crash → recover)
//!
//! Across >= 2,400 seeded crash schedules, every recovered database must:
//! 1. Recover cleanly with 0 panics.
//! 2. Expose a logical SQL table, schema, and secondary-index state equal to an
//!    exact linearizable prefix of committed SQL transactions.
//! 3. Pass `PRAGMA integrity_check` with `[["ok"]]`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

use vsqlite_core::vfs::DiskFile;
use vsqlite_core::{
    encode_header, encode_page, DatabaseHeader, PageConfig, PageKind, SlottedPage,
    SQLITE_HEADER_SIZE,
};
use vsqlite_sql::{Connection, Value};
use vsqlite_vfs::SimDisk;

const PAGE_SIZE: u32 = 4096;

/// Deterministic SplitMix64 PRNG for reproducible crash schedules and workloads.
#[derive(Clone, Debug)]
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, upper: usize) -> usize {
        if upper <= 1 {
            0
        } else {
            (self.next_u64() as usize) % upper
        }
    }
}

/// Builds a valid, empty 4 KiB SQLite3 page-1 image (WAL-mode header).
fn empty_db_bytes() -> Vec<u8> {
    let header = DatabaseHeader {
        page_size: PAGE_SIZE,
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
    encode_header(&header, &mut hdr_bytes).expect("encode_header");

    let cfg = PageConfig::new(PAGE_SIZE, 0, true).expect("PageConfig");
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
    encode_page(&page1).expect("encode_page")
}

/// Shared DB + WAL `SimDisk` pair that records intermediate `(db, wal)` snapshots
/// on every mutating I/O operation (`write_at`, `truncate`, `sync`) so power-loss
/// crashes can be injected between any two I/O calls.
#[derive(Debug)]
struct DiskPairInner {
    db: SimDisk,
    wal: SimDisk,
    recording: bool,
    io_snapshots: Vec<(SimDisk, SimDisk)>,
}

#[derive(Clone, Debug)]
struct DiskPair {
    inner: Arc<Mutex<DiskPairInner>>,
}

impl DiskPair {
    fn new_empty() -> Self {
        Self::from_disks(SimDisk::with_bytes(empty_db_bytes()), SimDisk::new())
    }

    fn from_disks(db: SimDisk, wal: SimDisk) -> Self {
        Self {
            inner: Arc::new(Mutex::new(DiskPairInner {
                db,
                wal,
                recording: false,
                io_snapshots: Vec::new(),
            })),
        }
    }

    fn db_handle(&self) -> PairDiskHandle {
        PairDiskHandle {
            inner: Arc::clone(&self.inner),
            is_wal: false,
        }
    }

    fn wal_handle(&self) -> PairDiskHandle {
        PairDiskHandle {
            inner: Arc::clone(&self.inner),
            is_wal: true,
        }
    }

    fn start_recording(&self) {
        let mut g = self.inner.lock().expect("lock");
        g.io_snapshots.clear();
        g.recording = true;
    }

    fn stop_and_take_snapshots(&self) -> Vec<(SimDisk, SimDisk)> {
        let mut g = self.inner.lock().expect("lock");
        g.recording = false;
        std::mem::take(&mut g.io_snapshots)
    }

    fn clone_current(&self) -> (SimDisk, SimDisk) {
        let g = self.inner.lock().expect("lock");
        (g.db.clone(), g.wal.clone())
    }
}

#[derive(Clone, Debug)]
struct PairDiskHandle {
    inner: Arc<Mutex<DiskPairInner>>,
    is_wal: bool,
}

impl DiskFile for PairDiskHandle {
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> Result<(), vsqlite_core::Error> {
        let g = self.inner.lock().map_err(|_| vsqlite_core::Error::Corrupt)?;
        if self.is_wal {
            g.wal.read_at(offset, buf)
        } else {
            g.db.read_at(offset, buf)
        }
    }

    fn write_at(&mut self, offset: u64, buf: &[u8]) -> Result<(), vsqlite_core::Error> {
        let mut g = self.inner.lock().map_err(|_| vsqlite_core::Error::Corrupt)?;
        let res = if self.is_wal {
            g.wal.write_at(offset, buf)
        } else {
            g.db.write_at(offset, buf)
        };
        if res.is_ok() && g.recording {
            let snap = (g.db.clone(), g.wal.clone());
            g.io_snapshots.push(snap);
        }
        res
    }

    fn sync(&mut self) -> Result<(), vsqlite_core::Error> {
        let mut g = self.inner.lock().map_err(|_| vsqlite_core::Error::Corrupt)?;
        // Record the pre-sync state (with pending writes still buffered) as well as post-sync!
        if g.recording && (!g.db.is_synced() || !g.wal.is_synced()) {
            let pre_sync = (g.db.clone(), g.wal.clone());
            g.io_snapshots.push(pre_sync);
        }
        let res = if self.is_wal {
            g.wal.sync()
        } else {
            g.db.sync()
        };
        if res.is_ok() && g.recording {
            let post_sync = (g.db.clone(), g.wal.clone());
            g.io_snapshots.push(post_sync);
        }
        res
    }

    fn file_size(&self) -> Result<u64, vsqlite_core::Error> {
        let g = self.inner.lock().map_err(|_| vsqlite_core::Error::Corrupt)?;
        if self.is_wal {
            g.wal.file_size()
        } else {
            g.db.file_size()
        }
    }

    fn truncate(&mut self, len: u64) -> Result<(), vsqlite_core::Error> {
        let mut g = self.inner.lock().map_err(|_| vsqlite_core::Error::Corrupt)?;
        let res = if self.is_wal {
            g.wal.truncate(len)
        } else {
            g.db.truncate(len)
        };
        if res.is_ok() && g.recording {
            let snap = (g.db.clone(), g.wal.clone());
            g.io_snapshots.push(snap);
        }
        res
    }
}

/// Complete logical SQL state of a database: `sqlite_schema` entries plus all
/// rows of every user table (ordered by `rowid`).
#[derive(Debug, Clone, PartialEq)]
struct LogicalSqlState {
    schema: Vec<Vec<Value>>,
    tables: BTreeMap<String, Vec<Vec<Value>>>,
}

fn capture_logical_state(conn: &mut Connection<PairDiskHandle>) -> LogicalSqlState {
    let schema = conn
        .query("SELECT type, name, tbl_name FROM sqlite_schema ORDER BY type, name;")
        .expect("query sqlite_schema failed")
        .rows;

    let mut tables = BTreeMap::new();
    for row in &schema {
        if let (Some(Value::Text(ty)), Some(Value::Text(name))) = (row.first(), row.get(1)) {
            if ty == "table" && !name.starts_with("sqlite_") {
                let rows = conn
                    .query(&format!("SELECT * FROM \"{name}\" ORDER BY rowid;"))
                    .unwrap_or_else(|e| panic!("SELECT * FROM {name} failed: {e}"))
                    .rows;
                tables.insert(name.clone(), rows);
            }
        }
    }

    LogicalSqlState { schema, tables }
}

/// Verifies `PRAGMA integrity_check == [["ok"]]` and checks that secondary index
/// point lookups agree with table scans on `accounts` / `items` if present.
fn verify_recovered_db(
    mut db: SimDisk,
    mut wal: SimDisk,
    seed: u64,
    allowed_states: &[&LogicalSqlState],
    context: &str,
) -> (DiskPair, Connection<PairDiskHandle>, LogicalSqlState) {
    // Inject deterministic power loss on both DB and WAL disks.
    db.crash(seed).expect("db SimDisk::crash failed");
    wal.crash(seed ^ 0xa5a5_5a5a_f0f0_0f0f)
        .expect("wal SimDisk::crash failed");

    let pair = DiskPair::from_disks(db, wal);
    let mut conn = Connection::open_files(pair.db_handle(), pair.wal_handle(), pair.wal_handle())
        .unwrap_or_else(|e| panic!("recovery open_files failed [{context}] (seed={seed}): {e}"));

    // 1. Structural B-Tree + index + freelist integrity check must return "ok".
    let ic = conn
        .query("PRAGMA integrity_check;")
        .unwrap_or_else(|e| panic!("PRAGMA integrity_check failed [{context}] (seed={seed}): {e}"));
    assert_eq!(
        ic.rows,
        vec![vec![Value::Text("ok".into())]],
        "PRAGMA integrity_check not ok [{context}] (seed={seed}): {:?}",
        ic.rows
    );

    // 2. Logical SQL state must equal an exact linearizable committed prefix.
    let recovered = capture_logical_state(&mut conn);
    assert!(
        allowed_states.contains(&&recovered),
        "non-linearizable recovered SQL state [{context}] (seed={seed})!\nrecovered schema: {:?}\nrecovered tables: {:?}\nallowed count: {}",
        recovered.schema,
        recovered.tables,
        allowed_states.len()
    );

    // 3. If `accounts` exists, verify secondary index lookups match table rows.
    if let Some(acc_rows) = recovered.tables.get("accounts") {
        if let Some(first) = acc_rows.first() {
            if let Some(Value::Text(code)) = first.get(1) {
                let by_idx = conn
                    .query(&format!(
                        "SELECT id, code, bal FROM accounts WHERE code = '{code}' ORDER BY id;"
                    ))
                    .unwrap_or_else(|e| panic!("index lookup failed [{context}]: {e}"))
                    .rows;
                let expected: Vec<Vec<Value>> = acc_rows
                    .iter()
                    .filter(|r| r.get(1) == Some(&Value::Text(code.clone())))
                    .cloned()
                    .collect();
                assert_eq!(
                    by_idx, expected,
                    "secondary index mismatch after crash recovery [{context}] (seed={seed})"
                );
            }
        }
    }

    (pair, conn, recovered)
}

/// Runs a rich multi-step SQL workload (DDL, secondary & unique indexes, DML,
/// explicit `BEGIN`/`COMMIT`, explicit `BEGIN`/`ROLLBACK`, `DROP INDEX`/`DROP TABLE`,
/// `CREATE VIEW`, and `CHECKPOINT`), recording every intermediate pre-sync I/O
/// state and crashing `crashes_per_workload` deterministic `(io_cut, seed)` schedules.
fn run_workload_with_crashes(workload_seed: u64, crashes_per_workload: usize) -> usize {
    let mut rng = Rng::new(workload_seed);
    let pair = DiskPair::new_empty();
    let mut conn = Connection::open_files(pair.db_handle(), pair.wal_handle(), pair.wal_handle())
        .expect("initial open_files");

    let mut committed_states: Vec<LogicalSqlState> = vec![capture_logical_state(&mut conn)];
    // Each recorded crashable step holds (snapshots, pre_state_idx, post_state_idx).
    type StepRecord = (Vec<(SimDisk, SimDisk)>, usize, usize, &'static str);
    let mut step_records: Vec<StepRecord> = Vec::new();

    // Helper closure-style macro to execute a step while recording all I/O states.
    let mut run_step = |label: &'static str,
                        conn: &mut Connection<PairDiskHandle>,
                        committed: bool,
                        f: &mut dyn FnMut(&mut Connection<PairDiskHandle>)| {
        let pre_idx = committed_states.len() - 1;
        pair.start_recording();
        f(conn);
        let mut snaps = pair.stop_and_take_snapshots();
        snaps.push(pair.clone_current());
        let post_idx = if committed {
            committed_states.push(capture_logical_state(conn));
            committed_states.len() - 1
        } else {
            pre_idx
        };
        step_records.push((snaps, pre_idx, post_idx, label));
    };

    let base = (workload_seed % 1000) as i64;

    // Step 1: CREATE TABLE accounts + CREATE UNIQUE INDEX + CREATE INDEX
    run_step("create_table_accounts", &mut conn, true, &mut |c| {
        c.execute(
            "CREATE TABLE accounts (id INTEGER PRIMARY KEY, code TEXT UNIQUE, bal INTEGER NOT NULL);",
        )
        .expect("create accounts");
    });
    run_step("create_idx_bal", &mut conn, true, &mut |c| {
        c.execute("CREATE INDEX idx_accounts_bal ON accounts(bal);")
            .expect("create idx_accounts_bal");
    });

    // Step 2: Autocommit INSERTs
    run_step("insert_initial_rows", &mut conn, true, &mut |c| {
        c.execute(&format!(
            "INSERT INTO accounts VALUES (1, 'A{base}', 100), (2, 'B{base}', 200), (3, 'C{base}', 300);"
        ))
        .expect("insert initial rows");
    });

    // Step 3: Explicit BEGIN ... multi-statement DML + index updates ... COMMIT
    run_step("explicit_tx_commit", &mut conn, true, &mut |c| {
        c.execute("BEGIN;").expect("BEGIN");
        c.execute("UPDATE accounts SET bal = bal - 50 WHERE id = 1;")
            .expect("debit");
        c.execute("UPDATE accounts SET bal = bal + 50 WHERE id = 2;")
            .expect("credit");
        c.execute(&format!("INSERT INTO accounts VALUES (4, 'D{base}', 400);"))
            .expect("insert 4");
        c.execute("COMMIT;").expect("COMMIT");
    });

    // Step 4: Explicit BEGIN ... mutations ... ROLLBACK (must NEVER become visible!)
    run_step("explicit_tx_rollback", &mut conn, false, &mut |c| {
        c.execute("BEGIN;").expect("BEGIN");
        c.execute("UPDATE accounts SET bal = 999999 WHERE id = 1;")
            .expect("temp update");
        c.execute("DELETE FROM accounts WHERE id = 3;")
            .expect("temp delete");
        c.execute("CREATE TABLE ghost_tbl (x INTEGER);")
            .expect("temp ddl");
        c.execute("ROLLBACK;").expect("ROLLBACK");
    });

    // Step 5: Secondary table + view + CHECKPOINT
    run_step("create_items_and_view", &mut conn, true, &mut |c| {
        c.execute("BEGIN;").expect("BEGIN");
        c.execute("CREATE TABLE items (k INTEGER PRIMARY KEY, tag TEXT, qty INTEGER);")
            .expect("create items");
        c.execute("CREATE INDEX idx_items_tag ON items(tag);")
            .expect("create idx_items_tag");
        c.execute("INSERT INTO items VALUES (10, 'x', 5), (20, 'y', 8), (30, 'x', 2);")
            .expect("insert items");
        c.execute("CREATE VIEW v_rich AS SELECT id, code, bal FROM accounts WHERE bal >= 200;")
            .expect("create view");
        c.execute("COMMIT;").expect("COMMIT");
    });

    run_step("checkpoint_1", &mut conn, false, &mut |c| {
        c.checkpoint().expect("checkpoint 1");
    });

    // Step 6: Post-checkpoint UPDATE + DELETE + UNIQUE index update
    run_step("post_ckpt_dml", &mut conn, true, &mut |c| {
        c.execute("BEGIN;").expect("BEGIN");
        c.execute(&format!(
            "UPDATE accounts SET code = 'B{base}_v2', bal = 275 WHERE id = 2;"
        ))
        .expect("update code & bal");
        c.execute("DELETE FROM accounts WHERE id = 4;")
            .expect("delete 4");
        c.execute("DELETE FROM items WHERE k = 20;")
            .expect("delete item 20");
        c.execute("COMMIT;").expect("COMMIT");
    });

    // Step 7: DROP INDEX + DROP VIEW + DROP TABLE
    run_step("drop_objects", &mut conn, true, &mut |c| {
        c.execute("BEGIN;").expect("BEGIN");
        c.execute("DROP VIEW v_rich;").expect("drop view");
        c.execute("DROP INDEX idx_items_tag;").expect("drop index");
        c.execute("DROP TABLE items;").expect("drop table");
        c.execute("COMMIT;").expect("COMMIT");
    });

    run_step("checkpoint_2", &mut conn, false, &mut |c| {
        c.checkpoint().expect("checkpoint 2");
    });

    // Now sample and execute `crashes_per_workload` deterministic power-loss schedules
    // across all recorded steps and intermediate I/O cuts!
    let mut executed = 0usize;
    for i in 0..crashes_per_workload {
        let step_idx = i % step_records.len();
        let (snaps, pre_idx, post_idx, label) = &step_records[step_idx];
        let snap_idx = rng.below(snaps.len());
        let (db_snap, wal_snap) = snaps[snap_idx].clone();
        let crash_seed = rng.next_u64();

        let allowed: Vec<&LogicalSqlState> = if pre_idx == post_idx {
            vec![&committed_states[*pre_idx]]
        } else {
            vec![&committed_states[*pre_idx], &committed_states[*post_idx]]
        };

        let ctx = format!("workload={workload_seed} step={label} snap={snap_idx}/{}", snaps.len());
        verify_recovered_db(db_snap, wal_snap, crash_seed, &allowed, &ctx);
        executed += 1;
    }

    executed
}

#[test]
fn dst_sql_ddl_dml_index_tx_2000_crashes() {
    let workloads = 25u64;
    let crashes_per_workload = 80usize;
    let mut total_crashes = 0usize;

    for w in 0..workloads {
        let seed = 0x5153_4c00_0000_0001u64.wrapping_add(w.wrapping_mul(0x9e37_79b9));
        total_crashes += run_workload_with_crashes(seed, crashes_per_workload);
    }

    assert_eq!(total_crashes, 2_000);
}

#[test]
fn dst_sql_mid_checkpoint_torn_wal_crashes() {
    let mut rng = Rng::new(0xC4EC_4901_0000_0042);
    let pair = DiskPair::new_empty();
    let mut conn = Connection::open_files(pair.db_handle(), pair.wal_handle(), pair.wal_handle())
        .expect("open_files");

    conn.execute("CREATE TABLE accounts (id INTEGER PRIMARY KEY, code TEXT UNIQUE, bal INTEGER);")
        .expect("create accounts");
    conn.execute("CREATE INDEX idx_bal ON accounts(bal);")
        .expect("create idx_bal");

    for i in 1..=20 {
        conn.execute(&format!(
            "INSERT INTO accounts VALUES ({i}, 'C{i:03}', {});",
            i * 10
        ))
        .expect("insert");
    }
    let state_before_ckpt = capture_logical_state(&mut conn);

    // Record every single I/O operation during CHECKPOINT.
    pair.start_recording();
    conn.checkpoint().expect("checkpoint");
    let ckpt_snaps = pair.stop_and_take_snapshots();
    assert!(
        !ckpt_snaps.is_empty(),
        "expected intermediate I/O snapshots during CHECKPOINT"
    );

    // Also record post-checkpoint WAL append (new transaction after checkpoint).
    pair.start_recording();
    conn.execute("BEGIN;").expect("BEGIN");
    conn.execute("UPDATE accounts SET bal = bal + 1 WHERE id <= 10;")
        .expect("update");
    conn.execute("INSERT INTO accounts VALUES (21, 'C021', 210);")
        .expect("insert 21");
    conn.execute("COMMIT;").expect("COMMIT");
    let post_ckpt_snaps = pair.stop_and_take_snapshots();
    let state_after_tx = capture_logical_state(&mut conn);

    // 150 seeded crashes strictly mid-CHECKPOINT.
    let mut total = 0usize;
    for i in 0..150 {
        let (db_s, wal_s) = ckpt_snaps[i % ckpt_snaps.len()].clone();
        let seed = rng.next_u64();
        verify_recovered_db(
            db_s,
            wal_s,
            seed,
            &[&state_before_ckpt],
            &format!("mid_checkpoint #{i}"),
        );
        total += 1;
    }

    // 100 seeded crashes during post-checkpoint WAL commit (including torn WAL frames).
    for i in 0..100 {
        let (db_s, wal_s) = post_ckpt_snaps[i % post_ckpt_snaps.len()].clone();
        let seed = rng.next_u64();
        verify_recovered_db(
            db_s,
            wal_s,
            seed,
            &[&state_before_ckpt, &state_after_tx],
            &format!("post_checkpoint_tx #{i}"),
        );
        total += 1;
    }

    assert_eq!(total, 250);
}

#[test]
fn dst_sql_chained_multi_crash_recovery() {
    let mut rng = Rng::new(0xDEAD_BEEF_1234_5678);
    let mut total_crashes = 0usize;

    // 75 double-crash scenarios = 150 crash-recovery cycles.
    for run in 0..75usize {
        let pair = DiskPair::new_empty();
        let mut conn =
            Connection::open_files(pair.db_handle(), pair.wal_handle(), pair.wal_handle())
                .expect("open_files");

        conn.execute(
            "CREATE TABLE accounts (id INTEGER PRIMARY KEY, code TEXT UNIQUE, bal INTEGER);",
        )
        .expect("create accounts");
        conn.execute("CREATE INDEX idx_bal ON accounts(bal);")
            .expect("create idx");
        conn.execute(&format!(
            "INSERT INTO accounts VALUES (1, 'R{run}_A', 100), (2, 'R{run}_B', 200);"
        ))
        .expect("insert");
        let s1 = capture_logical_state(&mut conn);

        // Transaction 2 (recorded for crash #1)
        pair.start_recording();
        conn.execute("BEGIN;").expect("BEGIN");
        conn.execute("UPDATE accounts SET bal = 150 WHERE id = 1;")
            .expect("update 1");
        conn.execute(&format!("INSERT INTO accounts VALUES (3, 'R{run}_C', 300);"))
            .expect("insert 3");
        conn.execute("COMMIT;").expect("COMMIT");
        let snaps1 = pair.stop_and_take_snapshots();
        let s2 = capture_logical_state(&mut conn);

        // Crash #1
        let (db1, wal1) = snaps1[rng.below(snaps1.len())].clone();
        let seed1 = rng.next_u64();
        let (pair2, mut conn2, state_after_c1) = verify_recovered_db(
            db1,
            wal1,
            seed1,
            &[&s1, &s2],
            &format!("chained run={run} crash#1"),
        );
        total_crashes += 1;

        // Continue executing new SQL transactions on the recovered database!
        pair2.start_recording();
        conn2.execute("BEGIN;").expect("BEGIN after crash#1");
        conn2
            .execute(&format!("INSERT INTO accounts VALUES (4, 'R{run}_D', 400);"))
            .expect("insert 4 after crash#1");
        conn2
            .execute("UPDATE accounts SET bal = bal + 25 WHERE id = 2;")
            .expect("update 2 after crash#1");
        conn2.execute("COMMIT;").expect("COMMIT after crash#1");
        if run % 3 == 0 {
            conn2.checkpoint().expect("checkpoint after crash#1");
        }
        let snaps2 = pair2.stop_and_take_snapshots();
        let s3 = capture_logical_state(&mut conn2);

        // Crash #2
        let (db2, wal2) = snaps2[rng.below(snaps2.len())].clone();
        let seed2 = rng.next_u64();
        verify_recovered_db(
            db2,
            wal2,
            seed2,
            &[&state_after_c1, &s3],
            &format!("chained run={run} crash#2"),
        );
        total_crashes += 1;
    }

    assert_eq!(total_crashes, 150);
}
