//! High-level `Connection` and `PreparedStatement` API wiring `vsqlite-sql`
//! end-to-end over Phase 1's WAL-first `Pager` / `WalWriter` and Phase 2's
//! verified B-Tree storage engine.

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::{Arc, Mutex};

use vsqlite_core::vfs::DiskFile;
use vsqlite_core::{
    decode_header, encode_header, encode_page, page_count_from_bytes, recover_wal_file,
    validate_freelist, validate_tree_binary, BTreePageStore, BTreePageStoreMut, CheckpointMode,
    CheckpointReport, DatabaseHeader, FreelistPageReader, FreelistPageStore, FreelistState, PageConfig,
    PageId, PageKind, PageNo, Pager, PagerPageStore, SlottedPage, TreeKind, WalChecksumEndian,
    WalWriter, SQLITE_HEADER_SIZE,
};
use vsqlite_vfs::{PosixFile, SimDisk};

use crate::ast::{
    ColumnConstraint, CreateIndexStmt, CreateTableStmt, Statement, TableConstraint,
};
use crate::binder::{bind_statement, BoundStatement};
use crate::catalog::{load_catalog, Catalog};
use crate::exec::ddl::{
    exec_create_index, exec_create_table, exec_create_view, exec_drop_index, exec_drop_table,
    exec_drop_view,
};
use crate::exec::dml::{exec_delete, exec_insert, exec_update};
use crate::exec::{execute_plan, execute_plan_batched, execute_plan_row_by_row};
use crate::parser::parse_sql;
use crate::plan::{explain_query_plan, plan_select};
use crate::tx::{TxMachine, TxState};
use crate::value::Value;
use crate::SqlError;

/// Default page size for newly created SQLite3 databases (4 KiB).
pub const DEFAULT_PAGE_SIZE: u32 = 4096;

/// Default page cache capacity (2048 pages = 8 MiB at 4 KiB page size).
pub const DEFAULT_CACHE_CAPACITY: usize = 2048;

/// A single result row returned by a SQL query.
pub type Row = Vec<Value>;

/// Result of a `SELECT` or `PRAGMA` query.
#[derive(Debug, Clone, PartialEq)]
pub struct QueryResult {
    pub columns: Vec<String>,
    pub rows: Vec<Row>,
}

/// Unified result returned by [`Connection::execute`] and [`PreparedStatement::execute`].
#[derive(Debug, Clone, PartialEq)]
pub enum ExecResult {
    /// Result rows from `SELECT` or row-returning `PRAGMA`.
    Query(QueryResult),
    /// Mutation count from `INSERT`, `UPDATE`, or `DELETE`.
    Modify {
        rows_affected: u64,
        last_insert_rowid: Option<i64>,
    },
    /// Completed DDL statement (`CREATE TABLE`, `DROP TABLE`).
    Ddl,
    /// Completed transaction control statement (`BEGIN`, `COMMIT`, `ROLLBACK`).
    Transaction,
}

/// Thread-safe shared wrapper around [`SimDisk`] enabling in-memory `Connection`
/// instances to share a single WAL file between `Pager` and `WalWriter`.
#[derive(Debug, Clone)]
pub struct SharedSimDisk {
    inner: Arc<Mutex<SimDisk>>,
}

impl SharedSimDisk {
    /// Creates an empty shared in-memory disk.
    pub fn new() -> Self {
        Self {
            inner: Arc::new(Mutex::new(SimDisk::new())),
        }
    }

    /// Creates a shared in-memory disk initialized with `bytes`.
    pub fn from_bytes(bytes: &[u8]) -> Self {
        Self {
            inner: Arc::new(Mutex::new(SimDisk::from_bytes(bytes))),
        }
    }

    /// Returns a snapshot of the durable bytes currently stored in the disk.
    pub fn durable_bytes(&self) -> Vec<u8> {
        self.inner
            .lock()
            .expect("SharedSimDisk mutex poisoned")
            .durable_bytes()
            .to_vec()
    }
}

impl Default for SharedSimDisk {
    fn default() -> Self {
        Self::new()
    }
}

impl DiskFile for SharedSimDisk {
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> Result<(), vsqlite_core::Error> {
        self.inner
            .lock()
            .map_err(|_| vsqlite_core::Error::Corrupt)?
            .read_at(offset, buf)
    }

    fn write_at(&mut self, offset: u64, buf: &[u8]) -> Result<(), vsqlite_core::Error> {
        self.inner
            .lock()
            .map_err(|_| vsqlite_core::Error::Corrupt)?
            .write_at(offset, buf)
    }

    fn sync(&mut self) -> Result<(), vsqlite_core::Error> {
        self.inner
            .lock()
            .map_err(|_| vsqlite_core::Error::Corrupt)?
            .sync()
    }

    fn file_size(&self) -> Result<u64, vsqlite_core::Error> {
        self.inner
            .lock()
            .map_err(|_| vsqlite_core::Error::Corrupt)?
            .file_size()
    }

    fn truncate(&mut self, len: u64) -> Result<(), vsqlite_core::Error> {
        self.inner
            .lock()
            .map_err(|_| vsqlite_core::Error::Corrupt)?
            .truncate(len)
    }
}

/// Thin wrapper around [`PagerPageStore`] that records every dirty page written
/// during the current write transaction so statement-level rollback inside
/// `ExplicitWriteTx` can restore the exact pre-statement page state.
struct TrackingPageStore<'a, F: DiskFile> {
    inner: PagerPageStore<'a, F>,
    dirty_log: &'a mut BTreeMap<u32, Vec<u8>>,
}

impl<'a, F: DiskFile> TrackingPageStore<'a, F> {
    fn new(
        pager: &'a mut Pager<F>,
        page_count: u32,
        usable_size: usize,
        dirty_log: &'a mut BTreeMap<u32, Vec<u8>>,
    ) -> Result<Self, vsqlite_core::Error> {
        Ok(Self {
            inner: PagerPageStore::new(pager, page_count, usable_size)?,
            dirty_log,
        })
    }
}

impl<F: DiskFile> FreelistPageReader for TrackingPageStore<'_, F> {
    fn page_count(&self) -> u32 {
        self.inner.page_count()
    }

    fn usable_size(&self) -> usize {
        self.inner.usable_size()
    }

    fn read_page_bytes(&mut self, page: PageId) -> Result<Vec<u8>, vsqlite_core::Error> {
        self.inner.read_usable(page)
    }
}

impl<F: DiskFile> FreelistPageStore for TrackingPageStore<'_, F> {
    fn write_page_bytes(&mut self, page: PageId, data: &[u8]) -> Result<(), vsqlite_core::Error> {
        self.inner.write_usable(page, data)?;
        let full_size = self.inner.pager().page_size();
        let mut full = vec![0u8; full_size];
        full[..data.len()].copy_from_slice(data);
        self.dirty_log.insert(page.get(), full);
        Ok(())
    }

    fn extend_page(&mut self) -> Result<PageId, vsqlite_core::Error> {
        let pid = self.inner.extend_zero_page()?;
        let full_size = self.inner.pager().page_size();
        self.dirty_log.insert(pid.get(), vec![0u8; full_size]);
        Ok(pid)
    }
}

impl<F: DiskFile> BTreePageStore for TrackingPageStore<'_, F> {
    fn page_count(&self) -> u32 {
        self.inner.page_count()
    }

    fn page_size(&self) -> u32 {
        self.inner.pager().page_size() as u32
    }

    fn reserved_bytes(&self) -> u8 {
        self.inner
            .pager()
            .page_size()
            .saturating_sub(self.inner.usable_size()) as u8
    }

    fn read_btree_page(&mut self, page_no: u32) -> Result<Vec<u8>, vsqlite_core::Error> {
        let pid = vsqlite_core::page_id(page_no)?;
        self.inner.read_full_page(pid)
    }
}

impl<F: DiskFile> BTreePageStoreMut for TrackingPageStore<'_, F> {
    fn write_btree_page(&mut self, page_no: u32, data: &[u8]) -> Result<(), vsqlite_core::Error> {
        let pid = vsqlite_core::page_id(page_no)?;
        self.inner.write_full_page(pid, data)?;
        self.dirty_log.insert(page_no, data.to_vec());
        Ok(())
    }
}

/// Snapshot captured before a mutating statement inside an active write transaction
/// so any DML/DDL error rolls back atomically to the pre-statement state.
#[derive(Clone)]
struct StmtSavepoint {
    freelist: FreelistState,
    header: DatabaseHeader,
    catalog: Catalog,
    dirty_pages: BTreeMap<u32, Vec<u8>>,
    schema_changed: bool,
}

/// High-level SQLite3 database connection backed by verified `vsqlite-core`
/// WAL/Pager and B-Tree storage.
pub struct Connection<F: DiskFile = PosixFile> {
    pager: Pager<F>,
    wal: WalWriter<F>,
    tx: TxMachine,
    header: DatabaseHeader,
    freelist: FreelistState,
    catalog: Catalog,
    /// Snapshot captured when `ExplicitWriteTx` starts (for full `ROLLBACK`).
    tx_start_snapshot: Option<(FreelistState, DatabaseHeader, Catalog)>,
    /// Pages dirtied during the current active write transaction (for statement rollback).
    tx_dirty_pages: BTreeMap<u32, Vec<u8>>,
    schema_changed: bool,
}

impl Connection<PosixFile> {
    /// Opens an existing SQLite3 database at `path`, or creates and initializes a
    /// brand-new SQLite3 `.db` + `.db-wal` pair if `path` does not exist or is empty.
    pub fn open(path: impl AsRef<Path>) -> Result<Self, SqlError> {
        let path = path.as_ref();
        let mut db_file = PosixFile::open_with(path, true)?;
        let wal_path = wal_path_for(path);

        if db_file.file_size()? == 0 {
            init_empty_db_file(&mut db_file)?;
        }

        let wal_reader = PosixFile::open_with(&wal_path, true)?;
        let wal_writer_file = PosixFile::open_with(&wal_path, true)?;
        Self::open_files(db_file, wal_reader, wal_writer_file)
    }
}

impl Connection<SharedSimDisk> {
    /// Creates a fresh in-memory SQLite3 database backed by [`SharedSimDisk`].
    pub fn open_in_memory() -> Result<Self, SqlError> {
        let mut db_file = SharedSimDisk::new();
        init_empty_db_file(&mut db_file)?;
        let wal_disk = SharedSimDisk::new();
        Self::open_files(db_file, wal_disk.clone(), wal_disk)
    }

    /// Opens an existing SQLite3 database image from raw bytes in memory.
    pub fn open_from_bytes(bytes: &[u8]) -> Result<Self, SqlError> {
        let mut db_file = SharedSimDisk::from_bytes(bytes);
        if db_file.file_size()? == 0 {
            init_empty_db_file(&mut db_file)?;
        }
        let wal_disk = SharedSimDisk::new();
        Self::open_files(db_file, wal_disk.clone(), wal_disk)
    }
}

impl<F: DiskFile> Connection<F> {
    /// Opens a connection over pre-constructed `db_file`, `wal_reader`, and `wal_writer_file`.
    pub fn open_files(
        db_file: F,
        wal_reader: F,
        wal_writer_file: F,
    ) -> Result<Self, SqlError> {
        // Inspect WAL first so that if power failed mid-checkpoint (leaving a torn
        // page 1 or torn trailing page in the main `.db` file while the intact pages
        // remain durably in the WAL), we can still determine `page_size` from the WAL
        // header and recover cleanly via the WAL-first pager.
        let wal_rec = recover_wal_file(&wal_writer_file)?;

        // Peek the 100-byte header from the main DB file to discover page_size,
        // falling back to the recovered WAL header if page 1 was torn mid-checkpoint.
        let mut hdr_buf = [0u8; SQLITE_HEADER_SIZE];
        let initial_page_size = match db_file
            .read_at(0, &mut hdr_buf)
            .ok()
            .and_then(|()| decode_header(&hdr_buf).ok())
        {
            Some(hdr) => hdr.page_size,
            None => match wal_rec.header {
                Some(ref wh) if wal_rec.db_size > 0 => wh.page_size,
                _ => {
                    return Err(SqlError::Corrupt(
                        "invalid SQLite database header".to_string(),
                    ));
                }
            },
        };
        let page_size = initial_page_size as usize;

        let mut pager =
            Pager::open_and_recover(db_file, wal_reader, page_size, DEFAULT_CACHE_CAPACITY)?;

        let wal = if wal_rec.header.is_some() {
            WalWriter::from_recovered(wal_writer_file, &wal_rec)?
        } else {
            WalWriter::create(
                wal_writer_file,
                initial_page_size,
                0,
                0x5653_514c,
                0x0003_0002,
                WalChecksumEndian::LittleEndian,
            )?
        };

        // Read page 1 through the WAL-first pager so any recovered WAL frames are visible.
        pager.begin_read()?;
        let page1_no = PageNo::new(1)?;
        let slot = pager.read_page(page1_no)?;
        let page1_bytes = pager.page_bytes(slot)?.to_vec();
        pager.unpin(slot)?;

        if page1_bytes.len() < SQLITE_HEADER_SIZE {
            let _ = pager.rollback();
            return Err(SqlError::Corrupt("page 1 shorter than 100 bytes".into()));
        }
        let header = decode_header(&page1_bytes[..SQLITE_HEADER_SIZE])
            .map_err(|e| SqlError::Corrupt(format!("invalid page-1 header: {e:?}")))?;

        let raw_file_size = pager.file().file_size()?;
        let wal_db_size = wal_rec.db_size;
        let file_pages = if wal_db_size > 0 {
            // A crash mid-checkpoint may leave a torn trailing page in `.db` while
            // the complete committed page image is still durably in the WAL.
            u32::try_from(raw_file_size / u64::from(header.page_size))
                .map_err(|_| SqlError::Corrupt("database file size overflow".into()))?
        } else {
            page_count_from_bytes(raw_file_size, header.page_size)?
        };
        let hdr_pages = if header.database_size_pages > 0
            && header.file_change_counter == header.version_valid_for
        {
            header.database_size_pages
        } else {
            0
        };
        let page_count = hdr_pages.max(file_pages).max(wal_db_size).max(1);
        let usable_size = (header.page_size as usize)
            .checked_sub(header.reserved_space as usize)
            .ok_or_else(|| SqlError::Corrupt("reserved_space exceeds page_size".into()))?;

        let freelist = FreelistState::new(
            header.first_freelist_trunk_page,
            header.total_freelist_pages,
            page_count,
        );

        let catalog = {
            let mut store = PagerPageStore::new(&mut pager, page_count, usable_size)?;
            load_catalog(&mut store)?
        };
        pager.rollback()?;

        Ok(Self {
            pager,
            wal,
            tx: TxMachine::new(),
            header,
            freelist,
            catalog,
            tx_start_snapshot: None,
            tx_dirty_pages: BTreeMap::new(),
            schema_changed: false,
        })
    }

    /// Returns the current in-memory [`Catalog`].
    pub fn catalog(&self) -> &Catalog {
        &self.catalog
    }

    /// Returns the current verified connection [`TxState`].
    pub fn tx_state(&self) -> TxState {
        self.tx.state()
    }

    /// Returns the current [`DatabaseHeader`].
    pub fn header(&self) -> &DatabaseHeader {
        &self.header
    }

    /// Checkpoints all committed WAL frames into the main `.db` file and refreshes
    /// the WAL writer. Requires the connection to be in [`TxState::Idle`].
    pub fn checkpoint(&mut self) -> Result<CheckpointReport, SqlError> {
        if self.tx.state() != TxState::Idle {
            return Err(SqlError::Exec(
                "cannot checkpoint while a transaction is active".into(),
            ));
        }
        let report = self.pager.checkpoint(CheckpointMode::Full)?;
        let _ = self.wal.refresh_from_file();
        Ok(report)
    }

    /// Executes one or more `;`-separated SQL statements and returns the result of
    /// the last statement.
    pub fn execute(&mut self, sql: &str) -> Result<ExecResult, SqlError> {
        self.execute_params(sql, &[])
    }

    /// Executes one or more `;`-separated SQL statements with positional `?` parameters.
    pub fn execute_params(&mut self, sql: &str, params: &[Value]) -> Result<ExecResult, SqlError> {
        let stmts = parse_sql(sql)?;
        if stmts.is_empty() {
            return Ok(ExecResult::Transaction);
        }
        let mut last = ExecResult::Transaction;
        for stmt in &stmts {
            last = self.execute_parsed_statement(stmt, params)?;
        }
        Ok(last)
    }

    /// Executes a `SELECT` (or row-returning `PRAGMA`) SQL statement and returns its [`QueryResult`].
    pub fn query(&mut self, sql: &str) -> Result<QueryResult, SqlError> {
        self.query_params(sql, &[])
    }

    /// Executes a `SELECT` statement with positional `?` parameters and returns its [`QueryResult`].
    pub fn query_params(&mut self, sql: &str, params: &[Value]) -> Result<QueryResult, SqlError> {
        match self.execute_params(sql, params)? {
            ExecResult::Query(q) => Ok(q),
            other => Err(SqlError::Exec(format!(
                "expected query returning rows, got {other:?}"
            ))),
        }
    }

    /// Prepares a single SQL statement for positional `?` parameter binding and execution.
    pub fn prepare(&mut self, sql: &str) -> Result<PreparedStatement<'_, F>, SqlError> {
        let mut stmts = parse_sql(sql)?;
        if stmts.is_empty() {
            return Err(SqlError::Syntax("empty SQL statement".into()));
        }
        if stmts.len() > 1 {
            return Err(SqlError::Syntax(
                "prepare() expects a single SQL statement".into(),
            ));
        }
        let stmt = stmts.pop().unwrap();
        let (_bound, param_count) = bind_statement(&stmt, &self.catalog)?;
        Ok(PreparedStatement {
            conn: self,
            stmt,
            params: vec![Value::Null; param_count],
        })
    }

    fn usable_size(&self) -> usize {
        (self.header.page_size as usize).saturating_sub(self.header.reserved_space as usize)
    }

    fn execute_parsed_statement(
        &mut self,
        stmt: &Statement,
        params: &[Value],
    ) -> Result<ExecResult, SqlError> {
        let (bound, _param_count) = bind_statement(stmt, &self.catalog)?;
        match bound {
            BoundStatement::Begin(_) => self.exec_begin(),
            BoundStatement::Commit => self.exec_commit(),
            BoundStatement::Rollback => self.exec_rollback(),
            BoundStatement::Select(sel) => self.exec_select(&sel, params).map(ExecResult::Query),
            BoundStatement::ExplainQueryPlan(sel) => {
                let plan = plan_select(&sel);
                let rows = explain_query_plan(&plan);
                Ok(ExecResult::Query(QueryResult {
                    columns: vec![
                        "id".into(),
                        "parent".into(),
                        "notused".into(),
                        "detail".into(),
                    ],
                    rows,
                }))
            }
            BoundStatement::Pragma(p) => self.exec_pragma(&p).map(ExecResult::Query),
            BoundStatement::Insert(ins) => {
                self.run_write_statement(|conn, store, freelist| {
                    let outcome = exec_insert(store, freelist, &ins, params)?;
                    let _ = conn;
                    Ok((
                        ExecResult::Modify {
                            rows_affected: outcome.rows_affected,
                            last_insert_rowid: outcome.last_insert_rowid,
                        },
                        false,
                    ))
                })
            }
            BoundStatement::Update(upd) => {
                self.run_write_statement(|_conn, store, freelist| {
                    let outcome = exec_update(store, freelist, &upd, params)?;
                    Ok((
                        ExecResult::Modify {
                            rows_affected: outcome.rows_affected,
                            last_insert_rowid: outcome.last_insert_rowid,
                        },
                        false,
                    ))
                })
            }
            BoundStatement::Delete(del) => {
                self.run_write_statement(|_conn, store, freelist| {
                    let outcome = exec_delete(store, freelist, &del, params)?;
                    Ok((
                        ExecResult::Modify {
                            rows_affected: outcome.rows_affected,
                            last_insert_rowid: outcome.last_insert_rowid,
                        },
                        false,
                    ))
                })
            }
            BoundStatement::CreateTable(ct) => {
                let canonical_sql = render_create_table_sql(&ct.stmt);
                self.run_write_statement(|_conn, store, freelist| {
                    let changed = exec_create_table(store, freelist, &ct, &canonical_sql)?;
                    Ok((ExecResult::Ddl, changed))
                })
            }
            BoundStatement::DropTable(dt) => {
                self.run_write_statement(|_conn, store, freelist| {
                    let changed = exec_drop_table(store, freelist, &dt)?;
                    Ok((ExecResult::Ddl, changed))
                })
            }
            BoundStatement::CreateIndex(ci) => {
                let canonical_sql = render_create_index_sql(&ci.stmt, &ci.columns);
                self.run_write_statement(|_conn, store, freelist| {
                    let changed = exec_create_index(store, freelist, &ci, &canonical_sql)?;
                    Ok((ExecResult::Ddl, changed))
                })
            }
            BoundStatement::DropIndex(di) => {
                self.run_write_statement(|_conn, store, freelist| {
                    let changed = exec_drop_index(store, freelist, &di)?;
                    Ok((ExecResult::Ddl, changed))
                })
            }
            BoundStatement::CreateView(cv) => {
                self.run_write_statement(|_conn, store, freelist| {
                    let changed = exec_create_view(store, freelist, &cv)?;
                    Ok((ExecResult::Ddl, changed))
                })
            }
            BoundStatement::DropView(dv) => {
                self.run_write_statement(|_conn, store, freelist| {
                    let changed = exec_drop_view(store, freelist, &dv)?;
                    Ok((ExecResult::Ddl, changed))
                })
            }
        }
    }

    /// Executes a `SELECT` query strictly through the row-by-row pull [`Operator`] pipeline.
    /// Useful for differential and row-vs-batch equivalence testing.
    pub fn query_row_by_row(&mut self, sql: &str) -> Result<QueryResult, SqlError> {
        let stmts = parse_sql(sql)?;
        if stmts.len() != 1 {
            return Err(SqlError::Syntax(format!(
                "expected 1 SQL statement, found {}",
                stmts.len()
            )));
        }
        let (bound, _) = bind_statement(&stmts[0], &self.catalog)?;
        let BoundStatement::Select(sel) = bound else {
            return Err(SqlError::Exec("query_row_by_row expects a SELECT statement".into()));
        };
        let plan = plan_select(&sel);
        let columns: Vec<String> = sel.projections.iter().map(|p| p.name.clone()).collect();
        let rows = self.run_read_plan(|store| execute_plan_row_by_row(&plan, store, &[]))?;
        Ok(QueryResult { columns, rows })
    }

    /// Executes a `SELECT` query through the mini-batch (`RowBatch`) pipeline with an explicit `batch_size`.
    pub fn query_batched(&mut self, sql: &str, batch_size: usize) -> Result<QueryResult, SqlError> {
        let stmts = parse_sql(sql)?;
        if stmts.len() != 1 {
            return Err(SqlError::Syntax(format!(
                "expected 1 SQL statement, found {}",
                stmts.len()
            )));
        }
        let (bound, _) = bind_statement(&stmts[0], &self.catalog)?;
        let BoundStatement::Select(sel) = bound else {
            return Err(SqlError::Exec("query_batched expects a SELECT statement".into()));
        };
        let plan = plan_select(&sel);
        let columns: Vec<String> = sel.projections.iter().map(|p| p.name.clone()).collect();
        let rows = self.run_read_plan(|store| execute_plan_batched(&plan, store, &[], batch_size))?;
        Ok(QueryResult { columns, rows })
    }

    fn run_read_plan<T, FRead>(&mut self, f: FRead) -> Result<T, SqlError>
    where
        FRead: FnOnce(&mut PagerPageStore<'_, F>) -> Result<T, SqlError>,
    {
        let usable_size = self.usable_size();
        let page_count = self.freelist.page_count;
        let started_read = if self.tx.state() == TxState::Idle {
            self.tx.begin_read()?;
            self.pager.begin_read()?;
            true
        } else {
            false
        };
        let result = {
            let mut store = PagerPageStore::new(&mut self.pager, page_count, usable_size)?;
            f(&mut store)
        };
        if started_read {
            let _ = self.pager.rollback();
            let _ = self.tx.end_read();
        }
        result
    }

    fn exec_begin(&mut self) -> Result<ExecResult, SqlError> {
        self.tx.begin_explicit_write()?;
        self.pager.begin_write()?;
        self.tx_start_snapshot = Some((self.freelist, self.header, self.catalog.clone()));
        self.tx_dirty_pages.clear();
        self.schema_changed = false;
        Ok(ExecResult::Transaction)
    }

    fn exec_commit(&mut self) -> Result<ExecResult, SqlError> {
        if self.tx.state() != TxState::ExplicitWriteTx {
            return Err(SqlError::TxState(
                crate::tx::TxError::InvalidTransition {
                    from: self.tx.state(),
                    action: "commit",
                },
            ));
        }
        self.flush_and_commit_pager()?;
        self.tx.commit()?;
        self.tx_start_snapshot = None;
        self.tx_dirty_pages.clear();
        self.schema_changed = false;
        Ok(ExecResult::Transaction)
    }

    fn exec_rollback(&mut self) -> Result<ExecResult, SqlError> {
        if self.tx.state() != TxState::ExplicitWriteTx {
            return Err(SqlError::TxState(
                crate::tx::TxError::InvalidTransition {
                    from: self.tx.state(),
                    action: "rollback",
                },
            ));
        }
        self.pager.rollback()?;
        if let Some((fl, hdr, cat)) = self.tx_start_snapshot.take() {
            self.freelist = fl;
            self.header = hdr;
            self.catalog = cat;
        }
        self.tx_dirty_pages.clear();
        self.schema_changed = false;
        self.tx.rollback()?;
        Ok(ExecResult::Transaction)
    }

    fn exec_select(
        &mut self,
        sel: &crate::binder::BoundSelect,
        params: &[Value],
    ) -> Result<QueryResult, SqlError> {
        let plan = plan_select(sel);
        let columns: Vec<String> = sel.projections.iter().map(|p| p.name.clone()).collect();
        let usable_size = self.usable_size();
        let page_count = self.freelist.page_count;

        let started_read = if self.tx.state() == TxState::Idle {
            self.tx.begin_read()?;
            self.pager.begin_read()?;
            true
        } else {
            false
        };

        let result = {
            let mut store = PagerPageStore::new(&mut self.pager, page_count, usable_size)?;
            execute_plan(&plan, &mut store, params)
        };

        if started_read {
            let _ = self.pager.rollback();
            let _ = self.tx.end_read();
        }

        let rows = result?;
        Ok(QueryResult { columns, rows })
    }

    fn exec_pragma(&mut self, pragma: &crate::ast::PragmaStmt) -> Result<QueryResult, SqlError> {
        let name = pragma.name.to_ascii_lowercase();
        match name.as_str() {
            "journal_mode" => Ok(QueryResult {
                columns: vec!["journal_mode".into()],
                rows: vec![vec![Value::Text("wal".into())]],
            }),
            "page_size" => Ok(QueryResult {
                columns: vec!["page_size".into()],
                rows: vec![vec![Value::Integer(i64::from(self.header.page_size))]],
            }),
            "page_count" => Ok(QueryResult {
                columns: vec!["page_count".into()],
                rows: vec![vec![Value::Integer(i64::from(self.freelist.page_count))]],
            }),
            "freelist_count" => Ok(QueryResult {
                columns: vec!["freelist_count".into()],
                rows: vec![vec![Value::Integer(i64::from(self.freelist.total_free))]],
            }),
            "user_version" => {
                if let Some(val) = &pragma.value {
                    let new_ver: i32 = match val {
                        crate::ast::PragmaValue::Integer(n) => *n as i32,
                        crate::ast::PragmaValue::Float(f) => *f as i32,
                        crate::ast::PragmaValue::String(s) | crate::ast::PragmaValue::Ident(s) => {
                            s.trim().parse::<i32>().unwrap_or(0)
                        }
                    };
                    self.header.user_version = new_ver as u32;
                    // Persist updated page-1 header durably through the write transaction path.
                    self.run_write_statement(|_tx, _store, _fl| {
                        Ok((
                            ExecResult::Query(QueryResult {
                                columns: Vec::new(),
                                rows: Vec::new(),
                            }),
                            false,
                        ))
                    })?;
                    Ok(QueryResult {
                        columns: Vec::new(),
                        rows: Vec::new(),
                    })
                } else {
                    Ok(QueryResult {
                        columns: vec!["user_version".into()],
                        rows: vec![vec![Value::Integer(i64::from(
                            self.header.user_version as i32,
                        ))]],
                    })
                }
            }
            "index_list" => {
                let cols = vec![
                    "seq".into(),
                    "name".into(),
                    "unique".into(),
                    "origin".into(),
                    "partial".into(),
                ];
                let tbl_name = match &pragma.value {
                    Some(crate::ast::PragmaValue::Ident(s))
                    | Some(crate::ast::PragmaValue::String(s)) => s.as_str(),
                    _ => {
                        return Ok(QueryResult {
                            columns: cols,
                            rows: Vec::new(),
                        });
                    }
                };
                let mut rows = Vec::new();
                for (seq, idx) in self.catalog.indexes_for_table(tbl_name).into_iter().enumerate() {
                    let origin = if idx.sql.is_some() { "c" } else { "u" };
                    let partial = idx
                        .ddl
                        .as_ref()
                        .is_some_and(|d| d.where_clause.is_some());
                    rows.push(vec![
                        Value::Integer(seq as i64),
                        Value::Text(idx.name.clone()),
                        Value::Integer(if idx.unique { 1 } else { 0 }),
                        Value::Text(origin.into()),
                        Value::Integer(if partial { 1 } else { 0 }),
                    ]);
                }
                Ok(QueryResult {
                    columns: cols,
                    rows,
                })
            }
            "index_info" => {
                let cols = vec!["seqno".into(), "cid".into(), "name".into()];
                let idx_name = match &pragma.value {
                    Some(crate::ast::PragmaValue::Ident(s))
                    | Some(crate::ast::PragmaValue::String(s)) => s.as_str(),
                    _ => {
                        return Ok(QueryResult {
                            columns: cols,
                            rows: Vec::new(),
                        });
                    }
                };
                let mut rows = Vec::new();
                if let Some(idx) = self.catalog.index(idx_name) {
                    if let Some(ref ddl) = idx.ddl {
                        let tbl = self.catalog.table(&idx.table_name);
                        for (seqno, ic) in ddl.columns.iter().enumerate() {
                            let col_name = match &ic.expr {
                                crate::ast::Expr::ColumnRef { column, .. } => column.clone(),
                                _ => String::new(),
                            };
                            let cid = tbl
                                .and_then(|t| {
                                    t.columns
                                        .iter()
                                        .position(|c| c.name.eq_ignore_ascii_case(&col_name))
                                })
                                .map(|p| p as i64)
                                .unwrap_or(-1);
                            rows.push(vec![
                                Value::Integer(seqno as i64),
                                Value::Integer(cid),
                                Value::Text(col_name),
                            ]);
                        }
                    }
                }
                Ok(QueryResult {
                    columns: cols,
                    rows,
                })
            }
            "table_info" => {
                let tbl_name = match &pragma.value {
                    Some(crate::ast::PragmaValue::Ident(s))
                    | Some(crate::ast::PragmaValue::String(s)) => s.as_str(),
                    _ => {
                        return Ok(QueryResult {
                            columns: vec![
                                "cid".into(),
                                "name".into(),
                                "type".into(),
                                "notnull".into(),
                                "dflt_value".into(),
                                "pk".into(),
                            ],
                            rows: Vec::new(),
                        });
                    }
                };
                let mut rows = Vec::new();
                if let Some(tbl) = self.catalog.table(tbl_name) {
                    for (idx, col) in tbl.columns.iter().enumerate() {
                        let dflt_val = tbl
                            .ddl
                            .columns
                            .get(idx)
                            .and_then(|cdef| {
                                cdef.constraints.iter().find_map(|c| match c {
                                    ColumnConstraint::Default(expr) => {
                                        Some(Value::Text(render_default_expr(expr)))
                                    }
                                    _ => None,
                                })
                            })
                            .unwrap_or(Value::Null);
                        rows.push(vec![
                            Value::Integer(idx as i64),
                            Value::Text(col.name.clone()),
                            Value::Text(col.type_name.clone().unwrap_or_default()),
                            Value::Integer(if col.not_null { 1 } else { 0 }),
                            dflt_val,
                            Value::Integer(if col.is_primary_key { 1 } else { 0 }),
                        ]);
                    }
                }
                Ok(QueryResult {
                    columns: vec![
                        "cid".into(),
                        "name".into(),
                        "type".into(),
                        "notnull".into(),
                        "dflt_value".into(),
                        "pk".into(),
                    ],
                    rows,
                })
            }
            "integrity_check" => {
                let usable_size = self.usable_size();
                let page_count = self.freelist.page_count;
                let started_read = if self.tx.state() == TxState::Idle {
                    self.tx.begin_read()?;
                    self.pager.begin_read()?;
                    true
                } else {
                    false
                };
                let check_res: Result<(), SqlError> = (|| {
                    let mut store =
                        PagerPageStore::new(&mut self.pager, page_count, usable_size)?;
                    let reserved = std::collections::BTreeSet::from([1u32]);
                    let fuel = vsqlite_core::default_freelist_fuel(self.freelist.page_count);
                    validate_freelist(
                        &mut store,
                        self.freelist.first_trunk,
                        self.freelist.total_free,
                        &reserved,
                        fuel,
                    )?;
                    validate_tree_binary(&mut store, PageNo::new(1)?, TreeKind::Table)?;
                    for tbl in self.catalog.tables() {
                        if tbl.rootpage > 0 {
                            validate_tree_binary(
                                &mut store,
                                PageNo::new(tbl.rootpage)?,
                                TreeKind::Table,
                            )?;
                        }
                    }
                    for idx in self.catalog.indexes() {
                        if idx.rootpage > 0 {
                            validate_tree_binary(
                                &mut store,
                                PageNo::new(idx.rootpage)?,
                                TreeKind::Index,
                            )?;
                        }
                    }
                    Ok(())
                })();
                if started_read {
                    let _ = self.pager.rollback();
                    let _ = self.tx.end_read();
                }
                let msg = match check_res {
                    Ok(()) => "ok".to_string(),
                    Err(e) => format!("corrupt: {e}"),
                };
                Ok(QueryResult {
                    columns: vec!["integrity_check".into()],
                    rows: vec![vec![Value::Text(msg)]],
                })
            }
            _ => Ok(QueryResult {
                columns: Vec::new(),
                rows: Vec::new(),
            }),
        }
    }

    /// Runs a mutating statement (DML or DDL) inside either an autocommit
    /// (`AutoWriteTx`) or explicit (`ExplicitWriteTx`) write transaction with
    /// exact statement-level rollback on any error.
    fn run_write_statement<FRun>(&mut self, f: FRun) -> Result<ExecResult, SqlError>
    where
        FRun: FnOnce(
            &TxMachine,
            &mut TrackingPageStore<'_, F>,
            &mut FreelistState,
        ) -> Result<(ExecResult, bool), SqlError>,
    {
        let autocommit = match self.tx.state() {
            TxState::Idle => {
                self.tx.begin_autocommit_write()?;
                self.pager.begin_write()?;
                self.tx_dirty_pages.clear();
                self.schema_changed = false;
                true
            }
            TxState::ExplicitWriteTx => {
                self.tx.begin_statement()?;
                false
            }
            other => {
                return Err(SqlError::TxState(
                    crate::tx::TxError::InvalidTransition {
                        from: other,
                        action: "write_statement",
                    },
                ));
            }
        };

        let savepoint = StmtSavepoint {
            freelist: self.freelist,
            header: self.header,
            catalog: self.catalog.clone(),
            dirty_pages: self.tx_dirty_pages.clone(),
            schema_changed: self.schema_changed,
        };

        // Enforce TxMachine write guard before touching any B-tree page.
        self.tx.record_write()?;

        let usable_size = self.usable_size();
        let mut working_freelist = self.freelist;

        let exec_res = {
            let mut store = TrackingPageStore::new(
                &mut self.pager,
                working_freelist.page_count,
                usable_size,
                &mut self.tx_dirty_pages,
            )?;
            f(&self.tx, &mut store, &mut working_freelist)
        };

        match exec_res {
            Ok((result, ddl_changed)) => {
                self.freelist = working_freelist;
                if ddl_changed {
                    self.schema_changed = true;
                    // Reload in-memory catalog immediately from the dirty pager state.
                    // Roll back cleanly if catalog reload fails (e.g. corrupt schema).
                    let reload = PagerPageStore::new(
                        &mut self.pager,
                        self.freelist.page_count,
                        usable_size,
                    )
                    .map_err(SqlError::from)
                    .and_then(|mut store| load_catalog(&mut store));
                    match reload {
                        Ok(cat) => self.catalog = cat,
                        Err(err) => {
                            self.rollback_statement(autocommit, savepoint);
                            return Err(err);
                        }
                    }
                }

                if autocommit {
                    if let Err(err) = self.flush_and_commit_pager() {
                        self.rollback_statement(autocommit, savepoint);
                        return Err(err);
                    }
                    self.tx.commit_statement()?;
                    self.tx_dirty_pages.clear();
                    self.schema_changed = false;
                } else {
                    self.tx.commit_statement()?;
                }
                Ok(result)
            }
            Err(err) => {
                self.rollback_statement(autocommit, savepoint);
                Err(err)
            }
        }
    }

    fn rollback_statement(&mut self, autocommit: bool, savepoint: StmtSavepoint) {
        if autocommit {
            let _ = self.pager.rollback();
            self.freelist = savepoint.freelist;
            self.header = savepoint.header;
            self.catalog = savepoint.catalog;
            self.tx_dirty_pages.clear();
            self.schema_changed = false;
            let _ = self.tx.rollback_statement_on_error();
        } else {
            // Restore pager to tx-start snapshot, then replay pre-statement dirty pages.
            let _ = self.pager.rollback();
            if self.pager.begin_write().is_ok() {
                for (&pg_no, bytes) in &savepoint.dirty_pages {
                    if let Ok(pno) = PageNo::new(pg_no) {
                        if let Ok(slot) = self.pager.write_page(pno, bytes) {
                            let _ = self.pager.unpin(slot);
                        }
                    }
                }
            }
            self.freelist = savepoint.freelist;
            self.header = savepoint.header;
            self.catalog = savepoint.catalog;
            self.tx_dirty_pages = savepoint.dirty_pages;
            self.schema_changed = savepoint.schema_changed;
            let _ = self.tx.rollback_statement_on_error();
        }
    }

    /// Updates page 1's 100-byte SQLite header with the latest freelist/page_count/counters,
    /// commits dirty pages to the WAL via `Pager::commit`, and refreshes `Pager`'s WAL index.
    fn flush_and_commit_pager(&mut self) -> Result<(), SqlError> {
        let page1_no = PageNo::new(1)?;
        let slot = self.pager.read_page(page1_no)?;
        let mut page1 = self.pager.page_bytes(slot)?.to_vec();
        self.pager.unpin(slot)?;

        if page1.len() < SQLITE_HEADER_SIZE {
            return Err(SqlError::Corrupt("page 1 shorter than 100 bytes".into()));
        }

        self.header.database_size_pages = self.freelist.page_count;
        self.header.first_freelist_trunk_page = self.freelist.first_trunk;
        self.header.total_freelist_pages = self.freelist.total_free;
        self.header.file_change_counter = self.header.file_change_counter.wrapping_add(1);
        self.header.version_valid_for = self.header.file_change_counter;
        if self.schema_changed {
            self.header.schema_cookie = self.header.schema_cookie.wrapping_add(1);
        }

        let mut hdr_bytes = [0u8; SQLITE_HEADER_SIZE];
        encode_header(&self.header, &mut hdr_bytes)?;
        page1[..SQLITE_HEADER_SIZE].copy_from_slice(&hdr_bytes);

        let wslot = self.pager.write_page(page1_no, &page1)?;
        self.pager.unpin(wslot)?;

        self.pager.commit(&mut self.wal)?;
        self.pager.recover()?;

        // If the DB was opened in legacy rollback-journal mode (`read_version == 1`),
        // immediately checkpoint into `.db` so external C `sqlite3` readers see commits.
        if self.header.read_version == 1 {
            let _ = self.pager.checkpoint(CheckpointMode::Full)?;
            let _ = self.wal.refresh_from_file();
        }
        Ok(())
    }
}

impl<F: DiskFile> Drop for Connection<F> {
    fn drop(&mut self) {
        if self.tx.state() == TxState::Idle && self.wal.frame_count() > 0 {
            let _ = self.pager.checkpoint(CheckpointMode::Full);
        }
    }
}

/// A prepared SQL statement with positional `?` parameter bindings.
pub struct PreparedStatement<'conn, F: DiskFile = PosixFile> {
    conn: &'conn mut Connection<F>,
    stmt: Statement,
    params: Vec<Value>,
}

/// Alias matching SQLite terminology (`conn::Statement`).
pub type StatementHandle<'conn, F = PosixFile> = PreparedStatement<'conn, F>;

impl<F: DiskFile> PreparedStatement<'_, F> {
    /// Returns the number of positional parameters (`?`) in this statement.
    pub fn param_count(&self) -> usize {
        self.params.len()
    }

    /// Binds a 1-based positional parameter (`1..=param_count()`), matching SQLite.
    pub fn bind(&mut self, index: usize, value: Value) -> Result<&mut Self, SqlError> {
        if index == 0 || index > self.params.len() {
            return Err(SqlError::Bind(format!(
                "parameter index {index} out of range (1..={})",
                self.params.len()
            )));
        }
        self.params[index - 1] = value;
        Ok(self)
    }

    /// Replaces all positional parameter bindings in order.
    pub fn bind_all(&mut self, values: &[Value]) -> Result<&mut Self, SqlError> {
        if values.len() != self.params.len() {
            return Err(SqlError::Bind(format!(
                "expected {} parameters, got {}",
                self.params.len(),
                values.len()
            )));
        }
        self.params = values.to_vec();
        Ok(self)
    }

    /// Executes the prepared statement with the currently bound parameters.
    pub fn execute(&mut self) -> Result<ExecResult, SqlError> {
        self.conn.execute_parsed_statement(&self.stmt, &self.params)
    }

    /// Executes the prepared statement as a row-returning query.
    pub fn query(&mut self) -> Result<QueryResult, SqlError> {
        match self.execute()? {
            ExecResult::Query(q) => Ok(q),
            other => Err(SqlError::Exec(format!(
                "expected query returning rows, got {other:?}"
            ))),
        }
    }
}

fn wal_path_for(db_path: &Path) -> std::path::PathBuf {
    let mut os = db_path.as_os_str().to_os_string();
    os.push("-wal");
    std::path::PathBuf::from(os)
}

/// Initializes a brand-new empty 1-page SQLite3 database file (4 KiB page 1 with
/// valid 100-byte WAL-mode header + empty `sqlite_schema` leaf table B-tree).
fn init_empty_db_file<F: DiskFile>(file: &mut F) -> Result<(), SqlError> {
    let header = DatabaseHeader {
        page_size: DEFAULT_PAGE_SIZE,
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
    encode_header(&header, &mut hdr_bytes)?;

    let cfg = PageConfig::new(DEFAULT_PAGE_SIZE, 0, true)?;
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
    let encoded = encode_page(&page1)?;
    file.write_at(0, &encoded)?;
    file.sync()?;
    Ok(())
}

/// Renders a canonical `CREATE TABLE ...` SQL string for storage in `sqlite_schema.sql`
/// so both `vsqlite-sql` and C `sqlite3` parse the schema identically.
fn render_create_table_sql(stmt: &CreateTableStmt) -> String {
    let mut out = String::from("CREATE TABLE ");
    out.push_str(&format_ident(&stmt.name));
    out.push('(');
    let mut first = true;
    for col in &stmt.columns {
        if !first {
            out.push_str(", ");
        }
        first = false;
        out.push_str(&format_ident(&col.name));
        if let Some(ref ty) = col.type_name {
            out.push(' ');
            out.push_str(ty);
        }
        for c in &col.constraints {
            match c {
                ColumnConstraint::PrimaryKey { autoincrement, .. } => {
                    out.push_str(" PRIMARY KEY");
                    if *autoincrement {
                        out.push_str(" AUTOINCREMENT");
                    }
                }
                ColumnConstraint::NotNull => out.push_str(" NOT NULL"),
                ColumnConstraint::Unique => out.push_str(" UNIQUE"),
                ColumnConstraint::Default(expr) => {
                    out.push_str(" DEFAULT ");
                    out.push_str(&render_default_expr(expr));
                }
                ColumnConstraint::Collate(coll) => {
                    out.push_str(" COLLATE ");
                    out.push_str(coll);
                }
                ColumnConstraint::Check(_) | ColumnConstraint::References { .. } => {}
            }
        }
    }
    for tc in &stmt.constraints {
        match tc {
            TableConstraint::PrimaryKey(cols) => {
                out.push_str(", PRIMARY KEY(");
                out.push_str(&cols.join(", "));
                out.push(')');
            }
            TableConstraint::Unique(cols) => {
                out.push_str(", UNIQUE(");
                out.push_str(&cols.join(", "));
                out.push(')');
            }
            TableConstraint::Check(_) | TableConstraint::ForeignKey { .. } => {}
        }
    }
    out.push(')');
    out
}

/// Renders a canonical `CREATE [UNIQUE] INDEX` SQL string suitable for storing in
/// `sqlite_schema.sql` (matching C `sqlite3`'s parser and catalog loader).
fn render_create_index_sql(
    stmt: &CreateIndexStmt,
    cols: &[crate::binder::BoundIndexColumn],
) -> String {
    let mut out = if stmt.unique {
        format!(
            "CREATE UNIQUE INDEX {} ON {} (",
            format_ident(&stmt.name),
            format_ident(&stmt.table)
        )
    } else {
        format!(
            "CREATE INDEX {} ON {} (",
            format_ident(&stmt.name),
            format_ident(&stmt.table)
        )
    };
    for (i, col) in cols.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&format_ident(&col.name));
    }
    out.push(')');
    out
}

fn format_ident(ident: &str) -> String {
    let simple = !ident.is_empty()
        && ident
            .bytes()
            .enumerate()
            .all(|(i, b)| b.is_ascii_alphabetic() || b == b'_' || (i > 0 && b.is_ascii_digit()));
    if simple {
        ident.to_string()
    } else {
        format!("\"{}\"", ident.replace('"', "\"\""))
    }
}

fn render_default_expr(expr: &crate::ast::Expr) -> String {
    match expr {
        crate::ast::Expr::Literal(v) => render_literal(v),
        crate::ast::Expr::UnaryOp {
            op: crate::ast::UnaryOp::Minus,
            expr,
        } => format!("-{}", render_default_expr(expr)),
        crate::ast::Expr::UnaryOp {
            op: crate::ast::UnaryOp::Plus,
            expr,
        } => format!("+{}", render_default_expr(expr)),
        _ => "NULL".into(),
    }
}

fn render_literal(v: &Value) -> String {
    match v {
        Value::Null => "NULL".into(),
        Value::Integer(i) => i.to_string(),
        Value::Real(r) => format!("{r}"),
        Value::Text(s) => format!("'{}'", s.replace('\'', "''")),
        Value::Blob(b) => {
            let mut s = String::from("X'");
            for byte in b {
                s.push_str(&format!("{byte:02X}"));
            }
            s.push('\'');
            s
        }
    }
}
