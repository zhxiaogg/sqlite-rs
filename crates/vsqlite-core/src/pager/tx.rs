use alloc::vec::Vec;

use crate::vfs::DiskFile;
use crate::wal::{
    checkpoint_wal, recover_wal_file, CheckpointMode, CheckpointReport, WalIndex, WalRecovery,
    WalWriter,
};

use super::{PageCache, PageNo, PageSlotId, PagerError, TxMode};

/// A logical pager with fixed-size pages, WAL-first read routing, and
/// rollback-only / WAL-committed write transactions.
pub struct Pager<F: DiskFile> {
    file: F,
    wal_file: Option<F>,
    wal_index: WalIndex,
    cache: PageCache,
    snapshot: Option<PageCache>,
    page_size: usize,
    mode: TxMode,
}

impl<F: DiskFile> Pager<F> {
    /// Creates an idle pager without touching `file`.
    pub fn new(file: F, page_size: usize, capacity: usize) -> Result<Self, PagerError> {
        if page_size == 0 {
            return Err(PagerError::InvalidPageSize);
        }
        let page_size_u32 = u32::try_from(page_size).map_err(|_| PagerError::InvalidPageSize)?;
        let page_size_u64 = u64::from(page_size_u32);
        page_size_u64
            .checked_mul(u32::MAX as u64)
            .ok_or(PagerError::InvalidPageSize)?;
        Ok(Self {
            file,
            wal_file: None,
            wal_index: WalIndex::empty(page_size_u32),
            cache: PageCache::new(capacity)?,
            snapshot: None,
            page_size,
            mode: TxMode::Idle,
        })
    }

    /// Opens a database paired with its `.db-wal` file, runs total crash recovery
    /// (`recover_wal_file`) to populate the in-memory [`WalIndex`], and returns an
    /// idle [`Pager`] whose [`Pager::read_page`] routes WAL-first.
    ///
    /// If the WAL contains a valid 32-byte header whose `page_size` differs from
    /// `page_size`, returns [`PagerError::InvalidPageSize`].
    pub fn open_and_recover(
        file: F,
        wal_file: F,
        page_size: usize,
        capacity: usize,
    ) -> Result<Self, PagerError> {
        let mut pager = Self::new(file, page_size, capacity)?;
        let recovery = recover_wal_file(&wal_file)?;
        if let Some(header) = recovery.header {
            if header.page_size as usize != page_size {
                return Err(PagerError::InvalidPageSize);
            }
            pager.wal_index = recovery.index;
        }
        pager.wal_file = Some(wal_file);
        Ok(pager)
    }

    pub fn mode(&self) -> TxMode {
        self.mode
    }

    pub fn page_size(&self) -> usize {
        self.page_size
    }

    pub fn cache(&self) -> &PageCache {
        &self.cache
    }

    pub fn file(&self) -> &F {
        &self.file
    }

    pub fn file_mut(&mut self) -> &mut F {
        &mut self.file
    }

    /// Borrows the recovered in-memory [`WalIndex`].
    pub fn wal_index(&self) -> &WalIndex {
        &self.wal_index
    }

    /// Borrows the attached `.db-wal` file, if opened via [`Pager::open_and_recover`].
    pub fn wal_file(&self) -> Option<&F> {
        self.wal_file.as_ref()
    }

    /// Mutably borrows the attached `.db-wal` file, if opened via [`Pager::open_and_recover`].
    pub fn wal_file_mut(&mut self) -> Option<&mut F> {
        self.wal_file.as_mut()
    }

    /// Consumes the pager and returns `(db_file, wal_file)`.
    pub fn into_files(self) -> (F, Option<F>) {
        (self.file, self.wal_file)
    }

    /// Re-runs WAL crash recovery on the attached `.db-wal` file (if any) and
    /// clears the page cache so subsequent reads reflect the recovered WAL state.
    pub fn recover(&mut self) -> Result<WalRecovery, PagerError> {
        if self.mode != TxMode::Idle {
            return Err(PagerError::TransactionActive);
        }
        let page_size_u32 =
            u32::try_from(self.page_size).map_err(|_| PagerError::InvalidPageSize)?;
        let recovery = match self.wal_file.as_ref() {
            Some(wal) => recover_wal_file(wal)?,
            None => WalRecovery::empty(),
        };
        if let Some(header) = recovery.header {
            if header.page_size as usize != self.page_size {
                return Err(PagerError::InvalidPageSize);
            }
            self.wal_index = recovery.index.clone();
        } else {
            self.wal_index = WalIndex::empty(page_size_u32);
        }
        self.cache = PageCache::new(self.cache.capacity())?;
        self.snapshot = None;
        Ok(recovery)
    }

    /// Checkpoints committed WAL frames from the attached `.db-wal` file into the
    /// main `.db` file, syncs `.db`, resets the WAL header (`salt_1 += 1`,
    /// `checkpoint_seq += 1`), syncs `.db-wal`, and clears [`WalIndex`] and the
    /// page cache.
    ///
    /// Requires the pager to be in [`TxMode::Idle`].
    pub fn checkpoint(&mut self, mode: CheckpointMode) -> Result<CheckpointReport, PagerError> {
        if self.mode != TxMode::Idle {
            return Err(PagerError::TransactionActive);
        }
        let report = match self.wal_file.as_mut() {
            Some(wal) => checkpoint_wal(&mut self.file, wal, mode)?,
            None => CheckpointReport::empty(),
        };
        self.wal_index.clear();
        self.cache = PageCache::new(self.cache.capacity())?;
        self.snapshot = None;
        Ok(report)
    }

    /// Starts a read transaction. A read can be upgraded to a write while idle
    /// readers are still pinned, because upgrading does not evict any page.
    pub fn begin_read(&mut self) -> Result<(), PagerError> {
        match self.mode {
            TxMode::Idle => {
                self.mode = TxMode::Read;
                Ok(())
            }
            TxMode::Read => Ok(()),
            TxMode::Write => Err(PagerError::TransactionActive),
        }
    }

    /// Captures the clean read snapshot used by [`Pager::rollback`].
    pub fn begin_write(&mut self) -> Result<(), PagerError> {
        match self.mode {
            TxMode::Idle => {
                self.snapshot = Some(self.cache.clone());
                self.mode = TxMode::Write;
                Ok(())
            }
            TxMode::Read => {
                self.snapshot = Some(self.cache.clone());
                self.mode = TxMode::Write;
                Ok(())
            }
            TxMode::Write => Err(PagerError::TransactionActive),
        }
    }

    /// Returns a pinned slot containing `page_no`, loading it on a cache miss.
    ///
    /// When a `.db-wal` file is attached (via [`Pager::open_and_recover`]),
    /// cache misses consult [`WalIndex::lookup`] first and read the latest
    /// committed WAL frame payload if present; otherwise they fall back to the
    /// main `.db` file.
    pub fn read_page(&mut self, page_no: PageNo) -> Result<PageSlotId, PagerError> {
        if self.mode == TxMode::Idle {
            return Err(PagerError::NoTransaction);
        }
        if let Some(id) = self.cache.find(page_no) {
            self.cache.pin(id)?;
            return Ok(id);
        }

        let id = self.cache.victim()?;
        let mut bytes = self.zeroed_page()?;
        if let Some(frame_no) = self.wal_index.lookup(page_no) {
            if let Some(ref wal) = self.wal_file {
                let offset = self.wal_index.frame_page_offset(frame_no)?;
                wal.read_at(offset, &mut bytes)?;
                return self.cache.load(id, page_no, bytes);
            }
        }
        let offset = self.page_offset(page_no)?;
        self.file.read_at(offset, &mut bytes)?;
        self.cache.load(id, page_no, bytes)
    }

    /// Returns a zero-copy borrowed slice to `page_no` in the page cache, loading it
    /// (WAL-first) on a cache miss without leaving a dangling pin.
    ///
    /// Because `&mut self` is borrowed for the lifetime of the returned `&[u8]`, no
    /// eviction or mutation can invalidate the slice while it is live.
    pub fn read_page_ref(&mut self, page_no: PageNo) -> Result<&[u8], PagerError> {
        if self.mode == TxMode::Idle {
            return Err(PagerError::NoTransaction);
        }
        if let Some(id) = self.cache.find(page_no) {
            return self.cache.bytes_ref_lru(id);
        }

        let victim = self.cache.victim()?;
        let mut bytes = self.zeroed_page()?;
        let loaded = if let Some(frame_no) = self.wal_index.lookup(page_no) {
            if let Some(ref wal) = self.wal_file {
                let offset = self.wal_index.frame_page_offset(frame_no)?;
                wal.read_at(offset, &mut bytes)?;
                self.cache.load(victim, page_no, bytes)?
            } else {
                let offset = self.page_offset(page_no)?;
                self.file.read_at(offset, &mut bytes)?;
                self.cache.load(victim, page_no, bytes)?
            }
        } else {
            let offset = self.page_offset(page_no)?;
            self.file.read_at(offset, &mut bytes)?;
            self.cache.load(victim, page_no, bytes)?
        };
        self.cache.unpin(loaded)?;
        self.cache.bytes(loaded)
    }

    /// Returns a zero-copy mutable slice to `page_no` in the page cache, marking the
    /// slot dirty for in-place mutation without leaving a dangling pin.
    ///
    /// Requires an active write transaction ([`TxMode::Write`]). On a cache miss, loads
    /// the current page contents (WAL-first) into the cache before marking dirty.
    pub fn write_page_mut(&mut self, page_no: PageNo) -> Result<&mut [u8], PagerError> {
        if self.mode != TxMode::Write {
            return Err(if self.mode == TxMode::Read {
                PagerError::ReadOnlyTransaction
            } else {
                PagerError::NoTransaction
            });
        }
        let id = match self.cache.find(page_no) {
            Some(id) => id,
            None => {
                let loaded = self.read_page(page_no)?;
                self.cache.unpin(loaded)?;
                loaded
            }
        };
        self.cache.bytes_mut_dirty(id, page_no)
    }

    /// Writes a complete page into a pinned dirty slot without reading or
    /// writing the underlying file.
    pub fn write_page(&mut self, page_no: PageNo, bytes: &[u8]) -> Result<PageSlotId, PagerError> {
        if self.mode != TxMode::Write {
            return Err(if self.mode == TxMode::Read {
                PagerError::ReadOnlyTransaction
            } else {
                PagerError::NoTransaction
            });
        }
        if bytes.len() != self.page_size {
            return Err(PagerError::InvalidPageData);
        }
        let id = match self.cache.find(page_no) {
            Some(id) => id,
            None => {
                let id = self.cache.victim()?;
                let id = self.cache.load(id, page_no, self.zeroed_page()?)?;
                self.cache.unpin(id)?;
                id
            }
        };
        let mut new_bytes = self.zeroed_page()?;
        new_bytes.copy_from_slice(bytes);
        self.cache.write(id, page_no, new_bytes)?;
        Ok(id)
    }

    /// Returns the bytes of a currently occupied arena slot.
    pub fn page_bytes(&self, id: PageSlotId) -> Result<&[u8], PagerError> {
        self.cache.bytes(id)
    }

    /// Releases one pin. Slots remain cached after their last pin is released.
    pub fn unpin(&mut self, id: PageSlotId) -> Result<(), PagerError> {
        self.cache.unpin(id)
    }

    /// Flushes all dirty pages in deterministic page-number order to `wal`, issues a
    /// durability `sync()` barrier, clears dirty flags, and transitions `Write -> Idle`.
    ///
    /// If any WAL write or `sync()` fails, the pager remains in `TxMode::Write` with
    /// all dirty slots and the rollback snapshot intact so the caller may retry or
    /// call [`Pager::rollback`].
    pub fn commit<W: DiskFile>(&mut self, wal: &mut WalWriter<W>) -> Result<(), PagerError> {
        if self.mode != TxMode::Write {
            return Err(if self.mode == TxMode::Read {
                PagerError::ReadOnlyTransaction
            } else {
                PagerError::NoTransaction
            });
        }
        if wal.page_size() != self.page_size {
            return Err(PagerError::InvalidPageSize);
        }

        let dirty = self.cache.dirty_pages();
        if !dirty.is_empty() {
            let page_size_u64 =
                u64::try_from(self.page_size).map_err(|_| PagerError::AddressOverflow)?;
            let file_bytes = self.file.file_size()?;
            let file_pages =
                u32::try_from(file_bytes / page_size_u64).map_err(|_| PagerError::AddressOverflow)?;
            let mut db_size = if file_pages > wal.last_db_size() {
                file_pages
            } else {
                wal.last_db_size()
            };
            let mut i = 0usize;
            while i < dirty.len() {
                let page_no = dirty[i].0.get();
                if page_no > db_size {
                    db_size = page_no;
                }
                i += 1;
            }
            wal.commit_frames(&dirty, db_size)?;
        }

        self.cache.clear_dirty();
        self.snapshot = None;
        self.mode = TxMode::Idle;
        Ok(())
    }

    /// Restores the exact cache captured by `begin_write`, discarding every
    /// dirty page and leaving the underlying file unchanged.
    pub fn rollback(&mut self) -> Result<(), PagerError> {
        match self.mode {
            TxMode::Write => {
                self.cache = self.snapshot.take().ok_or(PagerError::NoTransaction)?;
                self.mode = TxMode::Idle;
                Ok(())
            }
            TxMode::Read => {
                self.mode = TxMode::Idle;
                Ok(())
            }
            TxMode::Idle => Err(PagerError::NoTransaction),
        }
    }

    fn zeroed_page(&self) -> Result<Vec<u8>, PagerError> {
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(self.page_size)
            .map_err(|_| PagerError::CacheFull)?;
        bytes.resize(self.page_size, 0);
        Ok(bytes)
    }

    fn page_offset(&self, page_no: PageNo) -> Result<u64, PagerError> {
        let size = u64::try_from(self.page_size).map_err(|_| PagerError::AddressOverflow)?;
        let index = u64::from(page_no.get() - 1);
        index
            .checked_mul(size)
            .ok_or(PagerError::AddressOverflow)
    }
}
