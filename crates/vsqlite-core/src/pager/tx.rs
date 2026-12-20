use alloc::vec::Vec;

use crate::vfs::DiskFile;
use crate::wal::WalWriter;

use super::{PageCache, PageNo, PageSlotId, PagerError, TxMode};

/// A logical pager with fixed-size pages and rollback-only write transactions.
pub struct Pager<F: DiskFile> {
    file: F,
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
        let page_size_u64 = u64::try_from(page_size).map_err(|_| PagerError::InvalidPageSize)?;
        page_size_u64
            .checked_mul(u32::MAX as u64)
            .ok_or(PagerError::InvalidPageSize)?;
        Ok(Self {
            file,
            cache: PageCache::new(capacity)?,
            snapshot: None,
            page_size,
            mode: TxMode::Idle,
        })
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
    pub fn read_page(&mut self, page_no: PageNo) -> Result<PageSlotId, PagerError> {
        if self.mode == TxMode::Idle {
            return Err(PagerError::NoTransaction);
        }
        if let Some(id) = self.cache.find(page_no) {
            self.cache.pin(id)?;
            return Ok(id);
        }

        let id = self.cache.victim()?;
        let offset = self.page_offset(page_no)?;
        let mut bytes = self.zeroed_page()?;
        self.file.read_at(offset, &mut bytes)?;
        self.cache.load(id, page_no, bytes)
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
