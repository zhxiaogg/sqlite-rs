//! Physical page IDs, checked page-count conversions, page ownership partitioning,
//! and Phase 1 [`Pager`] integration for the B-tree allocator.

use alloc::collections::BTreeSet;
use alloc::vec;
use alloc::vec::Vec;

use crate::header::{is_valid_page_size, MIN_USABLE_PAGE_SIZE};
use crate::pager::{PageNo, Pager};
use crate::vfs::DiskFile;
use crate::Error;

/// One-based physical database page identifier, aliasing [`PageNo`].
pub type PageId = PageNo;

/// Converts a raw 1-based `u32` into a [`PageId`], rejecting page `0`.
pub fn page_id(raw: u32) -> Result<PageId, Error> {
    PageNo::new(raw).map_err(|_| Error::Corrupt)
}

/// Returns `true` iff `page` lies within the allocated database range `1..=page_count`.
pub fn is_in_range(page: PageId, page_count: u32) -> bool {
    let raw = page.get();
    raw >= 1 && raw <= page_count
}

/// Computes the next 1-based [`PageId`] (`page_count + 1`) when extending the database,
/// rejecting `u32::MAX` overflow with `Err(Error::Corrupt)`.
pub fn checked_next_page_id(page_count: u32) -> Result<PageId, Error> {
    let next = page_count.checked_add(1).ok_or(Error::Corrupt)?;
    page_id(next)
}

/// Converts a database file length in bytes into a checked 1-based page count.
///
/// Rejects invalid SQLite3 page sizes, non-multiple file lengths, and page counts
/// exceeding `u32::MAX`.
pub fn page_count_from_bytes(file_len: u64, page_size: u32) -> Result<u32, Error> {
    if !is_valid_page_size(page_size) {
        return Err(Error::Corrupt);
    }
    let ps = u64::from(page_size);
    if !file_len.is_multiple_of(ps) {
        return Err(Error::Corrupt);
    }
    u32::try_from(file_len / ps).map_err(|_| Error::Corrupt)
}

/// Computes the checked byte offset `(page - 1) * page_size` for a 1-based [`PageId`].
pub fn page_byte_offset(page: PageId, page_size: u32) -> Result<u64, Error> {
    if !is_valid_page_size(page_size) {
        return Err(Error::Corrupt);
    }
    u64::from(page.get() - 1)
        .checked_mul(u64::from(page_size))
        .ok_or(Error::Corrupt)
}

/// Computes the usable page size `page_size - reserved_space` and validates SQLite3 bounds.
pub fn usable_page_size(page_size: u32, reserved_space: u8) -> Result<usize, Error> {
    if !is_valid_page_size(page_size) {
        return Err(Error::Corrupt);
    }
    let usable = page_size
        .checked_sub(u32::from(reserved_space))
        .ok_or(Error::Corrupt)?;
    if usable < MIN_USABLE_PAGE_SIZE {
        return Err(Error::Corrupt);
    }
    usize::try_from(usable).map_err(|_| Error::Corrupt)
}

/// Disjoint ownership classification for every 1-based physical page ID.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PageOwnership {
    /// Live / reserved page in `1..=page_count` (e.g., page 1, B-tree, overflow).
    Reserved,
    /// Freelist trunk or leaf page in `1..=page_count`.
    Free,
    /// Unallocated page strictly beyond `page_count`.
    Fresh,
}

/// Exact disjoint partition of `1..=page_count` into `reserved` (live) and `free` pages,
/// with all pages `> page_count` classified as `Fresh`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PageOwnershipMap {
    page_count: u32,
    reserved: BTreeSet<u32>,
    free: BTreeSet<u32>,
}

impl PageOwnershipMap {
    /// Constructs a [`PageOwnershipMap`] after verifying the full ownership invariant:
    /// - all `reserved` and `free` IDs lie in `1..=page_count`,
    /// - `reserved` and `free` are disjoint, and
    /// - `reserved ∪ free = 1..=page_count`.
    pub fn new(
        page_count: u32,
        reserved: BTreeSet<u32>,
        free: BTreeSet<u32>,
    ) -> Result<Self, Error> {
        for &p in &reserved {
            if p == 0 || p > page_count || free.contains(&p) {
                return Err(Error::Corrupt);
            }
        }
        for &p in &free {
            if p == 0 || p > page_count {
                return Err(Error::Corrupt);
            }
        }
        let total = reserved
            .len()
            .checked_add(free.len())
            .ok_or(Error::Corrupt)?;
        if total != page_count as usize {
            return Err(Error::Corrupt);
        }
        Ok(Self {
            page_count,
            reserved,
            free,
        })
    }

    /// Constructs a [`PageOwnershipMap`] from `page_count` and the validated `free` set,
    /// assigning every remaining page in `1..=page_count` to `reserved`.
    pub fn from_free(page_count: u32, free: BTreeSet<u32>) -> Result<Self, Error> {
        for &p in &free {
            if p == 0 || p > page_count {
                return Err(Error::Corrupt);
            }
        }
        let mut reserved = BTreeSet::new();
        let mut p = 1u32;
        while p <= page_count {
            if !free.contains(&p) {
                reserved.insert(p);
            }
            if p == u32::MAX {
                break;
            }
            p += 1;
        }
        Ok(Self {
            page_count,
            reserved,
            free,
        })
    }

    /// Returns the total allocated database size in pages (`1..=page_count`).
    pub fn page_count(&self) -> u32 {
        self.page_count
    }

    /// Returns the set of live/reserved page IDs.
    pub fn reserved(&self) -> &BTreeSet<u32> {
        &self.reserved
    }

    /// Returns the set of freelist (trunk + leaf) page IDs.
    pub fn free(&self) -> &BTreeSet<u32> {
        &self.free
    }

    /// Classifies `page` into [`PageOwnership::Reserved`], [`PageOwnership::Free`],
    /// or [`PageOwnership::Fresh`].
    pub fn classify(&self, page: PageId) -> PageOwnership {
        let raw = page.get();
        if raw > self.page_count {
            PageOwnership::Fresh
        } else if self.free.contains(&raw) {
            PageOwnership::Free
        } else {
            PageOwnership::Reserved
        }
    }

    /// Returns `true` iff `page` is currently reserved/live.
    pub fn is_reserved(&self, page: PageId) -> bool {
        self.reserved.contains(&page.get())
    }

    /// Returns `true` iff `page` is currently on the freelist.
    pub fn is_free(&self, page: PageId) -> bool {
        self.free.contains(&page.get())
    }

    /// Returns `true` iff `page` is unallocated (`> page_count`).
    pub fn is_fresh(&self, page: PageId) -> bool {
        page.get() > self.page_count
    }

    /// Moves `page` from `free` to `reserved`, rejecting double allocation or unknown pages.
    pub fn mark_allocated_from_free(&mut self, page: PageId) -> Result<(), Error> {
        let raw = page.get();
        if raw > self.page_count || !self.free.remove(&raw) {
            return Err(Error::Corrupt);
        }
        if !self.reserved.insert(raw) {
            return Err(Error::Corrupt);
        }
        Ok(())
    }

    /// Extends `page_count` by 1 and marks the newly created page as `reserved`.
    pub fn mark_allocated_fresh(&mut self) -> Result<PageId, Error> {
        let next = checked_next_page_id(self.page_count)?;
        self.page_count = next.get();
        self.reserved.insert(next.get());
        Ok(next)
    }

    /// Moves `page` from `reserved` to `free`, rejecting double free or out-of-range pages.
    pub fn mark_freed(&mut self, page: PageId) -> Result<(), Error> {
        let raw = page.get();
        if raw > self.page_count || !self.reserved.remove(&raw) {
            return Err(Error::Corrupt);
        }
        if !self.free.insert(raw) {
            return Err(Error::Corrupt);
        }
        Ok(())
    }

    /// Re-verifies the full ownership invariant.
    pub fn check_invariant(&self) -> bool {
        if self.reserved.len().checked_add(self.free.len()) != Some(self.page_count as usize) {
            return false;
        }
        for &p in &self.reserved {
            if p == 0 || p > self.page_count || self.free.contains(&p) {
                return false;
            }
        }
        for &p in &self.free {
            if p == 0 || p > self.page_count {
                return false;
            }
        }
        true
    }
}

/// Adapter bridging the Phase 1 [`Pager`] to the B-tree freelist allocator traits.
///
/// Reads and writes go through the pager's arena cache inside an active transaction,
/// so [`Pager::rollback`] automatically reverts any uncommitted freelist mutations.
pub struct PagerPageStore<'a, F: DiskFile> {
    pager: &'a mut Pager<F>,
    page_count: u32,
    usable_size: usize,
}

impl<'a, F: DiskFile> PagerPageStore<'a, F> {
    /// Wraps `pager` with its logical `page_count` and `usable_size`.
    pub fn new(pager: &'a mut Pager<F>, page_count: u32, usable_size: usize) -> Result<Self, Error> {
        let ps = u32::try_from(pager.page_size()).map_err(|_| Error::Corrupt)?;
        if !is_valid_page_size(ps)
            || usable_size < MIN_USABLE_PAGE_SIZE as usize
            || usable_size > pager.page_size()
        {
            return Err(Error::Corrupt);
        }
        Ok(Self {
            pager,
            page_count,
            usable_size,
        })
    }

    /// Returns the logical database size in pages tracked by this store.
    pub fn page_count(&self) -> u32 {
        self.page_count
    }

    /// Returns the usable bytes per page.
    pub fn usable_size(&self) -> usize {
        self.usable_size
    }

    /// Borrows the underlying [`Pager`].
    pub fn pager(&self) -> &Pager<F> {
        self.pager
    }

    /// Mutably borrows the underlying [`Pager`].
    pub fn pager_mut(&mut self) -> &mut Pager<F> {
        self.pager
    }

    /// Reads the full `page_size` bytes of `page` through the WAL-first pager
    /// and immediately unpins the slot.
    pub fn read_full_page(&mut self, page: PageId) -> Result<Vec<u8>, Error> {
        if !is_in_range(page, self.page_count) {
            return Err(Error::Corrupt);
        }
        let slot = self.pager.read_page(page).map_err(|_| Error::Corrupt)?;
        let res = match self.pager.page_bytes(slot) {
            Ok(bytes) if bytes.len() == self.pager.page_size() => Ok(bytes.to_vec()),
            _ => Err(Error::Corrupt),
        };
        let _ = self.pager.unpin(slot);
        res
    }

    /// Borrows the full `page_size` bytes of `page` directly from the WAL-first pager
    /// cache with zero copying.
    pub fn read_full_page_ref(&mut self, page: PageId) -> Result<&[u8], Error> {
        if !is_in_range(page, self.page_count) {
            return Err(Error::Corrupt);
        }
        let expected = self.pager.page_size();
        let bytes = self.pager.read_page_ref(page).map_err(|_| Error::Corrupt)?;
        if bytes.len() != expected {
            return Err(Error::Corrupt);
        }
        Ok(bytes)
    }

    /// Mutably borrows the full `page_size` bytes of `page` directly from the pager
    /// cache, marking it dirty for in-place mutation.
    pub fn write_full_page_mut(&mut self, page: PageId) -> Result<&mut [u8], Error> {
        if !is_in_range(page, self.page_count) {
            return Err(Error::Corrupt);
        }
        let expected = self.pager.page_size();
        let bytes = self
            .pager
            .write_page_mut(page)
            .map_err(|_| Error::Corrupt)?;
        if bytes.len() != expected {
            return Err(Error::Corrupt);
        }
        Ok(bytes)
    }

    /// Reads the usable prefix of `page` through the pager and immediately unpins the slot.
    pub fn read_usable(&mut self, page: PageId) -> Result<Vec<u8>, Error> {
        if !is_in_range(page, self.page_count) {
            return Err(Error::Corrupt);
        }
        let slot = self.pager.read_page(page).map_err(|_| Error::Corrupt)?;
        let res = match self.pager.page_bytes(slot) {
            Ok(bytes) if bytes.len() >= self.usable_size => Ok(bytes[..self.usable_size].to_vec()),
            _ => Err(Error::Corrupt),
        };
        let _ = self.pager.unpin(slot);
        res
    }

    /// Writes `data` (exact length `usable_size`, zero-padded to `page_size`) into the pager
    /// and immediately unpins the dirty slot.
    pub fn write_usable(&mut self, page: PageId, data: &[u8]) -> Result<(), Error> {
        if !is_in_range(page, self.page_count) || data.len() != self.usable_size {
            return Err(Error::Corrupt);
        }
        let mut full = vec![0u8; self.pager.page_size()];
        full[..self.usable_size].copy_from_slice(data);
        let slot = self
            .pager
            .write_page(page, &full)
            .map_err(|_| Error::Corrupt)?;
        self.pager.unpin(slot).map_err(|_| Error::Corrupt)
    }

    /// Writes a full `page_size`-byte buffer to `page` through the pager and immediately
    /// unpins the dirty slot.
    pub fn write_full_page(&mut self, page: PageId, data: &[u8]) -> Result<(), Error> {
        if !is_in_range(page, self.page_count) || data.len() != self.pager.page_size() {
            return Err(Error::Corrupt);
        }
        let slot = self
            .pager
            .write_page(page, data)
            .map_err(|_| Error::Corrupt)?;
        self.pager.unpin(slot).map_err(|_| Error::Corrupt)
    }

    /// Allocates a new zeroed page at `page_count + 1` in the pager's dirty cache.
    pub fn extend_zero_page(&mut self) -> Result<PageId, Error> {
        let next = checked_next_page_id(self.page_count)?;
        let full = vec![0u8; self.pager.page_size()];
        let slot = self
            .pager
            .write_page(next, &full)
            .map_err(|_| Error::Corrupt)?;
        self.pager.unpin(slot).map_err(|_| Error::Corrupt)?;
        self.page_count = next.get();
        Ok(next)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn page_id_and_count_conversions() {
        assert_eq!(page_id(0), Err(Error::Corrupt));
        assert_eq!(page_id(1).unwrap().get(), 1);
        assert_eq!(checked_next_page_id(0).unwrap().get(), 1);
        assert_eq!(checked_next_page_id(u32::MAX), Err(Error::Corrupt));
        assert_eq!(page_count_from_bytes(4096 * 5, 4096), Ok(5));
        assert_eq!(page_count_from_bytes(4097, 4096), Err(Error::Corrupt));
        assert_eq!(page_count_from_bytes(4096, 500), Err(Error::Corrupt));
        assert_eq!(page_byte_offset(page_id(3).unwrap(), 4096), Ok(8192));
        assert_eq!(usable_page_size(4096, 16), Ok(4080));
        assert_eq!(usable_page_size(512, 33), Err(Error::Corrupt));
    }

    #[test]
    fn ownership_map_transitions_preserve_invariant() {
        let mut free = BTreeSet::new();
        free.insert(2);
        free.insert(4);
        let mut map = PageOwnershipMap::from_free(4, free).unwrap();
        assert!(map.check_invariant());
        assert_eq!(map.classify(page_id(1).unwrap()), PageOwnership::Reserved);
        assert_eq!(map.classify(page_id(2).unwrap()), PageOwnership::Free);
        assert_eq!(map.classify(page_id(5).unwrap()), PageOwnership::Fresh);

        // Allocate from free
        map.mark_allocated_from_free(page_id(2).unwrap()).unwrap();
        assert!(map.check_invariant());
        assert!(map.is_reserved(page_id(2).unwrap()));
        // Double allocation rejected
        assert_eq!(
            map.mark_allocated_from_free(page_id(2).unwrap()),
            Err(Error::Corrupt)
        );

        // Allocate fresh
        let p5 = map.mark_allocated_fresh().unwrap();
        assert_eq!(p5.get(), 5);
        assert!(map.check_invariant());
        assert!(map.is_reserved(p5));

        // Free reserved page
        map.mark_freed(p5).unwrap();
        assert!(map.check_invariant());
        assert!(map.is_free(p5));
        // Double free rejected
        assert_eq!(map.mark_freed(p5), Err(Error::Corrupt));
    }
}
