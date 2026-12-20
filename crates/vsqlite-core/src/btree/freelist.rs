//! SQLite3 freelist trunk/leaf validator and page allocator (SQLite File Format §1.5).
//!
//! Provides total, fuel-bounded, cycle- and alias-rejecting freelist validation as well
//! as O(1) leaf/trunk page allocation, fresh-page extension, and page return.

use alloc::collections::BTreeSet;
use alloc::vec;
use alloc::vec::Vec;

use crate::btree::arena::{
    checked_next_page_id, is_in_range, page_id, PageId, PagerPageStore,
};
use crate::btree::cell::MAX_PAGE_SIZE;
use crate::btree::overflow::{
    OverflowPageReader, OverflowPageWriter, PageSliceStore, VecPageStore,
};
use crate::header::MIN_USABLE_PAGE_SIZE;
use crate::vfs::DiskFile;
use crate::Error;

/// Size in bytes of a freelist trunk page header (`4B next_trunk + 4B leaf_count`).
pub const FREELIST_TRUNK_HEADER_SIZE: usize = 8;

/// Size in bytes of each big-endian 4-byte leaf page ID entry on a trunk page.
pub const FREELIST_ENTRY_SIZE: usize = 4;

fn read_u32_be(input: &[u8], offset: usize) -> Result<u32, Error> {
    let end = offset.checked_add(4).ok_or(Error::Corrupt)?;
    let slice = input.get(offset..end).ok_or(Error::Corrupt)?;
    Ok(((slice[0] as u32) << 24)
        | ((slice[1] as u32) << 16)
        | ((slice[2] as u32) << 8)
        | (slice[3] as u32))
}

fn write_u32_be(out: &mut [u8], offset: usize, value: u32) -> Result<(), Error> {
    let end = offset.checked_add(4).ok_or(Error::Corrupt)?;
    let slice = out.get_mut(offset..end).ok_or(Error::Corrupt)?;
    slice[0] = (value >> 24) as u8;
    slice[1] = ((value >> 16) & 0xff) as u8;
    slice[2] = ((value >> 8) & 0xff) as u8;
    slice[3] = (value & 0xff) as u8;
    Ok(())
}

/// Returns the maximum number of leaf page IDs that fit on a single freelist trunk page:
/// `(usable_size - 8) / 4`.
///
/// Rejects `usable_size` outside SQLite3's valid range `[480, 65536]`.
pub fn freelist_max_leaves(usable_size: usize) -> Result<u32, Error> {
    if usable_size < MIN_USABLE_PAGE_SIZE as usize || usable_size > MAX_PAGE_SIZE {
        return Err(Error::Corrupt);
    }
    let cap = (usable_size - FREELIST_TRUNK_HEADER_SIZE) / FREELIST_ENTRY_SIZE;
    u32::try_from(cap).map_err(|_| Error::Corrupt)
}

/// Default traversal fuel for [`validate_freelist`]: at most `page_count` distinct trunk pages.
pub fn default_freelist_fuel(page_count: u32) -> u32 {
    page_count
}

/// Decodes a freelist trunk page buffer into `(next_trunk, leaf_page_ids)`.
///
/// Rejects invalid `usable_size`, truncated buffers, and `leaf_count > (usable_size - 8) / 4`.
pub fn decode_trunk_page(bytes: &[u8], usable_size: usize) -> Result<(u32, Vec<u32>), Error> {
    let max_leaves = freelist_max_leaves(usable_size)?;
    if bytes.len() < usable_size {
        return Err(Error::Corrupt);
    }
    let next_trunk = read_u32_be(bytes, 0)?;
    let leaf_count = read_u32_be(bytes, 4)?;
    if leaf_count > max_leaves {
        return Err(Error::Corrupt);
    }
    let leaf_count_usize = usize::try_from(leaf_count).map_err(|_| Error::Corrupt)?;
    let mut leaves = Vec::with_capacity(leaf_count_usize);
    let mut i = 0usize;
    while i < leaf_count_usize {
        let offset = FREELIST_TRUNK_HEADER_SIZE + i * FREELIST_ENTRY_SIZE;
        leaves.push(read_u32_be(bytes, offset)?);
        i += 1;
    }
    Ok((next_trunk, leaves))
}

/// Encodes a freelist trunk page (`next_trunk`, `leaves.len()`, and leaf page IDs)
/// into a zero-padded buffer of length `usable_size`.
pub fn encode_trunk_page(
    usable_size: usize,
    next_trunk: u32,
    leaves: &[u32],
) -> Result<Vec<u8>, Error> {
    let max_leaves = freelist_max_leaves(usable_size)? as usize;
    if leaves.len() > max_leaves {
        return Err(Error::Corrupt);
    }
    let leaf_count_u32 = u32::try_from(leaves.len()).map_err(|_| Error::Corrupt)?;
    let mut buf = vec![0u8; usable_size];
    write_u32_be(&mut buf, 0, next_trunk)?;
    write_u32_be(&mut buf, 4, leaf_count_u32)?;
    let mut i = 0usize;
    while i < leaves.len() {
        let offset = FREELIST_TRUNK_HEADER_SIZE + i * FREELIST_ENTRY_SIZE;
        write_u32_be(&mut buf, offset, leaves[i])?;
        i += 1;
    }
    Ok(buf)
}

/// Read-only page source for freelist validation.
pub trait FreelistPageReader {
    /// Total allocated database size in 1-based pages (`1..=page_count()`).
    fn page_count(&self) -> u32;

    /// Usable bytes per page (`page_size - reserved_space`), in `[480, 65536]`.
    fn usable_size(&self) -> usize;

    /// Reads the usable prefix (`usable_size()` bytes) of 1-based `page`.
    fn read_page_bytes(&mut self, page: PageId) -> Result<Vec<u8>, Error>;
}

/// Writable and extensible page store for [`alloc_page`] and [`free_page`].
pub trait FreelistPageStore: FreelistPageReader {
    /// Writes `data` (exact length `usable_size()`) to 1-based `page`.
    fn write_page_bytes(&mut self, page: PageId, data: &[u8]) -> Result<(), Error>;

    /// Extends the database by one zero-initialized page and returns its new 1-based [`PageId`].
    fn extend_page(&mut self) -> Result<PageId, Error>;
}

impl FreelistPageReader for PageSliceStore<'_> {
    fn page_count(&self) -> u32 {
        OverflowPageReader::page_count(self)
    }

    fn usable_size(&self) -> usize {
        OverflowPageReader::usable_size(self)
    }

    fn read_page_bytes(&mut self, page: PageId) -> Result<Vec<u8>, Error> {
        OverflowPageReader::read_page(self, page.get())
            .map(|s| s.to_vec())
            .ok_or(Error::Corrupt)
    }
}

impl FreelistPageReader for VecPageStore {
    fn page_count(&self) -> u32 {
        OverflowPageReader::page_count(self)
    }

    fn usable_size(&self) -> usize {
        OverflowPageReader::usable_size(self)
    }

    fn read_page_bytes(&mut self, page: PageId) -> Result<Vec<u8>, Error> {
        OverflowPageReader::read_page(self, page.get())
            .map(|s| s.to_vec())
            .ok_or(Error::Corrupt)
    }
}

impl FreelistPageStore for VecPageStore {
    fn write_page_bytes(&mut self, page: PageId, data: &[u8]) -> Result<(), Error> {
        OverflowPageWriter::write_page(self, page.get(), data)
    }

    fn extend_page(&mut self) -> Result<PageId, Error> {
        self.push_zero_page()
    }
}

impl<F: DiskFile> FreelistPageReader for PagerPageStore<'_, F> {
    fn page_count(&self) -> u32 {
        PagerPageStore::page_count(self)
    }

    fn usable_size(&self) -> usize {
        PagerPageStore::usable_size(self)
    }

    fn read_page_bytes(&mut self, page: PageId) -> Result<Vec<u8>, Error> {
        self.read_usable(page)
    }
}

impl<F: DiskFile> FreelistPageStore for PagerPageStore<'_, F> {
    fn write_page_bytes(&mut self, page: PageId, data: &[u8]) -> Result<(), Error> {
        self.write_usable(page, data)
    }

    fn extend_page(&mut self) -> Result<PageId, Error> {
        self.extend_zero_page()
    }
}

/// Validated representation of a single freelist trunk page and its leaves.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FreelistTrunk {
    /// 1-based physical page ID of this trunk page.
    pub page: PageId,
    /// Next trunk page in the freelist chain, or `None` if this is the tail trunk.
    pub next_trunk: Option<PageId>,
    /// Validated 1-based leaf page IDs stored on this trunk page.
    pub leaves: Vec<PageId>,
}

/// Output of [`validate_freelist`]: ordered trunk chain plus the deduplicated set of all
/// free pages (trunks and leaves).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedFreelist {
    /// Ordered sequence of validated trunk pages from `first_trunk` to tail (`next = 0`).
    pub trunks: Vec<FreelistTrunk>,
    /// Exact set of all free pages (every trunk page and every leaf page).
    pub all_free: BTreeSet<u32>,
    /// Total count of free pages (`all_free.len() as u32 == expected_total`).
    pub total_free: u32,
}

/// Mutable freelist metadata mirroring the SQLite3 database header fields
/// (`first_freelist_trunk_page`, `total_freelist_pages`, `database_size_pages`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FreelistState {
    /// First freelist trunk page (`0` when the freelist is empty).
    pub first_trunk: u32,
    /// Total number of pages currently on the freelist (trunks + leaves).
    pub total_free: u32,
    /// Current allocated database size in pages (`1..=page_count`).
    pub page_count: u32,
}

impl FreelistState {
    /// Creates a new [`FreelistState`].
    pub const fn new(first_trunk: u32, total_free: u32, page_count: u32) -> Self {
        Self {
            first_trunk,
            total_free,
            page_count,
        }
    }
}

/// Origin of a page returned by [`alloc_page`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AllocSource {
    /// Popped from the leaf array of the current first trunk page.
    Leaf,
    /// Popped the empty first trunk page itself and advanced `first_trunk`.
    Trunk,
    /// Extended the database with a newly allocated page (`old_page_count + 1`).
    Fresh,
}

/// Result of a successful [`alloc_page`] call.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AllocOutcome {
    /// Allocated 1-based physical page ID.
    pub page: PageId,
    /// Where the page was obtained from.
    pub source: AllocSource,
}

/// Result of a successful [`free_page`] call.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FreeOutcome {
    /// Appended the freed page as a leaf on the existing `trunk` page.
    AppendedLeaf { trunk: PageId },
    /// Turned the freed page into the new `first_trunk` pointing to the previous head.
    NewTrunk,
}

/// Total, fuel-bounded validator for a SQLite3 freelist trunk/leaf structure.
///
/// Verifies:
/// - `usable_size` is in `[480, 65536]`,
/// - trunk chain terminates at `0` within `fuel` steps (rejecting cycles),
/// - every trunk and leaf page ID is in `1..=page_count` (rejecting page 0 and OOB IDs),
/// - every trunk's `leaf_count <= (usable_size - 8) / 4`,
/// - no duplicate trunks, no duplicate leaves, and no trunk/leaf aliasing,
/// - no trunk or leaf aliases any page in `reserved`, and
/// - total count of free pages (trunks + leaves) equals `expected_total`.
pub fn validate_freelist<R: FreelistPageReader>(
    reader: &mut R,
    first_trunk: u32,
    expected_total: u32,
    reserved: &BTreeSet<u32>,
    fuel: u32,
) -> Result<ValidatedFreelist, Error> {
    let usable_size = reader.usable_size();
    let _ = freelist_max_leaves(usable_size)?;
    let page_count = reader.page_count();

    let mut trunks = Vec::new();
    let mut seen = BTreeSet::new();
    let mut cur = first_trunk;
    let mut remaining_fuel = fuel;

    while cur != 0 {
        if remaining_fuel == 0 {
            return Err(Error::Corrupt);
        }
        remaining_fuel -= 1;

        let trunk_id = page_id(cur)?;
        if !is_in_range(trunk_id, page_count)
            || reserved.contains(&cur)
            || !seen.insert(cur)
        {
            return Err(Error::Corrupt);
        }

        let bytes = reader.read_page_bytes(trunk_id)?;
        let (next_raw, raw_leaves) = decode_trunk_page(&bytes, usable_size)?;
        let next_trunk = if next_raw == 0 {
            None
        } else {
            let next_id = page_id(next_raw)?;
            if !is_in_range(next_id, page_count) {
                return Err(Error::Corrupt);
            }
            Some(next_id)
        };

        let mut leaves = Vec::with_capacity(raw_leaves.len());
        let mut i = 0usize;
        while i < raw_leaves.len() {
            let leaf_raw = raw_leaves[i];
            let leaf_id = page_id(leaf_raw)?;
            if !is_in_range(leaf_id, page_count)
                || reserved.contains(&leaf_raw)
                || !seen.insert(leaf_raw)
            {
                return Err(Error::Corrupt);
            }
            leaves.push(leaf_id);
            i += 1;
        }

        trunks.push(FreelistTrunk {
            page: trunk_id,
            next_trunk,
            leaves,
        });
        cur = next_raw;
    }

    let total_free = u32::try_from(seen.len()).map_err(|_| Error::Corrupt)?;
    if total_free != expected_total {
        return Err(Error::Corrupt);
    }

    Ok(ValidatedFreelist {
        trunks,
        all_free: seen,
        total_free,
    })
}

/// Allocates one page from the freelist (preferring a leaf on `first_trunk`, then popping
/// an empty trunk page itself), or extends the database with a fresh page when the freelist
/// is empty.
///
/// On `Err(Error::Corrupt)`, `state` is left unchanged.
pub fn alloc_page<S: FreelistPageStore>(
    store: &mut S,
    state: &mut FreelistState,
) -> Result<AllocOutcome, Error> {
    let usable_size = store.usable_size();
    let max_leaves = freelist_max_leaves(usable_size)?;
    if store.page_count() != state.page_count {
        return Err(Error::Corrupt);
    }

    if state.first_trunk == 0 {
        if state.total_free != 0 {
            return Err(Error::Corrupt);
        }
        let expected_next = checked_next_page_id(state.page_count)?;
        let allocated = store.extend_page()?;
        if allocated != expected_next || store.page_count() != expected_next.get() {
            return Err(Error::Corrupt);
        }
        state.page_count = allocated.get();
        return Ok(AllocOutcome {
            page: allocated,
            source: AllocSource::Fresh,
        });
    }

    if state.total_free == 0 {
        return Err(Error::Corrupt);
    }
    let trunk_id = page_id(state.first_trunk)?;
    if !is_in_range(trunk_id, state.page_count) {
        return Err(Error::Corrupt);
    }

    let mut bytes = store.read_page_bytes(trunk_id)?;
    if bytes.len() < usable_size {
        return Err(Error::Corrupt);
    }
    let next_trunk = read_u32_be(&bytes, 0)?;
    let leaf_count = read_u32_be(&bytes, 4)?;
    if leaf_count > max_leaves || next_trunk > state.page_count || next_trunk == trunk_id.get() {
        return Err(Error::Corrupt);
    }

    if leaf_count > 0 {
        let new_count = leaf_count - 1;
        let last_offset = FREELIST_TRUNK_HEADER_SIZE
            + usize::try_from(new_count).map_err(|_| Error::Corrupt)? * FREELIST_ENTRY_SIZE;
        let leaf_raw = read_u32_be(&bytes, last_offset)?;
        let leaf_id = page_id(leaf_raw)?;
        if !is_in_range(leaf_id, state.page_count) || leaf_raw == trunk_id.get() {
            return Err(Error::Corrupt);
        }
        write_u32_be(&mut bytes, 4, new_count)?;
        write_u32_be(&mut bytes, last_offset, 0)?;
        store.write_page_bytes(trunk_id, &bytes[..usable_size])?;
        state.total_free -= 1;
        Ok(AllocOutcome {
            page: leaf_id,
            source: AllocSource::Leaf,
        })
    } else {
        let new_total = state.total_free - 1;
        if (next_trunk == 0 && new_total != 0) || (next_trunk != 0 && new_total == 0) {
            return Err(Error::Corrupt);
        }
        state.first_trunk = next_trunk;
        state.total_free = new_total;
        Ok(AllocOutcome {
            page: trunk_id,
            source: AllocSource::Trunk,
        })
    }
}

/// Returns a live/reserved page (`page >= 2 && page <= page_count`) to the freelist.
///
/// If a current trunk exists and has room (`leaf_count < max_leaves`), appends `page` as
/// a leaf on `first_trunk`. Otherwise, turns `page` into the new `first_trunk` pointing to
/// the previous `first_trunk`.
///
/// Page 1 (which holds the 100-byte SQLite3 database header) cannot be freed.
/// On `Err(Error::Corrupt)`, `state` is left unchanged.
pub fn free_page<S: FreelistPageStore>(
    store: &mut S,
    state: &mut FreelistState,
    page: PageId,
) -> Result<FreeOutcome, Error> {
    let usable_size = store.usable_size();
    let max_leaves = freelist_max_leaves(usable_size)?;
    if store.page_count() != state.page_count {
        return Err(Error::Corrupt);
    }
    if page.get() <= 1 || !is_in_range(page, state.page_count) {
        return Err(Error::Corrupt);
    }
    if state.total_free >= state.page_count {
        return Err(Error::Corrupt);
    }

    if state.first_trunk == 0 {
        if state.total_free != 0 {
            return Err(Error::Corrupt);
        }
        let trunk_buf = encode_trunk_page(usable_size, 0, &[])?;
        store.write_page_bytes(page, &trunk_buf)?;
        state.first_trunk = page.get();
        state.total_free = 1;
        return Ok(FreeOutcome::NewTrunk);
    }

    if state.total_free == 0 || page.get() == state.first_trunk {
        return Err(Error::Corrupt);
    }
    let trunk_id = page_id(state.first_trunk)?;
    if !is_in_range(trunk_id, state.page_count) {
        return Err(Error::Corrupt);
    }

    let mut bytes = store.read_page_bytes(trunk_id)?;
    if bytes.len() < usable_size {
        return Err(Error::Corrupt);
    }
    let leaf_count = read_u32_be(&bytes, 4)?;
    if leaf_count > max_leaves {
        return Err(Error::Corrupt);
    }

    if leaf_count < max_leaves {
        let slot_offset = FREELIST_TRUNK_HEADER_SIZE
            + usize::try_from(leaf_count).map_err(|_| Error::Corrupt)? * FREELIST_ENTRY_SIZE;
        write_u32_be(&mut bytes, slot_offset, page.get())?;
        write_u32_be(&mut bytes, 4, leaf_count + 1)?;
        store.write_page_bytes(trunk_id, &bytes[..usable_size])?;
        state.total_free += 1;
        Ok(FreeOutcome::AppendedLeaf { trunk: trunk_id })
    } else {
        let trunk_buf = encode_trunk_page(usable_size, state.first_trunk, &[])?;
        store.write_page_bytes(page, &trunk_buf)?;
        state.first_trunk = page.get();
        state.total_free += 1;
        Ok(FreeOutcome::NewTrunk)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn max_leaves_bounds() {
        assert_eq!(freelist_max_leaves(479), Err(Error::Corrupt));
        assert_eq!(freelist_max_leaves(480), Ok(118));
        assert_eq!(freelist_max_leaves(4096), Ok(1022));
        assert_eq!(freelist_max_leaves(65536), Ok(16382));
        assert_eq!(freelist_max_leaves(65537), Err(Error::Corrupt));
    }

    #[test]
    fn validate_empty_and_multi_trunk_freelist() {
        let mut store = VecPageStore::new(6, 512).unwrap();
        let mut reserved = BTreeSet::new();
        reserved.insert(1);

        // Empty freelist
        let empty = validate_freelist(&mut store, 0, 0, &reserved, 6).unwrap();
        assert!(empty.trunks.is_empty());
        assert!(empty.all_free.is_empty());

        // Mismatched expected total on empty freelist
        assert_eq!(
            validate_freelist(&mut store, 0, 1, &reserved, 6),
            Err(Error::Corrupt)
        );

        // Trunk 2 -> [3, 4], next = 5; Trunk 5 -> [6], next = 0
        let t2 = encode_trunk_page(512, 5, &[3, 4]).unwrap();
        let t5 = encode_trunk_page(512, 0, &[6]).unwrap();
        store.write_page_bytes(page_id(2).unwrap(), &t2).unwrap();
        store.write_page_bytes(page_id(5).unwrap(), &t5).unwrap();

        let valid = validate_freelist(&mut store, 2, 5, &reserved, 6).unwrap();
        assert_eq!(valid.trunks.len(), 2);
        assert_eq!(valid.total_free, 5);
        assert_eq!(
            valid.all_free.into_iter().collect::<Vec<_>>(),
            vec![2, 3, 4, 5, 6]
        );
    }

    #[test]
    fn rejects_cycle_duplicate_and_reserved_aliasing() {
        let mut store = VecPageStore::new(5, 512).unwrap();
        let mut reserved = BTreeSet::new();
        reserved.insert(1);

        // Cycle: trunk 2 -> trunk 3 -> trunk 2
        store
            .write_page_bytes(page_id(2).unwrap(), &encode_trunk_page(512, 3, &[]).unwrap())
            .unwrap();
        store
            .write_page_bytes(page_id(3).unwrap(), &encode_trunk_page(512, 2, &[]).unwrap())
            .unwrap();
        assert_eq!(
            validate_freelist(&mut store, 2, 2, &reserved, 5),
            Err(Error::Corrupt)
        );

        // Duplicate leaf: trunk 2 -> [4, 4]
        store
            .write_page_bytes(
                page_id(2).unwrap(),
                &encode_trunk_page(512, 0, &[4, 4]).unwrap(),
            )
            .unwrap();
        assert_eq!(
            validate_freelist(&mut store, 2, 3, &reserved, 5),
            Err(Error::Corrupt)
        );

        // Reserved aliasing: trunk 2 -> [1]
        store
            .write_page_bytes(
                page_id(2).unwrap(),
                &encode_trunk_page(512, 0, &[1]).unwrap(),
            )
            .unwrap();
        assert_eq!(
            validate_freelist(&mut store, 2, 2, &reserved, 5),
            Err(Error::Corrupt)
        );
    }

    #[test]
    fn alloc_and_free_roundtrip_including_trunk_rollover() {
        // usable_size = 480 -> max_leaves = 118
        let mut store = VecPageStore::new(125, 480).unwrap();
        let mut state = FreelistState::new(0, 0, 125);
        let mut reserved = BTreeSet::new();
        for p in 1..=125u32 {
            reserved.insert(p);
        }

        // Free page 2 -> becomes first trunk
        let o1 = free_page(&mut store, &mut state, page_id(2).unwrap()).unwrap();
        assert_eq!(o1, FreeOutcome::NewTrunk);
        reserved.remove(&2);
        assert_eq!(state.first_trunk, 2);
        assert_eq!(state.total_free, 1);

        // Fill all 118 leaf slots on trunk 2 (pages 3..=120)
        for p in 3..=120u32 {
            let out = free_page(&mut store, &mut state, page_id(p).unwrap()).unwrap();
            assert_eq!(
                out,
                FreeOutcome::AppendedLeaf {
                    trunk: page_id(2).unwrap()
                }
            );
            reserved.remove(&p);
        }
        assert_eq!(state.total_free, 119);

        // Free page 121 -> trunk 2 is full, so 121 becomes new first_trunk -> 2
        let o_roll = free_page(&mut store, &mut state, page_id(121).unwrap()).unwrap();
        assert_eq!(o_roll, FreeOutcome::NewTrunk);
        reserved.remove(&121);
        assert_eq!(state.first_trunk, 121);
        assert_eq!(state.total_free, 120);

        let v = validate_freelist(&mut store, state.first_trunk, state.total_free, &reserved, 125)
            .unwrap();
        assert_eq!(v.trunks.len(), 2);
        assert_eq!(v.total_free, 120);

        // Allocate pops empty trunk 121 first, advancing first_trunk to 2
        let a1 = alloc_page(&mut store, &mut state).unwrap();
        assert_eq!(a1.page.get(), 121);
        assert_eq!(a1.source, AllocSource::Trunk);
        reserved.insert(121);
        assert_eq!(state.first_trunk, 2);

        // Next alloc pops leaf 120 from trunk 2
        let a2 = alloc_page(&mut store, &mut state).unwrap();
        assert_eq!(a2.page.get(), 120);
        assert_eq!(a2.source, AllocSource::Leaf);
        reserved.insert(120);

        // Drain remaining 117 leaves + trunk 2
        for _ in 0..117 {
            let a = alloc_page(&mut store, &mut state).unwrap();
            assert_eq!(a.source, AllocSource::Leaf);
            reserved.insert(a.page.get());
        }
        let a_trunk = alloc_page(&mut store, &mut state).unwrap();
        assert_eq!(a_trunk.page.get(), 2);
        assert_eq!(a_trunk.source, AllocSource::Trunk);
        reserved.insert(2);
        assert_eq!(state.first_trunk, 0);
        assert_eq!(state.total_free, 0);

        // Next alloc extends database to page 126
        let a_fresh = alloc_page(&mut store, &mut state).unwrap();
        assert_eq!(a_fresh.page.get(), 126);
        assert_eq!(a_fresh.source, AllocSource::Fresh);
        assert_eq!(state.page_count, 126);
        assert_eq!(FreelistPageReader::page_count(&store), 126);
    }
}
