//! SQLite3 B-tree overflow-chain validation, payload materialization, and construction.
//!
//! Implements bounded, cycle-safe traversal and construction of SQLite3 overflow page
//! chains (SQLite File Format §1.6) using explicit fuel and visited-page tracking
//! without recursive pointer chasing or `unsafe` code.

use alloc::collections::BTreeSet;
use alloc::vec;
use alloc::vec::Vec;

use crate::btree::cell::{inline_payload_len, PageKind, ParsedCell, MAX_PAGE_SIZE};
use crate::header::MIN_USABLE_PAGE_SIZE;
use crate::pager::PageNo;
use crate::Error;

/// Size in bytes of the 4-byte big-endian `next_page` header at the start of every
/// SQLite3 overflow page.
pub const OVERFLOW_HEADER_SIZE: usize = 4;

/// Returns the payload byte capacity of a single overflow page (`usable_size - 4`).
///
/// Returns `Err(Error::Corrupt)` if `usable_size` is outside `[480, 65536]`.
pub fn overflow_page_capacity(usable_size: usize) -> Result<usize, Error> {
    if usable_size < MIN_USABLE_PAGE_SIZE as usize || usable_size > MAX_PAGE_SIZE {
        return Err(Error::Corrupt);
    }
    Ok(usable_size - OVERFLOW_HEADER_SIZE)
}

/// Returns the exact number of overflow pages required to store `overflow_bytes`
/// given `usable_size`.
///
/// Returns `Ok(0)` when `overflow_bytes == 0`.
pub fn overflow_pages_needed(usable_size: usize, overflow_bytes: u64) -> Result<u64, Error> {
    let cap = overflow_page_capacity(usable_size)? as u64;
    if overflow_bytes == 0 {
        return Ok(0);
    }
    Ok((overflow_bytes - 1) / cap + 1)
}

/// Splits `payload` into `(inline_payload, overflow_payload)` according to SQLite3's
/// local-payload threshold for `(kind, usable_size)`.
pub fn split_cell_payload(
    kind: PageKind,
    usable_size: usize,
    payload: &[u8],
) -> Result<(&[u8], &[u8]), Error> {
    let (inline_len, _has_overflow) = inline_payload_len(kind, usable_size, payload.len() as u64)?;
    if inline_len > payload.len() {
        return Err(Error::Corrupt);
    }
    Ok(payload.split_at(inline_len))
}

/// Read-only page source for overflow-chain validation and payload materialization.
pub trait OverflowPageReader {
    /// Total number of 1-based pages in the database (`1..=page_count()`).
    fn page_count(&self) -> u32;

    /// Usable bytes per page (`page_size - reserved_space`), in `[480, 65536]`.
    fn usable_size(&self) -> usize;

    /// Returns a slice of at least `usable_size()` bytes for 1-based `page_no`,
    /// or `None` if `page_no` is out of range or unavailable.
    fn read_page(&self, page_no: u32) -> Option<&[u8]>;
}

/// Writable page store for constructing overflow page chains.
pub trait OverflowPageWriter {
    /// Total number of 1-based pages in the database (`1..=page_count()`).
    fn page_count(&self) -> u32;

    /// Usable bytes per page (`page_size - reserved_space`), in `[480, 65536]`.
    fn usable_size(&self) -> usize;

    /// Writes `data` (exact length `usable_size()`) to 1-based `page_no`.
    fn write_page(&mut self, page_no: u32, data: &[u8]) -> Result<(), Error>;
}

/// Zero-copy [`OverflowPageReader`] over a contiguous SQLite3 database image (`&[u8]`).
#[derive(Debug, Clone, Copy)]
pub struct PageSliceStore<'a> {
    image: &'a [u8],
    page_size: usize,
    usable_size: usize,
    page_count: u32,
}

impl<'a> PageSliceStore<'a> {
    /// Wraps a raw database file slice with the given `page_size` and `usable_size`.
    ///
    /// Returns `Err(Error::Corrupt)` if `page_size` or `usable_size` is invalid or if
    /// `usable_size > page_size`.
    pub fn new(image: &'a [u8], page_size: usize, usable_size: usize) -> Result<Self, Error> {
        if page_size < MIN_USABLE_PAGE_SIZE as usize
            || page_size > MAX_PAGE_SIZE
            || usable_size < MIN_USABLE_PAGE_SIZE as usize
            || usable_size > page_size
        {
            return Err(Error::Corrupt);
        }
        let count_usize = image.len() / page_size;
        let page_count = u32::try_from(count_usize).map_err(|_| Error::Corrupt)?;
        Ok(Self {
            image,
            page_size,
            usable_size,
            page_count,
        })
    }
    /// Returns the total page size in bytes.
    pub fn page_size(&self) -> usize {
        self.page_size
    }

    /// Returns the number of reserved bytes at the end of every page.
    pub fn reserved_bytes(&self) -> u8 {
        (self.page_size.saturating_sub(self.usable_size)) as u8
    }

    /// Returns the full `page_size()`-byte slice for 1-based `page_no`,
    /// or `None` if `page_no` is out of range.
    pub fn read_full_page(&self, page_no: u32) -> Option<&[u8]> {
        if page_no == 0 || page_no > self.page_count {
            return None;
        }
        let idx = (page_no - 1) as usize;
        let start = idx.checked_mul(self.page_size)?;
        let end = start.checked_add(self.page_size)?;
        self.image.get(start..end)
    }
}

impl OverflowPageReader for PageSliceStore<'_> {
    fn page_count(&self) -> u32 {
        self.page_count
    }

    fn usable_size(&self) -> usize {
        self.usable_size
    }

    fn read_page(&self, page_no: u32) -> Option<&[u8]> {
        if page_no == 0 || page_no > self.page_count {
            return None;
        }
        let idx = (page_no - 1) as usize;
        let start = idx.checked_mul(self.page_size)?;
        let end = start.checked_add(self.usable_size)?;
        self.image.get(start..end)
    }
}

/// In-memory page store backed by `Vec<Vec<u8>>` implementing both
/// [`OverflowPageReader`] and [`OverflowPageWriter`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VecPageStore {
    pages: Vec<Vec<u8>>,
    usable_size: usize,
}

impl VecPageStore {
    /// Creates a store with `page_count` zero-initialized pages of `usable_size` bytes.
    pub fn new(page_count: usize, usable_size: usize) -> Result<Self, Error> {
        let _ = overflow_page_capacity(usable_size)?;
        let _ = u32::try_from(page_count).map_err(|_| Error::Corrupt)?;
        let mut pages = Vec::with_capacity(page_count);
        for _ in 0..page_count {
            pages.push(vec![0u8; usable_size]);
        }
        Ok(Self { pages, usable_size })
    }

    /// Wraps an existing vector of 1-based page buffers (`pages[0]` is page 1).
    pub fn from_pages(pages: Vec<Vec<u8>>, usable_size: usize) -> Result<Self, Error> {
        let _ = overflow_page_capacity(usable_size)?;
        let _ = u32::try_from(pages.len()).map_err(|_| Error::Corrupt)?;
        Ok(Self { pages, usable_size })
    }

    /// Returns a mutable reference to the raw buffer for 1-based `page_no`.
    pub fn page_mut(&mut self, page_no: u32) -> Option<&mut Vec<u8>> {
        if page_no == 0 {
            return None;
        }
        self.pages.get_mut((page_no - 1) as usize)
    }

    /// Returns the underlying slice of page buffers.
    pub fn pages(&self) -> &[Vec<u8>] {
        &self.pages
    }

    /// Appends a new zero-initialized page of `usable_size` bytes and returns its 1-based [`PageNo`].
    pub fn push_zero_page(&mut self) -> Result<PageNo, Error> {
        let cur = u32::try_from(self.pages.len()).map_err(|_| Error::Corrupt)?;
        let next = cur.checked_add(1).ok_or(Error::Corrupt)?;
        let page_no = PageNo::new(next).map_err(|_| Error::Corrupt)?;
        self.pages.push(vec![0u8; self.usable_size]);
        Ok(page_no)
    }
}

impl OverflowPageReader for VecPageStore {
    fn page_count(&self) -> u32 {
        self.pages.len() as u32
    }

    fn usable_size(&self) -> usize {
        self.usable_size
    }

    fn read_page(&self, page_no: u32) -> Option<&[u8]> {
        if page_no == 0 {
            return None;
        }
        let page = self.pages.get((page_no - 1) as usize)?;
        page.get(..self.usable_size)
    }
}

impl OverflowPageWriter for VecPageStore {
    fn page_count(&self) -> u32 {
        self.pages.len() as u32
    }

    fn usable_size(&self) -> usize {
        self.usable_size
    }

    fn write_page(&mut self, page_no: u32, data: &[u8]) -> Result<(), Error> {
        if page_no == 0 || data.len() != self.usable_size {
            return Err(Error::Corrupt);
        }
        let slot = self
            .pages
            .get_mut((page_no - 1) as usize)
            .ok_or(Error::Corrupt)?;
        if slot.len() < self.usable_size {
            slot.resize(self.usable_size, 0);
        }
        slot[..self.usable_size].copy_from_slice(data);
        Ok(())
    }
}

/// A validated, duplicate-free, bounded SQLite3 overflow page chain.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedOverflowChain {
    /// Ordered sequence of distinct, in-range 1-based overflow page numbers.
    pub pages: Vec<PageNo>,
    /// Exact number of overflow payload bytes to extract from `pages`.
    pub overflow_len: usize,
}

#[inline]
fn read_be_u32(slice: &[u8]) -> Result<u32, Error> {
    if slice.len() < 4 {
        return Err(Error::Corrupt);
    }
    Ok(u32::from_be_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

/// Returns the canonical fuel bound (`page_count + 1`) sufficient to validate any
/// acyclic overflow chain in a database with `page_count` pages.
pub fn default_overflow_fuel(page_count: u32) -> usize {
    (page_count as usize).saturating_add(1)
}

/// Validates a SQLite3 overflow-page chain starting at `first_page` using explicit
/// `fuel` and visited-page tracking (no recursion).
///
/// Returns `Err(Error::Corrupt)` if:
/// - `store.usable_size()` is outside `[480, 65536]`
/// - `overflow_len == 0` while `first_page != 0`, or `overflow_len > 0` while `first_page == 0`
/// - Any page number in the chain is out of range (`> store.page_count()`)
/// - Any page number is visited more than once (self-loop or multi-page cycle)
/// - `fuel` is exhausted before reaching the terminating `next_page == 0`
/// - Any page buffer is missing or shorter than `usable_size`
/// - The chain length does not match `overflow_pages_needed(usable_size, overflow_len)`
pub fn validate_overflow<S: OverflowPageReader>(
    store: &S,
    first_page: u32,
    overflow_len: usize,
    fuel: usize,
) -> Result<ValidatedOverflowChain, Error> {
    let usable_size = store.usable_size();
    let needed = overflow_pages_needed(usable_size, overflow_len as u64)?;
    let page_count = store.page_count();

    let mut pages = Vec::new();
    let mut visited = BTreeSet::new();
    let mut cur = first_page;
    let mut remaining_fuel = fuel;

    while cur != 0 {
        if remaining_fuel == 0 {
            return Err(Error::Corrupt);
        }
        remaining_fuel -= 1;

        if cur > page_count {
            return Err(Error::Corrupt);
        }
        if !visited.insert(cur) {
            return Err(Error::Corrupt);
        }

        let page_bytes = store.read_page(cur).ok_or(Error::Corrupt)?;
        if page_bytes.len() < usable_size {
            return Err(Error::Corrupt);
        }
        let next = read_be_u32(page_bytes)?;
        let page_no = PageNo::new(cur).map_err(|_| Error::Corrupt)?;
        pages.push(page_no);
        cur = next;
    }

    if (pages.len() as u64) != needed {
        return Err(Error::Corrupt);
    }

    Ok(ValidatedOverflowChain {
        pages,
        overflow_len,
    })
}

/// Composes `inline_payload` with the payload bytes stored across a validated
/// overflow chain to produce the exact `total_payload_len`-byte cell payload.
pub fn materialize_overflow<S: OverflowPageReader>(
    store: &S,
    inline_payload: &[u8],
    chain: &ValidatedOverflowChain,
    total_payload_len: usize,
) -> Result<Vec<u8>, Error> {
    let usable_size = store.usable_size();
    let cap = overflow_page_capacity(usable_size)?;

    let expected_total = inline_payload
        .len()
        .checked_add(chain.overflow_len)
        .ok_or(Error::Corrupt)?;
    if expected_total != total_payload_len {
        return Err(Error::Corrupt);
    }

    let needed = overflow_pages_needed(usable_size, chain.overflow_len as u64)?;
    if (chain.pages.len() as u64) != needed {
        return Err(Error::Corrupt);
    }

    let mut out = Vec::with_capacity(total_payload_len);
    out.extend_from_slice(inline_payload);

    let mut remaining = chain.overflow_len;
    for &page_no in &chain.pages {
        let page_bytes = store.read_page(page_no.get()).ok_or(Error::Corrupt)?;
        if page_bytes.len() < usable_size {
            return Err(Error::Corrupt);
        }
        let take = if remaining < cap { remaining } else { cap };
        let payload_slice = page_bytes
            .get(OVERFLOW_HEADER_SIZE..OVERFLOW_HEADER_SIZE + take)
            .ok_or(Error::Corrupt)?;
        out.extend_from_slice(payload_slice);
        remaining -= take;
    }

    if remaining != 0 || out.len() != total_payload_len {
        return Err(Error::Corrupt);
    }

    Ok(out)
}

/// Validates and materializes the full payload of a [`ParsedCell`], combining its
/// inline bytes with any overflow page chain in `store`.
///
/// Returns `Err(Error::Corrupt)` for `ParsedCell::InteriorTable` (which has no
/// payload) or if overflow validation fails.
pub fn read_cell_payload<S: OverflowPageReader>(
    store: &S,
    cell: &ParsedCell<'_>,
) -> Result<Vec<u8>, Error> {
    let (total_u64, inline_payload, overflow_page) =
        cell.payload_info().ok_or(Error::Corrupt)?;
    let total_len = usize::try_from(total_u64).map_err(|_| Error::Corrupt)?;
    if inline_payload.len() > total_len {
        return Err(Error::Corrupt);
    }
    let overflow_len = total_len - inline_payload.len();
    let first_page = overflow_page.unwrap_or(0);
    let fuel = default_overflow_fuel(store.page_count());
    let chain = validate_overflow(store, first_page, overflow_len, fuel)?;
    materialize_overflow(store, inline_payload, &chain, total_len)
}

/// Constructs an overflow page chain for `overflow_payload` into caller-supplied
/// fresh, disjoint pages `free_pages`.
///
/// - If `overflow_payload` is empty, writes no pages and returns `Ok(None)`.
/// - Otherwise writes `pages_needed` pages from the prefix of `free_pages`,
///   setting each page's 4-byte big-endian `next_page` header to the next page
///   (and `0` on the final page), zero-padding any unused tail bytes on the final
///   page, and returning `Ok(Some(first_page))`.
///
/// Returns `Err(Error::Corrupt)` if `usable_size` is invalid, `free_pages` has
/// insufficient pages, any required page is out of range (`> store.page_count()`),
/// or any two required pages in `free_pages` are duplicates.
pub fn build_overflow<S: OverflowPageWriter>(
    store: &mut S,
    overflow_payload: &[u8],
    free_pages: &[PageNo],
) -> Result<Option<PageNo>, Error> {
    let usable_size = store.usable_size();
    let cap = overflow_page_capacity(usable_size)?;
    if overflow_payload.is_empty() {
        return Ok(None);
    }

    let needed_u64 = overflow_pages_needed(usable_size, overflow_payload.len() as u64)?;
    let needed = usize::try_from(needed_u64).map_err(|_| Error::Corrupt)?;
    if free_pages.len() < needed {
        return Err(Error::Corrupt);
    }

    let selected = &free_pages[..needed];
    let page_count = store.page_count();
    let mut seen = BTreeSet::new();
    for &p in selected {
        let raw = p.get();
        if raw == 0 || raw > page_count {
            return Err(Error::Corrupt);
        }
        if !seen.insert(raw) {
            return Err(Error::Corrupt);
        }
    }

    let mut page_buf = vec![0u8; usable_size];
    let mut offset = 0usize;
    let mut i = 0usize;
    while i < needed {
        let cur_page = selected[i];
        let next_raw = if i + 1 < needed {
            selected[i + 1].get()
        } else {
            0u32
        };

        page_buf.fill(0);
        page_buf[..OVERFLOW_HEADER_SIZE].copy_from_slice(&next_raw.to_be_bytes());

        let remaining = overflow_payload.len() - offset;
        let chunk_len = if remaining < cap { remaining } else { cap };
        page_buf[OVERFLOW_HEADER_SIZE..OVERFLOW_HEADER_SIZE + chunk_len]
            .copy_from_slice(&overflow_payload[offset..offset + chunk_len]);

        store.write_page(cur_page.get(), &page_buf)?;
        offset += chunk_len;
        i += 1;
    }

    Ok(Some(selected[0]))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::btree::{encode_leaf_table_cell, parse_cell};

    #[test]
    fn roundtrip_empty_and_multi_page_overflow() {
        let usable = 512;
        let cap = overflow_page_capacity(usable).unwrap();
        assert_eq!(cap, 508);

        let mut store = VecPageStore::new(10, usable).unwrap();
        let free: Vec<PageNo> = (2..=10).map(|p| PageNo::new(p).unwrap()).collect();

        // Empty overflow
        assert_eq!(build_overflow(&mut store, &[], &free).unwrap(), None);
        let empty_chain = validate_overflow(&store, 0, 0, default_overflow_fuel(10)).unwrap();
        assert!(empty_chain.pages.is_empty());

        // Exact 3-page overflow + 17 bytes
        let payload: Vec<u8> = (0..(cap * 3 + 17)).map(|i| (i % 251) as u8).collect();
        let first = build_overflow(&mut store, &payload, &free)
            .unwrap()
            .expect("non-empty overflow");
        assert_eq!(first.get(), 2);

        let chain = validate_overflow(&store, first.get(), payload.len(), default_overflow_fuel(10))
            .unwrap();
        assert_eq!(chain.pages.len(), 4);
        let got = materialize_overflow(&store, &[], &chain, payload.len()).unwrap();
        assert_eq!(got, payload);
    }

    #[test]
    fn read_cell_payload_combines_inline_and_overflow() {
        let usable = 512;
        let mut store = VecPageStore::new(8, usable).unwrap();
        let free: Vec<PageNo> = (3..=8).map(|p| PageNo::new(p).unwrap()).collect();

        let full_payload: Vec<u8> = (0..1500).map(|i| ((i * 7) % 256) as u8).collect();
        let (inline, overflow) = split_cell_payload(PageKind::LeafTable, usable, &full_payload).unwrap();
        assert!(!overflow.is_empty());

        let first = build_overflow(&mut store, overflow, &free).unwrap();
        let cell_bytes =
            encode_leaf_table_cell(usable, full_payload.len() as u64, 42, inline, first.map(PageNo::get))
                .unwrap();
        let parsed = parse_cell(PageKind::LeafTable, usable, &cell_bytes).unwrap();
        let recovered = read_cell_payload(&store, &parsed).unwrap();
        assert_eq!(recovered, full_payload);
    }

    #[test]
    fn rejects_self_loop_and_multi_page_cycle() {
        let usable = 512;
        let mut store = VecPageStore::new(5, usable).unwrap();

        // Self-loop: page 2 -> page 2
        store.page_mut(2).unwrap()[0..4].copy_from_slice(&2u32.to_be_bytes());
        assert_eq!(
            validate_overflow(&store, 2, 100, default_overflow_fuel(5)),
            Err(Error::Corrupt)
        );

        // 3-cycle: 2 -> 3 -> 4 -> 2
        store.page_mut(2).unwrap()[0..4].copy_from_slice(&3u32.to_be_bytes());
        store.page_mut(3).unwrap()[0..4].copy_from_slice(&4u32.to_be_bytes());
        store.page_mut(4).unwrap()[0..4].copy_from_slice(&2u32.to_be_bytes());
        assert_eq!(
            validate_overflow(&store, 2, 100, default_overflow_fuel(5)),
            Err(Error::Corrupt)
        );
    }
}
