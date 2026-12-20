//! Iterative, fuel-bounded SQLite3 B-tree reachability and invariant validator.
//!
//! Distinguishes **Table B+Trees** (`0x05`/`0x0D` — interior separator `rowid` keys only,
//! payloads at leaves) from **Index B-Trees** (`0x02`/`0x0A` — full record entries
//! including rowid suffix on both interior and leaf pages).
//!
//! Rejects cycles, shared children (DAGs), bad separator bounds, unsorted keys,
//! unequal leaf depths, overlapping/corrupt cells, and corrupt or colliding overflow
//! chains with `Err(Error::Corrupt)` without recursion or `unsafe` code.

use alloc::collections::BTreeSet;
use alloc::vec::Vec;
use core::cmp::Ordering;

use crate::btree::arena::{is_in_range, page_id, PagerPageStore};
use crate::btree::cell::{parse_cell, ParsedCell};
use crate::btree::freelist::FreelistPageStore;
use crate::btree::key::{compare_record, compare_rowid, BinaryCollation, Collation};
use crate::btree::overflow::{
    default_overflow_fuel, overflow_page_capacity, overflow_pages_needed, OverflowPageReader,
    PageSliceStore, VecPageStore, OVERFLOW_HEADER_SIZE,
};
use crate::btree::page::{decode_page, PageConfig, RawSlottedPage, SlottedPage};
use crate::header::{is_valid_page_size, MIN_USABLE_PAGE_SIZE};
use crate::pager::PageNo;
use crate::record::{decode_record, RecordValue};
use crate::vfs::DiskFile;
use crate::Error;

/// Distinguishes SQLite3 Table B+Trees (`0x05`/`0x0D`) from Index B-Trees (`0x02`/`0x0A`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TreeKind {
    /// Table B+Tree keyed by signed 64-bit `rowid`, with payloads exclusively at leaves.
    Table,
    /// Index B-Tree keyed by full SQLite3 records (including rowid suffix) at both
    /// interior and leaf pages.
    Index,
}

/// Read-only page store for B-tree validation and cursor traversal.
///
/// Implemented for zero-copy [`PageSliceStore`], in-memory [`VecPageStore`], and
/// WAL-first [`PagerPageStore`].
pub trait BTreePageStore {
    /// Total number of 1-based pages in the database (`1..=page_count()`).
    fn page_count(&self) -> u32;

    /// Total database page size in bytes (power of two in `512..=65536`).
    fn page_size(&self) -> u32;

    /// Reserved bytes at the end of every page (`0..=255`).
    fn reserved_bytes(&self) -> u8;

    /// Reads the full `page_size()` bytes of 1-based `page_no`.
    fn read_btree_page(&mut self, page_no: u32) -> Result<Vec<u8>, Error>;

    /// Zero-copy borrowed read of the full `page_size()` bytes of 1-based `page_no`,
    /// if supported by the backing store. Returns `Ok(None)` to fall back to
    /// [`Self::read_btree_page`].
    fn read_btree_page_ref(&mut self, _page_no: u32) -> Result<Option<&[u8]>, Error> {
        Ok(None)
    }
}

/// Writable and extensible page store for B-tree mutation (insertion, splitting,
/// overflow-chain construction, and freelist page allocation/reclamation).
///
/// Implemented for in-memory [`VecPageStore`] and WAL-backed [`PagerPageStore`].
pub trait BTreePageStoreMut: BTreePageStore + FreelistPageStore {
    /// Writes the full `page_size()` bytes of 1-based `page_no`.
    fn write_btree_page(&mut self, page_no: u32, data: &[u8]) -> Result<(), Error>;

    /// Zero-copy mutable borrow of an existing full `page_size()`-byte page for in-place
    /// slotted-page mutation, if supported by the backing store. Returns `Ok(None)` to
    /// fall back to [`Self::write_btree_page`].
    fn write_btree_page_mut(&mut self, _page_no: u32) -> Result<Option<&mut [u8]>, Error> {
        Ok(None)
    }
}

impl BTreePageStore for PageSliceStore<'_> {
    fn page_count(&self) -> u32 {
        OverflowPageReader::page_count(self)
    }

    fn page_size(&self) -> u32 {
        PageSliceStore::page_size(self) as u32
    }

    fn reserved_bytes(&self) -> u8 {
        PageSliceStore::reserved_bytes(self)
    }

    fn read_btree_page(&mut self, page_no: u32) -> Result<Vec<u8>, Error> {
        self.read_full_page(page_no)
            .map(|s| s.to_vec())
            .ok_or(Error::Corrupt)
    }

    fn read_btree_page_ref(&mut self, page_no: u32) -> Result<Option<&[u8]>, Error> {
        self.read_full_page(page_no)
            .map(Some)
            .ok_or(Error::Corrupt)
    }
}

impl BTreePageStore for VecPageStore {
    fn page_count(&self) -> u32 {
        OverflowPageReader::page_count(self)
    }

    fn page_size(&self) -> u32 {
        self.pages()
            .first()
            .map(|p| p.len() as u32)
            .unwrap_or(OverflowPageReader::usable_size(self) as u32)
    }

    fn reserved_bytes(&self) -> u8 {
        let ps = BTreePageStore::page_size(self) as usize;
        let usable = OverflowPageReader::usable_size(self);
        ps.saturating_sub(usable) as u8
    }

    fn read_btree_page(&mut self, page_no: u32) -> Result<Vec<u8>, Error> {
        if page_no == 0 {
            return Err(Error::Corrupt);
        }
        let page = self
            .pages()
            .get((page_no - 1) as usize)
            .ok_or(Error::Corrupt)?;
        Ok(page.clone())
    }

    fn read_btree_page_ref(&mut self, page_no: u32) -> Result<Option<&[u8]>, Error> {
        if page_no == 0 {
            return Err(Error::Corrupt);
        }
        let page = self
            .pages()
            .get((page_no - 1) as usize)
            .ok_or(Error::Corrupt)?;
        Ok(Some(page.as_slice()))
    }
}

impl BTreePageStoreMut for VecPageStore {
    fn write_btree_page(&mut self, page_no: u32, data: &[u8]) -> Result<(), Error> {
        let ps = BTreePageStore::page_size(self) as usize;
        if page_no == 0 || data.len() != ps {
            return Err(Error::Corrupt);
        }
        let slot = self.page_mut(page_no).ok_or(Error::Corrupt)?;
        if slot.len() != ps {
            slot.resize(ps, 0);
        }
        slot.copy_from_slice(data);
        Ok(())
    }

    fn write_btree_page_mut(&mut self, page_no: u32) -> Result<Option<&mut [u8]>, Error> {
        let ps = BTreePageStore::page_size(self) as usize;
        if page_no == 0 {
            return Err(Error::Corrupt);
        }
        let slot = self.page_mut(page_no).ok_or(Error::Corrupt)?;
        if slot.len() != ps {
            return Err(Error::Corrupt);
        }
        Ok(Some(slot.as_mut_slice()))
    }
}

impl<F: DiskFile> BTreePageStore for PagerPageStore<'_, F> {
    fn page_count(&self) -> u32 {
        PagerPageStore::page_count(self)
    }

    fn page_size(&self) -> u32 {
        self.pager().page_size() as u32
    }

    fn reserved_bytes(&self) -> u8 {
        let ps = self.pager().page_size();
        let usable = PagerPageStore::usable_size(self);
        ps.saturating_sub(usable) as u8
    }

    fn read_btree_page(&mut self, page_no: u32) -> Result<Vec<u8>, Error> {
        let pid = page_id(page_no)?;
        self.read_full_page(pid)
    }

    fn read_btree_page_ref(&mut self, page_no: u32) -> Result<Option<&[u8]>, Error> {
        let pid = page_id(page_no)?;
        self.read_full_page_ref(pid).map(Some)
    }
}

impl<F: DiskFile> BTreePageStoreMut for PagerPageStore<'_, F> {
    fn write_btree_page(&mut self, page_no: u32, data: &[u8]) -> Result<(), Error> {
        let pid = page_id(page_no)?;
        self.write_full_page(pid, data)
    }

    fn write_btree_page_mut(&mut self, page_no: u32) -> Result<Option<&mut [u8]>, Error> {
        let pid = page_id(page_no)?;
        self.write_full_page_mut(pid).map(Some)
    }
}

/// Summary of a validated SQLite3 B-tree reachable from `root`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedTree {
    /// Root page number of the tree.
    pub root: PageNo,
    /// Kind of B-tree (`Table` or `Index`).
    pub kind: TreeKind,
    /// Uniform leaf depth (`0` for a single-leaf tree; total levels = `height + 1`).
    pub height: usize,
    /// Set of all reachable B-tree and overflow page numbers (all mutually disjoint).
    pub visited_pages: BTreeSet<u32>,
    /// All reachable B-tree page numbers in traversal order.
    pub btree_pages: Vec<PageNo>,
    /// All reachable overflow page numbers in traversal order.
    pub overflow_pages: Vec<PageNo>,
    /// Total number of logical entries (`LeafTable` cells for Table; all cells for Index).
    pub entry_count: usize,
}

/// Computes `usable_size = page_size - reserved_bytes` and validates SQLite3 geometry.
pub(crate) fn store_usable_size<S: BTreePageStore>(store: &S) -> Result<usize, Error> {
    let ps = store.page_size();
    let res = store.reserved_bytes();
    if !is_valid_page_size(ps) {
        return Err(Error::Corrupt);
    }
    let usable = ps.checked_sub(u32::from(res)).ok_or(Error::Corrupt)?;
    if usable < MIN_USABLE_PAGE_SIZE {
        return Err(Error::Corrupt);
    }
    usize::try_from(usable).map_err(|_| Error::Corrupt)
}

/// Loads and decodes a single B-tree page from `store`, validating page geometry and
/// slotted-page invariants (`PageInv`).
pub(crate) fn load_slotted_page<S: BTreePageStore>(
    store: &mut S,
    page_no: u32,
) -> Result<SlottedPage, Error> {
    if page_no == 0 || page_no > store.page_count() {
        return Err(Error::Corrupt);
    }
    let cfg = PageConfig::new(store.page_size(), store.reserved_bytes(), page_no == 1)?;
    let bytes = store.read_btree_page(page_no)?;
    if bytes.len() != store.page_size() as usize {
        return Err(Error::Corrupt);
    }
    decode_page(cfg, &bytes)
}

/// Borrows a raw B-tree page from `store` with zero copying (when supported) and invokes
/// `f` with a validated [`RawSlottedPage`] view.
#[inline]
pub(crate) fn with_raw_page<S: BTreePageStore, R, F>(
    store: &mut S,
    page_no: u32,
    f: F,
) -> Result<R, Error>
where
    F: FnOnce(RawSlottedPage<'_>) -> Result<R, Error>,
{
    if page_no == 0 || page_no > store.page_count() {
        return Err(Error::Corrupt);
    }
    let ps = store.page_size();
    let cfg = PageConfig::new(ps, store.reserved_bytes(), page_no == 1)?;
    if let Some(bytes) = store.read_btree_page_ref(page_no)? {
        let raw = RawSlottedPage::parse(cfg, bytes)?;
        return f(raw);
    }
    let owned = store.read_btree_page(page_no)?;
    let raw = RawSlottedPage::parse(cfg, &owned)?;
    f(raw)
}

#[inline]
fn read_be_u32(slice: &[u8]) -> Result<u32, Error> {
    if slice.len() < 4 {
        return Err(Error::Corrupt);
    }
    Ok(u32::from_be_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

/// Validates and materializes the full payload of a [`ParsedCell`] from a [`BTreePageStore`],
/// returning `(payload_bytes, overflow_page_nos)`.
pub fn materialize_cell_payload<S: BTreePageStore>(
    store: &mut S,
    cell: &ParsedCell<'_>,
) -> Result<(Vec<u8>, Vec<PageNo>), Error> {
    let (total_u64, inline_payload, overflow_page) =
        cell.payload_info().ok_or(Error::Corrupt)?;
    let total_len = usize::try_from(total_u64).map_err(|_| Error::Corrupt)?;
    if overflow_page.is_none() {
        if inline_payload.len() != total_len {
            return Err(Error::Corrupt);
        }
        return Ok((inline_payload.to_vec(), Vec::new()));
    }
    if inline_payload.len() > total_len {
        return Err(Error::Corrupt);
    }
    let overflow_len = total_len - inline_payload.len();
    let usable_size = store_usable_size(store)?;
    let cap = overflow_page_capacity(usable_size)?;
    let needed = overflow_pages_needed(usable_size, overflow_len as u64)?;
    let page_count = store.page_count();
    let first_page = overflow_page.unwrap_or(0);

    let mut out = Vec::with_capacity(total_len);
    out.extend_from_slice(inline_payload);

    let mut overflow_pages = Vec::new();
    let mut visited = BTreeSet::new();
    let mut cur = first_page;
    let mut remaining_fuel = default_overflow_fuel(page_count);
    let mut remaining_bytes = overflow_len;

    while cur != 0 {
        if remaining_fuel == 0 {
            return Err(Error::Corrupt);
        }
        remaining_fuel -= 1;

        if cur > page_count || !visited.insert(cur) {
            return Err(Error::Corrupt);
        }

        let page_bytes = store.read_btree_page(cur)?;
        if page_bytes.len() < usable_size {
            return Err(Error::Corrupt);
        }
        let next = read_be_u32(&page_bytes)?;
        let take = if remaining_bytes < cap {
            remaining_bytes
        } else {
            cap
        };
        let payload_slice = page_bytes
            .get(OVERFLOW_HEADER_SIZE..OVERFLOW_HEADER_SIZE + take)
            .ok_or(Error::Corrupt)?;
        out.extend_from_slice(payload_slice);
        remaining_bytes -= take;

        overflow_pages.push(page_id(cur)?);
        cur = next;
    }

    if (overflow_pages.len() as u64) != needed || remaining_bytes != 0 || out.len() != total_len {
        return Err(Error::Corrupt);
    }

    Ok((out, overflow_pages))
}

struct TableFrame {
    page_no: u32,
    depth: usize,
    lower_exclusive: Option<i64>,
    upper_inclusive: Option<i64>,
}

struct IndexFrame {
    page_no: u32,
    depth: usize,
    lower_exclusive: Option<Vec<RecordValue>>,
    upper_exclusive: Option<Vec<RecordValue>>,
}

fn check_table_key_bounds(
    key: i64,
    lower_exclusive: Option<i64>,
    upper_inclusive: Option<i64>,
) -> bool {
    if let Some(lo) = lower_exclusive {
        if compare_rowid(key, lo) != Ordering::Greater {
            return false;
        }
    }
    if let Some(hi) = upper_inclusive {
        if compare_rowid(key, hi) == Ordering::Greater {
            return false;
        }
    }
    true
}

fn check_index_key_bounds<C: Collation>(
    key: &[RecordValue],
    lower_exclusive: Option<&[RecordValue]>,
    upper_exclusive: Option<&[RecordValue]>,
    collation: &C,
) -> bool {
    if let Some(lo) = lower_exclusive {
        if compare_record(key, lo, collation) != Ordering::Greater {
            return false;
        }
    }
    if let Some(hi) = upper_exclusive {
        if compare_record(key, hi, collation) != Ordering::Less {
            return false;
        }
    }
    true
}

/// Validates a reachable SQLite3 B-tree starting at `root` using an iterative,
/// fuel-bounded traversal (`fuel = store.page_count()`).
///
/// Checks:
/// - All reachable B-tree and overflow pages are in `1..=page_count` and pairwise disjoint
///   (rejecting cycles, self-loops, shared children/DAGs, and colliding overflow chains).
/// - Every reachable B-tree page decodes cleanly under `decode_page` (`PageInv`) and has
///   a [`PageKind`] matching `expected_kind`.
/// - All leaves have uniform depth (`height`).
/// - Keys on every page are strictly increasing and satisfy all ancestor separator bounds:
///   - **Table (`0x05`/`0x0D`):** `lower_exclusive < key <= upper_inclusive`.
///   - **Index (`0x02`/`0x0A`):** `lower_exclusive < key < upper_exclusive`, with valid
///     decoded records on both interior and leaf pages.
pub fn validate_tree<S: BTreePageStore, C: Collation>(
    store: &mut S,
    root: PageNo,
    expected_kind: TreeKind,
    collation: &C,
) -> Result<ValidatedTree, Error> {
    let page_count = store.page_count();
    let usable_size = store_usable_size(store)?;
    if !is_in_range(root, page_count) {
        return Err(Error::Corrupt);
    }

    match expected_kind {
        TreeKind::Table => validate_table_tree(store, root, page_count, usable_size),
        TreeKind::Index => validate_index_tree(store, root, page_count, usable_size, collation),
    }
}

/// Convenience wrapper for [`validate_tree`] using [`BinaryCollation`].
pub fn validate_tree_binary<S: BTreePageStore>(
    store: &mut S,
    root: PageNo,
    expected_kind: TreeKind,
) -> Result<ValidatedTree, Error> {
    validate_tree(store, root, expected_kind, &BinaryCollation)
}

fn validate_table_tree<S: BTreePageStore>(
    store: &mut S,
    root: PageNo,
    page_count: u32,
    usable_size: usize,
) -> Result<ValidatedTree, Error> {
    let mut visited_pages = BTreeSet::new();
    let mut btree_pages = Vec::new();
    let mut overflow_pages = Vec::new();
    let mut entry_count = 0usize;
    let mut leaf_depth: Option<usize> = None;
    let mut remaining_fuel = page_count as usize;

    let mut stack = Vec::new();
    stack.push(TableFrame {
        page_no: root.get(),
        depth: 0,
        lower_exclusive: None,
        upper_inclusive: None,
    });

    while let Some(frame) = stack.pop() {
        if remaining_fuel == 0 {
            return Err(Error::Corrupt);
        }
        remaining_fuel -= 1;

        if frame.page_no == 0 || frame.page_no > page_count {
            return Err(Error::Corrupt);
        }
        if !visited_pages.insert(frame.page_no) {
            return Err(Error::Corrupt);
        }

        let page = load_slotted_page(store, frame.page_no)?;
        if !page.kind.is_table() {
            return Err(Error::Corrupt);
        }
        btree_pages.push(page_id(frame.page_no)?);

        if page.kind.is_interior() {
            let right_child = page.right_most_child.ok_or(Error::Corrupt)?;
            if right_child == 0 || right_child > page_count {
                return Err(Error::Corrupt);
            }

            let mut children = Vec::with_capacity(page.cells.len() + 1);
            let mut prev_key: Option<i64> = None;
            let mut cur_lower = frame.lower_exclusive;

            let mut i = 0usize;
            while i < page.cells.len() {
                let parsed = parse_cell(page.kind, usable_size, &page.cells[i].data)?;
                let (left_child, rowid) = match parsed {
                    ParsedCell::InteriorTable {
                        left_child, rowid, ..
                    } => (left_child, rowid),
                    _ => return Err(Error::Corrupt),
                };
                if left_child == 0 || left_child > page_count {
                    return Err(Error::Corrupt);
                }
                if !check_table_key_bounds(rowid, frame.lower_exclusive, frame.upper_inclusive) {
                    return Err(Error::Corrupt);
                }
                if let Some(prev) = prev_key {
                    if compare_rowid(prev, rowid) != Ordering::Less {
                        return Err(Error::Corrupt);
                    }
                }
                children.push(TableFrame {
                    page_no: left_child,
                    depth: frame.depth + 1,
                    lower_exclusive: cur_lower,
                    upper_inclusive: Some(rowid),
                });
                prev_key = Some(rowid);
                cur_lower = Some(rowid);
                i += 1;
            }

            children.push(TableFrame {
                page_no: right_child,
                depth: frame.depth + 1,
                lower_exclusive: cur_lower,
                upper_inclusive: frame.upper_inclusive,
            });

            // Push in reverse so leftmost child is processed first.
            while let Some(child) = children.pop() {
                stack.push(child);
            }
        } else {
            // LeafTable
            match leaf_depth {
                None => leaf_depth = Some(frame.depth),
                Some(d) if d == frame.depth => {}
                Some(_) => return Err(Error::Corrupt),
            }

            let mut prev_key: Option<i64> = None;
            let mut i = 0usize;
            while i < page.cells.len() {
                let parsed = parse_cell(page.kind, usable_size, &page.cells[i].data)?;
                let rowid = match parsed {
                    ParsedCell::LeafTable { rowid, .. } => rowid,
                    _ => return Err(Error::Corrupt),
                };
                if !check_table_key_bounds(rowid, frame.lower_exclusive, frame.upper_inclusive) {
                    return Err(Error::Corrupt);
                }
                if let Some(prev) = prev_key {
                    if compare_rowid(prev, rowid) != Ordering::Less {
                        return Err(Error::Corrupt);
                    }
                }
                let (_payload, ov_pages) = materialize_cell_payload(store, &parsed)?;
                for p in ov_pages {
                    if !visited_pages.insert(p.get()) {
                        return Err(Error::Corrupt);
                    }
                    overflow_pages.push(p);
                }
                prev_key = Some(rowid);
                entry_count += 1;
                i += 1;
            }
        }
    }

    let height = leaf_depth.ok_or(Error::Corrupt)?;
    Ok(ValidatedTree {
        root,
        kind: TreeKind::Table,
        height,
        visited_pages,
        btree_pages,
        overflow_pages,
        entry_count,
    })
}

fn validate_index_tree<S: BTreePageStore, C: Collation>(
    store: &mut S,
    root: PageNo,
    page_count: u32,
    usable_size: usize,
    collation: &C,
) -> Result<ValidatedTree, Error> {
    let mut visited_pages = BTreeSet::new();
    let mut btree_pages = Vec::new();
    let mut overflow_pages = Vec::new();
    let mut entry_count = 0usize;
    let mut leaf_depth: Option<usize> = None;
    let mut remaining_fuel = page_count as usize;

    let mut stack = Vec::new();
    stack.push(IndexFrame {
        page_no: root.get(),
        depth: 0,
        lower_exclusive: None,
        upper_exclusive: None,
    });

    while let Some(frame) = stack.pop() {
        if remaining_fuel == 0 {
            return Err(Error::Corrupt);
        }
        remaining_fuel -= 1;

        if frame.page_no == 0 || frame.page_no > page_count {
            return Err(Error::Corrupt);
        }
        if !visited_pages.insert(frame.page_no) {
            return Err(Error::Corrupt);
        }

        let page = load_slotted_page(store, frame.page_no)?;
        if !page.kind.is_index() {
            return Err(Error::Corrupt);
        }
        btree_pages.push(page_id(frame.page_no)?);

        if page.kind.is_interior() {
            let right_child = page.right_most_child.ok_or(Error::Corrupt)?;
            if right_child == 0 || right_child > page_count {
                return Err(Error::Corrupt);
            }

            let mut children = Vec::with_capacity(page.cells.len() + 1);
            let mut prev_key: Option<Vec<RecordValue>> = None;
            let mut cur_lower = frame.lower_exclusive.clone();

            let mut i = 0usize;
            while i < page.cells.len() {
                let parsed = parse_cell(page.kind, usable_size, &page.cells[i].data)?;
                let left_child = match parsed {
                    ParsedCell::InteriorIndex { left_child, .. } => left_child,
                    _ => return Err(Error::Corrupt),
                };
                if left_child == 0 || left_child > page_count {
                    return Err(Error::Corrupt);
                }

                let (payload, ov_pages) = materialize_cell_payload(store, &parsed)?;
                for p in ov_pages {
                    if !visited_pages.insert(p.get()) {
                        return Err(Error::Corrupt);
                    }
                    overflow_pages.push(p);
                }
                let rec = decode_record(&payload)?;

                if !check_index_key_bounds(
                    &rec,
                    frame.lower_exclusive.as_deref(),
                    frame.upper_exclusive.as_deref(),
                    collation,
                ) {
                    return Err(Error::Corrupt);
                }
                if let Some(ref prev) = prev_key {
                    if compare_record(prev, &rec, collation) != Ordering::Less {
                        return Err(Error::Corrupt);
                    }
                }

                children.push(IndexFrame {
                    page_no: left_child,
                    depth: frame.depth + 1,
                    lower_exclusive: cur_lower,
                    upper_exclusive: Some(rec.clone()),
                });
                cur_lower = Some(rec.clone());
                prev_key = Some(rec);
                entry_count += 1;
                i += 1;
            }

            children.push(IndexFrame {
                page_no: right_child,
                depth: frame.depth + 1,
                lower_exclusive: cur_lower,
                upper_exclusive: frame.upper_exclusive,
            });

            while let Some(child) = children.pop() {
                stack.push(child);
            }
        } else {
            // LeafIndex
            match leaf_depth {
                None => leaf_depth = Some(frame.depth),
                Some(d) if d == frame.depth => {}
                Some(_) => return Err(Error::Corrupt),
            }

            let mut prev_key: Option<Vec<RecordValue>> = None;
            let mut i = 0usize;
            while i < page.cells.len() {
                let parsed = parse_cell(page.kind, usable_size, &page.cells[i].data)?;
                if !matches!(parsed, ParsedCell::LeafIndex { .. }) {
                    return Err(Error::Corrupt);
                }
                let (payload, ov_pages) = materialize_cell_payload(store, &parsed)?;
                for p in ov_pages {
                    if !visited_pages.insert(p.get()) {
                        return Err(Error::Corrupt);
                    }
                    overflow_pages.push(p);
                }
                let rec = decode_record(&payload)?;

                if !check_index_key_bounds(
                    &rec,
                    frame.lower_exclusive.as_deref(),
                    frame.upper_exclusive.as_deref(),
                    collation,
                ) {
                    return Err(Error::Corrupt);
                }
                if let Some(ref prev) = prev_key {
                    if compare_record(prev, &rec, collation) != Ordering::Less {
                        return Err(Error::Corrupt);
                    }
                }
                prev_key = Some(rec);
                entry_count += 1;
                i += 1;
            }
        }
    }

    let height = leaf_depth.ok_or(Error::Corrupt)?;
    Ok(ValidatedTree {
        root,
        kind: TreeKind::Index,
        height,
        visited_pages,
        btree_pages,
        overflow_pages,
        entry_count,
    })
}
