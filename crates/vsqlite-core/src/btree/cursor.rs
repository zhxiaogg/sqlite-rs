//! Arena-stacked, iterative SQLite3 B-tree lookup, seek, next, and range-scan cursors.
//!
//! Supports both **Table B+Trees** (`0x05`/`0x0D`, `i64` rowid keys, leaf payloads) and
//! **Index B-Trees** (`0x02`/`0x0A`, full SQLite3 record keys on both interior and leaf
//! pages) over any [`BTreePageStore`] (including WAL-first [`PagerPageStore`]),
//! materializing overflow payloads cleanly via Phase 2.2 without recursion or `unsafe`.

use alloc::vec::Vec;
use core::cmp::Ordering;

use crate::btree::arena::page_id;
use crate::btree::cell::{parse_cell, ParsedCell};
use crate::btree::key::{compare_record, compare_rowid, BinaryCollation, Collation};
use crate::btree::page::SlottedPage;
use crate::btree::tree::{
    load_slotted_page, materialize_cell_payload, store_usable_size, BTreePageStore, TreeKind,
    ValidatedTree,
};
use crate::pager::PageNo;
use crate::record::{decode_record, RecordValue};
use crate::Error;

/// A decoded Table B+Tree entry `(rowid, materialized_payload)`.
pub type TableEntry = (i64, Vec<u8>);

/// A decoded Index B-Tree entry `(decoded_record_key, raw_record_payload)`.
pub type IndexEntry = (Vec<RecordValue>, Vec<u8>);

/// Lower or upper bound for ordered B-tree range scans.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KeyBound<K> {
    /// No bound on this side.
    Unbounded,
    /// Inclusive bound (`>= k` for lower, `<= k` for upper).
    Included(K),
    /// Exclusive bound (`> k` for lower, `< k` for upper).
    Excluded(K),
}

#[inline]
fn rowid_satisfies_lower(key: i64, lower: KeyBound<i64>) -> bool {
    match lower {
        KeyBound::Unbounded => true,
        KeyBound::Included(lo) => compare_rowid(key, lo) != Ordering::Less,
        KeyBound::Excluded(lo) => compare_rowid(key, lo) == Ordering::Greater,
    }
}

#[inline]
fn rowid_satisfies_upper(key: i64, upper: KeyBound<i64>) -> bool {
    match upper {
        KeyBound::Unbounded => true,
        KeyBound::Included(hi) => compare_rowid(key, hi) != Ordering::Greater,
        KeyBound::Excluded(hi) => compare_rowid(key, hi) == Ordering::Less,
    }
}

#[inline]
fn record_satisfies_lower<C: Collation>(
    key: &[RecordValue],
    lower: KeyBound<&[RecordValue]>,
    collation: &C,
) -> bool {
    match lower {
        KeyBound::Unbounded => true,
        KeyBound::Included(lo) => compare_record(key, lo, collation) != Ordering::Less,
        KeyBound::Excluded(lo) => compare_record(key, lo, collation) == Ordering::Greater,
    }
}

#[inline]
fn record_satisfies_upper<C: Collation>(
    key: &[RecordValue],
    upper: KeyBound<&[RecordValue]>,
    collation: &C,
) -> bool {
    match upper {
        KeyBound::Unbounded => true,
        KeyBound::Included(hi) => compare_record(key, hi, collation) != Ordering::Greater,
        KeyBound::Excluded(hi) => compare_record(key, hi, collation) == Ordering::Less,
    }
}

/// Parses the `(left_child, rowid)` of an `InteriorTable` cell at `idx`.
fn interior_table_cell(page: &SlottedPage, usable_size: usize, idx: usize) -> Result<(u32, i64), Error> {
    let slot = page.cells.get(idx).ok_or(Error::Corrupt)?;
    match parse_cell(page.kind, usable_size, &slot.data)? {
        ParsedCell::InteriorTable {
            left_child, rowid, ..
        } => Ok((left_child, rowid)),
        _ => Err(Error::Corrupt),
    }
}

/// Parses the `rowid` of a `LeafTable` cell at `idx`.
fn leaf_table_rowid(page: &SlottedPage, usable_size: usize, idx: usize) -> Result<i64, Error> {
    let slot = page.cells.get(idx).ok_or(Error::Corrupt)?;
    match parse_cell(page.kind, usable_size, &slot.data)? {
        ParsedCell::LeafTable { rowid, .. } => Ok(rowid),
        _ => Err(Error::Corrupt),
    }
}

/// Materializes `(rowid, payload)` for a `LeafTable` cell at `idx`.
fn read_leaf_table_entry<S: BTreePageStore>(
    store: &mut S,
    page: &SlottedPage,
    usable_size: usize,
    idx: usize,
) -> Result<(i64, Vec<u8>), Error> {
    let slot = page.cells.get(idx).ok_or(Error::Corrupt)?;
    let parsed = parse_cell(page.kind, usable_size, &slot.data)?;
    let rowid = match parsed {
        ParsedCell::LeafTable { rowid, .. } => rowid,
        _ => return Err(Error::Corrupt),
    };
    let (payload, _ov) = materialize_cell_payload(store, &parsed)?;
    Ok((rowid, payload))
}

/// Materializes `(record, payload)` for an `InteriorIndex` or `LeafIndex` cell.
struct ParsedIndexCell {
    record: Vec<RecordValue>,
    payload: Vec<u8>,
}

fn read_index_entry<S: BTreePageStore>(
    store: &mut S,
    page: &SlottedPage,
    usable_size: usize,
    idx: usize,
) -> Result<ParsedIndexCell, Error> {
    let slot = page.cells.get(idx).ok_or(Error::Corrupt)?;
    let parsed = parse_cell(page.kind, usable_size, &slot.data)?;
    if !matches!(
        parsed,
        ParsedCell::InteriorIndex { .. } | ParsedCell::LeafIndex { .. }
    ) {
        return Err(Error::Corrupt);
    }
    let (payload, _ov) = materialize_cell_payload(store, &parsed)?;
    let record = decode_record(&payload)?;
    Ok(ParsedIndexCell { record, payload })
}

/// Point lookup in a SQLite3 Table B+Tree (`0x05`/`0x0D`) by signed `rowid`.
///
/// Iteratively descends from `root` (bounded by `store.page_count()`), returning
/// `Ok(Some(payload))` (with any overflow chain materialized) if `target_rowid` exists,
/// `Ok(None)` if absent, or `Err(Error::Corrupt)` on corrupt/cyclic pages.
pub fn lookup_table<S: BTreePageStore>(
    store: &mut S,
    root: PageNo,
    target_rowid: i64,
) -> Result<Option<Vec<u8>>, Error> {
    let page_count = store.page_count();
    let usable_size = store_usable_size(store)?;
    let mut cur = root.get();
    let mut fuel = page_count as usize;

    loop {
        if fuel == 0 {
            return Err(Error::Corrupt);
        }
        fuel -= 1;

        let page = load_slotted_page(store, cur)?;
        if !page.kind.is_table() {
            return Err(Error::Corrupt);
        }

        if page.kind.is_interior() {
            let mut lo = 0usize;
            let mut hi = page.cells.len();
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                let (_child, key) = interior_table_cell(&page, usable_size, mid)?;
                if compare_rowid(target_rowid, key) != Ordering::Greater {
                    hi = mid;
                } else {
                    lo = mid + 1;
                }
            }
            cur = if lo < page.cells.len() {
                interior_table_cell(&page, usable_size, lo)?.0
            } else {
                page.right_most_child.ok_or(Error::Corrupt)?
            };
        } else {
            let mut lo = 0usize;
            let mut hi = page.cells.len();
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                let key = leaf_table_rowid(&page, usable_size, mid)?;
                match compare_rowid(target_rowid, key) {
                    Ordering::Equal => {
                        let (_r, payload) = read_leaf_table_entry(store, &page, usable_size, mid)?;
                        return Ok(Some(payload));
                    }
                    Ordering::Less => hi = mid,
                    Ordering::Greater => lo = mid + 1,
                }
            }
            return Ok(None);
        }
    }
}

/// Point lookup in a SQLite3 Index B-Tree (`0x02`/`0x0A`) by full index record key
/// (including the trailing rowid suffix) under `collation`.
///
/// Checks both interior and leaf pages, returning `Ok(Some(raw_record_bytes))` if found,
/// `Ok(None)` if absent, or `Err(Error::Corrupt)` on corrupt/cyclic pages.
pub fn lookup_index<S: BTreePageStore, C: Collation>(
    store: &mut S,
    root: PageNo,
    target_key: &[RecordValue],
    collation: &C,
) -> Result<Option<Vec<u8>>, Error> {
    let page_count = store.page_count();
    let usable_size = store_usable_size(store)?;
    let mut cur = root.get();
    let mut fuel = page_count as usize;

    loop {
        if fuel == 0 {
            return Err(Error::Corrupt);
        }
        fuel -= 1;

        let page = load_slotted_page(store, cur)?;
        if !page.kind.is_index() {
            return Err(Error::Corrupt);
        }

        let mut lo = 0usize;
        let mut hi = page.cells.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let entry = read_index_entry(store, &page, usable_size, mid)?;
            match compare_record(target_key, &entry.record, collation) {
                Ordering::Equal => return Ok(Some(entry.payload)),
                Ordering::Less => hi = mid,
                Ordering::Greater => lo = mid + 1,
            }
        }

        if page.kind.is_interior() {
            cur = if lo < page.cells.len() {
                let slot = page.cells.get(lo).ok_or(Error::Corrupt)?;
                match parse_cell(page.kind, usable_size, &slot.data)? {
                    ParsedCell::InteriorIndex { left_child, .. } => left_child,
                    _ => return Err(Error::Corrupt),
                }
            } else {
                page.right_most_child.ok_or(Error::Corrupt)?
            };
        } else {
            return Ok(None);
        }
    }
}

/// Convenience wrapper for [`lookup_index`] using [`BinaryCollation`].
pub fn lookup_index_binary<S: BTreePageStore>(
    store: &mut S,
    root: PageNo,
    target_key: &[RecordValue],
) -> Result<Option<Vec<u8>>, Error> {
    lookup_index(store, root, target_key, &BinaryCollation)
}

#[derive(Debug, Clone)]
struct CursorFrame {
    page_no: PageNo,
    page: SlottedPage,
    cell_idx: usize,
}

/// Arena-stacked, iterative ordered cursor for SQLite3 Table (`0x05`/`0x0D`) and
/// Index (`0x02`/`0x0A`) B-trees.
#[derive(Debug, Clone)]
pub struct BTreeCursor {
    root: PageNo,
    kind: TreeKind,
    max_depth: usize,
    stack: Vec<CursorFrame>,
    exhausted: bool,
}

impl BTreeCursor {
    /// Creates a new Table B+Tree cursor rooted at `root`, bounded to `max_depth` levels.
    pub fn new_table(root: PageNo, max_depth: usize) -> Self {
        Self {
            root,
            kind: TreeKind::Table,
            max_depth: if max_depth == 0 { 1 } else { max_depth },
            stack: Vec::new(),
            exhausted: true,
        }
    }

    /// Creates a new Index B-Tree cursor rooted at `root`, bounded to `max_depth` levels.
    pub fn new_index(root: PageNo, max_depth: usize) -> Self {
        Self {
            root,
            kind: TreeKind::Index,
            max_depth: if max_depth == 0 { 1 } else { max_depth },
            stack: Vec::new(),
            exhausted: true,
        }
    }

    /// Creates a cursor directly from a [`ValidatedTree`], setting `max_depth = tree.height + 1`.
    pub fn from_validated(tree: &ValidatedTree) -> Self {
        Self {
            root: tree.root,
            kind: tree.kind,
            max_depth: tree.height.saturating_add(1),
            stack: Vec::new(),
            exhausted: true,
        }
    }

    /// Returns the kind of B-tree this cursor traverses.
    pub fn kind(&self) -> TreeKind {
        self.kind
    }

    /// Returns the current stack depth (`<= tree.height + 1`).
    pub fn depth(&self) -> usize {
        self.stack.len()
    }

    /// Returns the page number of the frame currently at the top of the cursor stack.
    pub fn current_page(&self) -> Option<PageNo> {
        self.stack.last().map(|f| f.page_no)
    }

    /// Returns `true` if the cursor is not positioned at a valid entry.
    pub fn is_exhausted(&self) -> bool {
        self.exhausted || self.stack.is_empty()
    }

    /// Positions a Table B+Tree cursor at the first entry satisfying `lower`.
    /// Returns `Ok(true)` if positioned at an entry, `Ok(false)` if none match.
    pub fn seek_table<S: BTreePageStore>(
        &mut self,
        store: &mut S,
        lower: KeyBound<i64>,
    ) -> Result<bool, Error> {
        if self.kind != TreeKind::Table {
            return Err(Error::Corrupt);
        }
        let usable_size = store_usable_size(store)?;
        self.stack.clear();
        self.exhausted = true;

        let mut cur = self.root.get();
        loop {
            if self.stack.len() >= self.max_depth {
                return Err(Error::Corrupt);
            }
            let page = load_slotted_page(store, cur)?;
            if !page.kind.is_table() {
                return Err(Error::Corrupt);
            }

            if page.kind.is_interior() {
                let mut lo = 0usize;
                let mut hi = page.cells.len();
                while lo < hi {
                    let mid = lo + (hi - lo) / 2;
                    let (_child, key) = interior_table_cell(&page, usable_size, mid)?;
                    if rowid_satisfies_lower(key, lower) {
                        hi = mid;
                    } else {
                        lo = mid + 1;
                    }
                }
                let next_child = if lo < page.cells.len() {
                    interior_table_cell(&page, usable_size, lo)?.0
                } else {
                    page.right_most_child.ok_or(Error::Corrupt)?
                };
                self.stack.push(CursorFrame {
                    page_no: page_id(cur)?,
                    page,
                    cell_idx: lo,
                });
                cur = next_child;
            } else {
                let mut lo = 0usize;
                let mut hi = page.cells.len();
                while lo < hi {
                    let mid = lo + (hi - lo) / 2;
                    let key = leaf_table_rowid(&page, usable_size, mid)?;
                    if rowid_satisfies_lower(key, lower) {
                        hi = mid;
                    } else {
                        lo = mid + 1;
                    }
                }
                if lo < page.cells.len() {
                    self.stack.push(CursorFrame {
                        page_no: page_id(cur)?,
                        page,
                        cell_idx: lo,
                    });
                    self.exhausted = false;
                    return Ok(true);
                }
                // All keys on this leaf are < lower (possible if separator > max leaf key);
                // advance to the next non-empty leaf in order.
                self.stack.push(CursorFrame {
                    page_no: page_id(cur)?,
                    page,
                    cell_idx: lo,
                });
                self.advance_table_leaf(store, usable_size)?;
                return Ok(!self.is_exhausted());
            }
        }
    }

    /// Yields the current `(rowid, payload)` entry and advances the Table cursor to the next entry.
    pub fn next_table<S: BTreePageStore>(
        &mut self,
        store: &mut S,
    ) -> Result<Option<TableEntry>, Error> {
        if self.kind != TreeKind::Table {
            return Err(Error::Corrupt);
        }
        if self.is_exhausted() {
            return Ok(None);
        }
        let usable_size = store_usable_size(store)?;
        let entry = {
            let top = self.stack.last().ok_or(Error::Corrupt)?;
            if !top.page.kind.is_leaf() || top.cell_idx >= top.page.cells.len() {
                return Err(Error::Corrupt);
            }
            read_leaf_table_entry(store, &top.page, usable_size, top.cell_idx)?
        };
        self.advance_table_leaf(store, usable_size)?;
        Ok(Some(entry))
    }

    /// Advances a Table cursor from its current leaf position to the next leaf entry.
    fn advance_table_leaf<S: BTreePageStore>(
        &mut self,
        store: &mut S,
        usable_size: usize,
    ) -> Result<(), Error> {
        // Fast path: advance within the current leaf page.
        if let Some(top) = self.stack.last_mut() {
            if top.page.kind.is_leaf() && top.cell_idx + 1 < top.page.cells.len() {
                top.cell_idx += 1;
                self.exhausted = false;
                return Ok(());
            }
        }

        // Pop the finished leaf and climb up until an interior frame has a next child.
        loop {
            self.stack.pop();
            while let Some(parent) = self.stack.last() {
                if parent.cell_idx < parent.page.cells.len() {
                    break;
                }
                self.stack.pop();
            }

            let next_child = match self.stack.last_mut() {
                None => {
                    self.exhausted = true;
                    return Ok(());
                }
                Some(parent) => {
                    parent.cell_idx += 1;
                    if parent.cell_idx < parent.page.cells.len() {
                        interior_table_cell(&parent.page, usable_size, parent.cell_idx)?.0
                    } else {
                        parent.page.right_most_child.ok_or(Error::Corrupt)?
                    }
                }
            };

            // Descend leftmost from `next_child` to a leaf page.
            let mut cur = next_child;
            loop {
                if self.stack.len() >= self.max_depth {
                    return Err(Error::Corrupt);
                }
                let page = load_slotted_page(store, cur)?;
                if !page.kind.is_table() {
                    return Err(Error::Corrupt);
                }
                if page.kind.is_interior() {
                    let child = if !page.cells.is_empty() {
                        interior_table_cell(&page, usable_size, 0)?.0
                    } else {
                        page.right_most_child.ok_or(Error::Corrupt)?
                    };
                    self.stack.push(CursorFrame {
                        page_no: page_id(cur)?,
                        page,
                        cell_idx: 0,
                    });
                    cur = child;
                } else {
                    let has_cells = !page.cells.is_empty();
                    self.stack.push(CursorFrame {
                        page_no: page_id(cur)?,
                        page,
                        cell_idx: 0,
                    });
                    if has_cells {
                        self.exhausted = false;
                        return Ok(());
                    }
                    // Empty leaf: loop around to pop it and try next sibling.
                    break;
                }
            }
        }
    }

    /// Positions an Index B-Tree cursor at the first in-order entry satisfying `lower`.
    /// Returns `Ok(true)` if positioned at an entry, `Ok(false)` if none match.
    pub fn seek_index<S: BTreePageStore, C: Collation>(
        &mut self,
        store: &mut S,
        lower: KeyBound<&[RecordValue]>,
        collation: &C,
    ) -> Result<bool, Error> {
        if self.kind != TreeKind::Index {
            return Err(Error::Corrupt);
        }
        let usable_size = store_usable_size(store)?;
        self.stack.clear();
        self.exhausted = true;

        let mut cur = self.root.get();
        loop {
            if self.stack.len() >= self.max_depth {
                return Err(Error::Corrupt);
            }
            let page = load_slotted_page(store, cur)?;
            if !page.kind.is_index() {
                return Err(Error::Corrupt);
            }

            let mut lo = 0usize;
            let mut hi = page.cells.len();
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                let entry = read_index_entry(store, &page, usable_size, mid)?;
                if record_satisfies_lower(&entry.record, lower, collation) {
                    hi = mid;
                } else {
                    lo = mid + 1;
                }
            }

            if page.kind.is_interior() {
                let next_child = if lo < page.cells.len() {
                    let slot = page.cells.get(lo).ok_or(Error::Corrupt)?;
                    match parse_cell(page.kind, usable_size, &slot.data)? {
                        ParsedCell::InteriorIndex { left_child, .. } => left_child,
                        _ => return Err(Error::Corrupt),
                    }
                } else {
                    page.right_most_child.ok_or(Error::Corrupt)?
                };
                self.stack.push(CursorFrame {
                    page_no: page_id(cur)?,
                    page,
                    cell_idx: lo,
                });
                cur = next_child;
            } else {
                if lo < page.cells.len() {
                    self.stack.push(CursorFrame {
                        page_no: page_id(cur)?,
                        page,
                        cell_idx: lo,
                    });
                    self.exhausted = false;
                    return Ok(true);
                }
                // No matching entry in this leaf; pop up to the first ancestor interior
                // frame with `cell_idx < cells.len()`, which is the exact next in-order entry.
                while let Some(parent) = self.stack.last() {
                    if parent.cell_idx < parent.page.cells.len() {
                        self.exhausted = false;
                        return Ok(true);
                    }
                    self.stack.pop();
                }
                self.exhausted = true;
                return Ok(false);
            }
        }
    }

    /// Yields the current `(decoded_record, raw_payload)` entry and advances the Index
    /// cursor in strict ascending order (visiting both interior and leaf entries in-order).
    pub fn next_index<S: BTreePageStore>(
        &mut self,
        store: &mut S,
    ) -> Result<Option<IndexEntry>, Error> {
        if self.kind != TreeKind::Index {
            return Err(Error::Corrupt);
        }
        if self.is_exhausted() {
            return Ok(None);
        }
        let usable_size = store_usable_size(store)?;
        let (rec, payload, is_leaf) = {
            let top = self.stack.last().ok_or(Error::Corrupt)?;
            if top.cell_idx >= top.page.cells.len() {
                return Err(Error::Corrupt);
            }
            let entry = read_index_entry(store, &top.page, usable_size, top.cell_idx)?;
            (entry.record, entry.payload, top.page.kind.is_leaf())
        };
        self.advance_index(store, usable_size, is_leaf)?;
        Ok(Some((rec, payload)))
    }

    fn advance_index<S: BTreePageStore>(
        &mut self,
        store: &mut S,
        usable_size: usize,
        was_leaf: bool,
    ) -> Result<(), Error> {
        if was_leaf {
            if let Some(top) = self.stack.last_mut() {
                if top.cell_idx + 1 < top.page.cells.len() {
                    top.cell_idx += 1;
                    self.exhausted = false;
                    return Ok(());
                }
            }
            // Leaf exhausted: pop leaf and climb to the nearest ancestor interior entry.
            self.stack.pop();
            while let Some(parent) = self.stack.last() {
                if parent.cell_idx < parent.page.cells.len() {
                    self.exhausted = false;
                    return Ok(());
                }
                self.stack.pop();
            }
            self.exhausted = true;
            return Ok(());
        }

        // Top of stack is an interior page whose `cell_idx` was just yielded.
        // Advance `cell_idx` and descend leftmost into the right-adjacent child.
        let next_child = {
            let top = self.stack.last_mut().ok_or(Error::Corrupt)?;
            top.cell_idx += 1;
            if top.cell_idx < top.page.cells.len() {
                let slot = top.page.cells.get(top.cell_idx).ok_or(Error::Corrupt)?;
                match parse_cell(top.page.kind, usable_size, &slot.data)? {
                    ParsedCell::InteriorIndex { left_child, .. } => left_child,
                    _ => return Err(Error::Corrupt),
                }
            } else {
                top.page.right_most_child.ok_or(Error::Corrupt)?
            }
        };

        let mut cur = next_child;
        loop {
            if self.stack.len() >= self.max_depth {
                return Err(Error::Corrupt);
            }
            let page = load_slotted_page(store, cur)?;
            if !page.kind.is_index() {
                return Err(Error::Corrupt);
            }
            if page.kind.is_interior() {
                let child = if !page.cells.is_empty() {
                    match parse_cell(page.kind, usable_size, &page.cells[0].data)? {
                        ParsedCell::InteriorIndex { left_child, .. } => left_child,
                        _ => return Err(Error::Corrupt),
                    }
                } else {
                    page.right_most_child.ok_or(Error::Corrupt)?
                };
                self.stack.push(CursorFrame {
                    page_no: page_id(cur)?,
                    page,
                    cell_idx: 0,
                });
                cur = child;
            } else {
                if !page.cells.is_empty() {
                    self.stack.push(CursorFrame {
                        page_no: page_id(cur)?,
                        page,
                        cell_idx: 0,
                    });
                    self.exhausted = false;
                    return Ok(());
                }
                // Empty leaf: climb back up to next ancestor interior entry.
                while let Some(parent) = self.stack.last() {
                    if parent.cell_idx < parent.page.cells.len() {
                        self.exhausted = false;
                        return Ok(());
                    }
                    self.stack.pop();
                }
                self.exhausted = true;
                return Ok(());
            }
        }
    }
}

/// Ordered range scan over a SQLite3 Table B+Tree (`0x05`/`0x0D`), returning all
/// `(rowid, payload)` pairs with `rowid` in `[lower, upper]` in ascending `rowid` order.
pub fn scan_table<S: BTreePageStore>(
    store: &mut S,
    root: PageNo,
    lower: KeyBound<i64>,
    upper: KeyBound<i64>,
) -> Result<Vec<TableEntry>, Error> {
    let max_depth = (store.page_count() as usize).saturating_add(1);
    let mut cursor = BTreeCursor::new_table(root, max_depth);
    let mut out = Vec::new();
    if !cursor.seek_table(store, lower)? {
        return Ok(out);
    }
    while let Some((rowid, payload)) = cursor.next_table(store)? {
        if !rowid_satisfies_upper(rowid, upper) {
            break;
        }
        out.push((rowid, payload));
    }
    Ok(out)
}

/// Ordered range scan over a SQLite3 Index B-Tree (`0x02`/`0x0A`), returning all
/// `(decoded_record, raw_payload)` pairs within `[lower, upper]` in ascending `collation` order.
pub fn scan_index<S: BTreePageStore, C: Collation>(
    store: &mut S,
    root: PageNo,
    lower: KeyBound<&[RecordValue]>,
    upper: KeyBound<&[RecordValue]>,
    collation: &C,
) -> Result<Vec<IndexEntry>, Error> {
    let max_depth = (store.page_count() as usize).saturating_add(1);
    let mut cursor = BTreeCursor::new_index(root, max_depth);
    let mut out = Vec::new();
    if !cursor.seek_index(store, lower, collation)? {
        return Ok(out);
    }
    while let Some((rec, payload)) = cursor.next_index(store)? {
        if !record_satisfies_upper(&rec, upper, collation) {
            break;
        }
        out.push((rec, payload));
    }
    Ok(out)
}

/// Convenience wrapper for [`scan_index`] using [`BinaryCollation`].
pub fn scan_index_binary<S: BTreePageStore>(
    store: &mut S,
    root: PageNo,
    lower: KeyBound<&[RecordValue]>,
    upper: KeyBound<&[RecordValue]>,
) -> Result<Vec<IndexEntry>, Error> {
    scan_index(store, root, lower, upper, &BinaryCollation)
}
