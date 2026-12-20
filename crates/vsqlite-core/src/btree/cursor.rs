//! Arena-stacked, iterative SQLite3 B-tree lookup, seek, next, and range-scan cursors.
//!
//! Supports both **Table B+Trees** (`0x05`/`0x0D`, `i64` rowid keys, leaf payloads) and
//! **Index B-Trees** (`0x02`/`0x0A`, full SQLite3 record keys on both interior and leaf
//! pages) over any [`BTreePageStore`] (including WAL-first [`PagerPageStore`]),
//! operating zero-copy over borrowed pages and materializing overflow payloads cleanly
//! via Phase 2.2 without recursion or `unsafe`.

use alloc::vec::Vec;
use core::cmp::Ordering;

use crate::btree::arena::page_id;
use crate::btree::cell::{PageKind, ParsedCell};
use crate::btree::key::{compare_record, compare_rowid, BinaryCollation, Collation};
use crate::btree::tree::{
    materialize_cell_payload, store_usable_size, with_raw_page, BTreePageStore, TreeKind,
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

enum RawPayload {
    Inline(Vec<u8>),
    Overflow {
        total_payload_len: u64,
        inline: Vec<u8>,
        overflow_page: u32,
    },
}

fn finish_raw_payload<S: BTreePageStore>(
    store: &mut S,
    raw: RawPayload,
) -> Result<Vec<u8>, Error> {
    match raw {
        RawPayload::Inline(bytes) => Ok(bytes),
        RawPayload::Overflow {
            total_payload_len,
            inline,
            overflow_page,
        } => {
            let synth = ParsedCell::LeafTable {
                total_payload_len,
                rowid: 0,
                inline_payload: &inline,
                overflow_page: Some(overflow_page),
                byte_len: 0,
            };
            let (payload, _ov) = materialize_cell_payload(store, &synth)?;
            Ok(payload)
        }
    }
}

/// Materializes `(rowid, payload)` for a `LeafTable` cell at `idx` on `page_no`.
fn read_leaf_table_entry<S: BTreePageStore>(
    store: &mut S,
    page_no: u32,
    idx: usize,
) -> Result<TableEntry, Error> {
    let (rowid, raw_payload) = with_raw_page(store, page_no, |raw| {
        if raw.kind() != PageKind::LeafTable {
            return Err(Error::Corrupt);
        }
        match raw.parse_cell_at(idx)? {
            ParsedCell::LeafTable {
                total_payload_len,
                rowid,
                inline_payload,
                overflow_page,
                ..
            } => {
                let rp = match overflow_page {
                    None => RawPayload::Inline(inline_payload.to_vec()),
                    Some(ov) => RawPayload::Overflow {
                        total_payload_len,
                        inline: inline_payload.to_vec(),
                        overflow_page: ov,
                    },
                };
                Ok((rowid, rp))
            }
            _ => Err(Error::Corrupt),
        }
    })?;
    let payload = finish_raw_payload(store, raw_payload)?;
    Ok((rowid, payload))
}

/// Materializes `(record, payload)` for an `InteriorIndex` or `LeafIndex` cell on `page_no`.
struct ParsedIndexCell {
    record: Vec<RecordValue>,
    payload: Vec<u8>,
}

fn read_index_entry<S: BTreePageStore>(
    store: &mut S,
    page_no: u32,
    idx: usize,
) -> Result<ParsedIndexCell, Error> {
    enum Extracted {
        Inline(Vec<RecordValue>, Vec<u8>),
        Overflow {
            total_payload_len: u64,
            inline: Vec<u8>,
            overflow_page: u32,
        },
    }

    let extracted = with_raw_page(store, page_no, |raw| {
        if !raw.kind().is_index() {
            return Err(Error::Corrupt);
        }
        let parsed = raw.parse_cell_at(idx)?;
        let (total_payload_len, inline_payload, overflow_page) = match parsed {
            ParsedCell::InteriorIndex {
                total_payload_len,
                inline_payload,
                overflow_page,
                ..
            }
            | ParsedCell::LeafIndex {
                total_payload_len,
                inline_payload,
                overflow_page,
                ..
            } => (total_payload_len, inline_payload, overflow_page),
            _ => return Err(Error::Corrupt),
        };
        match overflow_page {
            None => {
                let record = decode_record(inline_payload)?;
                Ok(Extracted::Inline(record, inline_payload.to_vec()))
            }
            Some(ov) => Ok(Extracted::Overflow {
                total_payload_len,
                inline: inline_payload.to_vec(),
                overflow_page: ov,
            }),
        }
    })?;

    match extracted {
        Extracted::Inline(record, payload) => Ok(ParsedIndexCell { record, payload }),
        Extracted::Overflow {
            total_payload_len,
            inline,
            overflow_page,
        } => {
            let synth = ParsedCell::LeafIndex {
                total_payload_len,
                inline_payload: &inline,
                overflow_page: Some(overflow_page),
                byte_len: 0,
            };
            let (payload, _ov) = materialize_cell_payload(store, &synth)?;
            let record = decode_record(&payload)?;
            Ok(ParsedIndexCell { record, payload })
        }
    }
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
    let _usable = store_usable_size(store)?;
    let mut cur = root.get();
    let mut fuel = page_count as usize;

    enum Step {
        Descend(u32),
        NotFound,
        FoundInline(Vec<u8>),
        FoundOverflow {
            total_payload_len: u64,
            inline: Vec<u8>,
            overflow_page: u32,
        },
    }

    loop {
        if fuel == 0 {
            return Err(Error::Corrupt);
        }
        fuel -= 1;

        let step = with_raw_page(store, cur, |raw| {
            if !raw.kind().is_table() {
                return Err(Error::Corrupt);
            }
            if raw.kind().is_interior() {
                let lo = raw.binary_search_interior_table(target_rowid)?;
                let next = if lo < raw.cell_count() {
                    raw.interior_table_cell(lo)?.0
                } else {
                    raw.right_most_child().ok_or(Error::Corrupt)?
                };
                Ok(Step::Descend(next))
            } else {
                let (mid, found) = raw.binary_search_leaf_table(target_rowid)?;
                if !found {
                    return Ok(Step::NotFound);
                }
                match raw.parse_cell_at(mid)? {
                    ParsedCell::LeafTable {
                        total_payload_len,
                        inline_payload,
                        overflow_page,
                        ..
                    } => match overflow_page {
                        None => Ok(Step::FoundInline(inline_payload.to_vec())),
                        Some(ov) => Ok(Step::FoundOverflow {
                            total_payload_len,
                            inline: inline_payload.to_vec(),
                            overflow_page: ov,
                        }),
                    },
                    _ => Err(Error::Corrupt),
                }
            }
        })?;

        match step {
            Step::Descend(next) => cur = next,
            Step::NotFound => return Ok(None),
            Step::FoundInline(payload) => return Ok(Some(payload)),
            Step::FoundOverflow {
                total_payload_len,
                inline,
                overflow_page,
            } => {
                let payload = finish_raw_payload(
                    store,
                    RawPayload::Overflow {
                        total_payload_len,
                        inline,
                        overflow_page,
                    },
                )?;
                return Ok(Some(payload));
            }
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
    let _usable = store_usable_size(store)?;
    let mut cur = root.get();
    let mut fuel = page_count as usize;

    enum Step {
        Found(Vec<u8>),
        NotFound,
        Descend(u32),
        /// Slow path: binary search encountered an overflow index cell at `mid`.
        NeedOverflowBinarySearch {
            lo: usize,
            hi: usize,
            is_interior: bool,
            cell_count: usize,
            right_most_child: Option<u32>,
        },
    }

    loop {
        if fuel == 0 {
            return Err(Error::Corrupt);
        }
        fuel -= 1;

        let step = with_raw_page(store, cur, |raw| {
            if !raw.kind().is_index() {
                return Err(Error::Corrupt);
            }
            let cell_count = raw.cell_count();
            let is_interior = raw.kind().is_interior();
            let mut lo = 0usize;
            let mut hi = cell_count;
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                let parsed = raw.parse_cell_at(mid)?;
                let (_total, inline, ov) = parsed.payload_info().ok_or(Error::Corrupt)?;
                if ov.is_some() {
                    return Ok(Step::NeedOverflowBinarySearch {
                        lo,
                        hi,
                        is_interior,
                        cell_count,
                        right_most_child: raw.right_most_child(),
                    });
                }
                let record = decode_record(inline)?;
                match compare_record(target_key, &record, collation) {
                    Ordering::Equal => return Ok(Step::Found(inline.to_vec())),
                    Ordering::Less => hi = mid,
                    Ordering::Greater => lo = mid + 1,
                }
            }
            if is_interior {
                let next = if lo < cell_count {
                    raw.interior_index_left_child(lo)?
                } else {
                    raw.right_most_child().ok_or(Error::Corrupt)?
                };
                Ok(Step::Descend(next))
            } else {
                Ok(Step::NotFound)
            }
        })?;

        match step {
            Step::Found(payload) => return Ok(Some(payload)),
            Step::NotFound => return Ok(None),
            Step::Descend(next) => cur = next,
            Step::NeedOverflowBinarySearch {
                mut lo,
                mut hi,
                is_interior,
                cell_count,
                right_most_child,
            } => {
                while lo < hi {
                    let mid = lo + (hi - lo) / 2;
                    let entry = read_index_entry(store, cur, mid)?;
                    match compare_record(target_key, &entry.record, collation) {
                        Ordering::Equal => return Ok(Some(entry.payload)),
                        Ordering::Less => hi = mid,
                        Ordering::Greater => lo = mid + 1,
                    }
                }
                if is_interior {
                    cur = if lo < cell_count {
                        with_raw_page(store, cur, |raw| raw.interior_index_left_child(lo))?
                    } else {
                        right_most_child.ok_or(Error::Corrupt)?
                    };
                } else {
                    return Ok(None);
                }
            }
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

#[derive(Debug, Clone, Copy)]
struct CursorFrame {
    page_no: PageNo,
    kind: PageKind,
    cell_count: usize,
    right_most_child: Option<u32>,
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
        let _usable = store_usable_size(store)?;
        self.stack.clear();
        self.exhausted = true;

        let mut cur = self.root.get();
        loop {
            if self.stack.len() >= self.max_depth {
                return Err(Error::Corrupt);
            }
            let (frame, next_child) = with_raw_page(store, cur, |raw| {
                if !raw.kind().is_table() {
                    return Err(Error::Corrupt);
                }
                let cell_count = raw.cell_count();
                if raw.kind().is_interior() {
                    let mut lo = 0usize;
                    let mut hi = cell_count;
                    while lo < hi {
                        let mid = lo + (hi - lo) / 2;
                        let (_child, key) = raw.interior_table_cell(mid)?;
                        if rowid_satisfies_lower(key, lower) {
                            hi = mid;
                        } else {
                            lo = mid + 1;
                        }
                    }
                    let next = if lo < cell_count {
                        raw.interior_table_cell(lo)?.0
                    } else {
                        raw.right_most_child().ok_or(Error::Corrupt)?
                    };
                    Ok((
                        CursorFrame {
                            page_no: page_id(cur)?,
                            kind: raw.kind(),
                            cell_count,
                            right_most_child: raw.right_most_child(),
                            cell_idx: lo,
                        },
                        Some(next),
                    ))
                } else {
                    let mut lo = 0usize;
                    let mut hi = cell_count;
                    while lo < hi {
                        let mid = lo + (hi - lo) / 2;
                        let key = raw.leaf_table_rowid(mid)?;
                        if rowid_satisfies_lower(key, lower) {
                            hi = mid;
                        } else {
                            lo = mid + 1;
                        }
                    }
                    Ok((
                        CursorFrame {
                            page_no: page_id(cur)?,
                            kind: raw.kind(),
                            cell_count,
                            right_most_child: None,
                            cell_idx: lo,
                        },
                        None,
                    ))
                }
            })?;

            if let Some(next) = next_child {
                self.stack.push(frame);
                cur = next;
            } else {
                let positioned = frame.cell_idx < frame.cell_count;
                self.stack.push(frame);
                if positioned {
                    self.exhausted = false;
                    return Ok(true);
                }
                // All keys on this leaf are < lower (possible if separator > max leaf key);
                // advance to the next non-empty leaf in order.
                self.advance_table_leaf(store)?;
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
        let (page_no, cell_idx) = {
            let top = self.stack.last().ok_or(Error::Corrupt)?;
            if !top.kind.is_leaf() || top.cell_idx >= top.cell_count {
                return Err(Error::Corrupt);
            }
            (top.page_no.get(), top.cell_idx)
        };
        let entry = read_leaf_table_entry(store, page_no, cell_idx)?;
        self.advance_table_leaf(store)?;
        Ok(Some(entry))
    }

    /// Advances a Table cursor from its current leaf position to the next leaf entry.
    fn advance_table_leaf<S: BTreePageStore>(&mut self, store: &mut S) -> Result<(), Error> {
        // Fast path: advance within the current leaf page.
        if let Some(top) = self.stack.last_mut() {
            if top.kind.is_leaf() && top.cell_idx + 1 < top.cell_count {
                top.cell_idx += 1;
                self.exhausted = false;
                return Ok(());
            }
        }

        // Pop the finished leaf and climb up until an interior frame has a next child.
        self.advance_to_next_table_leaf(store)
    }

    /// Pops the current leaf and positions the cursor at cell 0 of the next non-empty leaf.
    fn advance_to_next_table_leaf<S: BTreePageStore>(
        &mut self,
        store: &mut S,
    ) -> Result<(), Error> {
        loop {
            self.stack.pop();
            while let Some(parent) = self.stack.last() {
                if parent.cell_idx < parent.cell_count {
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
                    if parent.cell_idx < parent.cell_count {
                        let pno = parent.page_no.get();
                        let idx = parent.cell_idx;
                        with_raw_page(store, pno, |raw| Ok(raw.interior_table_cell(idx)?.0))?
                    } else {
                        parent.right_most_child.ok_or(Error::Corrupt)?
                    }
                }
            };

            // Descend leftmost from `next_child` to a leaf page.
            let mut cur = next_child;
            loop {
                if self.stack.len() >= self.max_depth {
                    return Err(Error::Corrupt);
                }
                let (frame, next_opt) = with_raw_page(store, cur, |raw| {
                    if !raw.kind().is_table() {
                        return Err(Error::Corrupt);
                    }
                    let cell_count = raw.cell_count();
                    if raw.kind().is_interior() {
                        let child = if cell_count > 0 {
                            raw.interior_table_cell(0)?.0
                        } else {
                            raw.right_most_child().ok_or(Error::Corrupt)?
                        };
                        Ok((
                            CursorFrame {
                                page_no: page_id(cur)?,
                                kind: raw.kind(),
                                cell_count,
                                right_most_child: raw.right_most_child(),
                                cell_idx: 0,
                            },
                            Some(child),
                        ))
                    } else {
                        Ok((
                            CursorFrame {
                                page_no: page_id(cur)?,
                                kind: raw.kind(),
                                cell_count,
                                right_most_child: None,
                                cell_idx: 0,
                            },
                            None,
                        ))
                    }
                })?;

                self.stack.push(frame);
                if let Some(child) = next_opt {
                    cur = child;
                } else {
                    if frame.cell_count > 0 {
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
        let _usable = store_usable_size(store)?;
        self.stack.clear();
        self.exhausted = true;

        enum SeekPage {
            Done {
                frame: CursorFrame,
                next_child: Option<u32>,
            },
            NeedOverflow {
                lo: usize,
                hi: usize,
                kind: PageKind,
                cell_count: usize,
                right_most_child: Option<u32>,
            },
        }

        let mut cur = self.root.get();
        loop {
            if self.stack.len() >= self.max_depth {
                return Err(Error::Corrupt);
            }

            let step = with_raw_page(store, cur, |raw| {
                if !raw.kind().is_index() {
                    return Err(Error::Corrupt);
                }
                let kind = raw.kind();
                let cell_count = raw.cell_count();
                let right_most_child = raw.right_most_child();
                let mut lo = 0usize;
                let mut hi = cell_count;
                while lo < hi {
                    let mid = lo + (hi - lo) / 2;
                    let parsed = raw.parse_cell_at(mid)?;
                    let (_total, inline, ov) = parsed.payload_info().ok_or(Error::Corrupt)?;
                    if ov.is_some() {
                        return Ok(SeekPage::NeedOverflow {
                            lo,
                            hi,
                            kind,
                            cell_count,
                            right_most_child,
                        });
                    }
                    let record = decode_record(inline)?;
                    if record_satisfies_lower(&record, lower, collation) {
                        hi = mid;
                    } else {
                        lo = mid + 1;
                    }
                }
                let next_child = if kind.is_interior() {
                    let next = if lo < cell_count {
                        raw.interior_index_left_child(lo)?
                    } else {
                        right_most_child.ok_or(Error::Corrupt)?
                    };
                    Some(next)
                } else {
                    None
                };
                Ok(SeekPage::Done {
                    frame: CursorFrame {
                        page_no: page_id(cur)?,
                        kind,
                        cell_count,
                        right_most_child,
                        cell_idx: lo,
                    },
                    next_child,
                })
            })?;

            let (frame, next_child) = match step {
                SeekPage::Done { frame, next_child } => (frame, next_child),
                SeekPage::NeedOverflow {
                    mut lo,
                    mut hi,
                    kind,
                    cell_count,
                    right_most_child,
                } => {
                    while lo < hi {
                        let mid = lo + (hi - lo) / 2;
                        let entry = read_index_entry(store, cur, mid)?;
                        if record_satisfies_lower(&entry.record, lower, collation) {
                            hi = mid;
                        } else {
                            lo = mid + 1;
                        }
                    }
                    let next_child = if kind.is_interior() {
                        let next = if lo < cell_count {
                            with_raw_page(store, cur, |raw| raw.interior_index_left_child(lo))?
                        } else {
                            right_most_child.ok_or(Error::Corrupt)?
                        };
                        Some(next)
                    } else {
                        None
                    };
                    (
                        CursorFrame {
                            page_no: page_id(cur)?,
                            kind,
                            cell_count,
                            right_most_child,
                            cell_idx: lo,
                        },
                        next_child,
                    )
                }
            };

            if let Some(next) = next_child {
                self.stack.push(frame);
                cur = next;
            } else {
                if frame.cell_idx < frame.cell_count {
                    self.stack.push(frame);
                    self.exhausted = false;
                    return Ok(true);
                }
                // No matching entry in this leaf; pop up to the first ancestor interior
                // frame with `cell_idx < cell_count`, which is the exact next in-order entry.
                while let Some(parent) = self.stack.last() {
                    if parent.cell_idx < parent.cell_count {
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
        let (page_no, cell_idx, is_leaf) = {
            let top = self.stack.last().ok_or(Error::Corrupt)?;
            if top.cell_idx >= top.cell_count {
                return Err(Error::Corrupt);
            }
            (top.page_no.get(), top.cell_idx, top.kind.is_leaf())
        };
        let entry = read_index_entry(store, page_no, cell_idx)?;
        self.advance_index(store, is_leaf)?;
        Ok(Some((entry.record, entry.payload)))
    }

    fn advance_index<S: BTreePageStore>(
        &mut self,
        store: &mut S,
        was_leaf: bool,
    ) -> Result<(), Error> {
        if was_leaf {
            if let Some(top) = self.stack.last_mut() {
                if top.cell_idx + 1 < top.cell_count {
                    top.cell_idx += 1;
                    self.exhausted = false;
                    return Ok(());
                }
            }
            // Leaf exhausted: pop leaf and climb to the nearest ancestor interior entry.
            self.stack.pop();
            while let Some(parent) = self.stack.last() {
                if parent.cell_idx < parent.cell_count {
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
            if top.cell_idx < top.cell_count {
                let pno = top.page_no.get();
                let idx = top.cell_idx;
                with_raw_page(store, pno, |raw| raw.interior_index_left_child(idx))?
            } else {
                top.right_most_child.ok_or(Error::Corrupt)?
            }
        };

        let mut cur = next_child;
        loop {
            if self.stack.len() >= self.max_depth {
                return Err(Error::Corrupt);
            }
            let (frame, next_opt) = with_raw_page(store, cur, |raw| {
                if !raw.kind().is_index() {
                    return Err(Error::Corrupt);
                }
                let cell_count = raw.cell_count();
                if raw.kind().is_interior() {
                    let child = if cell_count > 0 {
                        raw.interior_index_left_child(0)?
                    } else {
                        raw.right_most_child().ok_or(Error::Corrupt)?
                    };
                    Ok((
                        CursorFrame {
                            page_no: page_id(cur)?,
                            kind: raw.kind(),
                            cell_count,
                            right_most_child: raw.right_most_child(),
                            cell_idx: 0,
                        },
                        Some(child),
                    ))
                } else {
                    Ok((
                        CursorFrame {
                            page_no: page_id(cur)?,
                            kind: raw.kind(),
                            cell_count,
                            right_most_child: None,
                            cell_idx: 0,
                        },
                        None,
                    ))
                }
            })?;

            if let Some(child) = next_opt {
                self.stack.push(frame);
                cur = child;
            } else {
                if frame.cell_count > 0 {
                    self.stack.push(frame);
                    self.exhausted = false;
                    return Ok(());
                }
                // Empty leaf: climb back up to next ancestor interior entry.
                while let Some(parent) = self.stack.last() {
                    if parent.cell_idx < parent.cell_count {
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

    enum LeafBatch {
        ReachedUpper,
        ExhaustedLeaf,
        OverflowCell {
            idx: usize,
            rowid: i64,
            total_payload_len: u64,
            inline: Vec<u8>,
            overflow_page: u32,
        },
    }

    while !cursor.is_exhausted() {
        let (page_no, start_idx, cell_count) = {
            let top = cursor.stack.last().ok_or(Error::Corrupt)?;
            if !top.kind.is_leaf() || top.cell_idx >= top.cell_count {
                return Err(Error::Corrupt);
            }
            (top.page_no.get(), top.cell_idx, top.cell_count)
        };

        let batch = with_raw_page(store, page_no, |raw| {
            if raw.kind() != PageKind::LeafTable {
                return Err(Error::Corrupt);
            }
            let mut idx = start_idx;
            while idx < cell_count {
                match raw.parse_cell_at(idx)? {
                    ParsedCell::LeafTable {
                        total_payload_len,
                        rowid,
                        inline_payload,
                        overflow_page,
                        ..
                    } => {
                        if !rowid_satisfies_upper(rowid, upper) {
                            return Ok(LeafBatch::ReachedUpper);
                        }
                        match overflow_page {
                            None => {
                                out.push((rowid, inline_payload.to_vec()));
                                idx += 1;
                            }
                            Some(ov) => {
                                return Ok(LeafBatch::OverflowCell {
                                    idx,
                                    rowid,
                                    total_payload_len,
                                    inline: inline_payload.to_vec(),
                                    overflow_page: ov,
                                });
                            }
                        }
                    }
                    _ => return Err(Error::Corrupt),
                }
            }
            Ok(LeafBatch::ExhaustedLeaf)
        })?;

        match batch {
            LeafBatch::ReachedUpper => break,
            LeafBatch::ExhaustedLeaf => {
                cursor.advance_to_next_table_leaf(store)?;
            }
            LeafBatch::OverflowCell {
                idx,
                rowid,
                total_payload_len,
                inline,
                overflow_page,
            } => {
                let payload = finish_raw_payload(
                    store,
                    RawPayload::Overflow {
                        total_payload_len,
                        inline,
                        overflow_page,
                    },
                )?;
                out.push((rowid, payload));
                if idx + 1 < cell_count {
                    if let Some(top) = cursor.stack.last_mut() {
                        top.cell_idx = idx + 1;
                    }
                } else {
                    cursor.advance_to_next_table_leaf(store)?;
                }
            }
        }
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
