//! Safe, iterative SQLite3 Table B+Tree (`0x05`/`0x0D`) and Index B-Tree (`0x02`/`0x0A`)
//! deletion, sibling redistribution (borrowing), sibling merges, separator repair,
//! root shrinkage, overflow-chain release, and freelist page reclamation.
//!
//! Preserves the root page ID on root shrinkage by copying the sole remaining child's
//! contents into the root page (respecting page 1's 100-byte DB header prefix) and
//! freeing the child page via Phase 2.3 [`free_page`]. Provides transactional rollback
//! error atomicity over Phase 1's [`Pager`].

use alloc::collections::BTreeSet;
use alloc::vec::Vec;
use core::cmp::Ordering;

use crate::btree::arena::{page_id, PagerPageStore};
use crate::btree::cell::{
    encode_interior_index_cell, encode_interior_table_cell, encode_leaf_index_cell,
    is_valid_cell_bytes, parse_cell, PageKind, ParsedCell,
};
use crate::btree::freelist::{alloc_page, free_page, FreelistState};
use crate::btree::key::{compare_record, BinaryCollation, Collation};
use crate::btree::page::{
    alloc_cell, defrag, encode_page, try_delete_cell_in_place, AllocError, CellSlot, PageConfig,
    SlottedPage,
};
use crate::btree::tree::{
    load_slotted_page, materialize_cell_payload, store_usable_size, with_raw_page, BTreePageStore,
    BTreePageStoreMut,
};
use crate::pager::{PageNo, Pager};
use crate::record::{decode_record, RecordValue};
use crate::vfs::DiskFile;
use crate::Error;

/// Summary of a completed B-tree deletion.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DeleteOutcome {
    /// `true` if the target key existed and was removed; `false` if absent.
    pub deleted: bool,
    /// `true` if the root interior page collapsed into its sole child (height decreased by 1).
    pub root_shrunk: bool,
    /// Total number of sibling merges performed (leaf + interior).
    pub merges: usize,
    /// Total number of sibling redistributions (borrows) performed.
    pub redistributions: usize,
    /// Total number of physical pages reclaimed via `free_page` (merged/collapsed B-tree
    /// pages plus released overflow-chain pages).
    pub pages_freed: usize,
}

impl DeleteOutcome {
    fn not_found() -> Self {
        Self {
            deleted: false,
            root_shrunk: false,
            merges: 0,
            redistributions: 0,
            pages_freed: 0,
        }
    }
}

struct DescentFrame {
    page_no: PageNo,
    page: SlottedPage,
    child_idx: usize,
}

#[derive(Clone, Copy)]
struct LightFrame {
    page_no: u32,
    child_idx: usize,
    cell_count: usize,
}

/// Stack-backed descent path avoiding heap allocations for trees of depth <= 16.
struct LightDescentPath {
    inline: [LightFrame; 16],
    len: usize,
    overflow: Vec<LightFrame>,
}

impl LightDescentPath {
    #[inline]
    fn new() -> Self {
        Self {
            inline: [LightFrame {
                page_no: 0,
                child_idx: 0,
                cell_count: 0,
            }; 16],
            len: 0,
            overflow: Vec::new(),
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    fn last(&self) -> Option<LightFrame> {
        if self.len == 0 {
            None
        } else if self.len <= 16 {
            Some(self.inline[self.len - 1])
        } else {
            self.overflow.last().copied()
        }
    }

    #[inline]
    fn contains_page(&self, page_no: u32) -> bool {
        let inline_n = self.len.min(16);
        let mut i = 0usize;
        while i < inline_n {
            if self.inline[i].page_no == page_no {
                return true;
            }
            i += 1;
        }
        let mut j = 0usize;
        while j < self.overflow.len() {
            if self.overflow[j].page_no == page_no {
                return true;
            }
            j += 1;
        }
        false
    }

    #[inline]
    fn push(&mut self, frame: LightFrame) {
        if self.len < 16 {
            self.inline[self.len] = frame;
        } else {
            self.overflow.push(frame);
        }
        self.len += 1;
    }

    fn materialize<S: BTreePageStoreMut>(&self, store: &mut S) -> Result<Vec<DescentFrame>, Error> {
        let mut out = Vec::with_capacity(self.len);
        let inline_n = self.len.min(16);
        let mut i = 0usize;
        while i < inline_n {
            let f = self.inline[i];
            let page = load_slotted_page(store, f.page_no)?;
            out.push(DescentFrame {
                page_no: page_id(f.page_no)?,
                page,
                child_idx: f.child_idx,
            });
            i += 1;
        }
        let mut j = 0usize;
        while j < self.overflow.len() {
            let f = self.overflow[j];
            let page = load_slotted_page(store, f.page_no)?;
            out.push(DescentFrame {
                page_no: page_id(f.page_no)?,
                page,
                child_idx: f.child_idx,
            });
            j += 1;
        }
        Ok(out)
    }

    fn to_visited_set(&self, extra_page: u32) -> BTreeSet<u32> {
        let mut set = BTreeSet::new();
        let inline_n = self.len.min(16);
        let mut i = 0usize;
        while i < inline_n {
            set.insert(self.inline[i].page_no);
            i += 1;
        }
        let mut j = 0usize;
        while j < self.overflow.len() {
            set.insert(self.overflow[j].page_no);
            j += 1;
        }
        set.insert(extra_page);
        set
    }
}

/// Collects overflow page numbers of a single cell on `page_no` without decoding other cells.
fn collect_cell_overflow_pages<S: BTreePageStore>(
    store: &mut S,
    page_no: u32,
    pos: usize,
) -> Result<Vec<PageNo>, Error> {
    let ov_info = with_raw_page(store, page_no, |raw| {
        let parsed = raw.parse_cell_at(pos)?;
        let (total_payload_len, inline_payload, overflow_page) =
            parsed.payload_info().ok_or(Error::Corrupt)?;
        match overflow_page {
            None => Ok(None),
            Some(ov) => Ok(Some((total_payload_len, inline_payload.to_vec(), ov))),
        }
    })?;
    match ov_info {
        None => Ok(Vec::new()),
        Some((total_payload_len, inline, ov)) => {
            let synth = ParsedCell::LeafTable {
                total_payload_len,
                rowid: 0,
                inline_payload: &inline,
                overflow_page: Some(ov),
                byte_len: 0,
            };
            let (_payload, ov_pages) = materialize_cell_payload(store, &synth)?;
            Ok(ov_pages)
        }
    }
}

// ---------------------------------------------------------------------------
// Shared slotted-page, cell-codec, and capacity helpers
// ---------------------------------------------------------------------------

fn write_slotted_page<S: BTreePageStoreMut>(
    store: &mut S,
    page_no: PageNo,
    page: &SlottedPage,
) -> Result<(), Error> {
    let encoded = encode_page(page)?;
    store.write_btree_page(page_no.get(), &encoded)
}

fn page_cell_capacity(cfg: PageConfig, kind: PageKind) -> usize {
    cfg.usable_size()
        .saturating_sub(cfg.header_offset() + kind.header_size())
}

fn cells_byte_cost(cells: &[Vec<u8>]) -> usize {
    let mut total = 0usize;
    let mut i = 0usize;
    while i < cells.len() {
        total = total.saturating_add(cells[i].len().saturating_add(2));
        i += 1;
    }
    total
}

fn is_underfull(cells: &[Vec<u8>], cap: usize) -> bool {
    cells.is_empty() || cells_byte_cost(cells) < cap / 4
}

fn extract_raw_cells(page: &SlottedPage) -> Vec<Vec<u8>> {
    let mut out = Vec::with_capacity(page.cells.len());
    let mut i = 0usize;
    while i < page.cells.len() {
        out.push(page.cells[i].data.clone());
        i += 1;
    }
    out
}

fn build_slotted_page(
    cfg: PageConfig,
    kind: PageKind,
    right_most_child: Option<u32>,
    page_one_header: Vec<u8>,
    reserved_trailer: Vec<u8>,
    raw_cells: &[Vec<u8>],
) -> Result<SlottedPage, Error> {
    if !cfg.is_valid() || right_most_child.is_some() != kind.is_interior() {
        return Err(Error::Corrupt);
    }
    let usable = cfg.usable_size();
    let header_end = cfg.header_offset() + kind.header_size() + raw_cells.len() * 2;
    let mut cursor = usable;
    let mut slots = Vec::with_capacity(raw_cells.len());

    let mut i = 0usize;
    while i < raw_cells.len() {
        let data = &raw_cells[i];
        if data.is_empty() || !is_valid_cell_bytes(kind, usable, data) {
            return Err(Error::Corrupt);
        }
        if data.len() > cursor {
            return Err(Error::Corrupt);
        }
        cursor -= data.len();
        if cursor < header_end {
            return Err(Error::Corrupt);
        }
        slots.push(CellSlot {
            offset: cursor as u16,
            data: data.clone(),
        });
        i += 1;
    }

    let page = SlottedPage {
        cfg,
        kind,
        right_most_child,
        cell_content_start: cursor as u32,
        fragmented_free_bytes: 0,
        cells: slots,
        freeblocks: Vec::new(),
        page_one_header,
        reserved_trailer,
    };
    if !page.check_inv() {
        return Err(Error::Corrupt);
    }
    Ok(page)
}

fn remove_cell_and_defrag(page: &SlottedPage, pos: usize) -> Result<SlottedPage, Error> {
    if pos >= page.cells.len() {
        return Err(Error::Corrupt);
    }
    let mut remaining = page.cells.clone();
    remaining.remove(pos);
    let tmp = SlottedPage {
        cfg: page.cfg,
        kind: page.kind,
        right_most_child: page.right_most_child,
        cell_content_start: page.cell_content_start,
        fragmented_free_bytes: page.fragmented_free_bytes,
        cells: remaining,
        freeblocks: page.freeblocks.clone(),
        page_one_header: page.page_one_header.clone(),
        reserved_trailer: page.reserved_trailer.clone(),
    };
    Ok(defrag(&tmp))
}

fn free_pages<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    pages: &[PageNo],
) -> Result<usize, Error> {
    let mut i = 0usize;
    while i < pages.len() {
        let _ = free_page(store, freelist, pages[i])?;
        i += 1;
    }
    Ok(pages.len())
}

/// Chooses a byte-balanced 2-way split index `mid` (`1 <= mid < n`) for a `LeafTable`
/// cell list such that both `cells[..mid]` and `cells[mid..]` fit within `cap`.
fn choose_leaf_table_split(cells: &[Vec<u8>], cap: usize) -> Option<usize> {
    let n = cells.len();
    if n < 2 {
        return None;
    }
    let total = cells_byte_cost(cells);
    let mut best: Option<(usize, usize)> = None;
    let mut prefix = 0usize;
    let mut i = 0usize;
    while i + 1 < n {
        prefix = prefix.saturating_add(cells[i].len().saturating_add(2));
        let suffix = total.saturating_sub(prefix);
        if prefix <= cap && suffix <= cap {
            let diff = prefix.abs_diff(suffix);
            match best {
                None => best = Some((i + 1, diff)),
                Some((_, best_diff)) if diff < best_diff => best = Some((i + 1, diff)),
                _ => {}
            }
        }
        i += 1;
    }
    best.map(|(idx, _)| idx)
}

/// Chooses a byte-balanced split index `s` (`0 <= s < n`) where `cells[s]` is promoted
/// up to the parent and both `cells[..s]` and `cells[s + 1..]` fit within `cap`.
/// Prefers `1 <= s <= n - 2` when `n >= 3` so both halves are non-empty.
fn choose_promoted_split(cells: &[Vec<u8>], cap: usize) -> Option<usize> {
    let n = cells.len();
    if n < 2 {
        return None;
    }
    let total = cells_byte_cost(cells);
    let mut best: Option<(usize, usize)> = None;
    let mut prefix = 0usize;
    let min_s = if n >= 3 { 1usize } else { 0usize };
    let max_s = if n >= 3 { n - 2 } else { n - 1 };

    let mut i = 0usize;
    while i < n {
        let cost_i = cells[i].len().saturating_add(2);
        let suffix = total.saturating_sub(prefix).saturating_sub(cost_i);
        if i >= min_s && i <= max_s && prefix <= cap && suffix <= cap {
            let diff = prefix.abs_diff(suffix);
            match best {
                None => best = Some((i, diff)),
                Some((_, best_diff)) if diff < best_diff => best = Some((i, diff)),
                _ => {}
            }
        }
        prefix = prefix.saturating_add(cost_i);
        i += 1;
    }
    if let Some((s, _)) = best {
        return Some(s);
    }

    // Fallback: relax non-empty constraint if needed.
    prefix = 0;
    let mut j = 0usize;
    while j < n {
        let cost_j = cells[j].len().saturating_add(2);
        let suffix = total.saturating_sub(prefix).saturating_sub(cost_j);
        if prefix <= cap && suffix <= cap {
            return Some(j);
        }
        prefix = prefix.saturating_add(cost_j);
        j += 1;
    }
    None
}

/// Attempts to collapse an empty interior root `root_page` into its sole child `child_page`,
/// preserving `root_no` (and page-1's 100-byte DB header when `root_page.cfg.is_page_one`).
///
/// Returns `Ok(Some(collapsed_root))` if `child_page`'s cells fit on `root_page.cfg`,
/// or `Ok(None)` if page-1 header overhead prevents collapsing into page 1.
fn try_collapse_root(
    root_page: &SlottedPage,
    child_page: &SlottedPage,
) -> Result<Option<SlottedPage>, Error> {
    let child_cells = extract_raw_cells(child_page);
    let root_cap = page_cell_capacity(root_page.cfg, child_page.kind);
    if cells_byte_cost(&child_cells) > root_cap {
        return Ok(None);
    }
    let collapsed = build_slotted_page(
        root_page.cfg,
        child_page.kind,
        child_page.right_most_child,
        root_page.page_one_header.clone(),
        root_page.reserved_trailer.clone(),
        &child_cells,
    )?;
    Ok(Some(collapsed))
}

// ---------------------------------------------------------------------------
// Table B+Tree cell helpers & deletion (`0x05` / `0x0D`)
// ---------------------------------------------------------------------------

fn parse_interior_table_cell(usable_size: usize, data: &[u8]) -> Result<(u32, i64), Error> {
    match parse_cell(PageKind::InteriorTable, usable_size, data)? {
        ParsedCell::InteriorTable {
            left_child, rowid, ..
        } => Ok((left_child, rowid)),
        _ => Err(Error::Corrupt),
    }
}

fn parse_leaf_table_rowid(usable_size: usize, data: &[u8]) -> Result<i64, Error> {
    match parse_cell(PageKind::LeafTable, usable_size, data)? {
        ParsedCell::LeafTable { rowid, .. } => Ok(rowid),
        _ => Err(Error::Corrupt),
    }
}

fn table_parent_child_at(
    page: &SlottedPage,
    usable_size: usize,
    child_idx: usize,
) -> Result<u32, Error> {
    if child_idx < page.cells.len() {
        Ok(parse_interior_table_cell(usable_size, &page.cells[child_idx].data)?.0)
    } else if child_idx == page.cells.len() {
        page.right_most_child.ok_or(Error::Corrupt)
    } else {
        Err(Error::Corrupt)
    }
}

/// Removes separator `sep_idx` from a Table interior parent after merging `left_no` and
/// `right_no` into `left_no`, rebinding the successor child pointer to `left_no`.
fn table_parent_after_merge(
    parent: &SlottedPage,
    usable_size: usize,
    sep_idx: usize,
    left_no: u32,
) -> Result<(Vec<Vec<u8>>, u32), Error> {
    if sep_idx >= parent.cells.len() {
        return Err(Error::Corrupt);
    }
    let mut cells = extract_raw_cells(parent);
    cells.remove(sep_idx);
    let mut rmc = parent.right_most_child.ok_or(Error::Corrupt)?;
    if sep_idx < cells.len() {
        let (_old_right, next_sep) = parse_interior_table_cell(usable_size, &cells[sep_idx])?;
        cells[sep_idx] = encode_interior_table_cell(left_no, next_sep);
    } else {
        rmc = left_no;
    }
    Ok((cells, rmc))
}

/// Deletes `rowid` from a SQLite3 Table B+Tree (`0x05`/`0x0D`) rooted at `root`.
///
/// Releases any overflow pages belonging to the deleted cell via [`free_page`],
/// rebalances underfull leaves and interior pages via sibling merges or redistribution,
/// repairs ancestor separators, and shrinks the root (preserving `root`'s page ID)
/// when an interior root collapses to a single child.
pub fn delete_table<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    root: PageNo,
    rowid: i64,
) -> Result<DeleteOutcome, Error> {
    let page_count = BTreePageStore::page_count(store);
    if freelist.page_count != page_count || root.get() > page_count {
        return Err(Error::Corrupt);
    }
    let usable_size = store_usable_size(store)?;
    let page_size = store.page_size();
    let reserved_bytes = store.reserved_bytes();
    let child_cfg = PageConfig::new(page_size, reserved_bytes, false)?;

    // 1. Zero-copy descent from root to target leaf, tracking parent path and rejecting cycles.
    let mut light_path = LightDescentPath::new();
    let mut cur = root.get();
    let mut fuel = page_count as usize;

    enum TableDelStep {
        Descend {
            child_idx: usize,
            cell_count: usize,
            next_child: u32,
        },
        Leaf {
            pos: usize,
            found: bool,
        },
    }

    let (leaf_no, lo, found) = loop {
        if fuel == 0 {
            return Err(Error::Corrupt);
        }
        fuel -= 1;

        if cur == 0 || cur > page_count || light_path.contains_page(cur) {
            return Err(Error::Corrupt);
        }
        let cur_pid = page_id(cur)?;

        let step = with_raw_page(store, cur, |raw| {
            if !raw.kind().is_table() {
                return Err(Error::Corrupt);
            }
            if raw.kind().is_interior() {
                let cell_count = raw.cell_count();
                let child_idx = raw.binary_search_interior_table(rowid)?;
                let next_child = if child_idx < cell_count {
                    raw.interior_table_cell(child_idx)?.0
                } else {
                    raw.right_most_child().ok_or(Error::Corrupt)?
                };
                Ok(TableDelStep::Descend {
                    child_idx,
                    cell_count,
                    next_child,
                })
            } else {
                let (pos, found) = raw.binary_search_leaf_table(rowid)?;
                Ok(TableDelStep::Leaf { pos, found })
            }
        })?;

        match step {
            TableDelStep::Descend {
                child_idx,
                cell_count,
                next_child,
            } => {
                light_path.push(LightFrame {
                    page_no: cur,
                    child_idx,
                    cell_count,
                });
                cur = next_child;
            }
            TableDelStep::Leaf { pos, found } => break (cur_pid, pos, found),
        }
    };

    if !found {
        return Ok(DeleteOutcome::not_found());
    }

    // 2. Collect overflow pages of the deleted cell (zero allocs when inline).
    let old_ov_pages = collect_cell_overflow_pages(store, leaf_no.get(), lo)?;

    // 3. Fast path: delete cell in-place directly on the page buffer.
    let leaf_cfg = PageConfig::new(page_size, reserved_bytes, leaf_no.get() == 1)?;
    let deleted_in_place = if let Some(leaf_bytes) = store.write_btree_page_mut(leaf_no.get())? {
        if let Some(info) = try_delete_cell_in_place(leaf_bytes, leaf_cfg, lo)? {
            let parent_has_cells = light_path.last().map(|f| f.cell_count > 0).unwrap_or(false);
            if light_path.is_empty()
                || (parent_has_cells
                    && info.remaining_cells > 0
                    && info.used_bytes >= info.cell_capacity / 4)
            {
                let pages_freed = free_pages(store, freelist, &old_ov_pages)?;
                return Ok(DeleteOutcome {
                    deleted: true,
                    root_shrunk: false,
                    merges: 0,
                    redistributions: 0,
                    pages_freed,
                });
            }
            true
        } else {
            false
        }
    } else {
        false
    };

    // 4. Slow path: underfull leaf, parent with 0 cells, or fallback store -> rebalance.
    let mut cur_no = leaf_no;
    let mut cur_page = if deleted_in_place {
        defrag(&load_slotted_page(store, leaf_no.get())?)
    } else {
        let leaf_page = load_slotted_page(store, leaf_no.get())?;
        remove_cell_and_defrag(&leaf_page, lo)?
    };
    let mut path = light_path.materialize(store)?;

    let mut merges = 0usize;
    let mut redistributions = 0usize;
    let mut pages_freed = 0usize;
    let mut root_shrunk = false;

    // 5. Fast path: root is a leaf (only reached if store didn't support write_btree_page_mut).
    if path.is_empty() {
        write_slotted_page(store, cur_no, &cur_page)?;
        pages_freed += free_pages(store, freelist, &old_ov_pages)?;
        return Ok(DeleteOutcome {
            deleted: true,
            root_shrunk: false,
            merges: 0,
            redistributions: 0,
            pages_freed,
        });
    }

    // 6. Bottom-up rebalancing loop (sibling merge, sibling borrow, root shrink).
    while let Some(frame) = path.pop() {
        let cur_raw = extract_raw_cells(&cur_page);
        let cur_cap = page_cell_capacity(cur_page.cfg, cur_page.kind);

        // If parent has 0 cells, `cur_no` is its sole child (`right_most_child`).
        if frame.page.cells.is_empty() {
            if path.is_empty() {
                if let Some(collapsed) = try_collapse_root(&frame.page, &cur_page)? {
                    write_slotted_page(store, frame.page_no, &collapsed)?;
                    let _ = free_page(store, freelist, cur_no)?;
                    pages_freed += 1;
                    root_shrunk = true;
                    break;
                }
            }
            write_slotted_page(store, cur_no, &cur_page)?;
            cur_no = frame.page_no;
            cur_page = frame.page;
            continue;
        }

        if !is_underfull(&cur_raw, cur_cap) {
            write_slotted_page(store, cur_no, &cur_page)?;
            break;
        }

        // Pick adjacent sibling (prefer left sibling when available).
        let (sep_idx, cur_is_right, sib_idx) = if frame.child_idx > 0 {
            (frame.child_idx - 1, true, frame.child_idx - 1)
        } else {
            (0usize, false, 1usize)
        };

        let sib_u32 = table_parent_child_at(&frame.page, usable_size, sib_idx)?;
        if sib_u32 == 0 || sib_u32 > page_count || sib_u32 == cur_no.get() {
            return Err(Error::Corrupt);
        }
        let sib_no = page_id(sib_u32)?;
        let sib_page = load_slotted_page(store, sib_u32)?;
        if sib_page.kind != cur_page.kind {
            return Err(Error::Corrupt);
        }

        let (_sep_left_child, sep_rowid) =
            parse_interior_table_cell(usable_size, &frame.page.cells[sep_idx].data)?;

        let (left_no, left_page, right_no, right_page) = if cur_is_right {
            (sib_no, sib_page, cur_no, cur_page)
        } else {
            (cur_no, cur_page, sib_no, sib_page)
        };

        let left_cells = extract_raw_cells(&left_page);
        let right_cells = extract_raw_cells(&right_page);
        let sibling_cap = page_cell_capacity(child_cfg, left_page.kind);

        if left_page.kind == PageKind::LeafTable {
            // --- LeafTable merge or redistribution ---
            let mut combined = Vec::with_capacity(left_cells.len() + right_cells.len());
            combined.extend(left_cells);
            combined.extend(right_cells);

            if cells_byte_cost(&combined) <= sibling_cap {
                // Merge into `left_no`, free `right_no`.
                let merged_leaf = build_slotted_page(
                    child_cfg,
                    PageKind::LeafTable,
                    None,
                    Vec::new(),
                    left_page.reserved_trailer.clone(),
                    &combined,
                )?;
                let (parent_cells, parent_rmc) =
                    table_parent_after_merge(&frame.page, usable_size, sep_idx, left_no.get())?;

                merges += 1;

                if path.is_empty() && parent_cells.is_empty() {
                    // Root shrinkage: collapse root directly into `merged_leaf`!
                    if let Some(collapsed) = try_collapse_root(&frame.page, &merged_leaf)? {
                        write_slotted_page(store, frame.page_no, &collapsed)?;
                        let _ = free_page(store, freelist, right_no)?;
                        let _ = free_page(store, freelist, left_no)?;
                        pages_freed += 2;
                        root_shrunk = true;
                        break;
                    }
                }

                write_slotted_page(store, left_no, &merged_leaf)?;
                let _ = free_page(store, freelist, right_no)?;
                pages_freed += 1;

                let new_parent = build_slotted_page(
                    frame.page.cfg,
                    PageKind::InteriorTable,
                    Some(parent_rmc),
                    frame.page.page_one_header.clone(),
                    frame.page.reserved_trailer.clone(),
                    &parent_cells,
                )?;
                if path.is_empty() {
                    write_slotted_page(store, frame.page_no, &new_parent)?;
                    break;
                }
                cur_no = frame.page_no;
                cur_page = new_parent;
                continue;
            }

            // Try LeafTable redistribution (borrow from sibling).
            let mut redistributed = false;
            if let Some(mid) = choose_leaf_table_split(&combined, sibling_cap) {
                let new_left_cells = &combined[..mid];
                let new_right_cells = &combined[mid..];
                let new_sep = parse_leaf_table_rowid(
                    usable_size,
                    new_left_cells.last().ok_or(Error::Corrupt)?,
                )?;
                let mut parent_cells = extract_raw_cells(&frame.page);
                parent_cells[sep_idx] = encode_interior_table_cell(left_no.get(), new_sep);
                let parent_cap = page_cell_capacity(frame.page.cfg, PageKind::InteriorTable);
                if cells_byte_cost(&parent_cells) <= parent_cap {
                    let new_left = build_slotted_page(
                        child_cfg,
                        PageKind::LeafTable,
                        None,
                        Vec::new(),
                        left_page.reserved_trailer.clone(),
                        new_left_cells,
                    )?;
                    let new_right = build_slotted_page(
                        child_cfg,
                        PageKind::LeafTable,
                        None,
                        Vec::new(),
                        right_page.reserved_trailer.clone(),
                        new_right_cells,
                    )?;
                    let new_parent = build_slotted_page(
                        frame.page.cfg,
                        PageKind::InteriorTable,
                        frame.page.right_most_child,
                        frame.page.page_one_header.clone(),
                        frame.page.reserved_trailer.clone(),
                        &parent_cells,
                    )?;
                    write_slotted_page(store, left_no, &new_left)?;
                    write_slotted_page(store, right_no, &new_right)?;
                    write_slotted_page(store, frame.page_no, &new_parent)?;
                    redistributions += 1;
                    redistributed = true;
                }
            }

            if !redistributed {
                // Neither merge nor borrow could fit (e.g. parent cell growth); write `cur` as-is.
                if cur_is_right {
                    write_slotted_page(store, right_no, &right_page)?;
                } else {
                    write_slotted_page(store, left_no, &left_page)?;
                }
            }
            break;
        } else {
            // --- InteriorTable merge or redistribution ---
            let left_rmc = left_page.right_most_child.ok_or(Error::Corrupt)?;
            let right_rmc = right_page.right_most_child.ok_or(Error::Corrupt)?;
            let pulled_sep = encode_interior_table_cell(left_rmc, sep_rowid);

            let mut combined = Vec::with_capacity(left_cells.len() + 1 + right_cells.len());
            combined.extend(left_cells);
            combined.push(pulled_sep);
            combined.extend(right_cells);

            if cells_byte_cost(&combined) <= sibling_cap {
                let merged_int = build_slotted_page(
                    child_cfg,
                    PageKind::InteriorTable,
                    Some(right_rmc),
                    Vec::new(),
                    left_page.reserved_trailer.clone(),
                    &combined,
                )?;
                let (parent_cells, parent_rmc) =
                    table_parent_after_merge(&frame.page, usable_size, sep_idx, left_no.get())?;

                merges += 1;

                if path.is_empty() && parent_cells.is_empty() {
                    if let Some(collapsed) = try_collapse_root(&frame.page, &merged_int)? {
                        write_slotted_page(store, frame.page_no, &collapsed)?;
                        let _ = free_page(store, freelist, right_no)?;
                        let _ = free_page(store, freelist, left_no)?;
                        pages_freed += 2;
                        root_shrunk = true;
                        break;
                    }
                }

                write_slotted_page(store, left_no, &merged_int)?;
                let _ = free_page(store, freelist, right_no)?;
                pages_freed += 1;

                let new_parent = build_slotted_page(
                    frame.page.cfg,
                    PageKind::InteriorTable,
                    Some(parent_rmc),
                    frame.page.page_one_header.clone(),
                    frame.page.reserved_trailer.clone(),
                    &parent_cells,
                )?;
                if path.is_empty() {
                    write_slotted_page(store, frame.page_no, &new_parent)?;
                    break;
                }
                cur_no = frame.page_no;
                cur_page = new_parent;
                continue;
            }

            // Try InteriorTable redistribution.
            let mut redistributed = false;
            if let Some(s) = choose_promoted_split(&combined, sibling_cap) {
                let (mid_child, new_sep) = parse_interior_table_cell(usable_size, &combined[s])?;
                let new_left_cells = &combined[..s];
                let new_right_cells = &combined[s + 1..];
                let mut parent_cells = extract_raw_cells(&frame.page);
                parent_cells[sep_idx] = encode_interior_table_cell(left_no.get(), new_sep);
                let parent_cap = page_cell_capacity(frame.page.cfg, PageKind::InteriorTable);
                if cells_byte_cost(&parent_cells) <= parent_cap {
                    let new_left = build_slotted_page(
                        child_cfg,
                        PageKind::InteriorTable,
                        Some(mid_child),
                        Vec::new(),
                        left_page.reserved_trailer.clone(),
                        new_left_cells,
                    )?;
                    let new_right = build_slotted_page(
                        child_cfg,
                        PageKind::InteriorTable,
                        Some(right_rmc),
                        Vec::new(),
                        right_page.reserved_trailer.clone(),
                        new_right_cells,
                    )?;
                    let new_parent = build_slotted_page(
                        frame.page.cfg,
                        PageKind::InteriorTable,
                        frame.page.right_most_child,
                        frame.page.page_one_header.clone(),
                        frame.page.reserved_trailer.clone(),
                        &parent_cells,
                    )?;
                    write_slotted_page(store, left_no, &new_left)?;
                    write_slotted_page(store, right_no, &new_right)?;
                    write_slotted_page(store, frame.page_no, &new_parent)?;
                    redistributions += 1;
                    redistributed = true;
                }
            }

            if !redistributed {
                if cur_is_right {
                    write_slotted_page(store, right_no, &right_page)?;
                } else {
                    write_slotted_page(store, left_no, &left_page)?;
                }
            }
            break;
        }
    }

    // 7. Reclaim deleted cell's overflow pages (if any).
    pages_freed += free_pages(store, freelist, &old_ov_pages)?;

    Ok(DeleteOutcome {
        deleted: true,
        root_shrunk,
        merges,
        redistributions,
        pages_freed,
    })
}

// ---------------------------------------------------------------------------
// Index B-Tree cell helpers & deletion (`0x02` / `0x0A`)
// ---------------------------------------------------------------------------

fn read_index_cell_key<S: BTreePageStore>(
    store: &mut S,
    kind: PageKind,
    usable_size: usize,
    raw_cell: &[u8],
) -> Result<Vec<RecordValue>, Error> {
    let parsed = parse_cell(kind, usable_size, raw_cell)?;
    match parsed {
        ParsedCell::InteriorIndex { .. } | ParsedCell::LeafIndex { .. } => {}
        _ => return Err(Error::Corrupt),
    }
    let (payload, _ov_pages) = materialize_cell_payload(store, &parsed)?;
    decode_record(&payload)
}

fn interior_index_left_child(usable_size: usize, raw_cell: &[u8]) -> Result<u32, Error> {
    match parse_cell(PageKind::InteriorIndex, usable_size, raw_cell)? {
        ParsedCell::InteriorIndex { left_child, .. } => Ok(left_child),
        _ => Err(Error::Corrupt),
    }
}

fn promote_leaf_index_cell(
    usable_size: usize,
    left_child: u32,
    raw_leaf_cell: &[u8],
) -> Result<Vec<u8>, Error> {
    match parse_cell(PageKind::LeafIndex, usable_size, raw_leaf_cell)? {
        ParsedCell::LeafIndex {
            total_payload_len,
            inline_payload,
            overflow_page,
            ..
        } => encode_interior_index_cell(
            usable_size,
            left_child,
            total_payload_len,
            inline_payload,
            overflow_page,
        ),
        _ => Err(Error::Corrupt),
    }
}

fn demote_interior_index_cell(
    usable_size: usize,
    raw_int_cell: &[u8],
) -> Result<Vec<u8>, Error> {
    match parse_cell(PageKind::InteriorIndex, usable_size, raw_int_cell)? {
        ParsedCell::InteriorIndex {
            total_payload_len,
            inline_payload,
            overflow_page,
            ..
        } => encode_leaf_index_cell(
            usable_size,
            total_payload_len,
            inline_payload,
            overflow_page,
        ),
        _ => Err(Error::Corrupt),
    }
}

fn rebind_interior_index_child(
    usable_size: usize,
    new_left_child: u32,
    raw_int_cell: &[u8],
) -> Result<Vec<u8>, Error> {
    match parse_cell(PageKind::InteriorIndex, usable_size, raw_int_cell)? {
        ParsedCell::InteriorIndex {
            total_payload_len,
            inline_payload,
            overflow_page,
            ..
        } => encode_interior_index_cell(
            usable_size,
            new_left_child,
            total_payload_len,
            inline_payload,
            overflow_page,
        ),
        _ => Err(Error::Corrupt),
    }
}

fn index_parent_child_at(
    page: &SlottedPage,
    usable_size: usize,
    child_idx: usize,
) -> Result<u32, Error> {
    if child_idx < page.cells.len() {
        interior_index_left_child(usable_size, &page.cells[child_idx].data)
    } else if child_idx == page.cells.len() {
        page.right_most_child.ok_or(Error::Corrupt)
    } else {
        Err(Error::Corrupt)
    }
}

/// Removes separator `sep_idx` from an Index interior parent after merging `left_no` and
/// `right_no` into `left_no`, rebinding the successor child pointer to `left_no`.
fn index_parent_after_merge(
    parent: &SlottedPage,
    usable_size: usize,
    sep_idx: usize,
    left_no: u32,
) -> Result<(Vec<Vec<u8>>, u32), Error> {
    if sep_idx >= parent.cells.len() {
        return Err(Error::Corrupt);
    }
    let mut cells = extract_raw_cells(parent);
    cells.remove(sep_idx);
    let mut rmc = parent.right_most_child.ok_or(Error::Corrupt)?;
    if sep_idx < cells.len() {
        cells[sep_idx] = rebind_interior_index_child(usable_size, left_no, &cells[sep_idx])?;
    } else {
        rmc = left_no;
    }
    Ok((cells, rmc))
}

/// Propagates an Index interior split upward when replacing an interior index cell with a
/// longer promoted predecessor cell overflows that interior page.
fn propagate_index_overflow_split<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    child_cfg: PageConfig,
    path: &mut Vec<DescentFrame>,
    mut promoted_cell: Vec<u8>,
    mut rightmost_sibling: PageNo,
) -> Result<(), Error> {
    let usable_size = child_cfg.usable_size();
    let interior_child_cap = page_cell_capacity(child_cfg, PageKind::InteriorIndex);

    while let Some(frame) = path.pop() {
        let mut parent_cells = extract_raw_cells(&frame.page);
        let mut parent_rmc = frame.page.right_most_child.ok_or(Error::Corrupt)?;

        if frame.child_idx < parent_cells.len() {
            parent_cells[frame.child_idx] = rebind_interior_index_child(
                usable_size,
                rightmost_sibling.get(),
                &parent_cells[frame.child_idx],
            )?;
        } else {
            parent_rmc = rightmost_sibling.get();
        }
        parent_cells.insert(frame.child_idx, promoted_cell);

        let parent_cap = page_cell_capacity(frame.page.cfg, PageKind::InteriorIndex);
        if cells_byte_cost(&parent_cells) <= parent_cap {
            let updated_parent = build_slotted_page(
                frame.page.cfg,
                PageKind::InteriorIndex,
                Some(parent_rmc),
                frame.page.page_one_header,
                frame.page.reserved_trailer,
                &parent_cells,
            )?;
            write_slotted_page(store, frame.page_no, &updated_parent)?;
            return Ok(());
        }

        let split_idx = choose_promoted_split(&parent_cells, interior_child_cap)
            .ok_or(Error::Corrupt)?;
        let left_rmc = interior_index_left_child(usable_size, &parent_cells[split_idx])?;
        let left_cells = &parent_cells[..split_idx];
        let right_cells = &parent_cells[split_idx + 1..];

        if path.is_empty() {
            let left_no = alloc_page(store, freelist)?.page;
            let right_no = alloc_page(store, freelist)?.page;

            let left_page = build_slotted_page(
                child_cfg,
                PageKind::InteriorIndex,
                Some(left_rmc),
                Vec::new(),
                frame.page.reserved_trailer.clone(),
                left_cells,
            )?;
            let right_page = build_slotted_page(
                child_cfg,
                PageKind::InteriorIndex,
                Some(parent_rmc),
                Vec::new(),
                frame.page.reserved_trailer.clone(),
                right_cells,
            )?;
            write_slotted_page(store, left_no, &left_page)?;
            write_slotted_page(store, right_no, &right_page)?;

            let root_cell =
                rebind_interior_index_child(usable_size, left_no.get(), &parent_cells[split_idx])?;
            let new_root = build_slotted_page(
                frame.page.cfg,
                PageKind::InteriorIndex,
                Some(right_no.get()),
                frame.page.page_one_header,
                frame.page.reserved_trailer,
                &[root_cell],
            )?;
            write_slotted_page(store, frame.page_no, &new_root)?;
            return Ok(());
        } else {
            let left_page = build_slotted_page(
                child_cfg,
                PageKind::InteriorIndex,
                Some(left_rmc),
                Vec::new(),
                frame.page.reserved_trailer.clone(),
                left_cells,
            )?;
            write_slotted_page(store, frame.page_no, &left_page)?;

            let right_no = alloc_page(store, freelist)?.page;
            let right_page = build_slotted_page(
                child_cfg,
                PageKind::InteriorIndex,
                Some(parent_rmc),
                Vec::new(),
                frame.page.reserved_trailer.clone(),
                right_cells,
            )?;
            write_slotted_page(store, right_no, &right_page)?;

            promoted_cell = rebind_interior_index_child(
                usable_size,
                frame.page_no.get(),
                &parent_cells[split_idx],
            )?;
            rightmost_sibling = right_no;
        }
    }
    Ok(())
}

struct IndexRebalStart {
    child_cfg: PageConfig,
    page_count: u32,
    path: Vec<DescentFrame>,
    cur_no: PageNo,
    cur_page: SlottedPage,
    dirty_ancestor: Option<usize>,
}

/// Bottom-up rebalancing for an Index B-Tree (`0x02`/`0x0A`) starting from a modified
/// leaf `(cur_no, cur_page)` along `path`.
///
/// If `dirty_ancestor` is `Some(idx)`, `path[idx]` was modified in memory (by interior
/// predecessor/successor promotion) and must be persisted if rebalancing terminates
/// before reaching depth `idx`.
fn rebalance_index_upward<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    start: IndexRebalStart,
) -> Result<(bool, usize, usize, usize), Error> {
    let IndexRebalStart {
        child_cfg,
        page_count,
        mut path,
        mut cur_no,
        mut cur_page,
        mut dirty_ancestor,
    } = start;
    let usable_size = child_cfg.usable_size();
    let mut root_shrunk = false;
    let mut merges = 0usize;
    let mut redistributions = 0usize;
    let mut pages_freed = 0usize;

    if path.is_empty() {
        write_slotted_page(store, cur_no, &cur_page)?;
        return Ok((false, 0, 0, 0));
    }

    while let Some(frame) = path.pop() {
        let frame_depth = path.len();
        let frame_was_dirty = dirty_ancestor == Some(frame_depth);
        if frame_was_dirty {
            dirty_ancestor = None;
        }

        let cur_raw = extract_raw_cells(&cur_page);
        let cur_cap = page_cell_capacity(cur_page.cfg, cur_page.kind);

        // If parent has 0 cells, `cur_no` is its sole child (`right_most_child`).
        if frame.page.cells.is_empty() {
            if path.is_empty() {
                if let Some(collapsed) = try_collapse_root(&frame.page, &cur_page)? {
                    write_slotted_page(store, frame.page_no, &collapsed)?;
                    let _ = free_page(store, freelist, cur_no)?;
                    pages_freed += 1;
                    root_shrunk = true;
                    break;
                }
            }
            write_slotted_page(store, cur_no, &cur_page)?;
            cur_no = frame.page_no;
            cur_page = frame.page;
            continue;
        }

        if !is_underfull(&cur_raw, cur_cap) {
            write_slotted_page(store, cur_no, &cur_page)?;
            if frame_was_dirty {
                write_slotted_page(store, frame.page_no, &frame.page)?;
            }
            break;
        }

        // Pick adjacent sibling (prefer left sibling when available).
        let (sep_idx, cur_is_right, sib_idx) = if frame.child_idx > 0 {
            (frame.child_idx - 1, true, frame.child_idx - 1)
        } else {
            (0usize, false, 1usize)
        };

        let sib_u32 = index_parent_child_at(&frame.page, usable_size, sib_idx)?;
        if sib_u32 == 0 || sib_u32 > page_count || sib_u32 == cur_no.get() {
            return Err(Error::Corrupt);
        }
        let sib_no = page_id(sib_u32)?;
        let sib_page = load_slotted_page(store, sib_u32)?;
        if sib_page.kind != cur_page.kind {
            return Err(Error::Corrupt);
        }

        let sep_raw = &frame.page.cells[sep_idx].data;
        let (left_no, left_page, right_no, right_page) = if cur_is_right {
            (sib_no, sib_page, cur_no, cur_page)
        } else {
            (cur_no, cur_page, sib_no, sib_page)
        };

        let left_cells = extract_raw_cells(&left_page);
        let right_cells = extract_raw_cells(&right_page);
        let sibling_cap = page_cell_capacity(child_cfg, left_page.kind);

        if left_page.kind == PageKind::LeafIndex {
            // --- LeafIndex merge or redistribution (demoting parent separator entry!) ---
            let demoted_sep = demote_interior_index_cell(usable_size, sep_raw)?;
            let mut combined = Vec::with_capacity(left_cells.len() + 1 + right_cells.len());
            combined.extend(left_cells);
            combined.push(demoted_sep);
            combined.extend(right_cells);

            if cells_byte_cost(&combined) <= sibling_cap {
                let merged_leaf = build_slotted_page(
                    child_cfg,
                    PageKind::LeafIndex,
                    None,
                    Vec::new(),
                    left_page.reserved_trailer.clone(),
                    &combined,
                )?;
                let (parent_cells, parent_rmc) =
                    index_parent_after_merge(&frame.page, usable_size, sep_idx, left_no.get())?;

                merges += 1;

                if path.is_empty() && parent_cells.is_empty() {
                    if let Some(collapsed) = try_collapse_root(&frame.page, &merged_leaf)? {
                        write_slotted_page(store, frame.page_no, &collapsed)?;
                        let _ = free_page(store, freelist, right_no)?;
                        let _ = free_page(store, freelist, left_no)?;
                        pages_freed += 2;
                        root_shrunk = true;
                        break;
                    }
                }

                write_slotted_page(store, left_no, &merged_leaf)?;
                let _ = free_page(store, freelist, right_no)?;
                pages_freed += 1;

                let new_parent = build_slotted_page(
                    frame.page.cfg,
                    PageKind::InteriorIndex,
                    Some(parent_rmc),
                    frame.page.page_one_header.clone(),
                    frame.page.reserved_trailer.clone(),
                    &parent_cells,
                )?;
                if path.is_empty() {
                    write_slotted_page(store, frame.page_no, &new_parent)?;
                    break;
                }
                cur_no = frame.page_no;
                cur_page = new_parent;
                continue;
            }

            // Try LeafIndex redistribution (promote a new separator into parent).
            let mut redistributed = false;
            if let Some(s) = choose_promoted_split(&combined, sibling_cap) {
                let new_left_cells = &combined[..s];
                let new_right_cells = &combined[s + 1..];
                let promoted_sep =
                    promote_leaf_index_cell(usable_size, left_no.get(), &combined[s])?;
                let mut parent_cells = extract_raw_cells(&frame.page);
                parent_cells[sep_idx] = promoted_sep;
                let parent_cap = page_cell_capacity(frame.page.cfg, PageKind::InteriorIndex);
                if cells_byte_cost(&parent_cells) <= parent_cap {
                    let new_left = build_slotted_page(
                        child_cfg,
                        PageKind::LeafIndex,
                        None,
                        Vec::new(),
                        left_page.reserved_trailer.clone(),
                        new_left_cells,
                    )?;
                    let new_right = build_slotted_page(
                        child_cfg,
                        PageKind::LeafIndex,
                        None,
                        Vec::new(),
                        right_page.reserved_trailer.clone(),
                        new_right_cells,
                    )?;
                    let new_parent = build_slotted_page(
                        frame.page.cfg,
                        PageKind::InteriorIndex,
                        frame.page.right_most_child,
                        frame.page.page_one_header.clone(),
                        frame.page.reserved_trailer.clone(),
                        &parent_cells,
                    )?;
                    write_slotted_page(store, left_no, &new_left)?;
                    write_slotted_page(store, right_no, &new_right)?;
                    write_slotted_page(store, frame.page_no, &new_parent)?;
                    redistributions += 1;
                    redistributed = true;
                }
            }

            if !redistributed {
                if cur_is_right {
                    write_slotted_page(store, right_no, &right_page)?;
                } else {
                    write_slotted_page(store, left_no, &left_page)?;
                }
                write_slotted_page(store, frame.page_no, &frame.page)?;
            }
            break;
        } else {
            // --- InteriorIndex merge or redistribution ---
            let left_rmc = left_page.right_most_child.ok_or(Error::Corrupt)?;
            let right_rmc = right_page.right_most_child.ok_or(Error::Corrupt)?;
            let pulled_sep = rebind_interior_index_child(usable_size, left_rmc, sep_raw)?;

            let mut combined = Vec::with_capacity(left_cells.len() + 1 + right_cells.len());
            combined.extend(left_cells);
            combined.push(pulled_sep);
            combined.extend(right_cells);

            if cells_byte_cost(&combined) <= sibling_cap {
                let merged_int = build_slotted_page(
                    child_cfg,
                    PageKind::InteriorIndex,
                    Some(right_rmc),
                    Vec::new(),
                    left_page.reserved_trailer.clone(),
                    &combined,
                )?;
                let (parent_cells, parent_rmc) =
                    index_parent_after_merge(&frame.page, usable_size, sep_idx, left_no.get())?;

                merges += 1;

                if path.is_empty() && parent_cells.is_empty() {
                    if let Some(collapsed) = try_collapse_root(&frame.page, &merged_int)? {
                        write_slotted_page(store, frame.page_no, &collapsed)?;
                        let _ = free_page(store, freelist, right_no)?;
                        let _ = free_page(store, freelist, left_no)?;
                        pages_freed += 2;
                        root_shrunk = true;
                        break;
                    }
                }

                write_slotted_page(store, left_no, &merged_int)?;
                let _ = free_page(store, freelist, right_no)?;
                pages_freed += 1;

                let new_parent = build_slotted_page(
                    frame.page.cfg,
                    PageKind::InteriorIndex,
                    Some(parent_rmc),
                    frame.page.page_one_header.clone(),
                    frame.page.reserved_trailer.clone(),
                    &parent_cells,
                )?;
                if path.is_empty() {
                    write_slotted_page(store, frame.page_no, &new_parent)?;
                    break;
                }
                cur_no = frame.page_no;
                cur_page = new_parent;
                continue;
            }

            // Try InteriorIndex redistribution.
            let mut redistributed = false;
            if let Some(s) = choose_promoted_split(&combined, sibling_cap) {
                let mid_child = interior_index_left_child(usable_size, &combined[s])?;
                let new_left_cells = &combined[..s];
                let new_right_cells = &combined[s + 1..];
                let promoted_sep =
                    rebind_interior_index_child(usable_size, left_no.get(), &combined[s])?;
                let mut parent_cells = extract_raw_cells(&frame.page);
                parent_cells[sep_idx] = promoted_sep;
                let parent_cap = page_cell_capacity(frame.page.cfg, PageKind::InteriorIndex);
                if cells_byte_cost(&parent_cells) <= parent_cap {
                    let new_left = build_slotted_page(
                        child_cfg,
                        PageKind::InteriorIndex,
                        Some(mid_child),
                        Vec::new(),
                        left_page.reserved_trailer.clone(),
                        new_left_cells,
                    )?;
                    let new_right = build_slotted_page(
                        child_cfg,
                        PageKind::InteriorIndex,
                        Some(right_rmc),
                        Vec::new(),
                        right_page.reserved_trailer.clone(),
                        new_right_cells,
                    )?;
                    let new_parent = build_slotted_page(
                        frame.page.cfg,
                        PageKind::InteriorIndex,
                        frame.page.right_most_child,
                        frame.page.page_one_header.clone(),
                        frame.page.reserved_trailer.clone(),
                        &parent_cells,
                    )?;
                    write_slotted_page(store, left_no, &new_left)?;
                    write_slotted_page(store, right_no, &new_right)?;
                    write_slotted_page(store, frame.page_no, &new_parent)?;
                    redistributions += 1;
                    redistributed = true;
                }
            }

            if !redistributed {
                if cur_is_right {
                    write_slotted_page(store, right_no, &right_page)?;
                } else {
                    write_slotted_page(store, left_no, &left_page)?;
                }
                write_slotted_page(store, frame.page_no, &frame.page)?;
            }
            break;
        }
    }

    // If rebalancing stopped before reaching a modified interior ancestor, persist it now.
    if let Some(idx) = dirty_ancestor {
        if let Some(anc) = path.get(idx) {
            write_slotted_page(store, anc.page_no, &anc.page)?;
        }
    }

    Ok((root_shrunk, merges, redistributions, pages_freed))
}

/// Deletes `target_key` (full SQLite3 index record including trailing rowid suffix) from
/// an Index B-Tree (`0x02`/`0x0A`) rooted at `root` under `collation`.
///
/// Handles both leaf deletion and interior deletion (promoting the in-order predecessor
/// or successor from a leaf, keeping its overflow chain intact while releasing the deleted
/// entry's overflow pages), sibling merges/redistribution, and root shrinkage.
pub fn delete_index<S: BTreePageStoreMut, C: Collation>(
    store: &mut S,
    freelist: &mut FreelistState,
    root: PageNo,
    target_key: &[RecordValue],
    collation: &C,
) -> Result<DeleteOutcome, Error> {
    let page_count = BTreePageStore::page_count(store);
    if freelist.page_count != page_count || root.get() > page_count {
        return Err(Error::Corrupt);
    }
    let usable_size = store_usable_size(store)?;
    let page_size = store.page_size();
    let reserved_bytes = store.reserved_bytes();
    let child_cfg = PageConfig::new(page_size, reserved_bytes, false)?;

    // 1. Zero-copy descent from root, checking both interior and leaf pages for `target_key`.
    let mut light_path = LightDescentPath::new();
    let mut cur = root.get();
    let mut fuel = page_count as usize;

    enum IndexDelStep {
        Descend {
            child_idx: usize,
            cell_count: usize,
            next_child: u32,
        },
        Found {
            kind: PageKind,
            pos: usize,
        },
        NotFound,
        NeedOverflowSearch,
    }

    let (target_no, target_kind, pos) = loop {
        if fuel == 0 {
            return Err(Error::Corrupt);
        }
        fuel -= 1;

        if cur == 0 || cur > page_count || light_path.contains_page(cur) {
            return Err(Error::Corrupt);
        }
        let cur_pid = page_id(cur)?;

        let step = with_raw_page(store, cur, |raw| {
            if !raw.kind().is_index() {
                return Err(Error::Corrupt);
            }
            let kind = raw.kind();
            let cell_count = raw.cell_count();
            let mut lo = 0usize;
            let mut hi = cell_count;
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                let parsed = raw.parse_cell_at(mid)?;
                let (_total, inline, ov) = parsed.payload_info().ok_or(Error::Corrupt)?;
                if ov.is_some() {
                    return Ok(IndexDelStep::NeedOverflowSearch);
                }
                let cell_rec = decode_record(inline)?;
                match compare_record(target_key, &cell_rec, collation) {
                    Ordering::Equal => {
                        return Ok(IndexDelStep::Found { kind, pos: mid });
                    }
                    Ordering::Less => hi = mid,
                    Ordering::Greater => lo = mid + 1,
                }
            }
            if kind.is_interior() {
                let next_child = if lo < cell_count {
                    raw.interior_index_left_child(lo)?
                } else {
                    raw.right_most_child().ok_or(Error::Corrupt)?
                };
                Ok(IndexDelStep::Descend {
                    child_idx: lo,
                    cell_count,
                    next_child,
                })
            } else {
                Ok(IndexDelStep::NotFound)
            }
        })?;

        match step {
            IndexDelStep::Descend {
                child_idx,
                cell_count,
                next_child,
            } => {
                light_path.push(LightFrame {
                    page_no: cur,
                    child_idx,
                    cell_count,
                });
                cur = next_child;
            }
            IndexDelStep::Found { kind, pos } => break (cur_pid, kind, pos),
            IndexDelStep::NotFound => return Ok(DeleteOutcome::not_found()),
            IndexDelStep::NeedOverflowSearch => {
                let page = load_slotted_page(store, cur)?;
                let mut lo = 0usize;
                let mut hi = page.cells.len();
                let mut eq_idx: Option<usize> = None;
                while lo < hi {
                    let mid = lo + (hi - lo) / 2;
                    let cell_key = read_index_cell_key(
                        store,
                        page.kind,
                        usable_size,
                        &page.cells[mid].data,
                    )?;
                    match compare_record(target_key, &cell_key, collation) {
                        Ordering::Equal => {
                            eq_idx = Some(mid);
                            break;
                        }
                        Ordering::Less => hi = mid,
                        Ordering::Greater => lo = mid + 1,
                    }
                }
                if let Some(idx) = eq_idx {
                    break (cur_pid, page.kind, idx);
                }
                if page.kind.is_interior() {
                    let next_child = index_parent_child_at(&page, usable_size, lo)?;
                    light_path.push(LightFrame {
                        page_no: cur,
                        child_idx: lo,
                        cell_count: page.cells.len(),
                    });
                    cur = next_child;
                } else {
                    return Ok(DeleteOutcome::not_found());
                }
            }
        }
    };

    // 2. Collect overflow pages of the deleted entry before mutating anything.
    let old_ov_pages = collect_cell_overflow_pages(store, target_no.get(), pos)?;

    if target_kind == PageKind::LeafIndex {
        // --- Leaf deletion fast path ---
        let leaf_cfg = PageConfig::new(page_size, reserved_bytes, target_no.get() == 1)?;
        let deleted_in_place =
            if let Some(leaf_bytes) = store.write_btree_page_mut(target_no.get())? {
                if let Some(info) = try_delete_cell_in_place(leaf_bytes, leaf_cfg, pos)? {
                    let parent_has_cells =
                        light_path.last().map(|f| f.cell_count > 0).unwrap_or(false);
                    if light_path.is_empty()
                        || (parent_has_cells
                            && info.remaining_cells > 0
                            && info.used_bytes >= info.cell_capacity / 4)
                    {
                        let pages_freed = free_pages(store, freelist, &old_ov_pages)?;
                        return Ok(DeleteOutcome {
                            deleted: true,
                            root_shrunk: false,
                            merges: 0,
                            redistributions: 0,
                            pages_freed,
                        });
                    }
                    true
                } else {
                    false
                }
            } else {
                false
            };

        let updated_leaf = if deleted_in_place {
            defrag(&load_slotted_page(store, target_no.get())?)
        } else {
            let target_page = load_slotted_page(store, target_no.get())?;
            remove_cell_and_defrag(&target_page, pos)?
        };
        let path = light_path.materialize(store)?;
        let (root_shrunk, merges, redistributions, mut pages_freed) = rebalance_index_upward(
            store,
            freelist,
            IndexRebalStart {
                child_cfg,
                page_count,
                path,
                cur_no: target_no,
                cur_page: updated_leaf,
                dirty_ancestor: None,
            },
        )?;
        pages_freed += free_pages(store, freelist, &old_ov_pages)?;
        return Ok(DeleteOutcome {
            deleted: true,
            root_shrunk,
            merges,
            redistributions,
            pages_freed,
        });
    }

    // --- Interior Index deletion: materialize path and swap with in-order predecessor ---
    let mut visited = light_path.to_visited_set(target_no.get());
    let mut path = light_path.materialize(store)?;
    let target_page = load_slotted_page(store, target_no.get())?;

    // --- Interior Index deletion: swap with in-order predecessor (rightmost leaf of left child) ---
    let left_child_u32 = interior_index_left_child(usable_size, &target_page.cells[pos].data)?;
    let interior_depth = path.len();
    path.push(DescentFrame {
        page_no: target_no,
        page: target_page,
        child_idx: pos,
    });

    let mut desc_cur = left_child_u32;
    let (pred_leaf_no, pred_leaf_page) = loop {
        if fuel == 0 {
            return Err(Error::Corrupt);
        }
        fuel -= 1;
        if desc_cur == 0 || desc_cur > page_count || !visited.insert(desc_cur) {
            return Err(Error::Corrupt);
        }
        let page = load_slotted_page(store, desc_cur)?;
        if !page.kind.is_index() {
            return Err(Error::Corrupt);
        }
        let cur_pid = page_id(desc_cur)?;
        if page.kind.is_interior() {
            let rmc = page.right_most_child.ok_or(Error::Corrupt)?;
            let rmc_idx = page.cells.len();
            path.push(DescentFrame {
                page_no: cur_pid,
                page,
                child_idx: rmc_idx,
            });
            desc_cur = rmc;
        } else {
            break (cur_pid, page);
        }
    };

    if pred_leaf_page.cells.is_empty() {
        return Err(Error::Corrupt);
    }

    let pred_pos = pred_leaf_page.cells.len() - 1;
    let pred_leaf_raw = pred_leaf_page.cells[pred_pos].data.clone();
    let pred_leaf_after = remove_cell_and_defrag(&pred_leaf_page, pred_pos)?;
    let promoted_cell = promote_leaf_index_cell(usable_size, left_child_u32, &pred_leaf_raw)?;

    // Try replacing `path[interior_depth].page.cells[pos]` in-place with `promoted_cell`.
    let base_int = remove_cell_and_defrag(&path[interior_depth].page, pos)?;
    match alloc_cell(&base_int, pos, &promoted_cell) {
        Ok(updated_int) => {
            path[interior_depth].page = updated_int;
            let (root_shrunk, merges, redistributions, mut pages_freed) = rebalance_index_upward(
                store,
                freelist,
                IndexRebalStart {
                    child_cfg,
                    page_count,
                    path,
                    cur_no: pred_leaf_no,
                    cur_page: pred_leaf_after,
                    dirty_ancestor: Some(interior_depth),
                },
            )?;
            pages_freed += free_pages(store, freelist, &old_ov_pages)?;
            Ok(DeleteOutcome {
                deleted: true,
                root_shrunk,
                merges,
                redistributions,
                pages_freed,
            })
        }
        Err(AllocError::PageFull) => {
            // Rare case: promoted predecessor cell is larger than the deleted interior cell
            // and overflows `int_page`. Persist `pred_leaf_after`, split `int_page`, and
            // propagate splits upward to the root.
            write_slotted_page(store, pred_leaf_no, &pred_leaf_after)?;

            let int_frame = path.swap_remove(interior_depth);
            path.truncate(interior_depth);

            let mut all_cells = extract_raw_cells(&int_frame.page);
            all_cells[pos] = promoted_cell;
            let parent_rmc = int_frame.page.right_most_child.ok_or(Error::Corrupt)?;
            let interior_child_cap = page_cell_capacity(child_cfg, PageKind::InteriorIndex);
            let split_idx = choose_promoted_split(&all_cells, interior_child_cap)
                .ok_or(Error::Corrupt)?;
            let left_rmc = interior_index_left_child(usable_size, &all_cells[split_idx])?;
            let left_cells = &all_cells[..split_idx];
            let right_cells = &all_cells[split_idx + 1..];

            if path.is_empty() {
                let left_no = alloc_page(store, freelist)?.page;
                let right_no = alloc_page(store, freelist)?.page;
                let left_page = build_slotted_page(
                    child_cfg,
                    PageKind::InteriorIndex,
                    Some(left_rmc),
                    Vec::new(),
                    int_frame.page.reserved_trailer.clone(),
                    left_cells,
                )?;
                let right_page = build_slotted_page(
                    child_cfg,
                    PageKind::InteriorIndex,
                    Some(parent_rmc),
                    Vec::new(),
                    int_frame.page.reserved_trailer.clone(),
                    right_cells,
                )?;
                write_slotted_page(store, left_no, &left_page)?;
                write_slotted_page(store, right_no, &right_page)?;

                let root_cell = rebind_interior_index_child(
                    usable_size,
                    left_no.get(),
                    &all_cells[split_idx],
                )?;
                let new_root = build_slotted_page(
                    int_frame.page.cfg,
                    PageKind::InteriorIndex,
                    Some(right_no.get()),
                    int_frame.page.page_one_header,
                    int_frame.page.reserved_trailer,
                    &[root_cell],
                )?;
                write_slotted_page(store, int_frame.page_no, &new_root)?;
            } else {
                let left_page = build_slotted_page(
                    child_cfg,
                    PageKind::InteriorIndex,
                    Some(left_rmc),
                    Vec::new(),
                    int_frame.page.reserved_trailer.clone(),
                    left_cells,
                )?;
                write_slotted_page(store, int_frame.page_no, &left_page)?;

                let right_no = alloc_page(store, freelist)?.page;
                let right_page = build_slotted_page(
                    child_cfg,
                    PageKind::InteriorIndex,
                    Some(parent_rmc),
                    Vec::new(),
                    int_frame.page.reserved_trailer.clone(),
                    right_cells,
                )?;
                write_slotted_page(store, right_no, &right_page)?;

                let promoted_up = rebind_interior_index_child(
                    usable_size,
                    int_frame.page_no.get(),
                    &all_cells[split_idx],
                )?;
                propagate_index_overflow_split(
                    store,
                    freelist,
                    child_cfg,
                    &mut path,
                    promoted_up,
                    right_no,
                )?;
            }

            let pages_freed = free_pages(store, freelist, &old_ov_pages)?;
            Ok(DeleteOutcome {
                deleted: true,
                root_shrunk: false,
                merges: 0,
                redistributions: 0,
                pages_freed,
            })
        }
        Err(_) => Err(Error::Corrupt),
    }
}

/// Convenience wrapper for [`delete_index`] using [`BinaryCollation`].
pub fn delete_index_binary<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    root: PageNo,
    target_key: &[RecordValue],
) -> Result<DeleteOutcome, Error> {
    delete_index(store, freelist, root, target_key, &BinaryCollation)
}

// ---------------------------------------------------------------------------
// Transactional / rollback-atomic wrappers over Phase 1 `Pager`
// ---------------------------------------------------------------------------

/// Executes [`delete_table`] inside a [`Pager`] write transaction with automatic
/// rollback error atomicity: if deletion fails for any reason (corruption, I/O,
/// invalid geometry), `pager.rollback()` reverts all uncommitted page cache mutations
/// and `*freelist` is restored to its exact pre-call value.
///
/// Requires `pager` to be in `TxMode::Idle` or `TxMode::Read` on entry.
/// On `Ok`, the write transaction remains active for the caller to commit or rollback.
pub fn delete_table_tx<F: DiskFile>(
    pager: &mut Pager<F>,
    freelist: &mut FreelistState,
    usable_size: usize,
    root: PageNo,
    rowid: i64,
) -> Result<DeleteOutcome, Error> {
    let saved_freelist = *freelist;
    pager.begin_write().map_err(|_| Error::Corrupt)?;
    let res = {
        let mut store = PagerPageStore::new(pager, freelist.page_count, usable_size)?;
        delete_table(&mut store, freelist, root, rowid)
    };
    match res {
        Ok(outcome) => Ok(outcome),
        Err(err) => {
            let _ = pager.rollback();
            *freelist = saved_freelist;
            Err(err)
        }
    }
}

/// Executes [`delete_index`] inside a [`Pager`] write transaction with automatic
/// rollback error atomicity.
///
/// Requires `pager` to be in `TxMode::Idle` or `TxMode::Read` on entry.
/// On `Ok`, the write transaction remains active for the caller to commit or rollback.
pub fn delete_index_tx<F: DiskFile, C: Collation>(
    pager: &mut Pager<F>,
    freelist: &mut FreelistState,
    usable_size: usize,
    root: PageNo,
    target_key: &[RecordValue],
    collation: &C,
) -> Result<DeleteOutcome, Error> {
    let saved_freelist = *freelist;
    pager.begin_write().map_err(|_| Error::Corrupt)?;
    let res = {
        let mut store = PagerPageStore::new(pager, freelist.page_count, usable_size)?;
        delete_index(&mut store, freelist, root, target_key, collation)
    };
    match res {
        Ok(outcome) => Ok(outcome),
        Err(err) => {
            let _ = pager.rollback();
            *freelist = saved_freelist;
            Err(err)
        }
    }
}

/// Convenience wrapper for [`delete_index_tx`] using [`BinaryCollation`].
pub fn delete_index_tx_binary<F: DiskFile>(
    pager: &mut Pager<F>,
    freelist: &mut FreelistState,
    usable_size: usize,
    root: PageNo,
    target_key: &[RecordValue],
) -> Result<DeleteOutcome, Error> {
    delete_index_tx(
        pager,
        freelist,
        usable_size,
        root,
        target_key,
        &BinaryCollation,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::btree::{
        insert_index_binary, insert_table, lookup_index_binary, lookup_table, scan_index_binary,
        scan_table, validate_freelist, validate_tree_binary, KeyBound, TreeKind, VecPageStore,
    };
    use crate::record::encode_record;
    use alloc::vec;

    fn make_empty_store(
        page_size: usize,
        root_kind: PageKind,
    ) -> (VecPageStore, FreelistState, PageNo) {
        let cfg_p1 = PageConfig::new(page_size as u32, 0, true).unwrap();
        let cfg_other = PageConfig::new(page_size as u32, 0, false).unwrap();
        let p1 = SlottedPage::new_empty(cfg_p1, PageKind::LeafTable, None).unwrap();
        let root_page = SlottedPage::new_empty(cfg_other, root_kind, None).unwrap();
        let pages = vec![encode_page(&p1).unwrap(), encode_page(&root_page).unwrap()];
        let store = VecPageStore::from_pages(pages, page_size).unwrap();
        let fl = FreelistState::new(0, 0, 2);
        (store, fl, page_id(2).unwrap())
    }

    #[test]
    fn table_delete_absent_is_noop() {
        let (mut store, mut fl, root) = make_empty_store(512, PageKind::LeafTable);
        let out = delete_table(&mut store, &mut fl, root, 42).unwrap();
        assert!(!out.deleted);
        assert_eq!(out.pages_freed, 0);
        assert_eq!(out.merges, 0);
    }

    #[test]
    fn table_delete_cascading_merges_root_shrink_and_reclaim() {
        let (mut store, mut fl, root) = make_empty_store(512, PageKind::LeafTable);

        // Insert 400 rows into 512-byte pages -> forces height >= 2.
        for k in 1..=400i64 {
            let payload = vec![(k & 0xff) as u8; 50];
            insert_table(&mut store, &mut fl, root, k, &payload).unwrap();
        }
        let v_before = validate_tree_binary(&mut store, root, TreeKind::Table).unwrap();
        assert!(v_before.height >= 2);
        assert_eq!(v_before.entry_count, 400);

        // Delete all 400 rows and verify root shrinks all the way back to height 0,
        // and all freed pages are tracked cleanly on the freelist!
        let mut total_merges = 0usize;
        let mut total_shrinks = 0usize;
        let mut total_freed = 0usize;
        for k in 1..=400i64 {
            let out = delete_table(&mut store, &mut fl, root, k).unwrap();
            assert!(out.deleted);
            total_merges += out.merges;
            if out.root_shrunk {
                total_shrinks += 1;
            }
            total_freed += out.pages_freed;

            if k % 50 == 0 {
                let v = validate_tree_binary(&mut store, root, TreeKind::Table).unwrap();
                assert_eq!(v.entry_count, (400 - k) as usize);
                let mut reserved = v.visited_pages.clone();
                reserved.insert(1);
                let vfl = validate_freelist(&mut store, fl.first_trunk, fl.total_free, &reserved, 10_000).unwrap();
                assert_eq!(vfl.total_free, fl.total_free);
            }
        }
        assert!(total_merges > 0);
        assert!(total_shrinks >= 2);
        assert!(total_freed > 0);

        let v_after = validate_tree_binary(&mut store, root, TreeKind::Table).unwrap();
        assert_eq!(v_after.height, 0);
        assert_eq!(v_after.entry_count, 0);
        assert_eq!(
            scan_table(&mut store, root, KeyBound::Unbounded, KeyBound::Unbounded)
                .unwrap()
                .len(),
            0
        );
        // All pages except page 1 and root page 2 should now be on the freelist!
        let mut reserved = v_after.visited_pages.clone();
        reserved.insert(1);
        let vfl = validate_freelist(&mut store, fl.first_trunk, fl.total_free, &reserved, 10_000).unwrap();
        assert_eq!(vfl.all_free.len() as u32 + 2, fl.page_count);
    }

    #[test]
    fn table_delete_reclaims_overflow_pages_and_reuses_freelist() {
        let (mut store, mut fl, root) = make_empty_store(512, PageKind::LeafTable);
        let big = vec![0xABu8; 2500];
        insert_table(&mut store, &mut fl, root, 10, &big).unwrap();
        let pc_after_insert = fl.page_count;
        let v1 = validate_tree_binary(&mut store, root, TreeKind::Table).unwrap();
        assert!(v1.overflow_pages.len() >= 4);

        let out = delete_table(&mut store, &mut fl, root, 10).unwrap();
        assert!(out.deleted);
        assert_eq!(out.pages_freed, v1.overflow_pages.len());
        assert_eq!(fl.total_free as usize, v1.overflow_pages.len());
        assert_eq!(lookup_table(&mut store, root, 10).unwrap(), None);

        // Re-inserting should reuse freelist pages without growing `page_count`!
        insert_table(&mut store, &mut fl, root, 20, &big).unwrap();
        assert_eq!(fl.page_count, pc_after_insert);
        assert_eq!(fl.total_free, 0);
        assert_eq!(lookup_table(&mut store, root, 20).unwrap(), Some(big));
    }

    #[test]
    fn index_delete_interior_leaf_merges_and_root_shrink() {
        let (mut store, mut fl, root) = make_empty_store(512, PageKind::LeafIndex);

        // Insert 250 index records -> multi-level Index B-Tree.
        let mut keys = Vec::new();
        for i in 1..=250i64 {
            let rec = vec![
                RecordValue::Text(alloc::format!("key-{i:04}-payload-0123456789").into_bytes()),
                RecordValue::Integer(i),
            ];
            let bytes = encode_record(&rec).unwrap();
            insert_index_binary(&mut store, &mut fl, root, &bytes).unwrap();
            keys.push(rec);
        }
        let v_before = validate_tree_binary(&mut store, root, TreeKind::Index).unwrap();
        assert!(v_before.height >= 2);
        assert_eq!(v_before.entry_count, 250);

        // Delete in interleaved order (hits both interior and leaf index keys!).
        let mut total_merges = 0usize;
        let mut total_shrinks = 0usize;
        for step in 0..250usize {
            let idx = (step * 73) % 250;
            let out = delete_index_binary(&mut store, &mut fl, root, &keys[idx]).unwrap();
            assert!(out.deleted);
            total_merges += out.merges;
            if out.root_shrunk {
                total_shrinks += 1;
            }
            assert_eq!(
                lookup_index_binary(&mut store, root, &keys[idx]).unwrap(),
                None
            );
            if step % 25 == 0 {
                let v = validate_tree_binary(&mut store, root, TreeKind::Index).unwrap();
                assert_eq!(v.entry_count, 250 - step - 1);
            }
        }
        assert!(total_merges > 0);
        assert!(total_shrinks >= 2);

        let v_after = validate_tree_binary(&mut store, root, TreeKind::Index).unwrap();
        assert_eq!(v_after.height, 0);
        assert_eq!(v_after.entry_count, 0);
        assert_eq!(
            scan_index_binary(&mut store, root, KeyBound::Unbounded, KeyBound::Unbounded)
                .unwrap()
                .len(),
            0
        );
        let mut reserved = v_after.visited_pages.clone();
        reserved.insert(1);
        let vfl = validate_freelist(&mut store, fl.first_trunk, fl.total_free, &reserved, 10_000).unwrap();
        assert_eq!(vfl.all_free.len() as u32 + 2, fl.page_count);
    }
}
