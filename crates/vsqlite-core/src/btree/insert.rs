//! Safe, iterative SQLite3 Table B+Tree (`0x05`/`0x0D`) and Index B-Tree (`0x02`/`0x0A`)
//! insertion, replacement, defragment-before-split, cascading splits, and root growth.
//!
//! Preserves the root page ID on root splits by moving old root contents into newly
//! allocated child pages, builds/reclaims overflow chains via Phase 2.2 (`build_overflow`)
//! and Phase 2.3 (`alloc_page` / `free_page`), and provides transactional rollback error
//! atomicity over Phase 1's [`Pager`].

use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;

use crate::btree::arena::{page_id, PagerPageStore};
use crate::btree::cell::{
    encode_interior_index_cell, encode_interior_table_cell, encode_leaf_index_cell,
    encode_leaf_table_cell, inline_payload_len, is_valid_cell_bytes, parse_cell, PageKind,
    ParsedCell,
};
use crate::btree::freelist::{alloc_page, free_page, FreelistState};
use crate::btree::key::{compare_record, BinaryCollation, Collation};
use crate::btree::overflow::{
    build_overflow, overflow_pages_needed, split_cell_payload, OverflowPageWriter,
};
use crate::btree::page::{
    alloc_cell, defrag, encode_page, try_insert_cell_in_place, AllocError, CellSlot, PageConfig,
    SlottedPage,
};
use crate::btree::tree::{
    load_slotted_page, materialize_cell_payload, store_usable_size, with_raw_page, BTreePageStore,
    BTreePageStoreMut,
};
use crate::pager::{PageNo, Pager};
use crate::record::{decode_record, RecordValue};
use crate::varint::encode_varint;
use crate::vfs::DiskFile;
use crate::Error;

/// Summary of a completed B-tree insertion or replacement.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InsertOutcome {
    /// `true` if an existing key was replaced; `false` if a new key was inserted.
    pub replaced: bool,
    /// `true` if the root page split and tree height increased by 1.
    pub root_split: bool,
    /// Total number of page splits performed (leaf + interior + root).
    pub splits: usize,
}

/// Zero-cost adapter bridging any [`BTreePageStoreMut`] to [`OverflowPageWriter`]
/// so insertion directly reuses Phase 2.2 [`build_overflow`].
struct StoreOverflowWriter<'a, S: BTreePageStoreMut>(&'a mut S);

impl<S: BTreePageStoreMut> OverflowPageWriter for StoreOverflowWriter<'_, S> {
    fn page_count(&self) -> u32 {
        crate::btree::freelist::FreelistPageReader::page_count(self.0)
    }

    fn usable_size(&self) -> usize {
        crate::btree::freelist::FreelistPageReader::usable_size(self.0)
    }

    fn write_page(&mut self, page_no: u32, data: &[u8]) -> Result<(), Error> {
        let pid = page_id(page_no)?;
        self.0.write_page_bytes(pid, data)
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
            }; 16],
            len: 0,
            overflow: Vec::new(),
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
}

/// Encodes an inline `LeafTable` cell into `buf` without heap allocation, returning
/// the encoded byte length. Caller must ensure `payload` has no overflow and
/// `buf.len() >= payload.len() + 18`.
#[inline]
fn encode_inline_leaf_table_cell_stack(rowid: i64, payload: &[u8], buf: &mut [u8]) -> usize {
    let mut v1 = [0u8; 9];
    let n1 = encode_varint(payload.len() as u64, &mut v1);
    buf[..n1].copy_from_slice(&v1[..n1]);
    let mut v2 = [0u8; 9];
    let n2 = encode_varint(rowid as u64, &mut v2);
    buf[n1..n1 + n2].copy_from_slice(&v2[..n2]);
    let n = n1 + n2;
    buf[n..n + payload.len()].copy_from_slice(payload);
    n + payload.len()
}

/// Encodes an inline `LeafIndex` cell into `buf` without heap allocation, returning
/// the encoded byte length. Caller must ensure `payload` has no overflow and
/// `buf.len() >= payload.len() + 9`.
#[inline]
fn encode_inline_leaf_index_cell_stack(payload: &[u8], buf: &mut [u8]) -> usize {
    let mut v1 = [0u8; 9];
    let n = encode_varint(payload.len() as u64, &mut v1);
    buf[..n].copy_from_slice(&v1[..n]);
    buf[n..n + payload.len()].copy_from_slice(payload);
    n + payload.len()
}

// ---------------------------------------------------------------------------
// Shared slotted-page, overflow, and splitting helpers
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

fn build_cell_overflow<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    kind: PageKind,
    usable_size: usize,
    payload: &[u8],
) -> Result<(Vec<u8>, Option<u32>), Error> {
    let (inline, overflow) = split_cell_payload(kind, usable_size, payload)?;
    if overflow.is_empty() {
        return Ok((inline.to_vec(), None));
    }
    let needed_u64 = overflow_pages_needed(usable_size, overflow.len() as u64)?;
    let needed = usize::try_from(needed_u64).map_err(|_| Error::Corrupt)?;
    let mut alloc_pages = Vec::with_capacity(needed);
    let mut i = 0usize;
    while i < needed {
        let outcome = alloc_page(store, freelist)?;
        alloc_pages.push(outcome.page);
        i += 1;
    }
    let mut writer = StoreOverflowWriter(store);
    let first_ov = build_overflow(&mut writer, overflow, &alloc_pages)?;
    Ok((inline.to_vec(), first_ov.map(|p| p.get())))
}

fn free_overflow_pages<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    pages: &[PageNo],
) -> Result<(), Error> {
    let mut i = 0usize;
    while i < pages.len() {
        let _ = free_page(store, freelist, pages[i])?;
        i += 1;
    }
    Ok(())
}

/// Removes cell at `pos` from `page` and defragments so all reclaimed bytes are contiguous.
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

fn extract_raw_cells(page: &SlottedPage) -> Vec<Vec<u8>> {
    let mut out = Vec::with_capacity(page.cells.len());
    let mut i = 0usize;
    while i < page.cells.len() {
        out.push(page.cells[i].data.clone());
        i += 1;
    }
    out
}

/// Partitions `all_cells` into contiguous chunks each fitting within `cap` bytes.
///
/// Prefers a byte-balanced 2-way split; falls back to greedy multi-way packing
/// (at most 3 chunks for a valid page + 1 large `LeafTable` cell).
fn partition_leaf_table_cells(all_cells: &[Vec<u8>], cap: usize) -> Result<Vec<Vec<Vec<u8>>>, Error> {
    let n = all_cells.len();
    if n == 0 {
        return Err(Error::Corrupt);
    }
    let total = cells_byte_cost(all_cells);
    if total <= cap {
        return Ok(vec![all_cells.to_vec()]);
    }

    // Try a balanced 2-way split first
    let mut best_split: Option<(usize, usize)> = None;
    let mut prefix = 0usize;
    let mut i = 0usize;
    while i + 1 < n {
        prefix += all_cells[i].len() + 2;
        let suffix = total - prefix;
        if prefix <= cap && suffix <= cap {
            let diff = prefix.abs_diff(suffix);
            match best_split {
                None => best_split = Some((i + 1, diff)),
                Some((_, best_diff)) if diff < best_diff => best_split = Some((i + 1, diff)),
                _ => {}
            }
        }
        i += 1;
    }
    if let Some((split_idx, _)) = best_split {
        return Ok(vec![
            all_cells[..split_idx].to_vec(),
            all_cells[split_idx..].to_vec(),
        ]);
    }

    // Fallback: greedy contiguous packing (handles e.g. [0.5*cap, 0.8*cap, 0.5*cap])
    let mut chunks: Vec<Vec<Vec<u8>>> = Vec::new();
    let mut cur_chunk: Vec<Vec<u8>> = Vec::new();
    let mut cur_bytes = 0usize;
    let mut j = 0usize;
    while j < n {
        let cost = all_cells[j].len() + 2;
        if cost > cap {
            return Err(Error::Corrupt);
        }
        if !cur_chunk.is_empty() && cur_bytes + cost > cap {
            chunks.push(cur_chunk);
            cur_chunk = Vec::new();
            cur_bytes = 0;
        }
        cur_chunk.push(all_cells[j].clone());
        cur_bytes += cost;
        j += 1;
    }
    if !cur_chunk.is_empty() {
        chunks.push(cur_chunk);
    }
    if chunks.len() < 2 {
        return Err(Error::Corrupt);
    }
    Ok(chunks)
}

/// Chooses a byte-balanced split index `s` (`0 <= s < n`) for splitting an interior page
/// or Index leaf page where element `s` is promoted up to the parent.
///
/// Prefers `1 <= s <= n - 2` when `n >= 3` so both left and right halves are non-empty.
fn choose_promoted_split(all_cells: &[Vec<u8>], cap: usize) -> Result<usize, Error> {
    let n = all_cells.len();
    if n < 2 {
        return Err(Error::Corrupt);
    }
    let total = cells_byte_cost(all_cells);
    let mut best: Option<(usize, usize)> = None;
    let mut prefix = 0usize;

    let min_s = if n >= 3 { 1usize } else { 0usize };
    let max_s = if n >= 3 { n - 2 } else { n - 1 };

    let mut i = 0usize;
    while i < n {
        let cost_i = all_cells[i].len() + 2;
        let suffix = total - prefix - cost_i;
        if i >= min_s && i <= max_s && prefix <= cap && suffix <= cap {
            let diff = prefix.abs_diff(suffix);
            match best {
                None => best = Some((i, diff)),
                Some((_, best_diff)) if diff < best_diff => best = Some((i, diff)),
                _ => {}
            }
        }
        prefix += cost_i;
        i += 1;
    }

    if let Some((s, _)) = best {
        return Ok(s);
    }

    // Fallback: relax non-empty constraint if needed
    prefix = 0;
    let mut j = 0usize;
    while j < n {
        let cost_j = all_cells[j].len() + 2;
        let suffix = total - prefix - cost_j;
        if prefix <= cap && suffix <= cap {
            return Ok(j);
        }
        prefix += cost_j;
        j += 1;
    }

    Err(Error::Corrupt)
}

// ---------------------------------------------------------------------------
// Table B+Tree helpers & insertion (`0x05` / `0x0D`)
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

/// Inserts or replaces `(rowid, payload)` in a SQLite3 Table B+Tree (`0x05`/`0x0D`)
/// rooted at `root`, preserving `root`'s page ID on root splits.
pub fn insert_table<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    root: PageNo,
    rowid: i64,
    payload: &[u8],
) -> Result<InsertOutcome, Error> {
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

    enum TableStep {
        Descend { child_idx: usize, next_child: u32 },
        Leaf { pos: usize, found: bool },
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
                let child_idx = raw.binary_search_interior_table(rowid)?;
                let next_child = if child_idx < raw.cell_count() {
                    raw.interior_table_cell(child_idx)?.0
                } else {
                    raw.right_most_child().ok_or(Error::Corrupt)?
                };
                Ok(TableStep::Descend {
                    child_idx,
                    next_child,
                })
            } else {
                let (pos, found) = raw.binary_search_leaf_table(rowid)?;
                Ok(TableStep::Leaf { pos, found })
            }
        })?;

        match step {
            TableStep::Descend {
                child_idx,
                next_child,
            } => {
                light_path.push(LightFrame {
                    page_no: cur,
                    child_idx,
                });
                cur = next_child;
            }
            TableStep::Leaf { pos, found } => break (cur_pid, pos, found),
        }
    };

    // 2. Fast path: new inline leaf insert directly into the page buffer (zero heap allocs).
    if !found {
        let (_inline_len, has_overflow) =
            inline_payload_len(PageKind::LeafTable, usable_size, payload.len() as u64)?;
        if !has_overflow {
            let leaf_cfg = PageConfig::new(page_size, reserved_bytes, leaf_no.get() == 1)?;
            let mut stack_buf = [0u8; 512];
            let heap_buf;
            let cell_slice: &[u8] = if payload.len() + 18 <= stack_buf.len() {
                let len = encode_inline_leaf_table_cell_stack(rowid, payload, &mut stack_buf);
                &stack_buf[..len]
            } else {
                heap_buf = encode_leaf_table_cell(
                    usable_size,
                    payload.len() as u64,
                    rowid,
                    payload,
                    None,
                )?;
                &heap_buf
            };

            if let Some(leaf_bytes) = store.write_btree_page_mut(leaf_no.get())? {
                if try_insert_cell_in_place(leaf_bytes, leaf_cfg, lo, cell_slice)? {
                    return Ok(InsertOutcome {
                        replaced: false,
                        root_split: false,
                        splits: 0,
                    });
                }
            }
        }
    }

    // 3. Fallback: load full SlottedPage for replacement, overflow, defrag, or split.
    let leaf_page = load_slotted_page(store, leaf_no.get())?;

    // Collect old overflow pages on replacement before mutating anything.
    let old_ov_pages = if found {
        let parsed = parse_cell(PageKind::LeafTable, usable_size, &leaf_page.cells[lo].data)?;
        let (_old_payload, ov) = materialize_cell_payload(store, &parsed)?;
        ov
    } else {
        Vec::new()
    };

    // Build overflow chain (if any) and encode the new LeafTable cell.
    let (inline, new_ov) =
        build_cell_overflow(store, freelist, PageKind::LeafTable, usable_size, payload)?;
    let new_cell = encode_leaf_table_cell(
        usable_size,
        payload.len() as u64,
        rowid,
        &inline,
        new_ov,
    )?;

    // Try SlottedPage insertion / replacement (with defragment-before-split),
    // skipping a doomed defrag when a non-replacement leaf has zero reclaimable space.
    let definitely_full = !found
        && leaf_page.freeblocks.is_empty()
        && leaf_page.fragmented_free_bytes == 0
        && leaf_page.header_and_pointer_end() + 2 + new_cell.len()
            > leaf_page.cell_content_start as usize;

    if !definitely_full {
        let base_leaf = if found {
            remove_cell_and_defrag(&leaf_page, lo)?
        } else {
            leaf_page.clone()
        };

        match alloc_cell(&base_leaf, lo, &new_cell) {
            Ok(updated_leaf) => {
                write_slotted_page(store, leaf_no, &updated_leaf)?;
                free_overflow_pages(store, freelist, &old_ov_pages)?;
                return Ok(InsertOutcome {
                    replaced: found,
                    root_split: false,
                    splits: 0,
                });
            }
            Err(AllocError::PageFull) => {}
            Err(_) => return Err(Error::Corrupt),
        }
    }

    // Materialize ancestor SlottedPages only now that a split is required.
    let mut path = light_path.materialize(store)?;

    // 4. Leaf split!
    let mut all_cells = extract_raw_cells(&leaf_page);
    if found {
        all_cells[lo] = new_cell;
    } else {
        all_cells.insert(lo, new_cell);
    }

    let child_cap = page_cell_capacity(child_cfg, PageKind::LeafTable);
    let chunks = partition_leaf_table_cells(&all_cells, child_cap)?;
    let mut splits = 1usize;

    // Special case: single huge cell on page-1 root that fits on a non-page-1 child.
    if chunks.len() == 1 {
        if !path.is_empty() || !leaf_page.cfg.is_page_one {
            return Err(Error::Corrupt);
        }
        let child_no = alloc_page(store, freelist)?.page;
        let child_page = build_slotted_page(
            child_cfg,
            PageKind::LeafTable,
            None,
            Vec::new(),
            leaf_page.reserved_trailer.clone(),
            &chunks[0],
        )?;
        write_slotted_page(store, child_no, &child_page)?;
        let new_root = build_slotted_page(
            leaf_page.cfg,
            PageKind::InteriorTable,
            Some(child_no.get()),
            leaf_page.page_one_header,
            leaf_page.reserved_trailer,
            &[],
        )?;
        write_slotted_page(store, leaf_no, &new_root)?;
        free_overflow_pages(store, freelist, &old_ov_pages)?;
        return Ok(InsertOutcome {
            replaced: found,
            root_split: true,
            splits,
        });
    }

    // Compute Table B+Tree separators: max rowid of each left chunk (keys stay in leaves).
    let mut seps: Vec<i64> = Vec::with_capacity(chunks.len() - 1);
    let mut ci = 0usize;
    while ci + 1 < chunks.len() {
        let last_cell = chunks[ci].last().ok_or(Error::Corrupt)?;
        seps.push(parse_leaf_table_rowid(usable_size, last_cell)?);
        ci += 1;
    }

    // Root leaf split: preserve root page ID by moving old root contents to new children.
    if path.is_empty() {
        let mut child_nos: Vec<PageNo> = Vec::with_capacity(chunks.len());
        let mut i = 0usize;
        while i < chunks.len() {
            let pno = alloc_page(store, freelist)?.page;
            let cpage = build_slotted_page(
                child_cfg,
                PageKind::LeafTable,
                None,
                Vec::new(),
                leaf_page.reserved_trailer.clone(),
                &chunks[i],
            )?;
            write_slotted_page(store, pno, &cpage)?;
            child_nos.push(pno);
            i += 1;
        }
        let mut root_cells = Vec::with_capacity(seps.len());
        let mut j = 0usize;
        while j < seps.len() {
            root_cells.push(encode_interior_table_cell(child_nos[j].get(), seps[j]));
            j += 1;
        }
        let rmc = child_nos.last().ok_or(Error::Corrupt)?.get();
        let new_root = build_slotted_page(
            leaf_page.cfg,
            PageKind::InteriorTable,
            Some(rmc),
            leaf_page.page_one_header,
            leaf_page.reserved_trailer,
            &root_cells,
        )?;
        write_slotted_page(store, leaf_no, &new_root)?;
        free_overflow_pages(store, freelist, &old_ov_pages)?;
        return Ok(InsertOutcome {
            replaced: found,
            root_split: true,
            splits,
        });
    }

    // Non-root leaf split: reuse `leaf_no` for chunks[0], allocate new pages for chunks[1..].
    let left_page = build_slotted_page(
        child_cfg,
        PageKind::LeafTable,
        None,
        Vec::new(),
        leaf_page.reserved_trailer.clone(),
        &chunks[0],
    )?;
    write_slotted_page(store, leaf_no, &left_page)?;

    let mut sibling_nos: Vec<PageNo> = Vec::with_capacity(chunks.len());
    sibling_nos.push(leaf_no);
    let mut k = 1usize;
    while k < chunks.len() {
        let pno = alloc_page(store, freelist)?.page;
        let spage = build_slotted_page(
            child_cfg,
            PageKind::LeafTable,
            None,
            Vec::new(),
            leaf_page.reserved_trailer.clone(),
            &chunks[k],
        )?;
        write_slotted_page(store, pno, &spage)?;
        sibling_nos.push(pno);
        k += 1;
    }

    let mut promoted_cells: Vec<Vec<u8>> = Vec::with_capacity(seps.len());
    let mut s = 0usize;
    while s < seps.len() {
        promoted_cells.push(encode_interior_table_cell(sibling_nos[s].get(), seps[s]));
        s += 1;
    }
    let mut rightmost_sibling = *sibling_nos.last().ok_or(Error::Corrupt)?;

    // 5. Propagate separators upward through interior ancestors, splitting as needed.
    let mut root_split = false;
    while let Some(frame) = path.pop() {
        let mut parent_cells = extract_raw_cells(&frame.page);
        let mut parent_rmc = frame.page.right_most_child.ok_or(Error::Corrupt)?;

        if frame.child_idx < parent_cells.len() {
            let (_old_child, old_sep) =
                parse_interior_table_cell(usable_size, &parent_cells[frame.child_idx])?;
            parent_cells[frame.child_idx] =
                encode_interior_table_cell(rightmost_sibling.get(), old_sep);
        } else {
            parent_rmc = rightmost_sibling.get();
        }

        // Insert promoted_cells right before `frame.child_idx`.
        let mut idx = 0usize;
        while idx < promoted_cells.len() {
            parent_cells.insert(frame.child_idx + idx, promoted_cells[idx].clone());
            idx += 1;
        }

        let parent_cap = page_cell_capacity(frame.page.cfg, PageKind::InteriorTable);
        if cells_byte_cost(&parent_cells) <= parent_cap {
            let updated_parent = build_slotted_page(
                frame.page.cfg,
                PageKind::InteriorTable,
                Some(parent_rmc),
                frame.page.page_one_header,
                frame.page.reserved_trailer,
                &parent_cells,
            )?;
            write_slotted_page(store, frame.page_no, &updated_parent)?;
            break;
        }

        // Split interior table page: promote middle separator key upward.
        splits += 1;
        let interior_child_cap = page_cell_capacity(child_cfg, PageKind::InteriorTable);
        let split_idx = choose_promoted_split(&parent_cells, interior_child_cap)?;
        let (left_rmc, promoted_sep) =
            parse_interior_table_cell(usable_size, &parent_cells[split_idx])?;
        let left_cells = &parent_cells[..split_idx];
        let right_cells = &parent_cells[split_idx + 1..];

        if path.is_empty() {
            // Root interior split: preserve root page ID!
            let left_no = alloc_page(store, freelist)?.page;
            let right_no = alloc_page(store, freelist)?.page;

            let left_page = build_slotted_page(
                child_cfg,
                PageKind::InteriorTable,
                Some(left_rmc),
                Vec::new(),
                frame.page.reserved_trailer.clone(),
                left_cells,
            )?;
            let right_page = build_slotted_page(
                child_cfg,
                PageKind::InteriorTable,
                Some(parent_rmc),
                Vec::new(),
                frame.page.reserved_trailer.clone(),
                right_cells,
            )?;
            write_slotted_page(store, left_no, &left_page)?;
            write_slotted_page(store, right_no, &right_page)?;

            let root_cell = encode_interior_table_cell(left_no.get(), promoted_sep);
            let new_root = build_slotted_page(
                frame.page.cfg,
                PageKind::InteriorTable,
                Some(right_no.get()),
                frame.page.page_one_header,
                frame.page.reserved_trailer,
                &[root_cell],
            )?;
            write_slotted_page(store, frame.page_no, &new_root)?;
            root_split = true;
            break;
        } else {
            // Non-root interior split: reuse `frame.page_no` for left, allocate `right_no`.
            let left_page = build_slotted_page(
                child_cfg,
                PageKind::InteriorTable,
                Some(left_rmc),
                Vec::new(),
                frame.page.reserved_trailer.clone(),
                left_cells,
            )?;
            write_slotted_page(store, frame.page_no, &left_page)?;

            let right_no = alloc_page(store, freelist)?.page;
            let right_page = build_slotted_page(
                child_cfg,
                PageKind::InteriorTable,
                Some(parent_rmc),
                Vec::new(),
                frame.page.reserved_trailer.clone(),
                right_cells,
            )?;
            write_slotted_page(store, right_no, &right_page)?;

            promoted_cells = vec![encode_interior_table_cell(
                frame.page_no.get(),
                promoted_sep,
            )];
            rightmost_sibling = right_no;
        }
    }

    free_overflow_pages(store, freelist, &old_ov_pages)?;
    Ok(InsertOutcome {
        replaced: found,
        root_split,
        splits,
    })
}

// ---------------------------------------------------------------------------
// Index B-Tree helpers & insertion (`0x02` / `0x0A`)
// ---------------------------------------------------------------------------

fn read_index_cell_record<S: BTreePageStoreMut>(
    store: &mut S,
    kind: PageKind,
    usable_size: usize,
    data: &[u8],
) -> Result<Vec<RecordValue>, Error> {
    let parsed = parse_cell(kind, usable_size, data)?;
    let (payload, _ov) = materialize_cell_payload(store, &parsed)?;
    decode_record(&payload)
}

fn interior_index_left_child(usable_size: usize, data: &[u8]) -> Result<u32, Error> {
    match parse_cell(PageKind::InteriorIndex, usable_size, data)? {
        ParsedCell::InteriorIndex { left_child, .. } => Ok(left_child),
        _ => Err(Error::Corrupt),
    }
}

/// Converts a `LeafIndex` cell into an `InteriorIndex` cell by prepending `left_child`.
/// Sound because SQLite3 uses the exact same `inline_payload_len` formula for `0x0A` and `0x02`.
fn promote_leaf_index_cell(
    usable_size: usize,
    left_child: u32,
    leaf_cell: &[u8],
) -> Result<Vec<u8>, Error> {
    let mut out = Vec::with_capacity(4 + leaf_cell.len());
    out.extend_from_slice(&left_child.to_be_bytes());
    out.extend_from_slice(leaf_cell);
    if !is_valid_cell_bytes(PageKind::InteriorIndex, usable_size, &out) {
        return Err(Error::Corrupt);
    }
    Ok(out)
}

/// Replaces the 4-byte `left_child` prefix of an `InteriorIndex` cell.
fn rebind_interior_index_child(
    usable_size: usize,
    new_left_child: u32,
    interior_cell: &[u8],
) -> Result<Vec<u8>, Error> {
    if interior_cell.len() < 5 {
        return Err(Error::Corrupt);
    }
    let mut out = Vec::with_capacity(interior_cell.len());
    out.extend_from_slice(&new_left_child.to_be_bytes());
    out.extend_from_slice(&interior_cell[4..]);
    if !is_valid_cell_bytes(PageKind::InteriorIndex, usable_size, &out) {
        return Err(Error::Corrupt);
    }
    Ok(out)
}

/// Propagates a single promoted `InteriorIndex` cell and `rightmost_sibling` upward
/// through `path`, splitting interior index pages and growing the root as needed.
fn propagate_index_splits<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    child_cfg: PageConfig,
    path: &mut Vec<DescentFrame>,
    mut promoted_cell: Vec<u8>,
    mut rightmost_sibling: PageNo,
    splits: &mut usize,
) -> Result<bool, Error> {
    let usable_size = child_cfg.usable_size();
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
            return Ok(false);
        }

        // Split interior index page: promote middle entry upward.
        *splits += 1;
        let interior_child_cap = page_cell_capacity(child_cfg, PageKind::InteriorIndex);
        let split_idx = choose_promoted_split(&parent_cells, interior_child_cap)?;
        let left_rmc = interior_index_left_child(usable_size, &parent_cells[split_idx])?;
        let left_cells = &parent_cells[..split_idx];
        let right_cells = &parent_cells[split_idx + 1..];

        if path.is_empty() {
            // Root interior index split: preserve root page ID!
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

            let root_cell = rebind_interior_index_child(
                usable_size,
                left_no.get(),
                &parent_cells[split_idx],
            )?;
            let new_root = build_slotted_page(
                frame.page.cfg,
                PageKind::InteriorIndex,
                Some(right_no.get()),
                frame.page.page_one_header,
                frame.page.reserved_trailer,
                &[root_cell],
            )?;
            write_slotted_page(store, frame.page_no, &new_root)?;
            return Ok(true);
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
    Ok(false)
}

/// Inserts or replaces an encoded SQLite3 index record `record_bytes` (full key including
/// trailing rowid suffix) in an Index B-Tree (`0x02`/`0x0A`) rooted at `root` under `collation`.
///
/// Preserves `root`'s page ID on root splits.
pub fn insert_index<S: BTreePageStoreMut, C: Collation>(
    store: &mut S,
    freelist: &mut FreelistState,
    root: PageNo,
    record_bytes: &[u8],
    collation: &C,
) -> Result<InsertOutcome, Error> {
    let page_count = BTreePageStore::page_count(store);
    if freelist.page_count != page_count || root.get() > page_count {
        return Err(Error::Corrupt);
    }
    let target_key = decode_record(record_bytes)?;
    let usable_size = store_usable_size(store)?;
    let page_size = store.page_size();
    let reserved_bytes = store.reserved_bytes();
    let child_cfg = PageConfig::new(page_size, reserved_bytes, false)?;

    // 1. Zero-copy descent from root, checking both interior and leaf pages for an existing key.
    let mut light_path = LightDescentPath::new();
    let mut cur = root.get();
    let mut fuel = page_count as usize;

    enum IndexStep {
        Descend { child_idx: usize, next_child: u32 },
        Target { kind: PageKind, pos: usize, found: bool },
        NeedOverflowSearch,
    }

    let (target_no, target_kind, pos, found) = loop {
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
            let mut matched = false;
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                let parsed = raw.parse_cell_at(mid)?;
                let (_total, inline, ov) = parsed.payload_info().ok_or(Error::Corrupt)?;
                if ov.is_some() {
                    return Ok(IndexStep::NeedOverflowSearch);
                }
                let cell_rec = decode_record(inline)?;
                match compare_record(&target_key, &cell_rec, collation) {
                    Ordering::Equal => {
                        lo = mid;
                        matched = true;
                        break;
                    }
                    Ordering::Less => hi = mid,
                    Ordering::Greater => lo = mid + 1,
                }
            }
            if matched || kind.is_leaf() {
                return Ok(IndexStep::Target {
                    kind,
                    pos: lo,
                    found: matched,
                });
            }
            let next_child = if lo < cell_count {
                raw.interior_index_left_child(lo)?
            } else {
                raw.right_most_child().ok_or(Error::Corrupt)?
            };
            Ok(IndexStep::Descend {
                child_idx: lo,
                next_child,
            })
        })?;

        match step {
            IndexStep::Descend {
                child_idx,
                next_child,
            } => {
                light_path.push(LightFrame {
                    page_no: cur,
                    child_idx,
                });
                cur = next_child;
            }
            IndexStep::Target { kind, pos, found } => break (cur_pid, kind, pos, found),
            IndexStep::NeedOverflowSearch => {
                let page = load_slotted_page(store, cur)?;
                let mut lo = 0usize;
                let mut hi = page.cells.len();
                let mut matched = false;
                while lo < hi {
                    let mid = lo + (hi - lo) / 2;
                    let cell_rec = read_index_cell_record(
                        store,
                        page.kind,
                        usable_size,
                        &page.cells[mid].data,
                    )?;
                    match compare_record(&target_key, &cell_rec, collation) {
                        Ordering::Equal => {
                            lo = mid;
                            matched = true;
                            break;
                        }
                        Ordering::Less => hi = mid,
                        Ordering::Greater => lo = mid + 1,
                    }
                }
                if matched || page.kind.is_leaf() {
                    break (cur_pid, page.kind, lo, matched);
                }
                let next_child = if lo < page.cells.len() {
                    interior_index_left_child(usable_size, &page.cells[lo].data)?
                } else {
                    page.right_most_child.ok_or(Error::Corrupt)?
                };
                light_path.push(LightFrame {
                    page_no: cur,
                    child_idx: lo,
                });
                cur = next_child;
            }
        }
    };

    // 2. Fast path: new inline LeafIndex insert directly into the page buffer.
    if !found && target_kind == PageKind::LeafIndex {
        let (_inline_len, has_overflow) =
            inline_payload_len(PageKind::LeafIndex, usable_size, record_bytes.len() as u64)?;
        if !has_overflow {
            let target_cfg = PageConfig::new(page_size, reserved_bytes, target_no.get() == 1)?;
            let mut stack_buf = [0u8; 512];
            let heap_buf;
            let cell_slice: &[u8] = if record_bytes.len() + 9 <= stack_buf.len() {
                let len = encode_inline_leaf_index_cell_stack(record_bytes, &mut stack_buf);
                &stack_buf[..len]
            } else {
                heap_buf = encode_leaf_index_cell(
                    usable_size,
                    record_bytes.len() as u64,
                    record_bytes,
                    None,
                )?;
                &heap_buf
            };

            if let Some(target_bytes) = store.write_btree_page_mut(target_no.get())? {
                if try_insert_cell_in_place(target_bytes, target_cfg, pos, cell_slice)? {
                    return Ok(InsertOutcome {
                        replaced: false,
                        root_split: false,
                        splits: 0,
                    });
                }
            }
        }
    }

    // 3. Fallback: load full SlottedPage for replacement, overflow, defrag, or split.
    let target_page = load_slotted_page(store, target_no.get())?;

    // Collect old overflow pages on replacement before mutating anything.
    let (old_ov_pages, old_left_child) = if found {
        let parsed = parse_cell(target_page.kind, usable_size, &target_page.cells[pos].data)?;
        let left_child = match parsed {
            ParsedCell::InteriorIndex { left_child, .. } => Some(left_child),
            _ => None,
        };
        let (_old_payload, ov) = materialize_cell_payload(store, &parsed)?;
        (ov, left_child)
    } else {
        (Vec::new(), None)
    };

    // Build overflow chain (if any) and encode the new Index cell.
    let (inline, new_ov) = build_cell_overflow(
        store,
        freelist,
        target_page.kind,
        usable_size,
        record_bytes,
    )?;
    let new_cell = match target_page.kind {
        PageKind::LeafIndex => encode_leaf_index_cell(
            usable_size,
            record_bytes.len() as u64,
            &inline,
            new_ov,
        )?,
        PageKind::InteriorIndex => {
            let lc = old_left_child.ok_or(Error::Corrupt)?;
            encode_interior_index_cell(
                usable_size,
                lc,
                record_bytes.len() as u64,
                &inline,
                new_ov,
            )?
        }
        _ => return Err(Error::Corrupt),
    };

    // Try SlottedPage insertion / replacement (with defragment-before-split),
    // skipping a doomed defrag when a non-replacement page has zero reclaimable space.
    let definitely_full = !found
        && target_page.freeblocks.is_empty()
        && target_page.fragmented_free_bytes == 0
        && target_page.header_and_pointer_end() + 2 + new_cell.len()
            > target_page.cell_content_start as usize;

    if !definitely_full {
        let base_page = if found {
            remove_cell_and_defrag(&target_page, pos)?
        } else {
            target_page.clone()
        };

        match alloc_cell(&base_page, pos, &new_cell) {
            Ok(updated_page) => {
                write_slotted_page(store, target_no, &updated_page)?;
                free_overflow_pages(store, freelist, &old_ov_pages)?;
                return Ok(InsertOutcome {
                    replaced: found,
                    root_split: false,
                    splits: 0,
                });
            }
            Err(AllocError::PageFull) => {}
            Err(_) => return Err(Error::Corrupt),
        }
    }

    // Materialize ancestor SlottedPages only now that a split is required.
    let mut path = light_path.materialize(store)?;

    // 3. Page is full -> split target page (leaf or interior) and propagate upward!
    let mut all_cells = extract_raw_cells(&target_page);
    if found {
        all_cells[pos] = new_cell;
    } else {
        all_cells.insert(pos, new_cell);
    }

    let mut splits = 1usize;

    if target_page.kind == PageKind::LeafIndex {
        let leaf_child_cap = page_cell_capacity(child_cfg, PageKind::LeafIndex);
        let split_idx = choose_promoted_split(&all_cells, leaf_child_cap)?;
        let left_cells = &all_cells[..split_idx];
        let promoted_leaf = &all_cells[split_idx];
        let right_cells = &all_cells[split_idx + 1..];

        if path.is_empty() {
            // Root leaf index split: preserve root page ID!
            let left_no = alloc_page(store, freelist)?.page;
            let right_no = alloc_page(store, freelist)?.page;

            let left_page = build_slotted_page(
                child_cfg,
                PageKind::LeafIndex,
                None,
                Vec::new(),
                target_page.reserved_trailer.clone(),
                left_cells,
            )?;
            let right_page = build_slotted_page(
                child_cfg,
                PageKind::LeafIndex,
                None,
                Vec::new(),
                target_page.reserved_trailer.clone(),
                right_cells,
            )?;
            write_slotted_page(store, left_no, &left_page)?;
            write_slotted_page(store, right_no, &right_page)?;

            let root_cell = promote_leaf_index_cell(usable_size, left_no.get(), promoted_leaf)?;
            let new_root = build_slotted_page(
                target_page.cfg,
                PageKind::InteriorIndex,
                Some(right_no.get()),
                target_page.page_one_header,
                target_page.reserved_trailer,
                &[root_cell],
            )?;
            write_slotted_page(store, target_no, &new_root)?;
            free_overflow_pages(store, freelist, &old_ov_pages)?;
            Ok(InsertOutcome {
                replaced: found,
                root_split: true,
                splits,
            })
        } else {
            // Non-root leaf index split: reuse `target_no` for left, allocate `right_no`.
            let left_page = build_slotted_page(
                child_cfg,
                PageKind::LeafIndex,
                None,
                Vec::new(),
                target_page.reserved_trailer.clone(),
                left_cells,
            )?;
            write_slotted_page(store, target_no, &left_page)?;

            let right_no = alloc_page(store, freelist)?.page;
            let right_page = build_slotted_page(
                child_cfg,
                PageKind::LeafIndex,
                None,
                Vec::new(),
                target_page.reserved_trailer.clone(),
                right_cells,
            )?;
            write_slotted_page(store, right_no, &right_page)?;

            let promoted_cell =
                promote_leaf_index_cell(usable_size, target_no.get(), promoted_leaf)?;
            let root_split = propagate_index_splits(
                store,
                freelist,
                child_cfg,
                &mut path,
                promoted_cell,
                right_no,
                &mut splits,
            )?;
            free_overflow_pages(store, freelist, &old_ov_pages)?;
            Ok(InsertOutcome {
                replaced: found,
                root_split,
                splits,
            })
        }
    } else {
        // Interior index replacement caused overflow -> split this interior page directly!
        let parent_rmc = target_page.right_most_child.ok_or(Error::Corrupt)?;
        let interior_child_cap = page_cell_capacity(child_cfg, PageKind::InteriorIndex);
        let split_idx = choose_promoted_split(&all_cells, interior_child_cap)?;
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
                target_page.reserved_trailer.clone(),
                left_cells,
            )?;
            let right_page = build_slotted_page(
                child_cfg,
                PageKind::InteriorIndex,
                Some(parent_rmc),
                Vec::new(),
                target_page.reserved_trailer.clone(),
                right_cells,
            )?;
            write_slotted_page(store, left_no, &left_page)?;
            write_slotted_page(store, right_no, &right_page)?;

            let root_cell =
                rebind_interior_index_child(usable_size, left_no.get(), &all_cells[split_idx])?;
            let new_root = build_slotted_page(
                target_page.cfg,
                PageKind::InteriorIndex,
                Some(right_no.get()),
                target_page.page_one_header,
                target_page.reserved_trailer,
                &[root_cell],
            )?;
            write_slotted_page(store, target_no, &new_root)?;
            free_overflow_pages(store, freelist, &old_ov_pages)?;
            Ok(InsertOutcome {
                replaced: found,
                root_split: true,
                splits,
            })
        } else {
            let left_page = build_slotted_page(
                child_cfg,
                PageKind::InteriorIndex,
                Some(left_rmc),
                Vec::new(),
                target_page.reserved_trailer.clone(),
                left_cells,
            )?;
            write_slotted_page(store, target_no, &left_page)?;

            let right_no = alloc_page(store, freelist)?.page;
            let right_page = build_slotted_page(
                child_cfg,
                PageKind::InteriorIndex,
                Some(parent_rmc),
                Vec::new(),
                target_page.reserved_trailer.clone(),
                right_cells,
            )?;
            write_slotted_page(store, right_no, &right_page)?;

            let promoted_cell =
                rebind_interior_index_child(usable_size, target_no.get(), &all_cells[split_idx])?;
            let root_split = propagate_index_splits(
                store,
                freelist,
                child_cfg,
                &mut path,
                promoted_cell,
                right_no,
                &mut splits,
            )?;
            free_overflow_pages(store, freelist, &old_ov_pages)?;
            Ok(InsertOutcome {
                replaced: found,
                root_split,
                splits,
            })
        }
    }
}

/// Convenience wrapper for [`insert_index`] using [`BinaryCollation`].
pub fn insert_index_binary<S: BTreePageStoreMut>(
    store: &mut S,
    freelist: &mut FreelistState,
    root: PageNo,
    record_bytes: &[u8],
) -> Result<InsertOutcome, Error> {
    insert_index(store, freelist, root, record_bytes, &BinaryCollation)
}

// ---------------------------------------------------------------------------
// Transactional / rollback-atomic wrappers over Phase 1 `Pager`
// ---------------------------------------------------------------------------

/// Executes [`insert_table`] inside a [`Pager`] write transaction with automatic
/// rollback error atomicity: if insertion fails for any reason (corruption, I/O,
/// invalid geometry), `pager.rollback()` reverts all uncommitted page cache mutations
/// and `*freelist` is restored to its exact pre-call value.
///
/// Requires `pager` to be in `TxMode::Idle` or `TxMode::Read` on entry.
/// On `Ok`, the write transaction remains active for the caller to commit or rollback.
pub fn insert_table_tx<F: DiskFile>(
    pager: &mut Pager<F>,
    freelist: &mut FreelistState,
    usable_size: usize,
    root: PageNo,
    rowid: i64,
    payload: &[u8],
) -> Result<InsertOutcome, Error> {
    let saved_freelist = *freelist;
    pager.begin_write().map_err(|_| Error::Corrupt)?;
    let res = {
        let mut store = PagerPageStore::new(pager, freelist.page_count, usable_size)?;
        insert_table(&mut store, freelist, root, rowid, payload)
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

/// Executes [`insert_index`] inside a [`Pager`] write transaction with automatic
/// rollback error atomicity.
///
/// Requires `pager` to be in `TxMode::Idle` or `TxMode::Read` on entry.
/// On `Ok`, the write transaction remains active for the caller to commit or rollback.
pub fn insert_index_tx<F: DiskFile, C: Collation>(
    pager: &mut Pager<F>,
    freelist: &mut FreelistState,
    usable_size: usize,
    root: PageNo,
    record_bytes: &[u8],
    collation: &C,
) -> Result<InsertOutcome, Error> {
    let saved_freelist = *freelist;
    pager.begin_write().map_err(|_| Error::Corrupt)?;
    let res = {
        let mut store = PagerPageStore::new(pager, freelist.page_count, usable_size)?;
        insert_index(&mut store, freelist, root, record_bytes, collation)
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

/// Convenience wrapper for [`insert_index_tx`] using [`BinaryCollation`].
pub fn insert_index_tx_binary<F: DiskFile>(
    pager: &mut Pager<F>,
    freelist: &mut FreelistState,
    usable_size: usize,
    root: PageNo,
    record_bytes: &[u8],
) -> Result<InsertOutcome, Error> {
    insert_index_tx(
        pager,
        freelist,
        usable_size,
        root,
        record_bytes,
        &BinaryCollation,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::btree::{
        lookup_index_binary, lookup_table, scan_index_binary, scan_table, validate_tree_binary,
        KeyBound, TreeKind, VecPageStore,
    };
    use crate::record::encode_record;

    fn make_empty_store(page_size: usize, root_kind: PageKind) -> (VecPageStore, FreelistState, PageNo) {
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
    fn table_insert_cascading_splits_and_replacement() {
        let (mut store, mut fl, root) = make_empty_store(512, PageKind::LeafTable);
        let mut saw_root_split = false;

        // Insert 600 rows into 512-byte pages -> forces height >= 2 (cascading interior splits!)
        for k in 1..=600i64 {
            let payload = vec![(k & 0xff) as u8; 60];
            let out = insert_table(&mut store, &mut fl, root, k, &payload).unwrap();
            assert!(!out.replaced);
            if out.root_split {
                saw_root_split = true;
            }
        }
        assert!(saw_root_split);

        let vt = validate_tree_binary(&mut store, root, TreeKind::Table).unwrap();
        assert!(vt.height >= 2, "expected height >= 2, got {}", vt.height);
        assert_eq!(vt.entry_count, 600);

        // Replace an existing row with an overflow payload, then replace back with small payload
        let big = vec![0xAB; 1200];
        let out_rep1 = insert_table(&mut store, &mut fl, root, 42, &big).unwrap();
        assert!(out_rep1.replaced);
        assert_eq!(lookup_table(&mut store, root, 42).unwrap(), Some(big));

        let small = vec![0xCD; 12];
        let out_rep2 = insert_table(&mut store, &mut fl, root, 42, &small).unwrap();
        assert!(out_rep2.replaced);
        assert!(fl.total_free >= 2, "old overflow pages should be reclaimed to freelist");
        assert_eq!(lookup_table(&mut store, root, 42).unwrap(), Some(small));

        let vt2 = validate_tree_binary(&mut store, root, TreeKind::Table).unwrap();
        assert_eq!(vt2.entry_count, 600);
        let scanned = scan_table(&mut store, root, KeyBound::Unbounded, KeyBound::Unbounded).unwrap();
        assert_eq!(scanned.len(), 600);
    }

    #[test]
    fn index_insert_cascading_splits_and_replacement() {
        let (mut store, mut fl, root) = make_empty_store(512, PageKind::LeafIndex);
        let mut saw_root_split = false;

        for k in 1..=250i64 {
            let rec = encode_record(&[
                RecordValue::Text(alloc::format!("key-{k:04}-payload-abcdef-0123456789").into_bytes()),
                RecordValue::Integer(k),
            ])
            .unwrap();
            let out = insert_index_binary(&mut store, &mut fl, root, &rec).unwrap();
            assert!(!out.replaced);
            if out.root_split {
                saw_root_split = true;
            }
        }
        assert!(saw_root_split);

        let vt = validate_tree_binary(&mut store, root, TreeKind::Index).unwrap();
        assert!(vt.height >= 2, "expected height >= 2, got {}", vt.height);
        assert_eq!(vt.entry_count, 250);

        // Replace an existing key (tests both interior and leaf matches across keys)
        for k in [1i64, 50, 125, 250] {
            let key_vals = vec![
                RecordValue::Text(alloc::format!("key-{k:04}-payload-abcdef-0123456789").into_bytes()),
                RecordValue::Integer(k),
            ];
            let rec = encode_record(&key_vals).unwrap();
            let out = insert_index_binary(&mut store, &mut fl, root, &rec).unwrap();
            assert!(out.replaced);
            assert_eq!(lookup_index_binary(&mut store, root, &key_vals).unwrap(), Some(rec));
        }

        let scanned =
            scan_index_binary(&mut store, root, KeyBound::Unbounded, KeyBound::Unbounded).unwrap();
        assert_eq!(scanned.len(), 250);
    }
}
