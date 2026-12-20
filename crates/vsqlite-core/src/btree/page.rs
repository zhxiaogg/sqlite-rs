//! SQLite3 B-tree slotted-page codec, cell allocation, and defragmentation.
//!
//! Implements total, panic-free decoding and canonical encoding of SQLite3 B-tree
//! pages (SQLite File Format §1.6) for all four page kinds (`0x02`, `0x05`, `0x0A`, `0x0D`),
//! including page-1 100-byte database header offset, reserved bytes, `0 => 65536`
//! cell content start encoding, freeblock chain validation, raw cell allocation,
//! and page defragmentation.

use alloc::vec;
use alloc::vec::Vec;

use crate::btree::cell::{is_valid_cell_bytes, parse_cell, PageKind, ParsedCell};
use crate::btree::key::compare_rowid;
use crate::header::{is_valid_page_size, MIN_USABLE_PAGE_SIZE, SQLITE_HEADER_SIZE};
use crate::varint::decode_varint;
use crate::Error;
use core::cmp::Ordering;

/// Maximum fragmented free bytes SQLite3 accumulates before defragmenting.
pub const MAX_FRAGMENTED_FREE_BYTES: u8 = 60;

/// Minimum size of a SQLite3 freeblock in bytes (2-byte next pointer + 2-byte size).
pub const MIN_FREEBLOCK_SIZE: usize = 4;

/// Configuration describing the geometry of a SQLite3 B-tree page.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PageConfig {
    /// Total page size in bytes (power of two in `512..=65536`).
    pub page_size: u32,
    /// Reserved bytes at the end of every page (`0..=255`).
    pub reserved_bytes: u8,
    /// Whether this is database page 1 (which carries the 100-byte database header prefix).
    pub is_page_one: bool,
}

impl PageConfig {
    /// Creates a new `PageConfig` if it satisfies SQLite3 page geometry constraints.
    pub fn new(page_size: u32, reserved_bytes: u8, is_page_one: bool) -> Result<Self, Error> {
        let cfg = Self {
            page_size,
            reserved_bytes,
            is_page_one,
        };
        if cfg.is_valid() {
            Ok(cfg)
        } else {
            Err(Error::Corrupt)
        }
    }

    /// Returns `true` iff `page_size` is a valid SQLite3 power-of-two size and
    /// `usable_size = page_size - reserved_bytes >= 480`.
    pub fn is_valid(&self) -> bool {
        if !is_valid_page_size(self.page_size) {
            return false;
        }
        let usable = self.page_size.saturating_sub(self.reserved_bytes as u32);
        usable >= MIN_USABLE_PAGE_SIZE
    }

    /// Number of usable bytes on the page (`page_size - reserved_bytes`).
    pub fn usable_size(&self) -> usize {
        self.page_size.saturating_sub(self.reserved_bytes as u32) as usize
    }

    /// Byte offset where the B-tree page header begins (`100` for page 1, `0` otherwise).
    pub fn header_offset(&self) -> usize {
        if self.is_page_one {
            SQLITE_HEADER_SIZE
        } else {
            0
        }
    }
}

/// A freeblock entry in the B-tree page's freeblock chain.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Freeblock {
    /// Byte offset of the freeblock within the page (`cell_content_start..usable_size`).
    pub offset: u16,
    /// Total byte length of the freeblock (`>= 4`).
    pub size: u16,
}

/// A cell stored in the slotted page, combining its physical byte offset with its raw bytes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CellSlot {
    /// Byte offset of the cell within the page (`cell_content_start..usable_size`).
    pub offset: u16,
    /// Exact raw bytes of the cell.
    pub data: Vec<u8>,
}

/// Error returned by `alloc_cell`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AllocError {
    /// Not enough free space remains on the page even after defragmentation.
    PageFull,
    /// Insertion index exceeds `page.cells.len()`.
    InvalidIndex,
    /// Provided cell bytes do not form a valid exact-length SQLite3 cell for this page.
    InvalidCell,
    /// Input page violates `PageInv`.
    CorruptPage,
}

/// Structured, verified representation of a SQLite3 B-tree slotted page.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SlottedPage {
    /// Page geometry configuration.
    pub cfg: PageConfig,
    /// B-tree page kind (`0x02`, `0x05`, `0x0A`, or `0x0D`).
    pub kind: PageKind,
    /// Right-most child page pointer (`Some` iff `kind.is_interior()`).
    pub right_most_child: Option<u32>,
    /// Start offset of the cell content area (`header_end..=usable_size`, up to `65536`).
    pub cell_content_start: u32,
    /// Count of fragmented free bytes inside the cell content area.
    pub fragmented_free_bytes: u8,
    /// Logical ordered cells (matching the cell pointer array order).
    pub cells: Vec<CellSlot>,
    /// Freeblock chain in strictly increasing offset order.
    pub freeblocks: Vec<Freeblock>,
    /// 100-byte database header prefix on page 1 (empty when `!cfg.is_page_one`).
    pub page_one_header: Vec<u8>,
    /// Reserved bytes at the end of the page (length `cfg.reserved_bytes`).
    pub reserved_trailer: Vec<u8>,
}

impl SlottedPage {
    /// Creates an empty valid slotted page with the given configuration and kind.
    pub fn new_empty(
        cfg: PageConfig,
        kind: PageKind,
        right_most_child: Option<u32>,
    ) -> Result<Self, Error> {
        if !cfg.is_valid() || right_most_child.is_some() != kind.is_interior() {
            return Err(Error::Corrupt);
        }
        Ok(Self {
            cfg,
            kind,
            right_most_child,
            cell_content_start: cfg.usable_size() as u32,
            fragmented_free_bytes: 0,
            cells: Vec::new(),
            freeblocks: Vec::new(),
            page_one_header: vec![0u8; cfg.header_offset()],
            reserved_trailer: vec![0u8; cfg.reserved_bytes as usize],
        })
    }

    /// Returns the logical ordered sequence of cell byte slices (`CellSeq`),
    /// independent of physical on-page offsets.
    pub fn cell_seq(&self) -> Vec<&[u8]> {
        let mut out = Vec::with_capacity(self.cells.len());
        let mut i = 0usize;
        while i < self.cells.len() {
            out.push(self.cells[i].data.as_slice());
            i += 1;
        }
        out
    }

    /// Returns the end offset of the cell pointer array (`header_offset + header_size + 2 * cells.len()`).
    pub fn header_and_pointer_end(&self) -> usize {
        self.cfg.header_offset() + self.kind.header_size() + self.cells.len() * 2
    }

    /// Parses all cells in logical order into zero-copy `ParsedCell` views.
    pub fn parsed_cells(&self) -> Result<Vec<ParsedCell<'_>>, Error> {
        let usable = self.cfg.usable_size();
        let mut out = Vec::with_capacity(self.cells.len());
        let mut i = 0usize;
        while i < self.cells.len() {
            let parsed = parse_cell(self.kind, usable, &self.cells[i].data)?;
            if parsed.byte_len() != self.cells[i].data.len() {
                return Err(Error::Corrupt);
            }
            out.push(parsed);
            i += 1;
        }
        Ok(out)
    }

    /// Checks the full slotted-page structural invariant (`PageInv`).
    pub fn check_inv(&self) -> bool {
        if !self.cfg.is_valid() {
            return false;
        }
        if self.right_most_child.is_some() != self.kind.is_interior() {
            return false;
        }
        if self.page_one_header.len() != self.cfg.header_offset() {
            return false;
        }
        if self.reserved_trailer.len() != self.cfg.reserved_bytes as usize {
            return false;
        }

        let usable = self.cfg.usable_size();
        let Some(ptr_bytes) = self.cells.len().checked_mul(2) else {
            return false;
        };
        let Some(header_end) = self
            .cfg
            .header_offset()
            .checked_add(self.kind.header_size())
            .and_then(|v| v.checked_add(ptr_bytes))
        else {
            return false;
        };

        let content_start = self.cell_content_start as usize;
        if header_end > content_start || content_start > usable {
            return false;
        }

        let mut intervals: Vec<(usize, usize)> =
            Vec::with_capacity(self.cells.len() + self.freeblocks.len());

        // Validate cells
        let mut i = 0usize;
        while i < self.cells.len() {
            let cell = &self.cells[i];
            let off = cell.offset as usize;
            let len = cell.data.len();
            if len == 0 || off < content_start {
                return false;
            }
            let Some(end) = off.checked_add(len) else {
                return false;
            };
            if end > usable {
                return false;
            }
            if !is_valid_cell_bytes(self.kind, usable, &cell.data) {
                return false;
            }
            intervals.push((off, end));
            i += 1;
        }

        // Validate freeblock chain (strictly increasing, non-overlapping, in-bounds)
        let mut prev_fb_end: Option<usize> = None;
        let mut j = 0usize;
        while j < self.freeblocks.len() {
            let fb = self.freeblocks[j];
            let off = fb.offset as usize;
            let sz = fb.size as usize;
            if sz < MIN_FREEBLOCK_SIZE || off < content_start {
                return false;
            }
            let Some(end) = off.checked_add(sz) else {
                return false;
            };
            if end > usable {
                return false;
            }
            if let Some(prev_end) = prev_fb_end {
                if prev_end > off {
                    return false;
                }
            }
            prev_fb_end = Some(end);
            intervals.push((off, end));
            j += 1;
        }

        // Check pairwise disjointness of all cell and freeblock extents via sorted sweep
        intervals.sort_unstable_by_key(|&(start, _)| start);
        let mut k = 1usize;
        while k < intervals.len() {
            if intervals[k - 1].1 > intervals[k].0 {
                return false;
            }
            k += 1;
        }

        true
    }
}

#[inline]
fn read_be_u16(slice: &[u8], offset: usize) -> Result<u16, Error> {
    let end = offset.checked_add(2).ok_or(Error::Corrupt)?;
    let bytes = slice.get(offset..end).ok_or(Error::Corrupt)?;
    Ok(u16::from_be_bytes([bytes[0], bytes[1]]))
}

#[inline]
fn read_be_u32(slice: &[u8], offset: usize) -> Result<u32, Error> {
    let end = offset.checked_add(4).ok_or(Error::Corrupt)?;
    let bytes = slice.get(offset..end).ok_or(Error::Corrupt)?;
    Ok(u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]))
}

/// Decodes a raw SQLite3 B-tree page buffer into a validated `SlottedPage`.
///
/// Total and panic-free on any input buffer and configuration. All truncation,
/// out-of-bounds, overlap, and format errors are normalized to `Err(Error::Corrupt)`.
pub fn decode_page(cfg: PageConfig, bytes: &[u8]) -> Result<SlottedPage, Error> {
    if !cfg.is_valid() || bytes.len() != cfg.page_size as usize {
        return Err(Error::Corrupt);
    }

    let usable = cfg.usable_size();
    let hdr_off = cfg.header_offset();

    let kind_byte = *bytes.get(hdr_off).ok_or(Error::Corrupt)?;
    let kind = PageKind::from_byte(kind_byte)?;
    let hdr_size = kind.header_size();

    let first_freeblock = read_be_u16(bytes, hdr_off + 1)?;
    let cell_count = read_be_u16(bytes, hdr_off + 3)? as usize;
    let raw_content_start = read_be_u16(bytes, hdr_off + 5)?;
    let cell_content_start: usize = if raw_content_start == 0 {
        65_536
    } else {
        raw_content_start as usize
    };
    let fragmented_free_bytes = *bytes.get(hdr_off + 7).ok_or(Error::Corrupt)?;

    let right_most_child = if kind.is_interior() {
        Some(read_be_u32(bytes, hdr_off + 8)?)
    } else {
        None
    };

    let ptr_array_start = hdr_off.checked_add(hdr_size).ok_or(Error::Corrupt)?;
    let ptr_array_len = cell_count.checked_mul(2).ok_or(Error::Corrupt)?;
    let ptr_array_end = ptr_array_start
        .checked_add(ptr_array_len)
        .ok_or(Error::Corrupt)?;

    if ptr_array_end > cell_content_start || cell_content_start > usable {
        return Err(Error::Corrupt);
    }

    let mut intervals: Vec<(usize, usize)> = Vec::with_capacity(cell_count);

    // Decode cell pointer array and parse every cell extent
    let mut cells: Vec<CellSlot> = Vec::with_capacity(cell_count);
    let mut i = 0usize;
    while i < cell_count {
        let ptr_u16 = read_be_u16(bytes, ptr_array_start + i * 2)?;
        let ptr = ptr_u16 as usize;
        if ptr < cell_content_start || ptr >= usable {
            return Err(Error::Corrupt);
        }
        let cell_slice = bytes.get(ptr..usable).ok_or(Error::Corrupt)?;
        let parsed = parse_cell(kind, usable, cell_slice)?;
        let cell_len = parsed.byte_len();
        if cell_len == 0 {
            return Err(Error::Corrupt);
        }
        let cell_end = ptr.checked_add(cell_len).ok_or(Error::Corrupt)?;
        if cell_end > usable {
            return Err(Error::Corrupt);
        }
        let data = bytes
            .get(ptr..cell_end)
            .ok_or(Error::Corrupt)?
            .to_vec();
        cells.push(CellSlot {
            offset: ptr_u16,
            data,
        });
        intervals.push((ptr, cell_end));
        i += 1;
    }

    // Decode freeblock chain (strictly increasing, non-overlapping, in-bounds)
    let mut freeblocks: Vec<Freeblock> = Vec::new();
    let mut cur_fb = first_freeblock as usize;
    let max_steps = usable / MIN_FREEBLOCK_SIZE;
    let mut steps = 0usize;
    while cur_fb != 0 {
        if steps >= max_steps {
            return Err(Error::Corrupt);
        }
        if cur_fb < cell_content_start {
            return Err(Error::Corrupt);
        }
        let fb_hdr_end = cur_fb
            .checked_add(MIN_FREEBLOCK_SIZE)
            .ok_or(Error::Corrupt)?;
        if fb_hdr_end > usable {
            return Err(Error::Corrupt);
        }
        let next_fb = read_be_u16(bytes, cur_fb)? as usize;
        let fb_size_u16 = read_be_u16(bytes, cur_fb + 2)?;
        let fb_size = fb_size_u16 as usize;
        if fb_size < MIN_FREEBLOCK_SIZE {
            return Err(Error::Corrupt);
        }
        let fb_end = cur_fb.checked_add(fb_size).ok_or(Error::Corrupt)?;
        if fb_end > usable {
            return Err(Error::Corrupt);
        }
        if next_fb != 0 && next_fb < fb_end {
            return Err(Error::Corrupt);
        }
        freeblocks.push(Freeblock {
            offset: cur_fb as u16,
            size: fb_size_u16,
        });
        intervals.push((cur_fb, fb_end));
        cur_fb = next_fb;
        steps += 1;
    }

    // Verify pairwise disjointness of all cells and freeblocks
    intervals.sort_unstable_by_key(|&(start, _)| start);
    let mut k = 1usize;
    while k < intervals.len() {
        if intervals[k - 1].1 > intervals[k].0 {
            return Err(Error::Corrupt);
        }
        k += 1;
    }

    let page_one_header = bytes.get(0..hdr_off).ok_or(Error::Corrupt)?.to_vec();
    let reserved_trailer = bytes
        .get(usable..cfg.page_size as usize)
        .ok_or(Error::Corrupt)?
        .to_vec();

    Ok(SlottedPage {
        cfg,
        kind,
        right_most_child,
        cell_content_start: cell_content_start as u32,
        fragmented_free_bytes,
        cells,
        freeblocks,
        page_one_header,
        reserved_trailer,
    })
}

/// Encodes a validated `SlottedPage` into its canonical raw SQLite3 page buffer.
///
/// Returns `Err(Error::Corrupt)` if `page` fails `check_inv()`.
pub fn encode_page(page: &SlottedPage) -> Result<Vec<u8>, Error> {
    if !page.check_inv() {
        return Err(Error::Corrupt);
    }

    let page_size = page.cfg.page_size as usize;
    let usable = page.cfg.usable_size();
    let hdr_off = page.cfg.header_offset();
    let mut out = vec![0u8; page_size];

    // Copy page-1 100-byte header prefix if present
    if hdr_off > 0 {
        out[0..hdr_off].copy_from_slice(&page.page_one_header);
    }

    // Write B-tree page header
    out[hdr_off] = page.kind.to_byte();

    let first_fb: u16 = if page.freeblocks.is_empty() {
        0
    } else {
        page.freeblocks[0].offset
    };
    out[hdr_off + 1..hdr_off + 3].copy_from_slice(&first_fb.to_be_bytes());

    let cell_count = page.cells.len() as u16;
    out[hdr_off + 3..hdr_off + 5].copy_from_slice(&cell_count.to_be_bytes());

    let raw_content_start: u16 = if page.cell_content_start == 65_536 {
        0
    } else {
        page.cell_content_start as u16
    };
    out[hdr_off + 5..hdr_off + 7].copy_from_slice(&raw_content_start.to_be_bytes());
    out[hdr_off + 7] = page.fragmented_free_bytes;

    if let Some(rmc) = page.right_most_child {
        out[hdr_off + 8..hdr_off + 12].copy_from_slice(&rmc.to_be_bytes());
    }

    // Write cell pointer array and cell bodies
    let ptr_array_start = hdr_off + page.kind.header_size();
    let mut i = 0usize;
    while i < page.cells.len() {
        let cell = &page.cells[i];
        let p_off = ptr_array_start + i * 2;
        out[p_off..p_off + 2].copy_from_slice(&cell.offset.to_be_bytes());
        let c_start = cell.offset as usize;
        let c_end = c_start + cell.data.len();
        out[c_start..c_end].copy_from_slice(&cell.data);
        i += 1;
    }

    // Write freeblock chain headers
    let mut j = 0usize;
    while j < page.freeblocks.len() {
        let fb = page.freeblocks[j];
        let next_fb: u16 = if j + 1 < page.freeblocks.len() {
            page.freeblocks[j + 1].offset
        } else {
            0
        };
        let f_off = fb.offset as usize;
        out[f_off..f_off + 2].copy_from_slice(&next_fb.to_be_bytes());
        out[f_off + 2..f_off + 4].copy_from_slice(&fb.size.to_be_bytes());
        j += 1;
    }

    // Copy reserved trailer bytes
    if !page.reserved_trailer.is_empty() {
        out[usable..page_size].copy_from_slice(&page.reserved_trailer);
    }

    Ok(out)
}

/// Defragments a slotted page by packing all live cells contiguously at the end
/// of the usable area, preserving logical cell order (`CellSeq`) and eliminating
/// all freeblocks and fragmented free bytes.
pub fn defrag(page: &SlottedPage) -> SlottedPage {
    let mut cursor = page.cfg.usable_size();
    let mut new_cells = Vec::with_capacity(page.cells.len());

    let mut i = 0usize;
    while i < page.cells.len() {
        let data = page.cells[i].data.clone();
        cursor = cursor.saturating_sub(data.len());
        new_cells.push(CellSlot {
            offset: cursor as u16,
            data,
        });
        i += 1;
    }

    SlottedPage {
        cfg: page.cfg,
        kind: page.kind,
        right_most_child: page.right_most_child,
        cell_content_start: cursor as u32,
        fragmented_free_bytes: 0,
        cells: new_cells,
        freeblocks: Vec::new(),
        page_one_header: page.page_one_header.clone(),
        reserved_trailer: page.reserved_trailer.clone(),
    }
}

/// Allocates space for `cell_bytes` and inserts it at logical position `index`
/// (`0..=page.cells.len()`), returning the updated `SlottedPage`.
///
/// Allocation order (matching SQLite3's slotted-page allocator):
/// 1. First-fit freeblock reuse (if the cell pointer array has 2 free bytes before `cell_content_start`).
/// 2. Bump-down allocation from `cell_content_start` (if `header_end + 2 + cell_len <= cell_content_start`).
/// 3. Defragment the page and bump-down allocate (if total free space suffices).
/// 4. Otherwise returns `Err(AllocError::PageFull)`.
pub fn alloc_cell(
    page: &SlottedPage,
    index: usize,
    cell_bytes: &[u8],
) -> Result<SlottedPage, AllocError> {
    if !page.check_inv() {
        return Err(AllocError::CorruptPage);
    }
    if index > page.cells.len() {
        return Err(AllocError::InvalidIndex);
    }
    let usable = page.cfg.usable_size();
    if cell_bytes.is_empty() || !is_valid_cell_bytes(page.kind, usable, cell_bytes) {
        return Err(AllocError::InvalidCell);
    }

    let cell_len = cell_bytes.len();
    let new_header_end = page.header_and_pointer_end() + 2;
    let content_start = page.cell_content_start as usize;

    // 1. Try allocating from an existing freeblock if the pointer array has 2 bytes of room
    if new_header_end <= content_start {
        let mut idx = 0usize;
        while idx < page.freeblocks.len() {
            let fb = page.freeblocks[idx];
            let fb_size = fb.size as usize;
            if fb_size >= cell_len {
                let rem = fb_size - cell_len;
                let can_use = rem == 0
                    || rem >= MIN_FREEBLOCK_SIZE
                    || (page.fragmented_free_bytes as usize + rem
                        <= MAX_FRAGMENTED_FREE_BYTES as usize);
                if can_use {
                    let mut new_freeblocks = page.freeblocks.clone();
                    let mut new_frag = page.fragmented_free_bytes;
                    let cell_offset: u16;
                    if rem == 0 {
                        new_freeblocks.remove(idx);
                        cell_offset = fb.offset;
                    } else if rem >= MIN_FREEBLOCK_SIZE {
                        new_freeblocks[idx] = Freeblock {
                            offset: fb.offset,
                            size: rem as u16,
                        };
                        cell_offset = (fb.offset as usize + rem) as u16;
                    } else {
                        new_freeblocks.remove(idx);
                        new_frag = (new_frag as usize + rem) as u8;
                        cell_offset = (fb.offset as usize + rem) as u16;
                    }

                    let mut new_cells = page.cells.clone();
                    new_cells.insert(
                        index,
                        CellSlot {
                            offset: cell_offset,
                            data: cell_bytes.to_vec(),
                        },
                    );
                    return Ok(SlottedPage {
                        cfg: page.cfg,
                        kind: page.kind,
                        right_most_child: page.right_most_child,
                        cell_content_start: page.cell_content_start,
                        fragmented_free_bytes: new_frag,
                        cells: new_cells,
                        freeblocks: new_freeblocks,
                        page_one_header: page.page_one_header.clone(),
                        reserved_trailer: page.reserved_trailer.clone(),
                    });
                }
            }
            idx += 1;
        }
    }

    // 2. Bump-down allocation from the gap between pointer array and cell_content_start
    if new_header_end + cell_len <= content_start {
        let new_start = content_start - cell_len;
        let mut new_cells = page.cells.clone();
        new_cells.insert(
            index,
            CellSlot {
                offset: new_start as u16,
                data: cell_bytes.to_vec(),
            },
        );
        return Ok(SlottedPage {
            cfg: page.cfg,
            kind: page.kind,
            right_most_child: page.right_most_child,
            cell_content_start: new_start as u32,
            fragmented_free_bytes: page.fragmented_free_bytes,
            cells: new_cells,
            freeblocks: page.freeblocks.clone(),
            page_one_header: page.page_one_header.clone(),
            reserved_trailer: page.reserved_trailer.clone(),
        });
    }

    // 3. Defragment first, then try bump-down allocation
    let defragged = defrag(page);
    let defrag_start = defragged.cell_content_start as usize;
    if new_header_end + cell_len <= defrag_start {
        let new_start = defrag_start - cell_len;
        let mut new_cells = defragged.cells;
        new_cells.insert(
            index,
            CellSlot {
                offset: new_start as u16,
                data: cell_bytes.to_vec(),
            },
        );
        return Ok(SlottedPage {
            cfg: defragged.cfg,
            kind: defragged.kind,
            right_most_child: defragged.right_most_child,
            cell_content_start: new_start as u32,
            fragmented_free_bytes: 0,
            cells: new_cells,
            freeblocks: Vec::new(),
            page_one_header: defragged.page_one_header,
            reserved_trailer: defragged.reserved_trailer,
        });
    }

    Err(AllocError::PageFull)
}

// ---------------------------------------------------------------------------
// Zero-copy slotted-page view & in-place cell mutation
// ---------------------------------------------------------------------------

/// Lightweight, zero-copy view over a raw SQLite3 B-tree page buffer.
///
/// Validates the B-tree page header and cell-pointer array bounds in `O(1)` without
/// allocating or decoding untouched cells. Individual cells are parsed on demand
/// during `O(log N)` binary search or sequential cursor scans.
#[derive(Debug, Clone, Copy)]
pub struct RawSlottedPage<'a> {
    bytes: &'a [u8],
    usable: usize,
    hdr_off: usize,
    kind: PageKind,
    first_freeblock: u16,
    cell_count: usize,
    cell_content_start: usize,
    fragmented_free_bytes: u8,
    right_most_child: Option<u32>,
    ptr_array_start: usize,
}

impl<'a> RawSlottedPage<'a> {
    /// Parses and validates the B-tree page header and pointer-array bounds of `bytes`
    /// in `O(1)` time with zero heap allocations.
    pub fn parse(cfg: PageConfig, bytes: &'a [u8]) -> Result<Self, Error> {
        if !cfg.is_valid() || bytes.len() != cfg.page_size as usize {
            return Err(Error::Corrupt);
        }

        let usable = cfg.usable_size();
        let hdr_off = cfg.header_offset();

        let kind_byte = *bytes.get(hdr_off).ok_or(Error::Corrupt)?;
        let kind = PageKind::from_byte(kind_byte)?;
        let hdr_size = kind.header_size();

        let first_freeblock = read_be_u16(bytes, hdr_off + 1)?;
        let cell_count = read_be_u16(bytes, hdr_off + 3)? as usize;
        let raw_content_start = read_be_u16(bytes, hdr_off + 5)?;
        let cell_content_start: usize = if raw_content_start == 0 {
            65_536
        } else {
            raw_content_start as usize
        };
        let fragmented_free_bytes = *bytes.get(hdr_off + 7).ok_or(Error::Corrupt)?;

        let right_most_child = if kind.is_interior() {
            Some(read_be_u32(bytes, hdr_off + 8)?)
        } else {
            None
        };

        let ptr_array_start = hdr_off.checked_add(hdr_size).ok_or(Error::Corrupt)?;
        let ptr_array_len = cell_count.checked_mul(2).ok_or(Error::Corrupt)?;
        let ptr_array_end = ptr_array_start
            .checked_add(ptr_array_len)
            .ok_or(Error::Corrupt)?;

        if ptr_array_end > cell_content_start || cell_content_start > usable {
            return Err(Error::Corrupt);
        }

        Ok(Self {
            bytes,
            usable,
            hdr_off,
            kind,
            first_freeblock,
            cell_count,
            cell_content_start,
            fragmented_free_bytes,
            right_most_child,
            ptr_array_start,
        })
    }

    /// Returns the B-tree page kind (`0x02`, `0x05`, `0x0A`, or `0x0D`).
    #[inline]
    pub fn kind(&self) -> PageKind {
        self.kind
    }

    /// Returns the number of cells stored on this page.
    #[inline]
    pub fn cell_count(&self) -> usize {
        self.cell_count
    }

    /// Returns the right-most child page number (`Some` iff interior page).
    #[inline]
    pub fn right_most_child(&self) -> Option<u32> {
        self.right_most_child
    }

    /// Returns the usable byte size of this page (`page_size - reserved_bytes`).
    #[inline]
    pub fn usable_size(&self) -> usize {
        self.usable
    }

    /// Returns the start offset of the cell content area (`ptr_array_end..=usable`).
    #[inline]
    pub fn cell_content_start(&self) -> usize {
        self.cell_content_start
    }

    /// Returns the byte offset of the cell at logical index `idx`, validating bounds.
    #[inline]
    pub fn cell_offset(&self, idx: usize) -> Result<usize, Error> {
        if idx >= self.cell_count {
            return Err(Error::Corrupt);
        }
        let ptr = read_be_u16(self.bytes, self.ptr_array_start + idx * 2)? as usize;
        if ptr < self.cell_content_start || ptr >= self.usable {
            return Err(Error::Corrupt);
        }
        Ok(ptr)
    }

    /// Parses the cell at logical index `idx` into a zero-copy [`ParsedCell`].
    #[inline]
    pub fn parse_cell_at(&self, idx: usize) -> Result<ParsedCell<'a>, Error> {
        let ptr = self.cell_offset(idx)?;
        parse_cell(self.kind, self.usable, &self.bytes[ptr..self.usable])
    }

    /// Decodes `(left_child, rowid)` of an `InteriorTable` cell at logical index `idx`.
    #[inline]
    pub fn interior_table_cell(&self, idx: usize) -> Result<(u32, i64), Error> {
        if self.kind != PageKind::InteriorTable {
            return Err(Error::Corrupt);
        }
        let ptr = self.cell_offset(idx)?;
        let slice = &self.bytes[ptr..self.usable];
        let left_child = read_be_u32(slice, 0)?;
        let (rowid_raw, _) = decode_varint(&slice[4..]).map_err(|_| Error::Corrupt)?;
        Ok((left_child, rowid_raw as i64))
    }

    /// Decodes the `rowid` key of a `LeafTable` cell at logical index `idx` without
    /// touching its payload bytes.
    #[inline]
    pub fn leaf_table_rowid(&self, idx: usize) -> Result<i64, Error> {
        if self.kind != PageKind::LeafTable {
            return Err(Error::Corrupt);
        }
        let ptr = self.cell_offset(idx)?;
        let slice = &self.bytes[ptr..self.usable];
        let (_payload_len, p_len) = decode_varint(slice).map_err(|_| Error::Corrupt)?;
        let rest = slice.get(p_len..).ok_or(Error::Corrupt)?;
        let (rowid_raw, _) = decode_varint(rest).map_err(|_| Error::Corrupt)?;
        Ok(rowid_raw as i64)
    }

    /// Decodes the 4-byte `left_child` pointer of an `InteriorIndex` cell at logical index `idx`.
    #[inline]
    pub fn interior_index_left_child(&self, idx: usize) -> Result<u32, Error> {
        if self.kind != PageKind::InteriorIndex {
            return Err(Error::Corrupt);
        }
        let ptr = self.cell_offset(idx)?;
        let slice = &self.bytes[ptr..self.usable];
        read_be_u32(slice, 0)
    }

    /// Binary searches an `InteriorTable` page for the first cell with `key >= target_rowid`.
    #[inline]
    pub fn binary_search_interior_table(&self, target_rowid: i64) -> Result<usize, Error> {
        let mut lo = 0usize;
        let mut hi = self.cell_count;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let (_child, key) = self.interior_table_cell(mid)?;
            if compare_rowid(target_rowid, key) != Ordering::Greater {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        Ok(lo)
    }

    /// Binary searches a `LeafTable` page for `target_rowid`, returning `(pos, found)`.
    #[inline]
    pub fn binary_search_leaf_table(&self, target_rowid: i64) -> Result<(usize, bool), Error> {
        let mut lo = 0usize;
        let mut hi = self.cell_count;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let key = self.leaf_table_rowid(mid)?;
            match compare_rowid(target_rowid, key) {
                Ordering::Equal => return Ok((mid, true)),
                Ordering::Less => hi = mid,
                Ordering::Greater => lo = mid + 1,
            }
        }
        Ok((lo, false))
    }
}

/// Fast-path in-place cell insertion into a raw SQLite3 B-tree page buffer.
///
/// Allocates from the contiguous unallocated gap `[ptr_array_end .. cell_content_start)`
/// when `cell_content_start - ptr_array_end >= cell.len() + 2`, shifting only the
/// 2-byte cell-pointer array and updating header fields in place while preserving `PageInv`.
///
/// Returns:
/// - `Ok(true)` if inserted in-place,
/// - `Ok(false)` if contiguous free space is insufficient (caller should defrag/split),
/// - `Err(Error::Corrupt)` if the page header, `pos`, or `cell` is invalid.
pub fn try_insert_cell_in_place(
    bytes: &mut [u8],
    cfg: PageConfig,
    pos: usize,
    cell: &[u8],
) -> Result<bool, Error> {
    let raw = RawSlottedPage::parse(cfg, bytes)?;
    let cell_count = raw.cell_count;
    let cell_content_start = raw.cell_content_start;
    let ptr_array_start = raw.ptr_array_start;
    let hdr_off = raw.hdr_off;
    let usable = raw.usable;
    let kind = raw.kind;

    if pos > cell_count || cell.is_empty() || cell_count >= u16::MAX as usize {
        return Err(Error::Corrupt);
    }
    if !is_valid_cell_bytes(kind, usable, cell) {
        return Err(Error::Corrupt);
    }

    let ptr_array_end = ptr_array_start + cell_count * 2;
    let needed = cell.len().checked_add(2).ok_or(Error::Corrupt)?;

    // 1. Fast path: bump-down from contiguous unallocated gap `[ptr_array_end .. cell_content_start)`.
    if cell_content_start - ptr_array_end >= needed {
        let new_content_start = cell_content_start - cell.len();
        bytes[new_content_start..cell_content_start].copy_from_slice(cell);

        let insert_ptr_off = ptr_array_start + pos * 2;
        if pos < cell_count {
            bytes.copy_within(insert_ptr_off..ptr_array_end, insert_ptr_off + 2);
        }
        bytes[insert_ptr_off..insert_ptr_off + 2]
            .copy_from_slice(&(new_content_start as u16).to_be_bytes());

        let new_count = (cell_count + 1) as u16;
        bytes[hdr_off + 3..hdr_off + 5].copy_from_slice(&new_count.to_be_bytes());
        let raw_start: u16 = if new_content_start == 65_536 {
            0
        } else {
            new_content_start as u16
        };
        bytes[hdr_off + 5..hdr_off + 7].copy_from_slice(&raw_start.to_be_bytes());
        return Ok(true);
    }

    // 2. Second fast path: reuse a fitting freeblock if room exists for the 2-byte pointer.
    let first_freeblock = raw.first_freeblock;
    let fragmented_free_bytes = raw.fragmented_free_bytes;
    if cell_content_start - ptr_array_end >= 2 && first_freeblock != 0 {
        let max_steps = usable / MIN_FREEBLOCK_SIZE;
        let mut steps = 0usize;
        let mut prev_fb = 0usize;
        let mut cur_fb = first_freeblock as usize;
        while cur_fb != 0 {
            if steps >= max_steps || cur_fb < cell_content_start {
                return Err(Error::Corrupt);
            }
            let fb_hdr_end = cur_fb
                .checked_add(MIN_FREEBLOCK_SIZE)
                .ok_or(Error::Corrupt)?;
            if fb_hdr_end > usable {
                return Err(Error::Corrupt);
            }
            let cur_next = read_be_u16(bytes, cur_fb)? as usize;
            let cur_size = read_be_u16(bytes, cur_fb + 2)? as usize;
            if cur_size < MIN_FREEBLOCK_SIZE {
                return Err(Error::Corrupt);
            }
            let cur_end = cur_fb.checked_add(cur_size).ok_or(Error::Corrupt)?;
            if cur_end > usable || (cur_next != 0 && cur_next < cur_end) {
                return Err(Error::Corrupt);
            }

            if cur_size >= cell.len() {
                let rem = cur_size - cell.len();
                if rem == 0 {
                    // Exact fit: unlink freeblock and write cell at `cur_fb`.
                    if prev_fb == 0 {
                        bytes[hdr_off + 1..hdr_off + 3]
                            .copy_from_slice(&(cur_next as u16).to_be_bytes());
                    } else {
                        bytes[prev_fb..prev_fb + 2]
                            .copy_from_slice(&(cur_next as u16).to_be_bytes());
                    }
                    bytes[cur_fb..cur_fb + cell.len()].copy_from_slice(cell);

                    let insert_ptr_off = ptr_array_start + pos * 2;
                    if pos < cell_count {
                        bytes.copy_within(insert_ptr_off..ptr_array_end, insert_ptr_off + 2);
                    }
                    bytes[insert_ptr_off..insert_ptr_off + 2]
                        .copy_from_slice(&(cur_fb as u16).to_be_bytes());
                    bytes[hdr_off + 3..hdr_off + 5]
                        .copy_from_slice(&((cell_count + 1) as u16).to_be_bytes());
                    return Ok(true);
                } else if rem >= MIN_FREEBLOCK_SIZE {
                    // Split freeblock: keep `[cur_fb .. cur_fb + rem)` as shrunk freeblock,
                    // place cell at `[cur_fb + rem .. cur_fb + cur_size)`.
                    bytes[cur_fb + 2..cur_fb + 4].copy_from_slice(&(rem as u16).to_be_bytes());
                    let cell_off = cur_fb + rem;
                    bytes[cell_off..cell_off + cell.len()].copy_from_slice(cell);

                    let insert_ptr_off = ptr_array_start + pos * 2;
                    if pos < cell_count {
                        bytes.copy_within(insert_ptr_off..ptr_array_end, insert_ptr_off + 2);
                    }
                    bytes[insert_ptr_off..insert_ptr_off + 2]
                        .copy_from_slice(&(cell_off as u16).to_be_bytes());
                    bytes[hdr_off + 3..hdr_off + 5]
                        .copy_from_slice(&((cell_count + 1) as u16).to_be_bytes());
                    return Ok(true);
                } else if (fragmented_free_bytes as usize) + rem
                    <= MAX_FRAGMENTED_FREE_BYTES as usize
                {
                    // Absorb tiny remainder (1..=3 bytes) into `fragmented_free_bytes`.
                    if prev_fb == 0 {
                        bytes[hdr_off + 1..hdr_off + 3]
                            .copy_from_slice(&(cur_next as u16).to_be_bytes());
                    } else {
                        bytes[prev_fb..prev_fb + 2]
                            .copy_from_slice(&(cur_next as u16).to_be_bytes());
                    }
                    bytes[hdr_off + 7] = fragmented_free_bytes + rem as u8;
                    bytes[cur_fb..cur_fb + cell.len()].copy_from_slice(cell);

                    let insert_ptr_off = ptr_array_start + pos * 2;
                    if pos < cell_count {
                        bytes.copy_within(insert_ptr_off..ptr_array_end, insert_ptr_off + 2);
                    }
                    bytes[insert_ptr_off..insert_ptr_off + 2]
                        .copy_from_slice(&(cur_fb as u16).to_be_bytes());
                    bytes[hdr_off + 3..hdr_off + 5]
                        .copy_from_slice(&((cell_count + 1) as u16).to_be_bytes());
                    return Ok(true);
                }
            }

            prev_fb = cur_fb;
            cur_fb = cur_next;
            steps += 1;
        }
    }

    Ok(false)
}

/// Summary returned by [`try_delete_cell_in_place`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InPlaceDeleteInfo {
    /// Remaining number of cells on the page after deletion.
    pub remaining_cells: usize,
    /// Total used bytes (`cell_bytes + 2 * remaining_cells`) on the page after deletion.
    pub used_bytes: usize,
    /// Maximum cell capacity (`usable_size - header_offset - header_size`).
    pub cell_capacity: usize,
}

/// Fast-path in-place cell deletion on a raw SQLite3 B-tree page buffer.
///
/// Removes cell `pos`, updates the cell-pointer array, and reclaims the cell's bytes
/// by advancing `cell_content_start`, coalescing into the sorted freeblock chain, or
/// incrementing `fragmented_free_bytes` — preserving `PageInv` without decoding or
/// re-encoding untouched cells.
///
/// Returns:
/// - `Ok(Some(info))` if deleted in-place,
/// - `Ok(None)` if `fragmented_free_bytes` would exceed [`MAX_FRAGMENTED_FREE_BYTES`]
///   (leaving `bytes` untouched so caller can fall back to defragmentation),
/// - `Err(Error::Corrupt)` if the page header, cell, or freeblock chain is corrupt.
pub fn try_delete_cell_in_place(
    bytes: &mut [u8],
    cfg: PageConfig,
    pos: usize,
) -> Result<Option<InPlaceDeleteInfo>, Error> {
    let raw = RawSlottedPage::parse(cfg, bytes)?;
    let cell_count = raw.cell_count;
    let cell_content_start = raw.cell_content_start;
    let ptr_array_start = raw.ptr_array_start;
    let hdr_off = raw.hdr_off;
    let usable = raw.usable;
    let kind = raw.kind;
    let first_freeblock = raw.first_freeblock;
    let fragmented_free_bytes = raw.fragmented_free_bytes;

    if pos >= cell_count {
        return Err(Error::Corrupt);
    }

    let cell_off = raw.cell_offset(pos)?;
    let cell_len = raw.parse_cell_at(pos)?.byte_len();
    if cell_len == 0 {
        return Err(Error::Corrupt);
    }
    let cell_end = cell_off.checked_add(cell_len).ok_or(Error::Corrupt)?;
    if cell_end > usable {
        return Err(Error::Corrupt);
    }

    let remaining_cells = cell_count - 1;
    let cap = usable.saturating_sub(hdr_off + kind.header_size());
    let ptr_array_end = ptr_array_start + cell_count * 2;

    // Fast case: page becomes completely empty.
    if remaining_cells == 0 {
        bytes[ptr_array_start..ptr_array_end].fill(0);
        bytes[hdr_off + 1..hdr_off + 3].copy_from_slice(&0u16.to_be_bytes());
        bytes[hdr_off + 3..hdr_off + 5].copy_from_slice(&0u16.to_be_bytes());
        let raw_start: u16 = if usable == 65_536 { 0 } else { usable as u16 };
        bytes[hdr_off + 5..hdr_off + 7].copy_from_slice(&raw_start.to_be_bytes());
        bytes[hdr_off + 7] = 0;
        return Ok(Some(InPlaceDeleteInfo {
            remaining_cells: 0,
            used_bytes: 0,
            cell_capacity: cap,
        }));
    }

    // Walk and validate the existing freeblock chain, locating insertion neighbors for `cell_off`.
    let mut total_fb_bytes = 0usize;
    let mut prev_fb = 0usize;
    let mut prev_size = 0usize;
    let mut next_fb = 0usize;
    let mut next_size = 0usize;
    let mut next_next = 0usize;
    let mut found_pos = false;
    let max_steps = usable / MIN_FREEBLOCK_SIZE;
    let mut steps = 0usize;
    let mut cur_fb = first_freeblock as usize;

    while cur_fb != 0 {
        if steps >= max_steps || cur_fb < cell_content_start {
            return Err(Error::Corrupt);
        }
        let fb_hdr_end = cur_fb
            .checked_add(MIN_FREEBLOCK_SIZE)
            .ok_or(Error::Corrupt)?;
        if fb_hdr_end > usable {
            return Err(Error::Corrupt);
        }
        let cur_next = read_be_u16(bytes, cur_fb)? as usize;
        let cur_size = read_be_u16(bytes, cur_fb + 2)? as usize;
        if cur_size < MIN_FREEBLOCK_SIZE {
            return Err(Error::Corrupt);
        }
        let cur_end = cur_fb.checked_add(cur_size).ok_or(Error::Corrupt)?;
        if cur_end > usable || (cur_next != 0 && cur_next < cur_end) {
            return Err(Error::Corrupt);
        }
        total_fb_bytes += cur_size;
        if !found_pos {
            if cur_fb < cell_off {
                if cur_end > cell_off {
                    return Err(Error::Corrupt);
                }
                prev_fb = cur_fb;
                prev_size = cur_size;
            } else {
                if cell_end > cur_fb {
                    return Err(Error::Corrupt);
                }
                next_fb = cur_fb;
                next_size = cur_size;
                next_next = cur_next;
                found_pos = true;
            }
        }
        cur_fb = cur_next;
        steps += 1;
    }

    let mut new_content_start = cell_content_start;
    let mut new_first_fb = first_freeblock;
    let mut new_frag = fragmented_free_bytes;

    if cell_len < MIN_FREEBLOCK_SIZE {
        if cell_off == cell_content_start {
            if next_fb != 0 && cell_end == next_fb {
                new_content_start = next_fb + next_size;
                new_first_fb = next_next as u16;
                total_fb_bytes = total_fb_bytes.saturating_sub(next_size);
            } else {
                new_content_start = cell_end;
            }
        } else if (fragmented_free_bytes as usize) + cell_len
            <= MAX_FRAGMENTED_FREE_BYTES as usize
        {
            new_frag = fragmented_free_bytes + cell_len as u8;
        } else {
            // Do not mutate `bytes`; caller falls back to full defragmentation.
            return Ok(None);
        }
    } else {
        // Coalesce `[cell_off .. cell_end)` with adjacent freeblocks (if any).
        let mut merged_off = cell_off;
        let mut merged_size = cell_len;
        let mut merged_next = next_fb;
        let coalesced_prev = prev_fb != 0 && prev_fb + prev_size == cell_off;
        if coalesced_prev {
            merged_off = prev_fb;
            merged_size += prev_size;
        }
        let coalesced_next = next_fb != 0 && merged_off + merged_size == next_fb;
        if coalesced_next {
            merged_size += next_size;
            merged_next = next_next;
        }
        total_fb_bytes += cell_len;

        if merged_off == cell_content_start {
            // Reclaimed block sits at the top of the cell content area: advance content start.
            new_content_start = merged_off + merged_size;
            new_first_fb = merged_next as u16;
            total_fb_bytes = total_fb_bytes.saturating_sub(merged_size);
        } else {
            bytes[merged_off..merged_off + 2].copy_from_slice(&(merged_next as u16).to_be_bytes());
            bytes[merged_off + 2..merged_off + 4]
                .copy_from_slice(&(merged_size as u16).to_be_bytes());
            if !coalesced_prev {
                if prev_fb == 0 {
                    new_first_fb = merged_off as u16;
                } else {
                    bytes[prev_fb..prev_fb + 2]
                        .copy_from_slice(&(merged_off as u16).to_be_bytes());
                }
            }
        }
    }

    // Shift cell pointer array left by 2 bytes and zero the vacated slot.
    let del_ptr_off = ptr_array_start + pos * 2;
    if pos + 1 < cell_count {
        bytes.copy_within(del_ptr_off + 2..ptr_array_end, del_ptr_off);
    }
    bytes[ptr_array_end - 2..ptr_array_end].fill(0);

    // Update B-tree page header.
    bytes[hdr_off + 1..hdr_off + 3].copy_from_slice(&new_first_fb.to_be_bytes());
    bytes[hdr_off + 3..hdr_off + 5].copy_from_slice(&(remaining_cells as u16).to_be_bytes());
    let raw_start: u16 = if new_content_start == 65_536 {
        0
    } else {
        new_content_start as u16
    };
    bytes[hdr_off + 5..hdr_off + 7].copy_from_slice(&raw_start.to_be_bytes());
    bytes[hdr_off + 7] = new_frag;

    let content_bytes = usable.saturating_sub(new_content_start);
    let live_cell_bytes = content_bytes.saturating_sub(total_fb_bytes + new_frag as usize);
    let used_bytes = live_cell_bytes + remaining_cells * 2;

    Ok(Some(InPlaceDeleteInfo {
        remaining_cells,
        used_bytes,
        cell_capacity: cap,
    }))
}

#[cfg(test)]
mod in_place_tests {
    use super::*;
    use crate::btree::cell::encode_leaf_table_cell;

    #[test]
    fn in_place_insert_delete_and_freeblock_reuse_preserve_page_inv() {
        let cfg = PageConfig::new(512, 0, false).unwrap();
        let empty = SlottedPage::new_empty(cfg, PageKind::LeafTable, None).unwrap();
        let mut buf = encode_page(&empty).unwrap();

        // Fill page with 20-byte cells until full via bump-down.
        let mut count = 0usize;
        for rowid in 1i64..=40 {
            let payload = vec![b'a'; 18];
            let cell = encode_leaf_table_cell(512, payload.len() as u64, rowid, &payload, None)
                .unwrap();
            if !try_insert_cell_in_place(&mut buf, cfg, count, &cell).unwrap() {
                break;
            }
            count += 1;
            let decoded = decode_page(cfg, &buf).unwrap();
            assert!(decoded.check_inv());
            assert_eq!(decoded.cells.len(), count);
        }
        assert!(count >= 20);

        // Delete middle cells to exercise freeblock creation and prev/next coalescing.
        let info1 = try_delete_cell_in_place(&mut buf, cfg, 5).unwrap().unwrap();
        assert_eq!(info1.remaining_cells, count - 1);
        assert!(decode_page(cfg, &buf).unwrap().check_inv());

        let info2 = try_delete_cell_in_place(&mut buf, cfg, 5).unwrap().unwrap();
        assert_eq!(info2.remaining_cells, count - 2);
        assert!(decode_page(cfg, &buf).unwrap().check_inv());

        // Re-insert smaller, exact-fit, and tiny-remainder cells to exercise freeblock reuse.
        for (idx, plen) in [(5, 10usize), (6, 18usize), (7, 16usize)] {
            let payload = vec![b'z'; plen];
            let cell = encode_leaf_table_cell(
                512,
                payload.len() as u64,
                1000 + idx as i64,
                &payload,
                None,
            )
            .unwrap();
            let inserted = try_insert_cell_in_place(&mut buf, cfg, idx, &cell).unwrap();
            assert!(inserted);
            assert!(decode_page(cfg, &buf).unwrap().check_inv());
        }

        // Delete every remaining cell down to 0 and verify empty page invariant.
        loop {
            let raw = RawSlottedPage::parse(cfg, &buf).unwrap();
            if raw.cell_count() == 0 {
                break;
            }
            let info = try_delete_cell_in_place(&mut buf, cfg, 0).unwrap().unwrap();
            assert!(decode_page(cfg, &buf).unwrap().check_inv());
            if info.remaining_cells == 0 {
                assert_eq!(info.used_bytes, 0);
                break;
            }
        }
        let final_page = decode_page(cfg, &buf).unwrap();
        assert_eq!(final_page.cells.len(), 0);
        assert_eq!(final_page.cell_content_start, 512);
        assert!(final_page.freeblocks.is_empty());
    }
}
