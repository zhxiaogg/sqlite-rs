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
use crate::header::{is_valid_page_size, MIN_USABLE_PAGE_SIZE, SQLITE_HEADER_SIZE};
use crate::Error;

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
