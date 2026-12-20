//! SQLite3 B-tree cell parser and encoder (`vsqlite-core`).
//!
//! Implements total, panic-free decoding of all four SQLite3 B-tree cell formats
//! (SQLite File Format §1.6) without following overflow page chains.

use alloc::vec::Vec;

use crate::header::MIN_USABLE_PAGE_SIZE;
use crate::varint::{decode_varint, encode_varint};
use crate::Error;

/// Maximum valid SQLite3 page size in bytes.
pub const MAX_PAGE_SIZE: usize = 65_536;

/// SQLite3 B-tree page kind byte (offset 0 of the B-tree page header).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum PageKind {
    /// Interior index B-tree page (`0x02`).
    InteriorIndex = 0x02,
    /// Interior table B-tree page (`0x05`).
    InteriorTable = 0x05,
    /// Leaf index B-tree page (`0x0A`).
    LeafIndex = 0x0A,
    /// Leaf table B-tree page (`0x0D`).
    LeafTable = 0x0D,
}

impl PageKind {
    /// Parses a B-tree page type byte. Returns `Err(Error::Corrupt)` for unknown values.
    pub fn from_byte(b: u8) -> Result<Self, Error> {
        match b {
            0x02 => Ok(Self::InteriorIndex),
            0x05 => Ok(Self::InteriorTable),
            0x0A => Ok(Self::LeafIndex),
            0x0D => Ok(Self::LeafTable),
            _ => Err(Error::Corrupt),
        }
    }

    /// Returns the on-disk byte representation of this page kind.
    pub fn to_byte(self) -> u8 {
        match self {
            Self::InteriorIndex => 0x02,
            Self::InteriorTable => 0x05,
            Self::LeafIndex => 0x0A,
            Self::LeafTable => 0x0D,
        }
    }

    /// Returns `true` for interior pages (`0x02`, `0x05`), which have a 12-byte B-tree header.
    pub fn is_interior(self) -> bool {
        matches!(self, Self::InteriorIndex | Self::InteriorTable)
    }

    /// Returns `true` for leaf pages (`0x0A`, `0x0D`), which have an 8-byte B-tree header.
    pub fn is_leaf(self) -> bool {
        matches!(self, Self::LeafIndex | Self::LeafTable)
    }

    /// Returns `true` for table B-tree pages (`0x05`, `0x0D`).
    pub fn is_table(self) -> bool {
        matches!(self, Self::InteriorTable | Self::LeafTable)
    }

    /// Returns `true` for index B-tree pages (`0x02`, `0x0A`).
    pub fn is_index(self) -> bool {
        matches!(self, Self::InteriorIndex | Self::LeafIndex)
    }

    /// Size in bytes of the B-tree page header (`8` for leaf, `12` for interior).
    pub fn header_size(self) -> usize {
        if self.is_interior() {
            12
        } else {
            8
        }
    }
}

/// Decoded zero-copy view of a single SQLite3 B-tree cell.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParsedCell<'a> {
    /// Table B-tree leaf cell (`0x0D`): payload size, rowid, inline payload, optional overflow page.
    LeafTable {
        total_payload_len: u64,
        rowid: i64,
        inline_payload: &'a [u8],
        overflow_page: Option<u32>,
        byte_len: usize,
    },
    /// Table B-tree interior cell (`0x05`): 4-byte left child page number and rowid key.
    InteriorTable {
        left_child: u32,
        rowid: i64,
        byte_len: usize,
    },
    /// Index B-tree leaf cell (`0x0A`): payload size, inline payload, optional overflow page.
    LeafIndex {
        total_payload_len: u64,
        inline_payload: &'a [u8],
        overflow_page: Option<u32>,
        byte_len: usize,
    },
    /// Index B-tree interior cell (`0x02`): 4-byte left child, payload size, inline payload, optional overflow page.
    InteriorIndex {
        left_child: u32,
        total_payload_len: u64,
        inline_payload: &'a [u8],
        overflow_page: Option<u32>,
        byte_len: usize,
    },
}

impl<'a> ParsedCell<'a> {
    /// Total on-page byte length consumed by this cell.
    pub fn byte_len(&self) -> usize {
        match *self {
            Self::LeafTable { byte_len, .. }
            | Self::InteriorTable { byte_len, .. }
            | Self::LeafIndex { byte_len, .. }
            | Self::InteriorIndex { byte_len, .. } => byte_len,
        }
    }

    /// Returns `(total_payload_len, inline_payload, overflow_page)` for cell kinds
    /// that carry payload (`LeafTable`, `LeafIndex`, `InteriorIndex`), or `None`
    /// for `InteriorTable`.
    pub fn payload_info(&self) -> Option<(u64, &'a [u8], Option<u32>)> {
        match *self {
            Self::LeafTable {
                total_payload_len,
                inline_payload,
                overflow_page,
                ..
            }
            | Self::LeafIndex {
                total_payload_len,
                inline_payload,
                overflow_page,
                ..
            }
            | Self::InteriorIndex {
                total_payload_len,
                inline_payload,
                overflow_page,
                ..
            } => Some((total_payload_len, inline_payload, overflow_page)),
            Self::InteriorTable { .. } => None,
        }
    }
}

/// Computes `(inline_payload_len, has_overflow)` for a cell with `total_payload` bytes
/// on a B-tree page of `kind` and `usable_size` bytes (SQLite File Format §1.6).
///
/// Returns `Err(Error::Corrupt)` if `usable_size` is outside `[480, 65536]` or if
/// `kind` is `PageKind::InteriorTable` (which carries no payload).
pub fn inline_payload_len(
    kind: PageKind,
    usable_size: usize,
    total_payload: u64,
) -> Result<(usize, bool), Error> {
    if usable_size < MIN_USABLE_PAGE_SIZE as usize || usable_size > MAX_PAGE_SIZE {
        return Err(Error::Corrupt);
    }

    let min_local = ((usable_size - 12) * 32 / 255) - 23;
    let max_local = match kind {
        PageKind::LeafTable => usable_size - 35,
        PageKind::LeafIndex | PageKind::InteriorIndex => ((usable_size - 12) * 64 / 255) - 23,
        PageKind::InteriorTable => return Err(Error::Corrupt),
    };

    if total_payload <= max_local as u64 {
        Ok((total_payload as usize, false))
    } else {
        let m = min_local as u64;
        let u_minus_4 = (usable_size - 4) as u64;
        let k = m + ((total_payload - m) % u_minus_4);
        if k <= max_local as u64 {
            Ok((k as usize, true))
        } else {
            Ok((min_local, true))
        }
    }
}

#[inline]
fn read_be_u32(slice: &[u8]) -> Result<u32, Error> {
    if slice.len() < 4 {
        return Err(Error::Corrupt);
    }
    Ok(u32::from_be_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

/// Parses a single SQLite3 B-tree cell from the start of `input`.
///
/// Never panics, overflows, or indexes out of bounds on any input. All truncation or
/// format violations are normalized to `Err(Error::Corrupt)`.
pub fn parse_cell<'a>(
    kind: PageKind,
    usable_size: usize,
    input: &'a [u8],
) -> Result<ParsedCell<'a>, Error> {
    if usable_size < MIN_USABLE_PAGE_SIZE as usize || usable_size > MAX_PAGE_SIZE {
        return Err(Error::Corrupt);
    }

    match kind {
        PageKind::InteriorTable => {
            let left_child = read_be_u32(input)?;
            let (rowid_raw, varint_len) =
                decode_varint(&input[4..]).map_err(|_| Error::Corrupt)?;
            let byte_len = 4usize.checked_add(varint_len).ok_or(Error::Corrupt)?;
            Ok(ParsedCell::InteriorTable {
                left_child,
                rowid: rowid_raw as i64,
                byte_len,
            })
        }
        PageKind::LeafTable => {
            let (total_payload_len, p_len) = decode_varint(input).map_err(|_| Error::Corrupt)?;
            let rest1 = input.get(p_len..).ok_or(Error::Corrupt)?;
            let (rowid_raw, r_len) = decode_varint(rest1).map_err(|_| Error::Corrupt)?;
            let payload_start = p_len.checked_add(r_len).ok_or(Error::Corrupt)?;
            let (inline_len, has_overflow) =
                inline_payload_len(kind, usable_size, total_payload_len)?;
            let payload_end = payload_start.checked_add(inline_len).ok_or(Error::Corrupt)?;
            let inline_payload = input.get(payload_start..payload_end).ok_or(Error::Corrupt)?;
            let (overflow_page, byte_len) = if has_overflow {
                let ov_end = payload_end.checked_add(4).ok_or(Error::Corrupt)?;
                let ov_slice = input.get(payload_end..ov_end).ok_or(Error::Corrupt)?;
                (Some(read_be_u32(ov_slice)?), ov_end)
            } else {
                (None, payload_end)
            };
            Ok(ParsedCell::LeafTable {
                total_payload_len,
                rowid: rowid_raw as i64,
                inline_payload,
                overflow_page,
                byte_len,
            })
        }
        PageKind::LeafIndex => {
            let (total_payload_len, p_len) = decode_varint(input).map_err(|_| Error::Corrupt)?;
            let (inline_len, has_overflow) =
                inline_payload_len(kind, usable_size, total_payload_len)?;
            let payload_end = p_len.checked_add(inline_len).ok_or(Error::Corrupt)?;
            let inline_payload = input.get(p_len..payload_end).ok_or(Error::Corrupt)?;
            let (overflow_page, byte_len) = if has_overflow {
                let ov_end = payload_end.checked_add(4).ok_or(Error::Corrupt)?;
                let ov_slice = input.get(payload_end..ov_end).ok_or(Error::Corrupt)?;
                (Some(read_be_u32(ov_slice)?), ov_end)
            } else {
                (None, payload_end)
            };
            Ok(ParsedCell::LeafIndex {
                total_payload_len,
                inline_payload,
                overflow_page,
                byte_len,
            })
        }
        PageKind::InteriorIndex => {
            let left_child = read_be_u32(input)?;
            let rest1 = input.get(4..).ok_or(Error::Corrupt)?;
            let (total_payload_len, p_len) = decode_varint(rest1).map_err(|_| Error::Corrupt)?;
            let payload_start = 4usize.checked_add(p_len).ok_or(Error::Corrupt)?;
            let (inline_len, has_overflow) =
                inline_payload_len(kind, usable_size, total_payload_len)?;
            let payload_end = payload_start.checked_add(inline_len).ok_or(Error::Corrupt)?;
            let inline_payload = input.get(payload_start..payload_end).ok_or(Error::Corrupt)?;
            let (overflow_page, byte_len) = if has_overflow {
                let ov_end = payload_end.checked_add(4).ok_or(Error::Corrupt)?;
                let ov_slice = input.get(payload_end..ov_end).ok_or(Error::Corrupt)?;
                (Some(read_be_u32(ov_slice)?), ov_end)
            } else {
                (None, payload_end)
            };
            Ok(ParsedCell::InteriorIndex {
                left_child,
                total_payload_len,
                inline_payload,
                overflow_page,
                byte_len,
            })
        }
    }
}

/// Returns `true` iff `cell` is a complete, exact-length valid B-tree cell for `(kind, usable_size)`.
pub fn is_valid_cell_bytes(kind: PageKind, usable_size: usize, cell: &[u8]) -> bool {
    match parse_cell(kind, usable_size, cell) {
        Ok(parsed) => parsed.byte_len() == cell.len(),
        Err(_) => false,
    }
}

/// Encodes a table B-tree interior cell (`0x05`).
pub fn encode_interior_table_cell(left_child: u32, rowid: i64) -> Vec<u8> {
    let mut out = Vec::with_capacity(13);
    out.extend_from_slice(&left_child.to_be_bytes());
    let mut vbuf = [0u8; 9];
    let n = encode_varint(rowid as u64, &mut vbuf);
    out.extend_from_slice(&vbuf[..n]);
    out
}

/// Encodes a table B-tree leaf cell (`0x0D`) with inline payload (and optional overflow page).
///
/// Returns `Err(Error::Corrupt)` if `inline_payload.len()` or `overflow_page.is_some()` does
/// not match the SQLite3 overflow threshold for `(usable_size, total_payload_len)`.
pub fn encode_leaf_table_cell(
    usable_size: usize,
    total_payload_len: u64,
    rowid: i64,
    inline_payload: &[u8],
    overflow_page: Option<u32>,
) -> Result<Vec<u8>, Error> {
    let (expected_inline, has_overflow) =
        inline_payload_len(PageKind::LeafTable, usable_size, total_payload_len)?;
    if inline_payload.len() != expected_inline || overflow_page.is_some() != has_overflow {
        return Err(Error::Corrupt);
    }
    let mut out = Vec::with_capacity(18 + inline_payload.len() + if has_overflow { 4 } else { 0 });
    let mut vbuf = [0u8; 9];
    let n1 = encode_varint(total_payload_len, &mut vbuf);
    out.extend_from_slice(&vbuf[..n1]);
    let n2 = encode_varint(rowid as u64, &mut vbuf);
    out.extend_from_slice(&vbuf[..n2]);
    out.extend_from_slice(inline_payload);
    if let Some(ov) = overflow_page {
        out.extend_from_slice(&ov.to_be_bytes());
    }
    Ok(out)
}

/// Encodes an index B-tree leaf cell (`0x0A`).
pub fn encode_leaf_index_cell(
    usable_size: usize,
    total_payload_len: u64,
    inline_payload: &[u8],
    overflow_page: Option<u32>,
) -> Result<Vec<u8>, Error> {
    let (expected_inline, has_overflow) =
        inline_payload_len(PageKind::LeafIndex, usable_size, total_payload_len)?;
    if inline_payload.len() != expected_inline || overflow_page.is_some() != has_overflow {
        return Err(Error::Corrupt);
    }
    let mut out = Vec::with_capacity(9 + inline_payload.len() + if has_overflow { 4 } else { 0 });
    let mut vbuf = [0u8; 9];
    let n = encode_varint(total_payload_len, &mut vbuf);
    out.extend_from_slice(&vbuf[..n]);
    out.extend_from_slice(inline_payload);
    if let Some(ov) = overflow_page {
        out.extend_from_slice(&ov.to_be_bytes());
    }
    Ok(out)
}

/// Encodes an index B-tree interior cell (`0x02`).
pub fn encode_interior_index_cell(
    usable_size: usize,
    left_child: u32,
    total_payload_len: u64,
    inline_payload: &[u8],
    overflow_page: Option<u32>,
) -> Result<Vec<u8>, Error> {
    let (expected_inline, has_overflow) =
        inline_payload_len(PageKind::InteriorIndex, usable_size, total_payload_len)?;
    if inline_payload.len() != expected_inline || overflow_page.is_some() != has_overflow {
        return Err(Error::Corrupt);
    }
    let mut out = Vec::with_capacity(13 + inline_payload.len() + if has_overflow { 4 } else { 0 });
    out.extend_from_slice(&left_child.to_be_bytes());
    let mut vbuf = [0u8; 9];
    let n = encode_varint(total_payload_len, &mut vbuf);
    out.extend_from_slice(&vbuf[..n]);
    out.extend_from_slice(inline_payload);
    if let Some(ov) = overflow_page {
        out.extend_from_slice(&ov.to_be_bytes());
    }
    Ok(out)
}
