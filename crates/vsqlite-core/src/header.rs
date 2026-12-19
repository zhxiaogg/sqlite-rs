//! SQLite3 100-byte database file header codec.
//!
//! Implements total, panic-free decoding and encoding of the 100-byte header at the start
//! of page 1 of a SQLite3 database file (SQLite File Format §1.3).

use crate::Error;

/// Size in bytes of the SQLite3 database file header.
pub const SQLITE_HEADER_SIZE: usize = 100;

/// Minimum usable bytes per page (`page_size - reserved_space`) required by SQLite3.
pub const MIN_USABLE_PAGE_SIZE: u32 = 480;

/// Parsed representation of the 100-byte SQLite3 database file header.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DatabaseHeader {
    /// Database page size in bytes: a power of two in `512..=65536`.
    /// On disk, `65536` is encoded as the big-endian `u16` value `1`.
    pub page_size: u32,
    /// File format write version (`1` = legacy rollback journal, `2` = WAL, `> 2` = future read-only format).
    pub write_version: u8,
    /// File format read version (`1` = legacy rollback journal, `2` = WAL).
    pub read_version: u8,
    /// Bytes of unused reserved space at the end of each page.
    pub reserved_space: u8,
    /// File change counter (offset 24).
    pub file_change_counter: u32,
    /// Size of the database file in pages (offset 28).
    pub database_size_pages: u32,
    /// Page number of the first freelist trunk page (offset 32).
    pub first_freelist_trunk_page: u32,
    /// Total number of freelist pages (offset 36).
    pub total_freelist_pages: u32,
    /// Schema cookie (offset 40).
    pub schema_cookie: u32,
    /// Schema format number (`0..=4`, offset 44).
    pub schema_format: u32,
    /// Default page cache size (offset 48).
    pub default_page_cache_size: u32,
    /// Page number of the largest root b-tree page when in auto-vacuum mode (offset 52).
    pub largest_root_btree_page: u32,
    /// Database text encoding (`1` = UTF-8, `2` = UTF-16le, `3` = UTF-16be, or `0` when `schema_format == 0`, offset 56).
    pub text_encoding: u32,
    /// User version (offset 60).
    pub user_version: u32,
    /// Incremental vacuum mode flag (offset 64).
    pub incremental_vacuum_mode: u32,
    /// Application ID (offset 68).
    pub application_id: u32,
    /// Version-valid-for number (offset 92).
    pub version_valid_for: u32,
    /// SQLite version number that last wrote the database (offset 96).
    pub sqlite_version_number: u32,
}

/// Returns `true` iff `page_size` is a valid SQLite3 page size (power of two in `512..=65536`).
pub fn is_valid_page_size(page_size: u32) -> bool {
    page_size == 512
        || page_size == 1024
        || page_size == 2048
        || page_size == 4096
        || page_size == 8192
        || page_size == 16384
        || page_size == 32768
        || page_size == 65536
}

/// Returns `true` iff `hdr` satisfies all SQLite3 database header invariants (SQLite File Format §1.3).
///
/// - `page_size`: power of two in `512..=65536`.
/// - `write_version`: `>= 1` (`1` = legacy, `2` = WAL, `> 2` = future format opened read-only per §1.3.3).
/// - `read_version`: `1` or `2`.
/// - Usable page size: `page_size - reserved_space >= 480`.
/// - `schema_format`: `0..=4` (`0` for a brand-new/schema-less database).
/// - `text_encoding`: `1` (UTF-8), `2` (UTF-16le), `3` (UTF-16be), or `0` when `schema_format == 0`.
/// - Incremental vacuum (§1.3.13): if `largest_root_btree_page == 0`, `incremental_vacuum_mode` must be `0`.
pub fn is_valid_header(hdr: &DatabaseHeader) -> bool {
    is_valid_page_size(hdr.page_size)
        && hdr.write_version >= 1
        && (hdr.read_version == 1 || hdr.read_version == 2)
        && (hdr.page_size - (hdr.reserved_space as u32) >= MIN_USABLE_PAGE_SIZE)
        && hdr.schema_format <= 4
        && (hdr.text_encoding == 1
            || hdr.text_encoding == 2
            || hdr.text_encoding == 3
            || (hdr.text_encoding == 0 && hdr.schema_format == 0))
        && (hdr.largest_root_btree_page != 0 || hdr.incremental_vacuum_mode == 0)
}

fn read_u16_be(input: &[u8], offset: usize) -> u16 {
    ((input[offset] as u16) << 8) | (input[offset + 1] as u16)
}

fn read_u32_be(input: &[u8], offset: usize) -> u32 {
    ((input[offset] as u32) << 24)
        | ((input[offset + 1] as u32) << 16)
        | ((input[offset + 2] as u32) << 8)
        | (input[offset + 3] as u32)
}

fn write_u16_be(out: &mut [u8; 100], offset: usize, value: u16) {
    out[offset] = (value >> 8) as u8;
    out[offset + 1] = (value & 0xff) as u8;
}

fn write_u32_be(out: &mut [u8; 100], offset: usize, value: u32) {
    out[offset] = (value >> 24) as u8;
    out[offset + 1] = ((value >> 16) & 0xff) as u8;
    out[offset + 2] = ((value >> 8) & 0xff) as u8;
    out[offset + 3] = (value & 0xff) as u8;
}

fn check_magic_prefix(input: &[u8]) -> bool {
    input[0] == b'S'
        && input[1] == b'Q'
        && input[2] == b'L'
        && input[3] == b'i'
        && input[4] == b't'
        && input[5] == b'e'
        && input[6] == b' '
        && input[7] == b'f'
        && input[8] == b'o'
        && input[9] == b'r'
        && input[10] == b'm'
        && input[11] == b'a'
        && input[12] == b't'
        && input[13] == b' '
        && input[14] == b'3'
        && input[15] == 0
}

fn check_reserved_zeroes(input: &[u8]) -> bool {
    input[72] == 0
        && input[73] == 0
        && input[74] == 0
        && input[75] == 0
        && input[76] == 0
        && input[77] == 0
        && input[78] == 0
        && input[79] == 0
        && input[80] == 0
        && input[81] == 0
        && input[82] == 0
        && input[83] == 0
        && input[84] == 0
        && input[85] == 0
        && input[86] == 0
        && input[87] == 0
        && input[88] == 0
        && input[89] == 0
        && input[90] == 0
        && input[91] == 0
}

/// Decodes and validates a 100-byte SQLite3 database header from the prefix of `input`.
///
/// Returns:
/// - `Err(Error::UnexpectedEof)` if `input.len() < 100`
/// - `Err(Error::InvalidHeader)` if any magic byte, constant, reserved field, or invariant is invalid
/// - `Ok(DatabaseHeader)` if valid
pub fn decode_header(input: &[u8]) -> Result<DatabaseHeader, Error> {
    if input.len() < SQLITE_HEADER_SIZE {
        return Err(Error::UnexpectedEof);
    }

    if !check_magic_prefix(input) {
        return Err(Error::InvalidHeader);
    }

    let page_size_raw = read_u16_be(input, 16);
    let page_size: u32 = if page_size_raw == 1 {
        65536
    } else {
        page_size_raw as u32
    };

    let write_version = input[18];
    let read_version = input[19];
    let reserved_space = input[20];
    let max_payload_fraction = input[21];
    let min_payload_fraction = input[22];
    let leaf_payload_fraction = input[23];

    if max_payload_fraction != 64 || min_payload_fraction != 32 || leaf_payload_fraction != 32 {
        return Err(Error::InvalidHeader);
    }

    if !check_reserved_zeroes(input) {
        return Err(Error::InvalidHeader);
    }

    let header = DatabaseHeader {
        page_size,
        write_version,
        read_version,
        reserved_space,
        file_change_counter: read_u32_be(input, 24),
        database_size_pages: read_u32_be(input, 28),
        first_freelist_trunk_page: read_u32_be(input, 32),
        total_freelist_pages: read_u32_be(input, 36),
        schema_cookie: read_u32_be(input, 40),
        schema_format: read_u32_be(input, 44),
        default_page_cache_size: read_u32_be(input, 48),
        largest_root_btree_page: read_u32_be(input, 52),
        text_encoding: read_u32_be(input, 56),
        user_version: read_u32_be(input, 60),
        incremental_vacuum_mode: read_u32_be(input, 64),
        application_id: read_u32_be(input, 68),
        version_valid_for: read_u32_be(input, 92),
        sqlite_version_number: read_u32_be(input, 96),
    };

    if !is_valid_header(&header) {
        return Err(Error::InvalidHeader);
    }

    Ok(header)
}

/// Validates and encodes `hdr` into the 100-byte SQLite3 database header format.
///
/// Returns `Err(Error::InvalidHeader)` if `hdr` violates any SQLite3 header invariant.
pub fn encode_header(hdr: &DatabaseHeader, out: &mut [u8; 100]) -> Result<(), Error> {
    if !is_valid_header(hdr) {
        return Err(Error::InvalidHeader);
    }

    out[0] = b'S';
    out[1] = b'Q';
    out[2] = b'L';
    out[3] = b'i';
    out[4] = b't';
    out[5] = b'e';
    out[6] = b' ';
    out[7] = b'f';
    out[8] = b'o';
    out[9] = b'r';
    out[10] = b'm';
    out[11] = b'a';
    out[12] = b't';
    out[13] = b' ';
    out[14] = b'3';
    out[15] = 0;

    let page_size_raw: u16 = if hdr.page_size == 65536 {
        1
    } else {
        hdr.page_size as u16
    };
    write_u16_be(out, 16, page_size_raw);

    out[18] = hdr.write_version;
    out[19] = hdr.read_version;
    out[20] = hdr.reserved_space;
    out[21] = 64;
    out[22] = 32;
    out[23] = 32;

    write_u32_be(out, 24, hdr.file_change_counter);
    write_u32_be(out, 28, hdr.database_size_pages);
    write_u32_be(out, 32, hdr.first_freelist_trunk_page);
    write_u32_be(out, 36, hdr.total_freelist_pages);
    write_u32_be(out, 40, hdr.schema_cookie);
    write_u32_be(out, 44, hdr.schema_format);
    write_u32_be(out, 48, hdr.default_page_cache_size);
    write_u32_be(out, 52, hdr.largest_root_btree_page);
    write_u32_be(out, 56, hdr.text_encoding);
    write_u32_be(out, 60, hdr.user_version);
    write_u32_be(out, 64, hdr.incremental_vacuum_mode);
    write_u32_be(out, 68, hdr.application_id);

    out[72] = 0;
    out[73] = 0;
    out[74] = 0;
    out[75] = 0;
    out[76] = 0;
    out[77] = 0;
    out[78] = 0;
    out[79] = 0;
    out[80] = 0;
    out[81] = 0;
    out[82] = 0;
    out[83] = 0;
    out[84] = 0;
    out[85] = 0;
    out[86] = 0;
    out[87] = 0;
    out[88] = 0;
    out[89] = 0;
    out[90] = 0;
    out[91] = 0;

    write_u32_be(out, 92, hdr.version_valid_for);
    write_u32_be(out, 96, hdr.sqlite_version_number);

    Ok(())
}
