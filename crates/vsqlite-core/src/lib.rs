//! `vsqlite-core` — Formally verified, safe, `no_std`-friendly SQLite3 storage core.
//!
//! All code in this crate is written in the Aeneas-compatible safe Rust subset
//! and must never contain `unsafe` blocks or panicking indexing on untrusted input.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

#[cfg(any(test, feature = "std"))]
extern crate std;

pub mod header;
pub mod pager;
pub mod record;
pub mod varint;
pub mod vfs;
pub mod wal_codec;

pub use header::{
    decode_header, encode_header, is_valid_header, DatabaseHeader, MIN_USABLE_PAGE_SIZE,
    SQLITE_HEADER_SIZE,
};
pub use pager::{PageCache, PageNo, PageSlot, PageSlotId, Pager, PagerError, TxMode};
pub use record::{
    RecordValue, decode_record, encode_record, integer_serial_type, serial_type_content_size,
};
pub use varint::{decode_varint, encode_varint};
pub use vfs::IoError;
pub use wal_codec::{
    decode_wal_frame_header, decode_wal_header, encode_wal_frame_header, encode_wal_header,
    is_valid_page_size, verify_wal_frame_checksum, wal_checksum, WalChecksumEndian,
    WalFrameHeader, WalHeader, WAL_FORMAT_VERSION, WAL_FRAME_HEADER_CHECKSUM_PREFIX_SIZE,
    WAL_FRAME_HEADER_SIZE, WAL_HEADER_CHECKSUM_PREFIX_SIZE, WAL_HEADER_SIZE, WAL_MAGIC_BE,
    WAL_MAGIC_LE,
};

/// SQLite3 database header magic string (`"SQLite format 3\0"`).
pub const SQLITE_HEADER_MAGIC: [u8; 16] = *b"SQLite format 3\0";

/// Core error type for total, panic-free decoding and storage operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    /// Input buffer ended before the expected structure was complete.
    UnexpectedEof,
    /// Input bytes violate the SQLite3 binary format specification.
    Corrupt,
    /// Database header failed validation.
    InvalidHeader,
    /// An underlying virtual filesystem operation failed.
    Io(vfs::IoError),
}

pub mod wal;
pub use wal::{
    checkpoint_full, checkpoint_passive, checkpoint_wal, decode_committed_prefix, recover_wal,
    recover_wal_file, CheckpointMode, CheckpointReport, FrameNo, WalFrame, WalIndex, WalIndexEntry,
    WalRecovery, WalWriter,
};

pub mod btree;
pub use btree::{
    alloc_cell, alloc_page, build_overflow, checked_next_page_id, compare_bytes_lex,
    compare_int_real, compare_non_nan_reals, compare_record, compare_record_binary,
    compare_record_bytes, compare_record_bytes_binary, compare_rowid, compare_value, decode_page,
    decode_trunk_page, default_freelist_fuel, default_overflow_fuel, defrag, delete_index,
    delete_index_binary, delete_index_tx, delete_index_tx_binary, delete_table, delete_table_tx,
    encode_interior_index_cell, encode_interior_table_cell, encode_leaf_index_cell,
    encode_leaf_table_cell, encode_page, encode_trunk_page, free_page, freelist_max_leaves,
    inline_payload_len, insert_index, insert_index_binary, insert_index_tx,
    insert_index_tx_binary, insert_table, insert_table_tx, is_ieee_nan, is_in_range,
    is_valid_cell_bytes, lookup_index, lookup_index_binary, lookup_table,
    materialize_cell_payload, materialize_overflow, overflow_page_capacity, overflow_pages_needed,
    page_byte_offset, page_count_from_bytes, page_id, parse_cell, read_cell_payload, scan_index,
    scan_index_binary, scan_table, split_cell_payload, storage_class_rank, usable_page_size,
    validate_freelist, validate_overflow, validate_tree, validate_tree_binary, AllocError,
    AllocOutcome, AllocSource, BTreeCursor, BTreePageStore, BTreePageStoreMut, BinaryCollation,
    CellSlot, Collation, DeleteOutcome, FreeOutcome, Freeblock, FreelistPageReader,
    FreelistPageStore,
    FreelistState, FreelistTrunk, IndexEntry, InsertOutcome, KeyBound, OverflowPageReader,
    OverflowPageWriter, PageConfig, PageId, PageKind, PageOwnership, PageOwnershipMap,
    PageSliceStore, PagerPageStore, ParsedCell, SlottedPage, TableEntry, TreeKind,
    ValidatedFreelist, ValidatedOverflowChain, ValidatedTree, VecPageStore, FREELIST_ENTRY_SIZE,
    FREELIST_TRUNK_HEADER_SIZE, OVERFLOW_HEADER_SIZE,
};

/// Checks whether a 16-byte prefix matches the SQLite3 file format magic header.
pub fn has_sqlite_magic(input: &[u8]) -> Result<bool, Error> {
    if input.len() < SQLITE_HEADER_MAGIC.len() {
        return Err(Error::UnexpectedEof);
    }
    let mut i = 0usize;
    while i < SQLITE_HEADER_MAGIC.len() {
        if input[i] != SQLITE_HEADER_MAGIC[i] {
            return Ok(false);
        }
        i += 1;
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recognizes_valid_sqlite_magic() {
        assert_eq!(has_sqlite_magic(&SQLITE_HEADER_MAGIC), Ok(true));
    }

    #[test]
    fn rejects_invalid_magic() {
        let bad = *b"NotSQLiteFormat\0";
        assert_eq!(has_sqlite_magic(&bad), Ok(false));
    }

    #[test]
    fn rejects_short_input() {
        assert_eq!(has_sqlite_magic(b"SQLite"), Err(Error::UnexpectedEof));
    }
}
