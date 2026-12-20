//! SQLite3 B-tree slotted-page codec, cell parsing, allocation, and defragmentation.

pub mod cell;
pub mod overflow;
pub mod page;

pub use cell::{
    encode_interior_index_cell, encode_interior_table_cell, encode_leaf_index_cell,
    encode_leaf_table_cell, inline_payload_len, is_valid_cell_bytes, parse_cell, PageKind,
    ParsedCell, MAX_PAGE_SIZE,
};
pub use overflow::{
    build_overflow, default_overflow_fuel, materialize_overflow, overflow_page_capacity,
    overflow_pages_needed, read_cell_payload, split_cell_payload, validate_overflow,
    OverflowPageReader, OverflowPageWriter, PageSliceStore, ValidatedOverflowChain, VecPageStore,
    OVERFLOW_HEADER_SIZE,
};
pub use page::{
    alloc_cell, decode_page, defrag, encode_page, AllocError, CellSlot, Freeblock, PageConfig,
    SlottedPage, MAX_FRAGMENTED_FREE_BYTES, MIN_FREEBLOCK_SIZE,
};
