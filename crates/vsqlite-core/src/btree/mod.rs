//! SQLite3 B-tree slotted-page codec, cell parsing, allocation, defragmentation,
//! overflow chains, page ownership arena, and freelist trunk/leaf allocator.

pub mod arena;
pub mod cell;
pub mod freelist;
pub mod overflow;
pub mod page;

pub use arena::{
    checked_next_page_id, is_in_range, page_byte_offset, page_count_from_bytes, page_id,
    usable_page_size, PageId, PageOwnership, PageOwnershipMap, PagerPageStore,
};
pub use cell::{
    encode_interior_index_cell, encode_interior_table_cell, encode_leaf_index_cell,
    encode_leaf_table_cell, inline_payload_len, is_valid_cell_bytes, parse_cell, PageKind,
    ParsedCell, MAX_PAGE_SIZE,
};
pub use freelist::{
    alloc_page, decode_trunk_page, default_freelist_fuel, encode_trunk_page, free_page,
    freelist_max_leaves, validate_freelist, AllocOutcome, AllocSource, FreeOutcome,
    FreelistPageReader, FreelistPageStore, FreelistState, FreelistTrunk, ValidatedFreelist,
    FREELIST_ENTRY_SIZE, FREELIST_TRUNK_HEADER_SIZE,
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
