//! SQLite3 B-tree slotted-page codec, cell parsing, allocation, defragmentation,
//! overflow chains, page ownership arena, and freelist trunk/leaf allocator.

pub mod arena;
pub mod cell;
pub mod cursor;
pub mod delete;
pub mod freelist;
pub mod insert;
pub mod key;
pub mod overflow;
pub mod page;
pub mod tree;

pub use arena::{
    checked_next_page_id, is_in_range, page_byte_offset, page_count_from_bytes, page_id,
    usable_page_size, PageId, PageOwnership, PageOwnershipMap, PagerPageStore,
};
pub use cell::{
    encode_interior_index_cell, encode_interior_table_cell, encode_leaf_index_cell,
    encode_leaf_table_cell, inline_payload_len, is_valid_cell_bytes, parse_cell, PageKind,
    ParsedCell, MAX_PAGE_SIZE,
};
pub use cursor::{
    lookup_index, lookup_index_binary, lookup_table, scan_index, scan_index_binary, scan_table,
    BTreeCursor, IndexEntry, KeyBound, TableEntry,
};
pub use delete::{
    delete_index, delete_index_binary, delete_index_tx, delete_index_tx_binary, delete_table,
    delete_table_tx, DeleteOutcome,
};
pub use freelist::{
    alloc_page, decode_trunk_page, default_freelist_fuel, encode_trunk_page, free_page,
    freelist_max_leaves, validate_freelist, AllocOutcome, AllocSource, FreeOutcome,
    FreelistPageReader, FreelistPageStore, FreelistState, FreelistTrunk, ValidatedFreelist,
    FREELIST_ENTRY_SIZE, FREELIST_TRUNK_HEADER_SIZE,
};
pub use insert::{
    insert_index, insert_index_binary, insert_index_tx, insert_index_tx_binary, insert_table,
    insert_table_tx, InsertOutcome,
};
pub use key::{
    compare_bytes_lex, compare_int_real, compare_non_nan_reals, compare_record,
    compare_record_binary, compare_record_bytes, compare_record_bytes_binary, compare_rowid,
    compare_value, is_ieee_nan, storage_class_rank, BinaryCollation, Collation,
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
pub use tree::{
    materialize_cell_payload, validate_tree, validate_tree_binary, BTreePageStore,
    BTreePageStoreMut, TreeKind, ValidatedTree,
};
