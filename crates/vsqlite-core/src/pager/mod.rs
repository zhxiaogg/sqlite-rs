//! Arena-indexed page cache and logical, rollback-only pager.
//!
//! A [`Pager`] never writes to its [`DiskFile`]. Write transactions change only
//! dirty arena slots; a later WAL/commit phase is responsible for persistence.

mod cache;
mod tx;

#[cfg(test)]
mod cache_tests;

use crate::Error;

pub use cache::{PageCache, PageSlot};
pub use tx::Pager;

/// A one-based database page number.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PageNo(u32);

impl PageNo {
    /// Constructs a page number, rejecting the reserved value zero.
    pub fn new(value: u32) -> Result<Self, PagerError> {
        if value == 0 {
            Err(PagerError::InvalidPageNo)
        } else {
            Ok(Self(value))
        }
    }

    /// Returns the one-based numeric page number.
    pub fn get(self) -> u32 {
        self.0
    }
}

/// A stable index into the fixed-size page-slot arena.
///
/// A slot can be reused after it is evicted or after rollback. Callers should
/// release handles before those operations and must not retain handles across
/// transactions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PageSlotId(pub usize, pub u64);

/// Transaction state of a logical pager.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TxMode {
    Idle,
    Read,
    Write,
}

/// Logical pager and arena-cache failures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PagerError {
    InvalidPageNo,
    InvalidPageSize,
    ZeroCapacity,
    TransactionActive,
    NoTransaction,
    ReadOnlyTransaction,
    CacheFull,
    PageNotCached,
    InvalidPageData,
    AddressOverflow,
    PinOverflow,
    NotPinned,
    Io(Error),
}

impl From<Error> for PagerError {
    fn from(error: Error) -> Self {
        Self::Io(error)
    }
}
