//! Arena-indexed in-memory WAL index mapping `PageNo → FrameNo`.
//!
//! All code in this module is `#![no_std]`-compatible (using `alloc`),
//! `#![forbid(unsafe_code)]`, panic-free on untrusted input, and written in the
//! Aeneas-compatible safe Rust subset.

use alloc::vec::Vec;

use crate::pager::PageNo;
use crate::vfs::IoError;
use crate::wal_codec::{WAL_FRAME_HEADER_SIZE, WAL_HEADER_SIZE};
use crate::Error;

/// One-based WAL frame number (`1..=mx_frame`).
///
/// `0` denotes the absence of any committed WAL frame.
pub type FrameNo = u64;

/// A single entry in the arena-indexed [`WalIndex`], associating a database
/// [`PageNo`] with the latest committed [`FrameNo`] containing that page.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WalIndexEntry {
    /// One-based database page number.
    pub page_no: PageNo,
    /// One-based WAL frame number (`1..=mx_frame`).
    pub frame_no: FrameNo,
}

/// Arena-indexed in-memory WAL index mapping each committed [`PageNo`] to its
/// latest committed [`FrameNo`] up to `mx_frame`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WalIndex {
    entries: Vec<WalIndexEntry>,
    mx_frame: FrameNo,
    page_size: u32,
}

impl WalIndex {
    /// Creates an empty `WalIndex` for a database with the given `page_size`.
    pub fn empty(page_size: u32) -> Self {
        Self {
            entries: Vec::new(),
            mx_frame: 0,
            page_size,
        }
    }

    /// Returns the last valid committed frame number (`0` if no transaction has
    /// committed in this WAL).
    pub fn mx_frame(&self) -> FrameNo {
        self.mx_frame
    }

    /// Returns the configured page size in bytes for this WAL index.
    pub fn page_size(&self) -> u32 {
        self.page_size
    }

    /// Returns `true` if no committed page mappings are recorded.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Returns the number of distinct pages mapped in this index.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Borrows the underlying arena of `(PageNo, FrameNo)` entries.
    pub fn entries(&self) -> &[WalIndexEntry] {
        &self.entries
    }

    /// Looks up the latest committed [`FrameNo`] for `page_no` up to `mx_frame`.
    pub fn lookup(&self, page_no: PageNo) -> Option<FrameNo> {
        let mut i = 0usize;
        while i < self.entries.len() {
            if self.entries[i].page_no == page_no {
                let frame_no = self.entries[i].frame_no;
                if frame_no > 0 && frame_no <= self.mx_frame {
                    return Some(frame_no);
                }
                return None;
            }
            i += 1;
        }
        None
    }

    /// Records a committed `(page_no, frame_no)` mapping, keeping the latest
    /// `frame_no` for `page_no` and advancing `mx_frame` if needed.
    ///
    /// Ignores `frame_no == 0`.
    pub fn record_committed(&mut self, page_no: PageNo, frame_no: FrameNo) {
        if frame_no == 0 {
            return;
        }
        if frame_no > self.mx_frame {
            self.mx_frame = frame_no;
        }
        let mut i = 0usize;
        while i < self.entries.len() {
            if self.entries[i].page_no == page_no {
                if frame_no >= self.entries[i].frame_no {
                    self.entries[i].frame_no = frame_no;
                }
                return;
            }
            i += 1;
        }
        self.entries.push(WalIndexEntry { page_no, frame_no });
    }

    /// Clears all entries and resets `mx_frame` to `0`.
    pub fn clear(&mut self) {
        self.entries.clear();
        self.mx_frame = 0;
    }

    /// Computes the byte offset of the 24-byte frame header for 1-based `frame_no`
    /// in the `.db-wal` file.
    pub fn frame_header_offset(&self, frame_no: FrameNo) -> Result<u64, Error> {
        if frame_no == 0 || self.page_size == 0 {
            return Err(Error::Corrupt);
        }
        let frame_size = (WAL_FRAME_HEADER_SIZE as u64)
            .checked_add(u64::from(self.page_size))
            .ok_or(Error::Io(IoError::OutOfBounds))?;
        let zero_based = frame_no - 1;
        zero_based
            .checked_mul(frame_size)
            .and_then(|n| n.checked_add(WAL_HEADER_SIZE as u64))
            .ok_or(Error::Io(IoError::OutOfBounds))
    }

    /// Computes the byte offset of the page payload for 1-based `frame_no`
    /// in the `.db-wal` file.
    pub fn frame_page_offset(&self, frame_no: FrameNo) -> Result<u64, Error> {
        let header_offset = self.frame_header_offset(frame_no)?;
        header_offset
            .checked_add(WAL_FRAME_HEADER_SIZE as u64)
            .ok_or(Error::Io(IoError::OutOfBounds))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wal_index_tracks_latest_committed_frame_per_page() {
        let p1 = PageNo::new(1).unwrap();
        let p2 = PageNo::new(2).unwrap();
        let p3 = PageNo::new(3).unwrap();

        let mut idx = WalIndex::empty(4096);
        assert!(idx.is_empty());
        assert_eq!(idx.mx_frame(), 0);
        assert_eq!(idx.lookup(p1), None);

        idx.record_committed(p1, 1);
        idx.record_committed(p2, 2);
        idx.record_committed(p1, 3);

        assert_eq!(idx.mx_frame(), 3);
        assert_eq!(idx.len(), 2);
        assert_eq!(idx.lookup(p1), Some(3));
        assert_eq!(idx.lookup(p2), Some(2));
        assert_eq!(idx.lookup(p3), None);

        // Byte offsets for 4096-byte pages: frame_size = 24 + 4096 = 4120
        assert_eq!(idx.frame_header_offset(1), Ok(32));
        assert_eq!(idx.frame_page_offset(1), Ok(56));
        assert_eq!(idx.frame_header_offset(2), Ok(32 + 4120));
        assert_eq!(idx.frame_page_offset(2), Ok(32 + 4120 + 24));
        assert_eq!(idx.frame_header_offset(0), Err(Error::Corrupt));
    }
}
