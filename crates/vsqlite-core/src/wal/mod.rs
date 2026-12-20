//! Verified SQLite3 Write-Ahead Log (WAL) writer and committed-prefix reader.
//!
//! All code in this module is `#![no_std]`-compatible (using `alloc`),
//! `#![forbid(unsafe_code)]`, panic-free on untrusted input, and written in the
//! Aeneas-compatible safe Rust subset.

mod checkpoint;
mod index;
mod recover;
mod writer;

use alloc::vec::Vec;

use crate::wal_codec::{
    decode_wal_frame_header, decode_wal_header, verify_wal_frame_checksum, WalFrameHeader,
    WalHeader, WAL_FRAME_HEADER_SIZE, WAL_HEADER_SIZE,
};
use crate::Error;

pub use checkpoint::{
    checkpoint_full, checkpoint_passive, checkpoint_wal, CheckpointMode, CheckpointReport,
};
pub use index::{FrameNo, WalIndex, WalIndexEntry};
pub use recover::{recover_wal, recover_wal_file, WalRecovery};
pub use writer::WalWriter;

/// A decoded WAL frame paired with its page payload bytes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WalFrame {
    /// Decoded 24-byte WAL frame header.
    pub header: WalFrameHeader,
    /// Raw database page bytes (`page_data.len() == wal_header.page_size`).
    pub page_data: Vec<u8>,
}

/// Decodes the longest valid committed prefix of frames from a raw `.db-wal` byte image.
///
/// Mirrors `VSqlite.Specs.WalLog.CommittedPrefix`:
/// 1. Decodes and validates the 32-byte WAL header.
/// 2. Scans consecutive frames, stopping at the first frame whose salts, page number,
///    or cumulative checksum fails validation (or when fewer than one full frame remains).
/// 3. Trims any trailing uncommitted frames after the last frame with
///    `db_size_after_commit > 0`.
///
/// Returns `Ok(None)` if the WAL image does not yet contain a valid 32-byte WAL header.
pub fn decode_committed_prefix(wal_bytes: &[u8]) -> Result<Option<(WalHeader, Vec<WalFrame>)>, Error> {
    let header = match decode_wal_header(wal_bytes) {
        Ok(h) => h,
        Err(Error::UnexpectedEof) | Err(Error::InvalidHeader) | Err(Error::Corrupt) => {
            return Ok(None);
        }
        Err(e) => return Err(e),
    };

    let page_size = header.page_size as usize;
    let frame_size = match WAL_FRAME_HEADER_SIZE.checked_add(page_size) {
        Some(s) => s,
        None => return Err(Error::Corrupt),
    };

    let mut offset = WAL_HEADER_SIZE;
    let mut prev_checksum = (header.checksum_1, header.checksum_2);
    let mut valid_frames: Vec<WalFrame> = Vec::new();
    let mut last_commit_len = 0usize;

    while offset <= wal_bytes.len() && wal_bytes.len() - offset >= frame_size {
        let fh_end = offset + WAL_FRAME_HEADER_SIZE;
        let frame_end = offset + frame_size;
        let fh_slice = &wal_bytes[offset..fh_end];
        let page_slice = &wal_bytes[fh_end..frame_end];

        let fh = match decode_wal_frame_header(fh_slice) {
            Ok(fh) => fh,
            Err(_) => break,
        };

        if fh.page_number == 0 || fh.salt_1 != header.salt_1 || fh.salt_2 != header.salt_2 {
            break;
        }

        let valid_checksum =
            match verify_wal_frame_checksum(&fh, page_slice, prev_checksum, header.endian) {
                Ok(v) => v,
                Err(_) => break,
            };
        if !valid_checksum {
            break;
        }

        prev_checksum = (fh.checksum_1, fh.checksum_2);
        let is_commit = fh.db_size_after_commit > 0;
        let mut page_data = Vec::new();
        page_data
            .try_reserve_exact(page_size)
            .map_err(|_| Error::Io(crate::vfs::IoError::OutOfBounds))?;
        page_data.extend_from_slice(page_slice);
        valid_frames.push(WalFrame {
            header: fh,
            page_data,
        });
        if is_commit {
            last_commit_len = valid_frames.len();
        }
        offset = frame_end;
    }

    valid_frames.truncate(last_commit_len);
    Ok(Some((header, valid_frames)))
}
