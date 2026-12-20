//! Total, panic-free SQLite3 WAL crash recovery (`RECOVER`).
//!
//! Scans a `.db-wal` byte image or [`DiskFile`] from frame 0, validates the 32-byte
//! WAL header magic/version/checksum, verifies each frame's `salt1`/`salt2`,
//! non-zero `page_number`, and cumulative checksum, halts cleanly at the first
//! invalid/torn/EOF frame, and commits only up to the last frame with
//! `db_size_after_commit > 0`.

use alloc::vec::Vec;

use crate::pager::PageNo;
use crate::vfs::{DiskFile, IoError};
use crate::wal_codec::{
    decode_wal_frame_header, decode_wal_header, verify_wal_frame_checksum, WalHeader,
    WAL_FRAME_HEADER_SIZE, WAL_HEADER_SIZE,
};
use crate::Error;

use super::index::{FrameNo, WalIndex};

/// Result of running WAL crash recovery over a `.db-wal` image.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WalRecovery {
    /// Validated 32-byte WAL header, or `None` if the WAL had no valid header.
    pub header: Option<WalHeader>,
    /// Arena-indexed `WalIndex` mapping each committed `PageNo` to its latest
    /// committed `FrameNo` (`1..=mx_frame`).
    pub index: WalIndex,
    /// Last valid committed frame number (`0` if no commit frame was found).
    pub mx_frame: FrameNo,
    /// Database size in pages recorded on the last valid commit frame (`0` if none).
    pub db_size: u32,
    /// Cumulative checksum `(s0, s1)` after frame `mx_frame`, or the WAL header
    /// checksum if `mx_frame == 0` and a valid header exists (`(0, 0)` otherwise).
    pub last_checksum: (u32, u32),
    /// Total number of valid checksum-chained frames scanned before halting
    /// (including any trailing uncommitted frames discarded after `mx_frame`).
    pub scanned_valid_frames: u64,
}

impl WalRecovery {
    /// Constructs an empty recovery result representing an absent or uninitialized WAL.
    pub fn empty() -> Self {
        Self {
            header: None,
            index: WalIndex::empty(0),
            mx_frame: 0,
            db_size: 0,
            last_checksum: (0, 0),
            scanned_valid_frames: 0,
        }
    }
}

/// Total, panic-free WAL recovery over an arbitrary `.db-wal` byte slice.
///
/// Mirrors `VSqlite.Specs.CrashRefinement.recoverWal`:
/// 1. Decodes and validates the 32-byte WAL header (magic, version, page size,
///    header checksum). If invalid or truncated, returns [`WalRecovery::empty`].
/// 2. Scans consecutive frames starting at byte offset 32, verifying each frame's
///    non-zero `page_number`, matching `salt_1`/`salt_2`, and cumulative checksum.
/// 3. Halts cleanly at the first invalid, torn, salt-mismatched, or EOF frame.
/// 4. Commits frames into `WalIndex` only up to the last valid frame with
///    `db_size_after_commit > 0`, discarding any trailing uncommitted frames.
pub fn recover_wal(wal_bytes: &[u8]) -> WalRecovery {
    let header = match decode_wal_header(wal_bytes) {
        Ok(h) => h,
        Err(_) => return WalRecovery::empty(),
    };

    let page_size = header.page_size as usize;
    let frame_size = match WAL_FRAME_HEADER_SIZE.checked_add(page_size) {
        Some(s) => s,
        None => return WalRecovery::empty(),
    };

    let mut index = WalIndex::empty(header.page_size);
    let mut offset = WAL_HEADER_SIZE;
    let mut prev_checksum = (header.checksum_1, header.checksum_2);
    let mut last_commit_checksum = prev_checksum;
    let mut mx_frame: FrameNo = 0;
    let mut db_size: u32 = 0;
    let mut scanned_valid_frames: u64 = 0;
    let mut pending: Vec<(PageNo, FrameNo)> = Vec::new();

    while offset <= wal_bytes.len() && wal_bytes.len() - offset >= frame_size {
        let fh_end = offset + WAL_FRAME_HEADER_SIZE;
        let frame_end = offset + frame_size;
        let fh_slice = &wal_bytes[offset..fh_end];
        let page_slice = &wal_bytes[fh_end..frame_end];

        let fh = match decode_wal_frame_header(fh_slice) {
            Ok(fh) => fh,
            Err(_) => break,
        };

        let page_no = match PageNo::new(fh.page_number) {
            Ok(p) => p,
            Err(_) => break,
        };

        if fh.salt_1 != header.salt_1 || fh.salt_2 != header.salt_2 {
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

        let next_frame_no = match scanned_valid_frames.checked_add(1) {
            Some(n) => n,
            None => break,
        };
        scanned_valid_frames = next_frame_no;
        prev_checksum = (fh.checksum_1, fh.checksum_2);
        pending.push((page_no, next_frame_no));

        if fh.db_size_after_commit > 0 {
            let mut i = 0usize;
            while i < pending.len() {
                index.record_committed(pending[i].0, pending[i].1);
                i += 1;
            }
            pending.clear();
            mx_frame = next_frame_no;
            db_size = fh.db_size_after_commit;
            last_commit_checksum = prev_checksum;
        }

        offset = frame_end;
    }

    WalRecovery {
        header: Some(header),
        index,
        mx_frame,
        db_size,
        last_checksum: last_commit_checksum,
        scanned_valid_frames,
    }
}

/// Streaming, panic-free WAL recovery directly over a [`DiskFile`].
///
/// Produces the exact same [`WalRecovery`] as [`recover_wal`] on the file's
/// bytes while allocating only a single `page_size` scratch buffer.
pub fn recover_wal_file<F: DiskFile>(wal_file: &F) -> Result<WalRecovery, Error> {
    let file_len = wal_file.file_size()?;
    if file_len < WAL_HEADER_SIZE as u64 {
        return Ok(WalRecovery::empty());
    }

    let mut hdr_buf = [0u8; WAL_HEADER_SIZE];
    wal_file.read_at(0, &mut hdr_buf)?;
    let header = match decode_wal_header(&hdr_buf) {
        Ok(h) => h,
        Err(_) => return Ok(WalRecovery::empty()),
    };

    let page_size = header.page_size as usize;
    let frame_size_u64 = (WAL_FRAME_HEADER_SIZE as u64)
        .checked_add(u64::from(header.page_size))
        .ok_or(Error::Io(IoError::OutOfBounds))?;

    let mut page_buf = Vec::new();
    page_buf
        .try_reserve_exact(page_size)
        .map_err(|_| Error::Io(IoError::OutOfBounds))?;
    page_buf.resize(page_size, 0);

    let mut fh_buf = [0u8; WAL_FRAME_HEADER_SIZE];
    let mut index = WalIndex::empty(header.page_size);
    let mut offset = WAL_HEADER_SIZE as u64;
    let mut prev_checksum = (header.checksum_1, header.checksum_2);
    let mut last_commit_checksum = prev_checksum;
    let mut mx_frame: FrameNo = 0;
    let mut db_size: u32 = 0;
    let mut scanned_valid_frames: u64 = 0;
    let mut pending: Vec<(PageNo, FrameNo)> = Vec::new();

    while offset <= file_len && file_len - offset >= frame_size_u64 {
        wal_file.read_at(offset, &mut fh_buf)?;
        let page_offset = offset
            .checked_add(WAL_FRAME_HEADER_SIZE as u64)
            .ok_or(Error::Io(IoError::OutOfBounds))?;
        wal_file.read_at(page_offset, &mut page_buf)?;

        let fh = match decode_wal_frame_header(&fh_buf) {
            Ok(fh) => fh,
            Err(_) => break,
        };

        let page_no = match PageNo::new(fh.page_number) {
            Ok(p) => p,
            Err(_) => break,
        };

        if fh.salt_1 != header.salt_1 || fh.salt_2 != header.salt_2 {
            break;
        }

        let valid_checksum =
            match verify_wal_frame_checksum(&fh, &page_buf, prev_checksum, header.endian) {
                Ok(v) => v,
                Err(_) => break,
            };
        if !valid_checksum {
            break;
        }

        let next_frame_no = match scanned_valid_frames.checked_add(1) {
            Some(n) => n,
            None => break,
        };
        scanned_valid_frames = next_frame_no;
        prev_checksum = (fh.checksum_1, fh.checksum_2);
        pending.push((page_no, next_frame_no));

        if fh.db_size_after_commit > 0 {
            let mut i = 0usize;
            while i < pending.len() {
                index.record_committed(pending[i].0, pending[i].1);
                i += 1;
            }
            pending.clear();
            mx_frame = next_frame_no;
            db_size = fh.db_size_after_commit;
            last_commit_checksum = prev_checksum;
        }

        offset = match offset.checked_add(frame_size_u64) {
            Some(next) => next,
            None => break,
        };
    }

    Ok(WalRecovery {
        header: Some(header),
        index,
        mx_frame,
        db_size,
        last_checksum: last_commit_checksum,
        scanned_valid_frames,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wal_codec::{
        encode_wal_frame_header, encode_wal_header, WalChecksumEndian, WalFrameHeader,
    };

    fn append_frame(
        wal: &mut Vec<u8>,
        hdr: &WalHeader,
        prev: (u32, u32),
        page_number: u32,
        db_size_after_commit: u32,
        page_data: &[u8],
    ) -> (u32, u32) {
        let mut fh = WalFrameHeader {
            page_number,
            db_size_after_commit,
            salt_1: hdr.salt_1,
            salt_2: hdr.salt_2,
            checksum_1: 0,
            checksum_2: 0,
        };
        let (c1, c2) = fh
            .compute_cumulative_checksum(page_data, prev, hdr.endian)
            .unwrap();
        fh.checksum_1 = c1;
        fh.checksum_2 = c2;
        let mut fh_bytes = [0u8; WAL_FRAME_HEADER_SIZE];
        encode_wal_frame_header(&fh, &mut fh_bytes).unwrap();
        wal.extend_from_slice(&fh_bytes);
        wal.extend_from_slice(page_data);
        (c1, c2)
    }

    #[test]
    fn recover_wal_handles_empty_and_corrupt_headers() {
        assert_eq!(recover_wal(&[]), WalRecovery::empty());
        assert_eq!(recover_wal(&[0u8; 16]), WalRecovery::empty());
        assert_eq!(recover_wal(&[0xffu8; 64]), WalRecovery::empty());
    }

    #[test]
    fn recover_wal_commits_only_up_to_last_commit_frame_and_halts_on_torn_frame() {
        let page_size = 512u32;
        let hdr = WalHeader::new(
            WalChecksumEndian::LittleEndian,
            page_size,
            1,
            0x1122_3344,
            0x5566_7788,
        )
        .unwrap();
        let mut wal = Vec::new();
        let mut hdr_bytes = [0u8; WAL_HEADER_SIZE];
        encode_wal_header(&hdr, &mut hdr_bytes).unwrap();
        wal.extend_from_slice(&hdr_bytes);

        let p1 = PageNo::new(1).unwrap();
        let p2 = PageNo::new(2).unwrap();
        let p3 = PageNo::new(3).unwrap();

        let ck0 = (hdr.checksum_1, hdr.checksum_2);
        // TX1: page 1 (non-commit), page 2 (commit, db_size=2)
        let ck1 = append_frame(&mut wal, &hdr, ck0, 1, 0, &[0x11u8; 512]);
        let ck2 = append_frame(&mut wal, &hdr, ck1, 2, 2, &[0x22u8; 512]);
        // TX2 (uncommitted): page 1 (non-commit), page 3 (torn)
        let ck3 = append_frame(&mut wal, &hdr, ck2, 1, 0, &[0x99u8; 512]);
        let _ck4 = append_frame(&mut wal, &hdr, ck3, 3, 3, &[0x33u8; 512]);
        // Truncate the last 10 bytes to simulate a torn commit frame.
        wal.truncate(wal.len() - 10);

        let rec = recover_wal(&wal);
        assert_eq!(rec.header, Some(hdr));
        assert_eq!(rec.mx_frame, 2);
        assert_eq!(rec.db_size, 2);
        assert_eq!(rec.last_checksum, ck2);
        assert_eq!(rec.scanned_valid_frames, 3);
        assert_eq!(rec.index.lookup(p1), Some(1));
        assert_eq!(rec.index.lookup(p2), Some(2));
        assert_eq!(rec.index.lookup(p3), None);
    }
}
