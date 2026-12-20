//! Safe, `no_std`-compatible SQLite3 WAL checkpointing (`CHECKPOINT`).
//!
//! Copies the latest committed WAL frames (`1..=mx_frame`) in deterministic
//! ascending [`PageNo`] order into the main `.db` file, enforces a `db_file.sync()`
//! durability barrier **before** touching `.db-wal`, then logically resets `.db-wal`
//! by incrementing `salt_1` (wrapping `u32`) and `checkpoint_seq` (wrapping `u32`),
//! recomputing the 32-byte WAL header checksum, writing it at offset 0, and calling
//! `wal_file.sync()`.

use alloc::vec::Vec;

use crate::vfs::{DiskFile, IoError};
use crate::wal_codec::{encode_wal_header, WalHeader, WAL_HEADER_SIZE};
use crate::Error;

use super::index::{FrameNo, WalIndexEntry};
use super::recover::recover_wal_file;

/// Checkpointing mode matching SQLite3's `PASSIVE` and `FULL` checkpoint modes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheckpointMode {
    /// Copies committed WAL frames into `.db` without blocking concurrent readers.
    Passive,
    /// Copies all committed WAL frames (`1..=mx_frame`) into `.db`, syncs `.db`,
    /// resets the WAL header (`salt_1 += 1`, `checkpoint_seq += 1`), and syncs `.db-wal`.
    Full,
}

/// Summary of a completed WAL checkpoint operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CheckpointReport {
    /// Number of valid committed frames found in the WAL before checkpointing (`mx_frame`).
    pub log_frames: FrameNo,
    /// Number of committed frames covered by this checkpoint.
    pub checkpointed_frames: FrameNo,
    /// Number of distinct database pages written to the main `.db` file.
    pub pages_written: u64,
    /// WAL `salt_1` after checkpointing (`0` if no valid WAL header was present).
    pub new_salt_1: u32,
    /// WAL `checkpoint_seq` after checkpointing (`0` if no valid WAL header was present).
    pub new_checkpoint_seq: u32,
}

impl CheckpointReport {
    /// Constructs an empty checkpoint report representing a no-op checkpoint.
    pub fn empty() -> Self {
        Self {
            log_frames: 0,
            checkpointed_frames: 0,
            pages_written: 0,
            new_salt_1: 0,
            new_checkpoint_seq: 0,
        }
    }
}

/// Executes a crash-safe SQLite3 WAL checkpoint from `wal_file` into `db_file`.
///
/// Protocol (mirrors `VSqlite.Specs.Checkpoint`):
/// 1. Recovers the committed prefix (`1..=mx_frame`) from `wal_file` via [`recover_wal_file`].
///    If no valid WAL header or committed frames exist, returns a no-op [`CheckpointReport`]
///    without mutating either file.
/// 2. Copies the latest committed frame for each `PageNo <= db_size` in deterministic
///    ascending `PageNo` order into `db_file`.
/// 3. Adjusts `db_file` length to `db_size * page_size` via `truncate` if it differs
///    (handling both database growth and truncation).
/// 4. Calls `db_file.sync()` **before** modifying `wal_file` so every checkpointed page
///    is durable in `.db` prior to invalidating WAL frames.
/// 5. Logically resets `.db-wal` by incrementing `salt_1` (wrapping `u32`) and
///    `checkpoint_seq` (wrapping `u32`), recomputing the 32-byte WAL header checksum,
///    writing the new 32-byte header at offset `0`, and calling `wal_file.sync()`.
pub fn checkpoint_wal<D: DiskFile, W: DiskFile>(
    db_file: &mut D,
    wal_file: &mut W,
    _mode: CheckpointMode,
) -> Result<CheckpointReport, Error> {
    let recovery = recover_wal_file(wal_file)?;
    let header = match recovery.header {
        Some(h) => h,
        None => return Ok(CheckpointReport::empty()),
    };

    if recovery.mx_frame == 0 {
        return Ok(CheckpointReport {
            log_frames: 0,
            checkpointed_frames: 0,
            pages_written: 0,
            new_salt_1: header.salt_1,
            new_checkpoint_seq: header.checkpoint_seq,
        });
    }

    if recovery.db_size == 0 {
        return Err(Error::Corrupt);
    }

    // Collect latest committed frame per PageNo within `1..=db_size`.
    let raw_entries = recovery.index.entries();
    let mut entries: Vec<WalIndexEntry> = Vec::new();
    entries
        .try_reserve(raw_entries.len())
        .map_err(|_| Error::Io(IoError::OutOfBounds))?;
    let mut i = 0usize;
    while i < raw_entries.len() {
        let entry = raw_entries[i];
        if entry.page_no.get() <= recovery.db_size {
            entries.push(entry);
        }
        i += 1;
    }

    // Deterministic ascending PageNo order.
    entries.sort_unstable_by_key(|e| e.page_no);

    let page_size_u64 = u64::from(header.page_size);
    let page_size_usize = header.page_size as usize;
    let mut page_buf: Vec<u8> = Vec::new();
    page_buf
        .try_reserve_exact(page_size_usize)
        .map_err(|_| Error::Io(IoError::OutOfBounds))?;
    page_buf.resize(page_size_usize, 0);

    // Phase 1: Copy latest committed frames into `.db`.
    let mut pages_written: u64 = 0;
    let mut idx = 0usize;
    while idx < entries.len() {
        let entry = entries[idx];
        let wal_offset = recovery.index.frame_page_offset(entry.frame_no)?;
        wal_file.read_at(wal_offset, &mut page_buf)?;

        let db_offset = u64::from(entry.page_no.get() - 1)
            .checked_mul(page_size_u64)
            .ok_or(Error::Io(IoError::OutOfBounds))?;
        db_file.write_at(db_offset, &page_buf)?;
        pages_written += 1;
        idx += 1;
    }

    // Respect `db_size_after_commit` growth or truncation.
    let target_db_bytes = u64::from(recovery.db_size)
        .checked_mul(page_size_u64)
        .ok_or(Error::Io(IoError::OutOfBounds))?;
    let current_db_bytes = db_file.file_size()?;
    if current_db_bytes != target_db_bytes {
        db_file.truncate(target_db_bytes)?;
    }

    // Phase 2: Durability barrier on `.db` BEFORE touching `.db-wal`.
    db_file.sync()?;

    // Phase 3: Logically reset `.db-wal` header (`salt_1 += 1`, `checkpoint_seq += 1`).
    let new_salt_1 = header.salt_1.wrapping_add(1);
    let new_checkpoint_seq = header.checkpoint_seq.wrapping_add(1);
    let new_header = WalHeader::new(
        header.endian,
        header.page_size,
        new_checkpoint_seq,
        new_salt_1,
        header.salt_2,
    )?;
    let mut hdr_bytes = [0u8; WAL_HEADER_SIZE];
    encode_wal_header(&new_header, &mut hdr_bytes)?;

    wal_file.write_at(0, &hdr_bytes)?;
    wal_file.sync()?;

    Ok(CheckpointReport {
        log_frames: recovery.mx_frame,
        checkpointed_frames: recovery.mx_frame,
        pages_written,
        new_salt_1,
        new_checkpoint_seq,
    })
}

/// Convenience wrapper for [`checkpoint_wal`] with [`CheckpointMode::Passive`].
pub fn checkpoint_passive<D: DiskFile, W: DiskFile>(
    db_file: &mut D,
    wal_file: &mut W,
) -> Result<CheckpointReport, Error> {
    checkpoint_wal(db_file, wal_file, CheckpointMode::Passive)
}

/// Convenience wrapper for [`checkpoint_wal`] with [`CheckpointMode::Full`].
pub fn checkpoint_full<D: DiskFile, W: DiskFile>(
    db_file: &mut D,
    wal_file: &mut W,
) -> Result<CheckpointReport, Error> {
    checkpoint_wal(db_file, wal_file, CheckpointMode::Full)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pager::PageNo;
    use crate::wal::{recover_wal_file, WalWriter};
    use crate::wal_codec::WalChecksumEndian;

    struct MemFile {
        data: Vec<u8>,
        sync_count: usize,
    }

    impl MemFile {
        fn new(data: Vec<u8>) -> Self {
            Self {
                data,
                sync_count: 0,
            }
        }
    }

    impl DiskFile for MemFile {
        fn read_at(&self, offset: u64, buf: &mut [u8]) -> Result<(), Error> {
            let start = usize::try_from(offset).map_err(|_| Error::Io(IoError::OutOfBounds))?;
            let end = start
                .checked_add(buf.len())
                .ok_or(Error::Io(IoError::OutOfBounds))?;
            if end > self.data.len() {
                return Err(Error::Io(IoError::OutOfBounds));
            }
            buf.copy_from_slice(&self.data[start..end]);
            Ok(())
        }

        fn write_at(&mut self, offset: u64, bytes: &[u8]) -> Result<(), Error> {
            let start = usize::try_from(offset).map_err(|_| Error::Io(IoError::OutOfBounds))?;
            let end = start
                .checked_add(bytes.len())
                .ok_or(Error::Io(IoError::OutOfBounds))?;
            if end > self.data.len() {
                self.data.resize(end, 0);
            }
            self.data[start..end].copy_from_slice(bytes);
            Ok(())
        }

        fn sync(&mut self) -> Result<(), Error> {
            self.sync_count += 1;
            Ok(())
        }

        fn file_size(&self) -> Result<u64, Error> {
            Ok(self.data.len() as u64)
        }

        fn truncate(&mut self, len: u64) -> Result<(), Error> {
            let new_len = usize::try_from(len).map_err(|_| Error::Io(IoError::OutOfBounds))?;
            self.data.resize(new_len, 0);
            Ok(())
        }
    }

    #[test]
    fn checkpoint_copies_latest_frames_syncs_db_and_resets_wal_salt() {
        let page_size = 512u32;
        let mut db = MemFile::new(alloc::vec![0x00u8; 1024]); // 2 pages
        let wal = MemFile::new(Vec::new());
        let mut writer = WalWriter::create(
            wal,
            page_size,
            7,
            u32::MAX, // test wrapping_add(1) -> 0
            0xAABB_CCDD,
            WalChecksumEndian::LittleEndian,
        )
        .unwrap();

        let p1 = PageNo::new(1).unwrap();
        let p2 = PageNo::new(2).unwrap();
        let p3 = PageNo::new(3).unwrap();

        // TX1 writes page 1 & 2, TX2 overwrites page 1 and adds page 3.
        writer
            .commit_frames(&[(p1, &[0x11u8; 512]), (p2, &[0x22u8; 512])], 2)
            .unwrap();
        writer
            .commit_frames(&[(p3, &[0x33u8; 512]), (p1, &[0x44u8; 512])], 3)
            .unwrap();

        let mut wal_file = writer.into_file();
        let report = checkpoint_full(&mut db, &mut wal_file).unwrap();

        assert_eq!(report.log_frames, 4);
        assert_eq!(report.checkpointed_frames, 4);
        assert_eq!(report.pages_written, 3);
        assert_eq!(report.new_salt_1, 0);
        assert_eq!(report.new_checkpoint_seq, 8);
        assert_eq!(db.sync_count, 1);

        // Main `.db` must now hold the latest version of pages 1, 2, 3.
        assert_eq!(db.data.len(), 3 * 512);
        assert_eq!(&db.data[0..512], &[0x44u8; 512]);
        assert_eq!(&db.data[512..1024], &[0x22u8; 512]);
        assert_eq!(&db.data[1024..1536], &[0x33u8; 512]);

        // Recovering the WAL after checkpoint must yield 0 committed frames (stale frames invalidated by salt1 bump).
        let rec = recover_wal_file(&wal_file).unwrap();
        let new_hdr = rec.header.unwrap();
        assert_eq!(new_hdr.salt_1, 0);
        assert_eq!(new_hdr.salt_2, 0xAABB_CCDD);
        assert_eq!(new_hdr.checkpoint_seq, 8);
        assert_eq!(rec.mx_frame, 0);
        assert!(rec.index.is_empty());
    }

    #[test]
    fn checkpoint_truncates_db_when_db_size_shrinks() {
        let page_size = 512u32;
        let mut db = MemFile::new(alloc::vec![0xAAu8; 4 * 512]); // 4 pages
        let wal = MemFile::new(Vec::new());
        let mut writer = WalWriter::create(
            wal,
            page_size,
            0,
            10,
            20,
            WalChecksumEndian::LittleEndian,
        )
        .unwrap();

        let p1 = PageNo::new(1).unwrap();
        let p4 = PageNo::new(4).unwrap();
        // TX1 updates page 4 (db_size = 4), TX2 updates page 1 and shrinks db_size to 2.
        writer.commit_frames(&[(p4, &[0x44u8; 512])], 4).unwrap();
        writer.commit_frames(&[(p1, &[0x11u8; 512])], 2).unwrap();

        let mut wal_file = writer.into_file();
        let report = checkpoint_passive(&mut db, &mut wal_file).unwrap();
        assert_eq!(report.pages_written, 1);
        assert_eq!(db.data.len(), 2 * 512);
        assert_eq!(&db.data[0..512], &[0x11u8; 512]);
        assert_eq!(&db.data[512..1024], &[0xAAu8; 512]);
    }
}
