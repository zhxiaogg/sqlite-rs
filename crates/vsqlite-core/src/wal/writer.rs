//! Safe, `no_std`-compatible SQLite3 WAL writer with cumulative checksum framing
//! and explicit `sync()` durability barriers.

use crate::pager::PageNo;
use crate::vfs::{DiskFile, IoError};
use crate::wal_codec::{
    encode_wal_frame_header, encode_wal_header, WalChecksumEndian, WalFrameHeader, WalHeader,
    WAL_FRAME_HEADER_SIZE, WAL_HEADER_SIZE,
};
use crate::Error;

use super::recover::{recover_wal_file, WalRecovery};

/// Appends checksum-chained SQLite3 WAL frames to a [`DiskFile`] and establishes
/// a durability barrier via [`DiskFile::sync`] on every commit.
pub struct WalWriter<F: DiskFile> {
    file: F,
    header: WalHeader,
    frame_count: u64,
    running_checksum: (u32, u32),
    last_db_size: u32,
}

impl<F: DiskFile> WalWriter<F> {
    /// Initializes a new `.db-wal` file with a validated 32-byte WAL header at offset 0.
    ///
    /// The header write is buffered in `file` and becomes durable no later than the
    /// [`DiskFile::sync`] barrier issued by the first [`WalWriter::commit_frames`] call.
    pub fn create(
        mut file: F,
        page_size: u32,
        checkpoint_seq: u32,
        salt_1: u32,
        salt_2: u32,
        endian: WalChecksumEndian,
    ) -> Result<Self, Error> {
        let header = WalHeader::new(endian, page_size, checkpoint_seq, salt_1, salt_2)?;
        let mut header_bytes = [0u8; WAL_HEADER_SIZE];
        encode_wal_header(&header, &mut header_bytes)?;
        file.write_at(0, &header_bytes)?;
        let init_checksum = (header.checksum_1, header.checksum_2);
        Ok(Self {
            file,
            header,
            frame_count: 0,
            running_checksum: init_checksum,
            last_db_size: 0,
        })
    }

    /// Resumes writing to an existing `.db-wal` file from a [`WalRecovery`] state.
    ///
    /// Subsequent [`WalWriter::commit_frames`] calls overwrite any trailing
    /// uncommitted or torn bytes starting immediately after `recovery.mx_frame`,
    /// chaining checksums from `recovery.last_checksum`.
    ///
    /// Returns [`Error::InvalidHeader`] if `recovery.header` is `None`.
    pub fn from_recovered(file: F, recovery: &WalRecovery) -> Result<Self, Error> {
        let header = match recovery.header {
            Some(h) => h,
            None => return Err(Error::InvalidHeader),
        };
        Ok(Self {
            file,
            header,
            frame_count: recovery.mx_frame,
            running_checksum: recovery.last_checksum,
            last_db_size: recovery.db_size,
        })
    }

    /// Returns the WAL header for this log.
    pub fn header(&self) -> &WalHeader {
        &self.header
    }

    /// Returns the database page size configured for this WAL.
    pub fn page_size(&self) -> usize {
        self.header.page_size as usize
    }

    /// Returns the number of durably committed frames written so far.
    pub fn frame_count(&self) -> u64 {
        self.frame_count
    }

    /// Returns the cumulative `(s0, s1)` checksum after the last durably committed frame.
    pub fn running_checksum(&self) -> (u32, u32) {
        self.running_checksum
    }

    /// Returns the `db_size_after_commit` recorded on the most recent durable commit frame,
    /// or `0` if no transaction has committed to this WAL yet.
    pub fn last_db_size(&self) -> u32 {
        self.last_db_size
    }

    /// Borrows the underlying WAL file.
    pub fn file(&self) -> &F {
        &self.file
    }

    /// Mutably borrows the underlying WAL file.
    pub fn file_mut(&mut self) -> &mut F {
        &mut self.file
    }

    /// Consumes the writer and returns the underlying WAL file.
    pub fn into_file(self) -> F {
        self.file
    }

    /// Re-synchronizes writer state (`header`, `frame_count`, `running_checksum`,
    /// `last_db_size`) by running [`recover_wal_file`] on the underlying WAL file.
    ///
    /// Useful after a WAL checkpoint resets `salt_1` and `checkpoint_seq` in place.
    pub fn refresh_from_file(&mut self) -> Result<WalRecovery, Error> {
        let recovery = recover_wal_file(&self.file)?;
        let header = match recovery.header {
            Some(h) => h,
            None => return Err(Error::InvalidHeader),
        };
        self.header = header;
        self.frame_count = recovery.mx_frame;
        self.running_checksum = recovery.last_checksum;
        self.last_db_size = recovery.db_size;
        Ok(recovery)
    }

    /// Appends a transaction's dirty pages as chained WAL frames and issues `file.sync()`.
    ///
    /// - Every non-final frame has `db_size_after_commit == 0`.
    /// - The final frame has `db_size_after_commit == db_size_after_commit` (which must be `> 0`).
    /// - Cumulative checksums chain from `self.running_checksum` across all frames.
    /// - If any write or `sync()` fails, `self.frame_count`, `self.running_checksum`, and
    ///   `self.last_db_size` remain unchanged at the last durable commit boundary.
    pub fn commit_frames(
        &mut self,
        pages: &[(PageNo, &[u8])],
        db_size_after_commit: u32,
    ) -> Result<(), Error> {
        if pages.is_empty() {
            return Ok(());
        }
        if db_size_after_commit == 0 {
            return Err(Error::Corrupt);
        }

        let page_size = self.page_size();
        let frame_size = u64::try_from(WAL_FRAME_HEADER_SIZE)
            .ok()
            .and_then(|h| h.checked_add(u64::from(self.header.page_size)))
            .ok_or(Error::Io(IoError::OutOfBounds))?;

        // Validate all page payloads before issuing any disk writes.
        let mut idx = 0usize;
        while idx < pages.len() {
            if pages[idx].1.len() != page_size {
                return Err(Error::Corrupt);
            }
            idx += 1;
        }

        let mut next_frame_count = self.frame_count;
        let mut next_checksum = self.running_checksum;

        let mut i = 0usize;
        while i < pages.len() {
            let (page_no, page_bytes) = pages[i];
            let is_last = i + 1 == pages.len();
            let frame_db_size = if is_last { db_size_after_commit } else { 0 };

            let frame_offset = next_frame_count
                .checked_mul(frame_size)
                .and_then(|n| n.checked_add(WAL_HEADER_SIZE as u64))
                .ok_or(Error::Io(IoError::OutOfBounds))?;
            let page_offset = frame_offset
                .checked_add(WAL_FRAME_HEADER_SIZE as u64)
                .ok_or(Error::Io(IoError::OutOfBounds))?;

            let mut fh = WalFrameHeader {
                page_number: page_no.get(),
                db_size_after_commit: frame_db_size,
                salt_1: self.header.salt_1,
                salt_2: self.header.salt_2,
                checksum_1: 0,
                checksum_2: 0,
            };
            let (c1, c2) =
                fh.compute_cumulative_checksum(page_bytes, next_checksum, self.header.endian)?;
            fh.checksum_1 = c1;
            fh.checksum_2 = c2;

            let mut fh_bytes = [0u8; WAL_FRAME_HEADER_SIZE];
            encode_wal_frame_header(&fh, &mut fh_bytes)?;

            self.file.write_at(frame_offset, &fh_bytes)?;
            self.file.write_at(page_offset, page_bytes)?;

            next_checksum = (c1, c2);
            next_frame_count = next_frame_count
                .checked_add(1)
                .ok_or(Error::Io(IoError::OutOfBounds))?;
            i += 1;
        }

        self.file.sync()?;

        self.frame_count = next_frame_count;
        self.running_checksum = next_checksum;
        self.last_db_size = db_size_after_commit;
        Ok(())
    }
}
