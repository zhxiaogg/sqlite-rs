//! Thin POSIX adapter using positional I/O and explicit durability barriers.
//!
//! Successful `sync` uses `F_FULLFSYNC` on Apple platforms (where `fsync`
//! alone does not guarantee a drive-level flush) and `fsync` on other Unix
//! targets. I/O calls are retried after interruption and short transfers.

use std::fs::{File, OpenOptions};
use std::io;
use std::os::fd::{AsRawFd, RawFd};
use std::path::Path;

use vsqlite_core::vfs::{DiskFile, IoError};
use vsqlite_core::Error;

/// An open POSIX file supporting cursor-independent reads and writes.
#[derive(Debug)]
pub struct PosixFile {
    file: File,
}

impl PosixFile {
    /// Open an existing file for reading and writing.
    pub fn open(path: impl AsRef<Path>) -> Result<Self, Error> {
        Self::open_with(path, false)
    }

    /// Open a file for reading and writing, optionally creating it.
    pub fn open_with(path: impl AsRef<Path>, create: bool) -> Result<Self, Error> {
        OpenOptions::new()
            .read(true)
            .write(true)
            .create(create)
            .open(path)
            .map(|file| Self { file })
            .map_err(|_| Error::Io(IoError::Open))
    }

    /// Wrap an already-open file owned by the caller.
    pub fn from_file(file: File) -> Self {
        Self { file }
    }

    /// Borrow the underlying standard-library file.
    pub fn as_file(&self) -> &File {
        &self.file
    }

    /// Consume this adapter and return its owned file.
    pub fn into_file(self) -> File {
        self.file
    }

    fn fd(&self) -> RawFd {
        self.file.as_raw_fd()
    }
}

impl DiskFile for PosixFile {
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> Result<(), Error> {
        let file_offset = c_off(offset)?;
        let advance = c_off(buf.len())?;
        file_offset.checked_add(advance).ok_or_else(out_of_bounds)?;

        // Read through a scratch buffer so a short read cannot partially alter
        // the caller's buffer, matching the all-or-error DiskFile contract.
        let mut scratch = vec![0u8; buf.len()];
        let mut completed = 0usize;
        while completed < scratch.len() {
            let remaining = &mut scratch[completed..];
            let advance = c_off(completed)?;
            let position = file_offset.checked_add(advance).ok_or_else(out_of_bounds)?;
            // SAFETY: `remaining.as_mut_ptr()` is valid for `remaining.len()`
            // bytes, the descriptor is owned by `self`, and positional I/O does
            // not alias the buffer. The return value is checked before advancing.
            let result = unsafe {
                libc::pread(
                    self.fd(),
                    remaining.as_mut_ptr().cast(),
                    remaining.len(),
                    position,
                )
            };
            if result < 0 {
                let error = io::Error::last_os_error();
                if error.kind() == io::ErrorKind::Interrupted {
                    continue;
                }
                return Err(Error::Io(IoError::Read));
            }
            if result == 0 {
                return Err(out_of_bounds());
            }
            let transferred = usize::try_from(result).map_err(|_| Error::Io(IoError::Read))?;
            completed = completed
                .checked_add(transferred)
                .ok_or_else(out_of_bounds)?;
        }
        buf.copy_from_slice(&scratch);
        Ok(())
    }

    fn write_at(&mut self, offset: u64, bytes: &[u8]) -> Result<(), Error> {
        let file_offset = c_off(offset)?;
        let mut completed = 0usize;
        while completed < bytes.len() {
            let remaining = &bytes[completed..];
            let advance = c_off(completed)?;
            let position = file_offset.checked_add(advance).ok_or_else(out_of_bounds)?;
            // SAFETY: `remaining.as_ptr()` is valid for `remaining.len()`
            // bytes, the descriptor is owned by `self`, and positional I/O does
            // not retain or mutate the source buffer.
            let result = unsafe {
                libc::pwrite(
                    self.fd(),
                    remaining.as_ptr().cast(),
                    remaining.len(),
                    position,
                )
            };
            if result < 0 {
                let error = io::Error::last_os_error();
                if error.kind() == io::ErrorKind::Interrupted {
                    continue;
                }
                return Err(Error::Io(IoError::Write));
            }
            if result == 0 {
                return Err(Error::Io(IoError::Write));
            }
            let transferred = usize::try_from(result).map_err(|_| Error::Io(IoError::Write))?;
            completed = completed
                .checked_add(transferred)
                .ok_or_else(out_of_bounds)?;
        }
        Ok(())
    }

    fn sync(&mut self) -> Result<(), Error> {
        loop {
            // SAFETY: `self.fd()` remains valid for the duration of the call;
            // both synchronizing variants take only the file descriptor.
            let result = unsafe { full_fsync(self.fd()) };
            if result == 0 {
                return Ok(());
            }
            let error = io::Error::last_os_error();
            if error.kind() != io::ErrorKind::Interrupted {
                return Err(Error::Io(IoError::Sync));
            }
        }
    }

    fn file_size(&self) -> Result<u64, Error> {
        let metadata = self
            .file
            .metadata()
            .map_err(|_| Error::Io(IoError::Metadata))?;
        Ok(metadata.len())
    }

    fn truncate(&mut self, len: u64) -> Result<(), Error> {
        let length = c_off(len)?;
        // SAFETY: `self.fd()` is a valid descriptor owned by `self` and `len`
        // has been checked to fit the platform file-offset representation.
        let result = unsafe { libc::ftruncate(self.fd(), length) };
        if result == 0 {
            Ok(())
        } else {
            Err(Error::Io(IoError::Truncate))
        }
    }
}

fn out_of_bounds() -> Error {
    Error::Io(IoError::OutOfBounds)
}

fn c_off(value: impl TryInto<libc::off_t>) -> Result<libc::off_t, Error> {
    value.try_into().map_err(|_| out_of_bounds())
}

#[cfg(any(target_os = "macos", target_os = "ios"))]
unsafe fn full_fsync(fd: RawFd) -> libc::c_int {
    // SAFETY: forwarded from the caller, which owns a valid descriptor.
    unsafe { libc::fcntl(fd, libc::F_FULLFSYNC) }
}

#[cfg(not(any(target_os = "macos", target_os = "ios")))]
unsafe fn full_fsync(fd: RawFd) -> libc::c_int {
    // SAFETY: forwarded from the caller, which owns a valid descriptor.
    unsafe { libc::fsync(fd) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{Read, Seek, SeekFrom, Write};
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::time::{SystemTime, UNIX_EPOCH};

    static NEXT_TEST_DIR_ID: AtomicU64 = AtomicU64::new(0);

    struct TestDir(std::path::PathBuf);

    impl TestDir {
        fn new() -> Self {
            let pid = std::process::id();
            let seq = NEXT_TEST_DIR_ID.fetch_add(1, Ordering::Relaxed);
            let nonce = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos();
            let path = std::env::temp_dir().join(format!("vsqlite-posix-{pid}-{nonce}-{seq}"));
            std::fs::create_dir(&path).unwrap();
            Self(path)
        }

        fn open(&self, name: &str) -> PosixFile {
            PosixFile::open_with(self.0.join(name), true).unwrap()
        }
    }

    impl Drop for TestDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn positional_io_does_not_move_the_file_cursor() {
        let dir = TestDir::new();
        let mut file = dir.open("cursor.db");
        file.as_file().write_all(b"0123456789").unwrap();
        file.as_file().seek(SeekFrom::Start(3)).unwrap();

        let mut read = [0u8; 3];
        file.read_at(5, &mut read).unwrap();
        assert_eq!(&read, b"567");
        assert_eq!(file.as_file().stream_position().unwrap(), 3);

        file.write_at(1, b"AB").unwrap();
        assert_eq!(file.as_file().stream_position().unwrap(), 3);
        let mut all = Vec::new();
        file.as_file().seek(SeekFrom::Start(0)).unwrap();
        file.as_file().read_to_end(&mut all).unwrap();
        assert_eq!(&all, b"0AB3456789");
    }

    #[test]
    fn reads_fill_gaps_and_reject_short_reads_without_modifying_buffer() {
        let dir = TestDir::new();
        let mut file = dir.open("bounds.db");
        file.write_at(3, b"xyz").unwrap();

        let mut all = [0u8; 6];
        file.read_at(0, &mut all).unwrap();
        assert_eq!(&all, b"\0\0\0xyz");

        let mut unchanged = [0xa5; 4];
        assert_eq!(
            file.read_at(3, &mut unchanged),
            Err(Error::Io(IoError::OutOfBounds))
        );
        assert_eq!(unchanged, [0xa5; 4]);
        assert_eq!(
            file.read_at(i64::MAX as u64 + 1, &mut [0; 1]),
            Err(Error::Io(IoError::OutOfBounds))
        );
        assert_eq!(
            file.write_at(i64::MAX as u64 + 1, b"x"),
            Err(Error::Io(IoError::OutOfBounds))
        );
    }

    #[test]
    fn empty_io_at_eof_succeeds_and_does_not_extend() {
        let dir = TestDir::new();
        let mut file = dir.open("empty.db");
        file.write_at(100, b"").unwrap();
        file.read_at(0, &mut []).unwrap();
        file.sync().unwrap();
        assert_eq!(file.file_size(), Ok(0));
    }

    #[test]
    fn truncate_shrinks_extends_and_survives_sync_and_reopen() {
        let dir = TestDir::new();
        let path = dir.0.join("truncate.db");
        {
            let mut file = PosixFile::open_with(&path, true).unwrap();
            file.write_at(0, b"abcdef").unwrap();
            file.truncate(3).unwrap();
            file.sync().unwrap();
            assert_eq!(file.file_size(), Ok(3));
            file.truncate(6).unwrap();
            file.write_at(5, b"!").unwrap();
            file.sync().unwrap();
        }

        let file = PosixFile::open(&path).unwrap();
        let mut all = [0u8; 6];
        file.read_at(0, &mut all).unwrap();
        assert_eq!(&all, b"abc\0\0!");
    }

    #[test]
    fn overwrite_and_sync_round_trip_seeded_patterns() {
        let dir = TestDir::new();
        let mut file = dir.open("patterns.db");
        let mut state = 0x243f_6a88_85a3_08d3u64;
        let mut expected = vec![0u8; 512];
        file.truncate(expected.len() as u64).unwrap();
        file.sync().unwrap();

        for _ in 0..64 {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let offset = (state as usize) % 480;
            let len = 1 + ((state >> 32) as usize) % 32;
            let mut bytes = vec![0u8; len];
            for byte in &mut bytes {
                state = state
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                *byte = (state >> 56) as u8;
            }
            file.write_at(offset as u64, &bytes).unwrap();
            expected[offset..offset + len].copy_from_slice(&bytes);
            file.sync().unwrap();

            let mut actual = vec![0u8; expected.len()];
            file.read_at(0, &mut actual).unwrap();
            assert_eq!(actual, expected);
            assert_eq!(file.file_size(), Ok(expected.len() as u64));
        }
    }
}
