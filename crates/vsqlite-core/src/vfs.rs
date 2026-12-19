//! Synchronous file-I/O boundary for the storage core.
//!
//! Implementations are supplied by generic parameters rather than trait objects.
//! Successful reads and writes transfer the complete requested byte slice.

use crate::Error;

/// Failures reported by a virtual filesystem implementation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IoError {
    /// The requested file or path could not be opened.
    Open,
    /// An offset and length overflowed or addressed unavailable bytes.
    OutOfBounds,
    /// The operating system could not read the file.
    Read,
    /// The operating system could not write the file.
    Write,
    /// The operating system could not establish a durability barrier.
    Sync,
    /// The operating system could not resize the file.
    Truncate,
    /// The operating system could not inspect the file.
    Metadata,
    /// A deterministic simulator was configured to fail this operation.
    Injected,
}

impl From<IoError> for Error {
    fn from(error: IoError) -> Self {
        Self::Io(error)
    }
}

/// Minimal synchronous positional file interface.
///
/// `write_at` and `truncate` change the caller-visible file immediately but are
/// durable only after a successful `sync`. A successful `sync` persists every
/// earlier operation on this file. Reads either fill the entire buffer or fail.
pub trait DiskFile {
    /// Read exactly `buf.len()` bytes at `offset`, without changing a cursor.
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> Result<(), Error>;

    /// Write all `bytes` at `offset`, without changing a cursor.
    fn write_at(&mut self, offset: u64, bytes: &[u8]) -> Result<(), Error>;

    /// Persist all writes and truncations preceding this barrier.
    fn sync(&mut self) -> Result<(), Error>;

    /// Return the current caller-visible file length in bytes.
    fn file_size(&self) -> Result<u64, Error>;

    /// Set the file length to exactly `len`, zero-filling any extension.
    fn truncate(&mut self, len: u64) -> Result<(), Error>;
}
