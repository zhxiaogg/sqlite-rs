//! `vsqlite-core` — Formally verified, safe, `no_std`-friendly SQLite3 storage core.
//!
//! All code in this crate is written in the Aeneas-compatible safe Rust subset
//! and must never contain `unsafe` blocks or panicking indexing on untrusted input.

#![no_std]
#![forbid(unsafe_code)]

#[cfg(any(test, feature = "std"))]
extern crate std;

pub mod vfs;

pub use vfs::IoError;

/// SQLite3 database header magic string (`"SQLite format 3\0"`).
pub const SQLITE_HEADER_MAGIC: [u8; 16] = *b"SQLite format 3\0";

/// Core error type for total, panic-free decoding and storage operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    /// Input buffer ended before the expected structure was complete.
    UnexpectedEof,
    /// Input bytes violate the SQLite3 binary format specification.
    Corrupt,
    /// Database header failed validation.
    InvalidHeader,
    /// An underlying virtual filesystem operation failed.
    Io(vfs::IoError),
}

/// Checks whether a 16-byte prefix matches the SQLite3 file format magic header.
pub fn has_sqlite_magic(input: &[u8]) -> Result<bool, Error> {
    if input.len() < SQLITE_HEADER_MAGIC.len() {
        return Err(Error::UnexpectedEof);
    }
    let mut i = 0usize;
    while i < SQLITE_HEADER_MAGIC.len() {
        if input[i] != SQLITE_HEADER_MAGIC[i] {
            return Ok(false);
        }
        i += 1;
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recognizes_valid_sqlite_magic() {
        assert_eq!(has_sqlite_magic(&SQLITE_HEADER_MAGIC), Ok(true));
    }

    #[test]
    fn rejects_invalid_magic() {
        let bad = *b"NotSQLiteFormat\0";
        assert_eq!(has_sqlite_magic(&bad), Ok(false));
    }

    #[test]
    fn rejects_short_input() {
        assert_eq!(has_sqlite_magic(b"SQLite"), Err(Error::UnexpectedEof));
    }
}
