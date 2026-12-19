//! Verified SQLite3 Write-Ahead Log (WAL) header, frame header, and cumulative checksum codec.
//!
//! All functions in this module are `#![no_std]`-compatible, panic-free on untrusted input,
//! and written in the Aeneas-compatible safe Rust subset.

use crate::Error;

/// SQLite3 WAL magic number indicating little-endian checksum word interpretation.
pub const WAL_MAGIC_LE: u32 = 0x377f_0682;

/// SQLite3 WAL magic number indicating big-endian checksum word interpretation.
pub const WAL_MAGIC_BE: u32 = 0x377f_0683;

/// SQLite3 WAL file format version number.
pub const WAL_FORMAT_VERSION: u32 = 3_007_000;

/// Size of an encoded SQLite3 WAL header in bytes.
pub const WAL_HEADER_SIZE: usize = 32;

/// Number of WAL header bytes covered by the header checksum.
pub const WAL_HEADER_CHECKSUM_PREFIX_SIZE: usize = 24;

/// Size of an encoded SQLite3 WAL frame header in bytes.
pub const WAL_FRAME_HEADER_SIZE: usize = 24;

/// Number of WAL frame header bytes covered by the cumulative frame checksum.
pub const WAL_FRAME_HEADER_CHECKSUM_PREFIX_SIZE: usize = 8;

/// Endianness used when interpreting 32-bit words in the SQLite3 WAL cumulative checksum.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WalChecksumEndian {
    /// Magic `0x377f0682`: interpret 4-byte checksum words as little-endian.
    LittleEndian,
    /// Magic `0x377f0683`: interpret 4-byte checksum words as big-endian.
    BigEndian,
}

impl WalChecksumEndian {
    /// Returns the 32-bit WAL magic number corresponding to this checksum endianness.
    pub fn magic(self) -> u32 {
        match self {
            WalChecksumEndian::LittleEndian => WAL_MAGIC_LE,
            WalChecksumEndian::BigEndian => WAL_MAGIC_BE,
        }
    }

    /// Parses a 32-bit WAL magic number into its corresponding checksum endianness.
    pub fn from_magic(magic: u32) -> Result<Self, Error> {
        if magic == WAL_MAGIC_LE {
            Ok(WalChecksumEndian::LittleEndian)
        } else if magic == WAL_MAGIC_BE {
            Ok(WalChecksumEndian::BigEndian)
        } else {
            Err(Error::InvalidHeader)
        }
    }
}

/// Returns `true` if `page_size` is a valid SQLite3 database page size.
///
/// Valid page sizes are powers of two in `[512, 65536]`.
#[allow(clippy::manual_range_contains)] // Kept explicit for Aeneas translation compatibility.
pub fn is_valid_page_size(page_size: u32) -> bool {
    page_size >= 512 && page_size <= 65_536 && (page_size & (page_size - 1)) == 0
}

/// Reads a big-endian `u32` from `input[offset..offset + 4]` without panicking.
fn read_be_u32(input: &[u8], offset: usize) -> Result<u32, Error> {
    if offset > input.len() || input.len() - offset < 4 {
        return Err(Error::UnexpectedEof);
    }
    let b0 = input[offset];
    let b1 = input[offset + 1];
    let b2 = input[offset + 2];
    let b3 = input[offset + 3];
    Ok(u32::from_be_bytes([b0, b1, b2, b3]))
}

/// Reads a little-endian `u32` from `input[offset..offset + 4]` without panicking.
fn read_le_u32(input: &[u8], offset: usize) -> Result<u32, Error> {
    if offset > input.len() || input.len() - offset < 4 {
        return Err(Error::UnexpectedEof);
    }
    let b0 = input[offset];
    let b1 = input[offset + 1];
    let b2 = input[offset + 2];
    let b3 = input[offset + 3];
    Ok(u32::from_le_bytes([b0, b1, b2, b3]))
}

/// Writes a big-endian `u32` into `out[offset..offset + 4]`.
fn write_be_u32(out: &mut [u8], offset: usize, val: u32) -> Result<(), Error> {
    if offset > out.len() || out.len() - offset < 4 {
        return Err(Error::UnexpectedEof);
    }
    let bytes = val.to_be_bytes();
    out[offset] = bytes[0];
    out[offset + 1] = bytes[1];
    out[offset + 2] = bytes[2];
    out[offset + 3] = bytes[3];
    Ok(())
}

/// Applies one 8-byte step of the SQLite3 WAL cumulative checksum.
fn wal_checksum_step(state: (u32, u32), x0: u32, x1: u32) -> (u32, u32) {
    let s0 = state.0.wrapping_add(x0).wrapping_add(state.1);
    let s1 = state.1.wrapping_add(x1).wrapping_add(s0);
    (s0, s1)
}

/// Computes the SQLite3 cumulative WAL checksum over an 8-byte-aligned byte slice.
///
/// For each 8-byte pair `(x0, x1)` interpreted according to `endian`:
/// - `s0 = s0.wrapping_add(x0).wrapping_add(s1)`
/// - `s1 = s1.wrapping_add(x1).wrapping_add(s0)`
///
/// Returns `Err(Error::Corrupt)` if `data.len()` is not a multiple of 8.
#[allow(clippy::manual_is_multiple_of)] // Kept explicit for Aeneas translation compatibility.
pub fn wal_checksum(
    data: &[u8],
    init: (u32, u32),
    endian: WalChecksumEndian,
) -> Result<(u32, u32), Error> {
    if data.len() % 8 != 0 {
        return Err(Error::Corrupt);
    }
    let mut state = init;
    let mut offset = 0usize;
    while offset < data.len() {
        let (x0, x1) = match endian {
            WalChecksumEndian::LittleEndian => {
                (read_le_u32(data, offset)?, read_le_u32(data, offset + 4)?)
            }
            WalChecksumEndian::BigEndian => {
                (read_be_u32(data, offset)?, read_be_u32(data, offset + 4)?)
            }
        };
        state = wal_checksum_step(state, x0, x1);
        offset += 8;
    }
    Ok(state)
}

/// Decoded 32-byte SQLite3 WAL file header.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WalHeader {
    /// Checksum endianness derived from the 4-byte magic number.
    pub endian: WalChecksumEndian,
    /// WAL file format version (must be `3007000`).
    pub format_version: u32,
    /// Database page size in bytes (power of two in `[512, 65536]`).
    pub page_size: u32,
    /// Checkpoint sequence number.
    pub checkpoint_seq: u32,
    /// Random salt value 1 (copied into every frame header).
    pub salt_1: u32,
    /// Random salt value 2 (copied into every frame header).
    pub salt_2: u32,
    /// Cumulative checksum word 1 over the first 24 bytes of the header.
    pub checksum_1: u32,
    /// Cumulative checksum word 2 over the first 24 bytes of the header.
    pub checksum_2: u32,
}

impl WalHeader {
    /// Encodes the first 24 header bytes (excluding checksum fields) in big-endian order.
    fn encode_prefix(&self, out: &mut [u8; WAL_HEADER_CHECKSUM_PREFIX_SIZE]) -> Result<(), Error> {
        write_be_u32(out, 0, self.endian.magic())?;
        write_be_u32(out, 4, self.format_version)?;
        write_be_u32(out, 8, self.page_size)?;
        write_be_u32(out, 12, self.checkpoint_seq)?;
        write_be_u32(out, 16, self.salt_1)?;
        write_be_u32(out, 20, self.salt_2)?;
        Ok(())
    }

    /// Computes the expected `(checksum_1, checksum_2)` over the first 24 bytes of this header.
    pub fn compute_checksum(&self) -> Result<(u32, u32), Error> {
        let mut prefix = [0u8; WAL_HEADER_CHECKSUM_PREFIX_SIZE];
        self.encode_prefix(&mut prefix)?;
        wal_checksum(&prefix, (0, 0), self.endian)
    }

    /// Constructs a valid `WalHeader` with `format_version = 3007000` and a computed checksum.
    pub fn new(
        endian: WalChecksumEndian,
        page_size: u32,
        checkpoint_seq: u32,
        salt_1: u32,
        salt_2: u32,
    ) -> Result<Self, Error> {
        if !is_valid_page_size(page_size) {
            return Err(Error::InvalidHeader);
        }
        let mut header = Self {
            endian,
            format_version: WAL_FORMAT_VERSION,
            page_size,
            checkpoint_seq,
            salt_1,
            salt_2,
            checksum_1: 0,
            checksum_2: 0,
        };
        let (c1, c2) = header.compute_checksum()?;
        header.checksum_1 = c1;
        header.checksum_2 = c2;
        Ok(header)
    }
}

/// Decodes and validates a 32-byte SQLite3 WAL header from `input`.
///
/// Validates:
/// - `input.len() >= 32` (`Error::UnexpectedEof`)
/// - magic is `0x377f0682` or `0x377f0683` (`Error::InvalidHeader`)
/// - format version equals `3007000` (`Error::InvalidHeader`)
/// - page size is a valid power of two in `[512, 65536]` (`Error::InvalidHeader`)
/// - checksum over the first 24 bytes matches `checksum_1`/`checksum_2` (`Error::Corrupt`)
pub fn decode_wal_header(input: &[u8]) -> Result<WalHeader, Error> {
    if input.len() < WAL_HEADER_SIZE {
        return Err(Error::UnexpectedEof);
    }
    let magic = read_be_u32(input, 0)?;
    let endian = WalChecksumEndian::from_magic(magic)?;
    let format_version = read_be_u32(input, 4)?;
    if format_version != WAL_FORMAT_VERSION {
        return Err(Error::InvalidHeader);
    }
    let page_size = read_be_u32(input, 8)?;
    if !is_valid_page_size(page_size) {
        return Err(Error::InvalidHeader);
    }
    let checkpoint_seq = read_be_u32(input, 12)?;
    let salt_1 = read_be_u32(input, 16)?;
    let salt_2 = read_be_u32(input, 20)?;
    let checksum_1 = read_be_u32(input, 24)?;
    let checksum_2 = read_be_u32(input, 28)?;

    let mut prefix = [0u8; WAL_HEADER_CHECKSUM_PREFIX_SIZE];
    let mut i = 0usize;
    while i < WAL_HEADER_CHECKSUM_PREFIX_SIZE {
        prefix[i] = input[i];
        i += 1;
    }
    let expected = wal_checksum(&prefix, (0, 0), endian)?;
    if (checksum_1, checksum_2) != expected {
        return Err(Error::Corrupt);
    }

    Ok(WalHeader {
        endian,
        format_version,
        page_size,
        checkpoint_seq,
        salt_1,
        salt_2,
        checksum_1,
        checksum_2,
    })
}

/// Encodes a validated 32-byte SQLite3 WAL header into `out`.
///
/// Validates `format_version`, `page_size`, and that `(checksum_1, checksum_2)` matches
/// the checksum over the first 24 bytes.
pub fn encode_wal_header(header: &WalHeader, out: &mut [u8; WAL_HEADER_SIZE]) -> Result<(), Error> {
    if header.format_version != WAL_FORMAT_VERSION {
        return Err(Error::InvalidHeader);
    }
    if !is_valid_page_size(header.page_size) {
        return Err(Error::InvalidHeader);
    }
    let expected = header.compute_checksum()?;
    if (header.checksum_1, header.checksum_2) != expected {
        return Err(Error::Corrupt);
    }

    write_be_u32(out, 0, header.endian.magic())?;
    write_be_u32(out, 4, header.format_version)?;
    write_be_u32(out, 8, header.page_size)?;
    write_be_u32(out, 12, header.checkpoint_seq)?;
    write_be_u32(out, 16, header.salt_1)?;
    write_be_u32(out, 20, header.salt_2)?;
    write_be_u32(out, 24, header.checksum_1)?;
    write_be_u32(out, 28, header.checksum_2)?;
    Ok(())
}

/// Decoded 24-byte SQLite3 WAL frame header.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WalFrameHeader {
    /// 1-based database page number for this frame.
    pub page_number: u32,
    /// For commit frames, the size of the database in pages after commit; otherwise `0`.
    pub db_size_after_commit: u32,
    /// Salt-1 copied from the WAL header.
    pub salt_1: u32,
    /// Salt-2 copied from the WAL header.
    pub salt_2: u32,
    /// Cumulative checksum word 1 up to and including this frame.
    pub checksum_1: u32,
    /// Cumulative checksum word 2 up to and including this frame.
    pub checksum_2: u32,
}

impl WalFrameHeader {
    /// Computes the cumulative checksum after hashing this frame header's first 8 bytes
    /// followed by `page_data`.
    pub fn compute_cumulative_checksum(
        &self,
        page_data: &[u8],
        prev_checksum: (u32, u32),
        endian: WalChecksumEndian,
    ) -> Result<(u32, u32), Error> {
        let mut prefix = [0u8; WAL_FRAME_HEADER_CHECKSUM_PREFIX_SIZE];
        write_be_u32(&mut prefix, 0, self.page_number)?;
        write_be_u32(&mut prefix, 4, self.db_size_after_commit)?;
        let after_header = wal_checksum(&prefix, prev_checksum, endian)?;
        wal_checksum(page_data, after_header, endian)
    }
}

/// Decodes a 24-byte SQLite3 WAL frame header from `input`.
pub fn decode_wal_frame_header(input: &[u8]) -> Result<WalFrameHeader, Error> {
    if input.len() < WAL_FRAME_HEADER_SIZE {
        return Err(Error::UnexpectedEof);
    }
    Ok(WalFrameHeader {
        page_number: read_be_u32(input, 0)?,
        db_size_after_commit: read_be_u32(input, 4)?,
        salt_1: read_be_u32(input, 8)?,
        salt_2: read_be_u32(input, 12)?,
        checksum_1: read_be_u32(input, 16)?,
        checksum_2: read_be_u32(input, 20)?,
    })
}

/// Encodes a 24-byte SQLite3 WAL frame header into `out`.
pub fn encode_wal_frame_header(
    header: &WalFrameHeader,
    out: &mut [u8; WAL_FRAME_HEADER_SIZE],
) -> Result<(), Error> {
    write_be_u32(out, 0, header.page_number)?;
    write_be_u32(out, 4, header.db_size_after_commit)?;
    write_be_u32(out, 8, header.salt_1)?;
    write_be_u32(out, 12, header.salt_2)?;
    write_be_u32(out, 16, header.checksum_1)?;
    write_be_u32(out, 20, header.checksum_2)?;
    Ok(())
}

/// Verifies that a WAL frame's stored `(checksum_1, checksum_2)` matches the cumulative
/// checksum computed from `prev_checksum`, the frame header's first 8 bytes, and `page_data`.
///
/// Returns `Err(Error::Corrupt)` if `page_data.len()` is not a multiple of 8.
pub fn verify_wal_frame_checksum(
    header: &WalFrameHeader,
    page_data: &[u8],
    prev_checksum: (u32, u32),
    endian: WalChecksumEndian,
) -> Result<bool, Error> {
    let computed = header.compute_cumulative_checksum(page_data, prev_checksum, endian)?;
    Ok(computed == (header.checksum_1, header.checksum_2))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checksum_rejects_unaligned_length() {
        assert_eq!(
            wal_checksum(&[1, 2, 3], (0, 0), WalChecksumEndian::LittleEndian),
            Err(Error::Corrupt)
        );
        assert_eq!(
            wal_checksum(&[0; 7], (0, 0), WalChecksumEndian::BigEndian),
            Err(Error::Corrupt)
        );
        assert_eq!(
            wal_checksum(&[0; 9], (0, 0), WalChecksumEndian::LittleEndian),
            Err(Error::Corrupt)
        );
    }

    #[test]
    fn checksum_empty_is_identity() {
        assert_eq!(
            wal_checksum(&[], (0x1234, 0x5678), WalChecksumEndian::LittleEndian),
            Ok((0x1234, 0x5678))
        );
        assert_eq!(
            wal_checksum(&[], (0xdead, 0xbeef), WalChecksumEndian::BigEndian),
            Ok((0xdead, 0xbeef))
        );
    }

    #[test]
    fn checksum_composes_across_aligned_chunks() {
        let a = [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08];
        let b = [0xff, 0xfe, 0xfd, 0xfc, 0xfb, 0xfa, 0xf9, 0xf8];
        let ab = [
            0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0xff, 0xfe, 0xfd, 0xfc, 0xfb, 0xfa,
            0xf9, 0xf8,
        ];
        let init = (0x1122_3344, 0x5566_7788);
        for endian in [
            WalChecksumEndian::LittleEndian,
            WalChecksumEndian::BigEndian,
        ] {
            let whole = wal_checksum(&ab, init, endian).unwrap();
            let first = wal_checksum(&a, init, endian).unwrap();
            let second = wal_checksum(&b, first, endian).unwrap();
            assert_eq!(whole, second);
        }
    }

    #[test]
    fn wal_header_roundtrip_both_endians() {
        for endian in [
            WalChecksumEndian::LittleEndian,
            WalChecksumEndian::BigEndian,
        ] {
            let header = WalHeader::new(endian, 4096, 3, 0x1122_3344, 0x5566_7788).unwrap();
            let mut buf = [0u8; WAL_HEADER_SIZE];
            encode_wal_header(&header, &mut buf).unwrap();
            let decoded = decode_wal_header(&buf).unwrap();
            assert_eq!(decoded, header);
        }
    }

    #[test]
    fn wal_header_validation_errors() {
        assert_eq!(
            decode_wal_header(&[0u8; 31]),
            Err(Error::UnexpectedEof)
        );

        let valid = WalHeader::new(WalChecksumEndian::LittleEndian, 4096, 0, 1, 2).unwrap();
        let mut buf = [0u8; WAL_HEADER_SIZE];
        encode_wal_header(&valid, &mut buf).unwrap();

        // Bad magic
        let mut bad_magic = buf;
        bad_magic[3] ^= 0xff;
        assert_eq!(decode_wal_header(&bad_magic), Err(Error::InvalidHeader));

        // Bad format version
        let mut bad_ver = valid;
        bad_ver.format_version = 999;
        assert_eq!(
            encode_wal_header(&bad_ver, &mut [0u8; WAL_HEADER_SIZE]),
            Err(Error::InvalidHeader)
        );

        // Bad page size
        let mut bad_ps = valid;
        bad_ps.page_size = 3000;
        assert_eq!(
            encode_wal_header(&bad_ps, &mut [0u8; WAL_HEADER_SIZE]),
            Err(Error::InvalidHeader)
        );

        // Bad checksum
        let mut bad_ck = buf;
        bad_ck[31] ^= 0x01;
        assert_eq!(decode_wal_header(&bad_ck), Err(Error::Corrupt));
    }

    #[test]
    fn wal_frame_header_roundtrip_and_checksum() {
        let mut frame = WalFrameHeader {
            page_number: 1,
            db_size_after_commit: 2,
            salt_1: 0xaaaa_bbbb,
            salt_2: 0xcccc_dddd,
            checksum_1: 0,
            checksum_2: 0,
        };
        let page = [0x42u8; 512];
        let prev = (0x1234_5678, 0x9abc_def0);
        let (c1, c2) = frame
            .compute_cumulative_checksum(&page, prev, WalChecksumEndian::LittleEndian)
            .unwrap();
        frame.checksum_1 = c1;
        frame.checksum_2 = c2;

        let mut buf = [0u8; WAL_FRAME_HEADER_SIZE];
        encode_wal_frame_header(&frame, &mut buf).unwrap();
        let decoded = decode_wal_frame_header(&buf).unwrap();
        assert_eq!(decoded, frame);
        assert_eq!(
            verify_wal_frame_checksum(&decoded, &page, prev, WalChecksumEndian::LittleEndian),
            Ok(true)
        );

        // Flip a byte in the page -> checksum verification returns false
        let mut corrupted_page = page;
        corrupted_page[0] ^= 1;
        assert_eq!(
            verify_wal_frame_checksum(
                &decoded,
                &corrupted_page,
                prev,
                WalChecksumEndian::LittleEndian
            ),
            Ok(false)
        );

        // Short buffer -> UnexpectedEof
        assert_eq!(
            decode_wal_frame_header(&[0u8; 23]),
            Err(Error::UnexpectedEof)
        );
    }
}
