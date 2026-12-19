//! Deterministic, in-memory disk with SQLite-style durability barriers.
//!
//! [`SimDisk`] deliberately has two views of its contents. `durable_bytes` is
//! the image that survives a crash, while reads observe `durable_bytes` with
//! every operation in `pending_writes` applied in submission order. A
//! successful [`DiskFile::sync`] makes those views equal.
//!
//! A crash chooses a seeded, reordered subset of the pending operations.
//! Selected writes may persist any byte prefix (including an empty prefix), and
//! selected truncations are applied atomically. Applying an empty write never
//! extends the image, while truncation sets its exact length, zero-filling on
//! extension just like POSIX `ftruncate`.

use vsqlite_core::vfs::DiskFile;
use vsqlite_core::{Error, IoError};

/// One operation buffered between durability barriers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PendingWrite {
    /// Write `bytes` starting at `offset`, zero-filling any gap when applied.
    Write { offset: u64, bytes: Vec<u8> },
    /// Atomically set the file to exactly this length when applied.
    Truncate(u64),
}

/// Alias emphasizing that [`PendingWrite`] contains both writes and truncation.
pub type PendingOp = PendingWrite;

/// SimDisk operations which can be configured to fail deterministically.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SimOperation {
    ReadAt,
    WriteAt,
    Sync,
    FileSize,
    Truncate,
    Crash,
}

/// An in-memory disk with explicit durable and logical states.
///
/// Cloning a disk and crashing both copies with the same seed produces exactly
/// the same recovered image. Failure injection is sticky until cleared and
/// fails before changing either disk state or the pending operation log.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimDisk {
    durable_bytes: Vec<u8>,
    pending_writes: Vec<PendingWrite>,
    injected_failure: Option<SimOperation>,
}

impl SimDisk {
    /// Construct an empty disk with no pending operations or injected failure.
    pub fn new() -> Self {
        Self {
            durable_bytes: Vec::new(),
            pending_writes: Vec::new(),
            injected_failure: None,
        }
    }

    /// Construct a disk whose initial bytes are already durable.
    pub fn with_bytes(bytes: Vec<u8>) -> Self {
        Self {
            durable_bytes: bytes,
            pending_writes: Vec::new(),
            injected_failure: None,
        }
    }

    /// Construct a disk by copying an already-durable byte slice.
    pub fn from_bytes(bytes: &[u8]) -> Self {
        Self::with_bytes(bytes.to_vec())
    }

    /// Bytes guaranteed to survive a crash at this instant.
    pub fn durable_bytes(&self) -> &[u8] {
        &self.durable_bytes
    }

    /// Buffered operations in their original submission order.
    pub fn pending_writes(&self) -> &[PendingWrite] {
        &self.pending_writes
    }

    /// Number of buffered operations.
    pub fn pending_len(&self) -> usize {
        self.pending_writes.len()
    }

    /// Whether no buffered operation remains.
    pub fn is_synced(&self) -> bool {
        self.pending_writes.is_empty()
    }

    /// Return the read-your-writes image without changing the disk.
    ///
    /// This is an inspection helper and is not affected by failure injection.
    pub fn logical_bytes(&self) -> Result<Vec<u8>, Error> {
        let mut logical = self.durable_bytes.clone();
        apply_all(&mut logical, &self.pending_writes)?;
        Ok(logical)
    }

    /// Deterministically make every call to `operation` return `IoError::Injected`.
    pub fn inject_failure(&mut self, operation: SimOperation) {
        self.injected_failure = Some(operation);
    }

    /// Disable failure injection.
    pub fn clear_failure(&mut self) {
        self.injected_failure = None;
    }

    /// The operation currently configured to fail, if any.
    pub fn injected_failure(&self) -> Option<SimOperation> {
        self.injected_failure
    }

    /// Simulate power loss using a deterministic arbitrary crash cut.
    ///
    /// The pending log is shuffled, each operation is independently selected,
    /// and each selected write is independently shortened to a byte prefix.
    /// Selected truncations remain whole. The resulting actions are applied in
    /// shuffled order to the durable image. All pending operations are then
    /// discarded, including operations that were not selected.
    ///
    /// If injected failure or an unrepresentable/allocation-failing file extent
    /// produces an error, the pre-crash state is retained. After every
    /// successful crash, another crash with any seed is an idempotent no-op.
    pub fn crash(&mut self, seed: u64) -> Result<(), Error> {
        self.check_failure(SimOperation::Crash)?;

        let mut random = SplitMix64::new(seed);
        let mut shuffled = self.pending_writes.clone();
        shuffle(&mut shuffled, &mut random)?;

        let mut recovered = self.durable_bytes.clone();
        for operation in shuffled {
            // Selection is independent of the operation and its position.
            if random.next_u64() & 1 == 0 {
                continue;
            }

            match operation {
                PendingWrite::Write { offset, mut bytes } => {
                    let byte_count = u64::try_from(bytes.len()).map_err(|_| out_of_bounds())?;
                    // The upper bound is exclusive, so this includes both a
                    // completely torn (zero-byte) and an intact write.
                    let upper = byte_count.checked_add(1).ok_or_else(out_of_bounds)?;
                    let persisted = random.below(upper);
                    let persisted = usize::try_from(persisted).map_err(|_| out_of_bounds())?;
                    bytes.truncate(persisted);
                    apply_write(&mut recovered, offset, &bytes)?;
                }
                PendingWrite::Truncate(len) => {
                    apply_truncate(&mut recovered, len)?;
                }
            }
        }

        self.durable_bytes = recovered;
        self.pending_writes.clear();
        Ok(())
    }

    fn check_failure(&self, operation: SimOperation) -> Result<(), Error> {
        if self.injected_failure == Some(operation) {
            Err(Error::Io(IoError::Injected))
        } else {
            Ok(())
        }
    }

    fn logical_size(&self) -> Result<u64, Error> {
        let mut size = u64::try_from(self.durable_bytes.len()).map_err(|_| out_of_bounds())?;
        for operation in &self.pending_writes {
            match operation {
                PendingWrite::Write { offset, bytes } => {
                    if !bytes.is_empty() {
                        let len = u64::try_from(bytes.len()).map_err(|_| out_of_bounds())?;
                        let end = offset.checked_add(len).ok_or_else(out_of_bounds)?;
                        size = size.max(end);
                    }
                }
                PendingWrite::Truncate(len) => size = *len,
            }
        }
        Ok(size)
    }
}

impl Default for SimDisk {
    fn default() -> Self {
        Self::new()
    }
}

impl DiskFile for SimDisk {
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> Result<(), Error> {
        self.check_failure(SimOperation::ReadAt)?;

        let len = u64::try_from(buf.len()).map_err(|_| out_of_bounds())?;
        let end = offset.checked_add(len).ok_or_else(out_of_bounds)?;
        // Check arithmetic before doing any work, but leave the caller's
        // buffer untouched when a read is out of bounds or an extent fails.
        let logical = self.logical_bytes()?;
        let logical_len = u64::try_from(logical.len()).map_err(|_| out_of_bounds())?;
        if end > logical_len {
            return Err(out_of_bounds());
        }

        let start = usize::try_from(offset).map_err(|_| out_of_bounds())?;
        let end = usize::try_from(end).map_err(|_| out_of_bounds())?;
        let source = logical.get(start..end).ok_or_else(out_of_bounds)?;
        buf.copy_from_slice(source);
        Ok(())
    }

    fn write_at(&mut self, offset: u64, bytes: &[u8]) -> Result<(), Error> {
        self.check_failure(SimOperation::WriteAt)?;

        // Validate when accepting the operation, rather than allowing a
        // wrapping extent to remain latent until sync or crash.
        let len = u64::try_from(bytes.len()).map_err(|_| out_of_bounds())?;
        let end = offset.checked_add(len).ok_or_else(out_of_bounds)?;
        let end = usize::try_from(end).map_err(|_| out_of_bounds())?;
        // Vec's maximum byte length is bounded by isize::MAX even on 64-bit
        // targets. Reject such an extent now instead of storing an operation
        // which could only fail later at sync or crash.
        if end > isize::MAX as usize {
            return Err(out_of_bounds());
        }

        self.pending_writes.push(PendingWrite::Write {
            offset,
            bytes: bytes.to_vec(),
        });
        Ok(())
    }

    fn sync(&mut self) -> Result<(), Error> {
        self.check_failure(SimOperation::Sync)?;

        // Build the new image separately so an error cannot partially cross
        // the durability barrier or discard work which may be retried.
        let mut durable = self.durable_bytes.clone();
        apply_all(&mut durable, &self.pending_writes)?;
        self.durable_bytes = durable;
        self.pending_writes.clear();
        Ok(())
    }

    fn file_size(&self) -> Result<u64, Error> {
        self.check_failure(SimOperation::FileSize)?;
        self.logical_size()
    }

    fn truncate(&mut self, len: u64) -> Result<(), Error> {
        self.check_failure(SimOperation::Truncate)?;
        self.pending_writes.push(PendingWrite::Truncate(len));
        Ok(())
    }
}

fn out_of_bounds() -> Error {
    Error::Io(IoError::OutOfBounds)
}

fn apply_all(file: &mut Vec<u8>, operations: &[PendingWrite]) -> Result<(), Error> {
    for operation in operations {
        match operation {
            PendingWrite::Write { offset, bytes } => apply_write(file, *offset, bytes)?,
            PendingWrite::Truncate(len) => apply_truncate(file, *len)?,
        }
    }
    Ok(())
}

fn apply_write(file: &mut Vec<u8>, offset: u64, bytes: &[u8]) -> Result<(), Error> {
    if bytes.is_empty() {
        return Ok(());
    }

    let len = u64::try_from(bytes.len()).map_err(|_| out_of_bounds())?;
    let end = offset.checked_add(len).ok_or_else(out_of_bounds)?;
    let end = usize::try_from(end).map_err(|_| out_of_bounds())?;

    if end > file.len() {
        let additional = end - file.len();
        // A sparse simulation can be asked for an impractically large extent.
        // Reserve fallibly instead of panicking on capacity overflow.
        file.try_reserve_exact(additional)
            .map_err(|_| out_of_bounds())?;
        file.resize(end, 0);
    }

    if !bytes.is_empty() {
        let start = usize::try_from(offset).map_err(|_| out_of_bounds())?;
        let destination = file.get_mut(start..end).ok_or_else(out_of_bounds)?;
        destination.copy_from_slice(bytes);
    }
    Ok(())
}

fn apply_truncate(file: &mut Vec<u8>, len: u64) -> Result<(), Error> {
    let new_len = usize::try_from(len).map_err(|_| out_of_bounds())?;
    if new_len < file.len() {
        file.truncate(new_len);
    } else if new_len > file.len() {
        let additional = new_len - file.len();
        // Growing a sparse file may request an impractically large extent.
        // Reserve fallibly so a failed sync or crash leaves its input intact.
        file.try_reserve_exact(additional)
            .map_err(|_| out_of_bounds())?;
        file.resize(new_len, 0);
    }
    Ok(())
}

/// SplitMix64 has fully specified wrapping arithmetic and no external state,
/// making crash choices reproducible across processes and target platforms.
struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut value = self.state;
        value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        value ^ (value >> 31)
    }

    fn below(&mut self, upper: u64) -> u64 {
        if upper <= 1 {
            0
        } else {
            // Modulo bias is immaterial to this simulation; fixed arithmetic
            // and full-range output are more useful than statistical claims.
            self.next_u64() % upper
        }
    }
}

fn shuffle(operations: &mut [PendingWrite], random: &mut SplitMix64) -> Result<(), Error> {
    let mut remaining = operations.len();
    while remaining > 1 {
        let upper = u64::try_from(remaining).map_err(|_| out_of_bounds())?;
        let selected = random.below(upper);
        let selected = usize::try_from(selected).map_err(|_| out_of_bounds())?;
        operations.swap(remaining - 1, selected);
        remaining -= 1;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(disk: &SimDisk, offset: u64, len: usize) -> Vec<u8> {
        let mut bytes = vec![0xa5; len];
        disk.read_at(offset, &mut bytes).unwrap();
        bytes
    }

    #[test]
    fn writes_are_buffered_and_reads_observe_logical_contents() {
        let mut disk = SimDisk::new();
        disk.write_at(3, b"ab").unwrap();

        assert_eq!(disk.durable_bytes(), b"");
        assert_eq!(disk.pending_len(), 1);
        assert_eq!(read(&disk, 0, 5), b"\0\0\0ab");
        assert_eq!(disk.file_size(), Ok(5));

        disk.sync().unwrap();
        assert_eq!(disk.durable_bytes(), b"\0\0\0ab");
        assert!(disk.is_synced());
        assert_eq!(disk.logical_bytes().unwrap(), disk.durable_bytes());
    }

    #[test]
    fn sync_applies_writes_and_truncates_in_submission_order() {
        let mut disk = SimDisk::from_bytes(b"abcdef");
        disk.write_at(1, b"XYZ").unwrap();
        disk.truncate(4).unwrap();
        disk.write_at(5, b"Q").unwrap();
        disk.write_at(0, b"A").unwrap();
        disk.write_at(2, b"12").unwrap();

        assert_eq!(disk.durable_bytes(), b"abcdef");
        assert_eq!(read(&disk, 0, 6), b"AX12\0Q");
        disk.sync().unwrap();
        assert_eq!(disk.durable_bytes(), b"AX12\0Q");
        assert!(disk.pending_writes().is_empty());
    }

    #[test]
    fn buffered_truncate_is_logical_and_shrinks() {
        let mut disk = SimDisk::from_bytes(b"abcdef");
        disk.truncate(2).unwrap();

        assert_eq!(disk.durable_bytes(), b"abcdef");
        assert_eq!(disk.file_size(), Ok(2));
        assert_eq!(read(&disk, 0, 2), b"ab");
        assert_eq!(
            disk.read_at(0, &mut [0; 3]),
            Err(Error::Io(IoError::OutOfBounds))
        );

        disk.sync().unwrap();
        assert_eq!(disk.durable_bytes(), b"ab");
    }

    #[test]
    fn buffered_truncate_extends_with_zero_fill() {
        let mut disk = SimDisk::from_bytes(b"abc");
        disk.truncate(6).unwrap();

        assert_eq!(disk.durable_bytes(), b"abc");
        assert_eq!(disk.file_size(), Ok(6));
        assert_eq!(read(&disk, 0, 6), b"abc\0\0\0");

        disk.sync().unwrap();
        assert_eq!(disk.durable_bytes(), b"abc\0\0\0");
        assert!(disk.is_synced());
    }

    #[test]
    fn zero_length_applied_write_never_extends() {
        let mut disk = SimDisk::from_bytes(b"ab");
        disk.write_at(5, b"").unwrap();

        assert_eq!(disk.durable_bytes(), b"ab");
        assert_eq!(disk.file_size(), Ok(2));
        assert_eq!(disk.logical_bytes().unwrap(), b"ab");
        assert_eq!(read(&disk, 0, 2), b"ab");

        // Whether the write is selected or torn to zero bytes, recovery must
        // leave the original image's length unchanged.
        for seed in 0..32 {
            let mut crashed = disk.clone();
            crashed.crash(seed).unwrap();
            assert_eq!(crashed.durable_bytes(), b"ab");
        }

        disk.sync().unwrap();
        assert_eq!(disk.durable_bytes(), b"ab");
    }

    #[test]
    fn same_seed_produces_identical_crash_and_crash_is_idempotent() {
        let mut original = SimDisk::from_bytes(b"abcdefgh");
        original.write_at(1, b"WXYZ").unwrap();
        original.truncate(6).unwrap();
        original.write_at(7, b"!").unwrap();

        let mut left = original.clone();
        let mut right = original;
        left.crash(0x5eed).unwrap();
        right.crash(0x5eed).unwrap();
        assert_eq!(left, right);
        assert!(left.pending_writes().is_empty());

        let recovered = left.durable_bytes().to_vec();
        left.crash(0xdead_beef).unwrap();
        assert_eq!(left.durable_bytes(), recovered);
        left.crash(0).unwrap();
        assert_eq!(left.durable_bytes(), recovered);
    }

    #[test]
    fn crash_after_sync_preserves_the_durability_barrier() {
        let mut disk = SimDisk::from_bytes(b"abc");
        disk.write_at(2, b"DEF").unwrap();
        disk.truncate(4).unwrap();
        disk.sync().unwrap();
        let synced = disk.durable_bytes().to_vec();

        for seed in 0..32 {
            disk.crash(seed).unwrap();
            assert_eq!(disk.durable_bytes(), synced);
            assert!(disk.is_synced());
        }
    }

    #[test]
    fn seeded_crashes_can_tear_writes_at_every_byte_boundary() {
        let mut disk = SimDisk::from_bytes(b"........");
        disk.write_at(2, &[1, 2, 3, 4]).unwrap();

        let mut observed = [false; 5];
        for seed in 0..256 {
            let mut crashed = disk.clone();
            crashed.crash(seed).unwrap();
            let image = crashed.durable_bytes();

            // This initial length makes extension irrelevant, so the matching
            // prefix directly exposes the selected write's persisted length.
            let mut persisted = 0;
            while persisted < 4 && image[2 + persisted] == (persisted as u8) + 1 {
                persisted += 1;
            }
            for (index, byte) in image.iter().enumerate() {
                if index < 2 || index >= 2 + persisted {
                    assert_eq!(*byte, b'.');
                }
            }
            observed[persisted] = true;
        }
        assert_eq!(observed, [true; 5]);
    }

    #[test]
    fn selected_truncate_is_atomic() {
        let mut disk = SimDisk::from_bytes(b"abcdefgh");
        disk.truncate(3).unwrap();

        let mut saw_original = false;
        let mut saw_truncated = false;
        for seed in 0..64 {
            let mut crashed = disk.clone();
            crashed.crash(seed).unwrap();
            match crashed.durable_bytes() {
                b"abcdefgh" => saw_original = true,
                b"abc" => saw_truncated = true,
                other => panic!("non-atomic truncation: {other:?}"),
            }
        }
        assert!(saw_original && saw_truncated);
    }

    #[test]
    fn extreme_offsets_return_errors_without_wrapping_or_panicking() {
        let mut disk = SimDisk::new();
        assert_eq!(
            disk.write_at(u64::MAX, b"x"),
            Err(Error::Io(IoError::OutOfBounds))
        );
        assert!(disk.pending_writes().is_empty());
        assert_eq!(
            disk.read_at(u64::MAX, &mut [0]),
            Err(Error::Io(IoError::OutOfBounds))
        );

        // This extent does not overflow u64, but cannot be represented as a
        // Vec on supported targets. It must not become an unapplyable pending
        // operation.
        assert_eq!(
            disk.write_at(u64::MAX - 1, b"x"),
            Err(Error::Io(IoError::OutOfBounds))
        );
        assert!(disk.pending_writes().is_empty());
        assert_eq!(disk.file_size(), Ok(0));
    }

    #[test]
    fn reads_reject_both_durable_and_pending_short_reads() {
        let mut disk = SimDisk::from_bytes(b"abc");
        assert_eq!(
            disk.read_at(2, &mut [0; 2]),
            Err(Error::Io(IoError::OutOfBounds))
        );
        disk.write_at(4, b"z").unwrap();
        assert_eq!(read(&disk, 2, 3), b"c\0z");
        assert_eq!(
            disk.read_at(3, &mut [0; 3]),
            Err(Error::Io(IoError::OutOfBounds))
        );
    }

    #[test]
    fn injected_failure_is_keyed_and_does_not_change_state() {
        let mut disk = SimDisk::from_bytes(b"abc");

        disk.inject_failure(SimOperation::ReadAt);
        assert_eq!(disk.read_at(0, &mut [0]), Err(Error::Io(IoError::Injected)));
        assert_eq!(disk.file_size(), Ok(3));
        disk.clear_failure();

        disk.inject_failure(SimOperation::WriteAt);
        assert_eq!(disk.write_at(0, b"x"), Err(Error::Io(IoError::Injected)));
        assert!(disk.is_synced());
        disk.clear_failure();

        disk.write_at(1, b"Z").unwrap();
        let before = disk.clone();
        disk.inject_failure(SimOperation::Sync);
        assert_eq!(disk.sync(), Err(Error::Io(IoError::Injected)));
        assert_eq!(disk.durable_bytes(), before.durable_bytes());
        assert_eq!(disk.pending_writes(), before.pending_writes());
        disk.clear_failure();

        disk.inject_failure(SimOperation::Crash);
        assert_eq!(disk.crash(7), Err(Error::Io(IoError::Injected)));
        assert_eq!(disk.durable_bytes(), before.durable_bytes());
        assert_eq!(disk.pending_writes(), before.pending_writes());
        disk.clear_failure();

        disk.inject_failure(SimOperation::FileSize);
        assert_eq!(disk.file_size(), Err(Error::Io(IoError::Injected)));
        disk.clear_failure();

        disk.inject_failure(SimOperation::Truncate);
        assert_eq!(disk.truncate(1), Err(Error::Io(IoError::Injected)));
        assert_eq!(disk.durable_bytes(), before.durable_bytes());
        assert_eq!(disk.pending_writes(), before.pending_writes());
        disk.clear_failure();
        disk.sync().unwrap();
        assert_eq!(disk.durable_bytes(), b"aZc");
    }

    #[test]
    fn seeded_property_every_crash_is_a_legal_reordered_torn_subset() {
        let initial = b"wxyz";
        let operations = vec![
            PendingWrite::Write {
                offset: 1,
                bytes: vec![1, 2, 3],
            },
            PendingWrite::Truncate(3),
            PendingWrite::Write {
                offset: 4,
                bytes: vec![4, 5],
            },
            PendingWrite::Write {
                offset: 0,
                bytes: vec![6],
            },
        ];
        let legal_images = enumerate_crash_images(initial, &operations);

        let mut disk = SimDisk::from_bytes(initial);
        for operation in &operations {
            match operation {
                PendingWrite::Write { offset, bytes } => {
                    disk.write_at(*offset, bytes).unwrap();
                }
                PendingWrite::Truncate(len) => disk.truncate(*len).unwrap(),
            }
        }

        let mut distinct = Vec::new();
        for seed in 0..128u64 {
            let mut crashed = disk.clone();
            crashed.crash(seed).unwrap();
            assert!(
                legal_images
                    .iter()
                    .any(|image| image == crashed.durable_bytes()),
                "seed {seed} produced illegal image {:?}",
                crashed.durable_bytes()
            );
            assert!(crashed.pending_writes().is_empty());

            let mut replay = crashed.clone();
            replay.crash(seed.wrapping_add(1)).unwrap();
            assert_eq!(replay, crashed);
            if !distinct
                .iter()
                .any(|image| image == crashed.durable_bytes())
            {
                distinct.push(crashed.durable_bytes().to_vec());
            }
        }
        assert!(distinct.len() > 8, "crash seeds lacked useful diversity");
    }

    /// Exhaustively enumerate the small Lean crash relation used by the
    /// property above: subset in log order, arbitrary permutation, then an
    /// independent byte-prefix choice for every selected write.
    fn enumerate_crash_images(initial: &[u8], operations: &[PendingWrite]) -> Vec<Vec<u8>> {
        let mut images = Vec::new();
        for subset in 0usize..(1usize << operations.len()) {
            let mut selected = Vec::new();
            for (index, operation) in operations.iter().enumerate() {
                if subset & (1usize << index) != 0 {
                    selected.push(operation.clone());
                }
            }
            permute_and_tear(initial, &mut selected, 0, &mut images);
        }
        images
    }

    fn permute_and_tear(
        initial: &[u8],
        operations: &mut Vec<PendingWrite>,
        position: usize,
        images: &mut Vec<Vec<u8>>,
    ) {
        if position == operations.len() {
            tear_and_apply(operations, 0, initial.to_vec(), images);
            return;
        }
        for index in position..operations.len() {
            operations.swap(position, index);
            permute_and_tear(initial, operations, position + 1, images);
            operations.swap(position, index);
        }
    }

    fn tear_and_apply(
        operations: &[PendingWrite],
        position: usize,
        image: Vec<u8>,
        images: &mut Vec<Vec<u8>>,
    ) {
        if position == operations.len() {
            images.push(image);
            return;
        }

        match &operations[position] {
            PendingWrite::Write { offset, bytes } => {
                for persisted in 0..=bytes.len() {
                    let mut next = image.clone();
                    reference_write(&mut next, *offset as usize, &bytes[..persisted]);
                    tear_and_apply(operations, position + 1, next, images);
                }
            }
            PendingWrite::Truncate(len) => {
                let mut next = image;
                next.resize(*len as usize, 0);
                tear_and_apply(operations, position + 1, next, images);
            }
        }
    }

    fn reference_write(image: &mut Vec<u8>, offset: usize, bytes: &[u8]) {
        let end = offset + bytes.len();
        if image.len() < end {
            image.resize(end, 0);
        }
        image[offset..end].copy_from_slice(bytes);
    }
}
