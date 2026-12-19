# Crash disk model and VFS boundary

`vsqlite-core::vfs::DiskFile` is the minimal synchronous positional-I/O interface
used by generic storage code. It does not use dynamic dispatch. `vsqlite-vfs`
provides two implementations outside the formal proof boundary:

- `SimDisk` keeps a durable byte image and a submission-ordered pending log.
  Reads see the logical image after applying that log. A successful `sync`
  applies every pending operation in order. `crash(seed)` shuffles the log,
  selects a subset, tears selected writes to arbitrary byte prefixes, applies
  selected truncations atomically, and discards the pending log. SplitMix64 makes
  the resulting crash schedule reproducible across platforms.
- `PosixFile` uses `pread`/`pwrite`, retries interrupted and short I/O, and uses
  `ftruncate` for exact file sizing. On macOS and iOS, `sync` calls
  `fcntl(F_FULLFSYNC)`; on other Unix systems it calls `fsync`.

The human-owned Lean specification (`specs/Specs/CrashDisk.lean`) defines
`stepWrite`, `stepSync`, `stepTruncate`, and the non-deterministic `CrashCut d d'`
relation. `CrashWitness` records the subset, independent write tearing, and
permutation constituting a crash. Both `stepSync` and a crash leave no pending
operations. Empty writes are no-ops, sparse non-empty writes zero-fill gaps, and
truncation shrinks or zero-fill extends like `ftruncate`.

Kernel-checked proofs establish:

1. `sync_establishes_barrier`: every crash immediately after a sync recovers the
   exact synced image.
2. `crash_idempotent`: any second crash after recovery leaves the image intact.
3. `write_after_sync_preserves_prefix`: an arbitrary crash cut of a post-sync
   write preserves a prefix that the write does not overlap. The non-overlap
   condition is explicit; an overlapping write cannot preserve arbitrary bytes.
4. `synced_durable_monotonic`: after arbitrary crashes, write-only pending logs
   preserve or increase the synced file length. Truncation is excluded because it
   can legitimately shrink a file; this is a length theorem, not a claim that
   overlapping writes preserve byte prefixes.

The specification allows all crash cuts, whereas `SimDisk.crash(seed)` samples
one deterministic schedule. Seeded tests compare sampled results against an
exhaustively enumerated small reference relation; this empirical correspondence
does not place the Rust adapter inside the Lean proof boundary.

The new specification files require line-by-line human review under `AGENTS.md`.
