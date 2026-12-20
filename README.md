# sqlite-rs (`vsqlite`)

A formally verified, SQLite3-file-format-compatible embedded storage engine written in **Rust** and verified in **Lean 4**.

## Architecture & Bounded Human Review Layout

This repository enforces a strict separation between **human-owned specifications/governance** and **implementation/proof artifacts** (see [`AGENTS.md`](AGENTS.md) and [`THREAT_MODEL.md`](THREAT_MODEL.md)):

| Path | Ownership | Purpose |
|---|---|---|
| `specs/` | **Human-owned** | Formal Lean 4 specifications, disk/crash models, and refinement theorems. |
| `THREAT_MODEL.md` | **Human-owned** | Explicit TCB, proof boundary, OS/hardware assumptions, and validation boundary. |
| `ci/audit.sh` | **Human-owned** | Anti-cheating verification audit script and receipt generator. |
| `crates/vsqlite-core/` | Verified core | `#![forbid(unsafe_code)]`, `#![no_std]`-friendly safe Rust core (Aeneas-compatible). |
| `proofs/` | Verified proofs | Lean 4 proofs discharging theorems stated in `specs/` (zero `sorry`/custom `axiom`). |
| `docs/` | Research & design | Technical feasibility study and architecture docs. |

## Quickstart

```bash
# Run Rust tests
cargo test --workspace

# Run Lean 4 build (requires elan / lake)
lake build

# Run full anti-cheating verification audit & emit Verification Receipt
./ci/audit.sh
```

## Try the `vsqlite` CLI (v0.4)

Build the playable CLI binary calling our verified `vsqlite-core` codecs, B-Tree cursors, WAL recovery/checkpoint, `Pager<PosixFile>`, and `vsqlite-sql` `Connection` & catalog loader:

```bash
cargo build --release -p vsqlite-cli
```

### Interactive SQL REPL & Batch Mode

```bash
# Start an interactive SQL REPL (creates demo.db if missing)
./target/release/vsqlite demo.db

# Execute multiple ';'-separated SQL statements in batch mode (shorthand or explicit `sql`)
./target/release/vsqlite demo.db -c "CREATE TABLE items (id INTEGER PRIMARY KEY, name TEXT); INSERT INTO items VALUES (1, 'alpha'); SELECT * FROM items;"
./target/release/vsqlite sql demo.db --mode csv --headers on -c "SELECT id, name FROM items ORDER BY id;"

# Pipe multi-line SQL and dot-commands (.tables, .schema, .mode, .headers, .help, .quit)
printf ".tables\n.mode list\nSELECT * FROM items;\n.quit\n" | ./target/release/vsqlite demo.db
```

### Storage Inspector & Codec Subcommands

Run inspector commands directly on any SQLite3 `.db` file (and optional sibling `.db-wal`):

```bash
# Decode the 100-byte database header (and validate <path.db>-wal if present)
./target/release/vsqlite inspect path/to/sample.db

# Run verified WAL crash recovery and inspect mx_frame, salts, and PageNo -> FrameNo mappings
./target/release/vsqlite recover path/to/sample.db

# Checkpoint committed WAL frames into .db, sync, and bump salt1 / checkpoint_seq
./target/release/vsqlite checkpoint path/to/sample.db --mode full

# Dump a 1-based page via Pager::open_and_recover (WAL-first when .db-wal exists)
./target/release/vsqlite page path/to/sample.db 1 --bytes 128

# List all tables, indexes, and views from sqlite_schema (WAL-first)
./target/release/vsqlite tables path/to/sample.db

# Scan rows from a table via verified scan_table + decode_record (WAL-first)
./target/release/vsqlite scan path/to/sample.db items --limit 10

# Point-lookup a single row by rowid via verified lookup_table (WAL-first)
./target/release/vsqlite get path/to/sample.db items 4

# Encode / decode canonical SQLite3 varints
./target/release/vsqlite varint encode 300
./target/release/vsqlite varint decode "82 2c"

# Decode a complete SQLite3 record payload (column types & values)
./target/release/vsqlite record decode "04 01 17 09 2a 68 65 6c 6c 6f"
```

## Documentation

- [`docs/verified-sqlite-research.md`](docs/verified-sqlite-research.md) — Technical feasibility study, toolchain evaluation, and phased roadmap.
- [`AGENTS.md`](AGENTS.md) — Rules for AI agents and human contributors, CI gates, and PR Verification Receipt format.
- [`THREAT_MODEL.md`](THREAT_MODEL.md) — Trusted Computing Base (TCB) and formal vs. empirical verification boundaries.
