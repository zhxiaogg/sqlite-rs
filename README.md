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

## Documentation

- [`docs/verified-sqlite-research.md`](docs/verified-sqlite-research.md) — Technical feasibility study, toolchain evaluation, and phased roadmap.
- [`AGENTS.md`](AGENTS.md) — Rules for AI agents and human contributors, CI gates, and PR Verification Receipt format.
- [`THREAT_MODEL.md`](THREAT_MODEL.md) — Trusted Computing Base (TCB) and formal vs. empirical verification boundaries.
