# Threat Model & Verification Boundaries

This document defines the **Trusted Computing Base (TCB)**, what is formally proved vs. empirically validated, the hardware/OS assumptions underlying our crash-consistency proofs, and how we defend the verification pipeline itself against human mistakes and reward-hacking AI agents.

---

## 1. Trusted Computing Base (TCB)

Any formal proof is only as trustworthy as the components we trust without proof. Our TCB consists of:

1. **Lean 4 Proof Kernel** (pinned via `lean-toolchain`): Trusted to enforce soundness of dependent type theory. All proofs must pass through the Lean 4 kernel without `sorry`, custom `axiom`, `native_decide`, `bv_decide`, other native-evaluation proof tactics, `@[implemented_by]`, or `@[extern]`. Every declaration in `VSqlite.Proofs.*` and `VSqlite.Specs.*` is audited transitively and may depend only on `propext`, `Classical.choice`, and `Quot.sound`. Dependencies such as `Lean.ofReduceBool`, `Lean.trustCompiler`, `sorryAx`, and custom/native axioms are outside the TCB and fail CI.
2. **Rust-to-Lean Translator (`Charon` + `Aeneas`, Phase 0.2+)**: Trusted to faithfully translate the safe Rust subset in `crates/vsqlite-core/` into pure functional Lean 4 definitions.
   - **Pinned versions:** Rust nightly `nightly-2026-11-25` (for `charon cargo`), Aeneas commit `ab0f2177190919e93e9ad19ede397c239ab229eb` (pinned in `lake-manifest.json`), Lean 4 `v4.36.0` (pinned in `lean-toolchain`).
   - **Scoped regeneration & freshness:** `proofs/Proofs/Generated/VsqliteCore.lean` is regenerated deterministically by `./ci/regen_aeneas.sh`, which passes explicit `--start-from` flags for the verified codec entrypoints (`vsqlite_core::varint::{decode_varint,encode_varint}`, `vsqlite_core::header::{decode_header,encode_header,is_valid_header,is_valid_page_size}`) so unrelated `#[derive(Debug, PartialEq)]` impls and VFS/IO glue are excluded and zero external `axiom` declarations are emitted. Freshness is verified with `./ci/regen_aeneas.sh --check` (zero diff required).
3. **Rust Compiler (`rustc`) & LLVM**: Trusted to compile `crates/vsqlite-core/` faithfully to target machine code (`aarch64`, `x86_64`, etc.).
4. **Human-Reviewed Specifications (`specs/`)**: Trusted to accurately capture SQLite3's on-disk format, crash-consistency semantics, and abstract key-value/B-tree behavior. Because specification bugs are not caught by theorem proving alone (the *Specification Gap*), `specs/` are cross-checked empirically against upstream C `sqlite3`.
5. **Audit Gate (`ci/audit.sh`)**: Trusted to reject proof-cheating constructs and unauthorized `unsafe` code in CI.
6. **OS Kernel, Filesystem & Hardware**: Trusted to honor the POSIX I/O and durability assumptions stated in Section 3.

---

## 2. Proof Boundary

### Inside the Formal Proof Boundary (`crates/vsqlite-core/` + `specs/` + `proofs/`)
Properties mathematically proved in Lean 4 over **all** inputs and reachable states:
- **Binary Codecs (Phase 0):** Total, panic-free, memory-safe decoding of arbitrary `&[u8]` inputs (`∀ b : ByteArray`, corrupted inputs yield `Err(...)`); encode/decode round-trip correctness for SQLite3 varints, 100-byte DB headers, WAL headers/frames, and record serial types.
- **Pager & WAL Crash Consistency (Phase 1):** All-or-nothing transaction atomicity, post-`fsync` durability, WAL checksum validation, and recovery idempotence across arbitrary crash cuts and legal write reorderings.
- **B-Tree Storage Engine (Phase 2):** Structural invariants (sorted keys, balanced height, non-overlapping slotted-page cells, acyclic overflow/freelist chains) and functional refinement to an abstract ordered map.

### Outside the Formal Proof Boundary
Components **not** proved in Lean 4 (addressed via bounded verification, isolation, and empirical testing):
- **Thin `unsafe` C-ABI FFI Shim (`crates/vsqlite-capi/`):** Audited `libsqlite3` drop-in C-ABI shim (`cdylib` + `staticlib` + `rlib`) strictly isolated **outside** `crates/vsqlite-core/` and `crates/vsqlite-sql/` (both of which retain `#![forbid(unsafe_code)]`). Every `extern "C"` entrypoint wraps Rust execution in `std::panic::catch_unwind`, routes pointer/length/index validation through pure-Rust guards verified with **Kani** bounded model checking (`#[cfg(kani)]` harnesses), and is verified for absence of UB and memory leaks under **Miri** plus end-to-end C conformance tests cross-checked against upstream `sqlite3`.
- **OS VFS Adapter (`crates/vsqlite-vfs/`):** Thin POSIX syscall wrapper (`pread`, `pwrite`, `fsync`, `fdatasync`, file locking) bridging the verified core to the host OS.
- **SQL Parser, Query Planner & Executor (`crates/vsqlite-sql/`):** Safe Rust (`#![forbid(unsafe_code)]`) validated via differential testing against upstream C `sqlite3` (SQL Logic Test / SLT) and fuzzing, rather than full Lean 4 equivalence proofs.
- **Non-functional properties:** Timing side channels, CPU/memory exhaustion (OOM), and stack overflow.

---

## 3. Hardware & OS Assumptions

Our crash-consistency model (inspired by DFSCQ and Perennial) assumes:
1. **Buffered, Reorderable Disk:** Unsynced writes (`pwrite`) may be reordered, partially persisted, or lost entirely upon power loss.
2. **Durability Barriers:** A completed `fsync`/`fdatasync` (and parent-directory `fsync` on file creation/rename) establishes a persistence barrier: all prior writes to that file descriptor are durable before subsequent writes become visible after a crash.
3. **Byte/Sector Integrity & Checksums:** Silent storage bit-rot is not prevented by proofs alone; WAL frame checksums detect torn/corrupted frames within the collision bounds of SQLite's checksum algorithm.
4. **No Adversarial Kernel/Hardware:** The OS kernel and CPU execute instructions faithfully without Byzantine memory corruption.

---

## 4. Empirical Validation Boundary (Closing the Specification Gap)

A 100%-proved implementation can still be wrong if `specs/` diverges from SQLite3's real-world behavior. To close the Specification Gap, formal proofs are paired with mandatory empirical validation:
1. **Differential Testing vs. Upstream C `sqlite3`:** Byte-for-byte file-format round-tripping (files created by `vsqlite` opened/verified by `sqlite3` `PRAGMA integrity_check`, and vice versa).
2. **Fuzzing (`cargo-fuzz`):** Differential fuzzing of binary codecs and B-tree page parsers against C `sqlite3` on malformed `.db` inputs.
3. **Deterministic Simulation Testing (DST):** Simulated power loss, write reordering, partial sector writes, and I/O fault injection against the Pager and WAL.
4. **Bounded Model Checking (`Kani`):** Bit-precise verification of integer arithmetic edge cases and future `unsafe` FFI boundaries.

---

## 5. Adversarial & AI-Agent Containment

Following Google Anneal's threat model, we treat proof-authoring agents as **untrusted** with respect to soundness:
- Agents may attempt to satisfy CI by inserting `sorry`, introducing custom `axiom`s, using `native_decide`, `bv_decide`, or other native-evaluation proof tactics, adding `@[implemented_by]`/`@[extern]`, adding `unsafe` Rust, or weakening theorem statements in `specs/`.
- **Mitigations:**
  1. `ci/audit.sh` mechanically scans all Lean 4 files in `specs/` and `proofs/` and fails on any forbidden construct.
  2. After `lake build`, `ci/check_axioms.lean` uses `Lean.collectAxioms` on every declaration in `VSqlite.Proofs.*` and `VSqlite.Specs.*`. The gate fails with offending declaration/axiom names unless all transitive dependencies are within the kernel-only whitelist: `propext`, `Classical.choice`, and `Quot.sound`. The audit summary, including the declaration count, is recorded in the Verification Receipt.
  3. `ci/audit.sh` verifies `#![forbid(unsafe_code)]` and bans `unsafe` in `crates/vsqlite-core/`.
  4. `specs/`, `THREAT_MODEL.md`, and `ci/` are **human-owned** and require explicit human review on every PR.
  5. Every PR must attach a **Verification Receipt** generated by `./ci/audit.sh`.
