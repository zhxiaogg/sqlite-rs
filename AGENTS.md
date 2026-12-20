# AGENTS.md — Contributor & AI Agent Governance

This repository follows a **Bounded Human Review** model inspired by Google's Anneal and high-assurance formal verification workflows. Because AI coding and theorem-proving agents are expected to author significant portions of Rust code and Lean 4 proofs, the repository enforces mechanical, adversarial-resistant boundaries so human reviewers only need to audit a small, high-leverage surface area.

---

## 1. Directory Ownership & Review Boundaries

### Human-Owned (Strict Review Required)
Changes to the following paths **must be explicitly authored or line-by-line approved by a human maintainer**. AI agents must **never** weaken specifications, relax assumptions, or disable checks to make CI pass:
- `specs/` — Formal Lean 4 specifications, disk/crash models, and target theorem statements.
- `THREAT_MODEL.md` — Trusted Computing Base (TCB), proof boundaries, and hardware/OS assumptions.
- `ci/audit.sh` and `.github/workflows/` — Anti-cheating audit gates and CI enforcement.
- `AGENTS.md` — Governance rules.

### Agent-Writable (Mechanically Checked by CI)
- `crates/vsqlite-core/` — Verified storage core in safe Rust.
- `proofs/` — Lean 4 proof modules discharging the theorems stated in `specs/`.
- `docs/` — Architecture notes and design documentation.

---

## 2. Hard Coding & Proof Rules

### Rust (`crates/vsqlite-core/`)
1. **Zero `unsafe` code:** `crates/vsqlite-core/src/lib.rs` must retain `#![forbid(unsafe_code)]`, and no `unsafe` keyword may appear anywhere in `crates/vsqlite-core/`.
2. **`no_std`-friendly:** Keep `vsqlite-core` `#![no_std]`-compatible (using `core` and optional `alloc`) so it remains portable and cleanly translatable.
3. **Aeneas-compatible subset:** Write clean, arena-indexed safe Rust. Avoid raw pointers, interior mutability (`Cell`/`RefCell`/`Mutex`), self-referential structs, and unnecessary trait-object indirection in `vsqlite-core`.
4. **Total, panic-free decoding:** All binary format parsers over untrusted `&[u8]` inputs must return `Result<T, Error>` without panicking, overflowing, or indexing out of bounds.

### Lean 4 (`specs/` and `proofs/`)
1. **No proof cheating:** The following constructs are **strictly forbidden** in `specs/` and `proofs/` and are rejected by `ci/audit.sh`:
   - `sorry` (or `admit`)
   - Custom `axiom` declarations
   - `native_decide`, `bv_decide`, and other native-evaluation proof tactics (which can introduce compiler/reflection axioms rather than purely kernel-checked proof terms)
   - `@[implemented_by ...]`
   - `@[extern ...]`
2. **Spec/Proof separation:** `proofs/` imports `specs/` and proves the stated theorems. Do not duplicate or redefine weaker copies of spec types inside `proofs/` to circumvent a theorem.
3. **Kernel-checked proofs only:** All theorems must build cleanly with `lake build` under the pinned `lean-toolchain`. After the build, `ci/check_axioms.lean` audits every declaration in `VSqlite.Proofs.*` and `VSqlite.Specs.*`, including its transitive dependencies. The only permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`; `Lean.ofReduceBool`, `Lean.trustCompiler`, `sorryAx`, custom/native axioms, and every other non-standard dependency must fail the audit. The declaration and violation counts are included in the Verification Receipt.
4. **Modular Lean 4 file size:** Keep `.lean` files focused and modular — target **≤ 400–500 lines / ≤ 25 KB per file**. Split large specs or proof modules along logical boundaries so incremental `lake build` and bounded human review remain fast and manageable.

### Local Worktree Hygiene (Low-Disk & Fast Iteration)
- Share Rust build artifacts across worktrees by exporting `CARGO_TARGET_DIR=/Users/xiaoguang/work/repo/personal/sqlite-rs/target` for all `cargo` commands.
- When creating a git worktree on APFS (macOS), clone the Lean cache using copy-on-write instead of rebuilding from scratch:
  ```bash
  cp -cR /Users/xiaoguang/work/repo/personal/sqlite-rs/.lake <worktree>/.lake
  ```

---

## 3. Mandatory CI Gates

Every PR and commit must pass:
1. `cargo test --workspace`
2. `lake build` (Lean 4 type-checking and kernel verification of `Specs` and `Proofs`)
3. `./ci/audit.sh` (anti-cheating static audit + test execution + Verification Receipt generation)
4. *(Phase 0.2+)* Differential testing against upstream C `sqlite3` and reproducible Rust→Lean translation freshness (`./ci/regen_aeneas.sh --check`, pinned to Rust `nightly-2026-11-25`, Aeneas `ab0f2177190919e93e9ad19ede397c239ab229eb`, Lean `v4.36.0`; regenerate via `./ci/regen_aeneas.sh`).

---

## 4. Required PR Verification Receipt Format

Every pull request must include the output of `./ci/audit.sh` in its PR description using the following format:

```markdown
## Verification Receipt

- **Commit:** `<git-sha>`
- **Audit Script (`./ci/audit.sh`):** PASS
- **Forbidden Lean 4 Patterns (`specs/`, `proofs/`):** 0 violations (`sorry`, `axiom`, `native_decide`, `bv_decide`, `@[implemented_by]`, `@[extern]`)
- **Unsafe Rust Audit (`crates/vsqlite-core/`):** 0 violations (`#![forbid(unsafe_code)]` verified)
- **Rust Tests (`cargo test --workspace`):** PASS
- **Lean 4 Build (`lake build`):** PASS (`Lean v4.37.1`)
- **Lean 4 Axiom Audit:** `<N>` declarations checked, 0 non-standard axioms (only `propext`, `Classical.choice`, `Quot.sound` permitted)
- **Human-Owned Files Modified:** None / List of files (`specs/...`, `THREAT_MODEL.md`, etc.)
```

If any human-owned file (`specs/`, `THREAT_MODEL.md`, `ci/`) was modified, the PR must explicitly explain **why** the specification or governance change is sound and wait for human sign-off.
