# Formally Verified SQLite Rewrite: Technical Feasibility, Toolchain & Architecture Study

**Date:** December 2026  
**Scope:** Evaluating the technical opportunity, formal verification toolchains (**Lean 4** vs. **Coq/Rocq**, including **Aeneas**, **hax**, **Verus**, **Kani**, and Google's **Anneal**), implementation languages (**Rust** vs. **Anthropic's Rattle**), layer-by-layer verification ROI, and a phased roadmap for a formally verified, SQLite-compatible embedded database engine.

---

## Executive Summary

SQLite is the most widely deployed database engine in history and sets the gold standard for empirical software reliability through 100% MC/DC test coverage and millions of lines of test code. Yet empirical testing hits fundamental mathematical limits in three areas that matter most for embedded storage: **crash-consistency under arbitrary power loss and write reordering**, **memory safety and structural integrity when opening untrusted/corrupted `.db` files**, and **concurrent WAL/checkpoint state-machine invariants**.

Recent breakthroughs in **Rust-to-proof-assistant translation** (**Aeneas**, **hax**), **SMT-based Rust verification** (**Verus**), **AI/LLM-assisted theorem proving in Lean 4**, and **clean-room Rust SQLite rewrites** (**Turso**, formerly Limbo) make a formally verified SQLite-compatible storage engine technically viable for the first time outside pure academic prototypes.

**Key Findings & Recommendations:**
1. **Language Choice — Rust over Rattle (for now):** Anthropic's **Rattle** (`anthropics/rattle`, released Dec 2026) is a landmark research preview demonstrating end-to-end verification down to x86-64 machine code via its **AnTT** cubical proof assistant. However, Rattle is explicitly an **unmaintained, unaudited research preview**, restricted exclusively to **x86-64 Linux**, lacks `mmap`/`io_uring`, and **cannot produce verified libraries callable from foreign C code** (`proved = False` is required for foreign entry points). For a drop-in, cross-platform `libsqlite3` replacement, **Rust** is the only viable implementation language today.
2. **Proof Toolchain — Lean 4 (via Aeneas/hax) + Targeted Kani/Verus (with Google's Anneal as Future `unsafe` Upgrade Path):** While **Rocq (Coq)** still holds the deepest legacy systems-verification libraries (Iris, Perennial, FSCQ), **Lean 4** has decisive advantages in **AI/LLM-assisted proof synthesis**, modern proof ergonomics, and active Rust translation backends (**Aeneas** and **hax**). Google's **Anneal** (`google/anneal`, `0.2.0-alpha`, Dec 2026) pioneers a compelling alternative—capturing `rustc` MIR 1-to-1 into Lean 4 to verify both safe and `unsafe` Rust with an adversarial, AI-agent-resistant TCB—but currently only supports a pointer-free scalar Rust subset without returning calls. Therefore, **Aeneas/hax → Lean 4** + **Kani** (for `unsafe` FFI/codec boundaries) + **DST/SLT** remains the best stack for Phases 0–2, while **Anneal** is the premier Phase 2–3 upgrade path for verifying `unsafe` Rust storage primitives inside Lean 4 (and its agent-containment CI patterns should be adopted immediately).
3. **Highest-Leverage Verification Target:** Do **not** begin by formally verifying the SQL query planner or all ~180 VDBE opcodes. Verify the **"Storage Core"** first: **(1) Binary File/Page Codecs**, **(2) Crash-Safe Pager & WAL**, and **(3) B-Tree Storage Engine**. This represents ~25–35% of SQLite's codebase but eliminates >80% of catastrophic data-loss, corruption, and untrusted-input security risks.

---

## 1. Opportunity & Prior Art

### 1.1 Why a Formally Verified SQLite Rewrite Is Compelling

SQLite's reliability is legendary. Its core C library (~155K SLOC) is guarded by over **90+ million lines of test code** across multiple harnesses: TCL tests, **TH3** (proprietary harness achieving **100% Modified Condition/Decision Coverage [MC/DC]** on the C core), **SQL Logic Test (SLT)** (millions of differential SQL queries), **dbsqlfuzz**, and systematic OOM/I/O fault injection.

Despite this extraordinary engineering discipline, empirical testing and mathematical verification address fundamentally different classes of risk:

| Dimension | SQLite's Empirical Model (100% MC/DC + Fuzzing) | Formal Verification (Mathematical Proofs) |
|---|---|---|
| **Crash Consistency** | Injects I/O failures at simulated syscall boundaries, but cannot exhaustively explore arbitrary OS/disk write reordering, partial sector writes, and crashes *during* WAL recovery or checkpointing. | Proves **crash atomicity and durability** across *all* reachable disk states, arbitrary crash points, and non-deterministic write reorderings allowed by the disk model. |
| **Untrusted Database Files** | Fuzzing (`dbsqlfuzz`) finds many bugs, yet SQLite has historically suffered CVEs from maliciously crafted `.db` files (OOB reads/writes, integer overflows, freelist/overflow page cycles, overlapping B-tree cells). | Proves **total, panic-free, memory-safe parsing** and structural invariants over *all* possible byte arrays (`∀ b : ByteArray`). Corrupted files deterministically yield `Err(Corrupt)`. |
| **B-Tree Structural Invariants** | Tested on specific workloads; rare corner cases during cascading splits, merges, interior-page rebalancing, and freelist reclamation can violate invariants silently. | Proves **inductive invariants** (sorted keys, balanced height, no overlapping cells, acyclic overflow/freelist pointers) are preserved by *every* B-tree operation. |
| **Memory Safety & UB** | Written in C; relies on disciplined manual memory management, sanitizers, and static analysis. | Rust's borrow checker eliminates spatial/temporal memory bugs in safe code; formal verification proves absence of UB even across `unsafe` blocks or index arithmetic. |
| **Concurrency & WAL State** | Tested under stress harnesses; subtle interleavings between concurrent readers, writers, WAL-index (`-shm`) updates, and passive/restart checkpoints are hard to reproduce. | Proves **linearizability / serializability** and reader-isolation invariants across all legal thread interleavings. |

#### The Critical Caveat: The Specification Gap
Formal verification does **not** eliminate all bugs—it proves that an *implementation* refines a *formal specification*. If the specification misstates SQLite's on-disk format, OS `fsync` semantics, or SQL edge cases, a 100%-verified program will still behave incorrectly in the real world.

A timely real-world illustration occurred in December 2026: within 24 hours of Anthropic releasing its formally verified **Rattle** language, independent researchers identified three syntax bugs in Rattle's *formally verified parser* (`modulovalue.com`, Dec 2026). The parser was mathematically proved to match its formal grammar specification, but the specification itself diverged from what the authors intended. For a SQLite rewrite, this means **formal verification must be paired with differential testing against upstream C SQLite** (file-format round-tripping and SQL Logic Test) to validate the specification itself.

### 1.2 Relevant Prior Art

#### Clean-Room Rust SQLite Rewrites
- **Turso (formerly Limbo)** (`tursodatabase/turso`, ~25.6k★): The most prominent modern clean-room rewrite of SQLite in Rust. Designed for full SQLite file-format and SQL compatibility, featuring asynchronous I/O (`io_uring`), a clean Rust VDBE/B-tree/Pager architecture, and **Deterministic Simulation Testing (DST)** inspired by FoundationDB and TigerBeetle. Turso proves that a modern Rust SQLite rewrite is commercially desirable and architecturally feasible—and provides an important reference (or potential collaboration target for unverified upper layers like SQL parsing/planning).
- **libSQL / rusqlite**: `libSQL` is an open-contribution C fork of SQLite; `rusqlite` provides ergonomic Rust FFI bindings to C SQLite. Neither provides formal correctness proofs.

#### Formally Verified Storage & File Systems
- **FSCQ** (MIT, SOSP '15 — Coq/Rocq): Pioneered **Crash Hoare Logic (CHL)** to formally prove crash-safety of a POSIX-like file system with write-ahead logging. Extracted from Coq to Haskell and mounted via FUSE. Proved the feasibility of crash proofs, though extraction incurred substantial performance overhead.
- **DFSCQ** (MIT, SOSP '17 — Coq/Rocq): Extended FSCQ with a metadata-prefix specification to reason about asynchronous buffered writes (`fsync`/`fdatasync`) and deferred durability—directly relevant to SQLite's `PRAGMA synchronous = NORMAL | FULL`.
- **Perennial / GoJournal / GoTxn** (MIT & VMware, OSDI '19 / SOSP '21 — Coq/Rocq + Iris): Built a concurrent crash-safety separation logic on top of **Iris** in Coq, translating real **Go** storage code (via `Goose`) to verify a high-performance concurrent WAL (`GoJournal`) and transactional storage layer (`GoTxn`). **DaisyNFS** (OSDI '22) built a verified NFS server atop GoJournal.
- **VeriBetrKV** (VMware & UW, OSDI '20 — Dafny): A formally verified, crash-safe **Bε-tree** key-value store compiled to C++. Crucially demonstrated that a formally verified B-tree-family storage engine can achieve **production-competitive throughput** (comparable to RocksDB/BerkeleyDB) while proving crash consistency and functional refinement.
- **Microsoft Verified Storage / Capuchin / Multilog** (`microsoft/verified-storage`, SOSP '24 — **Verus** / Rust): Verified crash-safe persistent storage logs and KV primitives written directly in **Rust** and proved with **Verus** (SMT + linear ghost state). Demonstrated that Rust's ownership model dramatically simplifies verified systems storage.
- **IronFleet & IronKV** (Microsoft Research, SOSP '15 — Dafny): Verified distributed state-machine replication (Paxos) and a sharded key-value store, establishing the layered refinement proof methodology (abstract spec → protocol state machine → imperative implementation) widely used in verified systems today.

#### Formally Verified Database & SQL Efforts
- **Cosette** (UW — Coq/Rocq + Rosette) & **HoTTSQL** (POPL '17 — Coq/Rocq): Formalized SQL semantics (bag/set relational algebra) to prove SQL query equivalence and validate query rewrite rules.
- **SQLCert / DataCert** (Coq/Rocq): Formalized relational algebra, SQL compilation, and B-tree index lookups in Coq.
- **Emerging Lean 4 + SQLite Projects (2026)**: Early community experiments such as **Belay** (`vihren-dev/belay`, formal verification of SQLite migrations and queries in Lean 4) and **lqlite** (`Millillion/lqlite`, experimental SQLite semantics in Lean 4) show growing interest in combining Lean 4 with SQLite, though none yet provide a production-grade verified Rust storage engine.

---

## 2. Formal Verification Toolchain: Lean 4 vs. Coq (Rocq)

### 2.1 Lean 4 vs. Coq (Rocq)

Coq was officially renamed **The Rocq Prover** (`rocq-prover/rocq`). Both Lean 4 and Rocq are mature, dependent-type-theory interactive theorem provers (ITPs) with small, trusted proof-checking kernels. However, their ecosystems and trajectories diverge sharply for a 2026 systems-verification project:

| Criterion | **Lean 4** (`leanprover/lean4`) | **Rocq / Coq** (`rocq-prover/rocq`) |
|---|---|---|
| **Proof Ergonomics & DX** | Modern syntax, fast incremental LSP/VS Code experience, unified functional programming & metaprogramming language (tactics written in Lean itself). | Mature, stable, but steeper historical syntax; Ltac2 improves metaprogramming, though IDE/build ergonomics generally lag Lean 4. |
| **Built-in Automation** | Rapidly advancing: `omega` (linear arithmetic), `bv_decide` (bitvector SAT/bitblasting), `simp`, `aesop`, `grind` (congruence closure + SMT-like automation). | Battle-tested: `lia`/`nia`, `ring`, `auto`/`eauto`, `CoqHammer`, and the **Iris Proof Mode (IPM)** for separation logic. |
| **Systems Verification Ecosystem** | Growing fast (Aeneas, hax, x86 models, AWS Cedar formalization, cryptography). Lacks a mature equivalent to Iris/Perennial for fine-grained concurrent separation logic. | Unmatched historical depth: **CompCert** (verified C compiler), **VST**, **Iris**, **FSCQ**, **Perennial** (concurrent crash-safety logic). |
| **AI / LLM-Assisted Proving** | **Decisive leader.** Largest modern open proof corpus (Mathlib), cleanest tactic feedback loop, and primary target of frontier proving models/agents (DeepSeek-Prover, Goedel-Prover, LeanDojo, Pantograph, Claude/GPT Lean workflows). | Good LLM support, but noticeably weaker zero-shot/agentic proof synthesis than Lean 4 due to more fragmented tactic dialects (SSReflect, Ltac, Ltac2, Iris IPM). |
| **Rust Bridge Support** | First-class target of both **Aeneas** and **hax**. | Supported by **Aeneas** and **hax**, plus **CoqOfRust** (which translates Rust directly to Rocq, though with heavier monadic overhead). |

**Strategic Takeaway:**  
If your team already consists of Iris/Perennial experts and your #1 goal is proving lock-free concurrent WAL-index (`-shm`) shared-memory algorithms using concurrent separation logic, **Rocq + Perennial** has the deepest pre-built theory. However, for a greenfield 2026–2028 verified SQLite project where **AI/LLM-assisted proof engineering** is a primary force multiplier and the core is written in safe Rust translated to a functional model, **Lean 4** offers dramatically higher velocity and community momentum.

### 2.2 Rust-to-Proof Bridges & SMT-Based Verifiers

Writing a database directly in Rust and verifying it requires choosing how Rust semantics connect to mathematical proofs. There are two primary paradigms: **(A) Translation to an ITP (Lean 4 / Rocq)** and **(B) Direct SMT-based verification / model checking**.

| Tool | Paradigm | Target Backend | Handling of Rust Borrows & `unsafe` | Strengths | Limitations |
|---|---|---|---|---|---|
| **Aeneas** (`AeneasVerif/aeneas` + `Charon`) | Rust MIR → LLBC → Pure Functional Translation | **Lean 4**, Rocq, F*, HOL4 | Uses Rust's borrow checker to eliminate heap/aliasing via *backward functions*; safe Rust only (restricted `unsafe` via axiomatized primitives). | Produces clean, idiomatic pure functional code in Lean 4—no separation logic needed for safe Rust! Ideal for B-trees, codecs, and state machines. | Does not support arbitrary `unsafe`, raw pointer aliasing, interior mutability (`RefCell`/`Mutex`), or closures/async in full generality. |
| **hax** (`pereq-dev/hax`) | Rust HIR/MIR → High-Assurance Functional Extraction | **Lean 4** (also via Aeneas), F*, Rocq, ProVerif | Translates a large safe-Rust subset (traits, generics, loops, mutable refs) into functional models. | Battle-tested on production Rust crypto (e.g., ML-KEM/Kyber in `libcrux`); strong Lean 4 and F* workflows. | Similar safe-Rust subset limitations; not designed for raw-pointer systems code or lock-free concurrency. |
| **Verus** (`verus-lang/verus`) | Direct SMT Verification inside Rust (`rustc` fork/driver) | Z3 (SMT) | Supports **`unsafe`**, raw pointers, and concurrency via linear ghost permissions (`PointsTo`, tokenized state machines). | **Proven on real verified storage systems** (`microsoft/verified-storage`) and memory allocators. High automation; zero translation gap; full Rust performance. | SMT solver timeouts/instability ("butterfly effect") on complex nonlinear/inductive proofs; Z3 is in the TCB (no small proof kernel); less interactive than Lean 4 for deep math. |
| **Creusot** (`creusot-rs/creusot`) | Rust MIR → WhyML (Prophecy Variables) | Why3 → Z3 / CVC5 / Alt-Ergo | Uses prophecy variables to handle mutable borrows cleanly in safe Rust. | Very clean specification language (`pearlite`) for functional Rust data structures. | Less proven than Verus on low-level crash-consistent storage and `unsafe` systems code; SMT TCB. |
| **Kani** (`model-checking/kani`) | Bit-Precise Bounded Model Checking | CBMC (SAT/SMT) | Supports **almost all of Rust, including `unsafe` and FFI**. | Zero manual proof effort; catches subtle bit-level UB, integer overflows, and unsafe memory errors automatically. | **Bounded** (cannot prove properties for arbitrarily large B-trees or unbounded crash sequences). Best as a *complement*, not a replacement. |
| **Anneal** (`google/anneal`, `0.2.0-alpha`) | 1-to-1 `rustc` MIR Capture → Mechanized MIR Semantics & WP | **Lean 4** (standalone + external kernel replay) | Designed for **both safe & `unsafe` Rust** (grounded in `lean-miri`/`MiniRust`), though FFI/inline asm must be axiomatized. | Tiny, explicitly audited TCB (no complex Rust-to-functional translator); adversarial/AI-agent-resistant sandboxing & receipts. | **Early alpha (Stage 0):** default Profile v1 supports only pointer-free scalar Rust without returning calls; Profile v2 lacks pointer aliasing; `x86_64-linux` only; unaudited TCB. |

### 2.3 Deep Dive: Google's Anneal (`google/anneal`)

Released by Google (The Fuchsia Authors) in late November 2026 (`0.2.0-alpha`, ~4.7k★, actively developed under `BSD-2-Clause OR Apache-2.0 OR MIT`), **Anneal** is a formal verifier for **safe and `unsafe` Rust** targeting **Lean 4**. It occupies a distinct architectural niche from both Aeneas/hax and Verus:

#### Architecture & Verification Approach
1. **Thin 1-to-1 `rustc` MIR Capture (Minimal Translator TCB):** Unlike Aeneas/hax—which perform sophisticated borrow/region transformations in OCaml/Rust to emit a pure functional lambda calculus (placing that complex translation in the TCB)—Anneal uses a thin `rustc_driver` wrapper (`trusted/rustc-capture/`) to transcribe `rustc`'s `Runtime(PostCleanup)` MIR 1-to-1 into Lean 4 data types (`Mir.lean`) with **zero semantic normalization in Rust**.
2. **Mechanized MIR Semantics Anchored to `lean-miri` & `MiniRust`:** Rather than trusting an unvalidated semantics, Anneal proves kernel-checked refinement and fault-equivalence theorems in blocking CI showing its Lean 4 MIR semantics soundly abstracts a pinned `lean-miri` reference model, alongside correspondence proofs anchored to `MiniRust` and differential testing against `rustc` (`-O0`/`-O2`) and Miri (Tree Borrows). Specifications currently live out-of-line in Lean 4 modules (with an untrusted Rust-syntax lowering helper `tools/anneal-spec/`); inline Rust contracts are roadmap work.
3. **Adversarial & AI-Agent-Resistant Trust Model:** Anneal explicitly assumes that Rust code, specifications, and Lean 4 proofs may be written by **untrusted humans or reward-hacking AI coding agents** trying to make `cargo anneal verify` exit `0` dishonestly. To defend against this, it:
   - Sandboxes Lean elaboration on Linux (`bwrap` or Landlock+seccomp via `ExecSeal`).
   - Enforces default-deny syntactic pre-flight checks banning `sorry`, custom `axiom`, `native_decide`, `@[implemented_by]`, and `@[extern]`.
   - Replays proofs through Lean's standalone kernel (and supports independent external kernels `nanoda` and `con-ron`), emitting a cryptographically bound **verification receipt** and **TCB audit log**.
   - Runs continuous agent-driven red-teaming and mutation testing against its own `trusted/` guards.

#### Current Maturity, Supported Rust Subset & Limitations (`0.2.0-alpha`, Stage 0)
- **Very Narrow Rust Subset Today:**
  - **Profile v1 (default, universally bridged to `lean-miri`):** Supports only a **pointer-free scalar subset of Rust without returning function calls** on `x86_64-unknown-linux-gnu`, for single library/binary crates with no required normal or build dependencies.
  - **Profile v2 (experimental, not yet universally bridged):** Adds borrowed slices, arrays, and raw pointers, **without a pointer aliasing model**.
  - **Not yet ready for general systems crates:** Lacks full support for heap collections (`Vec`/`Box`), complex mutable borrows, pointer aliasing / Tree Borrows in full generality, multi-crate dependency graphs, and non-Linux targets.
- **TCB & Audit Status:** Explicitly labeled *"alpha quality software in rapid development"* and *"not yet a trustworthy oracle for program correctness"* (its TCB has not yet completed an independent audit). Because Anneal verifies `rustc` MIR rather than machine bytes, `rustc`/LLVM (and `build.rs`/proc-macros running outside the Lean sandbox) remain in the TCB, and code outside the Rust Abstract Machine (`extern "C"` FFI, inline assembly) must be axiomatized.

#### Head-to-Head Evaluation for SQLite's Storage Core

| SQLite Layer | **Aeneas/hax → Lean 4** | **Google Anneal (`0.2.0-alpha` → Lean 4)** | **Verus (SMT / Z3)** | **Kani (BMC)** | **Anthropic Rattle (AnTT)** |
|---|---|---|---|---|---|
| **Binary Codecs** (varints, headers, WAL checksums) | **Ready now.** Full slices, structs, loops, pure Lean 4 round-trip proofs. | **Experimental fit for scalar helpers only** (varints/checksums in Profile v1/v2); lacks full crate/slice ergonomics today. | **Ready now.** Fast SMT automation for bit-level & slice codecs. | **Ready now.** Ideal automated complement for bit-level UB checks. | **Feasible in isolation**, but x86-64 Linux only & unmaintained. |
| **Pager & WAL Crash Recovery** | **Ready now** (with safe arena-indexed Rust + Lean 4 crash model). | **Not feasible today** (requires multi-function calls, `Vec`/arenas, traits, and loops beyond Profile v1). | **Ready now** (proven on `microsoft/verified-storage`). | **Unsuitable** for unbounded crash/recovery sequences. | **Blocked** for real SQLite (`mmap`/`io_uring` missing; syscall-only IO model). |
| **B-Tree Storage Engine** | **Ready now** (arena-indexed safe Rust → clean functional Lean 4 proofs). | **Not feasible today** (needs slices, mutable borrows, aliasing/arenas, multi-function recursion). | **Ready now** (good for low-level pointer/page manipulation, though SMT timeouts risk on deep tree induction). | **Bounded only** (good for small-page sanity checks, not unbounded tree invariants). | **Impractical** (unmaintained research preview, no package ecosystem). |
| **`unsafe` FFI & WAL-Index (`-shm`) Boundaries** | **Not supported** (`unsafe` must be axiomatized). | **Strongest long-term Lean 4 path** for `unsafe` Rust page-buffer casts once Stage 2+ aliasing lands; `extern "C"` FFI still axiomatized. | **Best unbounded option today** for `unsafe` Rust pointers & concurrency (`PointsTo`). | **Best practical tool today** for `unsafe` C-ABI FFI shims. | **Blocked** (foreign-called C-ABI libraries require `proved = False`). |

**Bottom Line on Anneal:**  
Anneal solves two major long-term problems that Aeneas/hax cannot: **(1) verifying `unsafe` Rust directly in Lean 4** (with a much smaller translator TCB than Aeneas), and **(2) defending Lean 4 proof pipelines against reward-hacking AI agents**. However, at `0.2.0-alpha` (Stage 0), its supported Rust subset is far too restricted to verify SQLite's Pager, WAL, or B-Tree today. Crucially, because Anneal and Aeneas/hax both target **Rust + Lean 4**, investing in **Lean 4 specifications** today makes our architecture forward-compatible with Anneal as it matures through Stage 1 and Stage 2.

### 2.4 "Verify-in-Lean/Rocq and Extract" vs. "Write-in-Rust and Translate/Verify"

A fundamental architectural decision is whether to write the database in Lean 4 / Rocq and extract executable code (the FSCQ model), or write the database in Rust and verify it via translation/SMT:

1. **Verify-in-Lean/Rocq and Extract (Not Recommended for Production SQLite):**
   - *Pros:* Zero semantic gap between the verified program and the proof assistant's logic; no Rust-subset restrictions.
   - *Cons:*
     - **Memory layout & GC overhead:** Coq extraction targets OCaml/Haskell (garbage-collected, poor cache locality). Lean 4 compiles to C with reference counting (Perceus), which is faster than Haskell/OCaml but still lacks fine-grained control over pinned 4KB page-cache buffers, `mmap`, zero-copy byte-slice views, and deterministic low-latency memory usage.
     - **C-ABI Impedance Mismatch:** Exporting a reentrant, zero-runtime-overhead `libsqlite3.so` C API from a Lean/OCaml runtime is awkward and brittle for embedded hosts (C, Python, iOS, Android, Go).
     - **Ecosystem isolation:** Cannot leverage Rust's systems crates (`libc`, `io-uring`, `parking_lot`, `cargo` fuzzers/benchmarks).

2. **Write-in-Rust and Translate/Verify (Recommended):**
   - *Pros:* Native systems performance, deterministic memory layout (crucial for SQLite's page cache and slotted B-tree pages), trivial `cdylib`/`staticlib` C-ABI drop-in compatibility, cross-platform compilation (x86-64, ARM64, WASM, embedded), and seamless integration with Rust's testing/fuzzing ecosystem.
   - *Cons:* Must write the verified core in the supported subset of **Aeneas/hax** (safe, arena-indexed Rust) or **Verus**, and accept the Rust compiler (`rustc`/LLVM) and translator (`Charon`/Aeneas) in the Trusted Computing Base (TCB).

---

## 3. Implementation Language: Rust vs. Rattle (Anthropic's New Language)

### 3.1 What Is Anthropic's Rattle?

On **December 17–18, 2026**, Anthropic publicly released **Rattle** (`anthropics/rattle`, Apache-2.0) as a research preview. Primary-source inspection of the repository reveals a remarkably ambitious three-part artifact:

1. **Rattle (`rattle/`)**: A Rust-like, dependently-typed systems programming language. Functions carry `requires` and `ensures` contracts. Contracts are lifted into proof obligations over the compiler's MIR, and a **self-hosted, formally verified O3 backend** proves semantics preservation all the way down to **x86-64 Linux executable bytes**—even covering `unsafe` blocks and inline AVX-512 assembly.
2. **AnTT (`antt/`)**: A new proof assistant implementing **predicative Cartesian cubical type theory** (inspired by Cubical Agda and `cooltt`), packaged as a Rust library. AnTT was explicitly engineered for **agent-authored, large-scale verification**, featuring parallel declaration-level proof caching, opaque-by-default definitions (controlled unfolding), bidirectional tactics (`rw`, `simp`, `omega`) without mutable goal state, and a minimal rechecking kernel. Anthropic demonstrated AnTT checking a translation of nearly all of Lean's Mathlib (~230,000 theorems) in ~6 minutes on 16 cores.
3. **Formal x86-64 + Linux Model (`x86-model/`)**: An executable formal model of x86-64 processors and Linux processes (in both Lean and AnTT), complete enough to boot Linux 6.18 on 4 cores and run GCC, Python, nginx, Doom, and Lean itself.

Anthropic's demos include a **verified `zlib` decompressor** (~1.5x faster than unverified `libdeflate`, including verified AVX-512 assembly), a **verified ray tracer**, and a **verified expression compiler** with a one-line end-to-end x86 theorem.

### 3.2 Critical Limitations of Rattle for a SQLite Rewrite (As of Dec 2026)

Despite Rattle's extraordinary technical vision, its own documentation (`README.md`, `rattle/docs/GUIDE.md`, `rattle/docs/THREAT_MODEL.md`) exposes **showstopper limitations** for building a production SQLite replacement today:

1. **Unmaintained, Unaudited Research Preview:** The repository header explicitly states: *"Research preview. Not maintained and not accepting contributions."* and *"Rattle is not security audited, so it should not be used for deployment or verification of untrusted or malicious code."* Furthermore, AnTT's kernel and elaborator are brand new (*"no person has read the kernel line by line"*).
2. **x86-64 Linux Only:** Rattle exclusively targets **x86-64-v3 Linux (assuming Linux 6.18)**. SQLite's defining superpower is ubiquity across ARM64 (Apple Silicon, iOS, Android, AWS Graviton), Windows, macOS, WASM, and embedded targets.
3. **C-ABI / Foreign Entry-Point Blocker:** According to `rattle/docs/GUIDE.md`:
   - Calling a foreign C function takes its contract as an unverified axiom, and no end-to-end theorem covers the resulting executable.
   - Crucially: **"A program that foreign code calls into needs `proved = False`."**  
   This directly disqualifies Rattle for a verified `libsqlite3.so` / `.a` embeddable library called from C, Python, Go, Swift, or JavaScript hosts.
4. **Missing Storage & Systems Primitives:** `os::linux` lacks **`mmap`** (used for SQLite's WAL-index `-shm` and memory-mapped I/O) and **`io_uring`**. The language lacks `static mut`, `union`, `repr(packed)`, `repr(C)` on enums, procedural macros, build scripts, and a package manager.
5. **Threat Model & Storage Semantics Gaps:** Rattle's backend theorem allows a **stack overflow at any call** (meaning a stack overflow trivially satisfies any contract), and *"a contract about IO describes a program's system calls rather than what ends up on disk."* You still must build a full disk/crash-consistency model on top of syscalls. Bootstrapping the compiler from source also takes 4–6 hours (32 GiB RAM).

### 3.3 Head-to-Head Comparison: Rust vs. Rattle

| Dimension | **Rust** | **Rattle (Anthropic, Dec 2026)** |
|---|---|---|
| **Maturity & Maintenance** | Production-grade, massive industry backing, stable releases. | **Unmaintained research preview**, not accepting contributions, unaudited kernel. |
| **Target Platforms** | x86-64, ARM64, RISC-V, Windows, macOS, Linux, iOS, Android, WASM, `no_std`. | **x86-64-v3 Linux only.** |
| **C-ABI Drop-In (`libsqlite3`)** | **Native & seamless** (`extern "C"`, `cdylib`/`staticlib`, `#[repr(C)]`, `cbindgen`). | **Blocked for verified libraries** (foreign-called code requires `proved = False`; no `repr(C)` on enums). |
| **Systems Performance** | C/C++-class via LLVM; full `mmap`, `io_uring`, SIMD, zero-copy slices. | LLVM-O3-competitive verified backend (verified `zlib` beats `libdeflate`), but lacks `mmap`, `io_uring`, and full stdlib. |
| **Trusted Computing Base (TCB)** | Larger TCB: trusts `rustc`, LLVM, and proof translator (`Charon`/Aeneas) or Z3 (Verus). | **Dramatically smaller TCB** in principle (verified O3 backend down to x86 bytes), though frontend MIR lowering and unaudited AnTT kernel are currently trusted. |
| **Verification Ergonomics** | Mature options: **Aeneas/hax → Lean 4/Rocq**, **Verus** (SMT), **Kani** (BMC). Huge Lean 4 + Rust AI training corpus. | Native inline `requires`/`ensures` in **AnTT** with verified `unsafe` and fast parallel caching; designed for AI agents, but tiny external ecosystem. |
| **Build & Tooling** | Cargo, crates.io, `miri`, `cargo-fuzz`, `clippy`, debuggers/profilers. | Bazel-only, 4–6 hr bootstrap, no package manager, no DWARF line/unwind debug tables. |

**Verdict:**  
**Rust** is the clear, pragmatic choice for a verified SQLite rewrite. **Rattle** should be treated as a **strategic reference point and optional Phase-0 side experiment** (e.g., porting a standalone pure-compute SQLite page/record codec or B-tree kernel to Rattle as a research benchmark), while keeping the main project on Rust + Lean 4. If Anthropic or the open-source community later produces a maintained, multi-target, FFI-capable successor to Rattle, a cleanly architected Rust codebase will be straightforward to port because Rattle intentionally supports a Rust dialect.

---

## 4. SQLite Architecture & Verification ROI Breakdown

SQLite's architecture is cleanly layered, which is a massive gift for incremental formal verification:

```
┌──────────────────────────────────────────────────────────────────────┐
│  C API Surface (sqlite3_open, prepare, step, bind, finalize, ...)    │  ← Thin audited FFI + Kani
├──────────────────────────────────────────────────────────────────────┤
│  SQL Frontend: Tokenizer → Parser → AST → Query Planner / Optimizer  │  ← Differential Testing (SLT)
│                                                                      │    + Translation Validation
├──────────────────────────────────────────────────────────────────────┤
│  VDBE (Virtual Database Engine — Register-Based Bytecode VM)         │  ← Memory/Type Safety Proofs
├══════════════════════════════════════════════════════════════════════╡  ══ VERIFIED STORAGE CORE ══
│  B-Tree Storage Engine (Table/Index B+Trees, Slotted Pages,          │  ← Lean 4 Functional Refinement
│                         Overflow Chains, Freelist, Cursors)          │    & Invariant Proofs
├──────────────────────────────────────────────────────────────────────┤
│  Pager & WAL (Page Cache, Atomic Commit, Checkpointing, Recovery)    │  ← Lean 4 Crash-Consistency
│                                                                      │    & Durability Proofs
├──────────────────────────────────────────────────────────────────────┤
│  Binary Codec (SQLite3 Header, Page Layout, Varints, Serial Types)   │  ← Lean 4 Round-Trip & Total
│                                                                      │    Decoding + Kani
├──────────────────────────────────────────────────────────────────────┤
│  OS / VFS Layer (POSIX pread/pwrite/fsync, File Locking, Shm)        │  ← Formal Disk/Crash Model
└──────────────────────────────────────────────────────────────────────┘
```

### 4.1 Layer-by-Layer Feasibility, Difficulty & ROI Matrix

| SQLite Layer | Core Responsibilities | Key Properties to Verify | Verification Difficulty | Bug-Class Impact | Verification ROI | Recommended Verification Method |
|---|---|---|---|---|---|---|
| **1. Binary Format & Record Codec** | 100-byte DB header, varints (1–9 bytes), record serial types, B-tree page headers, WAL headers/frames. | Total panic-free decoding on arbitrary `&[u8]`; round-trip correctness (`decode(encode(x)) = Ok(x)`); zero OOB/overflow. | **Low–Medium** | **High** (eliminates malformed-DB CVEs & silent corruption). | **Very High** | **Aeneas/hax → Lean 4** + **Kani** bit-level checks + fuzzing vs. C SQLite. |
| **2. OS/VFS & Pager + WAL** | Page cache, rollback journal & WAL append, frame checksums, `fsync` barriers, crash recovery, checkpointing, reader snapshots. | **Crash atomicity** (all-or-nothing under arbitrary power loss & write reordering), **durability** after `fsync`, recovery idempotence, snapshot isolation. | **High** | **Critical** (catastrophic data loss & silent DB corruption). | **Highest** | **Lean 4 Crash Model** (inspired by DFSCQ/Perennial) via Aeneas/hax + **DST** power-loss simulation. |
| **3. B-Tree Storage Engine** | Table (`rowid`) & Index B-trees, slotted page allocation, cell splits/merges, balancing, overflow chains, freelist trunk/leaf pages, cursors. | Sorted keys, no overlapping cells, valid page pointers, acyclic overflow/freelist chains, **functional refinement** to abstract `Map<Key, Value>`. | **High** | **Critical** (core data-structure integrity & untrusted-DB safety). | **Very High** | **Aeneas/hax → Lean 4** (safe arena-indexed Rust) or **Verus** if raw-pointer zero-copy is required. |
| **4. VDBE (Bytecode VM)** | ~180 register-based opcodes executing compiled SQL programs, type affinity, collations, sorting, aggregates, transaction boundaries. | Memory/type safety, register bounds, determinism, transaction state-machine discipline (no writes outside active tx). | **Medium** (safety) / **Very High** (full SQL semantics) | **Medium** (wrong query results, rarely disk corruption). | **Medium** | Verify **VM safety & tx invariants**; leave full relational semantics to differential testing. |
| **5. SQL Parser & Query Planner** | SQL grammar, name resolution, cost-based join ordering, index selection, subquery flattening, query rewrites. | Planner equivalence (`eval(plan(q), db) = eval(q, db)`). | **Extreme** (research frontier for full SQLite SQL). | **Medium** (wrong query answers or slow plans; does not corrupt on-disk format). | **Low** (full proof) / **Medium** (translation validation) | **Do not verify full optimizer.** Use **SQL Logic Test (SLT)** differential testing + optional **Translation Validation** for critical rewrite passes. |
| **6. C API (`libsqlite3`)** | ~250+ C functions (`sqlite3_open_v2`, `prepare`, `step`, `bind_*`, `column_*`), error codes, opaque pointers, virtual tables, PRAGMAs. | Null-pointer safety, UTF-8/NUL-terminator handling, handle lifetime discipline, no panics crossing `extern "C"`. | **Low–Medium** | **High** (memory safety at FFI boundary). | **High** (for thin shim) | Thin `unsafe` Rust FFI shim verified with **Kani** + `miri` + C-ABI conformance suite. |

### 4.2 Identifying the Highest-Leverage Core to Verify First

The optimal strategy is to draw a strict verification boundary around the **Verified Storage Core**:
1. **Binary Page/Record/WAL Codec** (fast win, validates the Rust→Lean 4 pipeline immediately).
2. **Crash-Safe Pager & WAL** (proves the hardest property that testing cannot guarantee: power-loss atomicity and recovery).
3. **B-Tree Storage Engine** (proves structural invariants and key-value refinement over real SQLite3 on-disk pages).

By proving these three layers first, you obtain a **standalone, formally verified, SQLite3-file-format-compatible transactional KV / B-tree engine** that can already be benchmarked, fuzzed against upstream `sqlite3`, and embedded in high-assurance Rust/C applications—long before tackling SQL's sprawling 1,000-page surface area.

---

## 5. Recommended Architecture & Phased Roadmap

### 5.1 Concrete Architecture Recommendation

- **Implementation Language:** **Rust** (stable, `no_std`-compatible verified core crate `vsqlite-core`, wrapped by a thin `vsqlite-vfs` OS adapter and `vsqlite-capi` C-ABI `cdylib`/`staticlib`).
- **Primary Proof Assistant:** **Lean 4**, connected to Rust via **Aeneas** (with **hax** evaluated in Phase 0 as a secondary/complementary extractor).
- **Architectural Discipline for Clean Proofs:**
  - **Arena-Indexed Page Cache (Zero Raw Self-Referential Pointers):** Instead of C-style raw pointers into page buffers (which force separation logic), model the page cache in `vsqlite-core` as a safe, fixed-capacity `Vec<PageBuf>` indexed by `PageSlotId(usize)`. This keeps the entire Pager, WAL, and B-Tree in **Aeneas-compatible safe Rust**, allowing Lean 4 proofs to operate on clean functional state transitions without separation logic overhead.
  - **Explicit VFS Trait Boundary:** Abstract OS file I/O behind a minimal synchronous trait (`read_at`, `write_at`, `sync`, `file_size`, `truncate`) whose formal semantics in Lean 4 models a **buffered, reorderable disk with non-deterministic crash cuts** (following DFSCQ's metadata-prefix / buffered-write model).
  - **Hybrid Verification Belt-and-Suspenders:**
    - **Lean 4 (via Aeneas):** Unbounded mathematical proofs of codec round-trips, crash atomicity, WAL recovery, and B-tree refinement.
    - **Anneal-Style Agent-Resistant CI Guardrails (Adopt Immediately):** Because AI/LLM agents will assist in writing Lean 4 proofs, adopt Google Anneal's containment discipline in CI from Phase 0: strictly separate human-reviewed specification modules from untrusted proof modules, block `sorry`/`axiom`/`native_decide`/`@[implemented_by]`/`@[extern]` via pre-flight checks, and replay proofs through Lean's standalone kernel.
    - **Verus (Near-Term `unsafe` Escape Hatch) & Anneal (Phase 2–3 `unsafe` Upgrade Path):** If benchmarking reveals that safe arena-indexed Rust cannot meet latency targets for zero-copy page casts or concurrent WAL-index (`-shm`) coordination, use **Verus** in the near term—and track **Google's Anneal** as it reaches Stage 2+ (full slice/pointer aliasing) to eventually unify `unsafe` Rust verification directly inside **Lean 4** while reusing our existing Lean 4 specifications.
    - **Kani:** Automated bounded model checking for `unsafe` C-ABI boundaries and bit-twiddling hot paths.
    - **DST + Differential Testing (vs. C SQLite & SLT):** Mandatory continuous validation to eliminate the **Specification Gap**.

```
vsqlite-core (Safe Rust, Aeneas subset) ──[Charon/Aeneas]──▶ Lean 4 Specs & Proofs (AI-assisted)
       │                                                       • Disk/Crash Model & Atomicity
       ├── Codec (Header, Varint, Record, Page)                • WAL Recovery & Checkpointing
       ├── Pager & WAL State Machine                           • B-Tree Invariants & Map Refinement
       └── B-Tree Engine (Table & Index)
       │
vsqlite-sql (Rust) ────────────────────────────────────────▶ Differential Testing (SLT vs. C SQLite)
       ├── Parser / Planner (Reuse/adapt Turso or clean-room)  + VDBE Safety Invariants
       └── VDBE Bytecode VM
       │
vsqlite-capi (Thin unsafe Rust extern "C") ────────────────▶ Kani (BMC) + Miri + C Test Suite
```

### 5.2 Phased MVP Roadmap

#### Phase 0: Toolchain Spike & Codec Prototype (Months 1–2)
- **Deliverables:**
  - Minimal Rust crate implementing SQLite3 **varint encoding/decoding**, **100-byte DB header**, **WAL header/frame checksum**, and **record serial-type** codecs.
  - Working CI pipeline running **Rust → Charon → Aeneas → Lean 4** (benchmarking `hax` in parallel on the same crate to pick the smoothest Lean 4 backend), hardened with **Anneal-style proof-audit guardrails** (banning `sorry`/`axiom`/`native_decide`/`@[implemented_by]` and running standalone kernel replay). Optionally run a small side experiment with `cargo anneal` on a pure scalar varint/checksum helper to track Anneal's maturity toward Stage 1/Stage 2.
  - Lean 4 proofs of total panic-free decoding and encode/decode round-trip correctness.
  - Differential fuzzer (`cargo-fuzz`) comparing Rust codec outputs byte-for-byte against upstream C `libsqlite3`, plus Kani harnesses for bit-level edge cases.
- **Exit Criteria:** Automated CI builds Rust + checks Lean 4 proofs in <2 minutes; measured proof-to-code ratio (target: ≤3–5× with LLM proof assistance) and verified interop with real `.db` files generated by `sqlite3`.

#### Phase 1: Verified Crash-Safe Pager & WAL (Months 3–6)
- **Deliverables:**
  - Formal Lean 4 **Crash Disk Model**: models unflushed page cache writes, arbitrary write reordering between `fsync` calls, torn frames (detected via SQLite's cumulative WAL checksums), and crash cuts at any syscall.
  - Rust Pager & WAL implementation supporting `BEGIN`, `READ_PAGE`, `WRITE_PAGE`, `COMMIT` (WAL append + `fsync`), `ROLLBACK`, `RECOVER` (WAL replay after crash), and `CHECKPOINT` (passive/full transfer from WAL back to main `.db`).
  - Lean 4 **Crash Refinement Theorem**: proves that after any sequence of transactions and arbitrary crashes + recovery, the logical page array equals a valid prefix of committed transactions (atomic & durable).
  - **Deterministic Simulation Testing (DST)** harness simulating thousands of randomized power-loss schedules, confirming empirical alignment with the Lean 4 crash model.
- **Exit Criteria:** Verified crash-safe page store that reads and writes genuine SQLite3 `.db` + `.db-wal` files interoperable with upstream `sqlite3`.

#### Phase 2: Verified B-Tree Storage Engine (Months 6–11)
- **Deliverables:**
  - SQLite3-compatible **Table B+Tree** (`i64` rowid keys) and **Index B-Tree** (arbitrary record keys) in Aeneas-compatible Rust: slotted page allocation, cell defragmentation, interior/leaf splits, underflow merges/rebalancing, overflow page chains, and freelist trunk/leaf management.
  - Lean 4 proofs of:
    1. **Page-level structural invariants** (cell pointers in bounds, non-overlapping cell regions, valid freeblock chain).
    2. **Tree-level invariants** (sorted keys, balanced height, acyclic overflow & freelist chains, no leaked pages).
    3. **Functional refinement** (`lookup`, `insert`, `delete`, `scan` refine an abstract ordered finite map).
    4. **Untrusted-input safety** (malformed B-tree pages return `Err(Corrupt)` without panicking or looping infinitely).
  - Performance benchmarking against C SQLite and Turso on standard KV/OLTP workloads (point lookups, range scans, bulk inserts).
- **Exit Criteria:** Production-usable, formally verified transactional B-tree library (`vsqlite-storage`) with 100% SQLite3 file-format compatibility, competitive within ~1.2–1.5× of C SQLite on single-threaded storage benchmarks.

#### Phase 3: VDBE, SQL Frontend & C-ABI Drop-In Compatibility (Months 11–18+)
- **Deliverables:**
  - **SQL & VDBE Layer:** Either integrate/adapt **Turso's** Rust SQL parser, query planner, and VDBE atop `vsqlite-storage` (fastest path to SQL compatibility) or build a clean-room minimal SQL-92/SQLite subset for high-assurance embedded use cases.
  - Verify VDBE register/type safety and transaction state-machine invariants in Lean 4; apply **SQL Logic Test (SLT)** (millions of differential queries against C SQLite) to validate planner/VM correctness.
  - **C-ABI Drop-In (`libsqlite3`):** Implement the core `sqlite3_*` C API (`open_v2`, `close`, `prepare_v2`, `bind_*`, `step`, `column_*`, `finalize`, `exec`, `errmsg`) with Kani-verified FFI wrappers.
  - Target initial high-assurance deployments: untrusted-database ingestion (browsers, mobile apps, forensic/analytics pipelines), financial/ledger state machines, aerospace/automotive embedded storage, and safety-critical edge infrastructure.

---

## 6. Key Risks & Open Questions

1. **The Specification Gap (Highest Risk):** Proving conformance to an inaccurate formal spec of SQLite's file format or OS crash semantics yields a "verified" database that still fails in production. *Mitigation:* Continuous differential testing against C `sqlite3` (byte-level `.db` / `.db-wal` interop, SLT) and DST fault injection from Day 1.
2. **Aeneas/hax Subset Friction vs. Performance:** Safe, arena-indexed Rust avoids separation logic but can introduce extra bounds checks or copying compared to C SQLite's raw-pointer page manipulation. *Mitigation:* Benchmark early in Phase 1–2; rely on LLVM's bounds-check elimination and/or verify critical zero-copy hot paths with Verus/Kani if profiling shows real bottlenecks.
3. **Hardware & OS Durability Gap:** Real SSDs/NVMe drives and filesystems occasionally violate POSIX `fsync` guarantees (e.g., macOS `fsync` vs. `F_FULLFSYNC`, volatile drive write caches). *Mitigation:* Explicitly document hardware/OS assumptions in the Threat Model (just as FSCQ and Rattle do) and implement platform-specific sync barriers (`F_FULLFSYNC`, `O_DIRECT`/`FUA` options).
4. **Multi-Process Concurrency & WAL-Index (`-shm`):** SQLite supports multi-process concurrent readers via a memory-mapped shared WAL-index (`-shm`) and POSIX advisory locks (`fcntl`). Verifying cross-process shared-memory atomics is substantially harder than single-process concurrency. *Mitigation:* Scope Phase 1–2 to single-process multi-threaded (or single-writer / multi-reader in-process) access first; defer cross-process `-shm` compatibility to Phase 3.
5. **Proof Maintenance Burden:** Refactoring verified code can break thousands of lines of proofs. *Mitigation:* Enforce strict module abstraction barriers (abstract state machines between Codec ↔ Pager ↔ B-Tree) and invest in automated **LLM-assisted proof-repair workflows** in Lean 4 CI.
6. **Market & Adoption Positioning:** Because C SQLite is already remarkably reliable, "fewer bugs" alone is a hard sell for generic web apps. The clearest early adoption wedges are: **(a) safely opening untrusted SQLite files** without C memory-corruption CVEs, **(b) high-assurance / regulated embedded systems** (aviation, medical, defense, financial ledgers), and **(c) AI-agent-maintained infrastructure** where machine-checked Lean 4 proofs replace manual code review for storage-engine changes.
