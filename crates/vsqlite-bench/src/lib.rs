//! Criterion microbenchmark crate for `vsqlite-core` and `vsqlite-vfs`.
//!
//! Kept as a dedicated workspace crate so `vsqlite-core` stays `#![no_std]`
//! and dependency-free. Run benchmarks with:
//!
//! ```text
//! cargo bench -p vsqlite-bench
//! ```
