//! Host and simulated filesystem implementations of [`vsqlite_core::vfs::DiskFile`].
//!
//! These adapters are outside the formal proof boundary. Their behavior is
//! checked with deterministic crash schedules and host filesystem tests.

pub mod sim;

#[cfg(unix)]
pub mod posix;

pub use sim::SimDisk;

#[cfg(unix)]
pub use posix::PosixFile;
