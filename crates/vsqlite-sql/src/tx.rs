//! Connection transaction state machine (`Idle`, `ReadTx`, `AutoWriteTx`,
//! `ExplicitWriteTx`, and statement rollback on DML error).
//!
//! Mirrors the formal Lean 4 specification in `specs/Specs/Sql/TxState.lean`
//! and enforces that no B-tree write can occur outside an active write
//! transaction (`AutoWriteTx` or `ExplicitWriteTx`).

use std::fmt;

/// Connection-level transaction lifecycle state.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TxState {
    /// No active transaction; connection is idle.
    Idle,
    /// Read-only transaction (no B-tree writes permitted).
    ReadTx,
    /// Implicit single-statement autocommit write transaction.
    AutoWriteTx,
    /// Explicit multi-statement write transaction (`BEGIN ... COMMIT/ROLLBACK`).
    ExplicitWriteTx,
}

/// Errors produced by illegal transaction state transitions or unauthorized writes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TxError {
    /// Attempted to mutate a B-tree outside an active write transaction.
    WriteOutsideActiveTx,
    /// Requested transition is invalid in the current [`TxState`].
    InvalidTransition {
        from: TxState,
        action: &'static str,
    },
    /// A statement savepoint is already active.
    StatementAlreadyActive,
    /// Attempted to commit or rollback a statement when no statement savepoint is active.
    NoActiveStatement,
}

impl fmt::Display for TxError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TxError::WriteOutsideActiveTx => {
                write!(f, "B-tree write attempted outside an active write transaction")
            }
            TxError::InvalidTransition { from, action } => {
                write!(f, "invalid transaction action '{action}' in state {from:?}")
            }
            TxError::StatementAlreadyActive => write!(f, "statement savepoint already active"),
            TxError::NoActiveStatement => write!(f, "no active statement savepoint"),
        }
    }
}

impl std::error::Error for TxError {}

/// Verified connection transaction state machine tracking committed/working
/// write epochs and statement-level rollback snapshots.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TxMachine {
    state: TxState,
    committed_epoch: u64,
    working_epoch: u64,
    stmt_snapshot: Option<u64>,
}

impl Default for TxMachine {
    fn default() -> Self {
        Self::new()
    }
}

impl TxMachine {
    /// Creates a new transaction state machine in `TxState::Idle`.
    pub const fn new() -> Self {
        Self {
            state: TxState::Idle,
            committed_epoch: 0,
            working_epoch: 0,
            stmt_snapshot: None,
        }
    }

    /// Returns the current [`TxState`].
    #[inline]
    pub const fn state(&self) -> TxState {
        self.state
    }

    /// Returns the last committed write epoch.
    #[inline]
    pub const fn committed_epoch(&self) -> u64 {
        self.committed_epoch
    }

    /// Returns the current working write epoch (equals `committed_epoch` when idle or read-only).
    #[inline]
    pub const fn working_epoch(&self) -> u64 {
        self.working_epoch
    }

    /// Returns the active statement rollback snapshot epoch, if any.
    #[inline]
    pub const fn stmt_snapshot(&self) -> Option<u64> {
        self.stmt_snapshot
    }

    /// Returns `true` iff the connection is in an active write transaction
    /// (`AutoWriteTx` or `ExplicitWriteTx`).
    #[inline]
    pub const fn can_write(&self) -> bool {
        matches!(self.state, TxState::AutoWriteTx | TxState::ExplicitWriteTx)
    }

    /// Transitions `Idle -> ReadTx`.
    pub fn begin_read(&mut self) -> Result<(), TxError> {
        match self.state {
            TxState::Idle => {
                self.state = TxState::ReadTx;
                Ok(())
            }
            from => Err(TxError::InvalidTransition {
                from,
                action: "begin_read",
            }),
        }
    }

    /// Transitions `ReadTx -> Idle`.
    pub fn end_read(&mut self) -> Result<(), TxError> {
        match self.state {
            TxState::ReadTx => {
                self.state = TxState::Idle;
                Ok(())
            }
            from => Err(TxError::InvalidTransition {
                from,
                action: "end_read",
            }),
        }
    }

    /// Transitions `Idle -> AutoWriteTx` and captures the initial statement snapshot.
    pub fn begin_autocommit_write(&mut self) -> Result<(), TxError> {
        match self.state {
            TxState::Idle => {
                self.state = TxState::AutoWriteTx;
                self.stmt_snapshot = Some(self.working_epoch);
                Ok(())
            }
            from => Err(TxError::InvalidTransition {
                from,
                action: "begin_autocommit_write",
            }),
        }
    }

    /// Transitions `Idle -> ExplicitWriteTx` (SQL `BEGIN`).
    pub fn begin_explicit_write(&mut self) -> Result<(), TxError> {
        match self.state {
            TxState::Idle => {
                self.state = TxState::ExplicitWriteTx;
                self.stmt_snapshot = None;
                Ok(())
            }
            from => Err(TxError::InvalidTransition {
                from,
                action: "begin_explicit_write",
            }),
        }
    }

    /// Begins a statement-level savepoint inside an active write transaction.
    pub fn begin_statement(&mut self) -> Result<(), TxError> {
        if !self.can_write() {
            return Err(TxError::InvalidTransition {
                from: self.state,
                action: "begin_statement",
            });
        }
        if self.stmt_snapshot.is_some() {
            return Err(TxError::StatementAlreadyActive);
        }
        self.stmt_snapshot = Some(self.working_epoch);
        Ok(())
    }

    /// Records a B-tree write mutation. Fails with [`TxError::WriteOutsideActiveTx`]
    /// unless the state machine is in `AutoWriteTx` or `ExplicitWriteTx`.
    pub fn record_write(&mut self) -> Result<u64, TxError> {
        if !self.can_write() {
            return Err(TxError::WriteOutsideActiveTx);
        }
        self.working_epoch = self.working_epoch.wrapping_add(1);
        Ok(self.working_epoch)
    }

    /// Commits the current statement savepoint.
    /// - In `AutoWriteTx`: commits the autocommit transaction and returns to `Idle`.
    /// - In `ExplicitWriteTx`: releases the statement snapshot while keeping the
    ///   explicit transaction open.
    pub fn commit_statement(&mut self) -> Result<(), TxError> {
        match self.state {
            TxState::AutoWriteTx => {
                self.committed_epoch = self.working_epoch;
                self.stmt_snapshot = None;
                self.state = TxState::Idle;
                Ok(())
            }
            TxState::ExplicitWriteTx => {
                if self.stmt_snapshot.is_none() {
                    return Err(TxError::NoActiveStatement);
                }
                self.stmt_snapshot = None;
                Ok(())
            }
            from => Err(TxError::InvalidTransition {
                from,
                action: "commit_statement",
            }),
        }
    }

    /// Rolls back the active statement upon a DML error:
    /// - In `AutoWriteTx`: aborts the entire autocommit write transaction,
    ///   restoring `working_epoch = committed_epoch` and transitioning to `Idle`.
    /// - In `ExplicitWriteTx`: restores `working_epoch` to the statement snapshot
    ///   (undoing only the failed statement) while remaining in `ExplicitWriteTx`.
    pub fn rollback_statement_on_error(&mut self) -> Result<(), TxError> {
        match self.state {
            TxState::AutoWriteTx => {
                self.working_epoch = self.committed_epoch;
                self.stmt_snapshot = None;
                self.state = TxState::Idle;
                Ok(())
            }
            TxState::ExplicitWriteTx => {
                let snap = self.stmt_snapshot.ok_or(TxError::NoActiveStatement)?;
                self.working_epoch = snap;
                self.stmt_snapshot = None;
                Ok(())
            }
            from => Err(TxError::InvalidTransition {
                from,
                action: "rollback_statement_on_error",
            }),
        }
    }

    /// Commits an active write transaction (`AutoWriteTx` or `ExplicitWriteTx` -> `Idle`).
    pub fn commit(&mut self) -> Result<(), TxError> {
        match self.state {
            TxState::AutoWriteTx | TxState::ExplicitWriteTx => {
                self.committed_epoch = self.working_epoch;
                self.stmt_snapshot = None;
                self.state = TxState::Idle;
                Ok(())
            }
            from => Err(TxError::InvalidTransition {
                from,
                action: "commit",
            }),
        }
    }

    /// Rolls back an active transaction (`ReadTx`, `AutoWriteTx`, or
    /// `ExplicitWriteTx` -> `Idle`), restoring `working_epoch = committed_epoch`.
    pub fn rollback(&mut self) -> Result<(), TxError> {
        match self.state {
            TxState::ReadTx | TxState::AutoWriteTx | TxState::ExplicitWriteTx => {
                self.working_epoch = self.committed_epoch;
                self.stmt_snapshot = None;
                self.state = TxState::Idle;
                Ok(())
            }
            from => Err(TxError::InvalidTransition {
                from,
                action: "rollback",
            }),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn no_write_in_idle_or_read_tx() {
        let mut tx = TxMachine::new();
        assert!(!tx.can_write());
        assert_eq!(tx.record_write(), Err(TxError::WriteOutsideActiveTx));

        tx.begin_read().unwrap();
        assert!(!tx.can_write());
        assert_eq!(tx.record_write(), Err(TxError::WriteOutsideActiveTx));
        tx.end_read().unwrap();
        assert_eq!(tx.state(), TxState::Idle);
    }

    #[test]
    fn autocommit_error_rolls_back_to_idle() {
        let mut tx = TxMachine::new();
        tx.begin_autocommit_write().unwrap();
        assert_eq!(tx.record_write(), Ok(1));
        assert_eq!(tx.working_epoch(), 1);
        assert_eq!(tx.committed_epoch(), 0);

        tx.rollback_statement_on_error().unwrap();
        assert_eq!(tx.state(), TxState::Idle);
        assert_eq!(tx.working_epoch(), 0);
        assert_eq!(tx.committed_epoch(), 0);
    }

    #[test]
    fn explicit_tx_statement_rollback_preserves_prior_writes() {
        let mut tx = TxMachine::new();
        tx.begin_explicit_write().unwrap();

        tx.begin_statement().unwrap();
        assert_eq!(tx.record_write(), Ok(1));
        tx.commit_statement().unwrap();

        tx.begin_statement().unwrap();
        assert_eq!(tx.record_write(), Ok(2));
        assert_eq!(tx.record_write(), Ok(3));
        tx.rollback_statement_on_error().unwrap();

        assert_eq!(tx.state(), TxState::ExplicitWriteTx);
        assert_eq!(tx.working_epoch(), 1);
        assert_eq!(tx.committed_epoch(), 0);

        tx.commit().unwrap();
        assert_eq!(tx.state(), TxState::Idle);
        assert_eq!(tx.committed_epoch(), 1);
        assert_eq!(tx.working_epoch(), 1);
    }

    #[test]
    fn explicit_tx_full_rollback_restores_committed_epoch() {
        let mut tx = TxMachine::new();
        tx.begin_explicit_write().unwrap();
        tx.record_write().unwrap();
        tx.record_write().unwrap();
        tx.rollback().unwrap();
        assert_eq!(tx.state(), TxState::Idle);
        assert_eq!(tx.working_epoch(), 0);
        assert_eq!(tx.committed_epoch(), 0);
    }
}
