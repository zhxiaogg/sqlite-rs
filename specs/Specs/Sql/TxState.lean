/-
  Human-owned formal specification of the SQLite3 connection transaction
  state machine (`Idle`, `ReadTx`, `AutoWriteTx`, `ExplicitWriteTx`, and
  statement-level rollback on DML error).

  Mirrors `crates/vsqlite-sql/src/tx.rs`.
  See `AGENTS.md` and `THREAT_MODEL.md` before modifying this file.
-/

namespace VSqlite.Specs.Sql

/-- Connection-level transaction lifecycle state. -/
inductive TxState where
  | idle
  | readTx
  | autoWriteTx
  | explicitWriteTx
  deriving DecidableEq, Repr

/-- Connection transaction state machine tracking committed/working write
    epochs and an optional statement-level rollback snapshot. -/
structure TxMachine where
  state : TxState
  committedEpoch : Nat
  workingEpoch : Nat
  stmtSnapshot : Option Nat
  deriving DecidableEq, Repr

/-- Initial transaction machine in the `idle` state at epoch 0. -/
def TxMachine.init : TxMachine :=
  { state := .idle
    committedEpoch := 0
    workingEpoch := 0
    stmtSnapshot := none }

/-- Returns `true` iff the connection is in an active write transaction
    (`autoWriteTx` or `explicitWriteTx`). -/
def TxMachine.canWrite (m : TxMachine) : Bool :=
  match m.state with
  | .autoWriteTx | .explicitWriteTx => true
  | .idle | .readTx => false

/-- Actions accepted by the connection transaction state machine. -/
inductive TxAction where
  | beginRead
  | endRead
  | beginAutoWrite
  | beginExplicitWrite
  | beginStmt
  | write
  | commitStmt
  | rollbackStmtOnError
  | commit
  | rollback
  deriving DecidableEq, Repr

/-- Total transition function for the connection transaction state machine.
    Returns `none` on illegal transitions (including writes outside an active
    write transaction). -/
def step (m : TxMachine) : TxAction → Option TxMachine
  | .beginRead =>
      match m.state with
      | .idle => some { m with state := .readTx }
      | _ => none
  | .endRead =>
      match m.state with
      | .readTx => some { m with state := .idle }
      | _ => none
  | .beginAutoWrite =>
      match m.state with
      | .idle =>
          some { m with state := .autoWriteTx, stmtSnapshot := some m.workingEpoch }
      | _ => none
  | .beginExplicitWrite =>
      match m.state with
      | .idle =>
          some { m with state := .explicitWriteTx, stmtSnapshot := none }
      | _ => none
  | .beginStmt =>
      if m.canWrite then
        match m.stmtSnapshot with
        | none => some { m with stmtSnapshot := some m.workingEpoch }
        | some _ => none
      else
        none
  | .write =>
      if m.canWrite then
        some { m with workingEpoch := m.workingEpoch + 1 }
      else
        none
  | .commitStmt =>
      match m.state with
      | .autoWriteTx =>
          some { m with
            state := .idle
            committedEpoch := m.workingEpoch
            stmtSnapshot := none }
      | .explicitWriteTx =>
          match m.stmtSnapshot with
          | some _ => some { m with stmtSnapshot := none }
          | none => none
      | _ => none
  | .rollbackStmtOnError =>
      match m.state with
      | .autoWriteTx =>
          some { m with
            state := .idle
            workingEpoch := m.committedEpoch
            stmtSnapshot := none }
      | .explicitWriteTx =>
          match m.stmtSnapshot with
          | some snap =>
              some { m with
                workingEpoch := snap
                stmtSnapshot := none }
          | none => none
      | _ => none
  | .commit =>
      match m.state with
      | .autoWriteTx | .explicitWriteTx =>
          some { m with
            state := .idle
            committedEpoch := m.workingEpoch
            stmtSnapshot := none }
      | _ => none
  | .rollback =>
      match m.state with
      | .readTx | .autoWriteTx | .explicitWriteTx =>
          some { m with
            state := .idle
            workingEpoch := m.committedEpoch
            stmtSnapshot := none }
      | .idle => none

/-- Well-formedness invariant preserved by every reachable `TxMachine`. -/
def TxInvariant (m : TxMachine) : Prop :=
  m.committedEpoch ≤ m.workingEpoch ∧
  ((m.state = .idle ∨ m.state = .readTx) →
    m.workingEpoch = m.committedEpoch ∧ m.stmtSnapshot = none) ∧
  (m.state = .autoWriteTx →
    m.stmtSnapshot = some m.committedEpoch) ∧
  (m.state = .explicitWriteTx →
    ∀ s, m.stmtSnapshot = some s → m.committedEpoch ≤ s ∧ s ≤ m.workingEpoch)

end VSqlite.Specs.Sql
