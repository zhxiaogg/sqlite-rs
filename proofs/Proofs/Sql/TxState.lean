/-
  Kernel-checked Lean 4 proofs for the SQLite3 connection transaction state
  machine (`Specs.Sql.TxState`):
  - `no_write_without_active_tx`
  - `rollback_restores_idle_or_snapshot`
  - `autocommit_error_rolls_back`
  - `init_invariant` and `step_preserves_invariant`
-/
import Specs.Sql.TxState

namespace VSqlite.Proofs.Sql

open VSqlite.Specs.Sql

/-- No B-tree write can succeed outside an active write transaction
    (`autoWriteTx` or `explicitWriteTx`). -/
theorem no_write_without_active_tx (m m' : TxMachine)
    (h : step m .write = some m') :
    (m.state = .autoWriteTx ∨ m.state = .explicitWriteTx) ∧
    m.canWrite = true := by
  unfold step at h
  cases hstate : m.state with
  | idle =>
      simp [TxMachine.canWrite, hstate] at h
  | readTx =>
      simp [TxMachine.canWrite, hstate] at h
  | autoWriteTx =>
      exact ⟨Or.inl rfl, by simp [TxMachine.canWrite, hstate]⟩
  | explicitWriteTx =>
      exact ⟨Or.inr rfl, by simp [TxMachine.canWrite, hstate]⟩

/-- Contrapositive form: writes are unconditionally rejected in `idle` and `readTx`. -/
theorem write_rejected_when_idle_or_read (m : TxMachine)
    (h : m.state = .idle ∨ m.state = .readTx) :
    step m .write = none := by
  rcases h with hs | hs <;> simp [step, TxMachine.canWrite, hs]

/-- Full transaction `rollback` always transitions to `idle`, restores
    `workingEpoch` to `committedEpoch`, and clears any statement snapshot. -/
theorem full_rollback_restores_idle (m m' : TxMachine)
    (h : step m .rollback = some m') :
    m'.state = .idle ∧
    m'.workingEpoch = m.committedEpoch ∧
    m'.committedEpoch = m.committedEpoch ∧
    m'.stmtSnapshot = none := by
  unfold step at h
  cases hstate : m.state with
  | idle => simp [hstate] at h
  | readTx | autoWriteTx | explicitWriteTx =>
      simp [hstate] at h
      cases h
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- Statement rollback on DML error either rolls back an autocommit write
    transaction to `idle` at `committedEpoch`, or restores an explicit write
    transaction to its active statement snapshot while remaining in
    `explicitWriteTx`. -/
theorem rollback_restores_idle_or_snapshot (m m' : TxMachine)
    (h : step m .rollbackStmtOnError = some m') :
    (m'.state = .idle ∧
      m'.workingEpoch = m.committedEpoch ∧
      m'.committedEpoch = m.committedEpoch ∧
      m'.stmtSnapshot = none) ∨
    (m.state = .explicitWriteTx ∧
      m'.state = .explicitWriteTx ∧
      ∃ snap, m.stmtSnapshot = some snap ∧
        m'.workingEpoch = snap ∧
        m'.committedEpoch = m.committedEpoch ∧
        m'.stmtSnapshot = none) := by
  unfold step at h
  cases hstate : m.state with
  | idle | readTx =>
      simp [hstate] at h
  | autoWriteTx =>
      simp [hstate] at h
      cases h
      exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  | explicitWriteTx =>
      simp [hstate] at h
      cases hsnap : m.stmtSnapshot with
      | none =>
          simp [hsnap] at h
      | some snap =>
          simp [hsnap] at h
          cases h
          exact Or.inr ⟨rfl, rfl, snap, rfl, rfl, rfl, rfl⟩

/-- An autocommit write transaction encountering a DML error rolls back
    completely to `idle`, discarding all uncommitted writes. -/
theorem autocommit_error_rolls_back (m m' : TxMachine)
    (hauto : m.state = .autoWriteTx)
    (hstep : step m .rollbackStmtOnError = some m') :
    m'.state = .idle ∧
    m'.workingEpoch = m.committedEpoch ∧
    m'.committedEpoch = m.committedEpoch ∧
    m'.stmtSnapshot = none := by
  unfold step at hstep
  simp [hauto] at hstep
  cases hstep
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The initial `TxMachine.init` satisfies `TxInvariant`. -/
theorem init_invariant : TxInvariant TxMachine.init := by
  refine ⟨Nat.le_refl 0, ?_, ?_, ?_⟩
  · intro _; exact ⟨rfl, rfl⟩
  · intro h; cases h
  · intro h; cases h

/-- Every valid transition preserves `TxInvariant`. -/
theorem step_preserves_invariant (m m' : TxMachine) (a : TxAction)
    (hinv : TxInvariant m) (hstep : step m a = some m') :
    TxInvariant m' := by
  rcases hinv with ⟨hle, hidle, hauto, hexpl⟩
  cases a with
  | beginRead =>
      unfold step at hstep
      cases hs : m.state <;> simp [hs] at hstep
      cases hstep
      have h0 := hidle (Or.inl hs)
      refine ⟨hle, ?_, ?_, ?_⟩
      · intro _; exact h0
      · intro h; cases h
      · intro h; cases h
  | endRead =>
      unfold step at hstep
      cases hs : m.state <;> simp [hs] at hstep
      cases hstep
      have h0 := hidle (Or.inr hs)
      refine ⟨hle, ?_, ?_, ?_⟩
      · intro _; exact h0
      · intro h; cases h
      · intro h; cases h
  | beginAutoWrite =>
      unfold step at hstep
      cases hs : m.state <;> simp [hs] at hstep
      cases hstep
      have ⟨hweq, _⟩ := hidle (Or.inl hs)
      refine ⟨hle, ?_, ?_, ?_⟩
      · intro h; rcases h with h | h <;> cases h
      · intro _; simp [hweq]
      · intro h; cases h
  | beginExplicitWrite =>
      unfold step at hstep
      cases hs : m.state <;> simp [hs] at hstep
      cases hstep
      refine ⟨hle, ?_, ?_, ?_⟩
      · intro h; rcases h with h | h <;> cases h
      · intro h; cases h
      · intro _ s hs'; cases hs'
  | beginStmt =>
      unfold step at hstep
      cases hs : m.state <;> simp [TxMachine.canWrite, hs] at hstep
      · cases hsnap : m.stmtSnapshot <;> simp [hsnap] at hstep
        have hbad := hauto hs
        rw [hsnap] at hbad; cases hbad
      · cases hsnap : m.stmtSnapshot <;> simp [hsnap] at hstep
        cases hstep
        refine ⟨hle, ?_, ?_, ?_⟩
        · intro h; rcases h with h | h <;> cases h
        · intro h; cases h
        · intro _ s hs'
          cases hs'
          exact ⟨hle, Nat.le_refl _⟩
  | write =>
      unfold step at hstep
      cases hs : m.state <;> simp [TxMachine.canWrite, hs] at hstep
      · cases hstep
        refine ⟨Nat.le_trans hle (Nat.le_succ _), ?_, ?_, ?_⟩
        · intro h; rcases h with h | h <;> cases h
        · intro _; exact hauto hs
        · intro h; cases h
      · cases hstep
        refine ⟨Nat.le_trans hle (Nat.le_succ _), ?_, ?_, ?_⟩
        · intro h; rcases h with h | h <;> cases h
        · intro h; cases h
        · intro _ s hs'
          have ⟨h1, h2⟩ := hexpl hs s hs'
          exact ⟨h1, Nat.le_trans h2 (Nat.le_succ _)⟩
  | commitStmt =>
      unfold step at hstep
      cases hs : m.state <;> simp [hs] at hstep
      · cases hstep
        refine ⟨Nat.le_refl _, ?_, ?_, ?_⟩
        · intro _; exact ⟨rfl, rfl⟩
        · intro h; cases h
        · intro h; cases h
      · cases hsnap : m.stmtSnapshot <;> simp [hsnap] at hstep
        cases hstep
        refine ⟨hle, ?_, ?_, ?_⟩
        · intro h; rcases h with h | h <;> cases h
        · intro h; cases h
        · intro _ s hs'; cases hs'
  | rollbackStmtOnError =>
      unfold step at hstep
      cases hs : m.state <;> simp [hs] at hstep
      · cases hstep
        refine ⟨Nat.le_refl _, ?_, ?_, ?_⟩
        · intro _; exact ⟨rfl, rfl⟩
        · intro h; cases h
        · intro h; cases h
      · cases hsnap : m.stmtSnapshot <;> simp [hsnap] at hstep
        cases hstep
        have ⟨h1, _⟩ := hexpl hs _ hsnap
        refine ⟨h1, ?_, ?_, ?_⟩
        · intro h; rcases h with h | h <;> cases h
        · intro h; cases h
        · intro _ s hs'; cases hs'
  | commit =>
      unfold step at hstep
      cases hs : m.state <;> simp [hs] at hstep
      · cases hstep
        refine ⟨Nat.le_refl _, ?_, ?_, ?_⟩
        · intro _; exact ⟨rfl, rfl⟩
        · intro h; cases h
        · intro h; cases h
      · cases hstep
        refine ⟨Nat.le_refl _, ?_, ?_, ?_⟩
        · intro _; exact ⟨rfl, rfl⟩
        · intro h; cases h
        · intro h; cases h
  | rollback =>
      unfold step at hstep
      cases hs : m.state <;> simp [hs] at hstep <;> cases hstep <;>
        refine ⟨Nat.le_refl _, ?_, ?_, ?_⟩
      all_goals
        first
        | (intro _; exact ⟨rfl, rfl⟩)
        | (intro h; cases h)

end VSqlite.Proofs.Sql
