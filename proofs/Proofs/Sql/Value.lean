/-
  Kernel-checked Lean 4 proofs for SQLite3 dynamic values, total storage-class
  comparison, and Kleene 3-valued logic (`Specs.Sql.Value`):
  - `compareValue_total_order : LawfulTotalOrder compareValue`
  - `and_or_not_3vl_sound : Kleene3VLSound`
-/
import Specs.Sql.Value
import Proofs.BTree.Key

namespace VSqlite.Proofs.Sql

open VSqlite.Specs.BTree
open VSqlite.Specs.Sql
open VSqlite.Proofs.BTree

/-- `compareValue` is a `LawfulTotalOrder` over all SQLite3 dynamic `SqlValue`s
    (`NULL < INT/REAL < TEXT < BLOB`, with IEEE-754 `NaN` ordered as `NULL` and
    exact integer/real cross-type numeric ordering). -/
theorem compareValue_total_order : LawfulTotalOrder compareValue :=
  lawful_of_map compareSemValue_lawful semSqlValue

/-- Kleene 3-valued logic (`triAnd`, `triOr`, `triNot`) satisfies all algebraic
    soundness laws: commutativity, associativity, identity, annihilation,
    idempotence, absorption, double negation, De Morgan's laws, and agreement
    with classical Boolean operations on `TriBool.ofBool`. -/
theorem and_or_not_3vl_sound : Kleene3VLSound := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b; cases a <;> cases b <;> rfl
  · intro a b; cases a <;> cases b <;> rfl
  · intro a b c; cases a <;> cases b <;> cases c <;> rfl
  · intro a b c; cases a <;> cases b <;> cases c <;> rfl
  · intro a; cases a <;> exact ⟨rfl, rfl⟩
  · intro a; cases a <;> exact ⟨rfl, rfl⟩
  · intro a; cases a <;> exact ⟨rfl, rfl⟩
  · intro a b; cases a <;> cases b <;> exact ⟨rfl, rfl⟩
  · intro a; cases a <;> rfl
  · intro a b; cases a <;> cases b <;> rfl
  · intro a b; cases a <;> cases b <;> rfl
  · intro p q; cases p <;> cases q <;> exact ⟨rfl, rfl, rfl⟩

end VSqlite.Proofs.Sql
