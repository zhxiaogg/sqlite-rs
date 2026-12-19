/-
  Sanity proof module for Phase 0.1 CI verification.
  Imports human-owned definitions from `Specs.Core` and proves a baseline theorem
  with zero `sorry` or custom axioms.
-/
import Specs.Core

namespace VSqlite.Proofs

open VSqlite.Specs

theorem header_100_has_magic_length : hasMagicLength 100 := by
  unfold hasMagicLength sqliteHeaderMagicLen
  omega

end VSqlite.Proofs
