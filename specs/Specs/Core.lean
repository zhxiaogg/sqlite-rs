/-
  Human-owned core specification types for `vsqlite`.
  See `AGENTS.md` and `THREAT_MODEL.md` before modifying files under `specs/`.
-/

namespace VSqlite.Specs

/-- Core error inductive mirroring `vsqlite_core::Error`. -/
inductive Error where
  | unexpectedEof
  | corrupt
  | invalidHeader
  deriving DecidableEq, Repr

/-- Length of the SQLite3 magic header (`"SQLite format 3\0"`). -/
def sqliteHeaderMagicLen : Nat := 16

/-- Specification predicate: input has at least the 16-byte magic header prefix. -/
def hasMagicLength (len : Nat) : Prop :=
  sqliteHeaderMagicLen ≤ len

end VSqlite.Specs
