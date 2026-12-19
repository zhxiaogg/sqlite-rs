/-
  Human-owned crash-disk specification for `vsqlite`.
  See `AGENTS.md` and `THREAT_MODEL.md` before modifying this file.

  A byte disk has durable contents and an ordered log of buffered operations.
  `sync` applies the whole log, in order, and clears it.  A crash instead applies
  an arbitrary subsequence of pending operations, reordered by a permutation.
  Every write selected by a crash may persist only a prefix of its bytes.
-/

namespace VSqlite.Specs.CrashDisk

abbrev Byte := UInt8

/-- A buffered write at byte offset `offset`, or a buffered truncation. -/
inductive Op where
  | write (offset : Nat) (bytes : List Byte)
  | truncate (size : Nat)
  deriving Repr

/-- One write selected by a crash, including its allowed torn-byte prefix. -/
structure TornWrite where
  offset : Nat
  bytes : List Byte
  persisted : Nat
  deriving Repr

/-- Disk state: `durable` is persistent data and `pending` is unsynced work. -/
structure Disk where
  durable : List Byte
  pending : List Op
  deriving Repr

/-- Zero-fill a short file through `size` bytes; never shrink a longer file. -/
def extend (file : List Byte) (size : Nat) : List Byte :=
  file ++ List.replicate (size - file.length) 0

/-- Buffer a write.  Its offset is fixed, but its extent is resolved at sync. -/
def stepWrite (disk : Disk) (offset : Nat) (bytes : List Byte) : Disk :=
  { disk with pending := disk.pending ++ [Op.write offset bytes] }

/-- Buffer truncation.  Like a write, it has no durable effect before sync. -/
def stepTruncate (disk : Disk) (size : Nat) : Disk :=
  { disk with pending := disk.pending ++ [Op.truncate size] }

/--
Apply a full buffered write, extending the file with zeroes as needed.
An empty write is a no-op: in particular, its offset does not extend the file.
-/
def applyWrite (file : List Byte) (offset : Nat) (bytes : List Byte) : List Byte :=
  match bytes with
  | [] => file
  | _ =>
    let base := extend file (offset + bytes.length)
    base.take offset ++ bytes ++ base.drop (offset + bytes.length)

/-- Apply one complete buffered operation in program-log order. -/
def applyOp (file : List Byte) : Op → List Byte
  | Op.write offset bytes => applyWrite file offset bytes
  | Op.truncate size => (extend file size).take size

/-- Complete and clear every buffered operation in program-log order. -/
def stepSync (disk : Disk) : Disk :=
  { durable := disk.pending.foldl applyOp disk.durable, pending := [] }

/-- Replace the buffered log without changing durable contents. -/
def withPending (disk : Disk) (pending : List Op) : Disk :=
  { disk with pending := pending }

/-- Apply the bytes of one possibly torn write. -/
def applyTornWrite (file : List Byte) (write : TornWrite) : List Byte :=
  applyWrite file write.offset (write.bytes.take write.persisted)

/-- A full write or truncate, or a torn write, ready to be applied by a crash. -/
def CrashAction := Op ⊕ TornWrite

/-- Apply a crash action to the current durable image. -/
def applyCrashAction (file : List Byte) : CrashAction → List Byte
  | Sum.inl op => applyOp file op
  | Sum.inr write => applyTornWrite file write

/--
Pointwise correspondence between a buffered operation and its crash action.
Writes can persist any byte prefix; `List.take` clamps an oversized `persisted`
to the submitted length.  Truncation is whole and atomic when chosen.
-/
inductive TearsTo : Op → CrashAction → Prop
  | write (offset : Nat) (bytes : List Byte) (persisted : Nat) :
      TearsTo (Op.write offset bytes) (Sum.inr ⟨offset, bytes, persisted⟩)
  | truncate (size : Nat) :
      TearsTo (Op.truncate size) (Sum.inl (Op.truncate size))

/-- Every action in one list tears exactly the operation at the same position. -/
inductive TornList : List Op → List CrashAction → Prop
  | nil : TornList [] []
  | cons {op : Op} {action : CrashAction} {ops : List Op} {actions : List CrashAction} :
      TearsTo op action → TornList ops actions → TornList (op :: ops) (action :: actions)

/-- Lift an operation to a crash action, choosing an untorn write. -/
def intactAction : Op → CrashAction
  | Op.write offset bytes => Sum.inr ⟨offset, bytes, bytes.length⟩
  | Op.truncate size => Sum.inl (Op.truncate size)

/--
Crash persistence choices.  `selected` is an arbitrary subset in subsequence
order, `applied` is an arbitrary permutation of the torn subset, and `torn`
matches each selected operation to its independently torn crash action.
-/
structure CrashWitness (disk : Disk) where
  selected : List Op
  torn : List CrashAction
  applied : List CrashAction
  selected_sublist : selected.Sublist disk.pending
  tearing : TornList selected torn
  reordered : torn.Perm applied

/-- Durable contents after applying a chosen crash witness; the pending log is lost. -/
def recover (disk : Disk) (cut : CrashWitness disk) : Disk :=
  { durable := cut.applied.foldl applyCrashAction disk.durable, pending := [] }


/-- Non-deterministic crash transition between disk states. -/
inductive CrashCut (disk : Disk) : Disk → Prop where
  | recover (cut : CrashWitness disk) :
      CrashCut disk (recover disk cut)

end VSqlite.Specs.CrashDisk
