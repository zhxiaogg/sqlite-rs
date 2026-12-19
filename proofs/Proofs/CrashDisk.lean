/-
  Crash-disk proofs, importing only the human-owned disk specification.
-/
import Specs.CrashDisk

namespace VSqlite.Proofs.CrashDisk

open VSqlite.Specs.CrashDisk

/-! ### Basic facts about zero-filled extension and buffered writes -/

@[simp] theorem length_extend (file : List Byte) (size : Nat) :
    (extend file size).length = max file.length size := by
  simp [extend]
  omega

@[simp] theorem extend_ge (file : List Byte) (size : Nat)
    (_h : file.length ≤ size) : extend file size = file ++ List.replicate (size - file.length) 0 := by
  rfl

@[simp] theorem extend_le (file : List Byte) (size : Nat)
    (h : size ≤ file.length) : extend file size = file := by
  simp [extend, Nat.sub_eq_zero_of_le h]

/-- Empty writes are true no-ops, regardless of their offset. -/
@[simp] theorem applyWrite_empty (file : List Byte) (offset : Nat) :
    applyWrite file offset [] = file := by
  rfl

@[simp] theorem length_applyWrite (file : List Byte) (offset : Nat) (bytes : List Byte) :
    (applyWrite file offset bytes).length =
      if bytes = [] then file.length else max file.length (offset + bytes.length) := by
  cases bytes with
  | nil => simp
  | cons byte bytes =>
      simp [applyWrite]
      omega

/-- A nonempty write has exactly the extent of its original file and byte range. -/
theorem length_applyWrite_of_ne_nil (file : List Byte) (offset : Nat) (bytes : List Byte)
    (hbytes : bytes ≠ []) :
    (applyWrite file offset bytes).length = max file.length (offset + bytes.length) := by
  rw [length_applyWrite]
  simp [hbytes]

/-- A write never extends beyond the original file and its byte range. -/
theorem applyWrite_length_le (file : List Byte) (offset : Nat) (bytes : List Byte) :
    (applyWrite file offset bytes).length ≤ max file.length (offset + bytes.length) := by
  rw [length_applyWrite]
  split <;> omega

/-- A write cannot reduce the durable file length. -/
theorem length_le_applyWrite (file : List Byte) (offset : Nat) (bytes : List Byte) :
    file.length ≤ (applyWrite file offset bytes).length := by
  rw [length_applyWrite]
  split <;> omega

/-- Persisting zero bytes of a torn write is also a true no-op. -/
@[simp] theorem applyTornWrite_zero (file : List Byte) (offset : Nat) (bytes : List Byte) :
    applyTornWrite file ⟨offset, bytes, 0⟩ = file := by
  simp [applyTornWrite]

/-- Truncation preserves an existing prefix and zero-fills any extension. -/
theorem applyOp_truncate (file : List Byte) (size : Nat) :
    applyOp file (Op.truncate size) =
      file.take size ++ List.replicate (size - file.length) 0 := by
  simp [applyOp, extend, List.take_append]

/-- Like `ftruncate`, truncation sets the file length to exactly `size`. -/
@[simp] theorem length_applyOp_truncate (file : List Byte) (size : Nat) :
    (applyOp file (Op.truncate size)).length = size := by
  rw [applyOp_truncate]
  simp
  omega

/-! ### Lemmas needed for a non-overlapping post-sync write -/

private theorem extend_after_bound (file : List Byte) (bound offset length : Nat)
    (hbound : bound ≤ file.length) (_houtside : bound ≤ offset) :
    (extend file (offset + length)).take bound = file.take bound := by
  unfold extend
  rw [List.take_append_of_le_length hbound]

private theorem take_applyWrite_of_outside (file : List Byte) (bound offset : Nat)
    (bytes : List Byte) (hbound : bound ≤ file.length) (houtside : bound ≤ offset) :
    (applyWrite file offset bytes).take bound = file.take bound := by
  cases bytes with
  | nil => rfl
  | cons byte bytes =>
      simp only [applyWrite]
      have hinner :
          bound ≤ (List.take offset (extend file (offset + (byte :: bytes).length))).length := by
        simp
        omega
      rw [List.take_append, List.take_append_of_le_length hinner]
      rw [List.take_take, Nat.min_eq_left houtside]
      rw [extend_after_bound file bound offset (byte :: bytes).length hbound houtside]
      have hzero : bound -
          (List.take offset (extend file (offset + (byte :: bytes).length)) ++ byte :: bytes).length = 0 := by
        simp
        omega
      rw [hzero]
      simp

/-! ### Exact and idempotent crash constructions -/

private theorem intact_tornList : ∀ ops : List Op,
    TornList ops (ops.map intactAction)
  | [] => .nil
  | op :: ops => by
      cases op with
      | write offset bytes => exact .cons (.write offset bytes bytes.length) (intact_tornList ops)
      | truncate size => exact .cons (.truncate size) (intact_tornList ops)

private theorem apply_intactAction (file : List Byte) (op : Op) :
    applyCrashAction file (intactAction op) = applyOp file op := by
  cases op <;> simp [applyCrashAction, intactAction, applyTornWrite, applyOp]

private theorem foldl_intactAction (file : List Byte) (ops : List Op) :
    (ops.map intactAction).foldl applyCrashAction file = ops.foldl applyOp file := by
  induction ops generalizing file with
  | nil => rfl
  | cons op ops ih => simp [apply_intactAction, ih]

/-- There is a crash that loses every pending operation. -/
def lostCut (disk : Disk) : CrashWitness disk where
  selected := []
  torn := []
  applied := []
  selected_sublist := List.nil_sublist _
  tearing := .nil
  reordered := .refl []

/-- `lostCut` proves that a crash need not persist any buffered operation. -/
@[simp] theorem recover_lostCut (disk : Disk) :
    recover disk (lostCut disk) = { durable := disk.durable, pending := [] } := by
  rfl

/--
There is a crash that persists every buffered operation without tearing.  This,
together with `lostCut`, shows that crash cuts are neither forced to lose work
nor forced to retain it.
-/
def fullCut (disk : Disk) : CrashWitness disk where
  selected := disk.pending
  torn := disk.pending.map intactAction
  applied := disk.pending.map intactAction
  selected_sublist := .refl _
  tearing := intact_tornList _
  reordered := .refl _

@[simp] theorem recover_fullCut (disk : Disk) : recover disk (fullCut disk) = stepSync disk := by
  simp only [recover, fullCut, stepSync]
  rw [foldl_intactAction]

private theorem recover_empty_pending (disk : Disk) (hpending : disk.pending = [])
    (cut : CrashWitness disk) : recover disk cut = { durable := disk.durable, pending := [] } := by
  have hsub := cut.selected_sublist
  rw [hpending] at hsub
  have hselected : cut.selected = [] := List.sublist_nil.mp hsub
  have htears := cut.tearing
  rw [hselected] at htears
  have htorn : cut.torn = [] := by
    generalize cut.torn = actions at htears
    cases htears with
    | nil => rfl
  have happ : cut.applied = [] := by
    apply List.Perm.eq_nil (cut.reordered.symm.trans _)
    rw [htorn]
  simp [recover, happ]

/--
A completed sync establishes an exact recovery barrier: every crash immediately
after it recovers precisely the synced durable image, with no pending work.
-/
theorem sync_establishes_barrier (disk : Disk) (cut : CrashWitness (stepSync disk)) :
    recover (stepSync disk) cut = stepSync disk := by
  exact recover_empty_pending (stepSync disk) rfl cut

/-- Any crash cut can be replayed as the empty cut after recovery. -/
def replayCut (disk : Disk) (cut : CrashWitness disk) : CrashWitness (recover disk cut) where
  selected := []
  torn := []
  applied := []
  selected_sublist := by simp [recover]
  tearing := .nil
  reordered := .refl []

@[simp] theorem recover_replayCut (disk : Disk) (cut : CrashWitness disk) :
    recover (recover disk cut) (replayCut disk cut) = recover disk cut := by
  rfl

/--
Recovery is idempotent: after the first crash has discarded pending work, every
second crash leaves the recovered disk unchanged.
-/
theorem crash_idempotent (disk : Disk) (cut : CrashWitness disk)
    (again : CrashWitness (recover disk cut)) :
    recover (recover disk cut) again = recover disk cut := by
  exact recover_empty_pending (recover disk cut) rfl again

/-! ### Preservation under a non-overlapping post-sync write -/

/--
A single post-sync write outside the first `bound` bytes preserves that synced
prefix, whether the write is dropped or any of its byte prefixes is persisted.
`bound ≤ (stepSync disk).durable.length` rules out a vacuous overlong-prefix claim;
`bound ≤ offset` is the explicit non-overlap assumption for the write and all
its torn prefixes.
-/
theorem write_after_sync_preserves_prefix (disk : Disk) (bound offset : Nat)
    (bytes : List Byte) (hbound : bound ≤ (stepSync disk).durable.length)
    (houtside : bound ≤ offset)
    (cut : CrashWitness (stepWrite (stepSync disk) offset bytes)) :
    (recover (stepWrite (stepSync disk) offset bytes) cut).durable.take bound =
      (stepSync disk).durable.take bound := by
  have hsub := cut.selected_sublist
  change cut.selected.Sublist [Op.write offset bytes] at hsub
  have hselected : cut.selected = [] ∨ cut.selected = [Op.write offset bytes] := by
    rw [List.sublist_cons_iff] at hsub
    rcases hsub with hsub | ⟨tail, heq, htail⟩
    · exact Or.inl (List.sublist_nil.mp hsub)
    · have hnil : tail = [] := List.sublist_nil.mp htail
      rw [hnil] at heq
      exact Or.inr heq
  rcases hselected with hselected | hselected
  · have htears := cut.tearing
    rw [hselected] at htears
    have htorn : cut.torn = [] := by
      generalize cut.torn = actions at htears
      cases htears with
      | nil => rfl
    have happ : cut.applied = [] := by
      apply List.Perm.eq_nil (cut.reordered.symm.trans _)
      rw [htorn]
    simp [recover, happ, stepWrite]
  · have htears := cut.tearing
    rw [hselected] at htears
    generalize htorn : cut.torn = actions at htears
    cases htears with
    | cons htear htail =>
        cases htear with
        | write _ _ persisted =>
            cases htail with
            | nil =>
                have haction : cut.torn = [Sum.inr (TornWrite.mk offset bytes persisted)] :=
                  htorn
                have hreordered := cut.reordered
                rw [haction] at hreordered
                have happ : cut.applied = [Sum.inr (TornWrite.mk offset bytes persisted)] :=
                  hreordered.symm.eq_singleton
                simp [recover, happ, stepWrite]
                exact take_applyWrite_of_outside _ bound offset _ hbound houtside

/-! ### Durable-length monotonicity for write-only pending logs -/

/-- A pending operation is a write, never a truncate. -/
def WriteOnly : Op → Prop
  | Op.write _ _ => True
  | Op.truncate _ => False

private theorem length_le_applyCrashAction_of_writeOnly (file : List Byte)
    (op : Op) (action : CrashAction) (hop : WriteOnly op) (htear : TearsTo op action) :
    file.length ≤ (applyCrashAction file action).length := by
  cases htear with
  | write offset bytes persisted => exact length_le_applyWrite _ _ _
  | truncate size => exact False.elim hop

private theorem length_le_foldl_crashActions (file : List Byte) (ops : List Op)
    (actions : List CrashAction) (hops : ∀ op, op ∈ ops → WriteOnly op)
    (htorn : TornList ops actions) :
    file.length ≤ (actions.foldl applyCrashAction file).length := by
  induction htorn generalizing file with
  | nil => exact Nat.le_refl _
  | cons htear htail ih =>
      rename_i op action ops actions
      simp only [List.foldl_cons]
      exact Nat.le_trans (length_le_applyCrashAction_of_writeOnly file op action (hops op (by simp)) htear)
        (ih _ (fun o ho => hops o (by simp [ho])))

private theorem tornList_perm {ops : List Op} {actions : List CrashAction}
    (htorn : TornList ops actions) {applied : List CrashAction} (hperm : actions.Perm applied) :
    ∃ ops', ops.Perm ops' ∧ TornList ops' applied := by
  induction hperm generalizing ops with
  | nil =>
      cases htorn with
      | nil => exact ⟨[], .refl _, .nil⟩
  | cons action htail ih =>
      cases htorn with
      | cons htear hrest =>
          obtain ⟨ops', hp, ht⟩ := ih hrest
          exact ⟨_ :: ops', .cons _ hp, .cons htear ht⟩
  | swap x y actions =>
      cases htorn with
      | cons hx hrest =>
          cases hrest with
          | cons hy htail => exact ⟨_, .swap _ _ _, .cons hy (.cons hx htail)⟩
  | trans hleft hright ihleft ihright =>
      obtain ⟨mid, hpmid, htmid⟩ := ihleft htorn
      obtain ⟨last, hplast, htlast⟩ := ihright htmid
      exact ⟨last, hpmid.trans hplast, htlast⟩

/--
After `stepSync disk`, buffer any write-only log `ops` with `withPending`.  Every
crash of that post-sync state preserves or increases the synced durable length,
including arbitrary dropping, reordering and byte-prefix tearing.  Truncation is
deliberately excluded: it can legitimately shrink a file, so unrestricted length
monotonicity would be false.  This is a length property, not byte-for-byte prefix
monotonicity for overlapping writes.
-/
theorem synced_durable_monotonic (disk : Disk) (ops : List Op)
    (hwrites : ∀ op, op ∈ ops → WriteOnly op)
    (cut : CrashWitness (withPending (stepSync disk) ops)) :
    (stepSync disk).durable.length ≤
      (recover (withPending (stepSync disk) ops) cut).durable.length := by
  have hselected : ∀ op, op ∈ cut.selected → WriteOnly op :=
    fun op hop => hwrites op (cut.selected_sublist.subset hop)
  obtain ⟨reorderedOps, hperm, htorn⟩ := tornList_perm cut.tearing cut.reordered
  exact length_le_foldl_crashActions (stepSync disk).durable reorderedOps cut.applied
    (fun op hop => hselected op (hperm.symm.subset hop)) htorn

end VSqlite.Proofs.CrashDisk
