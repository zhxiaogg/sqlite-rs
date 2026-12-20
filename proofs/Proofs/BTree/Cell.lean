/-
  Kernel-checked Lean 4 proofs for SQLite3 B-tree cell parsing (`Proofs.BTree.Cell`).
  Proves `PageKind` roundtrip, varint prefix determinism, and `parseCell` prefix determinism.
-/
import Specs.BTree.Cell

namespace VSqlite.Proofs.BTree

open VSqlite.Specs (Error specDecodeVarint specDecodeVarintAux)
open VSqlite.Specs.BTree

/-- `PageKind.fromByte (k.toByte) = .ok k` for all 4 SQLite3 B-tree page kinds. -/
theorem pageKind_fromByte_toByte (k : PageKind) :
    PageKind.fromByte k.toByte = .ok k := by
  cases k <;> rfl

/-- `readBeU32List` only inspects the first 4 bytes of its input list. -/
theorem readBeU32List_append_prefix (bs rest : List UInt8) (v : UInt32)
    (h : readBeU32List bs = some v) :
    4 ≤ bs.length ∧ readBeU32List (bs ++ rest) = some v := by
  match bs with
  | b0 :: b1 :: b2 :: b3 :: tail =>
      simp only [readBeU32List] at h ⊢
      exact ⟨by simp, h⟩
  | [] | [_] | [_, _] | [_, _, _] =>
      simp [readBeU32List] at h

/-- Helper for varint prefix determinism: if `specDecodeVarintAux idx acc bs = some (v, n)`,
    then `idx < n`, `n - idx ≤ bs.length`, and appending `rest` after `bs` yields the same result. -/
theorem specDecodeVarintAux_prefix :
    ∀ (idx : Nat) (acc : UInt64) (bs rest : List UInt8) (v : UInt64) (n : Nat),
      idx ≤ 8 →
      specDecodeVarintAux idx acc bs = some (v, n) →
      idx < n ∧ n - idx ≤ bs.length ∧
      specDecodeVarintAux idx acc (bs ++ rest) = some (v, n) := by
  intro idx acc bs rest v n hidx h
  induction bs generalizing idx acc with
  | nil =>
      simp [specDecodeVarintAux] at h
  | cons b tail ih =>
      by_cases h8 : idx = 8
      · subst h8
        simp only [specDecodeVarintAux, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨hv, hn⟩
        subst hv hn
        refine ⟨by omega, by simp, ?_⟩
        simp [specDecodeVarintAux]
      · have hlt : idx < 8 := by omega
        match idx, h8, hlt with
        | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _
        | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ =>
            simp only [specDecodeVarintAux] at h ⊢
            split at h
            · rename_i hlt_b
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨hv, hn⟩
              subst hv hn
              refine ⟨by omega, by simp, ?_⟩
              simp [specDecodeVarintAux, hlt_b]
            · rename_i hge_b
              have ih_res := ih _ _ (by omega) h
              rcases ih_res with ⟨h1, h2, h3⟩
              refine ⟨by omega, ?_, ?_⟩
              · simp only [List.length_cons]; omega
              · simp only [List.cons_append, specDecodeVarintAux, hge_b, ite_false]
                exact h3

/-- `specDecodeVarint` is prefix-determined: appending arbitrary bytes after a valid varint
    does not change the decoded value or consumed length. -/
theorem specDecodeVarint_prefix (bs rest : List UInt8) (v : UInt64) (n : Nat)
    (h : specDecodeVarint bs = some (v, n)) :
    0 < n ∧ n ≤ bs.length ∧ specDecodeVarint (bs ++ rest) = some (v, n) := by
  have haux := specDecodeVarintAux_prefix 0 0 bs rest v n (by omega) h
  simpa [specDecodeVarint] using haux

/-- Helper: `(a ++ b).drop k = a.drop k ++ b` when `k ≤ a.length`. -/
theorem list_drop_append_of_le {α : Type} (a b : List α) (k : Nat) (h : k ≤ a.length) :
    (a ++ b).drop k = a.drop k ++ b := by
  rw [List.drop_append_of_le_length h]

/-- Helper: `((a ++ b).drop k).take m = (a.drop k).take m` when `k + m ≤ a.length`. -/
theorem list_take_drop_append_of_le {α : Type} (a b : List α) (k m : Nat)
    (h : k + m ≤ a.length) :
    ((a ++ b).drop k).take m = (a.drop k).take m := by
  have hk : k ≤ a.length := by omega
  rw [List.drop_append_of_le_length hk]
  rw [List.take_append_of_le_length]
  simp only [List.length_drop]
  omega

/-- `parseCell` is prefix-determined: if `parseCell kind u bs = .ok (pc, len)`, then
    `parseCell kind u (bs ++ rest) = .ok (pc, len)` for any suffix `rest`. -/
theorem parseCell_append_prefix (kind : PageKind) (usableSize : Nat)
    (bs rest : List UInt8) (pc : ParsedCell) (len : Nat)
    (h : parseCell kind usableSize bs = .ok (pc, len)) :
    parseCell kind usableSize (bs ++ rest) = .ok (pc, len) := by
  unfold parseCell at h ⊢
  split at h
  · simp at h
  · rename_i hvalid
    simp only [hvalid]
    cases kind with
    | interiorTable =>
        simp only [] at h ⊢
        cases hr : readBeU32List bs with
        | none => simp [hr] at h
        | some lc =>
            simp only [hr] at h
            have ⟨hlen4, hr'⟩ := readBeU32List_append_prefix bs rest lc hr
            simp only [hr']
            rw [list_drop_append_of_le bs rest 4 hlen4]
            cases hv : specDecodeVarint (bs.drop 4) with
            | none => simp [hv] at h
            | some vr =>
                rcases vr with ⟨rowid, vLen⟩
                simp only [hv] at h
                have ⟨_, _, hv'⟩ := specDecodeVarint_prefix (bs.drop 4) rest rowid vLen hv
                simp only [hv']
                exact h
    | leafTable =>
        simp only [] at h ⊢
        cases hp : specDecodeVarint bs with
        | none => simp [hp] at h
        | some vp =>
            rcases vp with ⟨tp, pLen⟩
            simp only [hp] at h
            have ⟨_, hpLen, hp'⟩ := specDecodeVarint_prefix bs rest tp pLen hp
            simp only [hp']
            rw [list_drop_append_of_le bs rest pLen hpLen]
            cases hr : specDecodeVarint (bs.drop pLen) with
            | none => simp [hr] at h
            | some vr =>
                rcases vr with ⟨rowid, rLen⟩
                simp only [hr] at h
                have ⟨_, hrLen, hr'⟩ := specDecodeVarint_prefix (bs.drop pLen) rest rowid rLen hr
                simp only [hr']
                cases hi : inlinePayloadLen PageKind.leafTable usableSize tp with
                | none => simp [hi] at h
                | some il =>
                    rcases il with ⟨inlineLen, hasOv⟩
                    simp only [hi] at h ⊢
                    cases hasOv with
                    | true =>
                        simp only [ite_true] at h ⊢
                        split at h
                        · rename_i hle
                          have hle' : pLen + rLen + inlineLen + 4 ≤ (bs ++ rest).length := by
                            simp only [List.length_append]; omega
                          simp only [hle', ite_true]
                          rw [list_drop_append_of_le bs rest (pLen + rLen + inlineLen) (by omega)]
                          cases hov : readBeU32List (bs.drop (pLen + rLen + inlineLen)) with
                          | none => simp [hov] at h
                          | some ov =>
                              simp only [hov] at h
                              have ⟨_, hov'⟩ := readBeU32List_append_prefix _ rest ov hov
                              simp only [hov']
                              rw [list_take_drop_append_of_le bs rest (pLen + rLen) inlineLen (by omega)]
                              exact h
                        · simp at h
                    | false =>
                        simp only [Bool.false_eq_true, ite_false] at h ⊢
                        split at h
                        · rename_i hle
                          have hle' : pLen + rLen + inlineLen ≤ (bs ++ rest).length := by
                            simp only [List.length_append]; omega
                          simp only [hle', ite_true]
                          rw [list_take_drop_append_of_le bs rest (pLen + rLen) inlineLen (by omega)]
                          exact h
                        · simp at h
    | leafIndex =>
        simp only [] at h ⊢
        cases hp : specDecodeVarint bs with
        | none => simp [hp] at h
        | some vp =>
            rcases vp with ⟨tp, pLen⟩
            simp only [hp] at h
            have ⟨_, hpLen, hp'⟩ := specDecodeVarint_prefix bs rest tp pLen hp
            simp only [hp']
            cases hi : inlinePayloadLen PageKind.leafIndex usableSize tp with
            | none => simp [hi] at h
            | some il =>
                rcases il with ⟨inlineLen, hasOv⟩
                simp only [hi] at h ⊢
                cases hasOv with
                | true =>
                    simp only [ite_true] at h ⊢
                    split at h
                    · rename_i hle
                      have hle' : pLen + inlineLen + 4 ≤ (bs ++ rest).length := by
                        simp only [List.length_append]; omega
                      simp only [hle', ite_true]
                      rw [list_drop_append_of_le bs rest (pLen + inlineLen) (by omega)]
                      cases hov : readBeU32List (bs.drop (pLen + inlineLen)) with
                      | none => simp [hov] at h
                      | some ov =>
                          simp only [hov] at h
                          have ⟨_, hov'⟩ := readBeU32List_append_prefix _ rest ov hov
                          simp only [hov']
                          rw [list_take_drop_append_of_le bs rest pLen inlineLen (by omega)]
                          exact h
                    · simp at h
                | false =>
                    simp only [Bool.false_eq_true, ite_false] at h ⊢
                    split at h
                    · rename_i hle
                      have hle' : pLen + inlineLen ≤ (bs ++ rest).length := by
                        simp only [List.length_append]; omega
                      simp only [hle', ite_true]
                      rw [list_take_drop_append_of_le bs rest pLen inlineLen (by omega)]
                      exact h
                    · simp at h
    | interiorIndex =>
        simp only [] at h ⊢
        cases hr : readBeU32List bs with
        | none => simp [hr] at h
        | some lc =>
            simp only [hr] at h
            have ⟨hlen4, hr'⟩ := readBeU32List_append_prefix bs rest lc hr
            simp only [hr']
            rw [list_drop_append_of_le bs rest 4 hlen4]
            cases hp : specDecodeVarint (bs.drop 4) with
            | none => simp [hp] at h
            | some vp =>
                rcases vp with ⟨tp, pLen⟩
                simp only [hp] at h
                have ⟨_, hpLen, hp'⟩ := specDecodeVarint_prefix (bs.drop 4) rest tp pLen hp
                simp only [hp']
                cases hi : inlinePayloadLen PageKind.interiorIndex usableSize tp with
                | none => simp [hi] at h
                | some il =>
                    rcases il with ⟨inlineLen, hasOv⟩
                    simp only [hi] at h ⊢
                    cases hasOv with
                    | true =>
                        simp only [ite_true] at h ⊢
                        split at h
                        · rename_i hle
                          have hle' : 4 + pLen + inlineLen + 4 ≤ (bs ++ rest).length := by
                            simp only [List.length_append]; omega
                          simp only [hle', ite_true]
                          rw [list_drop_append_of_le bs rest (4 + pLen + inlineLen) (by omega)]
                          cases hov : readBeU32List (bs.drop (4 + pLen + inlineLen)) with
                          | none => simp [hov] at h
                          | some ov =>
                              simp only [hov] at h
                              have ⟨_, hov'⟩ := readBeU32List_append_prefix _ rest ov hov
                              simp only [hov']
                              rw [list_take_drop_append_of_le bs rest (4 + pLen) inlineLen (by omega)]
                              exact h
                        · simp at h
                    | false =>
                        simp only [Bool.false_eq_true, ite_false] at h ⊢
                        split at h
                        · rename_i hle
                          have hle' : 4 + pLen + inlineLen ≤ (bs ++ rest).length := by
                            simp only [List.length_append]; omega
                          simp only [hle', ite_true]
                          rw [list_take_drop_append_of_le bs rest (4 + pLen) inlineLen (by omega)]
                          exact h
                        · simp at h

/-- If `isValidCellBytes kind u cell = true`, then `parseCell kind u (cell ++ rest)`
    succeeds and consumes exactly `cell.length` bytes. -/
theorem parseCell_of_isValidCellBytes_append (kind : PageKind) (usableSize : Nat)
    (cell rest : List UInt8) (h : isValidCellBytes kind usableSize cell = true) :
    ∃ pc, parseCell kind usableSize (cell ++ rest) = .ok (pc, cell.length) := by
  unfold isValidCellBytes at h
  cases hp : parseCell kind usableSize cell with
  | error _ => simp [hp] at h
  | ok res =>
      rcases res with ⟨pc, len⟩
      simp only [hp, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨_, hlen⟩
      subst hlen
      exact ⟨pc, parseCell_append_prefix kind usableSize cell rest pc cell.length hp⟩

end VSqlite.Proofs.BTree
