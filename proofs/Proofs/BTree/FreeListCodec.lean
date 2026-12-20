/-
  Kernel-checked Lean 4 proofs for SQLite3 freelist trunk-page encode/decode
  round-trip and page-update frame lemmas (`Proofs.BTree.FreeListCodec`).
  Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/
import Specs.BTree.FreeList
import Proofs.BTree.OverflowBuild

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree

/-! ### Trunk Page Encode/Decode Round-Trip -/

theorem writeBeU32List_length (v : UInt32) : (writeBeU32List v).length = 4 := rfl

theorem encodeLeafIds_length (leaves : List Nat) :
    (encodeLeafIds leaves).length = 4 * leaves.length := by
  induction leaves with
  | nil => rfl
  | cons p rest ih =>
      simp only [encodeLeafIds, List.length_append, writeBeU32List_length, ih, List.length_cons]
      omega

theorem decodeLeafIds_length {bytes : List UInt8} {n : Nat} {leaves : List Nat}
    (h : decodeLeafIds bytes n = some leaves) :
    leaves.length = n := by
  induction n generalizing bytes leaves with
  | zero =>
      simp only [decodeLeafIds, Option.some.injEq] at h
      subst h; rfl
  | succ n' ih =>
      unfold decodeLeafIds at h
      cases hR : readBeU32List bytes with
      | none => rw [hR] at h; cases h
      | some v =>
          rw [hR] at h; dsimp only at h
          cases hD : decodeLeafIds (bytes.drop 4) n' with
          | none => rw [hD] at h; cases h
          | some rest =>
              rw [hD] at h; dsimp only at h
              cases h
              simp [ih hD]

theorem readTrunkPage_leaves_le_max {db : FreeListDb} {p nxt : Nat} {leaves : List Nat}
    (hRead : readTrunkPage db p = some (nxt, leaves)) :
    leaves.length ≤ freelistMaxLeaves db.usableSize := by
  unfold readTrunkPage at hRead
  split at hRead
  · cases hRead
  · cases hData : db.pageData p with
    | none => rw [hData] at hRead; cases hRead
    | some bytes =>
        rw [hData] at hRead; dsimp only at hRead
        split at hRead
        · cases hRead
        · cases hN : readBeU32List bytes with
          | none => simp only [hN] at hRead; cases hRead
          | some nextU32 =>
              cases hC : readBeU32List (bytes.drop 4) with
              | none => simp only [hN, hC] at hRead; cases hRead
              | some countU32 =>
                  simp only [hN, hC] at hRead
                  split at hRead
                  · cases hRead
                  · rename_i hLe
                    cases hD : decodeLeafIds (bytes.drop 8) countU32.toNat with
                    | none => rw [hD] at hRead; dsimp only at hRead; cases hRead
                    | some ls =>
                        rw [hD] at hRead; dsimp only at hRead
                        cases hRead
                        have hLen := decodeLeafIds_length hD
                        omega

theorem decodeLeafIds_encodeLeafIds (leaves : List Nat) (tail : List UInt8)
    (hBound : ∀ x, x ∈ leaves → x < UInt32.size) :
    decodeLeafIds (encodeLeafIds leaves ++ tail) leaves.length = some leaves := by
  induction leaves with
  | nil => rfl
  | cons p rest ih =>
      have hpLt : p < UInt32.size := hBound p (by simp)
      have hRestBound : ∀ x, x ∈ rest → x < UInt32.size :=
        fun x hx => hBound x (List.mem_cons_of_mem p hx)
      have hToNat : (UInt32.ofNat p).toNat = p := by
        simp [Nat.mod_eq_of_lt hpLt]
      simp only [encodeLeafIds, List.append_assoc, List.length_cons]
      unfold decodeLeafIds
      rw [readBeU32List_writeBeU32List]
      have hDrop : (writeBeU32List (UInt32.ofNat p) ++ (encodeLeafIds rest ++ tail)).drop 4 =
          encodeLeafIds rest ++ tail := by
        rw [List.drop_append_of_le_length (by rw [writeBeU32List_length]; exact Nat.le_refl 4)]
        simp [writeBeU32List_length]
      rw [hDrop, ih hRestBound]
      dsimp only
      rw [hToNat]

theorem encodeTrunkPage_length (usableSize nextTrunk : Nat) (leaves : List Nat)
    (hUsable : validUsableSize usableSize)
    (hLen : leaves.length ≤ freelistMaxLeaves usableSize) :
    (encodeTrunkPage usableSize nextTrunk leaves).length = usableSize := by
  unfold encodeTrunkPage freelistMaxLeaves freelistTrunkHeaderSize freelistEntrySize at *
  unfold validUsableSize minUsablePageSizeNat at hUsable
  simp only [List.length_append, writeBeU32List_length, encodeLeafIds_length, List.length_replicate]
  omega

theorem readTrunkPage_setPage_encodeTrunkPage
    (db : FreeListDb) (p nextTrunk : Nat) (leaves : List Nat)
    (hUsable : validUsableSize db.usableSize)
    (hNextLt : nextTrunk < UInt32.size)
    (hLen : leaves.length ≤ freelistMaxLeaves db.usableSize)
    (hLeavesLt : ∀ x, x ∈ leaves → x < UInt32.size) :
    readTrunkPage (db.setPage p (encodeTrunkPage db.usableSize nextTrunk leaves)) p =
      some (nextTrunk, leaves) := by
  have hUsableTrue : isValidUsableSize db.usableSize = true :=
    (isValidUsableSize_iff _).mpr hUsable
  have hEncLen := encodeTrunkPage_length db.usableSize nextTrunk leaves hUsable hLen
  have hCountLt : leaves.length < UInt32.size := by
    unfold freelistMaxLeaves freelistTrunkHeaderSize freelistEntrySize at hLen
    unfold validUsableSize maxPageSizeNat at hUsable
    change leaves.length < 4294967296
    omega
  have hNextNat : (UInt32.ofNat nextTrunk).toNat = nextTrunk := by
    simp [Nat.mod_eq_of_lt hNextLt]
  have hCountNat : (UInt32.ofNat leaves.length).toNat = leaves.length := by
    simp [Nat.mod_eq_of_lt hCountLt]
  have hRead0 :
      readBeU32List (encodeTrunkPage db.usableSize nextTrunk leaves) =
        some (UInt32.ofNat nextTrunk) := by
    unfold encodeTrunkPage
    simp only [List.append_assoc]
    exact readBeU32List_writeBeU32List _ _
  have hDrop4 :
      (encodeTrunkPage db.usableSize nextTrunk leaves).drop 4 =
        writeBeU32List (UInt32.ofNat leaves.length) ++
          (encodeLeafIds leaves ++
            List.replicate (db.usableSize -
              (writeBeU32List (UInt32.ofNat nextTrunk) ++
                writeBeU32List (UInt32.ofNat leaves.length) ++
                encodeLeafIds leaves).length) 0) := by
    unfold encodeTrunkPage
    simp only [List.append_assoc]
    rw [List.drop_append_of_le_length (by rw [writeBeU32List_length]; exact Nat.le_refl 4)]
    simp [writeBeU32List_length]
  have hRead4 :
      readBeU32List ((encodeTrunkPage db.usableSize nextTrunk leaves).drop 4) =
        some (UInt32.ofNat leaves.length) := by
    rw [hDrop4]
    exact readBeU32List_writeBeU32List _ _
  have hDrop8 :
      (encodeTrunkPage db.usableSize nextTrunk leaves).drop 8 =
        encodeLeafIds leaves ++
          List.replicate (db.usableSize -
            (writeBeU32List (UInt32.ofNat nextTrunk) ++
              writeBeU32List (UInt32.ofNat leaves.length) ++
              encodeLeafIds leaves).length) 0 := by
    have : (encodeTrunkPage db.usableSize nextTrunk leaves).drop 8 =
        ((encodeTrunkPage db.usableSize nextTrunk leaves).drop 4).drop 4 := by
      simp [List.drop_drop]
    rw [this, hDrop4]
    rw [List.drop_append_of_le_length (by rw [writeBeU32List_length]; exact Nat.le_refl 4)]
    simp [writeBeU32List_length]
  have hDec :
      decodeLeafIds ((encodeTrunkPage db.usableSize nextTrunk leaves).drop 8) leaves.length =
        some leaves := by
    rw [hDrop8]
    exact decodeLeafIds_encodeLeafIds leaves _ hLeavesLt
  unfold readTrunkPage FreeListDb.setPage
  simp only [hUsableTrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    hEncLen, Nat.lt_irrefl, hRead0, hRead4, hCountNat,
    show ¬ (leaves.length > freelistMaxLeaves db.usableSize) by omega,
    hDec, hNextNat]

/-! ### Frame Preservation Lemmas -/

theorem readTrunkPage_setPage_ne (db : FreeListDb) (p q : Nat) (bs : List UInt8)
    (hne : q ≠ p) :
    readTrunkPage (db.setPage p bs) q = readTrunkPage db q := by
  unfold readTrunkPage FreeListDb.setPage
  simp [beq_false_of_ne hne]

theorem trunkChainLinks_setPage_not_mem
    (db : FreeListDb) (first p : Nat) (trunks : List TrunkEntry) (bs : List UInt8)
    (hLinks : TrunkChainLinks db first trunks) (hNotMem : p ∉ flattenFreeList trunks) :
    TrunkChainLinks (db.setPage p bs) first trunks := by
  induction trunks generalizing first with
  | nil => exact hLinks
  | cons t rest ih =>
      rcases hLinks with ⟨rfl, ht1, ht2, hNxtLe, hRead, hRest⟩
      have hne : t.page ≠ p := fun hEq => hNotMem (by simp [flattenFreeList, hEq])
      have hNotRest : p ∉ flattenFreeList rest :=
        fun h => hNotMem (by simp [flattenFreeList, h])
      refine ⟨rfl, ht1, ht2, hNxtLe, ?_, ih t.nextTrunk hRest hNotRest⟩
      rw [readTrunkPage_setPage_ne db p t.page bs hne]
      exact hRead

/-! ### List `getLast?` / `dropLast` Helper -/

theorem getLast?_eq_some_iff_dropLast {xs : List Nat} {x : Nat}
    (h : xs.getLast? = some x) :
    xs = xs.dropLast ++ [x] := by
  induction xs with
  | nil => simp at h
  | cons a rest ih =>
      cases rest with
      | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at h
          subst h; simp
      | cons b rest' =>
          have hRest : (b :: rest').getLast? = some x := by
            simpa [List.getLast?_cons_cons] using h
          have hEq := ih hRest
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b rest'), List.cons_append]
          exact congrArg (a :: ·) hEq

end VSqlite.Proofs.BTree
