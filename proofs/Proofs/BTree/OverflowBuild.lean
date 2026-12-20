/-
  Kernel-checked Lean 4 proofs for overflow-chain construction and end-to-end
  build/validate/materialize round-trip (`Proofs.BTree.OverflowBuild`).
  Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/
import Specs.BTree.Overflow
import Proofs.BTree.OverflowValidate
import Proofs.WalCodec

namespace VSqlite.Proofs.BTree

open VSqlite.Specs (Error)
open VSqlite.Specs.BTree

/-! ### Big-Endian `UInt32` Round-Trip -/

theorem readBeU32List_writeBeU32List (v : UInt32) (tail : List UInt8) :
    readBeU32List (writeBeU32List v ++ tail) = some v := by
  simp only [writeBeU32List, List.cons_append, List.nil_append, readBeU32List]
  exact congrArg some (VSqlite.Proofs.WalCodec.readBeU32_writeBeU32 v)

/-! ### `setPage` Frame & Preservation Lemmas -/

private theorem setPage_pageCount (db : OverflowDb) (p : Nat) (bs : List UInt8) :
    (db.setPage p bs).pageCount = db.pageCount := rfl

private theorem setPage_usableSize (db : OverflowDb) (p : Nat) (bs : List UInt8) :
    (db.setPage p bs).usableSize = db.usableSize := rfl

private theorem nextOverflowPage_setPage_ne
    (db : OverflowDb) (p q : Nat) (bs : List UInt8) (hne : q ≠ p) :
    nextOverflowPage (db.setPage p bs) q = nextOverflowPage db q := by
  unfold nextOverflowPage OverflowDb.setPage
  simp [beq_false_of_ne hne]

private theorem overflowPagePayload_setPage_ne
    (db : OverflowDb) (p q takeLen : Nat) (bs : List UInt8) (hne : q ≠ p) :
    overflowPagePayload (db.setPage p bs) q takeLen = overflowPagePayload db q takeLen := by
  unfold overflowPagePayload OverflowDb.setPage
  simp [beq_false_of_ne hne]

private theorem ChainLinks.setPage_not_mem
    (db : OverflowDb) (first p : Nat) (chain : List Nat) (bs : List UInt8)
    (hLinks : ChainLinks db first chain) (hNotMem : p ∉ chain) :
    ChainLinks (db.setPage p bs) first chain := by
  induction chain generalizing first with
  | nil => exact hLinks
  | cons q rest ih =>
      rcases hLinks with ⟨rfl, h1, h2, nxt, hNext, hRest⟩
      have hne : first ≠ p := fun hEq => hNotMem (by simp [hEq])
      have hNotRest : p ∉ rest := fun hMem => hNotMem (List.mem_cons_of_mem first hMem)
      refine ⟨rfl, h1, h2, nxt, ?_, ih nxt hRest hNotRest⟩
      rw [nextOverflowPage_setPage_ne db p first bs hne]
      exact hNext

private theorem overflowBytes_setPage_not_mem
    (db : OverflowDb) (p remaining : Nat) (chain : List Nat) (bs : List UInt8)
    (hNotMem : p ∉ chain) :
    overflowBytes (db.setPage p bs) chain remaining = overflowBytes db chain remaining := by
  induction chain generalizing remaining with
  | nil => rfl
  | cons q rest ih =>
      have hne : q ≠ p := fun hEq => hNotMem (by simp [hEq])
      have hNotRest : p ∉ rest := fun hMem => hNotMem (List.mem_cons_of_mem q hMem)
      unfold overflowBytes
      dsimp only [setPage_usableSize]
      rw [overflowPagePayload_setPage_ne db p q _ bs hne]
      cases overflowPagePayload db q (min remaining (overflowPageCap db.usableSize)) with
      | none => rfl
      | some chunk =>
          rw [ih (remaining - min remaining (overflowPageCap db.usableSize)) hNotRest]

private theorem mkOverflowPage_length
    (usableSize : Nat) (nextPage : UInt32) (chunk : List UInt8)
    (hUsable : validUsableSize usableSize)
    (hChunk : chunk.length ≤ overflowPageCap usableSize) :
    (mkOverflowPage usableSize nextPage chunk).length = usableSize := by
  unfold mkOverflowPage writeBeU32List overflowPageCap overflowHeaderSize at *
  unfold validUsableSize minUsablePageSizeNat at hUsable
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  omega

private theorem nextOverflowPage_setPage_mkOverflowPage
    (db : OverflowDb) (p : Nat) (nextPage : UInt32) (chunk : List UInt8)
    (hUsable : validUsableSize db.usableSize)
    (hChunk : chunk.length ≤ overflowPageCap db.usableSize) :
    nextOverflowPage (db.setPage p (mkOverflowPage db.usableSize nextPage chunk)) p =
      some nextPage.toNat := by
  have hValidTrue : isValidUsableSize db.usableSize = true := (isValidUsableSize_iff _).mpr hUsable
  have hLen := mkOverflowPage_length db.usableSize nextPage chunk hUsable hChunk
  unfold nextOverflowPage OverflowDb.setPage
  simp only [hValidTrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    hLen, Nat.lt_irrefl]
  unfold mkOverflowPage
  rw [List.append_assoc, readBeU32List_writeBeU32List]

private theorem overflowPagePayload_setPage_mkOverflowPage
    (db : OverflowDb) (p : Nat) (nextPage : UInt32) (chunk : List UInt8)
    (hUsable : validUsableSize db.usableSize)
    (hChunk : chunk.length ≤ overflowPageCap db.usableSize) :
    overflowPagePayload (db.setPage p (mkOverflowPage db.usableSize nextPage chunk)) p chunk.length =
      some chunk := by
  have hValidTrue : isValidUsableSize db.usableSize = true := (isValidUsableSize_iff _).mpr hUsable
  have hLen := mkOverflowPage_length db.usableSize nextPage chunk hUsable hChunk
  have hNotGt : ¬ (chunk.length > overflowPageCap db.usableSize) := Nat.not_lt.mpr hChunk
  unfold overflowPagePayload OverflowDb.setPage
  simp only [hValidTrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hNotGt, beq_self_eq_true, hLen, Nat.lt_irrefl]
  unfold mkOverflowPage overflowHeaderSize
  rw [List.append_assoc]
  have hDrop4 : (writeBeU32List nextPage).drop 4 = [] := rfl
  have hWriteLen : (writeBeU32List nextPage).length = 4 := rfl
  rw [List.drop_append_of_le_length (by omega), hDrop4, List.nil_append, List.take_left]

/-! ### `overflowPagesNeeded` Step Lemma -/

private theorem overflowPagesNeeded_drop_cap
    (usableSize : Nat) (payload : List UInt8) (n : Nat)
    (hUsable : validUsableSize usableSize)
    (hLen : n + 1 = overflowPagesNeeded usableSize payload.length) :
    n = overflowPagesNeeded usableSize (payload.drop (overflowPageCap usableSize)).length := by
  have hCapPos : 0 < overflowPageCap usableSize := by
    unfold overflowPageCap overflowHeaderSize validUsableSize minUsablePageSizeNat at *
    omega
  have hPayPos : 0 < payload.length := by
    cases hP : payload.length with
    | zero =>
        rw [hP] at hLen
        simp [overflowPagesNeeded] at hLen
    | succ _ => omega
  simp only [List.length_drop]
  unfold overflowPagesNeeded at hLen ⊢
  have hPayNz : (payload.length == 0) = false := beq_false_of_ne (by omega)
  simp only [hPayNz, Bool.false_eq_true, ↓reduceIte] at hLen
  by_cases hLe : payload.length ≤ overflowPageCap usableSize
  · have hSub0 : payload.length - overflowPageCap usableSize = 0 := by omega
    rw [hSub0]
    have hDiv0 : (payload.length - 1) / overflowPageCap usableSize = 0 :=
      Nat.div_eq_of_lt (by omega)
    simp only [beq_self_eq_true, ↓reduceIte]
    omega
  · have hSubPos : 0 < payload.length - overflowPageCap usableSize := by omega
    have hSubNz : ((payload.length - overflowPageCap usableSize) == 0) = false :=
      beq_false_of_ne (by omega)
    simp only [hSubNz, Bool.false_eq_true, ↓reduceIte]
    have hDivStep :
        (payload.length - 1) / overflowPageCap usableSize =
          (payload.length - overflowPageCap usableSize - 1) / overflowPageCap usableSize + 1 := by
      have hEq : payload.length - 1 =
          (payload.length - overflowPageCap usableSize - 1) + overflowPageCap usableSize := by
        omega
      rw [hEq, Nat.add_div_right _ hCapPos]
    omega

/-! ### `buildOverflowAux` Core Invariant & Round-Trip -/

private theorem buildOverflowAux_spec
    (db : OverflowDb) (payload : List UInt8) (pages : List Nat)
    (hUsable : validUsableSize db.usableSize)
    (hPc : db.pageCount < 2 ^ 32)
    (hNd : pages.Nodup)
    (hRange : ∀ p ∈ pages, 1 ≤ p ∧ p ≤ db.pageCount)
    (hNeed : pages.length = overflowPagesNeeded db.usableSize payload.length) :
    ∃ db' first,
      buildOverflowAux db payload pages = .ok (db', first) ∧
      db'.pageCount = db.pageCount ∧
      db'.usableSize = db.usableSize ∧
      first = (match pages with | [] => 0 | p :: _ => p) ∧
      ChainLinks db' first pages ∧
      overflowBytes db' pages payload.length = .ok payload := by
  induction pages generalizing payload with
  | nil =>
      have hEmpty : payload = [] := by
        unfold overflowPagesNeeded at hNeed
        cases hP : payload with
        | nil => rfl
        | cons _ _ =>
            simp [hP] at hNeed
      subst hEmpty
      refine ⟨db, 0, ?_, rfl, rfl, rfl, rfl, ?_⟩
      · simp [buildOverflowAux]
      · simp [overflowBytes]
  | cons p rest ih =>
      have hNdCons := List.nodup_cons.mp hNd
      have hpNotRest : p ∉ rest := hNdCons.1
      have hNdRest : rest.Nodup := hNdCons.2
      have hpRange : 1 ≤ p ∧ p ≤ db.pageCount := hRange p (by simp)
      have hRestRange : ∀ q ∈ rest, 1 ≤ q ∧ q ≤ db.pageCount :=
        fun q hq => hRange q (List.mem_cons_of_mem p hq)
      have hRestNeed :
          rest.length = overflowPagesNeeded db.usableSize
            (payload.drop (overflowPageCap db.usableSize)).length :=
        overflowPagesNeeded_drop_cap db.usableSize payload rest.length hUsable
          (by simpa [List.length_cons] using hNeed)
      have ⟨db1, nextPage, hRec, hPc1, hUsable1, hNextEq, hLinks1, hOv1⟩ :=
        ih (payload.drop (overflowPageCap db.usableSize)) hNdRest hRestRange hRestNeed
      have hNextLt : nextPage < 2 ^ 32 := by
        cases rest with
        | nil =>
            simp only at hNextEq
            omega
        | cons q _ =>
            simp only at hNextEq
            have hqRange := hRestRange q (by simp)
            omega
      have hU32ToNat : (UInt32.ofNat nextPage).toNat = nextPage := by
        simp only [UInt32.toNat_ofNat']
        exact Nat.mod_eq_of_lt hNextLt
      let cap := overflowPageCap db.usableSize
      let chunk := payload.take cap
      let pageImg := mkOverflowPage db.usableSize (UInt32.ofNat nextPage) chunk
      let db2 := db1.setPage p pageImg
      have hChunkLe : chunk.length ≤ overflowPageCap db1.usableSize := by
        rw [hUsable1]
        exact List.length_take_le cap payload
      have hUsableDb1 : validUsableSize db1.usableSize := hUsable1 ▸ hUsable
      have hBuildEq : buildOverflowAux db payload (p :: rest) = .ok (db2, p) := by
        unfold buildOverflowAux
        dsimp only [cap, chunk, pageImg, db2]
        rw [hRec]
      have hNextPage : nextOverflowPage db2 p = some nextPage := by
        have h1 := nextOverflowPage_setPage_mkOverflowPage db1 p (UInt32.ofNat nextPage) chunk
          hUsableDb1 hChunkLe
        rw [hUsable1, hU32ToNat] at h1
        exact h1
      have hLinks2Rest : ChainLinks db2 nextPage rest :=
        ChainLinks.setPage_not_mem db1 nextPage p rest pageImg hLinks1 hpNotRest
      have hLinks2 : ChainLinks db2 p (p :: rest) :=
        ⟨rfl, hpRange.1, by rw [setPage_pageCount, hPc1]; exact hpRange.2,
          nextPage, hNextPage, hLinks2Rest⟩
      have hChunkLenEq : chunk.length = min payload.length cap := by
        simp only [chunk, List.length_take]
        omega
      have hPayP : overflowPagePayload db2 p (min payload.length (overflowPageCap db2.usableSize)) =
          some chunk := by
        have h1 := overflowPagePayload_setPage_mkOverflowPage db1 p (UInt32.ofNat nextPage) chunk
          hUsableDb1 hChunkLe
        rw [setPage_usableSize, hUsable1]
        rw [hUsable1, hChunkLenEq] at h1
        exact h1
      have hSubEq : payload.length - min payload.length (overflowPageCap db2.usableSize) =
          (payload.drop cap).length := by
        rw [setPage_usableSize, hUsable1, List.length_drop]
        omega
      have hOv2 : overflowBytes db2 (p :: rest) payload.length = .ok payload := by
        unfold overflowBytes
        dsimp only
        rw [hPayP, hSubEq, overflowBytes_setPage_not_mem db1 p _ rest pageImg hpNotRest, hOv1]
        exact congrArg Except.ok (List.take_append_drop cap payload)
      refine ⟨db2, p, hBuildEq, ?_, ?_, rfl, hLinks2, hOv2⟩
      · rw [setPage_pageCount, hPc1]
      · rw [setPage_usableSize, hUsable1]

/-! ### Public Theorems (`buildOverflow_succeeds`, `buildOverflow_roundtrip`) -/

theorem buildOverflow_succeeds
    (db : OverflowDb) (payload : List UInt8) (freePages : List Nat)
    (hUsable : validUsableSize db.usableSize)
    (hPc : db.pageCount < 2 ^ 32)
    (hEnough : overflowPagesNeeded db.usableSize payload.length ≤ freePages.length)
    (hNd : (freePages.take (overflowPagesNeeded db.usableSize payload.length)).Nodup)
    (hRange : ∀ p ∈ freePages.take (overflowPagesNeeded db.usableSize payload.length),
      1 ≤ p ∧ p ≤ db.pageCount) :
    ∃ db' first, buildOverflow db payload freePages = .ok (db', first) := by
  have hValidTrue : isValidUsableSize db.usableSize = true := (isValidUsableSize_iff _).mpr hUsable
  let needed := overflowPagesNeeded db.usableSize payload.length
  let selected := freePages.take needed
  have hSelLen : selected.length = needed := by
    simp only [selected, List.length_take]
    omega
  have ⟨db', first, hAux, _⟩ :=
    buildOverflowAux_spec db payload selected hUsable hPc hNd hRange hSelLen
  have hAllTrue : selected.all (fun p => decide (1 ≤ p ∧ p ≤ db.pageCount)) = true := by
    rw [List.all_eq_true]
    intro p hp
    exact decide_eq_true (hRange p hp)
  have hNotLt : ¬ (freePages.length < needed) := Nat.not_lt.mpr hEnough
  refine ⟨db', first, ?_⟩
  unfold buildOverflow
  dsimp only [needed, selected] at hNotLt hNd hAllTrue hAux
  simp only [hValidTrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hNotLt, decide_eq_true hNd, hAllTrue, Bool.or_self]
  exact hAux

theorem buildOverflow_roundtrip
    (db db' : OverflowDb) (inlineBytes overflowPayload : List UInt8)
    (freePages : List Nat) (first : Nat)
    (hPc : db.pageCount < 2 ^ 32)
    (hBuild : buildOverflow db overflowPayload freePages = .ok (db', first)) :
    ∃ chain,
      OverflowChainInv db' first overflowPayload.length chain ∧
      readPayload db' inlineBytes first overflowPayload.length =
        .ok (inlineBytes ++ overflowPayload) := by
  unfold buildOverflow at hBuild
  by_cases hV : isValidUsableSize db.usableSize = true
  · have hUsable : validUsableSize db.usableSize := (isValidUsableSize_iff _).mp hV
    simp only [hV, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBuild
    by_cases hShort : freePages.length < overflowPagesNeeded db.usableSize overflowPayload.length
    · simp [hShort] at hBuild
    · have hEnough : overflowPagesNeeded db.usableSize overflowPayload.length ≤ freePages.length :=
        Nat.le_of_not_lt hShort
      simp only [hShort, ↓reduceIte] at hBuild
      let selected := freePages.take (overflowPagesNeeded db.usableSize overflowPayload.length)
      by_cases hBadSel :
          (!decide selected.Nodup ||
            !selected.all (fun p => decide (1 ≤ p ∧ p ≤ db.pageCount))) = true
      · dsimp only [selected] at hBadSel
        simp only [hBadSel, ↓reduceIte] at hBuild
        cases hBuild
      · have hNdBool : decide selected.Nodup = true := by
          cases hD : decide selected.Nodup
          · exfalso; apply hBadSel; rw [hD]; rfl
          · rfl
        have hAllBool : selected.all (fun p => decide (1 ≤ p ∧ p ≤ db.pageCount)) = true := by
          cases hA : selected.all (fun p => decide (1 ≤ p ∧ p ≤ db.pageCount))
          · exfalso; apply hBadSel; rw [hA]; simp
          · rfl
        have hNd : selected.Nodup := of_decide_eq_true hNdBool
        have hRange : ∀ p ∈ selected, 1 ≤ p ∧ p ≤ db.pageCount := by
          intro p hp
          exact of_decide_eq_true (List.all_eq_true.mp hAllBool p hp)
        have hBadSelF :
            (!decide selected.Nodup ||
              !selected.all (fun p => decide (1 ≤ p ∧ p ≤ db.pageCount))) = false := by
          rw [hNdBool, hAllBool]; rfl
        dsimp only [selected] at hBadSelF
        simp only [hBadSelF, Bool.false_eq_true, ↓reduceIte] at hBuild
        have hSelLen : selected.length = overflowPagesNeeded db.usableSize overflowPayload.length := by
          simp only [selected, List.length_take]
          omega
        have ⟨db1, first1, hAux, hPc1, hUsable1, _, hLinks1, hOv1⟩ :=
          buildOverflowAux_spec db overflowPayload selected hUsable hPc hNd hRange hSelLen
        have hPairEq : (db1, first1) = (db', first) := Except.ok.inj (hAux.symm.trans hBuild)
        have hDbEq : db1 = db' := congrArg Prod.fst hPairEq
        have hFirstEq : first1 = first := congrArg Prod.snd hPairEq
        subst hDbEq hFirstEq
        have hInv : OverflowChainInv db1 first1 overflowPayload.length selected :=
          ⟨hUsable1 ▸ hUsable, hNd, hLinks1, hUsable1.symm ▸ hSelLen⟩
        have hVal := validateOverflow_complete db1 first1 overflowPayload.length
          (db1.pageCount + 1) selected hInv (Nat.le_refl _)
        have hValidTrue1 : isValidUsableSize db1.usableSize = true :=
          (isValidUsableSize_iff _).mpr (hUsable1 ▸ hUsable)
        have hMat : materializeOverflow db1 inlineBytes selected overflowPayload.length =
            .ok (inlineBytes ++ overflowPayload) := by
          unfold materializeOverflow
          rw [hValidTrue1, hUsable1, hSelLen]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, hOv1]
        refine ⟨selected, hInv, ?_⟩
        unfold readPayload
        rw [hVal]
        exact hMat
  · have hVf : isValidUsableSize db.usableSize = false := Bool.eq_false_iff.mpr hV
    simp [hVf] at hBuild

end VSqlite.Proofs.BTree
