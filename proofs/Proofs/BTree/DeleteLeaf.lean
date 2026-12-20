/-
  Kernel-checked Lean 4 lemmas for `OrderedMap.erase`, Table/Index leaf erasure,
  `freePagesOwn` / `popOverflowEntry` reclamation (no leak, no double-free),
  and `DisjointFreeAndOverflow` (Phase 2.6 — Module 1 of 5).

  Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/
import Specs.BTree.Delete
import Proofs.BTree.Ownership
import Proofs.BTree.InsertLeaf

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree

/-! ### 1. `OrderedMap.erase` Lemmas -/

theorem orderedMap_erase_append_left {K V : Type} {cmp : K → K → Ordering}
    (hOrd : LawfulTotalOrder cmp) {k : K} {xs ys : OrderedMap K V}
    (hLt : ∀ e ∈ xs, cmp e.1 k = .lt) :
    OrderedMap.erase cmp k (xs ++ ys) = xs ++ OrderedMap.erase cmp k ys := by
  induction xs with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨ek, ev⟩
      have h1 : cmp ek k = .lt := hLt (ek, ev) (List.mem_cons_self ..)
      have hgt : cmp k ek = .gt := cmp_gt_of_lt hOrd h1
      simp only [List.cons_append, OrderedMap.erase, hgt]
      rw [ih (fun e he => hLt e (List.mem_cons_of_mem _ he))]

theorem orderedMap_erase_append_right {K V : Type} {cmp : K → K → Ordering}
    (hOrd : LawfulTotalOrder cmp) {k : K} {xs ys : OrderedMap K V}
    (hGt : ∀ e ∈ ys, cmp e.1 k = .gt) :
    OrderedMap.erase cmp k (xs ++ ys) = OrderedMap.erase cmp k xs ++ ys := by
  induction xs with
  | nil =>
      cases ys with
      | nil => rfl
      | cons hd rest =>
          rcases hd with ⟨ek, ev⟩
          have h1 : cmp ek k = .gt := hGt (ek, ev) (List.mem_cons_self ..)
          have hlt : cmp k ek = .lt := cmp_lt_of_gt hOrd h1
          simp [OrderedMap.erase, hlt]
  | cons hd rest ih =>
      rcases hd with ⟨ek, ev⟩
      simp only [List.cons_append, OrderedMap.erase]
      cases cmp k ek with
      | lt => rfl
      | eq => rfl
      | gt => simp only [List.cons_append, ih]

theorem orderedMap_erase_noop_of_all_gt {K V : Type} {cmp : K → K → Ordering}
    (hOrd : LawfulTotalOrder cmp) {k : K} {m : OrderedMap K V}
    (hGt : ∀ e ∈ m, cmp e.1 k = .gt) :
    OrderedMap.erase cmp k m = m := by
  cases m with
  | nil => rfl
  | cons hd rest =>
      rcases hd with ⟨ek, ev⟩
      have hlt : cmp k ek = .lt := cmp_lt_of_gt hOrd (hGt (ek, ev) (List.mem_cons_self ..))
      simp [OrderedMap.erase, hlt]

theorem eraseIndexKey_map_eq_orderedMap_erase (k : IndexKey) (entries : List IndexKey) :
    (eraseIndexKey k entries).map (fun x => (x, ())) =
      OrderedMap.erase compareRecordBinary k (entries.map (fun x => (x, ()))) := by
  induction entries with
  | nil => rfl
  | cons ek rest ih =>
      simp only [eraseIndexKey, List.map_cons, OrderedMap.erase]
      cases compareRecordBinary k ek <;> simp [ih]

/-! ### 2. Table & Index Leaf Validity under Erasure and Append -/

theorem tableLeafEntriesValid_mono_lo {lo1 lo2 hi : Option RowId}
    {entries : List (RowId × Payload)}
    (hLe : match lo1, lo2 with
           | none, _ => True
           | some _, none => False
           | some a, some b => compareRowid b a ≠ .lt)
    (hv : tableLeafEntriesValid lo2 hi entries = true) :
    tableLeafEntriesValid lo1 hi entries = true := by
  cases entries with
  | nil => rfl
  | cons hd rest =>
      rcases hd with ⟨ek, ev⟩
      simp only [tableLeafEntriesValid, Bool.and_eq_true] at hv ⊢
      exact ⟨tableKeyInBounds_mono_lo hLe hv.1, hv.2⟩

theorem tableLeafEntriesValid_mono_hi {lo hi1 hi2 : Option RowId}
    {entries : List (RowId × Payload)}
    (hLe : match hi2, hi1 with
           | none, _ => True
           | some _, none => False
           | some a, some b => compareRowid b a ≠ .gt)
    (hv : tableLeafEntriesValid lo hi1 entries = true) :
    tableLeafEntriesValid lo hi2 entries = true := by
  induction entries generalizing lo with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨ek, ev⟩
      simp only [tableLeafEntriesValid, Bool.and_eq_true] at hv ⊢
      exact ⟨tableKeyInBounds_mono_hi hLe hv.1, ih hv.2⟩

theorem tableLeafEntriesValid_erase {lo hi : Option RowId} {entries : List (RowId × Payload)}
    (hv : tableLeafEntriesValid lo hi entries = true) (k : RowId) :
    tableLeafEntriesValid lo hi (OrderedMap.erase compareRowid k entries) = true := by
  induction entries generalizing lo with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨ek, ev⟩
      simp only [tableLeafEntriesValid, Bool.and_eq_true] at hv
      simp only [OrderedMap.erase]
      cases compareRowid k ek with
      | lt =>
          simp only [tableLeafEntriesValid, Bool.and_eq_true]
          exact hv
      | eq =>
          apply tableLeafEntriesValid_mono_lo _ hv.2
          cases lo with
          | none => trivial
          | some l =>
              simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hv
              dsimp only; rw [hv.1.1]; decide
      | gt =>
          simp only [tableLeafEntriesValid, Bool.and_eq_true]
          exact ⟨hv.1, ih hv.2⟩

private theorem compareRowid_lt_of_lt_ne_gt {a b c : RowId}
    (h1 : compareRowid a b = .lt) (h2 : compareRowid b c ≠ .gt) :
    compareRowid a c = .lt := by
  unfold compareRowid at h1 h2 ⊢
  simp only [compare, compareOfLessAndEq] at h1 h2 ⊢
  split at h1
  · split at h2
    · split <;> first | rfl | omega
    · split at h2
      · split <;> first | rfl | omega
      · contradiction
  · split at h1 <;> contradiction

theorem tableLeafEntriesValid_append {lo hi : Option RowId} {sep : RowId}
    {eL eR : List (RowId × Payload)}
    (hSep : tableKeyInBounds lo hi sep = true)
    (hL : tableLeafEntriesValid lo (some sep) eL = true)
    (hR : tableLeafEntriesValid (some sep) hi eR = true) :
    tableLeafEntriesValid lo hi (eL ++ eR) = true := by
  induction eL generalizing lo with
  | nil =>
      simp only [List.nil_append]
      apply tableLeafEntriesValid_mono_lo _ hR
      cases lo with
      | none => trivial
      | some l =>
          simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hSep
          dsimp only; rw [hSep.1]; decide
  | cons hd rest ih =>
      rcases hd with ⟨ek, ev⟩
      simp only [tableLeafEntriesValid, Bool.and_eq_true] at hL
      simp only [List.cons_append, tableLeafEntriesValid, Bool.and_eq_true]
      have hEkIn : tableKeyInBounds lo hi ek = true := by
        apply tableKeyInBounds_mono_hi _ hL.1
        cases hi with
        | none => trivial
        | some u =>
            simp only [tableKeyInBounds, Bool.and_eq_true, bne_iff_ne, ne_eq] at hSep
            exact hSep.2
      refine ⟨hEkIn, ?_⟩
      cases rest with
      | nil =>
          simp only [List.nil_append]
          apply tableLeafEntriesValid_mono_lo _ hR
          simp only [tableKeyInBounds, Bool.and_eq_true, bne_iff_ne, ne_eq] at hL
          have hNotGt : compareRowid ek sep ≠ .gt := hL.1.2
          intro hLt
          exact hNotGt (cmp_gt_of_lt compareRowid_lawful hLt)
      | cons hd2 tl2 =>
          have hRestSep : tableKeyInBounds (some ek) hi sep = true := by
            have h2 := hL.2
            simp only [tableLeafEntriesValid, Bool.and_eq_true, tableKeyInBounds,
              beq_iff_eq, bne_iff_ne, ne_eq] at h2
            have hEkLtHd2 : compareRowid ek hd2.1 = .lt :=
              cmp_lt_of_gt compareRowid_lawful h2.1.1
            have hEkLtSep : compareRowid ek sep = .lt :=
              compareRowid_lt_of_lt_ne_gt hEkLtHd2 h2.1.2
            simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq]
            refine ⟨cmp_gt_of_lt compareRowid_lawful hEkLtSep, ?_⟩
            simp only [tableKeyInBounds, Bool.and_eq_true] at hSep
            exact hSep.2
          exact ih hRestSep hL.2

theorem indexLeafEntriesValid_mono_lo {lo1 lo2 hi : Option IndexKey}
    {entries : List IndexKey}
    (hLe : match lo1, lo2 with
           | none, _ => True
           | some _, none => False
           | some a, some b => compareRecordBinary b a ≠ .lt)
    (hv : indexLeafEntriesValid lo2 hi entries = true) :
    indexLeafEntriesValid lo1 hi entries = true := by
  cases entries with
  | nil => rfl
  | cons ek rest =>
      simp only [indexLeafEntriesValid, Bool.and_eq_true] at hv ⊢
      exact ⟨indexKeyInBounds_mono_lo hLe hv.1, hv.2⟩

theorem indexLeafEntriesValid_mono_hi {lo hi1 hi2 : Option IndexKey}
    {entries : List IndexKey}
    (hLe : match hi2, hi1 with
           | none, _ => True
           | some _, none => False
           | some a, some b => compareRecordBinary b a ≠ .gt)
    (hv : indexLeafEntriesValid lo hi1 entries = true) :
    indexLeafEntriesValid lo hi2 entries = true := by
  induction entries generalizing lo with
  | nil => rfl
  | cons ek rest ih =>
      simp only [indexLeafEntriesValid, Bool.and_eq_true] at hv ⊢
      exact ⟨indexKeyInBounds_mono_hi hLe hv.1, ih hv.2⟩

theorem indexLeafEntriesValid_erase {lo hi : Option IndexKey} {entries : List IndexKey}
    (hv : indexLeafEntriesValid lo hi entries = true) (k : IndexKey) :
    indexLeafEntriesValid lo hi (eraseIndexKey k entries) = true := by
  induction entries generalizing lo with
  | nil => rfl
  | cons ek rest ih =>
      simp only [indexLeafEntriesValid, Bool.and_eq_true] at hv
      simp only [eraseIndexKey]
      cases compareRecordBinary k ek with
      | lt =>
          simp only [indexLeafEntriesValid, Bool.and_eq_true]
          exact hv
      | eq =>
          apply indexLeafEntriesValid_mono_lo _ hv.2
          cases lo with
          | none => trivial
          | some l =>
              simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hv
              dsimp only; rw [hv.1.1]; decide
      | gt =>
          simp only [indexLeafEntriesValid, Bool.and_eq_true]
          exact ⟨hv.1, ih hv.2⟩

theorem indexLeafEntriesValid_append_sep {lo hi : Option IndexKey} {sep : IndexKey}
    {eL eR : List IndexKey}
    (hSep : indexKeyInBounds lo hi sep = true)
    (hL : indexLeafEntriesValid lo (some sep) eL = true)
    (hR : indexLeafEntriesValid (some sep) hi eR = true) :
    indexLeafEntriesValid lo hi (eL ++ [sep] ++ eR) = true := by
  induction eL generalizing lo with
  | nil =>
      simp only [List.nil_append, List.singleton_append, indexLeafEntriesValid, Bool.and_eq_true]
      exact ⟨hSep, hR⟩
  | cons ek rest ih =>
      simp only [indexLeafEntriesValid, Bool.and_eq_true] at hL
      simp only [List.cons_append, indexLeafEntriesValid, Bool.and_eq_true]
      have hEkIn : indexKeyInBounds lo hi ek = true := by
        apply indexKeyInBounds_mono_hi _ hL.1
        cases hi with
        | none => trivial
        | some u =>
            simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hSep
            dsimp only; rw [hSep.2]; decide
      have hSep' : indexKeyInBounds (some ek) hi sep = true := by
        simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hL hSep ⊢
        exact ⟨cmp_gt_of_lt compareRecordBinary_lawful hL.1.2, hSep.2⟩
      exact ⟨hEkIn, ih hSep' hL.2⟩

/-! ### 3. Page & Overflow Reclamation (`reclaim_no_leak_or_double_free`) -/

theorem ownFree_spec (st : OwnershipState) (p : Nat)
    (hInv : OwnershipInv st.pageCount st.reserved st.free) (hp : p ∈ st.reserved) :
    let st' := ownFree st p
    OwnershipInv st'.pageCount st'.reserved st'.free ∧
    p ∉ st.free ∧
    st'.pageCount = st.pageCount ∧
    st'.free.length = st.free.length + 1 ∧
    st'.reserved.length + 1 = st.reserved.length ∧
    (∀ q, q ∈ st'.reserved ↔ q ≠ p ∧ q ∈ st.reserved) ∧
    (∀ q, q ∈ st'.free ↔ q = p ∨ q ∈ st.free) := by
  have hFree := ownFree_preserves_inv st p hInv hp
  rcases hInv with ⟨hResNd, _, _, _, _, _⟩
  refine ⟨hFree.1, hFree.2.1, rfl, by simp [ownFree],
    length_erase_of_mem hp, fun q => mem_erase_iff_of_nodup hResNd, fun q => List.mem_cons⟩

theorem freePagesOwn_spec (st : OwnershipState) (ps : List Nat)
    (hInv : OwnershipInv st.pageCount st.reserved st.free)
    (hNd : ps.Nodup) (hSub : ∀ p, p ∈ ps → p ∈ st.reserved) :
    let st' := freePagesOwn st ps
    OwnershipInv st'.pageCount st'.reserved st'.free ∧
    st'.pageCount = st.pageCount ∧
    st'.reserved.length + st'.free.length = st.pageCount ∧
    st'.free.length = st.free.length + ps.length ∧
    Disjoint ps st.free ∧
    (∀ q, q ∈ st'.reserved ↔ q ∉ ps ∧ q ∈ st.reserved) ∧
    (∀ q, q ∈ st'.free ↔ q ∈ ps ∨ q ∈ st.free) := by
  induction ps generalizing st with
  | nil =>
      refine ⟨hInv, rfl, ownershipInv_total_pages hInv, by simp [freePagesOwn],
        (fun _ h => nomatch h), (fun _ => by simp [freePagesOwn]), (fun _ => by simp [freePagesOwn])⟩
  | cons p rest ih =>
      rw [List.nodup_cons] at hNd
      rcases hNd with ⟨hpNotRest, hRestNd⟩
      have hpRes : p ∈ st.reserved := hSub p (List.mem_cons_self ..)
      have hStep := ownFree_spec st p hInv hpRes
      rcases hStep with ⟨hInv1, hpNotFree, hPc1, hFreeLen1, _hResLen1, hRes1, hFree1⟩
      have hRestSub : ∀ q, q ∈ rest → q ∈ (ownFree st p).reserved := by
        intro q hq
        exact (hRes1 q).mpr ⟨fun hEq => hpNotRest (hEq ▸ hq), hSub q (List.mem_cons_of_mem _ hq)⟩
      have hRec := ih (ownFree st p) hInv1 hRestNd hRestSub
      rcases hRec with ⟨hInv2, hPc2, hTot2, hFreeLen2, hDisjRest, hRes2, hFree2⟩
      simp only [freePagesOwn]
      refine ⟨hInv2, by omega, by omega, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
      · intro q hq hqFree
        rcases List.mem_cons.mp hq with rfl | hqRest
        · exact hpNotFree hqFree
        · exact hDisjRest q hqRest ((hFree1 q).mpr (Or.inr hqFree))
      · intro q
        rw [hRes2 q, hRes1 q, List.mem_cons]
        constructor
        · rintro ⟨hqNotRest, hqNeP, hqRes⟩
          exact ⟨fun h => h.elim hqNeP hqNotRest, hqRes⟩
        · rintro ⟨hqNotCons, hqRes⟩
          exact ⟨fun h => hqNotCons (Or.inr h), fun h => hqNotCons (Or.inl h), hqRes⟩
      · intro q
        rw [hFree2 q, hFree1 q, List.mem_cons]
        constructor
        · rintro (hqRest | rfl | hqFree)
          · exact Or.inl (Or.inr hqRest)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hqFree
        · rintro ((rfl | hqRest) | hqFree)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hqRest
          · exact Or.inr (Or.inr hqFree)

private theorem popOverflowEntry_freed_sub {K : Type} (cmp : K → K → Ordering) (k : K)
    (ov : List (K × List Nat)) :
    ∀ p, p ∈ (popOverflowEntry cmp k ov).1 → p ∈ allOverflowPages ov := by
  induction ov with
  | nil => intro _ h; exact nomatch h
  | cons hd rest ih =>
      rcases hd with ⟨ek, ps⟩
      simp only [popOverflowEntry, allOverflowPages]
      by_cases hEq : (cmp k ek == .eq) = true
      · simp only [hEq, ↓reduceIte]
        intro p hp; exact List.mem_append_left _ hp
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
        intro p hp; exact List.mem_append_right _ (ih p hp)

private theorem popOverflowEntry_rem_sub {K : Type} (cmp : K → K → Ordering) (k : K)
    (ov : List (K × List Nat)) :
    ∀ p, p ∈ allOverflowPages (popOverflowEntry cmp k ov).2 → p ∈ allOverflowPages ov := by
  induction ov with
  | nil => intro _ h; exact nomatch h
  | cons hd rest ih =>
      rcases hd with ⟨ek, ps⟩
      simp only [popOverflowEntry, allOverflowPages]
      by_cases hEq : (cmp k ek == .eq) = true
      · simp only [hEq, ↓reduceIte]
        intro p hp; exact List.mem_append_right _ hp
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte, allOverflowPages]
        intro p hp
        rcases List.mem_append.mp hp with hpPs | hpRest
        · exact List.mem_append_left _ hpPs
        · exact List.mem_append_right _ (ih p hpRest)

theorem popOverflowEntry_spec {K : Type} (cmp : K → K → Ordering) (k : K)
    {treePages reserved : List Nat} {ov : List (K × List Nat)}
    (hOv : DisjointOverflow treePages reserved ov) :
    let (freed, ov') := popOverflowEntry cmp k ov
    freed.Nodup ∧
    (∀ p, p ∈ freed → p ∈ reserved) ∧
    Disjoint treePages freed ∧
    Disjoint freed (allOverflowPages ov') ∧
    (allOverflowPages ov').Nodup ∧
    Disjoint treePages (allOverflowPages ov') ∧
    (∀ p, p ∈ allOverflowPages ov' → p ∈ reserved) := by
  induction ov with
  | nil =>
      refine ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ _ h => nomatch h),
        (fun _ h => nomatch h), List.nodup_nil, (fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩
  | cons hd rest ih =>
      rcases hd with ⟨ek, ps⟩
      rcases hOv with ⟨hNd, hDisjT, hSubR⟩
      simp only [allOverflowPages] at hNd hDisjT hSubR
      rcases List.nodup_append.mp hNd with ⟨hPsNd, hRestNd, hPsDisjRest⟩
      have hRestOv : DisjointOverflow treePages reserved rest :=
        ⟨hRestNd, fun p hpT hpR => hDisjT p hpT (List.mem_append_right _ hpR),
         fun p hpR => hSubR p (List.mem_append_right _ hpR)⟩
      simp only [popOverflowEntry]
      by_cases hEq : (cmp k ek == .eq) = true
      · simp only [hEq, ↓reduceIte]
        refine ⟨hPsNd, fun p hp => hSubR p (List.mem_append_left _ hp),
          fun p hpT hpP => hDisjT p hpT (List.mem_append_left _ hpP),
          fun p hpP hpR => hPsDisjRest p hpP p hpR rfl,
          hRestNd, hRestOv.2.1, hRestOv.2.2⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
        have hRec := ih hRestOv
        rcases hRec with ⟨hFNd, hFSub, hFDisjT, hFDisjR', hR'Nd, hR'DisjT, hR'Sub⟩
        refine ⟨hFNd, hFSub, hFDisjT, ?_, ?_, ?_, ?_⟩
        · intro p hpF hpApp
          simp only [allOverflowPages, List.mem_append] at hpApp
          rcases hpApp with hpPs | hpR'
          · exact hPsDisjRest p hpPs p (popOverflowEntry_freed_sub cmp k rest p hpF) rfl
          · exact hFDisjR' p hpF hpR'
        · simp only [allOverflowPages]
          exact List.nodup_append.mpr ⟨hPsNd, hR'Nd, fun a ha b hb hEq' =>
            hPsDisjRest a ha b (popOverflowEntry_rem_sub cmp k rest b hb) hEq'⟩
        · intro p hpT hpApp
          simp only [allOverflowPages, List.mem_append] at hpApp
          rcases hpApp with hpPs | hpR'
          · exact hDisjT p hpT (List.mem_append_left _ hpPs)
          · exact hR'DisjT p hpT hpR'
        · intro p hpApp
          simp only [allOverflowPages, List.mem_append] at hpApp
          rcases hpApp with hpPs | hpR'
          · exact hSubR p (List.mem_append_left _ hpPs)
          · exact hR'Sub p hpR'

theorem disjointFreeAndOverflow_of_inv {K : Type}
    {pageCount : Nat} {treePages reserved free : List Nat} {ov : List (K × List Nat)}
    (hOwn : OwnershipInv pageCount reserved free)
    (hSub : ∀ p, p ∈ treePages → p ∈ reserved)
    (hOv : DisjointOverflow treePages reserved ov) :
    DisjointFreeAndOverflow treePages reserved free ov := by
  refine ⟨hOv, ?_, ?_⟩
  · intro p hpF hpT
    exact hOwn.2.2.2.2.1 p (hSub p hpT) hpF
  · intro p hpF hpOv
    exact hOwn.2.2.2.2.1 p (hOv.2.2 p hpOv) hpF

end VSqlite.Proofs.BTree
