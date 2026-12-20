/-
  Kernel-checked Lean 4 proofs for physical page ownership partitioning
  (`Proofs.BTree.Ownership`).
  Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/
import Specs.BTree.Ownership

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree

/-! ### Basic Set-Like Helpers on `List Nat` -/

theorem Disjoint.symm {xs ys : List Nat} (h : Disjoint xs ys) : Disjoint ys xs :=
  fun p hp hq => h p hq hp

theorem allInRange_mono {n m : Nat} {xs : List Nat} (hle : n ≤ m) (h : allInRange n xs) :
    allInRange m xs :=
  fun p hp =>
    let ⟨h1, h2⟩ := h p hp
    ⟨h1, Nat.le_trans h2 hle⟩

theorem mem_erase_iff_of_nodup {xs : List Nat} {p q : Nat} (hNd : xs.Nodup) :
    q ∈ xs.erase p ↔ q ≠ p ∧ q ∈ xs := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      rw [List.nodup_cons] at hNd
      rcases hNd with ⟨hxNotMem, hRestNd⟩
      by_cases hxp : x = p
      · subst hxp
        simp only [List.erase_cons_head, List.mem_cons]
        constructor
        · intro hq
          exact ⟨fun hEq => hxNotMem (hEq ▸ hq), Or.inr hq⟩
        · rintro ⟨hne, rfl | hq⟩
          · exact absurd rfl hne
          · exact hq
      · have hBeq : (x == p) = false := beq_false_of_ne hxp
        simp only [List.erase_cons, hBeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        rw [ih hRestNd]
        constructor
        · rintro (rfl | ⟨hne, hq⟩)
          · exact ⟨hxp, Or.inl rfl⟩
          · exact ⟨hne, Or.inr hq⟩
        · rintro ⟨hne, rfl | hq⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hne, hq⟩

theorem nodup_erase {xs : List Nat} {p : Nat} (hNd : xs.Nodup) : (xs.erase p).Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      rw [List.nodup_cons] at hNd
      rcases hNd with ⟨hxNotMem, hRestNd⟩
      by_cases hxp : x = p
      · subst hxp
        simpa using hRestNd
      · have hBeq : (x == p) = false := beq_false_of_ne hxp
        simp only [List.erase_cons, hBeq, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
        refine ⟨?_, ih hRestNd⟩
        intro hxIn
        exact hxNotMem ((mem_erase_iff_of_nodup hRestNd).mp hxIn).2

theorem length_erase_of_mem {xs : List Nat} {p : Nat} (hp : p ∈ xs) :
    (xs.erase p).length + 1 = xs.length := by
  induction xs with
  | nil => cases hp
  | cons x rest ih =>
      by_cases hxp : x = p
      · subst hxp
        simp
      · have hBeq : (x == p) = false := beq_false_of_ne hxp
        simp only [List.erase_cons, hBeq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        rcases List.mem_cons.mp hp with rfl | hpRest
        · exact absurd rfl hxp
        · have := ih hpRest
          omega

/-! ### Exact Page-Count Conservation for `OwnershipInv` -/

private theorem nodup_subset_length_le {xs ys : List Nat}
    (hNd : xs.Nodup) (hSub : ∀ a, a ∈ xs → a ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x rest ih =>
      rw [List.nodup_cons] at hNd
      rcases hNd with ⟨hxNot, hRestNd⟩
      have hxIn : x ∈ ys := hSub x (by simp)
      have hRestSub : ∀ a, a ∈ rest → a ∈ ys.erase x := by
        intro a ha
        have hne : a ≠ x := fun hEq => hxNot (hEq ▸ ha)
        have haIn : a ∈ ys := hSub a (List.mem_cons_of_mem x ha)
        exact List.mem_erase_of_ne hne |>.mpr haIn
      have hLe := ih hRestNd hRestSub
      have hLen := length_erase_of_mem hxIn
      simp only [List.length_cons]
      omega

private theorem range1_nodup (n : Nat) : (List.range' 1 n).Nodup := by
  exact List.nodup_range'

private theorem mem_range1_iff (n p : Nat) : p ∈ List.range' 1 n ↔ 1 ≤ p ∧ p ≤ n := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨p - 1, by omega, by omega⟩

theorem ownershipInv_total_pages {pageCount : Nat} {reserved free : List Nat}
    (hInv : OwnershipInv pageCount reserved free) :
    reserved.length + free.length = pageCount := by
  rcases hInv with ⟨hResNd, hFreeNd, hResRng, hFreeRng, hDisj, hCov⟩
  have hAppNd : (reserved ++ free).Nodup := by
    rw [List.nodup_append]
    exact ⟨hResNd, hFreeNd, fun a ha b hb hEq => hDisj a ha (hEq ▸ hb)⟩
  have hSub1 : ∀ a, a ∈ reserved ++ free → a ∈ List.range' 1 pageCount := by
    intro a ha
    rw [mem_range1_iff]
    rcases List.mem_append.mp ha with h | h
    · exact hResRng a h
    · exact hFreeRng a h
  have hSub2 : ∀ a, a ∈ List.range' 1 pageCount → a ∈ reserved ++ free := by
    intro a ha
    rw [mem_range1_iff] at ha
    rw [List.mem_append]
    exact hCov a ha.1 ha.2
  have hLe1 := nodup_subset_length_le hAppNd hSub1
  have hLe2 := nodup_subset_length_le (range1_nodup pageCount) hSub2
  simp only [List.length_append, List.length_range'] at hLe1 hLe2
  omega

/-! ### Classification Mutual Exclusivity -/

theorem classifyPage_fresh {pageCount : Nat} {reserved free : List Nat} {p : Nat}
    (hGt : p > pageCount) :
    classifyPage pageCount reserved free p = .fresh := by
  unfold classifyPage
  simp [hGt]

theorem classifyPage_free {pageCount : Nat} {reserved free : List Nat} {p : Nat}
    (hInv : OwnershipInv pageCount reserved free) (hp : p ∈ free) :
    classifyPage pageCount reserved free p = .free := by
  rcases hInv with ⟨_, _, _, hFreeRng, _, _⟩
  have hLe : p ≤ pageCount := (hFreeRng p hp).2
  have hNotGt : ¬ (p > pageCount) := by omega
  unfold classifyPage
  simp [hNotGt, hp]

theorem classifyPage_reserved {pageCount : Nat} {reserved free : List Nat} {p : Nat}
    (hInv : OwnershipInv pageCount reserved free) (hp : p ∈ reserved) :
    classifyPage pageCount reserved free p = .reserved := by
  rcases hInv with ⟨_, _, hResRng, _, hDisj, _⟩
  have hLe : p ≤ pageCount := (hResRng p hp).2
  have hNotGt : ¬ (p > pageCount) := by omega
  have hNotFree : p ∉ free := hDisj p hp
  unfold classifyPage
  simp [hNotGt, hNotFree]

/-! ### Ownership Transition Preservation Theorems -/

theorem ownAllocFromFree_preserves_inv (st : OwnershipState) (p : Nat)
    (hInv : OwnershipInv st.pageCount st.reserved st.free) (hp : p ∈ st.free) :
    let st' := ownAllocFromFree st p
    OwnershipInv st'.pageCount st'.reserved st'.free ∧
    p ∉ st.reserved ∧ p ∈ st'.reserved ∧ p ∉ st'.free := by
  rcases hInv with ⟨hResNd, hFreeNd, hResRng, hFreeRng, hDisj, hCov⟩
  have hpNotRes : p ∉ st.reserved := fun h => hDisj p h hp
  have hpRng : 1 ≤ p ∧ p ≤ st.pageCount := hFreeRng p hp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hpNotRes, ?_, ?_⟩
  · exact List.nodup_cons.mpr ⟨hpNotRes, hResNd⟩
  · exact nodup_erase hFreeNd
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hqRes
    · exact hpRng
    · exact hResRng q hqRes
  · intro q hq
    exact hFreeRng q ((mem_erase_iff_of_nodup hFreeNd).mp hq).2
  · intro q hq hqFree
    have hqFree' := (mem_erase_iff_of_nodup hFreeNd).mp hqFree
    rcases List.mem_cons.mp hq with rfl | hqRes
    · exact hqFree'.1 rfl
    · exact hDisj q hqRes hqFree'.2
  · intro q h1 h2
    by_cases hqp : q = p
    · exact Or.inl (by simp [ownAllocFromFree, hqp])
    · rcases hCov q h1 h2 with hqRes | hqFree
      · exact Or.inl (List.mem_cons_of_mem p hqRes)
      · exact Or.inr ((mem_erase_iff_of_nodup hFreeNd).mpr ⟨hqp, hqFree⟩)
  · simp [ownAllocFromFree]
  · intro hIn
    exact ((mem_erase_iff_of_nodup hFreeNd).mp hIn).1 rfl

theorem ownAllocFresh_preserves_inv (st : OwnershipState)
    (hInv : OwnershipInv st.pageCount st.reserved st.free) :
    let res := ownAllocFresh st
    OwnershipInv res.1.pageCount res.1.reserved res.1.free ∧
    res.2 = st.pageCount + 1 ∧
    res.2 ∉ st.reserved ∧ res.2 ∉ st.free := by
  rcases hInv with ⟨hResNd, hFreeNd, hResRng, hFreeRng, hDisj, hCov⟩
  have hNewNotRes : st.pageCount + 1 ∉ st.reserved := by
    intro h
    have := (hResRng _ h).2
    omega
  have hNewNotFree : st.pageCount + 1 ∉ st.free := by
    intro h
    have := (hFreeRng _ h).2
    omega
  refine ⟨⟨?_, hFreeNd, ?_, ?_, ?_, ?_⟩, rfl, hNewNotRes, hNewNotFree⟩
  · exact List.nodup_cons.mpr ⟨hNewNotRes, hResNd⟩
  · intro q hq
    dsimp only [ownAllocFresh] at hq ⊢
    rcases List.mem_cons.mp hq with rfl | hqRes
    · omega
    · exact allInRange_mono (Nat.le_succ _) hResRng q hqRes
  · exact allInRange_mono (Nat.le_succ _) hFreeRng
  · intro q hq hqFree
    dsimp only [ownAllocFresh] at hq hqFree
    rcases List.mem_cons.mp hq with rfl | hqRes
    · exact hNewNotFree hqFree
    · exact hDisj q hqRes hqFree
  · intro q h1 h2
    dsimp only [ownAllocFresh] at h2 ⊢
    by_cases hqNew : q = st.pageCount + 1
    · exact Or.inl (by simp [hqNew])
    · rcases hCov q h1 (by omega) with hqRes | hqFree
      · exact Or.inl (List.mem_cons_of_mem _ hqRes)
      · exact Or.inr hqFree

theorem ownFree_preserves_inv (st : OwnershipState) (p : Nat)
    (hInv : OwnershipInv st.pageCount st.reserved st.free) (hp : p ∈ st.reserved) :
    let st' := ownFree st p
    OwnershipInv st'.pageCount st'.reserved st'.free ∧
    p ∉ st.free ∧ p ∉ st'.reserved ∧ p ∈ st'.free := by
  rcases hInv with ⟨hResNd, hFreeNd, hResRng, hFreeRng, hDisj, hCov⟩
  have hpNotFree : p ∉ st.free := hDisj p hp
  have hpRng : 1 ≤ p ∧ p ≤ st.pageCount := hResRng p hp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hpNotFree, ?_, ?_⟩
  · exact nodup_erase hResNd
  · exact List.nodup_cons.mpr ⟨hpNotFree, hFreeNd⟩
  · intro q hq
    exact hResRng q ((mem_erase_iff_of_nodup hResNd).mp hq).2
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hqFree
    · exact hpRng
    · exact hFreeRng q hqFree
  · intro q hqRes hqFree
    have hqRes' := (mem_erase_iff_of_nodup hResNd).mp hqRes
    rcases List.mem_cons.mp hqFree with rfl | hqFreeOld
    · exact hqRes'.1 rfl
    · exact hDisj q hqRes'.2 hqFreeOld
  · intro q h1 h2
    by_cases hqp : q = p
    · exact Or.inr (by simp [ownFree, hqp])
    · rcases hCov q h1 h2 with hqRes | hqFree
      · exact Or.inl ((mem_erase_iff_of_nodup hResNd).mpr ⟨hqp, hqRes⟩)
      · exact Or.inr (List.mem_cons_of_mem p hqFree)
  · intro hIn
    exact ((mem_erase_iff_of_nodup hResNd).mp hIn).1 rfl
  · simp [ownFree]

end VSqlite.Proofs.BTree
