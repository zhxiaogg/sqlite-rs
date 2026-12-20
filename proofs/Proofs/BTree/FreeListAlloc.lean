/-
  Kernel-checked Lean 4 proofs for SQLite3 freelist page allocation and deallocation:
  ownership preservation, no double allocation/free, no trunk/leaf aliasing,
  and exact page conservation (`Proofs.BTree.FreeListAlloc`).
  Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/
import Specs.BTree.FreeList
import Proofs.BTree.Ownership
import Proofs.BTree.FreeListValidate
import Proofs.BTree.FreeListCodec

namespace VSqlite.Proofs.BTree

open VSqlite.Specs (Error)
open VSqlite.Specs.BTree

/-! ### `alloc_preserves_ownership` -/

theorem alloc_preserves_ownership
    (st : FreeListState) (reserved : List Nat) (trunks : List TrunkEntry)
    (hFree : FreeListInv st.db st.firstTrunk st.totalFree reserved trunks)
    (hOwn : OwnershipInv st.db.pageCount reserved (flattenFreeList trunks))
    (hCap : st.db.pageCount + 1 < UInt32.size) :
    ∃ st' p trunks',
      allocPage st = .ok (st', p) ∧
      FreeListInv st'.db st'.firstTrunk st'.totalFree (p :: reserved) trunks' ∧
      OwnershipInv st'.db.pageCount (p :: reserved) (flattenFreeList trunks') ∧
      p ∉ reserved ∧
      p ∉ flattenFreeList trunks' ∧
      (st.firstTrunk = 0 →
        p = st.db.pageCount + 1 ∧ st'.db.pageCount = st.db.pageCount + 1 ∧ st'.totalFree = 0) ∧
      (st.firstTrunk ≠ 0 →
        p ∈ flattenFreeList trunks ∧ st'.db.pageCount = st.db.pageCount ∧ st'.totalFree + 1 = st.totalFree) := by
  rcases hFree with ⟨hUsable, hLinks, hFlatNd, hFlatRng, hDisjRes, hLenTotal⟩
  have hUsableTrue : isValidUsableSize st.db.usableSize = true :=
    (isValidUsableSize_iff _).mpr hUsable
  cases trunks with
  | nil =>
      have hFirst0 : st.firstTrunk = 0 := hLinks
      have hTotal0 : st.totalFree = 0 := by
        simp [flattenFreeList] at hLenTotal; omega
      have hOwnFresh := ownAllocFresh_preserves_inv
        { pageCount := st.db.pageCount, reserved := reserved, free := [] } hOwn
      rcases hOwnFresh with ⟨hOwn', _, hNewNotRes, _⟩
      refine ⟨{ db := st.db.extendPage.1, firstTrunk := 0, totalFree := 0 },
        st.db.pageCount + 1, [], ?_, ?_, ?_, hNewNotRes, ?_, ?_, ?_⟩
      · unfold allocPage
        simp only [hUsableTrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hFirst0, beq_self_eq_true, hTotal0, bne_self_eq_false,
          show ¬ (st.db.pageCount + 1 ≥ UInt32.size) by omega]
        rfl
      · refine ⟨hUsable, rfl, List.nodup_nil, ?_, ?_, rfl⟩
        · intro q hq; cases hq
        · intro q _ hq; cases hq
      · simpa [ownAllocFresh, FreeListDb.extendPage, flattenFreeList] using hOwn'
      · simp [flattenFreeList]
      · intro _; exact ⟨rfl, rfl, rfl⟩
      · intro hNe; exact absurd hFirst0 hNe
  | cons t rest =>
      rcases hLinks with ⟨hFirstEq, htPos, htLe, hNxtLe, hReadT, hRestLinks⟩
      have hFirstNe0 : st.firstTrunk ≠ 0 := by omega
      have htNe0 : t.page ≠ 0 := by omega
      have hTotalPos : st.totalFree ≥ 1 := by
        simp only [flattenFreeList, List.length_append, List.length_cons] at hLenTotal
        omega
      have hNxtNeT : t.nextTrunk ≠ t.page := by
        intro hEq
        cases rest with
        | nil =>
            have : t.nextTrunk = 0 := hRestLinks
            omega
        | cons t2 rest2 =>
            rcases hRestLinks with ⟨hEq2, _⟩
            simp only [flattenFreeList, List.nodup_append, List.nodup_cons] at hFlatNd
            exact hFlatNd.2.2 t.page (by simp) t2.page (by simp) (by omega)
      have hGuardT : (st.totalFree == 0 || decide (t.page > st.db.pageCount)) = false := by
        rw [Bool.eq_false_iff]; intro h
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h; omega
      have hNextGuard : (decide (t.nextTrunk > st.db.pageCount) || (t.nextTrunk == t.page)) = false := by
        rw [Bool.eq_false_iff]; intro h
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h; omega
      cases hLast : t.leaves.getLast? with
      | none =>
          have hLeavesNil : t.leaves = [] := List.getLast?_eq_none_iff.mp hLast
          have hNewTotalLen : (flattenFreeList rest).length = st.totalFree - 1 := by
            simp only [flattenFreeList, hLeavesNil, List.cons_append, List.nil_append,
              List.length_cons] at hLenTotal
            omega
          have hNextZeroIff :
              ((t.nextTrunk == 0 && (st.totalFree - 1 != 0)) ||
               (t.nextTrunk != 0 && (st.totalFree - 1 == 0))) = false := by
            rw [Bool.eq_false_iff]
            intro h
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
            rcases h with ⟨hNxt0, hTotNe0⟩ | ⟨hNxtNe0, hTot0⟩
            · cases rest with
              | nil => simp [flattenFreeList] at hNewTotalLen; omega
              | cons t2 _ => rcases hRestLinks with ⟨hEq2, hPos2, _⟩; omega
            · cases rest with
              | nil => have : t.nextTrunk = 0 := hRestLinks; exact hNxtNe0 this
              | cons t2 _ =>
                  simp only [flattenFreeList, List.length_append, List.length_cons] at hNewTotalLen
                  omega
          have hOwnStep := ownAllocFromFree_preserves_inv
            { pageCount := st.db.pageCount, reserved := reserved, free := flattenFreeList (t :: rest) }
            t.page hOwn (by simp [flattenFreeList])
          rcases hOwnStep with ⟨hOwn', htNotRes, _, _⟩
          have hEraseEq : (flattenFreeList (t :: rest)).erase t.page = flattenFreeList rest := by
            simp [flattenFreeList, hLeavesNil]
          simp only [flattenFreeList, hLeavesNil, List.cons_append, List.nil_append,
            List.nodup_cons] at hFlatNd
          rcases hFlatNd with ⟨htNotRest, hRestNd⟩
          refine ⟨{ db := st.db, firstTrunk := t.nextTrunk, totalFree := st.totalFree - 1 },
            t.page, rest, ?_, ?_, ?_, htNotRes, htNotRest, ?_, ?_⟩
          · unfold allocPage
            simp only [hUsableTrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              hFirstEq, beq_false_of_ne htNe0, hGuardT, hReadT, hNextGuard, hLast, hNextZeroIff]
          · refine ⟨hUsable, hRestLinks, hRestNd, ?_, ?_, hNewTotalLen⟩
            · intro q hq; exact hFlatRng q (by simp [flattenFreeList, hq])
            · intro q hq hqR
              rcases List.mem_cons.mp hq with rfl | hqRes
              · exact htNotRest hqR
              · exact hDisjRes q hqRes (by simp [flattenFreeList, hqR])
          · simpa [ownAllocFromFree, hEraseEq] using hOwn'
          · intro h0; exact absurd h0 hFirstNe0
          · intro _; exact ⟨by simp [flattenFreeList], rfl, by dsimp only; omega⟩
      | some leaf =>
          have hSplit := getLast?_eq_some_iff_dropLast hLast
          have hLeafInFlat : leaf ∈ flattenFreeList (t :: rest) := by
            simp only [flattenFreeList, List.mem_append, List.mem_cons]
            rw [hSplit]; simp
          have hLeafRng : 1 ≤ leaf ∧ leaf ≤ st.db.pageCount := hFlatRng leaf hLeafInFlat
          have hLeafNeT : leaf ≠ t.page := by
            simp only [flattenFreeList, List.nodup_append, List.nodup_cons] at hFlatNd
            intro hEq
            exact hFlatNd.1.1 (by rw [hSplit]; simp [hEq])
          let t' : TrunkEntry := { page := t.page, nextTrunk := t.nextTrunk, leaves := t.leaves.dropLast }
          let db' := st.db.setPage t.page (encodeTrunkPage st.db.usableSize t.nextTrunk t.leaves.dropLast)
          have hLeavesMax := readTrunkPage_leaves_le_max hReadT
          have hDropMax : t.leaves.dropLast.length ≤ freelistMaxLeaves st.db.usableSize := by
            have : t.leaves.dropLast.length ≤ t.leaves.length := by rw [hSplit]; simp
            omega
          have hDropLt : ∀ x, x ∈ t.leaves.dropLast → x < UInt32.size := by
            intro x hx
            have hxIn : x ∈ flattenFreeList (t :: rest) := by
              simp only [flattenFreeList, List.mem_append, List.mem_cons]
              rw [hSplit]; simp [hx]
            have := (hFlatRng x hxIn).2
            omega
          have hReadNew := readTrunkPage_setPage_encodeTrunkPage st.db t.page t.nextTrunk
            t.leaves.dropLast hUsable (by omega) hDropMax hDropLt
          have htNotRest : t.page ∉ flattenFreeList rest := by
            simp only [flattenFreeList, List.nodup_append] at hFlatNd
            intro h; exact hFlatNd.2.2 t.page (by simp) t.page h rfl
          have hRestLinks' := trunkChainLinks_setPage_not_mem st.db t.nextTrunk t.page rest
            (encodeTrunkPage st.db.usableSize t.nextTrunk t.leaves.dropLast) hRestLinks htNotRest
          have hFlatNd' : (flattenFreeList (t' :: rest)).Nodup ∧ leaf ∉ flattenFreeList (t' :: rest) := by
            simp only [flattenFreeList, t', List.nodup_append, List.nodup_cons] at hFlatNd ⊢
            have hTLeavesNd : (t.leaves.dropLast ++ [leaf]).Nodup := by
              rw [← hSplit]; exact hFlatNd.1.2
            have hTNotLeaves : t.page ∉ t.leaves.dropLast ++ [leaf] := by
              rw [← hSplit]; exact hFlatNd.1.1
            rw [List.nodup_append] at hTLeavesNd
            simp only [List.mem_append, List.mem_singleton, not_or] at hTNotLeaves
            refine ⟨⟨⟨hTNotLeaves.1, hTLeavesNd.1⟩, hFlatNd.2.1, ?_⟩, ?_⟩
            · intro a ha b hb hEq
              have ha' : a ∈ t.page :: t.leaves := by
                rcases List.mem_cons.mp ha with rfl | haL
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (by rw [hSplit]; exact List.mem_append_left _ haL)
              exact hFlatNd.2.2 a ha' b hb hEq
            · simp only [List.mem_append, List.mem_cons, not_or]
              refine ⟨⟨hLeafNeT, ?_⟩, ?_⟩
              · intro hIn
                exact hTLeavesNd.2.2 leaf hIn leaf (by simp) rfl
              · intro hIn
                exact hFlatNd.2.2 leaf (by rw [hSplit]; simp) leaf hIn rfl
          have hDropLen : t.leaves.length = t.leaves.dropLast.length + 1 := by
            have := congrArg List.length hSplit
            simp only [List.length_append, List.length_cons, List.length_nil] at this
            exact this
          have hNewLen : (flattenFreeList (t' :: rest)).length = st.totalFree - 1 := by
            simp only [flattenFreeList, t', List.length_append, List.length_cons] at hLenTotal ⊢
            omega
          have hMemEq : ∀ q, q ∈ flattenFreeList (t' :: rest) ↔
              q ∈ (flattenFreeList (t :: rest)).erase leaf := by
            intro q
            rw [mem_erase_iff_of_nodup hFlatNd]
            have hInLeaves : q ∈ t.leaves ↔ q ∈ t.leaves.dropLast ∨ q = leaf := by
              have := congrArg (q ∈ ·) hSplit
              simp only [List.mem_append, List.mem_singleton] at this
              exact eq_iff_iff.mp this
            simp only [flattenFreeList, t', List.mem_append, List.mem_cons, hInLeaves]
            constructor
            · rintro ((rfl | hqD) | hqR)
              · exact ⟨Ne.symm hLeafNeT, Or.inl (Or.inl rfl)⟩
              · refine ⟨?_, Or.inl (Or.inr (Or.inl hqD))⟩
                intro hEq; subst hEq; exact hFlatNd'.2 (by simp [flattenFreeList, t', hqD])
              · refine ⟨?_, Or.inr hqR⟩
                intro hEq; subst hEq; exact hFlatNd'.2 (by simp [flattenFreeList, t', hqR])
            · rintro ⟨hqNe, (rfl | (hqD | rfl)) | hqR⟩
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr hqD)
              · exact absurd rfl hqNe
              · exact Or.inr hqR
          have hOwnStep := ownAllocFromFree_preserves_inv
            { pageCount := st.db.pageCount, reserved := reserved, free := flattenFreeList (t :: rest) }
            leaf hOwn hLeafInFlat
          rcases hOwnStep with ⟨⟨hResNd', _, hResRng', hFreeRng', hDisj', hCov'⟩, hLeafNotRes, _, _⟩
          have hOwn' : OwnershipInv db'.pageCount (leaf :: reserved) (flattenFreeList (t' :: rest)) := by
            refine ⟨hResNd', hFlatNd'.1, hResRng', ?_, ?_, ?_⟩
            · intro q hq; exact hFreeRng' q ((hMemEq q).mp hq)
            · intro q hq hqF; exact hDisj' q hq ((hMemEq q).mp hqF)
            · intro q h1 h2
              rcases hCov' q h1 h2 with h | h
              · exact Or.inl h
              · exact Or.inr ((hMemEq q).mpr h)
          refine ⟨{ db := db', firstTrunk := t.page, totalFree := st.totalFree - 1 },
            leaf, t' :: rest, ?_, ?_, hOwn', hLeafNotRes, hFlatNd'.2, ?_, ?_⟩
          · unfold allocPage
            simp only [hUsableTrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              hFirstEq, beq_false_of_ne htNe0, hGuardT, hReadT, hNextGuard, hLast,
              show (leaf == 0 || decide (leaf > st.db.pageCount) || (leaf == t.page)) = false by
                rw [Bool.eq_false_iff]; intro h
                simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h; omega]
            rfl
          · refine ⟨hUsable, ⟨rfl, htPos, htLe, hNxtLe, hReadNew, hRestLinks'⟩,
              hFlatNd'.1, hOwn'.2.2.2.1, hOwn'.2.2.2.2.1, hNewLen⟩
          · intro h0; exact absurd h0 hFirstNe0
          · intro _; exact ⟨hLeafInFlat, rfl, by dsimp only; omega⟩

/-! ### `free_preserves_ownership` -/

theorem free_preserves_ownership
    (st : FreeListState) (reserved : List Nat) (trunks : List TrunkEntry) (p : Nat)
    (hFree : FreeListInv st.db st.firstTrunk st.totalFree reserved trunks)
    (hOwn : OwnershipInv st.db.pageCount reserved (flattenFreeList trunks))
    (hCap : st.db.pageCount < UInt32.size)
    (hpRes : p ∈ reserved) :
    ∃ st' trunks',
      freePage st p = .ok st' ∧
      FreeListInv st'.db st'.firstTrunk st'.totalFree (reserved.erase p) trunks' ∧
      OwnershipInv st'.db.pageCount (reserved.erase p) (flattenFreeList trunks') ∧
      p ∉ flattenFreeList trunks ∧
      p ∈ flattenFreeList trunks' ∧
      p ∉ reserved.erase p ∧
      st'.db.pageCount = st.db.pageCount ∧
      st'.totalFree = st.totalFree + 1 := by
  rcases hFree with ⟨hUsable, hLinks, hFlatNd, hFlatRng, hDisjRes, hLenTotal⟩
  have hUsableTrue : isValidUsableSize st.db.usableSize = true :=
    (isValidUsableSize_iff _).mpr hUsable
  have hpRng : 1 ≤ p ∧ p ≤ st.db.pageCount := hOwn.2.2.1 p hpRes
  have hpNotFree : p ∉ flattenFreeList trunks := hDisjRes p hpRes
  have hTotPages := ownershipInv_total_pages hOwn
  have hResPos : reserved.length ≥ 1 := by
    cases reserved with
    | nil => cases hpRes
    | cons _ _ => simp
  have hTotalLt : st.totalFree < st.db.pageCount := by omega
  have hGuardFalse : (p == 0 || decide (p > st.db.pageCount) || decide (st.totalFree ≥ st.db.pageCount)) = false := by
    rw [Bool.eq_false_iff]; intro h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h; omega
  have hOwnStep := ownFree_preserves_inv
    { pageCount := st.db.pageCount, reserved := reserved, free := flattenFreeList trunks }
    p hOwn hpRes
  rcases hOwnStep with ⟨⟨hResNd', hFreeNd', hResRng', hFreeRng', hDisj', hCov'⟩, _, hpNotRes', _⟩
  cases trunks with
  | nil =>
      have hFirst0 : st.firstTrunk = 0 := hLinks
      have hTotal0 : st.totalFree = 0 := by simp [flattenFreeList] at hLenTotal; omega
      let tNew : TrunkEntry := { page := p, nextTrunk := 0, leaves := [] }
      let db' := st.db.setPage p (encodeTrunkPage st.db.usableSize 0 [])
      have hReadNew := readTrunkPage_setPage_encodeTrunkPage st.db p 0 []
        hUsable (by change 0 < 4294967296; omega) (Nat.zero_le _) (fun _ h => by cases h)
      have hOwn' : OwnershipInv db'.pageCount (reserved.erase p) (flattenFreeList [tNew]) :=
        ⟨hResNd', hFreeNd', hResRng', hFreeRng', hDisj', hCov'⟩
      refine ⟨{ db := db', firstTrunk := p, totalFree := 1 }, [tNew], ?_, ?_, hOwn',
        hpNotFree, by simp [flattenFreeList, tNew], hpNotRes', rfl, by dsimp only; omega⟩
      · unfold freePage
        simp only [hUsableTrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hGuardFalse]
        simp only [hFirst0, beq_self_eq_true, ↓reduceIte, hTotal0, bne_self_eq_false,
          Bool.false_eq_true]
        rfl
      · refine ⟨hUsable, ⟨rfl, hpRng.1, hpRng.2, Nat.zero_le _, hReadNew, rfl⟩,
          hOwn'.2.1, hOwn'.2.2.2.1, hOwn'.2.2.2.2.1, by simp [flattenFreeList, tNew]⟩
  | cons t rest =>
      rcases hLinks with ⟨hFirstEq, htPos, htLe, hNxtLe, hReadT, hRestLinks⟩
      have htNe0 : t.page ≠ 0 := by omega
      have hTotalPos : st.totalFree ≥ 1 := by
        simp only [flattenFreeList, List.length_append, List.length_cons] at hLenTotal; omega
      have hpNeT : p ≠ t.page := fun hEq => hpNotFree (by simp [flattenFreeList, hEq])
      have hGuard2False :
          (st.totalFree == 0 || (p == t.page) || decide (t.page > st.db.pageCount)) = false := by
        rw [Bool.eq_false_iff]; intro h
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h; omega
      by_cases hRoom : t.leaves.length < freelistMaxLeaves st.db.usableSize
      · let t' : TrunkEntry := { page := t.page, nextTrunk := t.nextTrunk, leaves := t.leaves ++ [p] }
        let db' := st.db.setPage t.page (encodeTrunkPage st.db.usableSize t.nextTrunk (t.leaves ++ [p]))
        have hNewLeavesLe : (t.leaves ++ [p]).length ≤ freelistMaxLeaves st.db.usableSize := by
          simp; omega
        have hNewLeavesLt : ∀ x, x ∈ t.leaves ++ [p] → x < UInt32.size := by
          intro x hx
          rcases List.mem_append.mp hx with hxL | hxP
          · have := (hFlatRng x (by simp [flattenFreeList, hxL])).2; omega
          · simp at hxP; subst hxP; omega
        have hReadNew := readTrunkPage_setPage_encodeTrunkPage st.db t.page t.nextTrunk
          (t.leaves ++ [p]) hUsable (by omega) hNewLeavesLe hNewLeavesLt
        have htNotRest : t.page ∉ flattenFreeList rest := by
          simp only [flattenFreeList, List.nodup_append] at hFlatNd
          intro h; exact hFlatNd.2.2 t.page (by simp) t.page h rfl
        have hRestLinks' := trunkChainLinks_setPage_not_mem st.db t.nextTrunk t.page rest
          (encodeTrunkPage st.db.usableSize t.nextTrunk (t.leaves ++ [p])) hRestLinks htNotRest
        have hFlatNd' : (flattenFreeList (t' :: rest)).Nodup := by
          simp only [flattenFreeList, t', List.nodup_append, List.nodup_cons] at hFlatNd ⊢
          refine ⟨⟨?_, ?_⟩, hFlatNd.2.1, ?_⟩
          · simp only [List.mem_append, List.mem_singleton, not_or]
            exact ⟨hFlatNd.1.1, Ne.symm hpNeT⟩
          · refine ⟨hFlatNd.1.2, ⟨by simp, List.nodup_nil⟩, fun a ha b hb hEq => ?_⟩
            simp at hb; subst hb; subst hEq
            exact hpNotFree (by simp [flattenFreeList, ha])
          · intro a ha b hb hEq
            subst hEq
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | haL | rfl
            · exact hFlatNd.2.2 t.page (by simp) t.page hb rfl
            · exact hFlatNd.2.2 a (List.mem_cons_of_mem _ haL) a hb rfl
            · exact hpNotFree (by simp [flattenFreeList, hb])
        have hMemEq : ∀ q, q ∈ flattenFreeList (t' :: rest) ↔
            q ∈ p :: flattenFreeList (t :: rest) := by
          intro q
          simp only [flattenFreeList, t', List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ((rfl | hqL | rfl) | hqR)
            · exact Or.inr (Or.inl (Or.inl rfl))
            · exact Or.inr (Or.inl (Or.inr hqL))
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hqR)
          · rintro (rfl | (rfl | hqL) | hqR)
            · exact Or.inl (Or.inr (Or.inr rfl))
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr (Or.inl hqL))
            · exact Or.inr hqR
        have hOwn' : OwnershipInv db'.pageCount (reserved.erase p) (flattenFreeList (t' :: rest)) := by
          refine ⟨hResNd', hFlatNd', hResRng', ?_, ?_, ?_⟩
          · intro q hq; exact hFreeRng' q ((hMemEq q).mp hq)
          · intro q hq hqF; exact hDisj' q hq ((hMemEq q).mp hqF)
          · intro q h1 h2
            rcases hCov' q h1 h2 with h | h
            · exact Or.inl h
            · exact Or.inr ((hMemEq q).mpr h)
        have hNewLen : (flattenFreeList (t' :: rest)).length = st.totalFree + 1 := by
          simp only [flattenFreeList, t', List.length_append, List.length_cons,
            List.length_nil] at hLenTotal ⊢
          omega
        refine ⟨{ db := db', firstTrunk := t.page, totalFree := st.totalFree + 1 },
          t' :: rest, ?_, ?_, hOwn', hpNotFree, by simp [flattenFreeList, t'], hpNotRes', rfl, rfl⟩
        · unfold freePage
          simp only [hUsableTrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            hGuardFalse, hFirstEq, beq_false_of_ne htNe0, hGuard2False, hReadT, hRoom]
          rfl
        · refine ⟨hUsable, ⟨rfl, htPos, htLe, hNxtLe, hReadNew, hRestLinks'⟩,
            hFlatNd', hOwn'.2.2.2.1, hOwn'.2.2.2.2.1, hNewLen⟩
      · let tNew : TrunkEntry := { page := p, nextTrunk := t.page, leaves := [] }
        let db' := st.db.setPage p (encodeTrunkPage st.db.usableSize t.page [])
        have hReadNew := readTrunkPage_setPage_encodeTrunkPage st.db p t.page []
          hUsable (by omega) (Nat.zero_le _) (fun _ h => by cases h)
        have hOldLinks' := trunkChainLinks_setPage_not_mem st.db t.page p (t :: rest)
          (encodeTrunkPage st.db.usableSize t.page [])
          ⟨rfl, htPos, htLe, hNxtLe, hReadT, hRestLinks⟩ hpNotFree
        have hFlatEq : flattenFreeList (tNew :: t :: rest) = p :: flattenFreeList (t :: rest) := by
          simp [flattenFreeList, tNew]
        have hOwn' : OwnershipInv db'.pageCount (reserved.erase p) (flattenFreeList (tNew :: t :: rest)) := by
          rw [hFlatEq]
          exact ⟨hResNd', hFreeNd', hResRng', hFreeRng', hDisj', hCov'⟩
        refine ⟨{ db := db', firstTrunk := p, totalFree := st.totalFree + 1 },
          tNew :: t :: rest, ?_, ?_, hOwn', hpNotFree, by simp [hFlatEq], hpNotRes', rfl, rfl⟩
        · unfold freePage
          simp only [hUsableTrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            hGuardFalse, hFirstEq, beq_false_of_ne htNe0, hGuard2False, hReadT, hRoom]
          rfl
        · refine ⟨hUsable, ⟨rfl, hpRng.1, hpRng.2, htLe, hReadNew, hOldLinks'⟩,
            hOwn'.2.1, hOwn'.2.2.2.1, hOwn'.2.2.2.2.1, by simp [hFlatEq, hLenTotal]⟩

/-! ### `alloc_free_no_leak` -/

/-- No double allocation, no double free, no trunk/leaf aliasing, and exact page
    conservation across `allocPage` and `freePage`. -/
theorem alloc_free_no_leak
    (st : FreeListState) (reserved : List Nat) (trunks : List TrunkEntry)
    (hFree : FreeListInv st.db st.firstTrunk st.totalFree reserved trunks)
    (hOwn : OwnershipInv st.db.pageCount reserved (flattenFreeList trunks))
    (hCap : st.db.pageCount + 1 < UInt32.size) :
    (∃ st' p trunks',
      allocPage st = .ok (st', p) ∧
      (flattenFreeList trunks').Nodup ∧
      p ∉ reserved ∧
      p ∈ p :: reserved ∧
      p ∉ flattenFreeList trunks' ∧
      (p :: reserved).length + st'.totalFree = st'.db.pageCount) ∧
    (∀ p, p ∈ reserved →
      ∃ st' trunks',
        freePage st p = .ok st' ∧
        (flattenFreeList trunks').Nodup ∧
        p ∉ flattenFreeList trunks ∧
        p ∈ flattenFreeList trunks' ∧
        p ∉ reserved.erase p ∧
        (reserved.erase p).length + st'.totalFree = st'.db.pageCount) := by
  constructor
  · rcases alloc_preserves_ownership st reserved trunks hFree hOwn hCap with
      ⟨st', p, trunks', hAlloc, hFree', hOwn', hpNotRes, hpNotFree', _, _⟩
    have hCons := ownershipInv_total_pages hOwn'
    rw [hFree'.2.2.2.2.2] at hCons
    exact ⟨st', p, trunks', hAlloc, hFree'.2.2.1, hpNotRes, by simp, hpNotFree', hCons⟩
  · intro p hpRes
    rcases free_preserves_ownership st reserved trunks p hFree hOwn (by omega) hpRes with
      ⟨st', trunks', hFreeOp, hFree', hOwn', hpNotFree, hpInFree', hpNotRes', _, _⟩
    have hCons := ownershipInv_total_pages hOwn'
    rw [hFree'.2.2.2.2.2] at hCons
    exact ⟨st', trunks', hFreeOp, hFree'.2.2.1, hpNotFree, hpInFree', hpNotRes', hCons⟩

end VSqlite.Proofs.BTree
