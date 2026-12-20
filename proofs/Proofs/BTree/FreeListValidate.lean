/-
  Kernel-checked Lean 4 proofs for SQLite3 freelist trunk/leaf validation:
  soundness, completeness, and cycle/duplicate/aliasing rejection
  (`Proofs.BTree.FreeListValidate`).
  Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/
import Specs.BTree.FreeList
import Proofs.BTree.Ownership
import Proofs.BTree.OverflowValidate

namespace VSqlite.Proofs.BTree

open VSqlite.Specs (Error)
open VSqlite.Specs.BTree

/-! ### `validateTrunkLeaves` Soundness & Completeness -/

private theorem validateTrunkLeaves_error_eq_corrupt
    (pageCount : Nat) (leaves reserved seen : List Nat) (e : Error)
    (hErr : validateTrunkLeaves pageCount leaves reserved seen = .error e) :
    e = .corrupt := by
  induction leaves generalizing seen with
  | nil =>
      simp [validateTrunkLeaves] at hErr
  | cons l rest ih =>
      unfold validateTrunkLeaves at hErr
      split at hErr
      · cases hErr; rfl
      · exact ih (l :: seen) hErr

theorem validateTrunkLeaves_sound
    (pageCount : Nat) (leaves reserved seen seen' : List Nat)
    (hOk : validateTrunkLeaves pageCount leaves reserved seen = .ok seen') :
    leaves.Nodup ∧
    allInRange pageCount leaves ∧
    Disjoint reserved leaves ∧
    Disjoint seen leaves ∧
    (∀ q, q ∈ seen' ↔ q ∈ leaves ∨ q ∈ seen) := by
  induction leaves generalizing seen with
  | nil =>
      simp only [validateTrunkLeaves, Except.ok.injEq] at hOk
      subst hOk
      refine ⟨List.nodup_nil, ?_, ?_, ?_, ?_⟩
      · intro p hp; cases hp
      · intro p _ hp; cases hp
      · intro p _ hp; cases hp
      · intro q; simp
  | cons l rest ih =>
      unfold validateTrunkLeaves at hOk
      split at hOk
      · cases hOk
      · rename_i hCond
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem,
          not_or] at hCond
        rcases hCond with ⟨⟨⟨hlNe0, hlLe⟩, hlNotRes⟩, hlNotSeen⟩
        have hl1 : 1 ≤ l := by omega
        have hlLe' : l ≤ pageCount := by omega
        rcases ih (l :: seen) hOk with ⟨hRestNd, hRestRng, hRestDisjRes, hRestDisjSeen, hMem⟩
        have hlNotRest : l ∉ rest := fun h => hRestDisjSeen l (by simp) h
        refine ⟨List.nodup_cons.mpr ⟨hlNotRest, hRestNd⟩, ?_, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hpRest
          · exact ⟨hl1, hlLe'⟩
          · exact hRestRng p hpRest
        · intro p hpRes hpMem
          rcases List.mem_cons.mp hpMem with rfl | hpRest
          · exact hlNotRes hpRes
          · exact hRestDisjRes p hpRes hpRest
        · intro p hpSeen hpMem
          rcases List.mem_cons.mp hpMem with rfl | hpRest
          · exact hlNotSeen hpSeen
          · exact hRestDisjSeen p (List.mem_cons_of_mem l hpSeen) hpRest
        · intro q
          rw [hMem q]
          simp only [List.mem_cons]
          constructor
          · rintro (h | rfl | h)
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr h
          · rintro ((rfl | h) | h)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)

theorem validateTrunkLeaves_complete
    (pageCount : Nat) (leaves reserved seen : List Nat)
    (hNd : leaves.Nodup)
    (hRng : allInRange pageCount leaves)
    (hDisjRes : Disjoint reserved leaves)
    (hDisjSeen : Disjoint seen leaves) :
    ∃ seen', validateTrunkLeaves pageCount leaves reserved seen = .ok seen' ∧
      (∀ q, q ∈ seen' ↔ q ∈ leaves ∨ q ∈ seen) := by
  induction leaves generalizing seen with
  | nil =>
      exact ⟨seen, rfl, fun q => by simp⟩
  | cons l rest ih =>
      rw [List.nodup_cons] at hNd
      rcases hNd with ⟨hlNotRest, hRestNd⟩
      have hlRng : 1 ≤ l ∧ l ≤ pageCount := hRng l (by simp)
      have hlNotRes : l ∉ reserved := fun h => hDisjRes l h (by simp)
      have hlNotSeen : l ∉ seen := fun h => hDisjSeen l h (by simp)
      have hCondFalse :
          (l == 0 || decide (l > pageCount) || reserved.contains l || seen.contains l) = false := by
        rw [Bool.eq_false_iff]
        intro h
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at h
        rcases h with (((h0 | hGt) | hRes) | hSeen)
        · omega
        · omega
        · exact hlNotRes hRes
        · exact hlNotSeen hSeen
      have hRestRng : allInRange pageCount rest := fun p hp => hRng p (List.mem_cons_of_mem l hp)
      have hRestDisjRes : Disjoint reserved rest :=
        fun p hpRes hp => hDisjRes p hpRes (List.mem_cons_of_mem l hp)
      have hRestDisjSeen : Disjoint (l :: seen) rest := by
        intro p hpMem hpRest
        rcases List.mem_cons.mp hpMem with rfl | hpSeen
        · exact hlNotRest hpRest
        · exact hDisjSeen p hpSeen (List.mem_cons_of_mem l hpRest)
      rcases ih (l :: seen) hRestNd hRestRng hRestDisjRes hRestDisjSeen with ⟨seen', hOk, hMem⟩
      refine ⟨seen', ?_, ?_⟩
      · unfold validateTrunkLeaves
        simp only [hCondFalse, Bool.false_eq_true, ↓reduceIte]
        exact hOk
      · intro q
        rw [hMem q]
        simp only [List.mem_cons]
        constructor
        · rintro (h | rfl | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr h
        · rintro ((rfl | h) | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)

/-! ### `validateFreelistAux` Soundness & Completeness -/

private theorem validateFreelistAux_error_eq_corrupt
    (db : FreeListDb) (cur fuel : Nat) (reserved seen : List Nat) (e : Error)
    (hErr : validateFreelistAux db cur fuel reserved seen = .error e) :
    e = .corrupt := by
  induction fuel generalizing cur seen with
  | zero =>
      unfold validateFreelistAux at hErr
      split at hErr
      · cases hErr
      · cases hErr; rfl
  | succ fuel' ih =>
      unfold validateFreelistAux at hErr
      by_cases hZero : cur = 0
      · subst hZero; simp at hErr
      · have hCurNe0 : (cur == 0) = false := beq_false_of_ne hZero
        simp only [hCurNe0, Bool.false_eq_true, ↓reduceIte] at hErr
        by_cases hBad : (decide (cur > db.pageCount) || reserved.contains cur || seen.contains cur) = true
        · simp only [hBad] at hErr; cases hErr; rfl
        · simp only [hBad] at hErr
          cases hRead : readTrunkPage db cur with
          | none =>
              rw [hRead] at hErr; dsimp only at hErr; cases hErr; rfl
          | some pair =>
              rcases pair with ⟨nxt, leaves⟩
              rw [hRead] at hErr; dsimp only at hErr
              by_cases hNxtGt : nxt > db.pageCount
              · simp only [hNxtGt, ↓reduceIte] at hErr; cases hErr; rfl
              · simp only [hNxtGt, ↓reduceIte] at hErr
                cases hLeaves : validateTrunkLeaves db.pageCount leaves reserved (cur :: seen) with
                | error e' =>
                    rw [hLeaves] at hErr; dsimp only at hErr
                    cases hErr
                    exact validateTrunkLeaves_error_eq_corrupt _ _ _ _ _ hLeaves
                | ok seen' =>
                    rw [hLeaves] at hErr; dsimp only at hErr
                    cases hRec : validateFreelistAux db nxt fuel' reserved seen' with
                    | error e' =>
                        rw [hRec] at hErr; dsimp only at hErr
                        cases hErr
                        exact ih nxt seen' hRec
                    | ok rest =>
                        rw [hRec] at hErr; dsimp only at hErr; cases hErr

theorem validateFreelist_error_eq_corrupt
    (db : FreeListDb) (firstTrunk expectedTotal fuel : Nat) (reserved : List Nat) (e : Error)
    (hErr : validateFreelist db firstTrunk expectedTotal fuel reserved = .error e) :
    e = .corrupt := by
  unfold validateFreelist at hErr
  split at hErr
  · cases hErr; rfl
  · cases hAux : validateFreelistAux db firstTrunk fuel reserved [] with
    | error e' =>
        rw [hAux] at hErr; dsimp only at hErr
        cases hErr
        exact validateFreelistAux_error_eq_corrupt _ _ _ _ _ _ hAux
    | ok trunks =>
        rw [hAux] at hErr; dsimp only at hErr
        split at hErr
        · cases hErr
        · cases hErr; rfl

theorem validateFreelistAux_sound
    (db : FreeListDb) (cur fuel : Nat) (reserved seen : List Nat) (trunks : List TrunkEntry)
    (hOk : validateFreelistAux db cur fuel reserved seen = .ok trunks) :
    TrunkChainLinks db cur trunks ∧
    (flattenFreeList trunks).Nodup ∧
    allInRange db.pageCount (flattenFreeList trunks) ∧
    Disjoint reserved (flattenFreeList trunks) ∧
    Disjoint seen (flattenFreeList trunks) := by
  induction fuel generalizing cur seen trunks with
  | zero =>
      unfold validateFreelistAux at hOk
      split at hOk
      · rename_i hZero
        have hCur0 : cur = 0 := beq_iff_eq.mp hZero
        cases hOk
        refine ⟨hCur0, List.nodup_nil, ?_, ?_, ?_⟩
        · intro p hp; cases hp
        · intro p _ hp; cases hp
        · intro p _ hp; cases hp
      · cases hOk
  | succ fuel' ih =>
      unfold validateFreelistAux at hOk
      by_cases hZero : cur = 0
      · subst hZero
        simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hOk
        subst hOk
        refine ⟨rfl, List.nodup_nil, ?_, ?_, ?_⟩
        · intro p hp; cases hp
        · intro p _ hp; cases hp
        · intro p _ hp; cases hp
      · have hCurNe0 : (cur == 0) = false := beq_false_of_ne hZero
        have hCurPos : 1 ≤ cur := by omega
        simp only [hCurNe0, Bool.false_eq_true, ↓reduceIte] at hOk
        split at hOk
        · cases hOk
        · rename_i hCond
          simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem, not_or] at hCond
          rcases hCond with ⟨⟨hCurLe, hCurNotRes⟩, hCurNotSeen⟩
          have hCurLe' : cur ≤ db.pageCount := by omega
          cases hRead : readTrunkPage db cur with
          | none => rw [hRead] at hOk; dsimp only at hOk; cases hOk
          | some pair =>
              rcases pair with ⟨nxt, leaves⟩
              rw [hRead] at hOk; dsimp only at hOk
              split at hOk
              · cases hOk
              · rename_i hNxtLe
                have hNxtLe' : nxt ≤ db.pageCount := by omega
                cases hLeaves : validateTrunkLeaves db.pageCount leaves reserved (cur :: seen) with
                | error e => rw [hLeaves] at hOk; dsimp only at hOk; cases hOk
                | ok seen' =>
                    rw [hLeaves] at hOk; dsimp only at hOk
                    cases hRec : validateFreelistAux db nxt fuel' reserved seen' with
                    | error e => rw [hRec] at hOk; dsimp only at hOk; cases hOk
                    | ok rest =>
                        rw [hRec] at hOk; dsimp only at hOk
                        cases hOk
                        rcases validateTrunkLeaves_sound _ _ _ _ _ hLeaves with
                          ⟨hLeavesNd, hLeavesRng, hLeavesDisjRes, hLeavesDisjCurSeen, hSeenMem⟩
                        rcases ih nxt seen' rest hRec with
                          ⟨hRestLinks, hRestNd, hRestRng, hRestDisjRes, hRestDisjSeen'⟩
                        have hCurNotLeaves : cur ∉ leaves :=
                          fun h => hLeavesDisjCurSeen cur (by simp) h
                        have hHeadNd : (cur :: leaves).Nodup :=
                          List.nodup_cons.mpr ⟨hCurNotLeaves, hLeavesNd⟩
                        have hDisjHeadRest : Disjoint (cur :: leaves) (flattenFreeList rest) := by
                          intro p hpHead hpRest
                          have hpInSeen' : p ∈ seen' := by
                            rw [hSeenMem p]
                            rcases List.mem_cons.mp hpHead with rfl | hpL
                            · exact Or.inr (by simp)
                            · exact Or.inl hpL
                          exact hRestDisjSeen' p hpInSeen' hpRest
                        refine ⟨⟨rfl, hCurPos, hCurLe', hNxtLe', hRead, hRestLinks⟩, ?_, ?_, ?_, ?_⟩
                        · simp only [flattenFreeList, List.nodup_append]
                          exact ⟨hHeadNd, hRestNd, fun a ha b hb hEq => hDisjHeadRest a ha (hEq ▸ hb)⟩
                        · intro p hp
                          simp only [flattenFreeList, List.mem_append, List.mem_cons] at hp
                          rcases hp with (rfl | hpL) | hpR
                          · exact ⟨hCurPos, hCurLe'⟩
                          · exact hLeavesRng p hpL
                          · exact hRestRng p hpR
                        · intro p hpRes hp
                          simp only [flattenFreeList, List.mem_append, List.mem_cons] at hp
                          rcases hp with (rfl | hpL) | hpR
                          · exact hCurNotRes hpRes
                          · exact hLeavesDisjRes p hpRes hpL
                          · exact hRestDisjRes p hpRes hpR
                        · intro p hpSeen hp
                          simp only [flattenFreeList, List.mem_append, List.mem_cons] at hp
                          rcases hp with (rfl | hpL) | hpR
                          · exact hCurNotSeen hpSeen
                          · exact hLeavesDisjCurSeen p (List.mem_cons_of_mem cur hpSeen) hpL
                          · have hpInSeen' : p ∈ seen' :=
                              (hSeenMem p).mpr (Or.inr (List.mem_cons_of_mem cur hpSeen))
                            exact hRestDisjSeen' p hpInSeen' hpR

theorem validateFreelistAux_complete
    (db : FreeListDb) (cur fuel : Nat) (reserved seen : List Nat) (trunks : List TrunkEntry)
    (hLinks : TrunkChainLinks db cur trunks)
    (hNd : (flattenFreeList trunks).Nodup)
    (hRng : allInRange db.pageCount (flattenFreeList trunks))
    (hDisjRes : Disjoint reserved (flattenFreeList trunks))
    (hDisjSeen : Disjoint seen (flattenFreeList trunks))
    (hFuel : trunks.length ≤ fuel) :
    validateFreelistAux db cur fuel reserved seen = .ok trunks := by
  induction trunks generalizing cur fuel seen with
  | nil =>
      have hCur0 : cur = 0 := hLinks
      subst hCur0
      unfold validateFreelistAux
      simp
  | cons t rest ih =>
      rcases hLinks with ⟨rfl, htPos, htLe, hNxtLe, hRead, hRestLinks⟩
      cases fuel with
      | zero => simp at hFuel
      | succ fuel' =>
          have hFuel' : rest.length ≤ fuel' := by simp at hFuel; omega
          simp only [flattenFreeList, List.nodup_append, List.nodup_cons] at hNd
          rcases hNd with ⟨⟨htNotLeaves, hLeavesNd⟩, hRestNd, hHeadRestDisj⟩
          have htNotRes : t.page ∉ reserved := fun h => hDisjRes t.page h (by simp [flattenFreeList])
          have htNotSeen : t.page ∉ seen := fun h => hDisjSeen t.page h (by simp [flattenFreeList])
          have hCurNe0 : (t.page == 0) = false := beq_false_of_ne (by omega)
          have hCondFalse :
              (decide (t.page > db.pageCount) || reserved.contains t.page || seen.contains t.page) = false := by
            rw [Bool.eq_false_iff]
            intro h
            simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
            rcases h with ((hGt | hRes) | hSeen)
            · omega
            · exact htNotRes hRes
            · exact htNotSeen hSeen
          have hLeavesRng : allInRange db.pageCount t.leaves :=
            fun p hp => hRng p (by simp [flattenFreeList, hp])
          have hLeavesDisjRes : Disjoint reserved t.leaves :=
            fun p hpRes hp => hDisjRes p hpRes (by simp [flattenFreeList, hp])
          have hLeavesDisjCurSeen : Disjoint (t.page :: seen) t.leaves := by
            intro p hpMem hpL
            rcases List.mem_cons.mp hpMem with rfl | hpSeen
            · exact htNotLeaves hpL
            · exact hDisjSeen p hpSeen (by simp [flattenFreeList, hpL])
          rcases validateTrunkLeaves_complete db.pageCount t.leaves reserved (t.page :: seen)
              hLeavesNd hLeavesRng hLeavesDisjRes hLeavesDisjCurSeen with ⟨seen', hLeavesOk, hSeenMem⟩
          have hRestRng : allInRange db.pageCount (flattenFreeList rest) :=
            fun p hp => hRng p (by simp [flattenFreeList, hp])
          have hRestDisjRes : Disjoint reserved (flattenFreeList rest) :=
            fun p hpRes hp => hDisjRes p hpRes (by simp [flattenFreeList, hp])
          have hRestDisjSeen' : Disjoint seen' (flattenFreeList rest) := by
            intro p hpSeen' hpR
            rcases (hSeenMem p).mp hpSeen' with hpL | hpCurSeen
            · exact hHeadRestDisj p (List.mem_cons_of_mem t.page hpL) p hpR rfl
            · rcases List.mem_cons.mp hpCurSeen with rfl | hpSeen
              · exact hHeadRestDisj t.page (by simp) t.page hpR rfl
              · exact hDisjSeen p hpSeen (by simp [flattenFreeList, hpR])
          have hRecOk := ih t.nextTrunk fuel' seen' hRestLinks hRestNd hRestRng hRestDisjRes hRestDisjSeen' hFuel'
          unfold validateFreelistAux
          simp only [hCurNe0, Bool.false_eq_true, ↓reduceIte, hCondFalse, hRead,
            show ¬ (t.nextTrunk > db.pageCount) by omega, hLeavesOk, hRecOk]

/-! ### Top-Level Soundness & Completeness -/

theorem validateFreelist_sound
    (db : FreeListDb) (firstTrunk expectedTotal fuel : Nat) (reserved : List Nat)
    (trunks : List TrunkEntry)
    (hOk : validateFreelist db firstTrunk expectedTotal fuel reserved = .ok trunks) :
    FreeListInv db firstTrunk expectedTotal reserved trunks := by
  unfold validateFreelist at hOk
  split at hOk
  · cases hOk
  · rename_i hUsable
    have hUsableValid : validUsableSize db.usableSize := by
      have : isValidUsableSize db.usableSize = true := by simpa using hUsable
      exact (isValidUsableSize_iff _).mp this
    cases hAux : validateFreelistAux db firstTrunk fuel reserved [] with
    | error e => rw [hAux] at hOk; dsimp only at hOk; cases hOk
    | ok ts =>
        rw [hAux] at hOk; dsimp only at hOk
        split at hOk
        · rename_i hLen
          cases hOk
          rcases validateFreelistAux_sound _ _ _ _ _ _ hAux with
            ⟨hLinks, hNd, hRng, hDisjRes, _⟩
          exact ⟨hUsableValid, hLinks, hNd, hRng, hDisjRes, beq_iff_eq.mp hLen⟩
        · cases hOk

theorem validateFreelist_complete
    (db : FreeListDb) (firstTrunk expectedTotal fuel : Nat) (reserved : List Nat)
    (trunks : List TrunkEntry)
    (hInv : FreeListInv db firstTrunk expectedTotal reserved trunks)
    (hFuel : trunks.length ≤ fuel) :
    validateFreelist db firstTrunk expectedTotal fuel reserved = .ok trunks := by
  rcases hInv with ⟨hUsable, hLinks, hNd, hRng, hDisjRes, hLen⟩
  have hUsableTrue : isValidUsableSize db.usableSize = true :=
    (isValidUsableSize_iff _).mpr hUsable
  have hDisjNil : Disjoint [] (flattenFreeList trunks) := fun _ h => by cases h
  have hAux := validateFreelistAux_complete db firstTrunk fuel reserved [] trunks
    hLinks hNd hRng hDisjRes hDisjNil hFuel
  unfold validateFreelist
  simp [hUsableTrue, hAux, hLen]

/-- Combined soundness and completeness of `validateFreelist` under sufficient fuel. -/
theorem validateFreelist_sound_complete
    (db : FreeListDb) (firstTrunk expectedTotal fuel : Nat) (reserved : List Nat)
    (trunks : List TrunkEntry) (hFuel : trunks.length ≤ fuel) :
    validateFreelist db firstTrunk expectedTotal fuel reserved = .ok trunks ↔
      FreeListInv db firstTrunk expectedTotal reserved trunks :=
  ⟨validateFreelist_sound db firstTrunk expectedTotal fuel reserved trunks,
   fun hInv => validateFreelist_complete db firstTrunk expectedTotal fuel reserved trunks hInv hFuel⟩

/-! ### Cycle, Duplicate, and Aliasing Rejection -/

theorem trunkReachesIn_trans {db : FreeListDb} {k1 k2 a b c : Nat}
    (h1 : TrunkReachesIn db k1 a b) (h2 : TrunkReachesIn db k2 b c) :
    TrunkReachesIn db (k1 + k2) a c := by
  induction k1 generalizing a with
  | zero =>
      simp only [TrunkReachesIn] at h1
      subst h1
      simpa using h2
  | succ k1' ih =>
      rw [Nat.succ_add]
      rcases h1 with ⟨ha1, ha2, nxt, leaves, hRead, hNxtLe, hRest⟩
      exact ⟨ha1, ha2, nxt, leaves, hRead, hNxtLe, ih hRest⟩

private theorem trunkReachesIn_iter_cycle {db : FreeListDb} {m a : Nat}
    (hCyc : TrunkReachesIn db (m + 1) a a) (n : Nat) :
    TrunkReachesIn db (n * (m + 1)) a a := by
  induction n with
  | zero => simp [TrunkReachesIn]
  | succ n' ih =>
      rw [Nat.succ_mul, Nat.add_comm]
      exact trunkReachesIn_trans hCyc ih

private theorem trunkChainLinks_reaches_lt_length {db : FreeListDb} {first a k : Nat}
    {trunks : List TrunkEntry}
    (hLinks : TrunkChainLinks db first trunks)
    (hReach : TrunkReachesIn db k first a)
    (haPos : 1 ≤ a) :
    k < trunks.length := by
  induction k generalizing first trunks with
  | zero =>
      simp only [TrunkReachesIn] at hReach
      subst hReach
      cases trunks with
      | nil =>
          have : first = 0 := hLinks
          omega
      | cons _ _ => simp
  | succ k' ih =>
      rcases hReach with ⟨h1, _, nxt, leaves, hRead, _, hRest⟩
      cases trunks with
      | nil =>
          have : first = 0 := hLinks
          omega
      | cons t rest =>
          rcases hLinks with ⟨rfl, _, _, _, hReadT, hRestLinks⟩
          rw [hReadT] at hRead
          cases hRead
          have hk' := ih hRestLinks hRest
          simp only [List.length_cons]
          omega

theorem trunkChainLinks_deterministic {db : FreeListDb} {first : Nat}
    {t1 t2 : List TrunkEntry}
    (h1 : TrunkChainLinks db first t1) (h2 : TrunkChainLinks db first t2) :
    t1 = t2 := by
  induction t1 generalizing first t2 with
  | nil =>
      have h0 : first = 0 := h1
      subst h0
      cases t2 with
      | nil => rfl
      | cons t rest =>
          rcases h2 with ⟨hEq, hPos, _⟩
          omega
  | cons a rest1 ih =>
      rcases h1 with ⟨rfl, haPos, _, _, hReadA, hRest1⟩
      cases t2 with
      | nil =>
          have h0 : a.page = 0 := h2
          omega
      | cons b rest2 =>
          cases a with
          | mk ap an al =>
            cases b with
            | mk bp bn bl =>
              rcases h2 with ⟨hEq, _, _, _, hReadB, hRest2⟩
              dsimp only at hEq hReadA hReadB hRest1 hRest2
              subst hEq
              rw [hReadA] at hReadB
              cases hReadB
              have hRestEq := ih hRest1 hRest2
              simp [hRestEq]

/-- Any trunk cycle, duplicate trunk/leaf, trunk/leaf aliasing, reserved-page aliasing,
    or out-of-range free page is rejected by `validateFreelist` with `.error .corrupt`. -/
theorem freelist_cycle_or_duplicate_rejected
    (db : FreeListDb) (firstTrunk expectedTotal fuel : Nat) (reserved : List Nat)
    (hBad :
      (∃ a k m, 1 ≤ a ∧ TrunkReachesIn db k firstTrunk a ∧ TrunkReachesIn db (m + 1) a a) ∨
      (∃ trunks, TrunkChainLinks db firstTrunk trunks ∧
        (¬ (flattenFreeList trunks).Nodup ∨
         ¬ Disjoint reserved (flattenFreeList trunks) ∨
         ¬ allInRange db.pageCount (flattenFreeList trunks)))) :
    validateFreelist db firstTrunk expectedTotal fuel reserved = .error .corrupt := by
  cases hRes : validateFreelist db firstTrunk expectedTotal fuel reserved with
  | error e =>
      rw [validateFreelist_error_eq_corrupt _ _ _ _ _ _ hRes]
  | ok trunks =>
      exfalso
      rcases validateFreelist_sound _ _ _ _ _ _ hRes with
        ⟨_, hLinks, hNd, hRng, hDisjRes, _⟩
      rcases hBad with ⟨a, k, m, haPos, hReach, hCyc⟩ | ⟨trunks', hLinks', hViol⟩
      · have hLong := trunkReachesIn_trans hReach (trunkReachesIn_iter_cycle hCyc (trunks.length + 1))
        have hLt := trunkChainLinks_reaches_lt_length hLinks hLong haPos
        have : (trunks.length + 1) * (m + 1) ≥ trunks.length + 1 :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
        omega
      · have hEq := trunkChainLinks_deterministic hLinks hLinks'
        subst hEq
        rcases hViol with hNotNd | hNotDisj | hNotRng
        · exact hNotNd hNd
        · exact hNotDisj hDisjRes
        · exact hNotRng hRng

end VSqlite.Proofs.BTree
