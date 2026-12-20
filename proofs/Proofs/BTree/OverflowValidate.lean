/-
  Kernel-checked Lean 4 proofs for bounded overflow-chain validation and payload
  materialization (`Proofs.BTree.OverflowValidate`).
  Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/
import Specs.BTree.Overflow

namespace VSqlite.Proofs.BTree

open VSqlite.Specs (Error)
open VSqlite.Specs.BTree

/-! ### Basic List & Arithmetic Helpers -/

theorem isValidUsableSize_iff (u : Nat) :
    isValidUsableSize u = true ↔ validUsableSize u := by
  simp [isValidUsableSize, validUsableSize]

private theorem nodup_length_le_of_subset :
    ∀ {α : Type} [DecidableEq α] (l m : List α),
      l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | _, _, [], _, _, _ => Nat.zero_le _
  | _, _, a :: t, m, hNd, hSub => by
      have ha : a ∈ m := hSub a (by simp)
      have hNdT : t.Nodup := (List.nodup_cons.mp hNd).2
      have haNotT : a ∉ t := (List.nodup_cons.mp hNd).1
      have hSub' : ∀ x ∈ t, x ∈ m.erase a := by
        intro x hx
        have hne : x ≠ a := fun h => haNotT (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hSub x (by simp [hx]))
      have ih := nodup_length_le_of_subset t (m.erase a) hNdT hSub'
      have hEraseLen : (m.erase a).length + 1 = m.length := by
        have h1 := List.length_erase_of_mem ha
        have hPos : 0 < m.length := List.length_pos_of_mem ha
        omega
      simp only [List.length_cons]
      omega

private theorem nodup_length_le_range (l : List Nat) (n : Nat)
    (hNd : l.Nodup) (hRange : ∀ x ∈ l, 1 ≤ x ∧ x ≤ n) :
    l.length ≤ n := by
  have hSub : ∀ x ∈ l, x ∈ List.range' 1 n := by
    intro x hx
    have ⟨h1, h2⟩ := hRange x hx
    rw [List.mem_range']
    exact ⟨x - 1, by omega, by omega⟩
  have hLen := nodup_length_le_of_subset l (List.range' 1 n) hNd hSub
  simpa [List.length_range'] using hLen

/-! ### Error Normalization -/

theorem validateOverflowAux_err_is_corrupt
    (db : OverflowDb) (cur fuel : Nat) (visited : List Nat) (e : Error)
    (h : validateOverflowAux db cur fuel visited = .error e) :
    e = .corrupt := by
  induction fuel generalizing cur visited with
  | zero =>
      unfold validateOverflowAux at h
      by_cases h0 : (cur == 0) = true
      · simp [h0] at h
      · simp [h0] at h; exact h.symm
  | succ fuel' ih =>
      unfold validateOverflowAux at h
      by_cases h0 : cur = 0
      · simp [h0] at h
      · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hBad : cur > db.pageCount ∨ cur ∈ visited
        · have hBadB : (decide (cur > db.pageCount) || visited.contains cur) = true := by
            rcases hBad with hGt | hMem
            · simp [hGt]
            · simp [hMem]
          simp only [hBadB, ↓reduceIte] at h
          exact (Except.error.inj h).symm
        · have hBadF : (decide (cur > db.pageCount) || visited.contains cur) = false := by
            cases h1 : decide (cur > db.pageCount) <;> cases h2 : visited.contains cur
            · rfl
            · exact False.elim (hBad (Or.inr (List.contains_iff_mem.mp h2)))
            · exact False.elim (hBad (Or.inl (of_decide_eq_true h1)))
            · exact False.elim (hBad (Or.inl (of_decide_eq_true h1)))
          simp only [hBadF, Bool.false_eq_true, ↓reduceIte] at h
          cases hNext : nextOverflowPage db cur with
          | none => simp [hNext] at h; exact h.symm
          | some nxt =>
              simp only [hNext] at h
              cases hRec : validateOverflowAux db nxt fuel' (cur :: visited) with
              | error e' =>
                  simp only [hRec] at h
                  have he : e' = e := Except.error.inj h
                  subst he
                  exact ih nxt (cur :: visited) hRec
              | ok rest => simp [hRec] at h

theorem validateOverflow_err_is_corrupt
    (db : OverflowDb) (first overflowLen fuel : Nat) (e : Error)
    (h : validateOverflow db first overflowLen fuel = .error e) :
    e = .corrupt := by
  unfold validateOverflow at h
  by_cases hV : isValidUsableSize db.usableSize = true
  · simp only [hV, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hAux : validateOverflowAux db first fuel [] with
    | error e' =>
        simp only [hAux] at h
        have he : e' = e := Except.error.inj h
        subst he
        exact validateOverflowAux_err_is_corrupt db first fuel [] e' hAux
    | ok chain =>
        simp only [hAux] at h
        by_cases hLen : (chain.length == overflowPagesNeeded db.usableSize overflowLen) = true
        · simp [hLen] at h
        · simp [hLen] at h; exact h.symm
  · have hVf : isValidUsableSize db.usableSize = false := Bool.eq_false_iff.mpr hV
    simp [hVf] at h; exact h.symm

/-! ### Soundness (`validateOverflow_sound`) -/

private theorem validateOverflowAux_sound
    (db : OverflowDb) (cur fuel : Nat) (visited chain : List Nat)
    (h : validateOverflowAux db cur fuel visited = .ok chain) :
    ChainLinks db cur chain ∧ chain.Nodup ∧ (∀ x ∈ chain, x ∉ visited) := by
  induction fuel generalizing cur visited chain with
  | zero =>
      unfold validateOverflowAux at h
      by_cases h0 : (cur == 0) = true
      · simp only [h0, ↓reduceIte] at h
        have hEq := Except.ok.inj h
        subst hEq
        exact ⟨beq_iff_eq.mp h0, List.nodup_nil, by simp⟩
      · simp [h0] at h
  | succ fuel' ih =>
      unfold validateOverflowAux at h
      by_cases h0 : cur = 0
      · subst h0
        simp only [beq_self_eq_true, ↓reduceIte] at h
        have hEq := Except.ok.inj h
        subst hEq
        exact ⟨rfl, List.nodup_nil, by simp⟩
      · have hCurPos : 1 ≤ cur := by omega
        simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hBad : cur > db.pageCount ∨ cur ∈ visited
        · have hBadB : (decide (cur > db.pageCount) || visited.contains cur) = true := by
            rcases hBad with hGt | hMem
            · simp [hGt]
            · simp [hMem]
          simp only [hBadB, ↓reduceIte] at h
          cases h
        · have hCurLe : cur ≤ db.pageCount := Nat.le_of_not_lt (fun hGt => hBad (Or.inl hGt))
          have hNotMem : cur ∉ visited := fun hMem => hBad (Or.inr hMem)
          have hBadF : (decide (cur > db.pageCount) || visited.contains cur) = false := by
            cases h1 : decide (cur > db.pageCount) <;> cases h2 : visited.contains cur
            · rfl
            · exact False.elim (hNotMem (List.contains_iff_mem.mp h2))
            · exact False.elim (hBad (Or.inl (of_decide_eq_true h1)))
            · exact False.elim (hBad (Or.inl (of_decide_eq_true h1)))
          simp only [hBadF, Bool.false_eq_true, ↓reduceIte] at h
          cases hNext : nextOverflowPage db cur with
          | none => simp [hNext] at h
          | some nxt =>
              simp only [hNext] at h
              cases hRec : validateOverflowAux db nxt fuel' (cur :: visited) with
              | error e => simp [hRec] at h
              | ok rest =>
                  simp only [hRec] at h
                  have hEq := Except.ok.inj h
                  subst hEq
                  have ⟨hLinks, hNdRest, hDisjRest⟩ := ih nxt (cur :: visited) rest hRec
                  have hCurNotRest : cur ∉ rest := fun hMem => hDisjRest cur hMem (by simp)
                  refine ⟨⟨rfl, hCurPos, hCurLe, nxt, hNext, hLinks⟩,
                    List.nodup_cons.mpr ⟨hCurNotRest, hNdRest⟩, ?_⟩
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | hxRest
                  · exact hNotMem
                  · intro hInVis
                    exact hDisjRest x hxRest (List.mem_cons_of_mem cur hInVis)

theorem validateOverflow_sound
    (db : OverflowDb) (first overflowLen fuel : Nat) (chain : List Nat)
    (h : validateOverflow db first overflowLen fuel = .ok chain) :
    OverflowChainInv db first overflowLen chain := by
  unfold validateOverflow at h
  by_cases hV : isValidUsableSize db.usableSize = true
  · have hUsable : validUsableSize db.usableSize := (isValidUsableSize_iff _).mp hV
    simp only [hV, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hAux : validateOverflowAux db first fuel [] with
    | error e => simp [hAux] at h
    | ok c =>
        simp only [hAux] at h
        by_cases hLen : (c.length == overflowPagesNeeded db.usableSize overflowLen) = true
        · simp only [hLen, ↓reduceIte] at h
          have hEq := Except.ok.inj h
          subst hEq
          have ⟨hLinks, hNd, _⟩ := validateOverflowAux_sound db first fuel [] c hAux
          exact ⟨hUsable, hNd, hLinks, beq_iff_eq.mp hLen⟩
        · simp [hLen] at h
  · have hVf : isValidUsableSize db.usableSize = false := Bool.eq_false_iff.mpr hV
    simp [hVf] at h

/-! ### Completeness (`validateOverflow_complete`) -/

theorem ChainLinks.mem_range {db : OverflowDb} {first : Nat} {chain : List Nat}
    (h : ChainLinks db first chain) :
    ∀ p ∈ chain, 1 ≤ p ∧ p ≤ db.pageCount := by
  induction chain generalizing first with
  | nil => simp
  | cons q rest ih =>
      rcases h with ⟨rfl, h1, h2, nxt, _, hRest⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hpRest
      · exact ⟨h1, h2⟩
      · exact ih hRest p hpRest

private theorem validateOverflowAux_complete
    (db : OverflowDb) (cur fuel : Nat) (visited chain : List Nat)
    (hLinks : ChainLinks db cur chain)
    (hNd : chain.Nodup)
    (hDisj : ∀ x ∈ chain, x ∉ visited)
    (hFuel : chain.length ≤ fuel) :
    validateOverflowAux db cur fuel visited = .ok chain := by
  induction chain generalizing cur fuel visited with
  | nil =>
      have hZero : cur = 0 := hLinks
      subst hZero
      unfold validateOverflowAux
      simp
  | cons q rest ih =>
      rcases hLinks with ⟨rfl, h1, h2, nxt, hNext, hRest⟩
      cases fuel with
      | zero =>
          simp only [List.length_cons] at hFuel
          omega
      | succ fuel' =>
          have hFuel' : rest.length ≤ fuel' := by
            simp only [List.length_cons] at hFuel
            omega
          have hCurNz : (cur == 0) = false := beq_false_of_ne (by omega)
          have hNotGt : ¬ (cur > db.pageCount) := by omega
          have hNotVis : visited.contains cur = false := by
            cases hC : visited.contains cur
            · rfl
            · exfalso
              exact hDisj cur (by simp) (List.contains_iff_mem.mp hC)
          have hNdRest : rest.Nodup := (List.nodup_cons.mp hNd).2
          have hQNotRest : cur ∉ rest := (List.nodup_cons.mp hNd).1
          have hDisjRest : ∀ x ∈ rest, x ∉ cur :: visited := by
            intro x hx hIn
            rcases List.mem_cons.mp hIn with rfl | hInVis
            · exact hQNotRest hx
            · exact hDisj x (List.mem_cons_of_mem cur hx) hInVis
          have hRec := ih nxt fuel' (cur :: visited) hRest hNdRest hDisjRest hFuel'
          unfold validateOverflowAux
          simp only [hCurNz, Bool.false_eq_true, ↓reduceIte,
            decide_eq_false hNotGt, hNotVis, Bool.or_self, hNext, hRec]

theorem validateOverflow_complete
    (db : OverflowDb) (first overflowLen fuel : Nat) (chain : List Nat)
    (hInv : OverflowChainInv db first overflowLen chain)
    (hFuel : db.pageCount + 1 ≤ fuel) :
    validateOverflow db first overflowLen fuel = .ok chain := by
  rcases hInv with ⟨hUsable, hNd, hLinks, hLen⟩
  have hRange := ChainLinks.mem_range hLinks
  have hChainLen : chain.length ≤ db.pageCount :=
    nodup_length_le_range chain db.pageCount hNd hRange
  have hAux := validateOverflowAux_complete db first fuel [] chain hLinks hNd (by simp) (by omega)
  have hValidTrue : isValidUsableSize db.usableSize = true := (isValidUsableSize_iff _).mpr hUsable
  unfold validateOverflow
  simp [hValidTrue, hAux, hLen]

/-! ### Cycle, OOB & Invalid-Chain Rejection (`validateOverflow_cycle_rejected`) -/

theorem ChainLinks.unique {db : OverflowDb} {first : Nat} {c1 c2 : List Nat}
    (h1 : ChainLinks db first c1) (h2 : ChainLinks db first c2) :
    c1 = c2 := by
  induction c1 generalizing first c2 with
  | nil =>
      have hZero : first = 0 := h1
      subst hZero
      cases c2 with
      | nil => rfl
      | cons q rest =>
          rcases h2 with ⟨hEq, hPos, _⟩
          omega
  | cons q1 r1 ih =>
      rcases h1 with ⟨rfl, hPos, _, nxt1, hN1, hR1⟩
      cases c2 with
      | nil =>
          have hZero : first = 0 := h2
          omega
      | cons q2 r2 =>
          rcases h2 with ⟨hEq, _, _, nxt2, hN2, hR2⟩
          subst hEq
          have hNxt : nxt1 = nxt2 := Option.some.inj (hN1.symm.trans hN2)
          subst hNxt
          exact congrArg (first :: ·) (ih hR1 hR2)

private theorem ChainLinks.follow_reaches {db : OverflowDb} {k a b : Nat} {chain : List Nat}
    (hLinks : ChainLinks db a chain) (hReach : ReachesIn db k a b) :
    ∃ suffix, suffix.length + k = chain.length ∧ ChainLinks db b suffix := by
  induction k generalizing a chain with
  | zero =>
      unfold ReachesIn at hReach
      subst hReach
      exact ⟨chain, by omega, hLinks⟩
  | succ k' ih =>
      unfold ReachesIn at hReach
      rcases hReach with ⟨hPos, _, nxt, hNext, hReach'⟩
      cases chain with
      | nil =>
          have hZero : a = 0 := hLinks
          omega
      | cons q rest =>
          rcases hLinks with ⟨rfl, _, _, nxt', hNext', hRest⟩
          have hEq : nxt' = nxt := Option.some.inj (hNext'.symm.trans hNext)
          subst hEq
          have ⟨suffix, hLen, hSuf⟩ := ih hRest hReach'
          refine ⟨suffix, ?_, hSuf⟩
          simp only [List.length_cons]
          omega

theorem validateOverflow_not_inv_rejected
    (db : OverflowDb) (first overflowLen fuel : Nat)
    (hNoInv : ¬ ∃ chain, OverflowChainInv db first overflowLen chain) :
    validateOverflow db first overflowLen fuel = .error .corrupt := by
  cases hRes : validateOverflow db first overflowLen fuel with
  | ok chain =>
      exfalso
      exact hNoInv ⟨chain, validateOverflow_sound db first overflowLen fuel chain hRes⟩
  | error e =>
      have he := validateOverflow_err_is_corrupt db first overflowLen fuel e hRes
      subst he
      rfl

theorem validateOverflow_cycle_rejected
    (db : OverflowDb) (first p k1 k2 overflowLen fuel : Nat)
    (hReach : ReachesIn db k1 first p)
    (hCycle : ReachesIn db (k2 + 1) p p) :
    validateOverflow db first overflowLen fuel = .error .corrupt := by
  apply validateOverflow_not_inv_rejected
  rintro ⟨chain, _, _, hLinks, _⟩
  have ⟨s1, _, hS1⟩ := ChainLinks.follow_reaches hLinks hReach
  have ⟨s2, hLen2, hS2⟩ := ChainLinks.follow_reaches hS1 hCycle
  have hEq := ChainLinks.unique hS1 hS2
  rw [hEq] at hLen2
  omega

theorem validateOverflow_oob_rejected
    (db : OverflowDb) (first overflowLen fuel : Nat)
    (hOob : db.pageCount < first) :
    validateOverflow db first overflowLen fuel = .error .corrupt := by
  apply validateOverflow_not_inv_rejected
  rintro ⟨chain, _, _, hLinks, _⟩
  cases chain with
  | nil =>
      have hZero : first = 0 := hLinks
      omega
  | cons q rest =>
      rcases hLinks with ⟨rfl, _, hLe, _⟩
      omega

theorem validateOverflow_zero_rejected
    (db : OverflowDb) (overflowLen fuel : Nat)
    (hPos : 0 < overflowLen) :
    validateOverflow db 0 overflowLen fuel = .error .corrupt := by
  apply validateOverflow_not_inv_rejected
  rintro ⟨chain, _, _, hLinks, hLen⟩
  cases chain with
  | nil =>
      unfold overflowPagesNeeded at hLen
      have hNz : (overflowLen == 0) = false := beq_false_of_ne (by omega)
      simp [hNz] at hLen
  | cons q rest =>
      rcases hLinks with ⟨hEq, h1, _⟩
      omega

/-! ### Materialization Correctness (`materializeOverflow_correct`) -/

private theorem overflowPagePayload_of_nextOverflowPage
    (db : OverflowDb) (p nxt takeLen : Nat)
    (hNext : nextOverflowPage db p = some nxt)
    (hTake : takeLen ≤ overflowPageCap db.usableSize) :
    ∃ chunk, overflowPagePayload db p takeLen = some chunk ∧ chunk.length = takeLen := by
  unfold nextOverflowPage at hNext
  by_cases hV : isValidUsableSize db.usableSize = true
  · have hUsable : validUsableSize db.usableSize := (isValidUsableSize_iff _).mp hV
    simp only [hV, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hNext
    cases hData : db.pageData p with
    | none => simp [hData] at hNext
    | some bytes =>
        simp only [hData] at hNext
        by_cases hShort : bytes.length < db.usableSize
        · simp [hShort] at hNext
        · have hLen : db.usableSize ≤ bytes.length := Nat.le_of_not_lt hShort
          unfold overflowPagePayload
          have hNotGt : ¬ (takeLen > overflowPageCap db.usableSize) := Nat.not_lt.mpr hTake
          simp only [hV, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            hNotGt, hData, hShort]
          refine ⟨(bytes.drop overflowHeaderSize).take takeLen, rfl, ?_⟩
          simp only [List.length_take, List.length_drop, overflowHeaderSize]
          unfold overflowPageCap overflowHeaderSize at hTake
          unfold validUsableSize minUsablePageSizeNat at hUsable
          omega
  · have hVf : isValidUsableSize db.usableSize = false := Bool.eq_false_iff.mpr hV
    simp [hVf] at hNext

private theorem overflowBytes_ok_aux
    (db : OverflowDb) (first remaining : Nat) (chain : List Nat)
    (hUsable : validUsableSize db.usableSize)
    (hLinks : ChainLinks db first chain)
    (hLen : chain.length = overflowPagesNeeded db.usableSize remaining) :
    ∃ ovBytes, overflowBytes db chain remaining = .ok ovBytes ∧ ovBytes.length = remaining := by
  induction chain generalizing first remaining with
  | nil =>
      have hRem0 : remaining = 0 := by
        unfold overflowPagesNeeded at hLen
        cases hEq : (remaining == 0) with
        | true => exact beq_iff_eq.mp hEq
        | false => simp [hEq] at hLen
      subst hRem0
      exact ⟨[], by simp [overflowBytes], rfl⟩
  | cons q rest ih =>
      rcases hLinks with ⟨rfl, _, _, nxt, hNext, hRest⟩
      have hCapPos : 0 < overflowPageCap db.usableSize := by
        unfold overflowPageCap overflowHeaderSize validUsableSize minUsablePageSizeNat at *
        omega
      have hRemPos : 0 < remaining := by
        cases remaining with
        | zero => simp [overflowPagesNeeded] at hLen
        | succ _ => omega
      let takeLen := min remaining (overflowPageCap db.usableSize)
      have hTakeLe : takeLen ≤ overflowPageCap db.usableSize := Nat.min_le_right _ _
      have ⟨chunk, hPay, hChunkLen⟩ :=
        overflowPagePayload_of_nextOverflowPage db first nxt takeLen hNext hTakeLe
      have hRestLen : rest.length = overflowPagesNeeded db.usableSize (remaining - takeLen) := by
        unfold overflowPagesNeeded at hLen ⊢
        have hRemNz : (remaining == 0) = false := beq_false_of_ne (by omega)
        simp only [hRemNz, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hLen
        by_cases hLe : remaining ≤ overflowPageCap db.usableSize
        · have hSub0 : remaining - takeLen = 0 := by
            show remaining - min remaining (overflowPageCap db.usableSize) = 0
            omega
          rw [hSub0]
          have hDiv0 : (remaining - 1) / overflowPageCap db.usableSize = 0 :=
            Nat.div_eq_of_lt (by omega)
          simp only [beq_self_eq_true, ↓reduceIte]
          omega
        · have hTakeEq : takeLen = overflowPageCap db.usableSize := by
            show min remaining (overflowPageCap db.usableSize) = overflowPageCap db.usableSize
            omega
          have hSubPos : 0 < remaining - takeLen := by omega
          have hSubNz : ((remaining - takeLen) == 0) = false := beq_false_of_ne (by omega)
          simp only [hSubNz, Bool.false_eq_true, ↓reduceIte]
          have hDivStep :
              (remaining - 1) / overflowPageCap db.usableSize =
                (remaining - takeLen - 1) / overflowPageCap db.usableSize + 1 := by
            have hEqSub : remaining - 1 = (remaining - takeLen - 1) + overflowPageCap db.usableSize := by
              omega
            rw [hEqSub, Nat.add_div_right _ hCapPos]
          omega
      have ⟨tail, hTailOk, hTailLen⟩ := ih nxt (remaining - takeLen) hRest hRestLen
      refine ⟨chunk ++ tail, ?_, ?_⟩
      · dsimp only [takeLen] at hPay hTailOk
        simp only [overflowBytes, hPay, hTailOk]
      · simp only [List.length_append, hChunkLen, hTailLen]
        show min remaining (overflowPageCap db.usableSize) + (remaining - min remaining (overflowPageCap db.usableSize)) = remaining
        omega

theorem overflowBytes_ok_of_inv
    (db : OverflowDb) (first overflowLen : Nat) (chain : List Nat)
    (hInv : OverflowChainInv db first overflowLen chain) :
    ∃ ovBytes, overflowBytes db chain overflowLen = .ok ovBytes ∧ ovBytes.length = overflowLen := by
  rcases hInv with ⟨hUsable, _, hLinks, hLen⟩
  exact overflowBytes_ok_aux db first overflowLen chain hUsable hLinks hLen

theorem materializeOverflow_correct
    (db : OverflowDb) (first : Nat) (inlineBytes : List UInt8) (chain : List Nat)
    (overflowLen : Nat) (ovBytes payload : List UInt8)
    (hInv : OverflowChainInv db first overflowLen chain)
    (hOv : overflowBytes db chain overflowLen = .ok ovBytes)
    (hMat : materializeOverflow db inlineBytes chain overflowLen = .ok payload) :
    payload = inlineBytes ++ ovBytes ∧ payload.length = inlineBytes.length + overflowLen := by
  have ⟨ov', hOv', hOvLen'⟩ := overflowBytes_ok_of_inv db first overflowLen chain hInv
  have hOvEq : ovBytes = ov' := Except.ok.inj (hOv.symm.trans hOv')
  subst hOvEq
  rcases hInv with ⟨hUsable, _, _, hLen⟩
  have hValidTrue : isValidUsableSize db.usableSize = true := (isValidUsableSize_iff _).mpr hUsable
  unfold materializeOverflow at hMat
  simp [hValidTrue, hLen, hOv] at hMat
  subst hMat
  exact ⟨rfl, by simp [List.length_append, hOvLen']⟩

end VSqlite.Proofs.BTree
