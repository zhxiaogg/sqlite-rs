import Specs.PagerState

namespace VSqlite.Proofs.PagerCache

open VSqlite.Specs.PagerState

/-! ### Lookup & Arena Slot Helper Lemmas -/

private theorem lookup_nil (disk : LogicalDb) (page : PageNo) :
    cacheLookupWithDisk disk page [] = disk page := rfl

private theorem lookup_cons (disk : LogicalDb) (slot : CacheSlot) (slots : List CacheSlot)
    (page : PageNo) :
    cacheLookupWithDisk disk page (slot :: slots) =
      if pageMatches slot page then some slot.bytes else cacheLookupWithDisk disk page slots := rfl

private theorem lookup_of_absent (disk : LogicalDb) (slots : List CacheSlot) (page : PageNo)
    (habsent : ∀ slot, slot ∈ slots → ¬pageMatches slot page) :
    cacheLookupWithDisk disk page slots = disk page := by
  induction slots with
  | nil => rfl
  | cons head tail ih =>
    have hh : ¬pageMatches head page := habsent head (by simp)
    simp only [lookup_cons, hh, ↓reduceIte]
    exact ih (fun s hm => habsent s (by simp [hm]))

private theorem lookup_set_other (disk : LogicalDb) (slots : List CacheSlot)
    (id : Nat) (slot : CacheSlot) (page : PageNo)
    (hnew : ¬pageMatches slot page)
    (hold : ∀ hi : id < slots.length, ¬pageMatches (slots[id]'hi) page) :
    cacheLookupWithDisk disk page (slots.set id slot) = cacheLookupWithDisk disk page slots := by
  induction slots generalizing id with
  | nil => simp [List.set]
  | cons head tail ih =>
    cases id with
    | zero =>
      have hh : ¬pageMatches head page := hold (by simp)
      simp only [List.set, lookup_cons, hnew, hh, ↓reduceIte]
    | succ id =>
      simp only [List.set, lookup_cons]
      split
      · rfl
      · exact ih id (fun hi => by
          have h := hold (show id + 1 < (head :: tail).length by simpa using hi)
          simpa using h)

private theorem lookup_of_unique_match (disk : LogicalDb) (slots : List CacheSlot)
    (id : Nat) (page : PageNo) (hid : id < slots.length)
    (hmatch : pageMatches (slots[id]'hid) page)
    (hunique : ∀ j (hj : j < slots.length), pageMatches (slots[j]'hj) page → j = id) :
    cacheLookupWithDisk disk page slots = some (slots[id]'hid).bytes := by
  induction slots generalizing id with
  | nil => simp at hid
  | cons head tail ih =>
    cases id with
    | zero =>
      simp only [List.getElem_cons_zero] at hmatch ⊢
      simp [lookup_cons, hmatch]
    | succ id =>
      simp only [List.getElem_cons_succ] at hmatch ⊢
      simp only [lookup_cons]
      split
      next hhead =>
        exfalso
        have hz : 0 = id + 1 := hunique 0 (by simp) hhead
        omega
      next _ =>
        exact ih id (by simpa using hid) hmatch (fun j hj hp =>
          have h : j + 1 = id + 1 := hunique (j + 1) (by simpa using hj) (by simpa using hp)
          by omega)

private theorem lookup_set_same_of_absent (disk : LogicalDb) (slots : List CacheSlot)
    (id : Nat) (slot : CacheSlot) (page : PageNo) (hid : id < slots.length)
    (hmatch : pageMatches slot page)
    (habsent : ∀ old, old ∈ slots → ¬pageMatches old page) :
    cacheLookupWithDisk disk page (slots.set id slot) = some slot.bytes := by
  induction slots generalizing id with
  | nil => simp at hid
  | cons head tail ih =>
    have hhead : ¬pageMatches head page := habsent head (by simp)
    cases id with
    | zero => simp [List.set, lookup_cons, hmatch]
    | succ id =>
      simp only [List.set, lookup_cons, hhead, ↓reduceIte]
      exact ih id (by simpa using hid) (fun old hm => habsent old (by simp [hm]))

private theorem lookup_set_same_of_first (disk : LogicalDb) (slots : List CacheSlot)
    (id : Nat) (newSlot : CacheSlot) (page : PageNo) (hid : id < slots.length)
    (hnewMatch : pageMatches newSlot page)
    (hunique : ∀ j (hj : j < slots.length), pageMatches (slots[j]'hj) page → j = id) :
    cacheLookupWithDisk disk page (slots.set id newSlot) = some newSlot.bytes := by
  induction slots generalizing id with
  | nil => simp at hid
  | cons head tail ih =>
    cases id with
    | zero =>
      simp [List.set, lookup_cons, hnewMatch]
    | succ id =>
      simp only [List.set, lookup_cons]
      split
      next hhead =>
        exfalso
        have hz : 0 = id + 1 := hunique 0 (by simp) hhead
        omega
      next _ =>
        exact ih id (by simpa using hid) (fun j hj hp =>
          have h : j + 1 = id + 1 := hunique (j + 1) (by simpa using hj) (by simpa using hp)
          by omega)

private theorem lookup_set_evict_clean (disk : LogicalDb) (slots : List CacheSlot)
    (id : Nat) (newSlot : CacheSlot) (page : PageNo) (hid : id < slots.length)
    (hnew : ¬pageMatches newSlot page)
    (hunique : ∀ j (hj : j < slots.length), pageMatches (slots[j]'hj) page → j = id)
    (hclean : pageMatches (slots[id]'hid) page → disk page = some (slots[id]'hid).bytes) :
    cacheLookupWithDisk disk page (slots.set id newSlot) = cacheLookupWithDisk disk page slots := by
  by_cases hold : pageMatches (slots[id]'hid) page
  · have hbefore := lookup_of_unique_match disk slots id page hid hold hunique
    have habsent : ∀ s, s ∈ slots.set id newSlot → ¬pageMatches s page := by
      intro s hm
      rw [List.mem_iff_getElem] at hm
      rcases hm with ⟨j, hj, rfl⟩
      have hj' : j < slots.length := by simpa using hj
      by_cases heq : j = id
      · subst heq
        simpa [List.getElem_set_self] using hnew
      · rw [List.getElem_set_ne (Ne.symm heq) hj]
        intro hpm
        exact heq (hunique j hj' hpm)
    rw [lookup_of_absent disk (slots.set id newSlot) page habsent, hbefore, hclean hold]
  · exact lookup_set_other disk slots id newSlot page hnew (fun _ => hold)

private theorem findSlot_mem {state : PagerState} {page : PageNo} {id : PageSlotId}
    (h : findSlot? state page = some id) :
    ∃ hi : id < state.slots.length, pageMatches (state.slots[id]'hi) page := by
  have hb := (List.findIdx?_eq_some_iff_findIdx_eq.mp h).1
  have hf := (List.findIdx?_eq_some_iff_findIdx_eq.mp h).2
  have hp := (List.findIdx_eq (p := fun slot => slot.occupied && slot.pageNo == page.1) hb).mp hf |>.1
  exact ⟨hb, by simpa [pageMatches, Bool.and_eq_true, beq_iff_eq] using hp⟩

private theorem findSlot_none {state : PagerState} {page : PageNo}
    (h : findSlot? state page = none) (slot : CacheSlot) (hm : slot ∈ state.slots) :
    ¬pageMatches slot page := by
  unfold findSlot? at h
  intro hp
  have hex : ∃ x, x ∈ state.slots ∧ (x.occupied && x.pageNo == page.1) = true :=
    ⟨slot, hm, by simpa [pageMatches, Bool.and_eq_true, beq_iff_eq] using hp⟩
  have hlt := List.findIdx_lt_length_of_exists hex
  have hs : state.slots.findIdx? (fun slot => slot.occupied && slot.pageNo == page.1) =
      some (List.findIdx (fun slot => slot.occupied && slot.pageNo == page.1) state.slots) :=
    List.findIdx?_eq_some_iff_findIdx_eq.mpr ⟨hlt, rfl⟩
  rw [h] at hs
  contradiction

private theorem findSlot_eq_of_unique {state : PagerState} {page : PageNo} {id : PageSlotId}
    (hi : id < state.slots.length)
    (hmatch : pageMatches (state.slots[id]'hi) page)
    (hunique : ∀ j (hj : j < state.slots.length), pageMatches (state.slots[j]'hj) page → j = id) :
    findSlot? state page = some id := by
  unfold findSlot?
  apply List.findIdx?_eq_some_iff_findIdx_eq.mpr
  refine ⟨hi, ?_⟩
  apply (List.findIdx_eq hi).mpr
  refine ⟨by simpa [pageMatches, Bool.and_eq_true, beq_iff_eq] using hmatch, ?_⟩
  intro j hlt
  have hj : j < state.slots.length := Nat.lt_trans hlt hi
  apply Bool.eq_false_iff.mpr
  intro hp
  have hpm : pageMatches (state.slots[j]'hj) page := by
    simpa [pageMatches, Bool.and_eq_true, beq_iff_eq] using hp
  have heq := hunique j hj hpm
  omega

private theorem mem_set_cases {slots : List CacheSlot} {id : Nat} {slot x : CacheSlot}
    (hid : id < slots.length) (hx : x ∈ slots.set id slot) : x = slot ∨ x ∈ slots := by
  induction slots generalizing id with
  | nil => simp at hid
  | cons head tail ih =>
    cases id with
    | zero =>
      simp only [List.set, List.mem_cons] at hx
      cases hx with
      | inl heq => exact Or.inl heq
      | inr hm => exact Or.inr (List.mem_cons_of_mem head hm)
    | succ id =>
      simp only [List.set, List.mem_cons] at hx
      cases hx with
      | inl h => exact Or.inr (by simp [h])
      | inr h =>
        cases ih (by simpa using hid) h with
        | inl heq => exact Or.inl heq
        | inr hm => exact Or.inr (by simp [hm])

private theorem slotsInv_unique_page {disk : LogicalDb} {pageSize : Nat} {slots : List CacheSlot}
    (hinv : SlotsInv disk pageSize slots) {id : Nat} {page : PageNo}
    (hi : id < slots.length) (hmatch : pageMatches (slots[id]'hi) page) :
    ∀ j (hj : j < slots.length), pageMatches (slots[j]'hj) page → j = id := by
  intro j hj hjm
  exact hinv.2.2 j id hj hi hjm.1 hmatch.1 (by rw [hjm.2, hmatch.2])

private theorem slotPage_of_pageMatches {slot : CacheSlot} {page : PageNo}
    (h : pageMatches slot page) : slotPage slot = some page := by
  rcases h with ⟨hocc, hpno⟩
  simp [slotPage, hocc, hpno, page.2]

/-! ### Eviction Victim Lemmas -/

private theorem victim_fold_prop (state : PagerState) (P : Nat → Prop)
    (candidates : List (CacheSlot × Nat)) (initial : Option Nat)
    (hcandidates : ∀ entry, entry ∈ candidates → P entry.2)
    (hinit : ∀ id, initial = some id → P id) :
    ∀ id, (candidates.foldl (init := initial) fun best entry =>
      match best with
      | none => some entry.2
      | some bestId =>
        if entry.1.age < (state.slots.getD bestId emptySlot).age then some entry.2 else some bestId) = some id →
      P id := by
  induction candidates generalizing initial with
  | nil => exact hinit
  | cons entry rest ih =>
    intro id hfold
    simp only [List.foldl_cons] at hfold
    refine ih _ (fun old hm => hcandidates old (List.mem_cons_of_mem _ hm)) ?_ id hfold
    intro best hb
    cases initial with
    | none =>
      simp only [Option.some.injEq] at hb
      subst hb
      exact hcandidates entry (List.mem_cons_self ..)
    | some bestId =>
      dsimp only at hb
      split at hb
      · simp only [Option.some.injEq] at hb
        subst hb
        exact hcandidates entry (List.mem_cons_self ..)
      · exact hinit best hb

private theorem victim_spec {state : PagerState} {id : Nat}
    (h : victim? state = some id) :
    ∃ hi : id < state.slots.length,
      (state.slots[id]'hi).occupied = false ∨ (state.slots[id]'hi).dirty = false := by
  unfold victim? at h
  split at h
  · next emptyIdx heq =>
    simp only [Option.some.injEq] at h
    subst h
    have hb := (List.findIdx?_eq_some_iff_findIdx_eq.mp heq).1
    have hf := (List.findIdx?_eq_some_iff_findIdx_eq.mp heq).2
    have hp := (List.findIdx_eq (p := fun slot => !slot.occupied) hb).mp hf |>.1
    exact ⟨hb, Or.inl (by simpa using hp)⟩
  · next _ =>
    refine victim_fold_prop state
      (fun k => ∃ hk : k < state.slots.length,
        (state.slots[k]'hk).occupied = false ∨ (state.slots[k]'hk).dirty = false)
      _ none ?_ (fun _ hnone => by simp at hnone) id h
    intro entry hm
    have hfilt := List.mem_filter.mp hm
    have hzip := List.mem_zipIdx hfilt.1
    have hlen : entry.2 < state.slots.length := by omega
    have hget : state.slots[entry.2]'hlen = entry.1 := by
      have hpair := hzip.2.2
      simpa using hpair.symm
    have hcan : canEvict entry.1 = true := hfilt.2
    have hclean : entry.1.dirty = false := by
      simp [canEvict, Bool.and_eq_true] at hcan
      exact hcan.1.2
    exact ⟨hlen, Or.inr (by rw [hget]; exact hclean)⟩

private theorem victim_bounds {state : PagerState} {id : Nat}
    (h : victim? state = some id) : id < state.slots.length :=
  (victim_spec h).1

/-! ### Invariant Preservation Helpers -/

private theorem slotsInv_set {disk : LogicalDb} {pageSize : Nat} {slots : List CacheSlot}
    {id : Nat} {newSlot : CacheSlot}
    (hinv : SlotsInv disk pageSize slots) (hid : id < slots.length)
    (hnew : (newSlot.occupied → 0 < newSlot.pageNo ∧ newSlot.bytes.length = pageSize ∧
      (¬newSlot.dirty → ∃ page : PageNo, page.1 = newSlot.pageNo ∧
      disk page = some newSlot.bytes)) ∧
      (∀ page, slotPage newSlot = some page → newSlot.dirty ∨
        disk page = some newSlot.bytes))
    (hunique : newSlot.occupied → ∀ j (hj : j < slots.length), j ≠ id →
      (slots[j]'hj).occupied → (slots[j]'hj).pageNo ≠ newSlot.pageNo) :
    SlotsInv disk pageSize (slots.set id newSlot) := by
  rcases hinv with ⟨hcoherent, hvalid, huniqueOld⟩
  refine ⟨?_, ?_, ?_⟩
  · intro slot hm page hp
    cases mem_set_cases hid hm with
    | inl h => subst slot; exact hnew.2 page hp
    | inr h => exact hcoherent slot h page hp
  · intro slot hm hocc
    cases mem_set_cases hid hm with
    | inl h => subst slot; exact hnew.1 hocc
    | inr h => exact hvalid slot h hocc
  · intro i j hi hj hio hjo hp
    have hi' : i < slots.length := by simpa using hi
    have hj' : j < slots.length := by simpa using hj
    by_cases heqi : i = id
    · subst i
      by_cases heqj : j = id
      · subst j; rfl
      · rw [List.getElem_set_self hi] at hio hp
        rw [List.getElem_set_ne (Ne.symm heqj) hj] at hjo hp
        exact absurd hp.symm (hunique hio j hj' heqj hjo)
    · by_cases heqj : j = id
      · subst j
        rw [List.getElem_set_ne (Ne.symm heqi) hi] at hio hp
        rw [List.getElem_set_self hj] at hjo hp
        exact absurd hp (hunique hjo i hi' heqi hio)
      · rw [List.getElem_set_ne (Ne.symm heqi) hi] at hio hp
        rw [List.getElem_set_ne (Ne.symm heqj) hj] at hjo hp
        exact huniqueOld i j hi' hj' hio hjo hp

private theorem cacheInv_setSlot_clock {state : PagerState} {id : Nat} {newSlot : CacheSlot}
    {newClock : Nat}
    (hinv : CacheInv state) (hid : id < state.slots.length)
    (hnew : (newSlot.occupied → 0 < newSlot.pageNo ∧ newSlot.bytes.length = state.pageSize ∧
      (¬newSlot.dirty → ∃ page : PageNo, page.1 = newSlot.pageNo ∧
      state.disk page = some newSlot.bytes)) ∧
      (∀ page, slotPage newSlot = some page → newSlot.dirty ∨
        state.disk page = some newSlot.bytes))
    (hunique : newSlot.occupied → ∀ j (hj : j < state.slots.length), j ≠ id →
      (state.slots[j]'hj).occupied → (state.slots[j]'hj).pageNo ≠ newSlot.pageNo)
    (hmode : state.mode = TxMode.write ∨ ¬newSlot.dirty) :
    CacheInv { setSlot state id newSlot with clock := newClock } := by
  rcases hinv with ⟨hslots, hclean, hsnapshot⟩
  refine ⟨slotsInv_set hslots hid hnew hunique, ?_, hsnapshot⟩
  intro hnotwrite slot hm hdirty
  cases mem_set_cases hid hm with
  | inl h =>
    subst slot
    cases hmode with
    | inl hw => exact hnotwrite hw
    | inr hc => exact hc hdirty
  | inr h => exact hclean hnotwrite slot h hdirty

private theorem cacheInv_pinSlot {state : PagerState} {id : PageSlotId}
    (hinv : CacheInv state) : CacheInv (pinSlot state id) := by
  unfold pinSlot
  cases hget : state.slots[id]? with
  | none => exact hinv
  | some slot =>
    have hid : id < state.slots.length :=
      match Nat.lt_or_ge id state.slots.length with
      | .inl h => h
      | .inr h => by
        have hnone : state.slots[id]? = none := List.getElem?_eq_none h
        rw [hget] at hnone
        cases hnone
    have hslotEq : state.slots[id]'hid = slot := by
      have hsome : state.slots[id]? = some (state.slots[id]'hid) := List.getElem?_eq_getElem hid
      rw [hget] at hsome
      exact Option.some.inj hsome.symm
    have hmem : slot ∈ state.slots := by
      rw [← hslotEq]
      exact List.getElem_mem hid
    rcases hinv with ⟨hslots, hclean, hsnapshot⟩
    refine cacheInv_setSlot_clock ⟨hslots, hclean, hsnapshot⟩ hid ⟨?_, ?_⟩ ?_ ?_
    · intro hocc
      exact hslots.2.1 slot hmem hocc
    · intro page hp
      exact hslots.1 slot hmem page (by simpa [slotPage] using hp)
    · intro hocc j hj hne hjo heq
      have hio : (state.slots[id]'hid).occupied = true := by simpa [hslotEq] using hocc
      exact hne (hslots.2.2 j id hj hid hjo hio (by simpa [hslotEq] using heq))
    · by_cases hw : state.mode = TxMode.write
      · exact Or.inl hw
      · exact Or.inr (hclean hw slot hmem)

private theorem cacheInv_beginRead {s s' : PagerState}
    (hinv : CacheInv s) (h : beginRead s = .ok s') : CacheInv s' := by
  unfold beginRead at h
  rcases hinv with ⟨hslots, hclean, hsnapshot⟩
  cases hm : s.mode with
  | write => simp [hm] at h
  | idle =>
    simp [hm] at h
    subst h
    refine ⟨hslots, ?_, ?_⟩
    · intro _ slot hmem
      exact hclean (by simp [hm]) slot hmem
    · intro snap hs
      have hcontra := (hsnapshot snap hs).1
      rw [hm] at hcontra
      cases hcontra
  | read =>
    simp [hm] at h
    subst h
    refine ⟨hslots, ?_, ?_⟩
    · intro _ slot hmem
      exact hclean (by simp [hm]) slot hmem
    · intro snap hs
      have hcontra := (hsnapshot snap hs).1
      rw [hm] at hcontra
      cases hcontra

private theorem cacheInv_beginWrite {s s' : PagerState}
    (hinv : CacheInv s) (h : beginWrite s = .ok s') : CacheInv s' := by
  unfold beginWrite at h
  rcases hinv with ⟨hslots, hclean, _⟩
  cases hm : s.mode with
  | write => simp [hm] at h
  | idle =>
    simp [hm] at h
    subst h
    refine ⟨hslots, by simp, ?_⟩
    intro snap hs
    simp only [Option.some.injEq] at hs
    subst hs
    exact ⟨rfl, hslots, hclean (by simp [hm])⟩
  | read =>
    simp [hm] at h
    subst h
    refine ⟨hslots, by simp, ?_⟩
    intro snap hs
    simp only [Option.some.injEq] at hs
    subst hs
    exact ⟨rfl, hslots, hclean (by simp [hm])⟩

private theorem cacheInv_loadPage {s s' : PagerState} {page : PageNo} {id : PageSlotId}
    (hinv : CacheInv s) (h : loadPage s page (s.disk page) = .ok (s', id)) : CacheInv s' := by
  unfold loadPage at h
  cases hf : findSlot? s page with
  | some fid =>
    simp only [hf, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact cacheInv_pinSlot hinv
  | none =>
    simp only [hf] at h
    cases hv : victim? s with
    | none => simp [hv] at h
    | some vid =>
      cases hd : s.disk page with
      | none => simp [hv, hd] at h
      | some bytes =>
        simp only [hv, hd] at h
        split at h
        · next hcond =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hcond' : vid < s.slots.length ∧ bytes.length = s.pageSize := by
            simpa [Bool.and_eq_true, decide_eq_true_eq] using hcond
          refine cacheInv_setSlot_clock hinv hcond'.1 ⟨?_, ?_⟩ ?_ (Or.inr (by simp))
          · intro _
            exact ⟨page.2, hcond'.2, fun _ => ⟨page, rfl, hd⟩⟩
          · intro p hp
            have hpeq : p = page := by
              unfold slotPage at hp
              simp only [↓reduceIte, page.2, ↓reduceDIte, Option.some.injEq] at hp
              exact hp.symm
            subst hpeq
            exact Or.inr hd
          · intro _ j hj _ hjo heq
            exact findSlot_none hf (s.slots[j]'hj) (List.getElem_mem hj) ⟨hjo, heq⟩
        · simp at h

private theorem cacheInv_readPage {s s' : PagerState} {page : PageNo} {id : PageSlotId}
    (hinv : CacheInv s) (h : readPage s page (s.disk page) = .ok (s', id)) : CacheInv s' := by
  unfold readPage at h
  cases hm : s.mode with
  | idle => simp [hm] at h
  | read =>
    simp only [hm] at h
    exact cacheInv_loadPage hinv h
  | write =>
    simp only [hm] at h
    exact cacheInv_loadPage hinv h

private theorem cacheInv_writePage {s s' : PagerState} {page : PageNo} {bytes : PageBytes}
    {id : PageSlotId}
    (hinv : CacheInv s) (h : writePage s page bytes = .ok (s', id)) : CacheInv s' := by
  unfold writePage at h
  by_cases hmode : s.mode = .write
  · by_cases hlen : bytes.length = s.pageSize
    · simp only [hmode, ne_eq, not_true_eq_false, ↓reduceIte, hlen] at h
      cases hf : findSlot? s page with
      | some fid =>
        simp only [hf, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rcases findSlot_mem hf with ⟨hfid, hpm⟩
        have hgetD : s.slots.getD fid emptySlot = s.slots[fid]'hfid := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfid]
          rfl
        refine cacheInv_setSlot_clock hinv hfid ⟨?_, ?_⟩ ?_ (Or.inl hmode)
        · intro _
          rw [hgetD]
          refine ⟨by rw [hpm.2]; exact page.2, hlen, ?_⟩
          intro hnotdirty
          simp at hnotdirty
        · intro _ _
          exact Or.inl rfl
        · intro _ j hj hne hjo heq
          rw [hgetD, hpm.2] at heq
          exact hne (slotsInv_unique_page hinv.1 hfid hpm j hj ⟨hjo, heq⟩)
      | none =>
        simp only [hf] at h
        cases hv : victim? s with
        | none => simp [hv] at h
        | some vid =>
          simp only [hv] at h
          split at h
          · next hvid =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            refine cacheInv_setSlot_clock hinv hvid ⟨?_, ?_⟩ ?_ (Or.inl hmode)
            · intro _
              refine ⟨page.2, hlen, ?_⟩
              intro hnotdirty
              simp at hnotdirty
            · intro _ _
              exact Or.inl rfl
            · intro _ j hj _ hjo heq
              exact findSlot_none hf (s.slots[j]'hj) (List.getElem_mem hj) ⟨hjo, heq⟩
          · simp at h
    · simp [hmode, hlen] at h
  · simp [hmode] at h

private theorem cacheInv_rollback {s s' : PagerState}
    (hinv : CacheInv s) (h : rollback s = .ok s') : CacheInv s' := by
  unfold rollback at h
  rcases hinv with ⟨hslots, hclean, hsnapshot⟩
  cases hm : s.mode with
  | idle => simp [hm] at h
  | read =>
    simp only [hm, Except.ok.injEq] at h
    subst h
    refine ⟨hslots, ?_, ?_⟩
    · intro _ slot hmem
      exact hclean (by simp [hm]) slot hmem
    · intro snap hs
      have hcontra := (hsnapshot snap hs).1
      rw [hm] at hcontra
      cases hcontra
  | write =>
    simp only [hm] at h
    cases hs : s.snapshot with
    | none => simp [hs] at h
    | some snap =>
      simp only [hs, Except.ok.injEq] at h
      subst h
      rcases hsnapshot snap hs with ⟨_, hsnapInv, hsnapClean⟩
      refine ⟨hsnapInv, fun _ => hsnapClean, ?_⟩
      intro _ hnone
      simp at hnone

/-! ### Required Theorems -/

theorem initial_cacheInv (disk : LogicalDb) (capacity pageSize : Nat) :
    CacheInv (initialState disk capacity pageSize) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [initialState, emptySlot, slotPage]

/-- Theorem 1a: Every single pager step preserves `CacheInv`. -/
theorem pager_inv_preserved_step {s s' : PagerState}
    (hinv : CacheInv s) (hstep : Step s s') : CacheInv s' := by
  cases hstep with
  | beginRead h => exact cacheInv_beginRead hinv h
  | beginWrite h => exact cacheInv_beginWrite hinv h
  | read h => exact cacheInv_readPage hinv h
  | write h => exact cacheInv_writePage hinv h
  | rollback h => exact cacheInv_rollback hinv h

/-- Theorem 1: Any multi-step pager execution preserves `CacheInv`. -/
theorem pager_inv_preserved {s s' : PagerState}
    (hinv : CacheInv s) (hsteps : Steps s s') : CacheInv s' := by
  induction hsteps with
  | refl => exact hinv
  | step hstep _ ih => exact ih (pager_inv_preserved_step hinv hstep)

/-- Theorem 2: Reading a page immediately after writing it observes the written bytes,
    both in the abstract logical view and operationally via `readPage`. -/
theorem read_after_write_same {state state' : PagerState} {page : PageNo}
    {bytes : PageBytes} {id : PageSlotId}
    (hinv : CacheInv state)
    (hwrite : writePage state page bytes = .ok (state', id)) :
    absPager state' page = some bytes ∧
    ∀ diskBytes, ∃ state'', readPage state' page diskBytes = .ok (state'', id) ∧
      (∃ slot, getSlot? state'' id = some slot ∧ slot.bytes = bytes) ∧
      absPager state'' page = some bytes := by
  have hinv' : CacheInv state' := cacheInv_writePage hinv hwrite
  have hcore : state'.mode = .write ∧
      ∃ hid' : id < state'.slots.length,
        pageMatches (state'.slots[id]'hid') page ∧
        (state'.slots[id]'hid').bytes = bytes ∧
        absPager state' page = some bytes := by
    unfold writePage at hwrite
    by_cases hmode : state.mode = .write
    · by_cases hlen : bytes.length = state.pageSize
      · simp only [hmode, ne_eq, not_true_eq_false, ↓reduceIte, hlen] at hwrite
        cases hf : findSlot? state page with
        | some fid =>
          simp only [hf, Except.ok.injEq, Prod.mk.injEq] at hwrite
          rcases hwrite with ⟨rfl, rfl⟩
          rcases findSlot_mem hf with ⟨hfid, hpm⟩
          have hgetD : state.slots.getD fid emptySlot = state.slots[fid]'hfid := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfid]
            rfl
          have hfid' : fid < (state.slots.set fid { state.slots.getD fid emptySlot with
              bytes := bytes, dirty := true,
              pins := (state.slots.getD fid emptySlot).pins + 1,
              age := state.clock + 1 }).length := by
            simpa using hfid
          refine ⟨hmode, hfid', ?_, ?_, ?_⟩
          · simp only [setSlot]
            rw [List.getElem_set_self hfid']
            exact ⟨by rw [hgetD]; exact hpm.1, by rw [hgetD]; exact hpm.2⟩
          · simp only [setSlot]
            rw [List.getElem_set_self hfid']
          · unfold absPager setSlot
            exact lookup_set_same_of_first state.disk state.slots fid _ page hfid
              ⟨by rw [hgetD]; exact hpm.1, by rw [hgetD]; exact hpm.2⟩
              (slotsInv_unique_page hinv.1 hfid hpm)
        | none =>
          simp only [hf] at hwrite
          cases hv : victim? state with
          | none => simp [hv] at hwrite
          | some vid =>
            simp only [hv] at hwrite
            split at hwrite
            · next hvid =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at hwrite
              rcases hwrite with ⟨rfl, rfl⟩
              have hvid' : vid < (state.slots.set vid
                  ⟨true, page.1, bytes, true, 1, state.clock + 1⟩).length := by
                simpa using hvid
              refine ⟨hmode, hvid', ?_, ?_, ?_⟩
              · simp only [setSlot]
                rw [List.getElem_set_self hvid']
                exact ⟨rfl, rfl⟩
              · simp only [setSlot]
                rw [List.getElem_set_self hvid']
              · unfold absPager setSlot
                exact lookup_set_same_of_absent state.disk state.slots vid _ page hvid
                  ⟨rfl, rfl⟩ (findSlot_none hf)
            · simp at hwrite
      · simp [hmode, hlen] at hwrite
    · simp [hmode] at hwrite
  rcases hcore with ⟨hmode', hid', hmatch', hbytes', habs'⟩
  refine ⟨habs', ?_⟩
  intro diskBytes
  have hunique' := slotsInv_unique_page hinv'.1 hid' hmatch'
  have hfind' : findSlot? state' page = some id :=
    findSlot_eq_of_unique hid' hmatch' hunique'
  refine ⟨pinSlot state' id, ?_, ?_, ?_⟩
  · unfold readPage loadPage
    rw [hmode', hfind']
  · unfold getSlot? pinSlot setSlot
    rw [List.getElem?_eq_getElem hid']
    dsimp only
    have hid'' : id < (state'.slots.set id { state'.slots[id]'hid' with
        pins := (state'.slots[id]'hid').pins + 1,
        age := state'.clock + 1 }).length := by
      simpa using hid'
    rw [List.getElem?_eq_getElem hid'', List.getElem_set_self hid'']
    exact ⟨_, rfl, hbytes'⟩
  · unfold absPager pinSlot setSlot
    rw [List.getElem?_eq_getElem hid']
    dsimp only
    have hres := lookup_set_same_of_first state'.disk state'.slots id
      { state'.slots[id]'hid' with
        pins := (state'.slots[id]'hid').pins + 1,
        age := state'.clock + 1 }
      page hid' hmatch' hunique'
    exact hres.trans (congrArg some hbytes')

/-- Theorem 3: Writing `page` leaves the logical view of every other page unchanged,
    even if `other` was evicted from the cache to make room for `page`. -/
theorem read_after_write_other {state state' : PagerState} {page other : PageNo}
    {bytes : PageBytes} {id : PageSlotId}
    (hinv : CacheInv state)
    (hne : other ≠ page)
    (hwrite : writePage state page bytes = .ok (state', id)) :
    absPager state' other = absPager state other := by
  have hneVal : other.1 ≠ page.1 := fun h => hne (Subtype.ext h)
  unfold writePage at hwrite
  by_cases hmode : state.mode = .write
  · by_cases hlen : bytes.length = state.pageSize
    · simp only [hmode, ne_eq, not_true_eq_false, ↓reduceIte, hlen] at hwrite
      cases hf : findSlot? state page with
      | some fid =>
        simp only [hf, Except.ok.injEq, Prod.mk.injEq] at hwrite
        rcases hwrite with ⟨rfl, rfl⟩
        rcases findSlot_mem hf with ⟨hfid, hpm⟩
        have hgetD : state.slots.getD fid emptySlot = state.slots[fid]'hfid := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfid]
          rfl
        unfold absPager setSlot
        dsimp only
        refine lookup_set_other state.disk state.slots fid _ other ?_ ?_
        · intro hmatch
          have hpno : (state.slots.getD fid emptySlot).pageNo = other.1 := hmatch.2
          rw [hgetD, hpm.2] at hpno
          exact hneVal hpno.symm
        · intro _ hmatch
          have hpno : page.1 = other.1 := hpm.2.symm.trans hmatch.2
          exact hneVal hpno.symm
      | none =>
        simp only [hf] at hwrite
        cases hv : victim? state with
        | none => simp [hv] at hwrite
        | some vid =>
          simp only [hv] at hwrite
          split at hwrite
          · next hvid =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at hwrite
            rcases hwrite with ⟨rfl, rfl⟩
            have hnewNotMatch : ¬pageMatches ⟨true, page.1, bytes, true, 1, state.clock + 1⟩ other := by
              intro hmatch
              exact hneVal hmatch.2.symm
            unfold absPager setSlot
            dsimp only
            by_cases hold : pageMatches (state.slots[vid]'hvid) other
            · refine lookup_set_evict_clean state.disk state.slots vid _ other hvid
                hnewNotMatch (slotsInv_unique_page hinv.1 hvid hold) ?_
              intro hpm
              rcases victim_spec hv with ⟨_, hclean⟩
              have hnotdirty : (state.slots[vid]'hvid).dirty = false := by
                cases hclean with
                | inl hunocc =>
                  rw [hpm.1] at hunocc
                  cases hunocc
                | inr hnd => exact hnd
              have hcoh := hinv.1.1 (state.slots[vid]'hvid) (List.getElem_mem hvid) other
                (slotPage_of_pageMatches hpm)
              cases hcoh with
              | inl hdirty =>
                rw [hnotdirty] at hdirty
                cases hdirty
              | inr hdisk => exact hdisk
            · exact lookup_set_other state.disk state.slots vid _ other hnewNotMatch (fun _ => hold)
          · simp at hwrite
    · simp [hmode, hlen] at hwrite
  · simp [hmode] at hwrite

private theorem loadPage_preserves_meta {s s' : PagerState} {page : PageNo}
    {bytes : Option PageBytes} {id : PageSlotId}
    (h : loadPage s page bytes = .ok (s', id)) :
    s'.disk = s.disk ∧ s'.mode = s.mode ∧ s'.snapshot = s.snapshot := by
  unfold loadPage at h
  cases hf : findSlot? s page with
  | some fid =>
    simp only [hf, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    unfold pinSlot setSlot
    cases s.slots[fid]? <;> simp
  | none =>
    simp only [hf] at h
    cases hv : victim? s with
    | none => simp [hv] at h
    | some vid =>
      cases bytes with
      | none => simp [hv] at h
      | some b =>
        simp only [hv] at h
        split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp [setSlot]
        · simp at h

private theorem readPage_preserves_meta {s s' : PagerState} {page : PageNo}
    {bytes : Option PageBytes} {id : PageSlotId}
    (h : readPage s page bytes = .ok (s', id)) :
    s'.disk = s.disk ∧ s'.mode = s.mode ∧ s'.snapshot = s.snapshot := by
  unfold readPage at h
  cases hm : s.mode with
  | idle => simp [hm] at h
  | read =>
    simp only [hm] at h
    simpa [hm] using loadPage_preserves_meta h
  | write =>
    simp only [hm] at h
    simpa [hm] using loadPage_preserves_meta h

private theorem writePage_preserves_meta {s s' : PagerState} {page : PageNo}
    {bytes : PageBytes} {id : PageSlotId}
    (h : writePage s page bytes = .ok (s', id)) :
    s'.disk = s.disk ∧ s'.mode = s.mode ∧ s'.snapshot = s.snapshot := by
  unfold writePage at h
  by_cases hmode : s.mode = .write
  · by_cases hlen : bytes.length = s.pageSize
    · simp only [hmode, ne_eq, not_true_eq_false, ↓reduceIte, hlen] at h
      cases hf : findSlot? s page with
      | some fid =>
        simp only [hf, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [setSlot]
      | none =>
        simp only [hf] at h
        cases hv : victim? s with
        | none => simp [hv] at h
        | some vid =>
          simp only [hv] at h
          split at h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp [setSlot]
          · simp at h
    · simp [hmode, hlen] at h
  · simp [hmode] at h

private theorem writeTxSteps_preserves_meta {s1 s2 : PagerState}
    (hsteps : WriteTxSteps s1 s2) :
    s2.disk = s1.disk ∧ s2.mode = s1.mode ∧ s2.snapshot = s1.snapshot := by
  induction hsteps with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | read h _ ih =>
    have hm := readPage_preserves_meta h
    exact ⟨ih.1.trans hm.1, ih.2.1.trans hm.2.1, ih.2.2.trans hm.2.2⟩
  | write h _ ih =>
    have hm := writePage_preserves_meta h
    exact ⟨ih.1.trans hm.1, ih.2.1.trans hm.2.1, ih.2.2.trans hm.2.2⟩

/-- Theorem 4: Rolling back a write transaction after any sequence of reads and writes
    always succeeds and restores the exact cache snapshot and logical database view
    captured at `beginWrite`. -/
theorem rollback_restores_snapshot {s0 s1 s2 : PagerState}
    (hbegin : beginWrite s0 = .ok s1)
    (hsteps : WriteTxSteps s1 s2) :
    ∃ s3, rollback s2 = .ok s3 ∧
      s3.slots = s0.slots ∧
      s3.mode = .idle ∧
      s3.snapshot = none ∧
      absPager s3 = absPager s0 := by
  have h1 : s1.disk = s0.disk ∧ s1.mode = .write ∧ s1.snapshot = some s0.slots := by
    unfold beginWrite at hbegin
    cases hm : s0.mode with
    | write => simp [hm] at hbegin
    | idle =>
      simp only [hm, Except.ok.injEq] at hbegin
      subst hbegin
      exact ⟨rfl, rfl, rfl⟩
    | read =>
      simp only [hm, Except.ok.injEq] at hbegin
      subst hbegin
      exact ⟨rfl, rfl, rfl⟩
  have h2 := writeTxSteps_preserves_meta hsteps
  have hdisk : s2.disk = s0.disk := h2.1.trans h1.1
  have hmode : s2.mode = .write := h2.2.1.trans h1.2.1
  have hsnap : s2.snapshot = some s0.slots := h2.2.2.trans h1.2.2
  refine ⟨{ s2 with slots := s0.slots, mode := .idle, snapshot := none }, ?_, rfl, rfl, rfl, ?_⟩
  · unfold rollback
    rw [hmode, hsnap]
  · funext page
    unfold absPager
    dsimp only
    rw [hdisk]

private theorem loadPage_no_oob {state state' : PagerState} {page : PageNo}
    {diskBytes : Option PageBytes} {id : PageSlotId}
    (h : loadPage state page diskBytes = .ok (state', id)) :
    state'.slots.length = state.slots.length ∧
    id < state'.slots.length ∧
    (getSlot? state' id).isSome = true := by
  unfold loadPage at h
  cases hf : findSlot? state page with
  | some fid =>
    simp only [hf, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hfid : fid < state.slots.length := (findSlot_mem hf).1
    have hlen : (pinSlot state fid).slots.length = state.slots.length := by
      unfold pinSlot setSlot
      rw [List.getElem?_eq_getElem hfid]
      simp
    have hfid' : fid < (pinSlot state fid).slots.length := by
      rw [hlen]
      exact hfid
    refine ⟨hlen, hfid', ?_⟩
    unfold getSlot?
    rw [List.getElem?_eq_getElem hfid']
    rfl
  | none =>
    simp only [hf] at h
    cases hv : victim? state with
    | none => simp [hv] at h
    | some vid =>
      cases diskBytes with
      | none => simp [hv] at h
      | some bytes =>
        simp only [hv] at h
        split at h
        · next hcond =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hcond' : vid < state.slots.length ∧ bytes.length = state.pageSize := by
            simpa [Bool.and_eq_true, decide_eq_true_eq] using hcond
          have hvid : vid < state.slots.length := hcond'.1
          have hlen : ({ setSlot state vid ⟨true, page.1, bytes, false, 1, state.clock + 1⟩ with
              clock := state.clock + 1 }).slots.length = state.slots.length := by
            simp [setSlot]
          have hvid' : vid < ({ setSlot state vid ⟨true, page.1, bytes, false, 1, state.clock + 1⟩ with
              clock := state.clock + 1 }).slots.length := by
            rw [hlen]
            exact hvid
          refine ⟨hlen, hvid', ?_⟩
          unfold getSlot?
          rw [List.getElem?_eq_getElem hvid']
          rfl
        · simp at h

/-- Theorem 5: Every cache and pager operation is total, preserves the fixed arena capacity,
    and never returns an out-of-bounds `PageSlotId`. -/
theorem cache_ops_total_no_oob :
    (∀ (state : PagerState) (page : PageNo) (id : PageSlotId),
      findSlot? state page = some id →
      id < state.slots.length ∧ (getSlot? state id).isSome = true) ∧
    (∀ (state : PagerState) (id : PageSlotId),
      victim? state = some id →
      id < state.slots.length ∧ (getSlot? state id).isSome = true) ∧
    (∀ (state state' : PagerState) (page : PageNo) (diskBytes : Option PageBytes) (id : PageSlotId),
      loadPage state page diskBytes = .ok (state', id) →
      state'.slots.length = state.slots.length ∧ id < state'.slots.length ∧
        (getSlot? state' id).isSome = true) ∧
    (∀ (state state' : PagerState) (page : PageNo) (diskBytes : Option PageBytes) (id : PageSlotId),
      readPage state page diskBytes = .ok (state', id) →
      state'.slots.length = state.slots.length ∧ id < state'.slots.length ∧
        (getSlot? state' id).isSome = true) ∧
    (∀ (state state' : PagerState) (page : PageNo) (bytes : PageBytes) (id : PageSlotId),
      writePage state page bytes = .ok (state', id) →
      state'.slots.length = state.slots.length ∧ id < state'.slots.length ∧
        (getSlot? state' id).isSome = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro state page id hf
    have hi : id < state.slots.length := (findSlot_mem hf).1
    refine ⟨hi, ?_⟩
    unfold getSlot?
    rw [List.getElem?_eq_getElem hi]
    rfl
  · intro state id hv
    have hi : id < state.slots.length := victim_bounds hv
    refine ⟨hi, ?_⟩
    unfold getSlot?
    rw [List.getElem?_eq_getElem hi]
    rfl
  · intro state state' page diskBytes id h
    exact loadPage_no_oob h
  · intro state state' page diskBytes id h
    unfold readPage at h
    cases hm : state.mode with
    | idle => simp [hm] at h
    | read =>
      simp only [hm] at h
      exact loadPage_no_oob h
    | write =>
      simp only [hm] at h
      exact loadPage_no_oob h
  · intro state state' page bytes id h
    unfold writePage at h
    by_cases hmode : state.mode = .write
    · by_cases hlen : bytes.length = state.pageSize
      · simp only [hmode, ne_eq, not_true_eq_false, ↓reduceIte, hlen] at h
        cases hf : findSlot? state page with
        | some fid =>
          simp only [hf, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hfid : fid < state.slots.length := (findSlot_mem hf).1
          have hfid' : fid < (state.slots.set fid { state.slots.getD fid emptySlot with
              bytes := bytes, dirty := true,
              pins := (state.slots.getD fid emptySlot).pins + 1,
              age := state.clock + 1 }).length := by
            simpa using hfid
          refine ⟨by simp [setSlot], hfid', ?_⟩
          unfold getSlot? setSlot
          dsimp only
          rw [List.getElem?_eq_getElem hfid']
          rfl
        | none =>
          simp only [hf] at h
          cases hv : victim? state with
          | none => simp [hv] at h
          | some vid =>
            simp only [hv] at h
            split at h
            · next hvid =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have hvid' : vid < (state.slots.set vid
                  ⟨true, page.1, bytes, true, 1, state.clock + 1⟩).length := by
                simpa using hvid
              refine ⟨by simp [setSlot], hvid', ?_⟩
              unfold getSlot? setSlot
              dsimp only
              rw [List.getElem?_eq_getElem hvid']
              rfl
            · simp at h
      · simp [hmode, hlen] at h
    · simp [hmode] at h

end VSqlite.Proofs.PagerCache
