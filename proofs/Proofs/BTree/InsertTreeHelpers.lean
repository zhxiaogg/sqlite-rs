/-
  Kernel-checked Lean 4 helpers for Table & Index B-tree invariants:
  `all_inBounds`, `BalancedLeaves`, `height`, `StrictlySorted`, `reRoot`,
  and interior-node splitting (Phase 2.5 — Module 2 of 5).

  Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/
import Specs.BTree.Insert
import Proofs.BTree.InsertLeaf

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree

/-! ### 1. Generic `StrictlySorted` & `Nodup` Helpers -/

theorem strictlySorted_append {K : Type} {cmp : K → K → Ordering}
    {xs ys : List K} (hxs : StrictlySorted cmp xs) (hys : StrictlySorted cmp ys)
    (hBridge : ∀ a ∈ xs, ∀ b ∈ ys, cmp a b = .lt) :
    StrictlySorted cmp (xs ++ ys) := by
  induction xs with
  | nil => exact hys
  | cons a rest ih =>
      cases rest with
      | nil =>
          cases ys with
          | nil => trivial
          | cons b _ =>
              exact ⟨hBridge a (List.mem_cons_self ..) b (List.mem_cons_self ..), hys⟩
      | cons _ _ =>
          exact ⟨hxs.1, ih hxs.2 (fun x hx y hy => hBridge x (List.mem_cons_of_mem _ hx) y hy)⟩

theorem nodup_append_new {xs ys : List Nat}
    (hxs : xs.Nodup) (hys : ys.Nodup)
    (hDisj : ∀ p, p ∈ xs → p ∉ ys) : (xs ++ ys).Nodup :=
  List.nodup_append.mpr ⟨hxs, hys, fun a ha _ hb hEq => hDisj a ha (hEq ▸ hb)⟩

/-! ### 2. `TableTreeInv` Extraction Helpers -/

theorem tableTreeInv_all_inBounds :
    ∀ {h : Nat} {lo hi : Option RowId} {t : TableTree},
      TableTreeInv lo hi h t →
      ∀ e ∈ AbsTable t, tableKeyInBounds lo hi e.1 = true
  | 0, _, _, .leaf _ entries, hv => by
      simp only [TableTreeInv] at hv
      exact tableLeafEntriesValid_all_inBounds hv
  | _ + 1, _, _, .leaf _ _, hv => by simp only [TableTreeInv] at hv
  | 0, _, _, .interior _ _ _, hv => by simp only [TableTreeInv] at hv
  | h + 1, lo, hi, .interior _ cells r, hv => by
      simp only [TableTreeInv] at hv
      have go : ∀ {lo' : Option RowId} {cs : List (TableTree × RowId)},
          TableCellsInv lo' hi h cs r →
          ∀ e ∈ AbsTableCells cs ++ AbsTable r, tableKeyInBounds lo' hi e.1 = true := by
        intro lo' cs hcs
        induction cs generalizing lo' with
        | nil =>
            simp only [TableCellsInv] at hcs
            simp only [AbsTableCells, List.nil_append]
            exact tableTreeInv_all_inBounds hcs
        | cons hd rest ih =>
            rcases hd with ⟨c, ck⟩
            simp only [TableCellsInv] at hcs
            rcases hcs with ⟨hck, hc, hrest⟩
            simp only [AbsTableCells, List.append_assoc]
            intro e he
            rcases List.mem_append.mp he with hec | herest
            · have hIn := tableTreeInv_all_inBounds hc e hec
              apply tableKeyInBounds_mono_hi _ hIn
              cases hi with
              | none => trivial
              | some u =>
                  simp only [tableKeyInBounds, Bool.and_eq_true, bne_iff_ne, ne_eq] at hck
                  exact hck.2
            · have hIn := ih hrest e herest
              apply tableKeyInBounds_mono_lo _ hIn
              cases lo' with
              | none => trivial
              | some l =>
                  simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hck
                  dsimp only; rw [hck.1]; decide
      exact go hv

theorem tableTreeInv_balanced :
    ∀ {h : Nat} {lo hi : Option RowId} {t : TableTree},
      TableTreeInv lo hi h t → TableBalancedLeaves h t
  | 0, _, _, .leaf _ _, _ => by simp [TableBalancedLeaves]
  | _ + 1, _, _, .leaf _ _, hv => by simp only [TableTreeInv] at hv
  | 0, _, _, .interior _ _ _, hv => by simp only [TableTreeInv] at hv
  | h + 1, lo, hi, .interior _ cells r, hv => by
      simp only [TableTreeInv] at hv
      simp only [TableBalancedLeaves]
      have go : ∀ {lo' : Option RowId} {cs : List (TableTree × RowId)},
          TableCellsInv lo' hi h cs r →
          TableCellsBalanced h cs ∧ TableBalancedLeaves h r := by
        intro lo' cs hcs
        induction cs generalizing lo' with
        | nil =>
            simp only [TableCellsInv] at hcs
            exact ⟨by simp [TableCellsBalanced], tableTreeInv_balanced hcs⟩
        | cons hd rest ih =>
            rcases hd with ⟨c, ck⟩
            simp only [TableCellsInv] at hcs
            rcases hcs with ⟨_, hc, hrest⟩
            have ⟨h1, h2⟩ := ih hrest
            exact ⟨by simp only [TableCellsBalanced]; exact ⟨tableTreeInv_balanced hc, h1⟩, h2⟩
      exact go hv

theorem tableTreeInv_height :
    ∀ {h : Nat} {lo hi : Option RowId} {t : TableTree},
      TableTreeInv lo hi h t → t.height = h
  | 0, _, _, .leaf _ _, _ => rfl
  | _ + 1, _, _, .leaf _ _, hv => by simp only [TableTreeInv] at hv
  | 0, _, _, .interior _ _ _, hv => by simp only [TableTreeInv] at hv
  | h + 1, lo, hi, .interior _ cells r, hv => by
      simp only [TableTreeInv] at hv
      have go : ∀ {lo' : Option RowId} {cs : List (TableTree × RowId)},
          TableCellsInv lo' hi h cs r → r.height = h := by
        intro lo' cs hcs
        induction cs generalizing lo' with
        | nil => simp only [TableCellsInv] at hcs; exact tableTreeInv_height hcs
        | cons hd rest ih =>
            rcases hd with ⟨_, _⟩
            simp only [TableCellsInv] at hcs
            exact ih hcs.2.2
      simp only [TableTree.height, go hv]

private theorem tableLeafEntriesValid_sorted {lo hi : Option RowId}
    {entries : List (RowId × Payload)}
    (hv : tableLeafEntriesValid lo hi entries = true) :
    StrictlySorted compareRowid (entries.map Prod.fst) := by
  induction entries generalizing lo with
  | nil => trivial
  | cons hd rest ih =>
      rcases hd with ⟨ek, ev⟩
      simp only [tableLeafEntriesValid, Bool.and_eq_true] at hv
      cases rest with
      | nil => trivial
      | cons hd2 tl2 =>
          rcases hd2 with ⟨k2, v2⟩
          have hv2 := hv.2
          simp only [tableLeafEntriesValid, Bool.and_eq_true, tableKeyInBounds, beq_iff_eq] at hv2
          exact ⟨cmp_lt_of_gt compareRowid_lawful hv2.1.1, ih hv.2⟩

theorem tableTreeInv_sorted :
    ∀ {h : Nat} {lo hi : Option RowId} {t : TableTree},
      TableTreeInv lo hi h t →
      StrictlySorted compareRowid ((AbsTable t).map Prod.fst)
  | 0, _, _, .leaf _ entries, hv => by
      simp only [TableTreeInv] at hv
      exact tableLeafEntriesValid_sorted hv
  | _ + 1, _, _, .leaf _ _, hv => by simp only [TableTreeInv] at hv
  | 0, _, _, .interior _ _ _, hv => by simp only [TableTreeInv] at hv
  | h + 1, lo, hi, .interior _ cells r, hv => by
      simp only [TableTreeInv] at hv
      simp only [AbsTable]
      have go : ∀ {lo' : Option RowId} {cs : List (TableTree × RowId)},
          TableCellsInv lo' hi h cs r →
          StrictlySorted compareRowid ((AbsTableCells cs ++ AbsTable r).map Prod.fst) := by
        intro lo' cs hcs
        induction cs generalizing lo' with
        | nil =>
            simp only [TableCellsInv] at hcs
            simp only [AbsTableCells, List.nil_append]
            exact tableTreeInv_sorted hcs
        | cons hd rest ih =>
            rcases hd with ⟨c, ck⟩
            simp only [TableCellsInv] at hcs
            rcases hcs with ⟨_, hc, hrest⟩
            simp only [AbsTableCells, List.append_assoc, List.map_append]
            rw [← List.map_append]
            apply strictlySorted_append (tableTreeInv_sorted hc) (ih hrest)
            intro a ha b hb
            rcases List.mem_map.mp ha with ⟨ea, hea, rfl⟩
            rcases List.mem_map.mp hb with ⟨eb, heb, rfl⟩
            have haIn := tableTreeInv_all_inBounds hc ea hea
            have hInt : TableTreeInv (some ck) hi (h + 1) (.interior 0 rest r) := by
              simp only [TableTreeInv]; exact hrest
            have hbIn := tableTreeInv_all_inBounds hInt eb heb
            simp only [tableKeyInBounds, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at haIn hbIn
            have hckb : compareRowid ck eb.1 = .lt := cmp_lt_of_gt compareRowid_lawful hbIn.1
            cases hca : compareRowid ea.1 ck with
            | gt => exact absurd hca haIn.2
            | eq => exact compareRowid_lawful.lt_of_eq_of_lt ea.1 ck eb.1 hca hckb
            | lt => exact compareRowid_lawful.trans_lt ea.1 ck eb.1 hca hckb
      exact go hv

/-- Strict upper bound `sep < u` when `hi = some u`. -/
def StrictUpperRowId (hi : Option RowId) (sep : RowId) : Prop :=
  match hi with | none => True | some u => compareRowid sep u = .lt

theorem tableKeyInBounds_strict_hi_of_witness {sep rk : RowId} {hi : Option RowId}
    (hRk : tableKeyInBounds (some sep) hi rk = true) :
    StrictUpperRowId hi sep := by
  cases hi with
  | none => trivial
  | some u =>
      simp only [tableKeyInBounds, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hRk
      have hsr : compareRowid sep rk = .lt := cmp_lt_of_gt compareRowid_lawful hRk.1
      cases hru : compareRowid rk u with
      | gt => exact absurd hru hRk.2
      | eq => exact compareRowid_lawful.lt_of_lt_of_eq sep rk u hsr hru
      | lt => exact compareRowid_lawful.trans_lt sep rk u hsr hru

theorem reRootTable_inv {lo hi : Option RowId} {h : Nat} {t : TableTree} {p : Nat}
    (hv : TableTreeInv lo hi h t) : TableTreeInv lo hi h (reRootTable t p) := by
  cases t <;> cases h <;> simp only [reRootTable, TableTreeInv] at hv ⊢ <;> exact hv

theorem reRootTable_abs (t : TableTree) (p : Nat) :
    AbsTable (reRootTable t p) = AbsTable t := by
  cases t <;> rfl

theorem reRootTable_pages (t : TableTree) (p : Nat) :
    (reRootTable t p).pages = p :: t.pages.tail := by
  cases t <;> rfl

/-! ### 3. `IndexTreeInv` Extraction Helpers -/

theorem indexTreeInv_all_inBounds :
    ∀ {h : Nat} {lo hi : Option IndexKey} {t : IndexTree},
      IndexTreeInv lo hi h t →
      ∀ e ∈ AbsIndex t, indexKeyInBounds lo hi e.1 = true
  | 0, _, _, .leaf _ entries, hv => by
      simp only [IndexTreeInv] at hv
      intro e he
      simp only [AbsIndex, List.mem_map] at he
      rcases he with ⟨k, hk, rfl⟩
      exact indexLeafEntriesValid_all_inBounds hv k hk
  | _ + 1, _, _, .leaf _ _, hv => by simp only [IndexTreeInv] at hv
  | 0, _, _, .interior _ _ _, hv => by simp only [IndexTreeInv] at hv
  | h + 1, lo, hi, .interior _ cells r, hv => by
      simp only [IndexTreeInv] at hv
      have go : ∀ {lo' : Option IndexKey} {cs : List (IndexTree × IndexKey)},
          IndexCellsInv lo' hi h cs r →
          ∀ e ∈ AbsIndexCells cs ++ AbsIndex r, indexKeyInBounds lo' hi e.1 = true := by
        intro lo' cs hcs
        induction cs generalizing lo' with
        | nil =>
            simp only [IndexCellsInv] at hcs
            simp only [AbsIndexCells, List.nil_append]
            exact indexTreeInv_all_inBounds hcs
        | cons hd rest ih =>
            rcases hd with ⟨c, ck⟩
            simp only [IndexCellsInv] at hcs
            rcases hcs with ⟨hck, hc, hrest⟩
            simp only [AbsIndexCells, List.append_assoc]
            intro e he
            rcases List.mem_append.mp he with hec | he2
            · have hIn := indexTreeInv_all_inBounds hc e hec
              apply indexKeyInBounds_mono_hi _ hIn
              cases hi with
              | none => trivial
              | some u =>
                  simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hck
                  dsimp only; rw [hck.2]; decide
            · rcases List.mem_append.mp he2 with hek | herest
              · rw [List.mem_singleton.mp hek]; exact hck
              · have hIn := ih hrest e herest
                apply indexKeyInBounds_mono_lo _ hIn
                cases lo' with
                | none => trivial
                | some l =>
                    simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hck
                    dsimp only; rw [hck.1]; decide
      exact go hv

theorem indexTreeInv_balanced :
    ∀ {h : Nat} {lo hi : Option IndexKey} {t : IndexTree},
      IndexTreeInv lo hi h t → IndexBalancedLeaves h t
  | 0, _, _, .leaf _ _, _ => by simp [IndexBalancedLeaves]
  | _ + 1, _, _, .leaf _ _, hv => by simp only [IndexTreeInv] at hv
  | 0, _, _, .interior _ _ _, hv => by simp only [IndexTreeInv] at hv
  | h + 1, lo, hi, .interior _ cells r, hv => by
      simp only [IndexTreeInv] at hv
      simp only [IndexBalancedLeaves]
      have go : ∀ {lo' : Option IndexKey} {cs : List (IndexTree × IndexKey)},
          IndexCellsInv lo' hi h cs r →
          IndexCellsBalanced h cs ∧ IndexBalancedLeaves h r := by
        intro lo' cs hcs
        induction cs generalizing lo' with
        | nil =>
            simp only [IndexCellsInv] at hcs
            exact ⟨by simp [IndexCellsBalanced], indexTreeInv_balanced hcs⟩
        | cons hd rest ih =>
            rcases hd with ⟨c, ck⟩
            simp only [IndexCellsInv] at hcs
            rcases hcs with ⟨_, hc, hrest⟩
            have ⟨h1, h2⟩ := ih hrest
            exact ⟨by simp only [IndexCellsBalanced]; exact ⟨indexTreeInv_balanced hc, h1⟩, h2⟩
      exact go hv

theorem indexTreeInv_height :
    ∀ {h : Nat} {lo hi : Option IndexKey} {t : IndexTree},
      IndexTreeInv lo hi h t → t.height = h
  | 0, _, _, .leaf _ _, _ => rfl
  | _ + 1, _, _, .leaf _ _, hv => by simp only [IndexTreeInv] at hv
  | 0, _, _, .interior _ _ _, hv => by simp only [IndexTreeInv] at hv
  | h + 1, lo, hi, .interior _ cells r, hv => by
      simp only [IndexTreeInv] at hv
      have go : ∀ {lo' : Option IndexKey} {cs : List (IndexTree × IndexKey)},
          IndexCellsInv lo' hi h cs r → r.height = h := by
        intro lo' cs hcs
        induction cs generalizing lo' with
        | nil => simp only [IndexCellsInv] at hcs; exact indexTreeInv_height hcs
        | cons hd rest ih =>
            rcases hd with ⟨_, _⟩
            simp only [IndexCellsInv] at hcs
            exact ih hcs.2.2
      simp only [IndexTree.height, go hv]

private theorem indexLeafEntriesValid_sorted {lo hi : Option IndexKey}
    {entries : List IndexKey}
    (hv : indexLeafEntriesValid lo hi entries = true) :
    StrictlySorted compareRecordBinary ((entries.map (fun k => (k, ()))).map Prod.fst) := by
  induction entries generalizing lo with
  | nil => trivial
  | cons ek rest ih =>
      simp only [indexLeafEntriesValid, Bool.and_eq_true] at hv
      cases rest with
      | nil => trivial
      | cons k2 tl2 =>
          have hv2 := hv.2
          simp only [indexLeafEntriesValid, Bool.and_eq_true, indexKeyInBounds, beq_iff_eq] at hv2
          exact ⟨cmp_lt_of_gt compareRecordBinary_lawful hv2.1.1, ih hv.2⟩

theorem indexTreeInv_sorted :
    ∀ {h : Nat} {lo hi : Option IndexKey} {t : IndexTree},
      IndexTreeInv lo hi h t →
      StrictlySorted compareRecordBinary ((AbsIndex t).map Prod.fst)
  | 0, _, _, .leaf _ entries, hv => by
      simp only [IndexTreeInv] at hv
      exact indexLeafEntriesValid_sorted hv
  | _ + 1, _, _, .leaf _ _, hv => by simp only [IndexTreeInv] at hv
  | 0, _, _, .interior _ _ _, hv => by simp only [IndexTreeInv] at hv
  | h + 1, lo, hi, .interior _ cells r, hv => by
      simp only [IndexTreeInv] at hv
      simp only [AbsIndex]
      have go : ∀ {lo' : Option IndexKey} {cs : List (IndexTree × IndexKey)},
          IndexCellsInv lo' hi h cs r →
          StrictlySorted compareRecordBinary ((AbsIndexCells cs ++ AbsIndex r).map Prod.fst) := by
        intro lo' cs hcs
        induction cs generalizing lo' with
        | nil =>
            simp only [IndexCellsInv] at hcs
            simp only [AbsIndexCells, List.nil_append]
            exact indexTreeInv_sorted hcs
        | cons hd rest ih =>
            rcases hd with ⟨c, ck⟩
            simp only [IndexCellsInv] at hcs
            rcases hcs with ⟨_, hc, hrest⟩
            simp only [AbsIndexCells, List.append_assoc, List.map_append, List.map_cons,
              List.cons_append]
            rw [← List.map_append (f := Prod.fst) (l₁ := AbsIndexCells rest) (l₂ := AbsIndex r)]
            apply strictlySorted_append (indexTreeInv_sorted hc)
            · have hRestSort := ih hrest
              have hBridge : ∀ b ∈ (AbsIndexCells rest ++ AbsIndex r).map Prod.fst,
                  compareRecordBinary ck b = .lt := by
                intro b hb
                rcases List.mem_map.mp hb with ⟨eb, heb, rfl⟩
                have hInt : IndexTreeInv (some ck) hi (h + 1) (.interior 0 rest r) := by
                  simp only [IndexTreeInv]; exact hrest
                have hbIn := indexTreeInv_all_inBounds hInt eb heb
                simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hbIn
                exact cmp_lt_of_gt compareRecordBinary_lawful hbIn.1
              cases hM : (AbsIndexCells rest ++ AbsIndex r).map Prod.fst with
              | nil => simp [StrictlySorted]
              | cons b bs =>
                  rw [hM] at hRestSort
                  exact ⟨hBridge b (by simp [hM]), hRestSort⟩
            · intro a ha b hb
              rcases List.mem_map.mp ha with ⟨ea, hea, rfl⟩
              have haIn := indexTreeInv_all_inBounds hc ea hea
              simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at haIn
              rcases List.mem_cons.mp hb with rfl | hbRest
              · exact haIn.2
              · rcases List.mem_map.mp hbRest with ⟨eb, heb, rfl⟩
                have hInt : IndexTreeInv (some ck) hi (h + 1) (.interior 0 rest r) := by
                  simp only [IndexTreeInv]; exact hrest
                have hbIn := indexTreeInv_all_inBounds hInt eb heb
                simp only [indexKeyInBounds, Bool.and_eq_true, beq_iff_eq] at hbIn
                exact compareRecordBinary_lawful.trans_lt ea.1 ck eb.1 haIn.2
                  (cmp_lt_of_gt compareRecordBinary_lawful hbIn.1)
      exact go hv

theorem reRootIndex_inv {lo hi : Option IndexKey} {h : Nat} {t : IndexTree} {p : Nat}
    (hv : IndexTreeInv lo hi h t) : IndexTreeInv lo hi h (reRootIndex t p) := by
  cases t <;> cases h <;> simp only [reRootIndex, IndexTreeInv] at hv ⊢ <;> exact hv

theorem reRootIndex_abs (t : IndexTree) (p : Nat) :
    AbsIndex (reRootIndex t p) = AbsIndex t := by
  cases t <;> rfl

theorem reRootIndex_pages (t : IndexTree) (p : Nat) :
    (reRootIndex t p).pages = p :: t.pages.tail := by
  cases t <;> rfl

end VSqlite.Proofs.BTree
