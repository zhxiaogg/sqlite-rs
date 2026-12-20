/-
  Kernel-checked Lean 4 proofs of `LawfulTotalOrder` for:
  - `compareRowid` (`compareRowid_lawful`)
  - `compareBytesLex` (`compareBytesLex_lawful`)
  - `compareValueBinary` (`compareValueBinary_lawful`)
  - `compareRecordBinary` (`compareRecordBinary_lawful`)
-/
import Specs.BTree.Key

namespace VSqlite.Proofs.BTree

open VSqlite.Specs.BTree
open VSqlite.Specs.Record

/-- Pullback of `LawfulTotalOrder` along any projection `f : α → β`. -/
theorem lawful_of_map {α β : Type} {cmp : β → β → Ordering}
    (h : LawfulTotalOrder cmp) (f : α → β) :
    LawfulTotalOrder (fun a b => cmp (f a) (f b)) where
  refl a := h.refl (f a)
  symm a b := h.symm (f a) (f b)
  trans_lt a b c := h.trans_lt (f a) (f b) (f c)
  trans_eq a b c := h.trans_eq (f a) (f b) (f c)
  lt_of_lt_of_eq a b c := h.lt_of_lt_of_eq (f a) (f b) (f c)
  lt_of_eq_of_lt a b c := h.lt_of_eq_of_lt (f a) (f b) (f c)

/-- `Int.compare` (`compareRowid`) is a `LawfulTotalOrder`. -/
theorem compareRowid_lawful : LawfulTotalOrder compareRowid where
  refl a := by
    simp [compareRowid, compare, compareOfLessAndEq]
  symm a b := by
    change compare (a : Int) (b : Int) = (compare (b : Int) (a : Int)).swap
    simp only [compare, compareOfLessAndEq]
    by_cases h1 : (a : Int) < (b : Int)
    · have h2 : ¬ (b : Int) < (a : Int) := Int.not_lt.mpr (Int.le_of_lt h1)
      have h3 : ¬ (b : Int) = (a : Int) := Ne.symm (Int.ne_of_lt h1)
      simp [h1, h2, h3, Ordering.swap]
    · by_cases h2 : (a : Int) = (b : Int)
      · subst h2; simp [Ordering.swap]
      · have h3 : (b : Int) < (a : Int) :=
          (Int.lt_or_gt_of_ne h2).resolve_left h1
        simp [h1, h2, h3, Ordering.swap]
  trans_lt a b c hab hbc := by
    change compare (a : Int) (b : Int) = .lt at hab
    change compare (b : Int) (c : Int) = .lt at hbc
    change compare (a : Int) (c : Int) = .lt
    simp only [compare, compareOfLessAndEq] at hab hbc ⊢
    by_cases h1 : (a : Int) < (b : Int)
    · by_cases h2 : (b : Int) < (c : Int)
      · have h3 : (a : Int) < (c : Int) := Int.lt_trans h1 h2
        simp [h3]
      · by_cases h2' : (b : Int) = (c : Int) <;> simp [h2, h2'] at hbc
    · by_cases h1' : (a : Int) = (b : Int) <;> simp [h1, h1'] at hab
  trans_eq a b c hab hbc := by
    change compare (a : Int) (b : Int) = .eq at hab
    change compare (b : Int) (c : Int) = .eq at hbc
    change compare (a : Int) (c : Int) = .eq
    simp only [compare, compareOfLessAndEq] at hab hbc ⊢
    have h1 : (a : Int) = (b : Int) := by
      by_cases h : (a : Int) < (b : Int)
      · simp [h] at hab
      · by_cases he : (a : Int) = (b : Int)
        · exact he
        · simp [h, he] at hab
    have h2 : (b : Int) = (c : Int) := by
      by_cases h : (b : Int) < (c : Int)
      · simp [h] at hbc
      · by_cases he : (b : Int) = (c : Int)
        · exact he
        · simp [h, he] at hbc
    subst h1; subst h2; simp
  lt_of_lt_of_eq a b c hab hbc := by
    change compare (a : Int) (b : Int) = .lt at hab
    change compare (b : Int) (c : Int) = .eq at hbc
    change compare (a : Int) (c : Int) = .lt
    simp only [compare, compareOfLessAndEq] at hab hbc ⊢
    have h1 : (a : Int) < (b : Int) := by
      by_cases h : (a : Int) < (b : Int)
      · exact h
      · by_cases he : (a : Int) = (b : Int) <;> simp [h, he] at hab
    have h2 : (b : Int) = (c : Int) := by
      by_cases h : (b : Int) < (c : Int)
      · simp [h] at hbc
      · by_cases he : (b : Int) = (c : Int)
        · exact he
        · simp [h, he] at hbc
    subst h2; simp [h1]
  lt_of_eq_of_lt a b c hab hbc := by
    change compare (a : Int) (b : Int) = .eq at hab
    change compare (b : Int) (c : Int) = .lt at hbc
    change compare (a : Int) (c : Int) = .lt
    simp only [compare, compareOfLessAndEq] at hab hbc ⊢
    have h1 : (a : Int) = (b : Int) := by
      by_cases h : (a : Int) < (b : Int)
      · simp [h] at hab
      · by_cases he : (a : Int) = (b : Int)
        · exact he
        · simp [h, he] at hab
    subst h1; exact hbc

/-- `UInt8` comparison (`compare`) is a `LawfulTotalOrder`. -/
theorem compareUInt8_lawful : LawfulTotalOrder (compare : UInt8 → UInt8 → Ordering) := by
  have heq : (compare : UInt8 → UInt8 → Ordering) =
      fun a b => compareRowid (a.toNat : Int) (b.toNat : Int) := by
    funext a b
    simp only [compare, compareOfLessAndEq, compareRowid]
    have hlt : (a < b) ↔ a.toNat < b.toNat := Iff.rfl
    have heq' : (a = b) ↔ a.toNat = b.toNat :=
      ⟨fun h => h ▸ rfl, UInt8.toNat_inj.mp⟩
    by_cases h1 : a.toNat < b.toNat
    · have ha : a < b := hlt.mpr h1
      have hi : (a.toNat : Int) < (b.toNat : Int) := by omega
      simp [ha, hi]
    · have ha : ¬ (a < b) := fun hc => h1 (hlt.mp hc)
      have hi : ¬ ((a.toNat : Int) < (b.toNat : Int)) := by omega
      by_cases h2 : a.toNat = b.toNat
      · have hb : a = b := heq'.mpr h2
        simp [hb]
      · have hb : ¬ (a = b) := fun hc => h2 (heq'.mp hc)
        have hj : ¬ ((a.toNat : Int) = (b.toNat : Int)) := by omega
        simp [ha, hi, hb, hj]
  rw [heq]
  exact lawful_of_map compareRowid_lawful (fun a : UInt8 => (a.toNat : Int))

/-- Lexicographical lift `compareListLex cmp` preserves `LawfulTotalOrder`. -/
theorem compareListLex_lawful {α : Type} {cmp : α → α → Ordering}
    (h : LawfulTotalOrder cmp) : LawfulTotalOrder (compareListLex cmp) where
  refl := by
    intro a
    induction a with
    | nil => rfl
    | cons x xs ih => simp [compareListLex, h.refl x, ih]
  symm := by
    intro a
    induction a with
    | nil =>
        intro b
        cases b <;> rfl
    | cons x xs ih =>
        intro b
        cases b with
        | nil => rfl
        | cons y ys =>
            simp only [compareListLex]
            have hxy := h.symm x y
            cases h1 : cmp x y <;> cases h2 : cmp y x <;>
              simp_all [Ordering.swap]
  trans_lt := by
    intro a
    induction a with
    | nil =>
        intro b c hab hbc
        cases b with
        | nil => simp [compareListLex] at hab
        | cons y ys =>
            cases c with
            | nil => simp [compareListLex] at hbc
            | cons z zs => rfl
    | cons x xs ih =>
        intro b c hab hbc
        cases b with
        | nil => simp [compareListLex] at hab
        | cons y ys =>
            cases c with
            | nil => simp [compareListLex] at hbc
            | cons z zs =>
                simp only [compareListLex] at hab hbc ⊢
                cases hxy : cmp x y <;> cases hyz : cmp y z <;> simp_all
                · rw [h.trans_lt x y z hxy hyz]
                · rw [h.lt_of_lt_of_eq x y z hxy hyz]
                · rw [h.lt_of_eq_of_lt x y z hxy hyz]
                · rw [h.trans_eq x y z hxy hyz]
                  exact ih ys zs hab hbc
  trans_eq := by
    intro a
    induction a with
    | nil =>
        intro b c hab hbc
        cases b with
        | nil =>
            cases c with
            | nil => rfl
            | cons _ _ => simp [compareListLex] at hbc
        | cons _ _ => simp [compareListLex] at hab
    | cons x xs ih =>
        intro b c hab hbc
        cases b with
        | nil => simp [compareListLex] at hab
        | cons y ys =>
            cases c with
            | nil => simp [compareListLex] at hbc
            | cons z zs =>
                simp only [compareListLex] at hab hbc ⊢
                cases hxy : cmp x y <;> cases hyz : cmp y z <;> simp_all
                rw [h.trans_eq x y z hxy hyz]
                exact ih ys zs hab hbc
  lt_of_lt_of_eq := by
    intro a
    induction a with
    | nil =>
        intro b c hab hbc
        cases b with
        | nil => simp [compareListLex] at hab
        | cons _ _ =>
            cases c with
            | nil => simp [compareListLex] at hbc
            | cons _ _ => rfl
    | cons x xs ih =>
        intro b c hab hbc
        cases b with
        | nil => simp [compareListLex] at hab
        | cons y ys =>
            cases c with
            | nil => simp [compareListLex] at hbc
            | cons z zs =>
                simp only [compareListLex] at hab hbc ⊢
                cases hxy : cmp x y <;> cases hyz : cmp y z <;> simp_all
                · rw [h.lt_of_lt_of_eq x y z hxy hyz]
                · rw [h.trans_eq x y z hxy hyz]
                  exact ih ys zs hab hbc
  lt_of_eq_of_lt := by
    intro a
    induction a with
    | nil =>
        intro b c hab hbc
        cases b with
        | nil =>
            cases c with
            | nil => simp [compareListLex] at hbc
            | cons _ _ => rfl
        | cons _ _ => simp [compareListLex] at hab
    | cons x xs ih =>
        intro b c hab hbc
        cases b with
        | nil => simp [compareListLex] at hab
        | cons y ys =>
            cases c with
            | nil => simp [compareListLex] at hbc
            | cons z zs =>
                simp only [compareListLex] at hab hbc ⊢
                cases hxy : cmp x y <;> cases hyz : cmp y z <;> simp_all
                · rw [h.lt_of_eq_of_lt x y z hxy hyz]
                · rw [h.trans_eq x y z hxy hyz]
                  exact ih ys zs hab hbc

private theorem compareBytesLex_eq_listLex (a b : List UInt8) :
    compareBytesLex a b = compareListLex compare a b := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
      cases b with
      | nil => rfl
      | cons y ys =>
          simp only [compareBytesLex, compareListLex]
          cases compare x y <;> simp [ih]

/-- `compareBytesLex` (`BINARY` byte order) is a `LawfulTotalOrder`. -/
theorem compareBytesLex_lawful : LawfulTotalOrder compareBytesLex := by
  have h := compareListLex_lawful compareUInt8_lawful
  have heq : compareBytesLex = compareListLex compare := by
    funext a b; exact compareBytesLex_eq_listLex a b
  rw [heq]
  exact h

/-- `compareExtNum` is a `LawfulTotalOrder`. -/
theorem compareExtNum_lawful : LawfulTotalOrder compareExtNum where
  refl a := by
    cases a with
    | negInf | posInf => rfl
    | finite x => exact compareRowid_lawful.refl x
  symm a b := by
    cases a <;> cases b <;> try rfl
    exact compareRowid_lawful.symm _ _
  trans_lt a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp only [compareExtNum] at hab hbc ⊢ <;>
      try contradiction <;> try rfl
    exact compareRowid_lawful.trans_lt _ _ _ hab hbc
  trans_eq a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp only [compareExtNum] at hab hbc ⊢ <;>
      try contradiction <;> try rfl
    exact compareRowid_lawful.trans_eq _ _ _ hab hbc
  lt_of_lt_of_eq a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp only [compareExtNum] at hab hbc ⊢ <;>
      try contradiction <;> try rfl
    exact compareRowid_lawful.lt_of_lt_of_eq _ _ _ hab hbc
  lt_of_eq_of_lt a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp only [compareExtNum] at hab hbc ⊢ <;>
      try contradiction <;> try rfl
    exact compareRowid_lawful.lt_of_eq_of_lt _ _ _ hab hbc

/-- `compareSemValue` is a `LawfulTotalOrder`. -/
theorem compareSemValue_lawful : LawfulTotalOrder compareSemValue where
  refl a := by
    cases a with
    | null => rfl
    | num x => exact compareExtNum_lawful.refl x
    | text bs => exact compareBytesLex_lawful.refl bs
    | blob bs => exact compareBytesLex_lawful.refl bs
  symm a b := by
    cases a <;> cases b <;> try rfl
    · exact compareExtNum_lawful.symm _ _
    · exact compareBytesLex_lawful.symm _ _
    · exact compareBytesLex_lawful.symm _ _
  trans_lt a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp [compareSemValue] at hab hbc ⊢
    · exact compareExtNum_lawful.trans_lt _ _ _ hab hbc
    · exact compareBytesLex_lawful.trans_lt _ _ _ hab hbc
    · exact compareBytesLex_lawful.trans_lt _ _ _ hab hbc
  trans_eq a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp [compareSemValue] at hab hbc ⊢
    · exact compareExtNum_lawful.trans_eq _ _ _ hab hbc
    · exact compareBytesLex_lawful.trans_eq _ _ _ hab hbc
    · exact compareBytesLex_lawful.trans_eq _ _ _ hab hbc
  lt_of_lt_of_eq a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp [compareSemValue] at hab hbc ⊢
    · exact compareExtNum_lawful.lt_of_lt_of_eq _ _ _ hab hbc
    · exact compareBytesLex_lawful.lt_of_lt_of_eq _ _ _ hab hbc
    · exact compareBytesLex_lawful.lt_of_lt_of_eq _ _ _ hab hbc
  lt_of_eq_of_lt a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp [compareSemValue] at hab hbc ⊢
    · exact compareExtNum_lawful.lt_of_eq_of_lt _ _ _ hab hbc
    · exact compareBytesLex_lawful.lt_of_eq_of_lt _ _ _ hab hbc
    · exact compareBytesLex_lawful.lt_of_eq_of_lt _ _ _ hab hbc

/-- `compareValueBinary` is a `LawfulTotalOrder`. -/
theorem compareValueBinary_lawful : LawfulTotalOrder compareValueBinary :=
  lawful_of_map compareSemValue_lawful semValue

/-- `compareRecordBinary` is a `LawfulTotalOrder`. -/
theorem compareRecordBinary_lawful : LawfulTotalOrder compareRecordBinary :=
  compareListLex_lawful compareValueBinary_lawful

end VSqlite.Proofs.BTree
