/-
  Human-owned formal specification of B-tree physical page ownership partitioning
  (`Specs.BTree.Ownership`).
  Mirrors `crates/vsqlite-core/src/btree/arena.rs`.
  See `AGENTS.md` and `THREAT_MODEL.md` before modifying files under `specs/`.
-/
import Specs.Core

namespace VSqlite.Specs.BTree

/-- Disjoint ownership classification for every 1-based physical page ID. -/
inductive PageOwnership where
  | reserved
  | free
  | fresh
  deriving DecidableEq, Repr

/-- Every page ID in `xs` lies in the allocated 1-based range `1..=pageCount`. -/
def allInRange (pageCount : Nat) (xs : List Nat) : Prop :=
  ∀ p, p ∈ xs → 1 ≤ p ∧ p ≤ pageCount

/-- Two page-ID lists share no common elements. -/
def Disjoint (xs ys : List Nat) : Prop :=
  ∀ p, p ∈ xs → p ∉ ys

/-- Every allocated 1-based page ID in `1..=pageCount` belongs to `xs` or `ys`. -/
def CoversRange (pageCount : Nat) (xs ys : List Nat) : Prop :=
  ∀ p, 1 ≤ p → p ≤ pageCount → p ∈ xs ∨ p ∈ ys

/-- Core page ownership invariant (parameterized by `reserved` pages):
    `reserved` and `free` are duplicate-free, lie within `1..=pageCount`,
    are pairwise disjoint, and partition `1..=pageCount` (all pages `> pageCount`
    are implicitly unallocated / `fresh`). -/
def OwnershipInv (pageCount : Nat) (reserved free : List Nat) : Prop :=
  reserved.Nodup ∧
  free.Nodup ∧
  allInRange pageCount reserved ∧
  allInRange pageCount free ∧
  Disjoint reserved free ∧
  CoversRange pageCount reserved free

/-- Classifies a 1-based page ID relative to `(pageCount, reserved, free)`. -/
def classifyPage (pageCount : Nat) (_reserved free : List Nat) (p : Nat) : PageOwnership :=
  if p > pageCount then .fresh
  else if free.contains p then .free
  else .reserved

/-- Abstract ownership state tracking `pageCount`, `reserved`, and `free`. -/
structure OwnershipState where
  pageCount : Nat
  reserved  : List Nat
  free      : List Nat
  deriving DecidableEq, Repr

/-- Ownership transition when allocating existing free page `p`. -/
def ownAllocFromFree (st : OwnershipState) (p : Nat) : OwnershipState :=
  { st with reserved := p :: st.reserved, free := st.free.erase p }

/-- Ownership transition when extending the database with a fresh page `pageCount + 1`. -/
def ownAllocFresh (st : OwnershipState) : OwnershipState × Nat :=
  let newPage := st.pageCount + 1
  ({ pageCount := newPage, reserved := newPage :: st.reserved, free := st.free }, newPage)

/-- Ownership transition when returning reserved page `p` to the freelist. -/
def ownFree (st : OwnershipState) (p : Nat) : OwnershipState :=
  { st with reserved := st.reserved.erase p, free := p :: st.free }

end VSqlite.Specs.BTree
