/-
  Human-owned specification of the fixed-capacity arena page cache and logical pager.
  All operations are total. Disk reads are explicit arguments; this phase has no disk writes.
-/

namespace VSqlite.Specs.PagerState

/-- One-based database page number. -/
abbrev PageNo := { n : Nat // 0 < n }

/-- Index into the fixed-capacity page arena. -/
abbrev PageSlotId := Nat

/-- Uniformly sized page contents. -/
abbrev PageBytes := List UInt8

/-- Complete logical database view, including pages not resident in the cache. -/
abbrev LogicalDb := PageNo → Option PageBytes

inductive TxMode where
  | idle | read | write
  deriving DecidableEq, Repr

structure CacheSlot where
  occupied : Bool
  pageNo : Nat
  bytes : PageBytes
  dirty : Bool
  pins : Nat
  age : Nat
  deriving Repr

def emptySlot : CacheSlot := ⟨false, 0, [], false, 0, 0⟩

def slotPage (slot : CacheSlot) : Option PageNo :=
  if slot.occupied then
    if h : 0 < slot.pageNo then some ⟨slot.pageNo, h⟩ else none
  else none

structure PagerState where
  disk : LogicalDb
  slots : List CacheSlot
  pageSize : Nat
  mode : TxMode
  snapshot : Option (List CacheSlot)
  clock : Nat

/-- Slot-level coherence, validity, and uniqueness invariants. -/
def SlotsInv (disk : LogicalDb) (pageSize : Nat) (slots : List CacheSlot) : Prop :=
  (∀ slot, slot ∈ slots → ∀ page, slotPage slot = some page →
      slot.dirty ∨ disk page = some slot.bytes) ∧
  (∀ slot, slot ∈ slots → slot.occupied →
      0 < slot.pageNo ∧ slot.bytes.length = pageSize ∧
        (¬slot.dirty → ∃ page : PageNo, page.1 = slot.pageNo ∧
        disk page = some slot.bytes)) ∧
  (∀ i j : Nat, ∀ hi : i < slots.length, ∀ hj : j < slots.length,
      (slots[i]'hi).occupied → (slots[j]'hj).occupied →
      (slots[i]'hi).pageNo = (slots[j]'hj).pageNo → i = j)

/-- A valid state has no duplicate resident pages, only uniformly sized valid pages,
    no dirty cache entry outside a write transaction, and a valid clean snapshot
    whenever a write transaction is active. -/
def CacheInv (state : PagerState) : Prop :=
  SlotsInv state.disk state.pageSize state.slots ∧
  (state.mode ≠ TxMode.write → ∀ slot, slot ∈ state.slots → ¬slot.dirty) ∧
  (∀ snapshot, state.snapshot = some snapshot →
      state.mode = TxMode.write ∧
      SlotsInv state.disk state.pageSize snapshot ∧
      ∀ slot, slot ∈ snapshot → ¬slot.dirty)

/-- Whether a slot is resident for exactly `page`. -/
def pageMatches (slot : CacheSlot) (page : PageNo) : Prop :=
  slot.occupied = true ∧ slot.pageNo = page.1

instance (slot : CacheSlot) (page : PageNo) : Decidable (pageMatches slot page) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- First matching resident page; earlier arena slots take priority. -/
def cacheLookupWithDisk (disk : LogicalDb) (page : PageNo) (slots : List CacheSlot) : Option PageBytes :=
  go slots
where
  go : List CacheSlot → Option PageBytes
    | [] => disk page
    | slot :: rest =>
      if pageMatches slot page then some slot.bytes else go rest

/-- First matching resident page; earlier arena slots take priority. -/
def cacheLookup (page : PageNo) (slots : List CacheSlot) : Option PageBytes :=
  go slots
where
  go : List CacheSlot → Option PageBytes
    | [] => none
    | slot :: rest =>
      if slot.occupied && slot.pageNo == page.1 then some slot.bytes else go rest

/-- Abstraction of the pager's logical, read-your-writes database view. -/
def absPager (state : PagerState) : LogicalDb := fun page =>
  cacheLookupWithDisk state.disk page state.slots

def initialState (disk : LogicalDb) (capacity pageSize : Nat) : PagerState :=
  ⟨disk, List.replicate capacity emptySlot, pageSize, .idle, none, 0⟩

def setSlot (state : PagerState) (id : PageSlotId) (slot : CacheSlot) : PagerState :=
  { state with slots := state.slots.set id slot }

def getSlot? (state : PagerState) (id : PageSlotId) : Option CacheSlot :=
  state.slots[id]?

def findSlot? (state : PagerState) (page : PageNo) : Option PageSlotId :=
  state.slots.findIdx? (fun slot => slot.occupied && slot.pageNo == page.1)

def lookupSlot? (slots : List CacheSlot) (page : PageNo) : Option CacheSlot :=
  slots.find? (fun slot => slot.occupied && slot.pageNo == page.1)

def pinSlot (state : PagerState) (id : PageSlotId) : PagerState :=
  match state.slots[id]? with
  | some slot =>
    { setSlot state id { slot with pins := slot.pins + 1, age := state.clock + 1 } with
      clock := state.clock + 1 }
  | none => state

def canEvict (slot : CacheSlot) : Bool :=
  slot.occupied && !slot.dirty && slot.pins == 0

/-- First empty slot, otherwise the least-recently-used clean unpinned slot.
    Ties select the lowest arena index. -/
def victim? (state : PagerState) : Option PageSlotId :=
  match state.slots.findIdx? (fun slot => !slot.occupied) with
  | some id => some id
  | none =>
    let candidates := state.slots.zipIdx.filter (fun entry => canEvict entry.1)
    candidates.foldl (init := none) fun best entry =>
      match best with
      | none => some entry.2
      | some id =>
        if entry.1.age < (state.slots.getD id emptySlot).age then some entry.2 else some id

inductive CacheError where
  | noTransaction | readOnly | cacheFull | pageNotCached | invalidPageData
  deriving DecidableEq, Repr

def beginRead (state : PagerState) : Except CacheError PagerState :=
  match state.mode with
  | .write => .error .noTransaction
  | _ => .ok { state with mode := .read }

def beginWrite (state : PagerState) : Except CacheError PagerState :=
  match state.mode with
  | .write => .error .noTransaction
  | _ => .ok { state with mode := .write, snapshot := some state.slots }

/-- Total disk-load operation. `diskBytes` is supplied only after the external disk
    read succeeds; an out-of-bounds page is represented by `none` and changes nothing. -/
def loadPage (state : PagerState) (page : PageNo) (diskBytes : Option PageBytes) :
    Except CacheError (PagerState × PageSlotId) :=
  match findSlot? state page with
  | some id => .ok (pinSlot state id, id)
  | none =>
    match victim? state, diskBytes with
    | some id, some bytes =>
      if id < state.slots.length && bytes.length = state.pageSize then
        let slot : CacheSlot := ⟨true, page.1, bytes, false, 1, state.clock + 1⟩
        .ok ({ setSlot state id slot with clock := state.clock + 1 }, id)
      else .error .pageNotCached
    | _, _ => .error .cacheFull

def readPage (state : PagerState) (page : PageNo) (diskBytes : Option PageBytes) :
    Except CacheError (PagerState × PageSlotId) :=
  match state.mode with
  | .idle => .error .noTransaction
  | _ => loadPage state page diskBytes

def writePage (state : PagerState) (page : PageNo) (bytes : PageBytes) :
    Except CacheError (PagerState × PageSlotId) :=
  if state.mode ≠ .write then .error .readOnly
  else if bytes.length ≠ state.pageSize then .error .invalidPageData
  else
    match findSlot? state page with
    | some id =>
      let slot := state.slots.getD id emptySlot
      let updated : CacheSlot := { slot with bytes := bytes, dirty := true, pins := slot.pins + 1, age := state.clock + 1 }
      let next := { setSlot state id updated with clock := state.clock + 1 }
      .ok (next, id)
    | none =>
      match victim? state with
      | some id =>
        if id < state.slots.length then
          let slot : CacheSlot := ⟨true, page.1, bytes, true, 1, state.clock + 1⟩
          .ok ({ setSlot state id slot with clock := state.clock + 1 }, id)
        else .error .cacheFull
      | none => .error .cacheFull

/-- Exact restoration of the cache captured at `beginWrite`. -/
def rollback (state : PagerState) : Except CacheError PagerState :=
  match state.mode with
  | .write =>
    match state.snapshot with
    | some snapshot => .ok { state with slots := snapshot, mode := .idle, snapshot := none }
    | none => .error .noTransaction
  | .read => .ok { state with mode := .idle }
  | .idle => .error .noTransaction

inductive Step : PagerState → PagerState → Prop where
  | beginRead {s s' : PagerState} : beginRead s = .ok s' → Step s s'
  | beginWrite {s s' : PagerState} : beginWrite s = .ok s' → Step s s'
  | read {s s' : PagerState} {page : PageNo} {id : PageSlotId} :
      readPage s page (s.disk page) = .ok (s', id) → Step s s'
  | write {s s' : PagerState} {page : PageNo} {bytes : PageBytes} {id : PageSlotId} :
      writePage s page bytes = .ok (s', id) → Step s s'
  | rollback {s s' : PagerState} : rollback s = .ok s' → Step s s'

inductive Steps : PagerState → PagerState → Prop where
  | refl {s : PagerState} : Steps s s
  | step {s t u : PagerState} : Step s t → Steps t u → Steps s u

/-- Any sequence of reads and writes inside an active write transaction. -/
inductive WriteTxSteps : PagerState → PagerState → Prop where
  | refl {s : PagerState} : WriteTxSteps s s
  | read {s t u : PagerState} {page : PageNo} {bytes : Option PageBytes} {id : PageSlotId} :
      readPage s page bytes = .ok (t, id) → WriteTxSteps t u → WriteTxSteps s u
  | write {s t u : PagerState} {page : PageNo} {bytes : PageBytes} {id : PageSlotId} :
      writePage s page bytes = .ok (t, id) → WriteTxSteps t u → WriteTxSteps s u

end VSqlite.Specs.PagerState
