-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Eval
import safecc.Compiler.StackMem

/-!
# A fast memory

The memory of the semantics is a list of all the objects that a program ever
had, so each access walks that list, and a program that makes many calls
takes a time quadratic in their number. Here is the same memory with an array
(`FMem`), and with the list of the allocations that may be live, which is
what the allocation oracle of the compiled programs (`Placement.stack`)
needs to see. `FMem.mem` is the memory that it stands for, and each operation
is proved to do on the one what the operation of `safecc.C.Memory` does on
the other. Nothing in the semantics uses it: it serves
`safecc.Front.Sem.FastEval`, an evaluator proved equal to `evalProg`.
-/

namespace safecc.Front.Sem

open safecc.C

/-- A memory whose allocation oracle is `Placement.stack top`, with the
allocations in an array. -/
structure FMem where
  allocs : Array Allocation
  /-- The allocations that may be live, the last first. -/
  live : List Nat
  limit : Nat
  events : List Event
  top : Nat
  frames : Nat
  floor : Nat
  has : ∀ i a, allocs[i]? = some a → a.live = true → i ∈ live

namespace FMem

/-- The memory that `m` stands for. -/
def mem (m : FMem) : Mem :=
  { allocs := m.allocs.toList, limit := m.limit, events := m.events, place := Placement.stack m.top,
    frames := m.frames, floor := m.floor }

@[simp] theorem mem_get (m : FMem) (i : Nat) : m.mem.allocs[i]? = m.allocs[i]? := by
  simp [mem]

/-- The memory `m`, whose oracle is `Placement.stack top`. -/
def ofMem (m : Mem) (top : Nat) : FMem :=
  { allocs := m.allocs.toArray, live := (List.range m.allocs.length).reverse, limit := m.limit,
    events := m.events, top, frames := m.frames, floor := m.floor
    has := fun i a h _ => by
      have := (Array.getElem?_eq_some_iff.1 h).1
      simpa using this }

theorem ofMem_mem {m : Mem} {top : Nat} (h : m.place = Placement.stack top) : (ofMem m top).mem = m := by
  cases m; simp_all [ofMem, mem]

/-- Replace an allocation by one that is live only if it was. -/
def set (m : FMem) (id : Nat) (a : Allocation) (h : ∀ b, m.allocs[id]? = some b → a.live = true → b.live = true) :
    FMem :=
  match m with
  | ⟨allocs, live, limit, events, top, frames, floor, has⟩ =>
    ⟨allocs.setIfInBounds id a, live, limit, events, top, frames, floor, fun i b hb hl => by
      rw [Array.getElem?_setIfInBounds] at hb
      split at hb
      · rename_i e
        subst e
        split at hb
        · rename_i hi
          cases hb
          exact has id _ (Array.getElem?_eq_getElem hi) (h _ (Array.getElem?_eq_getElem hi) hl)
        · cases hb
      · exact has i b hb hl⟩

theorem set_mem (m : FMem) (id : Nat) (a : Allocation) (h) :
    (m.set id a h).mem = { m.mem with allocs := m.mem.allocs.set id a } := by
  cases m; simp [set, mem]

def withFrames (m : FMem) (n : Nat) : FMem := { m with frames := n }

@[simp] theorem withFrames_mem (m : FMem) (n : Nat) : (m.withFrames n).mem = { m.mem with frames := n } := rfl

/-! ## The operations -/

def check (m : FMem) (p : Pointer) (n align : Nat) : Except UB (AllocId × Nat) :=
  match p.prov with
  | .empty => .error .invalidDeref
  | .alloc id =>
    match m.allocs[id]? with
    | none => .error .invalidDeref
    | some a =>
      if !a.live then .error .deadObject
      else if a.kind != .object then .error .invalidDeref
      else if p.addr < a.base ∨ a.base + a.size < p.addr + n then .error .outOfBounds
      else if align ≠ 0 ∧ p.addr % align ≠ 0 then .error .misaligned
      else .ok (id, p.addr - a.base)

theorem check_eq (m : FMem) (p : Pointer) (n al : Nat) : m.check p n al = m.mem.check p n al := by
  unfold check Mem.check; simp only [mem_get]; rfl

def loadBytes (m : FMem) (p : Pointer) (n align : Nat) : Except UB (List MemByte) := do
  let (id, off) ← m.check p n align
  match m.allocs[id]? with
  | none => .error .invalidDeref
  | some a => .ok ((a.bytes.drop off).take n)

theorem loadBytes_eq (m : FMem) (p : Pointer) (n al : Nat) :
    m.loadBytes p n al = m.mem.loadBytes p n al := by
  unfold loadBytes Mem.loadBytes; simp only [check_eq, mem_get]; rfl

/-- `Mem.storeBytes`. -/
def storeBytes (m : FMem) (p : Pointer) (bs : List MemByte) (align : Nat) : Except UB FMem :=
  match m.check p bs.length align with
  | .error e => .error e
  | .ok (id, off) =>
    match h : m.allocs[id]? with
    | none => .error .invalidDeref
    | some a =>
      if a.readOnly then .error .writeReadOnly
      else .ok (m.set id { a with bytes := Mem.writeAt a.bytes off bs } fun b hb hl => by
        rw [h] at hb; cases hb; exact hl)

/-- What an operation on `FMem` gives, with the memory that stands for. -/
def cv1 {ε : Type} (x : Except ε FMem) : Except ε Mem := x.map FMem.mem

theorem storeBytes_eq (m : FMem) (p : Pointer) (bs : List MemByte) (al : Nat) :
    cv1 (m.storeBytes p bs al) = m.mem.storeBytes p bs al := by
  unfold storeBytes Mem.storeBytes
  rw [check_eq]
  cases m.mem.check p bs.length al with
  | error e => rfl
  | ok r =>
    simp only [bind, Except.bind, mem_get]
    split
    · rename_i h; simp only [h]; rfl
    · rename_i a h
      simp only [h]
      split
      · rfl
      · simp only [cv1, Except.map, set_mem]

/-- `Mem.kill`. -/
def kill (m : FMem) (id : Nat) : FMem :=
  match m with
  | ⟨allocs, live, limit, events, top, frames, floor, has⟩ =>
    ⟨allocs.modify id fun a => { a with live := false }, live.erase id, limit, events, top, frames, floor,
      fun i b hb hl => by
        rw [Array.getElem?_modify] at hb
        split at hb
        · obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 hb
          cases hl
        · rename_i hne
          exact (List.mem_erase_of_ne (Ne.symm hne)).2 (has i b hb hl)⟩

theorem kill_eq (m : FMem) (id : Nat) : (m.kill id).mem = m.mem.kill id := by
  cases m; simp [kill, mem, Mem.kill]

/-- `protectAt`. -/
def protect (m : FMem) (id : Nat) : FMem :=
  match m with
  | ⟨allocs, live, limit, events, top, frames, floor, has⟩ =>
    ⟨allocs.modify id fun a => { a with readOnly := true }, live, limit, events, top, frames, floor,
      fun i b hb hl => by
        rw [Array.getElem?_modify] at hb
        split at hb
        · obtain ⟨a, h, rfl⟩ := Option.map_eq_some_iff.1 hb
          exact has i a h hl
        · exact has i b hb hl⟩

/-- The allocations `as` added at the end, all dead (`leave`). -/
def leave (m : FMem) (as : List Allocation) : FMem :=
  match m with
  | ⟨allocs, live, limit, events, top, frames, floor, has⟩ =>
    ⟨allocs ++ (as.map fun a => { a with live := false, kind := .object }).toArray, live, limit, events, top,
      frames, floor, fun i b hb hl => by
        rw [Array.getElem?_append] at hb
        split at hb
        · exact has i b hb hl
        · rw [List.getElem?_toArray, List.getElem?_map] at hb
          obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 hb
          cases hl⟩

theorem leave_eq (m : FMem) (as : List Allocation) : (m.leave as).mem = Sem.leave m.mem as := by
  cases m; simp [leave, mem, Sem.leave]

/-- The lowest base of a live allocation, or `b` (`Placement.sp`). -/
def low (allocs : Array Allocation) (live : List Nat) (b : Nat) : Nat :=
  live.foldl (fun b i => match allocs[i]? with
    | some a => if a.live then min b a.base else b
    | none => b) b

open safecc.Compiler.StackProof in
theorem low_fold (allocs : Array Allocation) (live : List Nat) (b : Nat) :
    low allocs live b = ((live.filterMap fun i => allocs[i]?).map Allocation.slot).foldl lowStep b := by
  induction live generalizing b with
  | nil => rfl
  | cons i live ih =>
    simp only [low, List.foldl_cons] at ih ⊢
    rw [ih]
    cases h : allocs[i]? with
    | none => simp [h]
    | some a => simp [h, lowStep, Allocation.slot]

theorem mem_slots (m : FMem) (s : Slot) (hl : s.live = true) :
    s ∈ m.mem.slots ↔ s ∈ (m.live.filterMap fun i => m.allocs[i]?).map Allocation.slot := by
  simp only [Mem.slots, List.mem_map, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
    rw [mem_get] at hi
    exact ⟨a, ⟨i, m.has i a hi hl, hi⟩, rfl⟩
  · rintro ⟨a, ⟨i, -, hi⟩, rfl⟩
    exact ⟨a, List.mem_iff_getElem?.2 ⟨i, by rw [mem_get]; exact hi⟩, rfl⟩

open safecc.Compiler.StackProof in
theorem fold_le {l l' : List Slot} (h : ∀ s : Slot, s.live = true → s ∈ l' → s ∈ l) (d : Nat) :
    l.foldl lowStep d ≤ l'.foldl lowStep d := by
  rcases low_cases l' d with e | ⟨s, hs, hl, e⟩
  · rw [e]; exact low_le_init _ _
  · rw [e]; exact low_le _ _ (h s hl hs) hl

theorem low_eq (m : FMem) (top : Nat) :
    low m.allocs m.live (top / 16 * 16) = Placement.sp top m.mem.slots := by
  rw [low_fold, safecc.Compiler.StackProof.sp_def]
  exact Nat.le_antisymm (fold_le (fun s hl h => (m.mem_slots s hl).1 h) _)
    (fold_le (fun s hl h => (m.mem_slots s hl).2 h) _)

/-- Whether `size` bytes at `base` are apart from every live allocation. -/
def apart (allocs : Array Allocation) (live : List Nat) (base size : Nat) : Bool :=
  live.all fun i => match allocs[i]? with
    | some a => !a.live || base + size < a.base || a.base + a.size < base
    | none => true

theorem apart_eq (m : FMem) (base size : Nat) : apart m.allocs m.live base size =
    m.mem.slots.all fun a => !a.live || base + size < a.base || a.base + a.size < base := by
  rw [Bool.eq_iff_iff, apart, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h s hs
    by_cases hl : s.live = true
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ((m.mem_slots s hl).1 hs)
      obtain ⟨i, hi, he⟩ := List.mem_filterMap.1 ha
      have := h i hi
      rw [he] at this
      exact this
    · simp [hl]
  · intro h i hi
    cases ha : m.allocs[i]? with
    | none => rfl
    | some a =>
      exact h a.slot (List.mem_map.2 ⟨a, List.mem_iff_getElem?.2 ⟨i, by rw [mem_get]; exact ha⟩, rfl⟩)

/-- `Mem.alloc` of an object without contents: the memory then, the
identity of the allocation and its base. -/
def alloc (m : FMem) (size align : Nat) : Option (FMem × Nat × Nat) :=
  match m with
  | ⟨allocs, live, limit, events, top, frames, floor, has⟩ =>
    let size := max size 1
    let align := max align 1
    let base := (low allocs live (top / 16 * 16) - size - 1) / 16 * 16
    if (base % align == 0 && max 4096 floor ≤ base && base + size + 1 ≤ limit && apart allocs live base size) = true
    then
      let a : Allocation :=
        { kind := .object, base, size, live := true, readOnly := false, exposed := false,
          bytes := List.replicate size .uninit }
      -- the size first, so that nothing holds the array when it grows
      let id := allocs.size
      some (⟨allocs.push a, id :: live, limit, events, top, frames, floor, fun i b hb hl => by
        rw [Array.getElem?_push] at hb
        split at hb
        · rename_i e; rw [e]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (has i b hb hl)⟩, id, base)
    else none

theorem map_ite {α β : Type} {c : Prop} [Decidable c] (f : α → β) (a : α) :
    Option.map f (if c then some a else none) = if c then some (f a) else none := by split <;> rfl

theorem alloc_eq (m : FMem) (size align : Nat) :
    m.mem.alloc .object size align false = (m.alloc size align).map fun r => (r.1.mem, r.2.1) := by
  have h1 := m.low_eq m.top
  have h2 := fun b n => m.apart_eq b n
  obtain ⟨allocs, live, limit, events, top, frames, floor, has⟩ := m
  dsimp only at h1 h2
  simp only [alloc, Mem.alloc, Mem.fits, h1, h2, List.nil_append]
  refine Eq.trans ?_ (map_ite _ _).symm
  simp only [mem, Placement.stack, Array.toList_push, Array.length_toList, List.take_replicate, Nat.min_self]
  rfl

theorem alloc_base {m m' : FMem} {size align id base : Nat} (h : m.alloc size align = some (m', id, base)) :
    m'.mem.allocs[id]!.base = base := by
  obtain ⟨allocs, live, limit, events, top, frames, floor, has⟩ := m
  simp only [alloc] at h
  split at h
  · cases h; simp [mem]
  · cases h

def objectOf (m : FMem) (p : Pointer) : Except UB (AllocId × Allocation) :=
  match p.prov with
  | .empty => .error .arithNoObject
  | .alloc id =>
    match m.allocs[id]? with
    | none => .error .arithNoObject
    | some a =>
      if !a.live then .error .deadObject
      else if a.kind != .object then .error .arithNoObject
      else .ok (id, a)

theorem objectOf_eq (m : FMem) (p : Pointer) : m.objectOf p = m.mem.objectOf p := by
  unfold objectOf Mem.objectOf; simp only [mem_get]; rfl

def ptrAdd (m : FMem) (p : Pointer) (n : Int) (elemSize : Nat) : Except UB Pointer := do
  let (_, a) ← m.objectOf p
  let r : Int := p.addr + n * elemSize
  if p.addr < a.base ∨ a.base + a.size < p.addr then .error .outOfBounds
  else if r < a.base ∨ a.base + a.size < r then .error .outOfBounds
  else return { p with addr := r.toNat }

theorem ptrAdd_eq (m : FMem) (p : Pointer) (n : Int) (s : Nat) : m.ptrAdd p n s = m.mem.ptrAdd p n s := by
  unfold ptrAdd Mem.ptrAdd; rw [objectOf_eq]

def ptrDiff (m : FMem) (p q : Pointer) (elemSize : Nat) : Except UB Int := do
  let (i, _) ← m.objectOf p
  let (j, _) ← m.objectOf q
  if i ≠ j then .error .subDifferentObjects
  else if elemSize = 0 then .error .subDifferentObjects
  else
    let d : Int := (p.addr : Int) - q.addr
    if d % elemSize ≠ 0 then .error .subDifferentObjects
    else return d / elemSize

theorem ptrDiff_eq (m : FMem) (p q : Pointer) (s : Nat) : m.ptrDiff p q s = m.mem.ptrDiff p q s := by
  unfold ptrDiff Mem.ptrDiff; simp only [objectOf_eq]

def ptrRel (m : FMem) (p q : Pointer) : Except UB (Nat × Nat) := do
  let (i, _) ← m.objectOf p
  let (j, _) ← m.objectOf q
  if i ≠ j then .error .cmpDifferentObjects else return (p.addr, q.addr)

theorem ptrRel_eq (m : FMem) (p q : Pointer) : m.ptrRel p q = m.mem.ptrRel p q := by
  unfold ptrRel Mem.ptrRel; simp only [objectOf_eq]

def ptrEq (m : FMem) (p q : Pointer) : Except UB Bool := do
  let alive (r : Pointer) : Except UB Unit :=
    match r.prov with
    | .empty => .ok ()
    | .alloc id =>
      match m.allocs[id]? with
      | some a => if a.live then .ok () else .error .deadObject
      | none => .ok ()
  alive p; alive q
  return p.addr == q.addr

theorem ptrEq_eq (m : FMem) (p q : Pointer) : m.ptrEq p q = m.mem.ptrEq p q := by
  unfold ptrEq Mem.ptrEq; simp only [mem_get]; rfl

/-- Few programs convert an integer to a pointer: the memory that `m` stands
for does it. -/
def intToPtr (m : FMem) (v : Nat) : Pointer := if v = 0 then .null else m.mem.intToPtr v

theorem intToPtr_eq (m : FMem) (v : Nat) : m.intToPtr v = m.mem.intToPtr v := by
  unfold intToPtr; split
  · simp [Mem.intToPtr, *]
  · rfl

def decodePtr (m : FMem) (bs : List MemByte) : Except UB Pointer := do
  let vs ← Mem.byteValues bs
  let addr := Mem.leValue vs
  match bs with
  | .byte _ p :: rest =>
    if rest.all (fun b => match b with | .byte _ q => q == p | .uninit => false) then
      return ⟨p, addr⟩
    else return m.intToPtr addr
  | _ => return m.intToPtr addr

theorem decodePtr_eq (m : FMem) (bs : List MemByte) : m.decodePtr bs = m.mem.decodePtr bs := by
  unfold decodePtr Mem.decodePtr; simp only [intToPtr_eq]; rfl

/-- `Mem.expose` of one allocation. -/
def expose (m : FMem) (id : Nat) : FMem :=
  match m with
  | ⟨allocs, live, limit, events, top, frames, floor, has⟩ =>
    ⟨allocs.modify id fun a => { a with exposed := true }, live, limit, events, top, frames, floor,
      fun i b hb hl => by
        rw [Array.getElem?_modify] at hb
        split at hb
        · obtain ⟨a, h, rfl⟩ := Option.map_eq_some_iff.1 hb
          exact has i a h hl
        · exact has i b hb hl⟩

theorem expose_eq (m : FMem) (id : Nat) : (m.expose id).mem = m.mem.expose [id] := by
  cases m
  simp only [expose, mem, Mem.expose, Mem.mk.injEq, and_true, Array.toList_modify]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_modify, List.getElem?_map, List.getElem?_zipIdx, Array.getElem?_toList]
  rename_i allocs _ _ _ _ _ _ _
  cases allocs[i]? with
  | none => simp
  | some a => by_cases h : id = i <;> simp [h, eq_comm]

def ptrToInt (m : FMem) (p : Pointer) : FMem × Nat :=
  match p.prov with
  | .alloc id => (m.expose id, p.addr)
  | .empty => (m, p.addr)

theorem ptrToInt_eq (m : FMem) (p : Pointer) :
    ((m.ptrToInt p).1.mem, (m.ptrToInt p).2) = m.mem.ptrToInt p := by
  unfold ptrToInt Mem.ptrToInt; split <;> rename_i h <;> simp only [expose_eq, h]

/-- `fnAtFrom`, from the allocation `i` on, of which there are `n`. -/
def fnFrom (g : String) (allocs : Array Allocation) : Nat → Nat → Option Pointer
  | 0, _ => none
  | n + 1, i =>
    match allocs[i]? with
    | none => none
    | some a => if a.kind = .function g then some ⟨.alloc i, a.base⟩ else fnFrom g allocs n (i + 1)

theorem fnFrom_eq (g : String) (allocs : Array Allocation) : ∀ n i, n + i = allocs.size →
    fnFrom g allocs n i = fnAtFrom g (allocs.toList.drop i) i
  | 0, i, h => by
    rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl
  | n + 1, i, h => by
    have hi : i < allocs.toList.length := by simp; omega
    rw [List.drop_eq_getElem_cons hi, fnFrom, fnAtFrom]
    simp only [Array.getElem?_eq_getElem (show i < allocs.size by omega), Array.getElem_toList]
    rw [fnFrom_eq g allocs n (i + 1) (by omega)]

def fnAt (m : FMem) (g : String) : Option Pointer := fnFrom g m.allocs m.allocs.size 0

theorem fnAt_eq (m : FMem) (g : String) : m.fnAt g = Sem.fnAt m.mem g := by
  rw [fnAt, fnFrom_eq g m.allocs _ _ rfl]; rfl

def fnOfPtr (m : FMem) (p : Pointer) : Option String :=
  match p.prov with
  | .alloc id =>
    match m.allocs[id]? with
    | some a =>
      match a.kind with
      | .function g => if a.base = p.addr then some g else none
      | .object => none
    | none => none
  | .empty => none

theorem fnOfPtr_eq (m : FMem) (p : Pointer) : m.fnOfPtr p = Sem.fnOfPtr m.mem p := by
  unfold fnOfPtr Sem.fnOfPtr; simp only [mem_get]; rfl

def emit (m : FMem) (e : Event) : FMem := { m with events := e :: m.events }

theorem emit_eq (m : FMem) (e : Event) : (m.emit e).mem = emitEv m.mem e := rfl

end FMem

end safecc.Front.Sem
