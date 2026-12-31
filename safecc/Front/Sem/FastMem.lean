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

/-- `Allocation`, with the contents in an array. -/
structure FAlloc where
  kind : AllocKind
  base : Nat
  size : Nat
  live : Bool
  readOnly : Bool
  exposed : Bool
  bytes : Array MemByte

/-- The allocation that `a` stands for. -/
def FAlloc.a (a : FAlloc) : Allocation :=
  { kind := a.kind, base := a.base, size := a.size, live := a.live, readOnly := a.readOnly,
    exposed := a.exposed, bytes := a.bytes.toList }

/-- The allocation `a`, with the contents in an array. -/
def FAlloc.of (a : Allocation) : FAlloc :=
  { kind := a.kind, base := a.base, size := a.size, live := a.live, readOnly := a.readOnly,
    exposed := a.exposed, bytes := a.bytes.toArray }

@[simp] theorem FAlloc.of_a (a : Allocation) : (FAlloc.of a).a = a := rfl
@[simp] theorem FAlloc.a_live (a : FAlloc) : a.a.live = a.live := rfl

/-- A memory whose allocation oracle is `Placement.stack top code`, with the
allocations in an array. -/
structure FMem where
  allocs : Array FAlloc
  /-- The allocations that may be live, the last first. -/
  live : List Nat
  limit : Nat
  events : List Event
  top : Nat
  code : Nat
  frames : Nat
  floor : Nat
  devs : List (Nat × Nat)
  has : ∀ i a, allocs[i]? = some a → a.live = true → i ∈ live

namespace FMem

/-- The memory that `m` stands for. -/
def mem (m : FMem) : Mem :=
  { allocs := m.allocs.toList.map FAlloc.a, limit := m.limit, events := m.events,
    place := Placement.stack m.top m.code, frames := m.frames, floor := m.floor, devs := m.devs }

@[simp] theorem mem_get (m : FMem) (i : Nat) : m.mem.allocs[i]? = m.allocs[i]?.map FAlloc.a := by
  simp [mem]

/-- The memory `m`, whose oracle is `Placement.stack top code`. -/
def ofMem (m : Mem) (top code : Nat) : FMem :=
  { allocs := (m.allocs.map FAlloc.of).toArray, live := (List.range m.allocs.length).reverse, limit := m.limit,
    events := m.events, top, code, frames := m.frames, floor := m.floor, devs := m.devs
    has := fun i a h _ => by
      have := (Array.getElem?_eq_some_iff.1 h).1
      simpa using this }

theorem ofMem_mem {m : Mem} {top code : Nat} (h : m.place = Placement.stack top code) : (ofMem m top code).mem = m := by
  cases m; simp_all [ofMem, mem, Function.comp_def]

def withFrames (m : FMem) (n : Nat) : FMem := { m with frames := n }

@[simp] theorem withFrames_mem (m : FMem) (n : Nat) : (m.withFrames n).mem = { m.mem with frames := n } := rfl

/-- Change the allocation `id` by `f`, which does not bring it to life. -/
@[inline] def modify (m : FMem) (id : Nat) (f : FAlloc → FAlloc) (hf : ∀ a, (f a).live = true → a.live = true) :
    FMem :=
  match m with
  | ⟨allocs, live, limit, events, top, code, frames, floor, devs, has⟩ =>
    ⟨allocs.modify id f, live, limit, events, top, code, frames, floor, devs, fun i b hb hl => by
      rw [Array.getElem?_modify] at hb
      split at hb
      · obtain ⟨a, h, rfl⟩ := Option.map_eq_some_iff.1 hb
        exact has i a h (hf a hl)
      · exact has i b hb hl⟩

theorem modify_mem (m : FMem) (id : Nat) (f : FAlloc → FAlloc) (hf) (g : Allocation → Allocation)
    (h : ∀ a, m.allocs[id]? = some a → (f a).a = g a.a) :
    (m.modify id f hf).mem = { m.mem with allocs := m.mem.allocs.modify id g } := by
  cases m
  simp only [modify, mem, Mem.mk.injEq, and_true, Array.toList_modify] at h ⊢
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, List.getElem?_modify, Array.getElem?_toList]
  rename_i allocs _ _ _ _ _ _ _ _ _
  by_cases hi : id = i
  · subst hi
    cases ha : allocs[id]? with
    | none => simp
    | some a => simp [h a ha]
  · cases allocs[i]? <;> simp [hi]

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
  unfold check Mem.check; simp only [mem_get]
  cases p.prov with
  | empty => rfl
  | alloc id => dsimp only; cases m.allocs[id]? <;> rfl

def loadBytes (m : FMem) (p : Pointer) (n align : Nat) : Except UB (List MemByte) := do
  let (id, off) ← m.check p n align
  match m.allocs[id]? with
  | none => .error .invalidDeref
  | some a => .ok (a.bytes.extract off (off + n)).toList

theorem loadBytes_eq (m : FMem) (p : Pointer) (n al : Nat) :
    m.loadBytes p n al = m.mem.loadBytes p n al := by
  unfold loadBytes Mem.loadBytes; simp only [check_eq, mem_get]
  cases m.mem.check p n al with
  | error e => rfl
  | ok r =>
    simp only [bind, Except.bind]
    cases m.allocs[r.1]? with
    | none => rfl
    | some a => simp [FAlloc.a, List.extract_eq_take_drop]

/-- Write the bytes `bs` from the index `i` on. -/
def setAll : List MemByte → Nat → Array MemByte → Array MemByte
  | [], _, a => a
  | b :: bs, i, a => setAll bs (i + 1) (a.setIfInBounds i b)

theorem setAll_eq : ∀ (bs : List MemByte) (i : Nat) (a : Array MemByte), i + bs.length ≤ a.size →
    (setAll bs i a).toList = Mem.writeAt a.toList i bs
  | [], i, a, _ => by simp [setAll, Mem.writeAt]
  | b :: bs, i, a, h => by
    simp only [List.length_cons] at h
    rw [setAll, setAll_eq bs (i + 1) _ (by simpa using by omega)]
    have hi : i < a.toList.length := by simpa using by omega
    simp only [Mem.writeAt, Array.toList_setIfInBounds, List.length_cons]
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.take_set_of_le (Nat.le_refl i)]
    simp [List.drop_set, show i < i + 1 + bs.length by omega, Nat.add_assoc, Nat.add_comm 1]

/-- `Mem.writeAt`, on an array. -/
def write (a : Array MemByte) (off : Nat) (bs : List MemByte) : Array MemByte :=
  if off + bs.length ≤ a.size then setAll bs off a else (Mem.writeAt a.toList off bs).toArray

theorem write_eq (a : Array MemByte) (off : Nat) (bs : List MemByte) :
    (write a off bs).toList = Mem.writeAt a.toList off bs := by
  unfold write; split
  · exact setAll_eq _ _ _ ‹_›
  · rfl

/-- `Mem.storeBytes`. -/
def storeBytes (m : FMem) (p : Pointer) (bs : List MemByte) (align : Nat) : Except UB FMem :=
  match m.check p bs.length align with
  | .error e => .error e
  | .ok (id, off) =>
    match m.allocs[id]?.map (·.readOnly) with
    | none => .error .invalidDeref
    | some true => .error .writeReadOnly
    | some false => .ok (m.modify id (fun a => { a with bytes := write a.bytes off bs }) fun _ h => h)

/-- What an operation on `FMem` gives, with the memory that stands for. -/
def cv1 {ε : Type} (x : Except ε FMem) : Except ε Mem := x.map FMem.mem

theorem storeBytes_eq (m : FMem) (p : Pointer) (bs : List MemByte) (al : Nat) :
    cv1 (m.storeBytes p bs al) = m.mem.storeBytes p bs al := by
  unfold storeBytes Mem.storeBytes
  rw [check_eq]
  cases m.mem.check p bs.length al with
  | error e => rfl
  | ok r =>
    obtain ⟨id, off⟩ := r
    simp only [bind, Except.bind, mem_get]
    cases h : m.allocs[id]? with
    | none => rfl
    | some a =>
      simp only [Option.map_some]
      cases hr : a.readOnly with
      | true => simp [FAlloc.a, hr, cv1, Except.map]
      | false =>
        have hg : m.mem.allocs[id]? = some a.a := by rw [mem_get, h]; rfl
        simp only [FAlloc.a, hr, cv1, Except.map]
        rw [modify_mem _ _ _ _ (fun b => { b with bytes := Mem.writeAt b.bytes off bs }) fun b _ => by
          simp only [FAlloc.a, write_eq]]
        simp only [Bool.false_eq_true, ite_false, Except.ok.injEq, Mem.mk.injEq, and_true]
        apply List.ext_getElem?
        intro i
        rw [List.getElem?_modify, List.getElem?_set]
        by_cases hi : id = i
        · subst hi
          simp only [hg, (List.getElem?_eq_some_iff.1 hg).1, ite_true]
          simp [FAlloc.a, hr]
        · simp [hi]

/-- `Mem.kill`. -/
def kill (m : FMem) (id : Nat) : FMem :=
  match m with
  | ⟨allocs, live, limit, events, top, code, frames, floor, devs, has⟩ =>
    ⟨allocs.modify id fun a => { a with live := false }, live.erase id, limit, events, top, code, frames, floor, devs,
      fun i b hb hl => by
        rw [Array.getElem?_modify] at hb
        split at hb
        · obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 hb
          cases hl
        · rename_i hne
          exact (List.mem_erase_of_ne (Ne.symm hne)).2 (has i b hb hl)⟩

theorem kill_eq (m : FMem) (id : Nat) : (m.kill id).mem = m.mem.kill id :=
  modify_mem m id (fun a => { a with live := false }) (fun _ h => by cases h) (fun a => { a with live := false })
    fun _ _ => rfl

/-- `protectAt`. -/
def protect (m : FMem) (id : Nat) : FMem := m.modify id (fun a => { a with readOnly := true }) fun _ h => h

theorem protect_eq (m : FMem) (id : Nat) : (m.protect id).mem =
    { m.mem with allocs := m.mem.allocs.modify id fun a => { a with readOnly := true } } :=
  modify_mem _ _ _ _ _ fun _ _ => rfl

/-- The allocations `as` added at the end, all dead (`leave`). -/
def leave (m : FMem) (as : List Allocation) : FMem :=
  match m with
  | ⟨allocs, live, limit, events, top, code, frames, floor, devs, has⟩ =>
    ⟨allocs ++ (as.map fun a => FAlloc.of { a with live := false, kind := .object }).toArray, live, limit, events, top,
      code, frames, floor, devs, fun i b hb hl => by
        rw [Array.getElem?_append] at hb
        split at hb
        · exact has i b hb hl
        · rw [List.getElem?_toArray, List.getElem?_map] at hb
          obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 hb
          cases hl⟩

theorem leave_eq (m : FMem) (as : List Allocation) : (m.leave as).mem = Sem.leave m.mem as := by
  cases m; simp [leave, mem, Sem.leave, Function.comp_def]

/-- The lowest base of a live allocation, or `b` (`Placement.sp`). -/
def low (allocs : Array FAlloc) (live : List Nat) (b : Nat) : Nat :=
  live.foldl (fun b i => match allocs[i]? with
    | some a => if a.live then min b a.base else b
    | none => b) b

open safecc.Compiler.StackProof in
theorem low_fold (allocs : Array FAlloc) (live : List Nat) (b : Nat) :
    low allocs live b = ((live.filterMap fun i => allocs[i]?).map fun a => a.a.slot).foldl lowStep b := by
  induction live generalizing b with
  | nil => rfl
  | cons i live ih =>
    simp only [low, List.foldl_cons] at ih ⊢
    rw [ih]
    cases h : allocs[i]? with
    | none => simp [h]
    | some a => simp [h, lowStep, Allocation.slot, FAlloc.a]

theorem mem_slots (m : FMem) (s : Slot) (hl : s.live = true) :
    s ∈ m.mem.slots ↔ s ∈ (m.live.filterMap fun i => m.allocs[i]?).map fun a => a.a.slot := by
  simp only [Mem.slots, List.mem_map, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
    rw [mem_get] at hi
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hi
    exact ⟨b, ⟨i, m.has i b hb hl, hb⟩, rfl⟩
  · rintro ⟨a, ⟨i, -, hi⟩, rfl⟩
    exact ⟨a.a, List.mem_iff_getElem?.2 ⟨i, by rw [mem_get, hi]; rfl⟩, rfl⟩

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
def apart (allocs : Array FAlloc) (live : List Nat) (base size : Nat) : Bool :=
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
      exact h a.a.slot (List.mem_map.2 ⟨a.a, List.mem_iff_getElem?.2 ⟨i, by rw [mem_get, ha]; rfl⟩, rfl⟩)

/-- `Mem.alloc` of an object without contents, whose bytes a character type
may read if `ind` (`Interp.freshBytes`): the memory then, the identity of the
allocation and its base. -/
def alloc (m : FMem) (size align : Nat) (ind : Bool) : Option (FMem × Nat × Nat) :=
  match m with
  | ⟨allocs, live, limit, events, top, code, frames, floor, devs, has⟩ =>
    let fill : MemByte := if ind && size != 0 then .indet else .uninit
    let size := max size 1
    let align := max align 1
    let base := (low allocs live (top / 16 * 16) - size - 1) / 16 * 16
    if (base % align == 0 && max 4096 floor ≤ base && base + size + 1 ≤ limit && apart allocs live base size) = true
    then
      let a : FAlloc :=
        { kind := .object, base, size, live := true, readOnly := false, exposed := false,
          bytes := Array.replicate size fill }
      -- the size first, so that nothing holds the array when it grows
      let id := allocs.size
      some (⟨allocs.push a, id :: live, limit, events, top, code, frames, floor, devs, fun i b hb hl => by
        rw [Array.getElem?_push] at hb
        split at hb
        · rename_i e; rw [e]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (has i b hb hl)⟩, id, base)
    else none

theorem map_ite {α β : Type} {c : Prop} [Decidable c] (f : α → β) (a : α) :
    Option.map f (if c then some a else none) = if c then some (f a) else none := by split <;> rfl

theorem fill_eq (size : Nat) (ind : Bool) :
    ((if ind then List.replicate size MemByte.indet else []) ++ List.replicate (max size 1) MemByte.uninit).take (max size 1) =
      List.replicate (max size 1) (if ind && size != 0 then MemByte.indet else MemByte.uninit) := by
  cases ind with
  | false => simp
  | true =>
    cases size with
    | zero => simp
    | succ n => simp [show max (n + 1) 1 = n + 1 by omega]

theorem alloc_eq (m : FMem) (size align : Nat) (ind : Bool) :
    m.mem.alloc .object size align false (if ind then List.replicate size .indet else []) =
      (m.alloc size align ind).map fun r => (r.1.mem, r.2.1) := by
  have h1 := m.low_eq m.top
  have h2 := fun b n => m.apart_eq b n
  obtain ⟨allocs, live, limit, events, top, code, frames, floor, devs, has⟩ := m
  dsimp only at h1 h2
  simp only [alloc, Mem.alloc, Mem.fits, h1, h2, fill_eq]
  refine Eq.trans ?_ (map_ite _ _).symm
  simp only [mem, Placement.stack, Array.toList_push, List.map_append, List.map_cons, List.map_nil, FAlloc.a,
    Array.toList_replicate, List.length_map, Array.length_toList]
  rfl

theorem alloc_base {m m' : FMem} {size align id base : Nat} {ind : Bool} (h : m.alloc size align ind = some (m', id, base)) :
    m'.mem.allocs[id]!.base = base := by
  obtain ⟨allocs, live, limit, events, top, code, frames, floor, devs, has⟩ := m
  simp only [alloc] at h
  split at h
  · cases h; simp [mem, FAlloc.a]
  · cases h

/-- `Mem.objectOf`: the identity of the object, its base and its size. -/
def objectOf (m : FMem) (p : Pointer) : Except UB (AllocId × Nat × Nat) :=
  match p.prov with
  | .empty => .error .arithNoObject
  | .alloc id =>
    match m.allocs[id]? with
    | none => .error .arithNoObject
    | some a =>
      if !a.live then .error .deadObject
      else if a.kind != .object then .error .arithNoObject
      else .ok (id, a.base, a.size)

theorem objectOf_eq (m : FMem) (p : Pointer) :
    m.objectOf p = (m.mem.objectOf p).map fun r => (r.1, r.2.base, r.2.size) := by
  unfold objectOf Mem.objectOf; simp only [mem_get]
  cases p.prov with
  | empty => rfl
  | alloc id =>
    dsimp only
    cases m.allocs[id]? with
    | none => rfl
    | some a =>
      simp only [Option.map_some, FAlloc.a]
      split
      · rfl
      · split <;> rfl

def ptrAdd (m : FMem) (p : Pointer) (n : Int) (elemSize : Nat) : Except UB Pointer := do
  let (_, base, size) ← m.objectOf p
  let r : Int := p.addr + n * elemSize
  if p.addr < base ∨ base + size < p.addr then .error .outOfBounds
  else if r < base ∨ base + size < r then .error .outOfBounds
  else return { p with addr := r.toNat }

theorem ptrAdd_eq (m : FMem) (p : Pointer) (n : Int) (s : Nat) : m.ptrAdd p n s = m.mem.ptrAdd p n s := by
  unfold ptrAdd Mem.ptrAdd; rw [objectOf_eq]; cases m.mem.objectOf p <;> rfl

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
  cases m.mem.objectOf p <;> cases m.mem.objectOf q <;> rfl

def ptrRel (m : FMem) (p q : Pointer) : Except UB (Nat × Nat) := do
  let (i, base, size) ← m.objectOf p
  let (j, _) ← m.objectOf q
  if i ≠ j then .error .cmpDifferentObjects
  else if p.addr < base ∨ base + size < p.addr ∨ q.addr < base ∨ base + size < q.addr then
    .error .cmpDifferentObjects
  else return (p.addr, q.addr)

theorem ptrRel_eq (m : FMem) (p q : Pointer) : m.ptrRel p q = m.mem.ptrRel p q := by
  unfold ptrRel Mem.ptrRel; simp only [objectOf_eq]
  cases m.mem.objectOf p <;> cases m.mem.objectOf q <;> rfl

/-- `Mem.regions`, from the fields of `m`: every step of a pointer asks for them, and `m.mem` makes the list of all allocations. -/
def regions (m : FMem) : List (Nat × Nat) := m.devs.filter fun d => d.1 + d.2 + 4096 ≤ m.floor || m.limit ≤ d.1

theorem regions_eq (m : FMem) : m.regions = m.mem.regions := rfl

/-- `Mem.move`. -/
def move (w : Nat) (m : FMem) (p : Pointer) (n : Int) (elemSize : Nat) : Except UB Pointer :=
  if Mem.regionStep w m.regions p.addr (n * elemSize) then .ok { p with addr := ((p.addr : Int) + n * elemSize).toNat }
  else m.ptrAdd p n elemSize

theorem move_eq (w : Nat) (m : FMem) (p : Pointer) (n : Int) (s : Nat) : m.move w p n s = m.mem.move w p n s := by
  unfold move Mem.move; rw [ptrAdd_eq, regions_eq]

/-- `Mem.dist`. -/
def dist (m : FMem) (p q : Pointer) (elemSize : Nat) : Except UB Int :=
  let d : Int := (p.addr : Int) - q.addr
  if Mem.oneRegion m.regions p.addr q.addr && decide (elemSize ≠ 0 ∧ d % elemSize = 0) then .ok (d / elemSize)
  else m.ptrDiff p q elemSize

theorem dist_eq (m : FMem) (p q : Pointer) (s : Nat) : m.dist p q s = m.mem.dist p q s := by
  unfold dist Mem.dist; rw [ptrDiff_eq, regions_eq]

/-- `Mem.order`. -/
def order (m : FMem) (p q : Pointer) : Except UB (Nat × Nat) :=
  if Mem.oneRegion m.regions p.addr q.addr then .ok (p.addr, q.addr) else m.ptrRel p q

theorem order_eq (m : FMem) (p q : Pointer) : m.order p q = m.mem.order p q := by
  unfold order Mem.order; rw [ptrRel_eq, regions_eq]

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
  obtain ⟨p, _⟩ := p
  obtain ⟨q, _⟩ := q
  unfold ptrEq Mem.ptrEq
  cases p <;> cases q
  · rfl
  · rename_i j; simp only [mem_get]; cases m.allocs[j]? <;> rfl
  · rename_i i; simp only [mem_get]; cases m.allocs[i]? <;> rfl
  · rename_i i j; simp only [mem_get]; cases m.allocs[i]? <;> cases m.allocs[j]? <;> rfl

/-- Few programs convert an integer to a pointer: the memory that `m` stands
for does it. -/
def intToPtr (m : FMem) (v : Nat) : Pointer := if v = 0 then .null else m.mem.intToPtr v

theorem intToPtr_eq (m : FMem) (v : Nat) : m.intToPtr v = m.mem.intToPtr v := by
  unfold intToPtr; split
  · simp [Mem.intToPtr, *]
  · rfl

def decodePtr (_ : FMem) (bs : List MemByte) : Except UB Pointer := do
  let vs ← Mem.byteValues bs
  let addr := Mem.leValue vs
  match bs with
  | .byte _ p :: rest =>
    if rest.all (fun b => match b with | .byte _ q => q == p | _ => false) then
      return ⟨p, addr⟩
    else return ⟨.empty, addr⟩
  | _ => return ⟨.empty, addr⟩

theorem decodePtr_eq (m : FMem) (bs : List MemByte) : m.decodePtr bs = m.mem.decodePtr bs := by
  unfold decodePtr Mem.decodePtr; rfl

/-- `Mem.expose` of one allocation. -/
def expose (m : FMem) (id : Nat) : FMem := m.modify id (fun a => { a with exposed := true }) fun _ h => h

theorem expose_eq (m : FMem) (id : Nat) : (m.expose id).mem = m.mem.expose [id] := by
  rw [expose, modify_mem _ _ _ _ (fun a => { a with exposed := true }) fun _ _ => rfl]
  simp only [Mem.expose, Mem.mk.injEq, and_true]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_modify, List.getElem?_map, List.getElem?_zipIdx]
  cases m.mem.allocs[i]? with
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
def fnFrom (g : String) (allocs : Array FAlloc) : Nat → Nat → Option Pointer
  | 0, _ => none
  | n + 1, i =>
    match allocs[i]? with
    | none => none
    | some a => if a.kind = .function g then some ⟨.alloc i, a.base⟩ else fnFrom g allocs n (i + 1)

theorem fnFrom_eq (g : String) (allocs : Array FAlloc) : ∀ n i, n + i = allocs.size →
    fnFrom g allocs n i = fnAtFrom g ((allocs.toList.drop i).map FAlloc.a) i
  | 0, i, h => by
    rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl
  | n + 1, i, h => by
    have hi : i < allocs.toList.length := by simp; omega
    rw [List.drop_eq_getElem_cons hi, List.map_cons, fnFrom, fnAtFrom]
    simp only [Array.getElem?_eq_getElem (show i < allocs.size by omega), Array.getElem_toList]
    rw [fnFrom_eq g allocs n (i + 1) (by omega)]
    rfl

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
  unfold fnOfPtr Sem.fnOfPtr; simp only [mem_get]
  cases p.prov with
  | empty => rfl
  | alloc id => dsimp only; cases m.allocs[id]? <;> rfl

def emit (m : FMem) (es : List Event) : FMem := { m with events := es ++ m.events }

theorem emit_eq (m : FMem) (es : List Event) : (m.emit es).mem = emitEv m.mem es := rfl

end FMem

/-! ## Numbers

Powers of two of 64 bits and more are no machine integers, so the
definitions of the conversions compute with large numbers even where the
value is small. -/

/-- `2 ^ n`, computed before for the widths of 64-bit types. -/
def pow2 (n : Nat) : Int := if n = 64 then 18446744073709551616 else (2 : Int) ^ n

theorem pow2_eq (n : Nat) : pow2 n = (2 : Int) ^ n := by
  unfold pow2
  split
  · rename_i h; subst h; rfl
  · rfl

/-- `DataModel.minValue`, computed before for the widths of the wide types. -/
def minValueFast (dm : DataModel) (k : IntKind) : Int :=
  if dm.isSigned k then
    if dm.width k = 64 then -9223372036854775808 else if dm.width k = 32 then -2147483648 else -(2 : Int) ^ (dm.width k - 1)
  else 0

/-- `DataModel.maxValue`, in the same way. -/
def maxValueFast (dm : DataModel) (k : IntKind) : Int :=
  if dm.isSigned k then
    if dm.width k = 64 then 9223372036854775807 else if dm.width k = 32 then 2147483647
    else (2 : Int) ^ (dm.width k - 1) - 1
  else if dm.width k = 64 then 18446744073709551615 else if dm.width k = 32 then 4294967295
  else (2 : Int) ^ dm.width k - 1

@[csimp] theorem minValue_eq_fast : @DataModel.minValue = @minValueFast := by
  funext dm k
  unfold DataModel.minValue minValueFast
  split
  · split
    · rename_i h; rw [h]; rfl
    · split
      · rename_i h; rw [h]; rfl
      · rfl
  · rfl

@[csimp] theorem maxValue_eq_fast : @DataModel.maxValue = @maxValueFast := by
  funext dm k
  unfold DataModel.maxValue maxValueFast
  split
  all_goals
    split
    · rename_i h; rw [h]; rfl
    · split
      · rename_i h; rw [h]; rfl
      · rfl

/-- `DataModel.inRange`: a value from 0 to 2^31 - 1 is one of every type of 32
bits or more. -/
def inRangeFast (dm : DataModel) (k : IntKind) (v : Int) : Bool :=
  (decide (0 ≤ v) && decide (v < 2147483648) && decide (32 ≤ dm.width k)) ||
    (decide (minValueFast dm k ≤ v) && decide (v ≤ maxValueFast dm k))

theorem inRangeFast_eq (dm : DataModel) (k : IntKind) (v : Int) : (inRangeFast dm k v = true) = dm.inRange k v := by
  simp only [inRangeFast, DataModel.inRange, minValue_eq_fast, maxValue_eq_fast, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, eq_iff_iff]
  refine ⟨fun h => ?_, .inr⟩
  rcases h with ⟨⟨h0, h1⟩, h2⟩ | h
  rotate_left
  · exact h
  rw [← minValue_eq_fast, ← maxValue_eq_fast]
  have hp : 2 ^ 31 ≤ 2 ^ (dm.width k - 1) := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
  have hq : 2 ^ 31 ≤ 2 ^ dm.width k := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
  have hc : ∀ n, (2 : Int) ^ n = ((2 ^ n : Nat) : Int) := fun n => by simp
  simp only [DataModel.minValue, DataModel.maxValue, hc]
  generalize 2 ^ (dm.width k - 1) = a at hp ⊢
  generalize 2 ^ dm.width k = b at hq ⊢
  split <;> constructor <;> omega

/-- `DataModel.convert`: a value of the type is not changed. -/
def convertFast (dm : DataModel) (k : IntKind) (v : Int) : Int :=
  if inRangeFast dm k v && decide (0 < dm.width k) then v
  else if k != .bool && !dm.isSigned k then v % pow2 (dm.width k)
  else dm.convert k v

theorem convertFast_eq (dm : DataModel) (k : IntKind) (v : Int) : convertFast dm k v = dm.convert k v := by
  unfold convertFast
  split
  · rename_i h
    rw [Bool.and_eq_true, inRangeFast_eq, decide_eq_true_eq] at h
    exact (dm.convert_of_inRange k v h.2 h.1).symm
  · split
    · rename_i h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
      simp [DataModel.convert, h.1, h.2, pow2_eq]
    · rfl

@[csimp] theorem convert_eq_fast : @DataModel.convert = @convertFast := by
  funext dm k v; exact (convertFast_eq dm k v).symm

/-- `DataModel.wrapOrOverflow`. -/
def wrapFast (dm : DataModel) (k : IntKind) (r : Int) : Except UB Int :=
  if dm.isSigned k then if inRangeFast dm k r then .ok r else .error .signedOverflow
  else .ok (convertFast dm k r)

theorem wrapFast_eq (dm : DataModel) (k : IntKind) (r : Int) : wrapFast dm k r = dm.wrapOrOverflow k r := by
  simp only [wrapFast, DataModel.wrapOrOverflow, convertFast_eq, inRangeFast_eq, decide_eq_true_eq]

/-- `DataModel.arith`, for the operators that the functions for floating-point
arithmetic use most. The bits of two values of an unsigned type are those of the
numbers. -/
def arithFast (dm : DataModel) (op : DataModel.ArithOp) (k : IntKind) (a b : Int) : Except UB Int :=
  match op with
  | .add => wrapFast dm k (a + b)
  | .sub => wrapFast dm k (a - b)
  | .mul => wrapFast dm k (a * b)
  | .shl =>
    if b < 0 ∨ dm.width k ≤ b then .error .shiftCount
    else if dm.isSigned k then
      if 0 ≤ a ∧ inRangeFast dm k (a * 2 ^ b.toNat) = true then .ok (a * 2 ^ b.toNat) else .error .shiftOverflow
    else .ok (convertFast dm k (a * 2 ^ b.toNat))
  | .band =>
    if !dm.isSigned k && inRangeFast dm k a && inRangeFast dm k b then .ok ((a.toNat &&& b.toNat : Nat) : Int)
    else dm.arith .band k a b
  | .bor =>
    if !dm.isSigned k && inRangeFast dm k a && inRangeFast dm k b then .ok ((a.toNat ||| b.toNat : Nat) : Int)
    else dm.arith .bor k a b
  | op => dm.arith op k a b

/-- The bits of a value of an unsigned type. -/
theorem toBits_nat {dm : DataModel} {k : IntKind} {a : Int} (hs : dm.isSigned k = false) (h : dm.inRange k a) :
    (dm.toBits k a).toNat = a.toNat := by
  simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, hs, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h.1
  have hn : n < 2 ^ dm.width k := by
    have := h.2
    have hc : (2 : Int) ^ dm.width k = ((2 ^ dm.width k : Nat) : Int) := by simp
    omega
  simp [DataModel.toBits, BitVec.toNat_ofInt, Nat.mod_eq_of_lt hn]

theorem arithFast_eq (dm : DataModel) (op : DataModel.ArithOp) (k : IntKind) (a b : Int) :
    arithFast dm op k a b = dm.arith op k a b := by
  cases op
  case add => simp only [arithFast, DataModel.arith, wrapFast_eq]
  case sub => simp only [arithFast, DataModel.arith, wrapFast_eq]
  case mul => simp only [arithFast, DataModel.arith, wrapFast_eq]
  case shl => simp only [arithFast, DataModel.arith, convertFast_eq, inRangeFast_eq, decide_eq_true_eq]
  case band =>
    simp only [arithFast]
    split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true', inRangeFast_eq] at h
      simp only [DataModel.arith, DataModel.ofBits, h.1.1, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_and,
        toBits_nat h.1.1 h.1.2, toBits_nat h.1.1 h.2]
    · rfl
  case bor =>
    simp only [arithFast]
    split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true', inRangeFast_eq] at h
      simp only [DataModel.arith, DataModel.ofBits, h.1.1, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_or,
        toBits_nat h.1.1 h.1.2, toBits_nat h.1.1 h.2]
    · rfl
  all_goals rfl

@[csimp] theorem arith_eq_fast : @DataModel.arith = @arithFast := by
  funext dm op k a b; exact (arithFast_eq dm op k a b).symm

theorem leBytes_low : ∀ (n v : Nat), Mem.leBytes n (v % 256 ^ n) = Mem.leBytes n v
  | 0, _ => rfl
  | n + 1, v => by
    have h1 : v % 256 ^ (n + 1) % 256 = v % 256 := Nat.mod_mod_of_dvd _ ⟨256 ^ n, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    have h2 : v % 256 ^ (n + 1) / 256 = v / 256 % 256 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    rw [Mem.leBytes, Mem.leBytes, h1, h2, leBytes_low n]

/-- `Mem.encodeInt`: a value that is not negative needs no reduction. -/
def encodeIntFast (size : Nat) (v : Int) : List MemByte :=
  if 0 ≤ v then (Mem.leBytes size v.toNat).map (MemByte.byte · .empty) else Mem.encodeInt size v

@[csimp] theorem encodeInt_eq_fast : @Mem.encodeInt = @encodeIntFast := by
  funext size v
  unfold encodeIntFast
  split
  · rename_i h
    unfold Mem.encodeInt
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have : ((n : Int) % (2 : Int) ^ (8 * size)).toNat = n % 256 ^ size := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
      have : ((n : Int) % (2 : Int) ^ (8 * size)) = ((n % 2 ^ (8 * size) : Nat) : Int) := by simp
      rw [this, Int.toNat_natCast]
    rw [this, leBytes_low, Int.toNat_natCast]
  · rfl

end safecc.Front.Sem
