-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Memory

/-!
# Memory for pass 3: erasing registerised objects

Pass 3 (`safecc.Compiler.Registerise`) keeps some variables in temporaries.
Their objects are still allocated (phantom allocations) but the target
program never reads or writes them, so their bytes stay uninitialised.
The target's memory is therefore a function of the source's: the same
memory with the bytes of the registerised allocations `R` erased.

This file proves that every memory operation the source program performs
on any other allocation commutes with that erasure. Operations that only
consult an allocation's bounds, liveness or exposure, never its bytes,
give the same result on both memories.
-/

namespace safecc.Compiler.RegMem

open safecc.C (Mem Allocation AllocId Pointer Provenance MemByte AllocKind UB)

/-- The byte that an object of a scalar type and `s` bytes starts with
(`Interp.freshBytes`). -/
def startByte (s : Nat) : MemByte := if s != 1 then .indet else .uninit

/-- Erase the bytes of an allocation if it is in `R`: it is as it started. -/
def eraseA (R : AllocId → Bool) (i : AllocId) (a : Allocation) : Allocation :=
  if R i then { a with bytes := List.replicate a.size (startByte a.size) } else a

/-- Erase the bytes of the allocations in `R`. -/
def erase (R : AllocId → Bool) (m : Mem) : Mem :=
  { m with allocs := m.allocs.mapIdx fun i a => eraseA R i a }

/-- A pointer that does not refer to an allocation in `R`. -/
def Outside (R : AllocId → Bool) (p : Pointer) : Prop :=
  ∀ i, p.prov = .alloc i → R i = false

@[simp] theorem eraseA_kind (R i a) : (eraseA R i a).kind = a.kind := by
  unfold eraseA; split <;> rfl
@[simp] theorem eraseA_base (R i a) : (eraseA R i a).base = a.base := by
  unfold eraseA; split <;> rfl
@[simp] theorem eraseA_size (R i a) : (eraseA R i a).size = a.size := by
  unfold eraseA; split <;> rfl
@[simp] theorem eraseA_live (R i a) : (eraseA R i a).live = a.live := by
  unfold eraseA; split <;> rfl
@[simp] theorem eraseA_readOnly (R i a) : (eraseA R i a).readOnly = a.readOnly := by
  unfold eraseA; split <;> rfl
@[simp] theorem eraseA_exposed (R i a) : (eraseA R i a).exposed = a.exposed := by
  unfold eraseA; split <;> rfl

theorem eraseA_of_false {R : AllocId → Bool} {i : AllocId} (h : R i = false) (a : Allocation) :
    eraseA R i a = a := by
  simp [eraseA, h]

@[simp] theorem erase_place (R m) : (erase R m).place = m.place := rfl
@[simp] theorem erase_limit (R m) : (erase R m).limit = m.limit := rfl
@[simp] theorem erase_events (R m) : (erase R m).events = m.events := rfl
@[simp] theorem erase_length (R m) : (erase R m).allocs.length = m.allocs.length := by
  simp [erase]

@[simp] theorem erase_slots (R m) : (erase R m).slots = m.slots := by
  apply List.ext_getElem? 
  intro i
  simp only [Mem.slots, erase, List.getElem?_map, List.getElem?_mapIdx]
  cases m.allocs[i]? <;> simp [Allocation.slot]

@[simp] theorem erase_fits (R m) (base size align : Nat) :
    (erase R m).fits base size align = m.fits base size align := by
  unfold Mem.fits; rw [erase_slots]; rfl

theorem erase_get (R : AllocId → Bool) (m : Mem) (i : AllocId) :
    (erase R m).allocs[i]? = (m.allocs[i]?).map (eraseA R i) := by
  simp [erase, List.getElem?_mapIdx]

/-- Two memories are equal if their fields and allocations are. -/
theorem mem_ext {m m' : Mem} (ha : ∀ i : AllocId, m.allocs[i]? = m'.allocs[i]?)
    (hn : m.place = m'.place) (hl : m.limit = m'.limit) (he : m.events = m'.events)
    (hf : m.frames = m'.frames) (hfl : m.floor = m'.floor) (hd : m.devs = m'.devs) : m = m' := by
  cases m; cases m'
  simp only at hn hl he ha hf hfl hd
  subst hn hl he hf hfl hd
  rw [List.ext_getElem? ha]

/-- Nothing to erase. -/
theorem erase_none (m : Mem) : erase (fun _ => false) m = m := by
  refine mem_ext ?_ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  intro i
  rw [erase_get]
  cases m.allocs[i]? <;> simp [eraseA]

/-! ## Operations that only read the metadata -/

theorem check_erase (R m) (p : Pointer) (n align : Nat) :
    (erase R m).check p n align = m.check p n align := by
  unfold Mem.check
  cases p.prov with
  | empty => rfl
  | alloc id =>
    simp only [erase_get]
    cases m.allocs[id]? <;> simp

theorem objectOf_erase (R m) (p : Pointer) :
    (erase R m).objectOf p = ((m.objectOf p).map fun (i, a) => (i, eraseA R i a)) := by
  unfold Mem.objectOf
  cases p.prov with
  | empty => rfl
  | alloc id =>
    simp only [erase_get]
    cases m.allocs[id]? with
    | none => rfl
    | some a =>
      simp only [Option.map_some, eraseA_live, eraseA_kind]
      split <;> try rfl
      split <;> rfl

theorem ptrAdd_erase (R m) (p : Pointer) (n : Int) (s : Nat) :
    (erase R m).ptrAdd p n s = m.ptrAdd p n s := by
  unfold Mem.ptrAdd
  rw [objectOf_erase]
  cases m.objectOf p <;> simp [Except.map, bind, Except.bind]

theorem ptrDiff_erase (R m) (p q : Pointer) (s : Nat) :
    (erase R m).ptrDiff p q s = m.ptrDiff p q s := by
  unfold Mem.ptrDiff
  rw [objectOf_erase, objectOf_erase]
  cases m.objectOf p <;> cases m.objectOf q <;> simp [Except.map, bind, Except.bind]

theorem ptrRel_erase (R m) (p q : Pointer) :
    (erase R m).ptrRel p q = m.ptrRel p q := by
  unfold Mem.ptrRel
  rw [objectOf_erase, objectOf_erase]
  cases m.objectOf p <;> cases m.objectOf q <;> simp [Except.map, bind, Except.bind]

theorem move_erase (R m) (w : Nat) (p : Pointer) (n : Int) (s : Nat) : (erase R m).move w p n s = m.move w p n s := by
  unfold Mem.move; rw [ptrAdd_erase]; rfl

theorem dist_erase (R m) (p q : Pointer) (s : Nat) : (erase R m).dist p q s = m.dist p q s := by
  unfold Mem.dist; rw [ptrDiff_erase]; rfl

theorem order_erase (R m) (p q : Pointer) : (erase R m).order p q = m.order p q := by
  unfold Mem.order; rw [ptrRel_erase]; rfl

theorem ptrEq_erase (R m) (p q : Pointer) :
    (erase R m).ptrEq p q = m.ptrEq p q := by
  unfold Mem.ptrEq
  simp only [erase_get]
  cases p.prov with
  | empty =>
    cases q.prov with
    | empty => rfl
    | alloc j => rcases h : m.allocs[j]? with _ | a <;> simp [h]
  | alloc i =>
    cases q.prov with
    | empty => rcases h : m.allocs[i]? with _ | a <;> simp [h]
    | alloc j =>
      rcases h : m.allocs[i]? with _ | a <;> rcases h' : m.allocs[j]? with _ | b <;> simp [h, h']

theorem zipIdx_erase (R m) :
    (erase R m).allocs.zipIdx = m.allocs.zipIdx.map fun (a, i) => (eraseA R i a, i) := by
  apply List.ext_getElem?
  intro i
  simp only [erase, List.getElem?_zipIdx, List.getElem?_mapIdx, List.getElem?_map,
    Option.map_map, Nat.zero_add]
  cases m.allocs[i]? <;> rfl

theorem recoverProvenance_erase (R m) (addr : Nat) :
    (erase R m).recoverProvenance addr = m.recoverProvenance addr := by
  unfold Mem.recoverProvenance
  rw [zipIdx_erase, List.find?_map]
  have : ((fun (x : Allocation × Nat) => x.1.exposed && x.1.live && x.1.kind == .object &&
      decide (x.1.base ≤ addr) && decide (addr ≤ x.1.base + x.1.size)) ∘
      fun (x : Allocation × Nat) => (eraseA R x.2 x.1, x.2)) =
      fun (x : Allocation × Nat) => x.1.exposed && x.1.live && x.1.kind == .object &&
        decide (x.1.base ≤ addr) && decide (addr ≤ x.1.base + x.1.size) := by
    funext x; simp
  rw [this]
  cases m.allocs.zipIdx.find? _ <;> rfl

theorem intToPtr_erase (R m) (v : Nat) : (erase R m).intToPtr v = m.intToPtr v := by
  unfold Mem.intToPtr; rw [recoverProvenance_erase]

theorem decodePtr_erase (R m) (bs : List MemByte) :
    (erase R m).decodePtr bs = m.decodePtr bs := rfl

/-! ## Operations that change the memory -/

theorem expose_erase (R m) (ids : List AllocId) :
    (erase R m).expose ids = erase R (m.expose ids) := by
  refine mem_ext ?_ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  intro i
  simp only [Mem.expose, erase, List.getElem?_map, List.getElem?_mapIdx, List.getElem?_zipIdx]
  cases m.allocs[i]? with
  | none => rfl
  | some a =>
    simp only [Option.map_some, Option.some.injEq]
    unfold eraseA
    split <;> split <;> rfl

theorem ptrToInt_erase (R m) (p : Pointer) :
    (erase R m).ptrToInt p = (erase R (m.ptrToInt p).1, (m.ptrToInt p).2) := by
  unfold Mem.ptrToInt
  cases p.prov <;> simp [expose_erase]

theorem kill_erase (R m) (id : AllocId) : (erase R m).kill id = erase R (m.kill id) := by
  refine mem_ext ?_ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  intro i
  simp only [Mem.kill, erase, List.getElem?_mapIdx, List.getElem?_modify]
  by_cases h : id = i
  · subst h
    cases m.allocs[id]? with
    | none => rfl
    | some a => simp only [Option.map_some, ↓reduceIte]; unfold eraseA; split <;> rfl
  · simp [h]

/-- An allocation outside `R`. -/
theorem alloc_erase (R m) (kind : AllocKind) (size align : Nat) (ro : Bool) (init : List MemByte)
    (h : R m.allocs.length = false) :
    (erase R m).alloc kind size align ro init =
      (m.alloc kind size align ro init).map fun (m1, id) => (erase R m1, id) := by
  unfold Mem.alloc
  simp only [erase_place, erase_slots, erase_fits, erase_length]
  split
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    refine mem_ext ?_ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    intro i
    simp only [erase, List.getElem?_mapIdx, List.getElem?_append, List.length_mapIdx]
    split
    · rfl
    · rename_i hi
      simp only [List.getElem?_singleton]
      split
      · rename_i h0
        obtain rfl : i = m.allocs.length :=
          Nat.le_antisymm (Nat.le_of_sub_eq_zero h0) (Nat.le_of_not_lt hi)
        simp only [Option.map_some]
        rw [eraseA_of_false h]
      · rfl
  · rfl

/-- Accesses through a pointer outside `R` see the same bytes. -/
theorem loadBytes_erase {R m} {p : Pointer} (hp : Outside R p) (n align : Nat) :
    (erase R m).loadBytes p n align = m.loadBytes p n align := by
  unfold Mem.loadBytes
  rw [check_erase]
  cases h : m.check p n align with
  | error e => rfl
  | ok r =>
    obtain ⟨id, off⟩ := r
    have hid : p.prov = .alloc id := by
      unfold Mem.check at h
      split at h
      · cases h
      · rename_i id' hp'
        split at h
        · cases h
        · split at h <;> (try cases h)
          split at h <;> (try cases h)
          split at h <;> (try cases h)
          split at h <;> cases h
          exact hp'
    simp only [bind, Except.bind, erase_get]
    cases m.allocs[id]? <;> simp [eraseA_of_false (hp id hid)]

theorem check_prov {m : Mem} {p : Pointer} {n align id off}
    (h : m.check p n align = .ok (id, off)) : p.prov = .alloc id := by
  unfold Mem.check at h
  split at h
  · cases h
  · rename_i id' hp'
    split at h
    · cases h
    · split at h <;> (try cases h)
      split at h <;> (try cases h)
      split at h <;> (try cases h)
      split at h <;> cases h
      exact hp'

theorem storeBytes_erase {R m} {p : Pointer} (hp : Outside R p) (bs : List MemByte)
    (align : Nat) :
    (erase R m).storeBytes p bs align = (m.storeBytes p bs align).map (erase R) := by
  unfold Mem.storeBytes
  rw [check_erase]
  cases h : m.check p bs.length align with
  | error e => rfl
  | ok r =>
    obtain ⟨id, off⟩ := r
    have hR := hp id (check_prov h)
    simp only [bind, Except.bind, erase_get]
    cases ha : m.allocs[id]? with
    | none => rfl
    | some a =>
      simp only [Option.map_some, eraseA_of_false hR]
      split
      · rfl
      · simp only [Except.map, Except.ok.injEq]
        refine mem_ext ?_ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        intro i
        simp only [erase, List.getElem?_set, List.getElem?_mapIdx, List.length_mapIdx]
        by_cases hi : id = i
        · subst hi
          have hl : id < m.allocs.length := by
            rcases List.getElem?_eq_some_iff.mp ha with ⟨hl, _⟩; exact hl
          simp [hl, eraseA_of_false hR]
        · simp [hi]

end safecc.Compiler.RegMem
