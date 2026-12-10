-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Integers
import safecc.C.Types

/-!
# Memory model

A concrete-address memory model with pointer provenance, following
ISO/IEC TS 6010 (PNVI-ae-udi). See `docs/planning/03-semantics.md`,
decision 4.

* Memory is a list of **allocations**, one per object (and one per function,
  so that functions have addresses). An allocation has a base address, a size,
  liveness, read-only and exposed flags, and its contents as **abstract
  bytes**.
* A **pointer** is a provenance (an allocation ID, or empty) plus an
  address.
* An **abstract byte** is either uninitialised or a byte value. A byte that
  belongs to a stored pointer also carries that pointer's provenance.
* Accesses are checked against the provenance's allocation: alive, in
  bounds, aligned, and writable for stores (§6.2.4p2, §6.5.3.2p4, §6.5.6p8,
  §6.3.2.3p7, §6.7.3p6).
* Converting a pointer to an integer **exposes** its allocation. Converting
  an integer to a pointer recovers provenance from the exposed, live
  allocation whose footprint, including one-past-the-end, contains the
  address. Allocations are separated by at least one byte, so at most one
  candidate exists.

All values are little-endian, as on RISC-V.
-/

namespace safecc.C

/-- Allocation identifiers. They are never reused. -/
abbrev AllocId := Nat

/-- The provenance of a pointer (TS 6010): the allocation it may access, or
none. -/
inductive Provenance where
  | empty
  | alloc (id : AllocId)
  deriving DecidableEq, Repr, Inhabited

/-- A pointer value: provenance plus address. -/
structure Pointer where
  prov : Provenance
  addr : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The null pointer (§6.3.2.3p3) has address 0 and empty provenance. -/
def Pointer.null : Pointer := ⟨.empty, 0⟩

/-- An abstract byte. -/
inductive MemByte where
  | uninit
  /-- A byte value. A byte of a stored pointer carries its provenance. -/
  | byte (v : UInt8) (prov : Provenance)
  deriving DecidableEq, Repr, Inhabited

/-- What an allocation holds. -/
inductive AllocKind where
  | object
  /-- The address of function `name`; it cannot be read or written. -/
  | function (name : String)
  deriving DecidableEq, Repr, Inhabited

/-- One allocation. `bytes.length = size` is an invariant (`Mem.WF`). -/
structure Allocation where
  kind : AllocKind
  base : Nat
  size : Nat
  live : Bool
  readOnly : Bool
  exposed : Bool
  bytes : List MemByte
  deriving Repr, Inhabited

/-- An observable event (§5.1.2.3p6): an access to a volatile object of
`size` bytes at address `addr`, with the value read or written. -/
inductive Event where
  | vread (addr size : Nat) (v : Int)
  | vwrite (addr size : Nat) (v : Int)
  deriving DecidableEq, Repr, Inhabited

/-- The memory state. `allocs[i]` is the allocation with ID `i`. -/
structure Mem where
  allocs : List Allocation
  /-- The lowest address not yet used by an allocation (plus gap). -/
  next : Nat
  /-- The end of the address range available to allocations: `2^XLEN`, or
  the lowest memory-mapped device address above it. -/
  limit : Nat
  /-- The observable events so far, most recent first. -/
  events : List Event := []
  deriving Repr, Inhabited

namespace Mem

/-- The first allocation gets address 4096. The page at address 0 stays
unused, so the null pointer is never a valid address. -/
def empty (xlen : Nat) : Mem := { allocs := [], next := 4096, limit := 2 ^ xlen }

/-- Create an allocation of `size` bytes (at least 1) aligned to `align`,
with the given initial contents (missing bytes are uninitialised). Returns
`none` if the address space is exhausted. That is a resource limit, not UB. -/
def alloc (m : Mem) (kind : AllocKind) (size align : Nat) (readOnly : Bool)
    (init : List MemByte := []) : Option (Mem × AllocId) :=
  let size := max size 1
  let base := alignUp m.next (max align 1)
  if base + size + 1 ≤ m.limit then
    let a : Allocation := { kind, base, size, live := true, readOnly, exposed := false,
                            bytes := (init ++ List.replicate size MemByte.uninit).take size }
    some ({ m with allocs := m.allocs ++ [a], next := base + size + 1 }, m.allocs.length)
  else none

/-- End the lifetime of an allocation (§6.2.4). Its ID is never reused. -/
def kill (m : Mem) (id : AllocId) : Mem :=
  { m with allocs := m.allocs.modify id fun a => { a with live := false } }

/-- Check that `p` may access `n` bytes with alignment `align`. Returns the
allocation ID and the offset of the access within the allocation. -/
def check (m : Mem) (p : Pointer) (n align : Nat) : Except UB (AllocId × Nat) :=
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

/-- Read `n` abstract bytes at `p` (§6.5.3.2p4). -/
def loadBytes (m : Mem) (p : Pointer) (n align : Nat) : Except UB (List MemByte) := do
  let (id, off) ← m.check p n align
  match m.allocs[id]? with
  | none => .error .invalidDeref
  | some a => .ok ((a.bytes.drop off).take n)

/-- Replace the bytes at offset `off` of `l` with `bs`. -/
def writeAt (l : List MemByte) (off : Nat) (bs : List MemByte) : List MemByte :=
  l.take off ++ bs ++ l.drop (off + bs.length)

/-- Write abstract bytes at `p`. Writing to a read-only object is UB
(§6.7.3p6, §6.4.5p7). -/
def storeBytes (m : Mem) (p : Pointer) (bs : List MemByte) (align : Nat) : Except UB Mem := do
  let (id, off) ← m.check p bs.length align
  match m.allocs[id]? with
  | none => .error .invalidDeref
  | some a =>
    if a.readOnly then .error .writeReadOnly
    else .ok { m with allocs := m.allocs.set id { a with bytes := writeAt a.bytes off bs } }

/-! ## Encoding and decoding scalar values -/

/-- Little-endian bytes of the low `8 * n` bits of a natural number. -/
def leBytes : (n : Nat) → Nat → List UInt8
  | 0, _ => []
  | n + 1, v => UInt8.ofNat (v % 256) :: leBytes n (v / 256)

/-- The natural number with the given little-endian bytes. -/
def leValue : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leValue bs

theorem leValue_leBytes (n v : Nat) : leValue (leBytes n v) = v % 256 ^ n := by
  induction n generalizing v with
  | zero => simp [leBytes, leValue, Nat.mod_one]
  | succ n ih =>
    simp only [leBytes, leValue, ih]
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]
    simp

/-- Encode an integer value of `size` bytes (§6.2.6.2: two's complement,
no padding). -/
def encodeInt (size : Nat) (v : Int) : List MemByte :=
  (leBytes size (v % (2 : Int) ^ (8 * size)).toNat).map (MemByte.byte · .empty)

/-- Encode a pointer: the bytes of its address, each tagged with the
pointer's provenance. -/
def encodePtr (size : Nat) (p : Pointer) : List MemByte :=
  (leBytes size p.addr).map (MemByte.byte · p.prov)

/-- The byte values of abstract bytes, or UB if any is uninitialised
(conservative, see `UB.uninitialized`). -/
def byteValues : List MemByte → Except UB (List UInt8)
  | [] => .ok []
  | .uninit :: _ => .error .uninitialized
  | .byte v _ :: bs => do return v :: (← byteValues bs)

/-- The allocations whose provenance appears in the bytes. Reading them as
an integer exposes these allocations (PNVI-ae). -/
def provenances : List MemByte → List AllocId
  | [] => []
  | .byte _ (.alloc id) :: bs => id :: provenances bs
  | _ :: bs => provenances bs

/-- Mark allocations as exposed. -/
def expose (m : Mem) (ids : List AllocId) : Mem :=
  { m with allocs := m.allocs.zipIdx.map fun (a, i) =>
      if ids.contains i then { a with exposed := true } else a }

/-- Decode an integer of kind `k`. -/
def decodeInt (dm : DataModel) (k : IntKind) (bs : List MemByte) : Except UB Int := do
  let vs ← byteValues bs
  let n := leValue vs
  if k = .bool then
    -- §6.2.6.1: the only valid representations of `_Bool` are 0 and 1;
    -- reading any other value is treated as UB (a trap representation)
    if n ≤ 1 then return n else .error .uninitialized
  else return dm.convert k n

/-- Recover provenance for an integer-to-pointer conversion (PNVI-ae): the
exposed, live object allocation whose footprint, including one past the
end, contains the address. -/
def recoverProvenance (m : Mem) (addr : Nat) : Provenance :=
  match (m.allocs.zipIdx.find? fun (a, _) =>
      a.exposed && a.live && a.kind == .object && a.base ≤ addr && addr ≤ a.base + a.size) with
  | some (_, i) => .alloc i
  | none => .empty

/-- Convert an integer to a pointer (§6.3.2.3p5, implementation-defined:
TS 6010 semantics). The integer 0 gives the null pointer. -/
def intToPtr (m : Mem) (v : Nat) : Pointer :=
  if v = 0 then .null else ⟨m.recoverProvenance v, v⟩

/-- Decode a pointer. If all bytes carry the same provenance, the pointer
keeps it. Otherwise the address is converted as an integer would be. -/
def decodePtr (m : Mem) (bs : List MemByte) : Except UB Pointer := do
  let vs ← byteValues bs
  let addr := leValue vs
  match bs with
  | .byte _ p :: rest =>
    if rest.all (fun b => match b with | .byte _ q => q == p | .uninit => false) then
      return ⟨p, addr⟩
    else return m.intToPtr addr
  | _ => return m.intToPtr addr

/-! ## Pointer operations -/

/-- The live object allocation a pointer's provenance refers to. -/
def objectOf (m : Mem) (p : Pointer) : Except UB (AllocId × Allocation) :=
  match p.prov with
  | .empty => .error .arithNoObject
  | .alloc id =>
    match m.allocs[id]? with
    | none => .error .arithNoObject
    | some a =>
      if !a.live then .error .deadObject
      else if a.kind != .object then .error .arithNoObject
      else .ok (id, a)

/-- `p + n` for a pointer to elements of `elemSize` bytes (§6.5.6p8). Both
`p` and the result must lie within the object or one past its end. -/
def ptrAdd (m : Mem) (p : Pointer) (n : Int) (elemSize : Nat) : Except UB Pointer := do
  let (_, a) ← m.objectOf p
  let r : Int := p.addr + n * elemSize
  if p.addr < a.base ∨ a.base + a.size < p.addr then .error .outOfBounds
  else if r < a.base ∨ a.base + a.size < r then .error .outOfBounds
  else return { p with addr := r.toNat }

/-- `p - q` in elements (§6.5.6p9). Both must point into the same live
object, and the distance must be a whole number of elements. -/
def ptrDiff (m : Mem) (p q : Pointer) (elemSize : Nat) : Except UB Int := do
  let (i, _) ← m.objectOf p
  let (j, _) ← m.objectOf q
  if i ≠ j then .error .subDifferentObjects
  else if elemSize = 0 then .error .subDifferentObjects
  else
    let d : Int := (p.addr : Int) - q.addr
    if d % elemSize ≠ 0 then .error .subDifferentObjects
    else return d / elemSize

/-- Relational comparison of pointers (§6.5.8p5): only for pointers into
the same object. Returns the address comparison. -/
def ptrRel (m : Mem) (p q : Pointer) : Except UB (Nat × Nat) := do
  let (i, _) ← m.objectOf p
  let (j, _) ← m.objectOf q
  if i ≠ j then .error .cmpDifferentObjects else return (p.addr, q.addr)

/-- Equality of pointers (§6.5.9p6) compares addresses (TS 6010). A pointer
to a dead object has an indeterminate value, and using it is UB (§6.2.4p2). -/
def ptrEq (m : Mem) (p q : Pointer) : Except UB Bool := do
  let alive (r : Pointer) : Except UB Unit :=
    match r.prov with
    | .empty => .ok ()
    | .alloc id =>
      match m.allocs[id]? with
      | some a => if a.live then .ok () else .error .deadObject
      | none => .ok ()
  alive p; alive q
  return p.addr == q.addr

/-- Convert a pointer to an integer (§6.3.2.3p6): the address, with the
allocation exposed. -/
def ptrToInt (m : Mem) (p : Pointer) : Mem × Nat :=
  match p.prov with
  | .alloc id => (m.expose [id], p.addr)
  | .empty => (m, p.addr)

/-! ## Well-formedness and basic laws -/

/-- Each allocation's contents have exactly its size. -/
def WF (m : Mem) : Prop := ∀ a ∈ m.allocs, a.bytes.length = a.size

theorem empty_wf (xlen : Nat) : (empty xlen).WF := by
  simp [WF, empty]

theorem alloc_wf {m : Mem} {kind size align readOnly init m' id}
    (hwf : m.WF) (h : m.alloc kind size align readOnly init = some (m', id)) : m'.WF := by
  unfold alloc at h
  dsimp only at h
  split at h
  · cases h
    intro a ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact hwf a ha
    · simp
  · cases h

theorem writeAt_length (l bs : List MemByte) (off : Nat) (h : off + bs.length ≤ l.length) :
    (writeAt l off bs).length = l.length := by
  simp [writeAt]; omega

theorem readAt_writeAt (l bs : List MemByte) (off : Nat) (h : off + bs.length ≤ l.length) :
    ((writeAt l off bs).drop off).take bs.length = bs := by
  have : (l.take off).length = off := by simp; omega
  simp [writeAt, this]

theorem check_some {m : Mem} {p : Pointer} {n align id off}
    (h : m.check p n align = .ok (id, off)) :
    ∃ a, m.allocs[id]? = some a ∧ p.prov = .alloc id ∧ a.live = true ∧
      a.kind = .object ∧ a.base ≤ p.addr ∧ p.addr + n ≤ a.base + a.size ∧
      ¬(align ≠ 0 ∧ p.addr % align ≠ 0) ∧ off = p.addr - a.base := by
  unfold check at h
  split at h
  · cases h
  · rename_i id' hp
    split at h
    · cases h
    · rename_i a ha
      split at h
      · cases h
      · rename_i hl
        split at h
        · cases h
        · rename_i hk
          split at h
          · cases h
          · rename_i hbnd
            split at h
            · cases h
            · rename_i hal
              cases h
              refine ⟨a, ha, hp, by simpa using hl, by simpa using hk, by omega, by omega, hal, rfl⟩

/-- A store followed by a load of the same bytes at the same place returns
the stored bytes. -/
theorem load_store_same {m m' : Mem} {p : Pointer} {bs : List MemByte} {align : Nat}
    (hwf : m.WF) (h : m.storeBytes p bs align = .ok m') :
    m'.loadBytes p bs.length align = .ok bs := by
  unfold storeBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hc
    obtain ⟨id, off⟩ := r
    obtain ⟨a, ha, hp, hl, hk, hb1, hb2, hal, hoff⟩ := check_some hc
    simp only [ha] at h
    split at h
    · cases h
    · cases h
      have hlen : a.bytes.length = a.size := hwf a (List.mem_of_getElem? ha)
      have hid : id < m.allocs.length := (List.getElem?_eq_some_iff.mp ha).1
      have n1 : ¬ p.addr < a.base := by omega
      have n2 : ¬ a.base + a.size < p.addr + bs.length := by omega
      subst hoff
      simp [loadBytes, check, hp, hid, hl, hk, n1, n2, hal, bind, Except.bind,
        readAt_writeAt a.bytes bs (p.addr - a.base) (by omega)]

/-- A store does not change the bytes of any other allocation. -/
theorem store_other {m m' : Mem} {p : Pointer} {bs : List MemByte} {align : Nat} {j : AllocId}
    (h : m.storeBytes p bs align = .ok m') (hj : p.prov ≠ .alloc j) :
    m'.allocs[j]? = m.allocs[j]? := by
  unfold storeBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hc
    obtain ⟨id, off⟩ := r
    obtain ⟨a, ha, hp, -⟩ := check_some hc
    simp only [ha] at h
    split at h
    · cases h
    · cases h
      have : id ≠ j := fun e => hj (e ▸ hp)
      simp [List.getElem?_set_ne this]

/-- Allocating does not change existing allocations. -/
theorem alloc_preserves {m m' : Mem} {kind size align readOnly init id} {j : AllocId}
    (h : m.alloc kind size align readOnly init = some (m', id)) (hj : j < m.allocs.length) :
    m'.allocs[j]? = m.allocs[j]? := by
  unfold alloc at h
  dsimp only at h
  split at h
  · cases h
    simp [List.getElem?_append_left hj]
  · cases h

/-- A fresh allocation gets a new ID, beyond all existing ones. -/
theorem alloc_fresh {m m' : Mem} {kind size align readOnly init id}
    (h : m.alloc kind size align readOnly init = some (m', id)) : id = m.allocs.length := by
  unfold alloc at h
  dsimp only at h
  split at h
  · cases h; rfl
  · cases h

/-- After its lifetime ends, every access through the allocation is UB. -/
theorem load_kill {m : Mem} {p : Pointer} {n align : Nat} {id : AllocId}
    (hp : p.prov = .alloc id) (hid : id < m.allocs.length) :
    (m.kill id).loadBytes p n align = .error .deadObject := by
  unfold loadBytes check kill
  simp [hp, hid, bind, Except.bind]

theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v <;> simp_all [leBytes]

theorem byteValues_map (vs : List UInt8) (pr : Provenance) :
    byteValues (vs.map (MemByte.byte · pr)) = .ok vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [byteValues, ih, bind, Except.bind, pure, Except.pure]

private theorem pow256 (s : Nat) : (256 : Nat) ^ s = 2 ^ (8 * s) := by
  rw [Nat.pow_mul]

/-- Storing an integer value as bytes and decoding it again gives the same
value: the representation of every non-`_Bool` integer type is faithful
(§6.2.6.2). -/
theorem decodeInt_encodeInt (dm : DataModel) (k : IntKind) (v : Int) (hb : k ≠ .bool)
    (hw : 0 < dm.width k) (hv : dm.inRange k v) :
    decodeInt dm k (encodeInt (dm.sizeOf k) v) = .ok v := by
  have hwidth : dm.width k = 8 * dm.sizeOf k := by
    cases k <;> simp_all [DataModel.width, DataModel.charBit]
  unfold decodeInt encodeInt
  rw [byteValues_map]
  simp only [bind, Except.bind, hb, ↓reduceIte, pure, Except.pure, leValue_leBytes]
  congr 1
  have hpos : (0 : Int) < (2 : Int) ^ (8 * dm.sizeOf k) := Int.pow_pos (by decide)
  have hnn : 0 ≤ v % (2 : Int) ^ (8 * dm.sizeOf k) := Int.emod_nonneg _ (by omega)
  have hlt : v % (2 : Int) ^ (8 * dm.sizeOf k) < (2 : Int) ^ (8 * dm.sizeOf k) :=
    Int.emod_lt_of_pos _ hpos
  have hcast : ((256 ^ dm.sizeOf k : Nat) : Int) = (2 : Int) ^ (8 * dm.sizeOf k) := by
    rw [pow256]; simp
  have hmod : (v % (2 : Int) ^ (8 * dm.sizeOf k)).toNat % 256 ^ dm.sizeOf k =
      (v % (2 : Int) ^ (8 * dm.sizeOf k)).toNat := by
    apply Nat.mod_eq_of_lt
    have : ((v % (2 : Int) ^ (8 * dm.sizeOf k)).toNat : Int) < ((256 ^ dm.sizeOf k : Nat) : Int) := by
      rw [hcast, Int.toNat_of_nonneg hnn]; exact hlt
    exact_mod_cast this
  rw [hmod, Int.toNat_of_nonneg hnn]
  -- the residue converts back to `v`
  have hc : dm.convert k (v % (2 : Int) ^ (8 * dm.sizeOf k)) = dm.convert k v := by
    unfold DataModel.convert
    simp only [hb, ↓reduceIte]
    rw [hwidth]
    split
    · have : ((2 ^ (8 * dm.sizeOf k) : Nat) : Int) = (2 : Int) ^ (8 * dm.sizeOf k) := by simp
      rw [← this, Int.emod_bmod]
    · exact Int.emod_emod_of_dvd v (Int.dvd_refl _)
  rw [hc, DataModel.convert_of_inRange dm k v hw hv]

end Mem
end safecc.C
