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
  address. Live allocations are separated by at least one byte, so at most
  one candidate exists.
* Addresses are chosen by an **allocation oracle** (`Placement`), a
  parameter of the platform: the standard leaves them to the
  implementation (§6.2.4p2, §6.3.2.3p5–6). An answer that is misaligned,
  in the first page, below the floor of the platform's memory, past the
  limit or overlapping a live allocation means the address space is
  exhausted. The default oracle (`Placement.bump`)
  places each allocation above the previous one.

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
  /-- A byte of an object that has not been stored to. Reading it is undefined
  at every type, as for an automatic object of character type that is
  uninitialised and whose address is not taken (§6.3.2.1p2). -/
  | uninit
  /-- An indeterminate byte that a character type can read, which gives an
  unspecified value (§6.2.6.1p5, §3.19.2): a byte of any other object that has
  not been stored to (padding too, §6.2.6.1p6), or a copy of one. -/
  | indet
  /-- A byte value. A byte of a stored pointer carries its provenance. -/
  | byte (v : UInt8) (prov : Provenance)
  deriving DecidableEq, Repr, Inhabited

/-- What a value of character type carries of the byte it was read from,
besides its number (`docs/planning/03-semantics.md`, "Values that carry a
byte"). -/
inductive ByteTag where
  /-- The byte is one of a pointer with the provenance `id`. -/
  | prov (id : AllocId)
  /-- The byte is indeterminate: the value has no number. -/
  | indet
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

/-- Where an allocation lies: what an allocation oracle may see of it. -/
structure Slot where
  base : Nat
  size : Nat
  live : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The slot of an allocation. -/
def Allocation.slot (a : Allocation) : Slot := ⟨a.base, a.size, a.live⟩

/-- An allocation oracle: given what a new allocation holds, an object or
the address of a function, the slots of all allocations so far, in ID
order, and the size (at least 1) and alignment (at least 1) of the new
allocation, its base address. Addresses are the implementation's choice
(§6.2.4p2, §6.3.2.3p5–6), also those of functions (§6.3.2.1p4), which are
not objects (§6.2.5p1) and may lie apart from them; the oracle sees where
objects lie, but not their contents. -/
abbrev Placement := AllocKind → List Slot → Nat → Nat → Nat

/-- The default oracle: the first allocation at address 4096, each later one
at the next suitably aligned address at least one byte past the end of the
previous one. (A platform whose memory starts higher, `Platform.floor`,
names an oracle that places objects there, as `Placement.stack`.) -/
def Placement.bump : Placement := fun _ slots _ align =>
  alignUp (match slots.getLast? with
    | some s => s.base + s.size + 1
    | none => 4096) align

/-- The lowest base of a live allocation, or `top` rounded down to 16 if
it is lower: the stack pointer of `Placement.stack`. -/
def Placement.sp (top : Nat) (slots : List Slot) : Nat :=
  slots.foldl (fun b s => if s.live then min b s.base else b) (top / 16 * 16)

/-- A stack below `top`, and the functions from `code` up.

* Each object lies just below the lowest live allocation, at least one
  byte away, and aligned to 16 bytes, the strictest alignment of a type
  (§6.2.8p2, `max_align_t` of §7.19p2). The lifetimes of automatic objects
  nest (§6.2.4p6), so they lie as on a stack, at offsets from a stack
  pointer that the compiled code can compute statically
  (`safecc.Compiler.Stack`).
* The addresses of functions are 16 bytes apart, from the multiple of 16
  at or below `code`, one after another: the compiled program has code
  there (`safecc.Compiler.Emit.trampoline`), away from every object. -/
def Placement.stack (top code : Nat) : Placement := fun kind slots size _ =>
  match kind with
  | .object => (Placement.sp top slots - size - 1) / 16 * 16
  | .function _ => (code / 16 + slots.countP fun s => code / 16 * 16 ≤ s.base) * 16

/-- The memory state. `allocs[i]` is the allocation with ID `i`. -/
structure Mem where
  allocs : List Allocation
  /-- The end of the address range available to allocations: `2^XLEN`, or
  the lowest memory-mapped device address at or above the floor
  (`Platform.limit`). -/
  limit : Nat
  /-- The observable events so far, most recent first. -/
  events : List Event := []
  /-- The allocation oracle of the platform. -/
  place : Placement := Placement.bump
  /-- The bytes of the frames of the calls in progress
  (`Interp.pushFrame`). -/
  frames : Nat := 0
  /-- The start of the address range available to allocations: the lowest
  address of the platform's memory (`Platform.floor`). -/
  floor : Nat := 0
  /-- The regions of the registers of devices, each by its start and its size (`Platform.devices`). -/
  devs : List (Nat × Nat) := []
  deriving Inhabited

instance : Repr Mem where
  reprPrec m _ := s!"\{ allocs := {repr m.allocs}, limit := {m.limit}, events := {repr m.events} }"

namespace Mem

/-- The slots of all allocations, in ID order. -/
def slots (m : Mem) : List Slot := m.allocs.map Allocation.slot

/-- An allocation of `size` bytes at `base` with alignment `align` fits: it
is aligned, lies above the first page (so the null pointer is never a valid
address), at or above the floor and below the limit, and is at least one
byte away from every live
allocation, so that one-past-the-end of an object never lies in another
(§6.5.9p6 permits but does not require adjacent objects; TS 6010 relies on
the gap for unambiguous provenance recovery). -/
def fits (m : Mem) (base size align : Nat) : Bool :=
  base % align == 0 && max 4096 m.floor ≤ base && base + size + 1 ≤ m.limit &&
    m.slots.all fun a => !a.live || base + size < a.base || a.base + a.size < base

/-- No allocations yet, with oracle `place`. -/
def empty (xlen : Nat) (place : Placement := Placement.bump) : Mem :=
  { allocs := [], limit := 2 ^ xlen, place }

/-- Create an allocation of `size` bytes (at least 1) aligned to `align`, at
the address the oracle chooses, with the given initial contents (missing
bytes are uninitialised). Returns `none` if the oracle's address does not
fit: the address space is exhausted. That is a resource limit, not UB. -/
def alloc (m : Mem) (kind : AllocKind) (size align : Nat) (readOnly : Bool)
    (init : List MemByte := []) : Option (Mem × AllocId) :=
  let size := max size 1
  let align := max align 1
  let base := m.place kind m.slots size align
  if m.fits base size align = true then
    let a : Allocation := { kind, base, size, live := true, readOnly, exposed := false,
                            bytes := (init ++ List.replicate size MemByte.uninit).take size }
    some ({ m with allocs := m.allocs ++ [a] }, m.allocs.length)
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
  | .uninit :: _ | .indet :: _ => .error .uninitialized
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

/-- What a load at the character kind `k` keeps of the byte it reads, and the
number (0 if there is none). Nothing of a byte that has a value and no
provenance: the number says it all. -/
def byteTag (dm : DataModel) (k : IntKind) : List MemByte → Option (Int × ByteTag)
  | [.byte v (.alloc id)] => some (dm.convert k v.toNat, .prov id)
  | [.indet] => some (0, .indet)
  | _ => none

/-- The byte that storing a value of character type with the number `x` and
the tag `t` writes: what was read (§6.2.6.1p4). -/
def tagByte (x : Int) : ByteTag → MemByte
  | .prov id => .byte (UInt8.ofNat (x % 256).toNat) (.alloc id)
  | .indet => .indet

/-- Recover provenance for an integer-to-pointer conversion (PNVI-ae): the
exposed, live allocation whose footprint, including one past the
end, contains the address. TS 6010 speaks of objects. A function is treated the
same way, which is implementation-defined (§6.3.2.3p5, p6): an integer that is the
address of a function whose address was converted to an integer designates that function
again. A call asks that the pointer is that very address (`lookupFun`), and nothing is read, written
or computed through it (`objectOf`). -/
def recoverProvenance (m : Mem) (addr : Nat) : Provenance :=
  match (m.allocs.zipIdx.find? fun (a, _) =>
      a.exposed && a.live && a.base ≤ addr && addr ≤ a.base + a.size) with
  | some (_, i) => .alloc i
  | none => .empty

/-- Convert an integer to a pointer (§6.3.2.3p5, implementation-defined:
TS 6010 semantics). The integer 0 gives the null pointer. -/
def intToPtr (m : Mem) (v : Nat) : Pointer :=
  if v = 0 then .null else ⟨m.recoverProvenance v, v⟩

/-- Decode a pointer (§6.2.6.1p4). If all bytes carry the same provenance,
the pointer keeps it. Bytes of several pointers, or of a pointer and of an
integer, give a pointer without provenance: it may be compared and
converted, but nothing is accessed through it. -/
def decodePtr (_ : Mem) (bs : List MemByte) : Except UB Pointer := do
  let vs ← byteValues bs
  let addr := leValue vs
  match bs with
  | .byte _ p :: rest =>
    if rest.all (fun b => match b with | .byte _ q => q == p | _ => false) then
      return ⟨p, addr⟩
    else return ⟨.empty, addr⟩
  | _ => return ⟨.empty, addr⟩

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
the same object, or one past its end. Returns the address comparison. -/
def ptrRel (m : Mem) (p q : Pointer) : Except UB (Nat × Nat) := do
  let (i, a) ← m.objectOf p
  let (j, _) ← m.objectOf q
  if i ≠ j then .error .cmpDifferentObjects
  else if p.addr < a.base ∨ a.base + a.size < p.addr ∨ q.addr < a.base ∨ a.base + a.size < q.addr then
    .error .cmpDifferentObjects
  else return (p.addr, q.addr)

/-! ### Pointers to the registers of devices

A region of device registers is no object that a program defines, so that C leaves arithmetic and comparison of pointers into
it undefined (§6.5.6p8, p9, §6.5.8p5), as it leaves the pointer itself to the implementation (§6.3.2.3p5). Here they have a
meaning, one of those that the standard permits (§3.4.3p2): a region is like an array object. A pointer moves inside it or to
one past its end, and two pointers into it have a difference and an order. TS 6010 leaves this undefined (draft N3005,
B.2.3), and gives the offset of a member (§6.5.2.3), which it only adds. Whether something can be accessed at the address,
the access decides (`Interp.inDevice`). The rule looks at addresses alone: no object lies in a region
(`regions`). -/

/-- Whether `a` and `b` are addresses in one of the regions `ds`, each given by its start and its size, or one past its end.
The first page (4096 bytes) counts for none: a pointer there is taken for a null pointer with an offset. -/
def oneRegion (ds : List (Nat × Nat)) (a : Nat) (b : Int) : Bool :=
  4096 ≤ a && decide (4096 ≤ b) && ds.any fun d => d.1 ≤ a && a ≤ d.1 + d.2 && decide ((d.1 : Int) ≤ b ∧ b ≤ d.1 + d.2)

/-- Whether an address `a` in a region moves by `d` bytes there: it arrives in the region, at an address of `w` bits, and
`w` bits with a sign hold the distance both ways, as inside an object (`ptrdiff_t`). -/
def regionStep (w : Nat) (ds : List (Nat × Nat)) (a : Nat) (d : Int) : Bool :=
  oneRegion ds a (a + d) && decide ((a : Int) + d < (2 : Int) ^ w ∧ -(2 : Int) ^ (w - 1) < d ∧ d < (2 : Int) ^ (w - 1))

/-- The regions of devices (`devs`) that keep a page of distance from the memory in which objects lie, or start at its end:
no object lies in one (`Paged.off`). A compiled program has only such ones (`safecc.Compiler.compile`). -/
def regions (m : Mem) : List (Nat × Nat) := m.devs.filter fun d => d.1 + d.2 + 4096 ≤ m.floor || m.limit ≤ d.1

/-- `p + n` for a pointer to elements of `elemSize` bytes (§6.5.6p8), where addresses have `w` bits: inside a region of
a device (`Mem.regions`), or inside an object (`ptrAdd`). -/
def move (w : Nat) (m : Mem) (p : Pointer) (n : Int) (elemSize : Nat) : Except UB Pointer :=
  if regionStep w m.regions p.addr (n * elemSize) then .ok { p with addr := ((p.addr : Int) + n * elemSize).toNat }
  else m.ptrAdd p n elemSize

/-- `p - q` in elements (§6.5.6p9), for pointers into one region, whose distance must be a whole number of elements, or
into one object (`ptrDiff`). -/
def dist (m : Mem) (p q : Pointer) (elemSize : Nat) : Except UB Int :=
  let d : Int := (p.addr : Int) - q.addr
  if oneRegion m.regions p.addr q.addr && decide (elemSize ≠ 0 ∧ d % elemSize = 0) then .ok (d / elemSize)
  else m.ptrDiff p q elemSize

/-- The addresses that a relational comparison compares (§6.5.8p5), for pointers into one region or into one object
(`ptrRel`). -/
def order (m : Mem) (p q : Pointer) : Except UB (Nat × Nat) :=
  if oneRegion m.regions p.addr q.addr then .ok (p.addr, q.addr) else m.ptrRel p q

theorem ptrAdd_sum {m : Mem} {p q : Pointer} {n : Int} {s : Nat} (h : m.ptrAdd p n s = .ok q) :
    q = { p with addr := ((p.addr : Int) + n * s).toNat } ∧ 0 ≤ (p.addr : Int) + n * s := by
  unfold ptrAdd at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first | cases h | skip
  exact ⟨rfl, by omega⟩

theorem ptrDiff_quot {m : Mem} {p q : Pointer} {s : Nat} {d : Int} (h : m.ptrDiff p q s = .ok d) :
    s ≠ 0 ∧ ((p.addr : Int) - q.addr) % s = 0 ∧ d = ((p.addr : Int) - q.addr) / s := by
  unfold ptrDiff at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first | cases h | skip
  rename_i h1 h2 h3
  exact ⟨h2, Classical.not_not.mp h3, rfl⟩

theorem ptrRel_addrs {m : Mem} {p q : Pointer} {ab : Nat × Nat} (h : m.ptrRel p q = .ok ab) : ab = (p.addr, q.addr) := by
  unfold ptrRel at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first | cases h | skip
  rfl

theorem oneRegion_page {ds : List (Nat × Nat)} {a : Nat} {b : Int} (h : oneRegion ds a b = true) : 4096 ≤ a ∧ 4096 ≤ b := by
  simp only [oneRegion, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem regionStep_ok {w : Nat} {ds : List (Nat × Nat)} {a : Nat} {d : Int} (h : regionStep w ds a d = true) :
    4096 ≤ a ∧ 4096 ≤ (a : Int) + d ∧ (a : Int) + d < (2 : Int) ^ w ∧ -(2 : Int) ^ (w - 1) < d ∧ d < (2 : Int) ^ (w - 1) := by
  simp only [regionStep, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨(oneRegion_page h.1).1, (oneRegion_page h.1).2, h.2⟩

/-- A pointer into an object moves as `ptrAdd` says. -/
theorem move_of {w : Nat} {m : Mem} {p q : Pointer} {n : Int} {s : Nat}
    (h : m.ptrAdd p n s = .ok q) : m.move w p n s = .ok q := by
  unfold move
  split
  · rw [(ptrAdd_sum h).1]
  · exact h

theorem move_ok {w : Nat} {m : Mem} {p q : Pointer} {n : Int} {s : Nat}
    (h : m.move w p n s = .ok q) :
    (regionStep w m.regions p.addr (n * s) = true ∧ q = { p with addr := ((p.addr : Int) + n * s).toNat }) ∨ m.ptrAdd p n s = .ok q := by
  unfold move at h
  split at h
  · cases h; exact .inl ⟨‹_›, rfl⟩
  · exact .inr h

/-- Wherever a pointer moves, its address is the sum, and it keeps its provenance. -/
theorem move_addr {w : Nat} {m : Mem} {p q : Pointer} {n : Int} {s : Nat}
    (h : m.move w p n s = .ok q) : q.prov = p.prov ∧ (q.addr : Int) = p.addr + n * s := by
  rcases move_ok h with ⟨hb, rfl⟩ | h
  · exact ⟨rfl, Int.toNat_of_nonneg (by have := regionStep_ok hb; omega)⟩
  · obtain ⟨rfl, h0⟩ := ptrAdd_sum h
    exact ⟨rfl, Int.toNat_of_nonneg h0⟩

/-- An error of `move` is one of `ptrAdd`. -/
theorem move_error {w : Nat} {m : Mem} {p : Pointer} {n : Int} {s : Nat} {u : UB}
    (h : m.move w p n s = .error u) : m.ptrAdd p n s = .error u := by
  unfold move at h
  split at h
  · cases h
  · exact h

/-- The difference of pointers into one object is the one that `ptrDiff` gives. -/
theorem dist_of {m : Mem} {p q : Pointer} {s : Nat} {d : Int} (h : m.ptrDiff p q s = .ok d) :
    m.dist p q s = .ok d := by
  unfold dist
  dsimp only
  split
  · rw [(ptrDiff_quot h).2.2]
  · exact h

theorem dist_ok {m : Mem} {p q : Pointer} {s : Nat} {d : Int} (h : m.dist p q s = .ok d) :
    s ≠ 0 ∧ ((p.addr : Int) - q.addr) % s = 0 ∧ d = ((p.addr : Int) - q.addr) / s := by
  unfold dist at h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases h
    exact ⟨hc.2.1, hc.2.2, rfl⟩
  · exact ptrDiff_quot h

/-- Pointers into one object compare as `ptrRel` says. -/
theorem order_of {m : Mem} {p q : Pointer} {ab : Nat × Nat} (h : m.ptrRel p q = .ok ab) :
    m.order p q = .ok ab := by
  unfold order
  split
  · rw [ptrRel_addrs h]
  · exact h

theorem order_ok {m : Mem} {p q : Pointer} {ab : Nat × Nat} (h : m.order p q = .ok ab) :
    ab = (p.addr, q.addr) := by
  unfold order at h
  split at h
  · cases h; rfl
  · exact ptrRel_addrs h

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

/-- Where `alloc` puts a new allocation: at the oracle's address, which
fits. -/
theorem alloc_slot {m m' : Mem} {kind size align readOnly init id}
    (h : m.alloc kind size align readOnly init = some (m', id)) :
    ∃ a : Allocation, m'.allocs[id]? = some a ∧ a.base = m.place kind m.slots (max size 1) (max align 1) ∧
      a.size = max size 1 ∧ a.live = true ∧ m.fits a.base a.size (max align 1) = true := by
  unfold alloc at h
  dsimp only at h
  split at h
  · cases h
    rename_i hf
    refine ⟨Allocation.mk kind (m.place kind m.slots (max size 1) (max align 1)) (max size 1) true
      readOnly false ((init ++ List.replicate (max size 1) MemByte.uninit).take (max size 1)),
      ?_, rfl, rfl, rfl, hf⟩
    simp
  · cases h

/-- Live allocations are at least one byte apart. Allocation keeps this
(`fits`), so one past the end of a live object never lies in another one,
and integer-to-pointer conversion recovers at most one provenance. -/
def Sep (m : Mem) : Prop :=
  ∀ (i j : AllocId) (a b : Allocation), i ≠ j → m.allocs[i]? = some a → m.allocs[j]? = some b → a.live = true →
    b.live = true → a.base + a.size < b.base ∨ b.base + b.size < a.base

theorem empty_sep (xlen : Nat) (pl : Placement) : (empty xlen pl).Sep := by
  intro i _ _ _ _ ha
  simp [empty] at ha

theorem fits_sep {m : Mem} {base size align : Nat} (h : m.fits base size align = true)
    {i : AllocId} {a : Allocation} (ha : m.allocs[i]? = some a) (hl : a.live = true) :
    base + size < a.base ∨ a.base + a.size < base := by
  unfold fits at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have hm : a.slot ∈ m.slots := List.mem_map.2 ⟨a, List.mem_of_getElem? ha, rfl⟩
  have := h.2 _ hm
  simp only [Allocation.slot, hl, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    decide_eq_true_eq] at this
  exact this

theorem alloc_sep {m m' : Mem} {kind size align readOnly init id} (hs : m.Sep)
    (h : m.alloc kind size align readOnly init = some (m', id)) : m'.Sep := by
  have hid := alloc_fresh h
  obtain ⟨c, hc, -, -, -, hf⟩ := alloc_slot h
  have get : ∀ k : Nat, k ≠ id → m'.allocs[k]? = m.allocs[k]? := by
    intro k hk
    by_cases hlt : k < m.allocs.length
    · exact alloc_preserves h hlt
    · have hk' : m.allocs[k]? = none := List.getElem?_eq_none (by omega)
      unfold alloc at h
      dsimp only at h
      split at h
      · cases h
        rw [hk', List.getElem?_append_right (by omega)]
        simp only [List.getElem?_singleton]
        have : k - m.allocs.length ≠ 0 := by omega
        simp [this]
      · cases h
  intro i j a b hij ha hb hla hlb
  by_cases hi : i = id
  · subst hi
    rw [hc] at ha; cases ha
    rw [get j (Ne.symm hij)] at hb
    rcases fits_sep hf hb hlb with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
  · rw [get i hi] at ha
    by_cases hj : j = id
    · subst hj
      rw [hc] at hb; cases hb
      rcases fits_sep hf ha hla with h1 | h1
      · exact Or.inr h1
      · exact Or.inl h1
    · rw [get j hj] at hb
      exact hs i j a b hij ha hb hla hlb

theorem kill_sep {m : Mem} (hs : m.Sep) (id : AllocId) : (m.kill id).Sep := by
  intro i j a b hij ha hb hla hlb
  simp only [kill, List.getElem?_modify] at ha hb
  cases ha' : m.allocs[i]? with
  | none => simp [ha'] at ha
  | some a0 =>
    cases hb' : m.allocs[j]? with
    | none => simp [hb'] at hb
    | some b0 =>
      simp only [ha', hb', Option.map_eq_map, Option.map_some, Option.some.injEq] at ha hb
      have e1 : a.base = a0.base ∧ a.size = a0.size ∧ a.live = a0.live ∨ a.live = false := by
        split at ha <;> subst ha <;> simp
      have e2 : b.base = b0.base ∧ b.size = b0.size ∧ b.live = b0.live ∨ b.live = false := by
        split at hb <;> subst hb <;> simp
      rcases e1 with ⟨e1, e1', e1''⟩ | e1
      · rcases e2 with ⟨e2, e2', e2''⟩ | e2
        · rw [e1, e1', e2, e2']
          exact hs i j a0 b0 hij ha' hb' (e1'' ▸ hla) (e2'' ▸ hlb)
        · rw [e2] at hlb; cases hlb
      · rw [e1] at hla; cases hla

/-- Separation depends only on the slots: operations that change contents
or flags but not where objects lie keep it. -/
theorem Sep.of_slots {m m' : Mem} (hs : m.Sep) (he : m'.slots = m.slots) : m'.Sep := by
  intro i j a b hij ha hb hla hlb
  have g : ∀ (k : Nat) (c : Allocation), m'.allocs[k]? = some c →
      ∃ c0, m.allocs[k]? = some c0 ∧ c0.slot = c.slot := by
    intro k c hc
    have := congrArg (fun l => l[k]?) he
    simp only [slots, List.getElem?_map, hc, Option.map_some] at this
    cases h0 : m.allocs[k]? with
    | none => rw [h0] at this; cases this
    | some c0 =>
      rw [h0] at this
      exact ⟨c0, rfl, (Option.some.inj this).symm⟩
  obtain ⟨a0, ha0, ea⟩ := g i a ha
  obtain ⟨b0, hb0, eb⟩ := g j b hb
  simp only [Allocation.slot, Slot.mk.injEq] at ea eb
  obtain ⟨e1, e2, e3⟩ := ea
  obtain ⟨f1, f2, f3⟩ := eb
  rw [← e1, ← e2, ← f1, ← f2]
  exact hs i j a0 b0 hij ha0 hb0 (e3 ▸ hla) (f3 ▸ hlb)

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

/-- The bytes of an integer carry nothing. -/
theorem byteTag_encodeInt (dm : DataModel) (k : IntKind) (s : Nat) (x : Int) :
    byteTag dm k (encodeInt s x) = none := by
  unfold byteTag
  split
  · rename_i v i h
    have : MemByte.byte v (.alloc i) ∈ encodeInt s x := by rw [h]; exact List.mem_cons_self
    simp only [encodeInt, List.mem_map] at this
    obtain ⟨_, _, h⟩ := this; cases h
  · rename_i h
    have : MemByte.indet ∈ encodeInt s x := by rw [h]; exact List.mem_cons_self
    simp only [encodeInt, List.mem_map] at this
    obtain ⟨_, _, h⟩ := this; cases h
  · rfl

end Mem
end safecc.C
