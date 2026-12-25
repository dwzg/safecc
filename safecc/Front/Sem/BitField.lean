-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Ptr

/-!
# The surface semantics of bit-fields

A member of a structure or union may be declared with a width: a
bit-field (§6.7.2.1p4, p9), which consists of that many bits. Here the
declared type of a bit-field is `_Bool`, `int` or `unsigned int`, or a
type of a rank below theirs, which the implementation allows
(§6.7.2.1p5), its width is positive and at most the width of that type
(§6.7.2.1p4), and a bit-field of type `int` is signed (§6.7.2.1p10,
§6.7.2p5: implementation-defined; the psABI's, as for any `int`), and one
of type `char` as `char` is.

- Where the bits are is implementation-defined (§6.7.2.1p11): the layout
  of the psABI, which allocates the bit-fields that follow each other
  from the least significant bit of the first byte on, each inside a
  unit of its declared type aligned as that type is. Bit-fields that
  follow each other share the bytes that hold them (§3.14: they are one
  memory location). `BitF` records where a bit-field is: bit `8 * i + j`
  of the bytes from an offset of the structure is bit `j` of byte `i`,
  from the least significant one (the psABI is little-endian,
  §6.2.6.1p2).
- The value of a bit-field (§6.2.6.1p4, §6.2.6.2) is that of its bits,
  as an unsigned number, or as a two's complement one if its type is
  signed (§6.2.6.2p2). Read, it is promoted (§6.3.1.1p2): to `int` if
  `int` has all the values of the bit-field, as restricted by its width,
  else to `unsigned int`; one wider than that is not promoted (`bfKind`).
-/

namespace safecc.Front.Sem

open safecc.C

/-- A bit-field (§6.7.2.1p9) where its structure or union has it
(§6.7.2.1p11; the psABI's layout): its `width` bits are the bits from
bit `bit` of the bytes from offset `off` of the structure or union, bit
`8 * i + j` being bit `j` of byte `i`, counted from the least
significant one. `kind` is its declared type. -/
structure BitF where
  off : Nat
  bit : Nat
  width : Nat
  kind : IntKind
  deriving DecidableEq, Repr

/-- The type of the value of a bit-field of declared type `k` and width
`w` after the integer promotions (§6.3.1.1p2): `int` if `int` has all its
values, as restricted by the width, else `unsigned int` if that has them, else
`k`. A bit-field has an integer type of `w` bits (§6.7.2.1p10); where that is no
wider than `int`, its rank is less than that of `int` (§6.3.1.1p1), also for a
declared type of a greater rank, as `long int` (one that the implementation
allows, §6.7.2.1p5: "or some other implementation-defined type"). For a wider
one the value has the declared type: the choice of this implementation
(§6.7.2.1p5, §J.3.9), as in clang; gcc keeps a type of `w` bits. -/
def bfKind (dm : DataModel) (k : IntKind) (w : Nat) : IntKind :=
  if w ≤ dm.width .int && (dm.isSigned k || w < dm.width .int) then .int
  else if w ≤ dm.width .uint then .uint else k

/-- The number of bytes that hold the `w` bits from bit `bit` of the
bytes from a byte: those from byte `bit / 8` to the byte of the last
bit. -/
def bfCount (bit w : Nat) : Nat := (bit % 8 + w + 7) / 8

variable (dm : DataModel)

/-- The bytes `bit / 8` to `bit / 8 + n - 1` from `q`, each read as an
`unsigned char` (§6.2.6.1p4), put together as an unsigned number,
the first byte the least significant (the psABI is little-endian). -/
def bfRaw (m : Mem) (q : Pointer) (bit : Nat) : Nat → Except UB Int
  | 0 => pure 0
  | n + 1 => do
    let a ← bfRaw m q bit n
    let p ← m.ptrAdd q ((bit / 8 + n : Nat) : Int) 1
    let b ← readInt dm m .uchar p
    pure (a + b * 2 ^ (8 * n))

/-- The value of the `w` bits `u` of a bit-field of declared type `k`:
as an unsigned number, or for a signed type as a two's complement one
(§6.2.6.2p2). -/
def bfValue (k : IntKind) (w : Nat) (u : Int) : Int :=
  if dm.isSigned k then Int.bmod u (2 ^ w) else u

/-- The value of the bit-field `b` of the structure or union at `p`
(§6.3.2.1p2, §6.2.6.1p4): its bits, from the bytes that hold them. -/
def bfRead (m : Mem) (p : Pointer) (b : BitF) : Except UB Int := do
  let q := { p with addr := (p.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }
  let x ← bfRaw dm m q b.bit (bfCount b.bit b.width)
  pure (bfValue dm b.kind b.width (x / 2 ^ (b.bit % 8) % 2 ^ b.width))

/-- As `bfRaw`, the bytes `bit / 8` to `bit / 8 + n - 1` of `bs`, the
representation of a structure or union or of the part of it that holds a
bit-field (§6.2.6.1p4). -/
def bfRawB (bs : List MemByte) (bit : Nat) : Nat → Except UB Int
  | 0 => pure 0
  | n + 1 => do
    let a ← bfRawB bs bit n
    let b ← Mem.decodeInt dm .uchar ((bs.drop (bit / 8 + n)).take 1)
    pure (a + b * 2 ^ (8 * n))

/-- The value of the bit-field `b` of a structure or union value whose bytes
are `bs` (§6.5.2.3p3, §6.2.6.1p4), as `bfRead` gives it of an object. -/
def bfVal (bs : List MemByte) (b : BitF) : Except UB Int := do
  let x ← bfRawB dm (bs.drop b.off) b.bit (bfCount b.bit b.width)
  pure (bfValue dm b.kind b.width (x / 2 ^ (b.bit % 8) % 2 ^ b.width))

/-- The `w` bits a bit-field of width `w` holds once the value `x` of its
declared type is stored in it (§6.5.16.1p2, §6.7.2.1p10): `x` modulo
`2 ^ w`, its two's complement bits for a signed type (§6.2.6.2p2). A
value the width does not represent is so reduced (§6.3.1.3p2; for a
signed type implementation-defined, §6.3.1.3p3: GCC's). The value of
the assignment is then `bfValue` of these bits (§6.5.16p3). -/
def bfBits (w : Nat) (x : Int) : Int := x % 2 ^ w

/-- The bits of byte `i` (counted from byte `bit / 8`) of the bytes that
hold the `w` bits from bit `bit`: bits `lo` to `hi - 1` of it. -/
def bfMask (bit w i : Nat) : Nat :=
  2 ^ (min (bit % 8 + w) (8 * i + 8) - 8 * i) - 2 ^ (max (bit % 8) (8 * i) - 8 * i)

/-- Byte `i` (counted from byte `bit / 8`) of the bytes that hold the
`w` bits from bit `bit`, once the bits `U` (at their place, shifted to
the left by `bit % 8`) are stored there, where it held `old`: its bits
that are the bit-field's are those of `U`, the others keep their values
(§6.7.2.1p11, §3.14p2: a store to a bit-field leaves the other members
of its memory location as they were). -/
def bfByte (bit w i : Nat) (U old : Nat) : Nat :=
  (old &&& (255 - bfMask bit w i)) ||| (U / 2 ^ (8 * i) &&& bfMask bit w i)

end safecc.Front.Sem
