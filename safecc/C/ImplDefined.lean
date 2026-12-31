-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/-!
# Implementation-defined integer and pointer parameters (C17 Annex J.3)

The C semantics in safecc is parameterised by a record of
implementation-defined choices. Here we cover the parameters that fix the
integer types and pointer size, and instantiate them for the RISC-V psABI data
models we target (LP64 for RV64, ILP32 for RV32).

Choices fixed globally for every safecc target (recorded here; the semantics
relies on them):

* `CHAR_BIT == 8` (J.3.4).
* Signed integers use two's complement with no trap representations, and
  integer types have no padding bits (J.3.5). These are the C23 rules, so
  the C23 milestone needs no change.

We also prove that both targets satisfy C17 §5.2.4.2.1 (minimum ranges),
§6.2.5 (signed/unsigned pairs, rank ordering) and §6.2.6.1 (`_Bool` holds 0
and 1). These are the conformance obligations on a data model.
-/

namespace safecc.C

/-- The standard integer types of C17 §6.2.5, including plain `char`, which is
a distinct type from `signed char` and `unsigned char`. Extended integer
types are not supported. -/
inductive IntKind where
  | bool
  | char
  | schar
  | uchar
  | short
  | ushort
  | int
  | uint
  | long
  | ulong
  | llong
  | ullong
  deriving DecidableEq, Repr, Inhabited

namespace IntKind

/-- Every integer kind, for exhaustive checks. -/
def all : List IntKind :=
  [bool, char, schar, uchar, short, ushort, int, uint, long, ulong, llong, ullong]

/-- The C spelling of the type. -/
def cName : IntKind → String
  | bool => "_Bool"
  | char => "char"
  | schar => "signed char"
  | uchar => "unsigned char"
  | short => "short"
  | ushort => "unsigned short"
  | int => "int"
  | uint => "unsigned int"
  | long => "long"
  | ulong => "unsigned long"
  | llong => "long long"
  | ullong => "unsigned long long"

/-- Integer conversion rank (C17 §6.3.1.1p1). The concrete numbers are
arbitrary; only their order matters. -/
def rank : IntKind → Nat
  | bool => 0
  | char | schar | uchar => 1
  | short | ushort => 2
  | int | uint => 3
  | long | ulong => 4
  | llong | ullong => 5

end IntKind

/-- Implementation-defined data-model parameters. Sizes are in bytes. With
`CHAR_BIT == 8` and no padding bits, the width of each type is `8 * size`. -/
structure DataModel where
  /-- J.3.4: whether plain `char` has the range of `signed char`. -/
  charIsSigned : Bool
  sizeofShort : Nat
  sizeofInt : Nat
  sizeofLong : Nat
  sizeofLongLong : Nat
  sizeofPointer : Nat
  deriving Repr, DecidableEq

namespace DataModel

/-- `CHAR_BIT`, fixed to 8 for all safecc targets. -/
def charBit : Nat := 8

/-- Size in bytes (the value of `sizeof`). `_Bool` occupies one byte. -/
def sizeOf (dm : DataModel) : IntKind → Nat
  | .bool | .char | .schar | .uchar => 1
  | .short | .ushort => dm.sizeofShort
  | .int | .uint => dm.sizeofInt
  | .long | .ulong => dm.sizeofLong
  | .llong | .ullong => dm.sizeofLongLong

/-- The character types (§6.2.5p15): an object of any type can be read and
copied through their lvalues (§6.2.6.1p4, §6.5p7). -/
def _root_.safecc.C.IntKind.isChar : IntKind → Bool
  | .char | .schar | .uchar => true
  | _ => false

/-- Whether values of the kind are signed. -/
def isSigned (dm : DataModel) : IntKind → Bool
  | .char => dm.charIsSigned
  | .schar | .short | .int | .long | .llong => true
  | .bool | .uchar | .ushort | .uint | .ulong | .ullong => false

/-- Width in bits (C17 §6.2.6.2): the number of value bits plus the sign
bit. `_Bool` has width 1. Its remaining storage bits are padding bits, which
the standard explicitly allows for `_Bool`. -/
def width (dm : DataModel) : IntKind → Nat
  | .bool => 1
  | k => charBit * dm.sizeOf k

/-- Smallest representable value (two's complement). -/
def minValue (dm : DataModel) (k : IntKind) : Int :=
  if dm.isSigned k then -((2 : Int) ^ (dm.width k - 1)) else 0

/-- Largest representable value (two's complement). -/
def maxValue (dm : DataModel) (k : IntKind) : Int :=
  if dm.isSigned k then (2 : Int) ^ (dm.width k - 1) - 1 else (2 : Int) ^ dm.width k - 1

/-- `2 ^ n`, without the power for the widths that occur. -/
def twoPow : Nat → Int
  | 1 => 2
  | 7 => 128
  | 8 => 256
  | 15 => 32768
  | 16 => 65536
  | 31 => 2147483648
  | 32 => 4294967296
  | 63 => 9223372036854775808
  | 64 => 18446744073709551616
  | n => (2 : Int) ^ n

theorem twoPow_eq (n : Nat) : twoPow n = (2 : Int) ^ n := by
  unfold twoPow; split <;> rfl

/-- `maxValue`, with one less than the power written out for the widths that occur. -/
def topValue : Nat → Int
  | 1 => 1
  | 7 => 127
  | 8 => 255
  | 15 => 32767
  | 16 => 65535
  | 31 => 2147483647
  | 32 => 4294967295
  | 63 => 9223372036854775807
  | 64 => 18446744073709551615
  | n => (2 : Int) ^ n - 1

theorem topValue_eq (n : Nat) : topValue n = (2 : Int) ^ n - 1 := by
  unfold topValue; split <;> rfl

def minValueFast (dm : DataModel) (k : IntKind) : Int :=
  if dm.isSigned k then -(twoPow (dm.width k - 1)) else 0

def maxValueFast (dm : DataModel) (k : IntKind) : Int :=
  topValue (if dm.isSigned k then dm.width k - 1 else dm.width k)

/-- The compiler and the evaluators ask for the range of a type at each operation: the compiled code
computes no power for it. -/
@[csimp] theorem minValue_eq_fast : @minValue = @minValueFast := by
  funext dm k; simp only [minValue, minValueFast, twoPow_eq]

@[csimp] theorem maxValue_eq_fast : @maxValue = @maxValueFast := by
  funext dm k; simp only [maxValue, maxValueFast, topValue_eq]; split <;> rfl

/-- Whether `v` is a value of kind `k`. -/
def inRange (dm : DataModel) (k : IntKind) (v : Int) : Prop :=
  dm.minValue k ≤ v ∧ v ≤ dm.maxValue k

instance (dm : DataModel) (k : IntKind) (v : Int) : Decidable (dm.inRange k v) := by
  unfold inRange; exact inferInstance

/-! ## Conformance obligations -/

/-- C17 §5.2.4.2.1: each `<limits.h>` macro must be at least (or, for the
`_MIN` macros, at most) the minimum magnitude the standard gives. -/
def MeetsMinimumRanges (dm : DataModel) : Prop :=
  dm.minValue .schar ≤ -127 ∧ dm.maxValue .schar ≥ 127 ∧
  dm.maxValue .uchar ≥ 255 ∧
  dm.minValue .short ≤ -32767 ∧ dm.maxValue .short ≥ 32767 ∧
  dm.maxValue .ushort ≥ 65535 ∧
  dm.minValue .int ≤ -32767 ∧ dm.maxValue .int ≥ 32767 ∧
  dm.maxValue .uint ≥ 65535 ∧
  dm.minValue .long ≤ -2147483647 ∧ dm.maxValue .long ≥ 2147483647 ∧
  dm.maxValue .ulong ≥ 4294967295 ∧
  dm.minValue .llong ≤ -9223372036854775807 ∧
  dm.maxValue .llong ≥ 9223372036854775807 ∧
  dm.maxValue .ullong ≥ 18446744073709551615

/-- C17 §5.2.4.2.1p2: plain `char` has the same range as `signed char` or as
`unsigned char`. -/
def CharMatchesSignedOrUnsigned (dm : DataModel) : Prop :=
  (dm.minValue .char = dm.minValue .schar ∧ dm.maxValue .char = dm.maxValue .schar) ∨
  (dm.minValue .char = dm.minValue .uchar ∧ dm.maxValue .char = dm.maxValue .uchar)

/-- C17 §6.2.5p6 and §6.2.5p9: each signed type and its unsigned counterpart
use the same storage, and the non-negative range of the signed type is a
subrange of the unsigned type. -/
def SignedUnsignedPairsAgree (dm : DataModel) : Prop :=
  [(IntKind.schar, IntKind.uchar), (.short, .ushort), (.int, .uint),
    (.long, .ulong), (.llong, .ullong)].all
    (fun (s, u) => dm.sizeOf s == dm.sizeOf u && decide (dm.maxValue s ≤ dm.maxValue u))

/-- C17 §6.2.5p8: for two integer types of the same signedness, the type with
lower rank has a range that is a subrange of the other's. -/
def RankOrderRespected (dm : DataModel) : Prop :=
  IntKind.all.all fun a => IntKind.all.all fun b =>
    !(a != .bool && b != .bool && dm.isSigned a == dm.isSigned b && a.rank < b.rank) ||
      (decide (dm.minValue b ≤ dm.minValue a) && decide (dm.maxValue a ≤ dm.maxValue b))

/-- C17 §6.2.5p2 and §6.2.6.1: `_Bool` can hold the values 0 and 1. -/
def BoolHoldsZeroOne (dm : DataModel) : Prop :=
  dm.inRange .bool 0 ∧ dm.inRange .bool 1

/-- All data-model obligations checked so far. The list grows as more of the
standard is formalised. -/
def Conforms (dm : DataModel) : Prop :=
  dm.MeetsMinimumRanges ∧ dm.CharMatchesSignedOrUnsigned ∧
  dm.SignedUnsignedPairsAgree ∧ dm.RankOrderRespected ∧ dm.BoolHoldsZeroOne

end DataModel

/-! ## RISC-V psABI data models -/

/-- RV64 `LP64`. Plain `char` is unsigned on RISC-V. -/
def DataModel.lp64 : DataModel where
  charIsSigned := false
  sizeofShort := 2
  sizeofInt := 4
  sizeofLong := 8
  sizeofLongLong := 8
  sizeofPointer := 8

/-- RV32 `ILP32`. Plain `char` is unsigned on RISC-V. -/
def DataModel.ilp32 : DataModel where
  charIsSigned := false
  sizeofShort := 2
  sizeofInt := 4
  sizeofLong := 4
  sizeofLongLong := 8
  sizeofPointer := 4

theorem DataModel.lp64_conforms : DataModel.lp64.Conforms := by
  unfold DataModel.Conforms DataModel.MeetsMinimumRanges DataModel.CharMatchesSignedOrUnsigned
    DataModel.SignedUnsignedPairsAgree DataModel.RankOrderRespected DataModel.BoolHoldsZeroOne
    DataModel.inRange
  decide

theorem DataModel.ilp32_conforms : DataModel.ilp32.Conforms := by
  unfold DataModel.Conforms DataModel.MeetsMinimumRanges DataModel.CharMatchesSignedOrUnsigned
    DataModel.SignedUnsignedPairsAgree DataModel.RankOrderRespected DataModel.BoolHoldsZeroOne
    DataModel.inRange
  decide

end safecc.C
