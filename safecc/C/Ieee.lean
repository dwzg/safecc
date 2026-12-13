-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-!
# Binary floating-point arithmetic

The values and operations of `float` and `double`: the binary32 and
binary64 formats of IEC 60559, which C17 Annex F binds to these types
(§F.2) and the RISC-V ELF psABI gives them.

A datum is the natural number of its encoding. Its value is decoded to a
sign, a natural number `m` and an exponent `e`, standing for
`±m × 2^e` exactly; every operation computes the exact result on
integers of any size and rounds it once, to the nearest value, ties to
the one whose last digit is even (the default rounding of §F.9, and the
only one here: `FLT_ROUNDS` is 1, §5.2.4.2.2p8, and the rounding
direction cannot be changed, since `<fenv.h>` is not provided).

A NaN that an operation produces is the *canonical NaN* of the RISC-V
specification (the F extension, "NaN Generation and Propagation"):
positive, quiet, with no payload. The exception flags are not modelled.

No `Float` of Lean is used: everything is arithmetic on `Nat` and `Int`.

This is the definition that the elaborator folds constant expressions
with (§6.6), and the oracle for the functions that compute at run time
(`safecc.Front.Elab.Fp`). The core language has no floating values yet.
-/

namespace safecc.C.Ieee

/-- A binary interchange format: the bits of the exponent field and of
the fraction field. -/
structure Format where
  ebits : Nat
  mbits : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `float` (§F.2: the IEC 60559 single format). -/
def binary32 : Format := { ebits := 8, mbits := 23 }

/-- `double` (§F.2: the IEC 60559 double format). -/
def binary64 : Format := { ebits := 11, mbits := 52 }

/-- `long double` on RISC-V (RISC-V ELF psABI; §F.2p1: an IEC 60559
extended format): the IEC 60559 binary128 format. -/
def binary128 : Format := { ebits := 15, mbits := 112 }

namespace Format

/-- The bias of the exponent field. -/
def bias (f : Format) : Nat := 2 ^ (f.ebits - 1) - 1

/-- The least exponent of a normalized number (`FLT_MIN_EXP - 1`,
§5.2.4.2.2p11). -/
def emin (f : Format) : Int := 1 - (f.bias : Int)

/-- The bits of a datum. -/
def width (f : Format) : Nat := 1 + f.ebits + f.mbits

/-- The exponent field of an infinity or NaN: all ones. -/
def emask (f : Format) : Nat := 2 ^ f.ebits - 1

/-- The sign bit, set for `neg`. -/
def sign (f : Format) (neg : Bool) : Nat := if neg then 2 ^ (f.width - 1) else 0

/-- A zero. -/
def zero (f : Format) (neg : Bool) : Nat := f.sign neg

/-- An infinity. -/
def inf (f : Format) (neg : Bool) : Nat := f.sign neg + f.emask * 2 ^ f.mbits

/-- The canonical NaN. -/
def nan (f : Format) : Nat := f.emask * 2 ^ f.mbits + 2 ^ (f.mbits - 1)

end Format

/-- What a datum stands for. `fin neg m e` is `±m × 2^e`; a zero has
`m = 0` and keeps its sign. -/
inductive Num where
  | nan
  | inf (neg : Bool)
  | fin (neg : Bool) (m : Nat) (e : Int)
  deriving DecidableEq, Repr, Inhabited

/-- The meaning of the encoding `b`. -/
def decode (f : Format) (b : Nat) : Num :=
  let neg := b / 2 ^ (f.width - 1) % 2 == 1
  let ex := b / 2 ^ f.mbits % 2 ^ f.ebits
  let fr := b % 2 ^ f.mbits
  if ex == f.emask then (if fr == 0 then .inf neg else .nan)
  else if ex == 0 then .fin neg fr (f.emin - f.mbits)
  else .fin neg (fr + 2 ^ f.mbits) ((ex : Int) - f.bias - f.mbits)

/-- The datum nearest to `±m × 2^e`, ties to even; an infinity if that is
beyond the largest finite number, a zero or subnormal number if it is
below the least normalized one (§F.9, IEC 60559 "roundTiesToEven").

With `sticky`, the number rounded is a little more than `m × 2^e` (by
less than `2^e`); `m` then must have at least two bits more than the
precision of the format. -/
def round (f : Format) (neg : Bool) (m : Nat) (e : Int) (sticky : Bool := false) : Nat :=
  let (m, e) := if sticky then (2 * m + 1, e - 1) else (m, e)
  if m == 0 then f.zero neg
  else
    -- the exponent of the leading digit, and of the last digit kept
    let lead : Int := e + m.log2
    let top : Int := max lead f.emin
    let q : Int := top - f.mbits
    let mant : Nat :=
      if e ≥ q then m * 2 ^ (e - q).toNat
      else
        let d := (q - e).toNat
        let t := m / 2 ^ d
        let r := m % 2 ^ d
        let h := 2 ^ (d - 1)
        if r > h || (r == h && t % 2 == 1) then t + 1 else t
    -- a subnormal number has the exponent field 0 and no leading 1; a
    -- carry out of the fraction moves into the exponent field
    let enc : Nat := (top + f.bias - 1).toNat * 2 ^ f.mbits + mant
    if enc ≥ f.emask * 2 ^ f.mbits then f.inf neg else f.sign neg + enc

/-- `-x` (§6.5.3.3p3): the sign changes, also of a zero or a NaN. -/
def neg (f : Format) (a : Nat) : Nat :=
  if a ≥ 2 ^ (f.width - 1) then a - 2 ^ (f.width - 1) else a + 2 ^ (f.width - 1)

/-- The integer `±m`. -/
def signed (neg : Bool) (m : Nat) : Int := if neg then -(m : Int) else m

/-- `x + y` (§6.5.6p5). -/
def add (f : Format) (a b : Nat) : Nat :=
  match decode f a, decode f b with
  | .nan, _ | _, .nan => f.nan
  | .inf s, .inf t => if s == t then f.inf s else f.nan
  | .inf s, _ | _, .inf s => f.inf s
  | .fin s m e, .fin t n k =>
    let lo := min e k
    let z := signed s (m * 2 ^ (e - lo).toNat) + signed t (n * 2 ^ (k - lo).toNat)
    -- an exact zero is positive, unless both operands are negative zeros
    if z == 0 then f.zero (s && t) else round f (z < 0) z.natAbs lo

/-- `x - y` (§6.5.6p6). -/
def sub (f : Format) (a b : Nat) : Nat :=
  match decode f b with
  | .nan => f.nan
  | _ => add f a (neg f b)

/-- `x * y` (§6.5.5p4). -/
def mul (f : Format) (a b : Nat) : Nat :=
  match decode f a, decode f b with
  | .nan, _ | _, .nan => f.nan
  | .inf s, .inf t => f.inf (s != t)
  | .inf s, .fin t n _ | .fin t n _, .inf s => if n == 0 then f.nan else f.inf (s != t)
  | .fin s m e, .fin t n k => round f (s != t) (m * n) (e + k)

/-- `x / y` (§6.5.5p5). The division of IEC 60559 is defined for every
operand: a finite number other than zero divided by a zero is an
infinity, and `0 / 0` is a NaN. -/
def div (f : Format) (a b : Nat) : Nat :=
  match decode f a, decode f b with
  | .nan, _ | _, .nan => f.nan
  | .inf _, .inf _ => f.nan
  | .inf s, .fin t _ _ => f.inf (s != t)
  | .fin s _ _, .inf t => f.zero (s != t)
  | .fin s m e, .fin t n k =>
    if n == 0 then (if m == 0 then f.nan else f.inf (s != t))
    else
      -- a quotient with three digits more than the precision, and
      -- whether it is exact
      let sh := 2 * f.mbits + 4
      round f (s != t) (m * 2 ^ sh / n) (e - k - sh) (m * 2 ^ sh % n != 0)

/-- The order of two data, or `none` if one is a NaN (§6.5.8, §F.9.3: a
comparison with a NaN is false, except `!=`). A zero equals the other. -/
def cmp (f : Format) (a b : Nat) : Option Ordering :=
  match decode f a, decode f b with
  | .nan, _ | _, .nan => none
  | .inf s, .inf t => some (if s == t then .eq else if s then .lt else .gt)
  | .inf s, .fin .. => some (if s then .lt else .gt)
  | .fin .., .inf t => some (if t then .gt else .lt)
  | .fin s m e, .fin t n k =>
    let lo := min e k
    some (compare (signed s (m * 2 ^ (e - lo).toNat)) (signed t (n * 2 ^ (k - lo).toNat)))

def eq (f : Format) (a b : Nat) : Bool := cmp f a b == some .eq
def lt (f : Format) (a b : Nat) : Bool := cmp f a b == some .lt
def le (f : Format) (a b : Nat) : Bool := cmp f a b == some .lt || cmp f a b == some .eq

/-- Whether the datum compares unequal to 0: the value of a scalar as a
condition (§6.3.1.2, §6.5.3.3p5). A NaN does. -/
def nonzero (f : Format) (a : Nat) : Bool :=
  match decode f a with
  | .fin _ m _ => m != 0
  | _ => true

/-- The conversion of an integer (§6.3.1.4p2): the nearest datum. -/
def ofInt (f : Format) (v : Int) : Nat := round f (v < 0) v.natAbs 0

/-- The conversion to an integer type (§6.3.1.4p1): the fraction is
discarded. `none` for an infinity or a NaN; whether the integer can be
represented in the type is for the caller to say. -/
def toInt (f : Format) (a : Nat) : Option Int :=
  match decode f a with
  | .fin s m e => some (signed s (if e ≥ 0 then m * 2 ^ e.toNat else m / 2 ^ (-e).toNat))
  | _ => none

/-- The conversion from the format `f` to the format `g` (§6.3.1.5):
exact to a wider format, rounded to a narrower one. -/
def convert (f g : Format) (a : Nat) : Nat :=
  match decode f a with
  | .nan => g.nan
  | .inf s => g.inf s
  | .fin s m e => round g s m e

/-- The value of a decimal floating constant with the digits `digits`
(an integer) and the decimal exponent `e10` (§6.4.4.2p3): the nearest
datum, which is one of the choices the standard allows. -/
def ofDecimal (f : Format) (digits : Nat) (e10 : Int) : Nat :=
  if digits == 0 then f.zero false
  else if e10 ≥ 0 then
    -- beyond `10^bias` every number is beyond the largest finite one
    if e10 > f.bias then f.inf false else round f false (digits * 10 ^ e10.toNat) 0
  else
    let n := (-e10).toNat
    -- `digits × 10^-n < 10^(len - n)`, which is below half the least
    -- subnormal number when `3 (len - n) ≤ -(bias + mbits + 1)`
    let len := (Nat.toDigits 10 digits).length
    if 3 * ((len : Int) - n) ≤ -((f.bias + f.mbits + 1 : Nat) : Int) then f.zero false
    else
      let d := 10 ^ n
      let sh := f.mbits + 5 + d.log2
      round f false (digits * 2 ^ sh / d) (-(sh : Int)) (digits * 2 ^ sh % d != 0)

/-- The value of a hexadecimal floating constant `m × 2^e` (§6.4.4.2p3). -/
def ofBinary (f : Format) (m : Nat) (e : Int) : Nat := round f false m e

end safecc.C.Ieee
