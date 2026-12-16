-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.ImplDefined
import safecc.C.UB

/-!
# Integer conversions and operators

Integer values are mathematical integers (`Int`) that are in range for their
type (`DataModel.inRange`). This module defines:

* conversions between integer types (§6.3.1.2, §6.3.1.3);
* the integer promotions (§6.3.1.1p2);
* the usual arithmetic conversions for integer operands (§6.3.1.8);
* the arithmetic, bitwise, shift and comparison operators (§6.5.3.3,
  §6.5.5–§6.5.15), each returning `Except UB Int`.

It proves that conversions always land in range, that value-preserving
conversions really preserve the value, and that every operator result is in
range for its type.

Implementation-defined choices (J.3.5), the same as GCC and Clang make on
RISC-V:

* converting an out-of-range value to a signed type reduces it modulo
  `2^width` (two's complement wrap);
* right-shifting a negative signed value is an arithmetic shift (rounds
  toward negative infinity);
* bitwise operators act on the two's complement representation.
-/

namespace safecc.C

namespace IntKind

/-- The unsigned type corresponding to a signed type (§6.2.5p6). Unsigned
kinds map to themselves. Plain `char` maps to `unsigned char`. -/
def toUnsigned : IntKind → IntKind
  | .char | .schar | .uchar => .uchar
  | .short | .ushort => .ushort
  | .int | .uint => .uint
  | .long | .ulong => .ulong
  | .llong | .ullong => .ullong
  | .bool => .bool

end IntKind

namespace DataModel

variable (dm : DataModel)

/-! ## Conversions -/

/-- Convert an integer to kind `k`.

* To `_Bool`: 0 stays 0 and everything else becomes 1 (§6.3.1.2).
* To an unsigned type: reduce modulo `2^width` (§6.3.1.3p2).
* To a signed type: keep the value if it is representable (§6.3.1.3p1).
  Otherwise the result is implementation-defined (§6.3.1.3p3), and we reduce
  modulo `2^width` into the signed range (J.3.5). -/
def convert (k : IntKind) (v : Int) : Int :=
  if k = .bool then (if v = 0 then 0 else 1)
  else if dm.isSigned k then Int.bmod v (2 ^ dm.width k)
  else v % (2 : Int) ^ dm.width k

/-- Every kind has positive width. -/
def PositiveWidths : Prop := ∀ k ∈ IntKind.all, 0 < dm.width k

theorem lp64_positiveWidths : DataModel.lp64.PositiveWidths := by
  unfold PositiveWidths; decide
theorem ilp32_positiveWidths : DataModel.ilp32.PositiveWidths := by
  unfold PositiveWidths; decide

theorem _root_.safecc.C.IntKind.mem_all (k : IntKind) : k ∈ IntKind.all := by
  cases k <;> decide

private theorem two_pow_eq (w : Nat) (h : 0 < w) :
    (((2 ^ w : Nat) : Int)) = 2 * 2 ^ (w - 1) ∧ (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
  simp [Int.pow_succ, Int.mul_comm]

/-- Converting always produces a value in range of the target type. -/
theorem convert_inRange (k : IntKind) (v : Int) (hw : 0 < dm.width k) :
    dm.inRange k (dm.convert k v) := by
  unfold inRange minValue maxValue convert
  by_cases hb : k = .bool
  · subst hb; simp [isSigned, width]; split <;> omega
  · simp only [hb, ↓reduceIte]
    have ⟨hn, hi⟩ := two_pow_eq _ hw
    have hpos : (0 : Int) < 2 ^ (dm.width k - 1) := Int.pow_pos (by decide)
    have hm : 0 < 2 ^ dm.width k := Nat.pow_pos (by decide)
    by_cases hs : dm.isSigned k
    · simp only [hs, ite_true]
      have h1 := Int.le_bmod (x := v) hm
      have h2 := Int.bmod_lt (x := v) hm
      rw [hn] at h1 h2
      constructor <;> omega
    · simp only [hs]
      have h1 := Int.emod_nonneg v (b := (2 : Int) ^ dm.width k) (by omega)
      have h2 := Int.emod_lt_of_pos v (b := (2 : Int) ^ dm.width k) (by omega)
      constructor <;> simp <;> omega

/-- A value that is in range is unchanged by conversion (§6.3.1.3p1). -/
theorem convert_of_inRange (k : IntKind) (v : Int) (hw : 0 < dm.width k)
    (h : dm.inRange k v) : dm.convert k v = v := by
  unfold inRange minValue maxValue at h
  unfold convert
  by_cases hb : k = .bool
  · subst hb; simp [isSigned, width] at h ⊢; omega
  · simp only [hb, ↓reduceIte]
    have ⟨hn, hi⟩ := two_pow_eq _ hw
    have hpos : (0 : Int) < 2 ^ (dm.width k - 1) := Int.pow_pos (by decide)
    by_cases hs : dm.isSigned k
    · simp only [hs, ite_true] at h ⊢
      apply Int.bmod_eq_of_le <;> rw [hn] <;> omega
    · simp only [hs] at h ⊢
      simp at h
      exact Int.emod_eq_of_lt (by omega) (by omega)

/-! ## Range inclusion and the integer promotions -/

/-- The range of `a` is contained in the range of `b`. -/
def RangeLE (a b : IntKind) : Prop :=
  dm.minValue b ≤ dm.minValue a ∧ dm.maxValue a ≤ dm.maxValue b

instance (a b : IntKind) : Decidable (dm.RangeLE a b) := by
  unfold RangeLE; exact inferInstance

theorem inRange_of_rangeLE {a b : IntKind} {v : Int} (h : dm.RangeLE a b)
    (hv : dm.inRange a v) : dm.inRange b v := by
  unfold RangeLE at h; unfold inRange at hv ⊢; omega

/-- The integer promotions (§6.3.1.1p2). A type of rank below `int` becomes
`int` if `int` can represent all its values, otherwise `unsigned int`. -/
def promote (k : IntKind) : IntKind :=
  if k.rank < IntKind.int.rank then
    if decide (dm.RangeLE k .int) then .int else .uint
  else k

/-- The integer promotions preserve values (§6.3.1.1p2: "preserve value
including sign"), checked for every kind. -/
def PromotionPreservesValues : Prop := ∀ k ∈ IntKind.all, dm.RangeLE k (dm.promote k)

theorem lp64_promotion : DataModel.lp64.PromotionPreservesValues := by
  unfold PromotionPreservesValues; decide
theorem ilp32_promotion : DataModel.ilp32.PromotionPreservesValues := by
  unfold PromotionPreservesValues; decide

/-! ## The usual arithmetic conversions (§6.3.1.8p1), integer part -/

/-- The common type of two integer operands, after promoting both. -/
def commonKind (a b : IntKind) : IntKind :=
  let a := dm.promote a
  let b := dm.promote b
  if a = b then a
  else if dm.isSigned a = dm.isSigned b then (if b.rank ≤ a.rank then a else b)
  else
    let s := if dm.isSigned a then a else b
    let u := if dm.isSigned a then b else a
    if s.rank ≤ u.rank then u
    else if decide (dm.RangeLE u s) then s
    else s.toUnsigned

/-- Sanity properties of `commonKind`, checked for every pair of kinds. It
is symmetric, its result has rank at least `int`, and it agrees with both
promoted operands when they agree. -/
def CommonKindSane : Prop :=
  ∀ a ∈ IntKind.all, ∀ b ∈ IntKind.all,
    dm.commonKind a b = dm.commonKind b a ∧
    IntKind.int.rank ≤ (dm.commonKind a b).rank ∧
    (dm.promote a = dm.promote b → dm.commonKind a b = dm.promote a)

theorem lp64_commonKind : DataModel.lp64.CommonKindSane := by
  unfold CommonKindSane; decide
theorem ilp32_commonKind : DataModel.ilp32.CommonKindSane := by
  unfold CommonKindSane; decide

/-! ## Operators -/

/-- Integer operators whose result has the operand type. -/
inductive ArithOp where
  | add | sub | mul | div | rem | shl | shr | band | bor | bxor
  deriving DecidableEq, Repr, Inhabited

/-- The shift operators, whose operands are promoted separately (§6.5.7p3)
rather than brought to a common type (§6.3.1.8). -/
def ArithOp.isShift : ArithOp → Bool
  | .shl | .shr => true
  | _ => false

/-- Relational and equality operators. Their result has type `int`
(§6.5.8p6, §6.5.9p3). -/
inductive CmpOp where
  | lt | le | gt | ge | eq | ne
  deriving DecidableEq, Repr, Inhabited

/-- Check the mathematical result of a signed operation for overflow
(§6.5p5), or reduce an unsigned result modulo `2^width` (§6.2.5p9). -/
def wrapOrOverflow (k : IntKind) (r : Int) : Except UB Int :=
  if dm.isSigned k then
    if decide (dm.inRange k r) then .ok r else .error .signedOverflow
  else .ok (dm.convert k r)

/-- A value as a two's complement bit vector of the width of `k`. -/
def toBits (k : IntKind) (v : Int) : BitVec (dm.width k) := BitVec.ofInt _ v

/-- Interpret a bit vector as a value of kind `k`. -/
def ofBits (k : IntKind) (b : BitVec (dm.width k)) : Int :=
  if dm.isSigned k then b.toInt else b.toNat

/-- Evaluate an operator. The operands `a` and `b` must already be values of
kind `k`: for arithmetic, bitwise and comparison operators `k` is the common
kind (§6.3.1.8). For shifts, `k` is the promoted left operand kind and `b` is
the promoted right operand's value, whose own kind does not matter
(§6.5.7p3). -/
def arith (op : ArithOp) (k : IntKind) (a b : Int) : Except UB Int :=
  match op with
  | .add => dm.wrapOrOverflow k (a + b)
  | .sub => dm.wrapOrOverflow k (a - b)
  | .mul => dm.wrapOrOverflow k (a * b)
  | .div =>
    -- §6.5.5p6: truncation toward zero
    if b = 0 then .error .divByZero
    else if decide (dm.inRange k (a.tdiv b)) then .ok (a.tdiv b)
    else .error .divOverflow
  | .rem =>
    -- §6.5.5p6: if a/b is not representable, a%b is undefined as well
    if b = 0 then .error .divByZero
    else if decide (dm.inRange k (a.tdiv b)) then .ok (a.tmod b)
    else .error .divOverflow
  | .shl =>
    if b < 0 ∨ dm.width k ≤ b then .error .shiftCount
    else if dm.isSigned k then
      -- §6.5.7p4: defined only for non-negative `a` with a representable result
      if 0 ≤ a ∧ decide (dm.inRange k (a * 2 ^ b.toNat)) then .ok (a * 2 ^ b.toNat)
      else .error .shiftOverflow
    else .ok (dm.convert k (a * 2 ^ b.toNat))
  | .shr =>
    -- §6.5.7p5; a negative `a` is implementation-defined: arithmetic shift (J.3.5)
    if b < 0 ∨ dm.width k ≤ b then .error .shiftCount
    else .ok (a / 2 ^ b.toNat)
  | .band => .ok (dm.ofBits k (dm.toBits k a &&& dm.toBits k b))
  | .bor => .ok (dm.ofBits k (dm.toBits k a ||| dm.toBits k b))
  | .bxor => .ok (dm.ofBits k (dm.toBits k a ^^^ dm.toBits k b))

/-- The truth value of a comparison. -/
def cmpBool (op : CmpOp) (a b : Int) : Bool :=
  match op with
  | .lt => decide (a < b) | .le => decide (a ≤ b) | .gt => decide (a > b)
  | .ge => decide (a ≥ b) | .eq => decide (a = b) | .ne => decide (a ≠ b)

/-- Evaluate a comparison. The result is 1 or 0, of type `int`. -/
def cmp (op : CmpOp) (a b : Int) : Int :=
  if cmpBool op a b then 1 else 0

/-- Unary minus (§6.5.3.3p3): overflow for signed types, wrap for unsigned. -/
def neg (k : IntKind) (a : Int) : Except UB Int := dm.wrapOrOverflow k (-a)

/-- Bitwise complement (§6.5.3.3p4). -/
def bnot (k : IntKind) (a : Int) : Int := dm.ofBits k (~~~(dm.toBits k a))

/-! ## Results are in range -/

theorem ofBits_inRange (k : IntKind) (x : BitVec (dm.width k)) (hw : 0 < dm.width k) :
    dm.inRange k (dm.ofBits k x) := by
  have ⟨_, hi⟩ := two_pow_eq _ hw
  unfold ofBits inRange minValue maxValue
  by_cases hb : k = .bool
  · subst hb
    have := x.isLt
    simp only [isSigned, width] at x this ⊢
    simp only [Bool.false_eq_true, ↓reduceIte]
    constructor <;> omega
  · by_cases hs : dm.isSigned k
    · simp only [hs, ↓reduceIte]
      have h1 := BitVec.two_mul_toInt_lt (x := x)
      have h2 := BitVec.le_two_mul_toInt (x := x)
      rw [hi] at h1 h2
      constructor <;> omega
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have := x.isLt
      have h3 : ((x.toNat : Nat) : Int) < (2 : Int) ^ dm.width k := by
        have : ((2 ^ dm.width k : Nat) : Int) = (2 : Int) ^ dm.width k := by simp
        omega
      constructor <;> omega

theorem wrapOrOverflow_inRange (k : IntKind) (r v : Int) (hw : 0 < dm.width k)
    (h : dm.wrapOrOverflow k r = .ok v) : dm.inRange k v := by
  unfold wrapOrOverflow at h
  split at h
  · split at h
    · rename_i hr; cases h; exact of_decide_eq_true hr
    · cases h
  · cases h; exact dm.convert_inRange k r hw

private theorem natAbs_tmod_lt (a b : Int) (hb : b ≠ 0) : (a.tmod b).natAbs < b.natAbs := by
  cases a <;> cases b <;> simp_all [Int.tmod] <;> first
    | (apply Nat.mod_lt; omega)
    | (rw [Int.natAbs_neg]; simp; apply Nat.mod_lt; omega)
    | skip

/-- Every operator result is in range for its type, given operands in
range. (For shifts, only the left operand needs to be in range.) -/
theorem arith_inRange' (op : ArithOp) (k : IntKind) (a b v : Int) (hw : 0 < dm.width k)
    (ha : dm.inRange k a) (hb : op.isShift = false → dm.inRange k b)
    (h : dm.arith op k a b = .ok v) :
    dm.inRange k v := by
  have ⟨_, hi⟩ := two_pow_eq _ hw
  have hpos : (0 : Int) < 2 ^ (dm.width k - 1) := Int.pow_pos (by decide)
  cases op with
  | add | sub | mul => exact dm.wrapOrOverflow_inRange k _ _ hw h
  | div =>
    simp only [arith] at h
    split at h
    · cases h
    · split at h
      · rename_i hr; cases h; exact of_decide_eq_true hr
      · cases h
  | rem =>
    have hb := hb rfl
    simp only [arith] at h
    split at h
    · cases h
    · rename_i hb0
      split at h
      · cases h
        have hlt := natAbs_tmod_lt a b hb0
        unfold inRange minValue maxValue at ha hb ⊢
        by_cases hb' : k = .bool
        · subst hb'
          simp only [isSigned, width, Bool.false_eq_true, ↓reduceIte] at ha hb ⊢
          have := Int.tmod_nonneg b ha.1
          constructor <;> omega
        · split at ha
          · rename_i hs
            simp only [hs, ↓reduceIte] at hb ⊢
            constructor <;> omega
          · rename_i hs
            simp only [hs, Bool.false_eq_true, ↓reduceIte] at hb ⊢
            have := Int.tmod_nonneg b ha.1
            constructor <;> omega
      · cases h
  | shl =>
    simp only [arith] at h
    split at h
    · cases h
    · split at h
      · split at h
        · rename_i hr; cases h; exact of_decide_eq_true hr.2
        · cases h
      · cases h; exact dm.convert_inRange k _ hw
  | shr =>
    simp only [arith] at h
    split at h
    · cases h
    · cases h
      have hd : (0 : Int) < 2 ^ b.toNat := Int.pow_pos (by decide)
      have hmin : dm.minValue k ≤ 0 := by
        unfold minValue; split <;> omega
      have hmax : 0 ≤ dm.maxValue k := by
        have : (1 : Int) ≤ 2 ^ dm.width k := Int.pow_pos (by decide)
        unfold maxValue; split <;> omega
      unfold inRange at ha ⊢
      by_cases han : 0 ≤ a
      · have h1 := Int.ediv_nonneg han (Int.le_of_lt hd)
        have h2 := Int.ediv_le_self (2 ^ b.toNat) han
        constructor <;> omega
      · have h1 := Int.ediv_neg_of_neg_of_pos (show a < 0 by omega) hd
        have h2 : a ≤ a / 2 ^ b.toNat := by
          apply Int.le_ediv_of_mul_le hd
          have := Int.mul_le_mul_of_nonpos_left
            (show a ≤ 0 by omega) (show (1 : Int) ≤ 2 ^ b.toNat by omega)
          simpa using this
        constructor <;> omega
  | band | bor | bxor =>
    simp only [arith] at h; cases h; exact dm.ofBits_inRange k _ hw

theorem arith_inRange (op : ArithOp) (k : IntKind) (a b v : Int) (hw : 0 < dm.width k)
    (ha : dm.inRange k a) (hb : dm.inRange k b) (h : dm.arith op k a b = .ok v) :
    dm.inRange k v :=
  dm.arith_inRange' op k a b v hw ha (fun _ => hb) h

theorem cmp_zero_or_one (op : CmpOp) (a b : Int) : cmp op a b = 0 ∨ cmp op a b = 1 := by
  unfold cmp; split <;> simp

theorem neg_inRange (k : IntKind) (a v : Int) (hw : 0 < dm.width k)
    (h : dm.neg k a = .ok v) : dm.inRange k v :=
  dm.wrapOrOverflow_inRange k _ _ hw h

theorem bnot_inRange (k : IntKind) (a : Int) (hw : 0 < dm.width k) :
    dm.inRange k (dm.bnot k a) :=
  dm.ofBits_inRange k _ hw

end DataModel
end safecc.C
