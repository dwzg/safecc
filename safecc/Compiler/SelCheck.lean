-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.SelInstrLemmas

/-!
# Pass 4: the test of an arithmetic operator

The words `Select.arithOk` computes: for each operator, the sequence of
operations leaves 1 exactly when `DataModel.arith` is defined on the
operands (§6.5p5, §6.5.5p5, §6.5.5p6, §6.5.7p3, §6.5.7p4), and 0 otherwise.
The lemmas here are about words only; `SelInstrCases.sel_arithOk` runs the
operations.
-/

namespace safecc.Compiler.SelSim

open safecc.C (IntKind DataModel)
open Sel (ofInt AluOp)

/-- An operation on the words of two integer registers, as `Op.eval`
computes it. -/
def ev (X : Nat) (o : AluOp) (a b : Nat) : Nat := o.eval X (a % 2 ^ X) (b % 2 ^ X)

/-- An operation on the word of an integer register and an immediate. -/
def evi (X : Nat) (o : AluOp) (a : Nat) (imm : Int) : Nat := o.eval X (a % 2 ^ X) (ofInt X imm)

theorem ev_eq {X : Nat} (o : AluOp) {a b : Nat} (ha : a < 2 ^ X) (hb : b < 2 ^ X) :
    ev X o a b = o.eval X a b := by
  unfold ev; rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem evi_eq {X : Nat} (o : AluOp) {a : Nat} (imm : Int) (ha : a < 2 ^ X) :
    evi X o a imm = o.eval X a (ofInt X imm) := by
  unfold evi; rw [Nat.mod_eq_of_lt ha]

theorem ev_lt {X : Nat} (hX : 0 < X) (o : AluOp) (a b : Nat) : ev X o a b < 2 ^ X :=
  AluOp.eval_lt o hX (Nat.mod_lt _ (Nat.two_pow_pos X)) (Nat.mod_lt _ (Nat.two_pow_pos X))

theorem evi_lt {X : Nat} (hX : 0 < X) (o : AluOp) (a : Nat) (imm : Int) : evi X o a imm < 2 ^ X :=
  AluOp.eval_lt o hX (Nat.mod_lt _ (Nat.two_pow_pos X)) (ofInt_lt X imm)

/-- `sltiu a, 1` tests a word for zero. -/
theorem evi_sltu_one {X : Nat} (hX : 1 ≤ X) {a : Nat} (ha : a < 2 ^ X) :
    evi X .sltu a 1 = if a = 0 then 1 else 0 := by
  rw [evi_eq _ _ ha, ofInt_one hX]
  simp only [Sel.AluOp.eval]
  by_cases h : a = 0
  · simp [h]
  · have : ¬ a < 1 := by omega
    simp [h, this]

/-- The word of a negative integer. -/
theorem ofInt_neg {X : Nat} {z : Int} (h1 : -(2 : Int) ^ X ≤ z) (h2 : z < 0) :
    ((ofInt X z : Nat) : Int) = z + (2 : Int) ^ X := by
  rw [ofInt_cast, show z = z + (2 : Int) ^ X + (-1) * (2 : Int) ^ X by omega,
    Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem bit_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then 1 else 0 : Nat) = if q then 1 else 0 := by
  by_cases hp : p
  · simp only [hp, h.mp hp, ↓reduceIte]
  · have hq : ¬ q := fun hq => hp (h.mpr hq)
    simp only [hp, hq, ↓reduceIte]

theorem bit_not (p : Prop) [Decidable p] :
    ((if p then 1 else 0 : Nat) ^^^ 1) = if ¬ p then 1 else 0 := by
  by_cases hp : p <;> simp [hp]

theorem bit_xor (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 1 else 0 : Nat) ^^^ (if q then 1 else 0)) = if ¬ (p ↔ q) then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem bit_eq_zero (p : Prop) [Decidable p] : (if p then 1 else 0 : Nat) = 0 ↔ ¬ p := by
  by_cases hp : p <;> simp [hp]

theorem bit_or (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 1 else 0 : Nat) ||| (if q then 1 else 0)) = if p ∨ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem bit_and (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 1 else 0 : Nat) &&& (if q then 1 else 0)) = if p ∧ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem bit_lt {X : Nat} (hX : 1 ≤ X) (p : Prop) [Decidable p] :
    (if p then 1 else 0 : Nat) < 2 ^ X := by
  have : 1 < 2 ^ X := Nat.one_lt_two_pow (by omega)
  split <;> omega

/-- The value of `isOk` on a test. -/
theorem isOk_ite {ε α : Type} (p : Prop) [Decidable p] (e : ε) (a : α) :
    (if p then (Except.error e : Except ε α) else .ok a).isOk = !decide p := by
  by_cases hp : p <;> simp [hp, Except.isOk, Except.toBool]

section Words

variable {dm : DataModel} {X : Nat}

/-- Half of the words are those of negative integers. -/
theorem pow_half (hd : DMOK dm X) :
    (2 : Int) ^ X = 2 * 2 ^ (X - 1) ∧ (X : Int) ≤ (2 : Int) ^ (X - 1) := by
  have hX := hd.pos
  refine ⟨by rw [← Int.pow_succ']; congr 1; omega, ?_⟩
  have h := Nat.lt_two_pow_self (n := X - 1)
  have e : ((2 ^ (X - 1) : Nat) : Int) = (2 : Int) ^ (X - 1) := by simp
  omega

/-- The count of a shift is in range of a width exactly when its word is
below the width (§6.5.7p3). -/
theorem count_word {ky : IntKind} {y : Int} {W : Nat} (hd : DMOK dm X)
    (hy : dm.inRange ky y) (hwy : dm.width ky ≤ X) (hW : W ≤ X) :
    ofInt X y < W ↔ (0 ≤ y ∧ y < (W : Int)) := by
  obtain ⟨h1, h2⟩ := range_bounds hd hy hwy
  obtain ⟨hT, hH⟩ := pow_half hd
  by_cases h0 : 0 ≤ y
  · have := ofInt_of_nonneg h0 h2
    omega
  · have := ofInt_neg (X := X) (z := y) (by omega) (by omega)
    omega

/-- `sltiu b, width`: the count of a shift is in range. -/
theorem ok_count {k ky : IntKind} {y : Int} (hd : DMOK dm X) (hw : dm.width k ≤ X)
    (hy : dm.inRange ky y) (hwy : dm.width ky ≤ X) :
    evi X .sltu (ofInt X y) (dm.width k) =
      if 0 ≤ y ∧ y < (dm.width k : Int) then 1 else 0 := by
  have hlt : dm.width k < 2 ^ X := Nat.lt_of_le_of_lt hw Nat.lt_two_pow_self
  rw [evi_eq _ _ (ofInt_lt X y), ofInt_natCast_lt hlt]
  simp only [Sel.AluOp.eval]
  have := count_word hd hy hwy hw
  exact bit_congr this

/-- A right shift, or a left shift of an unsigned kind, is defined when its
count is in range (§6.5.7p3). -/
theorem ok_shr {k ky : IntKind} {x y : Int} (hd : DMOK dm X) (hw : dm.width k ≤ X)
    (hy : dm.inRange ky y) (hwy : dm.width ky ≤ X) :
    evi X .sltu (ofInt X y) (dm.width k) = if (dm.arith .shr k x y).isOk then 1 else 0 := by
  rw [ok_count hd hw hy hwy]
  simp only [DataModel.arith, isOk_ite]
  by_cases hc : 0 ≤ y ∧ y < (dm.width k : Int)
  · have : ¬ (y < 0 ∨ (dm.width k : Int) ≤ y) := by omega
    simp [hc, this]
  · have : y < 0 ∨ (dm.width k : Int) ≤ y := by omega
    simp [hc, this]

/-- A left shift of an unsigned kind is defined when its count is in range
(§6.5.7p3, §6.5.7p4). -/
theorem ok_shl_unsigned {k ky : IntKind} {x y : Int} (hd : DMOK dm X) (hw : dm.width k ≤ X)
    (hy : dm.inRange ky y) (hwy : dm.width ky ≤ X) (hs : dm.isSigned k = false) :
    evi X .sltu (ofInt X y) (dm.width k) = if (dm.arith .shl k x y).isOk then 1 else 0 := by
  rw [ok_count hd hw hy hwy]
  simp only [DataModel.arith, hs, Bool.false_eq_true, ↓reduceIte, isOk_ite]
  by_cases hc : 0 ≤ y ∧ y < (dm.width k : Int)
  · have : ¬ (y < 0 ∨ (dm.width k : Int) ≤ y) := by omega
    simp [hc, this]
  · have : y < 0 ∨ (dm.width k : Int) ≤ y := by omega
    simp [hc, this]

end Words

/-! ## The tests on words -/

section Tests
variable {X : Nat}

theorem ev_or {a b : Nat} (ha : a < 2 ^ X) (hb : b < 2 ^ X) : ev X .or a b = a ||| b := by
  rw [ev_eq _ ha hb]; rfl

theorem ev_xor {a b : Nat} (ha : a < 2 ^ X) (hb : b < 2 ^ X) : ev X .xor a b = a ^^^ b := by
  rw [ev_eq _ ha hb]; rfl

theorem ev_and {a b : Nat} (ha : a < 2 ^ X) (hb : b < 2 ^ X) : ev X .and a b = a &&& b := by
  rw [ev_eq _ ha hb]; rfl

theorem evi_xor_one (hX : 1 ≤ X) {a : Nat} (ha : a < 2 ^ X) : evi X .xor a 1 = a ^^^ 1 := by
  rw [evi_eq _ _ ha, ofInt_one hX]; rfl

theorem ofInt_eq_iff {a b : Int} : ofInt X a = ofInt X b ↔ Cong X a b := by
  constructor
  · intro h
    have := congrArg (fun n : Nat => (n : Int)) h
    simp only [ofInt_cast] at this
    exact this
  · exact ofInt_eq_of_cong

theorem sgn_ofInt_bmod (z : Int) : Sel.sgn X (ofInt X z) = z.bmod (2 ^ X) := by
  unfold Sel.sgn
  rw [ofInt_cast]
  have e : ((2 ^ X : Nat) : Int) = (2 : Int) ^ X := by simp
  rw [← e, Int.emod_bmod]

/-- The three cases of reducing an integer of twice the range into the
signed range: it is in range, above it, or below it. -/
theorem bmod3 (T : Nat) (H : Int) (hT : (T : Int) = 2 * H) (z : Int) (h1 : -(T:Int) ≤ z) (h2 : z < T) :
    (-H ≤ z ∧ z < H ∧ z.bmod T = z) ∨ (H ≤ z ∧ z.bmod T = z - T) ∨ (z < -H ∧ z.bmod T = z + T) := by
  by_cases ha : z < -H
  · right; right; refine ⟨ha, ?_⟩
    rw [← Int.add_bmod_right]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  · by_cases hb : H ≤ z
    · right; left; refine ⟨hb, ?_⟩
      rw [← Int.sub_bmod_right]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    · left; exact ⟨by omega, by omega, Int.bmod_eq_of_le (by omega) (by omega)⟩

/-- A quotient of an integer in a signed range leaves the range only for
the least value divided by −1 (§6.5.5p6). -/
theorem tdiv_range {P x y : Int} (hx1 : -P ≤ x) (hx2 : x < P) (hy : y ≠ 0) :
    (-P ≤ x.tdiv y ∧ x.tdiv y < P) ↔ ¬ (x = -P ∧ y = -1) := by
  by_cases h1 : y = -1
  · subst h1
    rw [show (-1 : Int) = -(1 : Int) from rfl, Int.tdiv_neg, Int.tdiv_one]; omega
  · by_cases h2 : y = 1
    · subst h2; rw [Int.tdiv_one]; omega
    · have hn := Int.natAbs_tdiv x y
      by_cases h0 : x = 0
      · subst h0; rw [Int.zero_tdiv]; omega
      · have : x.natAbs / y.natAbs < x.natAbs := Nat.div_lt_self (by omega) (by omega)
        have hn' : (x.tdiv y).natAbs = x.natAbs / y.natAbs := hn
        omega

/-- Whether a product is in the signed `X`-bit range, from the product
reduced to that range. -/
theorem mul_range (hX : 1 ≤ X) {x y : Int} (hx1 : -(2 : Int) ^ (X - 1) ≤ x)
    (hx2 : x < (2 : Int) ^ (X - 1)) (hy1 : -(2 : Int) ^ (X - 1) ≤ y) (hy2 : y < (2 : Int) ^ (X - 1))
    (hx0 : x ≠ 0) :
    (-(2 : Int) ^ (X - 1) ≤ x * y ∧ x * y < (2 : Int) ^ (X - 1)) ↔
      (Cong X (((x * y).bmod (2 ^ X)).tdiv x) y ∧ ¬ (x = -1 ∧ y = -(2 : Int) ^ (X - 1))) := by
  have hT : (2 : Int) ^ X = 2 * 2 ^ (X - 1) := by rw [← Int.pow_succ']; congr 1; omega
  have e : ((2 ^ X : Nat) : Int) = (2 : Int) ^ X := by simp
  have hH : (0 : Int) < (2 : Int) ^ (X - 1) := Int.pow_pos (by decide)
  generalize hr : (x * y).bmod (2 ^ X) = r
  have hrc : Cong X r (x * y) := by
    rw [← hr]; unfold Cong; rw [← e]; exact Int.bmod_emod
  have hr1 : -(2 : Int) ^ (X - 1) ≤ r := by
    rw [← hr]; have := Int.le_bmod (x := x * y) (m := 2 ^ X) (by omega); omega
  have hr2 : r < (2 : Int) ^ (X - 1) := by
    rw [← hr]; have := Int.bmod_lt (x := x * y) (m := 2 ^ X) (by omega); omega
  constructor
  · rintro ⟨h1, h2⟩
    have : r = x * y := by rw [← hr]; exact Int.bmod_eq_of_le (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · rw [this, Int.mul_tdiv_cancel_left _ hx0]; exact Cong.refl _ _
    · rintro ⟨rfl, rfl⟩; omega
  · rintro ⟨hc, hbad⟩
    have hq := Int.natAbs_tdiv_le_natAbs r x
    have hqd : (r.tdiv x).natAbs = r.natAbs / x.natAbs := Int.natAbs_tdiv r x
    have hqy : r.tdiv x = y := by
      by_cases hqH : r.tdiv x = (2 : Int) ^ (X - 1)
      · exfalso
        by_cases hx1' : x.natAbs = 1
        · by_cases hxp : x = 1
          · subst hxp; rw [Int.tdiv_one] at hqH; omega
          · have hxm : x = -1 := by omega
            refine hbad ⟨hxm, ?_⟩
            have h0 : Cong X (y + (2 : Int) ^ X) y := by
              rw [Int.add_comm]; exact Cong.pow_add X y
            have : Cong X (y + (2 : Int) ^ X) (r.tdiv x) := h0.trans hc.symm
            have := eq_of_cong_small this (by omega)
            omega
        · have : r.natAbs / x.natAbs < r.natAbs := Nat.div_lt_self (by omega) (by omega)
          omega
      · exact eq_of_cong_small hc (by omega)
    have hm := Int.mul_tdiv_add_tmod r x
    rw [hqy] at hm
    have hmn : (r.tmod x).natAbs = r.natAbs % x.natAbs := Int.natAbs_tmod r x
    have hml : r.natAbs % x.natAbs < x.natAbs := Nat.mod_lt _ (by omega)
    have : r = x * y := eq_of_cong_small hrc (by omega)
    omega

theorem ev_or_zero {a b : Nat} (ha : a < 2 ^ X) (hb : b < 2 ^ X) :
    ev X .or a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [ev_or ha hb]; exact Nat.or_eq_zero_iff

theorem ev_xor_zero {a b : Nat} (ha : a < 2 ^ X) (hb : b < 2 ^ X) :
    ev X .xor a b = 0 ↔ a = b := by
  rw [ev_xor ha hb]; exact nat_xor_eq_zero

/-- `addi z, 1` leaves zero exactly for −1. -/
theorem evi_add_one_zero (hX : 1 ≤ X) {z : Int} (h1 : -(2 : Int) ^ X < z + 1)
    (h2 : z + 1 < (2 : Int) ^ X) : evi X .add (ofInt X z) 1 = 0 ↔ z = -1 := by
  rw [evi_eq _ _ (ofInt_lt X z), ofInt_one hX]
  have e : AluOp.add.eval X (ofInt X z) 1 = ofInt X (z + 1) :=
    word_eq_ofInt (Nat.mod_lt _ (Nat.two_pow_pos X))
      ((cong_natMod X _).trans (by push_cast; exact (cong_ofInt X z).add (Cong.refl X 1)))
  rw [e, ← ofInt_zero X, ofInt_eq_iff]
  constructor
  · intro h; have := eq_of_cong_small h (by omega); omega
  · rintro rfl; exact Cong.refl X _

variable {dm : DataModel}

theorem signed_range {k : IntKind} {x : Int} (hs : dm.isSigned k = true) :
    dm.inRange k x ↔ (-(2 : Int) ^ (dm.width k - 1) ≤ x ∧ x < (2 : Int) ^ (dm.width k - 1)) := by
  unfold DataModel.inRange DataModel.minValue DataModel.maxValue
  simp only [hs, ↓reduceIte]
  omega

theorem unsigned_range {k : IntKind} {x : Int} (hs : dm.isSigned k = false) :
    dm.inRange k x ↔ (0 ≤ x ∧ x < (2 : Int) ^ dm.width k) := by
  unfold DataModel.inRange DataModel.minValue DataModel.maxValue
  simp only [hs, Bool.false_eq_true, ↓reduceIte]
  omega

/-- §6.5.5p5, §6.5.5p6: a division or remainder is defined when the divisor
is not zero and the quotient is representable. -/
theorem div_isOk {op : DataModel.ArithOp} {k : IntKind} {x y : Int} (hop : op = .div ∨ op = .rem) :
    (dm.arith op k x y).isOk = true ↔ (y ≠ 0 ∧ dm.inRange k (x.tdiv y)) := by
  rcases hop with rfl | rfl <;>
  · simp only [DataModel.arith]
    by_cases h0 : y = 0
    · simp [h0, Except.isOk, Except.toBool]
    · by_cases hr : dm.inRange k (x.tdiv y) <;> simp [h0, hr, Except.isOk, Except.toBool]

theorem wrap_isOk {k : IntKind} {z : Int} (hs : dm.isSigned k = true) :
    (dm.wrapOrOverflow k z).isOk = true ↔ dm.inRange k z := by
  unfold DataModel.wrapOrOverflow
  by_cases hr : dm.inRange k z <;> simp [hs, hr, Except.isOk, Except.toBool]

/-- The mathematical result of `+`, `-` and `*`. -/
def exact : DataModel.ArithOp → Int → Int → Int
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | _, x, y => x * y

theorem asm_isOk {op : DataModel.ArithOp} {k : IntKind} {x y : Int}
    (hop : op = .add ∨ op = .sub ∨ op = .mul) (hs : dm.isSigned k = true) :
    (dm.arith op k x y).isOk = true ↔ dm.inRange k (exact op x y) := by
  rcases hop with rfl | rfl | rfl <;> exact wrap_isOk hs

/-- The test of an unsigned division or remainder: the divisor is not zero
(§6.5.5p5). -/
theorem ok_div_unsigned {op : DataModel.ArithOp} {k : IntKind} {x y : Int} (hd : DMOK dm X)
    (hop : op = .div ∨ op = .rem) (hs : dm.isSigned k = false)
    (hx : dm.inRange k x) (hy : dm.inRange k y) (hw : dm.width k ≤ X) :
    evi X .xor (evi X .sltu (ofInt X y) 1) 1 = if (dm.arith op k x y).isOk then 1 else 0 := by
  have hX : 1 ≤ X := by have := hd.pos; omega
  rw [evi_sltu_one hX (ofInt_lt X y), evi_xor_one hX (bit_lt hX _), bit_not]
  apply bit_congr
  rw [div_isOk hop, ofInt_eq_zero hd hy hw]
  refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
  have hx' := (unsigned_range hs).1 hx
  have hy' := (unsigned_range hs).1 hy
  rw [unsigned_range hs, Int.tdiv_eq_ediv_of_nonneg hx'.1]
  have := Int.ediv_le_self y hx'.1
  have := Int.ediv_nonneg hx'.1 hy'.1
  omega

/-- The test of a signed division or remainder: the divisor is not zero
(§6.5.5p5) and the operands are not the least value and −1 (§6.5.5p6). -/
theorem ok_div_signed {op : DataModel.ArithOp} {k : IntKind} {x y : Int} (hd : DMOK dm X)
    (hop : op = .div ∨ op = .rem) (hs : dm.isSigned k = true)
    (hx : dm.inRange k x) (hy : dm.inRange k y) (hw : dm.width k ≤ X) :
    evi X .xor (ev X .or (evi X .sltu (ev X .or
      (ev X .xor (ofInt X x) (ofInt X (-(2 : Int) ^ (dm.width k - 1)) % 2 ^ X))
      (evi X .add (ofInt X y) 1)) 1) (evi X .sltu (ofInt X y) 1)) 1 =
      if (dm.arith op k x y).isOk then 1 else 0 := by
  have hX : 1 ≤ X := by have := hd.pos; omega
  have hX0 : 0 < X := hX
  have hwk := hd.widths k
  have hx' := (signed_range hs).1 hx
  have hy' := (signed_range hs).1 hy
  have hbx := range_bounds hd hx hw
  have hby := range_bounds hd hy hw
  have hP : (0 : Int) < (2 : Int) ^ (dm.width k - 1) := Int.pow_pos (by decide)
  have hmin : dm.inRange k (-(2 : Int) ^ (dm.width k - 1)) := (signed_range hs).2 (by omega)
  have hPX : (2 : Int) ^ (dm.width k - 1) ≤ 2 ^ (X - 1) := ipow_le (by omega)
  have hT := (pow_half hd).1
  rw [evi_sltu_one hX (ev_lt hX0 _ _ _), evi_sltu_one hX (ofInt_lt X y),
    ev_or (bit_lt hX _) (bit_lt hX _), bit_or, evi_xor_one hX (bit_lt hX _), bit_not]
  apply bit_congr
  rw [ev_or_zero (ev_lt hX0 _ _ _) (evi_lt hX0 _ _ _), ofInt_mod,
    ev_xor_zero (ofInt_lt X x) (ofInt_lt X _),
    evi_add_one_zero hX (by omega) (by omega),
    div_isOk hop, ofInt_eq_zero hd hy hw]
  have hinj : ofInt X x = ofInt X (-(2 : Int) ^ (dm.width k - 1)) ↔
      x = -(2 : Int) ^ (dm.width k - 1) :=
    ⟨ofInt_inj hd hx hmin hw, fun e => e ▸ rfl⟩
  rw [hinj]
  constructor
  · intro h
    have hy0 : y ≠ 0 := fun e => h (Or.inr e)
    refine ⟨hy0, ?_⟩
    rw [signed_range hs, tdiv_range hx'.1 hx'.2 hy0]
    exact fun e => h (Or.inl e)
  · rintro ⟨hy0, hr⟩
    rw [signed_range hs, tdiv_range hx'.1 hx'.2 hy0] at hr
    rintro (e | e)
    · exact hr e
    · exact hy0 e

theorem bmod_id (hX : 1 ≤ X) {z : Int} (h1 : -(2 : Int) ^ (X - 1) ≤ z) (h2 : z < (2 : Int) ^ (X - 1)) :
    z.bmod (2 ^ X) = z := by
  have hT : (2 : Int) ^ X = 2 * 2 ^ (X - 1) := by rw [← Int.pow_succ']; congr 1; omega
  have e : ((2 ^ X : Nat) : Int) = (2 : Int) ^ X := by simp
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem ev_slt (x y : Int) : ev X .slt (ofInt X x) (ofInt X y) =
    if x.bmod (2 ^ X) < y.bmod (2 ^ X) then 1 else 0 := by
  rw [ev_eq _ (ofInt_lt X x) (ofInt_lt X y)]
  simp only [AluOp.eval, sgn_ofInt_bmod]

theorem evi_slt (x imm : Int) : evi X .slt (ofInt X x) imm =
    if x.bmod (2 ^ X) < imm.bmod (2 ^ X) then 1 else 0 := by
  rw [evi_eq _ _ (ofInt_lt X x)]
  simp only [AluOp.eval, sgn_ofInt_bmod]

/-- `+`, `-` and `*` on words compute the word of the mathematical result. -/
theorem alu_exact {op : DataModel.ArithOp} (hop : op = .add ∨ op = .sub ∨ op = .mul) (k : IntKind)
    (x y : Int) :
    ev X (Select.aluOf dm op k) (ofInt X x) (ofInt X y) = ofInt X (exact op x y) := by
  rw [ev_eq _ (ofInt_lt X x) (ofInt_lt X y)]
  rcases hop with rfl | rfl | rfl
  · exact word_eq_ofInt (Nat.mod_lt _ (Nat.two_pow_pos X))
      ((cong_natMod X _).trans (by push_cast; exact (cong_ofInt X x).add (cong_ofInt X y)))
  · exact ofInt_eq_of_cong ((cong_ofInt X x).sub (cong_ofInt X y))
  · exact word_eq_ofInt (Nat.mod_lt _ (Nat.two_pow_pos X))
      ((cong_natMod X _).trans (by push_cast; exact (cong_ofInt X x).mul (cong_ofInt X y)))

/-- The mathematical result of an operator on a kind of at most half the
width of a register is in the signed range of registers. -/
theorem exact_small {op : DataModel.ArithOp} (hop : op = .add ∨ op = .sub ∨ op = .mul) {W : Nat}
    (hW : 1 ≤ W) (h2 : 2 * W ≤ X) (hX3 : 3 ≤ X) {x y : Int} (hx1 : -(2 : Int) ^ (W - 1) ≤ x)
    (hx2 : x < (2 : Int) ^ (W - 1)) (hy1 : -(2 : Int) ^ (W - 1) ≤ y) (hy2 : y < (2 : Int) ^ (W - 1)) :
    -(2 : Int) ^ (X - 2) ≤ exact op x y ∧ exact op x y ≤ (2 : Int) ^ (X - 2) := by
  have hP : (2 : Int) ^ W = 2 * 2 ^ (W - 1) := by rw [← Int.pow_succ']; congr 1; omega
  have hWX : (2 : Int) ^ W ≤ 2 ^ (X - 2) := ipow_le (by omega)
  rcases hop with rfl | rfl | rfl
  · simp only [exact]; omega
  · simp only [exact]; omega
  · simp only [exact]
    have e : ((2 ^ (W - 1) : Nat) : Int) = (2 : Int) ^ (W - 1) := by simp
    have e2 : ((2 ^ (X - 2) : Nat) : Int) = (2 : Int) ^ (X - 2) := by simp
    have hxa : x.natAbs ≤ 2 ^ (W - 1) := by omega
    have hya : y.natAbs ≤ 2 ^ (W - 1) := by omega
    have hm : (x * y).natAbs ≤ 2 ^ (W - 1) * 2 ^ (W - 1) := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul hxa hya
    have hp : 2 ^ (W - 1) * 2 ^ (W - 1) ≤ 2 ^ (X - 2) := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- The test of signed `+`, `-` and `*` of a kind of at most half a
register: the exact result equals its sign-extended low part (§6.5p5). -/
theorem ok_narrow {op : DataModel.ArithOp} {k : IntKind} {x y : Int} (hd : DMOK dm X)
    (hop : op = .add ∨ op = .sub ∨ op = .mul) (hs : dm.isSigned k = true)
    (hx : dm.inRange k x) (hy : dm.inRange k y) (h2 : 2 * dm.width k ≤ X) :
    evi X .sltu (ev X .xor (ev X (Select.aluOf dm op k) (ofInt X x) (ofInt X y))
      (ofInt X (Int.bmod ((ev X (Select.aluOf dm op k) (ofInt X x) (ofInt X y) % 2 ^ X : Nat) : Int)
        (2 ^ dm.width k)))) 1 =
      if (dm.arith op k x y).isOk then 1 else 0 := by
  have hX : 1 ≤ X := by have := hd.pos; omega
  have hX0 : 0 < X := hX
  have hwk := hd.widths k
  have hx' := (signed_range hs).1 hx
  have hy' := (signed_range hs).1 hy
  have hk : k ≠ .bool := by rintro rfl; simp [DataModel.isSigned] at hs
  have hz := exact_small hop hwk h2 (by have := hd.pos; omega) hx'.1 hx'.2 hy'.1 hy'.2
  rw [alu_exact hop, ofInt_mod]
  have hok := asm_isOk (dm := dm) (k := k) (x := x) (y := y) hop hs
  generalize exact op x y = z at hz hok ⊢
  have e : ((2 ^ X : Nat) : Int) = (2 : Int) ^ X := by simp
  have hdvd : 2 ^ dm.width k ∣ 2 ^ X := Nat.pow_dvd_pow 2 (by omega)
  have hb : Int.bmod ((ofInt X z : Nat) : Int) (2 ^ dm.width k) = dm.convert k z := by
    rw [ofInt_cast, ← e]
    have := Int.bmod_bmod_of_dvd (a := z % ((2 ^ X : Nat) : Int)) hdvd
    rw [← this, Int.emod_bmod, Int.bmod_bmod_of_dvd hdvd]
    unfold DataModel.convert
    simp only [hk, hs, ↓reduceIte]
  rw [hb, evi_sltu_one hX (ev_lt hX0 _ _ _)]
  apply bit_congr
  rw [ev_xor_zero (ofInt_lt X _) (ofInt_lt X _), ofInt_eq_iff, hok]
  have hc := dm.convert_inRange k z hwk
  constructor
  · intro h
    have hc' := (signed_range hs).1 hc
    have hPX : (2 : Int) ^ (dm.width k - 1) ≤ 2 ^ (X - 2) := ipow_le (by omega)
    have hT : (2 : Int) ^ X = 4 * 2 ^ (X - 2) := by
      rw [show (4 : Int) = 2 * 2 from rfl, Int.mul_assoc, ← Int.pow_succ', ← Int.pow_succ']
      congr 1; omega
    have := eq_of_cong_small h (by omega)
    rw [this]; exact hc
  · intro h
    rw [dm.convert_of_inRange k z hwk h]; exact Cong.refl X z

/-- The test of signed `+` of a kind as wide as a register: the wrapped sum
is below the left operand exactly when the right operand is negative
(§6.5p5). -/
theorem ok_add_full {k : IntKind} {x y : Int} (hd : DMOK dm X) (hs : dm.isSigned k = true)
    (hx : dm.inRange k x) (hy : dm.inRange k y) (hw : dm.width k = X) :
    evi X .sltu (ev X .xor (ev X .slt (ev X .add (ofInt X x) (ofInt X y)) (ofInt X x))
      (evi X .slt (ofInt X y) 0)) 1 =
      if (dm.arith .add k x y).isOk then 1 else 0 := by
  have hX : 1 ≤ X := by have := hd.pos; omega
  have hx' := (signed_range hs).1 hx
  have hy' := (signed_range hs).1 hy
  rw [hw] at hx' hy'
  have hT := (pow_half hd).1
  have hH : (0 : Int) < (2 : Int) ^ (X - 1) := Int.pow_pos (by decide)
  have e : ((2 ^ X : Nat) : Int) = (2 : Int) ^ X := by simp
  have ha : ev X .add (ofInt X x) (ofInt X y) = ofInt X (x + y) :=
    alu_exact (dm := dm) (op := .add) (Or.inl rfl) k x y
  rw [ha, ev_slt, evi_slt, bmod_id hX hx'.1 hx'.2, bmod_id hX hy'.1 hy'.2,
    bmod_id hX (z := 0) (by omega) hH, ev_xor (bit_lt hX _) (bit_lt hX _), bit_xor,
    evi_sltu_one hX (bit_lt hX _)]
  apply bit_congr
  rw [bit_eq_zero, asm_isOk (op := .add) (Or.inl rfl) hs, signed_range hs, hw]
  simp only [exact]
  rcases bmod3 (2 ^ X) ((2 : Int) ^ (X - 1)) (by omega) (x + y) (by omega) (by omega) with
    ⟨h1, h2, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩ <;> rw [h3] <;> omega

/-- The test of signed `-` of a kind as wide as a register: the wrapped
difference is below the left operand exactly when the right operand is
positive (§6.5p5). -/
theorem ok_sub_full {k : IntKind} {x y : Int} (hd : DMOK dm X) (hs : dm.isSigned k = true)
    (hx : dm.inRange k x) (hy : dm.inRange k y) (hw : dm.width k = X) :
    ev X .xor (ev X .slt (ev X .sub (ofInt X x) (ofInt X y)) (ofInt X x))
      (evi X .slt (ofInt X y) 1) =
      if (dm.arith .sub k x y).isOk then 1 else 0 := by
  have hX : 1 ≤ X := by have := hd.pos; omega
  have hx' := (signed_range hs).1 hx
  have hy' := (signed_range hs).1 hy
  rw [hw] at hx' hy'
  have hT := (pow_half hd).1
  have hH : (1 : Int) < (2 : Int) ^ (X - 1) := by
    have := ipow_le (a := 1) (b := X - 1) (by have := hd.pos; omega); omega
  have e : ((2 ^ X : Nat) : Int) = (2 : Int) ^ X := by simp
  have ha : ev X .sub (ofInt X x) (ofInt X y) = ofInt X (x - y) :=
    alu_exact (dm := dm) (op := .sub) (Or.inr (Or.inl rfl)) k x y
  rw [ha, ev_slt, evi_slt, bmod_id hX hx'.1 hx'.2, bmod_id hX hy'.1 hy'.2,
    bmod_id hX (z := 1) (by omega) hH, ev_xor (bit_lt hX _) (bit_lt hX _), bit_xor]
  apply bit_congr
  rw [asm_isOk (op := .sub) (Or.inr (Or.inl rfl)) hs, signed_range hs, hw]
  simp only [exact]
  rcases bmod3 (2 ^ X) ((2 : Int) ^ (X - 1)) (by omega) (x - y) (by omega) (by omega) with
    ⟨h1, h2, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩ <;> rw [h3] <;> omega

/-- The test of signed `*` of a kind as wide as a register: the left
operand is zero, or the wrapped product divided by it is the right operand
and the operands are not −1 and the least value (§6.5p5). -/
theorem ok_mul_full {k : IntKind} {x y : Int} (hd : DMOK dm X) (hs : dm.isSigned k = true)
    (hx : dm.inRange k x) (hy : dm.inRange k y) (hw : dm.width k = X) :
    ev X .or (evi X .sltu (ev X .or
        (ev X .xor (ev X .div (ev X .mul (ofInt X x) (ofInt X y)) (ofInt X x)) (ofInt X y))
        (evi X .sltu (ev X .or (evi X .add (ofInt X x) 1)
          (ev X .xor (ofInt X y) (2 ^ (X - 1) % 2 ^ X))) 1)) 1)
      (evi X .sltu (ofInt X x) 1) =
      if (dm.arith .mul k x y).isOk then 1 else 0 := by
  have hX : 1 ≤ X := by have := hd.pos; omega
  have hX0 : 0 < X := hX
  have hx' := (signed_range hs).1 hx
  have hy' := (signed_range hs).1 hy
  rw [hw] at hx' hy'
  have hT := (pow_half hd).1
  have hH : (0 : Int) < (2 : Int) ^ (X - 1) := Int.pow_pos (by decide)
  have e : ((2 ^ X : Nat) : Int) = (2 : Int) ^ X := by simp
  have hlt : 2 ^ (X - 1) < 2 ^ X := Nat.pow_lt_pow_right (by decide) (by omega)
  have hmin : dm.inRange k (-(2 : Int) ^ (X - 1)) := (signed_range hs).2 (by rw [hw]; omega)
  have hmw : 2 ^ (X - 1) = ofInt X (-(2 : Int) ^ (X - 1)) := by
    have h := ofInt_neg (X := X) (z := -(2 : Int) ^ (X - 1)) (by omega) (by omega)
    have e1 : ((2 ^ (X - 1) : Nat) : Int) = (2 : Int) ^ (X - 1) := by simp
    omega
  have hm : ev X .mul (ofInt X x) (ofInt X y) = ofInt X (x * y) :=
    alu_exact (dm := dm) (op := .mul) (Or.inr (Or.inr rfl)) k x y
  have h1 := evi_sltu_one hX (a := ev X .or (evi X .add (ofInt X x) 1)
    (ev X .xor (ofInt X y) (2 ^ (X - 1) % 2 ^ X))) (ev_lt hX0 _ _ _)
  rw [hm, h1, evi_sltu_one hX (ev_lt hX0 _ _ _), evi_sltu_one hX (ofInt_lt X x),
    ev_or (bit_lt hX _) (bit_lt hX _), bit_or]
  apply bit_congr
  rw [ev_or_zero (ev_lt hX0 _ _ _) (bit_lt hX _), bit_eq_zero,
    ev_xor_zero (ev_lt hX0 _ _ _) (ofInt_lt X y),
    ev_or_zero (evi_lt hX0 _ _ _) (ev_lt hX0 _ _ _), evi_add_one_zero hX (by omega) (by omega),
    Nat.mod_eq_of_lt hlt, ev_xor_zero (ofInt_lt X y) hlt, ofInt_eq_zero hd hx (by omega),
    asm_isOk (op := .mul) (Or.inr (Or.inr rfl)) hs, signed_range hs, hw]
  simp only [exact]
  have hyM : ofInt X y = 2 ^ (X - 1) ↔ y = -(2 : Int) ^ (X - 1) := by
    rw [hmw]; exact ⟨ofInt_inj hd hy hmin (by omega), fun h => h ▸ rfl⟩
  rw [hyM]
  by_cases hx0 : x = 0
  · subst hx0; simp only [Int.zero_mul, or_true, true_iff]; omega
  · have hA : ofInt X x ≠ 0 := fun h => hx0 ((ofInt_eq_zero hd hx (by omega)).1 h)
    have hq : ev X .div (ofInt X (x * y)) (ofInt X x) =
        ofInt X (((x * y).bmod (2 ^ X)).tdiv x) := by
      rw [ev_eq _ (ofInt_lt X _) (ofInt_lt X x)]
      simp only [AluOp.eval, hA, ↓reduceIte, sgn_ofInt_bmod, bmod_id hX hx'.1 hx'.2]
    rw [hq, ofInt_eq_iff, mul_range hX hx'.1 hx'.2 hy'.1 hy'.2 hx0]
    simp only [hx0, or_false]

/-- §6.5.7p3, §6.5.7p4: a left shift of a signed kind is defined when the
count is in range, the left operand is not negative and the result is
representable. -/
theorem shl_isOk {k : IntKind} {x y : Int} (hs : dm.isSigned k = true) :
    (dm.arith .shl k x y).isOk = true ↔
      ((0 ≤ y ∧ y < (dm.width k : Int)) ∧ 0 ≤ x ∧ dm.inRange k (x * 2 ^ y.toNat)) := by
  simp only [DataModel.arith, hs, ↓reduceIte]
  by_cases hc : y < 0 ∨ (dm.width k : Int) ≤ y
  · have : ¬ (0 ≤ y ∧ y < (dm.width k : Int)) := by omega
    simp [hc, this, Except.isOk, Except.toBool]
  · have hc' : 0 ≤ y ∧ y < (dm.width k : Int) := by omega
    by_cases hr : 0 ≤ x ∧ dm.inRange k (x * 2 ^ y.toNat)
    · simp [hc, hc', hr, Except.isOk, Except.toBool]
    · simp only [hc, ↓reduceIte, decide_eq_true_eq, hr, hc', true_and]
      simp [Except.isOk, Except.toBool]

/-- The test of a signed left shift: the count is in range, and the left
operand shifted right by width − 1 − count is zero (§6.5.7p3, §6.5.7p4). -/
theorem ok_shl_signed {k ky : IntKind} {x y : Int} (hd : DMOK dm X) (hs : dm.isSigned k = true)
    (hx : dm.inRange k x) (hw : dm.width k ≤ X) (hy : dm.inRange ky y) (hwy : dm.width ky ≤ X) :
    ev X .and (evi X .sltu (ofInt X y) (dm.width k))
      (evi X .sltu (ev X .srl (ofInt X x)
        (ev X .sub ((dm.width k - 1) % 2 ^ X) (ofInt X y))) 1) =
      if (dm.arith .shl k x y).isOk then 1 else 0 := by
  have hX : 1 ≤ X := by have := hd.pos; omega
  have hX0 : 0 < X := hX
  have hwk := hd.widths k
  have hx' := (signed_range hs).1 hx
  have hbx := range_bounds hd hx hw
  have hXlt : X < 2 ^ X := Nat.lt_two_pow_self
  rw [ok_count hd hw hy hwy, evi_sltu_one hX (ev_lt hX0 _ _ _),
    ev_and (bit_lt hX _) (bit_lt hX _), bit_and]
  apply bit_congr
  rw [shl_isOk hs]
  apply and_congr_right
  rintro ⟨hc0, hc1⟩
  obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
  have hcW : c < dm.width k := by omega
  rw [ofInt_natCast_lt (by omega), Nat.mod_eq_of_lt (by omega),
    ev_eq _ (show dm.width k - 1 < 2 ^ X by omega) (show c < 2 ^ X by omega)]
  have hsub : AluOp.sub.eval X (dm.width k - 1) c = dm.width k - 1 - c := by
    simp only [AluOp.eval]
    rw [show ((dm.width k - 1 : Nat) : Int) - (c : Int) = ((dm.width k - 1 - c : Nat) : Int) by omega]
    exact ofInt_natCast_lt (by omega)
  rw [hsub, ev_eq _ (ofInt_lt X x) (show dm.width k - 1 - c < 2 ^ X by omega)]
  simp only [AluOp.eval, Int.toNat_natCast]
  rw [Nat.mod_eq_of_lt (show dm.width k - 1 - c < X by omega), Nat.shiftRight_eq_div_pow,
    Nat.div_eq_zero_iff]
  have hp0 : 2 ^ (dm.width k - 1 - c) ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)
  have es : ((2 ^ (dm.width k - 1 - c) : Nat) : Int) = (2 : Int) ^ (dm.width k - 1 - c) := by simp
  have hsX : (2 : Int) ^ (dm.width k - 1 - c) ≤ 2 ^ (X - 1) := ipow_le (by omega)
  have hsplit : (2 : Int) ^ (dm.width k - 1) = 2 ^ (dm.width k - 1 - c) * 2 ^ c := by
    rw [← Int.pow_add]; congr 1; omega
  have hcp : (0 : Int) < (2 : Int) ^ c := Int.pow_pos (by decide)
  have hT := (pow_half hd).1
  by_cases hx0 : 0 ≤ x
  · have hA := ofInt_of_nonneg hx0 hbx.2
    rw [signed_range hs, hsplit]
    have hmul : x * 2 ^ c < 2 ^ (dm.width k - 1 - c) * 2 ^ c ↔ x < (2 : Int) ^ (dm.width k - 1 - c) :=
      Int.mul_lt_mul_right hcp
    have hnn : 0 ≤ x * 2 ^ c := Int.mul_nonneg hx0 (Int.le_of_lt hcp)
    have hsp : (0 : Int) < 2 ^ (dm.width k - 1 - c) * 2 ^ c := by rw [← hsplit]; exact Int.pow_pos (by decide)
    constructor
    · rintro (h | h)
      · exact absurd h hp0
      · exact ⟨hx0, by omega, hmul.2 (by omega)⟩
    · rintro ⟨-, -, h⟩
      right; have := hmul.1 h; omega
  · have hA := ofInt_neg (X := X) (z := x) (by omega) (by omega)
    constructor
    · rintro (h | h)
      · exact absurd h hp0
      · omega
    · rintro ⟨h, -⟩; omega

end Tests

/-! ## Running operations on integer registers -/

/-- The word of an integer register. -/
def Val.word : Sel.Val → Nat
  | .int n => n
  | _ => 0

/-- Whether a register holds an integer. -/
def Val.isInt : Sel.Val → Bool
  | .int _ => true
  | _ => false

section Exec

variable {c : safecc.C.Ctx Sel.Graph} {env : safecc.C.Env}

theorem exec_alu_int {X : Nat} (hx : Sel.xlen c = X) (o : AluOp) (d a b : Flat.Temp)
    (os : List Sel.Op) (r : Sel.Regs) (m : safecc.C.Mem) (ha : Val.isInt (r a) = true)
    (hb : Val.isInt (r b) = true) :
    execOps c env (.alu o d a b :: os) r m =
      execOps c env os (r.set d (.int (ev X o (Val.word (r a)) (Val.word (r b))))) m := by
  cases hra : r a with
  | int A =>
    cases hrb : r b with
    | int B =>
      rw [exec_alu _ _ _ _ _ _ _ (by rw [hra]; rfl) (by rw [hrb]; rfl), hra, hrb, aluVal_int,
        bits_int, hx]
      rfl
    | _ => rw [hrb] at hb; simp [Val.isInt] at hb
  | _ => rw [hra] at ha; simp [Val.isInt] at ha

theorem exec_alui_int {X : Nat} (hx : Sel.xlen c = X) (o : AluOp) (d a : Flat.Temp) (imm : Int)
    (os : List Sel.Op) (r : Sel.Regs) (m : safecc.C.Mem) (ha : Val.isInt (r a) = true) :
    execOps c env (.alui o d a imm :: os) r m =
      execOps c env os (r.set d (.int (evi X o (Val.word (r a)) imm))) m := by
  cases hra : r a with
  | int A =>
    rw [exec_alui _ _ _ _ _ _ _ (by rw [hra]; rfl), hra, aluVal_int, hx]
    rfl
  | _ => rw [hra] at ha; simp [Val.isInt] at ha

theorem exec_ext_int {X : Nat} (hx : Sel.xlen c = X) (d a : Flat.Temp) (w : Nat)
    (os : List Sel.Op) (r : Sel.Regs) (m : safecc.C.Mem) (ha : Val.isInt (r a) = true) :
    execOps c env (.ext d a true w :: os) r m =
      execOps c env os (r.set d (.int (ofInt X
        (Int.bmod ((Val.word (r a) % 2 ^ X : Nat) : Int) (2 ^ w))))) m := by
  cases hra : r a with
  | int A =>
    rw [exec_ext _ _ _ _ _ _ _ (by rw [hra]; rfl) (by rw [hra]; intros; nofun), hra, bits_int, hx]
    rfl
  | _ => rw [hra] at ha; simp [Val.isInt] at ha

end Exec

end safecc.Compiler.SelSim
