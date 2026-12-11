-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.SelSim

/-!
# Pass 4: words of integers

How the word `ofInt X x` of an integer `x` relates to `x` and to the
conversions of §6.3.1.2 and §6.3.1.3, for kinds that fit a register.
-/

namespace safecc.Compiler.SelSim

open safecc.C (IntKind DataModel)
open Sel (ofInt)

theorem ofInt_cast (X : Nat) (z : Int) : ((ofInt X z : Nat) : Int) = z % (2 : Int) ^ X := by
  unfold ofInt
  have hp : (0 : Int) < 2 ^ X := Int.pow_pos (by decide)
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem ofInt_lt (X : Nat) (z : Int) : ofInt X z < 2 ^ X := by
  have h1 := ofInt_cast X z
  have hp : (0 : Int) < 2 ^ X := Int.pow_pos (by decide)
  have h2 := Int.emod_lt_of_pos z hp
  have : ((ofInt X z : Nat) : Int) < ((2 ^ X : Nat) : Int) := by
    rw [Int.natCast_pow]; push_cast; omega
  exact_mod_cast this

theorem ofInt_ofNat {X n : Nat} (h : n < 2 ^ X) : ofInt X n = n := by
  unfold ofInt
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast h)]
  rfl

theorem ofInt_ofInt (X : Nat) (z : Int) : ofInt X (ofInt X z) = ofInt X z :=
  ofInt_ofNat (ofInt_lt X z)

theorem two_pow_dvd {w X : Nat} (h : w ≤ X) : (2 : Int) ^ w ∣ (2 : Int) ^ X :=
  ⟨2 ^ (X - w), by rw [← Int.pow_add]; congr 1; omega⟩

/-- Reducing to the register width first does not change a conversion to a
kind that fits a register. -/
theorem convert_ofInt {dm : DataModel} {X : Nat} {k : IntKind} (x : Int) (hk : k ≠ .bool)
    (hw : dm.width k ≤ X) : dm.convert k (ofInt X x) = dm.convert k x := by
  unfold DataModel.convert
  simp only [hk, ↓reduceIte, ofInt_cast]
  split
  · rw [← Int.emod_bmod, Int.natCast_pow, Int.cast_ofNat_Int,
      Int.emod_emod_of_dvd _ (two_pow_dvd hw), ← Int.cast_ofNat_Int, ← Int.natCast_pow,
      Int.emod_bmod]
  · exact Int.emod_emod_of_dvd _ (two_pow_dvd hw)

theorem convert_convert {dm : DataModel} {k : IntKind} (x : Int) (hw : 0 < dm.width k) :
    dm.convert k (dm.convert k x) = dm.convert k x :=
  dm.convert_of_inRange k _ hw (dm.convert_inRange k x hw)

/-- The word of an integer in range of a kind that fits a register stands
for it: converting it back gives the integer. -/
theorem convert_ofInt_eq {dm : DataModel} {X : Nat} {k : IntKind} {x : Int}
    (hd : DMOK dm X) (hr : dm.inRange k x) (hw : dm.width k ≤ X) :
    dm.convert k (ofInt X x) = x := by
  by_cases hk : k = .bool
  · subst hk
    have hX := hd.pos
    unfold DataModel.inRange DataModel.minValue DataModel.maxValue at hr
    simp [DataModel.isSigned, DataModel.width] at hr
    have h2 : (2 : Nat) ^ 1 ≤ 2 ^ X := Nat.pow_le_pow_right (by decide) (by omega)
    have hn : x.toNat < 2 ^ X := by omega
    have : ofInt X x = x.toNat := by
      have := ofInt_ofNat hn; rw [← this]; congr 1; omega
    rw [this]; unfold DataModel.convert; simp; omega
  · rw [convert_ofInt x hk hw]; exact dm.convert_of_inRange k x (hd.widths k) hr

/-- Two integers in range of a kind are at most `2^width - 1` apart. -/
theorem range_span {dm : DataModel} {k : IntKind} {a b : Int} (hw : 0 < dm.width k)
    (ha : dm.inRange k a) (hb : dm.inRange k b) : (a - b).natAbs < 2 ^ dm.width k := by
  unfold DataModel.inRange DataModel.minValue DataModel.maxValue at ha hb
  have e : (2 : Int) ^ dm.width k = 2 * 2 ^ (dm.width k - 1) := by
    rw [← Int.pow_succ']; congr 1; omega
  have : ((a - b).natAbs : Int) < ((2 ^ dm.width k : Nat) : Int) := by
    rw [Int.natCast_pow]; push_cast
    by_cases hs : dm.isSigned k <;> simp only [hs] at ha hb <;> simp at ha hb <;> omega
  exact_mod_cast this

/-- Integers of one kind that fits a register have distinct words. -/
theorem ofInt_inj {dm : DataModel} {X : Nat} {k : IntKind} {a b : Int} (hd : DMOK dm X)
    (ha : dm.inRange k a) (hb : dm.inRange k b) (hw : dm.width k ≤ X)
    (h : ofInt X a = ofInt X b) : a = b := by
  have h1 : a % (2 : Int) ^ X = b % (2 : Int) ^ X := by
    rw [← ofInt_cast, ← ofInt_cast, h]
  have hd' : (2 : Int) ^ X ∣ a - b :=
    Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h1, Int.sub_self, Int.zero_emod])
  have hs := range_span (hd.widths k) ha hb
  have hle : 2 ^ dm.width k ≤ 2 ^ X := Nat.pow_le_pow_right (by decide) hw
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd' (by
    rw [Int.natAbs_pow]; simp; omega)
  omega

/-- The word of an integer in range is zero exactly when the integer is. -/
theorem ofInt_eq_zero {dm : DataModel} {X : Nat} {k : IntKind} {x : Int} (hd : DMOK dm X)
    (hr : dm.inRange k x) (hw : dm.width k ≤ X) : ofInt X x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : dm.inRange k 0 := by
      unfold DataModel.inRange DataModel.minValue DataModel.maxValue
      have : (0 : Int) < 2 ^ dm.width k := Int.pow_pos (by decide)
      have : (0 : Int) < 2 ^ (dm.width k - 1) := Int.pow_pos (by decide)
      split <;> omega
    exact ofInt_inj hd hr h0 hw (by rw [h]; rfl)
  · rintro rfl; rfl


/-- A conversion of an integer that fits a register to any kind that does:
the word gives the same result. -/
theorem convert_ofInt_of {dm : DataModel} {X : Nat} {k k' : IntKind} {x : Int} (hd : DMOK dm X)
    (hr : dm.inRange k' x) (hw' : dm.width k' ≤ X) (hw : dm.width k ≤ X) :
    dm.convert k (ofInt X x) = dm.convert k x := by
  by_cases hk : k = .bool
  · subst hk
    have := ofInt_eq_zero hd hr hw'
    unfold DataModel.convert
    simp only [↓reduceIte]
    by_cases h0 : x = 0
    · simp [h0, ofInt]
    · have : ¬ ofInt X x = 0 := fun h => h0 (this.1 h)
      simp [h0, this]
  · exact convert_ofInt x hk hw

/-! ## Congruence modulo `2^X` -/

theorem ipow_le {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ (2 : Int) ^ b := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) h
  exact_mod_cast this


/-- `a` and `b` agree modulo `2^X`: they have the same word. -/
def Cong (X : Nat) (a b : Int) : Prop := a % (2 : Int) ^ X = b % (2 : Int) ^ X

theorem Cong.refl (X : Nat) (a : Int) : Cong X a a := rfl

theorem Cong.symm {X : Nat} {a b : Int} (h : Cong X a b) : Cong X b a := Eq.symm h

theorem Cong.trans {X : Nat} {a b c : Int} (h1 : Cong X a b) (h2 : Cong X b c) : Cong X a c :=
  Eq.trans h1 h2

theorem Cong.add {X : Nat} {a b c d : Int} (h1 : Cong X a b) (h2 : Cong X c d) :
    Cong X (a + c) (b + d) := by
  unfold Cong at *; rw [Int.add_emod, h1, h2, ← Int.add_emod]

theorem Cong.sub {X : Nat} {a b c d : Int} (h1 : Cong X a b) (h2 : Cong X c d) :
    Cong X (a - c) (b - d) := by
  unfold Cong at *; rw [Int.sub_emod, h1, h2, ← Int.sub_emod]

theorem Cong.mul {X : Nat} {a b c d : Int} (h1 : Cong X a b) (h2 : Cong X c d) :
    Cong X (a * c) (b * d) := by
  unfold Cong at *; rw [Int.mul_emod, h1, h2, ← Int.mul_emod]

theorem Cong.neg {X : Nat} {a b : Int} (h : Cong X a b) : Cong X (-a) (-b) := by
  have := (Cong.refl X 0).sub h; simpa using this

theorem cong_emod (X : Nat) (a : Int) : Cong X (a % (2 : Int) ^ X) a := by
  unfold Cong; exact Int.emod_emod_of_dvd _ (Int.dvd_refl _)

theorem cong_ofInt (X : Nat) (z : Int) : Cong X (ofInt X z) z := by
  rw [ofInt_cast]; exact cong_emod X z

theorem cong_natMod (X n : Nat) : Cong X ((n % 2 ^ X : Nat) : Int) n := by
  have : ((n % 2 ^ X : Nat) : Int) = (n : Int) % (2 : Int) ^ X := by
    rw [Int.natCast_emod, Int.natCast_pow]; rfl
  rw [this]; exact cong_emod X n

theorem ofInt_eq_of_cong {X : Nat} {a b : Int} (h : Cong X a b) : ofInt X a = ofInt X b := by
  unfold ofInt; unfold Cong at h; rw [h]

/-- A word is the word of every integer it agrees with. -/
theorem word_eq_ofInt {X n : Nat} {z : Int} (hn : n < 2 ^ X) (h : Cong X n z) : n = ofInt X z := by
  rw [← ofInt_eq_of_cong h, ofInt_ofNat hn]

theorem ofInt_mod (X : Nat) (z : Int) : ofInt X z % 2 ^ X = ofInt X z :=
  Nat.mod_eq_of_lt (ofInt_lt X z)

theorem convert_cong {dm : DataModel} {X : Nat} {k : IntKind} {a b : Int} (hk : k ≠ .bool)
    (hw : dm.width k ≤ X) (h : Cong X a b) : dm.convert k a = dm.convert k b := by
  rw [← convert_ofInt a hk hw, ← convert_ofInt b hk hw, ofInt_eq_of_cong h]

theorem pow_ge (X : Nat) (h : 8 ≤ X) : 256 ≤ 2 ^ X := by
  have : 2 ^ 8 ≤ 2 ^ X := Nat.pow_le_pow_right (by decide) h
  simpa using this

theorem int_pow_ge (X : Nat) (h : 8 ≤ X) : (256 : Int) ≤ (2 : Int) ^ X := by
  have := pow_ge X h
  have e : ((2 ^ X : Nat) : Int) = (2 : Int) ^ X := by simp
  omega

/-- Integers that agree modulo `2^X` and are small are equal. -/
theorem eq_of_cong_small {X : Nat} {a b : Int} (h : Cong X a b)
    (ha : -(2 : Int) ^ X < a - b ∧ a - b < (2 : Int) ^ X) : a = b := by
  have hd : (2 : Int) ^ X ∣ a - b :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h)
  have hp : (0 : Int) < (2 : Int) ^ X := Int.pow_pos (by decide)
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    have e : ((2 : Int) ^ X).natAbs = 2 ^ X := by rw [Int.natAbs_pow]; rfl
    rw [e]; omega)
  omega

/-- Small integers that agree modulo `2^X` are both zero or both not. -/
theorem cong_zero_iff {X : Nat} {a b : Int} (h : Cong X a b)
    (ha : -(2 : Int) ^ X < a ∧ a < (2 : Int) ^ X) (hb : -(2 : Int) ^ X < b ∧ b < (2 : Int) ^ X) :
    a = 0 ↔ b = 0 := by
  have hp : (0 : Int) < (2 : Int) ^ X := Int.pow_pos (by decide)
  constructor
  · intro h0; subst h0
    exact (eq_of_cong_small h.symm (by omega)).trans rfl
  · intro h0; subst h0
    exact eq_of_cong_small h (by omega)

/-- The conversion to a kind that fits of integers that agree modulo `2^X`;
for `_Bool`, they must be small. -/
theorem convert_cong_any {dm : DataModel} {X : Nat} {k : IntKind} {a b : Int}
    (hw : dm.width k ≤ X) (h : Cong X a b)
    (hs : k = .bool → (-(2 : Int) ^ X < a ∧ a < (2 : Int) ^ X) ∧
      (-(2 : Int) ^ X < b ∧ b < (2 : Int) ^ X)) :
    dm.convert k a = dm.convert k b := by
  by_cases hk : k = .bool
  · subst hk
    have := cong_zero_iff h (hs rfl).1 (hs rfl).2
    unfold DataModel.convert
    simp only [↓reduceIte]
    by_cases h0 : a = 0
    · simp [h0, this.1 h0]
    · have : ¬ b = 0 := fun h' => h0 (this.2 h')
      simp [h0, this]
  · exact convert_cong hk hw h

/-- The signed reading of the word of an integer in range of a signed kind
that fits. -/
theorem sgn_ofInt {dm : DataModel} {X : Nat} {k : IntKind} {x : Int} (hd : DMOK dm X)
    (hs : dm.isSigned k = true) (hr : dm.inRange k x) (hw : dm.width k ≤ X) :
    Sel.sgn X (ofInt X x) = x := by
  unfold Sel.sgn
  rw [ofInt_cast]
  have e : ((2 ^ X : Nat) : Int) = (2 : Int) ^ X := by simp
  rw [← e, Int.emod_bmod]
  have hwp := hd.widths k
  unfold DataModel.inRange DataModel.minValue DataModel.maxValue at hr
  simp only [hs, ↓reduceIte] at hr
  have h1 : (2 : Int) ^ (dm.width k - 1) ≤ 2 ^ (X - 1) := ipow_le (by omega)
  have h2 : (2 : Int) ^ X = 2 * 2 ^ (X - 1) := by
    rw [← Int.pow_succ']; congr 1; have := hd.pos; omega
  apply Int.bmod_eq_of_le
  · rw [e]; omega
  · rw [e]; omega

/-- The word of an integer in range of an unsigned kind that fits is the
integer. -/
theorem ofInt_unsigned {dm : DataModel} {X : Nat} {k : IntKind} {x : Int}
    (hs : dm.isSigned k = false) (hr : dm.inRange k x) (hw : dm.width k ≤ X) :
    (ofInt X x : Int) = x := by
  unfold DataModel.inRange DataModel.minValue DataModel.maxValue at hr
  simp only [hs, Bool.false_eq_true, ↓reduceIte] at hr
  have h1 : (2 : Int) ^ dm.width k ≤ 2 ^ X := ipow_le hw
  rw [ofInt_cast, Int.emod_eq_of_lt (by omega) (by omega)]

/-- The signed range of a kind lies within that of `X` bits. -/
theorem range_bounds {dm : DataModel} {X : Nat} {k : IntKind} {x : Int} (hd : DMOK dm X)
    (hr : dm.inRange k x) (hw : dm.width k ≤ X) :
    -(2 : Int) ^ (X - 1) ≤ x ∧ x < (2 : Int) ^ X := by
  have hwp := hd.widths k
  unfold DataModel.inRange DataModel.minValue DataModel.maxValue at hr
  have h1 : (2 : Int) ^ (dm.width k - 1) ≤ 2 ^ (X - 1) := ipow_le (by omega)
  have h3 : (2 : Int) ^ dm.width k ≤ 2 ^ X := ipow_le hw
  have h2 : (2 : Int) ^ X = 2 * 2 ^ (X - 1) := by
    rw [← Int.pow_succ']; congr 1; have := hd.pos; omega
  split at hr <;> omega

theorem wrapOrOverflow_convert {dm : DataModel} {k : IntKind} {r z : Int} (hw : 0 < dm.width k)
    (h : dm.wrapOrOverflow k r = .ok z) : z = dm.convert k r := by
  unfold DataModel.wrapOrOverflow at h
  split at h
  · split at h
    · cases h; rename_i hr
      exact (dm.convert_of_inRange k _ hw (of_decide_eq_true hr)).symm
    · cases h
  · cases h; rfl

/-- Converting to a kind of width `X` keeps the word. -/
theorem cong_convert {dm : DataModel} {X : Nat} {k : IntKind} (z : Int) (hk : k ≠ .bool)
    (hw : dm.width k = X) : Cong X (dm.convert k z) z := by
  unfold Cong DataModel.convert
  simp only [hk, ↓reduceIte]
  subst hw
  split
  · have e : ((2 ^ dm.width k : Nat) : Int) = (2 : Int) ^ dm.width k := by simp
    rw [← e, Int.bmod_emod]
  · exact Int.emod_emod_of_dvd _ (Int.dvd_refl _)

theorem ofInt_one {X : Nat} (h : 1 ≤ X) : ofInt X 1 = 1 :=
  ofInt_ofNat (n := 1) (Nat.one_lt_two_pow (by omega))

theorem ofInt_zero (X : Nat) : ofInt X 0 = 0 := rfl

theorem ofInt_neg_one (X : Nat) : ofInt X (-1) = 2 ^ X - 1 := by
  have hp : 0 < 2 ^ X := Nat.pow_pos (by decide)
  apply Int.ofNat_inj.mp
  rw [ofInt_cast]
  have e : ((2 ^ X - 1 : Nat) : Int) = (2 : Int) ^ X - 1 := by
    rw [Int.natCast_sub (by omega)]; simp
  rw [e]
  have : (-1 : Int) = (2 : Int) ^ X - 1 + (-1) * (2 : Int) ^ X := by
    rw [Int.neg_one_mul]; omega
  rw [this, Int.add_mul_emod_self_right]
  apply Int.emod_eq_of_lt
  · have : ((1 : Nat) : Int) ≤ ((2 ^ X : Nat) : Int) := by exact_mod_cast hp
    simp at this; omega
  · omega

theorem ofInt_ofNat' (X n : Nat) : ofInt X (n : Int) = n % 2 ^ X := by
  apply Int.ofNat_inj.mp
  rw [ofInt_cast, Int.natCast_emod, Int.natCast_pow]; rfl

/-! ## Words of operations -/

theorem nat_xor_eq_zero {a b : Nat} : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have : a ^^^ (a ^^^ b) = a := by rw [h, Nat.xor_zero]
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
    exact this.symm
  · rintro rfl; exact Nat.xor_self a

theorem xor_ones {X n : Nat} (h : n < 2 ^ X) : n ^^^ (2 ^ X - 1) = 2 ^ X - 1 - n := by
  have e1 : (BitVec.ofNat X n).toNat = n := by simp [Nat.mod_eq_of_lt h]
  have e2 : (BitVec.allOnes X).toNat = 2 ^ X - 1 := BitVec.toNat_allOnes
  have := congrArg BitVec.toNat (BitVec.xor_allOnes (x := BitVec.ofNat X n))
  rw [BitVec.toNat_xor, BitVec.toNat_not, e1, e2] at this
  exact this

/-- `sgn` and the signed `X`-bit comparison of words of a signed kind, and
the unsigned one of words of an unsigned kind, compare the integers. -/
theorem lt_word {dm : DataModel} {X : Nat} {k : IntKind} {x y : Int} (hd : DMOK dm X)
    (hx : dm.inRange k x) (hy : dm.inRange k y) (hw : dm.width k ≤ X) :
    (if dm.isSigned k then Sel.AluOp.slt else Sel.AluOp.sltu).eval X (ofInt X x) (ofInt X y) =
      if x < y then 1 else 0 := by
  cases hs : dm.isSigned k
  · simp only [Bool.false_eq_true, ↓reduceIte, Sel.AluOp.eval]
    have h1 := ofInt_unsigned hs hx hw
    have h2 := ofInt_unsigned hs hy hw
    by_cases hxy : x < y
    · have : ofInt X x < ofInt X y := by omega
      simp [this, hxy]
    · have : ¬ ofInt X x < ofInt X y := by omega
      simp [this, hxy]
  · simp only [↓reduceIte, Sel.AluOp.eval, sgn_ofInt hd hs hx hw, sgn_ofInt hd hs hy hw]

/-- A shift count in range of the kind's width is in range of the kind. -/
theorem shift_count_inRange {dm : DataModel} {k : IntKind} {y : Int} (hw : 0 < dm.width k)
    (h0 : 0 ≤ y) (h1 : y < dm.width k) : dm.inRange k y := by
  unfold DataModel.inRange DataModel.minValue DataModel.maxValue
  have hl : dm.width k - 1 < 2 ^ (dm.width k - 1) := Nat.lt_two_pow_self
  have hl' : ((dm.width k - 1 : Nat) : Int) < (2 : Int) ^ (dm.width k - 1) := by
    have := Int.ofNat_lt.mpr hl; simpa using this
  have hm : (2 : Int) ^ dm.width k = 2 * 2 ^ (dm.width k - 1) := by
    rw [← Int.pow_succ']; congr 1; omega
  split <;> omega

theorem ofBits_toBits {dm : DataModel} {k : IntKind} {x : Int} (hw : 0 < dm.width k)
    (hr : dm.inRange k x) : dm.ofBits k (dm.toBits k x) = x := by
  have hc := dm.convert_of_inRange k x hw hr
  unfold DataModel.ofBits DataModel.toBits
  split
  · rename_i hs
    have hb : k ≠ .bool := by rintro rfl; simp [DataModel.isSigned] at hs
    rw [BitVec.toInt_ofInt]
    unfold DataModel.convert at hc
    simp only [hb, hs, ↓reduceIte] at hc
    exact hc
  · rw [BitVec.toNat_ofInt]
    unfold DataModel.inRange DataModel.minValue DataModel.maxValue at hr
    rename_i hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hr
    have e : (((2 ^ dm.width k : Nat)) : Int) = (2 : Int) ^ dm.width k := by simp
    rw [e, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_of_nonneg (by omega)]

/-- The word of `ofBits`: the bits, sign- or zero-extended to `X`. -/
theorem word_ofBits {dm : DataModel} {X : Nat} {k : IntKind} (b : BitVec (dm.width k)) :
    ofInt X (dm.ofBits k b) =
      (if dm.isSigned k then b.signExtend X else b.setWidth X).toNat := by
  unfold DataModel.ofBits
  split
  · show ofInt X b.toInt = (BitVec.ofInt X b.toInt).toNat
    rw [BitVec.toNat_ofInt]; unfold ofInt; simp
  · rw [BitVec.toNat_setWidth, ofInt_ofNat']

theorem word_bits {dm : DataModel} {X : Nat} {k : IntKind} {x : Int} (hw : 0 < dm.width k)
    (hr : dm.inRange k x) :
    ofInt X x = (if dm.isSigned k then (dm.toBits k x).signExtend X
      else (dm.toBits k x).setWidth X).toNat := by
  conv => lhs; rw [← ofBits_toBits hw hr]
  exact word_ofBits _

theorem word_and {dm : DataModel} {X : Nat} {k : IntKind} {x y : Int} (hw : 0 < dm.width k)
    (hx : dm.inRange k x) (hy : dm.inRange k y) :
    ofInt X (dm.ofBits k (dm.toBits k x &&& dm.toBits k y)) = ofInt X x &&& ofInt X y := by
  rw [word_ofBits, word_bits hw hx, word_bits hw hy]
  split <;> simp [BitVec.signExtend_and, BitVec.setWidth_and]

theorem word_or {dm : DataModel} {X : Nat} {k : IntKind} {x y : Int} (hw : 0 < dm.width k)
    (hx : dm.inRange k x) (hy : dm.inRange k y) :
    ofInt X (dm.ofBits k (dm.toBits k x ||| dm.toBits k y)) = ofInt X x ||| ofInt X y := by
  rw [word_ofBits, word_bits hw hx, word_bits hw hy]
  split <;> simp [BitVec.signExtend_or, BitVec.setWidth_or]

theorem word_xor {dm : DataModel} {X : Nat} {k : IntKind} {x y : Int} (hw : 0 < dm.width k)
    (hx : dm.inRange k x) (hy : dm.inRange k y) :
    ofInt X (dm.ofBits k (dm.toBits k x ^^^ dm.toBits k y)) = ofInt X x ^^^ ofInt X y := by
  rw [word_ofBits, word_bits hw hx, word_bits hw hy]
  split <;> simp [BitVec.signExtend_xor, BitVec.setWidth_xor]

/-- `ofBits` is the conversion of the bits' value. -/
theorem ofBits_eq_convert {dm : DataModel} {k : IntKind} (b : BitVec (dm.width k)) :
    dm.ofBits k b = dm.convert k b.toNat := by
  unfold DataModel.ofBits DataModel.convert
  have hb := b.isLt
  split
  · rename_i hs
    have hk : k ≠ .bool := by rintro rfl; simp [DataModel.isSigned] at hs
    simp only [hk, ↓reduceIte, BitVec.toInt_eq_toNat_bmod]
  · rename_i hs
    split
    · rename_i hk; subst hk
      have : b.toNat < 2 := by simpa [DataModel.width] using hb
      split <;> omega
    · have : ((b.toNat : Nat) : Int) < ((2 ^ dm.width k : Nat) : Int) := Int.ofNat_lt.mpr hb
      rw [Int.emod_eq_of_lt (by omega) (by simpa using this)]

/-- Bitwise complement (§6.5.3.3p4) of a kind other than `_Bool`: `-1 - x`,
converted. -/
theorem bnot_eq {dm : DataModel} {k : IntKind} (x : Int) (hk : k ≠ .bool) :
    dm.bnot k x = dm.convert k (-1 - x) := by
  unfold DataModel.bnot DataModel.toBits
  rw [ofBits_eq_convert]
  apply convert_cong hk (Nat.le_refl _)
  unfold Cong
  rw [BitVec.toNat_not, BitVec.toNat_ofInt]
  have hp : (0 : Int) < (2 : Int) ^ dm.width k := Int.pow_pos (by decide)
  have e : (((2 ^ dm.width k : Nat)) : Int) = (2 : Int) ^ dm.width k := by simp
  have hn := Int.emod_nonneg x (b := (2 : Int) ^ dm.width k) (by omega)
  have hl := Int.emod_lt_of_pos x hp
  rw [e]
  have h1 : ((2 ^ dm.width k - 1 - (x % (2 : Int) ^ dm.width k).toNat : Nat) : Int) =
      (2 : Int) ^ dm.width k - 1 - x % (2 : Int) ^ dm.width k := by
    have : ((x % (2 : Int) ^ dm.width k).toNat : Int) = x % (2 : Int) ^ dm.width k :=
      Int.toNat_of_nonneg hn
    have h2 : (x % (2 : Int) ^ dm.width k).toNat + 1 ≤ 2 ^ dm.width k := by
      have : ((x % (2 : Int) ^ dm.width k).toNat : Int) + 1 ≤ ((2 ^ dm.width k : Nat) : Int) := by
        rw [this, e]; omega
      exact_mod_cast this
    rw [Int.natCast_sub (by omega), Int.natCast_sub (by omega), this, e]; rfl
  rw [h1]
  have := (Cong.refl (dm.width k) ((2 : Int) ^ dm.width k)).sub (Cong.refl _ 1) |>.sub
    (cong_emod (dm.width k) x)
  refine this.trans ?_
  unfold Cong
  rw [show (2 : Int) ^ dm.width k - 1 - x = -1 - x + 1 * (2 : Int) ^ dm.width k by omega,
    Int.add_mul_emod_self_right]

/-- Operations map words to words. -/
theorem AluOp.eval_lt {X a b : Nat} (o : Sel.AluOp) (hX : 0 < X) (ha : a < 2 ^ X)
    (hb : b < 2 ^ X) : o.eval X a b < 2 ^ X := by
  have hp : 0 < 2 ^ X := Nat.two_pow_pos X
  have h1 : 1 < 2 ^ X := Nat.one_lt_two_pow (by omega)
  cases o <;> simp only [Sel.AluOp.eval]
  · exact Nat.mod_lt _ hp
  · exact ofInt_lt _ _
  · exact Nat.mod_lt _ hp
  · split
    · omega
    · exact ofInt_lt _ _
  · split
    · omega
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
  · split
    · exact ha
    · exact ofInt_lt _ _
  · split
    · exact ha
    · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha
  · exact Nat.mod_lt _ hp
  · rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
  · exact ofInt_lt _ _
  · split <;> omega
  · split <;> omega
  · exact Nat.and_lt_two_pow _ hb
  · exact Nat.or_lt_two_pow ha hb
  · exact Nat.xor_lt_two_pow ha hb

theorem bool_range {dm : DataModel} {x : Int} (h : dm.inRange .bool x) : 0 ≤ x ∧ x ≤ 1 := by
  unfold DataModel.inRange DataModel.minValue DataModel.maxValue at h
  simp [DataModel.isSigned, DataModel.width] at h
  omega

/-- The word of a non-negative integer that fits. -/
theorem ofInt_of_nonneg {X : Nat} {z : Int} (h0 : 0 ≤ z) (h : z < (2 : Int) ^ X) :
    (ofInt X z : Int) = z := by
  rw [ofInt_cast, Int.emod_eq_of_lt h0 h]

theorem ofInt_natCast_lt {X n : Nat} (h : n < 2 ^ X) : ofInt X (n : Int) = n := by
  rw [ofInt_ofNat', Nat.mod_eq_of_lt h]

/-- The word of the result of an arithmetic operator of kind `k` (§6.5.5,
§6.5.6, §6.5.7, §6.5.10–§6.5.12) is what its operation computes, wrapped
when `Select.needsWrap` says so. The right operand of a shift may have
another kind. -/
theorem arith_word {dm : DataModel} {X : Nat} {op : DataModel.ArithOp} {k ky : IntKind}
    {x y z : Int} (hd : DMOK dm X) (hx : dm.inRange k x) (hw : dm.width k ≤ X)
    (hy : dm.inRange ky y) (hwy : dm.width ky ≤ X) (hky : op.isShift = false → ky = k)
    (h : dm.arith op k x y = .ok z) :
    (Select.aluOf dm op k).eval X (ofInt X x) (ofInt X y) < 2 ^ X ∧
      ofInt X z = (if Select.needsWrap op then
        ofInt X (dm.convert k ((Select.aluOf dm op k).eval X (ofInt X x) (ofInt X y)))
      else (Select.aluOf dm op k).eval X (ofInt X x) (ofInt X y)) := by
  have hX := hd.pos
  have hwk := hd.widths k
  have h256 := int_pow_ge X hX
  have hp : (0 : Int) < (2 : Int) ^ X := by omega
  refine ⟨AluOp.eval_lt _ (by omega) (ofInt_lt X x) (ofInt_lt X y), ?_⟩
  have hbx := range_bounds hd hx hw
  have hby := range_bounds hd hy hwy
  have hW : ∀ n : Nat, n < 2 ^ X → -(2 : Int) ^ X < n ∧ (n : Int) < (2 : Int) ^ X := by
    intro n hn
    have : ((n : Nat) : Int) < ((2 ^ X : Nat) : Int) := Int.ofNat_lt.mpr hn
    simp at this; omega
  cases op with
  | add | sub | mul =>
    have hk : ky = k := hky rfl
    subst hk
    simp only [Select.needsWrap, ↓reduceIte, Select.aluOf, DataModel.arith] at h ⊢
    rw [wrapOrOverflow_convert hwk h]
    congr 1
    apply Eq.symm
    apply convert_cong_any hw
    · simp only [Sel.AluOp.eval]
      first
        | exact (cong_natMod X _).trans (by push_cast; exact (cong_ofInt X x).add (cong_ofInt X y))
        | exact (cong_ofInt X _).trans ((cong_ofInt X x).sub (cong_ofInt X y))
        | exact (cong_natMod X _).trans (by push_cast; exact (cong_ofInt X x).mul (cong_ofInt X y))
    · intro hb; subst hb
      have := bool_range hx; have := bool_range hy
      refine ⟨hW _ (AluOp.eval_lt _ (by omega) (ofInt_lt X x) (ofInt_lt X y)), ?_⟩
      first
        | (constructor <;> omega)
        | (rcases bool_range hx with ⟨h1, h2⟩; rcases bool_range hy with ⟨h3, h4⟩
           have : 0 ≤ x * y ∧ x * y ≤ 1 := by
             constructor
             · exact Int.mul_nonneg h1 h3
             · rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> simp <;> omega
           constructor <;> omega)
  | shl =>
    simp only [Select.needsWrap, ↓reduceIte, Select.aluOf, DataModel.arith] at h ⊢
    split at h
    · cases h
    · rename_i hc
      have hz : z = dm.convert k (x * 2 ^ y.toNat) := by
        split at h
        · split at h
          · cases h; rename_i hr
            exact (dm.convert_of_inRange k _ hwk (of_decide_eq_true hr.2)).symm
          · cases h
        · cases h; rfl
      rw [hz]
      congr 1
      have hy0 : 0 ≤ y := by omega
      have hyX : y.toNat < X := by omega
      have hyw : (y.toNat : Int) = y := Int.toNat_of_nonneg hy0
      have hoy : ofInt X y = y.toNat := by
        have := ofInt_natCast_lt (X := X) (n := y.toNat)
          (Nat.lt_of_lt_of_le hyX (Nat.le_of_lt Nat.lt_two_pow_self))
        rw [hyw] at this; exact this
      simp only [Sel.AluOp.eval, hoy, Nat.mod_eq_of_lt hyX, Nat.shiftLeft_eq]
      apply Eq.symm
      apply convert_cong_any hw
      · refine (cong_natMod X _).trans ?_
        push_cast
        exact (cong_ofInt X x).mul (Cong.refl _ _)
      · intro hb; subst hb
        have := bool_range hx
        have hy1 : y.toNat = 0 := by simp [DataModel.width] at hc; omega
        refine ⟨hW _ (Nat.mod_lt _ (Nat.two_pow_pos X)), ?_⟩
        rw [hy1]; simp; omega
  | div | rem =>
    have hk : ky = k := hky rfl
    subst hk
    simp only [Select.needsWrap, Bool.false_eq_true, ↓reduceIte, Select.aluOf, DataModel.arith]
      at h ⊢
    split at h
    · cases h
    · rename_i hy0
      split at h
      · cases h
        have hoy : ofInt X y ≠ 0 := fun h0 => hy0 ((ofInt_eq_zero hd hy hw).1 h0)
        cases hs : dm.isSigned ky
        · have ex := ofInt_unsigned hs hx hw
          have ey := ofInt_unsigned hs hy hw
          simp only [Bool.false_eq_true, ↓reduceIte, Sel.AluOp.eval, hoy]
          first
            | (have e : x.tdiv y = ((ofInt X x / ofInt X y : Nat) : Int) := by
                 rw [Int.natCast_ediv, ex, ey, Int.tdiv_eq_ediv_of_nonneg (by omega)]
               rw [e]
               exact ofInt_natCast_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (ofInt_lt X x)))
            | (have e : x.tmod y = ((ofInt X x % ofInt X y : Nat) : Int) := by
                 rw [Int.natCast_emod, ex, ey, Int.tmod_eq_emod_of_nonneg (by omega)]
               rw [e]
               exact ofInt_natCast_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (ofInt_lt X x)))
        · simp only [↓reduceIte, Sel.AluOp.eval, hoy, sgn_ofInt hd hs hx hw, sgn_ofInt hd hs hy hw]
      · cases h
  | shr =>
    simp only [Select.needsWrap, Bool.false_eq_true, ↓reduceIte, Select.aluOf, DataModel.arith]
      at h ⊢
    split at h
    · cases h
    · cases h
      have hy0 : 0 ≤ y := by omega
      have hyX : y.toNat < X := by omega
      have hyw : (y.toNat : Int) = y := Int.toNat_of_nonneg hy0
      have hoy : ofInt X y = y.toNat := by
        have := ofInt_natCast_lt (X := X) (n := y.toNat)
          (Nat.lt_of_lt_of_le hyX (Nat.le_of_lt Nat.lt_two_pow_self))
        rw [hyw] at this; exact this
      cases hs : dm.isSigned k
      · have ex := ofInt_unsigned hs hx hw
        simp only [Bool.false_eq_true, ↓reduceIte, Sel.AluOp.eval, hoy, Nat.mod_eq_of_lt hyX,
          Nat.shiftRight_eq_div_pow]
        have e : x / (2 : Int) ^ y.toNat = ((ofInt X x / 2 ^ y.toNat : Nat) : Int) := by
          rw [Int.natCast_ediv, ex]; simp
        rw [e]
        exact ofInt_natCast_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (ofInt_lt X x))
      · simp only [↓reduceIte, Sel.AluOp.eval, hoy, Nat.mod_eq_of_lt hyX, sgn_ofInt hd hs hx hw,
          Int.shiftRight_eq_div_pow]
        simp
  | band =>
    have hk : ky = k := hky rfl
    subst hk
    simp only [Select.needsWrap, Bool.false_eq_true, ↓reduceIte, Select.aluOf, DataModel.arith]
      at h ⊢
    cases h
    exact word_and hwk hx hy
  | bor =>
    have hk : ky = k := hky rfl
    subst hk
    simp only [Select.needsWrap, Bool.false_eq_true, ↓reduceIte, Select.aluOf, DataModel.arith]
      at h ⊢
    cases h
    exact word_or hwk hx hy
  | bxor =>
    have hk : ky = k := hky rfl
    subst hk
    simp only [Select.needsWrap, Bool.false_eq_true, ↓reduceIte, Select.aluOf, DataModel.arith]
      at h ⊢
    cases h
    exact word_xor hwk hx hy

/-- The result of an arithmetic operator is in range of its kind (§6.5p5,
§6.2.5p9); the right operand of a shift may have any kind. -/
theorem arith_inRange' {dm : DataModel} {op : DataModel.ArithOp} {k ky : IntKind} {x y z : Int}
    (hw : 0 < dm.width k) (hx : dm.inRange k x) (hy : dm.inRange ky y)
    (hky : op.isShift = false → ky = k) (h : dm.arith op k x y = .ok z) : dm.inRange k z := by
  cases hs : op.isShift
  · rw [hky hs] at hy; exact dm.arith_inRange op k x y z hw hx hy h
  · apply dm.arith_inRange op k x y z hw hx _ h
    cases op <;> simp only [DataModel.ArithOp.isShift, Bool.false_eq_true] at hs <;>
    · simp only [DataModel.arith] at h
      split at h
      · cases h
      · exact shift_count_inRange hw (by omega) (by omega)

/-- Adding `2^X` keeps the residue. -/
theorem Cong.pow_add (X : Nat) (a : Int) : Cong X ((2 : Int) ^ X + a) a := by
  unfold Cong; rw [Int.add_comm]; exact Int.add_emod_right _ _

/-- The complement of a `_Bool` flips its one value bit (§6.5.3.3p4). -/
theorem bnot_bool (dm : DataModel) (x : Int) : dm.bnot .bool x = 1 - x % 2 := by
  unfold DataModel.bnot DataModel.ofBits DataModel.toBits
  have hs : dm.isSigned .bool = false := rfl
  simp only [hs, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_not, BitVec.toNat_ofInt]
  have hw : dm.width .bool = 1 := rfl
  simp only [hw]
  omega

/-- Converting to `unsigned long`, of width `X`, and back to a natural number
gives the word (§6.3.1.3p2). -/
theorem convert_ulong_toNat {dm : DataModel} {X : Nat} (hd : DMOK dm X) (x : Int) :
    (dm.convert .ulong x).toNat = ofInt X x := by
  unfold DataModel.convert ofInt
  have hs : dm.isSigned .ulong = false := rfl
  simp only [show IntKind.ulong ≠ .bool by decide, hs, Bool.false_eq_true, ↓reduceIte, hd.ulong]

end safecc.Compiler.SelSim
