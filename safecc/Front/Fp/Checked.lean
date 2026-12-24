-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Program

/-!
# The checked conversions to integer types

"When a finite value of real floating type is converted to an integer type
other than `_Bool`, the fractional part is discarded [...]. If the value of
the integral part cannot be represented by the integer type, the behavior is
undefined" (C17 §6.3.1.4p1). With run-time checks (`--checked`, `--safe`) the
elaborator calls `f2ic`, `f2uc`, `d2ic` or `d2uc` for such a conversion, with
the limits of the type (`Elab.Fp.limPos`, `Elab.Fp.limNeg`). Such a call
returns the integer that the model gives (`safecc.C.Ieee.toInt`) where the type has it,
and applies a division by zero everywhere else, for an infinity and a NaN too
(`fp_checked`): there the checked semantics (`safecc.Compiler.cChecked`) ends
the program with the trap status.

First the limits: a number is within them exactly where the type has its
integral part (`lim_iff`).
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Interp safecc.C.Ieee
open safecc.Front.Elab.Fp (limPos limNeg inLim)

/-- The integral part of the magnitude of a finite number. -/
def truncF (f : Format) (a : Nat) : Nat :=
  if exF f a ≥ 0 then manF f a * 2 ^ (exF f a).toNat else manF f a / 2 ^ (-exF f a).toNat

theorem pow_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h

/-- The integral part of a normalized number is below `2 ^ j` exactly where
its exponent is. -/
theorem trunc_bounds {f : Format} {a : Nat} (h0 : expF f a ≠ 0) (h1 : expF f a ≠ f.emask) :
    ∀ j, (expF f a < f.bias + j → truncF f a < 2 ^ j) ∧ (f.bias + j ≤ expF f a → 2 ^ j ≤ truncF f a) := by
  intro j
  have hF : fracF f a < 2 ^ f.mbits := Nat.mod_lt _ (two_pow_pos _)
  have hm : manF f a = fracF f a + 2 ^ f.mbits := by unfold manF; simp [h0, h1]
  have he : exF f a = expF f a - f.bias - f.mbits := by unfold exF; simp [h0, h1]
  have h2 : 2 ^ (f.mbits + 1) = 2 * 2 ^ f.mbits := by rw [Nat.pow_succ]; omega
  unfold truncF
  rw [hm, he]
  generalize expF f a = E at *
  generalize fracF f a = F at *
  constructor
  · intro hj
    split
    · rename_i hx
      have e : 2 ^ (f.mbits + 1) * 2 ^ ((E : Int) - f.bias - f.mbits).toNat ≤ 2 ^ j := by
        rw [← Nat.pow_add]; exact pow_le (by omega)
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) (two_pow_pos _)) e
    · rename_i hx
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_add]
      exact Nat.lt_of_lt_of_le (by omega : _ < 2 ^ (f.mbits + 1)) (pow_le (by omega))
  · intro hj
    split
    · rename_i hx
      refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (Nat.le_add_left (2 ^ f.mbits) F))
      rw [← Nat.pow_add]; exact pow_le (by omega)
    · rename_i hx
      rw [Nat.le_div_iff_mul_le (two_pow_pos _), ← Nat.pow_add]
      exact Nat.le_trans (pow_le (by omega : _ ≤ f.mbits)) (Nat.le_add_left _ _)

/-- With the exponent `j`, the integral part is `2 ^ j` where the digits after
the point make no integer. -/
theorem trunc_at {f : Format} (hf : Shape f) {a j : Nat} (h1 : expF f a ≠ f.emask)
    (hj : expF f a = f.bias + j) : truncF f a ≤ 2 ^ j ↔ fracF f a < 2 ^ (f.mbits - j) := by
  have hb := hf.bias1
  have h0 : expF f a ≠ 0 := by omega
  have hm : manF f a = fracF f a + 2 ^ f.mbits := by unfold manF; simp [h0, h1]
  have he : exF f a = (j : Int) - f.mbits := by unfold exF; simp [h0, h1]; omega
  unfold truncF
  rw [hm, he]
  generalize fracF f a = F
  split
  · obtain ⟨d, rfl⟩ : ∃ d, j = f.mbits + d := ⟨j - f.mbits, by omega⟩
    rw [show ((f.mbits + d : Nat) - (f.mbits : Int)).toNat = d by omega, show f.mbits - (f.mbits + d) = 0 by omega,
      Nat.pow_add, Nat.add_mul, Nat.pow_zero]
    have := two_pow_pos d
    constructor
    · intro h
      have : F * 2 ^ d = 0 := by omega
      rcases Nat.mul_eq_zero.1 this with h | h <;> omega
    · intro h
      obtain rfl : F = 0 := by omega
      simp
  · obtain ⟨d, hd⟩ : ∃ d, f.mbits = j + d := ⟨f.mbits - j, by omega⟩
    rw [show (-((j : Int) - f.mbits)).toNat = d by omega, show f.mbits - j = d by omega, hd, Nat.pow_add,
      Nat.mul_comm (2 ^ j), Nat.add_mul_div_left _ _ (two_pow_pos d)]
    constructor
    · intro h
      have : F / 2 ^ d = 0 := by generalize F / 2 ^ d = x at h; omega
      exact (Nat.div_eq_zero_iff_lt (two_pow_pos d)).1 this
    · intro h; rw [Nat.div_eq_of_lt h]; omega

/-- The encodings of the numbers whose integral part is below `2 ^ j`. -/
theorem mag_below {f : Format} (hf : Shape f) (a j : Nat) (hj : j ≤ f.bias) :
    magF f a < (f.bias + j) * 2 ^ f.mbits ↔ clsF f a = 0 ∧ truncF f a < 2 ^ j := by
  have hF : fracF f a < 2 ^ f.mbits := Nat.mod_lt _ (two_pow_pos _)
  have hb := hf.bias1
  have hem := hf.emask
  have e : magF f a < (f.bias + j) * 2 ^ f.mbits ↔ expF f a < f.bias + j := by
    rw [magF_eq]
    constructor
    · intro h
      have : expF f a * 2 ^ f.mbits < (f.bias + j) * 2 ^ f.mbits := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    · intro h
      have := Nat.mul_le_mul_right (2 ^ f.mbits) (show expF f a + 1 ≤ f.bias + j by omega)
      rw [Nat.add_mul] at this; omega
  rw [e]
  by_cases h1 : expF f a = f.emask
  · have : clsF f a ≠ 0 := by unfold clsF; rw [ite_eq_left h1]; split <;> decide
    simp only [this, false_and, iff_false]; omega
  have hc : clsF f a = 0 := by unfold clsF; rw [ite_eq_right h1]
  simp only [hc, true_and]
  by_cases h0 : expF f a = 0
  · have ht : truncF f a = 0 := by
      unfold truncF exF manF
      simp only [h0, or_true, ite_true]
      rw [ite_eq_right (by have := hf.mb2; omega)]
      apply Nat.div_eq_of_lt
      exact Nat.lt_of_lt_of_le hF (pow_le (by omega))
    rw [ht, h0]; have := two_pow_pos j; omega
  · obtain ⟨g1, g2⟩ := trunc_bounds h0 h1 j
    exact ⟨g1, fun h => by rcases Nat.lt_or_ge (expF f a) (f.bias + j) with h' | h'
                           · exact h'
                           · have := g2 h'; omega⟩

/-- The encodings of the numbers whose integral part is at most `2 ^ j`. -/
theorem mag_le {f : Format} (hf : Shape f) (a j : Nat) (hj : j ≤ f.bias) :
    magF f a < (f.bias + j) * 2 ^ f.mbits + 2 ^ (f.mbits - j) ↔ clsF f a = 0 ∧ truncF f a ≤ 2 ^ j := by
  have hF : fracF f a < 2 ^ f.mbits := Nat.mod_lt _ (two_pow_pos _)
  have hb := hf.bias1
  have hem := hf.emask
  have hle : 2 ^ (f.mbits - j) ≤ 2 ^ f.mbits := pow_le (by omega)
  have hpos := two_pow_pos (f.mbits - j)
  by_cases h : magF f a < (f.bias + j) * 2 ^ f.mbits
  · have := (mag_below hf a j hj).1 h
    exact ⟨fun _ => ⟨this.1, by omega⟩, fun _ => by omega⟩
  have hge : f.bias + j ≤ expF f a := by
    apply Nat.le_of_not_lt; intro h'
    have := Nat.mul_le_mul_right (2 ^ f.mbits) (show expF f a + 1 ≤ f.bias + j by omega)
    rw [Nat.add_mul] at this; rw [magF_eq] at h; omega
  by_cases h1 : expF f a = f.emask
  · have hc : clsF f a ≠ 0 := by unfold clsF; rw [ite_eq_left h1]; split <;> decide
    have := Nat.mul_le_mul_right (2 ^ f.mbits) (show f.bias + j + 1 ≤ expF f a by omega)
    rw [Nat.add_mul] at this
    simp only [hc, false_and, iff_false]; rw [magF_eq]; omega
  have hc : clsF f a = 0 := by unfold clsF; rw [ite_eq_right h1]
  simp only [hc, true_and]
  by_cases he : expF f a = f.bias + j
  · rw [trunc_at hf h1 he, magF_eq, he]; omega
  · have := Nat.mul_le_mul_right (2 ^ f.mbits) (show f.bias + j + 1 ≤ expF f a by omega)
    rw [Nat.add_mul] at this
    have g := (trunc_bounds (show expF f a ≠ 0 by omega) h1 (j + 1)).2 (by omega)
    rw [Nat.pow_succ] at g; have := two_pow_pos j
    rw [magF_eq]
    constructor <;> intro <;> omega

theorem toInt_eq {f : Format} (hf : Shape f) (a : Nat) :
    Ieee.toInt f a = if clsF f a = 0 then some (signed (signF f a == 1) (truncF f a)) else none := by
  unfold Ieee.toInt
  rw [decode_eq hf]
  have : clsF f a = 0 ∨ clsF f a = 1 ∨ clsF f a = 2 := by
    have := (cls_mag hf a).2.2; omega
  rcases this with h | h | h
  · simp only [h, truncF]; rfl
  · simp [h]
  · simp [h]

/-- Limits. -/
theorem lim_iffF {f : Format} (hf : Shape f) {a w : Nat} {sg : Bool} (hw : 1 ≤ w) (hb : w ≤ f.bias) :
    magF f a < (if signF f a = 0 then limPos f sg w else limNeg f sg w) ↔
      ∃ v, Ieee.toInt f a = some v ∧
        (if sg then -2 ^ (w - 1) ≤ v ∧ v < 2 ^ (w - 1) else 0 ≤ v ∧ v < (2 : Int) ^ w) := by
  have hs := signF_lt f a
  have c1 : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := by simp
  have c2 : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
  have key : (∃ v, Ieee.toInt f a = some v ∧
        (if sg then -2 ^ (w - 1) ≤ v ∧ v < 2 ^ (w - 1) else 0 ≤ v ∧ v < (2 : Int) ^ w)) ↔
      clsF f a = 0 ∧ (if sg then -2 ^ (w - 1) ≤ signed (signF f a == 1) (truncF f a) ∧
        signed (signF f a == 1) (truncF f a) < 2 ^ (w - 1)
        else 0 ≤ signed (signF f a == 1) (truncF f a) ∧ signed (signF f a == 1) (truncF f a) < (2 : Int) ^ w) := by
    rw [toInt_eq hf]
    by_cases hc : clsF f a = 0 <;> simp [hc]
  rw [key]
  have : signF f a = 0 ∨ signF f a = 1 := by omega
  rw [← c1, ← c2]
  have p1 := two_pow_pos (w - 1)
  rcases this with h | h <;> cases sg <;>
    simp only [h, limPos, limNeg, signed, ite_true, ite_false, Bool.false_eq_true, Nat.one_ne_zero,
      beq_self_eq_true, show ((0 : Nat) == 1) = false from rfl]
  · rw [mag_below hf a w hb]
    refine and_congr_right fun _ => ?_
    generalize 2 ^ w = P; omega
  · rw [mag_below hf a (w - 1) (by omega)]
    refine and_congr_right fun _ => ?_
    generalize 2 ^ (w - 1) = P at *; omega
  · have h0 := mag_below hf a 0 (by omega)
    simp only [Nat.add_zero, Nat.pow_zero] at h0
    rw [h0]
    refine and_congr_right fun _ => ?_
    have := two_pow_pos w
    generalize 2 ^ w = P at *; omega
  · rw [mag_le hf a (w - 1) (by omega)]
    refine and_congr_right fun _ => ?_
    generalize 2 ^ (w - 1) = P at *; omega

theorem inLim_eq {f : Format} (hf : Shape f) {a : Nat} (ha : a < 2 ^ f.width) (sg : Bool) (w : Nat) :
    inLim f sg w a = decide (magF f a < if signF f a = 0 then limPos f sg w else limNeg f sg w) := by
  have hw : f.width - 1 = f.mbits + f.ebits := by rw [hf.width]; omega
  have hs : a / 2 ^ (f.mbits + f.ebits) = signF f a := by
    unfold signF
    refine (Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul ?_)).symm
    have := hf.width
    rw [← Nat.pow_succ, Nat.succ_eq_add_one, ← this]; exact ha
  unfold inLim
  rw [hw, hs]
  simp only [magF, beq_iff_eq]
  rfl

/-- **The limits of an integer type** (§6.3.1.4p1): the type of `w` bits,
signed or not, has the integral part of the number with the encoding `a`
exactly where `inLim` says so. An infinity and a NaN have none. -/
theorem lim_iff {f : Format} (hf : Shape f) {a w : Nat} (ha : a < 2 ^ f.width) {sg : Bool} (hw : 1 ≤ w)
    (hb : w ≤ f.bias) : inLim f sg w a = true ↔
      ∃ v, Ieee.toInt f a = some v ∧
        (if sg then -2 ^ (w - 1) ≤ v ∧ v < 2 ^ (w - 1) else 0 ≤ v ∧ v < (2 : Int) ^ w) := by
  rw [inLim_eq hf ha, decide_eq_true_iff, lim_iffF hf hw hb]

/-- The limits are encodings of the format. -/
theorem lim_lt {f : Format} (hf : Shape f) (sg : Bool) {w : Nat} (hw : 1 ≤ w) (hb : w ≤ f.bias) :
    limPos f sg w < 2 ^ f.width ∧ limNeg f sg w < 2 ^ f.width := by
  have h1 := hf.top; have h2 := hf.emask
  have hp := two_pow_pos f.mbits
  have hle : ∀ j, 2 ^ (f.mbits - j) ≤ 2 ^ f.mbits := fun j => pow_le (by omega)
  have key : ∀ x, x ≤ 2 * f.bias → x * 2 ^ f.mbits + 2 ^ f.mbits < 2 ^ f.width := by
    intro x hx
    have := Nat.mul_le_mul_right (2 ^ f.mbits) (show x + 1 + 1 ≤ f.emask + 1 by omega)
    rw [h1, Nat.add_mul, Nat.add_mul] at this
    rw [hf.width, Nat.pow_succ]; omega
  constructor
  · unfold limPos
    have := key (f.bias + if sg then w - 1 else w) (by split <;> omega)
    omega
  · unfold limNeg
    have h3 := hle (w - 1)
    split
    · have := key (f.bias + (w - 1)) (by omega); omega
    · have := key f.bias (by omega); omega

/-! ## The functions, on operands within the limits -/

section wraps

variable {F : Fns} (hF : F.Sep)
include hF

/-- `__safecc_fp_chk`, on 1. -/
def chkS : PFn where
  ty := .function (.int .int) [.int .int] false
  pre args := args = [.i32 1]
  val _ := .i32 1

theorem chk_ok : POk F Core.chk chkS := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  obtain rfl : args = [.i32 1] := hpre
  refine ⟨by simp [V.flat], ⟨trivial, trivial⟩, trivial, trivial, ?_⟩
  unfold Core.chk
  refine wp_block (by decide) ?_
  vc
  refine wp_ret hF (.i32 1) (by vc) ⟨rfl, rfl⟩

/-- `__safecc_fp_in32` and `__safecc_fp_in64`. -/
def inS (k : IntKind) (f : Format) : PFn where
  ty := .function (.int .int) [.int k, .int k, .int k] false
  pre args := ∃ a p n : Nat, args = [toV k a, toV k p, toV k n] ∧ a < 2 ^ f.width ∧
    p < 2 ^ f.width ∧ n < 2 ^ f.width
  val args := ofProp ((args.getD 0 .void).val.toNat % 2 ^ (f.width - 1) <
    if (args.getD 0 .void).val.toNat / 2 ^ (f.width - 1) = 0 then (args.getD 1 .void).val.toNat
      else (args.getD 2 .void).val.toNat)

theorem in32_ok : POk F Core.in32 (inS .uint binary32) := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  obtain ⟨a, p, n, rfl, ha, hp, hn⟩ := hpre
  refine ⟨by simp [toV, V.flat], ⟨trivial, trivial, trivial, trivial⟩, trivial, trivial, ?_⟩
  unfold Core.in32
  refine wp_block (by decide) ?_
  vc [toV]
  have hm : a &&& 2147483647 = a % 2 ^ 31 := and_mask (n := 31) (by decide)
  have hv : (inS .uint binary32).val [.u32 a, .u32 p, .u32 n] =
      ofProp (a % 2 ^ 31 < if a / 2 ^ 31 = 0 then p else n) := by
    simp only [inS, V.val, List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast]; rfl
  rw [hv]
  refine wp_ret hF (ofProp (a % 2 ^ 31 < if a / 2 ^ 31 = 0 then p else n)) ?_ ⟨rfl, rfl⟩
  by_cases h0 : a / 2 ^ 31 = 0
  · have : a ≤ 2147483647 := by omega
    vc [hm, h0, Nat.not_lt.2 this]
  · have : 2147483647 < a := by omega
    vc [hm, h0, this]

theorem in64_ok : POk F Core.in64 (inS .ullong binary64) := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  obtain ⟨a, p, n, rfl, ha, hp, hn⟩ := hpre
  refine ⟨by simp [toV, V.flat], ⟨trivial, trivial, trivial, trivial⟩, trivial, trivial, ?_⟩
  unfold Core.in64
  refine wp_block (by decide) ?_
  vc [toV]
  have hm : a &&& 9223372036854775807 = a % 2 ^ 63 := and_mask (n := 63) (by decide)
  have hv : (inS .ullong binary64).val [.u64 a, .u64 p, .u64 n] =
      ofProp (a % 2 ^ 63 < if a / 2 ^ 63 = 0 then p else n) := by
    simp only [inS, V.val, List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast]; rfl
  rw [hv]
  refine wp_ret hF (ofProp (a % 2 ^ 63 < if a / 2 ^ 63 = 0 then p else n)) ?_ ⟨rfl, rfl⟩
  by_cases h0 : a / 2 ^ 63 = 0
  · have : a ≤ 9223372036854775807 := by omega
    vc [hm, h0, Nat.not_lt.2 this]
  · have : 9223372036854775807 < a := by omega
    vc [hm, h0, this]

/-- The specification of a checked conversion: that of the conversion
`base`, for operands within the limits `p` and `n`. -/
def ckS (base : String) (enc res : IntKind) (f : Format) : PFn where
  ty := .function (.int res) [.int enc, .int enc, .int enc] false
  pre args := ∃ a p n : Nat, args = [toV enc a, toV enc p, toV enc n] ∧ a < 2 ^ f.width ∧
    p < 2 ^ f.width ∧ n < 2 ^ f.width ∧
    (a % 2 ^ (f.width - 1) < if a / 2 ^ (f.width - 1) = 0 then p else n) ∧
    ∃ r, Elab.Fp.evalInt base [(a : Int)] = some (res, r)
  val args := match Elab.Fp.evalInt base [(args.getD 0 .void).val] with
    | some (_, r) => toV res r
    | none => .i32 0

/-- The body of a checked conversion, for an operand within the limits. -/
theorem ck_wp {e : Expr} {t : CType} {g : String} {S : St} {E : Names} {v : V} {Q : End → St → Prop}
    (h1 : F.p "__safecc_fp_chk" = some chkS) (he : ok F E S e ∧ ev F E S e = .i32 1) {a : Expr}
    (h2 : ok F E S (.call t (.funcAddr g) [a]) ∧ ev F E S (.call t (.funcAddr g) [a]) = v) (hv : v.flat)
    (hQ : Q (.ret v) S) :
    wp F (.seq (.expr (.call (.function (.int .int) [.int .int] false) (.funcAddr "__safecc_fp_chk") [e]))
      (.return (some (.call t (.funcAddr g) [a])))) E S Q := by
  refine wp_seq (fun S' => S' = S) ?_ ?_
  · simp only [wp]
    refine wpX_ok hF ?_ rfl
    simp only [ok, h1, oks, evs, he.1, he.2, chkS, and_self]
  · rintro _ rfl
    exact wp_ret hF v ⟨h2.1, h2.2, hv⟩ hQ

variable (h1 : F.p "__safecc_fp_chk" = some chkS)
include h1

theorem f2ic_ok (h2 : F.p "__safecc_fp_in32" = some (inS .uint binary32))
    (h3 : F.p "__safecc_fp_f2i" = some (wrapS "f2i" .llong [.uint])) :
    POk F Core.f2ic (ckS "f2i" .uint .llong binary32) := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  obtain ⟨a, p, n, rfl, ha, hp, hn, hl, r, hr⟩ := hpre
  have hv : (ckS "f2i" .uint .llong binary32).val [toV .uint a, toV .uint p, toV .uint n] = toV .llong r := by
    simp only [ckS, List.getD_cons_zero, toV, V.val, Int.toNat_natCast, hr]
  rw [hv]
  refine ⟨by simp [toV, V.flat], ⟨trivial, trivial, trivial, trivial⟩, trivial, trivial, ?_⟩
  unfold Core.f2ic
  refine wp_block (by decide) ?_
  have hin : (inS .uint binary32).val [.u32 a, .u32 p, .u32 n] = .i32 1 := by
    simp only [inS, V.val, List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast, ofProp, hl, ite_true]
  have hpre : (inS .uint binary32).pre [.u32 a, .u32 p, .u32 n] := ⟨a, p, n, rfl, ha, hp, hn⟩
  have hin' : (wrapS "f2i" .llong [.uint]).val [.u32 a] = toV .llong r := by
    simp only [wrapS, List.map_cons, List.map_nil, V.val, hr]
  have hpre' : (wrapS "f2i" .llong [.uint]).pre [.u32 a] :=
    ⟨⟨trivial, trivial⟩, by simp only [List.mem_singleton, forall_eq]; exact ha, r, hr⟩
  refine ck_wp hF h1 ?_ ?_ (v := toV .llong r) trivial ⟨rfl, rfl⟩
  · simp [ok, oks, ev, evs, lvI, readV, St.get?, binds, cells, toV, List.lookup, h2, hin, hpre]
    rfl
  · simp [ok, oks, ev, evs, lvI, readV, St.get?, binds, cells, toV, List.lookup, h3] at hin' hpre' ⊢
    exact ⟨⟨rfl, hpre'⟩, hin'⟩

theorem f2uc_ok (h2 : F.p "__safecc_fp_in32" = some (inS .uint binary32))
    (h3 : F.p "__safecc_fp_f2u" = some (wrapS "f2u" .ullong [.uint])) :
    POk F Core.f2uc (ckS "f2u" .uint .ullong binary32) := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  obtain ⟨a, p, n, rfl, ha, hp, hn, hl, r, hr⟩ := hpre
  have hv : (ckS "f2u" .uint .ullong binary32).val [toV .uint a, toV .uint p, toV .uint n] = toV .ullong r := by
    simp only [ckS, List.getD_cons_zero, toV, V.val, Int.toNat_natCast, hr]
  rw [hv]
  refine ⟨by simp [toV, V.flat], ⟨trivial, trivial, trivial, trivial⟩, trivial, trivial, ?_⟩
  unfold Core.f2uc
  refine wp_block (by decide) ?_
  have hin : (inS .uint binary32).val [.u32 a, .u32 p, .u32 n] = .i32 1 := by
    simp only [inS, V.val, List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast, ofProp, hl, ite_true]
  have hpre : (inS .uint binary32).pre [.u32 a, .u32 p, .u32 n] := ⟨a, p, n, rfl, ha, hp, hn⟩
  have hin' : (wrapS "f2u" .ullong [.uint]).val [.u32 a] = toV .ullong r := by
    simp only [wrapS, List.map_cons, List.map_nil, V.val, hr]
  have hpre' : (wrapS "f2u" .ullong [.uint]).pre [.u32 a] :=
    ⟨⟨trivial, trivial⟩, by simp only [List.mem_singleton, forall_eq]; exact ha, r, hr⟩
  refine ck_wp hF h1 ?_ ?_ (v := toV .ullong r) trivial ⟨rfl, rfl⟩
  · simp [ok, oks, ev, evs, lvI, readV, St.get?, binds, cells, toV, List.lookup, h2, hin, hpre]
    rfl
  · simp [ok, oks, ev, evs, lvI, readV, St.get?, binds, cells, toV, List.lookup, h3] at hin' hpre' ⊢
    exact ⟨⟨rfl, hpre'⟩, hin'⟩

theorem d2ic_ok (h2 : F.p "__safecc_fp_in64" = some (inS .ullong binary64))
    (h3 : F.p "__safecc_fp_d2i" = some (wrapS "d2i" .llong [.ullong])) :
    POk F Core.d2ic (ckS "d2i" .ullong .llong binary64) := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  obtain ⟨a, p, n, rfl, ha, hp, hn, hl, r, hr⟩ := hpre
  have hv : (ckS "d2i" .ullong .llong binary64).val [toV .ullong a, toV .ullong p, toV .ullong n] = toV .llong r := by
    simp only [ckS, List.getD_cons_zero, toV, V.val, Int.toNat_natCast, hr]
  rw [hv]
  refine ⟨by simp [toV, V.flat], ⟨trivial, trivial, trivial, trivial⟩, trivial, trivial, ?_⟩
  unfold Core.d2ic
  refine wp_block (by decide) ?_
  have hin : (inS .ullong binary64).val [.u64 a, .u64 p, .u64 n] = .i32 1 := by
    simp only [inS, V.val, List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast, ofProp, hl, ite_true]
  have hpre : (inS .ullong binary64).pre [.u64 a, .u64 p, .u64 n] := ⟨a, p, n, rfl, ha, hp, hn⟩
  have hin' : (wrapS "d2i" .llong [.ullong]).val [.u64 a] = toV .llong r := by
    simp only [wrapS, List.map_cons, List.map_nil, V.val, hr]
  have hpre' : (wrapS "d2i" .llong [.ullong]).pre [.u64 a] :=
    ⟨⟨trivial, trivial⟩, by simp only [List.mem_singleton, forall_eq]; exact ha, r, hr⟩
  refine ck_wp hF h1 ?_ ?_ (v := toV .llong r) trivial ⟨rfl, rfl⟩
  · simp [ok, oks, ev, evs, lvI, readV, St.get?, binds, cells, toV, List.lookup, h2, hin, hpre]
    rfl
  · simp [ok, oks, ev, evs, lvI, readV, St.get?, binds, cells, toV, List.lookup, h3] at hin' hpre' ⊢
    exact ⟨⟨rfl, hpre'⟩, hin'⟩

theorem d2uc_ok (h2 : F.p "__safecc_fp_in64" = some (inS .ullong binary64))
    (h3 : F.p "__safecc_fp_d2u" = some (wrapS "d2u" .ullong [.ullong])) :
    POk F Core.d2uc (ckS "d2u" .ullong .ullong binary64) := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  obtain ⟨a, p, n, rfl, ha, hp, hn, hl, r, hr⟩ := hpre
  have hv : (ckS "d2u" .ullong .ullong binary64).val [toV .ullong a, toV .ullong p, toV .ullong n] = toV .ullong r := by
    simp only [ckS, List.getD_cons_zero, toV, V.val, Int.toNat_natCast, hr]
  rw [hv]
  refine ⟨by simp [toV, V.flat], ⟨trivial, trivial, trivial, trivial⟩, trivial, trivial, ?_⟩
  unfold Core.d2uc
  refine wp_block (by decide) ?_
  have hin : (inS .ullong binary64).val [.u64 a, .u64 p, .u64 n] = .i32 1 := by
    simp only [inS, V.val, List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast, ofProp, hl, ite_true]
  have hpre : (inS .ullong binary64).pre [.u64 a, .u64 p, .u64 n] := ⟨a, p, n, rfl, ha, hp, hn⟩
  have hin' : (wrapS "d2u" .ullong [.ullong]).val [.u64 a] = toV .ullong r := by
    simp only [wrapS, List.map_cons, List.map_nil, V.val, hr]
  have hpre' : (wrapS "d2u" .ullong [.ullong]).pre [.u64 a] :=
    ⟨⟨trivial, trivial⟩, by simp only [List.mem_singleton, forall_eq]; exact ha, r, hr⟩
  refine ck_wp hF h1 ?_ ?_ (v := toV .ullong r) trivial ⟨rfl, rfl⟩
  · simp [ok, oks, ev, evs, lvI, readV, St.get?, binds, cells, toV, List.lookup, h2, hin, hpre]
    rfl
  · simp [ok, oks, ev, evs, lvI, readV, St.get?, binds, cells, toV, List.lookup, h3] at hin' hpre' ⊢
    exact ⟨⟨rfl, hpre'⟩, hin'⟩

end wraps

/-! ## A division by zero for the others -/

variable {ctx : Ctx Stmt}

/-- With enough fuel, `c` applies a division by zero (§6.5.5p5), or runs out
of memory before. -/
def Traps {α : Type} (c : Nat → M α) (m : Mem) : Prop :=
  ∃ N, (∀ f, N ≤ f → c f m = .error .outOfMemory) ∨ ∀ f, N ≤ f → c f m = .error (.ub .divByZero)

theorem Traps.succ {α : Type} {c d : Nat → M α} {m : Mem} (h : ∀ f, c (f + 1) = d f) (hd : Traps d m) :
    Traps c m := by
  obtain ⟨N, hd | hd⟩ := hd
  · refine ⟨N + 1, .inl fun f hf => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [h]; exact hd g (by omega)
  · refine ⟨N + 1, .inr fun f hf => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [h]; exact hd g (by omega)

theorem Traps.left {α β : Type} {c : Nat → M α} {d : Nat → α → M β} {m : Mem} (h : Traps c m) :
    Traps (fun f => c f >>= d f) m := by
  obtain ⟨N, h | h⟩ := h
  · exact ⟨N, .inl fun f hf => by simp only [Bind.bind, StateT.bind, Except.bind, h f hf]⟩
  · exact ⟨N, .inr fun f hf => by simp only [Bind.bind, StateT.bind, Except.bind, h f hf]⟩

theorem Traps.bind {α β : Type} {c : Nat → M α} {d : Nat → α → M β} {m : Mem} {P : α → Mem → Prop}
    (h : Run c m P) (hd : ∀ a m', P a m' → Traps (fun f => d f a) m') :
    Traps (fun f => c f >>= d f) m := by
  obtain ⟨N, h | ⟨a, m', h, hp⟩⟩ := h
  · exact ⟨N, .inl fun f hf => by simp only [Bind.bind, StateT.bind, Except.bind, h f hf]⟩
  · obtain ⟨K, h' | h'⟩ := hd a m' hp
    · refine ⟨max N K, .inl fun f hf => ?_⟩
      simp only [Bind.bind, StateT.bind, Except.bind, h f (by omega)]
      exact h' f (by omega)
    · refine ⟨max N K, .inr fun f hf => ?_⟩
      simp only [Bind.bind, StateT.bind, Except.bind, h f (by omega)]
      exact h' f (by omega)

/-- A call traps where the body of the function does. -/
theorem call_traps {F : Fns} (hF : FnsOk ctx F) (hd : DmOk ctx.dm) {fd : FunDef} {g : Ident}
    (hl : Linked ctx g fd) (hpars : parsOk fd = true) (hty : (fd.params.all fun d => okTy d.2) = true)
    {m : Mem} (hm : Base ctx m) {args : List V} (ha : argsOk args (fd.params.map (·.2)))
    (hg : ∀ v ∈ args, v.good 0) (hb : ∀ env ρ fr m', EnvOk env ρ (binds 0 fd.params []) 0 →
      Rep ctx m fr ρ (cells fd.params args) m' → Traps (fun f => execStmt ctx env f fd.body none) m') :
    ∃ p, ctx.funPtrs.lookup g = some p ∧
      Traps (fun f => callFun ctx f fd.type (.ptr p) (args.map (conc []))) m := by
  obtain ⟨p, id, h1, h2, h3⟩ := hl.ptr
  obtain ⟨hn, hs⟩ := parsOk_sized hF hd hpars (.inl hty)
  refine ⟨p, h1, Traps.succ (d := fun f => act (enterFun ctx fd.type (.ptr p) (args.map (conc []))) >>= fun r =>
    execStmt ctx r.2.1 f r.1.body none >>= fun out => act (leaveFun ctx r.1 r.2.2 out))
    (fun f => by rw [callFun]) ?_⟩
  rcases call_enter hF hd h1 h2 h3 hn hs (Rep.start hm) (O := []) ha hg with h' | ⟨env, ids, ps, m3, k1, k2, k3, -⟩
  · exact ⟨0, .inl fun f _ => by simp only [act, bind, StateT.bind, Except.bind, h', Fault.toStop]⟩
  · refine Traps.bind (Run.act (P := fun r m' => r = (fd, env, ids) ∧ m' = m3) k1 ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact Traps.left (hb env _ _ _ k2 k3)

/-- A block without objects whose body traps. -/
theorem block_traps {env : C.Env} {b : Stmt} {m : Mem} (h : Traps (fun f => execStmt ctx env f b none) m) :
    Traps (fun f => execStmt ctx env f (.block [] b) none) m := by
  refine Traps.succ (fun f => by rw [execStmt.eq_def]) (Traps.left ?_)
  refine Traps.bind (Run.act (P := fun r m' => r = (env, []) ∧ m' = m) rfl ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact Traps.left h

theorem seq_traps {env : C.Env} {a b : Stmt} {m : Mem} (h : Traps (fun f => execStmt ctx env f a none) m) :
    Traps (fun f => execStmt ctx env f (.seq a b) none) m :=
  Traps.succ (fun f => by rw [execStmt.eq_def]) (Traps.left (Traps.left h))

theorem expr_traps {env : C.Env} {e : Expr} {m : Mem} (h : Traps (fun f => evalRv ctx env f e) m) :
    Traps (fun f => execStmt ctx env f (.expr e) none) m :=
  Traps.succ (fun f => by rw [execStmt.eq_def]) (Traps.left (Traps.left h))

theorem ret_traps {env : C.Env} {e : Expr} {m : Mem} (h : Traps (fun f => evalRv ctx env f e) m) :
    Traps (fun f => execStmt ctx env f (.return (some e)) none) m :=
  Traps.succ (fun f => by rw [execStmt.eq_def]) (Traps.left (Traps.left h))

/-- `__safecc_fp_chk` applies the division `1 / 0`. -/
theorem chk_traps (hd : DmOk ctx.dm) (hl : Linked ctx "__safecc_fp_chk" Core.chk) {m : Mem} (hm : Base ctx m) :
    ∃ p, ctx.funPtrs.lookup "__safecc_fp_chk" = some p ∧
      Traps (fun f => callFun ctx f (.function (.int .int) [.int .int] false) (.ptr p) [.int .int 0]) m := by
  have hF : FnsOk ctx (.of [] []) := Fns.of_ok (by simp) (by simp)
  refine call_traps hF hd (fd := Core.chk) hl (by decide) (by decide) hm (args := [.i32 0]) ⟨trivial, trivial⟩
    (by simp [V.good, inI32]) fun env ρ fr m' hE hr => ?_
  refine block_traps (ret_traps ?_)
  refine Traps.succ (d := fun f => evalRv ctx env f (.intConst .int 1) >>= fun v1 => act (asIntOf .int v1) >>=
    fun x => evalRv ctx env f (.load (.int .int) (.var "ok")) >>= fun v2 => act (binopVal ctx .div .int x v2))
    (fun f => by rw [evalRv]) ?_
  have hE' : EnvOk env ρ (binds 0 Core.chk.params []) (St.O ⟨[], [⟨.int .int, some (.i32 0)⟩]⟩).length := hE
  refine Traps.bind (ev_sound hF hd hE' (.intConst .int 1) hr (by simp [ok, constV, inI32])) ?_
  rintro _ m1 ⟨rfl, -, hm1⟩
  refine Traps.bind (P := fun x m' => x = 1 ∧ m' = m1) (Run.act rfl ⟨rfl, rfl⟩) ?_
  rintro _ m1 ⟨rfl, rfl⟩
  refine Traps.bind (ev_sound hF hd hE' (.load (.int .int) (.var "ok")) hm1 (by
    simp [ok, readV, lvI, binds, Core.chk, List.lookup, St.get?])) ?_
  rintro _ m2 ⟨rfl, -, hm2⟩
  refine ⟨0, .inr fun f _ => ?_⟩
  rfl

/-- The body of a checked conversion traps, for an operand outside the
limits. -/
theorem ck_traps (hd : DmOk ctx.dm) (hl : Linked ctx "__safecc_fp_chk" Core.chk) {F : Fns} (hF : FnsOk ctx F)
    {m0 m : Mem} {fr : Nat} {ρ : List Pointer} {env : C.Env} {E : Names} {S : St} (hE : EnvOk env ρ E S.O.length)
    (hm : Rep ctx m0 fr ρ S.H m) {e : Expr} {b : Stmt} (he : ok F E S e ∧ ev F E S e = .i32 0) :
    Traps (fun f => execStmt ctx env f (.block []
      (.seq (.expr (.call (.function (.int .int) [.int .int] false) (.funcAddr "__safecc_fp_chk") [e])) b)) none) m := by
  refine block_traps (seq_traps (expr_traps ?_))
  obtain ⟨p, hp, -⟩ := chk_traps hd hl hm.toBase
  refine Traps.succ (d := fun f => evalRv ctx env f (.funcAddr "__safecc_fp_chk") >>= fun fv =>
    evalArgs ctx env f [e] >>= fun vs => callFun ctx f (.function (.int .int) [.int .int] false) fv vs)
    (fun f => by rw [evalRv]) ?_
  refine Traps.bind (P := fun v m' => v = .ptr p ∧ m' = m) ?_ ?_
  · exact Run.succ (d := fun _ => act (funcVal ctx "__safecc_fp_chk")) (fun f => by rw [evalRv])
      (Run.act (by simp only [funcVal, hp]; rfl) ⟨rfl, rfl⟩)
  rintro _ _ ⟨rfl, rfl⟩
  refine Traps.bind (evs_sound hF hd hE [e] hm (by simp only [oks, he.1, and_self])) ?_
  rintro _ m1 ⟨rfl, -, hm1⟩
  obtain ⟨p', hp', ht⟩ := chk_traps hd hl hm1.toBase
  rw [hp] at hp'
  cases hp'
  simpa only [evs, he.2, List.map_cons, List.map_nil, conc] using ht

/-- The names of the checked conversions, each with the conversion it calls,
the kinds of the encoding and of the result, and the format. -/
def ckSigs : List (String × String × IntKind × IntKind × Format) := [
  ("f2ic", "f2i", .uint, .llong, binary32), ("f2uc", "f2u", .uint, .ullong, binary32),
  ("d2ic", "d2i", .ullong, .llong, binary64), ("d2uc", "d2u", .ullong, .ullong, binary64)]

/-- What a checked conversion calls does what its specification says. -/
theorem ck_parts (hd : DmOk ctx.dm) {used : List String} (hl : ∀ fd ∈ needed used, Linked ctx fd.name fd)
    {fd inn bs : FunDef} {n g g' : String} {w w' : PFn} (hu : n ∈ used)
    (hn : fd.name = "__safecc_fp_" ++ n := by rfl) (hfd : fd ∈ Core.funs := by mem)
    (hin : inn ∈ Core.funs := by mem) (hbs : bs ∈ Core.funs := by mem)
    (c1 : "__safecc_fp_chk" ∈ calleesS fd.body := by decide) (c2 : inn.name ∈ calleesS fd.body := by decide)
    (c3 : bs.name ∈ calleesS fd.body := by decide) (c4 : "__safecc_fp_toint" ∈ calleesS bs.body := by decide)
    (h2 : ∀ {F : Fns}, F.Sep → POk F inn w)
    (h3 : ∀ {F : Fns}, F.Sep → F.p "__safecc_fp_toint" = some tointS → POk F bs w')
    (p2 : (inn.params.all fun d => okTy d.2) = true := by decide) (r2 : inn.ret ≠ .void := by decide)
    (p3 : (bs.params.all fun d => okTy d.2) = true := by decide) (r3 : bs.ret ≠ .void := by decide)
    (e2 : inn.name = g := by rfl) (e3 : bs.name = g' := by rfl) :
    fd ∈ needed used ∧ Core.chk ∈ needed used ∧ CallsP ctx "__safecc_fp_chk" chkS ∧ CallsP ctx g w ∧
      CallsP ctx g' w' := by
  have C : Has ctx (needed used) := ⟨hd, hl, fun f hf h hh hc => needs_closed _ _ funs_ordered f hf h hh hc⟩
  have m1 : fd ∈ needed used := needs_mem _ _ _ hfd (by rw [hn]; exact List.mem_map_of_mem hu)
  have m2 := C.closed _ m1 Core.chk (by mem) c1
  have m3 := C.closed _ m1 inn hin c2
  have m4 := C.closed _ m1 bs hbs c3
  have m5 := C.closed _ m4 Core.toint (by mem) c4
  have E0 : FnsOk ctx (.of [] []) := Fns.of_ok (by simp) (by simp)
  have S0 : (Fns.of [] []).Sep := Fns.of_sep (by simp)
  obtain ⟨F, h4, h5⟩ := one (g := "__safecc_fp_toint") (C.toint_calls m5) fun hF h => h3 hF h
  subst e2 e3
  exact ⟨m1, m2, (chk_ok S0).calls E0 hd (hl _ m2), (h2 S0).calls E0 hd (hl _ m3) (.inl p2) r2,
    h5.calls h4 hd (hl _ m4) (.inl p3) r3⟩

/-- Three functions by name. -/
theorem of3 {g g' : String} {w w' : PFn} (hc : CallsP ctx "__safecc_fp_chk" chkS) (h : CallsP ctx g w)
    (h' : CallsP ctx g' w') (n1 : (g == "__safecc_fp_chk") = false := by decide)
    (n2 : (g' == "__safecc_fp_chk") = false := by decide) (n3 : (g' == g) = false := by decide) :
    ∃ F : Fns, FnsOk ctx F ∧ F.Sep ∧ F.p "__safecc_fp_chk" = some chkS ∧ F.p g = some w ∧ F.p g' = some w' :=
  ⟨.of [("__safecc_fp_chk", chkS), (g, w), (g', w')] [], Fns.of_ok (by simpa using ⟨hc, h, h'⟩) (by simp),
    Fns.of_sep (by simp), by simp [Fns.of, List.lookup], by simp [Fns.of, List.lookup, n1],
    by simp [Fns.of, List.lookup, n2, n3]⟩

/-- A call of a checked conversion of the program: for an operand `a` within
the limits `p` and `n` it returns what the conversion does, and for another
it applies a division by zero. -/
theorem ck_calls (hd : DmOk ctx.dm) {used : List String} (hl : ∀ fd ∈ needed used, Linked ctx fd.name fd)
    {name base : String} {enc res : IntKind} {f : Format} (hs : (name, base, enc, res, f) ∈ ckSigs)
    (hu : name ∈ used) : CallsP ctx ("__safecc_fp_" ++ name) (ckS base enc res f) ∧
      ∀ m, Base ctx m → ∀ a p n : Nat, a < 2 ^ f.width → p < 2 ^ f.width → n < 2 ^ f.width →
        ¬ (a % 2 ^ (f.width - 1) < if a / 2 ^ (f.width - 1) = 0 then p else n) →
        ∃ q, ctx.funPtrs.lookup ("__safecc_fp_" ++ name) = some q ∧
          Traps (fun f => callFun ctx f (.function (.int res) [.int enc, .int enc, .int enc] false) (.ptr q)
            [.int enc a, .int enc p, .int enc n]) m := by
  simp only [ckSigs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
  rcases hs with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨m1, m2, h1, h2, h3⟩ := ck_parts hd hl (fd := Core.f2ic) (inn := Core.in32) (bs := Core.f2i)
      (g := "__safecc_fp_in32") (g' := "__safecc_fp_f2i")
      (n := "f2ic") (w' := wrapS "f2i" .llong [.uint]) hu (h2 := fun hF => in32_ok hF) (h3 := fun hF h => f2i_ok hF h)
    obtain ⟨F, e1, e2, e3, e4, e5⟩ := of3 h1 h2 h3
    refine ⟨(f2ic_ok e2 e3 e4 e5).calls e1 hd (hl _ m1), fun m hm a p n ha hp hn hl' => ?_⟩
    refine call_traps e1 hd (fd := Core.f2ic) (hl _ m1) (by decide) (by decide) hm
      (args := [.u32 a, .u32 p, .u32 n]) ⟨trivial, trivial, trivial, trivial⟩
      (by simpa [V.good] using ⟨ha, hp, hn⟩) fun env ρ fr m' hE hr => ?_
    refine ck_traps hd (hl _ m2) e1 (S := ⟨[], cells Core.f2ic.params [.u32 a, .u32 p, .u32 n]⟩) hE hr ?_
    have hin : (inS .uint binary32).val [.u32 a, .u32 p, .u32 n] = .i32 0 := by
      simp only [inS, V.val, List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast, ofProp, hl', ite_false]
    have hpre : (inS .uint binary32).pre [.u32 a, .u32 p, .u32 n] := ⟨a, p, n, rfl, ha, hp, hn⟩
    simp [ok, oks, ev, evs, lvI, readV, St.get?, binds, cells, List.lookup, Core.f2ic, e4, hin, hpre]
    rfl
  · obtain ⟨m1, m2, h1, h2, h3⟩ := ck_parts hd hl (fd := Core.f2uc) (inn := Core.in32) (bs := Core.f2u)
      (g := "__safecc_fp_in32") (g' := "__safecc_fp_f2u")
      (n := "f2uc") (w' := wrapS "f2u" .ullong [.uint]) hu (h2 := fun hF => in32_ok hF) (h3 := fun hF h => f2u_ok hF h)
    obtain ⟨F, e1, e2, e3, e4, e5⟩ := of3 h1 h2 h3
    refine ⟨(f2uc_ok e2 e3 e4 e5).calls e1 hd (hl _ m1), fun m hm a p n ha hp hn hl' => ?_⟩
    refine call_traps e1 hd (fd := Core.f2uc) (hl _ m1) (by decide) (by decide) hm
      (args := [.u32 a, .u32 p, .u32 n]) ⟨trivial, trivial, trivial, trivial⟩
      (by simpa [V.good] using ⟨ha, hp, hn⟩) fun env ρ fr m' hE hr => ?_
    refine ck_traps hd (hl _ m2) e1 (S := ⟨[], cells Core.f2uc.params [.u32 a, .u32 p, .u32 n]⟩) hE hr ?_
    have hin : (inS .uint binary32).val [.u32 a, .u32 p, .u32 n] = .i32 0 := by
      simp only [inS, V.val, List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast, ofProp, hl', ite_false]
    have hpre : (inS .uint binary32).pre [.u32 a, .u32 p, .u32 n] := ⟨a, p, n, rfl, ha, hp, hn⟩
    simp [ok, oks, ev, evs, lvI, readV, St.get?, binds, cells, List.lookup, Core.f2uc, e4, hin, hpre]
    rfl
  · obtain ⟨m1, m2, h1, h2, h3⟩ := ck_parts hd hl (fd := Core.d2ic) (inn := Core.in64) (bs := Core.d2i)
      (g := "__safecc_fp_in64") (g' := "__safecc_fp_d2i")
      (n := "d2ic") (w' := wrapS "d2i" .llong [.ullong]) hu (h2 := fun hF => in64_ok hF) (h3 := fun hF h => d2i_ok hF h)
    obtain ⟨F, e1, e2, e3, e4, e5⟩ := of3 h1 h2 h3
    refine ⟨(d2ic_ok e2 e3 e4 e5).calls e1 hd (hl _ m1), fun m hm a p n ha hp hn hl' => ?_⟩
    refine call_traps e1 hd (fd := Core.d2ic) (hl _ m1) (by decide) (by decide) hm
      (args := [.u64 a, .u64 p, .u64 n]) ⟨trivial, trivial, trivial, trivial⟩
      (by simpa [V.good] using ⟨ha, hp, hn⟩) fun env ρ fr m' hE hr => ?_
    refine ck_traps hd (hl _ m2) e1 (S := ⟨[], cells Core.d2ic.params [.u64 a, .u64 p, .u64 n]⟩) hE hr ?_
    have hin : (inS .ullong binary64).val [.u64 a, .u64 p, .u64 n] = .i32 0 := by
      simp only [inS, V.val, List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast, ofProp, hl', ite_false]
    have hpre : (inS .ullong binary64).pre [.u64 a, .u64 p, .u64 n] := ⟨a, p, n, rfl, ha, hp, hn⟩
    simp [ok, oks, ev, evs, lvI, readV, St.get?, binds, cells, List.lookup, Core.d2ic, e4, hin, hpre]
    rfl
  · obtain ⟨m1, m2, h1, h2, h3⟩ := ck_parts hd hl (fd := Core.d2uc) (inn := Core.in64) (bs := Core.d2u)
      (g := "__safecc_fp_in64") (g' := "__safecc_fp_d2u")
      (n := "d2uc") (w' := wrapS "d2u" .ullong [.ullong]) hu (h2 := fun hF => in64_ok hF) (h3 := fun hF h => d2u_ok hF h)
    obtain ⟨F, e1, e2, e3, e4, e5⟩ := of3 h1 h2 h3
    refine ⟨(d2uc_ok e2 e3 e4 e5).calls e1 hd (hl _ m1), fun m hm a p n ha hp hn hl' => ?_⟩
    refine call_traps e1 hd (fd := Core.d2uc) (hl _ m1) (by decide) (by decide) hm
      (args := [.u64 a, .u64 p, .u64 n]) ⟨trivial, trivial, trivial, trivial⟩
      (by simpa [V.good] using ⟨ha, hp, hn⟩) fun env ρ fr m' hE hr => ?_
    refine ck_traps hd (hl _ m2) e1 (S := ⟨[], cells Core.d2uc.params [.u64 a, .u64 p, .u64 n]⟩) hE hr ?_
    have hin : (inS .ullong binary64).val [.u64 a, .u64 p, .u64 n] = .i32 0 := by
      simp only [inS, V.val, List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast, ofProp, hl', ite_false]
    have hpre : (inS .ullong binary64).pre [.u64 a, .u64 p, .u64 n] := ⟨a, p, n, rfl, ha, hp, hn⟩
    simp [ok, oks, ev, evs, lvI, readV, St.get?, binds, cells, List.lookup, Core.d2uc, e4, hin, hpre]
    rfl

/-! ## The theorem -/

/-- The kind of the values of a floating type in the core program. -/
def encKind : FloatKind → IntKind
  | .float => .uint
  | _ => .ullong

/-- The kind through which a conversion to the integer kind `k` goes, as the
elaborator has it (`Elab.arithConvC`). -/
def viaKind (dm : DataModel) (k : IntKind) : IntKind :=
  if dm.isSigned k || dm.width k < 64 then .llong else .ullong

/-- The function that the elaborator calls for a checked conversion. -/
def ckName (dm : DataModel) (fk : FloatKind) (k : IntKind) : String :=
  (if fk = .float then "f" else "d") ++ "2" ++ if viaKind dm k = .llong then "ic" else "uc"

theorem ckName_sig (dm : DataModel) {fk : FloatKind} (hfk : fk = .float ∨ fk = .double) (k : IntKind) :
    ∃ base, (ckName dm fk k, base, encKind fk, viaKind dm k, Elab.Fp.format fk) ∈ ckSigs ∧
      ∀ a : Nat, Elab.Fp.evalInt base [(a : Int)] = (Ieee.toInt (Elab.Fp.format fk) a).bind fun v =>
        if dm.isSigned k || dm.width k < 64 then
          if -(2 ^ 63 : Int) ≤ v ∧ v < 2 ^ 63 then some (.llong, v) else none
        else if 0 ≤ v ∧ v < 2 ^ 64 then some (.ullong, v) else none := by
  unfold ckName viaKind
  rcases hfk with rfl | rfl <;> cases h : (dm.isSigned k || decide (dm.width k < 64))
  · exact ⟨"f2u", by decide, fun a => rfl⟩
  · exact ⟨"f2i", by decide, fun a => rfl⟩
  · exact ⟨"d2u", by decide, fun a => rfl⟩
  · exact ⟨"d2i", by decide, fun a => rfl⟩

/-- An encoding as an argument. -/
theorem enc_arg {fk : FloatKind} (hfk : fk = .float ∨ fk = .double) (n : Nat) :
    conc [] (toV (encKind fk) n) = .int (encKind fk) n ∧ (toV (encKind fk) n).val = n ∧
      (n < 2 ^ (Elab.Fp.format fk).width → (toV (encKind fk) n).good 0) := by
  rcases hfk with rfl | rfl
  · refine ⟨rfl, rfl, fun h => ?_⟩
    rw [show Elab.Fp.format .float = binary32 from rfl, w32] at h
    exact h
  · refine ⟨rfl, rfl, fun h => ?_⟩
    rw [show Elab.Fp.format .double = binary64 from rfl, w64] at h
    exact h

/-- Whether the kind `k` has a value, by its sign and its width
(§6.2.6.2p2). -/
theorem inRange_iff (dm : DataModel) (k : IntKind) (v : Int) : dm.inRange k v ↔
    if dm.isSigned k then -2 ^ (dm.width k - 1) ≤ v ∧ v < 2 ^ (dm.width k - 1)
      else 0 ≤ v ∧ v < (2 : Int) ^ dm.width k := by
  unfold DataModel.inRange DataModel.minValue DataModel.maxValue
  split <;> omega

/-- **The checked conversions to integer types** (§6.3.1.4p1). Let the
program contain the functions `needed used`, with the one that the elaborator
calls for the checked conversion from `float` or `double` (`fk`) to the integer
kind `k` (`Elab.fpChecks`) among those used. A call of it for the encoding `a`
and the limits of `k` ends, with enough fuel, unless there is no room for an
object or a frame, in one of two ways:

* the integral part `v` of the number is a value of `k`; the call returns `v`
  and leaves the memory as it was (`After`);
* the number has no integral part that is a value of `k`, or `a` encodes an
  infinity or a NaN: the behaviour of the conversion is undefined, and the
  call applies a division by zero (§6.5.5p5), where the checked semantics ends
  the program with the trap status. -/
theorem fp_checked (hd : DmOk ctx.dm) {used : List String}
    (hl : ∀ fd ∈ needed used, Linked ctx fd.name fd) {fk : FloatKind} (hfk : fk = .float ∨ fk = .double)
    {k : IntKind} (hk : 1 ≤ ctx.dm.width k ∧ ctx.dm.width k ≤ 64) (hu : ckName ctx.dm fk k ∈ used)
    {a : Nat} (ha : a < 2 ^ (Elab.Fp.format fk).width) :
    let f := Elab.Fp.format fk
    let res := viaKind ctx.dm k
    let enc := encKind fk
    let call := fun fuel p => callFun ctx fuel (.function (.int res) [.int enc, .int enc, .int enc] false) (.ptr p)
      [.int enc a, .int enc (limPos f (ctx.dm.isSigned k) (ctx.dm.width k)),
        .int enc (limNeg f (ctx.dm.isSigned k) (ctx.dm.width k))]
    ∃ p, ctx.funPtrs.lookup ("__safecc_fp_" ++ ckName ctx.dm fk k) = some p ∧ ∀ m, Base ctx m → ∃ N,
      (∀ fuel, N ≤ fuel → call fuel p m = .error .outOfMemory) ∨
      (∃ v m', Ieee.toInt f a = some v ∧ ctx.dm.inRange k v ∧
        (∀ fuel, N ≤ fuel → call fuel p m = .ok (.int res v, m')) ∧ After m m') ∨
      ((¬ ∃ v, Ieee.toInt f a = some v ∧ ctx.dm.inRange k v) ∧
        ∀ fuel, N ≤ fuel → call fuel p m = .error (.ub .divByZero)) := by
  intro f res enc call
  have hfs : Shape f := by rcases hfk with rfl | rfl <;> exact Fits.shape (by first | exact fits32 | exact fits64)
  have hb : ctx.dm.width k ≤ f.bias := by
    have : 64 ≤ f.bias := by rcases hfk with rfl | rfl <;> decide
    omega
  obtain ⟨base, hs, hev⟩ := ckName_sig ctx.dm hfk k
  obtain ⟨hc, ht⟩ := ck_calls hd hl hs hu
  have hlt := lim_lt hfs (ctx.dm.isSigned k) hk.1 hb
  have hlim := lim_iff hfs ha (sg := ctx.dm.isSigned k) hk.1 hb
  have hin : inLim f (ctx.dm.isSigned k) (ctx.dm.width k) a = true ↔
      a % 2 ^ (f.width - 1) < if a / 2 ^ (f.width - 1) = 0 then limPos f (ctx.dm.isSigned k) (ctx.dm.width k)
        else limNeg f (ctx.dm.isSigned k) (ctx.dm.width k) := by
    unfold inLim; simp only [beq_iff_eq, decide_eq_true_eq]
  simp only [← inRange_iff] at hlim
  rw [hin] at hlim
  by_cases h : a % 2 ^ (f.width - 1) < if a / 2 ^ (f.width - 1) = 0 then limPos f (ctx.dm.isSigned k) (ctx.dm.width k)
        else limNeg f (ctx.dm.isSigned k) (ctx.dm.width k)
  · obtain ⟨v, hv, hr⟩ := hlim.1 h
    have hr' := (inRange_iff ctx.dm k v).1 hr
    have he : Elab.Fp.evalInt base [(a : Int)] = some (res, v) := by
      rw [hev, hv]
      simp only [Option.bind_some]
      show _ = some (viaKind ctx.dm k, v)
      unfold viaKind
      have p1 : (2 : Int) ^ (ctx.dm.width k - 1) ≤ 2 ^ 63 := by
        have := pow_le (show ctx.dm.width k - 1 ≤ 63 by omega); exact_mod_cast this
      cases hsg : ctx.dm.isSigned k
      · rw [hsg] at hr'
        simp only [Bool.false_eq_true, ite_false] at hr'
        by_cases hw : ctx.dm.width k < 64
        · have p2 : (2 : Int) ^ ctx.dm.width k ≤ 2 ^ 63 := by
            have := pow_le (show ctx.dm.width k ≤ 63 by omega); exact_mod_cast this
          simp only [hw, decide_true, Bool.or_true, ite_true]
          rw [ite_eq_left (by omega)]
        · have e : ctx.dm.width k = 64 := by omega
          rw [e] at hr'
          simp only [hw, decide_false, Bool.or_false, Bool.false_eq_true, ite_false]
          rw [ite_eq_left (by omega)]
      · rw [hsg] at hr'
        simp only [ite_true] at hr'
        simp only [Bool.true_or, ite_true]
        rw [ite_eq_left (by omega)]
    obtain ⟨p, hp, hcall⟩ := hc
    refine ⟨p, hp, fun m hm => ?_⟩
    have hargs := fun n => enc_arg hfk n
    have := hcall m m.frames [] [] m (.start hm) [toV enc a, toV enc (limPos f (ctx.dm.isSigned k) (ctx.dm.width k)),
      toV enc (limNeg f (ctx.dm.isSigned k) (ctx.dm.width k))]
      ⟨_, _, _, rfl, ha, hlt.1, hlt.2, h, v, he⟩ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨(hargs _).2.2 ha, (hargs _).2.2 hlt.1, (hargs _).2.2 hlt.2⟩)
    have hval : (ckS base enc res f).val [toV enc a, toV enc (limPos f (ctx.dm.isSigned k) (ctx.dm.width k)),
        toV enc (limNeg f (ctx.dm.isSigned k) (ctx.dm.width k))] = toV res v := by
      have : (toV enc a).val = a := (hargs a).2.1
      simp only [ckS, List.getD_cons_zero, this, he]
    have hc' := toV_conc [] he
    rw [← hval] at hc'
    simp only [List.map_cons, List.map_nil] at this
    rw [show conc [] (toV enc a) = _ from (hargs _).1, show conc [] (toV enc (limPos _ _ _)) = _ from (hargs _).1,
      show conc [] (toV enc (limNeg _ _ _)) = _ from (hargs _).1] at this
    obtain ⟨N, h | ⟨r, m', h, rfl, -, h'⟩⟩ := this
    · exact ⟨N, .inl h⟩
    · exact ⟨N, .inr (.inl ⟨v, m', hv, hr, fun fuel hf => (h fuel hf).trans (by rw [hc']), h'.done rfl⟩)⟩
  · obtain ⟨p, hp, -⟩ := id hc
    refine ⟨p, hp, fun m hm => ?_⟩
    obtain ⟨q, hq, N, h' | h'⟩ := ht m hm a _ _ ha hlt.1 hlt.2 h
    all_goals rw [hp] at hq; cases hq
    · exact ⟨N, .inl h'⟩
    · exact ⟨N, .inr (.inr ⟨fun hx => h (hlim.2 hx), h'⟩)⟩

/-- **A program with run-time checks converts to integer types as the model
says, or traps**: `fp_checked` for the core program `p` that the elaborator
gives for some translation units, for either target, in every memory in which
its functions can be called (`Base`, as that of start-up is). -/
theorem fp_program_checked {t : Target} (ht : t = .rv64 ∨ t = .rv32) {tus : List (String × Ast.TransUnit)}
    {guard conv : Bool} {p p0 : Program} {used : List String} (h : Elab.elabProgram t tus guard conv = .ok p)
    (h0 : Elab.elabUnits t.dataModel tus guard conv = .ok (p0, used))
    (hn : (p.funs.map (·.name)).Nodup) {pf : Platform} {ctx : Ctx Stmt} {m0 : Mem} {mainPtr : Pointer}
    (hs : startProgram t p pf = .ok (ctx, m0, mainPtr)) {fk : FloatKind} (hfk : fk = .float ∨ fk = .double)
    {k : IntKind} (hu : ckName ctx.dm fk k ∈ used) {a : Nat} (ha : a < 2 ^ (Elab.Fp.format fk).width) :
    let f := Elab.Fp.format fk
    let res := viaKind ctx.dm k
    let enc := encKind fk
    let call := fun fuel q => callFun ctx fuel (.function (.int res) [.int enc, .int enc, .int enc] false) (.ptr q)
      [.int enc a, .int enc (limPos f (ctx.dm.isSigned k) (ctx.dm.width k)),
        .int enc (limNeg f (ctx.dm.isSigned k) (ctx.dm.width k))]
    Base ctx m0 ∧ ∃ q, ctx.funPtrs.lookup ("__safecc_fp_" ++ ckName ctx.dm fk k) = some q ∧
      ∀ m, Base ctx m → ∃ N,
      (∀ fuel, N ≤ fuel → call fuel q m = .error .outOfMemory) ∨
      (∃ v m', Ieee.toInt f a = some v ∧ ctx.dm.inRange k v ∧
        (∀ fuel, N ≤ fuel → call fuel q m = .ok (.int res v, m')) ∧ After m m') ∨
      ((¬ ∃ v, Ieee.toInt f a = some v ∧ ctx.dm.inRange k v) ∧
        ∀ fuel, N ≤ fuel → call fuel q m = .error (.ub .divByZero)) := by
  have hx : t.xlen ≤ 8 * t.dataModel.sizeofPointer := by rcases ht with rfl | rfl <;> decide
  have hd : DmOk t.dataModel := by
    rcases ht with rfl | rfl
    · exact dmOk_lp64
    · exact dmOk_ilp32
  obtain ⟨e, hb, hl⟩ := startProgram_linked hx hn hs
  have hk : 1 ≤ ctx.dm.width k ∧ ctx.dm.width k ≤ 64 := by
    rw [e]; rcases ht with rfl | rfl <;> cases k <;> decide
  exact ⟨hb, fp_checked (e ▸ hd) (fun fd hfd => hl fd (elabProgram_needed h h0 fd hfd)) hfk hk hu ha⟩

end safecc.Front.Fp
