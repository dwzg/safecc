-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Wrap

/-!
# Sums and products of normal numbers

`__safecc_fp_add64` and `__safecc_fp_mul64` compute the sum and the product of two `double`s, which are normal numbers
almost always, without the steps that only other operands need: no class, no search for the leading digit but by one or
two places, and no subnormal result. Where an operand or the result is no such number they call the functions for every
format (`safecc.Front.Fp.Code3`, `Code4`). Here is the proof that both ways give what the model says (`Ieee.add`,
`Ieee.mul`): a number with its leading digit in place is rounded by looking at its last four digits (`round_pack`).
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Ieee

/-- **A number with its leading digit in place** is rounded by looking at its last four digits: `m` has three digits
more than the precision of `double`, and a carry out of the fraction moves into the exponent, up to infinity. -/
theorem round_pack (neg : Bool) {m e : Nat} (h1 : 2 ^ 55 ≤ m) (h2 : m < 2 ^ 56) (he : 1 ≤ e) (he' : e ≤ 2046) :
    round binary64 neg m ((e : Int) - 1078) = binary64.sign neg +
      ((e - 1) * 2 ^ 52 + m / 8 + if 11 < m % 16 ∨ 4 < m % 8 then 1 else 0) := by
  have hm : m ≠ 0 := by omega
  have hl : m.log2 = 55 := log2_eq h1 h2
  have ht : topOf binary64 m ((e : Int) - 1078) = (e : Int) - 1023 := by
    unfold topOf; rw [hl, show binary64.emin = -1022 from rfl]; omega
  rw [round_eq _ _ hm, ht, show ((binary64.mbits : Nat) : Int) = 52 from rfl]
  have hr : mantOf m ((e : Int) - 1078) ((e : Int) - 1023 - 52) =
      m / 8 + if 11 < m % 16 ∨ 4 < m % 8 then 1 else 0 := by
    unfold mantOf rne
    rw [ite_eq_right (by omega), show ((e : Int) - 1023 - 52 - ((e : Int) - 1078)).toNat = 3 by omega]
    simp only [show (2 : Nat) ^ 3 = 8 from rfl, show (2 : Nat) ^ (3 - 1) = 4 from rfl]
    split <;> split <;> omega
  rw [hr]
  have hx : (if 11 < m % 16 ∨ 4 < m % 8 then 1 else 0) ≤ 1 := by split <;> omega
  generalize (if 11 < m % 16 ∨ 4 < m % 8 then 1 else 0) = x at *
  unfold packOf
  rw [show ((e : Int) - 1023 + (binary64.bias : Nat) - 1).toNat = e - 1 by
      rw [show binary64.bias = 1023 from rfl]; omega,
    show binary64.mbits = 52 from rfl, show binary64.emask = 2047 from rfl, Nat.add_assoc]
  split
  · unfold Format.inf
    simp only [show binary64.mbits = 52 from rfl, show binary64.emask = 2047 from rfl]
    omega
  · rfl

/-! ## Sums of normal numbers -/

/-- The digits of a normal number with the leading one, and three more places. -/
def man8 (a : Nat) : Nat := (a % 2 ^ 52 + 2 ^ 52) * 8
/-- The exponent field. -/
def exp64 (a : Nat) : Nat := a / 2 ^ 52 % 2 ^ 11
/-- Neither zero, subnormal, infinite nor a NaN. -/
def Norm (a : Nat) : Prop := 1 ≤ exp64 a ∧ exp64 a ≤ 2046

theorem man8_bounds (a : Nat) : 2 ^ 55 ≤ man8 a ∧ man8 a < 2 ^ 56 := by unfold man8; omega

theorem Norm.fields {a : Nat} (h : Norm a) : clsF binary64 a = 0 ∧ manF binary64 a = a % 2 ^ 52 + 2 ^ 52 ∧
    exF binary64 a = (exp64 a : Int) - 1075 := by
  have e : expF binary64 a = exp64 a := rfl
  have h1 : ¬ (exp64 a = binary64.emask) := by rw [show binary64.emask = 2047 from rfl]; have := h.2; omega
  have h2 : ¬ (exp64 a = 0) := by have := h.1; omega
  refine ⟨?_, ?_, ?_⟩
  · unfold clsF; rw [e, ite_eq_right h1]
  · unfold manF; rw [e, ite_eq_right (by simp [h1, h2])]; rfl
  · unfold exF; rw [e, ite_eq_right (by simp [h1, h2])]
    rw [show binary64.bias = 1023 from rfl, show binary64.mbits = 52 from rfl]; omega

/-- What `round_pack` gives. -/
def packed (neg : Bool) (m e : Nat) : Nat :=
  binary64.sign neg + ((e - 1) * 2 ^ 52 + m / 8 + if 11 < m % 16 ∨ 4 < m % 8 then 1 else 0)

/-- The sum of normal numbers, the first of which has the greater exponent, from their digits. -/
theorem add_norm {a b : Nat} (wa : a < 2 ^ 64) (wb : b < 2 ^ 64) (ha : Norm a) (hb : Norm b)
    (he : exp64 b ≤ exp64 a) :
    Ieee.add binary64 a b = addR binary64 (signF binary64 a == 1) (signF binary64 b == 1)
      (a % 2 ^ 52 + 2 ^ 52) (b % 2 ^ 52 + 2 ^ 52) ((exp64 a : Int) - 1075) (exp64 a - exp64 b) := by
  obtain ⟨a1, a2, a3⟩ := ha.fields
  obtain ⟨b1, b2, b3⟩ := hb.fields
  rw [add_cases (IsF.fits (.inr rfl)).shape wa wb, a1, b1, a2, b2, a3, b3]
  simp only [show ¬ ((0 : Nat) = 2 ∨ (0 : Nat) = 2) by decide, show ¬ ((0 : Nat) = 1) by decide, ite_false]
  exact addR_eq binary64 _ _ (by omega)
    (by rw [show binary64.mbits = 52 from rfl]; omega) (fun _ => by rw [show binary64.mbits = 52 from rfl]; omega)

/-- With the same sign: the digits may need one place more. -/
theorem add_same {a b : Nat} (wa : a < 2 ^ 64) (wb : b < 2 ^ 64) (ha : Norm a) (hb : Norm b)
    (he : exp64 b ≤ exp64 a) (hs : signF binary64 a = signF binary64 b) (ht : exp64 a ≤ 2045)
    {M : Nat} (hM : man8 a + jam (man8 b) (exp64 a - exp64 b) = M) :
    Ieee.add binary64 a b = if 2 ^ 56 ≤ M then packed (signF binary64 a == 1) (M / 2 ||| M % 2) (exp64 a + 1)
      else packed (signF binary64 a == 1) M (exp64 a) := by
  have h1 := man8_bounds a
  have h2 := man8_bounds b
  have hj : jam (man8 b) (exp64 a - exp64 b) ≤ man8 b + 1 := by
    have := Nat.div_le_self (man8 b) (2 ^ (exp64 a - exp64 b))
    unfold jam; split <;> omega
  have h3 := ha.1
  rw [add_norm wa wb ha hb he, hs]
  unfold addR
  rw [ite_eq_left rfl]
  show round _ _ (man8 a + jam (man8 b) _) _ = _
  rw [hM]
  split
  · rename_i h
    have e1 := jam_or M 1
    have hb : (if M % 2 ^ 1 ≠ 0 then 1 else 0) = M % 2 := by split <;> omega
    rw [hb] at e1
    have hl : M / 2 ≤ jam M 1 ∧ jam M 1 ≤ M / 2 + 1 := by unfold jam; split <;> omega
    have hu : jam M 1 < 2 ^ 56 := by unfold jam; split <;> omega
    rw [round_jam binary64 _ (d := 1) _ (.inr (by rw [show binary64.mbits = 52 from rfl]; omega)),
      show ((exp64 a : Int) - 1075 - 3 + (1 : Nat)) = ((exp64 a + 1 : Nat) : Int) - 1078 by omega,
      round_pack _ (by omega) hu (by omega) (by omega), show M / 2 ||| M % 2 = jam M 1 from e1]
    rfl
  · rw [show ((exp64 a : Int) - 1075 - 3) = (exp64 a : Int) - 1078 by omega,
      round_pack _ (by omega) (by omega) h3 (by omega)]
    rfl

/-- With different signs, and the first number the greater one: no digit is lost, or one. -/
theorem add_diff {a b : Nat} (wa : a < 2 ^ 64) (wb : b < 2 ^ 64) (ha : Norm a) (hb : Norm b)
    (he : exp64 b ≤ exp64 a) (hs : signF binary64 a ≠ signF binary64 b)
    {M : Nat} (hM : jam (man8 b) (exp64 a - exp64 b) + M = man8 a) :
    (2 ^ 55 ≤ M → Ieee.add binary64 a b = packed (signF binary64 a == 1) M (exp64 a)) ∧
    (2 ^ 54 ≤ M → M < 2 ^ 55 → 1 < exp64 a →
      Ieee.add binary64 a b = packed (signF binary64 a == 1) (M * 2) (exp64 a - 1)) := by
  have h1 := man8_bounds a
  have h3 := ha.1
  have h4 := ha.2
  have hs' : ¬ ((signF binary64 a == 1) = (signF binary64 b == 1)) := fun h =>
    hs ((beq_one (signF_lt _ _) (signF_lt _ _)).1 h)
  have key : 0 < M → Ieee.add binary64 a b = round binary64 (signF binary64 a == 1) M ((exp64 a : Int) - 1078) := by
    intro h0
    rw [add_norm wa wb ha hb he]
    unfold addR
    rw [ite_eq_right hs']
    show (if jam (man8 b) _ < man8 a then round _ _ (man8 a - jam (man8 b) _) _ else _) = _
    rw [ite_eq_left (by omega), show man8 a - jam (man8 b) (exp64 a - exp64 b) = M by omega]
    congr 1; omega
  refine ⟨fun h => ?_, fun h h' he1 => ?_⟩
  · rw [key (by omega), round_pack _ h (by omega) h3 (by omega)]; rfl
  · rw [key (by omega), ← round_scale binary64 _ M 1,
      show ((exp64 a : Int) - 1078 - (1 : Nat)) = ((exp64 a - 1 : Nat) : Int) - 1078 by omega,
      show M * 2 ^ 1 = M * 2 from rfl, round_pack _ (by omega) (by omega) (by omega) (by omega)]
    rfl

/-! ## The function for sums -/

theorem add_comm64 {a b : Nat} (wa : a < 2 ^ 64) (wb : b < 2 ^ 64) :
    Ieee.add binary64 a b = Ieee.add binary64 b a := by
  have hf := (IsF.fits (f := binary64) (.inr rfl)).shape
  rw [add_cases hf wa wb, add_cases hf wb wa]
  by_cases h2 : clsF binary64 a = 2 ∨ clsF binary64 b = 2
  · rw [ite_eq_left h2, ite_eq_left h2.symm]
  have h2' : ¬ (clsF binary64 b = 2 ∨ clsF binary64 a = 2) := fun h => h2 h.symm
  rw [ite_eq_right h2, ite_eq_right h2']
  by_cases a1 : clsF binary64 a = 1
  · rw [ite_eq_left a1]
    by_cases b1 : clsF binary64 b = 1
    · rw [ite_eq_left b1]
      -- two infinities: with the same sign they are equal
      by_cases hs : signF binary64 a = signF binary64 b
      · rw [ite_eq_right (fun h => h.2 hs), ite_eq_right (fun h => h.2 hs.symm)]
        have m1 := ((cls_mag hf a).2.1).1 a1
        have m2 := ((cls_mag hf b).2.1).1 b1
        unfold magF at m1 m2
        unfold signF at hs
        simp only [show binary64.mbits + binary64.ebits = 63 from rfl] at *
        omega
      · rw [ite_eq_left ⟨b1, hs⟩, ite_eq_left ⟨a1, fun h => hs h.symm⟩]
    · rw [ite_eq_right (fun h => b1 h.1), ite_eq_right b1, ite_eq_left a1]
  · rw [ite_eq_right a1]
    by_cases b1 : clsF binary64 b = 1
    · rw [ite_eq_left b1, ite_eq_left b1, ite_eq_right (fun h => a1 h.1)]
    · rw [ite_eq_right b1, ite_eq_right b1, ite_eq_right a1, addFin_comm]

theorem sign64 {s : Nat} (hs : s < 2) : binary64.sign (s == 1) = s * 9223372036854775808 := by
  have : s = 0 ∨ s = 1 := by omega
  rcases this with rfl | rfl <;> rfl

/-- The objects of `add64`. -/
def fastSt (a b : Nat) (s t e k m n d : Option V) : St :=
  ⟨[], [⟨.int .ullong, some (.u64 a)⟩, ⟨.int .ullong, some (.u64 b)⟩, ⟨.int .uint, s⟩, ⟨.int .uint, t⟩, ⟨.int .uint, e⟩,
    ⟨.int .uint, k⟩, ⟨.int .ullong, m⟩, ⟨.int .ullong, n⟩, ⟨.int .int, d⟩]⟩

/-- What the code for sums is proved with: it gives the sum of its parameters. -/
theorem add64_wp {F : Fns} (hF : F.Sep) (h : F.p "__safecc_fp_add" = some addS) {a b : Nat}
    (wa : a < 18446744073709551616) (wb : b < 18446744073709551616) :
    wp F Core.add64.body (binds 0 Core.add64.params []) ⟨[], cells Core.add64.params [.u64 a, .u64 b]⟩
      fun o S => o = .ret (.u64 (Ieee.add binary64 a b)) ∧ S.O = [] := by
  have f63 : ∀ x : Nat, x &&& 9223372036854775807 = x % 9223372036854775808 := fun x => and_mask (n := 63) rfl
  have f11 : ∀ x : Nat, x &&& 2047 = x % 2048 := fun x => and_mask (n := 11) rfl
  have f52 : ∀ x : Nat, x &&& 4503599627370495 = x % 4503599627370496 := fun x => and_mask (n := 52) rfl
  have f4 : ∀ x : Nat, x &&& 15 = x % 16 := fun x => and_mask (n := 4) rfl
  have f3 : ∀ x : Nat, x &&& 7 = x % 8 := fun x => and_mask (n := 3) rfl
  have f1 : ∀ x : Nat, x &&& 1 = x % 2 := fun x => and_mask (n := 1) rfl
  have fo : ∀ x : Nat, x % 4503599627370496 ||| 4503599627370496 = x % 4503599627370496 + 4503599627370496 :=
    fun x => or_disj (n := 52) (Nat.mod_lt _ (by decide))
  unfold Core.add64
  refine wp_block (by decide) ?_
  vc
  refine wp_uninit 2 (by vc) ?_
  refine wp_uninit 3 (by vc) ?_
  refine wp_uninit 4 (by vc) ?_
  refine wp_uninit 5 (by vc) ?_
  refine wp_uninit 6 (by vc) ?_
  refine wp_uninit 7 (by vc) ?_
  refine wp_uninit 8 (by vc) ?_
  vc
  generalize hR : Ieee.add binary64 a b = R
  refine wp_seq (fun S' => ∃ a b m, S' = fastSt a b none none none none m none none ∧ a < 18446744073709551616 ∧
    b < 18446744073709551616 ∧ b % 9223372036854775808 ≤ a % 9223372036854775808 ∧
    Ieee.add binary64 a b = R) ?_ ?_
  · refine wp_ite hF (a % 9223372036854775808 < b % 9223372036854775808) (by vc [f63]) (fun h1 => ?_) (fun h1 => ?_)
    · refine wp_let hF 6 (.u64 a) (by vc) ?_
      vc
      refine wp_let hF 0 (.u64 b) (by vc) ?_
      vc
      refine wp_set hF 1 (.u64 a) (by vc) ?_
      exact ⟨b, a, ⟨_, rfl⟩, wb, wa, by omega, by rw [add_comm64 wb wa]; exact hR⟩
    · exact ⟨a, b, _, rfl, wa, wb, by omega, hR⟩
  clear hR wa wb
  rintro _ ⟨a, b, m0, rfl, wa, wb, hab, rfl⟩
  have sa : signF binary64 a = a / 9223372036854775808 := by
    unfold signF; rw [show binary64.mbits + binary64.ebits = 63 from rfl]; omega
  have sb : signF binary64 b = b / 9223372036854775808 := by
    unfold signF; rw [show binary64.mbits + binary64.ebits = 63 from rfl]; omega
  have ea : a / 4503599627370496 % 4294967296 % 2048 = exp64 a := by unfold exp64; omega
  have eb : b / 4503599627370496 % 4294967296 % 2048 = exp64 b := by unfold exp64; omega
  have hk : exp64 b ≤ exp64 a := by unfold exp64; omega
  have hsa : a / 9223372036854775808 < 2 := by omega
  have hsb : b / 9223372036854775808 < 2 := by omega
  unfold fastSt
  refine wp_let hF 2 (.u32 (a / 9223372036854775808)) (by vc; omega) ?_
  vc
  refine wp_let hF 3 (.u32 (b / 9223372036854775808)) (by vc; omega) ?_
  vc
  refine wp_let hF 4 (.u32 (exp64 a)) (by vc [f11, ea]) ?_
  vc
  refine wp_let hF 5 (.u32 (exp64 b)) (by vc [f11, eb]) ?_
  vc
  have gen : ∀ {A : Nat}, A = Ieee.add binary64 a b → addS.pre [.u64 a, .u64 b, .i32 52, .i32 11] ∧
      addS.val [.u64 a, .u64 b, .i32 52, .i32 11] = .u64 A := fun hA => by
    subst hA; exact ⟨⟨okF64, by rw [fmt64, w64]; exact wa, by rw [fmt64, w64]; exact wb⟩, rfl⟩
  refine wp_ifret hF (exp64 b = 0 ∨ 2045 < exp64 a) (.u64 (Ieee.add binary64 a b)) (by vc; omega)
    (fun _ => ⟨by vc [h, gen rfl]; rfl, by vc⟩) (fun h1 => ?_)
  have na : Norm a := ⟨by omega, by omega⟩
  have nb : Norm b := ⟨by omega, by omega⟩
  obtain ⟨a1, a2⟩ := man8_bounds a
  obtain ⟨b1, b2⟩ := man8_bounds b
  refine wp_let hF 6 (.u64 (man8 a)) (by vc [f52, fo]; unfold man8; omega) ?_
  vc
  refine wp_let hF 7 (.u64 (man8 b)) (by vc [f52, fo]; unfold man8; omega) ?_
  vc
  refine wp_let hF 8 (.i32 (exp64 a - exp64 b : Nat)) (by vc; rw [wsub_le hk (by omega)]; exact ⟨by omega, rfl⟩) ?_
  vc
  have hD : exp64 a - exp64 b ≤ 2047 := by have := na.2; omega
  -- the smaller number, moved to the place of the greater one
  refine wp_seq (fun S' => S' = fastSt a b (some (.u32 (a / 9223372036854775808))) (some (.u32 (b / 9223372036854775808)))
    (some (.u32 (exp64 a))) (some (.u32 (exp64 b))) (some (.u64 (man8 a)))
    (some (.u64 (jam (man8 b) (exp64 a - exp64 b)))) (some (.i32 (exp64 a - exp64 b : Nat)))) ?_ ?_
  · generalize exp64 a - exp64 b = D at *
    refine wp_ite hF (56 < D) (by vc <;> omega) (fun h2 => ?_) (fun h2 => ?_)
    · have h64 : man8 b < 2 ^ D := Nat.lt_of_lt_of_le b2 (Nat.pow_le_pow_right (by decide) (by omega))
      refine wp_set hF 7 (.u64 (jam (man8 b) D)) (by
        vc [fastSt, jam, Nat.div_eq_of_lt h64, Nat.mod_eq_of_lt h64] <;> omega) ?_
      rfl
    refine wp_ite hF (D ≠ 0) (by vc <;> omega) (fun h3 => ?_) (fun h3 => ?_)
    · have hma : man8 b &&& 2 ^ D - 1 = man8 b % 2 ^ D := and_mask rfl
      refine wp_set hF 7 (.u64 (jam (man8 b) D)) (by
        vc [fastSt, mask64 (show D < 64 by omega), hma, ← jam_or]
        refine ⟨by omega, ?_⟩
        by_cases h0 : man8 b % 2 ^ D = 0 <;> simp [h0]) ?_
      rfl
    · have : D = 0 := by omega
      subst this
      vc [fastSt, jam_zero, wp]
  rintro _ rfl
  have hj : 1 ≤ jam (man8 b) (exp64 a - exp64 b) ∧ jam (man8 b) (exp64 a - exp64 b) ≤ man8 b + 1 := by
    have := Nat.div_le_self (man8 b) (2 ^ (exp64 a - exp64 b))
    refine ⟨Nat.pos_of_ne_zero (jam_ne_zero (by omega)), ?_⟩
    unfold jam; split <;> omega
  have hja : jam (man8 b) (exp64 a - exp64 b) ≤ man8 a := by
    by_cases h0 : exp64 a = exp64 b
    · rw [h0, Nat.sub_self, jam_zero]
      have e1 : a % 9223372036854775808 = exp64 a * 4503599627370496 + a % 4503599627370496 := by unfold exp64; omega
      have e2 : b % 9223372036854775808 = exp64 b * 4503599627370496 + b % 4503599627370496 := by unfold exp64; omega
      have h3 : b % 4503599627370496 ≤ a % 4503599627370496 := by omega
      exact Nat.mul_le_mul_right 8 (Nat.add_le_add_right h3 _)
    · obtain ⟨d, hd⟩ : ∃ d, exp64 a - exp64 b = d + 1 := ⟨exp64 a - exp64 b - 1, by omega⟩
      rw [hd]
      have h3 : man8 b / 2 ^ (d + 1) ≤ man8 b / 2 := by
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]; exact Nat.div_le_self ..
      unfold jam; split <;> omega
  have same := @add_same a b wa wb na nb hk
  have diff := @add_diff a b wa wb na nb hk
  rw [sa, sb] at same diff
  generalize jam (man8 b) (exp64 a - exp64 b) = j at *
  -- the sum or the difference, with its leading digit in place
  refine wp_seq (fun S' => ∃ M E n, S' = fastSt a b (some (.u32 (a / 9223372036854775808)))
    (some (.u32 (b / 9223372036854775808))) (some (.u32 E)) (some (.u32 (exp64 b))) (some (.u64 M)) n
    (some (.i32 (exp64 a - exp64 b : Nat))) ∧ 2 ^ 55 ≤ M ∧ M < 2 ^ 56 ∧ 1 ≤ E ∧ E ≤ 2046 ∧
    Ieee.add binary64 a b = packed (a / 9223372036854775808 == 1) M E) ?_ ?_
  · refine wp_ite hF (a / 9223372036854775808 = b / 9223372036854775808) (by vc [fastSt]) (fun h2 => ?_) (fun h2 => ?_)
    · refine wp_letop 6 (.u64 (man8 a + j)) (by vc [fastSt] <;> omega) ?_
      vc [fastSt]
      have hs := same h2 (by omega) rfl
      refine wp_ite hF (2 ^ 56 ≤ man8 a + j) (by vc <;> omega) (fun h3 => ?_) (fun h3 => ?_)
      · rw [ite_eq_left h3] at hs
        have e1 := jam_or (man8 a + j) 1
        have e2 : (if (man8 a + j) % 2 ^ 1 ≠ 0 then 1 else 0) = (man8 a + j) % 2 := by split <;> omega
        rw [e2] at e1
        have hl : (man8 a + j) / 2 ≤ jam (man8 a + j) 1 ∧ jam (man8 a + j) 1 < 2 ^ 56 := by
          unfold jam; split <;> omega
        refine wp_let hF 6 (.u64 ((man8 a + j) / 2 ||| (man8 a + j) % 2)) (by vc [f1]) ?_
        vc
        refine wp_op 4 (.u32 (exp64 a + 1)) (by vc <;> omega) ?_
        refine ⟨_, _, ⟨_, rfl⟩, ?_, ?_, by omega, by omega, hs⟩
        · rw [show (man8 a + j) / 2 ||| (man8 a + j) % 2 = jam (man8 a + j) 1 from e1]; omega
        · rw [show (man8 a + j) / 2 ||| (man8 a + j) % 2 = jam (man8 a + j) 1 from e1]; exact hl.2
      · rw [ite_eq_right h3] at hs
        exact ⟨_, _, ⟨_, rfl⟩, by omega, by omega, by omega, by omega, hs⟩
    · obtain ⟨M, hM⟩ : ∃ M, j + M = man8 a := ⟨man8 a - j, by omega⟩
      obtain ⟨d1, d2⟩ := diff h2 hM
      refine wp_letop 6 (.u64 M) (by vc [fastSt]; rw [wsub_le hja (by omega)]; omega) ?_
      vc [fastSt]
      refine wp_ite hF (M < 2 ^ 55) (by vc <;> omega) (fun h3 => ?_) (fun h3 => ?_)
      · refine wp_ifret hF (M < 2 ^ 54 ∨ exp64 a = 1) (.u64 (Ieee.add binary64 a b)) (by vc <;> omega)
          (fun _ => ⟨by vc [h, gen rfl]; rfl, by vc⟩) (fun h4 => ?_)
        refine wp_letop 6 (.u64 (M * 2)) (by vc <;> omega) ?_
        vc
        refine wp_op 4 (.u32 (exp64 a - 1)) (by vc; rw [wsub_le (by omega) (by omega)]) ?_
        exact ⟨_, _, ⟨_, rfl⟩, by omega, by omega, by omega, by omega, d2 (by omega) h3 (by omega)⟩
      · exact ⟨_, _, ⟨_, rfl⟩, by omega, by omega, by omega, by omega, d1 (by omega)⟩
  -- the last digits, and the encoding
  rintro _ ⟨M, E, n, rfl, hM, hM', hE, hE', hr⟩
  rw [hr]
  unfold packed
  rw [sign64 hsa]
  generalize a / 9223372036854775808 = s at *
  refine wp_let hF 5 (.u32 (M % 16)) (by vc [fastSt, f4] <;> omega) ?_
  vc [fastSt]
  refine wp_letop 6 (.u64 (M / 8)) (by vc) ?_
  vc
  refine wp_seq (fun S' => S' = fastSt a b (some (.u32 s)) (some (.u32 (b / 9223372036854775808)))
    (some (.u32 E)) (some (.u32 (M % 16)))
    (some (.u64 (M / 8 + if 11 < M % 16 ∨ 4 < M % 8 then 1 else 0))) n (some (.i32 (exp64 a - exp64 b : Nat)))) ?_ ?_
  · refine wp_ite hF (11 < M % 16 ∨ 4 < M % 8) (by vc [f3] <;> omega) (fun h2 => ?_) (fun h2 => ?_)
    · refine wp_op 6 (.u64 (M / 8 + 1)) (by vc <;> omega) ?_
      rw [ite_eq_left h2]; rfl
    · rw [ite_eq_right h2]; rfl
  rintro _ rfl
  have hx : (if 11 < M % 16 ∨ 4 < M % 8 then 1 else 0) ≤ 1 := by split <;> omega
  generalize (if 11 < M % 16 ∨ 4 < M % 8 then 1 else 0) = x at *
  have hw : wsub 4294967296 E 1 = E - 1 := wsub_le hE (by omega)
  refine wp_letop 6 (.u64 (s * 9223372036854775808 + ((E - 1) * 2 ^ 52 + M / 8 + x))) (by vc [fastSt, hw] <;> omega) ?_
  vc [fastSt]
  exact wp_ret hF (.u64 (s * 9223372036854775808 + ((E - 1) * 2 ^ 52 + M / 8 + x))) (by vc) (by vc)

/-! ## The function for products -/

/-- Rounding with the leading digit in place, or one place above it. -/
theorem round_pack2 (neg : Bool) {M e : Nat} (h1 : 2 ^ 55 ≤ M) (h2 : M < 2 ^ 57) (he : 1 ≤ e) (he' : e ≤ 2045) :
    round binary64 neg M ((e : Int) - 1078) =
      if 2 ^ 56 ≤ M then packed neg (M / 2 ||| M % 2) (e + 1) else packed neg M e := by
  split
  · rename_i h
    have e1 := jam_or M 1
    have hb : (if M % 2 ^ 1 ≠ 0 then 1 else 0) = M % 2 := by split <;> omega
    rw [hb] at e1
    have hl : M / 2 ≤ jam M 1 ∧ jam M 1 < 2 ^ 56 := by unfold jam; split <;> omega
    rw [round_jam binary64 _ (d := 1) _ (.inr (by rw [show binary64.mbits = 52 from rfl]; omega)),
      show ((e : Int) - 1078 + (1 : Nat)) = ((e + 1 : Nat) : Int) - 1078 by omega,
      round_pack _ (by omega) hl.2 (by omega) (by omega), show M / 2 ||| M % 2 = jam M 1 from e1]
    rfl
  · rw [round_pack _ h1 (by omega) he (by omega)]; rfl

/-- The product of normal numbers, from that of their digits. -/
theorem mul_norm {a b P : Nat} (ha : Norm a) (hb : Norm b) (h1 : 1024 ≤ exp64 a + exp64 b)
    (hP : (a % 2 ^ 52 + 2 ^ 52) * (b % 2 ^ 52 + 2 ^ 52) = P) (hl : 2 ^ 104 ≤ P) :
    Ieee.mul binary64 a b = round binary64 ((signF binary64 a == 1) != (signF binary64 b == 1)) (jam P 49)
      (((exp64 a + exp64 b - 1023 : Nat) : Int) - 1078) := by
  obtain ⟨a1, a2, a3⟩ := ha.fields
  obtain ⟨b1, b2, b3⟩ := hb.fields
  rw [mul_cases (IsF.fits (.inr rfl)).shape, a1, b1, a2, b2, a3, b3, hP]
  simp only [show ¬ ((0 : Nat) = 2 ∨ (0 : Nat) = 2) by decide, show ¬ ((0 : Nat) = 1 ∨ (0 : Nat) = 1) by decide, ite_false]
  have he : (exp64 a : Int) - 1075 + ((exp64 b : Int) - 1075) + (49 : Nat) =
      ((exp64 a + exp64 b - 1023 : Nat) : Int) - 1078 := by omega
  rw [round_jam binary64 _ (d := 49) _ (.inr (by rw [show binary64.mbits = 52 from rfl]; omega)), he]

/-- The product from four products of words of 32 bits. -/
theorem mul_words64 {x y v w : Nat} (hx : x < 4294967296) (hv : v < 4294967296) (hy : y < 2097152) (hw : w < 2097152)
    {p q r m : Nat} (hp : x * v = p) (hq : x * w + p / 4294967296 = q) (hr : y * v + q % 4294967296 = r)
    (hm : y * w + q / 4294967296 + r / 4294967296 = m) :
    (x + 4294967296 * y) * (v + 4294967296 * w) =
      m * 18446744073709551616 + r % 4294967296 * 4294967296 + p % 4294967296 ∧
    p < 18446744073709551616 ∧ q < 9007199254740992 ∧ r < 9007199254740992 ∧ m < 4398046511104 := by
  have b1 : x * v ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
  have b2 : x * w ≤ 4294967295 * 2097151 := Nat.mul_le_mul (by omega) (by omega)
  have b3 : y * v ≤ 2097151 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
  have b4 : y * w ≤ 2097151 * 2097151 := Nat.mul_le_mul (by omega) (by omega)
  have e : (x + 4294967296 * y) * (v + 4294967296 * w) =
      x * v + 4294967296 * (x * w + y * v) + 18446744073709551616 * (y * w) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm x, Nat.mul_assoc _ y v, Nat.mul_assoc _ y,
      Nat.mul_left_comm y, ← Nat.mul_assoc 4294967296 4294967296]
    omega
  rw [e]
  generalize x * v = A at *
  generalize x * w = B at *
  generalize y * v = C at *
  generalize y * w = D at *
  omega

/-- The digits that are kept and the sticky one. -/
theorem jam_parts {P p r m : Nat} (hP : P = m * 18446744073709551616 + r % 4294967296 * 4294967296 + p % 4294967296) :
    jam P 49 = (if r % 4294967296 % 131072 ≠ 0 ∨ p % 4294967296 ≠ 0 then (m * 32768 ||| r / 131072 % 32768) ||| 1
      else (m * 32768 ||| r / 131072 % 32768)) := by
  have h1 : (m * 32768 ||| r / 131072 % 32768) = m * 32768 + r / 131072 % 32768 := by
    have := Nat.two_pow_add_eq_or_of_lt (i := 15) (b := r / 131072 % 32768) (by omega) m
    rw [show m * 32768 = 2 ^ 15 * m by omega, ← this]
  have h2 : P / 2 ^ 49 = m * 32768 + r / 131072 % 32768 := by omega
  rw [h1, or_one, ← h2]
  unfold jam
  have h3 : P % 2 ^ 49 ≠ 0 ↔ (r % 4294967296 % 131072 ≠ 0 ∨ p % 4294967296 ≠ 0) := by omega
  simp only [h3]
  generalize P / 2 ^ 49 = K
  split <;> split <;> omega

/-- The objects of `mul64`. -/
def mulSt64 (a b s e k x y v w m p q r : Nat) : St :=
  ⟨[], [⟨.int .ullong, some (.u64 a)⟩, ⟨.int .ullong, some (.u64 b)⟩, ⟨.int .uint, some (.u32 s)⟩,
    ⟨.int .uint, some (.u32 e)⟩, ⟨.int .uint, some (.u32 k)⟩, ⟨.int .uint, some (.u32 x)⟩, ⟨.int .uint, some (.u32 y)⟩,
    ⟨.int .uint, some (.u32 v)⟩, ⟨.int .uint, some (.u32 w)⟩, ⟨.int .ullong, some (.u64 m)⟩,
    ⟨.int .ullong, some (.u64 p)⟩, ⟨.int .ullong, some (.u64 q)⟩, ⟨.int .ullong, some (.u64 r)⟩]⟩

/-- What the code for products is proved with: it gives the product of its parameters. -/
theorem mul64_wp {F : Fns} (hF : F.Sep) (h : F.p "__safecc_fp_mul" = some mulS) {a b : Nat}
    (wa : a < 18446744073709551616) (wb : b < 18446744073709551616) :
    wp F Core.mul64.body (binds 0 Core.mul64.params []) ⟨[], cells Core.mul64.params [.u64 a, .u64 b]⟩
      fun o S => o = .ret (.u64 (Ieee.mul binary64 a b)) ∧ S.O = [] := by
  have f11 : ∀ x : Nat, x &&& 2047 = x % 2048 := fun x => and_mask (n := 11) rfl
  have f20 : ∀ x : Nat, x &&& 1048575 = x % 1048576 := fun x => and_mask (n := 20) rfl
  have f17 : ∀ x : Nat, x &&& 131071 = x % 131072 := fun x => and_mask (n := 17) rfl
  have f15 : ∀ x : Nat, x &&& 32767 = x % 32768 := fun x => and_mask (n := 15) rfl
  have f4 : ∀ x : Nat, x &&& 15 = x % 16 := fun x => and_mask (n := 4) rfl
  have f3 : ∀ x : Nat, x &&& 7 = x % 8 := fun x => and_mask (n := 3) rfl
  have f1 : ∀ x : Nat, x &&& 1 = x % 2 := fun x => and_mask (n := 1) rfl
  have fo : ∀ x : Nat, x % 1048576 ||| 1048576 = x % 1048576 + 1048576 :=
    fun x => or_disj (n := 20) (Nat.mod_lt _ (by decide))
  have sa : signF binary64 a = a / 9223372036854775808 := by
    unfold signF; rw [show binary64.mbits + binary64.ebits = 63 from rfl]; omega
  have sb : signF binary64 b = b / 9223372036854775808 := by
    unfold signF; rw [show binary64.mbits + binary64.ebits = 63 from rfl]; omega
  have ea : a / 4503599627370496 % 4294967296 % 2048 = exp64 a := by unfold exp64; omega
  have eb : b / 4503599627370496 % 4294967296 % 2048 = exp64 b := by unfold exp64; omega
  have la : exp64 a < 2048 := by unfold exp64; omega
  have lb : exp64 b < 2048 := by unfold exp64; omega
  obtain ⟨hs2, hs⟩ := xor_bit (s := a / 9223372036854775808) (t := b / 9223372036854775808) (by omega) (by omega)
  have gen : ∀ {A : Nat}, A = Ieee.mul binary64 a b → mulS.pre [.u64 a, .u64 b, .i32 52, .i32 11] ∧
      mulS.val [.u64 a, .u64 b, .i32 52, .i32 11] = .u64 A := fun hA => by
    subst hA; exact ⟨⟨okF64, by rw [fmt64, w64]; exact wa, by rw [fmt64, w64]; exact wb⟩, rfl⟩
  unfold Core.mul64
  refine wp_block (by decide) ?_
  vc
  refine wp_uninit 2 (by vc) ?_
  refine wp_uninit 3 (by vc) ?_
  refine wp_uninit 4 (by vc) ?_
  refine wp_uninit 5 (by vc) ?_
  refine wp_uninit 6 (by vc) ?_
  refine wp_uninit 7 (by vc) ?_
  refine wp_uninit 8 (by vc) ?_
  refine wp_uninit 9 (by vc) ?_
  refine wp_uninit 10 (by vc) ?_
  refine wp_uninit 11 (by vc) ?_
  refine wp_uninit 12 (by vc) ?_
  vc
  refine wp_let hF 3 (.u32 (exp64 a)) (by vc [f11, ea] <;> omega) ?_
  vc
  refine wp_let hF 4 (.u32 (exp64 b)) (by vc [f11, eb] <;> omega) ?_
  vc
  refine wp_ifret hF (exp64 a = 0 ∨ exp64 b = 0 ∨ exp64 a = 2047 ∨ exp64 b = 2047 ∨ exp64 a + exp64 b < 1024 ∨
    3068 < exp64 a + exp64 b) (.u64 (Ieee.mul binary64 a b)) (by vc <;> omega)
    (fun _ => ⟨by vc [h, gen rfl]; rfl, by vc⟩) (fun h1 => ?_)
  have na : Norm a := ⟨by omega, by omega⟩
  have nb : Norm b := ⟨by omega, by omega⟩
  refine wp_let hF 2 (.u32 (a / 9223372036854775808 ^^^ b / 9223372036854775808)) (by
    vc; rw [Nat.mod_eq_of_lt (show a / 9223372036854775808 < 4294967296 by omega),
      Nat.mod_eq_of_lt (show b / 9223372036854775808 < 4294967296 by omega)]) ?_
  vc
  generalize hS : (a / 9223372036854775808 ^^^ b / 9223372036854775808) = s at *
  have hw : wsub 4294967296 ((exp64 a + exp64 b) % 4294967296) 1023 = exp64 a + exp64 b - 1023 := by
    rw [Nat.mod_eq_of_lt (by omega), wsub_le (by omega) (by omega)]
  refine wp_let hF 3 (.u32 (exp64 a + exp64 b - 1023)) (by vc [hw]) ?_
  vc
  -- the two words of each factor
  obtain ⟨x, hx⟩ : ∃ x, a % 4294967296 = x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, a / 4294967296 % 4294967296 % 1048576 + 1048576 = y := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, b % 4294967296 = v := ⟨_, rfl⟩
  obtain ⟨w, hw'⟩ : ∃ w, b / 4294967296 % 4294967296 % 1048576 + 1048576 = w := ⟨_, rfl⟩
  refine wp_let hF 5 (.u32 x) (by vc [hx]) ?_
  vc
  refine wp_let hF 6 (.u32 y) (by vc [f20, fo, hy] <;> omega) ?_
  vc
  refine wp_let hF 7 (.u32 v) (by vc [hv]) ?_
  vc
  refine wp_let hF 8 (.u32 w) (by vc [f20, fo, hw'] <;> omega) ?_
  vc
  obtain ⟨p, hp⟩ : ∃ p, x * v = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, x * w + p / 4294967296 = q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, y * v + q % 4294967296 = r := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, y * w + q / 4294967296 + r / 4294967296 = m := ⟨_, rfl⟩
  obtain ⟨hP, lp, lq, lr, lm⟩ := mul_words64 (by omega) (by omega) (by omega) (by omega) hp hq hr hm
  have lxw : x * w < 18446744073709551616 := by omega
  have lyv : y * v < 18446744073709551616 := by omega
  have lyw : y * w < 18446744073709551616 := by omega
  refine wp_let hF 10 (.u64 p) (by vc [hp]; omega) ?_
  vc
  refine wp_let hF 11 (.u64 q) (by vc [Nat.mod_eq_of_lt lxw, hq]; omega) ?_
  vc
  refine wp_let hF 12 (.u64 r) (by vc [Nat.mod_eq_of_lt lyv, hr]; omega) ?_
  vc
  refine wp_let hF 9 (.u64 m) (by vc [Nat.mod_eq_of_lt lyw]; omega) ?_
  vc
  -- the digits that are kept, and the sticky one
  have hA : (a % 2 ^ 52 + 2 ^ 52) * (b % 2 ^ 52 + 2 ^ 52) =
      m * 18446744073709551616 + r % 4294967296 * 4294967296 + p % 4294967296 := by
    have e1 : a % 2 ^ 52 + 2 ^ 52 = x + 4294967296 * y := by omega
    have e2 : b % 2 ^ 52 + 2 ^ 52 = v + 4294967296 * w := by omega
    rw [e1, e2, hP]
  have hlo : 2 ^ 104 ≤ m * 18446744073709551616 + r % 4294967296 * 4294967296 + p % 4294967296 := by
    rw [← hA]
    exact Nat.le_trans (by decide : 2 ^ 104 ≤ 2 ^ 52 * 2 ^ 52) (Nat.mul_le_mul (by omega) (by omega))
  have hmul := mul_norm na nb (by omega) hA hlo
  have hJ := jam_parts (p := p) (r := r) (m := m) rfl
  have hJl : 2 ^ 55 ≤ jam (m * 18446744073709551616 + r % 4294967296 * 4294967296 + p % 4294967296) 49 ∧
      jam (m * 18446744073709551616 + r % 4294967296 * 4294967296 + p % 4294967296) 49 < 2 ^ 57 := by
    unfold jam; split <;> omega
  rw [sa, sb, ← hs] at hmul
  generalize jam (m * 18446744073709551616 + r % 4294967296 * 4294967296 + p % 4294967296) 49 = J at *
  rw [round_pack2 _ hJl.1 hJl.2 (by omega) (by omega)] at hmul
  generalize hE : exp64 a + exp64 b - 1023 = E at *
  have hE1 : 1 ≤ E ∧ E ≤ 2045 := by omega
  have hm1 : m * 32768 % 18446744073709551616 = m * 32768 := Nat.mod_eq_of_lt (by omega)
  refine wp_let hF 9 (.u64 (m * 32768 ||| r / 131072 % 32768)) (by vc [f15, hm1]) ?_
  vc
  refine wp_seq (fun S' => S' = mulSt64 a b s E (exp64 b) x y v w J p q r) ?_ ?_
  · refine wp_ite hF (r % 4294967296 % 131072 ≠ 0 ∨ p % 4294967296 ≠ 0) (by vc [f17] <;> omega) (fun h2 => ?_) (fun h2 => ?_)
    · rw [ite_eq_left h2] at hJ
      refine wp_op 9 (.u64 ((m * 32768 ||| r / 131072 % 32768) ||| 1)) (by vc) ?_
      rw [← hJ]; rfl
    · rw [ite_eq_right h2] at hJ
      rw [← hJ]; rfl
  rintro _ rfl
  refine wp_seq (fun S' => ∃ M E' k, S' = mulSt64 a b s E' k x y v w M p q r ∧ 2 ^ 55 ≤ M ∧ M < 2 ^ 56 ∧ 1 ≤ E' ∧
    E' ≤ 2046 ∧ Ieee.mul binary64 a b = packed (s == 1) M E') ?_ ?_
  · refine wp_ite hF (2 ^ 56 ≤ J) (by vc [mulSt64] <;> omega) (fun h3 => ?_) (fun h3 => ?_)
    · rw [ite_eq_left h3] at hmul
      have e1 := jam_or J 1
      have e2 : (if J % 2 ^ 1 ≠ 0 then 1 else 0) = J % 2 := by split <;> omega
      rw [e2] at e1
      have e3 : J / 2 ||| J % 2 = jam J 1 := e1
      have hl : J / 2 ≤ jam J 1 ∧ jam J 1 < 2 ^ 56 := by unfold jam; split <;> omega
      refine wp_let hF 9 (.u64 (J / 2 ||| J % 2)) (by vc [mulSt64, f1]) ?_
      vc [mulSt64]
      refine wp_op 3 (.u32 (E + 1)) (by vc <;> omega) ?_
      exact ⟨_, _, ⟨_, rfl⟩, by rw [e3]; omega, by rw [e3]; exact hl.2, by omega, by omega, hmul⟩
    · rw [ite_eq_right h3] at hmul
      exact ⟨_, _, _, rfl, by omega, by omega, by omega, by omega, hmul⟩
  rintro _ ⟨M, E', k, rfl, hM, hM', hE, hE', hr⟩
  rw [hr]
  unfold packed
  rw [sign64 hs2]
  refine wp_let hF 4 (.u32 (M % 16)) (by vc [mulSt64, f4] <;> omega) ?_
  vc [mulSt64]
  refine wp_letop 9 (.u64 (M / 8)) (by vc) ?_
  vc
  refine wp_seq (fun S' => S' = mulSt64 a b s E' (M % 16) x y v w
    (M / 8 + if 11 < M % 16 ∨ 4 < M % 8 then 1 else 0) p q r) ?_ ?_
  · refine wp_ite hF (11 < M % 16 ∨ 4 < M % 8) (by vc [f3] <;> omega) (fun h2 => ?_) (fun h2 => ?_)
    · refine wp_op 9 (.u64 (M / 8 + 1)) (by vc <;> omega) ?_
      rw [ite_eq_left h2]; rfl
    · rw [ite_eq_right h2]; rfl
  rintro _ rfl
  have hx1 : (if 11 < M % 16 ∨ 4 < M % 8 then 1 else 0) ≤ 1 := by split <;> omega
  generalize (if 11 < M % 16 ∨ 4 < M % 8 then 1 else 0) = z at *
  have hw1 : wsub 4294967296 E' 1 = E' - 1 := wsub_le hE (by omega)
  refine wp_letop 9 (.u64 (s * 9223372036854775808 + ((E' - 1) * 2 ^ 52 + M / 8 + z))) (by vc [mulSt64, hw1] <;> omega) ?_
  vc [mulSt64]
  exact wp_ret hF (.u64 (s * 9223372036854775808 + ((E' - 1) * 2 ^ 52 + M / 8 + z))) (by vc) (by vc)

/-! ## The functions -/

theorem add64_ok {F : Fns} (hF : F.Sep) (h : F.p "__safecc_fp_add" = some addS) :
    POk F Core.add64 (wrapS "add64" .ullong [.ullong, .ullong]) :=
  wrap2 (fun a b => Ieee.add binary64 a b) rfl (by decide) (.inr rfl) toV_ullong (fun _ _ => rfl)
    fun _ _ ha hb => add64_wp hF h (lt64 ha) (lt64 hb)

theorem mul64_ok {F : Fns} (hF : F.Sep) (h : F.p "__safecc_fp_mul" = some mulS) :
    POk F Core.mul64 (wrapS "mul64" .ullong [.ullong, .ullong]) :=
  wrap2 (fun a b => Ieee.mul binary64 a b) rfl (by decide) (.inr rfl) toV_ullong (fun _ _ => rfl)
    fun _ _ ha hb => mul64_wp hF h (lt64 ha) (lt64 hb)

/-- A call of `__safecc_fp_add64`. -/
theorem add64_val {a b : Nat} (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    (wrapS "add64" .ullong [.ullong, .ullong]).pre [.u64 a, .u64 b] ∧
      (wrapS "add64" .ullong [.ullong, .ullong]).val [.u64 a, .u64 b] = .u64 (Ieee.add binary64 a b) :=
  ⟨⟨⟨trivial, trivial, trivial⟩, by simp [V.good, ha, hb], _, rfl⟩, rfl⟩

theorem sub64_ok {F : Fns} (hF : F.Sep)
    (h : F.p "__safecc_fp_add64" = some (wrapS "add64" .ullong [.ullong, .ullong])) :
    POk F Core.sub64 (wrapS "sub64" .ullong [.ullong, .ullong]) :=
  wrap2 (fun a b => Ieee.sub binary64 a b) rfl (by decide) (.inr rfl) toV_ullong (fun _ _ => rfl)
    fun a b ha hb => wp_body hF (by
      have ha := lt64 ha; have hb := lt64 hb
      have hn := neg_width fits64.shape (w64 ▸ hb)
      rw [w64] at hn
      obtain ⟨h1, h2⟩ := add64_val ha hn
      vc [Core.sub64, h, toV, xor64 hb, sub_eq fits64.shape, h1, h2]
      rfl) trivial rfl

end safecc.Front.Fp
