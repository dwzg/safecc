-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Code

/-!
# Whether an operation on 64-bit integers is defined

The functions of `safecc.Front.Wide.Core` for the compiler with run-time checks: those that say whether an
operation is defined on its operands (§6.5p5, §6.5.5p5, §6.5.5p6, §6.5.7p3, §6.5.7p4), and the operations that
divide by what these say. With them, `specs_ok` is about every function.
-/

namespace safecc.Front.Wide

open safecc.C

/-! ## The sign bit -/

theorem hi_and (u v : Nat) : (u &&& v) / 2 ^ 31 = u / 2 ^ 31 &&& v / 2 ^ 31 := Nat.and_div_two_pow (n := 31)
theorem hi_xor (u v : Nat) : (u ^^^ v) / 2 ^ 31 = u / 2 ^ 31 ^^^ v / 2 ^ 31 := Nat.xor_div_two_pow (n := 31)

/-- The sign bit of a word. -/
theorem hi_bit {u : Nat} (h : u < 4294967296) : u / 2 ^ 31 = 0 ∧ u < 2147483648 ∨ u / 2 ^ 31 = 1 ∧ 2147483648 ≤ u :=
    by omega

theorem hi_not {u : Nat} (h : u < 4294967296) : (4294967295 - u) / 2 ^ 31 = 1 - u / 2 ^ 31 := by omega

theorem count_ok : FnOk F Core.count (unS U fun x => .u (if x < 4294967296 then x else 64)) :=
  un_ok rfl (by decide) (by decide) rfl fun a b ha hb => ⟨rfl, by
    vc [Core.count]
    split <;> split <;> omega⟩

theorem okneg_ok : FnOk F Core.okneg (unS I fun x => ofProp (inL (-sgn x))) :=
  un_ok rfl (by decide) (by decide) rfl fun a b ha hb => ⟨rfl, by
    vc [Core.okneg]
    refine ite_congr' ?_
    unfold inL sgn; split <;> omega⟩

theorem okdivu_ok : FnOk F Core.okdivu (binS I (fun _ _ => True) fun _ y => ofProp (y ≠ 0)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd _ => ⟨rfl, by
    vc [Core.okdivu]
    exact ite_congr' ⟨fun h h1 h2 => h h1 (by omega), fun h h1 h2 => h h1 (by omega)⟩⟩

theorem okdivs_ok : FnOk F Core.okdivs (binS I (fun _ _ => True) fun x y => ofProp (okDivs x y)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd _ => ⟨rfl, by
    vc [Core.okdivs, okDivs]
    exact ite_congr' (by omega)⟩

theorem F_add : F "__safecc_ll_add" = some (binS S (fun _ _ => True) fun x y =>
    pr ((x + y) % 18446744073709551616)) := rfl

theorem lt_hi {u : Nat} : u < 2147483648 ↔ u / 2 ^ 31 = 0 := by omega

/-- The sum overflows if the operands have one sign and the result the other. -/
theorem okadd_ok : FnOk F Core.okadd (binS I (fun _ _ => True) fun x y => ofProp (inL (sgn x + sgn y))) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd _ => ⟨rfl, by
    vc [Core.okadd, F_add, binS, pr, ha, hb, hc, hd]
    refine ite_congr' ?_
    generalize hr : (a + 4294967296 * b + (c + 4294967296 * d)) % 18446744073709551616 / 4294967296 = r
    have hr' : r < 4294967296 := by omega
    rw [lt_hi, hi_and, hi_not (xor_lt hb hd), hi_xor, hi_xor]
    unfold inL sgn
    rcases hi_bit hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hi_bit hd with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rcases hi_bit hr' with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [h1, h3, h5] <;> split <;> split <;> simp <;> omega⟩

/-- The words of a number and its sign. -/
theorem hi_sgn {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) :
    b / 2 ^ 31 = 0 ∧ sgn (a + 4294967296 * b) = (a + 4294967296 * b : Nat) ∧ a + 4294967296 * b < 9223372036854775808 ∨
    b / 2 ^ 31 = 1 ∧ sgn (a + 4294967296 * b) = (a + 4294967296 * b : Nat) - 18446744073709551616 ∧
      9223372036854775808 ≤ a + 4294967296 * b := by
  unfold sgn
  rcases hi_bit hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, ite_eq_left (by omega), by omega⟩
  · exact .inr ⟨h1, ite_eq_right (by omega), by omega⟩

/-- A difference modulo `2^64`. -/
def subW (x y : Nat) : Nat := (x + 18446744073709551616 - y) % 18446744073709551616

theorem subW_hi (x y : Nat) : subW x y / 4294967296 < 4294967296 := by unfold subW; omega

theorem F_subW : F "__safecc_ll_sub" = some (binS S (fun _ _ => True) fun x y => pr (subW x y)) := rfl

/-- What `__safecc_ll_oksub` computes, for any function in the place of the difference: the simplifier must not
see the literal in it. -/
theorem oksub_wp {f : Nat → Nat → Nat} (hf : ∀ x y, f x y / 4294967296 < 4294967296)
    (hF : F "__safecc_ll_sub" = some (binS S (fun _ _ => True) fun x y => pr (f x y))) {a b c d : Nat}
    (ha : a < 4294967296) (hb : b < 4294967296) (hc : c < 4294967296) (hd : d < 4294967296) {p : Prop} [Decidable p]
    (h : (4294967295 - (d ^^^ f (a + 4294967296 * b) (c + 4294967296 * d) / 4294967296) &&& (b ^^^ d)) <
      2147483648 ↔ p) :
    wp F Core.oksub.body (params Core.oksub.params [.l a b, .l c d] []) fun o _ => o = .ret (ofProp p) := by
  have hf := hf
  vc [Core.oksub, hF, hf, binS, pr, ha, hb, hc, hd]
  exact ite_congr' h

/-- The difference overflows if the operands have different signs and the result that of the second. -/
theorem oksub_ok : FnOk F Core.oksub (binS I (fun _ _ => True) fun x y => ofProp (inL (sgn x - sgn y))) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd _ => ⟨rfl, by
    refine oksub_wp subW_hi F_subW ha hb hc hd ?_
    have h1 := hi_sgn ha hb
    have h2 := hi_sgn hc hd
    have hx' : a + 4294967296 * b < 18446744073709551616 := by omega
    have hy' : c + 4294967296 * d < 18446744073709551616 := by omega
    generalize a + 4294967296 * b = x at h1 hx' ⊢
    generalize c + 4294967296 * d = y at h2 hy' ⊢
    have hz : y ≤ x ∧ subW x y + y = x ∨ x < y ∧ subW x y + y = x + 18446744073709551616 := by unfold subW; omega
    have hr := subW_hi x y
    have h3 := hi_bit hr
    generalize subW x y = z at hz hr h3 ⊢
    rw [lt_hi, hi_and, hi_not (xor_lt hd hr), hi_xor, hi_xor]
    unfold inL
    clear ha hb hc hd
    rcases h1 with ⟨h1, e1, l1⟩ | ⟨h1, e1, l1⟩ <;> rcases h2 with ⟨h2, e2, l2⟩ | ⟨h2, e2, l2⟩ <;>
      rcases h3 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [h1, h2, h5, e1, e2] <;> simp <;> omega⟩

theorem okshift_ok : FnOk F Core.okshift (shI fun _ n => ofProp (n < 64)) := by
  refine fnOk rfl (by decide) (by decide) (by decide) fun args ha => ?_
  match args, ha with
  | [.l a b, .u n], ha => exact ⟨rfl, rfl, by vc [Core.okshift, shI]⟩

theorem F_nz : F "__safecc_ll_nz" = some (unS I fun x => ofProp (x ≠ 0)) := rfl
theorem F_shr : F "__safecc_ll_shr" = some (shS fun x n => pr (x / 2 ^ n)) := rfl

/-- No bit of the operand is moved into the sign bit or past it (§6.5.7p4). -/
theorem okshl_ok : FnOk F Core.okshl (shI fun x n => ofProp (okShl x n)) := by
  refine fnOk rfl (by decide) (by decide) (by decide) fun args ha => ?_
  match args, ha with
  | [.l a b, .u n], ha =>
    obtain ⟨ha, hb, hn⟩ := ha
    refine ⟨rfl, rfl, ?_⟩
    vc [Core.okshl, F_nz, F_shr, shI, shS, unS, pr, ha, hb, hn]
    have hx : a + 4294967296 * b < 18446744073709551616 := by omega
    have hs : 2147483648 ≤ b ↔ 9223372036854775808 ≤ a + 4294967296 * b := by omega
    generalize a + 4294967296 * b = x at hx hs ⊢
    unfold okShl
    refine ⟨fun h h1 => by have := h h1.1; omega, fun h1 h2 => ⟨?_, fun h0 => ?_⟩⟩
    · rintro rfl; omega
    · have e : (4294967359 - n) % 4294967296 = 63 - n := by omega
      rw [e]
      have hp : x / 2 ^ (63 - n) ≤ x := Nat.div_le_self _ _
      refine ⟨⟨by omega, by omega, by omega⟩, ite_congr' ?_⟩
      have h3 : 2 ^ n * 2 ^ (63 - n) = 9223372036854775808 := by
        rw [← Nat.pow_add, show n + (63 - n) = 63 by omega]
      have h4 : x / 2 ^ (63 - n) = 0 ↔ x < 2 ^ (63 - n) := Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)
      have h5 : x * 2 ^ n < 9223372036854775808 ↔ x < 2 ^ (63 - n) := by
        rw [← h3, Nat.mul_comm (2 ^ n)]; exact Nat.mul_lt_mul_right (Nat.two_pow_pos _)
      omega

/-! ## The product -/

theorem wmul_ok : FnOk F Core.wmul
    { ty := .function S [U, U] false
      pre := fun | [.u a, .u b] => a < 4294967296 ∧ b < 4294967296 | _ => False
      val := fun | [.u a, .u b] => pr (a * b) | _ => .i 0 } := by
  refine fnOk rfl (by decide) (by decide) (by decide) fun args ha => ?_
  match args, ha with
  | [.u a, .u b], ha =>
    obtain ⟨ha, hb⟩ := ha
    refine ⟨rfl, rfl, ?_⟩
    have h0 := mul_words a 0 b 0 ha hb
    vc [Core.wmul, ha, hb]
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at h0
    have h1 : a * b < 18446744073709551616 := Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt_succ ha)
        (Nat.le_of_lt_succ hb)) (by decide)
    rw [Nat.mod_eq_of_lt h1] at h0
    refine pr_eq (or_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (Nat.mod_lt _ (by decide))) h0

/-- A function of two words. -/
def wmulS (f : Nat → Nat → Nat) : HFn where
  ty := .function S [U, U] false
  pre := fun | [.u a, .u b] => a < 4294967296 ∧ b < 4294967296 | _ => False
  val := fun | [.u a, .u b] => pr (f a b) | _ => .i 0

theorem F_wmulS : F "__safecc_ll_wmul" = some (wmulS (· * ·)) := rfl

/-- The product of two magnitudes from the products of their words, `P` of the low words and `C` of a high and a
low one: the sum of the words does not overflow, and the result is less than `2^63`, or `2^63` with `n`. -/
theorem mag_iff {P C n : Nat} (hP : P < 18446744073709551616) (hC : C < 18446744073709551616) :
    ((C < 4294967296 ∧ P / 4294967296 ≤ (P / 4294967296 + C) % 4294967296) ∧
      (2147483648 ≤ (P / 4294967296 + C) % 4294967296 →
        ¬n = 0 ∧ (P / 4294967296 + C) % 4294967296 = 2147483648 ∧ P % 4294967296 = 0)) ↔
    (P + 4294967296 * C < 9223372036854775808 ∨ n ≠ 0 ∧ P + 4294967296 * C = 9223372036854775808) := by omega

/-- What `__safecc_ll_okmag` computes, for any function in the place of the product of words. -/
theorem okmag_wp {f : Nat → Nat → Nat} (h2 : ∀ x y, x < 4294967296 → y < 4294967296 → f x y / 4294967296 < 4294967296)
    (hF : F "__safecc_ll_wmul" = some (wmulS f)) {a b c d n : Nat}
    (ha : a < 4294967296) (hb : b < 4294967296) (hc : c < 4294967296) (hd : d < 4294967296) (_ : n < 4294967296)
    {p : Prop} [Decidable p]
    (h : ¬ (b ≠ 0 ∧ d ≠ 0) → ((f a c + 4294967296 * f (if b = 0 then d else b) (if b = 0 then a else c) <
        9223372036854775808 ∨
      n ≠ 0 ∧ f a c + 4294967296 * f (if b = 0 then d else b) (if b = 0 then a else c) = 9223372036854775808) ↔ p))
    (h0 : b ≠ 0 → d ≠ 0 → ¬ p) :
    wp F Core.okmag.body (params Core.okmag.params [.l a b, .l c d, .u n] []) fun o _ => o = .ret (ofProp p) := by
  have h1 : ∀ x y, f x y % 4294967296 < 4294967296 := fun _ _ => Nat.mod_lt _ (by decide)
  have h3 : ∀ x y, x < 4294967296 → y < 4294967296 → f x y < 18446744073709551616 := fun x y hx hy => by
    have := h2 x y hx hy; omega
  by_cases hb0 : b = 0 <;> by_cases hd0 : d = 0
  · subst hb0; subst hd0
    vc [Core.okmag, hF, wmulS, h1, h2, pr, ha, hc]
    exact ite_congr' ((mag_iff (h3 _ _ ha hc) (h3 _ _ hb ha)).trans (h (by simp)))
  · subst hb0
    vc [Core.okmag, hF, wmulS, h1, h2, pr, ha, hc, hd, hd0]
    exact ite_congr' ((mag_iff (h3 _ _ ha hc) (h3 _ _ hd ha)).trans (h (by simp)))
  · subst hd0
    vc [Core.okmag, hF, wmulS, h1, h2, pr, ha, hb, hc, hb0]
    have h := h (by simp)
    rw [ite_eq_right hb0, ite_eq_right hb0] at h
    exact ite_congr' ((mag_iff (h3 _ _ ha hc) (h3 _ _ hb hc)).trans h)
  · vc [Core.okmag, hF, wmulS, h1, h2, pr, ha, hb, hc, hd, hb0, hd0]
    exact h0 hb0 hd0

/-- A function of two magnitudes and a word. -/
def magS (g : Nat → Nat → Nat → Prop) [∀ x y n, Decidable (g x y n)] : HFn where
  ty := .function I [S, S, U] false
  pre := fun
    | [.l a b, .l c d, .u n] => a < 4294967296 ∧ b < 4294967296 ∧ c < 4294967296 ∧ d < 4294967296 ∧ n < 4294967296
    | _ => False
  val := fun
    | [.l a b, .l c d, .u n] => ofProp (g (a + 4294967296 * b) (c + 4294967296 * d) n)
    | _ => .i 0

/-- The product of two magnitudes fits, `2^63` with `n` only. -/
def okMag (x y n : Nat) : Prop := x * y < 9223372036854775808 ∨ n ≠ 0 ∧ x * y = 9223372036854775808

instance (x y n : Nat) : Decidable (okMag x y n) := by unfold okMag; infer_instance

theorem okmag_ok : FnOk F Core.okmag (magS okMag) := by
  refine fnOk rfl (by decide) (by decide) (by decide) fun args ha => ?_
  match args, ha with
  | [.l a b, .l c d, .u n], ⟨ha, hb, hc, hd, hn⟩ =>
    refine ⟨rfl, rfl, okmag_wp (fun x y hx hy => ?_) F_wmulS ha hb hc hd hn
      (fun h => ?_) fun h1 h2 => ?_⟩
    · exact Nat.div_lt_of_lt_mul (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt_succ hx) (Nat.le_of_lt_succ hy))
          (by decide))
    · have e : (a + 4294967296 * b) * (c + 4294967296 * d) =
          a * c + 4294967296 * ((if b = 0 then d else b) * (if b = 0 then a else c)) := by
        by_cases hb0 : b = 0
        · subst hb0; simp [Nat.mul_add, Nat.mul_comm, Nat.mul_assoc]
        · have hd0 : d = 0 := by omega
          subst hd0; simp [hb0, Nat.add_mul, Nat.mul_assoc]
      unfold okMag; rw [e]
    · have h3 : 4294967296 * 4294967296 ≤ (a + 4294967296 * b) * (c + 4294967296 * d) :=
        Nat.mul_le_mul (by omega) (by omega)
      unfold okMag
      generalize (a + 4294967296 * b) * (c + 4294967296 * d) = z at h3
      omega

theorem F_magS : F "__safecc_ll_okmag" = some (magS okMag) := rfl

/-- What `__safecc_ll_okmul` computes, for any functions in the places of the two that it calls. -/
theorem okmul_wp {f : Nat → Nat} (h1 : ∀ x, f x / 4294967296 < 4294967296)
    (hF : F "__safecc_ll_neg" = some (unS S fun x => pr (f x)))
    {g : Nat → Nat → Nat → Prop} [∀ x y n, Decidable (g x y n)] (hG : F "__safecc_ll_okmag" = some (magS g))
    {a b c d : Nat} (ha : a < 4294967296) (hb : b < 4294967296) (hc : c < 4294967296) (hd : d < 4294967296)
    {p : Prop} [Decidable p]
    (h : g (if b / 2147483648 = 0 then a + 4294967296 * b else f (a + 4294967296 * b))
      (if d / 2147483648 = 0 then c + 4294967296 * d else f (c + 4294967296 * d))
      (b / 2147483648 ^^^ d / 2147483648) ↔ p) :
    wp F Core.okmul.body (params Core.okmul.params [.l a b, .l c d] []) fun o _ => o = .ret (ofProp p) := by
  have e : ∀ x, f x % 4294967296 + 4294967296 * (f x / 4294967296) = f x := fun x => by omega
  have h2 : ∀ x, f x % 4294967296 < 4294967296 := fun x => by omega
  rcases (by omega : b / 2147483648 = 0 ∨ b / 2147483648 = 1) with h3 | h3 <;>
    rcases (by omega : d / 2147483648 = 0 ∨ d / 2147483648 = 1) with h4 | h4 <;>
    (simp [h3, h4] at h
     vc [Core.okmul, hF, hG, unS, magS, h1, h2, pr, ha, hb, hc, hd, h3, h4, e]
     exact ite_congr' h)

/-- The magnitude of a negative number, as `__safecc_ll_neg` gives it. -/
def negW (x : Nat) : Nat := (18446744073709551616 - x) % 18446744073709551616

theorem negW_eq {x : Nat} (h0 : 9223372036854775808 ≤ x) (h : x < 18446744073709551616) :
    ((negW x : Nat) : Int) = -((x : Int) - 18446744073709551616) := by unfold negW; omega

theorem okmul_ok : FnOk F Core.okmul (binS I (fun _ _ => True) fun x y => ofProp (inL (sgn x * sgn y))) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd _ => ⟨rfl, by
    refine okmul_wp (f := negW) (fun x => by unfold negW; omega) rfl F_magS ha hb hc hd ?_
    have h1 := hi_sgn ha hb
    have h2 := hi_sgn hc hd
    have hx' : a + 4294967296 * b < 18446744073709551616 := by omega
    have hy' : c + 4294967296 * d < 18446744073709551616 := by omega
    generalize a + 4294967296 * b = x at h1 hx' ⊢
    generalize c + 4294967296 * d = y at h2 hy' ⊢
    unfold okMag inL
    rcases h1 with ⟨h1, e1, l1⟩ | ⟨h1, e1, l1⟩ <;> rcases h2 with ⟨h2, e2, l2⟩ | ⟨h2, e2, l2⟩ <;>
      rw [show b / 2147483648 = _ from h1, show d / 2147483648 = _ from h2, e1, e2]
    · simp only [ite_true]
      have := Int.natCast_mul x y
      generalize x * y = z at this ⊢
      simp; omega
    · have h3 := negW_eq l2 hy'
      have h4 : (x : Int) * ((y : Int) - 18446744073709551616) = -((x * negW y : Nat) : Int) := by
        rw [Int.natCast_mul, h3, Int.mul_neg, Int.neg_neg]
      rw [h4]; simp only [ite_true, Nat.one_ne_zero, ite_false]
      generalize x * negW y = z
      simp; omega
    · have h3 := negW_eq l1 hx'
      have h4 : ((x : Int) - 18446744073709551616) * (y : Int) = -((negW x * y : Nat) : Int) := by
        rw [Int.natCast_mul, h3, Int.neg_mul, Int.neg_neg]
      rw [h4]; simp only [ite_true, Nat.one_ne_zero, ite_false]
      generalize negW x * y = z
      simp; omega
    · have h3 := negW_eq l1 hx'
      have h5 := negW_eq l2 hy'
      have h4 : ((x : Int) - 18446744073709551616) * ((y : Int) - 18446744073709551616) = ((negW x * negW y : Nat) :
          Int) := by
        rw [Int.natCast_mul, h3, h5, Int.neg_mul_neg]
      rw [h4]; simp only [Nat.one_ne_zero, ite_false]
      generalize negW x * negW y = z
      simp; omega⟩

/-! ## The operations with a check -/

theorem F_okadd : F "__safecc_ll_okadd" = some (binS I (fun _ _ => True) fun x y => ofProp (inL (sgn x + sgn y))) := rfl
theorem F_oksub : F "__safecc_ll_oksub" = some (binS I (fun _ _ => True) fun x y => ofProp (inL (sgn x - sgn y))) := rfl
theorem F_okmul : F "__safecc_ll_okmul" = some (binS I (fun _ _ => True) fun x y => ofProp (inL (sgn x * sgn y))) := rfl
theorem F_okneg : F "__safecc_ll_okneg" = some (unS I fun x => ofProp (inL (-sgn x))) := rfl
theorem F_okdivu : F "__safecc_ll_okdivu" = some (binS I (fun _ _ => True) fun _ y => ofProp (y ≠ 0)) := rfl
theorem F_okdivs : F "__safecc_ll_okdivs" = some (binS I (fun _ _ => True) fun x y => ofProp (okDivs x y)) := rfl
theorem F_okshift : F "__safecc_ll_okshift" = some (shI fun _ n => ofProp (n < 64)) := rfl
theorem F_okshl : F "__safecc_ll_okshl" = some (shI fun x n => ofProp (okShl x n)) := rfl
theorem F_divs : F "__safecc_ll_divs" = some (binS S (fun _ y => y ≠ 0) fun x y =>
    pr (rep ((sgn x).tdiv (sgn y)))) := rfl
theorem F_rems : F "__safecc_ll_rems" = some (binS S (fun _ y => y ≠ 0) fun x y =>
    pr (rep ((sgn x).tmod (sgn y)))) := rfl
theorem F_shl : F "__safecc_ll_shl" = some (shS fun x n => pr (x * 2 ^ n % 18446744073709551616)) := rfl
theorem F_sar : F "__safecc_ll_sar" = some (shS fun x n => pr (rep (sgn x / 2 ^ n))) := rfl

theorem nz_words {c d : Nat} (h : c + 4294967296 * d ≠ 0) : c = 0 → ¬ 4294967296 * d = 0 := by omega

theorem cadds_ok : FnOk F Core.cadds (binS S (fun x y => inL (sgn x + sgn y)) fun x y =>
    pr ((x + y) % 18446744073709551616)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd hp => ⟨rfl, by
    vc [Core.cadds, F_okadd, F_add, binS, pr, ha, hb, hc, hd, hp]⟩

theorem csubs_ok : FnOk F Core.csubs (binS S (fun x y => inL (sgn x - sgn y)) fun x y =>
    pr ((x + 18446744073709551616 - y) % 18446744073709551616)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd hp => ⟨rfl, by
    vc [Core.csubs, F_oksub, F_sub, binS, pr, ha, hb, hc, hd, hp]⟩

theorem cmuls_ok : FnOk F Core.cmuls (binS S (fun x y => inL (sgn x * sgn y)) fun x y =>
    pr (x * y % 18446744073709551616)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd hp => ⟨rfl, by
    vc [Core.cmuls, F_okmul, F_mul, binS, pr, ha, hb, hc, hd, hp]⟩

theorem cdivu_ok : FnOk F Core.cdivu (binS S (fun _ y => y ≠ 0) fun x y => pr (x / y)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd hp => ⟨rfl, by
    vc [Core.cdivu, F_okdivu, F_divu, binS, pr, ha, hb, hc, hd]; exact nz_words hp⟩

theorem cremu_ok : FnOk F Core.cremu (binS S (fun _ y => y ≠ 0) fun x y => pr (x % y)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd hp => ⟨rfl, by
    vc [Core.cremu, F_okdivu, F_remu, binS, pr, ha, hb, hc, hd]; exact nz_words hp⟩

theorem cdivs_ok : FnOk F Core.cdivs (binS S okDivs fun x y => pr (rep ((sgn x).tdiv (sgn y)))) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd hp => ⟨rfl, by
    have h0 := nz_words hp.1
    vc [Core.cdivs, F_okdivs, F_divs, binS, pr, ha, hb, hc, hd, hp]; exact h0⟩

theorem crems_ok : FnOk F Core.crems (binS S okDivs fun x y => pr (rep ((sgn x).tmod (sgn y)))) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd hp => ⟨rfl, by
    have h0 := nz_words hp.1
    vc [Core.crems, F_okdivs, F_rems, binS, pr, ha, hb, hc, hd, hp]; exact h0⟩

theorem cnegs_ok : FnOk F Core.cnegs (unP (fun x => inL (-sgn x)) fun x =>
    pr ((18446744073709551616 - x) % 18446744073709551616)) := by
  refine fnOk rfl (by decide) (by decide) (by decide) fun args ha => ?_
  match args, ha with
  | [.l a b], ⟨⟨ha, hb⟩, hp⟩ => exact ⟨rfl, rfl, by vc [Core.cnegs, F_okneg, F_neg, unS, unP, pr, ha, hb, hp]⟩

theorem cshlu_ok : FnOk F Core.cshlu (shP (fun _ n => n < 64) fun x n => pr (x * 2 ^ n % 18446744073709551616)) := by
  refine fnOk rfl (by decide) (by decide) (by decide) fun args ha => ?_
  match args, ha with
  | [.l a b, .u n], ⟨⟨ha, hb, hn⟩, hp⟩ => exact ⟨rfl, rfl, by vc [Core.cshlu, F_okshift, F_shl, shI, shS, shP, pr, ha,
      hb, hn, hp]⟩

theorem cshru_ok : FnOk F Core.cshru (shP (fun _ n => n < 64) fun x n => pr (x / 2 ^ n)) := by
  refine fnOk rfl (by decide) (by decide) (by decide) fun args ha => ?_
  match args, ha with
  | [.l a b, .u n], ⟨⟨ha, hb, hn⟩, hp⟩ => exact ⟨rfl, rfl, by vc [Core.cshru, F_okshift, F_shr, shI, shS, shP, pr, ha,
      hb, hn, hp]⟩

theorem csars_ok : FnOk F Core.csars (shP (fun _ n => n < 64) fun x n => pr (rep (sgn x / 2 ^ n))) := by
  refine fnOk rfl (by decide) (by decide) (by decide) fun args ha => ?_
  match args, ha with
  | [.l a b, .u n], ⟨⟨ha, hb, hn⟩, hp⟩ => exact ⟨rfl, rfl, by vc [Core.csars, F_okshift, F_sar, shI, shS, shP, pr, ha,
      hb, hn, hp]⟩

theorem cshls_ok : FnOk F Core.cshls (shP okShl fun x n => pr (x * 2 ^ n % 18446744073709551616)) := by
  refine fnOk rfl (by decide) (by decide) (by decide) fun args ha => ?_
  match args, ha with
  | [.l a b, .u n], ⟨⟨ha, hb, hn⟩, hp⟩ => exact ⟨rfl, rfl, by
      vc [Core.cshls, F_okshl, F_shl, shI, shS, shP, pr, ha, hb, hn, hp, hp.1]⟩

theorem rsub_ok : FnOk F Core.rsub (binS S (fun _ _ => True) fun y x =>
    pr ((x + 18446744073709551616 - y) % 18446744073709551616)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd _ => ⟨rfl, by
    vc [Core.rsub]
    refine pr_eq (by omega) ?_
    split <;> omega⟩

theorem crsubs_ok : FnOk F Core.crsubs (binS S (fun y x => inL (sgn x - sgn y)) fun y x =>
    pr ((x + 18446744073709551616 - y) % 18446744073709551616)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd hp => ⟨rfl, by
    vc [Core.crsubs, F_oksub, F_sub, binS, pr, ha, hb, hc, hd, hp]⟩

theorem crshlu_ok : FnOk F Core.crshlu (shR (fun _ n => n < 64) fun x n => pr (x * 2 ^ n % 18446744073709551616)) :=
  shR_ok rfl (by decide) (by decide) rfl fun a b n ha hb hn hp => ⟨rfl, by
    vc [Core.crshlu, F_okshift, F_shl, shI, shS, pr, ha, hb, hn, hp]⟩

theorem crshru_ok : FnOk F Core.crshru (shR (fun _ n => n < 64) fun x n => pr (x / 2 ^ n)) :=
  shR_ok rfl (by decide) (by decide) rfl fun a b n ha hb hn hp => ⟨rfl, by
    vc [Core.crshru, F_okshift, F_shr, shI, shS, pr, ha, hb, hn, hp]⟩

theorem crsars_ok : FnOk F Core.crsars (shR (fun _ n => n < 64) fun x n => pr (rep (sgn x / 2 ^ n))) :=
  shR_ok rfl (by decide) (by decide) rfl fun a b n ha hb hn hp => ⟨rfl, by
    vc [Core.crsars, F_okshift, F_sar, shI, shS, pr, ha, hb, hn, hp]⟩

theorem crshls_ok : FnOk F Core.crshls (shR okShl fun x n => pr (x * 2 ^ n % 18446744073709551616)) :=
  shR_ok rfl (by decide) (by decide) rfl fun a b n ha hb hn hp => ⟨rfl, by
    vc [Core.crshls, F_okshl, F_shl, shI, shS, pr, ha, hb, hn, hp, hp.1]⟩

/-! ## All of them -/

/-- **Every function does what its specification says.** -/
theorem specs_ok : ∀ fd ∈ Core.funs, ∃ s, F fd.name = some s ∧ FnOk F fd s := by
  simp only [Core.funs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨_, rfl, mk_ok⟩, ⟨_, rfl, lo_ok⟩, ⟨_, rfl, nz_ok⟩, ⟨_, rfl, sext_ok⟩, ⟨_, rfl, zext_ok⟩, ⟨_, rfl, add_ok⟩,
    ⟨_, rfl, sub_ok⟩, ⟨_, rfl, mul_ok⟩, ⟨_, rfl, band_ok⟩, ⟨_, rfl, bor_ok⟩, ⟨_, rfl, bxor_ok⟩, ⟨_, rfl, neg_ok⟩,
    ⟨_, rfl, bnot_ok⟩, ⟨_, rfl, shl_ok⟩, ⟨_, rfl, shr_ok⟩, ⟨_, rfl, sar_ok⟩, ⟨_, rfl, eq_ok⟩, ⟨_, rfl, ne_ok⟩,
    ⟨_, rfl, ltu_ok⟩, ⟨_, rfl, leu_ok⟩, ⟨_, rfl, gtu_ok⟩, ⟨_, rfl, geu_ok⟩, ⟨_, rfl, lts_ok⟩, ⟨_, rfl, les_ok⟩,
    ⟨_, rfl, gts_ok⟩, ⟨_, rfl, ges_ok⟩, ⟨_, rfl, divu_ok⟩, ⟨_, rfl, remu_ok⟩, ⟨_, rfl, divs_ok⟩, ⟨_, rfl, rems_ok⟩,
    ⟨_, rfl, count_ok⟩, ⟨_, rfl, okadd_ok⟩, ⟨_, rfl, oksub_ok⟩, ⟨_, rfl, okneg_ok⟩, ⟨_, rfl, okdivu_ok⟩,
    ⟨_, rfl, okdivs_ok⟩, ⟨_, rfl, wmul_ok⟩, ⟨_, rfl, okmag_ok⟩, ⟨_, rfl, okmul_ok⟩, ⟨_, rfl, okshift_ok⟩,
    ⟨_, rfl, okshl_ok⟩, ⟨_, rfl, cnegs_ok⟩, ⟨_, rfl, cadds_ok⟩, ⟨_, rfl, csubs_ok⟩, ⟨_, rfl, cmuls_ok⟩,
    ⟨_, rfl, cdivu_ok⟩, ⟨_, rfl, cremu_ok⟩, ⟨_, rfl, cdivs_ok⟩, ⟨_, rfl, crems_ok⟩, ⟨_, rfl, cshlu_ok⟩,
    ⟨_, rfl, cshru_ok⟩, ⟨_, rfl, csars_ok⟩, ⟨_, rfl, cshls_ok⟩, ⟨_, rfl, rsub_ok⟩, ⟨_, rfl, crsubs_ok⟩,
    ⟨_, rfl, rshl_ok⟩, ⟨_, rfl, rshr_ok⟩, ⟨_, rfl, rsar_ok⟩, ⟨_, rfl, crshlu_ok⟩, ⟨_, rfl, crshru_ok⟩, ⟨_, rfl, crsars_ok⟩,
    ⟨_, rfl, crshls_ok⟩⟩

end safecc.Front.Wide
