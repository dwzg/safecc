-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Code2

/-!
# Multiplication and division

`mul` and `div` do what `safecc.Front.Fp.Spec` says.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Ieee

theorem xor_bit {s t : Nat} (hs : s < 2) (ht : t < 2) :
    s ^^^ t < 2 ∧ ((s ^^^ t) == 1) = ((s == 1) != (t == 1)) := by
  have h1 : s = 0 ∨ s = 1 := by omega
  have h2 : t = 0 ∨ t = 1 := by omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide

theorem mask32 (x : Nat) : x &&& 4294967295 = x % 4294967296 :=
  and_mask (n := 32) (by decide)

theorem or_low {x y : Nat} (hx : x < 4294967296) :
    x ||| y * 4294967296 % 18446744073709551616 = x + y * 4294967296 % 18446744073709551616 := by
  have e : y * 4294967296 % 18446744073709551616 = 2 ^ 32 * (y % 4294967296) := by omega
  rw [e, Nat.or_comm, Nat.add_comm]
  exact (Nat.two_pow_add_eq_or_of_lt (i := 32) hx _).symm

theorem bit64 (p : Prop) [Decidable p] :
    ((if p then 0 else 1 : Int) % 18446744073709551616).toNat = if p then 0 else 1 := by
  split <;> rfl

theorem man53 {f : Format} (hf : Fits f) (b : Nat) : manF f b < 9007199254740992 :=
  Nat.lt_of_lt_of_le (manF_lt b) (Nat.pow_le_pow_right (n := 2) (j := 53) (by decide)
    (by have := hf.mb52; omega))

/-- The objects of `mul` after the 128 digits of the product are computed. -/
def mulSt (f : Format) (a b : Nat) (s t m n hi lo p0 p1 p2 p3 mid k inf nan sg ca cb : V) (e : Int)
    (l : Option V) : St := ⟨[], [⟨.int .ullong, some (.u64 a)⟩, ⟨.int .ullong, some (.u64 b)⟩,
  ⟨.int .int, some (.i32 f.mbits)⟩, ⟨.int .int, some (.i32 f.ebits)⟩, ⟨.int .uint, some s⟩,
  ⟨.int .uint, some t⟩, ⟨.int .ullong, some m⟩, ⟨.int .ullong, some n⟩,
  ⟨.int .ullong, some hi⟩, ⟨.int .ullong, some lo⟩, ⟨.int .ullong, some p0⟩, ⟨.int .ullong, some p1⟩,
  ⟨.int .ullong, some p2⟩, ⟨.int .ullong, some p3⟩, ⟨.int .ullong, some mid⟩, ⟨.int .int, some (.i32 e)⟩,
  ⟨.int .int, some k⟩, ⟨.int .int, l⟩, ⟨.int .ullong, some inf⟩, ⟨.int .ullong, some nan⟩,
  ⟨.int .ullong, some sg⟩, ⟨.int .int, some ca⟩, ⟨.int .int, some cb⟩]⟩

/-- The number `P × 2^E` is rounded as that of 64 digits which the objects
`lo` and `e` hold. -/
def mulR (f : Format) (P : Nat) (E : Int) (st : V → Int → Option V → St) (S : St) : Prop :=
  ∃ lo e l, S = st (.u64 lo) e l ∧ lo < 2 ^ 64 ∧ -3000 ≤ e ∧ e ≤ 3000 ∧
    ∀ x, Ieee.round f x P E = Ieee.round f x lo e

theorem mul_ok {F : Fns} (hF : F.Sep) (hu : F.e "__safecc_fp_unpack" = some unpackS)
    (hr : F.p "__safecc_fp_round" = some roundS) (hl : F.p "__safecc_fp_len" = some lenS) :
    POk F Core.mul mulS := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  unfold mulS binS at hpre
  simp only at hpre
  split at hpre
  · rename_i a b mb eb
    obtain ⟨⟨f, hf, rfl, rfl⟩, ha, hb⟩ := hpre
    simp only [mulS, binS, fmt_eq] at ha hb ⊢
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hf.lits
    have hsa := signF_lt f a
    have hsb := signF_lt f b
    obtain ⟨hx, hxb⟩ := xor_bit hsa hsb
    rw [mul_cases hf.shape, ← hxb]
    have se := sign_eq hf.shape hx
    have sl := sign_lt hf.fits hx
    have so := sign_or hf.shape hx (inf_lt hf.shape)
    have hma := man53 hf.fits a
    have hmb := man53 hf.fits b
    have xa := exF_bounds hf.shape a
    have xb := exF_bounds hf.shape b
    obtain ⟨m2, m52, e2, e11, -, b1, b2, he, -, -, -, hs⟩ := hf.fits
    refine ⟨by simp [V.flat], by simp [argsOk, Core.mul, V.hasTy], by simp [V.hasTy, Core.mul], trivial, ?_⟩
    unfold Core.mul
    refine wp_block (by decide) ?_
    vc
    refine wp_uninit 4 (by vc) ?_
    refine wp_uninit 5 (by vc) ?_
    refine wp_uninit 6 (by vc) ?_
    refine wp_uninit 7 (by vc) ?_
    refine wp_uninit 8 (by vc) ?_
    refine wp_uninit 9 (by vc) ?_
    refine wp_uninit 10 (by vc) ?_
    refine wp_uninit 11 (by vc) ?_
    refine wp_uninit 12 (by vc) ?_
    refine wp_uninit 13 (by vc) ?_
    refine wp_uninit 14 (by vc) ?_
    refine wp_uninit 15 (by vc) ?_
    refine wp_uninit 16 (by vc) ?_
    refine wp_uninit 17 (by vc) ?_
    vc
    refine wp_let hF 18 (.u64 (f.emask * 2 ^ f.mbits)) (by vc [g2, g3, g4]; omega) ?_
    vc
    refine wp_let hF 19 (.u64 f.nan) (by vc [g5, g6]; omega) ?_
    vc
    refine wp_uninit 20 (by vc) ?_
    vc
    refine wp_letcall unpackS 21 [.u64 a, .i32 f.mbits, .i32 f.ebits, .ptr 4, .ptr 6, .ptr 15]
      (.i32 (clsF f a)) [] _ hu (by vc [unpackS]) (by simp [unpackS, St.H, g1, fmt_eq, ha]) rfl rfl
      (by vc) ?_
    simp only [fmt_eq]
    vc
    refine wp_letcall unpackS 22 [.u64 b, .i32 f.mbits, .i32 f.ebits, .ptr 5, .ptr 7, .ptr 16]
      (.i32 (clsF f b)) [] _ hu (by vc [unpackS]) (by simp [unpackS, St.H, g1, fmt_eq, hb]) rfl rfl
      (by vc) ?_
    simp only [fmt_eq]
    vc
    generalize signF f a = s at *
    generalize signF f b = t at *
    refine wp_let hF 20 (.u64 (f.sign ((s ^^^ t) == 1))) (by
      vc [se, Nat.mod_eq_of_lt sl]; omega) ?_
    vc
    refine wp_ifret hF (clsF f a = 2 ∨ clsF f b = 2) (.u64 f.nan) (by vc; omega)
      (fun h => ⟨by vc, by rw [ite_eq_left h], rfl⟩) (fun h => ?_)
    rw [ite_eq_right h]
    refine wp_ifret hF (clsF f a = 1 ∨ clsF f b = 1)
      (.u64 (if (clsF f a = 0 ∧ manF f a = 0) ∨ (clsF f b = 0 ∧ manF f b = 0) then f.nan
        else f.inf ((s ^^^ t) == 1))) (by vc; omega)
      (fun h => ⟨?_, by rw [ite_eq_left h], rfl⟩) (fun h => ?_)
    · vc [so]
      have hh : ((clsF f a = 0 → ¬ manF f a = 0) → clsF f b = 0 ∧ manF f b = 0) ↔
          (clsF f a = 0 ∧ manF f a = 0 ∨ clsF f b = 0 ∧ manF f b = 0) := by omega
      simp only [hh]; rfl
    rw [ite_eq_right h]
    generalize manF f a = m at *
    generalize manF f b = n at *
    generalize exF f a = e at *
    generalize exF f b = k at *
    obtain ⟨q0, q1, q2, q3, qm, qh, ql⟩ := mul_parts m n (by omega) (by omega)
    simp only [Nat.reducePow] at q0 q1 q2 q3 qm qh ql
    refine wp_let hF 10 (.u64 (m % 4294967296 * (n % 4294967296))) (by
      vc [mask32, Nat.mod_eq_of_lt q0]) ?_
    vc
    refine wp_let hF 11 (.u64 (m % 4294967296 * (n / 4294967296))) (by
      vc [mask32, Nat.mod_eq_of_lt q1]) ?_
    vc
    refine wp_let hF 12 (.u64 (m / 4294967296 * (n % 4294967296))) (by
      vc [mask32, Nat.mod_eq_of_lt q2]) ?_
    vc
    refine wp_let hF 13 (.u64 (m / 4294967296 * (n / 4294967296))) (by
      vc [Nat.mod_eq_of_lt q3]) ?_
    vc
    have hp : m * n < 2 ^ 53 * 2 ^ 53 := Nat.mul_lt_mul'' hma hmb
    generalize m % 4294967296 * (n % 4294967296) = p0 at *
    generalize m % 4294967296 * (n / 4294967296) = p1 at *
    generalize m / 4294967296 * (n % 4294967296) = p2 at *
    generalize m / 4294967296 * (n / 4294967296) = p3 at *
    refine wp_let hF 14 (.u64 (p0 / 4294967296 + p1 % 4294967296 + p2 % 4294967296)) (by
      vc [mask32]; omega) ?_
    vc
    generalize p0 / 4294967296 + p1 % 4294967296 + p2 % 4294967296 = mid at *
    refine wp_let hF 9 (.u64 (m * n % 18446744073709551616)) (by
      vc [mask32, or_low (Nat.mod_lt p0 (show 0 < 4294967296 by decide))]; exact ql) ?_
    vc
    refine wp_let hF 8 (.u64 (m * n / 18446744073709551616)) (by vc; omega) ?_
    vc
    refine wp_letop 15 (.i32 (e + k)) (by vc; omega) ?_
    vc
    have hw : m * n / 18446744073709551616 * 2 ^ 64 + m * n % 18446744073709551616 = m * n := by omega
    have hlo : m * n % 18446744073709551616 < 2 ^ 64 := by omega
    have hhi : m * n / 18446744073709551616 < 2 ^ 42 := by omega
    generalize m * n = P at *
    generalize P / 18446744073709551616 = hi at *
    generalize P % 18446744073709551616 = lo at *
    refine wp_seq (mulR f P (e + k) fun lo' e' l => mulSt f a b (.u32 s) (.u32 t) (.u64 m) (.u64 n) (.u64 hi)
      lo' (.u64 p0) (.u64 p1) (.u64 p2) (.u64 p3) (.u64 mid) (.i32 k) (.u64 (f.emask * 2 ^ f.mbits))
      (.u64 f.nan) (.u64 (f.sign ((s ^^^ t) == 1))) (.i32 (clsF f a)) (.i32 (clsF f b)) e' l) ?_ ?_
    · refine wp_ite hF (hi ≠ 0) (by vc) (fun h => ?_) (fun h => ?_)
      · have hl1 := blen_le hhi
        have hl0 : 1 ≤ blen hi := by rw [blen_ne h]; omega
        refine wp_let hF 17 (.i32 (blen hi)) (by vc [hl, lenS]; omega) ?_
        vc
        obtain ⟨j1, j2, j3⟩ := jam_words hlo rfl h (show blen hi < 64 by omega)
        rw [hw] at j1 j2
        have hjl : jam P (blen hi) < 2 ^ 64 := by
          rw [← j1]
          exact Nat.or_lt_two_pow (Nat.or_lt_two_pow j3
            (Nat.lt_of_le_of_lt (Nat.div_le_self ..) hlo)) (by split <;> decide)
        have hma : lo &&& 2 ^ blen hi - 1 = lo % 2 ^ blen hi := and_mask rfl
        refine wp_let hF 9 (.u64 (jam P (blen hi))) (by
          have h64 : ((64 : Int) - (blen hi : Int)).toNat = 64 - blen hi := by omega
          vc [h64, mask64 (show blen hi < 64 by omega), hma, Nat.mod_eq_of_lt j3, ← j1, bit64]
          refine ⟨by omega, fun h => ?_⟩
          omega) ?_
        vc
        refine wp_op 15 (.i32 (e + k + blen hi)) (by vc; omega) ?_
        refine ⟨jam P (blen hi), e + k + blen hi, _, rfl, hjl, by omega, by omega, fun x => ?_⟩
        apply round_jam
        right
        have : 2 ^ (f.mbits + 2) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · have : hi = 0 := by omega
        subst this
        exact ⟨lo, e + k, none, rfl, hlo, by omega, by omega, fun x => by rw [← hw]; simp⟩
    · rintro _ ⟨lo', e', l, rfl, h1, h2, h3, h4⟩
      rw [h4]
      refine wp_ret hF (.u64 (Ieee.round f ((s ^^^ t) == 1) lo' e')) ⟨?_, ?_, trivial⟩ ⟨rfl, rfl⟩
      · vc [mulSt, hr, roundS, g1]; omega
      · vc [mulSt, hr, roundS, fmt_eq]
  · exact hpre.elim

/-! ## `div` -/

/-- A number moved to the left until it has 63 digits. -/
theorem norm_bounds {m : Nat} (h : m ≠ 0) (h' : m < 9007199254740992) :
    1 ≤ blen m ∧ blen m ≤ 53 ∧ 2 ^ 52 ≤ m * 2 ^ (53 - blen m) ∧ m * 2 ^ (53 - blen m) < 2 ^ 53 := by
  have h1 := blen_le (k := 53) h'
  have h2 : 1 ≤ blen m := by rw [blen_ne h]; omega
  obtain ⟨b1, b2⟩ := log2_bounds h
  rw [← blen_ne h] at b2
  have h3 := Nat.mul_le_mul_right (2 ^ (53 - blen m)) b1
  have h4 := (Nat.mul_lt_mul_right (two_pow_pos (53 - blen m))).2 b2
  rw [← Nat.pow_add] at h3 h4
  rw [show m.log2 + (53 - blen m) = 52 by rw [blen_ne h] at *; omega] at h3
  rw [show blen m + (53 - blen m) = 53 by omega] at h4
  exact ⟨h2, h1, h3, h4⟩

/-- The objects of `div` in and after its loop. -/
def divSt (a b f s t n e k l inf nan sg ca cb : V) (eb : V) (m q : Nat) (i d : Option V) : St :=
  ⟨[], [⟨.int .ullong, some a⟩, ⟨.int .ullong, some b⟩,
  ⟨.int .int, some f⟩, ⟨.int .int, some eb⟩, ⟨.int .uint, some s⟩,
  ⟨.int .uint, some t⟩, ⟨.int .ullong, some (.u64 m)⟩, ⟨.int .ullong, some n⟩,
  ⟨.int .ullong, some (.u64 q)⟩, ⟨.int .int, some e⟩, ⟨.int .int, some k⟩, ⟨.int .int, i⟩,
  ⟨.int .int, some l⟩, ⟨.int .ullong, some inf⟩, ⟨.int .ullong, some nan⟩, ⟨.int .ullong, some sg⟩,
  ⟨.int .int, some ca⟩, ⟨.int .int, some cb⟩, ⟨.int .ullong, d⟩]⟩

/-- After `i` steps of the division of `M` by `N`, each of 11 binary digits:
the quotient and what remains. -/
def DivD (M N i r q : Nat) : Prop :=
  M * 2 ^ (11 * i) = N * q + r ∧ r < N ∧ q < 2 ^ (11 * i + 1)

/-- The invariant of the loop of `div`, with `c` of its 5 steps left. -/
def divRD (M N : Nat) (st : Nat → Nat → Option V → Option V → St) (c : Nat) (S : St) : Prop :=
  ∃ i r q d, c + i = 5 ∧ S = st r q (some (.i32 (i : Nat))) d ∧ DivD M N i r q

theorem DivD.step {M N i r q : Nat} (h : DivD M N i r q) :
    r * 2048 / N < 2048 ∧ DivD M N (i + 1) (r * 2048 - r * 2048 / N * N) (q * 2048 + r * 2048 / N) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hd : r * 2048 / N < 2048 := Nat.div_lt_of_lt_mul (by omega)
  have e1 : M * 2 ^ (11 * (i + 1)) = 2048 * (M * 2 ^ (11 * i)) := by
    rw [show 11 * (i + 1) = 11 * i + 11 by omega, Nat.pow_add, ← Nat.mul_assoc]; omega
  have e2 : 2 ^ (11 * (i + 1) + 1) = 2048 * 2 ^ (11 * i + 1) := by
    rw [show 11 * (i + 1) + 1 = (11 * i + 1) + 11 by omega, Nat.pow_add _ (11 * i + 1)]; omega
  have e3 := Nat.div_add_mod (r * 2048) N
  have e4 := Nat.mod_lt (r * 2048) (show 0 < N by omega)
  have e5 : N * (q * 2048 + r * 2048 / N) = 2048 * (N * q) + N * (r * 2048 / N) := by
    rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  refine ⟨hd, ?_, ?_, ?_⟩
  · rw [e1, e5, Nat.mul_comm _ N]; omega
  · rw [Nat.mul_comm _ N]; omega
  · omega

theorem DivD.jam {M N i r q : Nat} (h : DivD M N i r q) :
    q * 2 + (if r ≠ 0 then 1 else 0) = jamQ (M * 2 ^ (11 * i)) N := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold jamQ
  rw [h1, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt h2, Nat.mod_eq_of_lt h2]
  split <;> omega

/-- For the function for `long double` (`safecc.Front.Fp.Code10`), whose loop
gives one digit a step. After `i` steps of the division of `M` by `N`: the quotient has `i`
digits more, and `r` is twice what remains. -/
def DivI (M N i r q : Nat) : Prop :=
  M * 2 ^ i = 2 * (q * N) + r ∧ r < 2 * N ∧ q < 2 ^ i ∧ (i ≠ 0 → r % 2 = 0)

/-- The invariant of the loop of `div128`, with `c` of `n` steps left. -/
def divR (n M N : Nat) (st : Nat → Nat → Int → St) (c : Nat) (S : St) : Prop :=
  ∃ i r q : Nat, c + i = n ∧ S = st r q i ∧ DivI M N i r q

theorem DivI.step {M N i r q : Nat} (h : DivI M N i r q) :
    (N ≤ r → DivI M N (i + 1) ((r - N) * 2) (q * 2 + 1)) ∧
    (r < N → DivI M N (i + 1) (r * 2) (q * 2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : M * 2 ^ (i + 1) = 2 * (M * 2 ^ i) := by rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
  have e2 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; omega
  have e3 : (q * 2 + 1) * N = 2 * (q * N) + N := by rw [Nat.add_mul, Nat.mul_right_comm]; omega
  have e4 : q * 2 * N = 2 * (q * N) := by rw [Nat.mul_right_comm]; omega
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_, fun _ => ?_⟩ <;> omega

theorem DivI.jam {M N i r q : Nat} (h : DivI M N (i + 1) r q) :
    q * 2 + (if r ≠ 0 then 1 else 0) = jamQ (M * 2 ^ i) N := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h4 := h4 (by omega)
  have e1 : M * 2 ^ (i + 1) = 2 * (M * 2 ^ i) := by rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
  have e2 : M * 2 ^ i = r / 2 + N * q := by rw [Nat.mul_comm N]; omega
  unfold jamQ
  rw [e2, Nat.add_mul_div_left _ _ (by omega : 0 < N), Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  split <;> split <;> omega

theorem div_ok {F : Fns} (hF : F.Sep) (hu : F.e "__safecc_fp_unpack" = some unpackS)
    (hr : F.p "__safecc_fp_round" = some roundS) (hl : F.p "__safecc_fp_len" = some lenS) :
    POk F Core.div divS := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  unfold divS binS at hpre
  simp only at hpre
  split at hpre
  · rename_i a b mb eb
    obtain ⟨⟨f, hf, rfl, rfl⟩, ha, hb⟩ := hpre
    simp only [divS, binS, fmt_eq] at ha hb ⊢
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hf.lits
    have hsa := signF_lt f a
    have hsb := signF_lt f b
    obtain ⟨hx, hxb⟩ := xor_bit hsa hsb
    rw [div_cases hf.shape, ← hxb]
    have se := sign_eq hf.shape hx
    have sl := sign_lt hf.fits hx
    have so := sign_or hf.shape hx (inf_lt hf.shape)
    have hma := man53 hf.fits a
    have hmb := man53 hf.fits b
    have hnl := manF_lt (f := f) b
    have xa := exF_bounds hf.shape a
    have xb := exF_bounds hf.shape b
    obtain ⟨m2, m52, e2, e11, -, b1, b2, he, -, -, -, hs⟩ := hf.fits
    refine ⟨by simp [V.flat], by simp [argsOk, Core.div, V.hasTy], by simp [V.hasTy, Core.div], trivial, ?_⟩
    unfold Core.div
    refine wp_block (by decide) ?_
    vc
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
    refine wp_let hF 13 (.u64 (f.emask * 2 ^ f.mbits)) (by vc [g2, g3, g4]; omega) ?_
    vc
    refine wp_let hF 14 (.u64 f.nan) (by vc [g5, g6]; omega) ?_
    vc
    refine wp_uninit 15 (by vc) ?_
    vc
    refine wp_letcall unpackS 16 [.u64 a, .i32 f.mbits, .i32 f.ebits, .ptr 4, .ptr 6, .ptr 9]
      (.i32 (clsF f a)) [] _ hu (by vc [unpackS]) (by simp [unpackS, St.H, g1, fmt_eq, ha]) rfl rfl
      (by vc) ?_
    simp only [fmt_eq]
    vc
    refine wp_letcall unpackS 17 [.u64 b, .i32 f.mbits, .i32 f.ebits, .ptr 5, .ptr 7, .ptr 10]
      (.i32 (clsF f b)) [] _ hu (by vc [unpackS]) (by simp [unpackS, St.H, g1, fmt_eq, hb]) rfl rfl
      (by vc) ?_
    simp only [fmt_eq]
    vc
    generalize signF f a = s at *
    generalize signF f b = t at *
    refine wp_uninit 18 (by vc) ?_
    vc
    refine wp_let hF 15 (.u64 (f.sign ((s ^^^ t) == 1))) (by
      vc [se, Nat.mod_eq_of_lt sl]; omega) ?_
    vc
    refine wp_ifret hF (clsF f a = 2 ∨ clsF f b = 2 ∨ (clsF f a = 1 ∧ clsF f b = 1)) (.u64 f.nan)
      (by vc; omega) (fun h => ⟨by vc, by rw [ite_eq_left h], rfl⟩) (fun h => ?_)
    rw [ite_eq_right h]
    refine wp_ifret hF (clsF f a = 1) (.u64 (f.inf ((s ^^^ t) == 1))) (by vc; omega)
      (fun h => ⟨by vc [so]; rfl, by rw [ite_eq_left h], rfl⟩) (fun h => ?_)
    rw [ite_eq_right h]
    refine wp_ifret hF (clsF f b = 1) (.u64 (f.zero ((s ^^^ t) == 1))) (by vc; omega)
      (fun h => ⟨by vc; rfl, by rw [ite_eq_left h], rfl⟩) (fun h => ?_)
    rw [ite_eq_right h]
    generalize manF f a = m at *
    generalize manF f b = n at *
    generalize exF f a = e at *
    generalize exF f b = k at *
    refine wp_ifret hF (n = 0) (.u64 (if m = 0 then f.nan else f.inf ((s ^^^ t) == 1))) (by vc)
      (fun h => ⟨by vc [so]; rfl, by rw [ite_eq_left h], rfl⟩) (fun hn0 => ?_)
    rw [ite_eq_right hn0]
    refine wp_ifret hF (m = 0) (.u64 (f.sign ((s ^^^ t) == 1))) (by vc)
      (fun h => ⟨by vc, ?_, rfl⟩) (fun hm0 => ?_)
    · subst h; simp [jamQ, round_zero, Format.zero]
    obtain ⟨l1, l2, l3, l4⟩ := norm_bounds hm0 hma
    obtain ⟨r1, r2, r3, r4⟩ := norm_bounds hn0 hmb
    have hfin := div_round (D := 55) f ((s ^^^ t) == 1) (by omega) (by omega : 0 < n) hm0 hnl l3 r4 e k
    rw [show ((2 * f.mbits + 4 : Nat) : Int) = 2 * f.mbits + 4 by simp] at hfin
    rw [← hfin]
    clear hfin
    generalize hI : 53 - blen m = i at *
    generalize hJ : 53 - blen n = j at *
    refine wp_let hF 12 (.i32 i) (by vc [hl, lenS]; omega) ?_
    vc
    refine wp_letop 6 (.u64 (m * 2 ^ i)) (by vc; omega) ?_
    vc
    refine wp_letop 9 (.i32 (e - i)) (by vc; omega) ?_
    vc
    refine wp_let hF 12 (.i32 j) (by vc [hl, lenS]; omega) ?_
    vc
    refine wp_letop 7 (.u64 (n * 2 ^ j)) (by vc; omega) ?_
    vc
    refine wp_letop 10 (.i32 (k - j)) (by vc; omega) ?_
    vc
    refine wp_let hF 8 (.u64 0) (by vc) ?_
    vc
    generalize m * 2 ^ i = M at *
    generalize n * 2 ^ j = N at *
    -- the objects, by those the loop changes
    generalize hst : divSt (.u64 a) (.u64 b) (.i32 f.mbits) (.u32 s) (.u32 t) (.u64 N) (.i32 (e - i))
      (.i32 (k - j)) (.i32 j) (.u64 (f.emask * 2 ^ f.mbits)) (.u64 f.nan) (.u64 (f.sign ((s ^^^ t) == 1)))
      (.i32 (clsF f a)) (.i32 (clsF f b)) (.i32 f.ebits) = st
    -- the first digit
    refine wp_seq (fun S' => ∃ r q, S' = st r q none none ∧ DivD M N 0 r q) ?_ ?_
    · refine wp_ite hF (N ≤ M) (by vc) (fun h => ?_) (fun h => ?_)
      · refine wp_letop 6 (.u64 (M - N)) (by vc; exact wsub_le h (by omega)) ?_
        vc
        refine wp_set hF 8 (.u64 1) (by vc) ?_
        exact ⟨M - N, 1, by rw [← hst]; rfl, by omega, by omega, by decide⟩
      · exact ⟨M, 0, by rw [← hst]; rfl, by omega, by omega, by decide⟩
    rintro _ ⟨r, q, rfl, h0⟩
    refine wp_assoc ?_
    refine wp_let hF 11 (.i32 (0 : Nat)) (by subst hst; vc [divSt]) ?_
    refine wp_seq (fun S' => ∃ r q d, S' = st r q (some (.i32 (5 : Nat))) d ∧ DivD M N 5 r q) ?_ ?_
    · refine wp_for (divRD M N st) 5 (fun c => c ≠ 0) ?_ ?_ (fun _ h => h) ?_ ?_
      · exact ⟨0, r, q, none, rfl, by rw [← hst]; rfl, h0⟩
      · rintro c _ ⟨i, r, q, d, h1, rfl, h2⟩
        subst hst
        vc [divSt]; omega
      · rintro c _ - ⟨i, r, q, d, h1, rfl, h2⟩
        have hq : q < 2 ^ 45 := Nat.lt_of_lt_of_le h2.2.2 (Nat.pow_le_pow_right (by decide) (by omega))
        have hr := h2.2.1
        obtain ⟨s1, s2⟩ := h2.step
        have s3 := s2.2.1
        have s4 : r * 2048 / N * N ≤ r * 2048 := Nat.div_mul_le_self ..
        subst hst
        refine wp_letop 6 (.u64 (r * 2048)) (by vc [divSt]; omega) ?_
        vc [divSt]
        refine wp_let hF 18 (.u64 (r * 2048 / N)) (by vc; omega) ?_
        vc
        generalize r * 2048 / N = D at *
        refine wp_letop 6 (.u64 (r * 2048 - D * N)) (by
          vc; rw [Nat.mod_eq_of_lt (by omega)]; exact wsub_le s4 (by omega)) ?_
        vc
        refine wp_set hF 8 (.u64 (q * 2048 + D)) (by vc; omega) ?_
        vc
        refine wp_op 11 (.i32 ((i + 1 : Nat) : Int)) (by vc; omega) ?_
        exact ⟨i + 1, r * 2048 - D * N, q * 2048 + D, some (.u64 D), by omega, rfl, s2⟩
      · rintro c _ hc ⟨i, r, q, d, h1, rfl, h2⟩
        obtain rfl : i = 5 := by omega
        exact ⟨r, q, d, rfl, h2⟩
    · rintro _ ⟨r, q, d, rfl, h⟩
      have hq : q < 2 ^ 56 := h.2.2
      have hj := h.jam
      rw [show 11 * 5 = 55 from rfl] at hj
      subst hst
      generalize jamQ (M * 2 ^ 55) N = J at *
      have hJl : J ≤ q * 2 + 1 := by rw [← hj]; split <;> omega
      refine wp_let hF 8 (.u64 J) (by
        vc [divSt, bit64, ← hj]
        have hor : q * 2 ||| 1 = q * 2 + 1 := by rw [or_one]; omega
        rw [Nat.mod_eq_of_lt (by omega)]
        split <;> simp [hor]) ?_
      vc [divSt]
      refine wp_ret hF (.u64 (Ieee.round f ((s ^^^ t) == 1) J (e - i - (k - j) - 56)))
        ⟨?_, ?_, trivial⟩ ⟨rfl, rfl⟩
      · vc [hr, roundS, g1]; omega
      · vc [hr, roundS, fmt_eq]
  · exact hpre.elim

end safecc.Front.Fp
