-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Code4
import safecc.Front.Fp.Code9

/-!
# Division of `long double`

`div128` does what `safecc.Front.Fp.Spec128` says.  Its loop is the one of
`div` with numbers of two words, and so is its invariant (`DivI`).
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Ieee

variable {F : Fns}

/-- The objects of `div128` in and after its loop. -/
def divqSt (a b s t : V) (nh nl : Nat) (sg e k l ca cb : V) (m q : Nat) (i : Int) : St :=
  ⟨[], [⟨ldTy, some a⟩, ⟨ldTy, some b⟩, ⟨.int .uint, some s⟩, ⟨.int .uint, some t⟩,
    uCell (m / 18446744073709551616), uCell (m % 18446744073709551616), uCell nh, uCell nl,
    uCell (q / 18446744073709551616), uCell (q % 18446744073709551616),
    ⟨.int .ullong, some sg⟩, ⟨.int .int, some e⟩, ⟨.int .int, some k⟩, ⟨.int .int, some (.i32 i)⟩,
    ⟨.int .int, some l⟩, ⟨.int .int, some ca⟩, ⟨.int .int, some cb⟩]⟩

/-- Twice a number of two words. -/
theorem dbl {X : Nat} (h : X * 2 < 2 ^ 128) :
    (X / 18446744073709551616 * 2 % 18446744073709551616 ||| X % 18446744073709551616 / 9223372036854775808) =
      X * 2 / 18446744073709551616 ∧
    X % 18446744073709551616 * 2 % 18446744073709551616 = X * 2 % 18446744073709551616 := by
  have h1 := @shl_words (X / 2 ^ 64) (X % 2 ^ 64) 1 (Nat.mod_lt _ (by decide)) (by decide) (by decide)
    (by rw [words]; exact h)
  rw [words] at h1
  obtain ⟨a1, a2, a3⟩ := h1
  simp only [Nat.reducePow, Nat.reduceSub, Nat.pow_one] at a1 a2 a3
  exact ⟨by rw [Nat.mod_eq_of_lt a1, a2], a3⟩

/-- A digit one in the last place of an even number. -/
theorem dbl1 (X : Nat) : (X * 2 % 18446744073709551616 ||| 1) = (X * 2 + 1) % 18446744073709551616 ∧
    X * 2 / 18446744073709551616 = (X * 2 + 1) / 18446744073709551616 := by
  rw [or_one]; omega

/-- The comparison of the loop. -/
theorem le_two (N r : Nat) : N ≤ r ↔ N / 18446744073709551616 < r / 18446744073709551616 ∨
    (r / 18446744073709551616 = N / 18446744073709551616 ∧
      N % 18446744073709551616 ≤ r % 18446744073709551616) := by omega

/-- The difference of the loop. -/
theorem sub_le {N r : Nat} (h : N ≤ r) :
    N / 18446744073709551616 + (if r % 18446744073709551616 < N % 18446744073709551616 then 1 else 0) ≤
      r / 18446744073709551616 ∧
    r / 18446744073709551616 - (N / 18446744073709551616 +
      if r % 18446744073709551616 < N % 18446744073709551616 then 1 else 0) = (r - N) / 18446744073709551616 ∧
    wsub 18446744073709551616 (r % 18446744073709551616) (N % 18446744073709551616) =
      (r - N) % 18446744073709551616 := by
  unfold wsub
  split <;> omega

/-- A mantissa with its first digit at place 126. -/
theorem norm_bounds128 {m : Nat} (h0 : m ≠ 0) (h : m < 2 ^ 113) :
    1 ≤ blen m ∧ blen m ≤ 113 ∧ 2 ^ 126 ≤ m * 2 ^ (127 - blen m) ∧ m * 2 ^ (127 - blen m) < 2 ^ 127 := by
  have h1 := blen_le h
  obtain ⟨b1, b2⟩ := log2_bounds h0
  have h2 := blen_ne h0
  refine ⟨by omega, h1, ?_, ?_⟩
  · have := Nat.mul_le_mul_right (2 ^ (127 - blen m)) b1
    rw [← Nat.pow_add, show m.log2 + (127 - blen m) = 126 by omega] at this
    exact this
  · have := Nat.mul_lt_mul_of_pos_right b2 (two_pow_pos (127 - blen m))
    rw [← Nat.pow_add, show m.log2 + 1 + (127 - blen m) = 127 by omega] at this
    exact this

theorem div128_ok (hF : F.Sep) (hmk : F.p "__safecc_fp_mk128" = some mkS)
    (hu : F.e "__safecc_fp_unpackq" = some unpackqS) (hs : F.e "__safecc_fp_shlq" = some shlqS)
    (hl : F.p "__safecc_fp_lenq" = some lenqS) (hr : F.p "__safecc_fp_roundq" = some roundqS) :
    POk F Core.div128 divqS := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  unfold divqS binQ at hpre
  simp only at hpre
  split at hpre
  · rename_i al ah bl bh
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hpre
    refine ⟨by simp [V.flat], by simp [argsOk, Core.div128, V.hasTy], trivial, trivial, ?_⟩
    simp only [divqS, binQ]
    have hsa := signF_lt binary128 (ldN al ah)
    have hsb := signF_lt binary128 (ldN bl bh)
    obtain ⟨hx, hxb⟩ := xor_bit hsa hsb
    rw [div_cases shape128, ← hxb]
    have hma := man113 (ldN al ah)
    have hmb := man113 (ldN bl bh)
    have xa := ex128 (ldN al ah)
    have xb := ex128 (ldN bl bh)
    unfold Core.div128
    refine wp_block (by decide) ?_
    vc
    refine wp_uninit 2 (by vc) ?_
    refine wp_uninit 3 (by vc) ?_
    refine wp_uninit 4 (by vc) ?_
    refine wp_uninit 5 (by vc) ?_
    refine wp_uninit 6 (by vc) ?_
    refine wp_uninit 7 (by vc) ?_
    vc
    refine wp_let hF 8 (.u64 0) (by vc) ?_
    vc
    refine wp_let hF 9 (.u64 0) (by vc) ?_
    vc
    refine wp_uninit 10 (by vc) ?_
    refine wp_uninit 11 (by vc) ?_
    refine wp_uninit 12 (by vc) ?_
    refine wp_uninit 13 (by vc) ?_
    refine wp_uninit 14 (by vc) ?_
    vc
    refine wp_letcall unpackqS 15 [.agg al ah, .ptr 2, .ptr 4, .ptr 5, .ptr 11]
      (.i32 (clsF binary128 (ldN al ah))) [] _ hu (by vc [unpackqS, ldTy])
      (by simp only [unpackqS, St.H]; exact ⟨a1, a2, rfl, rfl, rfl, rfl, by decide⟩) rfl rfl (by vc) ?_
    vc [uCell]
    refine wp_letcall unpackqS 16 [.agg bl bh, .ptr 3, .ptr 6, .ptr 7, .ptr 12]
      (.i32 (clsF binary128 (ldN bl bh))) [] _ hu (by vc [unpackqS, ldTy])
      (by simp only [unpackqS, St.H]; exact ⟨b1, b2, rfl, rfl, rfl, rfl, by decide⟩) rfl rfl (by vc) ?_
    vc [uCell]
    generalize clsF binary128 (ldN al ah) = ca at *
    generalize clsF binary128 (ldN bl bh) = cb at *
    generalize signF binary128 (ldN al ah) = s at *
    generalize signF binary128 (ldN bl bh) = t at *
    generalize manF binary128 (ldN al ah) = m at *
    generalize manF binary128 (ldN bl bh) = n at *
    generalize exF binary128 (ldN al ah) = e at *
    generalize exF binary128 (ldN bl bh) = k at *
    refine wp_let hF 10 (.u64 ((s ^^^ t) * 2 ^ 63)) (by vc; omega) ?_
    vc
    refine wp_ifret hF (ca = 2 ∨ cb = 2 ∨ (ca = 1 ∧ cb = 1)) (.agg 0 9223231299366420480) (by vc; omega)
      (fun h => ⟨by vc [hmk, mkS, ldTy], by rw [ite_eq_left h, nanV], rfl⟩) (fun h => ?_)
    rw [ite_eq_right h]
    refine wp_ifret hF (ca = 1) (.agg 0 ((s ^^^ t) * 2 ^ 63 + 32767 * 2 ^ 48)) (by vc; omega)
      (fun h => ⟨by vc [hmk, mkS, ldTy, sign_inf]; omega, by rw [ite_eq_left h, infV hx], rfl⟩) (fun h => ?_)
    rw [ite_eq_right h]
    refine wp_ifret hF (cb = 1) (.agg 0 ((s ^^^ t) * 2 ^ 63)) (by vc; omega)
      (fun h => ⟨by vc [hmk, mkS, ldTy]; omega, by rw [ite_eq_left h, zeroV hx], rfl⟩) (fun h => ?_)
    rw [ite_eq_right h]
    have hm128 : m < 2 ^ 128 := Nat.lt_trans hma (by decide)
    have hn128 : n < 2 ^ 128 := Nat.lt_trans hmb (by decide)
    have eM := words m
    have eN := words n
    have hM0 : (m < 2 ^ 64 ∧ m % 2 ^ 64 = 0) ↔ m = 0 := by omega
    have hN0 : (n < 2 ^ 64 ∧ n % 2 ^ 64 = 0) ↔ n = 0 := by omega
    simp only [Nat.reducePow] at hM0 hN0 eM eN
    refine wp_ifret hF (n = 0) (if m = 0 then .agg 0 9223231299366420480
        else .agg 0 ((s ^^^ t) * 2 ^ 63 + 32767 * 2 ^ 48)) (by vc; omega)
      (fun h => ⟨⟨?_, ?_, ?_⟩, ?_, rfl⟩) (fun hn0 => ?_)
    · vc [hmk, mkS, ldTy, sign_inf]; omega
    · vc [hmk, mkS, sign_inf]
      simp only [hM0]
    · split <;> trivial
    · rw [ite_eq_left h]; split
      · rw [nanV]
      · rw [infV hx]
    rw [ite_eq_right hn0]
    refine wp_ifret hF (m = 0) (.agg 0 ((s ^^^ t) * 2 ^ 63)) (by vc; omega)
      (fun h => ⟨by vc [hmk, mkS, ldTy]; omega, ?_, rfl⟩) (fun hm0 => ?_)
    · subst h; rw [← zeroV hx]; simp [jamQ, round_zero]
    clear hM0 hN0
    obtain ⟨l1, l2, l3, l4⟩ := norm_bounds128 hm0 hma
    obtain ⟨r1, r2, r3, r4⟩ := norm_bounds128 hn0 hmb
    have hfin := div_round binary128 ((s ^^^ t) == 1) (by omega : 0 < n) hm0 hmb l3 r4 e k
    rw [show ((2 * binary128.mbits + 4 : Nat) : Int) = 2 * binary128.mbits + 4 by simp] at hfin
    rw [← hfin, show (binary128.mbits + 3 : Nat) = 115 from rfl,
      show ((binary128.mbits : Nat) : Int) + 4 = 116 from rfl]
    clear hfin
    generalize hI : 127 - blen m = i at *
    generalize hJ : 127 - blen n = j at *
    have hMl := word_lo (m * 2 ^ i)
    have hNl := word_lo (n * 2 ^ j)
    have hNh := word_hi (Nat.lt_trans r4 (by decide))
    refine wp_let hF 14 (.i32 i) (by
      vc [hl, lenqS, eM, word_lo, word_hi hm128]; omega) ?_
    vc
    refine wp_shlseq 4 5 i m hs (by vc [shlqS]) (num_at hm128 (by decide) rfl rfl) (by omega)
      (Nat.lt_trans l4 (by decide)) ?_
    vc [setW, uCell]
    refine wp_letop 11 (.i32 (e - i)) (by vc; omega) ?_
    vc
    refine wp_let hF 14 (.i32 j) (by
      vc [hl, lenqS, eN, word_lo, word_hi hn128]; omega) ?_
    vc
    refine wp_shlseq 6 7 j n hs (by vc [shlqS]) (num_at hn128 (by decide) rfl rfl) (by omega)
      (Nat.lt_trans r4 (by decide)) ?_
    vc [setW, uCell]
    refine wp_letop 12 (.i32 (k - j)) (by vc; omega) ?_
    vc
    refine wp_assoc ?_
    refine wp_let hF 13 (.i32 (0 : Nat)) (by vc) ?_
    vc
    clear hm0 hn0 hma hmb hm128 hn128 eM eN l1 r1
    generalize m * 2 ^ i = M at *
    generalize n * 2 ^ j = N at *
    -- the objects, by those the loop changes
    generalize hst : divqSt (.agg al ah) (.agg bl bh) (.u32 s) (.u32 t) (N / 18446744073709551616)
      (N % 18446744073709551616) (.u64 ((s ^^^ t) * 2 ^ 63)) (.i32 (e - i)) (.i32 (k - j)) (.i32 j)
      (.i32 ca) (.i32 cb) = st
    refine wp_seq (fun S' => ∃ r q, S' = st r q (116 : Nat) ∧ DivI M N 116 r q) ?_ ?_
    · refine wp_for (divR 116 M N st) 116 (fun c => c ≠ 0) ?_ ?_ (fun _ h => h) ?_ ?_
      · refine ⟨0, M, 0, rfl, by rw [← hst]; rfl, by simp, by omega, by simp, by simp⟩
      · rintro c _ ⟨i, r, q, h1, rfl, h2⟩
        subst hst
        vc [divqSt, uCell]; omega
      · rintro c _ - ⟨i, r, q, h1, rfl, h2⟩
        have hq : q < 2 ^ 116 := Nat.lt_of_lt_of_le h2.2.2.1 (Nat.pow_le_pow_right (by decide) (by omega))
        have hr := h2.2.1
        obtain ⟨s1, s2⟩ := h2.step
        obtain ⟨d1, d2⟩ := @dbl q (by omega)
        obtain ⟨d3, d4⟩ := dbl1 q
        have hrl := word_lo r
        have hrh := @word_hi r (by omega)
        subst hst
        refine wp_let hF 8 (.u64 (q * 2 / 18446744073709551616)) (by vc [divqSt, uCell, d1]) ?_
        vc [divqSt, uCell]
        refine wp_letop 9 (.u64 (q * 2 % 18446744073709551616)) (by vc [d2]) ?_
        vc
        refine wp_iteseq hF (N ≤ r) (by vc; rw [le_two N r]; omega) (fun h => ?_) (fun h => ?_)
        · obtain ⟨c1, c2, c3⟩ := sub_le h
          obtain ⟨g1, g2⟩ := @dbl (r - N) (by omega)
          have hb := ite_bit (r % 18446744073709551616 < N % 18446744073709551616)
          refine wp_assoc ?_
          refine wp_letop 4 (.u64 ((r - N) / 18446744073709551616)) (by
            vc [bit1]
            rw [Nat.mod_eq_of_lt (by omega), wsub_le c1 hrh]; exact c2) ?_
          vc
          refine wp_assoc ?_
          refine wp_letop 5 (.u64 ((r - N) % 18446744073709551616)) (by vc [c3]) ?_
          vc
          refine wp_letop 9 (.u64 ((q * 2 + 1) % 18446744073709551616)) (by vc [d3]) ?_
          vc
          refine wp_let hF 4 (.u64 ((r - N) * 2 / 18446744073709551616)) (by vc [g1]) ?_
          vc
          refine wp_op 5 (.u64 ((r - N) * 2 % 18446744073709551616)) (by vc [g2]) ?_
          vc
          refine wp_op 13 (.i32 ((i + 1 : Nat) : Int)) (by vc; omega) ?_
          refine ⟨i + 1, (r - N) * 2, q * 2 + 1, by omega, ?_, s1 h⟩
          unfold divqSt; rw [← d4]; rfl
        · obtain ⟨g1, g2⟩ := @dbl r (by omega)
          refine wp_skipseq ?_
          refine wp_let hF 4 (.u64 (r * 2 / 18446744073709551616)) (by vc [g1]) ?_
          vc
          refine wp_op 5 (.u64 (r * 2 % 18446744073709551616)) (by vc [g2]) ?_
          vc
          refine wp_op 13 (.i32 ((i + 1 : Nat) : Int)) (by vc; omega) ?_
          exact ⟨i + 1, r * 2, q * 2, by omega, rfl, s2 (by omega)⟩
      · rintro c _ hc ⟨i, r, q, h1, rfl, h2⟩
        obtain rfl : i = 116 := by omega
        exact ⟨r, q, rfl, h2⟩
    · rintro _ ⟨r, q, rfl, h⟩
      have hq : q < 2 ^ 116 := h.2.2.1
      have hj := h.jam
      subst hst
      generalize jamQ (M * 2 ^ 115) N = J at *
      have hJl : J ≤ q * 2 + 1 := by rw [← hj]; split <;> omega
      obtain ⟨d1, d2⟩ := @dbl q (by omega)
      obtain ⟨d3, d4⟩ := dbl1 q
      have eJ := words J
      have hJ1 := word_lo J
      have hJ2 := @word_hi J (by omega)
      simp only [Nat.reducePow] at eJ
      have hr0 : (r < 18446744073709551616 ∧ r % 18446744073709551616 = 0) ↔ r = 0 := by omega
      have hh : J / 18446744073709551616 = q * 2 / 18446744073709551616 := by
        rw [← hj]; split
        · exact d4.symm
        · rfl
      have hlo : J % 18446744073709551616 =
          (q * 2 % 18446744073709551616 ||| if r = 0 then 0 else 1) := by
        rw [← hj]; by_cases h0 : r = 0
        · simp [h0]
        · rw [ite_eq_right h0, ite_eq_left h0]; exact d3.symm
      refine wp_let hF 8 (.u64 (J / 18446744073709551616)) (by vc [divqSt, uCell, d1, hh]) ?_
      vc [divqSt, uCell]
      refine wp_let hF 9 (.u64 (J % 18446744073709551616)) (by
        vc [hr0, bit64, d2, hlo]) ?_
      vc
      refine wp_ret hF (ldV (Ieee.round binary128 ((s ^^^ t) == 1) J (e - i - (k - j) - 116)))
        ⟨?_, ?_, trivial⟩ ⟨rfl, rfl⟩
      · vc [hr, roundqS, ldTy]; omega
      · vc [hr, roundqS, eJ]
  · exact hpre.elim

end safecc.Front.Fp
