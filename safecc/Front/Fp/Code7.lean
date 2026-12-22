-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Code6
import safecc.Front.Fp.Wrap

/-!
# Conversions and comparison of `long double`

`neg128`, `widen`, `narrow`, `q2u` and `cmp128` do what
`safecc.Front.Fp.Spec128` says.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Ieee

variable {F : Fns}

theorem nanV : ldV binary128.nan = .agg 0 9223231299366420480 := by decide
theorem infV {n : Nat} (hn : n < 2) : ldV (binary128.inf (n == 1)) = .agg 0 (n * 2 ^ 63 + 32767 * 2 ^ 48) := by
  rw [inf128 hn, ldV, Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide)]
theorem zeroV {n : Nat} (hn : n < 2) : ldV (binary128.zero (n == 1)) = .agg 0 (n * 2 ^ 63) := by
  show ldV (binary128.sign (n == 1)) = _
  rw [sign128 hn, ldV, Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide)]

theorem sign_inf (n : Nat) : n * 9223372036854775808 ||| 9223090561878065152 = n * 2 ^ 63 + 32767 * 2 ^ 48 :=
  sign_word (by decide)

/-- The sign bit of the high word is that of the encoding. -/
theorem neg_words {lo hi : Nat} (h1 : lo < 2 ^ 64) (h2 : hi < 2 ^ 64) :
    ldV (Ieee.neg binary128 (ldN lo hi)) = .agg lo (hi ^^^ 9223372036854775808) := by
  rw [xor64 h2]
  unfold Ieee.neg ldN
  have w1 : binary128.width - 1 = 63 + 64 := by decide
  have w2 : binary64.width - 1 = 63 := by decide
  rw [w1, w2, Nat.pow_add]
  by_cases h : 2 ^ 63 ≤ hi
  · have e : hi * 2 ^ 64 + lo - 2 ^ 63 * 2 ^ 64 = (hi - 2 ^ 63) * 2 ^ 64 + lo := by
      rw [Nat.sub_mul]; have := Nat.mul_le_mul_right (2 ^ 64) h; omega
    have := Nat.mul_le_mul_right (2 ^ 64) h
    rw [ite_eq_left (Nat.le_add_right_of_le this), ite_eq_left h, e, ldV_words h1]
  · have h' : hi + 1 ≤ 2 ^ 63 := by omega
    have := Nat.mul_le_mul_right (2 ^ 64) h'
    have e : hi * 2 ^ 64 + lo + 2 ^ 63 * 2 ^ 64 = (hi + 2 ^ 63) * 2 ^ 64 + lo := by
      rw [Nat.add_mul]; omega
    rw [ite_eq_right (by rw [Nat.add_mul] at this; omega), ite_eq_right h, e, ldV_words h1]

theorem neg128_ok (hF : F.Sep) (hmk : F.p "__safecc_fp_mk128" = some mkS)
    (hlo : F.p "__safecc_fp_lo128" = some loS) (hhi : F.p "__safecc_fp_hi128" = some hiS) :
    POk F Core.neg128 negqS := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  unfold negqS unQ at hpre
  simp only at hpre
  split at hpre
  · rename_i lo hi
    obtain ⟨h1, h2⟩ := hpre
    refine ⟨by simp [V.flat], by simp [argsOk, Core.neg128, V.hasTy], trivial, trivial, ?_⟩
    simp only [negqS, unQ]
    rw [neg_words h1 h2]
    unfold Core.neg128
    refine wp_block (by decide) ?_
    have hx : hi ^^^ 9223372036854775808 < 18446744073709551616 := Nat.xor_lt_two_pow (n := 64) h2 (by decide)
    vc
    refine wp_ret hF _ ⟨?_, rfl, ?_⟩ ⟨?_, rfl⟩ <;> vc [hmk, hlo, hhi, mkS, loS, hiS, ldTy]
    omega
  · exact hpre.elim

theorem widen_ok (hF : F.Sep) (hmk : F.p "__safecc_fp_mk128" = some mkS)
    (hu : F.e "__safecc_fp_unpack" = some unpackS) (hr : F.p "__safecc_fp_roundq" = some roundqS) :
    POk F Core.widen widenS := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  unfold widenS at hpre
  simp only at hpre
  split at hpre
  · rename_i a mb eb
    obtain ⟨⟨f, hf, rfl, rfl⟩, ha⟩ := hpre
    simp only [widenS, fmt_eq] at ha ⊢
    have hfl := hf.lits
    have hex := exF_bounds hf.shape a
    have hma := man53 hf.fits a
    have hsg := signF_lt f a
    obtain ⟨m2, m52, e2, e11, -, b1, b2, he, -, -, -, -⟩ := hf.fits
    refine ⟨by simp [V.flat], by simp [argsOk, Core.widen, V.hasTy], trivial, trivial, ?_⟩
    unfold Core.widen
    refine wp_block (by decide) ?_
    vc
    refine wp_uninit 3 (by vc) ?_
    refine wp_uninit 4 (by vc) ?_
    refine wp_uninit 5 (by vc) ?_
    vc
    refine wp_letcall unpackS 6 [.u64 a, .i32 f.mbits, .i32 f.ebits, .ptr 3, .ptr 4, .ptr 5]
      (.i32 (clsF f a)) [] _ hu (by vc [unpackS]) (by simp [unpackS, St.H, hfl.ok, fmt_eq, ha]) rfl rfl
      (by vc) ?_
    simp only [fmt_eq]
    vc
    unfold Ieee.convert
    rw [decode_eq hf.shape]
    refine wp_ifret hF (clsF f a = 2) (.agg 0 9223231299366420480) (by vc; omega)
      (fun h => ⟨by vc [hmk, mkS, ldTy], ?_, rfl⟩) (fun h2 => ?_)
    · simp only [h, ite_true, nanV]
    refine wp_ifret hF (clsF f a = 1) (.agg 0 (signF f a * 2 ^ 63 + 32767 * 2 ^ 48)) (by vc; omega)
      (fun h => ⟨?_, ?_, rfl⟩) (fun h1 => ?_)
    · have : signF f a * 9223372036854775808 % 18446744073709551616 = signF f a * 9223372036854775808 := by omega
      vc [hmk, mkS, ldTy, this, sign_inf]; omega
    · simp only [h, ite_true, show ¬ (1 = 2) by decide, ite_false, infV hsg]
    simp only [h1, h2, ite_false]
    refine wp_ret hF _ ⟨?_, rfl, ?_⟩ ⟨?_, rfl⟩
    · vc [hr, roundqS, ldTy]; omega
    · vc [hr, roundqS, ldV]
    · vc [hr, roundqS]
  · exact hpre.elim

/-- The objects of `narrow` before it rounds. -/
def narSt (f : Format) (lo hi s h l : Nat) (e : Int) (k c : Option V) : St :=
  ⟨[], [⟨ldTy, some (.agg lo hi)⟩, ⟨.int .int, some (.i32 f.mbits)⟩, ⟨.int .int, some (.i32 f.ebits)⟩,
    ⟨.int .uint, some (.u32 s)⟩, uCell h, uCell l, ⟨.int .int, some (.i32 e)⟩, ⟨.int .int, k⟩,
    uCell (f.emask * 2 ^ f.mbits), ⟨.int .int, c⟩]⟩

/-- What is left to round fits in one word. -/
def narR (f : Format) (lo hi s W : Nat) (e : Int) (S : St) : Prop :=
  ∃ h l e' k c, S = narSt f lo hi s h l e' k c ∧ l < 2 ^ 64 ∧ -20000 ≤ e' ∧ e' ≤ 20000 ∧
    ∀ x, Ieee.round f x W e = Ieee.round f x l e'

theorem narrow_ok (hF : F.Sep) (hu : F.e "__safecc_fp_unpackq" = some unpackqS)
    (hs : F.e "__safecc_fp_shrq" = some shrqS) (hl : F.p "__safecc_fp_len" = some lenS)
    (hr : F.p "__safecc_fp_round" = some roundS) : POk F Core.narrow narrowS := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  unfold narrowS at hpre
  simp only at hpre
  split at hpre
  · rename_i lo hi mb eb
    obtain ⟨⟨f, hf, rfl, rfl⟩, h1, h2⟩ := hpre
    simp only [narrowS, fmt_eq]
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hf.lits
    have hcl := (cls_mag shape128 (ldN lo hi)).2.2
    have hma := man113 (ldN lo hi)
    have hex := ex128 (ldN lo hi)
    have hsg := signF_lt binary128 (ldN lo hi)
    obtain ⟨m2, m52, e2, e11, -, b1, b2, he, -, -, -, -⟩ := hf.fits
    refine ⟨by simp [V.flat], by simp [argsOk, Core.narrow, V.hasTy], trivial, trivial, ?_⟩
    unfold Core.narrow
    refine wp_block (by decide) ?_
    vc
    refine wp_uninit 3 (by vc) ?_
    refine wp_uninit 4 (by vc) ?_
    refine wp_uninit 5 (by vc) ?_
    refine wp_uninit 6 (by vc) ?_
    refine wp_uninit 7 (by vc) ?_
    vc
    refine wp_let hF 8 (.u64 (f.emask * 2 ^ f.mbits)) (by vc [g2, g3, g4]; omega) ?_
    vc
    refine wp_letcall unpackqS 9 [.agg lo hi, .ptr 3, .ptr 4, .ptr 5, .ptr 6]
      (.i32 (clsF binary128 (ldN lo hi))) [] _ hu (by vc [unpackqS, ldTy])
      (by simp only [unpackqS, St.H]; exact ⟨h1, h2, rfl, rfl, rfl, rfl, by decide⟩) rfl rfl (by vc) ?_
    rw [convert_cases shape128]
    generalize clsF binary128 (ldN lo hi) = c at *
    generalize signF binary128 (ldN lo hi) = s at *
    generalize manF binary128 (ldN lo hi) = W at *
    generalize exF binary128 (ldN lo hi) = e at *
    vc [uCell]
    refine wp_ifret hF (c = 2) (.u64 f.nan) (by vc; omega) (fun h => ⟨by vc [g5, g6]; omega, ?_, rfl⟩)
      (fun h2 => ?_)
    · simp only [h, ite_true]
    refine wp_ifret hF (c = 1) (.u64 (f.inf (s == 1))) (by vc; omega) (fun h => ⟨?_, ?_, rfl⟩) (fun h1 => ?_)
    · vc [sign_eq hf.shape hsg, Nat.mod_eq_of_lt (sign_lt hf.fits hsg),
        sign_or hf.shape hsg (inf_lt hf.shape)]
      exact ⟨by omega, rfl⟩
    · simp only [h, ite_true, show ¬ (1 = 2) by decide, ite_false]
    simp only [h1, h2, ite_false]
    have hw := words W
    have hwl := word_lo W
    have hwh : W / 2 ^ 64 < 2 ^ 49 := by apply Nat.div_lt_of_lt_mul; rw [← Nat.pow_add]; exact hma
    refine wp_seq (narR f lo hi s W e) ?_ ?_
    · refine wp_ite hF (W / 18446744073709551616 ≠ 0) (by vc) (fun h => ?_) (fun h => ?_)
      · have hl1 := blen_le hwh
        have hl0 : 1 ≤ blen (W / 2 ^ 64) := by rw [blen_ne h]; omega
        refine wp_let hF 7 (.i32 (blen (W / 2 ^ 64))) (by vc [hl, lenS]; exact Nat.lt_trans hwh (by decide)) ?_
        vc
        obtain ⟨j1, j2, j3⟩ := jam_words (hi := W / 2 ^ 64) (lo := W % 2 ^ 64) hwl rfl h
          (show blen (W / 2 ^ 64) < 64 by omega)
        obtain ⟨hql, hjl⟩ := jam_word (hi := W / 2 ^ 64) hwl
        rw [hw] at j1 j2 hql hjl
        simp only [Nat.reducePow] at j2 hl1 hl0 j3 hql hjl
        generalize blen (W / 18446744073709551616) = k at *
        have hq0 : W / 2 ^ k / 18446744073709551616 = 0 := Nat.div_eq_of_lt hql
        have hq1 : W / 2 ^ k % 18446744073709551616 = W / 2 ^ k := Nat.mod_eq_of_lt hql
        have hrd : ∀ x, Ieee.round f x W e = Ieee.round f x (jam W k) (e + k) := fun x => by
          apply round_jam
          right
          have : 2 ^ (f.mbits + 2) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        refine wp_shrif 4 5 k W hs (by vc [shrqS])
          (num_words (word_hi (Nat.lt_trans hma (by decide))) hwl (by decide) rfl rfl hw) (by omega)
          (fun hc => ?_) (fun hc => ?_) <;> vc [setW, uCell, hq0, hq1]
        · refine wp_letop 5 (.u64 (jam W k)) (by
            vc; rw [← jam_or, ite_eq_left hc]) ?_
          vc
          refine wp_op 6 (.i32 (e + k)) (by vc; omega) ?_
          exact ⟨0, jam W k, e + k, some (.i32 k), some (.i32 c), rfl, hjl, by omega, by omega, hrd⟩
        · refine wp_skipseq ?_
          refine wp_op 6 (.i32 (e + k)) (by vc; omega) ?_
          refine ⟨0, jam W k, e + k, some (.i32 k), some (.i32 c), ?_, hjl, by omega, by omega, hrd⟩
          rw [jam_exact hc]; rfl
      · have h0 : W / 18446744073709551616 = 0 := by omega
        refine ⟨0, W % 18446744073709551616, e, none, some (.i32 c), by rw [h0]; rfl, hwl, by omega, by omega, fun x => ?_⟩
        rw [show W % 18446744073709551616 = W by omega]
    · rintro _ ⟨h, l, e', k, c', rfl, k1, k2, k3, k4⟩
      rw [k4]
      refine wp_ret hF (.u64 (Ieee.round f (s == 1) l e')) ⟨?_, ?_, trivial⟩ ⟨rfl, rfl⟩
      · vc [narSt, uCell, hr, roundS, g1]; omega
      · vc [narSt, uCell, hr, roundS, fmt_eq]
  · exact hpre.elim

/-! ## `q2u` -/

/-- The objects of `q2u` before it returns. -/
def q2uR (lo hi s t : Nat) (S : St) : Prop :=
  ∃ h e, S = ⟨[], [⟨ldTy, some (.agg lo hi)⟩, ⟨.int .uint, some (.u32 s)⟩, uCell h, uCell t,
    ⟨.int .int, some (.i32 e)⟩]⟩

theorem q2u_ok (hF : F.Sep) (hu : F.e "__safecc_fp_unpackq" = some unpackqS)
    (hs : F.e "__safecc_fp_shrq" = some shrqS) : POk F Core.q2u q2uS := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  unfold q2uS unQ at hpre
  simp only at hpre
  split at hpre
  · rename_i lo hi
    obtain ⟨h1, h2⟩ := hpre
    refine ⟨by simp [V.flat], by simp [argsOk, Core.q2u, V.hasTy], trivial, trivial, ?_⟩
    simp only [q2uS, unQ]
    have hma := man113 (ldN lo hi)
    have hex := ex128 (ldN lo hi)
    have hsg := signF_lt binary128 (ldN lo hi)
    unfold Core.q2u
    refine wp_block (by decide) ?_
    vc
    refine wp_uninit 1 (by vc) ?_
    refine wp_uninit 2 (by vc) ?_
    refine wp_uninit 3 (by vc) ?_
    refine wp_uninit 4 (by vc) ?_
    vc
    refine wp_ifcall unpackqS [.agg lo hi, .ptr 1, .ptr 2, .ptr 3, .ptr 4]
      (.i32 (clsF binary128 (ldN lo hi))) [] _ (clsF binary128 (ldN lo hi) ≠ 0) hu
      (by vc [unpackqS, ldTy])
      (by simp only [unpackqS, St.H]; exact ⟨h1, h2, rfl, rfl, rfl, rfl, by decide⟩) rfl rfl (by vc)
      (fun h => ?_) (fun h => ?_)
    · refine wp_retseq hF (.u64 0) (by vc) ⟨?_, rfl⟩
      unfold tointQ
      simp only [h, ite_true, ne_eq, not_false_eq_true]
    refine wp_skipseq ?_
    generalize hR : tointQ (ldN lo hi) = R
    unfold tointQ at hR
    simp only [h, ite_false, Nat.mod_mul_mod, Nat.reducePow] at hR
    generalize signF binary128 (ldN lo hi) = s at *
    generalize manF binary128 (ldN lo hi) = W at *
    generalize exF binary128 (ldN lo hi) = e at *
    vc [uCell]
    generalize ht : (if 0 ≤ e then (if e < 64 then W * 2 ^ e.toNat % 18446744073709551616
      else 0) else W / 2 ^ (-e).toNat % 18446744073709551616) = t at hR
    refine wp_seq (q2uR lo hi s t) ?_ ?_
    · refine wp_ite hF (0 ≤ e) (by vc) (fun h0 => ?_) (fun h0 => ?_)
      · rw [ite_eq_left h0] at ht
        refine wp_set hF 3 (.u64 t) (by vc; exact ⟨fun h => ⟨h0, h⟩, ht⟩) ?_
        exact ⟨_, _, rfl⟩
      · rw [ite_eq_right h0] at ht
        obtain ⟨k, hk⟩ : ∃ k : Nat, -e = k := ⟨(-e).toNat, by omega⟩
        rw [hk, Int.toNat_natCast] at ht
        subst ht
        refine wp_shr 2 3 k W hs (by vc [shrqS, hk]; omega)
          (num_words (word_hi (Nat.lt_trans hma (by decide))) (word_lo W) (by decide) rfl rfl (words W))
          (by omega) ?_
        exact ⟨_, _, rfl⟩
    · rintro _ ⟨h, e', rfl⟩
      refine wp_ret hF _ ⟨by vc [uCell], rfl, by vc [uCell]⟩ ⟨?_, rfl⟩
      subst hR
      vc [uCell, wsub]
  · exact hpre.elim

/-! ## `cmp128` -/

theorem cmp128_ok (hF : F.Sep) (hlo : F.p "__safecc_fp_lo128" = some loS)
    (hhi : F.p "__safecc_fp_hi128" = some hiS) : POk F Core.cmp128 cmpqS := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  unfold cmpqS binQ at hpre
  simp only at hpre
  split at hpre
  · rename_i al ah bl bh
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hpre
    refine ⟨by simp [V.flat], by simp [argsOk, Core.cmp128, V.hasTy], trivial, trivial, ?_⟩
    simp only [cmpqS, binQ, ldN]
    rw [← cmpR_eq shape128]
    generalize hR : cmpR binary128 (ah * 2 ^ 64 + al) (bh * 2 ^ 64 + bl) = R
    unfold cmpR at hR
    obtain ⟨-, -, sa, ma⟩ := fields128 a1 a2
    obtain ⟨-, -, sb, mb⟩ := fields128 b1 b2
    have hz : binary128.emask * 2 ^ binary128.mbits = 32767 * 2 ^ 48 * 2 ^ 64 + 0 := by decide
    rw [sa, sb, ma, mb, hz] at hR
    obtain ⟨p1, -, p3⟩ := words_cmp (h := 32767 * 2 ^ 48) (h' := ah % 2 ^ 63) (l := 0) (by decide) a1
    obtain ⟨q1, -, q3⟩ := words_cmp (h := 32767 * 2 ^ 48) (h' := bh % 2 ^ 63) (l := 0) (by decide) b1
    obtain ⟨r1, r2, r3⟩ := words_cmp (h := ah % 2 ^ 63) (h' := bh % 2 ^ 63) a1 b1
    obtain ⟨-, -, s3⟩ := words_cmp (h := bh % 2 ^ 63) (h' := bh % 2 ^ 63) b1 b1
    simp only [p1, q1, r1, r2, r3, s3] at hR
    simp only [Nat.reducePow, Nat.reduceMul] at hR
    unfold Core.cmp128
    refine wp_block (by decide) ?_
    vc
    refine wp_let hF 2 (.u64 al) (by vc [hlo, loS, ldTy]; exact ⟨a1, a2⟩) ?_
    vc
    refine wp_let hF 3 (.u64 ah) (by vc [hhi, hiS, ldTy]; exact ⟨a1, a2⟩) ?_
    vc
    refine wp_let hF 4 (.u64 bl) (by vc [hlo, loS, ldTy]; exact ⟨b1, b2⟩) ?_
    vc
    refine wp_let hF 5 (.u64 bh) (by vc [hhi, hiS, ldTy]; exact ⟨b1, b2⟩) ?_
    vc
    refine wp_let hF 6 (.u64 (32767 * 2 ^ 48)) (by vc) ?_
    vc
    refine wp_let hF 7 (.u32 (ah / 2 ^ 63)) (by vc; omega) ?_
    vc
    refine wp_let hF 8 (.u32 (bh / 2 ^ 63)) (by vc; omega) ?_
    vc
    have m63 : ∀ x, x &&& 9223372036854775807 = x % 9223372036854775808 :=
      fun x => and_mask (n := 63) (by decide)
    refine wp_letop 3 (.u64 (ah % 2 ^ 63)) (by vc [m63]) ?_
    vc
    refine wp_letop 5 (.u64 (bh % 2 ^ 63)) (by vc [m63]) ?_
    vc
    generalize ah % 9223372036854775808 = ah' at *
    generalize bh % 9223372036854775808 = bh' at *
    generalize ah / 9223372036854775808 = s at *
    generalize bh / 9223372036854775808 = t at *
    refine wp_ifret hF ((9223090561878065152 < ah' ∨ (9223090561878065152 = ah' ∧ 0 < al)) ∨
      (9223090561878065152 < bh' ∨ (9223090561878065152 = bh' ∧ 0 < bl))) (.i32 2) (by vc; omega)
      (fun h => ⟨by vc, by rw [← hR, ite_eq_left h], rfl⟩) (fun h => ?_)
    rw [ite_eq_right h] at hR
    refine wp_ifret hF ((ah' = 0 ∧ al = 0) ∧ (bh' = 0 ∧ bl = 0)) (.i32 0) (by vc; omega)
      (fun h => ⟨by vc, by rw [← hR, ite_eq_left h], rfl⟩) (fun h => ?_)
    rw [ite_eq_right h] at hR
    refine wp_ifret hF (s ≠ t) (.i32 (if s ≠ 0 then -1 else 1)) (by vc)
      (fun h => ⟨by vc, by rw [← hR, ite_eq_left h], rfl⟩) (fun h => ?_)
    rw [ite_eq_right h] at hR
    refine wp_ifret hF (ah' = bh' ∧ al = bl) (.i32 0) (by vc) (fun h => ⟨by vc, by rw [← hR, ite_eq_left h], rfl⟩)
      (fun h => ?_)
    rw [ite_eq_right h] at hR
    refine wp_ret hF _ ⟨by vc, rfl, by vc⟩ ⟨?_, rfl⟩
    subst hR
    vc
    by_cases hxy : ah' < bh' ∨ (ah' = bh' ∧ al < bl)
    · have : bh' ≤ ah' → ah' = bh' ∧ al < bl := by omega
      simp [hxy, this]
    · have : ¬ (bh' ≤ ah' → ah' = bh' ∧ al < bl) := by omega
      simp only [hxy, this, ite_false]; rfl
  · exact hpre.elim

end safecc.Front.Fp
