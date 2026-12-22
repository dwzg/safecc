-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Code7

/-!
# Addition of `long double`

`add128` does what `safecc.Front.Fp.Spec128` says.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Ieee

variable {F : Fns}

theorem wp_addskip {a : Stmt} {E : Names} {S : St} {Q : End → St → Prop}
    (h : wp F (.seq a .skip) E S Q) : wp F a E S Q := by
  simp only [wp] at h
  exact wp_mono a (fun o S' h => by cases o <;> exact h) h

theorem ldN_lt {lo hi : Nat} (h1 : lo < 2 ^ 64) (h2 : hi < 2 ^ 64) : ldN lo hi < 2 ^ binary128.width := by
  show _ < 2 ^ 128
  unfold ldN; omega

theorem ldV_ldN {lo hi : Nat} (h1 : lo < 2 ^ 64) : ldV (ldN lo hi) = .agg lo hi := ldV_words h1

/-- The objects of `add128`, with its operands `M` and `N`. -/
def aqSt (a b : V) (s t : Nat) (w x d ca cb : Option V) (M N : Nat) (e k : Int) : St :=
  ⟨[], [⟨ldTy, some a⟩, ⟨ldTy, some b⟩, ⟨.int .uint, some (.u32 s)⟩, ⟨.int .uint, some (.u32 t)⟩,
    ⟨.int .uint, w⟩, uCell (M / 2 ^ 64), uCell (M % 2 ^ 64), uCell (N / 2 ^ 64), uCell (N % 2 ^ 64),
    ⟨.int .ullong, x⟩, ⟨.int .int, some (.i32 e)⟩, ⟨.int .int, some (.i32 k)⟩, ⟨.int .int, d⟩,
    ⟨.int .int, ca⟩, ⟨.int .int, cb⟩]⟩

/-- The operand with the greater exponent is the first. -/
def aqR (a b : V) (ca cb : Option V) (R : Nat) (S : St) : Prop :=
  ∃ s t w x d M N e k, S = aqSt a b s t w x d ca cb M N e k ∧ k ≤ e ∧ s < 2 ∧ t < 2 ∧ M < 2 ^ 113 ∧
    N < 2 ^ 113 ∧ (e ≠ k → 2 ^ 112 ≤ M) ∧ -20000 ≤ k ∧ e ≤ 20000 ∧
    addFin binary128 (s == 1) M e (t == 1) N k = R

/-- The smaller operand is moved to the exponent of the greater one. -/
def aqR2 (a b : V) (ca cb : Option V) (s t : Nat) (M J : Nat) (e k : Int) (S : St) : Prop :=
  ∃ w x d, S = aqSt a b s t w x d ca cb M J e k

theorem num_at {L : List Cell} {i j W : Nat} (h0 : W < 2 ^ 128) (h3 : i ≠ j)
    (h4 : L[i]? = some (uCell (W / 2 ^ 64))) (h5 : L[j]? = some (uCell (W % 2 ^ 64))) : Num L i j W :=
  num_words (word_hi h0) (word_lo W) h3 h4 h5 (words W)

/-- The conversion of the result of a comparison to a word. -/
theorem bit1 (p : Prop) [Decidable p] :
    ((if p then 1 else 0 : Int) % 18446744073709551616).toNat = if p then 1 else 0 := by
  split <;> rfl

theorem man_norm128 {x : Nat} (h : exF binary128 x ≠ -16494) : 2 ^ 112 ≤ manF binary128 x := by
  apply manF_norm (f := binary128)
  rw [f128.2.2.1, f128.1]; exact h

theorem add128_ok (hF : F.Sep) (hmk : F.p "__safecc_fp_mk128" = some mkS)
    (hu : F.e "__safecc_fp_unpackq" = some unpackqS) (hsl : F.e "__safecc_fp_shlq" = some shlqS)
    (hs : F.e "__safecc_fp_shrq" = some shrqS) (hr : F.p "__safecc_fp_roundq" = some roundqS) :
    POk F Core.add128 addqS := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  unfold addqS binQ at hpre
  simp only at hpre
  split at hpre
  · rename_i al ah bl bh
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hpre
    refine ⟨by simp [V.flat], by simp [argsOk, Core.add128, V.hasTy], trivial, trivial, ?_⟩
    simp only [addqS, binQ]
    rw [add_cases shape128 (ldN_lt a1 a2) (ldN_lt b1 b2)]
    have hma := man113 (ldN al ah)
    have hmb := man113 (ldN bl bh)
    have xa := ex128 (ldN al ah)
    have xb := ex128 (ldN bl bh)
    have hsa := signF_lt binary128 (ldN al ah)
    have hsb := signF_lt binary128 (ldN bl bh)
    have na := @man_norm128 (ldN al ah)
    have nb := @man_norm128 (ldN bl bh)
    have ea := ldV_ldN (hi := ah) a1
    have eb := ldV_ldN (hi := bh) b1
    unfold Core.add128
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
    refine wp_letcall unpackqS 13 [.agg al ah, .ptr 2, .ptr 5, .ptr 6, .ptr 10]
      (.i32 (clsF binary128 (ldN al ah))) [] _ hu (by vc [unpackqS, ldTy])
      (by simp only [unpackqS, St.H]; exact ⟨a1, a2, rfl, rfl, rfl, rfl, by decide⟩) rfl rfl (by vc) ?_
    vc [uCell]
    refine wp_letcall unpackqS 14 [.agg bl bh, .ptr 3, .ptr 7, .ptr 8, .ptr 11]
      (.i32 (clsF binary128 (ldN bl bh))) [] _ hu (by vc [unpackqS, ldTy])
      (by simp only [unpackqS, St.H]; exact ⟨b1, b2, rfl, rfl, rfl, rfl, by decide⟩) rfl rfl (by vc) ?_
    vc [uCell]
    generalize clsF binary128 (ldN al ah) = ca at *
    generalize clsF binary128 (ldN bl bh) = cb at *
    generalize signF binary128 (ldN al ah) = s at *
    generalize signF binary128 (ldN bl bh) = t at *
    generalize manF binary128 (ldN al ah) = M at *
    generalize manF binary128 (ldN bl bh) = N at *
    generalize exF binary128 (ldN al ah) = e at *
    generalize exF binary128 (ldN bl bh) = k at *
    refine wp_ifret hF (ca = 2 ∨ cb = 2) (.agg 0 9223231299366420480) (by vc; omega)
      (fun h => ⟨by vc [hmk, mkS, ldTy], by rw [ite_eq_left h, nanV], rfl⟩) (fun h => ?_)
    rw [ite_eq_right h]
    refine wp_ifret hF (ca = 1) (if cb = 1 ∧ s ≠ t then .agg 0 9223231299366420480 else .agg al ah)
      (by vc; omega) (fun h => ⟨⟨?_, ?_, ?_⟩, ?_, rfl⟩) (fun h => ?_)
    · vc [hmk, mkS, ldTy]
    · vc [hmk, mkS]
      have : (cb : Int) = 1 ↔ cb = 1 := by omega
      simp only [this]
    · split <;> trivial
    · rw [ite_eq_left h]; split
      · rw [nanV]
      · rw [ea]
    rw [ite_eq_right h]
    refine wp_ifret hF (cb = 1) (.agg bl bh) (by vc; omega)
      (fun h => ⟨by vc, by rw [ite_eq_left h, eb], rfl⟩) (fun h => ?_)
    rw [ite_eq_right h]
    generalize hR : addFin binary128 (s == 1) M e (t == 1) N k = R
    refine wp_seq (aqR (.agg al ah) (.agg bl bh) (some (.i32 ca)) (some (.i32 cb)) R) ?_ ?_
    · refine wp_ite hF (e < k) (by vc) (fun h => ?_) (fun h => ?_)
      · refine wp_let hF 9 (.u64 (M / 2 ^ 64)) (by vc) ?_
        vc
        refine wp_let hF 5 (.u64 (N / 2 ^ 64)) (by vc) ?_
        vc
        refine wp_let hF 7 (.u64 (M / 2 ^ 64)) (by vc) ?_
        vc
        refine wp_let hF 9 (.u64 (M % 2 ^ 64)) (by vc) ?_
        vc
        refine wp_let hF 6 (.u64 (N % 2 ^ 64)) (by vc) ?_
        vc
        refine wp_let hF 8 (.u64 (M % 2 ^ 64)) (by vc) ?_
        vc
        refine wp_let hF 12 (.i32 e) (by vc) ?_
        vc
        refine wp_let hF 10 (.i32 k) (by vc) ?_
        vc
        refine wp_let hF 11 (.i32 e) (by vc) ?_
        vc
        refine wp_let hF 4 (.u32 s) (by vc) ?_
        vc
        refine wp_let hF 2 (.u32 t) (by vc) ?_
        vc
        refine wp_set hF 3 (.u32 s) (by vc) ?_
        exact ⟨t, s, some (.u32 s), some (.u64 (M % 2 ^ 64)), some (.i32 e), N, M, k, e, rfl, by omega, hsb,
          hsa, hmb, hma, fun _ => nb (by omega), by omega, by omega, by rw [addFin_comm]; exact hR⟩
      · exact ⟨s, t, none, none, none, M, N, e, k, rfl, by omega, hsa, hsb, hma, hmb,
          fun _ => na (by omega), by omega, by omega, hR⟩
    · clear hR hma hmb na nb hsa hsb xa xb
      rintro _ ⟨s, t, w, x, d', M, N, e, k, rfl, hke, hs1, ht1, hM, hN, hMn, hk, he, rfl⟩
      obtain ⟨d, hd⟩ : ∃ d : Nat, e - k = d := ⟨(e - k).toNat, by omega⟩
      have hrw := addR_eq binary128 (s == 1) (t == 1) hd (by rw [f128.1]; exact hN)
        (fun h => by rw [f128.1]; exact hMn (by omega))
      rw [hrw]
      clear hrw
      have hM8 : M * 8 < 2 ^ 116 := by omega
      have hN8 : N * 8 < 2 ^ 116 := by omega
      refine wp_shlseq 5 6 3 M hsl (by vc [aqSt, uCell, shlqS])
        (num_at (Nat.lt_trans hM (by decide)) (by decide) rfl rfl) (by decide) (by omega) ?_
      vc [setW]
      refine wp_shlseq 7 8 3 N hsl (by vc [uCell, shlqS])
        (num_at (Nat.lt_trans hN (by decide)) (by decide) rfl rfl) (by decide) (by omega) ?_
      vc [setW]
      refine wp_seq (aqR2 (.agg al ah) (.agg bl bh) (some (.i32 ca)) (some (.i32 cb)) s t (M * 8)
        (jam (N * 8) d) e k) ?_ ?_
      · have hN128 : N * 8 < 2 ^ 128 := Nat.lt_trans hN8 (by decide)
        have hX : N * 8 / 2 ^ d < 2 ^ 128 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) hN128
        refine wp_addskip ?_
        refine wp_shrand 7 8 d (N * 8) (k < e) hs (by vc) (fun h => ⟨by vc [shrqS, hd]; omega,
          num_at hN128 (by decide) rfl rfl, by omega⟩) (fun h hc => ?_) (fun h hc => ?_) (fun h => ?_)
        · vc [setW]
          obtain ⟨j1, j2⟩ := jam_low hc
          generalize N * 8 / 2 ^ d = X at *
          refine wp_letop 8 (.u64 (X % 2 ^ 64 ||| 1)) (by vc [uCell]) ?_
          refine ⟨w, x, d', ?_⟩
          have e1 : jam (N * 8) d / 2 ^ 64 = X / 2 ^ 64 := by rw [← j1, words_div j2]
          have e2 : jam (N * 8) d % 2 ^ 64 = (X % 2 ^ 64 ||| 1) := by rw [← j1, words_mod j2]
          unfold aqSt
          rw [e1, e2]; rfl
        · refine ⟨w, x, d', ?_⟩
          rw [jam_exact hc]; rfl
        · have : d = 0 := by omega
          subst this
          rw [jam_zero]
          exact ⟨w, x, d', rfl⟩
      · rintro _ ⟨w, x, d', rfl⟩
        have hJ : jam (N * 8) d < 2 ^ 117 := by
          have := Nat.div_le_self (N * 8) (2 ^ d)
          unfold jam; split <;> omega
        unfold addR
        simp only [beq_one hs1 ht1]
        generalize jam (N * 8) d = J at *
        generalize M * 8 = K at *
        have hKh := word_hi (Nat.lt_trans hM8 (by decide))
        have hKl := word_lo K
        have hJh := word_hi (Nat.lt_trans hJ (by decide))
        have hJl := word_lo J
        have eK := words K
        have eJ := words J
        simp only [Nat.reducePow] at eK eJ
        refine wp_letop 10 (.i32 (e - 3)) (by vc [aqSt, uCell]; omega) ?_
        vc [aqSt, uCell]
        have s1 := @add_two (K / 2 ^ 64) (K % 2 ^ 64) (J / 2 ^ 64) (J % 2 ^ 64) hKl hJl
        have s2 := @sub_two (K / 2 ^ 64) (K % 2 ^ 64) (J / 2 ^ 64) (J % 2 ^ 64) hKl hJl
        have s3 := @sub_two (J / 2 ^ 64) (J % 2 ^ 64) (K / 2 ^ 64) (K % 2 ^ 64) hJl hKl
        have c1 : J < K ↔ J / 2 ^ 64 < K / 2 ^ 64 ∨ (K / 2 ^ 64 = J / 2 ^ 64 ∧ J % 2 ^ 64 < K % 2 ^ 64) := by
          omega
        have c2 : K < J ↔ K / 2 ^ 64 < J / 2 ^ 64 ∨ (J / 2 ^ 64 = K / 2 ^ 64 ∧ K % 2 ^ 64 < J % 2 ^ 64) := by
          omega
        have hKh' : K / 2 ^ 64 < 2 ^ 52 := by apply Nat.div_lt_of_lt_mul; rw [← Nat.pow_add]; exact hM8
        have hJh' : J / 2 ^ 64 < 2 ^ 53 := by apply Nat.div_lt_of_lt_mul; rw [← Nat.pow_add]; exact hJ
        simp only [Nat.reducePow] at s1 s2 s3 c1 c2 hKh' hJh'
        rw [eK, eJ] at s1 s2 s3
        generalize K / 18446744073709551616 = kh at *
        generalize K % 18446744073709551616 = kl at *
        generalize J / 18446744073709551616 = jh at *
        generalize J % 18446744073709551616 = jl at *
        refine wp_iteseq hF (s = t) (by vc) (fun h => ?_) (fun h => ?_)
        · rw [ite_eq_left h]
          refine wp_assoc ?_
          refine wp_letop 6 (.u64 ((kl + jl) % 18446744073709551616)) (by vc) ?_
          vc
          have hb := ite_bit ((kl + jl) % 18446744073709551616 < jl)
          refine wp_assoc ?_
          refine wp_letop 5 (.u64 (kh + (jh + if (kl + jl) % 18446744073709551616 < jl then 1 else 0))) (by
            vc [bit1]; omega) ?_
          vc
          refine wp_retseq hF (ldV (Ieee.round binary128 (s == 1) (K + J) (e - 3))) ⟨?_, ?_, trivial⟩ ⟨rfl, rfl⟩
          · vc [hr, roundqS, ldTy]; omega
          · vc [hr, roundqS, s1]
        refine wp_skipseq ?_
        rw [ite_eq_right h]
        refine wp_iteseq hF (J < K) (by vc; omega) (fun h1 => ?_) (fun h1 => ?_)
        · rw [ite_eq_left h1]
          obtain ⟨s4, s5⟩ := s2 (c1.1 h1)
          have hb := ite_bit (kl < jl)
          refine wp_assoc ?_
          refine wp_letop 5 (.u64 (kh - (jh + if kl < jl then 1 else 0))) (by
            vc [bit1]
            rw [Nat.mod_eq_of_lt (by omega)]; exact wsub_le s4 (by omega)) ?_
          vc
          refine wp_assoc ?_
          refine wp_letop 6 (.u64 (wsub 18446744073709551616 kl jl)) (by vc) ?_
          vc
          have hw : wsub 18446744073709551616 kl jl < 18446744073709551616 := Nat.mod_lt _ (by decide)
          refine wp_retseq hF (ldV (Ieee.round binary128 (s == 1) (K - J) (e - 3))) ⟨?_, ?_, trivial⟩ ⟨rfl, rfl⟩
          · vc [hr, roundqS, ldTy]; omega
          · vc [hr, roundqS]; rw [← s5]; rfl
        refine wp_skipseq ?_
        rw [ite_eq_right h1]
        refine wp_iteseq hF (K < J) (by vc; omega) (fun h2 => ?_) (fun h2 => ?_)
        · rw [ite_eq_left h2]
          obtain ⟨s4, s5⟩ := s3 (c2.1 h2)
          have hb := ite_bit (jl < kl)
          refine wp_assoc ?_
          refine wp_letop 7 (.u64 (jh - (kh + if jl < kl then 1 else 0))) (by
            vc [bit1]
            rw [Nat.mod_eq_of_lt (by omega)]; exact wsub_le s4 (by omega)) ?_
          vc
          refine wp_assoc ?_
          refine wp_letop 8 (.u64 (wsub 18446744073709551616 jl kl)) (by vc) ?_
          vc
          have hw : wsub 18446744073709551616 jl kl < 18446744073709551616 := Nat.mod_lt _ (by decide)
          refine wp_retseq hF (ldV (Ieee.round binary128 (t == 1) (J - K) (e - 3))) ⟨?_, ?_, trivial⟩ ⟨rfl, rfl⟩
          · vc [hr, roundqS, ldTy]; omega
          · vc [hr, roundqS]; rw [← s5]; rfl
        refine wp_skipseq ?_
        rw [ite_eq_right h2]
        exact wp_ret hF (.agg 0 0) (by vc [hmk, mkS, ldTy]) ⟨rfl, rfl⟩
  · exact hpre.elim

end safecc.Front.Fp
