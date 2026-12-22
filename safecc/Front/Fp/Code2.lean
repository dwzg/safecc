-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Code

/-!
# Comparison and conversion

`conv`, `ofint`, `toint` and `cmp` do what `safecc.Front.Fp.Spec` says.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Ieee

/-- What `vc` needs of a format to compute its infinity and its NaN. -/
structure Lits (f : Format) : Prop where
  ok : OkF f.mbits f.ebits
  pow : (2 : Int) ^ f.ebits = 2 * f.bias + 2
  emask : ((2 * (f.bias : Int) + 2 - 1) % 18446744073709551616).toNat = f.emask
  inf : f.emask * 2 ^ f.mbits % 18446744073709551616 = f.emask * 2 ^ f.mbits
  quiet : 2 ^ (f.mbits - 1) % 18446744073709551616 = 2 ^ (f.mbits - 1)
  nan : f.emask * 2 ^ f.mbits ||| 2 ^ (f.mbits - 1) = f.nan

theorem IsF.lits {f : Format} (h : IsF f) : Lits f := by
  have hf := h.fits
  have hs := hf.sign
  have hi := inf_lt hf.shape
  have h1 := hf.mb2; have h2 := hf.mb52; have h3 := hf.emask; have h4 := hf.bias2
  refine ⟨⟨f, h, rfl, rfl⟩, hf.powI, by omega, Nat.mod_eq_of_lt (by omega), ?_, ?_⟩
  · exact pow_mod64 (by omega)
  · rw [Nat.mul_comm]
    have := Nat.two_pow_add_eq_or_of_lt
      (Nat.pow_lt_pow_right (a := 2) (by decide) (show f.mbits - 1 < f.mbits by omega)) f.emask
    rw [← this, Nat.mul_comm]; rfl

/-! ## `conv` -/

theorem conv_ok {F : Fns} (hF : F.Sep) (hu : F.e "__safecc_fp_unpack" = some unpackS)
    (hr : F.p "__safecc_fp_round" = some roundS) :
    POk F Core.conv convS := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  unfold convS at hpre
  simp only at hpre
  split at hpre
  · rename_i a mb eb mb2 eb2
    obtain ⟨⟨f, hf, rfl, rfl⟩, ⟨g, hg, rfl, rfl⟩, ha⟩ := hpre
    simp only [convS, fmt_eq] at ha ⊢
    have hfl := hf.lits
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hg.lits
    have ff := hf.fits
    have gg := hg.fits
    obtain ⟨m2, m52, e2, e11, -, b1, b2, he, -, -, -, -⟩ := ff
    obtain ⟨m2', m52', e2', e11', -, b1', b2', he', -, -, -, -⟩ := gg
    refine ⟨by simp [V.flat], by simp [argsOk, Core.conv, V.hasTy], by simp [V.hasTy, Core.conv], trivial, ?_⟩
    unfold Core.conv
    refine wp_block (by decide) ?_
    vc
    refine wp_uninit 5 (by vc) ?_
    refine wp_uninit 6 (by vc) ?_
    refine wp_uninit 7 (by vc) ?_
    vc
    refine wp_let hF 8 (.u64 (g.emask * 2 ^ g.mbits)) (by vc [g2, g3, g4]; omega) ?_
    vc
    have hex := exF_bounds hf.shape a
    have hma := manF_lt (f := f) a
    have hma' : manF f a < 2 ^ 53 :=
      Nat.lt_of_lt_of_le hma (Nat.pow_le_pow_right (by decide) (by omega))
    have hsg := signF_lt f a
    refine wp_letcall unpackS 9 [.u64 a, .i32 f.mbits, .i32 f.ebits, .ptr 5, .ptr 6, .ptr 7]
      (.i32 (clsF f a)) [] _ hu (by vc [unpackS]) (by simp [unpackS, St.H, hfl.ok, fmt_eq, ha]) rfl rfl
      (by vc) ?_
    simp only [fmt_eq]
    vc
    have hcl := (cls_mag hf.shape a).2.2
    unfold Ieee.convert
    rw [decode_eq hf.shape]
    refine wp_ifret hF (clsF f a = 2) (.u64 g.nan) (by vc; omega) (fun h => ⟨by vc [g5, g6]; omega, ?_, rfl⟩)
      (fun h2 => ?_)
    · simp only [h, ite_true]
    refine wp_ifret hF (clsF f a = 1) (.u64 (g.inf (signF f a == 1))) (by vc; omega)
      (fun h => ⟨?_, ?_, rfl⟩) (fun h1 => ?_)
    · vc [sign_eq hg.shape hsg, Nat.mod_eq_of_lt (sign_lt hg.fits hsg), sign_or hg.shape hsg (inf_lt hg.shape)]
      exact ⟨by omega, rfl⟩
    · simp only [h, ite_true, show ¬ (1 = 2) by decide, ite_false]
    simp only [h1, h2, ite_false]
    refine wp_ret hF _ ⟨?_, rfl, ?_⟩ ⟨?_, rfl⟩
    · vc [hr, roundS, g1]; omega
    · vc [hr, roundS]
    · vc [hr, roundS, fmt_eq]
  · exact hpre.elim

/-! ## `ofint` -/

theorem ofint_ok {F : Fns} (hF : F.Sep) (hr : F.p "__safecc_fp_round" = some roundS) :
    POk F Core.ofint ofintS := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  unfold ofintS at hpre
  simp only at hpre
  split at hpre
  · rename_i v mb eb
    obtain ⟨⟨f, hf, rfl, rfl⟩, hv⟩ := hpre
    simp only [ofintS, fmt_eq]
    have hfl := hf.lits.ok
    refine ⟨by simp [V.flat], by simp [argsOk, Core.ofint, V.hasTy], by simp [V.hasTy, Core.ofint], trivial, ?_⟩
    unfold Core.ofint
    refine wp_block (by decide) ?_
    vc
    unfold inI64 at hv
    refine wp_ret hF (.u64 (Ieee.ofInt f v)) ⟨?_, ?_, trivial⟩ ⟨rfl, rfl⟩
    · by_cases h : v < 0
      · have e1 : wsub 18446744073709551616 0 (v % 18446744073709551616).toNat = v.natAbs := by
          unfold wsub; omega
        vc [hr, roundS, hfl, e1, h]; omega
      · vc [hr, roundS, hfl, h]; omega
    · by_cases h : v < 0
      · have e1 : wsub 18446744073709551616 0 (v % 18446744073709551616).toNat = v.natAbs := by
          unfold wsub; omega
        vc [hr, roundS, fmt_eq, e1, h, Ieee.ofInt]
      · have e1 : (v % 18446744073709551616).toNat = v.natAbs := by omega
        vc [hr, roundS, fmt_eq, e1, h, Ieee.ofInt]
  · exact hpre.elim

/-! ## `toint` -/

theorem toint_ok {F : Fns} (hF : F.Sep) (hu : F.e "__safecc_fp_unpack" = some unpackS) :
    POk F Core.toint tointS := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  unfold tointS at hpre
  simp only at hpre
  split at hpre
  · rename_i a mb eb
    obtain ⟨⟨f, hf, rfl, rfl⟩, ha⟩ := hpre
    simp only [tointS, fmt_eq] at ha ⊢
    have hfl := hf.lits.ok
    obtain ⟨m2, m52, e2, e11, -, b1, b2, he, -, -, -, -⟩ := hf.fits
    refine ⟨by simp [V.flat], by simp [argsOk, Core.toint, V.hasTy], by simp [V.hasTy, Core.toint], trivial, ?_⟩
    unfold Core.toint
    refine wp_block (by decide) ?_
    vc
    refine wp_uninit 3 (by vc) ?_
    refine wp_uninit 4 (by vc) ?_
    refine wp_uninit 5 (by vc) ?_
    vc
    have hex := exF_bounds hf.shape a
    have hsg := signF_lt f a
    refine wp_ifcall unpackS [.u64 a, .i32 f.mbits, .i32 f.ebits, .ptr 3, .ptr 4, .ptr 5]
      (.i32 (clsF f a)) [] _ (clsF f a ≠ 0) hu (by vc [unpackS])
      (by simp [unpackS, St.H, hfl, fmt_eq, ha]) rfl rfl (by vc) (fun h => ?_) (fun h => ?_)
    · refine wp_retseq hF (.u64 0) (by vc) ⟨?_, rfl⟩
      simp only [tointR, h, ite_true, ne_eq, not_false_eq_true]
    refine wp_skipseq ?_
    simp only [fmt_eq]
    vc
    unfold tointR
    simp only [h, ite_false]
    generalize manF f a = m at *
    generalize exF f a = e at *
    refine wp_seq (fun S' => S' = ⟨[], [⟨.int .ullong, some (.u64 a)⟩, ⟨.int .int, some (.i32 f.mbits)⟩,
      ⟨.int .int, some (.i32 f.ebits)⟩, ⟨.int .uint, some (.u32 (signF f a))⟩,
      ⟨.int .ullong, some (.u64 (if 64 ≤ e ∨ e ≤ -64 then 0 else if 0 ≤ e then m * 2 ^ e.toNat % 2 ^ 64
        else m / 2 ^ (-e).toNat))⟩, ⟨.int .int, some (.i32 e)⟩]⟩) ?_ ?_
    · refine wp_ite hF (64 ≤ e ∨ e ≤ -64) (by vc; omega) (fun h => ?_) (fun h => ?_)
      · refine wp_set hF 4 (.u64 0) (by vc) ?_
        vc [h]
      refine wp_ite hF (0 ≤ e) (by vc) (fun h' => ?_) (fun h' => ?_)
      · refine wp_op 4 (.u64 (m * 2 ^ e.toNat % 2 ^ 64)) (by vc; omega) ?_
        vc [h, h']
      · refine wp_op 4 (.u64 (m / 2 ^ (-e).toNat)) (by vc; omega) ?_
        vc [h, h']
    · rintro _ rfl
      generalize (if 64 ≤ e ∨ e ≤ -64 then 0 else if 0 ≤ e then m * 2 ^ e.toNat % 2 ^ 64
        else m / 2 ^ (-e).toNat) = t
      refine wp_ret hF _ ⟨by vc, rfl, by vc⟩ ⟨?_, rfl⟩
      vc [wsub]
  · exact hpre.elim

/-! ## `cmp` -/

theorem cmp_ok {F : Fns} (hF : F.Sep) :
    POk F Core.cmp cmpS := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  unfold cmpS binS at hpre
  simp only at hpre
  split at hpre
  · rename_i a b mb eb
    obtain ⟨⟨f, hf, rfl, rfl⟩, ha, hb⟩ := hpre
    simp only [cmpS, binS, fmt_eq] at ha hb ⊢
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hf.lits
    rw [← cmpR_eq hf.shape]
    have hsa := signF_lt f a
    have hsb := signF_lt f b
    have ff := hf.fits
    obtain ⟨m2, m52, e2, e11, -, b1, b2, he, -, -, -, hs⟩ := hf.fits
    refine ⟨by simp [V.flat], by simp [argsOk, Core.cmp, V.hasTy], by simp [V.hasTy, Core.cmp], trivial, ?_⟩
    unfold Core.cmp
    refine wp_block (by decide) ?_
    vc
    refine wp_let hF 4 (.u64 (f.emask * 2 ^ f.mbits)) (by vc [g2, g3, g4]; omega) ?_
    vc
    refine wp_let hF 5 (.u64 (2 ^ (f.mbits + f.ebits) - 1)) (by
      vc [mask64 (show f.mbits + f.ebits < 64 by omega)]; omega) ?_
    vc
    refine wp_let hF 6 (.u32 (signF f a)) (by vc; exact ⟨by omega, rfl⟩) ?_
    vc
    refine wp_let hF 7 (.u32 (signF f b)) (by vc; exact ⟨by omega, rfl⟩) ?_
    vc
    refine wp_letop 0 (.u64 (magF f a)) (by vc; rfl) ?_
    vc
    refine wp_letop 1 (.u64 (magF f b)) (by vc; rfl) ?_
    vc
    unfold cmpR
    generalize magF f a = x
    generalize magF f b = y
    generalize f.emask * 2 ^ f.mbits = z
    refine wp_ifret hF (z < x ∨ z < y) (.i32 2) (by vc; omega) (fun h => ⟨by vc, by rw [ite_eq_left h], rfl⟩)
      (fun h => ?_)
    rw [ite_eq_right h]
    refine wp_ifret hF (x = 0 ∧ y = 0) (.i32 0) (by vc) (fun h => ⟨by vc, by rw [ite_eq_left h], rfl⟩)
      (fun h => ?_)
    rw [ite_eq_right h]
    refine wp_ifret hF (signF f a ≠ signF f b) (.i32 (if signF f a ≠ 0 then -1 else 1)) (by vc)
      (fun h => ⟨by vc, by rw [ite_eq_left h], rfl⟩) (fun h => ?_)
    rw [ite_eq_right h]
    refine wp_ifret hF (x = y) (.i32 0) (by vc) (fun h => ⟨by vc, by rw [ite_eq_left h], rfl⟩)
      (fun h => ?_)
    rw [ite_eq_right h]
    refine wp_ret hF _ ⟨by vc, rfl, by vc⟩ ⟨?_, rfl⟩
    vc
    by_cases hxy : x < y <;> simp [hxy]
  · exact hpre.elim

end safecc.Front.Fp
