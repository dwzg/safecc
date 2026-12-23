-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Wrap
import safecc.Front.Fp.Code10

/-!
# The functions for `long double` that elaborated code calls

As `safecc.Front.Fp.Wrap`, for `long double`: what each function computes
is the result of the model `safecc.C.Ieee` for binary128. A value of the
type is here its encoding.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Ieee

variable {F : Fns}

/-- The number that a value of `long double` encodes in two words. -/
theorem ldN_words (x : Nat) : ldN (x % 18446744073709551616) (x / 18446744073709551616) = x := words x

theorem ldV_agg {lo hi : Nat} (h : lo < 2 ^ 64) : ldV (ldN lo hi) = .agg lo hi := by
  unfold ldV ldN; congr 1 <;> omega

theorem w128 : 2 ^ binary128.width = 2 ^ 128 := by decide

/-- A function of two values of `long double`, by what its body returns. -/
theorem wrapQ2 {fd : FunDef} {t : CType} {r : Nat → Nat → V}
    (hty : fd.type = .function t [ldTy, ldTy] false) (hp : parsOk fd = true)
    (hr : ∀ x y, (r x y).hasTy t ∧ (r x y).flat)
    (h : ∀ al ah bl bh : Nat, al < 2 ^ 64 → ah < 2 ^ 64 → bl < 2 ^ 64 → bh < 2 ^ 64 →
      wp F fd.body (binds 0 fd.params []) ⟨[], cells fd.params [.agg al ah, .agg bl bh]⟩
        fun o S => o = .ret (r (ldN al ah) (ldN bl bh)) ∧ S.O = []) :
    POk F fd (binQ r t) := by
  have hret : fd.ret = t ∧ fd.params.map (·.2) = [ldTy, ldTy] := by
    unfold Fun.type at hty; injection hty with h1 h2; exact ⟨h1, h2⟩
  refine ⟨hty.symm, hp, fun args hpre => ?_⟩
  unfold binQ at hpre
  simp only at hpre
  split at hpre
  · rename_i al ah bl bh
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hpre
    refine ⟨by simp [V.flat], by rw [hret.2]; simp [argsOk, V.hasTy, ldTy], by rw [hret.1]; exact (hr _ _).1,
      (hr _ _).2, ?_⟩
    exact h al ah bl bh a1 a2 b1 b2
  · exact hpre.elim

/-- A function of one value of `long double`. -/
theorem wrapQ1 {fd : FunDef} {t : CType} {r : Nat → V}
    (hty : fd.type = .function t [ldTy] false) (hp : parsOk fd = true)
    (hr : ∀ x, (r x).hasTy t ∧ (r x).flat)
    (h : ∀ al ah : Nat, al < 2 ^ 64 → ah < 2 ^ 64 →
      wp F fd.body (binds 0 fd.params []) ⟨[], cells fd.params [.agg al ah]⟩
        fun o S => o = .ret (r (ldN al ah)) ∧ S.O = []) :
    POk F fd (unQ r t) := by
  have hret : fd.ret = t ∧ fd.params.map (·.2) = [ldTy] := by
    unfold Fun.type at hty; injection hty with h1 h2; exact ⟨h1, h2⟩
  refine ⟨hty.symm, hp, fun args hpre => ?_⟩
  unfold unQ at hpre
  simp only at hpre
  split at hpre
  · rename_i al ah
    obtain ⟨a1, a2⟩ := hpre
    refine ⟨by simp [V.flat], by rw [hret.2]; simp [argsOk, V.hasTy, ldTy], by rw [hret.1]; exact (hr _).1,
      (hr _).2, ?_⟩
    exact h al ah a1 a2
  · exact hpre.elim

/-- A function of an integer that returns a `long double`. -/
def ofS (k : IntKind) (r : Int → Nat) : PFn where
  ty := .function ldTy [.int k] false
  pre args := ∃ v, args = [toV k v] ∧ (toV k v).good 0
  val args := match args with
    | [a] => ldV (r a.val)
    | _ => .i32 0

theorem wrapOf {fd : FunDef} {k : IntKind} {r : Int → Nat} (hk : k = .uint ∨ k = .ullong ∨ k = .llong)
    (hty : fd.type = .function ldTy [.int k] false) (hp : parsOk fd = true)
    (h : ∀ v, (toV k v).good 0 →
      wp F fd.body (binds 0 fd.params []) ⟨[], cells fd.params [toV k v]⟩
        fun o S => o = .ret (ldV (r (toV k v).val)) ∧ S.O = []) :
    POk F fd (ofS k r) := by
  have hret : fd.ret = ldTy ∧ fd.params.map (·.2) = [.int k] := by
    unfold Fun.type at hty; injection hty with h1 h2; exact ⟨h1, h2⟩
  refine ⟨hty.symm, hp, ?_⟩
  rintro _ ⟨v, rfl, hg⟩
  refine ⟨?_, ?_, by rw [hret.1]; trivial, trivial, h v hg⟩
  · rcases hk with rfl | rfl | rfl <;> simp [toV, V.flat]
  · rw [hret.2]; rcases hk with rfl | rfl | rfl <;> simp [toV, argsOk, V.hasTy]

theorem ldV_ok (x : Nat) : (ldV x).hasTy ldTy ∧ (ldV x).flat := ⟨trivial, trivial⟩

section

variable (hF : F.Sep)
include hF

/-- `x - y` is `x + -y` (§6.5.6p6). -/
theorem sub128_ok (ha : F.p "__safecc_fp_add128" = some addqS) (hn : F.p "__safecc_fp_neg128" = some negqS) :
    POk F Core.sub128 (binQ (fun x y => ldV (Ieee.sub binary128 x y)) ldTy) :=
  wrapQ2 rfl (by decide) (fun _ _ => ldV_ok _) fun al ah bl bh a1 a2 b1 b2 => wp_body hF (by
    have hw := neg_width shape128 (w128 ▸ ldN_lt b1 b2)
    rw [w128] at hw
    have h1 := word_hi hw
    have h2 := word_lo (Ieee.neg binary128 (ldN bl bh))
    have e := ldN_words (Ieee.neg binary128 (ldN bl bh))
    vc [Core.sub128, ha, hn, addqS, negqS, binQ, unQ, ldTy, sub_eq shape128, ldV, e]
    exact ⟨⟨b1, b2⟩, ⟨a1, a2⟩, h2, h1⟩) trivial rfl

/-! The same with the right operand first (§6.5.16.2p3): each calls the
other function with its arguments exchanged. -/

theorem radd128_ok (h : F.p "__safecc_fp_add128" = some addqS) :
    POk F Core.radd128 (binQ (fun y x => ldV (Ieee.add binary128 x y)) ldTy) :=
  wrapQ2 rfl (by decide) (fun _ _ => ldV_ok _) fun bl bh al ah b1 b2 a1 a2 => wp_body hF (by
    vc [Core.radd128, h, addqS, binQ, ldTy, ldV]
    exact ⟨⟨a1, a2⟩, b1, b2⟩) trivial rfl

theorem rsub128_ok (h : F.p "__safecc_fp_sub128" = some (binQ (fun x y => ldV (Ieee.sub binary128 x y)) ldTy)) :
    POk F Core.rsub128 (binQ (fun y x => ldV (Ieee.sub binary128 x y)) ldTy) :=
  wrapQ2 rfl (by decide) (fun _ _ => ldV_ok _) fun bl bh al ah b1 b2 a1 a2 => wp_body hF (by
    vc [Core.rsub128, h, binQ, ldTy, ldV]
    exact ⟨⟨a1, a2⟩, b1, b2⟩) trivial rfl

theorem rmul128_ok (h : F.p "__safecc_fp_mul128" = some mulqS) :
    POk F Core.rmul128 (binQ (fun y x => ldV (Ieee.mul binary128 x y)) ldTy) :=
  wrapQ2 rfl (by decide) (fun _ _ => ldV_ok _) fun bl bh al ah b1 b2 a1 a2 => wp_body hF (by
    vc [Core.rmul128, h, mulqS, binQ, ldTy, ldV]
    exact ⟨⟨a1, a2⟩, b1, b2⟩) trivial rfl

theorem rdiv128_ok (h : F.p "__safecc_fp_div128" = some divqS) :
    POk F Core.rdiv128 (binQ (fun y x => ldV (Ieee.div binary128 x y)) ldTy) :=
  wrapQ2 rfl (by decide) (fun _ _ => ldV_ok _) fun bl bh al ah b1 b2 a1 a2 => wp_body hF (by
    vc [Core.rdiv128, h, divqS, binQ, ldTy, ldV]
    exact ⟨⟨a1, a2⟩, b1, b2⟩) trivial rfl

/-! Comparisons (§6.5.8, §6.5.9), and the test against zero (§6.3.1.2). -/

theorem eq128_ok (h : F.p "__safecc_fp_cmp128" = some cmpqS) :
    POk F Core.eq128 (binQ (fun x y => .i32 (if Ieee.eq binary128 x y then 1 else 0)) (.int .int)) :=
  wrapQ2 rfl (by decide) (fun _ _ => ⟨trivial, trivial⟩) fun al ah bl bh a1 a2 b1 b2 => wp_body hF (by
    vc [Core.eq128, h, cmpqS, binQ, ldTy, ord_eq]
    exact ⟨⟨a1, a2⟩, b1, b2⟩) trivial rfl

theorem ne128_ok (h : F.p "__safecc_fp_cmp128" = some cmpqS) :
    POk F Core.ne128 (binQ (fun x y => .i32 (if !Ieee.eq binary128 x y then 1 else 0)) (.int .int)) :=
  wrapQ2 rfl (by decide) (fun _ _ => ⟨trivial, trivial⟩) fun al ah bl bh a1 a2 b1 b2 => wp_body hF (by
    vc [Core.ne128, h, cmpqS, binQ, ldTy, ord_eq]
    exact ⟨⟨a1, a2⟩, b1, b2⟩) trivial rfl

theorem lt128_ok (h : F.p "__safecc_fp_cmp128" = some cmpqS) :
    POk F Core.lt128 (binQ (fun x y => .i32 (if Ieee.lt binary128 x y then 1 else 0)) (.int .int)) :=
  wrapQ2 rfl (by decide) (fun _ _ => ⟨trivial, trivial⟩) fun al ah bl bh a1 a2 b1 b2 => wp_body hF (by
    vc [Core.lt128, h, cmpqS, binQ, ldTy, ord_lt]
    exact ⟨⟨a1, a2⟩, b1, b2⟩) trivial rfl

theorem le128_ok (h : F.p "__safecc_fp_cmp128" = some cmpqS) :
    POk F Core.le128 (binQ (fun x y => .i32 (if Ieee.le binary128 x y then 1 else 0)) (.int .int)) :=
  wrapQ2 rfl (by decide) (fun _ _ => ⟨trivial, trivial⟩) fun al ah bl bh a1 a2 b1 b2 => wp_body hF (by
    vc [Core.le128, h, cmpqS, binQ, ldTy, ord_le]
    exact ⟨⟨a1, a2⟩, b1, b2⟩) trivial rfl

theorem gt128_ok (h : F.p "__safecc_fp_cmp128" = some cmpqS) :
    POk F Core.gt128 (binQ (fun x y => .i32 (if Ieee.lt binary128 y x then 1 else 0)) (.int .int)) :=
  wrapQ2 rfl (by decide) (fun _ _ => ⟨trivial, trivial⟩) fun al ah bl bh a1 a2 b1 b2 => wp_body hF (by
    vc [Core.gt128, h, cmpqS, binQ, ldTy, ord_gt shape128]
    exact ⟨⟨a1, a2⟩, b1, b2⟩) trivial rfl

theorem ge128_ok (h : F.p "__safecc_fp_cmp128" = some cmpqS) :
    POk F Core.ge128 (binQ (fun x y => .i32 (if Ieee.le binary128 y x then 1 else 0)) (.int .int)) :=
  wrapQ2 rfl (by decide) (fun _ _ => ⟨trivial, trivial⟩) fun al ah bl bh a1 a2 b1 b2 => by
    have hr := ord_range (Ieee.cmp binary128 (ldN al ah) (ldN bl bh))
    unfold Core.ge128
    refine wp_block (by decide) ?_
    vc
    refine wp_let hF 2 (.i32 (ordI (Ieee.cmp binary128 (ldN al ah) (ldN bl bh)))) (by
      vc [h, cmpqS, binQ, ldTy]; omega) ?_
    vc
    refine wp_ret hF _ ⟨by vc, rfl, by vc⟩ ⟨?_, rfl⟩
    vc
    simp only [ord_ge shape128, decide_eq_true_eq]

theorem nz128_ok (h1 : F.p "__safecc_fp_lo128" = some loS) (h2 : F.p "__safecc_fp_hi128" = some hiS) :
    POk F Core.nz128 (unQ (fun x => .i32 (if Ieee.nonzero binary128 x then 1 else 0)) (.int .int)) :=
  wrapQ1 rfl (by decide) (fun _ => ⟨trivial, trivial⟩) fun al ah a1 a2 => wp_body hF (by
    have hm : ah &&& 9223372036854775807 = ah % 2 ^ 63 := and_mask (n := 63) (by decide)
    have e : magF binary128 (ldN al ah) = 0 ↔ ah % 2 ^ 63 = 0 ∧ al = 0 := by
      show ldN al ah % 2 ^ 127 = 0 ↔ _
      unfold ldN; omega
    vc [Core.nz128, h1, h2, loS, hiS, ldTy, nonzero_eq shape128, hm, e]
    refine ⟨⟨a1, a2⟩, ?_⟩
    have : (ah % 9223372036854775808 = 0 → ¬al = 0) ↔ (¬ah % 9223372036854775808 = 0 ∨ ¬al = 0) := by omega
    simp only [this]) trivial rfl

/-! Conversions between the formats (§6.3.1.5). -/

theorem f2q_ok (h : F.p "__safecc_fp_widen" = some widenS) :
    POk F Core.f2q (ofS .uint fun v => Ieee.convert binary32 binary128 v.toNat) :=
  wrapOf (.inl rfl) rfl (by decide) fun v hg => wp_body hF (by
    vc [Core.f2q, toV, V.val, h, widenS, okF32, fmt32, w32, ldTy]
    simp only [toV, V.good] at hg
    exact ⟨by omega, by rw [show (max v 0).toNat = v.toNat by omega]⟩) trivial rfl

theorem d2q_ok (h : F.p "__safecc_fp_widen" = some widenS) :
    POk F Core.d2q (ofS .ullong fun v => Ieee.convert binary64 binary128 v.toNat) :=
  wrapOf (.inr (.inl rfl)) rfl (by decide) fun v hg => wp_body hF (by
    vc [Core.d2q, toV, V.val, h, widenS, okF64, fmt64, w64, ldTy]
    simp only [toV, V.good] at hg
    exact ⟨by omega, by rw [show (max v 0).toNat = v.toNat by omega]⟩) trivial rfl

theorem q2f_ok (h : F.p "__safecc_fp_narrow" = some narrowS) :
    POk F Core.q2f (unQ (fun x => .u32 (Ieee.convert binary128 binary32 x)) (.int .uint)) :=
  wrapQ1 rfl (by decide) (fun _ => ⟨trivial, trivial⟩) fun al ah a1 a2 => wp_body hF (by
    have hw := convert_width (f := binary128) fits32.shape (ldN al ah)
    rw [w32] at hw
    vc [Core.q2f, h, narrowS, okF32, fmt32, ldTy, Nat.mod_eq_of_lt hw]
    exact ⟨a1, a2⟩) trivial rfl

theorem q2d_ok (h : F.p "__safecc_fp_narrow" = some narrowS) :
    POk F Core.q2d (unQ (fun x => .u64 (Ieee.convert binary128 binary64 x)) (.int .ullong)) :=
  wrapQ1 rfl (by decide) (fun _ => ⟨trivial, trivial⟩) fun al ah a1 a2 => wp_body hF (by
    vc [Core.q2d, h, narrowS, okF64, fmt64, ldTy]
    exact ⟨a1, a2⟩) trivial rfl

/-! Conversions to and from the integer types (§6.3.1.4). -/

theorem q2i_ok (h : F.p "__safecc_fp_q2u" = some q2uS) :
    POk F Core.q2i (unQ (fun x => .i64 (Int.bmod (tointQ x) 18446744073709551616)) (.int .llong)) :=
  wrapQ1 rfl (by decide) (fun _ => ⟨trivial, trivial⟩) fun al ah a1 a2 => wp_body hF (by
    vc [Core.q2i, h, q2uS, unQ, ldTy]
    exact ⟨a1, a2⟩) trivial rfl

theorem u2q_ok (h : F.p "__safecc_fp_roundq" = some roundqS) :
    POk F Core.u2q (ofS .ullong fun v => Ieee.ofInt binary128 v) :=
  wrapOf (.inr (.inl rfl)) rfl (by decide) fun v hg => wp_body hF (by
    generalize hn : v.toNat = n
    have e : Ieee.ofInt binary128 n = Ieee.round binary128 false n 0 := by
      unfold Ieee.ofInt; rw [show decide ((n : Int) < 0) = false by simp]; rfl
    simp only [toV, hn] at hg ⊢
    vc [Core.u2q, h, roundqS, ldTy, V.val, e]
    exact hg) trivial rfl

theorem i2q_ok (h : F.p "__safecc_fp_roundq" = some roundqS) :
    POk F Core.i2q (ofS .llong fun v => Ieee.ofInt binary128 v) :=
  wrapOf (.inr (.inr rfl)) rfl (by decide) fun v hg => wp_body hF (by
    simp only [toV, V.good, inI64] at hg ⊢
    have h1 : v < 0 → wsub 18446744073709551616 0 (v % 18446744073709551616).toNat = v.natAbs := by
      unfold wsub; omega
    have h2 : 0 ≤ v → (v % 18446744073709551616).toNat = v.natAbs := by omega
    vc [Core.i2q, h, roundqS, ldTy, V.val, Ieee.ofInt]
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
    · rw [h1 h]; omega
    · omega
    · by_cases h0 : v < 0
      · rw [h1 h0]; simp [ldV, h0]
      · rw [h2 (by omega)]; simp [ldV, h0]) trivial rfl

end

end safecc.Front.Fp
