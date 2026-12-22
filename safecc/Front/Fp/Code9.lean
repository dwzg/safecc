-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Code8

/-!
# Multiplication of `long double`

`mul128` does what `safecc.Front.Fp.Spec128` says.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Ieee

variable {F : Fns}

/-- `*w = mulw(a, b, &i)`, with the low word in the object `x`. -/
theorem wp_mulw {E : Names} {L : List Cell} {Q : End → St → Prop} {g : Ident} {args : List Expr}
    {t' : CType} {l : Expr} {b : Stmt} (x i A B : Nat) (hs : F.e g = some mulwS)
    (h : lvI E ⟨[], L⟩ l = some x ∧ mulwS.ty = t' ∧ oks F E ⟨[], L⟩ args ∧
      evs F E ⟨[], L⟩ args = [.u64 A, .u64 B, .ptr i])
    (hA : A < 2 ^ 64) (hB : B < 2 ^ 64) (hi : (L[i]?).map (·.ty) = some (.int .ullong))
    (hv : okSet ⟨[], L.set i (uCell (A * B / 2 ^ 64))⟩ x (.int .ullong) (.u64 (A * B % 2 ^ 64)))
    (k : wp F b E (St.set ⟨[], L.set i (uCell (A * B / 2 ^ 64))⟩ x
      ⟨.int .ullong, some (.u64 (A * B % 2 ^ 64))⟩) Q) :
    wp F (.seq (.expr (.assign (.int .ullong) l (.call t' (.funcAddr g) args))) b) E ⟨[], L⟩ Q :=
  wp_letcall mulwS x _ _ [] _ hs h (by exact ⟨hA, hB, hi⟩) rfl rfl hv k

/-- The objects of `mul128` after the product: the words `w0`, `w1` and
`w2`, the exponent, and the two that the normalization uses. -/
def mqSt (a b : V) (s t : Nat) (mh ml nh nl w3 x y sg : Nat) (k : Int) (ca cb : Option V)
    (w0 w1 w2 : Nat) (e : Int) (l : Option V) (st : Nat) : St :=
  ⟨[], [⟨ldTy, some a⟩, ⟨ldTy, some b⟩, ⟨.int .uint, some (.u32 s)⟩, ⟨.int .uint, some (.u32 t)⟩,
    uCell mh, uCell ml, uCell nh, uCell nl, uCell w0, uCell w1, uCell w2, uCell w3, uCell x, uCell y, uCell sg,
    ⟨.int .int, some (.i32 e)⟩, ⟨.int .int, some (.i32 k)⟩, ⟨.int .int, l⟩, ⟨.int .int, some (.i32 (st : Nat))⟩,
    ⟨.int .int, ca⟩, ⟨.int .int, cb⟩]⟩

/-- The number that is rounded is in the words `w1` and `w0`. -/
def mqR (f : Nat → Nat → Nat → Int → Option V → Nat → St) (P : Nat) (E : Int) (S : St) : Prop :=
  ∃ w0 w1 w2 e l st, S = f w0 w1 w2 e l st ∧ w0 < 2 ^ 64 ∧ w1 < 2 ^ 64 ∧ -60000 ≤ e ∧ e ≤ 60000 ∧
    ∀ x, Ieee.round binary128 x P E = Ieee.round binary128 x (w1 * 2 ^ 64 + w0) e

/-- After the shift by 64: less than 64 digits are left to cut off the
three words of `T`, and `st` says whether any were lost. -/
def mqR1 (f : Nat → Nat → Nat → Int → Option V → Nat → St) (P l : Nat) (E : Int) (S : St) : Prop :=
  ∃ T k st, S = f (T % 2 ^ 64) (T / 2 ^ 64 % 2 ^ 64) (T / 2 ^ 64 / 2 ^ 64) (E + (l - k : Nat)) (some (.i32 k)) st ∧
    k < 64 ∧ k ≤ l ∧ st < 2 ∧ T / 2 ^ 64 / 2 ^ 64 < 2 ^ 64 ∧ P / 2 ^ l = T / 2 ^ k ∧
    (P % 2 ^ l = 0 ↔ st = 0 ∧ T % 2 ^ k = 0)

/-- After both shifts. -/
def mqR2 (f : Nat → Nat → Nat → Int → Option V → Nat → St) (P l : Nat) (E : Int) (S : St) : Prop :=
  ∃ w2 k, S = f (P / 2 ^ l % 2 ^ 64) (P / 2 ^ l / 2 ^ 64) w2 (E + l) k (if P % 2 ^ l = 0 then 0 else 1)

theorem mul128_ok (hF : F.Sep) (hmk : F.p "__safecc_fp_mk128" = some mkS)
    (hu : F.e "__safecc_fp_unpackq" = some unpackqS) (hw : F.e "__safecc_fp_mulw" = some mulwS)
    (hl : F.p "__safecc_fp_lenq" = some lenqS) (hr : F.p "__safecc_fp_roundq" = some roundqS) :
    POk F Core.mul128 mulqS := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  unfold mulqS binQ at hpre
  simp only at hpre
  split at hpre
  · rename_i al ah bl bh
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hpre
    refine ⟨by simp [V.flat], by simp [argsOk, Core.mul128, V.hasTy], trivial, trivial, ?_⟩
    simp only [mulqS, binQ]
    have hsa := signF_lt binary128 (ldN al ah)
    have hsb := signF_lt binary128 (ldN bl bh)
    obtain ⟨hx, hxb⟩ := xor_bit hsa hsb
    rw [mul_cases shape128, ← hxb]
    have hma := man113 (ldN al ah)
    have hmb := man113 (ldN bl bh)
    have xa := ex128 (ldN al ah)
    have xb := ex128 (ldN bl bh)
    unfold Core.mul128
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
    refine wp_uninit 13 (by vc) ?_
    refine wp_uninit 14 (by vc) ?_
    refine wp_uninit 15 (by vc) ?_
    refine wp_uninit 16 (by vc) ?_
    refine wp_uninit 17 (by vc) ?_
    vc
    refine wp_let hF 18 (.i32 0) (by vc) ?_
    vc
    refine wp_letcall unpackqS 19 [.agg al ah, .ptr 2, .ptr 4, .ptr 5, .ptr 15]
      (.i32 (clsF binary128 (ldN al ah))) [] _ hu (by vc [unpackqS, ldTy])
      (by simp only [unpackqS, St.H]; exact ⟨a1, a2, rfl, rfl, rfl, rfl, by decide⟩) rfl rfl (by vc) ?_
    vc [uCell]
    refine wp_letcall unpackqS 20 [.agg bl bh, .ptr 3, .ptr 6, .ptr 7, .ptr 16]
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
    refine wp_let hF 14 (.u64 ((s ^^^ t) * 2 ^ 63)) (by vc; omega) ?_
    vc
    refine wp_ifret hF (ca = 2 ∨ cb = 2) (.agg 0 9223231299366420480) (by vc; omega)
      (fun h => ⟨by vc [hmk, mkS, ldTy], by rw [ite_eq_left h, nanV], rfl⟩) (fun h => ?_)
    rw [ite_eq_right h]
    have eM := words M
    have eN := words N
    have hM0 : (M < 2 ^ 64 ∧ M % 2 ^ 64 = 0) ↔ M = 0 := by omega
    have hN0 : (N < 2 ^ 64 ∧ N % 2 ^ 64 = 0) ↔ N = 0 := by omega
    simp only [Nat.reducePow] at hM0 hN0
    refine wp_ifret hF (ca = 1 ∨ cb = 1) (if (ca = 0 ∧ M = 0) ∨ (cb = 0 ∧ N = 0)
      then .agg 0 9223231299366420480 else .agg 0 ((s ^^^ t) * 2 ^ 63 + 32767 * 2 ^ 48))
      (by vc; omega) (fun h => ⟨⟨?_, ?_, ?_⟩, ?_, rfl⟩) (fun h => ?_)
    · vc [hmk, mkS, ldTy, sign_inf]; omega
    · vc [hmk, mkS, sign_inf]
      have : ((ca = 0 → M < 18446744073709551616 → ¬ M % 18446744073709551616 = 0) →
          cb = 0 ∧ N < 18446744073709551616 ∧ N % 18446744073709551616 = 0) ↔
          (ca = 0 ∧ M = 0) ∨ (cb = 0 ∧ N = 0) := by rw [← hM0, ← hN0]; omega
      simp only [this]
    · split <;> trivial
    · rw [ite_eq_left h]; split
      · rw [nanV]
      · rw [infV hx]
    rw [ite_eq_right h]
    clear hM0 hN0
    have hmh : M / 2 ^ 64 < 2 ^ 49 := by apply Nat.div_lt_of_lt_mul; rw [← Nat.pow_add]; exact hma
    have hnh : N / 2 ^ 64 < 2 ^ 49 := by apply Nat.div_lt_of_lt_mul; rw [← Nat.pow_add]; exact hmb
    have hml := word_lo M
    have hnl := word_lo N
    simp only [Nat.reducePow] at hmh hnh
    simp only [Nat.reducePow] at eM eN
    generalize M / 18446744073709551616 = mh at *
    generalize M % 18446744073709551616 = ml at *
    generalize N / 18446744073709551616 = nh at *
    generalize N % 18446744073709551616 = nl at *
    have hAl : ml * nl < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hml hnl
    have hCl : ml * nh < 2 ^ 64 * 2 ^ 49 := Nat.mul_lt_mul'' hml hnh
    have hDl : mh * nl < 2 ^ 49 * 2 ^ 64 := Nat.mul_lt_mul'' hmh hnl
    refine wp_mulw 8 9 ml nl hw (by vc [mulwS]) hml hnl rfl (by vc) ?_
    vc [uCell]
    refine wp_mulw 12 13 ml nh hw (by vc [mulwS]) hml (Nat.lt_trans hnh (by decide)) rfl (by vc) ?_
    vc [uCell]
    generalize hA : ml * nl = A at *
    generalize hC : ml * nh = C at *
    generalize hu' : (A / 18446744073709551616 + C % 18446744073709551616) % 18446744073709551616 = u at *
    refine wp_letop 9 (.u64 u) (by vc [hu']) ?_
    vc
    have hC2 : C / 18446744073709551616 < 2 ^ 49 := by apply Nat.div_lt_of_lt_mul; exact hCl
    have hb1 := ite_bit (u < C % 18446744073709551616)
    generalize hc' : (C / 18446744073709551616 + if u < C % 18446744073709551616 then 1 else 0) = c at *
    refine wp_let hF 10 (.u64 c) (by vc [bit1, hc']; omega) ?_
    vc
    refine wp_mulw 12 13 mh nl hw (by vc [mulwS]) (Nat.lt_trans hmh (by decide)) hnl rfl (by vc) ?_
    vc [uCell]
    generalize hD : mh * nl = D at *
    generalize hw' : (u + D % 18446744073709551616) % 18446744073709551616 = w at *
    refine wp_letop 9 (.u64 w) (by vc [hw']) ?_
    vc
    have hD2 : D / 18446744073709551616 < 2 ^ 49 := by apply Nat.div_lt_of_lt_mul; exact hDl
    have hb2 := ite_bit (w < D % 18446744073709551616)
    generalize hv' : (c + (D / 18446744073709551616 + if w < D % 18446744073709551616 then 1 else 0)) = v at *
    refine wp_letop 10 (.u64 v) (by vc [bit1, hv']; omega) ?_
    vc
    refine wp_mulw 12 13 mh nh hw (by vc [mulwS]) (Nat.lt_trans hmh (by decide))
      (Nat.lt_trans hnh (by decide)) rfl (by vc) ?_
    vc [uCell]
    have hEl : mh * nh < 2 ^ 49 * 2 ^ 49 := Nat.mul_lt_mul'' hmh hnh
    generalize hE : mh * nh = E' at *
    generalize hz' : (v + E' % 18446744073709551616) % 18446744073709551616 = z at *
    have hzl : z < 18446744073709551616 := by rw [← hz']; exact Nat.mod_lt _ (by decide)
    refine wp_letop 10 (.u64 z) (by vc [hz']) ?_
    vc
    have hE2 : E' / 18446744073709551616 < 2 ^ 34 := by apply Nat.div_lt_of_lt_mul; exact hEl
    have hb3 := ite_bit (z < E' % 18446744073709551616)
    generalize hy' : (E' / 18446744073709551616 + if z < E' % 18446744073709551616 then 1 else 0) = y at *
    refine wp_let hF 11 (.u64 y) (by vc [bit1, hy']; omega) ?_
    vc
    refine wp_letop 15 (.i32 (e + k)) (by vc; omega) ?_
    vc
    have hP : M * N < 2 ^ 113 * 2 ^ 113 := Nat.mul_lt_mul'' hma hmb
    have hPw : M * N = (E' * 2 ^ 64 + (C + D)) * 2 ^ 64 + A := by
      rw [← eM, ← eN, ← hE, ← hC, ← hD, ← hA]; exact mul_words mh ml nh nl
    generalize M * N = P at *
    have key := @mul_sum A C D E' u c w v z y (Nat.lt_of_lt_of_le hCl (by decide))
      (Nat.lt_of_lt_of_le hDl (by decide)) (Nat.lt_of_lt_of_le hAl (by decide))
    rw [← hPw] at key
    simp only [Nat.reducePow] at key
    obtain ⟨m1, m2, m3, m4⟩ := key hu'.symm hc'.symm hw'.symm hv'.symm hz'.symm hy'.symm
    clear eM eN hma hmb hA hC hD hE key hPw hu' hc' hw' hv' hz' hy' hAl hCl hDl hEl
    rw [m1, m2]
    clear m1 m2 m4 hmh hnh hml hnl hC2 hD2 hE2 hb1 hb2 hb3
    generalize E' % 18446744073709551616 = x'
    generalize E' / 18446744073709551616 = y'
    have e1 := words_div (h := y) hzl
    have e2 := words_mod (h := y) hzl
    simp only [Nat.reducePow] at e1 e2
    rw [m3] at e1 e2
    have hP2 : P / 2 ^ 64 / 2 ^ 64 < 2 ^ 98 := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
      apply Nat.div_lt_of_lt_mul; rw [← Nat.pow_add] at hP ⊢; exact hP
    subst e1 e2
    clear m3
    generalize hf : (fun (w0 w1 w2 : Nat) (e : Int) (l : Option V) (st : Nat) =>
      mqSt (.agg al ah) (.agg bl bh) s t mh ml nh nl (P / 2 ^ 64 / 2 ^ 64 / 2 ^ 64) x' y' ((s ^^^ t) * 2 ^ 63) k
        (some (.i32 ca)) (some (.i32 cb)) w0 w1 w2 e l st) = f
    refine wp_seq (mqR f P (e + k)) ?_ ?_
    · refine wp_ite hF (P / 2 ^ 64 / 2 ^ 64 ≠ 0) (by vc; omega) (fun h => ?_) (fun h => ?_)
      · obtain ⟨t1, t2⟩ := top_digits h rfl
        have hl1 := blen_le hP2
        have hl0 : 1 ≤ blen (P / 2 ^ 64 / 2 ^ 64) := by rw [blen_ne h]; omega
        have e3 := words (P / 2 ^ 64 / 2 ^ 64)
        have hP3 : P / 2 ^ 64 / 2 ^ 64 < 2 ^ blen (P / 2 ^ 64 / 2 ^ 64) := by
          rw [blen_ne h]; exact (log2_bounds h).2
        simp only [Nat.reducePow] at e3 hl0 hl1 t1 t2 hP2 hP3 h ⊢
        have hP4 : P / 18446744073709551616 / 18446744073709551616 / 18446744073709551616 < 18446744073709551616 :=
          word_hi (Nat.lt_trans hP2 (by decide))
        refine wp_let hF 17 (.i32 (blen (P / 18446744073709551616 / 18446744073709551616))) (by
          vc [hl, lenqS, e3]; exact ⟨hP4, word_lo _⟩) ?_
        vc
        generalize blen (P / 18446744073709551616 / 18446744073709551616) = l at *
        refine wp_seq (mqR1 f P l (e + k)) ?_ ?_
        · refine wp_ite hF (64 ≤ l) (by vc; omega) (fun h64 => ?_) (fun h64 => ?_)
          · obtain ⟨k', rfl⟩ : ∃ k', l = 64 + k' := ⟨l - 64, by omega⟩
            obtain ⟨c1, c2⟩ := shr_cut P k'
            refine wp_let hF 18 (.i32 ((if P % 2 ^ 64 = 0 then 0 else 1 : Nat) : Int)) (by
              vc; split <;> rfl) ?_
            vc
            refine wp_let hF 8 (.u64 (P / 2 ^ 64 % 2 ^ 64)) (by vc) ?_
            vc
            refine wp_let hF 9 (.u64 (P / 2 ^ 64 / 2 ^ 64 % 2 ^ 64)) (by vc) ?_
            vc
            refine wp_let hF 10 (.u64 (P / 2 ^ 64 / 2 ^ 64 / 2 ^ 64)) (by vc) ?_
            vc
            refine wp_letop 17 (.i32 (k' : Nat)) (by vc; omega) ?_
            vc
            refine wp_op 15 (.i32 (e + k + ((64 + k' - k' : Nat) : Int))) (by vc; omega) ?_
            refine ⟨P / 2 ^ 64, k', if P % 2 ^ 64 = 0 then 0 else 1, by subst hf; rfl, by omega, by omega,
              by split <;> omega, hP4, c1, ?_⟩
            rw [c2]
            have : (if P % 2 ^ 64 = 0 then 0 else 1) = 0 ↔ P % 2 ^ 64 = 0 := by
              by_cases h9 : P % 2 ^ 64 = 0
              · simp [h9]
              · rw [ite_eq_right h9]; omega
            rw [this]
          · have hq : P / 18446744073709551616 / 18446744073709551616 < 18446744073709551616 :=
              Nat.lt_of_lt_of_le hP3 (Nat.pow_le_pow_right (n := 2) (j := 64) (by decide) (by omega))
            refine ⟨P, l, 0, ?_, by omega, by omega, by decide, hq, rfl, by simp⟩
            rw [Nat.mod_eq_of_lt hq, Nat.sub_self]
            subst hf
            simp only [Int.natCast_zero, Int.add_zero]
            rfl
        · rintro _ ⟨T, k', st, rfl, g1, g2, g3, g4, g5, g6⟩
          rw [g5] at t1 t2
          refine wp_seq (mqR2 f P l (e + k)) ?_ ?_
          · subst hf
            have hst : (if P % 2 ^ l = 0 then 0 else 1 : Nat) = st ||| if T % 2 ^ k' = 0 then 0 else 1 := by
              have : st = 0 ∨ st = 1 := by omega
              rcases this with rfl | rfl <;> by_cases h9 : T % 2 ^ k' = 0 <;> simp only [g6, h9] <;> rfl
            unfold mqR2
            rw [g5, hst]
            have hTl := word_lo T
            have hTm := word_lo (T / 18446744073709551616)
            refine wp_ite hF (0 < k') (by vc [mqSt, uCell]; omega) (fun h0 => ?_) (fun h0 => ?_)
            · obtain ⟨u1, u2, u3⟩ := shr3 h0 g1 t1
              simp only [Nat.reducePow] at u1 u2 u3 g4
              vc [mqSt, uCell]
              generalize T / 18446744073709551616 / 18446744073709551616 = T2 at *
              generalize T / 18446744073709551616 % 18446744073709551616 = T1 at *
              generalize T % 18446744073709551616 = T0 at *
              have hma : T0 &&& 2 ^ k' - 1 = T0 % 2 ^ k' := and_mask rfl
              have hk : ((64 : Int) - k').toNat = 64 - k' := by omega
              rw [← u3, ← u1, ← u2]
              refine wp_letop 18 (.i32 ((st ||| if T0 % 2 ^ k' = 0 then 0 else 1 : Nat) : Int)) (by
                vc [mask64 g1, hma]
                refine ⟨by omega, by split <;> decide, ?_⟩
                split <;> simp) ?_
              vc
              refine wp_let hF 8 (.u64 (T0 / 2 ^ k' ||| T1 * 2 ^ (64 - k') % 18446744073709551616)) (by
                vc [hk]; omega) ?_
              vc
              refine wp_let hF 9 (.u64 (T1 / 2 ^ k' ||| T2 * 2 ^ (64 - k') % 18446744073709551616)) (by
                vc [hk]; omega) ?_
              vc
              refine wp_op 15 (.i32 (e + k + l)) (by vc; omega) ?_
              exact ⟨T2, some (.i32 k'), rfl⟩
            · obtain rfl : k' = 0 := by omega
              simp only [Nat.pow_zero, Nat.div_one, Nat.mod_one, ite_true, Nat.or_zero] at t1 ⊢
              refine ⟨T / 2 ^ 64 / 2 ^ 64, some (.i32 0), ?_⟩
              rw [Nat.mod_eq_of_lt (word_hi t1), Nat.sub_zero]
              rfl
          · rintro _ ⟨w2, l', rfl⟩
            rw [← g5] at t1 t2
            have hrd : ∀ x, Ieee.round binary128 x P (e + k) = Ieee.round binary128 x (jam P l) (e + k + l) :=
              fun x => by
                apply round_jam
                right
                rw [f128.1]
                exact Nat.le_trans (by decide) t2
            have hX := word_lo (P / 2 ^ l)
            have hX' := word_hi t1
            have hj := @jam_low P l
            have hjw := words (P / 2 ^ l)
            have hje := @jam_exact P l
            subst hf
            generalize P / 2 ^ l = X at *
            generalize hcut : P % 2 ^ l = Y at *
            simp only [Nat.reducePow] at hj hjw
            generalize hst : (if Y = 0 then 0 else 1 : Nat) = s' at *
            have hs' : s' < 2 := by rw [← hst]; split <;> omega
            have hsw : ((s' : Int) % 18446744073709551616).toNat = s' := by omega
            refine wp_op 8 (.u64 (X % 18446744073709551616 ||| s')) (by vc [mqSt, uCell, hsw]) ?_
            refine ⟨X % 18446744073709551616 ||| s', X / 18446744073709551616, w2, e + k + l, l', s', rfl,
              Nat.or_lt_two_pow (n := 64) hX (by omega), hX', by omega, by omega, fun x => ?_⟩
            rw [hrd]
            congr 1
            by_cases h9 : Y = 0
            · rw [ite_eq_left h9] at hst
              rw [← hst, Nat.or_zero, hje h9, words]
            · rw [ite_eq_right h9] at hst
              rw [← hst, ← (hj h9).1]
      · have h0 : P / 2 ^ 64 / 2 ^ 64 = 0 := by omega
        have hq : P / 2 ^ 64 < 2 ^ 64 := by
          rcases Nat.lt_or_ge (P / 2 ^ 64) (2 ^ 64) with h | h
          · exact h
          · have := Nat.div_pos h (two_pow_pos 64); omega
        refine ⟨P % 2 ^ 64, P / 2 ^ 64 % 2 ^ 64, P / 2 ^ 64 / 2 ^ 64 % 2 ^ 64, e + k, none, 0, by subst hf; rfl,
          word_lo _, word_lo _, by omega, by omega, fun x => ?_⟩
        rw [Nat.mod_eq_of_lt hq, words]
    · rintro _ ⟨w0, w1, w2, e', l, st, rfl, g1, g2, g3, g4, g5⟩
      subst hf
      rw [g5]
      refine wp_ret hF (ldV (Ieee.round binary128 ((s ^^^ t) == 1) (w1 * 2 ^ 64 + w0) e')) ⟨?_, ?_, trivial⟩ ⟨rfl, rfl⟩
      · vc [mqSt, uCell, hr, roundqS, ldTy]; omega
      · vc [mqSt, uCell, hr, roundqS]
  · exact hpre.elim

end safecc.Front.Fp
