-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Spec
import safecc.Front.Fp.Sound

/-!
# The functions that the operations share

`len`, `unpack` and `round` do what `safecc.Front.Fp.Spec` says.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Ieee

/-! ## `len` -/

/-- One step of `len`: if a digit is left at `k` or above, the lower `k`
are counted and dropped. -/
theorem len_stage {F : Fns} (hF : F.Sep) (k : Nat) (hk : 0 < k) (hk' : k ≤ 32) {b : Stmt} {Q : End → St → Prop} (m0 m n : Nat)
    (hm : m < 2 ^ (2 * k)) (hn : n + 2 * k ≤ 64) (h : n + blen m = blen m0)
    (hb : ∀ m' n' : Nat, m' < 2 ^ k → n' + k ≤ 64 → n' + blen m' = blen m0 →
      wp F b [("n", 1), ("m", 0)] ⟨[], [⟨.int .ullong, some (.u64 m')⟩, ⟨.int .int, some (.i32 n')⟩]⟩ Q) :
    wp F (.seq (.ite (.binop .shr .ullong (.load (.int .ullong) (.var "m")) (.intConst .int k))
       (.seq (.expr (.assignOp .int .add .int false (.var "n") (.intConst .int k)))
        (.expr (.assignOp .ullong .shr .ullong false (.var "m") (.intConst .int k))))
       .skip) b) [("n", 1), ("m", 0)]
      ⟨[], [⟨.int .ullong, some (.u64 m)⟩, ⟨.int .int, some (.i32 n)⟩]⟩ Q := by
  have hk2 : (k : Int) < 64 := by omega
  have h2 : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [Nat.two_mul, Nat.pow_add]
  refine wp_iteseq hF (m / 2 ^ k ≠ 0) ⟨?_, ?_, ?_⟩ (fun hp => ?_) (fun hp => ?_)
  · vc; omega
  · vc
  · vc
  · refine wp_assoc ?_
    refine wp_letop 1 (.i32 ((n + k : Nat) : Int)) (by vc; omega) ?_
    refine wp_letop 0 (.u64 (m / 2 ^ k)) (by vc; omega) ?_
    vc
    refine hb _ _ (Nat.div_lt_of_lt_mul (h2 ▸ hm)) (by omega) ?_
    rw [blen_shift hp] at h; omega
  · refine wp_skipseq (hb _ _ ?_ (by omega) h)
    have : m / 2 ^ k = 0 := by simpa using hp
    exact (Nat.div_eq_zero_iff_lt (two_pow_pos k)).1 this

theorem len_ok {F : Fns} (hF : F.Sep) :
    POk F Core.len lenS := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  unfold lenS at hpre
  simp only at hpre
  split at hpre
  · rename_i m
    refine ⟨by simp [V.flat], by simp [argsOk, Core.len, V.hasTy], by simp [lenS, V.hasTy, Core.len], trivial, ?_⟩
    unfold Core.len
    refine wp_block (by decide) ?_
    vc
    refine wp_let hF 1 (.i32 (0 : Nat)) (by vc) ?_
    vc
    refine len_stage hF 32 (by decide) (by decide) m m 0 hpre (by decide) (by simp) (fun m n h1 h2 h => ?_)
    refine len_stage hF 16 (by decide) (by decide) _ m n h1 (by omega) h (fun m n h1 h2 h => ?_)
    refine len_stage hF 8 (by decide) (by decide) _ m n h1 (by omega) h (fun m n h1 h2 h => ?_)
    refine len_stage hF 4 (by decide) (by decide) _ m n h1 (by omega) h (fun m n h1 h2 h => ?_)
    refine len_stage hF 2 (by decide) (by decide) _ m n h1 (by omega) h (fun m n h1 h2 h => ?_)
    refine len_stage hF 1 (by decide) (by decide) _ m n h1 (by omega) h (fun m n h1 h2 h => ?_)
    rw [blen_small h1] at h
    refine wp_ret hF (.i32 ((n + m : Nat) : Int)) (by vc; omega) ?_
    rw [h]
    exact ⟨rfl, rfl⟩
  · exact hpre.elim

/-! ## `unpack` -/

/-- Facts on a format in the form that `vc` leaves conditions in. -/
theorem Fits.powI {f : Format} (h : Fits f) : (2 : Int) ^ f.ebits = 2 * f.bias + 2 := by
  have := h.pow
  have e : ((2 ^ f.ebits : Nat) : Int) = (2 : Int) ^ f.ebits := by simp
  omega

theorem Fits.mbL {f : Format} (h : Fits f) : 2 ^ f.mbits ≤ 2 ^ 52 ∧ 4 ≤ 2 ^ f.mbits :=
  ⟨Nat.pow_le_pow_right (by decide) h.mb52, Nat.pow_le_pow_right (n := 2) (by decide) h.mb2⟩

theorem and_mask {x n k : Nat} (h : k = 2 ^ n - 1) : x &&& k = x % 2 ^ n := by
  rw [h, Nat.and_two_pow_sub_one_eq_mod]

theorem wsub_le {M a b : Nat} (h : b ≤ a) (ha : a < M) : wsub M a b = a - b := by
  unfold wsub
  rw [show a + M - b = a - b + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem cast64 {n : Nat} (h : n < 18446744073709551616) :
    ((n : Int) % 18446744073709551616).toNat = n := by omega

theorem pow_mod64 {n : Nat} (h : n < 64) : 2 ^ n % 18446744073709551616 = 2 ^ n :=
  Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (a := 2) (n := 64) (by decide) h)

/-- `(1ULL << n) - 1` -/
theorem mask64 {n : Nat} (h : n < 64) :
    wsub 18446744073709551616 (2 ^ n % 18446744073709551616) 1 = 2 ^ n - 1 := by
  have h1 : 2 ^ n < 18446744073709551616 := Nat.pow_lt_pow_right (a := 2) (n := 64) (by decide) h
  rw [pow_mod64 h, wsub_le (two_pow_pos n) h1]

theorem or_disj {a n : Nat} (h : a < 2 ^ n) : a ||| 2 ^ n = a + 2 ^ n := by
  have := Nat.two_pow_add_eq_or_of_lt h 1
  rw [Nat.mul_one] at this
  rw [Nat.or_comm, ← this, Nat.add_comm]

theorem set_twice {α : Type} (O : List α) {j l : Nat} (h : j ≠ l) (x y x' y' : α) :
    (((O.set j x).set l y).set j x').set l y' = (O.set j x').set l y' := by
  rw [List.set_comm y x' (Ne.symm h), List.set_set, List.set_set]

theorem unpack_ok {F : Fns} (hF : F.Sep) :
    EOk F Core.unpack unpackS := by
  refine ⟨rfl, by decide, fun args O hpre => ?_⟩
  unfold unpackS at hpre
  simp only at hpre
  split at hpre
  · rename_i b mb eb i j l
    obtain ⟨⟨f, hf, rfl, rfl⟩, hb, ti, tj, tl, hij, hil, hjl⟩ := hpre
    have hi := (List.getElem?_eq_some_iff.1 (Option.map_eq_some_iff.1 ti).choose_spec.1).1
    have hj := (List.getElem?_eq_some_iff.1 (Option.map_eq_some_iff.1 tj).choose_spec.1).1
    have hl := (List.getElem?_eq_some_iff.1 (Option.map_eq_some_iff.1 tl).choose_spec.1).1
    have ti' : O[i].ty = .int .uint := by rw [List.getElem?_eq_getElem hi] at ti; exact Option.some.inj ti
    have tj' : O[j].ty = .int .ullong := by rw [List.getElem?_eq_getElem hj] at tj; exact Option.some.inj tj
    have tl' : O[l].ty = .int .int := by rw [List.getElem?_eq_getElem hl] at tl; exact Option.some.inj tl
    simp only [unpackS, fmt_eq] at hb ⊢
    have ff := hf.fits
    obtain ⟨m2, m52, e2, e11, hw, b1, b2, he, hp, -, -, -⟩ := ff
    have hpI := hf.fits.powI
    obtain ⟨hK, hK4⟩ := hf.fits.mbL
    refine ⟨by simp [argsOk, Core.unpack, V.hasTy], by simp [V.hasTy, Core.unpack], trivial, ?_⟩
    unfold Core.unpack
    refine wp_block (by decide) ?_
    vc
    refine wp_let hF (O.length + 6) (.i32 f.emask) (by vc [hpI]; omega) ?_
    vc
    refine wp_let hF (O.length + 7) (.i32 f.bias) (by vc; omega) ?_
    vc
    have hx : b / 2 ^ f.mbits < 2147483648 := by
      rw [hw, Nat.add_assoc, Nat.pow_add] at hb
      have : b / 2 ^ f.mbits < 2 ^ (f.ebits + 1) := Nat.div_lt_of_lt_mul hb
      have := Nat.pow_le_pow_right (n := 2) (by decide) (show f.ebits + 1 ≤ 12 by omega)
      omega
    have hexp : b / 2 ^ f.mbits &&& f.emask = expF f b := and_mask (by omega)
    have hfr : fracF f b < 2 ^ f.mbits := Nat.mod_lt _ (two_pow_pos _)
    have hma : b &&& 2 ^ f.mbits - 1 = fracF f b := and_mask rfl
    have hel := expF_le hf.shape b
    refine wp_let hF (O.length + 8) (.i32 (expF f b)) (by vc [hexp]; omega) ?_
    vc
    refine wp_let hF (O.length + 9) (.u64 (fracF f b))
      (by vc [mask64 (show f.mbits < 64 by omega), hma]; omega) ?_
    vc
    refine wp_let hF i (.u32 (signF f b)) (by vc [hi]; exact ⟨by omega, rfl, ti'⟩) ?_
    vc [hi]
    refine wp_seq (fun S' => S' = ⟨((O.set i ⟨.int .uint, some (.u32 (signF f b))⟩).set j
        ⟨.int .ullong, some (.u64 (manF f b))⟩).set l ⟨.int .int, some (.i32 (exF f b))⟩,
        [⟨.int .ullong, some (.u64 b)⟩, ⟨.int .int, some (.i32 f.mbits)⟩, ⟨.int .int, some (.i32 f.ebits)⟩,
         ⟨.pointer {} (.int .uint), some (.ptr i)⟩, ⟨.pointer {} (.int .ullong), some (.ptr j)⟩,
         ⟨.pointer {} (.int .int), some (.ptr l)⟩, ⟨.int .int, some (.i32 f.emask)⟩,
         ⟨.int .int, some (.i32 f.bias)⟩, ⟨.int .int, some (.i32 (expF f b))⟩,
         ⟨.int .ullong, some (.u64 (fracF f b))⟩]⟩) ?_ ?_
    · refine wp_ite hF (expF f b = 0 ∨ expF f b = f.emask) (by vc; omega) (fun h => ?_) (fun h => ?_)
      · refine wp_let hF j (.u64 (fracF f b)) (by vc [hj, hij]; exact tj') ?_
        vc [hj]
        refine wp_set hF l (.i32 (1 - f.bias - f.mbits)) (by vc [hl, hil, hjl]; exact ⟨by omega, tl'⟩) ?_
        vc [hl, manF, exF, h.symm]
      · refine wp_let hF j (.u64 (fracF f b + 2 ^ f.mbits)) (by
          vc [hj, hij, pow_mod64 (show f.mbits < 64 by omega), or_disj hfr]
          exact ⟨by omega, tj'⟩) ?_
        vc [hj]
        refine wp_set hF l (.i32 (expF f b - f.bias - f.mbits)) (by
          vc [hl, hil, hjl]; exact ⟨by omega, tl'⟩) ?_
        vc [hl, manF, exF, show ¬ (expF f b = f.emask ∨ expF f b = 0) from fun h' => h h'.symm]
    rintro _ rfl
    refine wp_ifret hF (expF f b = f.emask) (.i32 (if fracF f b = 0 then 1 else 2))
      (by vc; omega) (fun h => ⟨by vc, ?_, rfl⟩) (fun h => ?_)
    · simp only [clsF, h, ite_true]; split <;> rfl
    · refine wp_ret hF (.i32 0) (by vc) ⟨?_, rfl⟩
      simp only [clsF, h, ite_false]; rfl
  · exact hpre.elim

/-! ## `round` -/

theorem round_ok {F : Fns} (hF : F.Sep) (hl : F.p "__safecc_fp_len" = some lenS) :
    POk F Core.round roundS := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  unfold roundS at hpre
  simp only at hpre
  split at hpre
  · rename_i n m e mb eb
    obtain ⟨⟨f, hf, rfl, rfl⟩, hn, hm, e1, e2⟩ := hpre
    simp only [roundS, fmt_eq]
    obtain ⟨m2, m52, eb2, eb11, hw, b1, b2, he, hp, hemin, htop, hsign⟩ := hf.fits
    have hpI := hf.fits.powI
    obtain ⟨hK, hK4⟩ := hf.fits.mbL
    refine ⟨by simp [V.flat], by simp [argsOk, Core.round, V.hasTy], by simp [V.hasTy, Core.round], trivial, ?_⟩
    unfold Core.round
    refine wp_block (by decide) ?_
    vc
    refine wp_let hF 5 (.i32 f.emask) (by vc [hpI]; omega) ?_
    vc
    refine wp_let hF 6 (.i32 f.bias) (by vc; omega) ?_
    vc
    refine wp_let hF 7 (.i32 f.emin) (by vc; omega) ?_
    vc
    refine wp_uninit 8 (by vc) ?_
    refine wp_uninit 9 (by vc) ?_
    refine wp_uninit 10 (by vc) ?_
    refine wp_uninit 11 (by vc) ?_
    refine wp_uninit 12 (by vc) ?_
    refine wp_uninit 13 (by vc) ?_
    refine wp_uninit 14 (by vc) ?_
    vc
    have hs := sign_eq hf.shape hn
    have hsl := sign_lt hf.fits hn
    have hil := inf_lt hf.shape
    have hor := sign_or hf.shape hn (x := f.emask * 2 ^ f.mbits) hil
    refine wp_let hF 15 (.u64 (f.sign (n == 1))) (by
      vc [← hs, Nat.mod_eq_of_lt hsl]; omega) ?_
    vc
    refine wp_let hF 16 (.u64 (f.emask * 2 ^ f.mbits)) (by
      vc [cast64 (show f.emask < 18446744073709551616 by omega)]; omega) ?_
    vc
    refine wp_ifret hF (m = 0) (.u64 (f.sign (n == 1))) (by vc) (fun h => ⟨by vc, ?_, rfl⟩)
      (fun hm0 => ?_)
    · rw [h, round_zero]; rfl
    have hbl : blen m = m.log2 + 1 := blen_ne hm0
    have hl63 : m.log2 < 64 := (Nat.log2_lt hm0).2 hm
    refine wp_let hF 8 (.i32 (e + m.log2)) (by
      vc [hl, lenS, hbl]; omega) ?_
    vc
    refine wp_let hF 9 (.i32 (topOf f m e)) (by vc [topOf]; omega) ?_
    have ht1 : e + m.log2 ≤ topOf f m e := by unfold topOf; omega
    have ht2 : f.emin ≤ topOf f m e := by unfold topOf; omega
    have ht3 : topOf f m e ≤ 100064 := by unfold topOf; omega
    have hman := mant_le f hm0 e
    rw [round_eq f _ hm0]
    generalize topOf f m e = top at *
    vc
    refine wp_let hF 10 (.i32 (top - f.mbits)) (by vc; omega) ?_
    vc
    refine wp_seq (fun S' => ∃ dc rc hc, S' = ⟨[], [⟨.int .uint, some (.u32 n)⟩, ⟨.int .ullong, some (.u64 m)⟩,
      ⟨.int .int, some (.i32 e)⟩, ⟨.int .int, some (.i32 f.mbits)⟩, ⟨.int .int, some (.i32 f.ebits)⟩,
      ⟨.int .int, some (.i32 f.emask)⟩, ⟨.int .int, some (.i32 f.bias)⟩, ⟨.int .int, some (.i32 f.emin)⟩,
      ⟨.int .int, some (.i32 (e + m.log2))⟩, ⟨.int .int, some (.i32 top)⟩,
      ⟨.int .int, some (.i32 (top - f.mbits))⟩, ⟨.int .int, dc⟩,
      ⟨.int .ullong, some (.u64 (mantOf m e (top - f.mbits)))⟩, ⟨.int .ullong, rc⟩, ⟨.int .ullong, hc⟩,
      ⟨.int .ullong, some (.u64 (f.sign (n == 1)))⟩,
      ⟨.int .ullong, some (.u64 (f.emask * 2 ^ f.mbits))⟩]⟩) ?_ ?_
    · refine wp_ite hF (e ≥ top - f.mbits) (by vc) (fun h => ?_) (fun h => ?_)
      · have hm' : mantOf m e (top - f.mbits) = m * 2 ^ (e - (top - f.mbits)).toNat := by
          simp only [mantOf, h, ite_true]
        have hml : mantOf m e (top - f.mbits) < 2 ^ 64 := by
          have : 2 ^ (f.mbits + 1) = 2 * 2 ^ f.mbits := by rw [Nat.pow_succ]; omega
          omega
        refine wp_set hF 12 (.u64 (mantOf m e (top - f.mbits))) (by
          vc [← hm', Nat.mod_eq_of_lt hml]; omega) ?_
        exact ⟨none, none, none, by vc⟩
      · have hm' : mantOf m e (top - f.mbits) = rne m (top - f.mbits - e).toNat := by
          simp only [mantOf, h, ite_false]
        rw [hm']
        obtain ⟨d, hd⟩ : ∃ d : Nat, top - f.mbits - e = d := ⟨(top - f.mbits - e).toNat, by omega⟩
        have hd0 : 0 < d := by omega
        rw [hd, Int.toNat_natCast]
        refine wp_let hF 11 (.i32 d) (by vc; omega) ?_
        vc
        refine wp_ite hF (64 < d) (by vc; omega) (fun h => ?_) (fun h => ?_)
        · refine wp_set hF 12 (.u64 (rne m d)) (by vc [rne_big hm h]) ?_
          exact ⟨_, _, _, rfl⟩
        refine wp_ite hF (d = 64) (by vc; omega) (fun h => ?_) (fun h => ?_)
        · refine wp_set hF 12 (.u64 (rne m d)) (by
            subst h; vc [rne_64 hm]; split <;> rfl) ?_
          exact ⟨_, _, _, rfl⟩
        have hd64 : d < 64 := by omega
        have hrl : m % 2 ^ d < 2 ^ d := Nat.mod_lt _ (two_pow_pos d)
        have hma : m &&& 2 ^ d - 1 = m % 2 ^ d := and_mask rfl
        refine wp_let hF 12 (.u64 (m / 2 ^ d)) (by vc; omega) ?_
        vc
        refine wp_let hF 13 (.u64 (m % 2 ^ d)) (by vc [mask64 hd64, hma]; omega) ?_
        vc
        refine wp_let hF 14 (.u64 (2 ^ (d - 1))) (by
          have : ((d : Int) - 1).toNat = d - 1 := by omega
          vc [this, pow_mod64 (show d - 1 < 64 by omega)]; omega) ?_
        vc
        refine wp_ite hF (m % 2 ^ d > 2 ^ (d - 1) ∨ (m % 2 ^ d = 2 ^ (d - 1) ∧ m / 2 ^ d % 2 = 1))
          (by vc; omega) (fun h => ?_) (fun h => ?_)
        · refine wp_op 12 (.u64 (rne m d)) (by
            have : m / 2 ^ d < 2 ^ 63 := by
              apply Nat.div_lt_of_lt_mul
              have : 2 * 2 ^ 63 ≤ 2 ^ d * 2 ^ 63 := Nat.mul_le_mul_right _
                (Nat.pow_le_pow_right (n := 2) (by decide) hd0)
              omega
            vc [rne, h]; omega) ?_
          exact ⟨_, _, _, rfl⟩
        · refine ⟨some (.i32 d), some (.u64 (m % 2 ^ d)), some (.u64 (2 ^ (d - 1))), ?_⟩
          rw [show rne m d = m / 2 ^ d by simp only [rne, h, ite_false]]
    · rintro _ ⟨dc, rc, hc, rfl⟩
      generalize mantOf m e (top - f.mbits) = mant at *
      obtain ⟨t, ht⟩ : ∃ t : Nat, top + f.bias - 1 = t := ⟨(top + f.bias - 1).toNat, by omega⟩
      have hdbl : 2 ^ (f.mbits + 1) = 2 * 2 ^ f.mbits := by rw [Nat.pow_succ]; omega
      have hinf : f.inf (n == 1) = f.sign (n == 1) ||| f.emask * 2 ^ f.mbits := by rw [hor]; rfl
      unfold packOf
      rw [ht, Int.toNat_natCast]
      refine wp_ifret hF (f.emask ≤ t) (.u64 (f.inf (n == 1))) (by vc; omega)
        (fun h => ⟨by vc [hinf], ?_, rfl⟩) (fun h => ?_)
      · have := Nat.mul_le_mul_right (2 ^ f.mbits) h
        rw [ite_eq_left (by omega)]
      have ht' := Nat.mul_le_mul_right (2 ^ f.mbits) (show t + 1 ≤ f.emask by omega)
      rw [Nat.add_mul] at ht'
      refine wp_letop 12 (.u64 (t * 2 ^ f.mbits + mant)) (by
        vc [ht, cast64 (show t < 18446744073709551616 by omega)]; omega) ?_
      vc
      refine wp_ret hF (.u64 (if t * 2 ^ f.mbits + mant ≥ f.emask * 2 ^ f.mbits then f.inf (n == 1)
        else f.sign (n == 1) + (t * 2 ^ f.mbits + mant))) (by
          vc [hinf]
          split
          · rfl
          · rw [sign_or hf.shape hn (by omega)]) ⟨rfl, rfl⟩
  · exact hpre.elim

end safecc.Front.Fp
