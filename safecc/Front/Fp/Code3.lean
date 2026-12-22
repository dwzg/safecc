-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Code2

/-!
# Addition

`add` does what `safecc.Front.Fp.Spec` says.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Ieee

/-- The objects of `add` after the operands are taken apart. -/
def addSt (f : Format) (a b s t : Nat) (w : Option V) (m n : Nat) (x : Option V) (e k : Int)
    (d : Option V) (ca cb : Nat) : St := ⟨[], [⟨.int .ullong, some (.u64 a)⟩, ⟨.int .ullong, some (.u64 b)⟩,
  ⟨.int .int, some (.i32 f.mbits)⟩, ⟨.int .int, some (.i32 f.ebits)⟩, ⟨.int .uint, some (.u32 s)⟩,
  ⟨.int .uint, some (.u32 t)⟩, ⟨.int .uint, w⟩, ⟨.int .ullong, some (.u64 m)⟩, ⟨.int .ullong, some (.u64 n)⟩,
  ⟨.int .ullong, x⟩, ⟨.int .int, some (.i32 e)⟩, ⟨.int .int, some (.i32 k)⟩, ⟨.int .int, d⟩,
  ⟨.int .ullong, some (.u64 (f.emask * 2 ^ f.mbits))⟩, ⟨.int .ullong, some (.u64 f.nan)⟩,
  ⟨.int .int, some (.i32 ca)⟩, ⟨.int .int, some (.i32 cb)⟩]⟩

theorem beq_one {s t : Nat} (hs : s < 2) (ht : t < 2) : (s == 1) = (t == 1) ↔ s = t := by
  have h1 : s = 0 ∨ s = 1 := by omega
  have h2 : t = 0 ∨ t = 1 := by omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide

theorem add_ok {F : Fns} (hF : F.Sep) (hu : F.e "__safecc_fp_unpack" = some unpackS)
    (hr : F.p "__safecc_fp_round" = some roundS) :
    POk F Core.add addS := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  unfold addS binS at hpre
  simp only at hpre
  split at hpre
  · rename_i a b mb eb
    obtain ⟨⟨f, hf, rfl, rfl⟩, ha, hb⟩ := hpre
    simp only [addS, binS, fmt_eq] at ha hb ⊢
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hf.lits
    rw [add_cases hf.shape ha hb]
    have hsa := signF_lt f a
    have hsb := signF_lt f b
    obtain ⟨m2, m52, e2, e11, -, b1, b2, he, -, -, -, hs⟩ := hf.fits
    refine ⟨by simp [V.flat], by simp [argsOk, Core.add, V.hasTy], by simp [V.hasTy, Core.add], trivial, ?_⟩
    unfold Core.add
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
    refine wp_letcall unpackS 15 [.u64 a, .i32 f.mbits, .i32 f.ebits, .ptr 4, .ptr 7, .ptr 10]
      (.i32 (clsF f a)) [] _ hu (by vc [unpackS]) (by simp [unpackS, St.H, g1, fmt_eq, ha]) rfl rfl
      (by vc) ?_
    simp only [fmt_eq]
    vc
    refine wp_letcall unpackS 16 [.u64 b, .i32 f.mbits, .i32 f.ebits, .ptr 5, .ptr 8, .ptr 11]
      (.i32 (clsF f b)) [] _ hu (by vc [unpackS]) (by simp [unpackS, St.H, g1, fmt_eq, hb]) rfl rfl
      (by vc) ?_
    simp only [fmt_eq]
    vc
    refine wp_ifret hF (clsF f a = 2 ∨ clsF f b = 2) (.u64 f.nan) (by vc; omega)
      (fun h => ⟨by vc, by rw [ite_eq_left h], rfl⟩) (fun h => ?_)
    rw [ite_eq_right h]
    refine wp_ifret hF (clsF f a = 1) (.u64 (if clsF f b = 1 ∧ signF f a ≠ signF f b then f.nan else a))
      (by vc; omega) (fun h => ⟨?_, by rw [ite_eq_left h], rfl⟩) (fun h => ?_)
    · vc
      congr 1; simp only [eq_iff_iff]; omega
    rw [ite_eq_right h]
    refine wp_ifret hF (clsF f b = 1) (.u64 b)
      (by vc; omega) (fun h => ⟨by vc, by rw [ite_eq_left h], rfl⟩) (fun h => ?_)
    rw [ite_eq_right h]
    have xa := exF_bounds hf.shape a
    have xb := exF_bounds hf.shape b
    have ma := manF_lt (f := f) a
    have mb := manF_lt (f := f) b
    have na := @manF_norm f a
    have nb := @manF_norm f b
    generalize hR : addFin f (signF f a == 1) (manF f a) (exF f a) (signF f b == 1) (manF f b) (exF f b) = R
    -- the operand with the greater exponent comes first
    refine wp_seq (fun S' => ∃ s t w m n x e k d, S' = addSt f a b s t w m n x e k d (clsF f a) (clsF f b) ∧
      k ≤ e ∧ s < 2 ∧ t < 2 ∧ m < 2 ^ (f.mbits + 1) ∧ n < 2 ^ (f.mbits + 1) ∧ (e ≠ k → 2 ^ f.mbits ≤ m) ∧
      -1100 ≤ k ∧ e ≤ 1100 ∧ addFin f (s == 1) m e (t == 1) n k = R) ?_ ?_
    · refine wp_ite hF (exF f a < exF f b) (by vc) (fun h => ?_) (fun h => ?_)
      · refine wp_let hF 9 (.u64 (manF f a)) (by vc) ?_
        vc
        refine wp_let hF 7 (.u64 (manF f b)) (by vc) ?_
        vc
        refine wp_let hF 8 (.u64 (manF f a)) (by vc) ?_
        vc
        refine wp_let hF 12 (.i32 (exF f a)) (by vc) ?_
        vc
        refine wp_let hF 10 (.i32 (exF f b)) (by vc) ?_
        vc
        refine wp_let hF 11 (.i32 (exF f a)) (by vc) ?_
        vc
        refine wp_let hF 6 (.u32 (signF f a)) (by vc) ?_
        vc
        refine wp_let hF 4 (.u32 (signF f b)) (by vc) ?_
        vc
        refine wp_set hF 5 (.u32 (signF f a)) (by vc) ?_
        exact ⟨signF f b, signF f a, _, manF f b, manF f a, _, exF f b, exF f a,
          ⟨_, rfl⟩, by omega, hsb, hsa, mb, ma,
          fun _ => nb (by omega), by omega, by omega, by rw [addFin_comm]; exact hR⟩
      · exact ⟨_, _, _, _, _, _, _, _, _, rfl, by omega, hsa, hsb, ma, mb,
          fun _ => na (by omega), by omega, by omega, hR⟩
    · rintro _ ⟨s, t, w, m, n, x, e, k, d', rfl, hke, hs, ht, hm, hn, hnm, hk, hel, rfl⟩
      obtain ⟨d, hd⟩ : ∃ d : Nat, e - k = d := ⟨(e - k).toNat, by omega⟩
      rw [addR_eq f _ _ hd hn (fun h => hnm (by omega))]
      have hm53 : m < 2 ^ 53 := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
      have hn53 : n < 2 ^ 53 := Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega))
      clear ma mb na nb xa xb hm hn
      refine wp_letop 7 (.u64 (m * 8)) (by vc [addSt]; omega) ?_
      vc [addSt]
      refine wp_letop 8 (.u64 (n * 8)) (by vc; omega) ?_
      vc
      refine wp_letop 10 (.i32 (e - 3)) (by vc; omega) ?_
      vc
      refine wp_let hF 12 (.i32 d) (by vc; omega) ?_
      vc
      have hj : jam (n * 8) d ≤ n * 8 + 1 := by
        have := Nat.div_le_self (n * 8) (2 ^ d)
        unfold jam; split <;> omega
      refine wp_seq (fun S' => S' = addSt f a b s t w (m * 8) (jam (n * 8) d) x (e - 3) k (some (.i32 d))
        (clsF f a) (clsF f b)) ?_ ?_
      · refine wp_ite hF (64 ≤ d) (by vc; omega) (fun h => ?_) (fun h => ?_)
        · have h64 : n * 8 < 2 ^ d :=
            Nat.lt_of_lt_of_le (by omega : n * 8 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) h)
          refine wp_set hF 8 (.u64 (jam (n * 8) d)) (by
            vc [jam, Nat.div_eq_of_lt h64, Nat.mod_eq_of_lt h64]
            split <;> rfl) ?_
          rfl
        refine wp_ite hF (0 < d) (by vc; omega) (fun h' => ?_) (fun h' => ?_)
        · have hma : n * 8 &&& 2 ^ d - 1 = n * 8 % 2 ^ d := and_mask rfl
          refine wp_set hF 8 (.u64 (jam (n * 8) d)) (by
            vc [mask64 (show d < 64 by omega), hma, ← jam_or]
            refine ⟨by omega, ?_⟩
            by_cases h0 : n * 8 % 2 ^ d = 0 <;> simp [h0]) ?_
          rfl
        · have : d = 0 := by omega
          subst this
          vc [addSt, jam_zero, wp]
      · rintro _ rfl
        unfold addR
        simp only [beq_one hs ht]
        generalize jam (n * 8) d = j at *
        vc [addSt]
        have ej : wsub 18446744073709551616 (m * 8) j = m * 8 - j ∨ m * 8 < j := by
          by_cases h : m * 8 < j
          · exact .inr h
          · exact .inl (wsub_le (by omega) (by omega))
        have ej' : wsub 18446744073709551616 j (m * 8) = j - m * 8 ∨ j < m * 8 := by
          by_cases h : j < m * 8
          · exact .inr h
          · exact .inl (wsub_le (by omega) (by omega))
        refine wp_ifret hF (s = t) (.u64 (Ieee.round f (s == 1) (m * 8 + j) (e - 3))) (by vc) (fun h => ⟨?_, ?_, rfl⟩)
          (fun h => ?_)
        · vc [hr, roundS, g1, fmt_eq, Nat.mod_eq_of_lt (show m * 8 + j < 18446744073709551616 by omega)]
          omega
        · simp only [h, ite_true]
        refine wp_ifret hF (j < m * 8) (.u64 (Ieee.round f (s == 1) (m * 8 - j) (e - 3))) (by vc) (fun h1 => ⟨?_, ?_, rfl⟩)
          (fun h1 => ?_)
        · rcases ej with ej | ej
          · vc [hr, roundS, g1, fmt_eq, ej]; omega
          · omega
        · simp only [h, h1, ite_true, ite_false]
        refine wp_ifret hF (m * 8 < j) (.u64 (Ieee.round f (t == 1) (j - m * 8) (e - 3))) (by vc) (fun h2 => ⟨?_, ?_, rfl⟩)
          (fun h2 => ?_)
        · rcases ej' with ej | ej
          · vc [hr, roundS, g1, fmt_eq, ej]; omega
          · omega
        · simp only [h, h1, h2, ite_true, ite_false]
        refine wp_ret hF (.u64 0) (by vc) ⟨?_, rfl⟩
        simp only [h, h1, h2, ite_false]
  · exact hpre.elim

end safecc.Front.Fp
