-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Code5

/-!
# A `long double` taken apart, and rounded

`unpackq` and `roundq` do what `safecc.Front.Fp.Spec128` says.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Ieee

theorem ldV_words {h l : Nat} (hl : l < 2 ^ 64) : ldV (h * 2 ^ 64 + l) = .agg l h := by
  unfold ldV; rw [words_div hl, words_mod hl]

theorem set3 {O : List Cell} {j k l : Nat} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (a b c a' c' : Cell) :
    ((((O.set j a).set k b).set l c).set j a').set l c' = ((O.set j a').set k b).set l c' := by
  rw [List.set_comm c a' hjl.symm, List.set_comm b a' hjk.symm, List.set_set, List.set_set]

theorem unpackq_ok {F : Fns} (hF : F.Sep) (hlo : F.p "__safecc_fp_lo128" = some loS)
    (hhi : F.p "__safecc_fp_hi128" = some hiS) : EOk F Core.unpackq unpackqS := by
  refine ⟨rfl, by decide, fun args O hpre => ?_⟩
  unfold unpackqS at hpre
  simp only at hpre
  split at hpre
  · rename_i lo hi i j k l
    obtain ⟨h1, h2, ti, tj, tk, tl, hij, hik, hil, hjk, hjl, hkl⟩ := hpre
    have li := (List.getElem?_eq_some_iff.1 (Option.map_eq_some_iff.1 ti).choose_spec.1).1
    have lj := (List.getElem?_eq_some_iff.1 (Option.map_eq_some_iff.1 tj).choose_spec.1).1
    have lk := (List.getElem?_eq_some_iff.1 (Option.map_eq_some_iff.1 tk).choose_spec.1).1
    have ll := (List.getElem?_eq_some_iff.1 (Option.map_eq_some_iff.1 tl).choose_spec.1).1
    have ti' : O[i].ty = .int .uint := by rw [List.getElem?_eq_getElem li] at ti; exact Option.some.inj ti
    have tj' : O[j].ty = .int .ullong := by rw [List.getElem?_eq_getElem lj] at tj; exact Option.some.inj tj
    have tk' : O[k].ty = .int .ullong := by rw [List.getElem?_eq_getElem lk] at tk; exact Option.some.inj tk
    have tl' : O[l].ty = .int .int := by rw [List.getElem?_eq_getElem ll] at tl; exact Option.some.inj tl
    refine ⟨by simp [argsOk, Core.unpackq, V.hasTy], trivial, trivial, ?_⟩
    simp only [unpackqS, ldN]
    obtain ⟨f1, f2, f3, -⟩ := fields128 h1 h2
    -- what each field is, by the class of the exponent
    have hman : manF binary128 (hi * 2 ^ 64 + lo) =
        (if hi / 2 ^ 48 % 32768 = 32767 ∨ hi / 2 ^ 48 % 32768 = 0 then hi % 2 ^ 48
          else hi % 2 ^ 48 + 2 ^ 48) * 2 ^ 64 + lo := by
      unfold manF
      rw [f1, f2, f128.2.2.2.1, f128.1]
      split <;> omega
    have hex : exF binary128 (hi * 2 ^ 64 + lo) = if hi / 2 ^ 48 % 32768 = 32767 ∨ hi / 2 ^ 48 % 32768 = 0
        then -16494 else ((hi / 2 ^ 48 % 32768 : Nat) : Int) - 16495 := by
      unfold exF
      rw [f1, f128.2.2.2.1, f128.1, f128.2.2.1]
      split <;> omega
    have hcls : clsF binary128 (hi * 2 ^ 64 + lo) = if hi / 2 ^ 48 % 32768 = 32767 then
        (if hi % 2 ^ 48 = 0 ∧ lo = 0 then 1 else 2) else 0 := by
      unfold clsF
      rw [f1, f2, f128.2.2.2.1]
      split
      · by_cases h : hi % 2 ^ 48 = 0 ∧ lo = 0
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
      · rfl
    rw [hman, words_div h1, words_mod h1, hex, hcls, f3]
    unfold Core.unpackq
    refine wp_block (by decide) ?_
    vc
    refine wp_let hF (O.length + 5) (.u64 lo) (by vc [hlo, loS, ldTy]; exact ⟨h1, h2⟩) ?_
    vc
    refine wp_let hF (O.length + 6) (.u64 hi) (by vc [hhi, hiS, ldTy]; exact ⟨h1, h2⟩) ?_
    vc
    refine wp_let hF (O.length + 7) (.u64 (hi % 2 ^ 48)) (by
      vc; exact and_mask (n := 48) (by decide)) ?_
    vc
    have hx : hi / 2 ^ 48 &&& 32767 = hi / 2 ^ 48 % 32768 := and_mask (n := 15) (by decide)
    simp only [Nat.reducePow] at hx
    refine wp_let hF (O.length + 8) (.i32 ((hi / 2 ^ 48 % 32768 : Nat) : Int)) (by vc [hx]; omega) ?_
    vc
    refine wp_let hF i (.u32 (hi / 2 ^ 63)) (by vc [li, ti']; omega) ?_
    vc [li]
    refine wp_let hF j (.u64 (hi % 2 ^ 48)) (by vc [li, lj, tj', hij]) ?_
    vc [lj]
    refine wp_let hF k (.u64 lo) (by vc [li, lk, tk', hik, hjk]) ?_
    vc [lk]
    refine wp_let hF l (.i32 (-16494)) (by vc [ll, tl', hil, hjl, hkl]) ?_
    vc [ll]
    generalize hE : hi / 281474976710656 % 32768 = ex at *
    have hfr : hi % 281474976710656 < 2 ^ 48 := Nat.mod_lt _ (by decide)
    generalize hi % 281474976710656 = fr at *
    refine wp_ifret hF (ex = 32767) (.i32 (if fr = 0 ∧ lo = 0 then 1 else 2)) (by vc; omega)
      (fun h => ⟨?_, ?_, ?_⟩) (fun h => ?_)
    · vc
      by_cases h8 : fr = 0 <;> by_cases h9 : lo = 0 <;> simp [h8, h9]
    · rw [ite_eq_left h]; split <;> rfl
    · simp [h, uCell]
    rw [ite_eq_right h]
    refine wp_iteseq hF (ex ≠ 0) (by vc) (fun h0 => ?_) (fun h0 => ?_)
    · refine wp_assoc ?_
      refine wp_let hF j (.u64 (fr + 281474976710656)) (by
        vc [lj, hij, hjk, hjl, tj', Ne.symm hjk, Ne.symm hjl, or_disj (n := 48) hfr]) ?_
      vc [lj]
      refine wp_let hF l (.i32 ((ex : Int) - 16495)) (by
        vc [ll, tl', hil, hjl, hkl]; omega) ?_
      vc [ll]
      refine wp_ret hF (.i32 0) (by vc) ⟨rfl, ?_⟩
      simp only [h, h0, or_self, ite_false, uCell]
      rw [set3 hjk hjl hkl]
    · refine wp_skipseq ?_
      refine wp_ret hF (.i32 0) (by vc) ⟨rfl, ?_⟩
      have h0 : ex = 0 := by omega
      simp [h0, uCell]
  · exact hpre.elim

/-! ## Calls of the shifts -/

section

variable {F : Fns} {E : Names} {L : List Cell} {Q : End → St → Prop} {g : Ident} {args : List Expr} {t' : CType}

/-- The number `W` is in the objects `i` and `j`. -/
def Num (L : List Cell) (i j W : Nat) : Prop := isWord L i ∧ isWord L j ∧ i ≠ j ∧ numAt L i j = W

theorem word_lo (X : Nat) : X % 18446744073709551616 < 18446744073709551616 := Nat.mod_lt _ (by decide)
theorem word_hi {X : Nat} (h : X < 2 ^ 128) : X / 18446744073709551616 < 18446744073709551616 := by
  apply Nat.div_lt_of_lt_mul; exact h

theorem num_words {i j h l W : Nat} (h1 : h < 18446744073709551616) (h2 : l < 18446744073709551616)
    (h3 : i ≠ j) (h4 : L[i]? = some (uCell h)) (h5 : L[j]? = some (uCell l))
    (h6 : h * 18446744073709551616 + l = W) : Num L i j W := by
  refine ⟨?_, ?_, h3, ?_⟩
  · unfold isWord; rw [h4]; exact h1
  · unfold isWord; rw [h5]; exact h2
  · unfold numAt wordAt; rw [h4, h5]; simp only [uCell, Nat.reducePow]; exact h6

theorem shrq_spec {i j n W : Nat} (h : Num L i j W) (hn : n < 2147483648) :
    shrqS.pre [.ptr i, .ptr j, .i32 (n : Nat)] (St.H ⟨[], L⟩) ∧
    shrqS.out [.ptr i, .ptr j, .i32 (n : Nat)] (St.H ⟨[], L⟩) =
      (.i32 (if W % 2 ^ n = 0 then 0 else 1), [] ++ setW L i j (W / 2 ^ n)) := by
  obtain ⟨h1, h2, h3, rfl⟩ := h
  exact ⟨⟨h1, h2, h3, by omega, by omega⟩, rfl⟩

theorem shlq_spec {i j n W : Nat} (h : Num L i j W) (hn : n < 128) (hW : W * 2 ^ n < 2 ^ 128) :
    shlqS.pre [.ptr i, .ptr j, .i32 (n : Nat)] (St.H ⟨[], L⟩) ∧
    shlqS.out [.ptr i, .ptr j, .i32 (n : Nat)] (St.H ⟨[], L⟩) = (.void, [] ++ setW L i j (W * 2 ^ n)) := by
  obtain ⟨h1, h2, h3, rfl⟩ := h
  exact ⟨⟨h1, h2, h3, by omega, by omega, hW⟩, rfl⟩

/-- `shlq(&i, &j, n);` -/
theorem wp_shl (i j n W : Nat) (hs : F.e g = some shlqS)
    (h : shlqS.ty = t' ∧ oks F E ⟨[], L⟩ args ∧ evs F E ⟨[], L⟩ args = [.ptr i, .ptr j, .i32 (n : Nat)])
    (hN : Num L i j W) (hn : n < 128) (hW : W * 2 ^ n < 2 ^ 128) (k : Q .norm ⟨[], setW L i j (W * 2 ^ n)⟩) :
    wp F (.expr (.call t' (.funcAddr g) args)) E ⟨[], L⟩ Q :=
  wp_docall shlqS _ .void [] _ hs h (shlq_spec hN hn hW).1 (shlq_spec hN hn hW).2 rfl k

theorem wp_shlseq (i j n W : Nat) {b : Stmt} (hs : F.e g = some shlqS)
    (h : shlqS.ty = t' ∧ oks F E ⟨[], L⟩ args ∧ evs F E ⟨[], L⟩ args = [.ptr i, .ptr j, .i32 (n : Nat)])
    (hN : Num L i j W) (hn : n < 128) (hW : W * 2 ^ n < 2 ^ 128)
    (k : wp F b E ⟨[], setW L i j (W * 2 ^ n)⟩ Q) :
    wp F (.seq (.expr (.call t' (.funcAddr g) args)) b) E ⟨[], L⟩ Q :=
  wp_docallseq shlqS _ .void [] _ hs h (shlq_spec hN hn hW).1 (shlq_spec hN hn hW).2 rfl k

/-- `shrq(&i, &j, n);` -/
theorem wp_shr (i j n W : Nat) (hs : F.e g = some shrqS)
    (h : shrqS.ty = t' ∧ oks F E ⟨[], L⟩ args ∧ evs F E ⟨[], L⟩ args = [.ptr i, .ptr j, .i32 (n : Nat)])
    (hN : Num L i j W) (hn : n < 2147483648) (k : Q .norm ⟨[], setW L i j (W / 2 ^ n)⟩) :
    wp F (.expr (.call t' (.funcAddr g) args)) E ⟨[], L⟩ Q :=
  wp_docall shrqS _ _ [] _ hs h (shrq_spec hN hn).1 (shrq_spec hN hn).2 rfl k

theorem wp_shrseq (i j n W : Nat) {b : Stmt} (hs : F.e g = some shrqS)
    (h : shrqS.ty = t' ∧ oks F E ⟨[], L⟩ args ∧ evs F E ⟨[], L⟩ args = [.ptr i, .ptr j, .i32 (n : Nat)])
    (hN : Num L i j W) (hn : n < 2147483648) (k : wp F b E ⟨[], setW L i j (W / 2 ^ n)⟩ Q) :
    wp F (.seq (.expr (.call t' (.funcAddr g) args)) b) E ⟨[], L⟩ Q :=
  wp_docallseq shrqS _ _ [] _ hs h (shrq_spec hN hn).1 (shrq_spec hN hn).2 rfl k

/-- `x = shrq(&i, &j, n);` -/
theorem wp_shrlet (x i j n W : Nat) {l : Expr} {b : Stmt} (hs : F.e g = some shrqS)
    (h : lvI E ⟨[], L⟩ l = some x ∧ shrqS.ty = t' ∧ oks F E ⟨[], L⟩ args ∧
      evs F E ⟨[], L⟩ args = [.ptr i, .ptr j, .i32 (n : Nat)])
    (hN : Num L i j W) (hn : n < 2147483648)
    (hv : okSet ⟨[], setW L i j (W / 2 ^ n)⟩ x (.int .int) (.i32 (if W % 2 ^ n = 0 then 0 else 1)))
    (k : wp F b E (St.set ⟨[], setW L i j (W / 2 ^ n)⟩ x
      ⟨.int .int, some (.i32 (if W % 2 ^ n = 0 then 0 else 1))⟩) Q) :
    wp F (.seq (.expr (.assign (.int .int) l (.call t' (.funcAddr g) args))) b) E ⟨[], L⟩ Q :=
  wp_letcall shrqS x _ _ [] _ hs h (shrq_spec hN hn).1 (shrq_spec hN hn).2 rfl hv k

theorem bit_truth {p : Prop} [Decidable p] : (V.i32 (if p then 0 else 1)).num ∧
    ((V.i32 (if p then 0 else 1)).truth ↔ ¬ p) := by
  refine ⟨trivial, ?_⟩
  show (if p then (0 : Int) else 1) ≠ 0 ↔ ¬ p
  split <;> simp_all

/-- `if (shrq(&i, &j, n))` and what follows. -/
theorem wp_shrif (i j n W : Nat) {a a' b : Stmt} (hs : F.e g = some shrqS)
    (h : shrqS.ty = t' ∧ oks F E ⟨[], L⟩ args ∧ evs F E ⟨[], L⟩ args = [.ptr i, .ptr j, .i32 (n : Nat)])
    (hN : Num L i j W) (hn : n < 2147483648)
    (h1 : W % 2 ^ n ≠ 0 → wp F (.seq a b) E ⟨[], setW L i j (W / 2 ^ n)⟩ Q)
    (h2 : W % 2 ^ n = 0 → wp F (.seq a' b) E ⟨[], setW L i j (W / 2 ^ n)⟩ Q) :
    wp F (.seq (.ite (.call t' (.funcAddr g) args) a a') b) E ⟨[], L⟩ Q :=
  wp_ifcall shrqS _ _ [] _ (W % 2 ^ n ≠ 0) hs h (shrq_spec hN hn).1 (shrq_spec hN hn).2 rfl bit_truth h1
    fun h => h2 (by omega)

/-- `if (c && shrq(&i, &j, n))` and what follows. -/
theorem wp_shrand (i j n W : Nat) (pc : Prop) {c : Expr} {a a' b : Stmt} (hs : F.e g = some shrqS)
    (hc : ok F E ⟨[], L⟩ c ∧ (ev F E ⟨[], L⟩ c).num ∧ ((ev F E ⟨[], L⟩ c).truth ↔ pc))
    (h : pc → (shrqS.ty = t' ∧ oks F E ⟨[], L⟩ args ∧
      evs F E ⟨[], L⟩ args = [.ptr i, .ptr j, .i32 (n : Nat)]) ∧ Num L i j W ∧ n < 2147483648)
    (h1 : pc → W % 2 ^ n ≠ 0 → wp F (.seq a b) E ⟨[], setW L i j (W / 2 ^ n)⟩ Q)
    (h2 : pc → W % 2 ^ n = 0 → wp F (.seq a' b) E ⟨[], setW L i j (W / 2 ^ n)⟩ Q)
    (h3 : ¬ pc → wp F (.seq a' b) E ⟨[], L⟩ Q) :
    wp F (.seq (.ite (.logAnd c (.call t' (.funcAddr g) args)) a a') b) E ⟨[], L⟩ Q :=
  wp_ifand shrqS pc _ _ [] _ (W % 2 ^ n ≠ 0) hs hc (fun hp => by
      obtain ⟨e1, e2, e3⟩ := h hp
      exact ⟨e1, (shrq_spec e2 e3).1, (shrq_spec e2 e3).2, rfl, bit_truth⟩)
    h1 (fun hp h => h2 hp (by omega)) h3

end

/-! ## `roundq` -/

/-- The sign and a number below `2^63` do not overlap in a word. -/
theorem sign_word {n x : Nat} (hx : x < 2 ^ 63) : n * 2 ^ 63 ||| x = n * 2 ^ 63 + x := by
  rw [Nat.mul_comm]; exact (Nat.two_pow_add_eq_or_of_lt hx n).symm

/-- The objects of `roundq` after its operand is rounded. -/
def rqSt (n : Nat) (e lead top q : Int) (st g : Option V) (M : Nat) : St :=
  ⟨[], [⟨.int .uint, some (.u32 n)⟩, uCell (M / 2 ^ 64), uCell (M % 2 ^ 64), ⟨.int .int, some (.i32 e)⟩,
    ⟨.int .int, some (.i32 lead)⟩, ⟨.int .int, some (.i32 top)⟩, ⟨.int .int, some (.i32 q)⟩, ⟨.int .int, st⟩,
    ⟨.int .int, g⟩, uCell (n * 2 ^ 63), uCell (32767 * 2 ^ 48)]⟩

/-- The digits that are kept are in the two words. -/
def rqR (n : Nat) (e lead top q : Int) (M : Nat) (S : St) : Prop :=
  ∃ st g, S = rqSt n e lead top q st g M

set_option maxRecDepth 4000 in
theorem roundq_ok {F : Fns} (hF : F.Sep) (hmk : F.p "__safecc_fp_mk128" = some mkS)
    (hlen : F.p "__safecc_fp_lenq" = some lenqS) (hshl : F.e "__safecc_fp_shlq" = some shlqS)
    (hshr : F.e "__safecc_fp_shrq" = some shrqS) : POk F Core.roundq roundqS := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  unfold roundqS at hpre
  simp only at hpre
  split at hpre
  · rename_i n h l e
    obtain ⟨hn, h1, h2, e1, e2⟩ := hpre
    simp only [roundqS]
    refine ⟨by simp [V.flat], by simp [argsOk, Core.roundq, V.hasTy], trivial, trivial, ?_⟩
    have hW0 : (h = 0 ∧ l = 0) ↔ h * 2 ^ 64 + l = 0 := by omega
    have hWl : h * 2 ^ 64 + l < 2 ^ 128 := by omega
    generalize hW : h * 2 ^ 64 + l = W at *
    unfold Core.roundq
    refine wp_block (by decide) ?_
    vc
    refine wp_uninit 4 (by vc) ?_
    refine wp_uninit 5 (by vc) ?_
    refine wp_uninit 6 (by vc) ?_
    refine wp_uninit 7 (by vc) ?_
    refine wp_uninit 8 (by vc) ?_
    vc
    refine wp_let hF 9 (.u64 (n * 2 ^ 63)) (by vc; omega) ?_
    vc
    refine wp_let hF 10 (.u64 (32767 * 2 ^ 48)) (by vc) ?_
    vc
    refine wp_ifret hF (W = 0) (.agg 0 (n * 2 ^ 63)) (by vc; omega) (fun h0 => ⟨?_, ?_, rfl⟩) (fun h0 => ?_)
    · vc [hmk, mkS, ldTy]; omega
    · rw [h0, round_zero]
      show _ = End.ret (ldV (binary128.sign (n == 1)))
      rw [sign128 hn, ldV, Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide)]
    have hbl : blen W = W.log2 + 1 := blen_ne h0
    have hl128 : W.log2 < 128 := (Nat.log2_lt h0).2 hWl
    have hlq : blen (h * 18446744073709551616 + l) = W.log2 + 1 := by rw [← hbl, ← hW]
    refine wp_let hF 4 (.i32 (e + W.log2)) (by vc [hlen, lenqS, hlq]; omega) ?_
    vc
    have hem := f128.2.2.2.2.1
    refine wp_let hF 5 (.i32 (topOf binary128 W e)) (by vc [topOf, hem]; omega) ?_
    have ht1 : e + W.log2 ≤ topOf binary128 W e := by unfold topOf; omega
    have ht2 : -16382 ≤ topOf binary128 W e := by unfold topOf; rw [hem]; omega
    have ht3 : topOf binary128 W e ≤ 100128 := by unfold topOf; rw [hem]; omega
    have hman := mant_le binary128 h0 e
    rw [round_eq binary128 _ h0]
    have hmb : (binary128.mbits : Int) = 112 := by rw [f128.1]; rfl
    rw [hmb, f128.1] at hman
    rw [hmb]
    generalize topOf binary128 W e = top at *
    vc
    refine wp_let hF 6 (.i32 (top - 112)) (by vc; omega) ?_
    vc
    refine wp_seq (rqR n e (e + W.log2) top (top - 112) (mantOf W e (top - 112))) ?_ ?_
    · refine wp_ite hF (e ≥ top - 112) (by vc) (fun hge => ?_) (fun hge => ?_)
      · obtain ⟨k, hk⟩ : ∃ k : Nat, e - (top - 112) = k := ⟨(e - (top - 112)).toNat, by omega⟩
        have hm' : mantOf W e (top - 112) = W * 2 ^ k := by
          simp only [mantOf, hge, ite_true, hk, Int.toNat_natCast]
        rw [hm'] at hman ⊢
        refine wp_shl 1 2 k W hshl (by vc [shlqS]; omega) ?_ (by omega) (by omega) ?_
        · exact ⟨h1, h2, by decide, hW⟩
        · exact ⟨none, none, rfl⟩
      · obtain ⟨d, hd⟩ : ∃ d : Nat, top - 112 - e = d := ⟨(top - 112 - e).toNat, by omega⟩
        have hm' : mantOf W e (top - 112) = rne W d := by
          simp only [mantOf, hge, ite_false, hd, Int.toNat_natCast]
        rw [hm'] at hman ⊢
        have hd0 : 0 < d := by omega
        have hdd : (top - 112 - e - 1) = ((d - 1 : Nat) : Int) := by omega
        rw [rne_words hd0] at hman ⊢
        have hx : W / 2 ^ (d - 1) < 2 ^ 128 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) hWl
        refine wp_shrlet 7 1 2 (d - 1) W hshr (by vc [shrqS, hdd]; omega) ⟨h1, h2, by decide, hW⟩ (by omega)
          (by vc [setW]) ?_
        generalize W / 2 ^ (d - 1) = X at *
        generalize W % 2 ^ (d - 1) = Y at *
        generalize hM : (X / 2 + if X % 2 = 1 ∧ (Y ≠ 0 ∨ X / 2 % 2 = 1) then 1 else 0) = M at *
        have a1 := words X
        simp only [Nat.reducePow] at a1
        have a2 : X % 18446744073709551616 % 2 = X % 2 := by omega
        vc [setW, uCell]
        refine wp_let hF 8 (.i32 ((X % 2 : Nat) : Int)) (by vc [a2]; omega) ?_
        vc
        refine wp_shrseq 1 2 1 X hshr (by vc [shrqS])
          (num_words (word_hi hx) (word_lo X) (by decide) rfl rfl a1) (by decide) ?_
        have a3 : X / 2 % 18446744073709551616 % 2 = X / 2 % 2 := by omega
        vc [setW, uCell]
        refine wp_ite hF (X % 2 = 1 ∧ (Y ≠ 0 ∨ X / 2 % 2 = 1)) (by vc [a3]; omega) (fun hc => ?_) (fun hc => ?_)
        · rw [ite_eq_left hc] at hM
          subst hM
          refine wp_letop 2 (.u64 ((X / 2 + 1) % 2 ^ 64)) (by vc) ?_
          vc
          refine wp_ite hF ((X / 2 + 1) % 2 ^ 64 = 0) (by vc) (fun hz => ?_) (fun hz => ?_)
          · refine wp_op 1 (.u64 ((X / 2 + 1) / 2 ^ 64)) (by vc; omega) ?_
            exact ⟨_, _, rfl⟩
          · refine ⟨some (.i32 (if Y = 0 then 0 else 1)), some (.i32 ((X % 2 : Nat) : Int)), ?_⟩
            have : X / 2 / 18446744073709551616 = (X / 2 + 1) / 18446744073709551616 := by omega
            rw [this]; rfl
        · rw [ite_eq_right hc, Nat.add_zero] at hM
          subst hM
          exact ⟨_, _, rfl⟩
    · rintro _ ⟨st, g, rfl⟩
      generalize mantOf W e (top - 112) = M at *
      obtain ⟨t, ht⟩ : ∃ t : Nat, top + 16382 = t := ⟨(top + 16382).toNat, by omega⟩
      unfold packOf
      rw [f128.2.2.1, f128.2.2.2.1, f128.1, show top + (16383 : Nat) - 1 = t by omega, Int.toNat_natCast,
        inf128 hn, sign128 hn]
      have hsw : n * 9223372036854775808 ||| 9223090561878065152 = n * 2 ^ 63 + 32767 * 2 ^ 48 :=
        sign_word (by decide)
      refine wp_ifret hF (32767 ≤ t) (.agg 0 (n * 2 ^ 63 + 32767 * 2 ^ 48)) (by vc [rqSt, uCell]; omega)
        (fun h => ⟨?_, ?_, rfl⟩) (fun h => ?_)
      · vc [rqSt, uCell, hmk, mkS, ldTy, hsw]; omega
      · rw [ite_eq_left (Nat.le_add_right_of_le (Nat.mul_le_mul_right (2 ^ 112) h)), ldV, Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide)]
      vc [rqSt, uCell]
      refine wp_letop 1 (.u64 (t * 2 ^ 48 + M / 2 ^ 64)) (by vc [ht]; omega) ?_
      vc
      refine wp_ret hF (ldV (if t * 2 ^ 112 + M ≥ 32767 * 2 ^ 112 then (n * 2 ^ 63 + 32767 * 2 ^ 48) * 2 ^ 64
        else n * 2 ^ 63 * 2 ^ 64 + (t * 2 ^ 112 + M))) ⟨?_, ?_, trivial⟩ ⟨rfl, rfl⟩
      · vc [hmk, mkS, ldTy, hsw]
        refine ⟨fun _ => by omega, fun h => ?_⟩
        have := sign_word (n := n) (x := t * 2 ^ 48 + M / 2 ^ 64) (by omega)
        simp only [Nat.reducePow] at this
        rw [this]
        omega
      · vc [hmk, mkS, hsw]
        have hge := @enc_ge 32767 t M
        by_cases hc : 9223090561878065152 ≤ t * 281474976710656 + M / 18446744073709551616
        · rw [ite_eq_left hc, ite_eq_left (hge.2 hc), ldV, Nat.mul_mod_left,
            Nat.mul_div_cancel _ (by decide)]
        · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hge.1 h))]
          obtain ⟨w1, w2⟩ := enc_words n t M
          have := sign_word (n := n) (x := t * 2 ^ 48 + M / 2 ^ 64) (by omega)
          simp only [Nat.reducePow] at this
          rw [this, ldV, w1, w2]
  · exact hpre.elim

end safecc.Front.Fp
