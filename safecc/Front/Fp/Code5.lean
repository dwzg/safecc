-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Spec128
import safecc.Front.Fp.Code4

/-!
# Numbers of two words: shifts, digits and products

`shlq`, `shrq`, `lenq` and `mulw` do what `safecc.Front.Fp.Spec128` says.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Ieee

theorem lenq_ok {F : Fns} (hF : F.Sep) (hl : F.p "__safecc_fp_len" = some lenS) :
    POk F Core.lenq lenqS := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  unfold lenqS at hpre
  simp only at hpre
  split at hpre
  · rename_i h l
    refine ⟨by simp [V.flat], by simp [argsOk, Core.lenq, V.hasTy], trivial, trivial, ?_⟩
    have h1 := blen_le hpre.1
    have h2 := blen_le hpre.2
    refine wp_block (by decide) ?_
    vc [Core.lenq]
    refine wp_ret hF _ ⟨?_, rfl, ?_⟩ ⟨?_, rfl⟩
    · vc [hl, lenS]; omega
    · vc [hl, lenS]
    · vc [hl, lenS, lenqS]
      have := blen_words (h := h) hpre.2
      simp only [Nat.reducePow] at this
      rw [this]
      split <;> simp
  · exact hpre.elim

/-- `*p` for a parameter `p` that points to a word of a caller. -/
theorem set_eq {O : List Cell} {i : Nat} {c : Cell} (h : O[i]? = some c) : O.set i c = O := by
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 h
  rw [← he]; exact List.set_getElem_self hl

theorem shlq_ok {F : Fns} (hF : F.Sep) : VOk F Core.shlq shlqS := by
  refine ⟨rfl, by decide, rfl, fun args O hpre => ?_⟩
  unfold shlqS at hpre
  simp only at hpre
  split at hpre
  · rename_i i j n
    obtain ⟨hi, hj, hij, h0, hn, hW⟩ := hpre
    obtain ⟨h, h1, h2, h3⟩ := hi.get
    obtain ⟨l, l1, l2, l3⟩ := hj.get
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    simp only [numAt, h3, l3, Int.toNat_natCast] at hW
    have li := (List.getElem?_eq_some_iff.1 h2).1
    have lj := (List.getElem?_eq_some_iff.1 l2).1
    have gi := (List.getElem?_eq_some_iff.1 h2).2
    have gj := (List.getElem?_eq_some_iff.1 l2).2
    refine ⟨by simp [argsOk, Core.shlq, V.hasTy], rfl, ?_⟩
    simp only [shlqS, numAt, h3, l3, Int.toNat_natCast, setW]
    unfold Core.shlq
    refine wp_block (by decide) ?_
    vc
    have l64 : l < 18446744073709551616 := l1
    refine wp_ite hF (64 ≤ n) (by vc; omega) (fun h => ?_) (fun hlt => ?_)
    · obtain ⟨k, rfl⟩ : ∃ k, n = 64 + k := ⟨n - 64, by omega⟩
      obtain ⟨e1, e2, e3⟩ := shl_words_ge hW
      rw [e2, e3]
      have hk : ((64 : Int) + k - 64).toNat = k := by omega
      refine wp_let hF i (.u64 (l * 2 ^ k)) (by
        vc [li, lj, gj, uCell, hk, Nat.mod_eq_of_lt (show l * 2 ^ k < 18446744073709551616 from e1), gi]
        omega) ?_
      vc [li]
      refine wp_set hF j (.u64 0) (by vc [li, lj, gj, uCell, hij]) ?_
      vc [lj, uCell]
    refine wp_ite hF (0 < n) (by vc; omega) (fun h0 => ?_) (fun h0 => ?_)
    · obtain ⟨e1, e2, e3⟩ := shl_words l1 h0 (by omega) hW
      rw [← e2, ← e3]
      have hk : ((64 : Int) - n).toNat = 64 - n := by omega
      refine wp_let hF i (.u64 (h * 2 ^ n ||| l / 2 ^ (64 - n))) (by
        vc [li, lj, gj, uCell, hk, Nat.mod_eq_of_lt (show h * 2 ^ n < 18446744073709551616 from e1), gi]
        omega) ?_
      vc [li]
      refine wp_set hF j (.u64 (l * 2 ^ n % 2 ^ 64)) (by vc [li, lj, gj, uCell, hij]; omega) ?_
      vc [lj, uCell]
    · obtain rfl : n = 0 := by omega
      simp only [Nat.pow_zero, Nat.mul_one, words_div l1, words_mod l1, wp]
      rw [set_eq h2, set_eq l2]
      simp
  · exact hpre.elim

theorem setW_words {O : List Cell} {i j h l : Nat} (hl : l < 2 ^ 64) :
    setW O i j (h * 2 ^ 64 + l) = (O.set i (uCell h)).set j (uCell l) := by
  unfold setW; rw [words_div hl, words_mod hl]

theorem set_twice2 {O : List Cell} {i j : Nat} (hij : i ≠ j) (a b c d : Cell) :
    (((O.set i a).set j b).set i c).set j d = (O.set i c).set j d := by
  rw [List.set_comm _ _ hij.symm, List.set_set, List.set_set]

/-- The objects of `shrq`. -/
def shrSt (O : List Cell) (i j n st : Nat) : St := ⟨O, [⟨.pointer {} (.int .ullong), some (.ptr i)⟩,
  ⟨.pointer {} (.int .ullong), some (.ptr j)⟩, ⟨.int .int, some (.i32 n)⟩, ⟨.int .int, some (.i32 st)⟩]⟩

/-- After the shift by 64: less than 64 digits are left to shift by. -/
def shrR (W n i j : Nat) (O : List Cell) (S : St) : Prop :=
  ∃ h l k st, S = shrSt ((O.set i (uCell h)).set j (uCell l)) i j k st ∧ h < 2 ^ 64 ∧ l < 2 ^ 64 ∧
    k < 64 ∧ st < 2 ∧ W / 2 ^ n = (h * 2 ^ 64 + l) / 2 ^ k ∧
    (W % 2 ^ n = 0 ↔ st = 0 ∧ (h * 2 ^ 64 + l) % 2 ^ k = 0)

theorem shrq_ok {F : Fns} (hF : F.Sep) : EOk F Core.shrq shrqS := by
  refine ⟨rfl, by decide, fun args O hpre => ?_⟩
  unfold shrqS at hpre
  simp only at hpre
  split at hpre
  · rename_i i j n
    obtain ⟨hi, hj, hij, h0, hn⟩ := hpre
    obtain ⟨h, h1, h2, h3⟩ := hi.get
    obtain ⟨l, l1, l2, l3⟩ := hj.get
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have li := (List.getElem?_eq_some_iff.1 h2).1
    have lj := (List.getElem?_eq_some_iff.1 l2).1
    have gi := (List.getElem?_eq_some_iff.1 h2).2
    have gj := (List.getElem?_eq_some_iff.1 l2).2
    have l64 : l < 18446744073709551616 := l1
    have h64 : h < 18446744073709551616 := h1
    refine ⟨by simp [argsOk, Core.shrq, V.hasTy], trivial, trivial, ?_⟩
    simp only [shrqS, numAt, h3, l3, Int.toNat_natCast]
    have hWl : h * 2 ^ 64 + l < 2 ^ 128 := by omega
    generalize hW : h * 2 ^ 64 + l = W at *
    unfold Core.shrq
    refine wp_block (by decide) ?_
    vc
    refine wp_let hF (O.length + 3) (.i32 0) (by vc) ?_
    vc
    refine wp_iteseq hF (128 ≤ n) (by vc; omega) (fun hge => ?_) (fun hlt => ?_)
    · have hp : 2 ^ 128 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hge
      rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega : W < 2 ^ n)]
      refine wp_assoc ?_
      refine wp_let hF (O.length + 3) (.i32 (if W = 0 then 0 else 1)) (by
        vc [li, lj, gi, gj, uCell]
        have h9 : (h = 0 → ¬ l = 0) ↔ ¬ W = 0 := by omega
        simp only [h9]
        by_cases h8 : W = 0 <;> simp [h8]) ?_
      vc
      refine wp_assoc ?_
      refine wp_let hF i (.u64 0) (by vc [li, gi, uCell]) ?_
      vc [li]
      refine wp_assoc ?_
      refine wp_let hF j (.u64 0) (by vc [li, lj, gj, uCell, hij]) ?_
      vc [lj]
      refine wp_retseq hF (.i32 (if W = 0 then 0 else 1)) (by vc) ⟨rfl, ?_⟩
      simp [setW, uCell]
    refine wp_skipseq ?_
    have hO : O = (O.set i (uCell h)).set j (uCell l) := by rw [set_eq h2, set_eq l2]
    refine wp_seq (shrR W n i j O) ?_ ?_
    · refine wp_ite hF (64 ≤ n) (by vc; omega) (fun h64' => ?_) (fun h64' => ?_)
      · obtain ⟨k, rfl⟩ : ∃ k, n = 64 + k := ⟨n - 64, by omega⟩
        obtain ⟨c1, c2⟩ := shr_cut W k
        refine wp_let hF (O.length + 3) (.i32 ((if l = 0 then 0 else 1 : Nat) : Int)) (by
          vc [li, lj, gi, gj, uCell]; split <;> rfl) ?_
        vc
        refine wp_let hF j (.u64 h) (by vc [li, lj, gi, gj, uCell]) ?_
        vc [lj]
        refine wp_let hF i (.u64 0) (by vc [li, gi, uCell, hij.symm]) ?_
        vc [li]
        refine wp_op (O.length + 2) (.i32 (k : Nat)) (by vc; omega) ?_
        refine ⟨0, h, k, if l = 0 then 0 else 1, ?_, by decide, h1, by omega, by split <;> omega, ?_, ?_⟩
        · vc [uCell]
          rw [List.set_comm _ _ hij]
          rfl
        · rw [c1]; congr 1; omega
        · rw [c2]
          have a1 : W % 2 ^ 64 = l := by omega
          have a2 : W / 2 ^ 64 = 0 * 2 ^ 64 + h := by omega
          rw [a1, a2]
          have : (if l = 0 then 0 else 1) = 0 ↔ l = 0 := by
            by_cases h9 : l = 0
            · simp [h9]
            · rw [ite_eq_right h9]; omega
          rw [this]
      · refine ⟨h, l, n, 0, ?_, h1, l1, by omega, by decide, by rw [hW],
          by rw [hW]; exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩⟩
        rw [← hO]; rfl
    · rintro _ ⟨h', l', n', st, rfl, k1, k2, k3, k4, k5, k6⟩
      rw [k5]
      have hi1 : ((O.set i (uCell h')).set j (uCell l'))[i]? = some (uCell h') := by
        rw [List.getElem?_set_ne hij.symm, List.getElem?_set_self li]
      have hj1 : ((O.set i (uCell h')).set j (uCell l'))[j]? = some (uCell l') :=
        List.getElem?_set_self (by simpa using lj)
      have hso : setW O i j ((h' * 2 ^ 64 + l') / 2 ^ n') =
          setW ((O.set i (uCell h')).set j (uCell l')) i j ((h' * 2 ^ 64 + l') / 2 ^ n') := by
        unfold setW; rw [set_twice2 hij]
      rw [hso]
      have hlen : ((O.set i (uCell h')).set j (uCell l')).length = O.length := by simp
      rw [← hlen] at li lj
      generalize (O.set i (uCell h')).set j (uCell l') = O1 at *
      have gi := (List.getElem?_eq_some_iff.1 hi1).2
      have gj := (List.getElem?_eq_some_iff.1 hj1).2
      have hr : (if W % 2 ^ n = 0 then (0 : Int) else 1) =
          ((st ||| if (h' * 2 ^ 64 + l') % 2 ^ n' = 0 then 0 else 1 : Nat) : Int) := by
        have : st = 0 ∨ st = 1 := by omega
        rcases this with rfl | rfl <;> by_cases h9 : (h' * 2 ^ 64 + l') % 2 ^ n' = 0 <;>
          simp only [k6, h9] <;> rfl
      rw [hr]
      unfold shrSt
      refine wp_seq (fun S => S = ⟨setW O1 i j ((h' * 2 ^ 64 + l') / 2 ^ n'), [⟨.pointer {} (.int .ullong), some (.ptr i)⟩,
        ⟨.pointer {} (.int .ullong), some (.ptr j)⟩, ⟨.int .int, some (.i32 n')⟩,
        ⟨.int .int, some (.i32 ((st ||| if (h' * 2 ^ 64 + l') % 2 ^ n' = 0 then 0 else 1 : Nat) : Int))⟩]⟩) ?_ ?_
      · refine wp_ite hF (0 < n') (by vc; omega) (fun h0 => ?_) (fun h0 => ?_)
        · obtain ⟨e1, e2, e3⟩ := shr_words (h := h') k2 h0 k3
          unfold setW
          rw [← e1, ← e2, e3]
          have hma : l' &&& 2 ^ n' - 1 = l' % 2 ^ n' := and_mask rfl
          have hk : ((64 : Int) - n').toNat = 64 - n' := by omega
          refine wp_letop (O1.length + 3) (.i32 ((st ||| if l' % 2 ^ n' = 0 then 0 else 1 : Nat) : Int)) (by
            vc [li, lj, gi, gj, uCell, mask64 k3, hma]
            refine ⟨by omega, by split <;> decide, ?_⟩
            split <;> simp) ?_
          vc
          refine wp_let hF j (.u64 (l' / 2 ^ n' ||| h' * 2 ^ (64 - n') % 2 ^ 64)) (by
            vc [li, lj, gi, gj, uCell, hk]; omega) ?_
          vc [lj]
          refine wp_set hF i (.u64 (h' / 2 ^ n')) (by vc [li, gi, uCell, hij.symm]; omega) ?_
          vc [li, uCell]
          rw [List.set_comm _ _ hij]
        · obtain rfl : n' = 0 := by omega
          simp only [Nat.pow_zero, Nat.div_one, Nat.mod_one, ite_true, Nat.or_zero]
          rw [setW_words k2, set_eq hi1, set_eq hj1]
          rfl
      · rintro _ rfl
        refine wp_ret hF _ ⟨?_, rfl, ?_⟩ ⟨?_, rfl⟩ <;> vc [setW]
  · exact hpre.elim

theorem mulw_ok {F : Fns} (hF : F.Sep) : EOk F Core.mulw mulwS := by
  refine ⟨rfl, by decide, fun args O hpre => ?_⟩
  unfold mulwS at hpre
  simp only at hpre
  split at hpre
  · rename_i m n i
    obtain ⟨hm, hn, ti⟩ := hpre
    have li := (List.getElem?_eq_some_iff.1 (Option.map_eq_some_iff.1 ti).choose_spec.1).1
    have ti' : O[i].ty = .int .ullong := by
      rw [List.getElem?_eq_getElem li] at ti; exact Option.some.inj ti
    refine ⟨by simp [argsOk, Core.mulw, V.hasTy], trivial, trivial, ?_⟩
    simp only [mulwS]
    unfold Core.mulw
    refine wp_block (by decide) ?_
    vc
    obtain ⟨q0, q1, q2, q3, qm, qh, ql⟩ := mul_parts m n hm hn
    simp only [Nat.reducePow] at q0 q1 q2 q3 qm qh ql
    refine wp_let hF (O.length + 3) (.u64 (m % 4294967296 * (n % 4294967296))) (by
      vc [mask32, Nat.mod_eq_of_lt q0]) ?_
    vc
    refine wp_let hF (O.length + 4) (.u64 (m % 4294967296 * (n / 4294967296))) (by
      vc [mask32, Nat.mod_eq_of_lt q1]) ?_
    vc
    refine wp_let hF (O.length + 5) (.u64 (m / 4294967296 * (n % 4294967296))) (by
      vc [mask32, Nat.mod_eq_of_lt q2]) ?_
    vc
    refine wp_let hF (O.length + 6) (.u64 (m / 4294967296 * (n / 4294967296))) (by
      vc [Nat.mod_eq_of_lt q3]) ?_
    vc
    generalize m % 4294967296 * (n % 4294967296) = p0 at *
    generalize m % 4294967296 * (n / 4294967296) = p1 at *
    generalize m / 4294967296 * (n % 4294967296) = p2 at *
    generalize m / 4294967296 * (n / 4294967296) = p3 at *
    refine wp_let hF (O.length + 7) (.u64 (p0 / 4294967296 + p1 % 4294967296 + p2 % 4294967296)) (by
      vc [mask32]; omega) ?_
    vc
    generalize p0 / 4294967296 + p1 % 4294967296 + p2 % 4294967296 = mid at *
    have hP : m * n < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hm hn
    refine wp_let hF i (.u64 (m * n / 18446744073709551616)) (by
      vc [li, ti']; omega) ?_
    vc [li]
    refine wp_ret hF (.u64 (m * n % 18446744073709551616)) (by
      vc [mask32, or_low (Nat.mod_lt p0 (show 0 < 4294967296 by decide))]; exact ql) ⟨rfl, rfl⟩
  · exact hpre.elim

end safecc.Front.Fp
