-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Correct
import safecc.Front.Wide.Trans

/-!
# The functions against the operators of the core language

What the specifications of `safecc.Front.Wide.Spec` have to do with the
operators on `long long` and `unsigned long long` (`DataModel.arith` and
the others): where an operator is defined, the function gives the two
words of its result (`arith_spec`, `cmp_spec`, `un_spec`).
-/

namespace safecc.Front.Wide

open safecc.C

/-- The two kinds of 64 bits on RV32. -/
theorem wide_iff {k : IntKind} : wide .ilp32 k = true ↔ k = .llong ∨ k = .ullong := by
  cases k <;> simp [wide] <;> decide

theorem width_llong : DataModel.ilp32.width .llong = 64 := rfl
theorem width_ullong : DataModel.ilp32.width .ullong = 64 := rfl

theorem inRange_llong (z : Int) : DataModel.ilp32.inRange .llong z ↔
    -9223372036854775808 ≤ z ∧ z < 9223372036854775808 := by
  simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned, width_llong, ite_true]
  omega

theorem inRange_ullong (z : Int) : DataModel.ilp32.inRange .ullong z ↔ 0 ≤ z ∧ z < 18446744073709551616 := by
  simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned, width_ullong,
    Bool.false_eq_true, ite_false]
  omega

theorem convUL (x : Int) : DataModel.ilp32.convert .ullong x = x % 18446744073709551616 := by
  simp [DataModel.convert, DataModel.isSigned, width_ullong]
theorem convL (x : Int) : DataModel.ilp32.convert .llong x = Int.bmod x 18446744073709551616 := by
  simp [DataModel.convert, DataModel.isSigned, width_llong]

theorem rep_lt (z : Int) : rep z < 18446744073709551616 := by unfold rep; omega

theorem rep_bmod (z : Int) : rep (Int.bmod z 18446744073709551616) = rep z := by
  unfold rep
  have := Int.bmod_emod (x := z) (m := 18446744073709551616)
  omega
theorem rep_emod (z : Int) : rep (z % 18446744073709551616) = rep z := by unfold rep; omega

theorem rep_convert {k : IntKind} (hk : k = .llong ∨ k = .ullong) (z : Int) :
    rep (DataModel.ilp32.convert k z) = rep z := by
  rcases hk with rfl | rfl
  · rw [convL, rep_bmod]
  · rw [convUL, rep_emod]

theorem sgn_rep {z : Int} (h : DataModel.ilp32.inRange .llong z) : sgn (rep z) = z := by
  rw [inRange_llong] at h
  unfold sgn rep; split <;> omega

theorem rep_ullong {z : Int} (h : DataModel.ilp32.inRange .ullong z) : (rep z : Int) = z := by
  rw [inRange_ullong] at h; unfold rep; omega

/-- A wide value is determined by its representation. -/
theorem rep_inj {k : IntKind} (hk : k = .llong ∨ k = .ullong) {x y : Int} (hx : DataModel.ilp32.inRange k x)
    (hy : DataModel.ilp32.inRange k y) (h : rep x = rep y) : x = y := by
  rcases hk with rfl | rfl
  · rw [← sgn_rep hx, ← sgn_rep hy, h]
  · rw [← rep_ullong hx, ← rep_ullong hy, h]

theorem wrap_spec {k : IntKind} (hk : k = .llong ∨ k = .ullong) {r z : Int}
    (h : DataModel.ilp32.wrapOrOverflow k r = .ok z) : rep z = rep r := by
  unfold DataModel.wrapOrOverflow at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; exact rep_convert hk r

theorem bin_pre {t : CType} {P : Nat → Nat → Prop} {f : Nat → Nat → HV} {x y : Nat}
    (hx : x < 18446744073709551616) (hy : y < 18446744073709551616) (hP : P x y) :
    (binS t P f).pre [pr x, pr y] ∧ (binS t P f).val [pr x, pr y] = f x y := by
  simp only [binS, pr, words_id]
  exact ⟨⟨by omega, hP⟩, trivial⟩

theorem un_pre {t : CType} {f : Nat → HV} {x : Nat} (hx : x < 18446744073709551616) :
    (unS t f).pre [pr x] ∧ (unS t f).val [pr x] = f x := by
  simp only [unS, pr, words_id]
  exact ⟨by omega, trivial⟩

theorem sh_pre {f : Nat → Nat → HV} {x n : Nat} (hx : x < 18446744073709551616) (hn : n < 64) :
    (shS f).pre [pr x, .u n] ∧ (shS f).val [pr x, .u n] = f x n := by
  simp only [shS, pr, words_id]
  exact ⟨by omega, trivial⟩

/-- The function `g` has the type and gives the value. -/
def Gives (g : String) (t : CType) (ps : List CType) (args : List HV) (r : HV) : Prop :=
  ∃ s, F ("__safecc_ll_" ++ g) = some s ∧ s.ty = .function t ps false ∧ s.pre args ∧ s.val args = r

theorem toBits_toNat {k : IntKind} (hk : k = .llong ∨ k = .ullong) (z : Int) :
    (DataModel.ilp32.toBits k z).toNat = rep z := by
  have : ∀ w, w = 64 → (BitVec.ofInt w z).toNat = rep z := by
    rintro _ rfl
    rw [BitVec.toNat_ofInt]; rfl
  rcases hk with rfl | rfl <;> exact this _ rfl

theorem rep_ofBits {k : IntKind} (hk : k = .llong ∨ k = .ullong) (b : BitVec (DataModel.ilp32.width k)) :
    rep (DataModel.ilp32.ofBits k b) = b.toNat := by
  have hlt := b.isLt
  rcases hk with rfl | rfl
  · have hlt : b.toNat < 18446744073709551616 := hlt
    simp only [DataModel.ofBits, DataModel.isSigned, ite_true]
    rw [BitVec.toInt_eq_toNat_cond]
    unfold rep
    have e : 2 ^ DataModel.ilp32.width .llong = 18446744073709551616 := by rw [width_llong]
    rw [e]
    split <;> omega
  · have hlt : b.toNat < 18446744073709551616 := hlt
    simp only [DataModel.ofBits, DataModel.isSigned, Bool.false_eq_true, ite_false]
    exact rep_nat hlt

/-- **The operators on 64-bit integers** (§6.5.5 to §6.5.12): where the
operator is defined, the function that stands for it gives its result. -/
theorem arith_spec {op : DataModel.ArithOp} {k : IntKind} (hk : k = .llong ∨ k = .ullong) {a b z : Int}
    (ha : DataModel.ilp32.inRange k a) (hb : op.isShift = false → DataModel.ilp32.inRange k b)
    (h : DataModel.ilp32.arith op k a b = .ok z) :
    if op.isShift then 0 ≤ b ∧ b < 64 ∧
      Gives (opName op (DataModel.ilp32.isSigned k)) S [S, U] [pr (rep a), .u b.toNat] (pr (rep z))
    else Gives (opName op (DataModel.ilp32.isSigned k)) S [S, S] [pr (rep a), pr (rep b)] (pr (rep z)) := by
  have la := rep_lt a
  have lb := rep_lt b
  have hw : DataModel.ilp32.width k = 64 := by rcases hk with rfl | rfl <;> rfl
  cases op <;> simp only [DataModel.ArithOp.isShift, ite_true, Bool.false_eq_true, ite_false, opName, forall_const]
    at hb ⊢ <;> simp only [DataModel.arith] at h
  · obtain ⟨h1, h2⟩ := bin_pre (t := S) (P := fun _ _ => True)
      (f := fun x y => pr ((x + y) % 18446744073709551616)) la lb trivial
    refine ⟨_, rfl, rfl, h1, h2.trans ?_⟩
    rw [wrap_spec hk h]; congr 1; unfold rep; omega
  · obtain ⟨h1, h2⟩ := bin_pre (t := S) (P := fun _ _ => True)
      (f := fun x y => pr ((x + 18446744073709551616 - y) % 18446744073709551616)) la lb trivial
    refine ⟨_, rfl, rfl, h1, h2.trans ?_⟩
    rw [wrap_spec hk h]; congr 1; unfold rep; omega
  · obtain ⟨h1, h2⟩ := bin_pre (t := S) (P := fun _ _ => True)
      (f := fun x y => pr (x * y % 18446744073709551616)) la lb trivial
    refine ⟨_, rfl, rfl, h1, h2.trans ?_⟩
    rw [wrap_spec hk h]; congr 1
    have e := Int.mul_emod a b 18446744073709551616
    have e1 : a % 18446744073709551616 = (rep a : Int) := by unfold rep; omega
    have e2 : b % 18446744073709551616 = (rep b : Int) := by unfold rep; omega
    rw [e1, e2] at e
    conv => rhs; unfold rep
    rw [e, ← Int.natCast_mul]
    omega
  · split at h
    · cases h
    rename_i hb0
    split at h
    · cases h
      rcases hk with rfl | rfl
      · have hb' : rep b ≠ 0 := fun e => hb0 (by rw [← sgn_rep hb, e]; rfl)
        obtain ⟨h1, h2⟩ := bin_pre (t := S) (P := fun _ y => y ≠ 0)
          (f := fun x y => pr (rep ((sgn x).tdiv (sgn y)))) la lb hb'
        exact ⟨_, rfl, rfl, h1, h2.trans (by rw [sgn_rep ha, sgn_rep hb])⟩
      · have hb' : rep b ≠ 0 := fun e => hb0 (by rw [← rep_ullong hb, e]; rfl)
        obtain ⟨h1, h2⟩ := bin_pre (t := S) (P := fun _ y => y ≠ 0) (f := fun x y => pr (x / y)) la lb hb'
        refine ⟨_, rfl, rfl, h1, h2.trans ?_⟩
        rw [← rep_ullong ha, ← rep_ullong hb, ← Int.ofNat_tdiv, rep_nat (Nat.lt_of_le_of_lt (Nat.div_le_self ..) ?_)]
        · congr 1; congr 1 <;> exact rep_nat (rep_lt _)
        · exact la
    · cases h
  · split at h
    · cases h
    rename_i hb0
    split at h
    · cases h
      rcases hk with rfl | rfl
      · have hb' : rep b ≠ 0 := fun e => hb0 (by rw [← sgn_rep hb, e]; rfl)
        obtain ⟨h1, h2⟩ := bin_pre (t := S) (P := fun _ y => y ≠ 0)
          (f := fun x y => pr (rep ((sgn x).tmod (sgn y)))) la lb hb'
        exact ⟨_, rfl, rfl, h1, h2.trans (by rw [sgn_rep ha, sgn_rep hb])⟩
      · have hb' : rep b ≠ 0 := fun e => hb0 (by rw [← rep_ullong hb, e]; rfl)
        obtain ⟨h1, h2⟩ := bin_pre (t := S) (P := fun _ y => y ≠ 0) (f := fun x y => pr (x % y)) la lb hb'
        refine ⟨_, rfl, rfl, h1, h2.trans ?_⟩
        rw [← rep_ullong ha, ← rep_ullong hb, ← Int.ofNat_tmod, rep_nat (Nat.lt_of_le_of_lt (Nat.mod_le ..) ?_)]
        · congr 1; congr 1 <;> exact rep_nat (rep_lt _)
        · exact la
    · cases h
  · rw [hw] at h
    split at h
    · cases h
    rename_i hn
    have hn0 : 0 ≤ b ∧ b < 64 := by omega
    refine ⟨hn0.1, hn0.2, ?_⟩
    obtain ⟨h1, h2⟩ := sh_pre (f := fun x n => pr (x * 2 ^ n % 18446744073709551616)) (n := b.toNat) la (by omega)
    have e : rep (a * 2 ^ b.toNat) = rep a * 2 ^ b.toNat % 18446744073709551616 := by
      have e1 : a % 18446744073709551616 = (rep a : Int) := by unfold rep; omega
      have e : a * 2 ^ b.toNat % 18446744073709551616 = (rep a : Int) * 2 ^ b.toNat % 18446744073709551616 := by
        rw [← e1]
        have k1 := Int.mul_emod a (2 ^ b.toNat) 18446744073709551616
        have k2 := Int.mul_emod (a % 18446744073709551616) (2 ^ b.toNat) 18446744073709551616
        rw [Int.emod_emod a] at k2
        exact k1.trans k2.symm
      conv => lhs; unfold rep
      rw [e, show (2 : Int) ^ b.toNat = ((2 ^ b.toNat : Nat) : Int) by simp, ← Int.natCast_mul]
      omega
    refine ⟨_, rfl, rfl, h1, h2.trans ?_⟩
    split at h
    · split at h
      · cases h; rw [e]
      · cases h
    · cases h; rw [rep_convert hk, e]
  · rw [hw] at h
    split at h
    · cases h
    rename_i hn
    have hn0 : 0 ≤ b ∧ b < 64 := by omega
    refine ⟨hn0.1, hn0.2, ?_⟩
    cases h
    rcases hk with rfl | rfl
    · obtain ⟨h1, h2⟩ := sh_pre (f := fun x n => pr (rep (sgn x / 2 ^ n))) (n := b.toNat) la (by omega)
      exact ⟨_, rfl, rfl, h1, h2.trans (by rw [sgn_rep ha])⟩
    · obtain ⟨h1, h2⟩ := sh_pre (f := fun x n => pr (x / 2 ^ n)) (n := b.toNat) la (by omega)
      refine ⟨_, rfl, rfl, h1, h2.trans ?_⟩
      have e : a / 2 ^ b.toNat = ((rep a / 2 ^ b.toNat : Nat) : Int) := by
        conv => lhs; rw [← rep_ullong ha]
        simp
      rw [e, rep_nat (Nat.lt_of_le_of_lt (Nat.div_le_self ..) la)]
  · cases h
    obtain ⟨h1, h2⟩ := bin_pre (t := S) (P := fun _ _ => True) (f := fun x y => pr (x &&& y)) la lb trivial
    refine ⟨_, rfl, rfl, h1, h2.trans ?_⟩
    rw [rep_ofBits hk, BitVec.toNat_and, toBits_toNat hk, toBits_toNat hk]
  · cases h
    obtain ⟨h1, h2⟩ := bin_pre (t := S) (P := fun _ _ => True) (f := fun x y => pr (x ||| y)) la lb trivial
    refine ⟨_, rfl, rfl, h1, h2.trans ?_⟩
    rw [rep_ofBits hk, BitVec.toNat_or, toBits_toNat hk, toBits_toNat hk]
  · cases h
    obtain ⟨h1, h2⟩ := bin_pre (t := S) (P := fun _ _ => True) (f := fun x y => pr (x ^^^ y)) la lb trivial
    refine ⟨_, rfl, rfl, h1, h2.trans ?_⟩
    rw [rep_ofBits hk, BitVec.toNat_xor, toBits_toNat hk, toBits_toNat hk]

/-- **Comparisons** (§6.5.8, §6.5.9). -/
theorem cmp_spec {op : DataModel.CmpOp} {k : IntKind} (hk : k = .llong ∨ k = .ullong) {a b : Int}
    (ha : DataModel.ilp32.inRange k a) (hb : DataModel.ilp32.inRange k b) :
    Gives (cmpName op (DataModel.ilp32.isSigned k)) I [S, S] [pr (rep a), pr (rep b)]
      (.i (DataModel.cmp op a b)) := by
  have la := rep_lt a
  have lb := rep_lt b
  have hc : ∀ (p : Prop) [Decidable p], (p ↔ DataModel.cmpBool op a b = true) →
      ofProp p = .i (DataModel.cmp op a b) := fun p _ h => by
    unfold ofProp DataModel.cmp; congr 1; exact ite_congr' h
  have heq : rep a = rep b ↔ a = b := ⟨rep_inj hk ha hb, fun h => by rw [h]⟩
  have key : ∀ {n : String} {f : Nat → Nat → HV},
      F ("__safecc_ll_" ++ n) = some (binS I (fun _ _ => True) f) →
      f (rep a) (rep b) = .i (DataModel.cmp op a b) → Gives n I [S, S] [pr (rep a), pr (rep b)]
        (.i (DataModel.cmp op a b)) := fun {n f} h1 h2 => by
    obtain ⟨k1, k2⟩ := bin_pre (t := I) (P := fun _ _ => True) (f := f) la lb trivial
    exact ⟨_, h1, rfl, k1, k2.trans h2⟩
  rcases hk with rfl | rfl
  · have sa := sgn_rep ha
    have sb := sgn_rep hb
    cases op <;> refine key rfl (hc _ ?_) <;>
      simp only [DataModel.cmpBool, decide_eq_true_eq, sa, sb, heq, ne_eq]
  · have sa := rep_ullong ha
    have sb := rep_ullong hb
    cases op <;> refine key rfl (hc _ ?_) <;>
      simp only [DataModel.cmpBool, decide_eq_true_eq, heq, ne_eq] <;> omega

/-- **`-` and `~`** (§6.5.3.3p3, p4). -/
theorem neg_spec {k : IntKind} (hk : k = .llong ∨ k = .ullong) {a z : Int}
    (h : DataModel.ilp32.neg k a = .ok z) : Gives "neg" S [S] [pr (rep a)] (pr (rep z)) := by
  obtain ⟨h1, h2⟩ := un_pre (t := S) (f := fun x => pr ((18446744073709551616 - x) % 18446744073709551616)) (rep_lt a)
  refine ⟨_, rfl, rfl, h1, h2.trans ?_⟩
  rw [wrap_spec hk h]; congr 1; unfold rep; omega

theorem bnot_spec {k : IntKind} (hk : k = .llong ∨ k = .ullong) (a : Int) :
    Gives "bnot" S [S] [pr (rep a)] (pr (rep (DataModel.ilp32.bnot k a))) := by
  obtain ⟨h1, h2⟩ := un_pre (t := S) (f := fun x => pr (18446744073709551615 - x)) (rep_lt a)
  refine ⟨_, rfl, rfl, h1, h2.trans ?_⟩
  unfold DataModel.bnot
  rw [rep_ofBits hk, BitVec.toNat_not, toBits_toNat hk]
  congr 1
  rcases hk with rfl | rfl
  · rw [width_llong]
  · rw [width_ullong]

end safecc.Front.Wide
