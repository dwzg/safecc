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

variable {chk : Bool}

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

/-- `arith_spec` without checks. -/
theorem arith_spec0 {op : DataModel.ArithOp} {k : IntKind} (hk : k = .llong ∨ k = .ullong) {a b z : Int}
    (ha : DataModel.ilp32.inRange k a) (hb : op.isShift = false → DataModel.ilp32.inRange k b)
    (h : DataModel.ilp32.arith op k a b = .ok z) :
    if op.isShift then 0 ≤ b ∧ b < 64 ∧
      Gives (opName false op (DataModel.ilp32.isSigned k)) S [S, U] [pr (rep a), .u b.toNat] (pr (rep z))
    else Gives (opName false op (DataModel.ilp32.isSigned k)) S [S, S] [pr (rep a), pr (rep b)] (pr (rep z)) := by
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

/-- Where the operator `op` on wide integers, signed with `sg`, is defined
(§6.5p5, §6.5.5p5, §6.5.5p6, §6.5.7p3, §6.5.7p4), on the representations of
its operands. The right one is the count for a shift. -/
def okBin (op : DataModel.ArithOp) (sg : Bool) (x y : Nat) : Prop :=
  match op, sg with
  | .add, true => inL (sgn x + sgn y)
  | .sub, true => inL (sgn x - sgn y)
  | .mul, true => inL (sgn x * sgn y)
  | .div, true | .rem, true => okDivs x y
  | .div, false | .rem, false => y ≠ 0
  | .shl, true => okShl x y
  | .shl, false | .shr, _ => y < 64
  | _, _ => True

/-- What the right operand `b` of `op` is in the lowered program: its
representation, or the count, which is below 64 only if `b` is. -/
def ArgR (op : DataModel.ArithOp) (k : IntKind) (b : Int) (y : Nat) : Prop :=
  if op.isShift then (y < 64 ↔ 0 ≤ b ∧ b < 64) ∧ (y < 64 → (y : Int) = b)
  else DataModel.ilp32.inRange k b ∧ y = rep b

theorem isOk_wrap {k : IntKind} (z : Int) : (DataModel.ilp32.wrapOrOverflow k z).isOk = true ↔
    (DataModel.ilp32.isSigned k = true → DataModel.ilp32.inRange k z) := by
  unfold DataModel.wrapOrOverflow
  cases DataModel.ilp32.isSigned k with
  | false => simp [Except.isOk, Except.toBool]
  | true =>
    by_cases h : DataModel.ilp32.inRange k z <;> simp [h, Except.isOk, Except.toBool]

theorem inL_iff (z : Int) : DataModel.ilp32.inRange .llong z ↔ inL z := inRange_llong z

/-- The quotient of two integers of 64 bits fits, but for that of the least one and -1 (§6.5.5p6). -/
theorem tdiv_llong {a b : Int} (ha : DataModel.ilp32.inRange .llong a) (hb0 : b ≠ 0) :
    DataModel.ilp32.inRange .llong (a.tdiv b) ↔ ¬ (a = -9223372036854775808 ∧ b = -1) := by
  rw [inRange_llong] at ha ⊢
  have h1 : (a.tdiv b).natAbs = a.natAbs / b.natAbs := Int.natAbs_tdiv a b
  by_cases hb : b.natAbs = 1
  · rcases (by omega : b = 1 ∨ b = -1) with rfl | rfl
    · simp; omega
    · simp; omega
  · have h2 : a.natAbs / b.natAbs ≤ a.natAbs / 2 := Nat.div_le_div_left (by omega) (by decide)
    omega

theorem tdiv_ullong {a b : Int} (ha : DataModel.ilp32.inRange .ullong a) (hb : DataModel.ilp32.inRange .ullong b) :
    DataModel.ilp32.inRange .ullong (a.tdiv b) := by
  rw [inRange_ullong] at ha hb ⊢
  have h1 : (a.tdiv b).natAbs = a.natAbs / b.natAbs := Int.natAbs_tdiv a b
  have h2 := Int.tdiv_nonneg ha.1 hb.1
  have h3 : a.natAbs / b.natAbs ≤ a.natAbs := Nat.div_le_self ..
  omega

theorem isOk_div {c : Prop} [Decidable c] {b x : Int} {e1 e2 : UB} :
    ((if b = 0 then .error e1 else if decide c = true then .ok x else .error e2 : Except UB Int).isOk = true) ↔
      b ≠ 0 ∧ c := by
  by_cases h : b = 0 <;> by_cases h2 : c <;> simp [h, h2, Except.isOk, Except.toBool]

theorem okDivs_iff {a b : Int} (ha : DataModel.ilp32.inRange .llong a) (hb : DataModel.ilp32.inRange .llong b) :
    b ≠ 0 ∧ DataModel.ilp32.inRange .llong (a.tdiv b) ↔ okDivs (rep a) (rep b) := by
  have h0 : b ≠ 0 ↔ rep b ≠ 0 := by rw [inRange_llong] at hb; unfold rep; omega
  refine (and_congr_right fun h => tdiv_llong ha h).trans ?_
  unfold okDivs
  rw [h0]
  rw [inRange_llong] at ha hb
  unfold rep; omega

/-- **Where an operator is defined.** -/
theorem arith_ok_iff {op : DataModel.ArithOp} {k : IntKind} (hk : k = .llong ∨ k = .ullong) {a b : Int} {y : Nat}
    (ha : DataModel.ilp32.inRange k a) (hb : ArgR op k b y) :
    (DataModel.ilp32.arith op k a b).isOk = true ↔ okBin op (DataModel.ilp32.isSigned k) (rep a) y := by
  have hw : DataModel.ilp32.width k = 64 := by rcases hk with rfl | rfl <;> rfl
  have hs : DataModel.ilp32.isSigned .llong = true := rfl
  have hu : DataModel.ilp32.isSigned .ullong = false := rfl
  cases op <;> simp only [ArgR, DataModel.ArithOp.isShift, ite_true, Bool.false_eq_true, ite_false] at hb <;>
    simp only [DataModel.arith]
  case add | sub | mul =>
    obtain ⟨hb, rfl⟩ := hb
    rw [isOk_wrap]
    rcases hk with rfl | rfl
    · simp only [hs, okBin, forall_const, inL_iff, sgn_rep ha, sgn_rep hb]
    · simp [hu, okBin]
  case div | rem =>
    obtain ⟨hb, rfl⟩ := hb
    rcases hk with rfl | rfl
    · exact isOk_div.trans (okDivs_iff ha hb)
    · refine isOk_div.trans ?_
      simp only [hu, okBin, tdiv_ullong ha hb, and_true]
      rw [inRange_ullong] at hb; unfold rep; omega
  case shl =>
    rw [hw]
    by_cases hc : b < 0 ∨ ((64 : Nat) : Int) ≤ b
    · have hy : ¬ y < 64 := by omega
      rw [ite_eq_left hc]
      rcases hk with rfl | rfl <;> simp [hs, hu, okBin, okShl, hy, Except.isOk, Except.toBool]
    · have hy : y < 64 := by omega
      have e := hb.2 hy
      subst e
      rcases hk with rfl | rfl
      · have ha' := ha
        rw [inRange_llong] at ha'
        rw [ite_eq_right hc]
        simp only [hs, okBin, okShl, hy, ite_true, true_and, Int.toNat_natCast]
        by_cases h0 : 0 ≤ a
        · have e : (rep a : Int) = a := by unfold rep; omega
          have h1 : rep a < 9223372036854775808 := by omega
          have h2 : DataModel.ilp32.inRange .llong (a * 2 ^ y) ↔ rep a * 2 ^ y < 9223372036854775808 := by
            have e2 : a * 2 ^ y = ((rep a * 2 ^ y : Nat) : Int) := by rw [Int.natCast_mul, e]; simp
            rw [inRange_llong, e2]; omega
          by_cases h3 : rep a * 2 ^ y < 9223372036854775808 <;>
            simp [h0, h1, h2, h3, Except.isOk, Except.toBool, -Int.natCast_pow]
        · have h1 : ¬ rep a < 9223372036854775808 := by unfold rep; omega
          simp [h0, h1, Except.isOk, Except.toBool]
      · rw [ite_eq_right hc]; simp [hu, okBin, hy, Except.isOk, Except.toBool]
  case shr =>
    rw [hw]
    by_cases hc : b < 0 ∨ ((64 : Nat) : Int) ≤ b
    · have hy : ¬ y < 64 := by omega
      rw [ite_eq_left hc]; simp [okBin, hy, Except.isOk, Except.toBool]
    · have hy : y < 64 := by omega
      rw [ite_eq_right hc]; simp [okBin, hy, Except.isOk, Except.toBool]
  all_goals simp [okBin, Except.isOk, Except.toBool]

/-- **The operators on 64-bit integers** (§6.5.5 to §6.5.12): where the
operator is defined, the function that stands for it gives its result. -/
theorem arith_spec {op : DataModel.ArithOp} {k : IntKind} (hk : k = .llong ∨ k = .ullong) {a b z : Int}
    (ha : DataModel.ilp32.inRange k a) (hb : op.isShift = false → DataModel.ilp32.inRange k b)
    (h : DataModel.ilp32.arith op k a b = .ok z) :
    if op.isShift then 0 ≤ b ∧ b < 64 ∧
      Gives (opName chk op (DataModel.ilp32.isSigned k)) S [S, U] [pr (rep a), .u b.toNat] (pr (rep z))
    else Gives (opName chk op (DataModel.ilp32.isSigned k)) S [S, S] [pr (rep a), pr (rep b)] (pr (rep z)) := by
  have h0 := arith_spec0 hk ha hb h
  cases chk with
  | false => exact h0
  | true =>
    have hok : (DataModel.ilp32.arith op k a b).isOk = true := by rw [h]; rfl
    cases hs : op.isShift with
    | true =>
      simp only [hs, ite_true] at h0 ⊢
      obtain ⟨h1, h2, h3⟩ := h0
      refine ⟨h1, h2, ?_⟩
      have hP := (arith_ok_iff hk ha (y := b.toNat) (by unfold ArgR; rw [hs]; simp only [ite_true]; omega)).1 hok
      have la := rep_lt a
      cases op <;> first | cases hs; done | skip
      all_goals
        rcases hk with rfl | rfl
        all_goals
          obtain ⟨s, h4, h5, h6, h7⟩ := h3
          cases h4
          refine ⟨_, rfl, rfl, ?_, h7⟩
          simp only [pr, shP, shS, words_id] at h6 ⊢
          exact ⟨⟨h6.1, h6.2.1, by omega⟩, hP⟩
    | false =>
      simp only [hs, Bool.false_eq_true, ite_false] at h0 ⊢
      have hP := (arith_ok_iff hk ha (y := rep b) (by unfold ArgR; rw [hs]; exact ⟨hb hs, rfl⟩)).1 hok
      cases op <;> first | cases hs; done | exact h0 | skip
      all_goals
        rcases hk with rfl | rfl
        all_goals first
          | exact h0
          | obtain ⟨s, h4, h5, h6, h7⟩ := h0
            cases h4
            refine ⟨_, rfl, rfl, ?_, h7⟩
            simp only [pr, binS, words_id] at h6 ⊢
            exact ⟨h6.1, hP⟩

/-- `okBin` with the operands the other way round, for the operators of `swapName`. -/
theorem arith_swap {op : DataModel.ArithOp} {k : IntKind} (a b : Int) (h : op = .add ∨ op = .mul ∨ op = .band ∨
    op = .bor ∨ op = .bxor) : DataModel.ilp32.arith op k b a = DataModel.ilp32.arith op k a b := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [DataModel.arith]
  · rw [Int.add_comm]
  · rw [Int.mul_comm]
  · rw [BitVec.and_comm]
  · rw [BitVec.or_comm]
  · rw [BitVec.xor_comm]

/-- An operator with its operands the other way round (`swapName`). -/
theorem swap_spec {op : DataModel.ArithOp} {k : IntKind} (hk : k = .llong ∨ k = .ullong) {g : String}
    (hg : swapName chk op (DataModel.ilp32.isSigned k) = some g) {a b z : Int}
    (ha : DataModel.ilp32.inRange k a) (hb : op.isShift = false → DataModel.ilp32.inRange k b)
    (h : DataModel.ilp32.arith op k a b = .ok z) :
    if op.isShift then 0 ≤ b ∧ b < 64 ∧ Gives g S [swapTy op, S] [.u b.toNat, pr (rep a)] (pr (rep z))
    else Gives g S [swapTy op, S] [pr (rep b), pr (rep a)] (pr (rep z)) := by
  have h1 := arith_spec (chk := chk) hk ha hb h
  have la := rep_lt a
  cases hs : op.isShift with
  | true =>
    simp only [hs, ite_true] at h1 ⊢
    obtain ⟨h2, h3, h1⟩ := h1
    refine ⟨h2, h3, ?_⟩
    cases op <;> first | cases hs; done | skip
    all_goals
      rcases hk with rfl | rfl <;> cases chk <;> cases hg <;>
        (obtain ⟨s, h4, h5, h6, h7⟩ := h1
         cases h4
         refine ⟨_, rfl, rfl, ?_, h7⟩
         simp only [pr, shS, shP, shR, words_id] at h6 ⊢
         first
           | exact h6
           | exact ⟨⟨h6.1, h6.2.1, by omega⟩, h6.2.2⟩)
  | false =>
    have hb := hb hs
    have lb := rep_lt b
    simp only [hs, Bool.false_eq_true, ite_false, swapTy] at h1 ⊢
    by_cases hop : op = .add ∨ op = .mul ∨ op = .band ∨ op = .bor ∨ op = .bxor
    · have h1 := arith_spec (chk := chk) hk hb (fun _ => ha) ((arith_swap a b hop).trans h)
      rcases hop with rfl | rfl | rfl | rfl | rfl <;> cases hg <;> exact h1
    · obtain rfl : op = .sub := by revert hg hop hs; cases op <;> simp [swapName, DataModel.ArithOp.isShift]
      rcases hk with rfl | rfl <;> cases chk <;> cases hg <;>
        (obtain ⟨s, h4, h5, h6, h7⟩ := h1
         cases h4
         refine ⟨_, rfl, rfl, ?_, h7⟩
         simp only [pr, binS, words_id] at h6 ⊢
         exact ⟨⟨h6.1.2.2.1, h6.1.2.2.2, h6.1.1, h6.1.2.1⟩, h6.2⟩)

theorem swapName_some {op : DataModel.ArithOp} {sg : Bool} {g : String} (h : swapName chk op sg = some g) :
    (F ("__safecc_ll_" ++ g)).isSome = true := by
  cases chk <;> cases op <;> cases sg <;> cases h <;> rfl

/-- The checks do not matter for whether a compound assignment evaluates its left operand twice. -/
theorem twice_isNone {post : Bool} {op : DataModel.ArithOp} {ck : IntKind} {l : Expr} :
    (twice .ilp32 false post op ck l).isNone = (twice .ilp32 chk post op ck l).isNone := by
  unfold twice
  split
  · cases op <;> rfl
  · rfl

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

/-- Where the negation of a wide integer, signed with `sg`, is defined (§6.5p5). -/
def okNeg (sg : Bool) (x : Nat) : Prop := sg = true → inL (-sgn x)

theorem neg_ok_iff {k : IntKind} (hk : k = .llong ∨ k = .ullong) {a : Int} (ha : DataModel.ilp32.inRange k a) :
    (DataModel.ilp32.neg k a).isOk = true ↔ okNeg (DataModel.ilp32.isSigned k) (rep a) := by
  unfold DataModel.neg okNeg
  rw [isOk_wrap]
  rcases hk with rfl | rfl
  · rw [inL_iff, sgn_rep ha]
  · exact ⟨fun _ h => absurd h (by decide), fun _ h => absurd h (by decide)⟩

/-- **`-` and `~`** (§6.5.3.3p3, p4). -/
theorem neg_spec {k : IntKind} (hk : k = .llong ∨ k = .ullong) {a z : Int}
    (ha : DataModel.ilp32.inRange k a)
    (h : DataModel.ilp32.neg k a = .ok z) :
    Gives (unName chk .neg (DataModel.ilp32.isSigned k)) S [S] [pr (rep a)] (pr (rep z)) := by
  obtain ⟨h1, h2⟩ := un_pre (t := S) (f := fun x => pr ((18446744073709551616 - x) % 18446744073709551616)) (rep_lt a)
  have e : pr ((18446744073709551616 - rep a) % 18446744073709551616) = pr (rep z) := by
    rw [wrap_spec hk h]; congr 1; unfold rep; omega
  have hok := (neg_ok_iff hk ha).1 (by rw [h]; rfl)
  cases chk with
  | false => exact ⟨_, rfl, rfl, h1, h2.trans e⟩
  | true =>
    rcases hk with rfl | rfl
    · refine ⟨_, rfl, rfl, ?_, h2.trans e⟩
      simp only [pr, unP, unS, words_id] at h1 ⊢
      exact ⟨h1, hok rfl⟩
    · exact ⟨_, rfl, rfl, h1, h2.trans e⟩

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
