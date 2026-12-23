-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Code3
import safecc.Front.Fp.Code4
import safecc.Front.Elab.Fp

/-!
# The functions that elaborated code calls

The functions for `float` and `double` that the elaborator calls compute
what `Elab.Fp.evalInt` says: the results of the model `safecc.C.Ieee`.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Ieee

/-! ## The results of the model are encodings -/

section range

variable {f : Format} (hf : Shape f)
include hf

theorem enc_lt {n : Bool} {x : Nat} (h : x < 2 ^ (f.mbits + f.ebits)) : f.sign n + x < 2 ^ f.width := by
  have hw : f.width - 1 = f.mbits + f.ebits := by rw [hf.width]; omega
  unfold Format.sign
  rw [hw, hf.width, Nat.pow_succ]
  split <;> omega

theorem inf_width (n : Bool) : f.inf n < 2 ^ f.width := enc_lt hf (inf_lt hf)

theorem zero_width (n : Bool) : f.zero n < 2 ^ f.width := enc_lt hf (x := 0) (two_pow_pos _)

theorem nan_width : f.nan < 2 ^ f.width := by
  have h := enc_lt hf (n := false) (x := f.nan) (by
    have h1 := hf.top
    have : 2 ^ (f.mbits - 1) < 2 ^ f.mbits := Nat.pow_lt_pow_right (by decide) (by have := hf.mb2; omega)
    rw [Nat.add_mul] at h1
    unfold Format.nan; omega)
  simpa [Format.sign] using h

theorem round_width (n : Bool) (m : Nat) (e : Int) (s : Bool) : round f n m e s < 2 ^ f.width := by
  have key : ∀ m e, round f n m e < 2 ^ f.width := by
    intro m e
    by_cases hm : m = 0
    · rw [hm, round_zero]; exact zero_width hf n
    · rw [round_eq f n hm]
      unfold packOf
      split
      · exact inf_width hf n
      · have := inf_lt hf
        exact enc_lt hf (by omega)
  rw [round_sticky]
  split <;> exact key _ _

theorem add_width {a b : Nat} (ha : a < 2 ^ f.width) (hb : b < 2 ^ f.width) :
    Ieee.add f a b < 2 ^ f.width := by
  rw [add_cases hf ha hb]
  repeat' split
  · exact nan_width hf
  · exact nan_width hf
  · exact ha
  · exact hb
  · unfold addFin
    simp only
    split
    · exact zero_width hf _
    · exact round_width hf _ _ _ _

theorem mul_width (a b : Nat) : Ieee.mul f a b < 2 ^ f.width := by
  rw [mul_cases hf]
  repeat' split
  · exact nan_width hf
  · exact nan_width hf
  · exact inf_width hf _
  · exact round_width hf _ _ _ _

theorem div_width (a b : Nat) : Ieee.div f a b < 2 ^ f.width := by
  rw [div_cases hf]
  repeat' split
  · exact nan_width hf
  · exact inf_width hf _
  · exact zero_width hf _
  · exact nan_width hf
  · exact inf_width hf _
  · exact round_width hf _ _ _ _

theorem neg_width {a : Nat} (ha : a < 2 ^ f.width) : Ieee.neg f a < 2 ^ f.width := by
  have hw : 2 ^ f.width = 2 * 2 ^ (f.width - 1) := by
    rw [← Nat.pow_succ']; congr 1; have := hf.width; omega
  unfold Ieee.neg; split <;> omega

end range

theorem convert_width {f g : Format} (hg : Shape g) (a : Nat) : Ieee.convert f g a < 2 ^ g.width := by
  unfold Ieee.convert
  split
  · exact nan_width hg
  · exact inf_width hg _
  · exact round_width hg _ _ _ _

/-- `x - y` is `x + -y`, also if `y` is a NaN (§6.5.6p6). -/
theorem sub_eq {f : Format} (hf : Shape f) (a b : Nat) :
    Ieee.sub f a b = Ieee.add f a (Ieee.neg f b) := by
  have hw : f.width - 1 = f.mbits + f.ebits := by rw [hf.width]; omega
  have hm : magF f (Ieee.neg f b) = magF f b := by
    unfold Ieee.neg magF; rw [hw]
    split
    · rename_i h
      conv => rhs; rw [show b = b - 2 ^ (f.mbits + f.ebits) + 2 ^ (f.mbits + f.ebits) by omega]
      rw [Nat.add_mod_right]
    · rw [Nat.add_mod_right]
  unfold Ieee.sub
  by_cases h : clsF f b = 2
  · have h' : clsF f (Ieee.neg f b) = 2 := by
      rw [(cls_mag hf _).1, hm]; exact (cls_mag hf b).1.1 h
    rw [decode_eq hf]
    simp only [h, ite_true]
    unfold Ieee.add
    rw [decode_eq hf (Ieee.neg f b)]
    simp only [h', ite_true]
    split <;> simp_all
  · rw [decode_eq hf b]
    by_cases h1 : clsF f b = 1 <;> simp [h, h1]

/-- The sign bit is changed by an exclusive or. -/
theorem neg_xor {f : Format} (hf : Shape f) {b : Nat} (hb : b < 2 ^ f.width) :
    b ^^^ 2 ^ (f.width - 1) = Ieee.neg f b := by
  have hw : 2 ^ f.width = 2 * 2 ^ (f.width - 1) := by
    rw [← Nat.pow_succ']; congr 1; have := hf.width; omega
  unfold Ieee.neg
  generalize f.width - 1 = n at *
  have hp := two_pow_pos n
  have h1 : (b ^^^ 2 ^ n) % 2 ^ n = b % 2 ^ n := by rw [Nat.xor_mod_two_pow]; simp
  have h2 : (b ^^^ 2 ^ n) / 2 ^ n = b / 2 ^ n ^^^ 1 := by
    rw [Nat.xor_div_two_pow, Nat.div_self hp]
  have h3 := Nat.div_add_mod (b ^^^ 2 ^ n) (2 ^ n)
  have h4 := Nat.div_add_mod b (2 ^ n)
  rw [h1, h2] at h3
  have h5 : b / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hw]; exact hb)
  have h7 := Nat.mod_lt b hp
  generalize b / 2 ^ n = q at *
  have h6 : q = 0 ∨ q = 1 := by omega
  rcases h6 with h6 | h6 <;> rw [h6] at h3 h4
  · rw [show 0 ^^^ 1 = 1 from rfl] at h3
    rw [ite_eq_right (by omega)]; omega
  · rw [show 1 ^^^ 1 = 0 from rfl] at h3
    rw [ite_eq_left (by omega)]; omega

/-! ## The functions -/

/-- The value of the kind `k` that is the integer `v`. -/
def toV (k : IntKind) (v : Int) : V :=
  match k with
  | .uint => .u32 v.toNat
  | .llong => .i64 v
  | .ullong => .u64 v.toNat
  | _ => .i32 v

/-- What `Elab.Fp.evalInt` says of the function `name`, which returns the
kind `k` and has parameters of the kinds `ks`. Where it gives no value,
nothing is said (§6.3.1.4p1). -/
def wrapS (name : String) (k : IntKind) (ks : List IntKind) : PFn where
  ty := .function (.int k) (ks.map .int) false
  pre args := argsOk args (ks.map .int) ∧ (∀ v ∈ args, v.good 0) ∧
    ∃ r, Elab.Fp.evalInt name (args.map V.val) = some (k, r)
  val args := match Elab.Fp.evalInt name (args.map V.val) with
    | some (_, r) => toV k r
    | none => .i32 0

theorem args1 {t : CType} {args : List V} (h : argsOk args [t]) : ∃ a, args = [a] ∧ a.hasTy t := by
  match args, h with
  | [a], h => exact ⟨a, rfl, h.1⟩

theorem args2 {t t' : CType} {args : List V} (h : argsOk args [t, t']) :
    ∃ a b, args = [a, b] ∧ a.hasTy t ∧ b.hasTy t' := by
  match args, h with
  | [a, b], h => exact ⟨a, b, rfl, h.1, h.2.1⟩

theorem hasU32 {a : V} (h : a.hasTy (.int .uint)) : ∃ n, a = .u32 n := by
  cases a <;> first | exact ⟨_, rfl⟩ | exact h.elim
theorem hasU64 {a : V} (h : a.hasTy (.int .ullong)) : ∃ n, a = .u64 n := by
  cases a <;> first | exact ⟨_, rfl⟩ | exact h.elim
theorem hasI64 {a : V} (h : a.hasTy (.int .llong)) : ∃ n, a = .i64 n := by
  cases a <;> first | exact ⟨_, rfl⟩ | exact h.elim

theorem fits32 : Fits binary32 := IsF.fits (.inl rfl)
theorem fits64 : Fits binary64 := IsF.fits (.inr rfl)
theorem fmt32 : fmt 23 8 = binary32 := rfl
theorem fmt64 : fmt 52 11 = binary64 := rfl
theorem okF32 : OkF 23 8 := ⟨binary32, .inl rfl, rfl, rfl⟩
theorem okF64 : OkF 52 11 := ⟨binary64, .inr rfl, rfl, rfl⟩
theorem w32 : 2 ^ binary32.width = 4294967296 := by decide
theorem w64 : 2 ^ binary64.width = 18446744073709551616 := by decide

/-! ### Comparisons -/

theorem cmpR_swap (f : Format) (a b : Nat) :
    cmpR f b a = if cmpR f a b = 2 then 2 else - cmpR f a b := by
  have h1 := signF_lt f a
  have h2 := signF_lt f b
  unfold cmpR
  generalize f.emask * 2 ^ f.mbits = z
  generalize magF f a = x
  generalize magF f b = y
  generalize signF f a = s at *
  generalize signF f b = t at *
  by_cases c1 : z < x ∨ z < y
  · rw [ite_eq_left c1, ite_eq_left c1.symm]; rfl
  rw [ite_eq_right c1, ite_eq_right (fun h => c1 h.symm)]
  by_cases c2 : x = 0 ∧ y = 0
  · rw [ite_eq_left c2, ite_eq_left c2.symm]; rfl
  rw [ite_eq_right c2, ite_eq_right (fun h => c2 h.symm)]
  by_cases c3 : s = t
  · subst c3
    simp only [ne_eq, not_true_eq_false, ite_false]
    by_cases c4 : x = y
    · subst c4; simp
    · rw [ite_eq_right c4, ite_eq_right (Ne.symm c4)]
      repeat' split
      all_goals omega
  · rw [ite_eq_left c3, ite_eq_left (Ne.symm c3)]
    repeat' split
    all_goals omega

theorem ord_eq (f : Format) (a b : Nat) : Ieee.eq f a b = decide (ordI (Ieee.cmp f a b) = 0) := by
  unfold Ieee.eq; rcases Ieee.cmp f a b with _ | (_ | _ | _) <;> rfl
theorem ord_lt (f : Format) (a b : Nat) : Ieee.lt f a b = decide (ordI (Ieee.cmp f a b) = -1) := by
  unfold Ieee.lt; rcases Ieee.cmp f a b with _ | (_ | _ | _) <;> rfl
theorem ord_le (f : Format) (a b : Nat) : Ieee.le f a b = decide (ordI (Ieee.cmp f a b) ≤ 0) := by
  unfold Ieee.le; rcases Ieee.cmp f a b with _ | (_ | _ | _) <;> rfl

theorem ord_swap {f : Format} (hf : Shape f) (a b : Nat) :
    ordI (Ieee.cmp f b a) = if ordI (Ieee.cmp f a b) = 2 then 2 else - ordI (Ieee.cmp f a b) := by
  rw [← cmpR_eq hf, ← cmpR_eq hf]; exact cmpR_swap f a b

theorem ord_range (o : Option Ordering) : -1 ≤ ordI o ∧ ordI o ≤ 2 := by
  rcases o with _ | (_ | _ | _) <;> simp [ordI]

theorem ord_gt {f : Format} (hf : Shape f) (a b : Nat) :
    Ieee.lt f b a = decide (ordI (Ieee.cmp f a b) = 1) := by
  rw [ord_lt, ord_swap hf]
  have := ord_range (Ieee.cmp f a b)
  congr 1; simp only [eq_iff_iff]; split <;> omega

theorem ord_ge {f : Format} (hf : Shape f) (a b : Nat) :
    Ieee.le f b a = decide (ordI (Ieee.cmp f a b) = 0 ∨ ordI (Ieee.cmp f a b) = 1) := by
  rw [ord_le, ord_swap hf]
  have := ord_range (Ieee.cmp f a b)
  congr 1; simp only [eq_iff_iff]; split <;> omega

theorem nonzero_eq {f : Format} (hf : Shape f) (a : Nat) : Ieee.nonzero f a = decide (magF f a ≠ 0) := by
  have h := cls_mag hf a
  have hp : 0 < f.emask * 2 ^ f.mbits := Nat.mul_pos (by have := hf.emask; omega) (two_pow_pos _)
  unfold Ieee.nonzero
  rw [decode_eq hf]
  by_cases h2 : clsF f a = 2
  · have := h.1.1 h2
    simp [h2]; omega
  by_cases h1 : clsF f a = 1
  · have := h.2.1.1 h1
    simp [h1]; omega
  · have h0 : clsF f a = 0 := by omega
    have := magF_zero h0
    simp only [h0, show ¬ (0 = 2) by decide, show ¬ (0 = 1) by decide, ite_false, ne_eq, this]
    exact Bool.eq_iff_iff.2 (by simp)

theorem bmod_mod {v : Int} (h : -2 ^ 63 ≤ v ∧ v < 2 ^ 63) :
    Int.bmod (v % 2 ^ 64) 18446744073709551616 = v := by
  have e : (2 : Int) ^ 64 = ((18446744073709551616 : Nat) : Int) := by decide
  rw [e, Int.emod_bmod]
  apply Int.bmod_eq_of_le <;> omega

/-! ### Each function -/

section wrap

variable {F : Fns} (hF : F.Sep)

/-- A function of two data, by what its body returns. -/
theorem wrap2 {fd : FunDef} {name : String} {k k' : IntKind} (r : Nat → Nat → Int)
    (hty : fd.type = .function (.int k) [.int k', .int k'] false) (hp : parsOk fd = true)
    (hk : k' = .uint ∨ k' = .ullong)
    (hr : ∀ v, (toV k v).hasTy (.int k) ∧ (toV k v).flat)
    (hev : ∀ a b : Nat, Elab.Fp.evalInt name [(a : Int), (b : Int)] = some (k, r a b))
    (h : ∀ a b : Nat, (toV k' a).good 0 → (toV k' b).good 0 →
      wp F fd.body (binds 0 fd.params []) ⟨[], cells fd.params [toV k' a, toV k' b]⟩
        fun o S => o = .ret (toV k (r a b)) ∧ S.O = []) :
    POk F fd (wrapS name k [k', k']) := by
  have hret : fd.ret = .int k ∧ fd.params.map (·.2) = [.int k', .int k'] := by
    unfold Fun.type at hty; injection hty with h1 h2; exact ⟨h1, h2⟩
  refine ⟨hty.symm, hp, fun args ⟨h1, h2, _⟩ => ?_⟩
  obtain ⟨a, b, rfl, ha, hb'⟩ := args2 h1
  have : ∃ m n : Nat, a = toV k' m ∧ b = toV k' n ∧ a.val = m ∧ b.val = n ∧ a.flat ∧ b.flat := by
    rcases hk with rfl | rfl
    · obtain ⟨m, rfl⟩ := hasU32 ha
      obtain ⟨n, rfl⟩ := hasU32 hb'
      exact ⟨m, n, rfl, rfl, rfl, rfl, trivial, trivial⟩
    · obtain ⟨m, rfl⟩ := hasU64 ha
      obtain ⟨n, rfl⟩ := hasU64 hb'
      exact ⟨m, n, rfl, rfl, rfl, rfl, trivial, trivial⟩
  obtain ⟨m, n, rfl, rfl, v1, v2, n1, n2⟩ := this
  have hval : (wrapS name k [k', k']).val [toV k' m, toV k' n] = toV k (r m n) := by
    simp only [wrapS, List.map_cons, List.map_nil, v1, v2, hev]
  rw [hval]
  refine ⟨by simp [n1, n2], by rw [hret.2]; exact h1, by rw [hret.1]; exact (hr _).1, (hr _).2, ?_⟩
  exact h m n (h2 _ (by simp)) (h2 _ (by simp))

/-- A function of one argument, by what its body returns. -/
theorem wrap1 {fd : FunDef} {name : String} {k k' : IntKind}
    (hty : fd.type = .function (.int k) [.int k'] false) (hp : parsOk fd = true)
    (hr : ∀ v, (toV k v).hasTy (.int k) ∧ (toV k v).flat)
    (h : ∀ a : V, a.hasTy (.int k') → a.good 0 → ∀ r, Elab.Fp.evalInt name [a.val] = some (k, r) →
      a.flat ∧ wp F fd.body (binds 0 fd.params []) ⟨[], cells fd.params [a]⟩
        fun o S => o = .ret (toV k r) ∧ S.O = []) :
    POk F fd (wrapS name k [k']) := by
  have hret : fd.ret = .int k ∧ fd.params.map (·.2) = [.int k'] := by
    unfold Fun.type at hty; injection hty with h1 h2; exact ⟨h1, h2⟩
  refine ⟨hty.symm, hp, fun args ⟨h1, h2, r, h3⟩ => ?_⟩
  obtain ⟨a, rfl, ha⟩ := args1 h1
  simp only [List.map_cons, List.map_nil] at h3
  have hval : (wrapS name k [k']).val [a] = toV k r := by
    simp only [wrapS, List.map_cons, List.map_nil, h3]
  obtain ⟨g1, g2⟩ := h a ha (h2 _ (by simp)) r h3
  rw [hval]
  exact ⟨by simp [g1], by rw [hret.2]; exact h1, by rw [hret.1]; exact (hr _).1, (hr _).2, g2⟩

include hF in
/-- The body `{ return e; }`. -/
theorem wp_body {E : Names} {S : St} {e : Expr} {v : V} (h : ok F E S e ∧ ev F E S e = v) (hn : v.flat)
    (hS : S.O = []) : wp F (.block [] (.return (some e))) E S fun o S => o = .ret v ∧ S.O = [] := by
  refine wp_block (by decide) ?_
  simp only [List.map_nil, List.append_nil, binds]
  exact wp_ret hF _ ⟨h.1, h.2, hn⟩ ⟨rfl, hS⟩

theorem toV_uint (v : Int) : (toV .uint v).hasTy (.int .uint) ∧ (toV .uint v).flat := ⟨trivial, trivial⟩
theorem toV_ullong (v : Int) : (toV .ullong v).hasTy (.int .ullong) ∧ (toV .ullong v).flat := ⟨trivial, trivial⟩
theorem toV_int (v : Int) : (toV .int v).hasTy (.int .int) ∧ (toV .int v).flat := ⟨trivial, trivial⟩
theorem toV_llong (v : Int) : (toV .llong v).hasTy (.int .llong) ∧ (toV .llong v).flat := ⟨trivial, trivial⟩

theorem lt32 {a : Nat} (h : (toV .uint a).good 0) : a < 4294967296 := by simpa [toV, V.good] using h
theorem lt64 {a : Nat} (h : (toV .ullong a).good 0) : a < 18446744073709551616 := by
  simpa [toV, V.good] using h
theorem xor32 {b : Nat} (h : b < 4294967296) : b ^^^ 2147483648 = Ieee.neg binary32 b :=
  neg_xor fits32.shape (w32 ▸ h)
theorem xor64 {b : Nat} (h : b < 18446744073709551616) : b ^^^ 9223372036854775808 = Ieee.neg binary64 b :=
  neg_xor fits64.shape (w64 ▸ h)

include hF

/-! Arithmetic (§6.5.5, §6.5.6). -/

theorem add32_ok (h : F.p "__safecc_fp_add" = some addS) :
    POk F Core.add32 (wrapS "add32" .uint [.uint, .uint]) :=
  wrap2 (fun a b => Ieee.add binary32 a b) rfl (by decide) (.inl rfl) toV_uint (fun _ _ => rfl)
    fun a b ha hb => wp_body hF (by
      have ha := lt32 ha; have hb := lt32 hb
      have hw := add_width fits32.shape (w32 ▸ ha) (w32 ▸ hb)
      rw [w32] at hw
      vc [Core.add32, h, addS, binS, okF32, fmt32, w32, toV, Nat.mod_eq_of_lt hw]
      exact ⟨ha, hb⟩) trivial rfl

theorem sub32_ok (h : F.p "__safecc_fp_add" = some addS) :
    POk F Core.sub32 (wrapS "sub32" .uint [.uint, .uint]) :=
  wrap2 (fun a b => Ieee.sub binary32 a b) rfl (by decide) (.inl rfl) toV_uint (fun _ _ => rfl)
    fun a b ha hb => wp_body hF (by
      have ha := lt32 ha; have hb := lt32 hb
      have hn := neg_width fits32.shape (w32 ▸ hb)
      have hw := add_width fits32.shape (w32 ▸ ha) hn
      rw [w32] at hw hn
      vc [Core.sub32, h, addS, binS, okF32, fmt32, w32, toV, xor32 hb, Nat.mod_eq_of_lt hw,
        sub_eq fits32.shape]
      exact ⟨ha, hn⟩) trivial rfl

theorem mul32_ok (h : F.p "__safecc_fp_mul" = some mulS) :
    POk F Core.mul32 (wrapS "mul32" .uint [.uint, .uint]) :=
  wrap2 (fun a b => Ieee.mul binary32 a b) rfl (by decide) (.inl rfl) toV_uint (fun _ _ => rfl)
    fun a b ha hb => wp_body hF (by
      have ha := lt32 ha; have hb := lt32 hb
      have hw := mul_width fits32.shape a b
      rw [w32] at hw
      vc [Core.mul32, h, mulS, binS, okF32, fmt32, w32, toV, Nat.mod_eq_of_lt hw]
      exact ⟨ha, hb⟩) trivial rfl

theorem div32_ok (h : F.p "__safecc_fp_div" = some divS) :
    POk F Core.div32 (wrapS "div32" .uint [.uint, .uint]) :=
  wrap2 (fun a b => Ieee.div binary32 a b) rfl (by decide) (.inl rfl) toV_uint (fun _ _ => rfl)
    fun a b ha hb => wp_body hF (by
      have ha := lt32 ha; have hb := lt32 hb
      have hw := div_width fits32.shape a b
      rw [w32] at hw
      vc [Core.div32, h, divS, binS, okF32, fmt32, w32, toV, Nat.mod_eq_of_lt hw]
      exact ⟨ha, hb⟩) trivial rfl

theorem add64_ok (h : F.p "__safecc_fp_add" = some addS) :
    POk F Core.add64 (wrapS "add64" .ullong [.ullong, .ullong]) :=
  wrap2 (fun a b => Ieee.add binary64 a b) rfl (by decide) (.inr rfl) toV_ullong (fun _ _ => rfl)
    fun a b ha hb => wp_body hF (by
      have ha := lt64 ha; have hb := lt64 hb
      vc [Core.add64, h, addS, binS, okF64, fmt64, w64, toV]
      exact ⟨ha, hb⟩) trivial rfl

theorem sub64_ok (h : F.p "__safecc_fp_add" = some addS) :
    POk F Core.sub64 (wrapS "sub64" .ullong [.ullong, .ullong]) :=
  wrap2 (fun a b => Ieee.sub binary64 a b) rfl (by decide) (.inr rfl) toV_ullong (fun _ _ => rfl)
    fun a b ha hb => wp_body hF (by
      have ha := lt64 ha; have hb := lt64 hb
      have hn := neg_width fits64.shape (w64 ▸ hb)
      rw [w64] at hn
      vc [Core.sub64, h, addS, binS, okF64, fmt64, w64, toV, xor64 hb, sub_eq fits64.shape]
      exact ⟨ha, hn⟩) trivial rfl

theorem mul64_ok (h : F.p "__safecc_fp_mul" = some mulS) :
    POk F Core.mul64 (wrapS "mul64" .ullong [.ullong, .ullong]) :=
  wrap2 (fun a b => Ieee.mul binary64 a b) rfl (by decide) (.inr rfl) toV_ullong (fun _ _ => rfl)
    fun a b ha hb => wp_body hF (by
      have ha := lt64 ha; have hb := lt64 hb
      vc [Core.mul64, h, mulS, binS, okF64, fmt64, w64, toV]
      exact ⟨ha, hb⟩) trivial rfl

theorem div64_ok (h : F.p "__safecc_fp_div" = some divS) :
    POk F Core.div64 (wrapS "div64" .ullong [.ullong, .ullong]) :=
  wrap2 (fun a b => Ieee.div binary64 a b) rfl (by decide) (.inr rfl) toV_ullong (fun _ _ => rfl)
    fun a b ha hb => wp_body hF (by
      have ha := lt64 ha; have hb := lt64 hb
      vc [Core.div64, h, divS, binS, okF64, fmt64, w64, toV]
      exact ⟨ha, hb⟩) trivial rfl

/-! The same with the right operand first (§6.5.16.2p3). -/

theorem radd32_ok (h : F.p "__safecc_fp_add" = some addS) :
    POk F Core.radd32 (wrapS "radd32" .uint [.uint, .uint]) :=
  wrap2 (fun b a => Ieee.add binary32 a b) rfl (by decide) (.inl rfl) toV_uint (fun _ _ => rfl)
    fun b a hb ha => wp_body hF (by
      have ha := lt32 ha; have hb := lt32 hb
      have hw := add_width fits32.shape (w32 ▸ ha) (w32 ▸ hb)
      rw [w32] at hw
      vc [Core.radd32, h, addS, binS, okF32, fmt32, w32, toV, Nat.mod_eq_of_lt hw]
      exact ⟨ha, hb⟩) trivial rfl

theorem rsub32_ok (h : F.p "__safecc_fp_add" = some addS) :
    POk F Core.rsub32 (wrapS "rsub32" .uint [.uint, .uint]) :=
  wrap2 (fun b a => Ieee.sub binary32 a b) rfl (by decide) (.inl rfl) toV_uint (fun _ _ => rfl)
    fun b a hb ha => wp_body hF (by
      have ha := lt32 ha; have hb := lt32 hb
      have hn := neg_width fits32.shape (w32 ▸ hb)
      have hw := add_width fits32.shape (w32 ▸ ha) hn
      rw [w32] at hw hn
      vc [Core.rsub32, h, addS, binS, okF32, fmt32, w32, toV, xor32 hb, Nat.mod_eq_of_lt hw,
        sub_eq fits32.shape]
      exact ⟨ha, hn⟩) trivial rfl

theorem rmul32_ok (h : F.p "__safecc_fp_mul" = some mulS) :
    POk F Core.rmul32 (wrapS "rmul32" .uint [.uint, .uint]) :=
  wrap2 (fun b a => Ieee.mul binary32 a b) rfl (by decide) (.inl rfl) toV_uint (fun _ _ => rfl)
    fun b a hb ha => wp_body hF (by
      have ha := lt32 ha; have hb := lt32 hb
      have hw := mul_width fits32.shape a b
      rw [w32] at hw
      vc [Core.rmul32, h, mulS, binS, okF32, fmt32, w32, toV, Nat.mod_eq_of_lt hw]
      exact ⟨ha, hb⟩) trivial rfl

theorem rdiv32_ok (h : F.p "__safecc_fp_div" = some divS) :
    POk F Core.rdiv32 (wrapS "rdiv32" .uint [.uint, .uint]) :=
  wrap2 (fun b a => Ieee.div binary32 a b) rfl (by decide) (.inl rfl) toV_uint (fun _ _ => rfl)
    fun b a hb ha => wp_body hF (by
      have ha := lt32 ha; have hb := lt32 hb
      have hw := div_width fits32.shape a b
      rw [w32] at hw
      vc [Core.rdiv32, h, divS, binS, okF32, fmt32, w32, toV, Nat.mod_eq_of_lt hw]
      exact ⟨ha, hb⟩) trivial rfl

theorem radd64_ok (h : F.p "__safecc_fp_add" = some addS) :
    POk F Core.radd64 (wrapS "radd64" .ullong [.ullong, .ullong]) :=
  wrap2 (fun b a => Ieee.add binary64 a b) rfl (by decide) (.inr rfl) toV_ullong (fun _ _ => rfl)
    fun b a hb ha => wp_body hF (by
      have ha := lt64 ha; have hb := lt64 hb
      vc [Core.radd64, h, addS, binS, okF64, fmt64, w64, toV]
      exact ⟨ha, hb⟩) trivial rfl

theorem rsub64_ok (h : F.p "__safecc_fp_add" = some addS) :
    POk F Core.rsub64 (wrapS "rsub64" .ullong [.ullong, .ullong]) :=
  wrap2 (fun b a => Ieee.sub binary64 a b) rfl (by decide) (.inr rfl) toV_ullong (fun _ _ => rfl)
    fun b a hb ha => wp_body hF (by
      have ha := lt64 ha; have hb := lt64 hb
      have hn := neg_width fits64.shape (w64 ▸ hb)
      rw [w64] at hn
      vc [Core.rsub64, h, addS, binS, okF64, fmt64, w64, toV, xor64 hb, sub_eq fits64.shape]
      exact ⟨ha, hn⟩) trivial rfl

theorem rmul64_ok (h : F.p "__safecc_fp_mul" = some mulS) :
    POk F Core.rmul64 (wrapS "rmul64" .ullong [.ullong, .ullong]) :=
  wrap2 (fun b a => Ieee.mul binary64 a b) rfl (by decide) (.inr rfl) toV_ullong (fun _ _ => rfl)
    fun b a hb ha => wp_body hF (by
      have ha := lt64 ha; have hb := lt64 hb
      vc [Core.rmul64, h, mulS, binS, okF64, fmt64, w64, toV]
      exact ⟨ha, hb⟩) trivial rfl

theorem rdiv64_ok (h : F.p "__safecc_fp_div" = some divS) :
    POk F Core.rdiv64 (wrapS "rdiv64" .ullong [.ullong, .ullong]) :=
  wrap2 (fun b a => Ieee.div binary64 a b) rfl (by decide) (.inr rfl) toV_ullong (fun _ _ => rfl)
    fun b a hb ha => wp_body hF (by
      have ha := lt64 ha; have hb := lt64 hb
      vc [Core.rdiv64, h, divS, binS, okF64, fmt64, w64, toV]
      exact ⟨ha, hb⟩) trivial rfl

/-! Comparisons (§6.5.8, §6.5.9), and the test against zero (§6.3.1.2). -/

theorem eq32_ok (h : F.p "__safecc_fp_cmp" = some cmpS) :
    POk F Core.eq32 (wrapS "eq32" .int [.uint, .uint]) :=
  wrap2 (fun a b => if Ieee.eq binary32 a b then 1 else 0) rfl (by decide) (.inl rfl) toV_int
    (fun _ _ => rfl) fun a b ha hb => wp_body hF (by
      have ha := lt32 ha; have hb := lt32 hb
      vc [Core.eq32, h, cmpS, binS, okF32, fmt32, w32, toV, ord_eq]
      exact ⟨ha, hb⟩) trivial rfl

theorem ne32_ok (h : F.p "__safecc_fp_cmp" = some cmpS) :
    POk F Core.ne32 (wrapS "ne32" .int [.uint, .uint]) :=
  wrap2 (fun a b => if !Ieee.eq binary32 a b then 1 else 0) rfl (by decide) (.inl rfl) toV_int
    (fun _ _ => rfl) fun a b ha hb => wp_body hF (by
      have ha := lt32 ha; have hb := lt32 hb
      vc [Core.ne32, h, cmpS, binS, okF32, fmt32, w32, toV, ord_eq]
      exact ⟨ha, hb⟩) trivial rfl

theorem lt32_ok (h : F.p "__safecc_fp_cmp" = some cmpS) :
    POk F Core.lt32 (wrapS "lt32" .int [.uint, .uint]) :=
  wrap2 (fun a b => if Ieee.lt binary32 a b then 1 else 0) rfl (by decide) (.inl rfl) toV_int
    (fun _ _ => rfl) fun a b ha hb => wp_body hF (by
      have ha := lt32 ha; have hb := lt32 hb
      vc [Core.lt32, h, cmpS, binS, okF32, fmt32, w32, toV, ord_lt]
      exact ⟨ha, hb⟩) trivial rfl

theorem le32_ok (h : F.p "__safecc_fp_cmp" = some cmpS) :
    POk F Core.le32 (wrapS "le32" .int [.uint, .uint]) :=
  wrap2 (fun a b => if Ieee.le binary32 a b then 1 else 0) rfl (by decide) (.inl rfl) toV_int
    (fun _ _ => rfl) fun a b ha hb => wp_body hF (by
      have ha := lt32 ha; have hb := lt32 hb
      vc [Core.le32, h, cmpS, binS, okF32, fmt32, w32, toV, ord_le]
      exact ⟨ha, hb⟩) trivial rfl

theorem gt32_ok (h : F.p "__safecc_fp_cmp" = some cmpS) :
    POk F Core.gt32 (wrapS "gt32" .int [.uint, .uint]) :=
  wrap2 (fun a b => if Ieee.lt binary32 b a then 1 else 0) rfl (by decide) (.inl rfl) toV_int
    (fun _ _ => rfl) fun a b ha hb => wp_body hF (by
      have ha := lt32 ha; have hb := lt32 hb
      vc [Core.gt32, h, cmpS, binS, okF32, fmt32, w32, toV, ord_gt fits32.shape]
      exact ⟨ha, hb⟩) trivial rfl

theorem eq64_ok (h : F.p "__safecc_fp_cmp" = some cmpS) :
    POk F Core.eq64 (wrapS "eq64" .int [.ullong, .ullong]) :=
  wrap2 (fun a b => if Ieee.eq binary64 a b then 1 else 0) rfl (by decide) (.inr rfl) toV_int
    (fun _ _ => rfl) fun a b ha hb => wp_body hF (by
      have ha := lt64 ha; have hb := lt64 hb
      vc [Core.eq64, h, cmpS, binS, okF64, fmt64, w64, toV, ord_eq]
      exact ⟨ha, hb⟩) trivial rfl

theorem ne64_ok (h : F.p "__safecc_fp_cmp" = some cmpS) :
    POk F Core.ne64 (wrapS "ne64" .int [.ullong, .ullong]) :=
  wrap2 (fun a b => if !Ieee.eq binary64 a b then 1 else 0) rfl (by decide) (.inr rfl) toV_int
    (fun _ _ => rfl) fun a b ha hb => wp_body hF (by
      have ha := lt64 ha; have hb := lt64 hb
      vc [Core.ne64, h, cmpS, binS, okF64, fmt64, w64, toV, ord_eq]
      exact ⟨ha, hb⟩) trivial rfl

theorem lt64_ok (h : F.p "__safecc_fp_cmp" = some cmpS) :
    POk F Core.lt64 (wrapS "lt64" .int [.ullong, .ullong]) :=
  wrap2 (fun a b => if Ieee.lt binary64 a b then 1 else 0) rfl (by decide) (.inr rfl) toV_int
    (fun _ _ => rfl) fun a b ha hb => wp_body hF (by
      have ha := lt64 ha; have hb := lt64 hb
      vc [Core.lt64, h, cmpS, binS, okF64, fmt64, w64, toV, ord_lt]
      exact ⟨ha, hb⟩) trivial rfl

theorem le64_ok (h : F.p "__safecc_fp_cmp" = some cmpS) :
    POk F Core.le64 (wrapS "le64" .int [.ullong, .ullong]) :=
  wrap2 (fun a b => if Ieee.le binary64 a b then 1 else 0) rfl (by decide) (.inr rfl) toV_int
    (fun _ _ => rfl) fun a b ha hb => wp_body hF (by
      have ha := lt64 ha; have hb := lt64 hb
      vc [Core.le64, h, cmpS, binS, okF64, fmt64, w64, toV, ord_le]
      exact ⟨ha, hb⟩) trivial rfl

theorem gt64_ok (h : F.p "__safecc_fp_cmp" = some cmpS) :
    POk F Core.gt64 (wrapS "gt64" .int [.ullong, .ullong]) :=
  wrap2 (fun a b => if Ieee.lt binary64 b a then 1 else 0) rfl (by decide) (.inr rfl) toV_int
    (fun _ _ => rfl) fun a b ha hb => wp_body hF (by
      have ha := lt64 ha; have hb := lt64 hb
      vc [Core.gt64, h, cmpS, binS, okF64, fmt64, w64, toV, ord_gt fits64.shape]
      exact ⟨ha, hb⟩) trivial rfl

theorem ge32_ok (h : F.p "__safecc_fp_cmp" = some cmpS) :
    POk F Core.ge32 (wrapS "ge32" .int [.uint, .uint]) :=
  wrap2 (fun a b => if Ieee.le binary32 b a then 1 else 0) rfl (by decide) (.inl rfl) toV_int
    (fun _ _ => rfl) fun a b ha hb => by
      have ha := lt32 ha; have hb := lt32 hb
      have hr := ord_range (Ieee.cmp binary32 a b)
      refine wp_block (by decide) ?_
      vc [Core.ge32, toV]
      refine wp_let hF 2 (.i32 (ordI (Ieee.cmp binary32 a b))) (by
        vc [h, cmpS, binS, okF32, fmt32, w32]; omega) ?_
      vc
      refine wp_ret hF _ ⟨by vc, rfl, by vc⟩ ⟨?_, rfl⟩
      vc
      simp only [ord_ge fits32.shape, decide_eq_true_eq]

theorem ge64_ok (h : F.p "__safecc_fp_cmp" = some cmpS) :
    POk F Core.ge64 (wrapS "ge64" .int [.ullong, .ullong]) :=
  wrap2 (fun a b => if Ieee.le binary64 b a then 1 else 0) rfl (by decide) (.inr rfl) toV_int
    (fun _ _ => rfl) fun a b ha hb => by
      have ha := lt64 ha; have hb := lt64 hb
      have hr := ord_range (Ieee.cmp binary64 a b)
      refine wp_block (by decide) ?_
      vc [Core.ge64, toV]
      refine wp_let hF 2 (.i32 (ordI (Ieee.cmp binary64 a b))) (by
        vc [h, cmpS, binS, okF64, fmt64, w64]; omega) ?_
      vc
      refine wp_ret hF _ ⟨by vc, rfl, by vc⟩ ⟨?_, rfl⟩
      vc
      simp only [ord_ge fits64.shape, decide_eq_true_eq]

theorem nz32_ok : POk F Core.nz32 (wrapS "nz32" .int [.uint]) :=
  wrap1 rfl (by decide) toV_int fun a ta ha r hr => by
    obtain ⟨n, rfl⟩ := hasU32 ta
    simp only [V.val, Elab.Fp.evalInt, Elab.Fp.ofBool, Int.toNat_natCast, Option.some.injEq,
      Prod.mk.injEq, true_and] at hr
    subst hr
    have hm : n &&& 2147483647 = magF binary32 n := and_mask (n := 31) (by decide)
    refine ⟨trivial, wp_body hF ?_ trivial rfl⟩
    vc [Core.nz32, toV, nonzero_eq fits32.shape, hm]

theorem nz64_ok : POk F Core.nz64 (wrapS "nz64" .int [.ullong]) :=
  wrap1 rfl (by decide) toV_int fun a ta ha r hr => by
    obtain ⟨n, rfl⟩ := hasU64 ta
    simp only [V.val, Elab.Fp.evalInt, Elab.Fp.ofBool, Int.toNat_natCast, Option.some.injEq,
      Prod.mk.injEq, true_and] at hr
    subst hr
    have hm : n &&& 9223372036854775807 = magF binary64 n := and_mask (n := 63) (by decide)
    refine ⟨trivial, wp_body hF ?_ trivial rfl⟩
    vc [Core.nz64, toV, nonzero_eq fits64.shape, hm]

/-! Conversions between the formats (§6.3.1.5). -/

theorem f2d_ok (h : F.p "__safecc_fp_conv" = some convS) :
    POk F Core.f2d (wrapS "f2d" .ullong [.uint]) :=
  wrap1 rfl (by decide) toV_ullong fun a ta ha r hr => by
    obtain ⟨n, rfl⟩ := hasU32 ta
    simp only [V.val, Elab.Fp.evalInt, Int.toNat_natCast, Option.some.injEq,
      Prod.mk.injEq, true_and] at hr
    subst hr
    refine ⟨trivial, wp_body hF ?_ trivial rfl⟩
    vc [Core.f2d, toV, h, convS, okF32, okF64, fmt32, fmt64, w32]
    exact ha

theorem d2f_ok (h : F.p "__safecc_fp_conv" = some convS) :
    POk F Core.d2f (wrapS "d2f" .uint [.ullong]) :=
  wrap1 rfl (by decide) toV_uint fun a ta ha r hr => by
    obtain ⟨n, rfl⟩ := hasU64 ta
    simp only [V.val, Elab.Fp.evalInt, Int.toNat_natCast, Option.some.injEq,
      Prod.mk.injEq, true_and] at hr
    subst hr
    have hw := convert_width (f := binary64) fits32.shape n
    rw [w32] at hw
    refine ⟨trivial, wp_body hF ?_ trivial rfl⟩
    vc [Core.d2f, toV, h, convS, okF32, okF64, fmt32, fmt64, w64, Nat.mod_eq_of_lt hw]
    exact ha

/-! Conversions to the integer types, where the integer has a value there
(§6.3.1.4p1). -/

theorem f2i_ok (h : F.p "__safecc_fp_toint" = some tointS) :
    POk F Core.f2i (wrapS "f2i" .llong [.uint]) :=
  wrap1 rfl (by decide) toV_llong fun a ta ha r hr => by
    obtain ⟨n, rfl⟩ := hasU32 ta
    simp only [V.val, Elab.Fp.evalInt, Int.toNat_natCast] at hr
    obtain ⟨v, hv, hr⟩ := Option.bind_eq_some_iff.1 hr
    split at hr
    · rename_i hb
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hr
      subst hr
      have e := tointR_eq fits32 hv (by omega) (by omega)
      refine ⟨trivial, wp_body hF ?_ trivial rfl⟩
      vc [Core.f2i, toV, h, tointS, okF32, fmt32, w32]
      exact ⟨ha, by rw [e]; exact bmod_mod hb⟩
    · cases hr

theorem d2i_ok (h : F.p "__safecc_fp_toint" = some tointS) :
    POk F Core.d2i (wrapS "d2i" .llong [.ullong]) :=
  wrap1 rfl (by decide) toV_llong fun a ta ha r hr => by
    obtain ⟨n, rfl⟩ := hasU64 ta
    simp only [V.val, Elab.Fp.evalInt, Int.toNat_natCast] at hr
    obtain ⟨v, hv, hr⟩ := Option.bind_eq_some_iff.1 hr
    split at hr
    · rename_i hb
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hr
      subst hr
      have e := tointR_eq fits64 hv (by omega) (by omega)
      refine ⟨trivial, wp_body hF ?_ trivial rfl⟩
      vc [Core.d2i, toV, h, tointS, okF64, fmt64, w64]
      exact ⟨ha, by rw [e]; exact bmod_mod hb⟩
    · cases hr

theorem f2u_ok (h : F.p "__safecc_fp_toint" = some tointS) :
    POk F Core.f2u (wrapS "f2u" .ullong [.uint]) :=
  wrap1 rfl (by decide) toV_ullong fun a ta ha r hr => by
    obtain ⟨n, rfl⟩ := hasU32 ta
    simp only [V.val, Elab.Fp.evalInt, Int.toNat_natCast] at hr
    obtain ⟨v, hv, hr⟩ := Option.bind_eq_some_iff.1 hr
    split at hr
    · rename_i hb
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hr
      subst hr
      have e := tointR_eq fits32 hv (by omega) (by omega)
      refine ⟨trivial, wp_body hF ?_ trivial rfl⟩
      vc [Core.f2u, toV, h, tointS, okF32, fmt32, w32]
      exact ⟨ha, by omega⟩
    · cases hr

theorem d2u_ok (h : F.p "__safecc_fp_toint" = some tointS) :
    POk F Core.d2u (wrapS "d2u" .ullong [.ullong]) :=
  wrap1 rfl (by decide) toV_ullong fun a ta ha r hr => by
    obtain ⟨n, rfl⟩ := hasU64 ta
    simp only [V.val, Elab.Fp.evalInt, Int.toNat_natCast] at hr
    obtain ⟨v, hv, hr⟩ := Option.bind_eq_some_iff.1 hr
    split at hr
    · rename_i hb
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hr
      subst hr
      have e := tointR_eq fits64 hv (by omega) (by omega)
      refine ⟨trivial, wp_body hF ?_ trivial rfl⟩
      vc [Core.d2u, toV, h, tointS, okF64, fmt64, w64]
      exact ⟨ha, by omega⟩
    · cases hr

/-! Conversions from the integer types (§6.3.1.4p2). -/

theorem i2f_ok (h : F.p "__safecc_fp_ofint" = some ofintS) :
    POk F Core.i2f (wrapS "i2f" .uint [.llong]) :=
  wrap1 rfl (by decide) toV_uint fun a ta ha r hr => by
    obtain ⟨n, rfl⟩ := hasI64 ta
    simp only [V.val, Elab.Fp.evalInt, Option.some.injEq, Prod.mk.injEq, true_and] at hr
    subst hr
    have hw := round_width fits32.shape (n < 0) n.natAbs 0 false
    rw [w32] at hw
    refine ⟨trivial, wp_body hF ?_ trivial rfl⟩
    vc [Core.i2f, toV, h, ofintS, okF32, fmt32]
    unfold Ieee.ofInt
    exact ⟨ha, hw⟩

theorem i2d_ok (h : F.p "__safecc_fp_ofint" = some ofintS) :
    POk F Core.i2d (wrapS "i2d" .ullong [.llong]) :=
  wrap1 rfl (by decide) toV_ullong fun a ta ha r hr => by
    obtain ⟨n, rfl⟩ := hasI64 ta
    simp only [V.val, Elab.Fp.evalInt, Option.some.injEq, Prod.mk.injEq, true_and] at hr
    subst hr
    refine ⟨trivial, wp_body hF ?_ trivial rfl⟩
    vc [Core.i2d, toV, h, ofintS, okF64, fmt64]
    exact ha

theorem u2f_ok (h : F.p "__safecc_fp_round" = some roundS) :
    POk F Core.u2f (wrapS "u2f" .uint [.ullong]) :=
  wrap1 rfl (by decide) toV_uint fun a ta ha r hr => by
    obtain ⟨n, rfl⟩ := hasU64 ta
    simp only [V.val, Elab.Fp.evalInt, Option.some.injEq, Prod.mk.injEq, true_and] at hr
    subst hr
    have hw := round_width fits32.shape false n 0 false
    rw [w32] at hw
    have e : Ieee.ofInt binary32 n = Ieee.round binary32 false n 0 := by
      unfold Ieee.ofInt; rw [show decide ((n : Int) < 0) = false by simp]; rfl
    refine ⟨trivial, wp_body hF ?_ trivial rfl⟩
    vc [Core.u2f, toV, h, roundS, okF32, fmt32, e, Nat.mod_eq_of_lt hw]
    exact ha

theorem u2d_ok (h : F.p "__safecc_fp_round" = some roundS) :
    POk F Core.u2d (wrapS "u2d" .ullong [.ullong]) :=
  wrap1 rfl (by decide) toV_ullong fun a ta ha r hr => by
    obtain ⟨n, rfl⟩ := hasU64 ta
    simp only [V.val, Elab.Fp.evalInt, Option.some.injEq, Prod.mk.injEq, true_and] at hr
    subst hr
    have e : Ieee.ofInt binary64 n = Ieee.round binary64 false n 0 := by
      unfold Ieee.ofInt; rw [show decide ((n : Int) < 0) = false by simp]; rfl
    refine ⟨trivial, wp_body hF ?_ trivial rfl⟩
    vc [Core.u2d, toV, h, roundS, okF64, fmt64, e]
    exact ha

end wrap

end safecc.Front.Fp
