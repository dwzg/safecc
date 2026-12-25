-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Checked
import safecc.Front.Fp.Correct128

/-!
# The checked conversions from `long double` to integer types

As `safecc.Front.Fp.Checked`, for `q2ic` and `q2uc` (C17 §6.3.1.4p1). The limits of
the integer type (`Elab.Fp.limPos`, `Elab.Fp.limNeg`) are encodings of 128 bits, so the
functions take them in words: the high half of the first, whose low half is
zero, and both halves of the second.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Interp safecc.C.Ieee
open safecc.Front.Elab.Fp (limPos limNeg)

/-- Whether the encoding with the halves `lo` and `hi` is within the limits that the
functions take. -/
def QIn (lo hi p n l : Nat) : Prop :=
  if hi / 2 ^ 63 = 0 then hi % 2 ^ 63 < p else hi % 2 ^ 63 < n ∨ hi % 2 ^ 63 = n ∧ lo < l

instance {lo hi p n l : Nat} : Decidable (QIn lo hi p n l) := by unfold QIn; infer_instance

/-- The limits in words are the limits. -/
theorem qIn_iff {a P N : Nat} (ha : a < 2 ^ 128) (hP : P % 2 ^ 64 = 0) :
    QIn (a % 2 ^ 64) (a / 2 ^ 64) (P / 2 ^ 64) (N / 2 ^ 64) (N % 2 ^ 64) ↔
      magF binary128 a < if signF binary128 a = 0 then P else N := by
  have e1 : magF binary128 a = a % 2 ^ 127 := rfl
  have e2 : signF binary128 a = a / 2 ^ 127 % 2 := rfl
  rw [e1, e2]
  unfold QIn
  by_cases h : a / 2 ^ 127 % 2 = 0
  · rw [ite_eq_left (by omega), ite_eq_left h]; omega
  · rw [ite_eq_right (by omega), ite_eq_right h]; omega

/-- The low half of the first limit is zero. -/
theorem limPos_low (sg : Bool) (w : Nat) : limPos binary128 sg w % 2 ^ 64 = 0 := by
  unfold limPos
  rw [show binary128.mbits = 48 + 64 from rfl, Nat.pow_add, ← Nat.mul_assoc]
  exact Nat.mul_mod_left _ _

/-! ## The functions, on operands within the limits -/

/-- The type of `q2ic` and `q2uc`, and of `in128`. -/
def ckqTy (res : IntKind) : CType := .function (.int res) [ldTy, .int .ullong, .int .ullong, .int .ullong] false

/-- `__safecc_fp_in128`. -/
def inqS : PFn where
  ty := ckqTy .int
  pre
    | [.agg lo hi, .u64 p, .u64 n, .u64 l] =>
      lo < 2 ^ 64 ∧ hi < 2 ^ 64 ∧ p < 2 ^ 64 ∧ n < 2 ^ 64 ∧ l < 2 ^ 64
    | _ => False
  val
    | [.agg lo hi, .u64 p, .u64 n, .u64 l] => ofProp (QIn lo hi p n l)
    | _ => .i32 0

/-- The specification of a checked conversion: that of the conversion `r`, for
operands within the limits. -/
def ckqS (r : Nat → V) (res : IntKind) : PFn where
  ty := ckqTy res
  pre
    | [.agg lo hi, .u64 p, .u64 n, .u64 l] =>
      (lo < 2 ^ 64 ∧ hi < 2 ^ 64 ∧ p < 2 ^ 64 ∧ n < 2 ^ 64 ∧ l < 2 ^ 64) ∧ QIn lo hi p n l
    | _ => False
  val
    | [.agg lo hi, .u64 _, .u64 _, .u64 _] => r (ldN lo hi)
    | _ => .i32 0

/-- What `q2i` and `q2u` give. -/
def q2iV (x : Nat) : V := .i64 (Int.bmod (tointQ x) 18446744073709551616)
def q2uV (x : Nat) : V := .u64 (tointQ x)

section wraps

variable {F : Fns} (hF : F.Sep)
include hF

theorem in128_ok (h1 : F.p "__safecc_fp_lo128" = some loS) (h2 : F.p "__safecc_fp_hi128" = some hiS) :
    POk F Core.in128 inqS := by
  refine ⟨rfl, by decide, fun args hpre => ?_⟩
  unfold inqS at hpre
  simp only at hpre
  split at hpre
  · rename_i lo hi p n l
    obtain ⟨a1, a2, a3, a4, a5⟩ := hpre
    refine ⟨by simp [V.flat], ⟨trivial, trivial, trivial, trivial, trivial⟩, trivial, trivial, ?_⟩
    simp only [inqS]
    unfold Core.in128
    refine wp_block (by decide) ?_
    vc
    refine wp_let hF 4 (.u64 lo) (by vc [h1, loS, ldTy]; exact ⟨a1, a2⟩) ?_
    vc
    refine wp_let hF 5 (.u64 hi) (by vc [h2, hiS, ldTy]; exact ⟨a1, a2⟩) ?_
    vc
    refine wp_let hF 6 (.u64 (hi % 2 ^ 63)) (by
      vc; exact and_mask (n := 63) (by decide)) ?_
    vc
    refine wp_ifret hF (¬ hi / 2 ^ 63 = 0) (ofProp (QIn lo hi p n l)) (by vc) (fun h => ⟨?_, rfl, rfl⟩) (fun h => ?_)
    · have e : QIn lo hi p n l ↔ (hi % 2 ^ 63 < n ∨ hi % 2 ^ 63 = n ∧ lo < l) := by
        unfold QIn; rw [ite_eq_right h]
      simp only [Nat.reducePow] at e
      vc [e]
    · refine wp_ret hF (ofProp (QIn lo hi p n l)) ?_ ⟨rfl, rfl⟩
      have e : QIn lo hi p n l ↔ hi % 2 ^ 63 < p := by
        unfold QIn; rw [ite_eq_left (Classical.not_not.1 h)]
      simp only [Nat.reducePow] at e
      vc [e]
  · exact hpre.elim

/-- A checked conversion, within the limits. -/
theorem ckq_ok {fd : FunDef} {g : String} {res : IntKind} {r : Nat → V}
    (hty : fd.type = ckqTy res) (hp : fd.params = [("a", ldTy), ("ph", .int .ullong), ("nh", .int .ullong), ("nl", .int .ullong)])
    (hb : fd.body = .block [] (.seq (.expr (.call (.function (.int .int) [.int .int] false)
        (.funcAddr "__safecc_fp_chk") [.call (ckqTy .int) (.funcAddr "__safecc_fp_in128")
          [.load ldTy (.var "a"), .load (.int .ullong) (.var "ph"), .load (.int .ullong) (.var "nh"),
            .load (.int .ullong) (.var "nl")]]))
      (.return (some (.call (.function (.int res) [ldTy] false) (.funcAddr g) [.load ldTy (.var "a")])))))
    (hr : ∀ x, (r x).hasTy (.int res) ∧ (r x).flat)
    (h1 : F.p "__safecc_fp_chk" = some chkS) (h2 : F.p "__safecc_fp_in128" = some inqS)
    (h3 : F.p g = some (unQ r (.int res))) : POk F fd (ckqS r res) := by
  have hret : fd.ret = .int res := by
    unfold Fun.type ckqTy at hty; injection hty
  refine ⟨hty.symm, by unfold parsOk; rw [hp]; decide, fun args hpre => ?_⟩
  unfold ckqS at hpre
  simp only at hpre
  split at hpre
  · rename_i lo hi p n l
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := hpre
    refine ⟨by simp [V.flat], by rw [hp]; exact ⟨trivial, trivial, trivial, trivial, trivial⟩, by rw [hret]; exact (hr _).1,
      (hr _).2, ?_⟩
    rw [hb, hp]
    refine wp_block (by decide) ?_
    refine ck_wp hF h1 ?_ ?_ (v := r (ldN lo hi)) (hr _).2 ⟨rfl, rfl⟩
    · have e : ofProp (QIn lo hi p n l) = .i32 1 := by simp [ofProp, a6]
      vc [h2, inqS, ldTy, ckqTy, e]
      exact ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩
    · vc [h3, unQ, ldTy]
      exact ⟨a1, a2⟩
  · exact hpre.elim

end wraps

variable {ctx : Ctx Stmt}

/-! ## The calls -/

/-- The checked conversion to the kind `res`: its function, and the conversion it calls. -/
def ckqFn : IntKind → FunDef
  | .llong => Core.q2ic
  | _ => Core.q2uc

/-- A call of a checked conversion of the program: within the limits it returns what
the conversion does, and outside it applies a division by zero. -/
theorem ckq_calls (hd : DmOk ctx.dm) (hL : LdOk ctx) {used : List String}
    (hl : ∀ fd ∈ needed used, Linked ctx fd.name fd) {name : String} {res : IntKind} {r : Nat → V}
    (hs : name = "q2ic" ∧ res = .llong ∧ r = q2iV ∨ name = "q2uc" ∧ res = .ullong ∧ r = q2uV) (hu : name ∈ used) :
    CallsP ctx ("__safecc_fp_" ++ name) (ckqS r res) ∧
      ∀ m, Base ctx m → ∀ lo hi p n l : Nat, lo < 2 ^ 64 → hi < 2 ^ 64 → p < 2 ^ 64 → n < 2 ^ 64 → l < 2 ^ 64 →
        ¬ QIn lo hi p n l → ∃ q, ctx.funPtrs.lookup ("__safecc_fp_" ++ name) = some q ∧
          Traps (fun f => callFun ctx f (ckqTy res) (.ptr q)
            [conc [] (.agg lo hi), .int .ullong p, .int .ullong n, .int .ullong l]) m := by
  have C : Has ctx (needed used) := ⟨hd, hl, fun f hf h hh hc => needs_closed _ _ funs_ordered f hf h hh hc⟩
  have E0 : FnsOk ctx (.of [] []) := Fns.of_ok (by simp) (by simp)
  have S0 : (Fns.of [] []).Sep := Fns.of_sep (by simp)
  -- what holds for both
  have key : ∀ {fd bs : FunDef} {g : String}, fd ∈ needed used → fd.name = "__safecc_fp_" ++ name →
      Core.in128 ∈ needed used → Core.chk ∈ needed used →
      fd.type = ckqTy res → fd.params = [("a", ldTy), ("ph", .int .ullong), ("nh", .int .ullong), ("nl", .int .ullong)] →
      fd.body = .block [] (.seq (.expr (.call (.function (.int .int) [.int .int] false)
        (.funcAddr "__safecc_fp_chk") [.call (ckqTy .int) (.funcAddr "__safecc_fp_in128")
          [.load ldTy (.var "a"), .load (.int .ullong) (.var "ph"), .load (.int .ullong) (.var "nh"),
            .load (.int .ullong) (.var "nl")]]))
        (.return (some (.call (.function (.int res) [ldTy] false) (.funcAddr g) [.load ldTy (.var "a")])))) →
      CallsP ctx g (unQ r (.int res)) → (g == "__safecc_fp_chk") = false → (g == "__safecc_fp_in128") = false →
      (∀ x, (r x).hasTy (.int res) ∧ (r x).flat) → bs = bs →
      CallsP ctx ("__safecc_fp_" ++ name) (ckqS r res) ∧
        ∀ m, Base ctx m → ∀ lo hi p n l : Nat, lo < 2 ^ 64 → hi < 2 ^ 64 → p < 2 ^ 64 → n < 2 ^ 64 → l < 2 ^ 64 →
          ¬ QIn lo hi p n l → ∃ q, ctx.funPtrs.lookup ("__safecc_fp_" ++ name) = some q ∧
            Traps (fun f => callFun ctx f (ckqTy res) (.ptr q)
              [conc [] (.agg lo hi), .int .ullong p, .int .ullong n, .int .ullong l]) m := by
    intro fd bs g m1 hn m3 m2 hty hp hb h3 g1 g2 hr _
    have c1 : CallsP ctx "__safecc_fp_chk" chkS := (chk_ok S0).calls E0 hd (hl _ m2)
    have c2 : CallsP ctx "__safecc_fp_in128" inqS := by
      have k1 := C.lo128_calls hL (C.closed _ m3 _ (by mem) (by decide))
      have k2 := C.hi128_calls hL (C.closed _ m3 _ (by mem) (by decide))
      exact (in128_ok (F := .of [("__safecc_fp_lo128", loS), ("__safecc_fp_hi128", hiS)] []) (Fns.of_sep (by simp))
        rfl rfl).calls (Fns.of_ok (by simpa using ⟨k1, k2⟩) (by simp)) hd (hl _ m3) (.inr hL)
    obtain ⟨F, e1, e2, e3, e4, e5⟩ := of3 (g := "__safecc_fp_in128") c1 c2 h3 (by decide) g1 g2
    have hret : fd.ret = .int res := by unfold Fun.type ckqTy at hty; injection hty
    rw [← hn]
    refine ⟨(ckq_ok e2 hty hp hb hr e3 e4 e5).calls e1 hd (hl _ m1) (.inr hL) (by rw [hret]; simp),
      fun m hm lo hi p n l a1 a2 a3 a4 a5 hq => ?_⟩
    rw [← hty]
    refine call_traps e1 hd (fd := fd) (hl _ m1) (by unfold parsOk; rw [hp]; decide) (.inr hL) hm
      (args := [.agg lo hi, .u64 p, .u64 n, .u64 l]) (by rw [hp]; exact ⟨trivial, trivial, trivial, trivial, trivial⟩)
      (by simpa [V.good] using ⟨⟨a1, a2⟩, a3, a4, a5⟩) fun env ρ fr m' hE hr' => ?_
    rw [hb]
    rw [hp] at hE hr'
    refine ck_traps hd (hl _ m2) e1 (S := ⟨[], cells [("a", ldTy), ("ph", .int .ullong), ("nh", .int .ullong),
      ("nl", .int .ullong)] [.agg lo hi, .u64 p, .u64 n, .u64 l]⟩) hE hr' ?_
    have e : ofProp (QIn lo hi p n l) = .i32 0 := by simp [ofProp, hq]
    vc [e4, inqS, ldTy, ckqTy, e]
    exact ⟨⟨a1, a2, a3, a4, a5⟩, hq⟩
  have M : ∀ (fd : FunDef), fd ∈ Core.funs → fd.name = "__safecc_fp_" ++ name → fd ∈ needed used :=
    fun fd hfd he => needs_mem _ _ _ hfd (by rw [he]; exact List.mem_map_of_mem hu)
  rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have m1 := M Core.q2ic (by mem) rfl
    have m4 := C.closed _ m1 Core.q2i (by mem) (by decide)
    obtain ⟨F, k1, k2⟩ := one (C.q2u_calls hL (C.closed _ m4 _ (by mem) (by decide)))
      fun hF h => q2i_ok hF h
    exact key (bs := Core.q2i) (g := "__safecc_fp_q2i") m1 rfl (C.closed _ m1 _ (by mem) (by decide))
      (C.closed _ m1 _ (by mem) (by decide)) rfl rfl rfl (k2.calls k1 hd (hl _ m4) (.inr hL)) (by decide) (by decide)
      (fun _ => ⟨trivial, trivial⟩) rfl
  · have m1 := M Core.q2uc (by mem) rfl
    exact key (bs := Core.q2u) (g := "__safecc_fp_q2u") m1 rfl (C.closed _ m1 _ (by mem) (by decide))
      (C.closed _ m1 _ (by mem) (by decide)) rfl rfl rfl
      (C.q2u_calls hL (C.closed _ m1 _ (by mem) (by decide))) (by decide) (by decide)
      (fun _ => ⟨trivial, trivial⟩) rfl

/-- The function that the elaborator calls for a conversion of a `long double`. -/
def ckNameQ (dm : DataModel) (k : IntKind) : String := if viaKind dm k = .llong then "q2ic" else "q2uc"

/-- **The checked conversions from `long double` to integer types** (§6.3.1.4p1). As
`fp_checked`, for a program that has the structure that holds a `long double`
(`LdOk`) and the function that the elaborator calls for the integer kind `k`. A call
of it for the encoding `a` and the limits of `k` returns the integral part `v` of the
number, if it is a value of `k`, and leaves the memory as it was (`After`); where the
number has none, and for an infinity and a NaN, it applies a division by zero
(§6.5.5p5), where the checked semantics ends the program with the trap status; or there
is no room for an object or a frame. -/
theorem fp_checked128 (hd : DmOk ctx.dm) (hL : LdOk ctx) {used : List String}
    (hl : ∀ fd ∈ needed used, Linked ctx fd.name fd) {k : IntKind} (hk : 1 ≤ ctx.dm.width k ∧ ctx.dm.width k ≤ 64)
    (hu : ckNameQ ctx.dm k ∈ used) {a : Nat} (ha : a < 2 ^ 128) :
    let res := viaKind ctx.dm k
    let ps := limPos binary128 (ctx.dm.isSigned k) (ctx.dm.width k)
    let ng := limNeg binary128 (ctx.dm.isSigned k) (ctx.dm.width k)
    let call := fun fuel p => callFun ctx fuel
      (.function (.int res) [ldTy, .int .ullong, .int .ullong, .int .ullong] false) (.ptr p)
      [ldVal a, .int .ullong (ps / 2 ^ 64 : Nat), .int .ullong (ng / 2 ^ 64 : Nat), .int .ullong (ng % 2 ^ 64 : Nat)]
    ∃ p, ctx.funPtrs.lookup ("__safecc_fp_" ++ ckNameQ ctx.dm k) = some p ∧ ∀ m, Base ctx m → ∃ N,
      (∀ fuel, N ≤ fuel → call fuel p m = .error .outOfMemory) ∨
      (∃ v m', Ieee.toInt binary128 a = some v ∧ ctx.dm.inRange k v ∧
        (∀ fuel, N ≤ fuel → call fuel p m = .ok (.int res v, m')) ∧ After m m') ∨
      ((¬ ∃ v, Ieee.toInt binary128 a = some v ∧ ctx.dm.inRange k v) ∧
        ∀ fuel, N ≤ fuel → call fuel p m = .error (.ub .divByZero)) := by
  intro res ps ng call
  have hb : ctx.dm.width k ≤ binary128.bias := Nat.le_trans hk.2 (by decide)
  have hlt := lim_lt shape128 (ctx.dm.isSigned k) hk.1 hb
  rw [w128] at hlt
  have hp1 : ps / 2 ^ 64 < 2 ^ 64 := by have := hlt.1; omega
  have hn1 : ng / 2 ^ 64 < 2 ^ 64 := by have := hlt.2; omega
  have hn2 : ng % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have a1 : a % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have a2 : a / 2 ^ 64 < 2 ^ 64 := by omega
  have hlim := lim_iffF shape128 (a := a) (sg := ctx.dm.isSigned k) hk.1 hb
  simp only [← inRange_iff] at hlim
  rw [← qIn_iff ha (limPos_low _ _)] at hlim
  obtain ⟨r, hs, hv⟩ : ∃ r, (ckNameQ ctx.dm k = "q2ic" ∧ res = .llong ∧ r = q2iV ∨
      ckNameQ ctx.dm k = "q2uc" ∧ res = .ullong ∧ r = q2uV) ∧
      ∀ v, Ieee.toInt binary128 a = some v → ctx.dm.inRange k v → conc [] (r a) = .int res v := by
    have p1 : (2 : Int) ^ (ctx.dm.width k - 1) ≤ 2 ^ 63 := by
      have := pow_le (show ctx.dm.width k - 1 ≤ 63 by omega); exact_mod_cast this
    by_cases h : (ctx.dm.isSigned k || decide (ctx.dm.width k < 64)) = true
    · have hr : res = .llong := by show viaKind _ _ = _; unfold viaKind; rw [ite_eq_left h]
      refine ⟨q2iV, .inl ⟨by unfold ckNameQ; rw [show viaKind ctx.dm k = .llong from hr]; rfl, hr, rfl⟩,
        fun v hv hin => ?_⟩
      have hin := (inRange_iff ctx.dm k v).1 hin
      have hbd : -2 ^ 63 ≤ v ∧ v < 2 ^ 63 := by
        split at hin
        · omega
        · rename_i hsg
          have hw : ctx.dm.width k < 64 := by simpa [hsg] using h
          have p2 : (2 : Int) ^ ctx.dm.width k ≤ 2 ^ 63 := by
            have := pow_le (show ctx.dm.width k ≤ 63 by omega); exact_mod_cast this
          omega
      rw [hr]
      show Value.int .llong _ = _
      rw [tointQ_eq hv, bmod_mod hbd]
    · have hr : res = .ullong := by show viaKind _ _ = _; unfold viaKind; rw [ite_eq_right h]
      refine ⟨q2uV, .inr ⟨by unfold ckNameQ; rw [show viaKind ctx.dm k = .ullong from hr]; rfl, hr, rfl⟩,
        fun v hv hin => ?_⟩
      have hin := (inRange_iff ctx.dm k v).1 hin
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at h
      rw [h.1, show ctx.dm.width k = 64 by omega] at hin
      simp only [Bool.false_eq_true, ite_false] at hin
      rw [hr]
      show Value.int .ullong _ = _
      rw [tointQ_eq hv, Int.emod_eq_of_lt hin.1 hin.2]
  obtain ⟨hc, ht⟩ := ckq_calls hd hL hl hs hu
  have hag : conc [] (.agg (a % 2 ^ 64) (a / 2 ^ 64)) = ldVal a := conc_ldV [] a
  by_cases h : QIn (a % 2 ^ 64) (a / 2 ^ 64) (ps / 2 ^ 64) (ng / 2 ^ 64) (ng % 2 ^ 64)
  · obtain ⟨v, hv1, hr⟩ := hlim.1 h
    obtain ⟨p, hp, hcall⟩ := hc
    refine ⟨p, hp, fun m hm => ?_⟩
    have := hcall m m.frames [] [] m (.start hm)
      [.agg (a % 2 ^ 64) (a / 2 ^ 64), .u64 (ps / 2 ^ 64), .u64 (ng / 2 ^ 64), .u64 (ng % 2 ^ 64)]
      ⟨⟨a1, a2, hp1, hn1, hn2⟩, h⟩ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨⟨a1, a2⟩, hp1, hn1, hn2⟩)
    have e : conc [] ((ckqS r res).val [.agg (a % 2 ^ 64) (a / 2 ^ 64), .u64 (ps / 2 ^ 64), .u64 (ng / 2 ^ 64),
        .u64 (ng % 2 ^ 64)]) = .int res v := by
      show conc [] (r (ldN _ _)) = _
      rw [ldN_words]; exact hv v hv1 hr
    rw [e] at this
    simp only [List.map_cons, List.map_nil, hag] at this
    obtain ⟨N, h | ⟨r, m', h, rfl, -, h'⟩⟩ := this
    · exact ⟨N, .inl h⟩
    · exact ⟨N, .inr (.inl ⟨v, m', hv1, hr, h, h'.done rfl⟩)⟩
  · obtain ⟨p, hp, -⟩ := id hc
    refine ⟨p, hp, fun m hm => ?_⟩
    obtain ⟨q, hq, N, h' | h'⟩ := ht m hm _ _ _ _ _ a1 a2 hp1 hn1 hn2 h
    all_goals rw [hp] at hq; cases hq; rw [hag] at h'
    · exact ⟨N, .inl h'⟩
    · exact ⟨N, .inr (.inr ⟨fun hx => h (hlim.2 hx), h'⟩)⟩

end safecc.Front.Fp
