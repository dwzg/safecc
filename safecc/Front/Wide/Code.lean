-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Spec

/-!
# The functions on 64-bit integers do what their specifications say

One theorem for each function of `safecc.Front.Wide.Core`.
-/

namespace safecc.Front.Wide

open safecc.C

/-- Computes the conditions and values of a body in a state given as a
list of objects. -/
macro "vc" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp [wp, wpX, ok, oks, ev, evs,
  readV, writeV, Store.set, params, HV.cell, HV.ty, Cell.ty, Cell.new, HV.bin, HV.cmp, HV.cast, HV.un, HV.num,
  HV.sel, opU, shU, cmpU, cmpP, inI32, okTy, List.lookup, U, I, S, tag, DataModel.ArithOp.isShift, ofProp, HV.truth,
  -Int.natCast_ediv, -Int.natCast_emod, -Int.natCast_pow, $ts,*])

theorem fnOk {F : Fns} {fd : FunDef} {s : HFn} (h1 : s.ty = fd.type) (h2 : (fd.params.map (·.1)).Nodup)
    (h3 : fd.ret ≠ .void) (h4 : ∀ d ∈ fd.params, okTy d.2 = true)
    (h : ∀ args, s.pre args → args.map HV.ty = fd.params.map (·.2) ∧ (s.val args).ty = fd.ret ∧
      wp F fd.body (params fd.params args []) fun o _ => o = .ret (s.val args)) : FnOk F fd s :=
  ⟨h1, h2, h3, fun args ha => ⟨(h args ha).1, h4, (h args ha).2⟩⟩

theorem un_ok {fd : FunDef} {t : CType} {f : Nat → HV} (h1 : (unS t f).ty = fd.type)
    (h2 : (fd.params.map (·.1)).Nodup) (h3 : fd.ret ≠ .void) (h4 : fd.params.map (·.2) = [S])
    (h : ∀ a b, a < 4294967296 → b < 4294967296 → (f (a + 4294967296 * b)).ty = t ∧
      wp F fd.body (params fd.params [.l a b] []) fun o _ => o = .ret (f (a + 4294967296 * b))) :
    FnOk F fd (unS t f) := by
  have ht : t = fd.ret := by simp only [unS, Fun.type, CType.function.injEq] at h1; exact h1.1
  refine fnOk h1 h2 h3 (fun d hd => ?_) (fun args ha => ?_)
  · have : d.2 ∈ fd.params.map (·.2) := List.mem_map.2 ⟨d, hd, rfl⟩
    rw [h4] at this; simp only [List.mem_singleton] at this; rw [this]; rfl
  · match args, ha with
    | [.l a b], ha => exact ⟨by rw [h4]; rfl, by rw [← ht]; exact (h a b ha.1 ha.2).1, (h a b ha.1 ha.2).2⟩

theorem bin_ok {fd : FunDef} {t : CType} {P : Nat → Nat → Prop} {f : Nat → Nat → HV}
    (h1 : (binS t P f).ty = fd.type)
    (h2 : (fd.params.map (·.1)).Nodup) (h3 : fd.ret ≠ .void) (h4 : fd.params.map (·.2) = [S, S])
    (h : ∀ a b c d, a < 4294967296 → b < 4294967296 → c < 4294967296 → d < 4294967296 →
      P (a + 4294967296 * b) (c + 4294967296 * d) →
      (f (a + 4294967296 * b) (c + 4294967296 * d)).ty = t ∧
      wp F fd.body (params fd.params [.l a b, .l c d] [])
        fun o _ => o = .ret (f (a + 4294967296 * b) (c + 4294967296 * d))) :
    FnOk F fd (binS t P f) := by
  have ht : t = fd.ret := by simp only [binS, Fun.type, CType.function.injEq] at h1; exact h1.1
  refine fnOk h1 h2 h3 (fun d hd => ?_) (fun args ha => ?_)
  · have : d.2 ∈ fd.params.map (·.2) := List.mem_map.2 ⟨d, hd, rfl⟩
    rw [h4] at this; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at this; rw [this]; rfl
  · match args, ha with
    | [.l a b, .l c d], ⟨ha, hp⟩ =>
      obtain ⟨k1, k2⟩ := h a b c d ha.1 ha.2.1 ha.2.2.1 ha.2.2.2 hp
      exact ⟨by rw [h4]; rfl, by rw [← ht]; exact k1, k2⟩

theorem sh_ok {fd : FunDef} {f : Nat → Nat → HV} (h1 : (shS f).ty = fd.type)
    (h2 : (fd.params.map (·.1)).Nodup) (h3 : fd.ret ≠ .void) (h4 : fd.params.map (·.2) = [S, U])
    (h : ∀ a b n, a < 4294967296 → b < 4294967296 → n < 64 → (f (a + 4294967296 * b) n).ty = S ∧
      wp F fd.body (params fd.params [.l a b, .u n] []) fun o _ => o = .ret (f (a + 4294967296 * b) n)) :
    FnOk F fd (shS f) := by
  have ht : S = fd.ret := by simp only [shS, Fun.type, CType.function.injEq] at h1; exact h1.1
  refine fnOk h1 h2 h3 (fun d hd => ?_) (fun args ha => ?_)
  · have : d.2 ∈ fd.params.map (·.2) := List.mem_map.2 ⟨d, hd, rfl⟩
    rw [h4] at this; simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e <;> rw [e] <;> rfl
  · match args, ha with
    | [.l a b, .u n], ha =>
      obtain ⟨k1, k2⟩ := h a b n ha.1 ha.2.1 ha.2.2
      exact ⟨by rw [h4]; rfl, by rw [← ht]; exact k1, k2⟩

theorem shR_ok {fd : FunDef} {P : Nat → Nat → Prop} {f : Nat → Nat → HV} (h1 : (shR P f).ty = fd.type)
    (h2 : (fd.params.map (·.1)).Nodup) (h3 : fd.ret ≠ .void) (h4 : fd.params.map (·.2) = [U, S])
    (h : ∀ a b n, a < 4294967296 → b < 4294967296 → n < 4294967296 → P (a + 4294967296 * b) n →
      (f (a + 4294967296 * b) n).ty = S ∧
      wp F fd.body (params fd.params [.u n, .l a b] []) fun o _ => o = .ret (f (a + 4294967296 * b) n)) :
    FnOk F fd (shR P f) := by
  have ht : S = fd.ret := by simp only [shR, Fun.type, CType.function.injEq] at h1; exact h1.1
  refine fnOk h1 h2 h3 (fun d hd => ?_) (fun args ha => ?_)
  · have : d.2 ∈ fd.params.map (·.2) := List.mem_map.2 ⟨d, hd, rfl⟩
    rw [h4] at this; simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e <;> rw [e] <;> rfl
  · match args, ha with
    | [.u n, .l a b], ha =>
      obtain ⟨k1, k2⟩ := h a b n ha.1.1 ha.1.2.1 ha.1.2.2 ha.2
      exact ⟨by rw [h4]; rfl, by rw [← ht]; exact k1, k2⟩

/-- The parameters of a shift, in the order of the operands or the other way round. -/
def ShEnv (a b n : Nat) (E : Store) : Prop :=
  E = params [("a", S), ("n", U)] [.l a b, .u n] [] ∨ E = params [("n", U), ("a", S)] [.u n, .l a b] []

theorem pr_eq {x a b : Nat} (ha : a < 4294967296) (h : x = a + 4294967296 * b) : HV.l a b = pr x := by
  unfold pr; congr 1 <;> omega

theorem ite_congr' {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then (1 : Int) else 0) = if q then 1 else 0 := by simp [h]

theorem mk_ok : FnOk F Core.mk
    { ty := .function S [U, U] false
      pre := fun | [.u a, .u b] => a < 4294967296 ∧ b < 4294967296 | _ => False
      val := fun | [.u a, .u b] => .l a b | _ => .i 0 } := by
  refine fnOk rfl (by decide) (by decide) (by decide) fun args ha => ?_
  match args, ha with
  | [.u a, .u b], ha => exact ⟨rfl, rfl, by vc [Core.mk]⟩

theorem lo_ok : FnOk F Core.lo (unS U fun x => .u (x % 4294967296)) :=
  un_ok rfl (by decide) (by decide) rfl fun a b ha hb => ⟨rfl, by vc [Core.lo]; omega⟩

theorem nz_ok : FnOk F Core.nz (unS I fun x => ofProp (x ≠ 0)) :=
  un_ok rfl (by decide) (by decide) rfl fun a b ha hb => ⟨rfl, by
    vc [Core.nz]
    exact ite_congr' ⟨fun h h1 h2 => h h1 (by omega), fun h h1 h2 => h h1 (by omega)⟩⟩

theorem sext_ok : FnOk F Core.sext
    { ty := .function S [I] false
      pre := fun | [.i z] => inI32 z | _ => False
      val := fun | [.i z] => pr (rep z) | _ => .i 0 } := by
  refine fnOk rfl (by decide) (by decide) (by decide) fun args ha => ?_
  match args, ha with
  | [.i z], ha =>
    refine ⟨rfl, rfl, ?_⟩
    vc [Core.sext]
    refine pr_eq (by omega) ?_
    unfold rep; unfold inI32 at ha
    split <;> omega

theorem zext_ok : FnOk F Core.zext
    { ty := .function S [U] false
      pre := fun | [.u n] => n < 4294967296 | _ => False
      val := fun | [.u n] => pr n | _ => .i 0 } := by
  refine fnOk rfl (by decide) (by decide) (by decide) fun args ha => ?_
  match args, ha with
  | [.u n], ha =>
    refine ⟨rfl, rfl, ?_⟩
    vc [Core.zext]
    exact pr_eq ha (by omega)

theorem add_ok : FnOk F Core.add (binS S (fun _ _ => True) fun x y => pr ((x + y) % 18446744073709551616)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd _ => ⟨rfl, by
    vc [Core.add]
    refine pr_eq (by omega) ?_
    split <;> omega⟩

theorem sub_ok : FnOk F Core.sub (binS S (fun _ _ => True) fun x y =>
    pr ((x + 18446744073709551616 - y) % 18446744073709551616)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd _ => ⟨rfl, by
    vc [Core.sub]
    refine pr_eq (by omega) ?_
    split <;> omega⟩

theorem and_pr {a b c d : Nat} (ha : a < 4294967296) (hc : c < 4294967296) :
    (a + 4294967296 * b) &&& (c + 4294967296 * d) = (a &&& c) + 4294967296 * (b &&& d) := by
  have h1 := Nat.and_mod_two_pow (a := a + 4294967296 * b) (b := c + 4294967296 * d) (n := 32)
  have h2 := Nat.and_div_two_pow (a := a + 4294967296 * b) (b := c + 4294967296 * d) (n := 32)
  rw [show (a + 4294967296 * b) % 2 ^ 32 = a by omega, show (c + 4294967296 * d) % 2 ^ 32 = c by omega] at h1
  rw [show (a + 4294967296 * b) / 2 ^ 32 = b by omega, show (c + 4294967296 * d) / 2 ^ 32 = d by omega] at h2
  omega

theorem or_pr {a b c d : Nat} (ha : a < 4294967296) (hc : c < 4294967296) :
    (a + 4294967296 * b) ||| (c + 4294967296 * d) = (a ||| c) + 4294967296 * (b ||| d) := by
  have h1 := Nat.or_mod_two_pow (a := a + 4294967296 * b) (b := c + 4294967296 * d) (n := 32)
  have h2 := Nat.or_div_two_pow (a := a + 4294967296 * b) (b := c + 4294967296 * d) (n := 32)
  rw [show (a + 4294967296 * b) % 2 ^ 32 = a by omega, show (c + 4294967296 * d) % 2 ^ 32 = c by omega] at h1
  rw [show (a + 4294967296 * b) / 2 ^ 32 = b by omega, show (c + 4294967296 * d) / 2 ^ 32 = d by omega] at h2
  omega

theorem xor_pr {a b c d : Nat} (ha : a < 4294967296) (hc : c < 4294967296) :
    (a + 4294967296 * b) ^^^ (c + 4294967296 * d) = (a ^^^ c) + 4294967296 * (b ^^^ d) := by
  have h1 := Nat.xor_mod_two_pow (a := a + 4294967296 * b) (b := c + 4294967296 * d) (n := 32)
  have h2 := Nat.xor_div_two_pow (a := a + 4294967296 * b) (b := c + 4294967296 * d) (n := 32)
  rw [show (a + 4294967296 * b) % 2 ^ 32 = a by omega, show (c + 4294967296 * d) % 2 ^ 32 = c by omega] at h1
  rw [show (a + 4294967296 * b) / 2 ^ 32 = b by omega, show (c + 4294967296 * d) / 2 ^ 32 = d by omega] at h2
  omega

theorem and_lt {a c : Nat} (ha : a < 4294967296) : a &&& c < 4294967296 :=
  Nat.lt_of_le_of_lt Nat.and_le_left ha
theorem or_lt {a c : Nat} (ha : a < 4294967296) (hc : c < 4294967296) : a ||| c < 4294967296 :=
  Nat.or_lt_two_pow (n := 32) ha hc
theorem xor_lt {a c : Nat} (ha : a < 4294967296) (hc : c < 4294967296) : a ^^^ c < 4294967296 :=
  Nat.xor_lt_two_pow (n := 32) ha hc

theorem band_ok : FnOk F Core.band (binS S (fun _ _ => True) fun x y => pr (x &&& y)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd _ => ⟨rfl, by
    vc [Core.band]
    exact pr_eq (and_lt ha) (and_pr ha hc)⟩

theorem bor_ok : FnOk F Core.bor (binS S (fun _ _ => True) fun x y => pr (x ||| y)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd _ => ⟨rfl, by
    vc [Core.bor]
    exact pr_eq (or_lt ha hc) (or_pr ha hc)⟩

theorem bxor_ok : FnOk F Core.bxor (binS S (fun _ _ => True) fun x y => pr (x ^^^ y)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd _ => ⟨rfl, by
    vc [Core.bxor]
    exact pr_eq (xor_lt ha hc) (xor_pr ha hc)⟩

theorem neg_ok : FnOk F Core.neg (unS S fun x => pr ((18446744073709551616 - x) % 18446744073709551616)) :=
  un_ok rfl (by decide) (by decide) rfl fun a b ha hb => ⟨rfl, by
    vc [Core.neg]
    refine pr_eq (by omega) ?_
    split <;> omega⟩

theorem bnot_ok : FnOk F Core.bnot (unS S fun x => pr (18446744073709551615 - x)) :=
  un_ok rfl (by decide) (by decide) rfl fun a b ha hb => ⟨rfl, by
    vc [Core.bnot]
    exact pr_eq (by omega) (by omega)⟩

theorem eq_ok : FnOk F Core.eq (binS I (fun _ _ => True) fun x y => ofProp (x = y)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd _ => ⟨rfl, by
    vc [Core.eq]; exact ite_congr' (by omega)⟩

theorem ne_ok : FnOk F Core.ne (binS I (fun _ _ => True) fun x y => ofProp (x ≠ y)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd _ => ⟨rfl, by
    vc [Core.ne]
    split <;> split <;> omega⟩

theorem ltu_ok : FnOk F Core.ltu (binS I (fun _ _ => True) fun x y => ofProp (x < y)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd _ => ⟨rfl, by
    vc [Core.ltu]; exact ite_congr' (by omega)⟩

theorem F_ltu : F "__safecc_ll_ltu" = some (binS I (fun _ _ => True) fun x y => ofProp (x < y)) := rfl
theorem F_lts : F "__safecc_ll_lts" = some (binS I (fun _ _ => True) fun x y => ofProp (sgn x < sgn y)) := rfl

theorem leu_ok : FnOk F Core.leu (binS I (fun _ _ => True) fun x y => ofProp (x ≤ y)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd _ => ⟨rfl, by
    vc [Core.leu, F_ltu, binS, ha, hb, hc, hd]⟩

theorem gtu_ok : FnOk F Core.gtu (binS I (fun _ _ => True) fun x y => ofProp (x > y)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd _ => ⟨rfl, by
    vc [Core.gtu, F_ltu, binS, ha, hb, hc, hd]⟩

theorem geu_ok : FnOk F Core.geu (binS I (fun _ _ => True) fun x y => ofProp (x ≥ y)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd _ => ⟨rfl, by
    vc [Core.geu, F_ltu, binS, ha, hb, hc, hd]⟩

theorem sgn_pr {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) :
    sgn (a + 4294967296 * b) = if b < 2147483648 then (a : Int) + 4294967296 * b
      else (a : Int) + 4294967296 * b - 18446744073709551616 := by
  unfold sgn; split <;> split <;> omega

/-- The sign bit turned, `x ^ 0x80000000`. -/
theorem xor_sign {b : Nat} (hb : b < 4294967296) :
    b ^^^ 2147483648 = if b < 2147483648 then b + 2147483648 else b - 2147483648 := by
  have h1 := Nat.xor_mod_two_pow (a := b) (b := 2147483648) (n := 31)
  have h2 := Nat.xor_div_two_pow (a := b) (b := 2147483648) (n := 31)
  rw [show 2147483648 % 2 ^ 31 = 0 by decide, Nat.xor_zero] at h1
  rw [show 2147483648 / 2 ^ 31 = 1 by decide] at h2
  split
  · rw [show b / 2 ^ 31 = 0 by omega] at h2; simp at h2; omega
  · rw [show b / 2 ^ 31 = 1 by omega] at h2; simp at h2; omega

theorem lts_ok : FnOk F Core.lts (binS I (fun _ _ => True) fun x y => ofProp (sgn x < sgn y)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd _ => ⟨rfl, by
    vc [Core.lts]
    refine ite_congr' ?_
    rw [sgn_pr ha hb, sgn_pr hc hd, xor_sign hb, xor_sign hd]
    split <;> split <;> omega⟩

theorem les_ok : FnOk F Core.les (binS I (fun _ _ => True) fun x y => ofProp (sgn x ≤ sgn y)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd _ => ⟨rfl, by
    vc [Core.les, F_lts, binS, ha, hb, hc, hd]⟩

theorem gts_ok : FnOk F Core.gts (binS I (fun _ _ => True) fun x y => ofProp (sgn x > sgn y)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd _ => ⟨rfl, by
    vc [Core.gts, F_lts, binS, ha, hb, hc, hd]⟩

theorem ges_ok : FnOk F Core.ges (binS I (fun _ _ => True) fun x y => ofProp (sgn x ≥ sgn y)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd _ => ⟨rfl, by
    vc [Core.ges, F_lts, binS, ha, hb, hc, hd]⟩

/-! ## Shifts -/

/-- The two parts of a word do not overlap. -/
theorem or_add {x y n : Nat} (h : y < 2 ^ n) : x * 2 ^ n ||| y = x * 2 ^ n + y := by
  rw [Nat.mul_comm]; exact (Nat.two_pow_add_eq_or_of_lt h x).symm

theorem pow_split {n : Nat} (h : n ≤ 32) : 2 ^ n * 2 ^ (32 - n) = 4294967296 := by
  rw [← Nat.pow_add, show n + (32 - n) = 32 by omega]

/-- `x << n` for `0 < n < 32`: the low word, and the high word, which gets
the high bits of the low one. -/
theorem shl_words {a b n : Nat} (ha : a < 4294967296) (hb : b < 4294967296) (hn : n < 32) :
    (a + 4294967296 * b) * 2 ^ n % 18446744073709551616 = a * 2 ^ n % 4294967296 +
      4294967296 * ((b * 2 ^ n % 4294967296) ||| (a / 2 ^ (32 - n))) := by
  have hp := pow_split (show n ≤ 32 by omega)
  have hP : 0 < 2 ^ n := Nat.two_pow_pos n
  have hQ : 0 < 2 ^ (32 - n) := Nat.two_pow_pos _
  have e1 : b * 2 ^ n % 4294967296 = (b % 2 ^ (32 - n)) * 2 ^ n := by
    rw [← hp, Nat.mul_comm (2 ^ n), Nat.mul_mod_mul_right]
  have hlt : a / 2 ^ (32 - n) < 2 ^ n := by
    rw [Nat.div_lt_iff_lt_mul hQ, hp]; exact ha
  rw [e1, or_add hlt, ← e1]
  have e2 : a * 2 ^ n / 4294967296 = a / 2 ^ (32 - n) := by
    rw [← hp, Nat.mul_comm (2 ^ n), Nat.mul_div_mul_right _ _ hP]
  have e3 : (b * 2 ^ n) % 4294967296 + a / 2 ^ (32 - n) < 4294967296 := by
    rw [e1]
    have h1 := Nat.mod_lt b hQ
    have : (b % 2 ^ (32 - n) + 1) * 2 ^ n ≤ 2 ^ (32 - n) * 2 ^ n := Nat.mul_le_mul_right _ h1
    rw [Nat.mul_comm (2 ^ (32 - n)), hp, Nat.add_mul] at this
    omega
  rw [Nat.add_mul, Nat.mul_assoc]
  generalize b * 2 ^ n = B at *
  generalize a * 2 ^ n = A at *
  rw [← e2] at e3 ⊢
  omega

theorem shl_wp {a b n : Nat} {E : Store} (hE : ShEnv a b n E) (ha : a < 4294967296) (hb : b < 4294967296) (hn : n < 64) :
    wp F Core.shl.body E fun o _ => o = .ret (pr ((a + 4294967296 * b) * 2 ^ n % 18446744073709551616)) := by
  rcases hE with rfl | rfl <;>
  · vc [Core.shl]
    refine ⟨fun h => ?_, fun h => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
    · subst h; exact pr_eq ha (by omega)
    · have e : (n + 4294967264) % 4294967296 = n - 32 := by omega
      rw [e]
      refine ⟨by omega, pr_eq (by decide) ?_⟩
      have : (a + 4294967296 * b) * 2 ^ n = 4294967296 * (a * 2 ^ (n - 32)) +
          18446744073709551616 * (b * 2 ^ (n - 32)) := by
        rw [show 2 ^ n = 4294967296 * 2 ^ (n - 32) by
          rw [show n = 32 + (n - 32) by omega, Nat.pow_add, show 32 + (n - 32) - 32 = n - 32 by omega]]
        generalize 2 ^ (n - 32) = q
        rw [Nat.add_mul, Nat.mul_left_comm a, Nat.mul_assoc 4294967296 b, Nat.mul_left_comm b, ← Nat.mul_assoc 4294967296 4294967296]
      rw [this]; omega
    · have e : (32 + 4294967296 - n) % 4294967296 = 32 - n := by omega
      rw [e]
      exact ⟨by omega, ⟨by omega, by omega⟩, pr_eq (by omega) (shl_words ha hb (by omega))⟩

theorem shl_ok : FnOk F Core.shl (shS fun x n => pr (x * 2 ^ n % 18446744073709551616)) :=
  sh_ok rfl (by decide) (by decide) rfl fun _ _ _ ha hb hn => ⟨rfl, shl_wp (.inl rfl) ha hb hn⟩

theorem rshl_ok : FnOk F Core.rshl (shR (fun _ n => n < 64) fun x n => pr (x * 2 ^ n % 18446744073709551616)) :=
  shR_ok rfl (by decide) (by decide) rfl fun _ _ _ ha hb _ hn => ⟨rfl, shl_wp (.inr rfl) ha hb hn⟩

/-- `x >> n` for `0 < n < 32`. -/
theorem shr_words {a b n : Nat} (ha : a < 4294967296) (hn : n ≤ 32) :
    (a + 4294967296 * b) / 2 ^ n = (a / 2 ^ n ||| b * 2 ^ (32 - n) % 4294967296) +
      4294967296 * (b / 2 ^ n) := by
  have hp := pow_split hn
  have hP : 0 < 2 ^ n := Nat.two_pow_pos n
  have hlt : a / 2 ^ n < 2 ^ (32 - n) := by
    rw [Nat.div_lt_iff_lt_mul hP, Nat.mul_comm, hp]; exact ha
  have e1 : b * 2 ^ (32 - n) % 4294967296 = (b % 2 ^ n) * 2 ^ (32 - n) := by
    rw [← hp, Nat.mul_mod_mul_right]
  have e2 : 4294967296 * b = b * 2 ^ (32 - n) * 2 ^ n := by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (32 - n)), hp, Nat.mul_comm]
  rw [e1, Nat.or_comm, or_add hlt, e2, Nat.add_mul_div_right _ _ hP]
  have e3 : b * 2 ^ (32 - n) = b % 2 ^ n * 2 ^ (32 - n) + 4294967296 * (b / 2 ^ n) := by
    conv => lhs; rw [← Nat.div_add_mod b (2 ^ n)]
    rw [Nat.add_mul, Nat.mul_comm (2 ^ n) (b / 2 ^ n), Nat.mul_assoc, hp, Nat.mul_comm (b / 2 ^ n)]
    omega
  omega

theorem or_bound {a b n : Nat} (ha : a < 4294967296) : (a / 2 ^ n ||| b % 4294967296) < 4294967296 :=
  or_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) ha) (Nat.mod_lt _ (by decide))

theorem shr_big {a b n : Nat} (ha : a < 4294967296) (h : 32 ≤ n) :
    (a + 4294967296 * b) / 2 ^ n = b / 2 ^ (n - 32) := by
  rw [show n = 32 + (n - 32) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
    show 32 + (n - 32) - 32 = n - 32 by omega]
  congr 1
  show _ / 4294967296 = _
  omega

theorem shr_wp {a b n : Nat} {E : Store} (hE : ShEnv a b n E) (ha : a < 4294967296) (hb : b < 4294967296) (hn : n < 64) :
    wp F Core.shr.body E fun o _ => o = .ret (pr ((a + 4294967296 * b) / 2 ^ n)) := by
  rcases hE with rfl | rfl <;>
  · vc [Core.shr]
    refine ⟨fun h => ?_, fun h => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
    · subst h; exact pr_eq ha (by simp)
    · have e : (n + 4294967264) % 4294967296 = n - 32 := by omega
      rw [e]
      refine ⟨by omega, pr_eq (Nat.lt_of_le_of_lt (Nat.div_le_self ..) hb) ?_⟩
      rw [shr_big ha h1]; omega
    · have e : (32 + 4294967296 - n) % 4294967296 = 32 - n := by omega
      rw [e]
      exact ⟨⟨by omega, by omega⟩, by omega, pr_eq (or_bound ha) (shr_words ha (by omega))⟩

theorem shr_ok : FnOk F Core.shr (shS fun x n => pr (x / 2 ^ n)) :=
  sh_ok rfl (by decide) (by decide) rfl fun _ _ _ ha hb hn => ⟨rfl, shr_wp (.inl rfl) ha hb hn⟩

theorem rshr_ok : FnOk F Core.rshr (shR (fun _ n => n < 64) fun x n => pr (x / 2 ^ n)) :=
  shR_ok rfl (by decide) (by decide) rfl fun _ _ _ ha hb _ hn => ⟨rfl, shr_wp (.inr rfl) ha hb hn⟩

/-- A quotient of a negative number, from the quotient of the number
`2^128` greater. -/
theorem rep_neg {x n : Nat} (hx : x < 18446744073709551616) (hs : 9223372036854775808 ≤ x) (hn : n < 64) :
    rep (sgn x / 2 ^ n) = (x + 18446744073709551616 * 18446744073709551615) / 2 ^ n % 18446744073709551616 := by
  have hP : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
  have e1 : sgn x = ((x + 18446744073709551616 * 18446744073709551615 : Nat) : Int) +
      (-(18446744073709551616 * 2 ^ (64 - n)) : Int) * 2 ^ n := by
    have : (2 : Int) ^ (64 - n) * 2 ^ n = 18446744073709551616 := by
      rw [← Int.pow_add, show 64 - n + n = 64 by omega]; rfl
    rw [Int.neg_mul, Int.mul_assoc, this]
    unfold sgn; split <;> omega
  unfold rep
  rw [e1, Int.add_mul_ediv_right _ _ (by omega)]
  have e2 : (((x + 18446744073709551616 * 18446744073709551615 : Nat) : Int) / 2 ^ n) =
      (((x + 18446744073709551616 * 18446744073709551615) / 2 ^ n : Nat) : Int) := by simp
  rw [e2]
  generalize (x + 18446744073709551616 * 18446744073709551615) / 2 ^ n = q
  generalize (2 : Int) ^ (64 - n) = r
  omega

theorem rep_pos {x n : Nat} (hs : x < 9223372036854775808) : rep (sgn x / 2 ^ n) = x / 2 ^ n := by
  have := Nat.div_le_self x (2 ^ n)
  have e2 : ((x : Int) / 2 ^ n) = ((x / 2 ^ n : Nat) : Int) := by simp
  unfold rep sgn
  rw [ite_eq_left hs, e2]
  generalize x / 2 ^ n = q at *
  omega

theorem mod_mul_add (a b c : Nat) : (a + 4294967296 * b) * c % 4294967296 = a * c % 4294967296 := by
  rw [Nat.add_mul, Nat.mul_assoc]; omega

theorem ones_div {m : Nat} (hm : m ≤ 32) : (18446744073709551615 / 2 ^ m) % 4294967296 = 4294967295 := by
  have hP : 0 < 2 ^ m := Nat.two_pow_pos m
  have hQ : 0 < 2 ^ (32 - m) := Nat.two_pow_pos _
  have hp := pow_split hm
  have : 18446744073709551615 / 2 ^ m = 4294967296 * 2 ^ (32 - m) - 1 := by
    rw [Nat.div_eq_iff hP]
    have e : 4294967296 * 2 ^ (32 - m) * 2 ^ m = 18446744073709551616 := by
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (32 - m)), hp]
    have h1 : 1 ≤ 4294967296 * 2 ^ (32 - m) := by omega
    rw [Nat.sub_mul, e]
    omega
  rw [this]; omega

theorem sar_wp {a b n : Nat} {E : Store} (hE : ShEnv a b n E) (ha : a < 4294967296) (hb : b < 4294967296) (hn : n < 64) :
    wp F Core.sar.body E fun o _ => o = .ret (pr (rep (sgn (a + 4294967296 * b) / 2 ^ n))) := by
  rcases hE with rfl | rfl <;>
  · vc [Core.sar]
    by_cases hs : 2147483648 ≤ b
    · rw [rep_neg (by omega) (by omega) hn]
      simp only [hs, ite_true]
      have ex : a + 4294967296 * b + 18446744073709551616 * 18446744073709551615 =
          a + 4294967296 * (b + 4294967296 * 18446744073709551615) := by omega
      rw [ex]
      refine ⟨fun h => ?_, fun h => ⟨fun h1 => ?_, fun h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩⟩
      · subst h; exact pr_eq ha (by omega)
      · subst h1; exact pr_eq hb (by omega)
      · have e : (n + 4294967264) % 4294967296 = n - 32 := by omega
        have e' : (4294967360 - n) % 4294967296 = 32 - (n - 32) := by omega
        rw [e, e']
        refine ⟨⟨by omega, by omega⟩, pr_eq (or_bound hb) ?_⟩
        rw [shr_big ha (by omega), shr_words hb (show n - 32 ≤ 32 by omega),
          show (18446744073709551615 : Nat) = 4294967295 + 4294967296 * 4294967295 by decide, mod_mul_add]
        have h3 := ones_div (show n - 32 ≤ 32 by omega)
        have h4 := or_bound (n := n - 32) (b := 4294967295 * 2 ^ (32 - (n - 32))) hb
        rw [show (4294967295 + 4294967296 * 4294967295 : Nat) = 18446744073709551615 by decide]
        omega
      · have e' : (4294967328 - n) % 4294967296 = 32 - n := by omega
        rw [e']
        refine ⟨⟨by omega, by omega⟩, pr_eq (or_bound ha) ?_⟩
        rw [shr_words ha h2, mod_mul_add, shr_words hb h2,
          show (18446744073709551615 : Nat) = 4294967295 + 4294967296 * 4294967295 by decide, mod_mul_add]
        have h4 := or_bound (n := n) (b := b * 2 ^ (32 - n)) ha
        have h5 := or_bound (n := n) (b := 4294967295 * 2 ^ (32 - n)) hb
        omega
    · rw [rep_pos (by omega)]
      simp only [hs, ite_false, Nat.zero_mul, Nat.zero_mod, Nat.or_zero]
      refine ⟨fun h => ?_, fun h => ⟨fun h1 => ?_, fun h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩⟩
      · subst h; exact pr_eq ha (by simp)
      · subst h1; exact pr_eq hb (by omega)
      · have e : (n + 4294967264) % 4294967296 = n - 32 := by omega
        have := Nat.div_le_self b (2 ^ (n - 32))
        rw [e]
        exact ⟨⟨by omega, by omega⟩, pr_eq (by omega) (by rw [shr_big ha (by omega)]; omega)⟩
      · have e' : (4294967328 - n) % 4294967296 = 32 - n := by omega
        rw [e']
        exact ⟨⟨by omega, by omega⟩, pr_eq (or_bound ha) (shr_words ha h2)⟩

theorem sar_ok : FnOk F Core.sar (shS fun x n => pr (rep (sgn x / 2 ^ n))) :=
  sh_ok rfl (by decide) (by decide) rfl fun _ _ _ ha hb hn => ⟨rfl, sar_wp (.inl rfl) ha hb hn⟩

theorem rsar_ok : FnOk F Core.rsar (shR (fun _ n => n < 64) fun x n => pr (rep (sgn x / 2 ^ n))) :=
  shR_ok rfl (by decide) (by decide) rfl fun _ _ _ ha hb _ hn => ⟨rfl, sar_wp (.inr rfl) ha hb hn⟩

/-! ## Multiplication -/

theorem and_low (x : Nat) : x &&& 65535 = x % 65536 := Nat.and_two_pow_sub_one_eq_mod x 16

theorem mul_lt16 {a b : Nat} (ha : a < 65536) (hb : b < 65536) : a * b ≤ 4294836225 :=
  Nat.mul_le_mul (show a ≤ 65535 by omega) (show b ≤ 65535 by omega)

/-- The product by parts of 16 bits, as the function computes it. -/
theorem mul_words (a b c d : Nat) (ha : a < 4294967296) (hc : c < 4294967296) :
    (a + 4294967296 * b) * (c + 4294967296 * d) % 18446744073709551616 =
    ((a &&& 65535) * (c &&& 65535) % 4294967296 &&& 65535 |||
        ((a &&& 65535) * (c &&& 65535) % 4294967296 / 65536 + ((a &&& 65535) * (c / 65536) % 4294967296 &&& 65535) +
              (a / 65536 * (c &&& 65535) % 4294967296 &&& 65535)) *
            65536 %
          4294967296) + 4294967296 *
      ((a / 65536 * (c / 65536) + (a &&& 65535) * (c / 65536) % 4294967296 / 65536 +
                a / 65536 * (c &&& 65535) % 4294967296 / 65536 +
              ((a &&& 65535) * (c &&& 65535) % 4294967296 / 65536 +
                      ((a &&& 65535) * (c / 65536) % 4294967296 &&& 65535) +
                    (a / 65536 * (c &&& 65535) % 4294967296 &&& 65535)) %
                  4294967296 /
                65536 +
            a * d +
          b * c) %
        4294967296) := by
  simp only [and_low]
  have e : (a + 4294967296 * b) * (c + 4294967296 * d) =
      a * c + 4294967296 * (a * d + b * c) + 18446744073709551616 * (b * d) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm a, Nat.mul_assoc _ b c, Nat.mul_assoc _ b,
      Nat.mul_left_comm b, ← Nat.mul_assoc 4294967296 4294967296]
    omega
  have e' : a * c = a % 65536 * (c % 65536) + 65536 * (a % 65536 * (c / 65536) + a / 65536 * (c % 65536)) +
      4294967296 * (a / 65536 * (c / 65536)) := by
    conv => lhs; rw [← Nat.mod_add_div a 65536, ← Nat.mod_add_div c 65536]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm (a % 65536), Nat.mul_assoc _ (a / 65536) (c % 65536),
      Nat.mul_assoc _ (a / 65536), Nat.mul_left_comm (a / 65536), ← Nat.mul_assoc 65536 65536]
    omega
  rw [e, e']
  have h1 := mul_lt16 (Nat.mod_lt a (show 0 < 65536 by decide)) (Nat.mod_lt c (show 0 < 65536 by decide))
  have h2 := mul_lt16 (Nat.mod_lt a (show 0 < 65536 by decide)) (show c / 65536 < 65536 by omega)
  have h3 := mul_lt16 (show a / 65536 < 65536 by omega) (Nat.mod_lt c (show 0 < 65536 by decide))
  generalize a % 65536 * (c % 65536) = p at *
  generalize a % 65536 * (c / 65536) = q at *
  generalize a / 65536 * (c % 65536) = r at *
  generalize a / 65536 * (c / 65536) = s at *
  generalize a * d = t at *
  generalize b * c = u at *
  generalize b * d = v at *
  have e3 : ∀ mid, mid * 65536 % 4294967296 = (mid % 65536) * 2 ^ 16 := fun mid => by omega
  rw [e3, Nat.or_comm, or_add (n := 16) (Nat.mod_lt _ (by decide))]
  omega

theorem mul_ok : FnOk F Core.mul (binS S (fun _ _ => True) fun x y => pr (x * y % 18446744073709551616)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd _ => ⟨rfl, by
    vc [Core.mul]
    refine pr_eq ?_ (mul_words a b c d ha hc)
    refine or_lt ?_ (Nat.mod_lt _ (by decide))
    rw [and_low]; omega⟩

/-! ## Division -/

theorem F_sub : F "__safecc_ll_sub" = some (binS S (fun _ _ => True) fun x y =>
    pr ((x + 18446744073709551616 - y) % 18446744073709551616)) := rfl

/-- The high word of a product of words, by parts of 16 bits as the function computes it. -/
theorem mul_hi (e x : Nat) :
    (e / 65536 * (x / 65536) + e % 65536 * (x / 65536) / 65536 + e / 65536 * (x % 65536) / 65536 +
      (e % 65536 * (x % 65536) / 65536 + e % 65536 * (x / 65536) % 65536 + e / 65536 * (x % 65536) % 65536) / 65536)
      = e * x / 4294967296 := by
  have h : e * x = e % 65536 * (x % 65536) + 65536 * (e % 65536 * (x / 65536) + e / 65536 * (x % 65536)) +
      4294967296 * (e / 65536 * (x / 65536)) := by
    conv => lhs; rw [← Nat.mod_add_div e 65536, ← Nat.mod_add_div x 65536]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm (e % 65536), Nat.mul_assoc _ (e / 65536) (x % 65536),
      Nat.mul_assoc _ (e / 65536), Nat.mul_left_comm (e / 65536), ← Nat.mul_assoc 65536 65536]
    omega
  rw [h]
  generalize e % 65536 * (x % 65536) = p
  generalize e % 65536 * (x / 65536) = q
  generalize e / 65536 * (x % 65536) = r
  generalize e / 65536 * (x / 65536) = s
  omega

/-- The estimates of `divu` for a quotient are not too large, and not 0: with a divisor above `2^32`. -/
theorem est_high {r0 r1 x y : Nat} (hx : x < 4294967296) (h : y < r1) :
    1 ≤ r1 / (y + 1) ∧ r1 / (y + 1) * (x + 4294967296 * y) ≤ r0 + 4294967296 * r1 := by
  refine ⟨(Nat.one_le_div_iff (by omega)).2 h, ?_⟩
  have h1 : r1 / (y + 1) * (y + 1) ≤ r1 := Nat.div_mul_le_self ..
  have h2 : r1 / (y + 1) * (x + 4294967296 * y) ≤ r1 / (y + 1) * ((y + 1) * 4294967296) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [← Nat.mul_assoc] at h2
  omega

/-- With a divisor that is one word, and a high word of the remainder that is larger than that of the divisor. -/
theorem est_mid {r0 r1 x : Nat} (hr : r1 < x) (h : x / 65536 < r1) :
    r1 / (x / 65536 + 1) < 65536 ∧ 1 ≤ r1 / (x / 65536 + 1) * 65536 ∧
      r1 / (x / 65536 + 1) * 65536 * x ≤ r0 + 4294967296 * r1 := by
  have h0 : 1 ≤ r1 / (x / 65536 + 1) := (Nat.one_le_div_iff (by omega)).2 h
  have h1 : r1 / (x / 65536 + 1) * (x / 65536 + 1) ≤ r1 := Nat.div_mul_le_self ..
  have h2 : r1 / (x / 65536 + 1) * x ≤ r1 / (x / 65536 + 1) * ((x / 65536 + 1) * 65536) :=
    Nat.mul_le_mul_left _ (by omega)
  refine ⟨Nat.div_lt_of_lt_mul (by omega), by omega, ?_⟩
  rw [← Nat.mul_assoc] at h2
  rw [Nat.mul_right_comm]
  omega

/-- With a smaller one. -/
theorem est_low {r0 r1 x : Nat} (h0 : 0 < r1) (h : r1 ≤ x / 65536) (hx : x < 4294967296) :
    1 ≤ (r1 * 65536 + r0 / 65536) / (x / 65536 + 1) ∧
      (r1 * 65536 + r0 / 65536) / (x / 65536 + 1) * x ≤ r0 + 4294967296 * r1 := by
  refine ⟨(Nat.one_le_div_iff (by omega)).2 (by omega), ?_⟩
  have h1 : (r1 * 65536 + r0 / 65536) / (x / 65536 + 1) * (x / 65536 + 1) ≤ r1 * 65536 + r0 / 65536 :=
    Nat.div_mul_le_self ..
  have h2 : (r1 * 65536 + r0 / 65536) / (x / 65536 + 1) * x ≤
      (r1 * 65536 + r0 / 65536) / (x / 65536 + 1) * ((x / 65536 + 1) * 65536) := Nat.mul_le_mul_left _ (by omega)
  rw [← Nat.mul_assoc] at h2
  omega

/-- `e` times the divisor taken off the remainder, on words. -/
theorem take_off {r0 r1 x y e : Nat} (h0 : r0 < 4294967296) (h1 : r1 < 4294967296)
    (h : e * (x + 4294967296 * y) ≤ r0 + 4294967296 * r1) :
    (r0 + 4294967296 - e * x % 4294967296) % 4294967296 +
      4294967296 * ((((r1 + 4294967296 - e * x / 4294967296) % 4294967296 + 4294967296 - e * y % 4294967296) %
        4294967296 + 4294967296 - if r0 < e * x % 4294967296 then 1 else 0) % 4294967296) =
      r0 + 4294967296 * r1 - e * (x + 4294967296 * y) := by
  rw [Nat.mul_add, Nat.mul_left_comm] at h ⊢
  generalize e * x = p at *
  generalize e * y = q at *
  split <;> omega

/-- Two digits of 16 bits. -/
theorem digits {r0 r1 x : Nat} (h0 : r0 < 4294967296) (hx : x < 65536) (hr : r1 < x) :
    (r1 * 65536 + r0 / 65536) / x * 65536 + ((r1 * 65536 + r0 / 65536) % x * 65536 + r0 % 65536) / x =
      (r0 + 4294967296 * r1) / x ∧ (r1 * 65536 + r0 / 65536) / x < 65536 ∧
      ((r1 * 65536 + r0 / 65536) % x * 65536 + r0 % 65536) / x < 65536 := by
  have hp : 0 < x := by omega
  have key : ∀ T a b : Nat, x * a + b = T → T * 65536 + r0 % 65536 = r0 + 4294967296 * r1 →
      a * 65536 + (b * 65536 + r0 % 65536) / x = (r0 + 4294967296 * r1) / x := fun T a b h1 h2 => by
    have e : r0 + 4294967296 * r1 = (b * 65536 + r0 % 65536) + x * (a * 65536) := by
      rw [← Nat.mul_assoc]; omega
    rw [e, Nat.add_mul_div_left _ _ hp, Nat.add_comm]
  have h2 := Nat.mod_lt (r1 * 65536 + r0 / 65536) hp
  exact ⟨key _ _ _ (Nat.div_add_mod ..) (by omega), Nat.div_lt_of_lt_mul (by omega), Nat.div_lt_of_lt_mul (by omega)⟩

/-- The high word of the product, with the remainders of the words. -/
theorem mul_hi' {e x : Nat} (he : e < 4294967296) (hx : x < 4294967296) :
    (e / 65536 * (x / 65536) + e % 65536 * (x / 65536) % 4294967296 / 65536 +
      e / 65536 * (x % 65536) % 4294967296 / 65536 +
      (e % 65536 * (x % 65536) % 4294967296 / 65536 + e * (x / 65536) % 65536 + e / 65536 * x % 65536) %
        4294967296 / 65536) % 4294967296 = e * x / 4294967296 := by
  have h1 := mul_lt16 (Nat.mod_lt e (show 0 < 65536 by decide)) (Nat.mod_lt x (show 0 < 65536 by decide))
  have h2 := mul_lt16 (Nat.mod_lt e (show 0 < 65536 by decide)) (show x / 65536 < 65536 by omega)
  have h3 := mul_lt16 (show e / 65536 < 65536 by omega) (Nat.mod_lt x (show 0 < 65536 by decide))
  have h4 : e * x / 4294967296 < 4294967296 := by
    have : e * x ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have e1 : e * (x / 65536) % 65536 = e % 65536 * (x / 65536) % 65536 := (Nat.mod_mul_mod ..).symm
  have e2 : e / 65536 * x % 65536 = e / 65536 * (x % 65536) % 65536 := (Nat.mul_mod_mod ..).symm
  have h := mul_hi e x
  rw [e1, e2]
  generalize e % 65536 * (x % 65536) = p at *
  generalize e % 65536 * (x / 65536) = q at *
  generalize e / 65536 * (x % 65536) = r at *
  generalize e / 65536 * (x / 65536) = s at *
  omega

theorem toNat_one {p : Prop} [Decidable p] :
    (((if p then (1 : Int) else 0) % 4294967296).toNat) = if p then 1 else 0 := by split <;> rfl

/-- One turn of the loop of `divu`, with the estimate `E`. -/
theorem div_turn {A R R0 c d k E : Nat} (hc : c < 4294967296) (hk : R ≤ k + 1)
    (hR : A * (c + 4294967296 * d) + R = R0) (h1 : R0 < 4294967296 * (c + 4294967296 * d))
    (h2 : R0 < 18446744073709551616) (hE : 1 ≤ E ∧ E * (c + 4294967296 * d) ≤ R) (hy : 0 < c + 4294967296 * d) :
    ∃ A' R', R' ≤ k ∧ A' * (c + 4294967296 * d) + R' = R0 ∧ (A + E) % 4294967296 = A' ∧
      (((R / 4294967296 + 4294967296 - (E / 65536 * (c / 65536) + E % 65536 * (c / 65536) % 4294967296 / 65536 +
        E / 65536 * (c % 65536) % 4294967296 / 65536 +
        (E % 65536 * (c % 65536) % 4294967296 / 65536 + E * (c / 65536) % 65536 + E / 65536 * c % 65536) %
          4294967296 / 65536) % 4294967296) % 4294967296 + 4294967296 - E * d % 4294967296) % 4294967296 +
        4294967296 - ((if R % 4294967296 < E * c % 4294967296 then (1 : Int) else 0) % 4294967296).toNat) %
        4294967296 = R' / 4294967296 ∧
      (R % 4294967296 + 4294967296 - E * c % 4294967296) % 4294967296 = R' % 4294967296 := by
  have hA : (A + E) * (c + 4294967296 * d) ≤ R0 := by rw [Nat.add_mul]; omega
  have hA' : A + E < 4294967296 := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hA h1)
  have hD : c + 4294967296 * d ≤ E * (c + 4294967296 * d) := Nat.le_mul_of_pos_left _ hE.1
  have h := take_off (r0 := R % 4294967296) (r1 := R / 4294967296) (x := c) (y := d) (e := E) (by omega) (by omega)
    (by rw [Nat.mod_add_div]; exact hE.2)
  rw [Nat.mod_add_div] at h
  rw [mul_hi' (by omega) hc, toNat_one]
  refine ⟨A + E, R - E * (c + 4294967296 * d), by omega, by rw [Nat.add_mul]; omega, Nat.mod_eq_of_lt hA', ?_, ?_⟩
  all_goals
    rw [← h]
    have g1 : ∀ x, x % 4294967296 < 4294967296 := fun x => Nat.mod_lt _ (by decide)
    have g2 := g1 (R % 4294967296 + 4294967296 - E * c % 4294967296)
    generalize (R % 4294967296 + 4294967296 - E * c % 4294967296) % 4294967296 = u at *
    first
      | (rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt g2, Nat.zero_add])
      | (rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt g2])

/-- The objects of `divu` in its loop, with the quotient `b:A` and the remainder `R`. -/
def divSt (a b c d B A R : Nat) (e e0 e1 s t u : Option Nat) : Store :=
  [("q", .l none none), ("u", .u u), ("t", .u t), ("s", .u s), ("e1", .u e1), ("e0", .u e0), ("e", .u e),
   ("b", .u (some B)), ("a", .u (some A)), ("x1", .u (some (c / 65536))), ("x0", .u (some (c % 65536))),
   ("y", .u (some d)), ("x", .u (some c)), ("r1", .u (some (R / 4294967296))), ("r0", .u (some (R % 4294967296))),
   ("d", .l (some c) (some d)), ("n", .l (some a) (some b))]

/-- A statement without the first `n` of its parts. -/
def restS : Nat → Stmt → Stmt
  | n + 1, .seq _ b => restS n b
  | n + 1, .block _ b => restS n b
  | _, s => s

/-- The loop of `divu`, and what follows it. -/
def divLoop : Stmt := restS 17 Core.divu.body

theorem divLoop_wp {a b c d B : Nat} (hc : c < 4294967296) (hd : d < 4294967296) (hy : 0 < c + 4294967296 * d)
    {R0 : Nat} (h1 : R0 < 4294967296 * (c + 4294967296 * d)) (h2 : R0 < 18446744073709551616) :
    wp F divLoop (divSt a b c d B 0 R0 none none none none none none) fun o _ =>
      o = .ret (.l (R0 / (c + 4294967296 * d)) B) := by
  have f1 : ∀ x : Nat, x &&& 65535 = x % 65536 := and_low
  vc [divLoop, restS, Core.divu, f1]
  refine ⟨fun k σ => ∃ A R, R ≤ k ∧ A * (c + 4294967296 * d) + R = R0 ∧
    ∃ e e0 e1 s t u, σ = divSt a b c d B A R e e0 e1 s t u, ?_, ?_⟩
  · exact ⟨R0, 0, R0, Nat.le_refl _, by omega, _, _, _, _, _, _, rfl⟩
  · rintro k _ ⟨A, R, hk, hR, e, e0, e1, s, t, u, rfl⟩
    vc [divSt, f1]
    have hlt : d = 0 → R / 4294967296 < c := fun h => by
      have := Nat.zero_le (A * (c + 4294967296 * d)); omega
    refine ⟨fun h => ⟨k - 1, ?_, fun h0 => ⟨fun _ => ?_, ?_⟩, fun h0 => ⟨⟨fun _ => ?_, fun _ => ⟨fun _ => ?_, fun _ => ?_⟩⟩, ?_⟩⟩,
      fun h h' => ?_⟩
    · omega
    · omega
    · refine div_turn hc (by omega) hR h1 h2 ?_ hy
      split
      · next h3 =>
        rw [Nat.mod_eq_of_lt (show d + 1 < 4294967296 by omega)]
        have := est_high (r0 := R % 4294967296) hc h3
        rwa [Nat.mod_add_div] at this
      · omega
    · omega
    · omega
    · omega
    · refine div_turn hc (by omega) hR h1 h2 ?_ hy
      subst h0
      rw [Nat.mod_eq_of_lt (show c / 65536 + 1 < 4294967296 by omega), Nat.mul_zero, Nat.add_zero]
      split
      · next h3 =>
        rw [Nat.mod_eq_of_lt h3]
        exact ⟨(Nat.one_le_div_iff (by omega)).2 (by omega), Nat.div_mul_le_self ..⟩
      · split
        · next h3 =>
          obtain ⟨g1, g2, g3⟩ := est_mid (r0 := R % 4294967296) (hlt rfl) h3
          rw [Nat.mod_eq_of_lt (by omega)]
          rw [Nat.mod_add_div] at g3
          exact ⟨g2, g3⟩
        · next h3 h4 =>
          have g := est_low (r0 := R % 4294967296) (r1 := R / 4294967296) (by omega) (by omega) hc
          rw [Nat.mod_add_div] at g
          rw [Nat.mod_eq_of_lt (show R / 4294967296 * 65536 < 4294967296 by omega),
            show R / 4294967296 * 65536 = R / 4294967296 * 2 ^ 16 by rfl, or_add (by omega)]
          exact g
    · have hR' : R < c + 4294967296 * d := by omega
      rw [← hR, Nat.mul_comm, Nat.mul_add_div hy, Nat.div_eq_of_lt hR', Nat.add_zero]

/-- The same from the words of the remainder. -/
theorem divLoop_start {a b c d B r0 r1 : Nat} {v : HV} (hc : c < 4294967296) (hd : d < 4294967296)
    (hy : 0 < c + 4294967296 * d) (h0 : r0 < 4294967296) (h1 : r1 < 4294967296) (h2 : d = 0 → r1 < c)
    (hv : .l ((r0 + 4294967296 * r1) / (c + 4294967296 * d)) B = v) :
    wp F divLoop [("q", .l none none), ("u", .u none), ("t", .u none), ("s", .u none), ("e1", .u none), ("e0", .u none),
      ("e", .u none), ("b", .u (some B)), ("a", .u (some 0)), ("x1", .u (some (c / 65536))), ("x0", .u (some (c % 65536))),
      ("y", .u (some d)), ("x", .u (some c)), ("r1", .u (some r1)), ("r0", .u (some r0)),
      ("d", .l (some c) (some d)), ("n", .l (some a) (some b))] fun o _ => o = .ret v := by
  subst hv
  have h := divLoop_wp (a := a) (b := b) (B := B) hc hd hy (R0 := r0 + 4294967296 * r1) (by omega) (by omega)
  rwa [divSt, show (r0 + 4294967296 * r1) / 4294967296 = r1 by omega,
    show (r0 + 4294967296 * r1) % 4294967296 = r0 by omega] at h

theorem divu_ok : FnOk F Core.divu (binS S (fun _ y => y ≠ 0) fun x y => pr (x / y)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd hy => ⟨rfl, by
    have f1 : ∀ x : Nat, x &&& 65535 = x % 65536 := and_low
    have hdiv := Nat.div_le_self (a + 4294967296 * b) (c + 4294967296 * d)
    unfold Core.divu
    generalize h : Stmt.seq (Stmt.for _ _ _) _ = T
    rw [show T = divLoop from h.symm]
    vc [f1]
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · subst h0
      have hc0 : 0 < c := by omega
      have hr := Nat.mod_lt b hc0
      have hb' := Nat.div_le_self b c
      rw [Nat.mul_zero, Nat.add_zero] at hdiv ⊢
      -- the high word of the quotient first
      have hq : (a + 4294967296 * b) / c = (a + 4294967296 * (b % c)) / c + 4294967296 * (b / c) := by
        conv => lhs; rw [← Nat.mod_add_div b c]
        rw [Nat.mul_add, Nat.mul_left_comm, ← Nat.add_assoc, Nat.add_mul_div_left _ _ hc0]
      have hl : (a + 4294967296 * (b % c)) / c < 4294967296 := Nat.div_lt_of_lt_mul (by omega)
      refine ⟨fun h1 => ⟨by omega, ?_⟩, fun h1 => ⟨by omega, fun h2 => ⟨by omega, ?_⟩, fun h2 => ?_⟩⟩
      · subst h1
        have := Nat.div_le_self a c
        exact pr_eq (by omega) (by simp)
      · obtain ⟨g1, g2, g3⟩ := digits ha h2 hr
        have hm := Nat.mod_lt (b % c * 65536 + a / 65536) hc0
        have o1 : (b % c * 65536 % 4294967296 ||| a / 65536) = b % c * 65536 + a / 65536 := by
          rw [Nat.mod_eq_of_lt (by omega)]; exact or_add (n := 16) (by omega)
        have o2 : ∀ u v, u < 65536 → v < 65536 → (u * 65536 % 4294967296 ||| v) = u * 65536 + v := fun u v hu hv => by
          rw [Nat.mod_eq_of_lt (by omega)]; exact or_add (n := 16) hv
        rw [o1, o2 _ (a % 65536) (by omega) (by omega), o2 _ _ g2 g3, g1]
        exact pr_eq hl hq
      · exact divLoop_start hc (by decide) (by omega) ha (by omega) (fun _ => hr)
          (by rw [Nat.mul_zero, Nat.add_zero]; exact pr_eq hl hq)
    · have hl : (a + 4294967296 * b) / (c + 4294967296 * d) < 4294967296 := Nat.div_lt_of_lt_mul (by omega)
      exact divLoop_start hc hd (by omega) ha hb (fun h => absurd h h0) (pr_eq hl (by simp))⟩

theorem F_mul : F "__safecc_ll_mul" = some (binS S (fun _ _ => True) fun x y =>
    pr (x * y % 18446744073709551616)) := rfl
theorem F_divu : F "__safecc_ll_divu" = some (binS S (fun _ y => y ≠ 0) fun x y => pr (x / y)) := rfl
theorem F_remu : F "__safecc_ll_remu" = some (binS S (fun _ y => y ≠ 0) fun x y => pr (x % y)) := rfl
theorem F_neg : F "__safecc_ll_neg" = some (unS S fun x =>
    pr ((18446744073709551616 - x) % 18446744073709551616)) := rfl

theorem words_id (x : Nat) : x % 4294967296 + 4294967296 * (x / 4294967296) = x := Nat.mod_add_div ..

theorem pr_id {x a b : Nat} (ha : a < 4294967296) (h : a + 4294967296 * b = x) : pr x = .l a b :=
  (pr_eq ha h.symm).symm

theorem remu_ok : FnOk F Core.remu (binS S (fun _ y => y ≠ 0) fun x y => pr (x % y)) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd hy => ⟨rfl, by
    generalize hx : a + 4294967296 * b = x at *
    generalize hy' : c + 4294967296 * d = y at *
    have h1 : x / y < 18446744073709551616 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by omega)
    have h2 := Nat.div_add_mod x y
    rw [Nat.mul_comm] at h2
    have h3 : x / y * y < 18446744073709551616 := by omega
    have h4 : (x + 18446744073709551616 - x / y * y) % 18446744073709551616 = x % y := by omega
    vc [Core.remu, F_sub, F_mul, F_divu, binS, pr, words_id, hx, hy', ha, hb, hc, hd, hy, Nat.mod_eq_of_lt h3, h4]
    refine ⟨fun hb0 hd0 hc0 => ⟨hc0, ?_⟩, fun _ => ⟨⟨⟨fun h h' => hy (by omega), by omega, by omega⟩,
      by omega, by omega⟩, by omega⟩⟩
    subst hb0 hd0
    have hx : a = x := by omega
    have hy' : c = y := by omega
    subst hx hy'
    have := Nat.mod_lt a (Nat.pos_of_ne_zero hc0)
    exact ⟨by omega, by omega⟩⟩

theorem words (x : Nat) (h : x < 18446744073709551616) : ∃ a b, a < 4294967296 ∧ b < 4294967296 ∧
    x = a + 4294967296 * b := ⟨x % 4294967296, x / 4294967296, by omega, by omega, by omega⟩

theorem rep_nat {q : Nat} (h : q < 18446744073709551616) : rep (q : Int) = q := by unfold rep; omega
theorem rep_negN {q : Nat} (h : q < 18446744073709551616) :
    rep (-(q : Int)) = (18446744073709551616 - q) % 18446744073709551616 := by unfold rep; omega

/-- A division of the magnitudes, and the sign of the result. -/
theorem sgn_neg {x : Nat} (h : 9223372036854775808 ≤ x) (hx : x < 18446744073709551616) :
    sgn x = -((18446744073709551616 - x : Nat) : Int) := by unfold sgn; split <;> omega
theorem sgn_pos {x : Nat} (h : x < 9223372036854775808) : sgn x = x := by unfold sgn; rw [ite_eq_left h]

theorem divs_ok : FnOk F Core.divs (binS S (fun _ y => y ≠ 0) fun x y => pr (rep ((sgn x).tdiv (sgn y)))) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd hy => ⟨rfl, by
    have key : ∀ (x y : Nat), x < 18446744073709551616 → x / y < 18446744073709551616 :=
      fun x y h => Nat.lt_of_le_of_lt (Nat.div_le_self ..) h
    by_cases hs : 2147483648 ≤ b <;> by_cases ht : 2147483648 ≤ d
    · obtain ⟨a', b', ha', hb', hx⟩ := words (18446744073709551616 - (a + 4294967296 * b)) (by omega)
      have e1 : pr ((18446744073709551616 - (a + 4294967296 * b)) % 18446744073709551616) = .l a' b' :=
        pr_id ha' (by omega)
      obtain ⟨c', d', hc', hd', hy'⟩ := words (18446744073709551616 - (c + 4294967296 * d)) (by omega)
      have e2 : pr ((18446744073709551616 - (c + 4294967296 * d)) % 18446744073709551616) = .l c' d' :=
        pr_id hc' (by omega)
      have e5 := key (a' + 4294967296 * b') (c' + 4294967296 * d') (by omega)
      obtain ⟨u, v, hu, hv, hq⟩ := words _ e5
      have e3 : pr ((a' + 4294967296 * b') / (c' + 4294967296 * d')) = .l u v := pr_id hu hq.symm
      have n1 : b / 2147483648 = 1 := by omega
      have n2 : d / 2147483648 = 1 := by omega
      obtain ⟨r, t, hr, ht', hw⟩ := words ((18446744073709551616 - (u + 4294967296 * v)) % 18446744073709551616)
        (Nat.mod_lt _ (by decide))
      have e4 : pr ((18446744073709551616 - (u + 4294967296 * v)) % 18446744073709551616) = .l r t := pr_id hr hw.symm
      rw [sgn_neg (by omega) (by omega), sgn_neg (by omega) (by omega), Int.neg_tdiv, Int.tdiv_neg, Int.neg_neg, ← Int.ofNat_tdiv, hx, hy', rep_nat e5, e3]
      vc [Core.divs, F_neg, F_divu, binS, unS, e1, e2, e3, e4, n1, n2, hs, ht, ha, hb, hc, hd, hu, hv, ha', hb', hc', hd']
      intro h h'; omega
    · obtain ⟨a', b', ha', hb', hx⟩ := words (18446744073709551616 - (a + 4294967296 * b)) (by omega)
      have e1 : pr ((18446744073709551616 - (a + 4294967296 * b)) % 18446744073709551616) = .l a' b' :=
        pr_id ha' (by omega)
      have e5 := key (a' + 4294967296 * b') (c + 4294967296 * d) (by omega)
      obtain ⟨u, v, hu, hv, hq⟩ := words _ e5
      have e3 : pr ((a' + 4294967296 * b') / (c + 4294967296 * d)) = .l u v := pr_id hu hq.symm
      have n1 : b / 2147483648 = 1 := by omega
      have n2 : d / 2147483648 = 0 := by omega
      obtain ⟨r, t, hr, ht', hw⟩ := words ((18446744073709551616 - (u + 4294967296 * v)) % 18446744073709551616)
        (Nat.mod_lt _ (by decide))
      have e4 : pr ((18446744073709551616 - (u + 4294967296 * v)) % 18446744073709551616) = .l r t := pr_id hr hw.symm
      rw [sgn_neg (by omega) (by omega), sgn_pos (x := c + 4294967296 * d) (by omega), Int.neg_tdiv, ← Int.ofNat_tdiv, hx, rep_negN e5, hq, e4]
      vc [Core.divs, F_neg, F_divu, binS, unS, e1, e3, e4, n1, n2, hs, ht, ha, hb, hc, hd, hu, hv, ha', hb']
      intro h h'; omega
    · obtain ⟨c', d', hc', hd', hy'⟩ := words (18446744073709551616 - (c + 4294967296 * d)) (by omega)
      have e2 : pr ((18446744073709551616 - (c + 4294967296 * d)) % 18446744073709551616) = .l c' d' :=
        pr_id hc' (by omega)
      have e5 := key (a + 4294967296 * b) (c' + 4294967296 * d') (by omega)
      obtain ⟨u, v, hu, hv, hq⟩ := words _ e5
      have e3 : pr ((a + 4294967296 * b) / (c' + 4294967296 * d')) = .l u v := pr_id hu hq.symm
      have n1 : b / 2147483648 = 0 := by omega
      have n2 : d / 2147483648 = 1 := by omega
      obtain ⟨r, t, hr, ht', hw⟩ := words ((18446744073709551616 - (u + 4294967296 * v)) % 18446744073709551616)
        (Nat.mod_lt _ (by decide))
      have e4 : pr ((18446744073709551616 - (u + 4294967296 * v)) % 18446744073709551616) = .l r t := pr_id hr hw.symm
      rw [sgn_pos (x := a + 4294967296 * b) (by omega), sgn_neg (by omega) (by omega), Int.tdiv_neg, ← Int.ofNat_tdiv, hy', rep_negN e5, hq, e4]
      vc [Core.divs, F_neg, F_divu, binS, unS, e2, e3, e4, n1, n2, hs, ht, ha, hb, hc, hd, hu, hv, hc', hd']
      intro h h'; omega
    · have e5 := key (a + 4294967296 * b) (c + 4294967296 * d) (by omega)
      obtain ⟨u, v, hu, hv, hq⟩ := words _ e5
      have e3 : pr ((a + 4294967296 * b) / (c + 4294967296 * d)) = .l u v := pr_id hu hq.symm
      have n1 : b / 2147483648 = 0 := by omega
      have n2 : d / 2147483648 = 0 := by omega
      obtain ⟨r, t, hr, ht', hw⟩ := words ((18446744073709551616 - (u + 4294967296 * v)) % 18446744073709551616)
        (Nat.mod_lt _ (by decide))
      have e4 : pr ((18446744073709551616 - (u + 4294967296 * v)) % 18446744073709551616) = .l r t := pr_id hr hw.symm
      rw [sgn_pos (x := a + 4294967296 * b) (by omega), sgn_pos (x := c + 4294967296 * d) (by omega), ← Int.ofNat_tdiv, rep_nat e5, e3]
      vc [Core.divs, F_neg, F_divu, binS, unS, e3, e4, n1, n2, hs, ht, ha, hb, hc, hd, hu, hv]
      intro h h'; omega⟩

theorem rems_ok : FnOk F Core.rems (binS S (fun _ y => y ≠ 0) fun x y => pr (rep ((sgn x).tmod (sgn y)))) :=
  bin_ok rfl (by decide) (by decide) rfl fun a b c d ha hb hc hd hy => ⟨rfl, by
    have key : ∀ (x y : Nat), x < 18446744073709551616 → x % y < 18446744073709551616 :=
      fun x y h => Nat.lt_of_le_of_lt (Nat.mod_le ..) h
    by_cases hs : 2147483648 ≤ b <;> by_cases ht : 2147483648 ≤ d
    · obtain ⟨a', b', ha', hb', hx⟩ := words (18446744073709551616 - (a + 4294967296 * b)) (by omega)
      have e1 : pr ((18446744073709551616 - (a + 4294967296 * b)) % 18446744073709551616) = .l a' b' :=
        pr_id ha' (by omega)
      obtain ⟨c', d', hc', hd', hy'⟩ := words (18446744073709551616 - (c + 4294967296 * d)) (by omega)
      have e2 : pr ((18446744073709551616 - (c + 4294967296 * d)) % 18446744073709551616) = .l c' d' :=
        pr_id hc' (by omega)
      have e5 := key (a' + 4294967296 * b') (c' + 4294967296 * d') (by omega)
      obtain ⟨u, v, hu, hv, hq⟩ := words _ e5
      have e3 : pr ((a' + 4294967296 * b') % (c' + 4294967296 * d')) = .l u v := pr_id hu hq.symm
      have n1 : b / 2147483648 = 1 := by omega
      obtain ⟨r, t, hr, ht', hw⟩ := words ((18446744073709551616 - (u + 4294967296 * v)) % 18446744073709551616)
        (Nat.mod_lt _ (by decide))
      have e4 : pr ((18446744073709551616 - (u + 4294967296 * v)) % 18446744073709551616) = .l r t := pr_id hr hw.symm
      rw [sgn_neg (by omega) (by omega), sgn_neg (by omega) (by omega), Int.neg_tmod, Int.tmod_neg, ← Int.ofNat_tmod, hx, hy', rep_negN e5, hq, e4]
      vc [Core.rems, F_neg, F_remu, binS, unS, e1, e2, e3, e4, n1, hs, ht, ha, hb, hc, hd, hu, hv, ha', hb', hc', hd']
      intro h h'; omega
    · obtain ⟨a', b', ha', hb', hx⟩ := words (18446744073709551616 - (a + 4294967296 * b)) (by omega)
      have e1 : pr ((18446744073709551616 - (a + 4294967296 * b)) % 18446744073709551616) = .l a' b' :=
        pr_id ha' (by omega)
      have e5 := key (a' + 4294967296 * b') (c + 4294967296 * d) (by omega)
      obtain ⟨u, v, hu, hv, hq⟩ := words _ e5
      have e3 : pr ((a' + 4294967296 * b') % (c + 4294967296 * d)) = .l u v := pr_id hu hq.symm
      have n1 : b / 2147483648 = 1 := by omega
      obtain ⟨r, t, hr, ht', hw⟩ := words ((18446744073709551616 - (u + 4294967296 * v)) % 18446744073709551616)
        (Nat.mod_lt _ (by decide))
      have e4 : pr ((18446744073709551616 - (u + 4294967296 * v)) % 18446744073709551616) = .l r t := pr_id hr hw.symm
      rw [sgn_neg (by omega) (by omega), sgn_pos (x := c + 4294967296 * d) (by omega), Int.neg_tmod, ← Int.ofNat_tmod, hx, rep_negN e5, hq, e4]
      vc [Core.rems, F_neg, F_remu, binS, unS, e1, e3, e4, n1, hs, ht, ha, hb, hc, hd, hu, hv, ha', hb']
      intro h h'; omega
    · obtain ⟨c', d', hc', hd', hy'⟩ := words (18446744073709551616 - (c + 4294967296 * d)) (by omega)
      have e2 : pr ((18446744073709551616 - (c + 4294967296 * d)) % 18446744073709551616) = .l c' d' :=
        pr_id hc' (by omega)
      have e5 := key (a + 4294967296 * b) (c' + 4294967296 * d') (by omega)
      obtain ⟨u, v, hu, hv, hq⟩ := words _ e5
      have e3 : pr ((a + 4294967296 * b) % (c' + 4294967296 * d')) = .l u v := pr_id hu hq.symm
      have n1 : b / 2147483648 = 0 := by omega
      obtain ⟨r, t, hr, ht', hw⟩ := words ((18446744073709551616 - (u + 4294967296 * v)) % 18446744073709551616)
        (Nat.mod_lt _ (by decide))
      have e4 : pr ((18446744073709551616 - (u + 4294967296 * v)) % 18446744073709551616) = .l r t := pr_id hr hw.symm
      rw [sgn_pos (x := a + 4294967296 * b) (by omega), sgn_neg (by omega) (by omega), Int.tmod_neg, ← Int.ofNat_tmod, hy', rep_nat e5, e3]
      vc [Core.rems, F_neg, F_remu, binS, unS, e2, e3, e4, n1, hs, ht, ha, hb, hc, hd, hu, hv, hc', hd']
      intro h h'; omega
    · have e5 := key (a + 4294967296 * b) (c + 4294967296 * d) (by omega)
      obtain ⟨u, v, hu, hv, hq⟩ := words _ e5
      have e3 : pr ((a + 4294967296 * b) % (c + 4294967296 * d)) = .l u v := pr_id hu hq.symm
      have n1 : b / 2147483648 = 0 := by omega
      obtain ⟨r, t, hr, ht', hw⟩ := words ((18446744073709551616 - (u + 4294967296 * v)) % 18446744073709551616)
        (Nat.mod_lt _ (by decide))
      have e4 : pr ((18446744073709551616 - (u + 4294967296 * v)) % 18446744073709551616) = .l r t := pr_id hr hw.symm
      rw [sgn_pos (x := a + 4294967296 * b) (by omega), sgn_pos (x := c + 4294967296 * d) (by omega), ← Int.ofNat_tmod, rep_nat e5, e3]
      vc [Core.rems, F_neg, F_remu, binS, unS, e3, e4, n1, hs, ht, ha, hb, hc, hd, hu, hv]
      intro h h'; omega⟩

end safecc.Front.Wide
