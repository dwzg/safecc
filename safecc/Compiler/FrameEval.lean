-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.FrameMem

/-!
# Pass 9, frames: operations

An operation other than a move and a call reads each operand as a word or
fails, so it does the same where the target agrees on the operands that
are words (`eval_lax`), whatever the target holds for the others; the
translation renames the operands it loads into `t5` and `t6`
(`eval_map`). Its result is a word that fits `XLEN` bits (`eval_int`).
-/

namespace safecc.Compiler.FrameProof

open safecc.C (Ident CType Ctx)
open Sel (Op)
open Stk (Instr Graph Place)
open Frame
open StackProof (rbind_def rbind_ok rbind_of rpure_ok)

section Eval

variable {B : Type} (ctx : Ctx B)

/-- The translation renames the locations an operation reads. -/
theorem eval_map (env : Raw.Env) (r : Raw.Regs) (f g : Nat → Nat) (o : Op) :
    Raw.Op.eval ctx env r (Op.map f g o) = Raw.Op.eval ctx env (fun l => r (f l)) o := by
  cases o <;> rfl

theorem storeVal_isWord {t : CType} {a : Nat} {v : Raw.Val} {M M1 : Raw.Mem} {u : Unit}
    (h : Raw.storeVal ctx t a v M = .ok (u, M1)) (ht : Agg.isComposite t = false) :
    v.isWord = true := by
  unfold Raw.storeVal at h
  obtain ⟨p, M2, -, h2⟩ := rbind_ok h
  rcases p with ⟨s, al⟩
  dsimp only at h2
  cases t <;> cases v <;> first
    | rfl
    | (obtain ⟨_, _, h3, -⟩ := rbind_ok h2; cases h3)
    | cases ht

theorem volatileStore_isWord {k : safecc.C.IntKind} {a : Nat} {v : Raw.Val} {M M1 : Raw.Mem}
    {u : Unit} (h : Raw.volatileStore ctx k a v M = .ok (u, M1)) : v.isWord = true := by
  unfold Raw.volatileStore at h
  obtain ⟨p, M2, -, h2⟩ := rbind_ok h
  rcases p with ⟨s, al⟩
  dsimp only at h2
  cases v with
  | int n => rfl
  | agg bs => obtain ⟨_, _, h3, -⟩ := rbind_ok h2; cases h3
  | undef => obtain ⟨_, _, h3, -⟩ := rbind_ok h2; cases h3

/-- An operation other than a move, a call and a store of a struct value
does the same where the target agrees on the operands that are words. -/
theorem eval_lax (env : Raw.Env) {o : Op} {r r' : Raw.Regs} {M M1 : Raw.Mem}
    {v : Option Raw.Val} (h : Raw.Op.eval ctx env r o M = .ok (v, M1))
    (hmv : ∀ d s, o ≠ .mv d s)
    (hst : ∀ t a off b, o = .store t a off b → Agg.isComposite t = false)
    (hr : ∀ l ∈ Allocate.Op.uses o, (r l).isWord = true → r' l = r l) :
    Raw.Op.eval ctx env r' o M = .ok (v, M1) := by
  cases o with
  | li => exact h
  | mv d s => exact absurd rfl (hmv d s)
  | la => exact h
  | lfun => exact h
  | call => cases h
  | alu op d a b =>
    simp only [Raw.Op.eval] at h ⊢
    by_cases hc : ((r a).isWord && (r b).isWord) = true
    · simp only [Bool.and_eq_true] at hc
      rw [hr a (by simp [Allocate.Op.uses]) hc.1, hr b (by simp [Allocate.Op.uses]) hc.2]
      exact h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  | alui op d a imm =>
    simp only [Raw.Op.eval] at h ⊢
    by_cases hc : (r a).isWord = true
    · rw [hr a (by simp [Allocate.Op.uses]) hc]; exact h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | ext d a sg w =>
    simp only [Raw.Op.eval] at h ⊢
    by_cases hc : (r a).isWord = true
    · rw [hr a (by simp [Allocate.Op.uses]) hc]; exact h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | toInt d a =>
    simp only [Raw.Op.eval] at h ⊢
    cases e : r a with
    | int n =>
      rw [hr a (by simp [Allocate.Op.uses]) (by rw [e]; rfl), e]
      rw [e] at h; exact h
    | agg bs => rw [e] at h; cases h
    | undef => rw [e] at h; cases h
  | toPtr d a =>
    simp only [Raw.Op.eval] at h ⊢
    cases e : r a with
    | int n =>
      rw [hr a (by simp [Allocate.Op.uses]) (by rw [e]; rfl), e]
      rw [e] at h; exact h
    | agg bs => rw [e] at h; cases h
    | undef => rw [e] at h; cases h
  | load d t a off =>
    simp only [Raw.Op.eval] at h ⊢
    by_cases hc : (r a).isWord = true
    · rw [hr a (by simp [Allocate.Op.uses]) hc]; exact h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | vload d k a =>
    simp only [Raw.Op.eval] at h ⊢
    by_cases hc : (r a).isWord = true
    · rw [hr a (by simp [Allocate.Op.uses]) hc]; exact h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | store t a off b =>
    simp only [Raw.Op.eval] at h ⊢
    by_cases hc : (r a).isWord = true
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨u, M2, h1, -⟩ := rbind_ok h
      have hb := storeVal_isWord ctx h1 (hst t a off b rfl)
      rw [hr a (by simp [Allocate.Op.uses]) hc, hr b (by simp [Allocate.Op.uses]) hb]
      simp only [hc, ↓reduceIte]
      exact h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | vstore k a b =>
    simp only [Raw.Op.eval] at h ⊢
    by_cases hc : (r a).isWord = true
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨u, M2, h1, -⟩ := rbind_ok h
      have hb := volatileStore_isWord ctx h1
      rw [hr a (by simp [Allocate.Op.uses]) hc, hr b (by simp [Allocate.Op.uses]) hb]
      simp only [hc, ↓reduceIte]
      exact h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem leValue_lt : ∀ bs : List UInt8, safecc.C.Mem.leValue bs < 256 ^ bs.length
  | [] => by simp [safecc.C.Mem.leValue]
  | b :: bs => by
    have := leValue_lt bs
    have hb := b.toNat_lt
    simp only [safecc.C.Mem.leValue, List.length_cons, Nat.pow_succ]
    omega

/-- A load of a value other than a struct gives a word of `XLEN` bits. -/
theorem loadVal_int {t : CType} {a : Nat} {v : Raw.Val} {M M1 : Raw.Mem}
    (h : Raw.loadVal ctx t a M = .ok (v, M1)) (ht : Agg.isComposite t = false) :
    ∃ n, v = .int n ∧ n < 2 ^ Raw.xlen ctx := by
  unfold Raw.loadVal at h
  obtain ⟨⟨s, al⟩, M2, h1, h2⟩ := rbind_ok h
  obtain ⟨u, M3, -, h3⟩ := rbind_ok h2
  obtain ⟨m, M4, -, h4⟩ := rbind_ok h3
  dsimp only at h4
  cases t with
  | int k => cases h4; exact ⟨_, rfl, SelSim.ofInt_lt _ _⟩
  | pointer t q =>
    cases h4
    refine ⟨_, rfl, ?_⟩
    unfold Raw.sizeAlignOf at h1
    simp only [safecc.C.sizeAlign] at h1
    cases h1
    have := leValue_lt (m.read a ctx.dm.sizeofPointer)
    rw [show (m.read a ctx.dm.sizeofPointer).length = ctx.dm.sizeofPointer by
      simp [Raw.Mem.read]] at this
    show _ < 2 ^ (8 * ctx.dm.sizeofPointer)
    rw [Nat.pow_mul]
    exact this
  | composite => cases ht
  | _ => cases h4

theorem bits_lt (X : Nat) (v : Raw.Val) : v.bits X < 2 ^ X := by
  cases v with
  | int n => exact Nat.mod_lt _ (Nat.two_pow_pos _)
  | _ => exact Nat.two_pow_pos _

/-- The words in registers fit `XLEN` bits, and so do the addresses of
variables and functions. -/
structure Bounded (r : Raw.Regs) : Prop where
  xlen : 0 < Raw.xlen ctx
  regs : ∀ l n, r l = .int n → n < 2 ^ Raw.xlen ctx
  globals : ∀ x p, ctx.globals.lookup x = some p → p.addr < 2 ^ Raw.xlen ctx
  funs : ∀ f p, ctx.funPtrs.lookup f = some p → p.addr < 2 ^ Raw.xlen ctx

/-- The result of an operation other than a move, a call and a load of a
struct is a word that fits `XLEN` bits. -/
theorem eval_int {o : Op} {r : Raw.Regs} {M M1 : Raw.Mem} {v : Raw.Val}
    (h : Raw.Op.eval ctx [] r o M = .ok (some v, M1)) (hb : Bounded ctx r)
    (hmv : ∀ d s, o ≠ .mv d s)
    (hld : ∀ d t a off, o = .load d t a off → Agg.isComposite t = false) :
    ∃ n, v = .int n ∧ n < 2 ^ Raw.xlen ctx := by
  have hX : 0 < 2 ^ Raw.xlen ctx := Nat.two_pow_pos _
  cases o with
  | mv d s => exact absurd rfl (hmv d s)
  | call => cases h
  | li d n => cases h; exact ⟨_, rfl, Nat.mod_lt _ hX⟩
  | alu op d a b =>
    simp only [Raw.Op.eval] at h
    split at h
    · cases h
      exact ⟨_, rfl, SelSim.AluOp.eval_lt _ hb.xlen (bits_lt _ _) (bits_lt _ _)⟩
    · cases h
  | alui op d a imm =>
    simp only [Raw.Op.eval] at h
    split at h
    · cases h
      exact ⟨_, rfl, SelSim.AluOp.eval_lt _ hb.xlen (bits_lt _ _) (SelSim.ofInt_lt _ _)⟩
    · cases h
  | ext d a sg w =>
    simp only [Raw.Op.eval] at h
    split at h
    · cases h
      refine ⟨_, rfl, ?_⟩
      split
      · exact SelSim.ofInt_lt _ _
      · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (bits_lt _ _)
    · cases h
  | la d x =>
    simp only [Raw.Op.eval, Raw.lookupVar] at h
    obtain ⟨a, M2, h1, h2⟩ := rbind_ok h
    cases h2
    refine ⟨_, rfl, ?_⟩
    cases e : ctx.globals.lookup x with
    | none => simp [List.lookup, e] at h1; cases h1
    | some p =>
      simp only [List.lookup, e] at h1
      cases h1; exact hb.globals x p e
  | lfun d f =>
    simp only [Raw.Op.eval, Raw.funcVal] at h
    obtain ⟨a, M2, h1, h2⟩ := rbind_ok h
    cases h2
    refine ⟨_, rfl, ?_⟩
    cases e : ctx.funPtrs.lookup f with
    | none => rw [e] at h1; cases h1
    | some p => rw [e] at h1; cases h1; exact hb.funs f p e
  | toInt d a =>
    simp only [Raw.Op.eval] at h
    cases e : r a with
    | int n => rw [e] at h; cases h; exact ⟨_, rfl, hb.regs a _ e⟩
    | agg bs => rw [e] at h; cases h
    | undef => rw [e] at h; cases h
  | toPtr d a =>
    simp only [Raw.Op.eval] at h
    cases e : r a with
    | int n => rw [e] at h; cases h; exact ⟨_, rfl, Nat.mod_lt _ hX⟩
    | agg bs => rw [e] at h; cases h
    | undef => rw [e] at h; cases h
  | load d t a off =>
    simp only [Raw.Op.eval] at h
    split at h
    · obtain ⟨w, M2, h1, h2⟩ := rbind_ok h
      cases h2
      exact loadVal_int ctx h1 (hld d t a off rfl)
    · cases h
  | vload d k a =>
    simp only [Raw.Op.eval] at h
    split at h
    · obtain ⟨w, M2, h1, h2⟩ := rbind_ok h
      cases h2
      unfold Raw.volatileLoad at h1
      obtain ⟨⟨s, al⟩, _, -, h3⟩ := rbind_ok h1
      dsimp only at h3
      split at h3
      · obtain ⟨_, _, -, h4⟩ := rbind_ok h3
        obtain ⟨_, _, -, h5⟩ := rbind_ok h4
        obtain ⟨_, _, -, h6⟩ := rbind_ok h5
        cases h6
        exact ⟨_, rfl, SelSim.ofInt_lt _ _⟩
      · obtain ⟨_, _, -, h4⟩ := rbind_ok h3
        obtain ⟨_, _, -, h5⟩ := rbind_ok h4
        obtain ⟨_, _, -, h6⟩ := rbind_ok h5
        obtain ⟨_, _, -, h7⟩ := rbind_ok h6
        cases h7
        exact ⟨_, rfl, SelSim.ofInt_lt _ _⟩
    · cases h
  | store t a off b =>
    simp only [Raw.Op.eval] at h
    split at h
    · obtain ⟨w, M2, -, h2⟩ := rbind_ok h
      cases h2
    · cases h
  | vstore k a b =>
    simp only [Raw.Op.eval] at h
    split at h
    · obtain ⟨w, M2, -, h2⟩ := rbind_ok h
      cases h2
    · cases h

end Eval

end safecc.Compiler.FrameProof
