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

theorem volatileWrite_isWord {t : CType} {a : Nat} {v : Raw.Val} {M M1 : Raw.Mem}
    {u : Unit} (h : Raw.volatileWrite ctx t a v M = .ok (u, M1)) : v.isWord = true := by
  unfold Raw.volatileWrite at h
  cases hk : Raw.volKind t with
  | some k => rw [hk] at h; exact volatileStore_isWord ctx h
  | none => rw [hk] at h; cases h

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
      have hb := volatileWrite_isWord ctx h1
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
    unfold Raw.sizeAt at h1
    simp only [safecc.C.sizeAlign] at h1
    split at h1
    · cases h1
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
      unfold Raw.volatileRead at h1
      cases hk : Raw.volKind k with
      | none => rw [hk] at h1; cases h1
      | some k' =>
      rw [hk] at h1
      dsimp only at h1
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

/-! ## Operations keep the frames -/

section Keep

/-- An action that keeps the bytes the frames take (`Mem.frames`). -/
def Keeps {α : Type} (x : Raw.Act α) : Prop :=
  ∀ M a M1, x M = .ok (a, M1) → M1.frames = M.frames

theorem keeps_pure {α : Type} (a : α) : Keeps (pure a : Raw.Act α) := by
  intro M b M1 h; cases h; rfl

theorem keeps_throw {α : Type} (e : safecc.C.Fault) : Keeps (throw e : Raw.Act α) := by
  intro M b M1 h; cases h

theorem keeps_bind {α β : Type} {x : Raw.Act α} {f : α → Raw.Act β} (hx : Keeps x)
    (hf : ∀ a, Keeps (f a)) : Keeps (x >>= f) := by
  intro M b M2 h
  obtain ⟨a, M1, h1, h2⟩ := rbind_ok h
  rw [hf a M1 b M2 h2, hx M a M1 h1]

theorem keeps_ite {α : Type} {p : Prop} [Decidable p] {x y : Raw.Act α} (hx : Keeps x)
    (hy : Keeps y) : Keeps (if p then x else y) := by
  split
  · exact hx
  · exact hy

theorem keeps_modify (f : Raw.Mem → Raw.Mem) (hf : ∀ M, (f M).frames = M.frames) :
    Keeps (modify f : Raw.Act PUnit) := by
  intro M u M1 h; cases h; exact hf M

theorem keeps_get {α : Type} (f : Raw.Mem → Raw.Act α) (hf : ∀ M0, Keeps (f M0)) :
    Keeps (get >>= f) := by
  intro M a M1 h
  exact hf M M a M1 h

variable {B : Type} (ctx : Ctx B)

theorem keeps_access (a n : Nat) : Keeps (Raw.access a n) := by
  unfold Raw.access
  exact keeps_get _ fun M0 => keeps_ite (keeps_pure _) (keeps_throw _)

theorem keeps_sizeAlignOf (t : CType) : Keeps (Raw.sizeAlignOf ctx t) := by
  unfold Raw.sizeAlignOf
  split
  · exact keeps_pure _
  · exact keeps_throw _

theorem keeps_sizeAt (t : CType) (a : Nat) : Keeps (Raw.sizeAt ctx t a) := by
  unfold Raw.sizeAt
  split
  · exact keeps_ite (keeps_throw _) (keeps_pure _)
  · exact keeps_throw _

theorem keeps_loadVal (t : CType) (a : Nat) : Keeps (Raw.loadVal ctx t a) := by
  unfold Raw.loadVal
  refine keeps_bind (keeps_sizeAt ctx t a) fun p => ?_
  refine keeps_bind (keeps_access _ _) fun _ => keeps_get _ fun M0 => ?_
  cases t <;> first | exact keeps_pure _ | exact keeps_throw _

theorem keeps_storeVal (t : CType) (a : Nat) (v : Raw.Val) : Keeps (Raw.storeVal ctx t a v) := by
  unfold Raw.storeVal
  refine keeps_bind (keeps_sizeAt ctx t a) fun p => ?_
  rcases p with ⟨s, al⟩
  dsimp only
  have hj : ∀ bs : List UInt8, Keeps (do Raw.access a s; modify fun m => m.write a bs :
      Raw.Act Unit) :=
    fun bs => keeps_bind (keeps_access _ _) fun _ => keeps_modify _ fun _ => rfl
  cases t <;> cases v <;> (try dsimp only) <;> first
    | exact keeps_bind (keeps_pure _) hj
    | exact keeps_bind (keeps_throw _) hj
    | exact keeps_ite (keeps_bind (keeps_pure _) hj) (keeps_bind (keeps_throw _) hj)

theorem keeps_volatileLoad (k : safecc.C.IntKind) (a : Nat) :
    Keeps (Raw.volatileLoad ctx k a) := by
  unfold Raw.volatileLoad
  refine keeps_bind (keeps_sizeAt ctx _ a) fun p => ?_
  have hj : ∀ x : Int, Keeps (do
      modify fun (m : Raw.Mem) => { m with events := safecc.C.Interp.accessEvents ctx.dm.sizeofPointer .vread a p.1 x ++ m.events }
      pure (Raw.Val.int (Sel.ofInt (Raw.xlen ctx) x)) : Raw.Act Raw.Val) :=
    fun x => keeps_bind (keeps_modify _ fun _ => rfl) fun _ => keeps_pure _
  refine keeps_ite ?_ ?_
  · exact keeps_get _ fun M0 => keeps_bind (keeps_pure _) fun x => hj x
  · exact keeps_bind (keeps_access _ _) fun _ => keeps_get _ fun M0 =>
      keeps_bind (keeps_pure _) fun x => hj x

theorem keeps_volatileStore (k : safecc.C.IntKind) (a : Nat) (v : Raw.Val) :
    Keeps (Raw.volatileStore ctx k a v) := by
  unfold Raw.volatileStore
  refine keeps_bind (keeps_sizeAt ctx _ a) fun p => ?_
  rcases p with ⟨s, al⟩
  dsimp only
  have hj : ∀ x : Int, Keeps
      (if safecc.C.Interp.inDevice ctx.platform a s = true then
        (modify fun m => { m with events := safecc.C.Interp.accessEvents ctx.dm.sizeofPointer .vwrite a s x ++ m.events } : Raw.Act Unit)
      else do
        Raw.access a s
        let r ← (modify fun m => m.write a (safecc.C.Mem.leBytes s (x % 2 ^ (8 * s)).toNat) :
          Raw.Act PUnit)
        (modify fun m => { m with events := safecc.C.Interp.accessEvents ctx.dm.sizeofPointer .vwrite a s x ++ m.events } : Raw.Act Unit)) :=
    fun x => keeps_ite (keeps_modify _ fun _ => rfl) (keeps_bind (keeps_access _ _) fun _ =>
      keeps_bind (keeps_modify _ fun _ => rfl) fun _ => keeps_modify _ fun _ => rfl)
  cases v <;> first
    | exact keeps_bind (keeps_pure _) hj
    | exact keeps_bind (keeps_throw _) hj

theorem keeps_volatileRead (t : CType) (a : Nat) : Keeps (Raw.volatileRead ctx t a) := by
  unfold Raw.volatileRead; split
  · exact keeps_volatileLoad ctx _ a
  · exact keeps_throw _

theorem keeps_volatileWrite (t : CType) (a : Nat) (v : Raw.Val) :
    Keeps (Raw.volatileWrite ctx t a v) := by
  unfold Raw.volatileWrite; split
  · exact keeps_volatileStore ctx _ a v
  · exact keeps_throw _

/-- An operation keeps the frames. -/
theorem keeps_eval (env : Raw.Env) (r : Raw.Regs) (o : Op) : Keeps (Raw.Op.eval ctx env r o) := by
  cases o with
  | li => exact keeps_pure _
  | mv => exact keeps_pure _
  | alu => exact keeps_ite (keeps_pure _) (keeps_throw _)
  | alui => exact keeps_ite (keeps_pure _) (keeps_throw _)
  | ext => exact keeps_ite (keeps_pure _) (keeps_throw _)
  | la d x =>
    refine keeps_bind ?_ fun _ => keeps_pure _
    unfold Raw.lookupVar; split
    · exact keeps_pure _
    · exact keeps_throw _
  | lfun d f =>
    refine keeps_bind ?_ fun _ => keeps_pure _
    unfold Raw.funcVal; split
    · exact keeps_pure _
    · exact keeps_throw _
  | toInt d a =>
    simp only [Raw.Op.eval]; split
    · exact keeps_pure _
    · exact keeps_throw _
  | toPtr d a =>
    simp only [Raw.Op.eval]; split
    · exact keeps_pure _
    · exact keeps_throw _
  | load d t a off =>
    exact keeps_ite (keeps_bind (keeps_loadVal ctx t _) fun _ => keeps_pure _) (keeps_throw _)
  | store t a off b =>
    exact keeps_ite (keeps_bind (keeps_storeVal ctx t _ _) fun _ => keeps_pure _) (keeps_throw _)
  | vload d k a =>
    exact keeps_ite (keeps_bind (keeps_volatileRead ctx k _) fun _ => keeps_pure _)
      (keeps_throw _)
  | vstore k a b =>
    exact keeps_ite (keeps_bind (keeps_volatileWrite ctx k _ _) fun _ => keeps_pure _)
      (keeps_throw _)
  | call => exact keeps_throw _

end Keep

end safecc.Compiler.FrameProof
