-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.EraseStart
import safecc.Compiler.RawGrows

/-!
# Pass 7: the simulation proof

The raw machine (`safecc.Compiler.Raw`) runs the programs of the
calling-convention language (`safecc.Compiler.Abi`) unchanged: pass 7 is
the identity on programs. This module proves that the raw machine computes
what the calling-convention machine computes, by a lock-step forward
simulation (`FwdSim`):

* registers and stack slots hold erased values (`VR`): a pointer becomes
  its address;
* activations are the same, with the variables' addresses (`AR`);
* the memories are related (`MR`) and the C memory satisfies the invariant
  of `MInv`;
* the activation at the bottom of the stack is that of `main`, which
  returns an `int` (§5.1.2.2.3): so `a0` never holds a pointer when the
  program ends, and both machines agree on the exit status.
-/

namespace safecc.Compiler.Erase

open safecc.C (callable callable_int Ident IntKind CType Value Pointer Env Ctx Act AllocId Mem Platform DataModel
  mainType startProgram)
open safecc.C.Interp
open SelSim (bind_ok pure_ok AddrsOK DMOK)
open Cfg (Scope)

variable (X : Nat)

/-! ## The relation -/

/-- An activation and its raw form. -/
structure AR (a : Abi.Activation) (A : Raw.Activation) : Prop where
  fd : A.fd = a.fd
  params : A.params = a.params
  pc : A.pc = a.pc
  env : A.env = eraseEnv a.env
  scopes : A.scopes = eraseScopes a.scopes
  slots : ∀ i, VR X (a.slots i) (A.slots i)
  envOK : AddrsOK X a.env
  scopesOK : ScopesOK X a.scopes

/-- Stacks of activations, element by element. -/
inductive SR : List Abi.Activation → List Raw.Activation → Prop
  | nil : SR [] []
  | cons {a : Abi.Activation} {A : Raw.Activation} {s : List Abi.Activation}
      {S : List Raw.Activation} : AR X a A → SR s S → SR (a :: s) (A :: S)

/-- Registers. -/
def RR (regs : Sel.Regs) (R : Raw.Regs) : Prop := ∀ l, VR X (regs l) (R l)

/-- Machine states. -/
inductive SS : Abi.State → Raw.State → Prop
  | run {a : Abi.Activation} {A : Raw.Activation} {regs : Sel.Regs} {R : Raw.Regs}
      {stk : List Abi.Activation} {STK : List Raw.Activation} :
      AR X a A → RR X regs R → SR X stk STK → SS (.run a regs stk) (.run A R STK)
  | call {fty : CType} {fv : Sel.Val} {FV : Raw.Val} {regs : Sel.Regs} {R : Raw.Regs}
      {stk : List Abi.Activation} {STK : List Raw.Activation} :
      VR X fv FV → RR X regs R → SR X stk STK →
      SS (.call fty fv regs stk) (.call fty FV R STK)
  | ret {regs : Sel.Regs} {R : Raw.Regs} {stk : List Abi.Activation}
      {STK : List Raw.Activation} :
      RR X regs R → SR X stk STK → SS (.ret regs stk) (.ret R STK)

/-- The return type of the function at the bottom of the stack. -/
def lastRet : Abi.Activation → List Abi.Activation → CType
  | a, [] => a.fd.ret
  | _, b :: s => lastRet b s

/-- The bottom of the stack is `main`, which returns an `int`; once it has
returned, `a0` holds no pointer. -/
def Bot : Abi.State → Prop
  | .run a _ stk => lastRet a stk = .int .int
  | .call fty _ _ [] => fty = mainType
  | .call _ _ _ (b :: s) => lastRet b s = .int .int
  | .ret regs [] => Sel.Val.Plain (regs (Abi.argReg 0))
  | .ret _ (b :: s) => lastRet b s = .int .int

/-- What the proof needs of the context: the width of registers, a data
model in which every integer kind has a positive width and `unsigned long` that of a
register, and the addresses
of objects and functions below `2^X`. -/
structure CtxOK (ctx : Ctx Sel.Graph) : Prop where
  xlen : Sel.xlen ctx = X
  widths : ∀ k, 0 < ctx.dm.width k
  ulong : ctx.dm.width .ulong = X
  globals : AddrsOK X ctx.globals
  funPtrs : AddrsOK X ctx.funPtrs

/-- The allocations of the functions. -/
def fids (ctx : Ctx Sel.Graph) : List AllocId := ctx.funcs.map (·.1)

variable {X}

/-! ## Lemmas -/

theorem lastRet_fd {a a' : Abi.Activation} (h : a'.fd = a.fd) (stk : List Abi.Activation) :
    lastRet a' stk = lastRet a stk := by
  cases stk <;> simp [lastRet, h]

theorem bot_run {a a' : Abi.Activation} {stk : List Abi.Activation}
    (hb : lastRet a stk = .int .int) (h : a'.fd = a.fd) : lastRet a' stk = .int .int :=
  (lastRet_fd h stk).trans hb

theorem eraseScopes_length (sc : List Scope) : (eraseScopes sc).length = sc.length := by
  simp [eraseScopes]

theorem RR.set {regs : Sel.Regs} {R : Raw.Regs} (h : RR X regs R) (d : Nat) {v : Sel.Val}
    {V : Raw.Val} (hv : VR X v V) : RR X (regs.set d v) (R.set d V) := by
  intro l
  simp only [Sel.Regs.set, Raw.Regs.set]
  split
  · exact hv
  · exact h l

theorem view_rel {regs slots : Sel.Regs} {R SL : Raw.Regs} (hr : RR X regs R)
    (hs : ∀ i, VR X (slots i) (SL i)) : RR X (Abi.view regs slots) (Raw.view R SL) := by
  intro l
  simp only [Abi.view, Raw.view]
  split
  · exact hr l
  · exact hs _

theorem setDest_rel {regs slots : Sel.Regs} {R SL : Raw.Regs} (hr : RR X regs R)
    (hs : ∀ i, VR X (slots i) (SL i)) (d : Option Nat) {v : Option Sel.Val}
    {V : Option Raw.Val} (hv : OR X v V) :
    RR X (Abi.setDest regs slots d v).1 (Raw.setDest R SL d V).1 ∧
      ∀ i, VR X ((Abi.setDest regs slots d v).2 i) ((Raw.setDest R SL d V).2 i) := by
  cases d with
  | none =>
    cases v <;> cases V <;> exact ⟨hr, hs⟩
  | some d =>
    cases v with
    | none => cases V with
      | none => exact ⟨hr, hs⟩
      | some _ => exact hv.elim
    | some v => cases V with
      | none => exact hv.elim
      | some V =>
        simp only [Abi.setDest, Raw.setDest, Abi.write, Raw.write]
        split
        · exact ⟨hr.set d hv, hs⟩
        · refine ⟨hr, fun i => ?_⟩
          simp only [Sel.Regs.set, Raw.Regs.set]
          split
          · exact hv
          · exact hs i

theorem Sim.post {α β : Type} {pf : Platform} {fs : List AllocId} {r : α → β → Prop}
    {P : α → Prop} {x : Act α} {y : Raw.Act β} (h : Sim X pf fs r x y)
    (hp : ∀ m a m', x m = .ok (a, m') → P a) : Sim X pf fs (fun a b => r a b ∧ P a) x y := by
  intro m M a m' hr hi hx
  obtain ⟨b, M', e, hab, h3, h4⟩ := h hr hi hx
  exact ⟨b, M', e, ⟨hab, hp _ _ _ hx⟩, h3, h4⟩

/-- `main` returns an `int`: no pointer, and nothing that carries a byte. -/
theorem leaveFun_int {B : Type} {ctx : Ctx B} {fd : safecc.C.Fun B} {ids : List AllocId}
    {out : safecc.C.Outcome} {m m' : Mem} {v : Value} (h : leaveFun ctx fd ids out m = .ok (v, m'))
    (hr : fd.ret = .int .int) : v.Plain := by
  unfold leaveFun at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h2⟩ := bind_ok h
  cases out with
  | ret o =>
    cases o with
    | some w =>
      obtain ⟨_, _, h3, h4⟩ := bind_ok h2
      obtain ⟨rfl, -⟩ := pure_ok h4
      cases v with
      | ptr p => simp only [hr, retCheck] at h3; cases h3
      | byte k x t =>
        simp only [hr, retCheck, safecc.C.IntKind.isChar, Bool.false_eq_true, and_false,
          ↓reduceIte] at h3
        cases h3
      | _ => trivial
    | none =>
      simp only at h2
      split at h2
      · cases h2; trivial
      · split at h2 <;> cases h2 <;> trivial
  | normal =>
    simp only at h2
    split at h2
    · cases h2; trivial
    · split at h2 <;> cases h2 <;> trivial
  | brk => cases h2
  | cont => cases h2
  | goto l => cases h2

/-- A call checks the type of the function. -/
theorem bindParams_type {B : Type} {ctx : Ctx B} {fty fdty : CType}
    {ps : List (Ident × CType)} {args : List Value} {m m' : Mem} {r : Env × List AllocId}
    (h : bindParams ctx fty fdty ps args m = .ok (r, m')) : callable fdty fty = true := by
  unfold bindParams at h
  split at h
  · obtain ⟨_, _, h1, _⟩ := bind_ok h
    cases h1
  · rename_i hc
    simp only [not_or, Bool.not_eq_true', Bool.not_eq_false] at hc
    exact hc.1

theorem ofValue_plain {v : Value} (h : v.Plain) : (Sel.ofValue X v).Plain := by
  cases v <;> first | trivial | exact h.elim

/-! ## Steps -/

section Steps

variable {ctx : Ctx Sel.Graph} (hc : CtxOK X ctx)
include hc

/-- The relation after a step. -/
abbrev Q (X : Nat) : Abi.State → Raw.State → Prop := fun s S => SS X s S ∧ Bot s

/-- An operation that is not a call. -/
theorem step_op {a : Abi.Activation} {regs : Sel.Regs} {R : Raw.Regs}
    {stk : List Abi.Activation} {STK : List Raw.Activation} {slots : Raw.Regs}
    (hr : RR X regs R) (hs : SR X stk STK) (hsl : ∀ i, VR X (a.slots i) (slots i))
    (heo : AddrsOK X a.env) (hso : ScopesOK X a.scopes) (hb : lastRet a stk = .int .int)
    (o : Sel.Op) (s : Nat) :
    Sim X ctx.platform (fids ctx) (Q X)
      (Sel.Op.eval ctx a.env (Abi.view regs a.slots) o >>= fun v =>
        pure (Abi.State.run { a with pc := s, slots := (Abi.setDest regs a.slots o.dest v).2 }
          (Abi.setDest regs a.slots o.dest v).1 stk))
      (Raw.Op.eval ctx (eraseEnv a.env) (Raw.view R slots) o >>= fun V =>
        pure (Raw.State.run
          { fd := a.fd, params := a.params, pc := s, env := eraseEnv a.env,
            scopes := eraseScopes a.scopes, slots := (Raw.setDest R slots o.dest V).2 }
          (Raw.setDest R slots o.dest V).1 STK)) := by
  refine Sim.bind (eval_sim ctx hc.xlen hc.widths hc.ulong hc.globals hc.funPtrs heo
    (view_rel hr hsl) o) fun v V hv => ?_
  obtain ⟨h1, h2⟩ := setDest_rel hr hsl o.dest hv
  exact Sim.pure ⟨.run ⟨rfl, rfl, rfl, rfl, rfl, h2, heo, hso⟩ h1 hs,
    bot_run hb (by rfl)⟩

theorem step_run {a : Abi.Activation} {A : Raw.Activation} {regs : Sel.Regs} {R : Raw.Regs}
    {stk : List Abi.Activation} {STK : List Raw.Activation}
    (ha : AR X a A) (hr : RR X regs R) (hs : SR X stk STK) (hb : lastRet a stk = .int .int) :
    Sim X ctx.platform (fids ctx) (Q X) (Abi.step ctx (.run a regs stk))
      (Raw.step ctx (.run A R STK)) := by
  have hX' : Raw.xlen ctx = X := hc.xlen
  obtain ⟨fd, params, pc, env, scopes, slots⟩ := A
  obtain ⟨h1, h2, h3, h4, h5, hsl, heo, hso⟩ := ha
  simp only at h1 h2 h3 h4 h5 hsl
  subst h1 h2 h3 h4 h5
  have hv := view_rel hr hsl
  simp only [Abi.step, Raw.step]
  cases hi : a.fd.body.code[a.pc]? with
  | none => exact Sim.stuck
  | some i =>
    cases i with
    | jump k s =>
      refine Sim.bind (closeScopes_sim k heo hso) fun c C hcC => ?_
      obtain ⟨e1, e2, e3, e4⟩ := hcC
      exact Sim.pure ⟨.run ⟨rfl, rfl, rfl, e1, e2, hsl, e3, e4⟩ hr hs, bot_run hb (by rfl)⟩
    | op o s =>
      cases o with
      | call d fty f args =>
        refine Sim.bind (r := VR X) ?_ fun fv FV hfv =>
          Sim.pure ⟨.call hfv hr (.cons ⟨rfl, rfl, rfl, rfl, rfl, hsl, heo, hso⟩ hs),
            bot_run hb (by rfl)⟩
        cases f with
        | tmp t => exact Sim.pure (hv t)
        | fn g =>
          simp only [Sel.callee, Raw.callee, hc.xlen]
          exact Sim.bind (funcVal_sim ctx hc.funPtrs g) fun v a h => Sim.pure h
      | _ => exact step_op hc hr hs hsl heo hso hb _ s
    | cond t s1 s2 =>
      simp only [hX', hc.xlen]
      split
      · rename_i hw
        simp only [((hv t).word hw).1, ((hv t).word hw).2, ↓reduceIte]
        exact Sim.pure ⟨.run ⟨rfl, rfl, rfl, rfl, rfl, hsl, heo, hso⟩ hr hs,
          bot_run hb (by rfl)⟩
      · exact Sim.stuck
    | jumpTable t cases dflt =>
      simp only [hX', hc.xlen]
      split
      · rename_i hw
        simp only [((hv t).word hw).1, ((hv t).word hw).2, ↓reduceIte]
        exact Sim.pure ⟨.run ⟨rfl, rfl, rfl, rfl, rfl, hsl, heo, hso⟩ hr hs,
          bot_run hb (by rfl)⟩
      · exact Sim.stuck
    | enter decls s =>
      refine Sim.bind (allocObjects_sim ctx decls heo) fun e E he => ?_
      obtain ⟨e1, e2, e3⟩ := he
      refine Sim.pure ⟨.run ⟨rfl, rfl, rfl, e1, ?_, hsl, e3, ?_⟩ hr hs,
        bot_run hb (by rfl)⟩
      · simp only [eraseScopes, List.map_cons, e2]
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact heo
        · exact hso q hq
    | uninit x t s =>
      simp only []
      rw [← pure_bind_eq () (fun _ => Pure.pure (Raw.State.run
        { fd := a.fd, params := a.params, pc := s, env := eraseEnv a.env,
          scopes := eraseScopes a.scopes, slots := slots } R STK))]
      exact Sim.bind (uninitVar_sim ctx a.env x t) fun _ _ _ =>
        Sim.pure ⟨.run ⟨rfl, rfl, rfl, rfl, rfl, hsl, heo, hso⟩ hr hs,
          bot_run hb (by rfl)⟩
    | ret t =>
      simp only [eraseScopes_length]
      refine Sim.bind (closeScopes_sim a.scopes.length heo hso) fun _ _ _ => ?_
      refine Sim.bind (Sim.post (leaveFun_sim ctx hc.xlen a.fd a.params hv t)
        (P := fun v => a.fd.ret = .int .int → v.Plain)
        (fun _ _ _ hx hr' => leaveFun_int hx hr')) fun v V hvV => ?_
      obtain ⟨hvV, hnp⟩ := hvV
      refine Sim.pure ⟨.ret (hr.set _ (by rw [hc.xlen]; exact hvV)) hs, ?_⟩
      cases stk with
      | nil =>
        show Sel.Val.Plain _
        simp only [Sel.Regs.set, ↓reduceIte]
        exact ofValue_plain (hnp hb)
      | cons b s' => exact hb
    | unreachable => exact Sim.stuck
    | exit t =>
      have hvt := hv t
      simp only []
      generalize Abi.view regs a.slots t = x at hvt ⊢
      generalize Raw.view R slots t = y at hvt ⊢
      cases hvt with
      | int n =>
        exact Sim.pure ⟨.ret (hr.set _ (.int n)) .nil, by
          simp only [Bot, Sel.Regs.set, ↓reduceIte]; trivial⟩
      | byte => exact Sim.stuck
      | indet => exact Sim.stuck
      | ptr p h => exact Sim.stuck
      | agg h => exact Sim.stuck
      | undef => exact Sim.stuck

theorem step_call {fty : CType} {fv : Sel.Val} {FV : Raw.Val} {regs : Sel.Regs} {R : Raw.Regs}
    {stk : List Abi.Activation} {STK : List Raw.Activation}
    (hf : VR X fv FV) (hr : RR X regs R) (hs : SR X stk STK)
    (hb : Bot (.call fty fv regs stk)) :
    Sim X ctx.platform (fids ctx) (Q X) (Abi.step ctx (.call fty fv regs stk))
      (Raw.step ctx (.call fty FV R STK)) := by
  have hX' : Raw.xlen ctx = X := hc.xlen
  simp only [Abi.step, Raw.step]
  cases hf with
  | ptr p hlt =>
    rw [asPtr_ptr, cpure_bind_eq]
    have hbits : Raw.Val.bits (Raw.xlen ctx) (.int p.addr) = p.addr := by
      rw [hX']; exact Nat.mod_eq_of_lt hlt
    rw [hbits]
    refine Sim.bind (lookupFun_sim ctx p) fun fd fd' e => ?_
    subst e
    by_cases hn : Abi.nArgRegs < fd.params.length
    · simp only [hn, ↓reduceIte]
      exact Sim.stuck_bind
    · simp only [hn, ↓reduceIte]
      by_cases ht : ¬ callable fd.type fty = true
      · intro m M c m' _ _ hx
        obtain ⟨b, m1, h1, -⟩ := bind_ok hx
        exact absurd (bindParams_type h1) ht
      have hb' : (!callable fd.type fty) = false := by
        rw [Decidable.not_not] at ht; simp [ht]
      simp only [hb', Bool.false_eq_true, ↓reduceIte]
      refine Sim.bind (Sim.post (bindParams_sim ctx fty fd.type fd.params (by simp)
        (fun i h1 h2 => by simpa using hr (Abi.argReg i)))
        (fun _ _ _ hx => bindParams_type hx)) fun b B hbB => ?_
      obtain ⟨⟨e1, e2, e3⟩, hty⟩ := hbB
      refine Sim.pure ⟨.run ⟨rfl, e2, rfl, e1, rfl, fun _ => .undef, e3,
        fun _ h => nomatch h⟩ hr hs, ?_⟩
      cases stk with
      | nil =>
        rw [hb] at hty
        exact callable_int hty
      | cons b s => exact hb
  | _ => exact Sim.stuck_bind

omit hc in
theorem step_ret {regs : Sel.Regs} {R : Raw.Regs} {stk : List Abi.Activation}
    {STK : List Raw.Activation} (hr : RR X regs R) (hs : SR X stk STK)
    (hb : Bot (.ret regs stk)) :
    Sim X ctx.platform (fids ctx) (Q X) (Abi.step ctx (.ret regs stk))
      (Raw.step ctx (.ret R STK)) := by
  cases hs with
  | nil => exact Sim.stuck
  | cons ha hs => exact Sim.pure ⟨.run ha hr hs, hb⟩

theorem step_sim {s : Abi.State} {S : Raw.State} (h : SS X s S) (hb : Bot s) :
    Sim X ctx.platform (fids ctx) (Q X) (Abi.step ctx s) (Raw.step ctx S) := by
  cases h with
  | run ha hr hs => exact step_run hc ha hr hs hb
  | call hf hr hs => exact step_call hc hf hr hs hb
  | ret hr hs => exact step_ret hr hs hb

omit hc in
/-- Related states end alike: `main` has returned an `int`, not a pointer. -/
theorem final_eq {s : Abi.State} {S : Raw.State} (h : SS X s S) (hb : Bot s) (m : Mem)
    (M : Raw.Mem) : (Raw.lts ctx).final (S, M) = (Abi.lts ctx).final (s, m) := by
  cases h with
  | run => rfl
  | call => rfl
  | @ret regs R stk STK hr hs =>
    cases hs with
    | nil =>
      have h0 := hr (Abi.argReg 0)
      simp only [Raw.lts, Abi.lts]
      simp only [Bot] at hb
      revert hb h0
      generalize regs (Abi.argReg 0) = v
      generalize R (Abi.argReg 0) = V
      intro hb h0
      cases h0 with
      | ptr | byte | indet => exact hb.elim
      | _ => rfl
    | cons => rfl

omit hc in
/-- The forward simulation of the calling-convention machine by the raw
machine. -/
def eraseSim (hc : CtxOK X ctx) : FwdSim (Abi.lts ctx) (Raw.lts ctx) where
  R := fun a b => SS X a.1 b.1 ∧ Bot a.1 ∧ MR a.2 b.2 ∧ MInv X ctx.platform (fids ctx) a.2
  measure := fun _ => 0
  final := fun {_ _} h _ => final_eq h.1 h.2.1 _ _
  events := fun {a b} h => by
    show b.2.events.reverse = a.2.events.reverse
    rw [h.2.2.1.events]
  step := fun {a b a'} h hf hs => .inl (by
    obtain ⟨s, m⟩ := a
    obtain ⟨S, M⟩ := b
    obtain ⟨s', m'⟩ := a'
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hs' : Abi.step ctx s m = .ok (s', m') := hs
    obtain ⟨S', M', e, ⟨q1, q2⟩, q3, q4⟩ := step_sim hc h1 h2 h3 h4 hs'
    refine ⟨0, (S', M'), ?_, q1, q2, q3, q4⟩
    have hf' : (Raw.lts ctx).final (S, M) = none := by rw [final_eq h1 h2]; exact hf
    rw [LTS.run_succ hf' e]
    rfl)

/-- Erasing provenance preserves the behaviour of a program from the call
of `main`, given a context and memory that start-up establishes. -/
theorem erase_sim_correct {m : Mem} {p : Pointer}
    (hm : MInv X ctx.platform (fids ctx) m) (hp : p.addr < 2 ^ X)
    (hsafe : (Abi.lts ctx).Safe (.call mainType (.ptr p) Sel.Regs.init [], m)) :
    (Raw.lts ctx).Safe (.call mainType (.int p.addr) Raw.Regs.init [], Raw.ofMem m) ∧
    (∀ v tr, (Abi.lts ctx).Terminates (.call mainType (.ptr p) Sel.Regs.init [], m) v tr ↔
      (Raw.lts ctx).Terminates (.call mainType (.int p.addr) Raw.Regs.init [], Raw.ofMem m) v tr) ∧
    ((Abi.lts ctx).Diverges (.call mainType (.ptr p) Sel.Regs.init [], m) ↔
      (Raw.lts ctx).Diverges (.call mainType (.int p.addr) Raw.Regs.init [], Raw.ofMem m)) ∧
    (∀ tr, (Abi.lts ctx).Observes (.call mainType (.ptr p) Sel.Regs.init [], m) tr ↔
      (Raw.lts ctx).Observes (.call mainType (.int p.addr) Raw.Regs.init [], Raw.ofMem m) tr) :=
  (eraseSim hc).preserves (Raw.lts_eventsGrow ctx)
    ⟨.call (.ptr p hp) (fun _ => .undef) .nil, rfl, ofMem_rel hm.wf hm.sep, hm⟩ hsafe

end Steps

/-! ## The theorem -/

/-- What start-up gives the proof: the context and memory invariants, and
the address of `main` below `2^XLEN`. -/
theorem start_erase {t : safecc.Target} {prog : Sel.Program} {pf : Platform}
    {ctx : Ctx Sel.Graph} {m : Mem} {p : Pointer} (ht : t ∈ safecc.Target.all)
    (h : startProgram t prog pf = .ok (ctx, m, p)) :
    CtxOK t.xlen ctx ∧ MInv t.xlen ctx.platform (fids ctx) m ∧ p.addr < 2 ^ t.xlen := by
  have hd := SelSim.dmok_all t ht
  unfold startProgram safecc.C.initProgram at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i r hr
  split at hr
  · cases hr
  rename_i su hsu
  cases hr
  split at h
  · rename_i hm
    cases h
    have hsb := SelStart.startup_sb hsu
    obtain ⟨hsi, hlive⟩ := startup_si hsu
    refine ⟨⟨hd.ptr, hd.widths, hd.ulong, fun e he => hsb.addrs e (List.mem_append_left _ he),
      fun e he => hsb.addrs e (List.mem_append_right _ he)⟩,
      ⟨hsi.wf, hsi.sep, hsb.bounded, hsb.limit, hsi.devices,
        funsOK_of_live hsi.sep fun i hi => hlive i ?_⟩,
      hsb.addrs _ (List.mem_append_right _ (RegSim.mem_of_lookup hm))⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hi
    exact (List.of_mem_zip he).1
  · cases h

/-- **Pass 7 is correct.** The raw machine runs the program of the
calling-convention language unchanged, from the memory of start-up without
provenance (`Raw.ofMem`) and the address of `main`. If the
calling-convention program does not fail, then neither does the raw
machine, which terminates exactly when the calling-convention program
does, with the same exit status and trace, and otherwise produces the same
trace prefixes. The target must be one of the supported ones. -/
theorem erase_correct {t : safecc.Target} {prog : Sel.Program} {pf : Platform}
    {ctx : Ctx Sel.Graph} {m : Mem} {p : Pointer} (ht : t ∈ safecc.Target.all)
    (h : startProgram t prog pf = .ok (ctx, m, p))
    (hsafe : (Abi.lts ctx).Safe (.call mainType (.ptr p) Sel.Regs.init [], m)) :
    (Raw.lts ctx).Safe (.call mainType (.int p.addr) Raw.Regs.init [], Raw.ofMem m) ∧
    (∀ v tr, (Abi.lts ctx).Terminates (.call mainType (.ptr p) Sel.Regs.init [], m) v tr ↔
      (Raw.lts ctx).Terminates (.call mainType (.int p.addr) Raw.Regs.init [], Raw.ofMem m) v tr) ∧
    ((Abi.lts ctx).Diverges (.call mainType (.ptr p) Sel.Regs.init [], m) ↔
      (Raw.lts ctx).Diverges (.call mainType (.int p.addr) Raw.Regs.init [], Raw.ofMem m)) ∧
    (∀ tr, (Abi.lts ctx).Observes (.call mainType (.ptr p) Sel.Regs.init [], m) tr ↔
      (Raw.lts ctx).Observes (.call mainType (.int p.addr) Raw.Regs.init [], Raw.ofMem m) tr) :=
  let ⟨hc, hm, hp⟩ := start_erase ht h
  erase_sim_correct hc hm hp hsafe

end safecc.Compiler.Erase
