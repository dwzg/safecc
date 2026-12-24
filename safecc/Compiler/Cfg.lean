-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Flat

/-!
# The control-flow-graph language

The second intermediate language (pass 2 of `docs/planning/04-compiler.md`).
A function body is a graph: an array of instructions, each naming its
successors by index. Structured statements, `goto`, `switch` and labels
are gone; what remains of them is explicit control flow.

Instructions compute with the flat language's three-address instructions
(`Flat.Instr`) over the same temporaries. Block scopes stay, as explicit
instructions: `enter` allocates a block's objects and opens a scope; `jump
k` closes the `k` innermost scopes (ending their objects' lifetimes,
§6.2.4p2) before it continues, which is how `break`, `continue`, `goto`
and falling out of a block leave blocks. `ret` closes every open scope.

## Semantics

A machine whose state is the current activation (function, program
point, variables in scope, open scopes, temporaries) and a stack of
suspended callers.
-/

namespace safecc.Compiler.Cfg

open safecc.C (Ident Label IntKind CType Value Pointer Env Ctx Act Outcome AllocId
  Fun Prog Mem Platform Stop Fault Event startProgram mainType exitStatus)
open safecc.C.Interp
open Flat (Temp Temps)

/-- Program points: indices into a function's code. -/
abbrev Node := Nat

/-- Graph instructions. -/
inductive Instr where
  /-- Close the `k` innermost scopes, then continue at `s`. -/
  | jump (k : Nat) (s : Node)
  /-- A three-address instruction (a call suspends this activation). -/
  | op (i : Flat.Instr) (s : Node)
  /-- Continue at `s1` if the scalar in `t` is non-zero, else at `s2`
  (§6.8.4.1, §6.8.5). -/
  | cond (t : Temp) (s1 s2 : Node)
  /-- Continue at the first node of `cases` whose value is the integer in
  `t`, else at `dflt` (§6.8.4.2p5). The values must be in range of the
  integer's kind (`caseCheck`). -/
  | jumpTable (t : Temp) (cases : List (Int × Node)) (dflt : Node)
  /-- Allocate the objects of a block and open a scope for them
  (§6.2.4p6, §6.8.2). -/
  | enter (decls : List (Ident × CType)) (s : Node)
  /-- Make the object `x` indeterminate (§6.2.4p6). -/
  | uninit (x : Ident) (t : CType) (s : Node)
  /-- Close every scope and return, with the value in `t` if present. -/
  | ret (t : Option Temp)
  /-- End the program with the `int` in `t` as its status, as if `main`
  had returned it (§5.1.2.2.3): the calls in progress are abandoned. -/
  | exit (t : Temp)
  /-- A point no execution of a correct program reaches (a `goto` without
  a target, `break` outside a loop). -/
  | unreachable
  deriving Inhabited

/-- A function body. -/
structure Graph where
  code : Array Instr
  entry : Node
  deriving Inhabited

abbrev FunDef := Fun Graph
abbrev Program := Prog Graph

/-- An open scope: the objects it allocated, and the variables in scope
before it. -/
abbrev Scope := List AllocId × Env

/-- An activation of a function. -/
structure Activation where
  fd : FunDef
  /-- The allocations of the parameters. -/
  params : List AllocId
  pc : Node
  env : Env
  scopes : List Scope
  tmp : Temps
  deriving Inhabited

/-- A suspended caller: the returned value goes to temporary `d`. -/
structure Frame where
  d : Temp
  act : Activation
  deriving Inhabited

abbrev Stack := List Frame

inductive State where
  /-- Execute the instruction at `a.pc`. -/
  | run (a : Activation) (stk : Stack)
  /-- Call the function `fv` with the arguments `vs`. -/
  | call (fty : CType) (fv : Value) (vs : List Value) (stk : Stack)
  /-- A function returned `v`. -/
  | ret (v : Value) (stk : Stack)
  deriving Inhabited

/-- Close `k` scopes, innermost first. -/
def closeScopes : Nat → Env → List Scope → Act (Env × List Scope)
  | 0, env, scopes => pure (env, scopes)
  | _ + 1, _, [] => stuck "cfg: no scope to close"
  | k + 1, _, (ids, env) :: scopes => do
    killAll ids
    closeScopes k env scopes

/-- One transition. -/
def step (ctx : Ctx Graph) : State → Act State
  | .run a stk =>
    match a.fd.body.code[a.pc]? with
    | none => stuck "cfg: no instruction"
    | some i =>
      match i with
      | .jump k s => do
        let r ← closeScopes k a.env a.scopes
        pure (.run { a with pc := s, env := r.1, scopes := r.2 } stk)
      | .op (.call d fty f args) s => do
        let fv ← f.eval ctx a.tmp
        pure (.call fty fv (args.map a.tmp) (⟨d, { a with pc := s }⟩ :: stk))
      | .op i s => do
        let v ← i.eval ctx a.env a.tmp
        pure (.run { a with pc := s, tmp := a.tmp.set i.dest v } stk)
      | .cond t s1 s2 => do
        let b ← truth (a.tmp t)
        pure (.run { a with pc := if b then s1 else s2 } stk)
      | .jumpTable t cases dflt => do
        let x ← asPromInt (a.tmp t)
        caseCheck ctx.dm (cases.map (·.1)) (a.tmp t)
        pure (.run { a with pc := (cases.lookup x).getD dflt } stk)
      | .enter decls s => do
        let r ← allocObjects ctx a.env decls
        pure (.run { a with pc := s, env := r.1, scopes := (r.2, a.env) :: a.scopes } stk)
      | .uninit x t s => do
        uninitVar ctx a.env x t
        pure (.run { a with pc := s } stk)
      | .ret t => do
        let _ ← closeScopes a.scopes.length a.env a.scopes
        let v ← leaveFun ctx a.fd a.params (.ret (t.map a.tmp))
        pure (.ret v stk)
      | .exit t =>
        match a.tmp t with
        | .int .int x => pure (.ret (.int .int x) [])
        | _ => stuck "cfg: the status is not an int"
      | .unreachable => stuck "cfg: unreachable"
  | .call fty fv vs stk => do
    let r ← enterFun ctx fty fv vs
    pure (.run { fd := r.1, params := r.2.2, pc := r.1.body.entry, env := r.2.1, scopes := [],
                 tmp := Temps.init } stk)
  | .ret v (f :: stk) =>
    pure (.run { f.act with tmp := f.act.tmp.set f.d v } stk)
  | .ret _ [] => stuck "cfg: return from the program"

/-- The graph machine as a transition system. -/
def lts (ctx : Ctx Graph) : LTS where
  S := State × Mem
  step := fun (s, m) => step ctx s m
  final := fun (s, _) =>
    match s with
    | .ret v [] =>
      match v with
      | .int _ x => some x
      | _ => none
    | _ => none
  events := fun (_, m) => m.events.reverse

/-- Final states: `main` has returned. -/
def State.isFinal : State → Bool
  | .ret _ [] => true
  | _ => false

/-- Take at most `n` steps, stopping early at a final state. -/
def run (ctx : Ctx Graph) : Nat → State → Mem → Except Fault (State × Mem)
  | 0, s, m => .ok (s, m)
  | n + 1, s, m =>
    if s.isFinal then .ok (s, m)
    else
      match step ctx s m with
      | .ok (s', m') => run ctx n s' m'
      | .error f => .error f

/-- Run `int main(void)` for at most `steps` transitions. -/
def runMain (t : safecc.Target) (prog : Program) (pf : Platform) (steps : Nat) :
    Except Stop (Value × Mem) := do
  let (ctx, m, mainPtr) ← startProgram t prog pf
  match run ctx steps (.call mainType (.ptr mainPtr) [] []) m with
  | .ok (.ret v [], m') => .ok (v, m')
  | .ok _ => .error .outOfFuel
  | .error f => .error f.toStop

/-- Run a program for at most `steps` transitions. -/
def runProgram (t : safecc.Target) (prog : Program) (steps : Nat := 10000000)
    (pf : Platform := {}) : Except Stop Int := do
  let (v, _) ← runMain t prog pf steps
  exitStatus v

/-! ## The trace only grows -/

theorem grows_closeScopes (k : Nat) (env : Env) (scopes : List Scope) :
    Grows (closeScopes k env scopes) := by
  induction k generalizing env scopes with
  | zero => simp only [closeScopes]; grows
  | succ k ih =>
    cases scopes with
    | nil => simp only [closeScopes]; grows
    | cons sc scopes =>
      obtain ⟨ids, env'⟩ := sc
      simp only [closeScopes]
      exact grows_bind (grows_killAll ids) fun _ => ih env' scopes

theorem grows_step (ctx : Ctx Graph) (s : State) : Grows (step ctx s) := by
  match s with
  | .run a stk =>
    simp only [step]
    split
    · grows
    · rename_i i _
      cases i with
      | op i s => cases i <;> simp only <;> grows
      | jump k s => exact grows_bind (grows_closeScopes _ _ _) fun _ => by grows
      | ret t =>
        exact grows_bind (grows_closeScopes _ _ _) fun _ => by grows
      | _ => simp only; grows
  | .call .. => simp only [step]; grows
  | .ret v [] => simp only [step]; grows
  | .ret v (f :: k) => simp only [step]; grows

theorem lts_eventsGrow (ctx : Ctx Graph) : (lts ctx).EventsGrow := by
  intro s s' h
  exact List.reverse_prefix.mpr ((grows_step ctx s.1).prop h)

end safecc.Compiler.Cfg
