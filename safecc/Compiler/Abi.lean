-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Loc

/-!
# The calling-convention language

The fifth intermediate language (pass 6 of `docs/planning/04-compiler.md`).
Its programs are those of the location language (`safecc.Compiler.Loc`):
the same graphs and instructions over locations, the same scopes and
abstract memory. What changes is who owns the registers.

* **One register file.** The 32 integer registers belong to the machine,
  not to an activation: a call starts the callee with the caller's
  registers, and a return gives the caller the callee's. Only the stack
  slots (locations `32 + i`) belong to an activation.
* **Arguments and results in registers** (RISC-V ELF psABI, "Integer
  Calling Convention"): a call passes its arguments in `a0`–`a7`
  (`x10`–`x17`), at most eight of them, and a function returns its result
  in `a0`. The instruction `call d fty f args` ignores `d` and `args`: the
  code puts the arguments in place before it and reads the result after
  it. `ret t` puts the returned value in `a0`.

Nothing in the semantics keeps a register's value across a call: the code
does, by saving the callee-saved registers it uses (`s0`–`s11`) in stack
slots and restoring them before it returns, as the psABI requires
(`safecc.Compiler.CallConv`).

The return address and the stack pointer are still implicit in the stack
of activations; passes 8 and 9 make them explicit.
-/

namespace safecc.Compiler.Abi

open safecc.C (Ident CType Value Pointer Env Ctx Act AllocId Fun Mem Platform Stop Fault
  startProgram mainType exitStatus)
open safecc.C.Interp
open Cfg (Node Scope)
open Sel (Val Regs Graph Program FunDef Op Instr)
open Loc (Loc)

/-- An activation: its function, the parameters' allocations, the current
node, the variables in scope, and its stack slots (`slots i` is location
`32 + i`). -/
structure Activation where
  fd : FunDef
  params : List AllocId
  pc : Node
  env : Env
  scopes : List Scope
  slots : Regs
  deriving Inhabited

/-- Machine states. `regs` holds the registers `x0`–`x31` (indices from 32
on are not used). A suspended caller's activation waits on the stack at the
node after its call. -/
inductive State where
  | run (a : Activation) (regs : Regs) (stk : List Activation)
  | call (fty : CType) (fv : Val) (regs : Regs) (stk : List Activation)
  | ret (regs : Regs) (stk : List Activation)
  deriving Inhabited

/-- The registers `a0`–`a7` of the psABI: `x10`–`x17`. -/
def argReg (i : Nat) : Nat := 10 + i

/-- The number of argument registers. -/
def nArgRegs : Nat := 8

/-- The values of all locations: the registers, then the slots. -/
def view (regs : Regs) (slots : Regs) : Regs :=
  fun l => if l < 32 then regs l else slots (l - 32)

/-- Write location `l`. -/
def write (regs slots : Regs) (l : Loc) (v : Val) : Regs × Regs :=
  if l < 32 then (regs.set l v, slots) else (regs, slots.set (l - 32) v)

/-- Write the destination of an operation, if it has one and a value. -/
def setDest (regs slots : Regs) : Option Loc → Option Val → Regs × Regs
  | some d, some v => write regs slots d v
  | _, _ => (regs, slots)

variable (ctx : Ctx Graph)

/-- One transition. -/
def step : State → Act State
  | .run a regs stk =>
    let r := view regs a.slots
    match a.fd.body.code[a.pc]? with
    | none => stuck "abi: no instruction"
    | some i =>
      match i with
      | .jump k s => do
        let c ← Cfg.closeScopes k a.env a.scopes
        pure (.run { a with pc := s, env := c.1, scopes := c.2 } regs stk)
      | .op (.call _ fty f _) s => do
        let fv ← Sel.callee ctx r f
        pure (.call fty fv regs ({ a with pc := s } :: stk))
      | .op o s => do
        let v ← o.eval ctx a.env r
        let w := setDest regs a.slots o.dest v
        pure (.run { a with pc := s, slots := w.2 } w.1 stk)
      | .cond t s1 s2 =>
        if (r t).isWord then
          pure (.run { a with pc := if (r t).bits (Sel.xlen ctx) != 0 then s1 else s2 } regs stk)
        else stuck "abi: condition is not a word"
      | .jumpTable t cases dflt =>
        if (r t).isWord then
          pure (.run { a with pc := (cases.lookup ((r t).bits (Sel.xlen ctx))).getD dflt }
            regs stk)
        else stuck "abi: condition is not a word"
      | .enter decls s => do
        let e ← allocObjects ctx a.env decls
        pure (.run { a with pc := s, env := e.1, scopes := (e.2, a.env) :: a.scopes } regs stk)
      | .uninit x t s => do
        uninitVar ctx a.env x t
        pure (.run { a with pc := s } regs stk)
      | .ret t => do
        let _ ← Cfg.closeScopes a.scopes.length a.env a.scopes
        let v ← leaveFun ctx a.fd a.params
          (.ret (t.map fun t => Sel.toValue ctx.dm a.fd.ret (r t)))
        pure (.ret (regs.set (argReg 0) (Sel.ofValue (Sel.xlen ctx) v)) stk)
      | .exit t =>
        match r t with
        | .int n => pure (.ret (regs.set (argReg 0) (.int n)) [])
        | _ => stuck "abi: the status is not an integer"
      | .unreachable => stuck "abi: unreachable"
  | .call fty fv regs stk => do
    let fd ← lookupFun ctx (← Sel.asPtr fv)
    if nArgRegs < fd.params.length then stuck "abi: more than eight arguments"
    let vs := (List.range fd.params.length).map fun i => regs (argReg i)
    let b ← bindParams ctx fty fd.type fd.params (Sel.argValues ctx.dm fd.params vs)
    pure (.run { fd, params := b.2, pc := fd.body.entry, env := b.1, scopes := [],
                 slots := Sel.Regs.init } regs stk)
  | .ret regs (a :: stk) => pure (.run a regs stk)
  | .ret _ [] => stuck "abi: return from the program"

/-- The machine as a transition system. `main` returns an `int` in `a0`
(§5.1.2.2.3, §6.3.1.3). -/
def lts : LTS where
  S := State × Mem
  step := fun (s, m) => step ctx s m
  final := fun (s, _) =>
    match s with
    | .ret regs [] =>
      match regs (argReg 0) with
      | .int n => some (ctx.dm.convert .int n)
      | _ => none
    | _ => none
  events := fun (_, m) => m.events.reverse

def State.isFinal : State → Bool
  | .ret _ [] => true
  | _ => false

def run : Nat → State → Mem → Except Fault (State × Mem)
  | 0, s, m => .ok (s, m)
  | n + 1, s, m =>
    if s.isFinal then .ok (s, m)
    else
      match step ctx s m with
      | .ok (s', m') => run n s' m'
      | .error f => .error f

/-- Run `int main(void)` for at most `steps` transitions: its exit status.
The registers start with no value. -/
def runProgram (t : safecc.Target) (prog : Program) (steps : Nat := 10000000)
    (pf : Platform := {}) : Except Stop Int := do
  let (ctx, m, mainPtr) ← startProgram t prog pf
  match run ctx steps (.call mainType (.ptr mainPtr) Sel.Regs.init []) m with
  | .ok (.ret regs [], _) => exitStatus (Sel.toValue ctx.dm (.int .int) (regs (argReg 0)))
  | .ok _ => .error .outOfFuel
  | .error f => .error f.toStop

end safecc.Compiler.Abi

namespace safecc.Compiler.Abi

open safecc.C safecc.C.Interp

/-! ## The trace only grows -/

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact Sel.grows_asPtr _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact Sel.grows_eval _ _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact Sel.grows_callee _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact Cfg.grows_closeScopes _ _ _)

theorem grows_step (ctx : Ctx Sel.Graph) (s : State) : Grows (step ctx s) := by
  match s with
  | .run a regs stk =>
    simp only [step]
    split
    · grows
    · rename_i i _
      cases i with
      | op o s => cases o <;> simp only <;> grows
      | _ => simp only; grows
  | .call .. => simp only [step]; grows
  | .ret _ [] => simp only [step]; grows
  | .ret _ (a :: k) => simp only [step]; grows

theorem lts_eventsGrow (ctx : Ctx Sel.Graph) : (lts ctx).EventsGrow := by
  intro s s' h
  exact List.reverse_prefix.mpr ((grows_step ctx s.1).prop h)

end safecc.Compiler.Abi
