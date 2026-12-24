-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Interp

/-!
# Abstract machine: a small-step semantics

This is a second semantics of the core language: an abstract machine in the
style of the CEK machine (Felleisen and Friedman 1986). A machine state is
the term being evaluated, its local environment, and a *continuation*: the
list of frames saying what to do with the result. Memory is threaded
alongside. One transition (`step`) does a bounded amount of work, and there
is no fuel: a program that runs forever is a machine that never reaches a
final state.

The compiler-correctness theorem will be stated against this semantics:
small steps make it possible to talk about non-terminating programs, and to
match machine states with the states of compiled code.

`safecc.C.MachineEquiv` proves that the machine and the interpreter agree:
for every result except running out of fuel, the interpreter produces it
for some fuel exactly when the machine reaches it in some number of steps.

The transitions reuse the interpreter's primitive actions (`Act`), so both
semantics share their treatment of memory, conversions and operators, and
differ only in how they handle control.

## Control

* An expression's result is passed to the frame on top of the
  continuation (states `retLv`, `retRv`, `retArgs`).
* A statement's outcome (`normal`, `break`, `continue`, `return`, `goto`)
  is passed the same way (state `out`). Loop frames consume `break` and
  `continue`; a `goto` travels outwards to a `catchF` frame for a statement
  that contains its label (see `Stmt.catches`).
* A loop's next iteration replaces the loop's frame instead of pushing a
  new one, so the continuation does not grow with the number of iterations.
* A call pushes `retF`, which ends the lifetime of the parameters and
  turns the body's outcome into the returned value.
-/

namespace safecc.C.Machine

open Interp

/-- What to do with the result of a sub-term (one level of a
continuation). Frames for a binary operator come in pairs: `…1F` waits for
the left operand and holds the right one, `…2F` holds the left operand's
value and waits for the right one. -/
inductive Frame where
  -- lvalues
  | derefF
  | memberF (kind : CompositeKind) (tag f : String)
  -- rvalues
  | loadF (t : CType)
  | addrF
  | unopF (op : UnOp) (k : IntKind)
  | lnotF
  | castF (dst : CType)
  | binop1F (op : DataModel.ArithOp) (k : IntKind) (env : Env) (e2 : Expr)
  | binop2F (op : DataModel.ArithOp) (k : IntKind) (a : Int)
  | cmp1F (op : DataModel.CmpOp) (k : IntKind) (env : Env) (e2 : Expr)
  | cmp2F (op : DataModel.CmpOp) (k : IntKind) (a : Int)
  | ptrCmp1F (op : DataModel.CmpOp) (env : Env) (e2 : Expr)
  | ptrCmp2F (op : DataModel.CmpOp) (p : Pointer)
  | ptrAdd1F (elem : CType) (env : Env) (e2 : Expr)
  | ptrAdd2F (elem : CType) (p : Pointer)
  | ptrDiff1F (elem : CType) (env : Env) (e2 : Expr)
  | ptrDiff2F (elem : CType) (p : Pointer)
  | andF (env : Env) (e2 : Expr)
  | orF (env : Env) (e2 : Expr)
  /-- Convert the value to `0` or `1` (the right operand of `&&`, `||`). -/
  | truthF
  | condF (env : Env) (e1 e2 : Expr)
  | assign1F (t : CType) (env : Env) (rhs : Expr)
  | assign2F (t : CType) (p : Pointer)
  | assignOp1F (lk : IntKind) (op : DataModel.ArithOp) (ck : IntKind) (post : Bool)
      (env : Env) (rhs : Expr)
  /-- The right operand is evaluated: read the object at `p` (§6.5.16.2p3). -/
  | assignOp2F (lk : IntKind) (op : DataModel.ArithOp) (ck : IntKind) (post : Bool)
      (p : Pointer)
  /-- The object is read too: compute and store. -/
  | assignOp3F (lk : IntKind) (op : DataModel.ArithOp) (ck : IntKind) (post : Bool)
      (p : Pointer) (old : Value)
  | ptrAssign1F (elem : CType) (post : Bool) (env : Env) (n : Expr)
  | ptrAssign2F (elem : CType) (post : Bool) (p : Pointer)
  | ptrAssign3F (elem : CType) (post : Bool) (p old : Pointer)
  | vloadF (k : IntKind)
  | vstore1F (k : IntKind) (env : Env) (rhs : Expr)
  | vstore2F (k : IntKind) (p : Pointer)
  | commaF (env : Env) (e2 : Expr)
  | call1F (fty : CType) (env : Env) (args : List Expr)
  | call2F (fty : CType) (fv : Value)
  | arg1F (env : Env) (es : List Expr)
  | arg2F (v : Value)
  -- statements
  | exprF
  | returnF
  /-- Resume a `goto` to a label inside `s` (see `Stmt.catches`). -/
  | catchF (env : Env) (s : Stmt)
  | seqF (env : Env) (s2 : Stmt)
  | iteF (env : Env) (s1 s2 : Stmt)
  | whileCondF (env : Env) (c : Expr) (body : Stmt)
  | whileF (env : Env) (c : Expr) (body : Stmt)
  | doWhileF (env : Env) (body : Stmt) (c : Expr)
  | doWhileCondF (env : Env) (body : Stmt) (c : Expr)
  | forCondF (env : Env) (c : Expr) (step : Option Expr) (body : Stmt)
  | forF (env : Env) (cond : Option Expr) (step : Option Expr) (body : Stmt)
  | forStepF (env : Env) (cond : Option Expr) (step : Option Expr) (body : Stmt)
  | switchF (env : Env) (body : Stmt)
  | switchBodyF
  /-- End the lifetime of a block's objects. -/
  | blockF (ids : List AllocId)
  /-- Return from a function. -/
  | retF (fd : FunDef) (ids : List AllocId)
  deriving Inhabited

abbrev Cont := List Frame

/-- Machine states. Memory is kept separately, in the `Act` monad. -/
inductive State where
  /-- Evaluate the lvalue `e`. -/
  | lv (env : Env) (e : Expr) (k : Cont)
  /-- Evaluate the rvalue `e`. -/
  | rv (env : Env) (e : Expr) (k : Cont)
  /-- Evaluate the arguments `es`, left to right. -/
  | args (env : Env) (es : List Expr) (k : Cont)
  /-- Execute `s`, seeking the label `tgt` if present. -/
  | stmt (env : Env) (s : Stmt) (tgt : Option Label) (k : Cont)
  /-- Call the function `fv` with the arguments `vs`. -/
  | call (fty : CType) (fv : Value) (vs : List Value) (k : Cont)
  | retLv (p : Pointer) (k : Cont)
  | retRv (v : Value) (k : Cont)
  | retArgs (vs : List Value) (k : Cont)
  | out (o : Outcome) (k : Cont)
  deriving Inhabited

/-- Final states: a value with nothing left to do. -/
def State.isFinal : State → Bool
  | .retRv _ [] => true
  | _ => false

/-- One transition. -/
def step (ctx : Ctx Stmt) : State → Act State
  | .lv env e k =>
    match e with
    | .var x => do return .retLv (← lookupVar ctx env x) k
    | .deref e => pure (.rv env e (.derefF :: k))
    | .member e kd tag f => pure (.lv env e (.memberF kd tag f :: k))
    | _ => stuck "not an lvalue"
  | .rv env e k =>
    match e with
    | .intConst ik v => do return .retRv (← constVal ctx ik v) k
    | .nullPtr _ => pure (.retRv (.ptr .null) k)
    | .load t e => pure (.lv env e (.loadF t :: k))
    | .addrOf e | .decay e => pure (.lv env e (.addrF :: k))
    | .funcAddr f => do return .retRv (← funcVal ctx f) k
    | .unop op ik e => pure (.rv env e (.unopF op ik :: k))
    | .lnot e => pure (.rv env e (.lnotF :: k))
    | .binop op ik e1 e2 => pure (.rv env e1 (.binop1F op ik env e2 :: k))
    | .cmp op ik e1 e2 => pure (.rv env e1 (.cmp1F op ik env e2 :: k))
    | .ptrCmp op e1 e2 => pure (.rv env e1 (.ptrCmp1F op env e2 :: k))
    | .ptrAdd elem e1 e2 => pure (.rv env e1 (.ptrAdd1F elem env e2 :: k))
    | .ptrDiff elem e1 e2 => pure (.rv env e1 (.ptrDiff1F elem env e2 :: k))
    | .cast _ dst e => pure (.rv env e (.castF dst :: k))
    | .logAnd e1 e2 => pure (.rv env e1 (.andF env e2 :: k))
    | .logOr e1 e2 => pure (.rv env e1 (.orF env e2 :: k))
    | .cond c e1 e2 => pure (.rv env c (.condF env e1 e2 :: k))
    | .assign t lhs rhs => pure (.lv env lhs (.assign1F t env rhs :: k))
    | .assignOp lk op ck post lhs rhs =>
      pure (.lv env lhs (.assignOp1F lk op ck post env rhs :: k))
    | .ptrAssignAdd elem post lhs n => pure (.lv env lhs (.ptrAssign1F elem post env n :: k))
    | .vload ik e => pure (.lv env e (.vloadF ik :: k))
    | .vstore ik lhs rhs => pure (.lv env lhs (.vstore1F ik env rhs :: k))
    | .comma e1 e2 => pure (.rv env e1 (.commaF env e2 :: k))
    | .call fty f as => pure (.rv env f (.call1F fty env as :: k))
    | .var _ | .deref _ | .member .. => stuck "lvalue used as an rvalue"
  | .args env es k =>
    match es with
    | [] => pure (.retArgs [] k)
    | e :: es => pure (.rv env e (.arg1F env es :: k))
  | .stmt env s tgt k =>
    match s, tgt with
    | .skip, none => pure (.out .normal k)
    | .expr e, none => pure (.rv env e (.exprF :: k))
    | .seq s1 s2, none => pure (.stmt env s1 none (.seqF env s2 :: .catchF env (.seq s1 s2) :: k))
    | .seq s1 s2, some l =>
      let k' := Frame.catchF env (.seq s1 s2) :: k
      pure (if s1.hasLabel l then .stmt env s1 (some l) (.seqF env s2 :: k')
        else .stmt env s2 (some l) k')
    | .ite c s1 s2, none => pure (.rv env c (.iteF env s1 s2 :: .catchF env (.ite c s1 s2) :: k))
    | .ite c s1 s2, some l =>
      pure (.stmt env (if s1.hasLabel l then s1 else s2) (some l) (.catchF env (.ite c s1 s2) :: k))
    | .while c body, none => pure (.rv env c (.whileCondF env c body :: k))
    | .while c body, some l => pure (.stmt env body (some l) (.whileF env c body :: k))
    | .doWhile body c, tgt => pure (.stmt env body tgt (.doWhileF env body c :: k))
    | .for (some c) step body, none => pure (.rv env c (.forCondF env c step body :: k))
    | .for cond step body, tgt => pure (.stmt env body tgt (.forF env cond step body :: k))
    | .break, none => pure (.out .brk k)
    | .continue, none => pure (.out .cont k)
    | .return none, none => pure (.out (.ret none) k)
    | .return (some e), none => pure (.rv env e (.returnF :: k))
    | .block decls body, tgt => do
      let r ← allocObjects ctx env decls
      pure (.stmt r.1 body tgt (.blockF r.2 :: k))
    | .labeled l s, none => pure (.stmt env s none (.catchF env (.labeled l s) :: k))
    | .labeled l s, some l' =>
      pure (.stmt env s (if l == l' then none else some l') (.catchF env (.labeled l s) :: k))
    | .switch _ e body, none => pure (.rv env e (.switchF env body :: k))
    | .switch _ _ body, some l => pure (.stmt env body (some l) (.switchBodyF :: k))
    | .goto l, none => pure (.out (.goto l) k)
    | .uninit x t, none => do
      uninitVar ctx env x t
      pure (.out .normal k)
    | _, some _ => stuck "label not found"
  | .call fty fv vs k => do
    let r ← enterFun ctx fty fv vs
    pure (.stmt r.2.1 r.1.body none (.retF r.1 r.2.2 :: k))
  | .retLv p (f :: k) =>
    match f with
    | .memberF kd tag fld => do return .retLv (← memberPtr ctx p kd tag fld) k
    | .loadF t => do return .retRv (← loadVal ctx t p) k
    | .addrF => pure (.retRv (.ptr p) k)
    | .vloadF ik => do return .retRv (← volatileLoad ctx ik p) k
    | .vstore1F ik env rhs => pure (.rv env rhs (.vstore2F ik p :: k))
    | .assign1F t env rhs => pure (.rv env rhs (.assign2F t p :: k))
    | .assignOp1F lk op ck post env rhs => pure (.rv env rhs (.assignOp2F lk op ck post p :: k))
    | .ptrAssign1F elem post env n => pure (.rv env n (.ptrAssign2F elem post p :: k))
    | _ => stuck "machine: lvalue passed to a wrong frame"
  | .retRv v (f :: k) =>
    match f with
    | .derefF => do return .retLv (← asPtr v) k
    | .unopF op ik => do return .retRv (← unopVal ctx op ik v) k
    | .lnotF => do return .retRv (← lnotVal v) k
    | .castF dst => do return .retRv (← castVal ctx dst v) k
    | .binop1F op ik env e2 => do
      let a ← asIntOf ik v
      pure (.rv env e2 (.binop2F op ik a :: k))
    | .binop2F op ik a => do return .retRv (← binopVal ctx op ik a v) k
    | .cmp1F op ik env e2 => do
      let a ← asIntOf ik v
      pure (.rv env e2 (.cmp2F op ik a :: k))
    | .cmp2F op ik a => do return .retRv (← cmpVal op ik a v) k
    | .ptrCmp1F op env e2 => do
      let p ← asPtr v
      pure (.rv env e2 (.ptrCmp2F op p :: k))
    | .ptrCmp2F op p => do return .retRv (← ptrCmpVal op p v) k
    | .ptrAdd1F elem env e2 => do
      let p ← asPtr v
      pure (.rv env e2 (.ptrAdd2F elem p :: k))
    | .ptrAdd2F elem p => do return .retRv (← ptrAddVal ctx elem p v) k
    | .ptrDiff1F elem env e2 => do
      let p ← asPtr v
      pure (.rv env e2 (.ptrDiff2F elem p :: k))
    | .ptrDiff2F elem p => do return .retRv (← ptrDiffVal ctx elem p v) k
    | .andF env e2 => do
      let b ← truth v
      pure (if b then .rv env e2 (.truthF :: k) else .retRv (intVal false) k)
    | .orF env e2 => do
      let b ← truth v
      pure (if b then .retRv (intVal true) k else .rv env e2 (.truthF :: k))
    | .truthF => do return .retRv (← truthVal v) k
    | .condF env e1 e2 => do
      let b ← truth v
      pure (.rv env (if b then e1 else e2) k)
    | .assign2F t p => do return .retRv (← assignVal ctx t p v) k
    | .assignOp2F lk op ck post p => do
      let old ← loadVal ctx (.int lk) p
      pure (.retRv v (.assignOp3F lk op ck post p old :: k))
    | .assignOp3F lk op ck post p old => do
      return .retRv (← assignOpVal ctx lk op ck post p old v) k
    | .ptrAssign2F elem post p => do
      let old ← loadPtr ctx elem p
      pure (.retRv v (.ptrAssign3F elem post p old :: k))
    | .ptrAssign3F elem post p old => do
      return .retRv (← ptrAssignAddVal ctx elem post p old v) k
    | .vstore2F ik p => do return .retRv (← volatileStore ctx ik p v) k
    | .commaF env e2 => pure (.rv env e2 k)
    | .call1F fty env as => pure (.args env as (.call2F fty v :: k))
    | .arg1F env es => pure (.args env es (.arg2F v :: k))
    | .exprF => pure (.out .normal k)
    | .returnF => pure (.out (.ret (some v)) k)
    | .iteF env s1 s2 => do
      let b ← truth v
      pure (.stmt env (if b then s1 else s2) none k)
    | .whileCondF env c body => do
      let b ← truth v
      pure (if b then .stmt env body none (.whileF env c body :: k) else .out .normal k)
    | .doWhileCondF env body c => do
      let b ← truth v
      pure (if b then .stmt env (.doWhile body c) none k else .out .normal k)
    | .forCondF env c st body => do
      let b ← truth v
      pure (if b then .stmt env body none (.forF env (some c) st body :: k) else .out .normal k)
    | .forStepF env cond st body => pure (.stmt env (.for cond st body) none k)
    | .switchF env body => do
      let t ← switchTarget ctx.dm body v
      pure (match t with
        | some l => .stmt env body (some l) (.switchBodyF :: k)
        | none => .out .normal k)
    | _ => stuck "machine: value passed to a wrong frame"
  | .retArgs vs (f :: k) =>
    match f with
    | .call2F fty fv => pure (.call fty fv vs k)
    | .arg2F v => pure (.retArgs (v :: vs) k)
    | _ => stuck "machine: arguments passed to a wrong frame"
  | .out o (f :: k) =>
    match f with
    | .catchF env s =>
      pure (match o with
        | .goto l => if s.catches l then .stmt env s (some (.named l)) k else .out o k
        | o => .out o k)
    | .seqF env s2 =>
      pure (match o with
        | .normal => .stmt env s2 none k
        | o => .out o k)
    | .whileF env c body =>
      pure (match o with
        | .normal | .cont => .stmt env (.while c body) none k
        | .brk => .out .normal k
        | o => .out o k)
    | .doWhileF env body c =>
      pure (match o with
        | .normal | .cont => .rv env c (.doWhileCondF env body c :: k)
        | .brk => .out .normal k
        | o => .out o k)
    | .forF env cond st body =>
      pure (match o with
        | .normal | .cont =>
          match st with
          | some e => .rv env e (.forStepF env cond st body :: k)
          | none => .stmt env (.for cond st body) none k
        | .brk => .out .normal k
        | o => .out o k)
    | .switchBodyF =>
      pure (match o with
        | .brk => .out .normal k
        | o => .out o k)
    | .blockF ids => do
      killAll ids
      pure (.out o k)
    | .retF fd ids => do return .retRv (← leaveFun ctx fd ids o) k
    | _ => stuck "machine: outcome passed to a wrong frame"
  | .retLv _ [] | .retRv _ [] | .retArgs _ [] | .out _ [] => stuck "machine: empty continuation"

/-- Take at most `n` steps, stopping early at a final state. -/
def run (ctx : Ctx Stmt) : Nat → State → Mem → Except Fault (State × Mem)
  | 0, s, m => .ok (s, m)
  | n + 1, s, m =>
    if s.isFinal then .ok (s, m)
    else
      match step ctx s m with
      | .ok (s', m') => run ctx n s' m'
      | .error f => .error f

/-- Run `int main(void)` for at most `steps` transitions: its return value
and the final memory, which holds the observable events. Not reaching a
final state in time is reported as `outOfFuel`. -/
def runMain (t : safecc.Target) (prog : Program) (pf : Platform) (steps : Nat) :
    Except Stop (Value × Mem) := do
  let (ctx, m, mainPtr) ← startProgram t prog pf
  match run ctx steps (.call mainType (.ptr mainPtr) [] []) m with
  | .ok (.retRv v [], m') => .ok (v, m')
  | .ok _ => .error .outOfFuel
  | .error f => .error f.toStop

/-- Run a program for at most `steps` transitions. -/
def runProgram (t : safecc.Target) (prog : Program) (steps : Nat := 10000000)
    (pf : Platform := {}) : Except Stop Int := do
  let (v, _) ← runMain t prog pf steps
  exitStatus v

/-- Run a program and return its exit status and its observable events,
oldest first. -/
def runTrace (t : safecc.Target) (prog : Program) (pf : Platform := {})
    (steps : Nat := 10000000) : Except Stop (Int × List Event) := do
  let (v, m) ← runMain t prog pf steps
  return (← exitStatus v, m.events.reverse)

/-- The observable events after `n` steps, oldest first, if the machine has
not faulted by then. For a program that never terminates, these prefixes
are its observable behaviour. -/
def eventsAfter (t : safecc.Target) (prog : Program) (pf : Platform) (n : Nat) :
    Option (List Event) :=
  match startProgram t prog pf with
  | .ok (ctx, m, mainPtr) =>
    match run ctx n (.call mainType (.ptr mainPtr) [] []) m with
    | .ok (_, m') => some m'.events.reverse
    | .error _ => none
  | .error _ => none

end safecc.C.Machine
