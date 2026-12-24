-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Behaviour
import safecc.C.Events
import safecc.C.FastStart

/-!
# The flat language

The first intermediate language of the compiler (pass 1 of
`docs/planning/04-compiler.md`). It differs from the core language in one
way: **expressions are gone**. Each is replaced by *code*, a tree of
three-address instructions over numbered *temporaries*, which makes the
order of evaluation and every side effect explicit. Statements keep their
structure (loops, blocks, labels, `switch`, `goto`); the next pass turns
them into a control-flow graph.

Each function activation has its own temporaries. Variables, and the memory
layout, are those of the core language: a variable is still an object in
memory, reached through its address.

## Semantics

An abstract machine like the C machine (`safecc.C.Machine`), with the same
continuation frames for statements. Instructions reuse the C semantics'
primitive actions (`safecc.C.Interp`), so the meaning of every operator,
conversion and memory access is shared, not restated. A statement-level
test (the condition of `if`, a loop, `switch`, the value of `return`) runs
code and then reads a temporary.

A function call is an instruction: it saves the caller's temporaries in a
`resumeF` frame, and the returned value is written to the destination
temporary.
-/

namespace safecc.Compiler.Flat

open safecc.C (Ident Label IntKind CType Value Pointer Env Ctx Act Outcome AllocId UnOp
  CompositeKind DataModel Fun Prog Mem Platform Stop Fault Event startProgram mainType
  exitStatus)
open safecc.C.Interp

/-- Temporaries are numbered. -/
abbrev Temp := Nat

/-- The temporaries of one activation. -/
abbrev Temps := Temp → Value

/-- Fresh temporaries hold no value. -/
def Temps.init : Temps := fun _ => .void

/-- Write `v` to the temporary `d`. -/
def Temps.set (tmp : Temps) (d : Temp) (v : Value) : Temps :=
  fun i => if i = d then v else tmp i

instance : Inhabited Temps := ⟨Temps.init⟩

/-- What a call calls: the function that a pointer in a temporary
designates, or a function by its name (§6.5.2.2p1). The passes keep the
name, so that the code can jump to the function itself (pass 10). -/
inductive Callee where
  | tmp (t : Temp)
  | fn (f : Ident)
  deriving DecidableEq, Repr, Inhabited

/-- The temporary that holds the called function's address, if one does. -/
def Callee.temps : Callee → List Temp
  | .tmp t => [t]
  | .fn _ => []

/-- The callee with its temporary renamed. -/
def Callee.map (φ : Temp → Temp) : Callee → Callee
  | .tmp t => .tmp (φ t)
  | .fn f => .fn f

/-- Three-address instructions. Each writes the temporary `d`; the clause
cited is that of the C operation it performs. -/
inductive Instr where
  /-- An integer constant (§6.4.4.1). -/
  | const (d : Temp) (k : IntKind) (v : Int)
  /-- The `int` value `1` or `0` (§6.5.13p3, §6.5.14p3). -/
  | bool (d : Temp) (b : Bool)
  /-- A null pointer (§6.3.2.3p3). -/
  | null (d : Temp)
  /-- The address of the object `x` (§6.5.1p2, §6.5.3.2p3). -/
  | addrOf (d : Temp) (x : Ident)
  /-- The address of the function `f` (§6.3.2.1p4). -/
  | funcAddr (d : Temp) (f : Ident)
  /-- A pointer to a member (§6.5.2.3). -/
  | member (d a : Temp) (kind : CompositeKind) (tag f : String)
  /-- Lvalue conversion (§6.3.2.1p2). -/
  | load (d : Temp) (t : CType) (a : Temp)
  | unop (d : Temp) (op : UnOp) (k : IntKind) (a : Temp)
  /-- `!a` (§6.5.3.3p5). -/
  | lnot (d a : Temp)
  /-- `a != 0` as an `int` (§6.5.13, §6.5.14). -/
  | truth (d a : Temp)
  /-- Conversion (§6.3). -/
  | cast (d : Temp) (dst : CType) (a : Temp)
  | binop (d : Temp) (op : DataModel.ArithOp) (k : IntKind) (a b : Temp)
  | cmp (d : Temp) (op : DataModel.CmpOp) (k : IntKind) (a b : Temp)
  | ptrCmp (d : Temp) (op : DataModel.CmpOp) (a b : Temp)
  /-- Pointer plus integer (§6.5.6p8). -/
  | ptrAdd (d : Temp) (elem : CType) (a b : Temp)
  /-- Pointer difference (§6.5.6p9). -/
  | ptrDiff (d : Temp) (elem : CType) (a b : Temp)
  /-- Simple assignment through the pointer `a` (§6.5.16.1); `d` gets the
  stored value. -/
  | store (d : Temp) (t : CType) (a b : Temp)
  /-- The old value of the integer object at `a`, for a compound
  assignment (§6.5.16.2). -/
  | loadInt (d : Temp) (k : IntKind) (a : Temp)
  /-- The old value of the pointer object at `a`, for `+=` on a pointer. -/
  | loadPtr (d : Temp) (elem : CType) (a : Temp)
  /-- The rest of a compound assignment through `a`, whose old value is in
  `old` (§6.5.16.2). -/
  | assignOp (d : Temp) (lk : IntKind) (op : DataModel.ArithOp) (ck : IntKind) (post : Bool)
      (a old b : Temp)
  | ptrAssignAdd (d : Temp) (elem : CType) (post : Bool) (a old b : Temp)
  /-- A volatile read (§6.7.3p7). -/
  | vload (d : Temp) (k : IntKind) (a : Temp)
  /-- A volatile write (§6.7.3p7). -/
  | vstore (d : Temp) (k : IntKind) (a b : Temp)
  /-- A copy between temporaries: the read or write of a variable kept in
  a temporary (pass 3), with the value lvalue conversion gives
  (§6.3.2.1p2). -/
  | copy (d a : Temp)
  /-- The value an object of type `t` holds once the value in `a` has been
  stored in it (§6.5.16.1p2), for a variable kept in a temporary. -/
  | norm (d : Temp) (t : CType) (a : Temp)
  /-- Whether `a op b` is defined in kind `k`: the `int` value 1 if it is,
  and 0 if its behaviour is undefined (§6.5p5, §6.5.5p5, §6.5.5p6,
  §6.5.7p3, §6.5.7p4). The test a run-time check makes before the
  operator; no C expression has this instruction. -/
  | arithOk (d : Temp) (op : DataModel.ArithOp) (k : IntKind) (a b : Temp)
  /-- A call of `f` (§6.5.2.2). -/
  | call (d : Temp) (fty : CType) (f : Callee) (args : List Temp)
  deriving Inhabited

/-- Code: instructions in sequence, with conditionals for `&&`, `||` and
`?:`. Code contains no labels and no jumps. -/
inductive Code where
  | skip
  | instr (i : Instr)
  | seq (c1 c2 : Code)
  /-- Run `c1` if the scalar in `t` is non-zero, `c2` otherwise. -/
  | ite (t : Temp) (c1 c2 : Code)
  /-- End the program with the `int` in `t` as its status, as if `main`
  had returned it (§5.1.2.2.3): the calls in progress are abandoned, and
  no object is released. -/
  | exit (t : Temp)
  deriving Inhabited

/-- Statements: those of the core language, with code in place of
expressions. A test runs code, then reads a temporary. -/
inductive Stmt where
  | skip
  | code (c : Code)
  | seq (s1 s2 : Stmt)
  | ite (c : Code) (t : Temp) (s1 s2 : Stmt)
  | while (c : Code) (t : Temp) (body : Stmt)
  | doWhile (body : Stmt) (c : Code) (t : Temp)
  | for (cond : Option (Code × Temp)) (step : Option Code) (body : Stmt)
  | «break»
  | «continue»
  | «return» (e : Option (Code × Temp))
  | block (decls : List (Ident × CType)) (body : Stmt)
  | labeled (l : Label) (s : Stmt)
  | switch (k : IntKind) (c : Code) (t : Temp) (body : Stmt)
  | goto (l : Ident)
  | uninit (x : Ident) (t : CType)
  deriving Inhabited

namespace Stmt

/-- As `safecc.C.Stmt.hasLabel`. -/
def hasLabel (l : Label) : Stmt → Bool
  | .labeled l' s => l' == l || s.hasLabel l
  | .seq s1 s2 | .ite _ _ s1 s2 => s1.hasLabel l || s2.hasLabel l
  | .while _ _ b | .doWhile b _ _ | .for _ _ b | .block _ b => b.hasLabel l
  | .switch _ _ _ b =>
    match l with
    | .named _ => b.hasLabel l
    | _ => false
  | _ => false

/-- As `safecc.C.Stmt.caseLabels`. -/
def caseLabels : Stmt → List Int
  | .labeled l s => (match l with | .caseOf c => [c] | _ => []) ++ s.caseLabels
  | .seq s1 s2 | .ite _ _ s1 s2 => s1.caseLabels ++ s2.caseLabels
  | .while _ _ b | .doWhile b _ _ | .for _ _ b | .block _ b => b.caseLabels
  | _ => []

theorem mem_caseLabels (c : Int) (s : Stmt) :
    c ∈ s.caseLabels ↔ s.hasLabel (.caseOf c) = true := by
  induction s with
  | labeled l s ih => cases l <;> simp [caseLabels, hasLabel, ih, @eq_comm _ c]
  | seq s1 s2 ih1 ih2 => simp [caseLabels, hasLabel, ih1, ih2]
  | ite _ _ s1 s2 ih1 ih2 => simp [caseLabels, hasLabel, ih1, ih2]
  | «while» _ _ b ih => simp [caseLabels, hasLabel, ih]
  | doWhile b _ _ ih => simp [caseLabels, hasLabel, ih]
  | «for» _ _ b ih => simp [caseLabels, hasLabel, ih]
  | block _ b ih => simp [caseLabels, hasLabel, ih]
  | switch => simp [caseLabels, hasLabel]
  | _ => simp [caseLabels, hasLabel]

/-- As `safecc.C.Stmt.catches`. -/
def catches (s : Stmt) (l : Ident) : Bool :=
  match s with
  | .seq .. | .ite .. => s.hasLabel (.named l)
  | .labeled l' _ => l' == .named l
  | _ => false

end Stmt

/-- A flat function and a flat program. -/
abbrev FunDef := Fun Stmt
abbrev Program := Prog Stmt

/-- The temporary an instruction writes. -/
def Instr.dest : Instr → Temp
  | .const d .. | .bool d _ | .null d | .addrOf d _ | .funcAddr d _ | .member d .. | .load d ..
  | .unop d .. | .lnot d _ | .truth d _ | .cast d .. | .binop d .. | .cmp d .. | .ptrCmp d ..
  | .ptrAdd d .. | .ptrDiff d .. | .store d .. | .loadInt d .. | .loadPtr d ..
  | .assignOp d .. | .ptrAssignAdd d .. | .vload d .. | .vstore d .. | .copy d _ | .norm d ..
  | .arithOk d .. | .call d .. => d

/-- Whether the arithmetic operator `op` of kind `k` is defined on the left
operand `a` and the right operand `v`, which `binopVal` would apply it to:
the `int` value 1 if it is, 0 if the behaviour is undefined. -/
def arithOkVal {B : Type} (ctx : Ctx B) (op : DataModel.ArithOp) (k : IntKind) (a : Int)
    (v : Value) : Act Value := do
  let b ← (if op.isShift then asInt v else asIntOf k v)
  return intVal (ctx.dm.arith op k a b).isOk

/-- The pointer to the function a call calls: the value in a temporary, or
the address of the function it names (§6.5.2.2p1, §6.3.2.1p4). -/
def Callee.eval {B : Type} (ctx : Ctx B) (tmp : Temps) : Callee → Act Value
  | .tmp t => pure (tmp t)
  | .fn f => funcVal ctx f

/-- The pointer to the called function leaves the memory as it is. -/
theorem Callee.eval_mem {B : Type} {ctx : Ctx B} {tmp : Temps} {f : Callee} {m m' : Mem} {v : Value}
    (h : f.eval ctx tmp m = .ok (v, m')) : m' = m := by
  cases f with
  | tmp t => cases h; rfl
  | fn g =>
    unfold Callee.eval funcVal at h
    cases hg : ctx.funPtrs.lookup g with
    | none => simp only [hg] at h; cases h
    | some p => simp only [hg] at h; cases h; rfl

/-- The value an instruction other than a call computes. -/
def Instr.eval {B : Type} (ctx : Ctx B) (env : Env) (tmp : Temps) : Instr → Act Value
  | .const _ k v => constVal ctx k v
  | .bool _ b => pure (intVal b)
  | .null _ => pure (.ptr .null)
  | .addrOf _ x => do return .ptr (← lookupVar ctx env x)
  | .funcAddr _ f => funcVal ctx f
  | .member _ a kd tag f => do return .ptr (← memberPtr ctx (← asPtr (tmp a)) kd tag f)
  | .load _ t a => do loadVal ctx t (← asPtr (tmp a))
  | .unop _ op k a => unopVal ctx op k (tmp a)
  | .lnot _ a => lnotVal (tmp a)
  | .truth _ a => truthVal (tmp a)
  | .cast _ dst a => castVal ctx dst (tmp a)
  | .binop _ op k a b => do binopVal ctx op k (← asIntOf k (tmp a)) (tmp b)
  | .cmp _ op k a b => do cmpVal op k (← asIntOf k (tmp a)) (tmp b)
  | .ptrCmp _ op a b => do ptrCmpVal op (← asPtr (tmp a)) (tmp b)
  | .ptrAdd _ elem a b => do ptrAddVal ctx elem (← asPtr (tmp a)) (tmp b)
  | .ptrDiff _ elem a b => do ptrDiffVal ctx elem (← asPtr (tmp a)) (tmp b)
  | .store _ t a b => do assignVal ctx t (← asPtr (tmp a)) (tmp b)
  | .loadInt _ k a => do return .int k (← safecc.C.Interp.loadInt ctx k (← asPtr (tmp a)))
  | .loadPtr _ elem a => do return .ptr (← safecc.C.Interp.loadPtr ctx elem (← asPtr (tmp a)))
  | .assignOp _ lk op ck post a old b => do
    assignOpVal ctx lk op ck post (← asPtr (tmp a)) (← asIntOf lk (tmp old)) (tmp b)
  | .ptrAssignAdd _ elem post a old b => do
    ptrAssignAddVal ctx elem post (← asPtr (tmp a)) (← asPtr (tmp old)) (tmp b)
  | .vload _ k a => do volatileLoad ctx k (← asPtr (tmp a))
  | .vstore _ k a b => do volatileStore ctx k (← asPtr (tmp a)) (tmp b)
  | .copy _ a => pure (tmp a)
  | .norm _ t a => regVal ctx t (tmp a)
  | .arithOk _ op k a b => do arithOkVal ctx op k (← asIntOf k (tmp a)) (tmp b)
  | .call .. => stuck "flat: call evaluated as an instruction"

/-- The `case` or `default` label a `switch` on `v` jumps to
(§6.8.4.2p5), as `safecc.C.Interp.switchTarget`. -/
def switchTarget (dm : DataModel) (body : Stmt) (v : Value) : Act (Option Label) := do
  let x ← asInt v
  caseCheck dm body.caseLabels v
  if body.hasLabel (.caseOf x) then return some (.caseOf x)
  else if body.hasLabel .defaultCase then return some .defaultCase
  else return none

/-- Continuation frames. The statement frames are those of the C machine;
`codeSeqF` runs the rest of some code; a test frame (`iteF`,
`whileCondF`, …) reads its temporary once the test's code has run. -/
inductive Frame where
  | codeSeqF (env : Env) (c : Code)
  | catchF (env : Env) (s : Stmt)
  | seqF (env : Env) (s2 : Stmt)
  | iteF (env : Env) (t : Temp) (s1 s2 : Stmt)
  | whileCondF (env : Env) (c : Code) (t : Temp) (body : Stmt)
  | whileF (env : Env) (c : Code) (t : Temp) (body : Stmt)
  | doWhileF (env : Env) (body : Stmt) (c : Code) (t : Temp)
  | doWhileCondF (env : Env) (body : Stmt) (c : Code) (t : Temp)
  | forCondF (env : Env) (c : Code) (t : Temp) (step : Option Code) (body : Stmt)
  | forF (env : Env) (cond : Option (Code × Temp)) (step : Option Code) (body : Stmt)
  | forStepF (env : Env) (cond : Option (Code × Temp)) (step : Option Code) (body : Stmt)
  | switchF (env : Env) (t : Temp) (body : Stmt)
  | switchBodyF
  | returnF (t : Temp)
  | blockF (ids : List AllocId)
  /-- Return from a function. -/
  | retF (fd : FunDef) (ids : List AllocId)
  /-- Resume the caller: write the returned value to `d` in its
  temporaries `tmp`. -/
  | resumeF (d : Temp) (tmp : Temps)
  deriving Inhabited

abbrev Cont := List Frame

/-- Machine states. -/
inductive State where
  /-- Run the code `c`. -/
  | code (env : Env) (c : Code) (tmp : Temps) (k : Cont)
  /-- Execute `s`, seeking the label `tgt` if present. -/
  | stmt (env : Env) (s : Stmt) (tgt : Option Label) (tmp : Temps) (k : Cont)
  /-- Code or a statement completed with `o`. -/
  | out (o : Outcome) (tmp : Temps) (k : Cont)
  /-- Call the function `fv` with the arguments `vs`. -/
  | call (fty : CType) (fv : Value) (vs : List Value) (k : Cont)
  /-- A function returned `v`. -/
  | ret (v : Value) (k : Cont)
  deriving Inhabited

/-- One transition. -/
def step (ctx : Ctx Stmt) : State → Act State
  | .code env c tmp k =>
    match c with
    | .skip => pure (.out .normal tmp k)
    | .seq c1 c2 => pure (.code env c1 tmp (.codeSeqF env c2 :: k))
    | .ite t c1 c2 => do
      let b ← truth (tmp t)
      pure (.code env (if b then c1 else c2) tmp k)
    | .exit t =>
      match tmp t with
      | .int .int x => pure (.ret (.int .int x) [])
      | _ => stuck "flat: the status is not an int"
    | .instr (.call d fty f args) => do
      let fv ← f.eval ctx tmp
      pure (.call fty fv (args.map tmp) (.resumeF d tmp :: k))
    | .instr i => do
      let v ← i.eval ctx env tmp
      pure (.out .normal (tmp.set i.dest v) k)
  | .stmt env s tgt tmp k =>
    match s, tgt with
    | .skip, none => pure (.out .normal tmp k)
    | .code c, none => pure (.code env c tmp k)
    | .seq s1 s2, none =>
      pure (.stmt env s1 none tmp (.seqF env s2 :: .catchF env (.seq s1 s2) :: k))
    | .seq s1 s2, some l =>
      let k' := Frame.catchF env (.seq s1 s2) :: k
      pure (if s1.hasLabel l then .stmt env s1 (some l) tmp (.seqF env s2 :: k')
        else .stmt env s2 (some l) tmp k')
    | .ite c t s1 s2, none =>
      pure (.code env c tmp (.iteF env t s1 s2 :: .catchF env (.ite c t s1 s2) :: k))
    | .ite c t s1 s2, some l =>
      pure (.stmt env (if s1.hasLabel l then s1 else s2) (some l) tmp
        (.catchF env (.ite c t s1 s2) :: k))
    | .while c t body, none => pure (.code env c tmp (.whileCondF env c t body :: k))
    | .while c t body, some l => pure (.stmt env body (some l) tmp (.whileF env c t body :: k))
    | .doWhile body c t, tgt => pure (.stmt env body tgt tmp (.doWhileF env body c t :: k))
    | .for (some (c, t)) st body, none => pure (.code env c tmp (.forCondF env c t st body :: k))
    | .for cond st body, tgt => pure (.stmt env body tgt tmp (.forF env cond st body :: k))
    | .break, none => pure (.out .brk tmp k)
    | .continue, none => pure (.out .cont tmp k)
    | .return none, none => pure (.out (.ret none) tmp k)
    | .return (some (c, t)), none => pure (.code env c tmp (.returnF t :: k))
    | .block decls body, tgt => do
      let r ← allocObjects ctx env decls
      pure (.stmt r.1 body tgt tmp (.blockF r.2 :: k))
    | .labeled l s, none => pure (.stmt env s none tmp (.catchF env (.labeled l s) :: k))
    | .labeled l s, some l' =>
      pure (.stmt env s (if l == l' then none else some l') tmp (.catchF env (.labeled l s) :: k))
    | .switch _ c t body, none => pure (.code env c tmp (.switchF env t body :: k))
    | .switch _ _ _ body, some l => pure (.stmt env body (some l) tmp (.switchBodyF :: k))
    | .goto l, none => pure (.out (.goto l) tmp k)
    | .uninit x t, none => do
      uninitVar ctx env x t
      pure (.out .normal tmp k)
    | _, some _ => stuck "label not found"
  | .call fty fv vs k => do
    let r ← enterFun ctx fty fv vs
    pure (.stmt r.2.1 r.1.body none Temps.init (.retF r.1 r.2.2 :: k))
  | .out o tmp (f :: k) =>
    match f with
    | .codeSeqF env c =>
      pure (match o with
        | .normal => .code env c tmp k
        | o => .out o tmp k)
    | .catchF env s =>
      pure (match o with
        | .goto l => if s.catches l then .stmt env s (some (.named l)) tmp k else .out o tmp k
        | o => .out o tmp k)
    | .seqF env s2 =>
      pure (match o with
        | .normal => .stmt env s2 none tmp k
        | o => .out o tmp k)
    | .iteF env t s1 s2 => do
      let b ← truth (tmp t)
      pure (.stmt env (if b then s1 else s2) none tmp k)
    | .whileCondF env c t body => do
      let b ← truth (tmp t)
      pure (if b then .stmt env body none tmp (.whileF env c t body :: k) else .out .normal tmp k)
    | .whileF env c t body =>
      pure (match o with
        | .normal | .cont => .stmt env (.while c t body) none tmp k
        | .brk => .out .normal tmp k
        | o => .out o tmp k)
    | .doWhileF env body c t =>
      pure (match o with
        | .normal | .cont => .code env c tmp (.doWhileCondF env body c t :: k)
        | .brk => .out .normal tmp k
        | o => .out o tmp k)
    | .doWhileCondF env body c t => do
      let b ← truth (tmp t)
      pure (if b then .stmt env (.doWhile body c t) none tmp k else .out .normal tmp k)
    | .forCondF env c t st body => do
      let b ← truth (tmp t)
      pure (if b then .stmt env body none tmp (.forF env (some (c, t)) st body :: k)
        else .out .normal tmp k)
    | .forF env cond st body =>
      pure (match o with
        | .normal | .cont =>
          match st with
          | some c => .code env c tmp (.forStepF env cond st body :: k)
          | none => .stmt env (.for cond st body) none tmp k
        | .brk => .out .normal tmp k
        | o => .out o tmp k)
    | .forStepF env cond st body => pure (.stmt env (.for cond st body) none tmp k)
    | .switchF env t body => do
      let l ← switchTarget ctx.dm body (tmp t)
      pure (match l with
        | some l => .stmt env body (some l) tmp (.switchBodyF :: k)
        | none => .out .normal tmp k)
    | .switchBodyF =>
      pure (match o with
        | .brk => .out .normal tmp k
        | o => .out o tmp k)
    | .returnF t => pure (.out (.ret (some (tmp t))) tmp k)
    | .blockF ids => do
      killAll ids
      pure (.out o tmp k)
    | .retF fd ids => do return .ret (← leaveFun ctx fd ids o) k
    | .resumeF .. => stuck "flat: outcome passed to a caller"
  | .ret v (.resumeF d tmp :: k) => pure (.out .normal (tmp.set d v) k)
  | .ret _ _ => stuck "flat: value returned to a wrong frame"
  | .out _ _ [] => stuck "flat: empty continuation"

/-- Final states: `main` has returned. -/
def State.isFinal : State → Bool
  | .ret _ [] => true
  | _ => false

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
and the final memory. Not reaching a final state in time is reported as
`outOfFuel`. -/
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

/-- Run a program and return its exit status and its observable events,
oldest first. -/
def runTrace (t : safecc.Target) (prog : Program) (pf : Platform := {})
    (steps : Nat := 10000000) : Except Stop (Int × List Event) := do
  let (v, m) ← runMain t prog pf steps
  return (← exitStatus v, m.events.reverse)

/-- The flat machine as a transition system (`safecc.Compiler.Behaviour`):
final when `main` has returned an integer, the exit status. -/
def lts (ctx : Ctx Stmt) : LTS where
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


/-! ## The trace only grows -/

theorem grows_switchTarget (dm : DataModel) (body : Stmt) (v : Value) :
    Grows (switchTarget dm body v) := by
  unfold switchTarget; grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_switchTarget _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_constVal _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_funcVal _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_memberPtr _ _ _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_unopVal _ _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_lnotVal _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_truthVal _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_binopVal _ _ _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_cmpVal _ _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_ptrCmpVal _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_ptrAddVal _ _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_ptrDiffVal _ _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_assignVal _ _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_loadInt _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_loadPtr _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_assignOpVal _ _ _ _ _ _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_ptrAssignAddVal _ _ _ _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_volatileLoad _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_volatileStore _ _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_enterFun _ _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_leaveFun _ _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_uninitVar _ _ _ _)

theorem grows_arithOkVal {B : Type} (ctx : Ctx B) (op : DataModel.ArithOp) (k : IntKind)
    (a : Int) (v : Value) : Grows (arithOkVal ctx op k a v) := by
  unfold arithOkVal; grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_arithOkVal _ _ _ _ _)

theorem grows_eval {B : Type} (ctx : Ctx B) (env : Env) (tmp : Temps) (i : Instr) :
    Grows (i.eval ctx env tmp) := by
  cases i <;> unfold Instr.eval <;> grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_eval _ _ _ _)

theorem grows_callee {B : Type} (ctx : Ctx B) (tmp : Temps) (f : Callee) : Grows (f.eval ctx tmp) := by
  cases f <;> unfold Callee.eval <;> grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_callee _ _ _)

theorem grows_step (ctx : Ctx Stmt) (s : State) : Grows (step ctx s) := by
  match s with
  | .code env c tmp k =>
    cases c with
    | instr i => cases i <;> simp only [step] <;> grows
    | _ => simp only [step]; grows
  | .stmt env s tgt tmp k => cases s <;> cases tgt <;> simp only [step] <;> grows
  | .call .. => simp only [step]; grows
  | .out o tmp [] => simp only [step]; grows
  | .out o tmp (f :: k) => cases f <;> simp only [step] <;> grows
  | .ret v [] => simp only [step]; grows
  | .ret v (f :: k) => cases f <;> simp only [step] <;> grows

/-- Flat machine steps only add events. -/
theorem lts_eventsGrow (ctx : Ctx Stmt) : (lts ctx).EventsGrow := by
  intro s s' h
  exact List.reverse_prefix.mpr ((grows_step ctx s.1).prop h)

end safecc.Compiler.Flat
