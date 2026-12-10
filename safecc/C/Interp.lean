-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Syntax
import safecc.Target

/-!
# Reference interpreter

This is an executable semantics of the core language: a definitional
interpreter with explicit UB detection. It is structurally recursive on a
fuel argument (design note 03, decision 6), so both the kernel and compiled
code can run it.

* Evaluation order is left to right (decision 3).
* An execution ends in one of four ways:
  - a value;
  - `Stop.ub` (undefined behaviour, with its reason);
  - `Stop.outOfFuel`;
  - `Stop.stuck`, for an ill-formed core program. That indicates an
    elaborator bug, never a property of the C program.
* `main` returns its exit status. Reaching the closing `}` of `main` returns
  0 (§5.1.2.2.3).
-/

namespace safecc.C

/-- Why an execution stopped without a result. -/
inductive Stop where
  /-- Undefined behaviour. -/
  | ub (u : UB)
  /-- The fuel ran out. This is not a property of the program. -/
  | outOfFuel
  /-- The address space ran out. -/
  | outOfMemory
  /-- The core program is ill-formed (an elaborator bug). -/
  | stuck (msg : String)
  deriving DecidableEq, Repr, Inhabited

/-- Runtime values. -/
inductive Value where
  | int (k : IntKind) (v : Int)
  | ptr (p : Pointer)
  /-- A struct or union value: its object representation. -/
  | agg (bytes : List MemByte)
  | void
  /-- The result of a non-`void` function that reached its closing `}`.
  Using it is UB (§6.9.1p12). -/
  | missing
  deriving Inhabited, Repr

/-- How a statement completed. -/
inductive Outcome where
  | normal
  | brk
  | cont
  | ret (v : Option Value)
  deriving Inhabited

/-- Static context of an execution. -/
structure Ctx where
  dm : DataModel
  tenv : TypeEnv
  globals : List (Ident × Pointer)
  funPtrs : List (Ident × Pointer)
  funcs : List (AllocId × FunDef)
  mainName : Ident

/-- Local variables in scope. -/
abbrev Env := List (Ident × Pointer)

/-- The interpreter monad: memory state and early stop. -/
abbrev M := StateT Mem (Except Stop)

namespace Interp

def liftUB {α : Type} (x : Except UB α) : M α :=
  match x with
  | .ok a => pure a
  | .error u => throw (.ub u)

def stuck {α : Type} (msg : String) : M α := throw (.stuck msg)

def sizeAlignOf (ctx : Ctx) (t : CType) : M (Nat × Nat) :=
  match sizeAlign ctx.dm ctx.tenv t with
  | some p => pure p
  | none => stuck s!"type {t} has no size"

def asInt (v : Value) : M Int :=
  match v with
  | .int _ x => pure x
  | .missing => throw (.ub .missingReturn)
  | _ => stuck "expected an integer value"

def asPtr (v : Value) : M Pointer :=
  match v with
  | .ptr p => pure p
  | .missing => throw (.ub .missingReturn)
  | _ => stuck "expected a pointer value"

/-- Lvalue conversion: read a value of type `t` at `p` (§6.3.2.1p2). -/
def loadVal (ctx : Ctx) (t : CType) (p : Pointer) : M Value := do
  let (s, a) ← sizeAlignOf ctx t
  let m ← get
  let bs ← liftUB (m.loadBytes p s a)
  match t with
  | .int k => return .int k (← liftUB (Mem.decodeInt ctx.dm k bs))
  | .pointer .. => return .ptr (← liftUB (m.decodePtr bs))
  | .composite .. => return .agg bs
  | _ => stuck s!"cannot load a value of type {t}"

/-- Store a value of type `t` at `p`. -/
def storeVal (ctx : Ctx) (t : CType) (p : Pointer) (v : Value) : M Unit := do
  let (s, a) ← sizeAlignOf ctx t
  let bs ← match t, v with
    | .int k, .int _ x => pure (Mem.encodeInt s (ctx.dm.convert k x))
    | .pointer .., .ptr q => pure (Mem.encodePtr s q)
    | .composite .., .agg bs => if bs.length = s then pure bs else stuck "aggregate size"
    | _, .missing => throw (.ub .missingReturn)
    | _, _ => stuck s!"cannot store this value as {t}"
  let m ← get
  set (← liftUB (m.storeBytes p bs a))

/-- Whether a scalar value compares unequal to 0 (§6.5.13, §6.8.4.1). -/
def truth (v : Value) : M Bool := do
  match v with
  | .int _ x => return x != 0
  | .ptr p => return !(← liftUB ((← get).ptrEq p .null))
  | .missing => throw (.ub .missingReturn)
  | _ => stuck "expected a scalar value"

/-- Scalar conversions (§6.3.1.2, §6.3.1.3, §6.3.2.2, §6.3.2.3). -/
def castVal (ctx : Ctx) (dst : CType) (v : Value) : M Value := do
  match dst, v with
  | .void, _ => return .void
  | _, .missing => throw (.ub .missingReturn)
  | .int .bool, .ptr _ => return .int .bool (if ← truth v then 1 else 0)
  | .int k, .int _ x => return .int k (ctx.dm.convert k x)
  | .int k, .ptr p =>
    let (m', a) := (← get).ptrToInt p
    set m'
    if decide (ctx.dm.inRange k a) then return .int k a else throw (.ub .ptrToIntRange)
  | .pointer .., .int _ x =>
    -- implementation-defined: the value is taken modulo the address space
    return .ptr ((← get).intToPtr (ctx.dm.convert .ulong x).toNat)
  | .pointer _ t', .ptr p =>
    -- §6.3.2.3p7: the result must be correctly aligned for the pointee
    match sizeAlign ctx.dm ctx.tenv t' with
    | some (_, al) =>
      if p != .null ∧ al ≠ 0 ∧ p.addr % al ≠ 0 then throw (.ub .misaligned) else return .ptr p
    | none => return .ptr p
  | _, _ => stuck s!"invalid conversion to {dst}"

def intVal (b : Bool) : Value := .int .int (if b then 1 else 0)

/-- Allocate automatic objects. -/
def allocObjects (ctx : Ctx) (env : Env) (decls : List (Ident × CType)) :
    M (Env × List AllocId) :=
  decls.foldlM (init := (env, [])) fun (env, ids) (x, t) => do
    let (s, a) ← sizeAlignOf ctx t
    match (← get).alloc .object s a false with
    | some (m', id) =>
      set m'
      return ((x, ⟨.alloc id, m'.allocs[id]!.base⟩) :: env, id :: ids)
    | none => throw .outOfMemory

def killAll (ids : List AllocId) : M Unit :=
  modify fun m => ids.foldl Mem.kill m

/-- Find the function a pointer designates (§6.5.2.2p1). -/
def lookupFun (ctx : Ctx) (p : Pointer) : M FunDef := do
  match p.prov with
  | .alloc id =>
    match ctx.funcs.lookup id, (← get).allocs[id]? with
    | some f, some a => if a.base == p.addr then return f else throw (.ub .notAFunction)
    | _, _ => throw (.ub .notAFunction)
  | .empty => throw (.ub .notAFunction)

mutual

/-- Evaluate an lvalue to the location it designates. -/
def evalLv (ctx : Ctx) (env : Env) (fuel : Nat) (e : Expr) : M Pointer :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 =>
    match e with
    | .var x =>
      match env.lookup x <|> ctx.globals.lookup x with
      | some p => pure p
      | none => stuck s!"unknown object {x}"
    | .deref e => do asPtr (← evalRv ctx env fuel e)
    | .member e k tag f => do
      let p ← evalLv ctx env fuel e
      match memberOffset? ctx.tenv k tag f with
      | some (o, _) => pure { p with addr := p.addr + o }
      | none => stuck s!"unknown member {f}"
    | _ => stuck "not an lvalue"
  termination_by structural fuel

/-- Evaluate an rvalue expression. -/
def evalRv (ctx : Ctx) (env : Env) (fuel : Nat) (e : Expr) : M Value :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 =>
    let dm := ctx.dm
    match e with
    | .intConst k v =>
      if decide (dm.inRange k v) then pure (.int k v) else stuck "constant out of range"
    | .nullPtr _ => pure (.ptr .null)
    | .load t e => do loadVal ctx t (← evalLv ctx env fuel e)
    | .addrOf e => do return .ptr (← evalLv ctx env fuel e)
    | .decay e => do return .ptr (← evalLv ctx env fuel e)
    | .funcAddr f =>
      match ctx.funPtrs.lookup f with
      | some p => pure (.ptr p)
      | none => stuck s!"unknown function {f}"
    | .unop op k e => do
      let x ← asInt (← evalRv ctx env fuel e)
      match op with
      | .neg => return .int k (← liftUB (dm.neg k x))
      | .bnot => return .int k (dm.bnot k x)
    | .lnot e => do return intVal !(← truth (← evalRv ctx env fuel e))
    | .binop op k e1 e2 => do
      let a ← asInt (← evalRv ctx env fuel e1)
      let b ← asInt (← evalRv ctx env fuel e2)
      return .int k (← liftUB (dm.arith op k a b))
    | .cmp op _ e1 e2 => do
      let a ← asInt (← evalRv ctx env fuel e1)
      let b ← asInt (← evalRv ctx env fuel e2)
      return .int .int (DataModel.cmp op a b)
    | .ptrCmp op e1 e2 => do
      let p ← asPtr (← evalRv ctx env fuel e1)
      let q ← asPtr (← evalRv ctx env fuel e2)
      let m ← get
      match op with
      | .eq => return intVal (← liftUB (m.ptrEq p q))
      | .ne => return intVal !(← liftUB (m.ptrEq p q))
      | op => do
        let (a, b) ← liftUB (m.ptrRel p q)
        return .int .int (DataModel.cmp op a b)
    | .ptrAdd elem pe ne => do
      let p ← asPtr (← evalRv ctx env fuel pe)
      let n ← asInt (← evalRv ctx env fuel ne)
      let (s, _) ← sizeAlignOf ctx elem
      return .ptr (← liftUB ((← get).ptrAdd p n s))
    | .ptrDiff elem pe qe => do
      let p ← asPtr (← evalRv ctx env fuel pe)
      let q ← asPtr (← evalRv ctx env fuel qe)
      let (s, _) ← sizeAlignOf ctx elem
      let d ← liftUB ((← get).ptrDiff p q s)
      if decide (dm.inRange .long d) then return .int .long d else throw (.ub .ptrDiffOverflow)
    | .cast _ dst e => do castVal ctx dst (← evalRv ctx env fuel e)
    | .logAnd e1 e2 => do
      if ← truth (← evalRv ctx env fuel e1) then
        return intVal (← truth (← evalRv ctx env fuel e2))
      else return intVal false
    | .logOr e1 e2 => do
      if ← truth (← evalRv ctx env fuel e1) then return intVal true
      else return intVal (← truth (← evalRv ctx env fuel e2))
    | .cond c e1 e2 => do
      if ← truth (← evalRv ctx env fuel c) then evalRv ctx env fuel e1
      else evalRv ctx env fuel e2
    | .assign t lhs rhs => do
      let p ← evalLv ctx env fuel lhs
      let v ← evalRv ctx env fuel rhs
      storeVal ctx t p v
      loadVal ctx t p
    | .assignOp lk op ck post lhs rhs => do
      let p ← evalLv ctx env fuel lhs
      let old ← asInt (← loadVal ctx (.int lk) p)
      let r ← asInt (← evalRv ctx env fuel rhs)
      let res ← liftUB (dm.arith op ck (dm.convert ck old) r)
      let new := dm.convert lk res
      storeVal ctx (.int lk) p (.int lk new)
      return .int lk (if post then old else new)
    | .ptrAssignAdd elem post lhs ne => do
      let p ← evalLv ctx env fuel lhs
      let pt := CType.pointer {} elem
      let old ← asPtr (← loadVal ctx pt p)
      let n ← asInt (← evalRv ctx env fuel ne)
      let (s, _) ← sizeAlignOf ctx elem
      let new ← liftUB ((← get).ptrAdd old n s)
      storeVal ctx pt p (.ptr new)
      return .ptr (if post then old else new)
    | .comma e1 e2 => do
      let _ ← evalRv ctx env fuel e1
      evalRv ctx env fuel e2
    | .call fty f args => do
      let fv ← evalRv ctx env fuel f
      let vs ← evalArgs ctx env fuel args
      callFun ctx fuel fty fv vs
    | .var _ | .deref _ | .member .. => stuck "lvalue used as an rvalue"
  termination_by structural fuel

/-- Evaluate arguments left to right. -/
def evalArgs (ctx : Ctx) (env : Env) (fuel : Nat) (es : List Expr) : M (List Value) :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 =>
    match es with
    | [] => pure []
    | e :: es => do
      let v ← evalRv ctx env fuel e
      let vs ← evalArgs ctx env fuel es
      return v :: vs
  termination_by structural fuel

/-- Call the function designated by `fv`, expecting function type `fty`. -/
def callFun (ctx : Ctx) (fuel : Nat) (fty : CType) (fv : Value) (args : List Value) : M Value :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    let fd ← lookupFun ctx (← asPtr fv)
    -- §6.5.2.2p9: the called function's type must be compatible
    if fd.type != fty ∨ fd.params.length != args.length then throw (.ub .callMismatch)
    let (env, ids) ← allocObjects ctx [] fd.params
    for ((x, t), v) in fd.params.zip args do
      match env.lookup x with
      | some p => storeVal ctx t p v
      | none => stuck "parameter"
    let out ← execStmt ctx env fuel fd.body
    killAll ids
    match out with
    | .ret (some v) => pure v
    | .ret none | .normal =>
      if fd.ret == .void then pure .void
      else if fd.name == ctx.mainName then pure (.int .int 0)  -- §5.1.2.2.3
      else pure .missing
    | .brk | .cont => stuck "break or continue outside a loop"
  termination_by structural fuel

/-- Execute a statement. -/
def execStmt (ctx : Ctx) (env : Env) (fuel : Nat) (s : Stmt) : M Outcome :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 =>
    match s with
    | .skip => pure .normal
    | .expr e => do let _ ← evalRv ctx env fuel e; pure .normal
    | .seq s1 s2 => do
      match ← execStmt ctx env fuel s1 with
      | .normal => execStmt ctx env fuel s2
      | o => pure o
    | .ite c s1 s2 => do
      if ← truth (← evalRv ctx env fuel c) then execStmt ctx env fuel s1
      else execStmt ctx env fuel s2
    | .while c body => do
      if !(← truth (← evalRv ctx env fuel c)) then return .normal
      match ← execStmt ctx env fuel body with
      | .normal | .cont => execStmt ctx env fuel (.while c body)
      | .brk => pure .normal
      | .ret v => pure (.ret v)
    | .doWhile body c => do
      match ← execStmt ctx env fuel body with
      | .normal | .cont =>
        if ← truth (← evalRv ctx env fuel c) then execStmt ctx env fuel (.doWhile body c)
        else pure .normal
      | .brk => pure .normal
      | .ret v => pure (.ret v)
    | .for cond step body => do
      let go ← match cond with
        | none => pure true
        | some c => truth (← evalRv ctx env fuel c)
      if !go then return .normal
      match ← execStmt ctx env fuel body with
      | .normal | .cont =>
        match step with
        | some st => do let _ ← evalRv ctx env fuel st
        | none => pure ()
        execStmt ctx env fuel (.for cond step body)
      | .brk => pure .normal
      | .ret v => pure (.ret v)
    | .break => pure .brk
    | .continue => pure .cont
    | .return none => pure (.ret none)
    | .return (some e) => do return .ret (some (← evalRv ctx env fuel e))
    | .block decls body => do
      let (env', ids) ← allocObjects ctx env decls
      let o ← execStmt ctx env' fuel body
      killAll ids
      pure o
  termination_by structural fuel

end

end Interp

/-! ## Program start-up and execution -/

/-- Set up memory for a program: composite layouts, objects with static
storage duration (zero-initialised, then constant initialisers, §6.7.9p10),
and one allocation per function. -/
def initProgram (dm : DataModel) (xlen : Nat) (prog : Program) : Except Stop (Ctx × Mem) := do
  let tenv ← prog.composites.foldlM (init := ([] : TypeEnv)) fun env d =>
    match TypeEnv.define dm env d with
    | some env' => .ok env'
    | none => .error (.stuck s!"invalid composite definition {d.tag}")
  let mut m := Mem.empty xlen
  let mut globals : List (Ident × Pointer) := []
  let mut ids : List (Ident × AllocId) := []
  for g in prog.globals do
    let some (s, a) := sizeAlign dm tenv g.ty | .error (.stuck s!"global {g.name} has no size")
    let some (m', id) := m.alloc .object s a false (List.replicate s (.byte 0 .empty))
      | .error .outOfMemory
    m := m'
    globals := (g.name, ⟨.alloc id, m.allocs[id]!.base⟩) :: globals
    ids := (g.name, id) :: ids
  let mut funPtrs : List (Ident × Pointer) := []
  let mut funcs : List (AllocId × FunDef) := []
  for f in prog.funs do
    let some (m', id) := m.alloc (.function f.name) 1 1 true | .error .outOfMemory
    m := m'
    funPtrs := (f.name, ⟨.alloc id, m.allocs[id]!.base⟩) :: funPtrs
    funcs := (id, f) :: funcs
  -- constant initialisers
  for g in prog.globals do
    let some base := globals.lookup g.name | .error (.stuck "global")
    for item in g.init do
      let r : Except UB Mem := match item with
        | .int off k v =>
          let s := dm.sizeOf k
          m.storeBytes { base with addr := base.addr + off } (Mem.encodeInt s (dm.convert k v)) 1
        | .addr off x delta =>
          match globals.lookup x <|> funPtrs.lookup x with
          | some p => m.storeBytes { base with addr := base.addr + off }
              (Mem.encodePtr dm.sizeofPointer { p with addr := p.addr + delta }) 1
          | none => .error .invalidDeref
      match r with
      | .ok m' => m := m'
      | .error u => .error (.stuck s!"invalid initialiser for {g.name}: {repr u}")
  -- objects defined `const` become read-only once initialised
  for g in prog.globals do
    if g.readOnly then
      if let some id := ids.lookup g.name then
        m := { m with allocs := m.allocs.modify id fun a => { a with readOnly := true } }
  let ctx : Ctx := { dm, tenv, globals, funPtrs, funcs, mainName := prog.main }
  return (ctx, m)

/-- Run a program: call `int main(void)` and return its exit status. -/
def runProgram (t : safecc.Target) (prog : Program) (fuel : Nat := 1000000) : Except Stop Int := do
  let (ctx, m) ← initProgram t.dataModel t.xlen prog
  let some mainPtr := ctx.funPtrs.lookup prog.main | .error (.stuck "no main function")
  let (v, _) ← (Interp.callFun ctx fuel (.function (.int .int) [] false) (.ptr mainPtr) []).run m
  match v with
  | .int _ x => .ok x
  | _ => .error (.stuck "main did not return an int")

end safecc.C
