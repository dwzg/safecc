-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.LStmt

/-!
# Functions

The meaning of a call of a function the program defines (§6.9.1): the
frame of the call is taken, the parameters are objects that the call
allocates and initializes with the values of the arguments (§6.9.1p9,
p10, §6.5.2.2p4), the body runs with the identifiers in scope where the
function is defined and the parameters denoting those objects, and the
value of the `return` statement that ends it, converted to the return
type (§6.8.6.4p3), is the value of the call (§6.5.2.2p5); the lifetimes
of the parameters end and the frame is given back (`LCall`).

The expressions of the fragment are functions of the memory (`qrun`), so
the meaning of the calls in them is a function too: `PEnv.call`. Which
functions are meanings of the calls of a program is defined by the depth
of calls (`Justified`): at depth 0 no call returns; at depth `d + 1` a
call may return a value and a memory only if the body of the function,
with the calls in it meaning what a meaning at depth `d` says, returns
them. A meaning may make any call fail. An execution that completes
makes calls to a finite depth, so each of its results is a result of the
program at some depth; an execution that runs forever, or fails, gives
none. The semantics thus says what the program returns, as the
semantics of the statements do, and nothing of the executions that do
not complete.

A call takes room for its frame, which the implementation defines; when
the frames of the calls in progress would not fit, the call fails, a
resource limit (§5.2.4.1).
-/

namespace safecc.Front.Sem

open safecc.C

/-- A function definition of the fragment (§6.9.1). -/
structure LFun where
  /-- The identifiers, tags and members in scope where the function is
  defined, the function itself among them (§6.2.1p4, p7). -/
  σ : PEnv
  /-- The return type (§6.9.1p3). -/
  ret : CType
  /-- The parameters: their identifiers and types (§6.9.1p9). -/
  params : List (String × CType)
  /-- The block items of the body (§6.9.1p1). -/
  body : List Ast.BlockItem
  /-- The room the frame of a call takes (§5.2.4.1). -/
  frame : Nat

/-- A program: the definition of each function, by the name `PDen.fn`
gives it, and the room for the frames of the calls in progress
(§5.2.4.1). -/
structure LProg where
  funs : String → Option LFun
  room : Nat

/-- A parameter declaration of a function definition of the fragment
(§6.7.6.3, §6.9.1p5): declaration specifiers that name a type
(`lbase`) and a declarator that is an identifier with pointer
declarators whose qualifiers are `const` (`ptrDecl`), the parameter not
`const`-qualified. Its identifier and type. -/
def lparam (st : String → Option (CompositeKind × String)) : Ast.Param → Option (String × CType)
  | .mk specs (.mk ptrs (.ident x)) =>
    match lbase st specs with
    | some tc0 =>
      let tc := ptrDecl tc0 ptrs
      if ptrs.all (·.all (· == "const")) && !tc.2 then some (x, tc.1) else none
    | none => none
  | _ => none

/-- The parameter type list of a function definition of the fragment:
`void`, for no parameters (§6.7.6.3p10), or declarations of named
parameters (`lparam`). An empty list declares no prototype
(§6.7.6.3p14) and is not of the fragment. -/
def lparams (st : String → Option (CompositeKind × String)) :
    List Ast.Param → Option (List (String × CType))
  | [] => none
  | [.mk [.prim "void"] (.mk [] .none)] => some []
  | ps => ps.mapM (lparam st)

/-- The declarator of a function definition of the fragment (§6.9.1p2,
§6.7.6.3): declaration specifiers that name a type (`lbase`), not
`const`-qualified, pointer declarators without qualifiers, and a
function declarator with a parameter type list without `, ...`. The
identifier, the return type and the parameters. -/
def lfunDecl (st : String → Option (CompositeKind × String)) (specs : List Ast.Spec) :
    Ast.Declarator → Option (String × CType × List (String × CType))
  | .mk ptrs (.func (.ident x) params false) =>
    match lbase st specs with
    | some (t0, false) =>
      if ptrs.all (·.isEmpty) then
        (lparams st params).map fun ps => (x, (ptrDecl (t0, false) ptrs).1, ps)
      else none
    | _ => none
  | _ => none

variable (dm : DataModel)

/-- The memory after the values `vs` are stored in the objects of the
types `ts` at `ps`, one after the other, as the parameters are
initialized (§6.9.1p10). -/
def lstores (σ : PEnv) : List CType → List Pointer → List SV → Mem → Except UB Mem
  | t :: ts, p :: ps, v :: vs, m => do
    let m1 ← pstore dm σ m t p v
    lstores σ ts ps vs m1
  | _, _, _, m => .ok m

/-- The identifiers in the body of `f`: those in scope where it is
defined, and each parameter, which denotes the object at its pointer of
`ps` (§6.2.1p4, §6.9.1p9); `return` converts to the return type, and the
calls mean what `call` says. -/
def LFun.env (f : LFun) (call : String → List SV → Mem → Except Err (SV × Mem))
    (ps : List Pointer) : PEnv :=
  (f.params.zip ps).foldl (fun σ (xt, p) => σ.bind xt.1 (.obj xt.2 false p))
    { f.σ with ret := f.ret, call := call }

/-- A call of `f` with the arguments `vs` in the memory `m` returns the
value `v` and the memory `m'`, with the calls in the body meaning what
`call` says: the frame is taken (§5.2.4.1); the parameters are
allocated (§6.2.4p6) and get the values of the arguments (§6.9.1p10,
§6.5.2.2p4); the body runs to a `return` statement with the value `v`,
converted to the return type (§6.8.6.4p3, §6.5.2.2p5); the frame is
given back and the lifetimes of the parameters end (§6.2.4p2). -/
def LCall (P : LProg) (call : String → List SV → Mem → Except Err (SV × Mem)) (f : LFun)
    (vs : List SV) (m : Mem) (v : SV) (m' : Mem) : Prop :=
  m.frames + f.frame ≤ P.room ∧
  ∃ m1 ps m2 m3,
    lalloc dm f.σ.tags { m with frames := m.frames + f.frame } (f.params.map (·.2)) =
      some (m1, ps) ∧
    lstores dm f.σ (f.params.map (·.2)) ps vs m1 = .ok m2 ∧
    LRun dm (f.env call ps) m2 (.compound f.body) none (.jump (.ret (some (f.ret, v))) m3) ∧
    m' = lkillM ps { m3 with frames := m3.frames - f.frame }

/-- The meanings of the calls of the program `P` at the depth of calls
`d`: at depth 0 no call returns; at depth `d + 1` a call returns only
what the function's body returns with the calls in it meaning what a
meaning at depth `d` says (§6.5.2.2p5, p11). -/
def Justified (P : LProg) : Nat → (String → List SV → Mem → Except Err (SV × Mem)) → Prop
  | 0, call => ∀ g vs m r, call g vs m ≠ .ok r
  | d + 1, call => ∃ call', Justified P d call' ∧
      ∀ g vs m v m', call g vs m = .ok (v, m') →
        ∃ f, P.funs g = some f ∧ LCall dm P call' f vs m v m'

/-- The function definitions of the fragment (§6.9.1), in the scope of
the identifiers `σ`, the function among them (§6.2.1p4): the function
returns a scalar type (§6.9.1p3); it has at most eight parameters, of
distinct identifiers (§6.7p3), which may be used in expressions, of
scalar object types of the fragment whose sizes fit in `ptrdiff_t`
(`ldeclOk`, §6.9.1p9); and the block items of the body are of the
fragment with the parameters in scope, as objects (§6.2.1p4, §6.9.1p9),
and with the return type to which `return` converts (§6.8.6.4p3). -/
def lfunOk (dm : DataModel) (σ : PEnv) (ret : CType) (params : List (String × CType))
    (body : List Ast.BlockItem) : Bool :=
  scalarTy ret && decide (params.length ≤ 8) && decide (params.map (·.1)).Nodup &&
    params.all (fun xt => scalarTy xt.2 && ldeclOk dm σ xt.1 xt.2) &&
    litemsOk dm (params.foldl (fun σ xt => σ.bind xt.1 (.obj xt.2 false default)) { σ with ret := ret })
      body

/-- The function definitions of a translation unit of the fragment
(§6.9p1, §6.9.1), from the identifiers `σ` at file scope: each external
declaration is the definition of a function with a prototype
(`lfunDecl`, `lfunOk`) whose identifier has no declaration before it,
in the scope of the definitions before it and of itself (§6.2.1p4,
§6.9.1p11). Each function `x` is the function `x` of `PDen.fn`, whose
frame takes `frame x` (§5.2.4.1). -/
def lunit (dm : DataModel) (frame : String → Nat) :
    PEnv → Ast.TransUnit → Option (List (String × LFun))
  | _, [] => some []
  | σ, .fn _ specs d [] body :: rest =>
    match lfunDecl σ.stags specs d with
    | some (x, ret, params) =>
      let σ' := σ.bind x (.fn x ret (params.map (·.2)))
      if (σ.ids x).isNone && lfunOk dm σ' ret params body then
        (lunit dm frame σ' rest).map fun fs =>
          (x, { σ := σ', ret, params, body, frame := frame x }) :: fs
      else none
    | none => none
  | _, _ => none

/-- The program of the function definitions `fs`, with the room `room`
for the frames of the calls in progress (§5.2.4.1). -/
def LProg.ofList (fs : List (String × LFun)) (room : Nat) : LProg :=
  { funs := fun g => fs.lookup g, room }

/-- A program returns from `main` the value `v`, with the memory `m'`,
when it starts with the memory `m` (§5.1.2.2.1, §5.1.2.2.3): for some
depth of calls, a call of `main` without arguments, with the calls
meaning what a meaning of the calls at that depth says, returns them. -/
def LProg.Returns (P : LProg) (m : Mem) (v : SV) (m' : Mem) : Prop :=
  ∃ d call f, Justified dm P d call ∧ P.funs "main" = some f ∧ LCall dm P call f [] m v m'

end safecc.Front.Sem
