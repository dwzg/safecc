-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.LStmt
import safecc.Front.Elab.Fp
import safecc.Front.Elab.Basic
import safecc.Front.Sem.TEnv
import safecc.Front.Sem.BitField
import safecc.Front.NameLits

/-!
# Functions

The meaning of a call of a function the program defines (§6.9.1): the
frame of the call is taken, the parameters are objects that the call
allocates and initializes with the values of the arguments (§6.9.1p9,
p10, §6.5.2.2p4), the body runs with the identifiers in scope where the
function is defined and the parameters denoting those objects, and the
value of the `return` statement that ends it, converted to the return
type (§6.8.6.4p3), is the value of the call (§6.5.2.2p5), or, for
`main`, 0 when the body reaches its `}` (§5.1.2.2.3p1); the lifetimes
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

/-- The qualifiers of the parameter `x` (§6.7.3p6, p7), where `qs` are the parameters of a function
with their qualifiers. -/
def pqual (qs : List (String × Qual)) (x : String) : Qual := (qs.lookup x).getD {}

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
  /-- The qualifiers of the parameters (§6.7.3p6, p7, `pqual`). -/
  quals : List (String × Qual) := []
  /-- The identifiers of the parameters declared with `register`
  (§6.7.6.3p2), of which `&` is not taken (§6.5.3.2p1, `lunitOk`). -/
  regs : List String := []

/-- An object with static storage duration of a translation unit of the
fragment (§6.2.4p3, §6.9.2): its identifier, its type, and its
initializer, with the identifiers in scope there (§6.2.1p7), and whether
it is defined with a `const`- and with a `volatile`-qualified type
(§6.7.3p6, p7). -/
structure LObj where
  name : String
  ty : CType
  init : Option Ast.Init
  σ : PEnv
  const : Bool := false
  volatile : Bool := false
  /-- The strictest alignment that the declaration of the object asks for
  (`_Alignas`, §6.7.5p6), or 0 if it asks for none. -/
  align : Nat := 0
  /-- The name of the object with static storage duration that an
  identifier in scope in the initializer denotes, if it denotes one: at
  file scope the identifier itself; in a block, `none` for an object with
  automatic storage duration (§6.2.4p3, p5), whose address is no constant
  (§6.6p9). -/
  nm : String → Option String := some

/-- The qualifiers of the type of the object (§6.7.3). -/
abbrev LObj.qual (o : LObj) : Qual := ⟨o.const, o.volatile⟩

/-- The alignment of the object, where that of its type is `al` (§6.2.8,
§6.7.5p6): the least alignment that meets the requirement of the type and
that of its declaration. -/
def LObj.al (o : LObj) (al : Nat) : Nat := Nat.lcm al (max o.align 1)

/-- A program: the definition of each function, by the name `PDen.fn`
gives it, and the room for the frames of the calls in progress
(§5.2.4.1). -/
structure LProg where
  funs : String → Option LFun
  room : Nat
  /-- The objects with static storage duration (§6.2.4p3), in the order
  of their declarations. -/
  objs : List LObj := []
  /-- The room the frame of the start-up takes, from which `main` is
  called when it has parameters (§5.1.2.2.1p1, §5.2.4.1). -/
  startFrame : Nat := 0
  /-- The storage that the operations on floating types use while the
  program runs, which the standard leaves to the implementation
  (`FpStore`). Without it only the operations computed at translation
  have a meaning (§6.6p2, `fcVal`). -/
  fst : FpStore := fun _ _ => none
  /-- The devices of the environment in which the program runs and what they answer (§5.1.2.1,
  `PEnv.pf`): none, unless they are given. -/
  pf : Platform := {}

/-- Whether a direct declarator is an identifier (§6.7.6p1). -/
def isIdent : Ast.DirectDecl → Bool
  | .ident _ => true
  | _ => false

/-- The array declarator of a parameter without the keyword `static` and
the qualifiers `const`, `volatile` and `restrict`
where they may stand: in the array declarator of the identifier itself,
the outermost array type derivation, `static` with a size
(§6.7.6.2p1, §6.7.6.3p7). The qualifiers are those of the pointer the
parameter is (`pquals`). `static` says that each argument points to
the first of at least as many elements as the size says, and a call
where one does not has undefined behaviour (§6.7.6.3p7); the fragment
gives every call the meaning it has without `static`, one that
behaviour permits (§3.4.3p2). Other declarators are as they are, and
`ldirect` rejects the qualifiers that are left. -/
def pstatic : Ast.DirectDecl → Ast.DirectDecl
  | .array d q sz =>
    if isIdent d && q.all (fun k => k == "static" || k == "const" || k == "volatile" || k == "restrict") &&
        (sz.isSome || !q.contains "static") then .array d [] sz
    else .array (pstatic d) q sz
  | d => d

/-- The keywords in the array declarator of the identifier of a parameter
(`pstatic`): a parameter whose array declarator has the qualifier `const` or
`volatile` there is a pointer with that qualifier (§6.7.6.3p7). -/
def pquals : Ast.DirectDecl → List String
  | .array d q _ => if isIdent d then q else pquals d
  | _ => []

/-- The declaration specifiers of a parameter without the storage-class
specifier `register`, the only one it may have (§6.7.6.3p2), where it comes
first (§6.7.1p6: a suggestion, which restricts the use of the parameter,
`lampOk`, not its type). -/
def lnoReg : List Ast.Spec → List Ast.Spec
  | .storage "register" :: ss => ss
  | ss => ss

/-- Whether the declaration specifiers of a parameter begin with `register`
(§6.7.6.3p2). -/
def lisReg : List Ast.Spec → Bool
  | .storage "register" :: _ => true
  | _ => false

/-- The pointer declarators of a parameter without the `__counted_by ( n )`
of the pointer the parameter is, the last of them (§6.7.6.1p1). That
qualifier is safecc's, not C's: it promises the safe profile that the
parameter points to the first of `n` elements, which the profile checks;
`<safecc.h>` makes it nothing for other compilers. The meaning of the
program in C17 is the one without it, and the parameter's type is the
type without it, as the elaborator takes it (`Elab.stripCount`). -/
def uncount (ptrs : List (List String)) : List (List String) :=
  match ptrs.reverse with
  | q :: rest => ((q.filter fun k => (Ast.countedBy? k).isNone) :: rest).reverse
  | [] => ptrs

/-- A parameter declaration of a function definition of the fragment
(§6.7.6.3, §6.9.1p5): declaration specifiers that name a type
(`lbase`), after `register` or not (`lnoReg`, then the parameter is of a
scalar type), and a declarator that is an identifier with pointer
declarators with qualifiers (`ptrDecl`), either
* the identifier itself, the parameter of the type `ladjust` gives,
  qualified as `lqual` says (an array type named by a typedef name adjusted to a
  pointer), where the pointer the parameter is may also have the
  qualifier `__counted_by ( n )`, which does not change its type
  (`uncount`); or
* array declarators of the identifier, as in a declaration of the
  fragment (`ldirect`: sizes that are integer constant expressions
  greater than zero, none for the identifier's own, which may have the
  keyword `static` and the qualifiers `const`, `volatile` and `restrict`, `pstatic`), of elements of a scalar type or
  arrays (`parElTy`), or arrays of them: the parameter, of an array type, is adjusted
  to a pointer to the element type, with the qualifiers `const` and `volatile` if its own array
  declarator says so (`pquals`, §6.7.6.3p7), so `char *argv[]` declares `argv` a `char **` and
  `int a[3][4]` declares `a` an `int (*)[4]`; or
* a pointer to a function, `T (*x)(params)`, not qualified,
  whose return and parameter types are those of a function declaration
  of the fragment (`lprotoDecl`, §6.7.6.1, §6.7.6.3): the parameter, of
  the type pointer to that function type (§6.7.6.3p8).
Its identifier, its type, and its qualifiers. A `volatile` parameter is a volatile object
(§6.9.1p9, §6.7.3p7): the accesses to it in the body are effects, and the call that gives it the
value of the argument makes none, which is the implementation's choice of what an access is. -/
def lparam1 (dm : DataModel) (ec : String → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Qual)) :
    Ast.Param → Option (String × CType × Qual)
  | .mk specs (.mk ptrs0 (.ident x)) =>
    let ptrs := uncount ptrs0
    match lbaseP st td (lnoReg specs) ptrs with
    | some tc0 =>
      if ptrs.all pquOk then
        match ladjust (ptrDecl tc0 ptrs) with
        | some t =>
          if lisReg specs && !scalarTy t then none
          else some (x, t, lqual (ptrDecl tc0 ptrs))
        | none => none
      else none
    | none => none
  | .mk specs (.mk ptrs (.array d q sz)) =>
    match lbaseP st td (lnoReg specs) ptrs with
    | some tc0 =>
      let tc := ptrDecl tc0 ptrs
      if ptrs.all pquOk && parElTy tc.1 then
        match ldirect (lsize dm ec) tc.1 (pstatic (.array d q sz)) with
        | some (x, .array e _) =>
          some (x, .pointer tc.2.quals e, ⟨(pquals (.array d q sz)).contains "const", (pquals (.array d q sz)).contains "volatile"⟩)
        | _ => none
      else none
    | none => none
  | .mk specs (.mk ptrs (.func (.paren (.mk [[]] (.ident x))) pps false)) =>
    (lprotoDecl st td (lnoReg specs) (.mk ptrs (.func (.ident x) pps false))).map fun r =>
      (r.1, .pointer {} (.function r.2.1 r.2.2 false), {})
  | _ => none

/-- A pointer declarator to an identifier in parentheses, with array declarators that have sizes and no qualifiers and function
declarators around it (§6.7.6.2p1, §6.7.6.3): `(*x)[n]`, `(*x)(params)`. -/
def arrPtr : Ast.DirectDecl → Bool
  | .paren (.mk (_ :: _) (.ident _)) => true
  | .paren (.mk (_ :: _) d) => arrPtr d
  | .array d [] _ => arrPtr d
  | .func d _ _ => arrPtr d
  | _ => false

/-- A parameter declaration of a function definition of the fragment: one that `lparam1` reads, or
* a function, `T x(params)`, whose return and parameter types are those of a function declaration of the
  fragment (`lprotoDecl`): the parameter is adjusted to a pointer to the function (§6.7.6.3p8); or
* a pointer to an array or to a function, `T (*x)[n]` (`arrPtr`), as in a declaration of the fragment (`ldeclr`), whose sizes are
  integer constant expressions greater than zero, or missing (§6.7.6.2p4).
Its identifier, its type, and its qualifiers. -/
def lparam (dm : DataModel) (ec : String → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Qual)) (p : Ast.Param) : Option (String × CType × Qual) :=
  match lparam1 dm ec st td p with
  | some r => some r
  | none =>
    match p with
    | .mk specs (.mk ptrs (.func (.ident x) pps false)) =>
      (lprotoDecl st td (lnoReg specs) (.mk ptrs (.func (.ident x) pps false))).map fun r =>
        (r.1, .pointer {} (.function r.2.1 r.2.2 false), {})
    | .mk specs (.mk ptrs dd) =>
      if arrPtr dd then
        match ldeclr (lsize dm ec) st td (lnoReg specs) (.mk ptrs dd) with
        | some (x, .pointer q t, c) => some (x, .pointer q t, c)
        | _ => none
      else none

/-- The names the implementation gives its own functions and objects:
those of its floating helper functions (§7.1.3p1), the function `.start`
that calls `main` with arguments and the object `.argv` for them
(§5.1.2.2.1p2). No identifier is one (§6.4.2.1p1), and no declaration of
the fragment declares one. -/
def implName (x : String) : Bool := x.startsWith Elab.Fp.pre || x == ".start" || x == ".argv"

/-- The parameter declarations of a function definition of the fragment (`lparam`),
one after the other: each is in scope in those after it (§6.2.1p4, p7), where an
enumeration constant or a typedef name of its name is hidden (`hideId`). -/
def lparamL (dm : DataModel) (st : String → Option (CompositeKind × String)) :
    (String → Option Int) → (String → Option (CType × Qual)) → List Ast.Param →
      Option (List (String × CType × Qual))
  | _, _, [] => some []
  | ec, td, p :: ps => (lparam dm ec st td p).bind fun r =>
    (lparamL dm st (hideId ec (some r.1)) (hideId td (some r.1)) ps).map (r :: ·)

/-- The parameter type list of a function definition of the fragment:
`void`, for no parameters (§6.7.6.3p10), or declarations of named
parameters (`lparamL`). An empty list declares no prototype
(§6.7.6.3p14) and is read by `lvoidPars`. -/
def lparams (dm : DataModel) (ec : String → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Qual)) :
    List Ast.Param → Option (List (String × CType × Qual))
  | [] => none
  | [.mk [.prim "void"] (.mk [] .none)] => some []
  | ps => lparamL dm st ec td ps

/-- The parameters of a function definition of the fragment (`lparams`),
whose parameter type list ends in `, ...` where `va` (`lellipsis`,
§6.7.6.3p9). The arguments of a call after those for the parameters are then
reached through one more parameter (§7.16p3), of the implementation, which
points to them: the object `Elab.argsName`, whose name no identifier is. -/
def lparamsV (dm : DataModel) (ec : String → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Qual)) (va : Bool) (ps : List Ast.Param) :
    Option (List (String × CType × Qual)) :=
  (lparams dm ec st td ps).bind (lellipsis va (Elab.argsName, argsTy, {}))

/-- What a function definition has of its parameters `ps` (`lparams`): their
identifiers and types, which are those of the function's type
(§6.7.6.3p15), and the qualifiers of each (`pqual`). -/
def lpsplit (ps : List (String × CType × Qual)) : List (String × CType) × List (String × Qual) :=
  (ps.map fun p => (p.1, p.2.1), ps.map fun p => (p.1, p.2.2))

/-- The identifiers of the parameters that the declarator of a function
definition declares with `register` (§6.7.6.3p2), as `lfunDecl` reads it. -/
def lregs : Ast.Declarator → List String
  | .mk _ (.func (.ident _) params _) | .mk _ (.func (.paren (.mk _ (.func (.ident _) params _))) _ _) =>
    params.filterMap fun
      | .mk ss d => if lisReg ss then d.name? else none
  | _ => []

/-- The declarator of a function with an empty list, `T f()` or `T (*f())(params)`, with `(void)` in its place, and
another declarator as it is. In a definition both say that the function has no parameters (§6.7.6.3p10, p14). In another
declaration the empty list says nothing about them, so the fragment has such a declaration only of a function that the
translation unit defines without parameters (`lunitA`). What differs is that the type has no prototype (`lnoProto`). -/
def lvoidPars : Ast.Declarator → Ast.Declarator
  | .mk ptrs (.func (.ident x) [] false) =>
    .mk ptrs (.func (.ident x) [.mk [.prim "void"] (.mk [] .none)] false)
  | .mk ptrs (.func (.paren (.mk qs (.func (.ident x) [] false))) pps va) =>
    .mk ptrs (.func (.paren (.mk qs (.func (.ident x) [.mk [.prim "void"] (.mk [] .none)] false))) pps va)
  | d => d

/-- Whether the declarator of a function has an empty list, `T f()` (`lvoidPars`): the type of the function that it
gives has no prototype (§6.7.6.3p14, §6.2.1p2). -/
def lnoProto : Ast.Declarator → Bool
  | .mk _ (.func (.ident _) [] false) | .mk _ (.func (.paren (.mk _ (.func (.ident _) [] false))) _ _) => true
  | _ => false

/-- `lnoProto` for the declarator of a declaration that `lprotoOf` reads. -/
def lnoProtoD : Ast.Decl → Bool
  | .decl _ [⟨d, _⟩] => lnoProto d
  | _ => false

/-- Whether the function `x` has no prototype after a declaration in the scope `σ` whose declarator gives it none when
`v` (`lnoProto`): the composite type has one if a declaration in scope before has one (§6.2.7p3, p4). -/
def lcompV (σ : PEnv) (x : String) (v : Bool) : Bool :=
  match σ.ids x with
  | some (.fn _ _ _ w) => w && v
  | _ => v

/-- The declarator of a function definition of the fragment (§6.9.1p2,
§6.7.6.3): declaration specifiers that name a type (`lbaseP`) and
pointer declarators whose qualifiers are `const` or `restrict` (`ptrDecl`), of a type that
is not an array type (`retTy`, §6.7.6.3p1), whose unqualified version the
function returns (§6.7.6.3p5: `const int f(void)` returns an `int`), and a
function declarator with a parameter type list, which may end in `, ...`
(`lparamsV`); or the
specifier `void` (`voidSpecs`) and no pointer declarator, for a function
that returns `void` (§6.9.1p3); or a function that returns a pointer to a
function, `T (*x(params))(params')`: such a function declarator with a
pointer declarator, in parentheses and followed by the parameter type list
of the function pointed to, whose type is `lfnTy` (§6.7.6.3p5). The
identifier, the return type, the
parameters, and their qualifiers (`lpsplit`). -/
def lfunDecl (dm : DataModel) (ec : String → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Qual)) (specs : List Ast.Spec) :
    Ast.Declarator → Option (String × CType × List (String × CType) × List (String × Qual))
  | .mk ptrs (.func (.ident x) params va) =>
    match lbaseP st td specs ptrs with
    | some tc0 =>
      if ptrs.all pquOk && retTy (ptrDecl tc0 ptrs).1 then
        (lparamsV dm ec st td va params).map fun ps => (x, (ptrDecl tc0 ptrs).1, lpsplit ps)
      else none
    | none =>
      if voidSpecs specs && ptrs.isEmpty then (lparamsV dm ec st td va params).map fun ps => (x, .void, lpsplit ps)
      else none
  | .mk ptrs (.func (.paren (.mk (q :: qs) (.func (.ident x) params false))) pps false) =>
    match lfnTy st td specs ptrs pps with
    | some ft =>
      if (q :: qs).all pquOk && !restrictFn ft (q :: qs) then
        (lparams dm ec st td params).map fun ps => (x, (ptrDecl (ft, {}) (q :: qs)).1, lpsplit ps)
      else none
    | none => none
  | _ => none

/-- The declaration specifiers of an external declaration without the
storage-class specifier `static`, where it comes first (§6.7.1): the
identifier then has internal linkage (§6.2.2p3). In a program of one
translation unit, an identifier with internal linkage denotes in each
of its declarations the same object or function (§6.2.2p2), as one with
external linkage does; the identifier is declared with internal and
with external linkage only in a program whose behaviour is undefined
(§6.2.2p7), which the implementation rejects. So for the fragment the
declaration means what it means without `static`. -/
def lnoStatic : List Ast.Spec → List Ast.Spec
  | .storage "static" :: ss => ss
  | ss => ss

/-- Whether `σ` declares `x` as the function `x` of the return type `ret`
and the parameter types `tys`: a declaration of `x` of that type is a
declaration of the same function, of a compatible type (§6.2.2p5, §6.2.7p2,
§6.7p4; §6.7.6.3p15 for a function without a prototype, `lcompV`). -/
def ldeclared (σ : PEnv) (x : String) (ret : CType) (tys : List CType) : Bool :=
  match σ.ids x with
  | some (.fn y r ts _) => decide (y = x ∧ r = ret ∧ ts = tys)
  | _ => false

variable (dm : DataModel)

/-- The memory after the values `vs` are stored in the objects of the
types `ts` at `ps`, one after the other, as the parameters are
initialized (§6.9.1p10). -/
def lstores (σ : PEnv) : List CType → List Pointer → List SV → Mem → Except UB Mem
  | t :: ts, p :: ps, v :: vs, m => do
    let m1 ← pstore dm σ m t p v
    lstores σ ts ps vs m1
  | _, _, _, m => .ok m

/-- The types of the functions of the program `P`, by their names: the
return type and the parameter types of each definition (§6.9.1p2,
§6.7.6.3p1), which a call through a pointer must have (§6.5.2.2p9). -/
def LProg.sigs (P : LProg) (g : String) : Option (CType × List CType) :=
  (P.funs g).map fun f => (f.ret, f.params.map (·.2))

/-- The identifiers in the body of `f`: those in scope where it is
defined, and each parameter, which denotes the object at its pointer of
`ps` (§6.2.1p4, §6.9.1p9); `return` converts to the return type, the
calls mean what `call` says, the functions of the program have the
types `sigs` (§6.9.1p2, §6.5.2.2p9), the operations on floating types
use the storage `fst`, and volatile accesses reach the devices of `pf` (§6.7.3p7). -/
def LFun.env (f : LFun) (sigs : String → Option (CType × List CType))
    (call : String → List SV → Mem → Except Err (Option SV × Mem)) (ps : List Pointer)
    (fst : FpStore := fun _ _ => none) (pf : Platform := {}) : PEnv :=
  (f.params.zip ps).foldl (fun σ (xt, p) => σ.bind xt.1 (.obj xt.2 (pqual f.quals xt.1) p))
    { f.σ with ret := f.ret, call := call, sigs := sigs, fst := fst, pf := pf, file := f.σ.fileObjs }

/-- A call of the function `f`, of the name `g`, with the arguments `vs`
in the memory `m` returns the value `v`, if any, and the memory `m'`,
with the calls in the body meaning what `call` says: the frame is taken
(§5.2.4.1); the parameters are allocated (§6.2.4p6) and get the values
of the arguments (§6.9.1p10, §6.5.2.2p4); then the body runs
* to a `return` statement with the value `v`, converted to the return
  type (§6.8.6.4p3, §6.5.2.2p5), which is not `void` (§6.8.6.4p1);
* to a `return` statement without an expression, in a function that
  returns `void`, which returns no value (§6.8.6.4p1, §6.5.2.2p5);
* or to the `}` that ends it (§6.9.1p12): `main`, returning `int`,
  returns 0 (§5.1.2.2.3p1); another function returns no value, whose
  use is undefined (§6.9.1p12) where the function does not return
  `void`; `main` returning another type has no meaning here;
the frame is given back and the lifetimes of the parameters end
(§6.2.4p2). -/
def LCall (P : LProg) (call : String → List SV → Mem → Except Err (Option SV × Mem)) (g : String)
    (f : LFun) (vs : List SV) (m : Mem) (v : Option SV) (m' : Mem) : Prop :=
  m.frames + f.frame ≤ P.room ∧
  ∃ m1 ps m2 m3,
    lalloc dm f.σ.tags { m with frames := m.frames + f.frame } (f.params.map (·.2)) =
      some (m1, ps) ∧
    lstores dm f.σ (f.params.map (·.2)) ps vs m1 = .ok m2 ∧
    ((∃ w, v = some w ∧ f.ret ≠ .void ∧
        LRun dm (f.env P.sigs call ps P.fst P.pf) m2 (.compound f.body) none (.jump (.ret (some (f.ret, w))) m3)) ∨
      v = none ∧ f.ret = .void ∧
        LRun dm (f.env P.sigs call ps P.fst P.pf) m2 (.compound f.body) none (.jump (.ret none) m3) ∨
      (if g = "main" then f.ret = .int .int ∧ v = some (.int 0) else v = none) ∧
        LRun dm (f.env P.sigs call ps P.fst P.pf) m2 (.compound f.body) none (.ok .normal m3)) ∧
    m' = lkillM ps { m3 with frames := m3.frames - f.frame }

/-- The meanings of the calls of the program `P` at the depth of calls
`d`: at depth 0 no call returns; at depth `d + 1` a call returns only
what the function's body returns with the calls in it meaning what a
meaning at depth `d` says (§6.5.2.2p5, p11). -/
def Justified (P : LProg) : Nat → (String → List SV → Mem → Except Err (Option SV × Mem)) → Prop
  | 0, call => ∀ g vs m r, call g vs m ≠ .ok r
  | d + 1, call => ∃ call', Justified P d call' ∧
      ∀ g vs m v m', call g vs m = .ok (v, m') →
        ∃ f, P.funs g = some f ∧ LCall dm P call' g f vs m v m'

/-- The return types of the functions of the fragment, of the types in
scope `E` (§6.9.1p3, §6.7.6.3p1): `void`, a scalar type, or a structure
or union type that is complete (§6.2.5p1). -/
def lretTy (E : TypeEnv) : CType → Bool
  | .void | .int _ | .pointer .. => true
  | .float k => fragFlt k
  | t@(.composite ..) => objTy E t
  | _ => false

/-- The function definitions of the fragment (§6.9.1), in the scope of
the identifiers `σ`, the function among them (§6.2.1p4): the function
returns `void`, a scalar type, or a structure or union type (`lretTy`,
§6.9.1p3); it has at most eight parameters, that for the arguments after
the others (`lparamsV`) among them, of distinct identifiers
(§6.7p3), which may be used in expressions, of scalar, structure or union
object types of the fragment (`valTy`) whose sizes fit in `ptrdiff_t`
(`ldeclOk`, §6.9.1p9); a structure or union is passed and returned by
value, as a copy of its bytes (§6.5.2.2p4, §6.8.6.4p3); and the block items of the body are of the
fragment with the parameters in scope, as objects (§6.2.1p4, §6.9.1p9),
with the qualifiers that `quals` says (`pqual`, §6.7.3p6, p7),
and with the return type to which `return` converts (§6.8.6.4p3); the
body is a block, in which no tag is declared yet (`PEnv.enter`,
§6.2.1p4). -/
def lfunOk (dm : DataModel) (σ : PEnv) (ret : CType) (params : List (String × CType))
    (quals : List (String × Qual)) (body : List Ast.BlockItem) : Bool :=
  lretTy σ.tags ret && decide (params.length ≤ 8) && decide (params.map (·.1)).Nodup &&
    params.all (fun xt => valTy xt.2 && ldeclOk dm σ xt.1 xt.2) &&
    litemsOk dm (params.foldl (fun σ xt => σ.bind xt.1 (.obj xt.2 (pqual quals xt.1) default))
      { σ with ret := ret, here := [], file := σ.fileObjs }) body

/-- The declarator of a declaration of a function of the fragment that
returns a pointer to a function, `T (*x(params))(params')`, as `lfunDecl`
reads it in a definition (§6.7.6.1, §6.7.6.3p5), but the parameters may be
unnamed (`lprotoParams`). The identifier, the return type and the
parameter types. -/
def lprotoFn (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual))
    (specs : List Ast.Spec) : Ast.Declarator → Option (String × CType × List CType)
  | .mk ptrs (.func (.paren (.mk (q :: qs) (.func (.ident x) params false))) pps false) =>
    match lfnTy st td specs ptrs pps with
    | some ft =>
      if (q :: qs).all pquOk && !restrictFn ft (q :: qs) && decide (params.filterMap paramIdent).Nodup then
        (lprotoParams st td params).map fun ts => (x, (ptrDecl (ft, {}) (q :: qs)).1, ts)
      else none
    | none => none
  | _ => none

theorem lprotoFn_some {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {d : Ast.Declarator}
    {x : String} {r : CType} {tys : List CType} (h : lprotoFn st td specs d = some (x, r, tys)) :
    ∃ ptrs q qs params pps ft,
      d = .mk ptrs (.func (.paren (.mk (q :: qs) (.func (.ident x) params false))) pps false) ∧
      lfnTy st td specs ptrs pps = some ft ∧ (q :: qs).all pquOk = true ∧
      lprotoParams st td params = some tys ∧ r = (ptrDecl (ft, {}) (q :: qs)).1 := by
  unfold lprotoFn at h
  split at h
  · split at h
    · rename_i hf
      split at h
      · rename_i hq
        simp only [Bool.and_eq_true] at hq
        obtain ⟨ts, hps, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨_, _, _, _, _, _, rfl, hf, hq.1.1, hps, rfl⟩
      · cases h
    · cases h
  · cases h

/-- The declaration of a function that is not a definition, of the
fragment (`lprotoDecl`, `lprotoFn`, §6.7.6.3): one declarator, whose list may be empty (`lvoidPars`), without an
initializer, with the storage-class specifier `static` first or not
(`lnoStatic`, §6.7.1), or an identifier alone, of a function type that a
typedef name of the specifiers names (§6.7.8p3): with `static` the
identifier has internal linkage (§6.2.2p3), which in a program of one translation unit denotes the same
function as external linkage would (§6.2.2p2). -/
def lprotoOf (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual)) : Ast.Decl →
    Option (String × CType × List CType)
  | .decl specs [⟨d, none⟩] =>
    match lprotoDecl st td (lnoStatic specs) (lvoidPars d) with
    | some r => some r
    | none =>
      -- an identifier of a function type that a typedef name names (§6.7.8p3)
      match d with
      | .mk [] (.ident x) =>
        match lbaseP st td (lnoStatic specs) [] with
        | some (.function r tys false, ⟨false, false⟩) => some (x, r, tys)
        | _ => none
      | d => lprotoFn st td (lnoStatic specs) (lvoidPars d)
  | _ => none

/-- The declarator `d`, after the specifiers `specs`, `static` first or not
(`lnoStatic`), declares the function `x` of the return type `r` and the
parameter types `tys`, as `lprotoOf` reads it: by a function declarator
(`lprotoDecl`, §6.7.6.3), or by the type a typedef name names (§6.7.8p3),
or by the declarator of a function that returns a pointer to a function
(`lprotoFn`). -/
def ProtoAs (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual))
    (specs : List Ast.Spec) (d : Ast.Declarator) (x : String) (r : CType) (tys : List CType) : Prop :=
  lprotoDecl st td (lnoStatic specs) (lvoidPars d) = some (x, r, tys) ∨
    d = .mk [] (.ident x) ∧ lbaseP st td (lnoStatic specs) [] = some (.function r tys false, {}) ∨
    lprotoFn st td (lnoStatic specs) (lvoidPars d) = some (x, r, tys)

theorem ProtoAs.lbaseP {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {d : Ast.Declarator}
    {x : String} {r : CType} {tys : List CType} (h : ProtoAs st td specs d x r tys) :
    ∃ ps tc, Sem.lbaseP st td (lnoStatic specs) ps = some tc := by
  rcases h with h | ⟨-, h⟩ | h
  · exact lprotoDecl_lbaseP h
  · exact ⟨_, _, h⟩
  · obtain ⟨_, _, _, _, _, _, -, hf, -⟩ := lprotoFn_some h
    obtain ⟨r', h2, -⟩ := Option.map_eq_some_iff.1 hf
    exact lprotoDecl_lbaseP h2

theorem lprotoOf_some {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {dcl : Ast.Decl}
    {res : String × CType × List CType} (h : lprotoOf st td dcl = some res) :
    ∃ specs d x r tys, res = (x, r, tys) ∧ dcl = .decl specs [⟨d, none⟩] ∧
      ProtoAs st td specs d x r tys := by
  unfold lprotoOf at h
  split at h
  · rename_i specs d
    split at h
    · rename_i r hp
      cases h
      exact ⟨specs, d, _, _, _, rfl, rfl, .inl hp⟩
    · split at h
      · split at h
        · rename_i hb
          cases h
          exact ⟨specs, _, _, _, _, rfl, rfl, .inr (.inl ⟨rfl, hb⟩)⟩
        · cases h
      · obtain ⟨x, r, tys⟩ := res
        exact ⟨specs, _, _, _, _, rfl, rfl, .inr (.inr h)⟩
  · cases h

/-- Whether a type is an array of unknown size (§6.7.6.2p4), an
incomplete type (§6.2.5p22), which the fragment writes `.array t 0`. -/
def lincomplete : CType → Bool
  | .array _ 0 => true
  | _ => false

/-- The identifiers in scope `σ` before the definition at file scope of a
structure or union type of the kind `k` with the tag `o`, if any: if the
tag declares such a type that is not complete (`PEnv.fwdFile`), the
definition completes it (§6.7.2.3p4, p6, §6.2.5p22), which is as the
definition of a new type of that tag (`ldefine`), the core tag being the
tag; no type of the fragment that has it then changes, but that it is
complete after the definition. -/
def PEnv.reopen (σ : PEnv) (k : CompositeKind) : Option String → PEnv
  | some x =>
    if σ.stags x = some (k, x) ∧ σ.tags.find? k x = none then
      { σ with stags := fun z => if z = x then none else σ.stags z }
    else σ
  | none => σ

/-- The definition of a structure or union type at file scope (`ldefine`),
a new type, or one that the tag declares and that is not complete
(`PEnv.reopen`). -/
def ldefineT (dm : DataModel) (σ : PEnv) (u : Bool) (tag : Option String)
    (members : List Ast.StructDecl) : Option PEnv :=
  ldefine dm false (σ.reopen (if u then .union else .struct) tag) u tag members

/-- The identifiers in scope `σ` after `struct x` or `union x` (`k`)
declares the tag at file scope (§6.7.2.3p7, p8): a tag that declares a type
of the kind `k` (§6.7.2.3p2) declares it again (§6.7.2.3p4); a new one, a
type that is not complete, whose core tag is the tag (`ldefine`). -/
def PEnv.fwdFile (σ : PEnv) (k : CompositeKind) (x : String) : Option PEnv :=
  match σ.stags x with
  | some (k', _) => if k' = k then some σ else none
  | none => if x.toList.contains '.' then none else some (σ.openTag x k x)

/-- The declaration of an object with internal linkage (§6.2.2p3) at file
scope that defines its structure or union type (`ltagDecl`), with the
qualifiers `pre` before the definition (§6.7.3). -/
def ltagStatic (dm : DataModel) (σ : PEnv) (pre : List Ast.Spec) (u : Bool) (tag : Option String)
    (members : List Ast.StructDecl) (ds : List Ast.InitDeclarator) :
    Option (PEnv × Option (String × CType × Qual × Option Ast.Init)) :=
  match ldefineT dm σ u tag members, ds with
  | some _, [] => none
  | some σ1, _ =>
    match ldecl (lsizeT dm σ1) σ1.stags σ1.tds (.decl (pre ++ [.suRef u (tagOf tag)]) ds) with
    | some r => if r.2.2.2.isNone && lincomplete r.2.1 then none else some (σ1, some r)
    | none => none
  | none, _ => none

/-- A declaration of the fragment at file scope that declares a tag of a
structure or union type and nothing more, `struct x;` (`PEnv.fwdFile`), or
that defines such a type (`ldefineT`), with the identifiers in scope `σ`: with a tag
and without a declarator, or with the declarator of an object of the
type (§6.7.2.3p6), which is then declared as with the type the tag, or
`tagOf none`, now names (`ldecl`). A declaration without a declarator
that defines a type without a tag declares nothing, which a declaration
must (§6.7p2). The definition of the type of an object may come after
qualifiers (`lsuDef`, §6.7.3p5). With the storage-class specifier `static` first (§6.7.1)
and a declarator, the object's identifier has internal linkage
(§6.2.2p3), which in a program of one translation unit denotes the same
object as one with external linkage would (§6.2.2p2, as `lfileDecl`
says), and, as a tentative definition, the object is not of an
incomplete type (§6.9.2p3). The identifiers in scope after the
definition, and the object, if any. -/
def ltagDecl (dm : DataModel) (σ : PEnv) :
    Ast.Decl → Option (PEnv × Option (String × CType × Qual × Option Ast.Init))
  | .decl [.suRef u x] [] =>
    (σ.fwdFile (if u then .union else .struct) x).map fun σ1 => (σ1, none)
  | .decl (.storage "static" :: specs) ds =>
    match lsuDef specs with
    | some (pre, u, tag, members) => ltagStatic dm σ pre u tag members ds
    | none => none
  | .decl specs ds =>
    match lsuDef specs with
    | some (pre, u, tag, members) =>
      match ldefineT dm σ u tag members, ds with
      | some σ1, [] => if pre.isEmpty && tag.isSome then some (σ1, none) else none
      | some σ1, _ =>
        (ldecl (lsizeT dm σ1) σ1.stags σ1.tds (.decl (pre ++ [.suRef u (tagOf tag)]) ds)).map fun r => (σ1, some r)
      | none, _ => none
    | none => none
  | _ => none

/-- A declaration at file scope that defines an enumeration type
(§6.7.2.2) and declares an object of it with one declarator
(§6.7.2.3p6): the enumeration constants, as `lenumDecl`, none of whose
identifiers is declared before it (§6.7p3), then the object, as with the
type `int`, the integer type the implementation makes the enumerated
type compatible with (§6.7.2.2p4). The identifiers in scope after the
constants, and the object. -/
def lenumObj (dm : DataModel) (σ : PEnv) :
    Ast.Decl → Option (PEnv × (String × CType × Qual × Option Ast.Init))
  | .decl [.enum o items c] [d] =>
    match lenumDecl dm σ (.decl [.enum o items c] []) with
    | some σ1 =>
      if (lenumIds items).all (fun y => (σ.ids y).isNone) then
        (ldecl (lsizeT dm σ1) σ1.stags σ1.tds (.decl [.prim "int"] [d])).map fun r => (σ1, r)
      else none
    | none => none
  | _ => none

/-- The enumeration constants a definition of an enumeration type with
the declarator of an object declares (`lenumObj`, §6.7.2.2p3). -/
def lenumObjIds : Ast.Decl → List String
  | .decl [.enum _ items _] [_] => lenumIds items
  | _ => []

/-- Whether `σ` declares `x` as a typedef name for the type `t` with the
qualifiers `c`: a typedef name may be declared again as
the same type (§6.7p3), which changes nothing. -/
def ltdefAgain (σ : PEnv) (x : String) (t : CType) (c : Qual) : Bool :=
  match σ.ids x with
  | some (.tdef t' c') => decide (t' = t ∧ c' = c)
  | _ => false

/-- A typedef declaration at file scope whose specifiers define a
structure or union type (§6.7.8, §6.7.2.1, §6.7.2.3p6): the storage-class
specifier `typedef` first (§6.7.1p5), then the definition of the type
(`ldefineT`), with a tag or without, perhaps after qualifiers (`lsuDef`, §6.7.3p5), and one declarator, which declares a
typedef name as with the type the tag, or `tagOf none`, now names
(`ltdef`, §6.7.2.3p9); or a tag that is not declared before, which declares
a structure or union type that is not complete (`PEnv.fwdFile`,
§6.7.2.3p8), as in `typedef struct x x;`. The identifiers in scope after the definition, and
the typedef name, the type it names and the qualifiers of that
type. -/
def ltagTdef (dm : DataModel) (σ : PEnv) : Ast.Decl → Option (PEnv × String × CType × Qual)
  | .decl [.storage "typedef", .suRef u x] [d] =>
    match σ.stags x, σ.fwdFile (if u then .union else .struct) x with
    | none, some σ1 => (ltdef dm σ1 (.decl [.storage "typedef", .suRef u x] [d])).map fun r => (σ1, r)
    | _, _ => none
  | .decl (.storage "typedef" :: specs) [d] =>
    match lsuDef specs with
    | some (pre, u, tag, members) =>
      match ldefineT dm σ u tag members with
      | some σ1 =>
        (ltdef dm σ1 (.decl (.storage "typedef" :: (pre ++ [.suRef u (tagOf tag)])) [d])).map fun r => (σ1, r)
      | none => none
    | none => none
  | _ => none

/-- A declaration with the storage-class specifier `extern` first
(§6.7.1), as the declaration without it. -/
def lextern : Ast.Decl → Option Ast.Decl
  | .decl (.storage "extern" :: specs) ds => some (.decl specs ds)
  | _ => none

/-- A declaration with the storage-class specifier `static` first
(§6.7.1), as the declaration without it. -/
def lstatic : Ast.Decl → Option Ast.Decl
  | .decl (.storage "static" :: specs) ds => some (.decl specs ds)
  | _ => none

/-- A declaration of an object of the fragment at file scope, with the
identifiers in scope `st`: a declaration of the fragment (`ldecl`); or
one with `extern` first and no initializer (§6.7.1, §6.9.2p1, p2), which
is then no definition; or one with `static` first (§6.7.1), whose
identifier has internal linkage (§6.2.2p3), which in a program of one
translation unit denotes in each of its declarations the same object as
one with external linkage would (§6.2.2p2; a unit that declares it with
both linkages is undefined, §6.2.2p7, and rejected), and which, as a
tentative definition, is not of an incomplete type (§6.9.2p3). Its
identifier, type, the qualifiers of the type, its initializer, and
whether it is declared with `extern`. -/
def lfileDecl (sz : Ast.Expr → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Qual)) (dcl : Ast.Decl) :
    Option (String × CType × Qual × Option Ast.Init × Bool) :=
  match ldecl sz st td dcl with
  | some (x, t, c, init) => some (x, t, c, init, false)
  | none =>
    match lextern dcl with
    | some d =>
      match ldecl sz st td d with
      | some (x, t, c, none) => some (x, t, c, none, true)
      | _ => none
    | none =>
      match lstatic dcl with
      | some d =>
        match ldecl sz st td d with
        | some (x, t, c, init) =>
          if init.isNone && lincomplete t then none else some (x, t, c, init, false)
        | none => none
      | none => none

/-- The type of an object of the type `t` that has no initializer at the
end of the translation unit (§6.9.2p2): an array of unknown size has one
element, as if its initializer were `{ 0 }` (EXAMPLE 2 of §6.9.2p5);
any other type is `t`. -/
def lfill : CType → CType
  | .array e 0 => .array e 1
  | t => t

/-- Whether two types of objects of the fragment are compatible
(§6.2.7p1): the same type, or arrays of the same element type of which
at most one has a known size, or both the same size (§6.7.6.2p6). -/
def lcompat : CType → CType → Bool
  | .array e n, .array e' n' => decide (e = e') && (n == n' || n == 0 || n' == 0)
  | t, t' => decide (t = t')

/-- The composite type of two compatible types (§6.2.7p3): the array of
known size, if one is (§6.2.7p3, first item); otherwise the type. -/
def lcomposite (t t' : CType) : CType := if lincomplete t then t' else t

/-- Whether one of the objects `os` declared so far has the identifier
`x`. For an identifier not in scope, that is an object declared with
`extern` that the translation unit does not define (`lextObj`): its
identifier is not declared again (§6.7p3, §6.2.2p7). -/
def lknown (os : List (LObj × Bool)) (x : String) : Bool := os.any (·.1.name == x)

/-- The object of the first declaration of the identifier `x` at file
scope (§6.9.2), with the identifiers in scope `σ` and the objects `os`
declared before it, each with whether it is defined so far: an object of
the declared type `t` with the qualifiers `c` (§6.7.3), with the
initializer `init`, declared with `extern` if `ext`. It has static
storage duration (§6.2.4p3) and external linkage (§6.2.2p5), is at
`ptrs x`, and is in scope in its initializer (§6.2.1p7), with the
declared type, which `linitSOk` and `lstaticOk` say is of the fragment.
An array of unknown size is completed by its initializer (`ldim`,
§6.7.9p22), or, without one, at the end of the unit (`lfill`,
§6.9.2p2). The declaration is a definition unless it is declared with
`extern` (§6.9.2p1, p2). Its alignment specifiers ask for the alignment
`al` (§6.7.5p6). The identifiers in scope after it and the
objects. -/
def lnewObj (ptrs : String → Pointer) (σ : PEnv) (os : List (LObj × Bool)) (x : String)
    (t : CType) (c : Qual) (init : Option Ast.Init) (ext : Bool) (al : Nat := 0) :
    Option (PEnv × List (LObj × Bool)) :=
  let T := ldim dm (σ.ecsIn x) σ.tags σ.bits t init
  let σ' := σ.bind x (.obj t c (ptrs x))
  if ldeclOk dm σ x (if init.isSome then T else lfill T) && init.all (linitSOk dm σ' T) &&
      init.all (lstaticOk σ.tags T) && !implName x && !lknown os x then
    some (σ.bind x (.obj T c (ptrs x)),
      os ++ [(({ name := x, ty := T, init := init, σ := σ', const := c.const, volatile := c.volatile,
                 align := al } : LObj), !ext)])
  else none

/-- The object `p` after a declaration of the identifier `x` at file
scope that declares it again (§6.2.2p2): of the composite type `C`
(§6.2.7p3), with the initializer `init` if it has one, in the scope `σ'`
of the declaration if so, or if the object has no initializer yet;
defined if it was, or if the declaration is a definition, not declared
with `extern` (§6.9.2p1, p2); of the strictest alignment that its
declarations ask for, `al` being that of this one (§6.7.5p6). Any other object
is as it was. -/
def lupd (x : String) (C : CType) (init : Option Ast.Init) (σ' : PEnv) (ext : Bool) (al : Nat)
    (p : LObj × Bool) : LObj × Bool :=
  if p.1.name = x then
    let o := p.1
    ({ o with ty := C, init := init.or o.init,
              σ := if init.isNone && o.init.isSome then o.σ else σ', align := max o.align al }, p.2 || !ext)
  else p

/-- A declaration at file scope of the identifier `x` that an earlier
declaration declares as the object of the type `T0` with the qualifiers
`c0`, with the identifiers in scope `σ` and the objects `os` (§6.2.2p2,
§6.9.2): of the declared type `t` with the qualifiers `c`, with the
initializer `init`, declared with `extern` if `ext`. It declares the
same object (external linkage, §6.2.2p4, p5), with the same
qualifiers and a compatible type (§6.7p4, §6.7.3p10, `lcompat`), the
declared type completed by the initializer (§6.7.9p22); the identifier
has the composite type after it (§6.2.7p4, `lcomposite`), and in its
initializer, if any, where it is in scope (§6.2.1p7), the composite of
the type before and the declared type. At most one declaration of an
object has an initializer (§6.9p5); the object is of the fragment once
complete (`lfill`, §6.9.2p2). Its alignment specifiers ask for `al`
(§6.7.5p6, `lupd`). -/
def lredecl (ptrs : String → Pointer) (σ : PEnv) (os : List (LObj × Bool)) (x : String)
    (T0 : CType) (c0 : Qual) (t : CType) (c : Qual) (init : Option Ast.Init) (ext : Bool) (al : Nat := 0) :
    Option (PEnv × List (LObj × Bool)) :=
  let T := ldim dm (σ.ecsIn x) σ.tags σ.bits t init
  let C := lcomposite T0 T
  let σ' := σ.bind x (.obj (lcomposite T0 t) c (ptrs x))
  if c0 == c && lcompat T0 T && ldeclOk dm σ x (if init.isSome then T else lfill C) &&
      init.all (linitSOk dm σ' T) && init.all (lstaticOk σ.tags T) &&
      !(init.isSome && os.any fun p => p.1.name == x && p.1.init.isSome) then
    some (σ.bind x (.obj C c (ptrs x)), os.map (lupd x C init σ' ext al))
  else none

/-- A declaration of an object at file scope of the identifier `x`, with
the identifiers in scope `σ` and the objects `os` declared before it: the
first declaration of `x` (`lnewObj`), or another declaration of the
object `x` denotes (`lredecl`, §6.2.2p2, §6.9.2). An identifier that
denotes a function is not declared as an object (§6.7p3). The alignment
specifiers of the declaration ask for `al` (§6.7.5p6), 0 without one. -/
def lobjDecl (ptrs : String → Pointer) (σ : PEnv) (os : List (LObj × Bool)) (x : String)
    (t : CType) (c : Qual) (init : Option Ast.Init) (ext : Bool) (al : Nat := 0) :
    Option (PEnv × List (LObj × Bool)) :=
  match σ.ids x with
  | none => lnewObj dm ptrs σ os x t c init ext al
  | some (.obj T0 c0 _) => lredecl dm ptrs σ os x T0 c0 t c init ext al
  | some _ => none

/-- The identifiers the declarators of an external declaration declare
(§6.7p1, §6.7.6, §6.9.1p2). -/
def lextNames : Ast.ExtDecl → List String
  | .decl _ (.decl _ ds) => ds.filterMap (·.d.name?)
  | .decl _ (.assert _ _) => []
  | .fn _ _ d _ _ => d.name?.toList

/-- Whether the external declaration `e` declares `x` at most as an
object with `extern` and without an initializer (§6.7.1, §6.9.2p1): a
declaration of the identifier that is no definition, which declares the
same object again if `x` is one (§6.2.2p4). -/
def lextOnly (x : String) (e : Ast.ExtDecl) : Bool :=
  !(lextNames e).contains x ||
    match e with
    | .decl _ (.decl (.storage "extern" :: _) [⟨_, none⟩]) => true
    | _ => false

/-- Whether the objects `os` declared so far have one of the identifier
`x`, of the type `t` with the qualifiers `c`: for an identifier not in
scope, an object declared with `extern` that the translation unit does
not define (`lextObj`), which a declaration with `extern` of the same
type declares again (§6.2.2p4, §6.7p4). -/
def lextKnown (os : List (LObj × Bool)) (x : String) (t : CType) (c : Qual) : Bool :=
  os.any fun p => p.1.name == x && decide (p.1.ty = t) && p.1.const == c.const && p.1.volatile == c.volatile

/-- The object of a declaration of the identifier `x` at file scope with
`extern` and without an initializer (§6.7.1, §6.9.2p1), which is no
definition, of the type `t` with the qualifiers `c`, with the
identifiers in scope `σ`, when no declaration of the translation unit
after it declares `x` again, but with `extern` and without an initializer
(`lextOnly`), as the same object: the object has external linkage (§6.2.2p4,
p5) and the unit does not define it. It is of the program only if
another translation unit defines it; an expression that uses it is then
outside the program of the unit, which has no definition of it (§6.9p5).
So it is in no scope of the unit's semantics: the unit is of the
fragment only if nothing after the declaration uses it. -/
def lextObj (σ : PEnv) (x : String) (t : CType) (c : Qual) : LObj :=
  { name := x, ty := t, init := none, σ := σ, const := c.const, volatile := c.volatile }

/-- The objects of a translation unit at its end (§6.9.2p2), with the
identifiers `σ` in scope at file scope: each object in scope is defined,
by a declaration with an initializer or a tentative definition, and an
array of unknown size has one element (`lfill`); the objects the unit
does not define (`lextObj`), none of which is in scope, are not objects
of the program (§6.9p5). -/
def lfinish (σ : PEnv) (os : List (LObj × Bool)) : Option (List LObj) :=
  if os.all (fun p => p.2 || (σ.ids p.1.name).isNone) then
    some ((os.filter (·.2)).map fun p => { p.1 with ty := lfill p.1.ty })
  else none

/-- The names `nm` of the objects with static storage duration that the
identifiers in scope denote (`LObj.nm`), after `x` is declared as the one
of the name `o`, or as something else (§6.2.1p4). -/
def nmBind (nm : String → Option String) (x : String) (o : Option String) : String → Option String :=
  fun y => if y = x then o else nm y

/-- The object with static storage duration that a declaration in a
block declares (`lstatDecl`, §6.2.4p3), with the identifiers `σ` after
the type it defines, if any: its identifier `x` is in scope in its
initializer (§6.2.1p7), with the declared type `t`, and denotes the
object, whose name is `Elab.statName`; its type is completed by the
initializer (§6.7.9p22), and its alignment specifiers ask for `al`
(`lstatAl`, §6.7.5p6). -/
def lstatObj (dm : DataModel) (nm : String → Option String) (σ : PEnv) (x : String) (t : CType)
    (c : Qual) (i : Option Ast.Init) (al : Nat) : LObj :=
  { name := Elab.statName x σ.ntag, ty := ldim dm (σ.ecsIn x) σ.tags σ.bits t i, init := i,
    σ := σ.nextStat.bind x (.obj t c ((σ.stats (Elab.statName x σ.ntag)).getD default)), const := c.const,
    volatile := c.volatile, align := al,
    nm := nmBind nm x (some (Elab.statName x σ.ntag)) }

mutual
/-- The objects with static storage duration that the blocks of `s`
declare (§6.2.4p3), in the order of their declarations, each with the
identifiers in scope there (§6.2.1p4, p7), as `lstmtOk` reads them, with
`σ` and the names `nm` (`LObj.nm`) in scope at `s`. They are objects of
the program whether or not an execution reaches their declarations
(§5.1.2p1). -/
def statsS (dm : DataModel) (σ : PEnv) (nm : String → Option String) : Ast.Stmt → List LObj
  | .compound items => statsI dm σ.enter nm items
  | .ifThen _ t | .while _ t | .doWhile t _ | .for _ _ _ t | .labeled _ t | .case _ t
  | .default t | .switch _ t => statsS dm σ nm t
  | .ifElse _ t e => statsS dm σ nm t ++ statsS dm (tagsS dm σ t) nm e
  | .forDecl d _ _ b =>
    match ldecl (lsizeT dm σ) σ.stags σ.tds d with
    | some (x, t, c, i) =>
      statsS dm (σ.enter.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t i) c default))
        (nmBind nm x none) b
    | none => []
  | .expr _ | .goto _ | .continue | .break | .return _ => []

/-- `statsS` for block items (`litemsOk`). -/
def statsI (dm : DataModel) (σ : PEnv) (nm : String → Option String) :
    List Ast.BlockItem → List LObj
  | [] => []
  | .stmt _ s :: rest => statsS dm σ nm s ++ statsI dm (tagsS dm σ s) nm rest
  | .decl _ d :: rest =>
    match ldecl (lsizeT dm σ) σ.stags σ.tds d with
    | some (x, t, c, i) =>
      statsI dm (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t i) c default))
        (nmBind nm x none) rest
    | none =>
      match ltagItem dm σ d with
      | some (σ1, some (x, t, c, i)) =>
        statsI dm (σ1.bind x (.obj (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) c default))
          (nmBind nm x none) rest
      | some (σ1, none) => statsI dm σ1 nm rest
      | none =>
        match lenumDecl dm σ d with
        | some σ1 => statsI dm σ1 nm rest
        | none =>
          match ltdefDecl dm σ d with
          | some σ1 => statsI dm σ1 nm rest
          | none =>
            match lstatDecl dm σ d with
            | some (σ1, x, t, c, i) =>
              lstatObj dm nm σ1 x t c i (lstatAl dm σ d) ::
                statsI dm (σ1.nextStat.bind x (.obj (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) c
                  ((σ1.stats (Elab.statName x σ1.ntag)).getD default)))
                  (nmBind nm x (some (Elab.statName x σ1.ntag))) rest
            | none =>
              match lextDecl dm σ d with
              | some (x, t, c) => statsI dm (σ.bind x (.obj t c (((σ.file x).map (·.2.2)).getD default)))
                  (nmBind nm x (some x)) rest
              | none =>
                match d with
                | .assert .. => statsI dm σ nm rest
                | .decl .. => []
end

/-- The identifiers in the body of a function as `lfunOk` reads it: those
of `σ`, and the parameters. -/
def lfunIn (σ : PEnv) (ret : CType) (params : List (String × CType)) (quals : List (String × Qual)) : PEnv :=
  params.foldl (fun σ xt => σ.bind xt.1 (.obj xt.2 (pqual quals xt.1) default))
    { σ with ret := ret, here := [], file := σ.fileObjs }

/-- The scope of the body of a function is the same in the same scopes,
whatever the function returns. -/
theorem lfunIn_sim {σ τ : PEnv} (h : σ.Sim τ) (r r' : CType) (ps : List (String × CType))
    (cs : List (String × Qual)) : (lfunIn σ r ps cs).Sim (lfunIn τ r' ps cs) := by
  have key : ∀ (l : List (String × CType)) {σ τ : PEnv}, σ.Sim τ →
      (l.foldl (fun σ xt => σ.bind xt.1 (.obj xt.2 (pqual cs xt.1) default)) σ).Sim
        (l.foldl (fun σ xt => σ.bind xt.1 (.obj xt.2 (pqual cs xt.1) default)) τ) := by
    intro l
    induction l with
    | nil => exact fun h => h
    | cons a l ih => exact fun h => ih (h.bind a.1 rfl)
  refine key ps ⟨h.ids, ?_⟩
  conv => rhs; rw [h.withTy]
  rfl

/-- The identifiers `σ` in scope after a function definition with the
parameters `params`, of the qualifiers `quals`, and the body `body`,
with the structure and union types its blocks declare (`tagsI`,
`PEnv.adopt`): the parameters are in scope there (§6.2.1p4), and hide the
typedef names they are called as. -/
def tagsF (dm : DataModel) (σ : PEnv) (params : List (String × CType)) (quals : List (String × Qual))
    (body : List Ast.BlockItem) : PEnv :=
  σ.adopt (tagsI dm (lfunIn σ .void params quals) body)

/-- A function definition leaves the identifiers in scope, but for its own,
which `tagsF` does not declare. -/
@[simp] theorem tagsF_ids (dm : DataModel) (σ : PEnv) (params : List (String × CType))
    (quals : List (String × Qual)) (body : List Ast.BlockItem) :
    (tagsF dm σ params quals body).ids = σ.ids := rfl

/-- The objects with static storage duration that the blocks of a
function definition declare (`statsI`), with the identifiers `σ` in scope
at it, at the pointers `ptrs` of their names. The parameters have
automatic storage duration (§6.2.4p5, §6.9.1p9). -/
def lfunStats (dm : DataModel) (ptrs : String → Pointer) (σ : PEnv) (ret : CType)
    (params : List (String × CType)) (quals : List (String × Qual)) (body : List Ast.BlockItem) : List LObj :=
  (statsI dm (lfunIn { σ with stats := fun y => some (ptrs y) } ret params quals)
    (fun y => if y ∈ params.map (·.1) then none else some y) body).map
    fun o => { o with σ := { o.σ with stats := fun _ => none } }

/-- The identifiers `σ` with the objects `B` at the pointers `ptrs`
(`PEnv.stats`): in scope at a function whose blocks declare them. -/
def PEnv.withStats (σ : PEnv) (ptrs : String → Pointer) (B : List LObj) : PEnv :=
  { σ with stats := fun y => if y ∈ B.map (·.name) then some (ptrs y) else none }

/-- Whether the objects `B` that the blocks of a function declare are of
the fragment, as `lnewObj` asks of an object at file scope: each of a
complete object type of the fragment, with an initializer of the
fragment, if any (§6.7.9p4); and their names are those of no other
object or function declared before, with the identifiers `σ` and the
objects `os` (§6.2.2p6; so `Elab.statName` makes them). -/
def lstatsOk (dm : DataModel) (σ : PEnv) (os : List (LObj × Bool)) (B : List LObj) : Bool :=
  B.all (fun o => ldeclOk dm o.σ o.name o.ty && o.init.all (linitSOk dm o.σ o.ty) &&
      o.init.all (lstaticOk o.σ.tags o.ty) && !implName o.name && !lknown os o.name &&
      (σ.ids o.name).isNone) &&
    decide (B.map (·.name)).Nodup

/-- Whether a list of declaration specifiers has an alignment specifier
(§6.7.5p1). -/
def hasAlign (specs : List Ast.Spec) : Bool := specs.any fun
  | .alignasT _ | .alignasE _ => true
  | _ => false

/-- Whether the external declaration `e` is none of the object `x`, or is no
definition of it (`lextOnly`, §6.9.2p1, p2), or has an alignment specifier: what
§6.7.5p7 asks of the declarations of an object that one with an alignment
specifier declares. -/
def lalLater (x : String) (e : Ast.ExtDecl) : Bool :=
  lextOnly x e || match e with
    | .decl _ (.decl specs _) => hasAlign specs
    | _ => false

/-- A declaration with alignment specifiers of an object at file scope
(§6.7.5), with the identifiers in scope `σ` and the objects `os` declared
before it, before the external declarations `rest`. A definition of the object
(§6.9.2p1, p2) has alignment specifiers too, which ask for the same alignment
`al`, and another declaration asks for the same or has none (§6.7.5p7): so the
object `x` declared before, if it is, has the alignment `al`, or is not defined and
has none; and a declaration in `rest` is as `lalLater` says. Without the
alignment specifiers it is a declaration of the fragment (`lfileDecl`), not of a
function, a typedef name or an object declared with `register` (§6.7.5p2); and
they ask for an alignment that is not less strict than that of the type (`alOk`,
§6.7.5p4), once an array of unknown size is complete. The identifiers in scope
after it and the objects (`lobjDecl`). -/
def lalObj (dm : DataModel) (ptrs : String → Pointer) (σ : PEnv) (os : List (LObj × Bool))
    (rest : Ast.TransUnit) : Ast.Decl → Option (PEnv × List (LObj × Bool))
  | .decl specs ds =>
    match σ.oalign dm specs with
    | some (some al, ss) =>
      match lfileDecl (lsizeT dm σ) σ.stags σ.tds (.decl ss ds) with
      | some (x, t, c, init, ext) =>
        if os.all (fun p => p.1.name != x || p.1.align == al || !p.2 && p.1.align == 0) &&
            alOk dm σ.tags (lfill (ldim dm (σ.ecsIn x) σ.tags σ.bits t init)) al && rest.all (lalLater x) then
          lobjDecl dm ptrs σ os x t c init ext al
        else none
      | _ => none
    | _ => none
  | .assert .. => none

/-- The function definitions and the objects with static storage
duration of a translation unit of the fragment (§6.9p1, §6.9.1, §6.9.2),
from the identifiers `σ` at file scope and the objects `os` declared
before, each with whether it is defined so far. Each external
declaration is one of:
* the definition of a function (`lfunDecl`, `lfunOk`), with a prototype or with an empty list (`lvoidPars`),
  with `static` first or not (`lnoStatic`, §6.2.2p3),
  in the scope of the declarations before it and of itself (§6.2.1p4,
  §6.9.1p11), whose identifier has no declaration before it or is
  declared as the same function of a compatible type (`ldeclared`: external
  linkage, §6.2.2p5, §6.2.7p2; the composite type
  has a prototype if one of them has one, §6.2.7p3, `lcompV`), and which is the only definition of the
  function (§6.9p3, p5); the structure and union types its body
  declares (`tagsS`) are types of the unit, but their tags are not in
  scope after it (§6.2.1p4); and the objects with static storage duration
  its blocks declare (`lfunStats`, `lstatsOk`, §6.2.4p3) are objects of
  the unit, after those declared before the function, which no identifier
  at file scope denotes (§6.2.2p6);
* a declaration of a function with a prototype that is not a definition
  (`lprotoOf`, §6.7.6.3), which declares the identifier for the
  declarations after it (§6.2.1p4): either a new identifier, of a
  function the translation unit defines later with the same type, or
  the same function again, of the same type;
* a declaration of an object of the fragment (`lfileDecl`, `lobjDecl`),
  `const`-qualified or not (§6.7.3), with `extern` or without: the first
  declaration of its identifier, or another declaration of the same
  object (§6.2.2p2, §6.9.2p2), of a compatible type, after which the
  identifier has the composite type (§6.2.7p4);
* a declaration of the tag of a structure or union type, `struct x;`
  (`ltagDecl`, §6.7.2.3p7), which a definition later may complete;
* the definition of a structure or union type (`ltagDecl`, §6.7.2.1,
  §6.7.2.3p6), with a tag or without, in scope for the declarations
  after it (§6.2.1p4), and not before it (§6.2.1p7: a function defined
  before it does not see it), without a declarator (with a tag) or with
  the declarator of an object of the type, which is then as a
  declaration of an object above;
* a declaration of enumeration constants (`lenumDecl`, §6.7.2.2), none
  of whose identifiers is declared before it (§6.7p3), in scope for the
  declarations after it (§6.2.1p4, p7);
* the definition of an enumeration type with the declarator of an object
  of the type (`lenumObj`), which is then as the declaration of the
  constants above followed by a declaration of an object above;
* a typedef declaration (`ltdef`, §6.7.8), whose identifier is not
  declared before it or is a typedef name for the same type
  (`ltdefAgain`, §6.7p3), a typedef name for the declarations after it
  (§6.2.1p4, p7, §6.7.8p3);
* a typedef declaration whose specifiers define a structure or union
  type (`ltagTdef`), which is then as the definition of the type above
  followed by a typedef declaration of the type.
* a declaration of an object with `extern` and without an initializer
  (§6.7.1, §6.9.2p1) of an identifier that no declaration before it
  declares and none after it but such declarations (`lextOnly`): an
  object the unit does not define (`lextObj`), which is in no scope of
  the unit (§6.9p5); and those declarations after it, which declare the
  same object again, of the same type (`lextKnown`, §6.2.2p4, §6.7p4).
No function or object the unit declares has a name of the
implementation (`implName`), nor the identifier of an object the unit
does not define (`lknown`, §6.7p3).
Each function `x` is the function `x` of `PDen.fn`, whose frame takes
`frame x` (§5.2.4.1). At the end of the unit each object in scope is
defined (§6.9.2p2, `lfinish`): an object only declared with `extern` and
used is not of the fragment. The function definitions, in order, and the
objects the unit defines, in the order of their first declarations, each
with its composite type, its initializer, if any (§6.9.2p2: one
definition of the object, with the composite type and the initializer,
or as if with `{ 0 }`). -/
def lunitA (dm : DataModel) (frame : String → Nat) (ptrs : String → Pointer) :
    PEnv → List (LObj × Bool) → Ast.TransUnit → Option (List (String × LFun) × List LObj)
  | σ, os, [] => (lfinish σ os).map fun os' => ([], os')
  | σ, os, .decl _ dcl :: rest =>
    match lprotoOf σ.stags σ.tds dcl with
    | some (x, ret, tys) =>
      if (σ.ids x).isNone && !lknown os x then
        (lunitA dm frame ptrs (σ.bind x (.fn x ret tys (lcompV σ x (lnoProtoD dcl)))) os rest).bind fun r =>
          match r.1.lookup x with
          | some f => if f.ret = ret ∧ f.params.map (·.2) = tys then some r else none
          | none => none
      else if ldeclared σ x ret tys then
        lunitA dm frame ptrs (σ.bind x (.fn x ret tys (lcompV σ x (lnoProtoD dcl)))) os rest
      else none
    | none =>
      match lfileDecl (lsizeT dm σ) σ.stags σ.tds dcl with
      | some (x, t, c, init, ext) =>
        if ext && init.isNone && (σ.ids x).isNone && !lknown os x && !implName x &&
            rest.all (lextOnly x) then
          lunitA dm frame ptrs σ (os ++ [(lextObj σ x t c, false)]) rest
        else if ext && init.isNone && (σ.ids x).isNone && lextKnown os x t c then
          lunitA dm frame ptrs σ os rest
        else
        match lobjDecl dm ptrs σ os x t c init ext with
        | some (σ1, os1) => lunitA dm frame ptrs σ1 os1 rest
        | none => none
      | none =>
        match ltagDecl dm σ dcl with
        | some (σ1, none) => lunitA dm frame ptrs σ1 os rest
        | some (σ1, some (x, t, c, init)) =>
          match lobjDecl dm ptrs σ1 os x t c init false with
          | some (σ2, os2) => lunitA dm frame ptrs σ2 os2 rest
          | none => none
        | none =>
          match lenumDecl dm σ dcl with
          | some σ1 =>
            if (lenumDeclIds dcl).all (fun y => (σ.ids y).isNone) &&
                (lenumDeclIds dcl).all (fun y => !lknown os y) then
              lunitA dm frame ptrs σ1 os rest
            else none
          | none =>
            match lenumObj dm σ dcl with
            | some (σ1, (x, t, c, init)) =>
              if (lenumObjIds dcl).all (fun y => !lknown os y) then
                match lobjDecl dm ptrs σ1 os x t c init false with
                | some (σ2, os2) => lunitA dm frame ptrs σ2 os2 rest
                | none => none
              else none
            | none =>
            match ltdef dm σ dcl with
            | some (x, t, c) =>
              if (σ.ids x).isNone && !lknown os x || ltdefAgain σ x t c then
                lunitA dm frame ptrs (σ.bind x (.tdef t c)) os rest
              else none
            | none =>
              match ltagTdef dm σ dcl with
              | some (σ1, x, t, c) =>
                if (σ1.ids x).isNone && !lknown os x then
                  lunitA dm frame ptrs (σ1.bind x (.tdef t c)) os rest
                else none
              | none =>
                -- a static assertion that holds (`lassertOk`, §6.7.10)
                if lassertOk dm σ dcl then lunitA dm frame ptrs σ os rest
                else
                  -- an object with alignment specifiers (§6.7.5)
                  match lalObj dm ptrs σ os rest dcl with
                  | some (σ1, os1) => lunitA dm frame ptrs σ1 os1 rest
                  | none => none
  | σ, os, .fn _ specs d [] body :: rest =>
    match lfunDecl dm σ.ecs σ.stags σ.tds (lnoStatic specs) (lvoidPars d) with
    | some (x, ret, params, quals) =>
      let σ' := σ.bind x (.fn x ret (params.map (·.2)) (lcompV σ x (lnoProto d)))
      let B := lfunStats dm ptrs σ' ret params quals body
      if ((σ.ids x).isNone && !lknown os x || ldeclared σ x ret (params.map (·.2))) &&
          lfunOk dm (σ'.withStats ptrs B) ret params quals body
        && !implName x && lstatsOk dm σ' os B
      then
        (lunitA dm frame ptrs (tagsF dm σ' params quals body) (os ++ B.map (·, true)) rest).bind fun r =>
          if x ∈ r.1.map (·.1) then none
          else some ((x, { σ := σ'.withStats ptrs B, ret, params, body, frame := frame x, quals, regs := lregs d }) :: r.1, r.2)
      else none
    | none => none
  | _, _, _ => none

/-- The type of the second parameter of `main` when it has parameters,
`char **` (§5.1.2.2.1p1: `char *argv[]`, adjusted by §6.7.6.3p7). -/
def argvParamTy : CType := .pointer {} (.pointer {} (.int .char))

/-! ## Constraints on function bodies, initializers and `main`

The constraints of the standard that `lunitA` does not check as it reads
the declarations, checked on what it reads (`lunitOk`): where jump
statements and `case` labels may be (§6.8.1, §6.8.6), the labels of a
function (§6.8.1p3, §6.8.6.1p1), the identifiers a block declares
(§6.7p3), the initializers of objects with static storage duration
(§6.7.9p4, §6.6) and the type of `main` (§5.1.2.2.1p1). Each is a
constraint, or in a hosted environment a "shall" outside one, so a
program that violates one is not of the fragment. -/

mutual
/-- Whether the labels and jump statements of `s` are where they may be,
in the body of a function that returns `ret`, in the body of a `switch`
statement if `sw`, in the body of an iteration statement if `loop`:
* a `case` or `default` label only in the body of a `switch` statement
  (§6.8.1p2);
* a `break` statement only in the body of a `switch` or iteration
  statement (§6.8.6.3p1), a `continue` statement only in the body of an
  iteration statement (§6.8.6.2p1);
* a `return` statement with an expression only in a function that does
  not return `void`, one without only in a function that does
  (§6.8.6.4p1). -/
def ljumpsOk (ret : CType) (sw loop : Bool) : Ast.Stmt → Bool
  | .case _ b | .default b => sw && ljumpsOk ret sw loop b
  | .labeled _ b | .ifThen _ b => ljumpsOk ret sw loop b
  | .ifElse _ a b => ljumpsOk ret sw loop a && ljumpsOk ret sw loop b
  | .switch _ b => ljumpsOk ret true loop b
  | .while _ b | .doWhile b _ | .for _ _ _ b | .forDecl _ _ _ b => ljumpsOk ret sw true b
  | .compound items => ljumpsOkI ret sw loop items
  | .break => sw || loop
  | .continue => loop
  | .return none => ret == .void
  | .return (some _) => ret != .void
  | .expr _ | .goto _ => true

/-- Whether the labels and jump statements of block items are where they
may be (`ljumpsOk`). -/
def ljumpsOkI (ret : CType) (sw loop : Bool) : List Ast.BlockItem → Bool
  | [] => true
  | .stmt _ s :: rest => ljumpsOk ret sw loop s && ljumpsOkI ret sw loop rest
  | .decl _ _ :: rest => ljumpsOkI ret sw loop rest
end

mutual
/-- The ordinary labels of `s` (§6.8.1), at any depth: a label name has
function scope (§6.2.1p3). -/
def llabels : Ast.Stmt → List String
  | .labeled l b => l :: llabels b
  | .case _ b | .default b | .ifThen _ b | .switch _ b | .while _ b | .doWhile b _
  | .for _ _ _ b | .forDecl _ _ _ b => llabels b
  | .ifElse _ a b => llabels a ++ llabels b
  | .compound items => llabelsI items
  | _ => []

/-- The ordinary labels of block items (`llabels`). -/
def llabelsI : List Ast.BlockItem → List String
  | [] => []
  | .stmt _ s :: rest => llabels s ++ llabelsI rest
  | .decl _ _ :: rest => llabelsI rest
end

mutual
/-- The labels the `goto` statements of `s` name (§6.8.6.1). -/
def lgotos : Ast.Stmt → List String
  | .goto l => [l]
  | .labeled _ b | .case _ b | .default b | .ifThen _ b | .switch _ b | .while _ b
  | .doWhile b _ | .for _ _ _ b | .forDecl _ _ _ b => lgotos b
  | .ifElse _ a b => lgotos a ++ lgotos b
  | .compound items => lgotosI items
  | _ => []

/-- The labels the `goto` statements of block items name (`lgotos`). -/
def lgotosI : List Ast.BlockItem → List String
  | [] => []
  | .stmt _ s :: rest => lgotos s ++ lgotosI rest
  | .decl _ _ :: rest => lgotosI rest
end

/-- What the declarator `dd` derives the type of its identifier from
last (§6.7.6p3): a function if `some true`, an array or a pointer if
`some false`, nothing (the type of the specifiers) if `none`. -/
def ddFn : Ast.DirectDecl → Option Bool
  | .func d _ _ => some ((ddFn d).getD true)
  | .array d _ _ => some ((ddFn d).getD false)
  | .paren (.mk ptrs d) =>
    match ddFn d with
    | some b => some b
    | none => if ptrs.isEmpty then none else some false
  | _ => none

/-- Whether declaration specifiers have the storage-class specifier `kw`
(§6.7.1). -/
def hasStorage (kw : String) (specs : List Ast.Spec) : Bool :=
  specs.any fun | .storage k => k == kw | _ => false

/-- The ordinary identifiers (§6.2.3p1) a declaration in block scope
declares without linkage (§6.2.2p6), each with whether it is a typedef
name: the enumeration constants of an enumeration its specifiers define
(§6.7.2.2p3) and the identifiers of its declarators, but a function and
an identifier declared `extern`, which have linkage (§6.2.2p4, p5). -/
def lblockIds : Ast.Decl → List (String × Bool)
  | .decl specs ds =>
    specs.flatMap (fun | .enum _ items _ => (lenumIds items).map (·, false) | _ => []) ++
      ds.filterMap fun d => match d.d with
        | .mk _ dd =>
          if !hasStorage "typedef" specs && (hasStorage "extern" specs || ddFn dd == some true) then
            none
          else (ddName dd).map (·, hasStorage "typedef" specs)
  | .assert .. => []

/-- The ordinary identifiers a block item declares without linkage
(`lblockIds`). -/
def litemIds : Ast.BlockItem → List (String × Bool)
  | .decl _ d => lblockIds d
  | .stmt .. => []

/-- The identifiers that a block item declares with `extern` (§6.2.2p4). -/
def litemLinks : Ast.BlockItem → List String
  | .decl _ (.decl specs ds) =>
    if hasStorage "extern" specs then ds.filterMap fun | ⟨.mk _ dd, _⟩ => ddName dd else []
  | _ => []

/-- Whether no identifier of `ids`, those declared in one scope without linkage,
is declared there with `extern` among the block items `items` (§6.7p3). -/
def llinksOk (ids : List (String × Bool)) (items : List Ast.BlockItem) : Bool :=
  (items.flatMap litemLinks).all fun x => ids.all fun p => p.1 != x

/-- Whether no identifier of `ids`, those declared in one scope without
linkage, each with whether it is a typedef name, is declared twice
there (§6.7p3), but a typedef name, which may be declared again as a
typedef name (for the same type, which `ltdefDecl` checks). -/
def lidsOk (ids : List (String × Bool)) : Bool :=
  decide ((ids.filter (!·.2)).map (·.1)).Nodup &&
    ids.all fun p => !p.2 || ids.all fun q => q.2 || q.1 != p.1

mutual
/-- Whether each block of `s` declares no identifier twice without
linkage (`lidsOk`, §6.7p3), nor one with `extern` too (`llinksOk`): a compound statement (§6.8.2), and the
declaration of a `for` statement, whose scope is the loop (§6.8.5p5). -/
def lscopesOk : Ast.Stmt → Bool
  | .compound items => lidsOk (items.flatMap litemIds) && llinksOk (items.flatMap litemIds) items && lscopesOkI items
  | .forDecl d _ _ b => lidsOk (lblockIds d) && lscopesOk b
  | .labeled _ b | .case _ b | .default b | .ifThen _ b | .switch _ b | .while _ b
  | .doWhile b _ | .for _ _ _ b => lscopesOk b
  | .ifElse _ a b => lscopesOk a && lscopesOk b
  | _ => true

/-- Whether the blocks of block items declare no identifier twice
(`lscopesOk`). -/
def lscopesOkI : List Ast.BlockItem → Bool
  | [] => true
  | .stmt _ s :: rest => lscopesOk s && lscopesOkI rest
  | .decl _ _ :: rest => lscopesOkI rest
end

/-- Whether the body of a function that returns `ret`, with the
parameters `params`, meets the constraints on statements and scopes:
its labels and jump statements are where they may be (`ljumpsOk`); its
label names are distinct (§6.8.1p3); each `goto` statement names a label
of the function (§6.8.6.1p1); and no block declares an identifier twice
(`lscopesOk`, §6.7p3), nor the outermost block one of the parameters,
whose scope it is (§6.2.1p4, §6.9.1p9). -/
def lbodyOk (ret : CType) (params : List (String × CType)) (body : List Ast.BlockItem) : Bool :=
  ljumpsOkI ret false false body && decide (llabelsI body).Nodup &&
    (lgotosI body).all (· ∈ llabelsI body) &&
    lidsOk (params.map (fun p => (p.1, false)) ++ body.flatMap litemIds) &&
    llinksOk (params.map (fun p => (p.1, false)) ++ body.flatMap litemIds) body && lscopesOkI body

/-- What a constant expression (§6.6) is: an arithmetic constant
expression (§6.6p8) or an address constant (§6.6p9). -/
inductive LCK where
  | arith
  | addr
  deriving DecidableEq

/-- Whether the address constant `e` is made from an integer constant, by
casts, members, subscripts, `&` and `*`, and so is the address of no object:
the expansion of `offsetof` (§7.19p3), `&((T *)0)->m`. -/
def lintAddr : Ast.Expr → Bool
  | .const (.int ..) => true
  | .paren e | .cast _ e | .member e _ _ | .index e _ => lintAddr e
  | .unary op e => (op == "&" || op == "*") && lintAddr e
  | _ => false

mutual
/-- What kind of constant expression `e` is, with the identifiers `σ` at
file scope, where each object has static storage duration (§6.2.4p3),
or `none` if it is none (§6.6). An arithmetic constant expression has as
operands integer, floating, enumeration and character constants and
`sizeof` and `_Alignof` expressions, whose operands are not evaluated
(§6.5.3.4p2), with casts to arithmetic types (§6.6p8). An address
constant is a null pointer, a pointer to an object with static storage
duration or a function designator, made by `&` (`laddrLv`), by the
conversion of an array (a string literal, §6.4.5p6, or an object, also
one that `[]`, `.`, `->` or `*` designate on an address constant, as
for `&`: an array member or element of an object with static storage
duration) or a function (§6.3.2.1p3, p4), or by an integer constant cast
to a pointer type (§6.6p9); an address constant plus or minus an integer
constant expression is one too (§6.6p7). Neither accesses the value of an object
(§6.6p9), nor has an assignment, increment, decrement, call or comma
operator (§6.6p3). Of the other forms an implementation may accept (§6.6p10) the
fragment has the address of a member at an integer address (`lintAddr`)
cast to an integer type, which `offsetof` expands to and which is an
integer constant expression (§7.19p3); it has no `_Generic` or compound
literal in them. -/
def lconstK (σ : PEnv) : Ast.Expr → Option LCK
  | .const _ => some .arith
  | .string _ => some .addr
  | .paren e => lconstK σ e
  | .ident x =>
    match σ.ids x with
    | some (.enumC _) => some .arith
    | some (.fn ..) | some (.obj (.array ..) _ _) => some .addr
    | _ => none
  | .sizeofE _ | .sizeofT _ | .alignofT _ => some .arith
  | .unary op e =>
    if op == "&" then (if laddrLv σ e then some .addr else none)
    else if op == "*" then
      match qty dm σ (.unary op e) with
      | some (.lv (.array ..) _) => if lconstK σ e == some .addr then some .addr else none
      | _ => none
    else if lconstK σ e == some .arith then some .arith else none
  | .member e arrow f =>
    match qty dm σ (.member e arrow f) with
    | some (.lv (.array ..) _) =>
      if (if arrow then lconstK σ e == some .addr else laddrLv σ e) then some .addr else none
    | _ => none
  | .index a i =>
    match qty dm σ (.index a i) with
    | some (.lv (.array ..) _) =>
      if lconstK σ a == some .addr && lconstK σ i == some .arith ||
          lconstK σ a == some .arith && lconstK σ i == some .addr then some .addr
      else none
    | _ => none
  | .cast t e =>
    match lconstK σ e, (qty dm σ (.cast t e)).map Cl.vt with
    | some .arith, some (.pointer ..) => some .addr
    | some .arith, some _ => some .arith
    | some .addr, some (.pointer ..) => some .addr
    | some .addr, some (.int _) => if lintAddr e then some .arith else none
    | _, _ => none
  | .binary op a b =>
    match op, lconstK σ a, lconstK σ b with
    | _, some .arith, some .arith => some .arith
    | .add, some .addr, some .arith | .add, some .arith, some .addr
    | .sub, some .addr, some .arith => some .addr
    | _, _, _ => none
  | .cond c a b =>
    match lconstK σ c, lconstK σ a, lconstK σ b with
    | some .arith, some .arith, some .arith => some .arith
    | some .arith, some _, some _ => some .addr
    | _, _, _ => none
  | _ => none

/-- Whether `e` is an lvalue that `&` makes an address constant of
(§6.6p9): it designates an object with static storage duration (each
object in `σ` at file scope, or a string literal, §6.4.5p6) or a
function, through `[]`, `.`, `->` and `*` on address constants, without
accessing the value of an object. -/
def laddrLv (σ : PEnv) : Ast.Expr → Bool
  | .ident x =>
    match σ.ids x with
    | some (.obj ..) | some (.fn ..) => true
    | _ => false
  | .string _ => true
  | .paren e => laddrLv σ e
  | .member e false _ => laddrLv σ e
  | .member e true _ => lconstK σ e == some .addr
  | .index a i =>
    lconstK σ a == some .addr && lconstK σ i == some .arith ||
      lconstK σ a == some .arith && lconstK σ i == some .addr
  | .unary op e => op == "*" && lconstK σ e == some .addr
  | _ => false
end

mutual
/-- Whether each expression of the initializer `i` of an object with
static storage duration is a constant expression (§6.7.9p4, `lconstK`),
with the identifiers `σ` at file scope. -/
def lconstI (σ : PEnv) : Ast.Init → Bool
  | .expr e => (lconstK dm σ e).isSome
  | .list items _ => lconstIs σ items

/-- Whether each expression of the initializers of a list is a constant
expression (`lconstI`). -/
def lconstIs (σ : PEnv) : List Ast.InitItem → Bool
  | [] => true
  | .mk _ i :: rest => lconstI σ i && lconstIs σ rest
end

/-! ### The values of the constant initializers (§6.6p7–p11, §6.7.9p4)

A constant expression is evaluated before the program starts (§5.1.2p1,
§6.6p2): its value is one the evaluation of the expression gives
(§6.6p11), which must be defined. `lcrun` evaluates the constant
expressions of the fragment as `qrun` does, without a memory: the
objects of the translation unit are at their pointers `ptrs`, with the
sizes and alignments `tab` gives (`ltab`). An expression whose
evaluation the semantics could find undefined has no value: an overflow
or a division by zero (§6.6p4), pointer arithmetic out of the bounds of
the object, but one past its end, or on a pointer to no object
(§6.5.6p8), the conversion of a pointer to a type for which it may not be
correctly aligned (§6.3.2.3p7), the access of the value of an object
(§6.6p9), or a form the evaluation does not have. -/

/-- The value of a constant expression of the fragment (§6.6): an
integer (§6.6p6, p8); a pointer to the object of static storage duration
of the identifier `y`, `off` bytes from its start (§6.6p9); a pointer
converted from an integer, at the address `a` (§6.3.2.3p5), which points
into no object if `z`: it is made from the integer 0; the pointer
to the function `g` (§6.6p9, §6.3.2.1p4); or a value of a floating type,
by its encoding (§6.6p8, §F.2). -/
inductive LCV where
  | int (x : Int)
  | obj (y : String) (off : Nat)
  | addr (a : Nat) (z : Bool)
  | fn (g : String)
  | flt (k : FloatKind) (b : Nat)

/-- The value of a constant (`fcVal`). -/
def CstV.lcv : CstV → LCV
  | .int _ x => .int x
  | .flt k b => .flt k b

/-- The size and the alignment of the object with static storage
duration `y` of the objects `os` (§6.2.8, §6.5.3.4p2). -/
def ltab (os : List LObj) (y : String) : Option (Nat × Nat) :=
  (os.find? (·.name == y)).bind fun o => (sizeAlign dm o.σ.tags o.ty).map fun r => (r.1, o.al r.2)

/-- The value of a constant expression of the classification `c`, as an
lvalue conversion gives it (`lconv`, §6.3.2.1p2, p3): the pointer an
array converts to; the value of no object is accessed (§6.6p9). -/
def lcconv (c : Option Cl) (v : LCV) : Option LCV :=
  match c with
  | some (.lv (.array ..) _) => some v
  | some (.lv ..) => none
  | _ => some v

/-- The integer of a value, if it is one. -/
def lcint : LCV → Option Int
  | .int x => some x
  | _ => none

/-- `p + n` for a pointer `p` to objects of type `t` (`padd`, §6.5.6p8):
in the object `p` points into, or one past its end. -/
def lcadd (E : TypeEnv) (tab : String → Option (Nat × Nat)) (t : CType) (v : LCV) (n : Int) :
    Option LCV :=
  match v with
  | .obj y off =>
    match tab y with
    | some (sz, _) =>
      if 0 ≤ (off : Int) + n * szOf dm E t ∧ (off : Int) + n * szOf dm E t ≤ sz then
        some (.obj y ((off : Int) + n * szOf dm E t).toNat)
      else none
    | none => none
  | _ => none

/-- The conversion of a value to a pointer to `t` (`pconv`, §6.3.2.3p5,
p7): an integer to the pointer at its address; a pointer to an object
aligned for `t` at an offset aligned for `t`, or at an address aligned
for `t`, to itself; a pointer to a function, to a pointer to another function type,
which has no alignment, to itself (§6.3.2.3p8). -/
def lcpconv (E : TypeEnv) (tab : String → Option (Nat × Nat)) (t : CType) (v : LCV) :
    Option LCV :=
  match v with
  | .int x => some (.addr (dm.convert .ulong x).toNat ((dm.convert .ulong x).toNat == 0))
  | .obj y off =>
    match sizeAlign dm E t with
    | some (_, al) =>
      match tab y with
      | some (_, oal) => if al = 0 ∨ (0 < oal ∧ oal % al = 0 ∧ off % al = 0) then some v else none
      | none => none
    | none => some v
  | .addr a _ =>
    match sizeAlign dm E t with
    | some (_, al) => if al = 0 ∨ a % al = 0 then some v else none
    | none => some v
  | .fn _ => if (sizeAlign dm E t).isNone then some v else none
  | .flt .. => none

/-- A value of the classification `c` converted as if by assignment to
the type `t` (`ptrConvRun`, §6.5.16.1p2). A conversion between arithmetic
types that computes a floating value, or with one, is `CstV.conv`'s, of
constants alone. A pointer converted to `_Bool` is no constant that the fragment has. -/
def lcptr (E : TypeEnv) (tab : String → Option (Nat × Nat)) (t : CType) (c : Option Cl)
    (v : Option LCV) : Option LCV :=
  match t, c.map Cl.vt with
  | .pointer q a, some (.pointer r' b) =>
    if CType.pointer r' b = .pointer q a then v else v.bind (lcpconv dm E tab a)
  | .int _, some (.pointer ..) => none
  | t, some vt => if fltConv t vt && t != vt then none else v
  | _, none => v

/-- An operand of the classification `c` of a conditional operator whose
result has the pointer type `t` (`condArm`, §6.5.15p5, p6): a null pointer
constant the null pointer, a pointer converted as if by assignment. -/
def lcarm (E : TypeEnv) (tab : String → Option (Nat × Nat)) (t : CType) (c : Option Cl)
    (v : Option LCV) : Option LCV :=
  match c.map Cl.vt with
  | some (.int _) => (v.bind lcint).map fun _ => .addr 0 true
  | _ => lcptr dm E tab t c v

/-- The member at offset `o` of what the value `v` points to (§6.5.2.3p3,
p4): in the object, or at an address taken in the address space. -/
def lcmem (tab : String → Option (Nat × Nat)) (v : LCV) (o : Nat) : Option LCV :=
  match v with
  | .obj y off =>
    match tab y with
    | some (sz, _) => if off + o ≤ sz then some (.obj y (off + o)) else none
    | none => none
  | .addr a z => some (.addr ((a + o) % 2 ^ (8 * dm.sizeofPointer)) z)
  | .int _ | .fn _ | .flt .. => none

/-- What a constant expression of the fragment evaluates to (`qrun`), the
pointer to the object an lvalue designates or a value, with the
identifiers `σ`, the objects of the unit at `ptrs` with the sizes and
alignments `tab`; `none` if its evaluation may be undefined or accesses
an object (§6.6p4, p9, p11). The operands are evaluated as `qrun`
evaluates them, and converted as `lcconv` says. Of a conditional
operator only the operand that is evaluated counts (§6.5.15p4). A
character string literal designates the array of its characters
(§6.4.5p6), an object of the unit (`Ast.strDecls`). An operator on a
floating type, a conversion between it and another arithmetic type, and
its comparison with 0 are not here, but in `fcVal` (§6.6p8), but for a cast
of a constant that `fcVal` gives. -/
def lcrun (ptrs : String → Pointer) (tab : String → Option (Nat × Nat)) (σ : PEnv) :
    Ast.Expr → Option LCV
  | .const (.int v _) => some (.int v)
  | .const (.char v _) => some (.int v)
  | .const (.float sp) => (fcVal dm (.const (.float sp))).map CstV.lcv
  | .ident x =>
    -- the value of `va_start` is no constant
    if reserved x then none
    else match σ.ids x with
    | some (.obj _ _ p) => if p = ptrs x ∧ (tab x).isSome then some (.obj x 0) else none
    | some (.enumC v) => some (.int v)
    -- a function designator: the pointer to the function (§6.3.2.1p4)
    | some (.fn g _ _ _) => some (.fn g)
    | _ => none
  | .string (.str .char vs) =>
    match σ.ids (Elab.strName vs) with
    | some (.obj _ _ p) =>
      if p = ptrs (Elab.strName vs) ∧ (tab (Elab.strName vs)).isSome then
        some (.obj (Elab.strName vs) 0)
      else none
    | _ => none
  | .paren e => lcrun ptrs tab σ e
  | .unary op e =>
    if op = "&" then lcrun ptrs tab σ e
    else if (fltOf (qty dm σ e)).isSome then none
    else
      match (lcrun ptrs tab σ e).bind (lcconv (qty dm σ e)) with
      | some v =>
        if op = "!" then
          match (qty dm σ e).map Cl.vt with
          | some (.pointer ..) => none
          | _ => (lcint v).map fun x => .int (bit (x == 0))
        else if op = "*" then
          -- not a function designator `*p` (§6.5.3.2p4)
          if fnPtrCl (qty dm σ e) then none else some v
        else
          match lcint v with
          | some x =>
            let k := dm.promote (kindOfCl (qty dm σ e))
            if op = "-" then (dm.neg k (dm.convert k x)).toOption.map .int
            else if op = "~" then some (.int (dm.bnot k (dm.convert k x)))
            else some (.int (dm.convert k x))
          | none => none
      | none => none
  | .cast tn e =>
    if ((ltyName σ.stags σ.tds tn).bind fun t => ((qty dm σ e).map Cl.vt).map (fltConv t)) = some true then
      -- a conversion between a floating type and another arithmetic type, of
      -- constants alone (§6.6p6, p8), also to a type that a typedef name
      -- names, which `fcVal` does not know
      match ltyName σ.stags σ.tds tn, fcVal dm e with
      | some t, some c => (if t = .float .longDouble then none else c.conv dm t).map CstV.lcv
      | _, _ => none
    else
    match ltyName σ.stags σ.tds tn, (qty dm σ e).map Cl.vt with
    -- a pointer into no object converted to an integer is its address
    -- (§6.3.2.3p6), as in `offsetof` (§7.19p3)
    | some (.int k), some (.pointer ..) =>
      if let some o := offCast dm σ tn e then some (.int o) else
      match (lcrun ptrs tab σ e).bind (lcconv (qty dm σ e)) with
      | some (.addr a true) => if k ≠ .bool ∧ dm.inRange k (a : Int) then some (.int a) else none
      | _ => none
    | _, _ =>
      match (lcrun ptrs tab σ e).bind (lcconv (qty dm σ e)) with
      | some v =>
        match ltyName σ.stags σ.tds tn with
        | some (.int k) => (lcint v).map fun x => .int (dm.convert k x)
        | some (.pointer _ t) => lcpconv dm σ.tags tab t v
        | _ => some v
      | none => none
  | .index a i =>
    match (qty dm σ a).map Cl.vt, (qty dm σ i).map Cl.vt with
    | some (.pointer _ t), _ =>
      match (lcrun ptrs tab σ a).bind (lcconv (qty dm σ a)),
        ((lcrun ptrs tab σ i).bind (lcconv (qty dm σ i))).bind lcint with
      | some v, some n => lcadd dm σ.tags tab t v n
      | _, _ => none
    | _, some (.pointer _ t) =>
      match (lcrun ptrs tab σ i).bind (lcconv (qty dm σ i)),
        ((lcrun ptrs tab σ a).bind (lcconv (qty dm σ a))).bind lcint with
      | some v, some n => lcadd dm σ.tags tab t v n
      | _, _ => none
    | _, _ => none
  | .binary op a b =>
    let va := (lcrun ptrs tab σ a).bind (lcconv (qty dm σ a))
    let vb := (lcrun ptrs tab σ b).bind (lcconv (qty dm σ b))
    if (fltOf (qty dm σ a)).isSome || (fltOf (qty dm σ b)).isSome then none
    else
    match op with
    | .land =>
      match (qty dm σ a).map Cl.vt, va.bind lcint with
      | some (.pointer ..), _ => none
      | _, none => none
      | _, some x =>
        if x == 0 then some (.int 0)
        else
          match (qty dm σ b).map Cl.vt, vb.bind lcint with
          | some (.pointer ..), _ => none
          | _, none => none
          | _, some y => some (.int (bit (y != 0)))
    | .lor =>
      match (qty dm σ a).map Cl.vt, va.bind lcint with
      | some (.pointer ..), _ => none
      | _, none => none
      | _, some x =>
        if x == 0 then
          match (qty dm σ b).map Cl.vt, vb.bind lcint with
          | some (.pointer ..), _ => none
          | _, none => none
          | _, some y => some (.int (bit (y != 0)))
        else some (.int 1)
    | op =>
      let ta := ((qty dm σ a).map Cl.vt).getD (.int .int)
      let tb := ((qty dm σ b).map Cl.vt).getD (.int .int)
      match ta, tb, cmpOf op with
      | .int _, .pointer _ t, none =>
        match vb, va.bind lcint with
        | some p, some n => lcadd dm σ.tags tab t p n
        | _, _ => none
      | _, _, _ =>
        match va, vb with
        | some x1, some x2 =>
          match ta, tb with
          | .pointer _ t, .int _ =>
            match cmpOf op, lcint x2 with
            | none, some y => if op = .add then lcadd dm σ.tags tab t x1 y else lcadd dm σ.tags tab t x1 (-y)
            | _, _ => none
          | .int _, .pointer .. => none
          | .pointer .., .pointer .. => none
          | _, _ =>
            match lcint x1, lcint x2 with
            | some x, some y =>
              let ka := kindOfCl (qty dm σ a)
              let kb := kindOfCl (qty dm σ b)
              let k := dm.commonKind ka kb
              match arithOf op, cmpOf op with
              | some aop, _ =>
                if aop.isShift then
                  (dm.arith aop (dm.promote ka) (dm.convert (dm.promote ka) x)
                    (dm.convert (dm.promote kb) y)).toOption.map .int
                else (dm.arith aop k (dm.convert k x) (dm.convert k y)).toOption.map .int
              | none, some cop => some (.int (DataModel.cmp cop (dm.convert k x) (dm.convert k y)))
              | none, none => some (.int 0)
            | _, _ => none
        | _, _ => none
  | .cond c a b =>
    let k := dm.commonKind (kindOfCl (qty dm σ a)) (kindOfCl (qty dm σ b))
    if (fltOf (qty dm σ c)).isSome then none
    else
    match (qty dm σ c).map Cl.vt, ((lcrun ptrs tab σ c).bind (lcconv (qty dm σ c))).bind lcint with
    | some (.pointer ..), _ => none
    | _, none => none
    | _, some x =>
      match (qty dm σ (.cond c a b)).map Cl.vt with
      | some (.pointer q t) =>
        if x != 0 then
          lcarm dm σ.tags tab (.pointer q t) (qty dm σ a) ((lcrun ptrs tab σ a).bind (lcconv (qty dm σ a)))
        else
          lcarm dm σ.tags tab (.pointer q t) (qty dm σ b) ((lcrun ptrs tab σ b).bind (lcconv (qty dm σ b)))
      -- the value of a structure or union is no constant (§6.6p7)
      | some (.composite ..) | some (.float _) => none
      | _ =>
        if x != 0 then
          (((lcrun ptrs tab σ a).bind (lcconv (qty dm σ a))).bind lcint).map fun y => .int (dm.convert k y)
        else
          (((lcrun ptrs tab σ b).bind (lcconv (qty dm σ b))).bind lcint).map fun y => .int (dm.convert k y)
  | .member e arrow f =>
    match bfMem dm σ e arrow f with
    | some _ => none
    | none =>
      match (if arrow then (lcrun ptrs tab σ e).bind (lcconv (qty dm σ e)) else lcrun ptrs tab σ e),
        (qty dm σ e).bind (Cl.base arrow) with
      | some r, some (.composite k tag, _) =>
        match σ.member? k tag f with
        | some (o, _) => lcmem dm tab r o
        | none => none
      | _, _ => none
  | .sizeofE e => some (.int (((qty dm σ e).map fun c => szNum dm σ.tags false c.ty).getD 0))
  | .sizeofT tn => some (.int (((ltyName σ.stags σ.tds tn).map (szNum dm σ.tags false)).getD 0))
  | .alignofT tn => some (.int (((ltyName σ.stags σ.tds tn).map (szNum dm σ.tags true)).getD 0))
  | _ => none

/-- The value of a constant expression (`qval`, `lcrun`). -/
def lcval (ptrs : String → Pointer) (tab : String → Option (Nat × Nat)) (σ : PEnv) (e : Ast.Expr) :
    Option LCV :=
  (lcrun dm ptrs tab σ e).bind (lcconv (qty dm σ e))

/-- The value a constant expression gives a scalar of type `t` it
initializes, converted as if by assignment (§6.7.9p11, §6.5.16.1p2,
`linit`); that of an expression built from constants (`trCst`), and one of an
integer type, for one, as it is: the store converts it (§6.3.1.3). Another
gives no `long double` here. -/
def lcinit (ptrs : String → Pointer) (tab : String → Option (Nat × Nat)) (σ : PEnv) (t : CType)
    (e : Ast.Expr) : Option LCV :=
  match trCst dm σ.ecs t e, fcValG dm true σ.ecs e with
  | some c', some c => some (if fltConv t c.ty then c'.lcv else c.lcv)
  | _, _ =>
    if t = .float .longDouble then none
    else lcptr dm σ.tags tab t (qty dm σ e) (lcval dm ptrs tab σ e)

/-- The bytes, and the alignment, of a store of a scalar of type `t`
(`pstore`, §6.2.6.1p2): those of an integer of its kind, of a floating
type, or of a pointer. -/
def lsalign : CType → Nat
  | .int k => dm.sizeOf k
  | .float k => fltSize k
  | _ => dm.sizeofPointer

/-- The offset that the steps `path` lead to (§6.5.2.1p2, §6.5.2.3p3). -/
def lpoff (E : TypeEnv) : List LStep → Nat
  | [] => 0
  | .elem t i :: ps => i * szOf dm E t + lpoff E ps
  | .mem o :: ps => o + lpoff E ps

/-- Whether the scalar of type `t` that the steps `path` lead to from an
object of the size `sz` and the alignment `al` lies in the object, at an
offset its store is aligned at (§6.2.8p1, §6.7.2.1p15): as it does in an
object of a type of the fragment laid out by `sizeAlign`. -/
def lplaced (E : TypeEnv) (sz al : Nat) (t : CType) (path : List LStep) : Bool :=
  scalarTy t && decide (lpoff dm E path + lsalign dm t ≤ sz) && decide (0 < al) &&
    al % lsalign dm t == 0 && lpoff dm E path % lsalign dm t == 0

/-- Whether the leaf `l` lies in an object of the size `sz` and the alignment `al`
(`lplaced`): for a bit-field, of an integer type, each byte that holds it. -/
def lleafIn (E : TypeEnv) (sz al : Nat) (l : LLeaf) : Bool :=
  match l.bf, l.ty with
  | none, t => lplaced dm E sz al t l.path
  | some (bit, w), .int _ => (List.range (bfCount bit w)).all fun i =>
      lplaced dm E sz al (.int .uchar) (l.path ++ [.elem (.int .uchar) (bit / 8 + i)])
  | some _, _ => false

/-- Whether the initializer `i` of the object `o` with static storage
duration, of the size and alignment `own`, where the identifiers denote
objects at the pointers `ptrs` with the sizes and alignments `tab`, is evaluated as `linitS` evaluates it without an undefined
behaviour (§5.1.2p1, §6.7.9p4): each scalar it stores, of the leaves of a
list, of those the list zeroes and of the bytes that hold bit-fields, lies
in the object, aligned (`lplaced`), and each expression has a value
(`lcinit`). -/
def linitC (ptrs : String → Pointer) (tab : String → Option (Nat × Nat))
    (own : Option (Nat × Nat)) (o : LObj) : Ast.Init → Bool
  | .expr e =>
    match own with
    | some (sz, al) => lplaced dm o.σ.tags sz al o.ty [] && (lcinit dm ptrs tab o.σ o.ty e).isSome
    | none => false
  | .list items b =>
    match own, lobj dm o.σ.ecs o.σ.tags o.σ.bits (lok dm o.σ) lfuel o.ty 0 [] (.list items b) with
    | some (sz, al), some ls0 =>
      let ls := lover dm o.σ.tags ls0
      (lruns dm o.σ.tags lfuel o.ty 0 []).all (fun z => lplaced dm o.σ.tags sz al z.2.1 z.2.2) &&
      (lscalars dm o.σ.tags (lpick ls) lfuel o.ty 0 []).all
        (fun z => lplaced dm o.σ.tags sz al z.2.1 z.2.2) &&
      ls.all fun l => l.pk.isSome || (lleafIn dm o.σ.tags sz al l &&
        (l.cv.isSome || (lcinit dm ptrs tab o.σ l.ty l.e).isSome))
    | some _, none => true
    | none, _ => false

/-- The identifier of the object that an expression designates of which
only identifiers are taken (§6.5.1p2, p5). -/
def lampId : Ast.Expr → Option String
  | .ident x => some x
  | .paren e => lampId e
  | _ => none

mutual
/-- Whether the expression or an expression in it satisfies `p`. Those in type
names, which are the sizes of arrays (§6.7.7), do not count: they are
constants without addresses (§6.6p6). -/
def lanyE (p : Ast.Expr → Bool) : Ast.Expr → Bool
  | e@(.ident _) | e@(.const _) | e@(.string _) | e@(.sizeofT _) | e@(.alignofT _) => p e
  | e@(.unary _ a) | e@(.paren a) | e@(.member a _ _) | e@(.postfix _ a) | e@(.prefix _ a)
  | e@(.sizeofE a) | e@(.cast _ a) => p e || lanyE p a
  | e@(.generic c as) => p e || lanyE p c || lanyG p as
  | e@(.index a b) | e@(.binary _ a b) | e@(.assign _ a b) | e@(.comma a b) => p e || lanyE p a || lanyE p b
  | e@(.call f as) => p e || lanyE p f || lanyL p as
  | e@(.trailing _ as) => p e || lanyL p as
  | e@(.compound _ items _) => p e || lanyIs p items
  | e@(.cond c a b) => p e || lanyE p c || lanyE p a || lanyE p b

/-- `lanyE` for one of several expressions. -/
def lanyL (p : Ast.Expr → Bool) : List Ast.Expr → Bool
  | [] => false
  | e :: es => lanyE p e || lanyL p es

/-- `lanyE` for the expressions of generic associations (§6.5.1.1). -/
def lanyG (p : Ast.Expr → Bool) : List Ast.GenericAssoc → Bool
  | [] => false
  | .mk _ e :: as => lanyE p e || lanyG p as

/-- `lanyE` for the expressions of an initializer (§6.7.9). -/
def lanyIn (p : Ast.Expr → Bool) : Ast.Init → Bool
  | .expr e => lanyE p e
  | .list items _ => lanyIs p items

/-- `lanyE` for the expressions of the initializers of a list (§6.7.9). -/
def lanyIs (p : Ast.Expr → Bool) : List Ast.InitItem → Bool
  | [] => false
  | .mk _ i :: items => lanyIn p i || lanyIs p items
end

/-- `lanyE` for the initializers of a declaration (§6.7.9). -/
def lanyD (p : Ast.Expr → Bool) : Ast.Decl → Bool
  | .decl _ ds => ds.any fun d => d.init.any (lanyIn p)
  | .assert .. => false

mutual
/-- `lanyE` for the expressions of a statement (§6.8). -/
def lanyS (p : Ast.Expr → Bool) : Ast.Stmt → Bool
  | .expr e | .return e => e.any (lanyE p)
  | .labeled _ s | .default s => lanyS p s
  | .case e s | .ifThen e s | .switch e s | .while e s | .doWhile s e => lanyE p e || lanyS p s
  | .ifElse e a b => lanyE p e || lanyS p a || lanyS p b
  | .for a b c s => a.any (lanyE p) || b.any (lanyE p) || c.any (lanyE p) || lanyS p s
  | .forDecl d b c s => lanyD p d || b.any (lanyE p) || c.any (lanyE p) || lanyS p s
  | .compound items => lanyI p items
  | .goto _ | .continue | .break => false

/-- `lanyE` for the expressions of block items (§6.8.2). -/
def lanyI (p : Ast.Expr → Bool) : List Ast.BlockItem → Bool
  | [] => false
  | .stmt _ s :: rest => lanyS p s || lanyI p rest
  | .decl _ d :: rest => lanyD p d || lanyI p rest
end

/-- Whether the expression is `&` with the identifier `x` as its operand
(§6.5.3.2p1), which may not be that of an object declared with `register`.
An identifier declared in the body that hides the parameter counts too:
such a program is then not of the fragment. -/
def lampOf (x : String) : Ast.Expr → Bool
  | .unary op e => op == "&" && lampId e == some x
  | _ => false

/-- Whether `main`, if the program defines it, is defined as a hosted
environment requires (§5.1.2.2.1p1): it returns `int`, and has no
parameters or two, of the types `int` and `char **` (`argvParamTy`, the
adjusted type of `char *argv[]`, §6.7.6.3p7). -/
def lmainOk (fs : List (String × LFun)) : Bool :=
  match fs.lookup "main" with
  | some f => f.ret == .int .int && (f.params.isEmpty || f.params.map (·.2) == [.int .int, argvParamTy])
  | none => true

/-- The identifiers in scope in the initializer of `o`, without the
objects with automatic storage duration (`LObj.nm`): no constant
expression designates one (§6.6p9), but as an operand that is not
evaluated. -/
def LObj.consts (o : LObj) : PEnv :=
  { o.σ with ids := fun x =>
      match o.σ.ids x with
      | some (.obj t c p) => if (o.nm x).isSome then some (.obj t c p) else none
      | d => d }

/-- Whether the initializer `i` of the object `o` is evaluated without an
undefined behaviour (`linitC`), where an identifier in it designates the
object with static storage duration it denotes there (`LObj.nm`). -/
def linitN (ptrs : String → Pointer) (tab : String → Option (Nat × Nat)) (o : LObj) (i : Ast.Init) :
    Bool :=
  linitC dm (fun x => ((o.nm x).map ptrs).getD default)
    (fun x => (o.nm x).bind tab) (tab o.name) o i

/-- Whether the function definitions `fs` and the objects `os` with
static storage duration that `lunitA` reads from a translation unit
meet the constraints it does not check: each body as `lbodyOk` says
(§6.8.1, §6.8.6, §6.7p3) and without the address of a parameter declared
with `register` (`lampOf`, §6.5.3.2p1), each initializer of an object a constant
expression (`lconstI`, §6.7.9p4) whose value is defined, as the
initialization of the object at its pointer `ptrs` evaluates it
(`linitN`, §6.6p11, §6.5.6p8, §6.3.2.3p7), and `main` as `lmainOk` says
(§5.1.2.2.1p1). -/
def lunitOk (ptrs : String → Pointer) (r : List (String × LFun) × List LObj) : Bool :=
  r.1.all (fun p => lbodyOk p.2.ret p.2.params p.2.body && p.2.regs.all fun x => !lanyI (lampOf x) p.2.body) &&
    r.2.all (fun o => o.init.all (lconstI dm o.consts)) && lmainOk r.1 &&
    r.2.all (fun o => o.init.all (linitN dm ptrs (ltab dm r.2) o))

/-- The function definitions and the objects with static storage
duration of a translation unit of the fragment (§6.9p1, §6.9.1, §6.9.2),
from the identifiers `σ` at file scope (`lunitA`). The arrays of the character string literals of the unit
(§6.4.5p6) are declared before the declarations of the
unit, as `static const char NAME[] = "…";` (`Ast.strDecls`), so a
literal designates its array in the whole unit, identical literals the
same array (§6.4.5p7). The object of a compound literal in a function
(§6.5.2.5p4, p5), one for each literal, is declared in the innermost
block around the literal, under a name that no identifier is, by which
the literal designates it (`Ast.nameUnit`); reaching that declaration does
nothing (`linitD`), and the literal initializes the object each time it is
evaluated (§6.2.4p6). In a function that mentions it, `__func__` is declared
right after the opening brace, as `static const char __func__[] = "…";`
(§6.4.2.2p1, `Ast.funcUnit`), and before a declaration at file scope that
declares a tag by naming it, as a member that points to a structure type
does, the tag is declared, as by `struct x;` (§6.7.2.3p7, p8,
`Ast.fwdUnit`). All of them make `Ast.unitDecls`. What `lunitA` reads meets the constraints it does not check as it
reads (`lunitOk`: §6.8.1, §6.8.4.2, §6.8.6, §6.7p3, §6.7.9p4,
§5.1.2.2.1p1). -/
def lunit (dm : DataModel) (frame : String → Nat) (ptrs : String → Pointer) (σ : PEnv)
    (tu : Ast.TransUnit) : Option (List (String × LFun) × List LObj) :=
  (lunitA dm frame ptrs σ [] (Ast.unitDecls tu)).bind fun r => if lunitOk dm ptrs r then some r else none

/-- The program of the function definitions `fs`, with the room `room`
for the frames of the calls in progress (§5.2.4.1). -/
def LProg.ofList (fs : List (String × LFun)) (room : Nat) : LProg :=
  { funs := fun g => fs.lookup g, room }

/-- The type of the object the environment provides for the arguments of
`main`, an array of one `char *` (§5.1.2.2.1p2). -/
def argvTy : CType := .array (.pointer {} (.int .char)) 1

/-- The object the environment provides for the arguments of `main`
(§5.1.2.2.1p2): the program is started without arguments, so `argc` is 0
and `argv[argc]` is the only element, a null pointer. It has static
storage duration (§6.2.4p3), is writable, as the implementation's is
(§5.1.2.2.1p2 does not ask it to be), and has no initializer, so its
bytes are all zero, a null pointer (§6.7.9p10). Its name `.argv` is no identifier
(`implName`). -/
def argvObj : LObj :=
  { name := ".argv", ty := argvTy, init := none, σ := { ids := fun _ => none } }

/-- The objects the environment provides for `main` (§5.1.2.2.1p2): the
array `argv` points to, when `main` has parameters; none otherwise. -/
def argvObjs : Option LFun → List LObj
  | some f => if f.params.isEmpty then [] else [argvObj]
  | none => []

/-- A program returns from `main` the value `v`, with the memory `m'`,
when it starts with the memory `m` (§5.1.2.2.1, §5.1.2.2.3): for some
depth of calls, with the calls meaning what a meaning of the calls at
that depth says, a call of `main` returns them, by a `return` statement
or by reaching the `}` that ends it, which returns 0 (`LCall`,
§5.1.2.2.3p1). A `main` without
parameters is called without arguments. A `main` with parameters
(`int argc, char *argv[]`) is called with `argc` 0 and `argv` the
pointer `argv` to the object the environment provides (`argvObj`,
§5.1.2.2.1p2), from the start-up, whose frame takes `P.startFrame` while the
call is in progress (§5.2.4.1). -/
def LProg.Returns (P : LProg) (argv : Pointer) (m : Mem) (v : SV) (m' : Mem) : Prop :=
  ∃ d call f, Justified dm P d call ∧ P.funs "main" = some f ∧
    match f.params with
    | [] => LCall dm P call "main" f [] m (some v) m'
    | _ :: _ => ∃ m1, LCall dm P call "main" f [.int 0, .ptr argv]
        { m with frames := m.frames + P.startFrame } (some v) m1 ∧
      m' = { m1 with frames := m1.frames - P.startFrame }

/-- The memory `m0` before the program starts has the objects `objs` with
static storage duration at the pointers `ptrs`: each is an object of its
own, which lives (§6.2.4p2, p3), may be modified, and whose bytes are all
zero, as an object with static storage duration without an initializer
of the fragment, of an integer or pointer type or an array or structure
of them, is initialized (§6.7.9p10: zero, a null pointer; §6.2.6.1p5 and
the target's representations, in which both are all zero bytes). Each is
aligned for its type and as its declaration asks (`LObj.al`, §6.2.8p1,
§6.7.5p6) and ends below the limit of the memory,
the end of the addresses the platform gives objects (`Mem.fits`). -/
def ZeroObjs (objs : List LObj) (ptrs : String → Pointer) (m0 : Mem) : Prop :=
  (∀ o ∈ objs, ∃ id a sz al, (ptrs o.name).prov = .alloc id ∧ m0.allocs[id]? = some a ∧
    a.base = (ptrs o.name).addr ∧ sizeAlign dm o.σ.tags o.ty = some (sz, al) ∧ a.size = sz ∧
    a.bytes = List.replicate sz (.byte 0 .empty) ∧ a.kind = .object ∧ a.live = true ∧
    a.readOnly = false ∧ (ptrs o.name).addr % max (o.al al) 1 = 0 ∧
    a.base + a.size < m0.limit) ∧
  ∀ o ∈ objs, ∀ o' ∈ objs, (ptrs o.name).prov = (ptrs o'.name).prov → o.name = o'.name

/-- The memory of the platform `pf` before anything is allocated, on a
target whose addresses have `xlen` bits: no allocation (§6.2.4p2), no
call in progress, nothing observed yet (§5.1.2.3p6), and the platform's
placement of objects, its lowest address and the end of the addresses
below its devices (`Platform.limit`), between which objects lie
(§6.2.4p2 leaves where to the implementation). -/
def emptyMem (xlen : Nat) (pf : Platform) : Mem :=
  { allocs := [], limit := pf.limit (2 ^ xlen), place := pf.place, floor := pf.floor, devs := pf.devices }

/-- The objects `objs` with static storage duration allocated in `m`, in
order, each an allocation of its own of the size of its type, aligned for
its type and as its declaration asks (`LObj.al`, §6.2.4p2, p3, §6.2.8,
§6.7.5p6), whose bytes are all zero (§6.7.9p10,
§6.2.6.1p5), where the placement of the platform puts it; `none` when
the memory has no room for one (§5.2.4.1). -/
def allocObjs : List LObj → Mem → Option Mem
  | [], m => some m
  | o :: os, m =>
    match sizeAlign dm o.σ.tags o.ty with
    | some (sz, al) =>
      match m.alloc .object sz (o.al al) false (List.replicate sz (.byte 0 .empty)) with
      | some (m', _) => allocObjs os m'
      | none => none
    | none => none

/-- The functions `fns` allocated in `m`, in order: a function exists
throughout the execution (§6.2.4p2 for objects; §6.3.2.3p8, §6.5.3.2p3:
its designator has an address), which the implementation gives each one
byte of its own, read-only (§6.7.3p6), where the placement of the
platform puts it; `none` when the memory has no room (§5.2.4.1). -/
def allocFuns : List String → Mem → Option Mem
  | [], m => some m
  | f :: fs, m =>
    match m.alloc (.function f) 1 1 true with
    | some (m', _) => allocFuns fs m'
    | none => none

/-- The functions of a program of the function definitions `fs`
(§6.9.1), and, when `main` has parameters, the start-up of the
implementation that calls it with its arguments (§5.1.2.2.1p1, p2),
named `.start`, which is no identifier (§6.4.2.1). -/
def startFuns (fs : List (String × LFun)) : List String :=
  fs.map (·.1) ++
    match fs.lookup "main" with
    | some f => if f.params.isEmpty then [] else [".start"]
    | none => []

/-- **The memory a program starts with** (§5.1.2p1, §5.1.2.2.1), on the
platform `pf` of a target whose addresses have `xlen` bits: from the
memory with nothing in it (`emptyMem`), the objects `objs` with static
storage duration, in order, each an allocation of its own whose bytes
are all zero (`allocObjs`, §6.2.4p3, §6.7.9p10), then the functions
`fns` (`allocFuns`). No call is in progress and nothing has been
observed. It is a function of the program and the platform: no other
memory is one a program starts with. -/
def InitMem (xlen : Nat) (pf : Platform) (objs : List LObj) (fns : List String) (m0 : Mem) :
    Prop :=
  (allocObjs dm objs (emptyMem xlen pf)).bind (allocFuns fns) = some m0

/-- The identifiers in scope for an expression that is computed before the
program starts, at translation (§5.1.2p1, §6.6p2): the operations on floating
types in it use no storage. -/
def PEnv.atStart (σ : PEnv) : PEnv := { σ with fst := fun _ _ => some [] }

/-- The identifiers in scope for the expression `e` of an initializer of an
object of type `t` with static storage duration (§6.7.9p4): one that is built
from constants is computed at translation (`trCst`). Another, an address
constant (§6.6p9), has no operation on a floating type but on such constants
(`lcrun`). -/
def PEnv.trAt (σ : PEnv) (t : CType) (e : Ast.Expr) : PEnv := if (trCst dm σ.ecs t e).isSome then σ.atStart else σ

/-- An initializer `e` of an object of type `t` with static storage duration to
which the semantics gives no value: one of type `long double` that is not built
from the constants of `trCst`. No unit of the fragment has one (`lcinit`). -/
def trNone (σ : PEnv) (t : CType) (e : Ast.Expr) : Bool :=
  decide (t = .float .longDouble) && (trCst dm σ.ecs t e).isNone

/-- The value of the byte at `p`, or 0 if it is indeterminate or a byte of a
pointer. -/
def byteAt (m : Mem) (p : Pointer) : Nat :=
  match m.loadBytes p 1 1 with
  | .ok [.byte v .empty] => v.toNat
  | _ => 0

/-- The first `n` of the bytes that hold the bit-field of `w` bits from bit `bit`
of the member that `path` leads to in the object at `p` get the bits `U`, at
their place, and keep the others (`bfByte`, §6.7.2.1p11, §3.14p2). -/
def lbitS (σ : PEnv) (p : Pointer) (path : List LStep) (bit w U : Nat) : Nat → Mem → Except Err Mem
  | 0, m => .ok m
  | n + 1, m => do
    let m ← lbitS σ p path bit w U n m
    let r1 := lat dm σ p (path ++ [.elem (.int .uchar) (bit / 8 + n)])
    let (q, _, _) ← r1 m
    lstore dm σ m (.int .uchar) r1 fun m => .ok (.int (bfByte bit w n U (byteAt m q.toPtr) : Nat), m, {})

/-- One leaf of an object with static storage duration stored, as `lleaves` stores
it: its expression in the scope `PEnv.trAt`. That of a bit-field gets the bits of
its value, converted to its type (§6.7.2.1p10, §6.3.1.3), in the bytes that hold
it (`lbitS`): as the program does not run yet, the implementation needs no object
of its own for them, as `lleaves` does. -/
def lleafS (σ : PEnv) (p : Pointer) (l : LLeaf) (m : Mem) : Except Err Mem :=
  match l.pk, l.bf, l.ty with
  | none, some (bit, w), .int k => do
    let (v, m, _) ← qnum (lleafRun dm (σ.trAt dm l.ty l.e) (qty dm (σ.trAt dm l.ty l.e) l.e) l
      (lval dm (σ.trAt dm l.ty l.e) l)) m
    lbitS dm σ p l.path bit w ((bfBits w (dm.convert k v.toInt)) * 2 ^ (bit % 8)).toNat (bfCount bit w) m
  | _, _, _ => lleaves dm (σ.trAt dm l.ty l.e) p [l] m

/-- `lleaves` for an object with static storage duration: each expression in
the scope `PEnv.trAt`. -/
def lleavesS (σ : PEnv) (p : Pointer) : List LLeaf → Mem → Except Err Mem
  | [], m => .ok m
  | l :: ls, m => do
    if l.pk.isNone && l.cv.isNone && trNone dm σ l.ty l.e then throw .room
    let m ← lleafS dm σ p l m
    lleavesS σ p ls m

/-- The initialization of the object with static storage duration of type `t`
at `p` with the initializer `i`, before the program starts (§5.1.2p1): as
`linitI`, but that its expressions are constant expressions (§6.7.9p4), computed
at translation (`PEnv.trAt`). -/
def linitS (σ : PEnv) (m : Mem) (t : CType) (p : Pointer) : Ast.Init → Except Err Mem
  | .expr e => if trNone dm σ t e then throw .room else linit dm (σ.trAt dm t e) m t p e
  | .list items b =>
    match lobj dm σ.ecs σ.tags σ.bits (lok dm σ) lfuel t 0 [] (.list items b) with
    | some ls0 => do
      let ls := lover dm σ.tags ls0
      let m ← lzeros dm σ.atStart p (lruns dm σ.tags lfuel t 0 []) m
      let m ← lzeros dm σ.atStart p ((lscalars dm σ.tags (lpick ls) lfuel t 0 []).filter
        fun z => !lcovers dm σ.tags ls z.1 z.2.1) m
      lleavesS dm σ p ls m
    | none => .ok m

/-- The initializations of the objects `objs` with static storage
duration at the pointers `ptrs`, before the program starts (§5.1.2p1):
each object with an initializer is initialized as `linitS` says
(§6.7.9p8, p11, p17, p19); an object without one keeps its zero bytes
(§6.7.9p10). The initializers are constant expressions (§6.7.9p4, which
`lunit` checks: `lconstI`), whose values do not depend on the order. -/
def linitObjs (ptrs : String → Pointer) : List LObj → Mem → Except Err Mem
  | [], m => .ok m
  | o :: os, m => do
    let m ← match o.init with
      | some i => linitS dm o.σ m o.ty (ptrs o.name) i
      | none => .ok m
    linitObjs ptrs os m

/-- The memory `m` with the object at `p` in read-only storage, as an
implementation may place an object defined with a `const`-qualified type
(§6.7.3p6, footnote 132): a store into it fails (`Mem.storeBytes`). -/
def protectAt (p : Pointer) (m : Mem) : Mem :=
  match p.prov with
  | .alloc id => { m with allocs := m.allocs.modify id fun a => { a with readOnly := true } }
  | .empty => m

/-- The memory `m` with the objects `objs` with static storage duration
at the pointers `ptrs` that are defined with a `const`-qualified type in
read-only storage, in order (§6.7.3p6, footnote 132). An attempt to
modify such an object is undefined (§6.7.3p6), and every store of the
fragment (`pstore`, `writeInt`, `lstore`) is a `Mem.storeBytes`, which
fails on read-only storage: so the semantics defines no execution that
modifies one, as the implementation, which places them there once they
are initialized, defines none either. -/
def lprotect (ptrs : String → Pointer) (objs : List LObj) (m : Mem) : Mem :=
  objs.foldl (fun m o => if o.const then protectAt (ptrs o.name) m else m) m

/-- A program whose objects with static storage duration are at the
pointers `ptrs` in the memory `m0` returns from `main` the value `v`,
with the memory `m'` (§5.1.2.2.1, §5.1.2.2.3): its objects are
initialized (§5.1.2p1), the `const` ones are then in read-only storage
(`lprotect`, §6.7.3p6), and `main` returns `v` (`LProg.Returns`), with
the object for the arguments, if any, at `ptrs ".argv"` (`argvObj`,
§5.1.2.2.1p2). -/
def LProg.RunsFrom (P : LProg) (ptrs : String → Pointer) (m0 : Mem) (v : SV) (m' : Mem) : Prop :=
  ∃ m1, linitObjs dm ptrs P.objs m0 = .ok m1 ∧
    P.Returns dm (ptrs ".argv") (lprotect ptrs P.objs m1) v m'

end safecc.Front.Sem
