-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.LStmt
import safecc.Front.Elab.Fp
import safecc.Front.Elab.Basic
import safecc.Front.Sem.TEnv
import safecc.Front.Sem.BitField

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

/-- An object with static storage duration of a translation unit of the
fragment (§6.2.4p3, §6.9.2): its identifier, its type, and its
initializer, with the identifiers in scope there (§6.2.1p7), and whether
it is defined with a `const`-qualified type (§6.7.3p6). -/
structure LObj where
  name : String
  ty : CType
  init : Option Ast.Init
  σ : PEnv
  const : Bool := false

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

/-- The size of the array declarator of a parameter of the fragment
(§6.7.6.2p1): none, or an integer constant expression (§6.6p6, `lsize`)
greater than zero, with the enumeration constants `ec` in scope. -/
def lparamSize (dm : DataModel) (ec : String → Option Int) : Option Ast.Expr → Bool
  | none => true
  | some e => (lsize dm ec e).any (0 < ·)

/-- The type of a parameter declared with the type `tc.1`, `const`-qualified
or not (`tc.2`) (§6.7.6.3p7): an array type (named by a typedef name,
§6.7.8p3), of elements of an integer or pointer type, is adjusted to a
pointer to the element type, whose elements are `const`-qualified if the
array's are (§6.7.3p9), the pointer itself not `const`-qualified;
another type is the type of the parameter, which is not
`const`-qualified. -/
def ladjust : CType × Bool → Option CType
  | (.array e _, c) => if scalarTy e then some (.pointer { const := c } e) else none
  | (t, c) => if c then none else some t

/-- Whether a function may return the type `t`: no array type
(§6.7.6.3p1). -/
def retTy : CType → Bool
  | .array .. => false
  | _ => true

/-- A parameter declaration of a function definition of the fragment
(§6.7.6.3, §6.9.1p5): declaration specifiers that name a type
(`lbase`) and a declarator that is an identifier with pointer
declarators whose qualifiers are `const` (`ptrDecl`), either
* the identifier itself, the parameter of the type `ladjust` gives (not
  `const`-qualified, an array type named by a typedef name adjusted to a
  pointer); or
* an array declarator of the identifier, without qualifiers, of a size
  that is none or an integer constant expression greater than zero
  (`lparamSize`),
  whose elements are of an integer or pointer type: the parameter is
  adjusted to a pointer to the element type, not `const`-qualified
  (§6.7.6.3p7), so `char *argv[]` declares `argv` a `char **`.
Its identifier and type. -/
def lparam (dm : DataModel) (ec : String → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Bool)) :
    Ast.Param → Option (String × CType)
  | .mk specs (.mk ptrs (.ident x)) =>
    match lbaseP st td specs ptrs with
    | some tc0 =>
      if ptrs.all (·.all (· == "const")) then (ladjust (ptrDecl tc0 ptrs)).map fun t => (x, t)
      else none
    | none => none
  | .mk specs (.mk ptrs (.array (.ident x) [] sz)) =>
    match lbaseP st td specs ptrs with
    | some tc0 =>
      let tc := ptrDecl tc0 ptrs
      if ptrs.all (·.all (· == "const")) && scalarTy tc.1 && lparamSize dm ec sz then
        some (x, .pointer { const := tc.2 } tc.1)
      else none
    | none => none
  | _ => none

/-- The names the implementation gives its own functions and objects:
those of its floating helper functions (§7.1.3p1), the function `.start`
that calls `main` with arguments and the object `.argv` for them
(§5.1.2.2.1p2). No identifier is one (§6.4.2.1p1), and no declaration of
the fragment declares one. -/
def implName (x : String) : Bool := x.startsWith Elab.Fp.pre || x == ".start" || x == ".argv"

/-- The parameter type list of a function definition of the fragment:
`void`, for no parameters (§6.7.6.3p10), or declarations of named
parameters (`lparam`). An empty list declares no prototype
(§6.7.6.3p14) and is not of the fragment. -/
def lparams (dm : DataModel) (ec : String → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Bool)) :
    List Ast.Param → Option (List (String × CType))
  | [] => none
  | [.mk [.prim "void"] (.mk [] .none)] => some []
  | ps => ps.mapM (lparam dm ec st td)

/-- Declaration specifiers that are the type specifier `void` alone
(§6.7.2p2). -/
def voidSpecs : List Ast.Spec → Bool
  | [.prim "void"] => true
  | _ => false

/-- The declarator of a function definition of the fragment (§6.9.1p2,
§6.7.6.3): declaration specifiers that name a type (`lbase`), not
`const`-qualified, pointer declarators without qualifiers, of a type that
is not an array type (`retTy`, §6.7.6.3p1), and a function declarator with a parameter type list without `, ...`; or the
specifier `void` (`voidSpecs`) and no pointer declarator, for a function
that returns `void` (§6.9.1p3). The identifier, the return type and the
parameters. -/
def lfunDecl (dm : DataModel) (ec : String → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Bool)) (specs : List Ast.Spec) :
    Ast.Declarator → Option (String × CType × List (String × CType))
  | .mk ptrs (.func (.ident x) params false) =>
    match lbaseP st td specs ptrs with
    | some (t0, false) =>
      if ptrs.all (·.isEmpty) && retTy (ptrDecl (t0, false) ptrs).1 then
        (lparams dm ec st td params).map fun ps => (x, (ptrDecl (t0, false) ptrs).1, ps)
      else none
    | some (_, true) => none
    | none =>
      if voidSpecs specs && ptrs.isEmpty then (lparams dm ec st td params).map fun ps => (x, .void, ps)
      else none
  | _ => none

/-- The size of the array declarator of a parameter of a function
declarator that is not part of a definition (§6.7.6.2p1): none, or an
integer constant (`litSize`, §6.4.4.1) greater than zero. -/
def protoSize : Option Ast.Expr → Bool
  | none => true
  | some e => (litSize e).any (0 < ·)

/-- The type of a parameter declaration of a function declarator that is
not part of a definition (§6.7.6.3): declaration specifiers that name a
type (`lbase`) and a declarator, abstract or not, of pointer declarators
whose qualifiers are `const` (`ptrDecl`), either
* the identifier, or none, itself, the parameter of the type `ladjust`
  gives; or
* an array declarator of the identifier, or of none, without
  qualifiers, of a size that is none or an integer constant greater than
  zero (`protoSize`), whose elements are of an integer or pointer type:
  the parameter is adjusted to a pointer to the element type, not
  `const`-qualified (§6.7.6.3p7), so `int []` declares an `int *`.
The identifier, if any, has function prototype scope (§6.2.1p4) and does
not matter. -/
def lprotoParam (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Bool)) :
    Ast.Param → Option CType
  | .mk specs (.mk ptrs d) =>
    match d, lbaseP st td specs ptrs with
    | .ident _, some tc0 | .none, some tc0 =>
      if ptrs.all (·.all (· == "const")) then ladjust (ptrDecl tc0 ptrs) else none
    | .array (.ident _) [] sz, some tc0 | .array .none [] sz, some tc0 =>
      let tc := ptrDecl tc0 ptrs
      if ptrs.all (·.all (· == "const")) && scalarTy tc.1 && protoSize sz then
        some (.pointer { const := tc.2 } tc.1)
      else none
    | _, _ => none

/-- The identifier of a parameter declaration, if it has one (§6.7.6.3p6,
§6.7.7). -/
def paramIdent : Ast.Param → Option String
  | .mk _ (.mk _ (.ident x)) => some x
  | _ => none

/-- The parameter type list of a function declaration of the fragment:
`void`, for no parameters (§6.7.6.3p10), or parameter declarations
(`lprotoParam`). An empty list declares no prototype (§6.7.6.3p14) and is
not of the fragment. The types of the parameters. -/
def lprotoParams (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Bool)) :
    List Ast.Param → Option (List CType)
  | [] => none
  | [.mk [.prim "void"] (.mk [] .none)] => some []
  | ps => ps.mapM (lprotoParam st td)

/-- The declarator of a declaration of a function of the fragment that
is not a definition (§6.7.6.3, §6.9.1): as `lfunDecl`, but the
parameters may be unnamed (`lprotoParams`); those that are named have
distinct identifiers (§6.7p3). The identifier, the return type and the
parameter types. -/
def lprotoDecl (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Bool))
    (specs : List Ast.Spec) :
    Ast.Declarator → Option (String × CType × List CType)
  | .mk ptrs (.func (.ident x) params false) =>
    match lbaseP st td specs ptrs with
    | some (t0, false) =>
      if ptrs.all (·.isEmpty) && retTy (ptrDecl (t0, false) ptrs).1 &&
          decide (params.filterMap paramIdent).Nodup then
        (lprotoParams st td params).map fun ts => (x, (ptrDecl (t0, false) ptrs).1, ts)
      else none
    | some (_, true) => none
    | none =>
      if voidSpecs specs && ptrs.isEmpty && decide (params.filterMap paramIdent).Nodup then
        (lprotoParams st td params).map fun ts => (x, .void, ts)
      else none
  | _ => none

/-- Whether `σ` declares `x` as the function `x` of the return type `ret`
and the parameter types `tys`: a declaration of `x` of that type is a
declaration of the same function, of the same type (§6.2.2p5, §6.2.7p2,
§6.7p4). -/
def ldeclared (σ : PEnv) (x : String) (ret : CType) (tys : List CType) : Bool :=
  match σ.ids x with
  | some (.fn y r ts) => decide (y = x ∧ r = ret ∧ ts = tys)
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

/-- The identifiers in the body of `f`: those in scope where it is
defined, and each parameter, which denotes the object at its pointer of
`ps` (§6.2.1p4, §6.9.1p9); `return` converts to the return type, and the
calls mean what `call` says. -/
def LFun.env (f : LFun) (call : String → List SV → Mem → Except Err (Option SV × Mem))
    (ps : List Pointer) : PEnv :=
  (f.params.zip ps).foldl (fun σ (xt, p) => σ.bind xt.1 (.obj xt.2 false p))
    { f.σ with ret := f.ret, call := call }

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
        LRun dm (f.env call ps) m2 (.compound f.body) none (.jump (.ret (some (f.ret, w))) m3)) ∨
      v = none ∧ f.ret = .void ∧
        LRun dm (f.env call ps) m2 (.compound f.body) none (.jump (.ret none) m3) ∨
      (if g = "main" then f.ret = .int .int ∧ v = some (.int 0) else v = none) ∧
        LRun dm (f.env call ps) m2 (.compound f.body) none (.ok .normal m3)) ∧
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

/-- The function definitions of the fragment (§6.9.1), in the scope of
the identifiers `σ`, the function among them (§6.2.1p4): the function
returns a scalar type or `void` (§6.9.1p3); it has at most eight parameters, of
distinct identifiers (§6.7p3), which may be used in expressions, of
scalar object types of the fragment whose sizes fit in `ptrdiff_t`
(`ldeclOk`, §6.9.1p9); and the block items of the body are of the
fragment with the parameters in scope, as objects (§6.2.1p4, §6.9.1p9),
and with the return type to which `return` converts (§6.8.6.4p3); the
body is a block, in which no tag is declared yet (`PEnv.enter`,
§6.2.1p4). -/
def lfunOk (dm : DataModel) (σ : PEnv) (ret : CType) (params : List (String × CType))
    (body : List Ast.BlockItem) : Bool :=
  (scalarTy ret || ret == .void) && decide (params.length ≤ 8) && decide (params.map (·.1)).Nodup &&
    params.all (fun xt => scalarTy xt.2 && ldeclOk dm σ xt.1 xt.2) &&
    litemsOk dm (params.foldl (fun σ xt => σ.bind xt.1 (.obj xt.2 false default))
      { σ with ret := ret, here := [] }) body

/-- The declaration of a function that is not a definition, of the
fragment (`lprotoDecl`, §6.7.6.3): one declarator, without an
initializer. -/
def lprotoOf (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Bool)) : Ast.Decl →
    Option (String × CType × List CType)
  | .decl specs [⟨d, none⟩] => lprotoDecl st td specs d
  | _ => none

/-- An initializer of an object with static storage duration of the
fragment of the type `t`: not an expression of structure or union type,
which is no constant expression (§6.6p7, §6.7.9p4). -/
def lstaticOk (t : CType) : Ast.Init → Bool
  | .expr _ => match t with
    | .composite .. => false
    | _ => true
  | .list .. => true

/-- A member declaration of the fragment (§6.7.2.1p1, p9): an ordinary
member `x` of type `t`, `const`-qualified or not (§6.7.3); a
bit-field of the declared type `k` and the width `w`, with a name or
without (§6.7.2.1p4, p12); or an anonymous structure or union of the
type `t` (§6.7.2.1p13), whose members are members of the type that
contains it. -/
inductive LMem where
  | plain (x : String) (t : CType) (c : Bool)
  | bits (x : Option String) (k : IntKind) (w : Nat)
  | anon (t : CType)

/-- The name a member declaration declares, if any. -/
def LMem.name? : LMem → Option String
  | .plain x .. => some x
  | .bits x .. => x
  | .anon _ => none

/-- The names of the members a member declaration gives the type
(§6.7.2.1p13), with the identifiers in scope `σ`: its name, if any, or
those of the members of an anonymous structure or union
(`PEnv.srcNames`). -/
def LMem.names (σ : PEnv) : LMem → List String
  | .plain x .. => [x]
  | .bits x .. => x.toList
  | .anon t => σ.srcNames Elab.fuel t

/-- The ordinary members of the member declarations `ms`: name, type and
whether `const`-qualified. -/
def plainsOf (ms : List LMem) : List (String × CType × Bool) :=
  ms.filterMap fun
    | .plain x t c => some (x, t, c)
    | _ => none

/-- A member declaration of the fragment at file scope (§6.7.2.1p1),
with the tags in scope `st` (`lmember`, and bit-fields): declaration specifiers that name a type (`lbase`) and one
member declarator. Without a width (§6.7.2.1p9), an identifier with
pointer declarators whose qualifiers are `const` and array declarators
(`ldirect`), as in a declaration of the fragment (`ldecl`): its
identifier, its type, and whether it is `const`-qualified (§6.7.3).
With a width, an integer constant (§6.7.2.1p4, `litSize`), a bit-field
of an integer type that is not `const`-qualified, with an identifier
or without (§6.7.2.1p12). Without a declarator, an anonymous structure
or union (§6.7.2.1p13): `lfields` reads the definition of a structure or
union type without a tag (`ldefine`) and then the member declaration as
with the type the name `tagOf none` names, which no tag of the source
is (§6.4.2.1p1). -/
def lfield (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Bool)) :
    Ast.StructDecl → Option LMem
  | .field specs [.mk (.mk ptrs dd) none] =>
    match lbase st td specs with
    | some tc0 =>
      if ptrs.all (·.all (· == "const")) then
        let tc := ptrDecl tc0 ptrs
        (ldirect litSize tc.1 dd).map fun (x, t) => .plain x t tc.2
      else none
    | none => none
  | .field specs [.mk (.mk [] dd) (some we)] =>
    match lbase st td specs, litSize we with
    | some (.int k, false), some w =>
      if 0 ≤ w then
        match dd with
        | .ident x => some (.bits (some x) k w.toNat)
        | .none => some (.bits none k w.toNat)
        | _ => none
      else none
    | _, _ => none
  | .field [.suRef u y] [] =>
    if y = Elab.anonTag then
      match lbase st td [.suRef u y] with
      | some (.composite k c, false) => some (.anon (.composite k c))
      | _ => none
    else none
  | _ => none

/-- How far the layout of a structure or union has come
(§6.7.2.1p11, p15–p17; the psABI's): the members of the core type so
far (`ms`), the offset after them (`cur`), the next bit of the
bit-fields from the start of the structure (`bitpos`), the offset of
the run of bit-fields in progress (`start`), the number of runs and
other members of the implementation so far (`runs`), the named
bit-fields (`bfs`), and the least alignment of the type. -/
structure LPack where
  ms : List Member := []
  cur : Nat := 0
  bitpos : Nat := 0
  start : Option Nat := none
  runs : Nat := 0
  bfs : List Elab.BitField := []
  align : Nat := 1

/-- The run of bit-fields in progress ends (before an ordinary member,
§6.7.2.1p11): its bytes, from its offset to the byte of its last bit,
are a member of the core type, an array of `unsigned char`, which no
member of the source is called (`isRunMember`). -/
def LPack.close (p : LPack) : LPack :=
  match p.start with
  | some st =>
    if (p.bitpos + 7) / 8 - st = 0 then p
    else { p with ms := p.ms ++ [{ name := s!".bf{p.runs}", ty := .array (.int .uchar) ((p.bitpos + 7) / 8 - st) }],
                  cur := st + ((p.bitpos + 7) / 8 - st), runs := p.runs + 1 }
  | none => p

/-- The members of the core type at the end of the layout: the run of
bit-fields in progress is the last, if it has bytes. -/
def LPack.final (p : LPack) : List Member :=
  match p.start with
  | some st =>
    if (p.bitpos + 7) / 8 - st > 0 then
      p.ms ++ [{ name := s!".bf{p.runs}", ty := .array (.int .uchar) ((p.bitpos + 7) / 8 - st) }]
    else p.ms
  | none => p.ms

/-- **The layout of the members `ms` of a structure (`u` false) or union
(`u` true)** (§6.7.2.1p11, p15–p17; implementation-defined, the
psABI's, RISC-V ELF psABI, "Bit-fields"), with the types `E`. An
ordinary member of a structure is at the next offset its type's
alignment allows, after the bit-fields before it; that of a union at
offset 0. The bit-fields of a structure that follow each other are
allocated from the least significant bit of the first byte after the
members before them on, each inside a unit of its declared type
aligned as that type (a unit of the size of the type, at an offset
that is a multiple of it): a bit-field that would cross the end of a
unit starts the next one; a bit-field of width 0 ends the unit
(§6.7.2.1p12). The structure is aligned as the declared types of its
named bit-fields (`align`). A union of the fragment has no bit-fields.
An anonymous structure or union (§6.7.2.1p13) is laid out as an
ordinary member, which the implementation names `.i`, after the number
`i` of the members before it (`Elab.isAnonMember`). -/
def lpack (dm : DataModel) (E : TypeEnv) (u : Bool) : LPack → List LMem → Option LPack
  | p, [] => some p
  | p, .plain x t _ :: ms =>
    match sizeAlign dm E t with
    | some (sz, al) =>
      lpack dm E u { p.close with
        ms := p.close.ms ++ [{ name := x, ty := t }]
        cur := (if u then 0 else alignUp p.close.cur al) + sz
        start := none } ms
    | none => none
  | p, .anon t :: ms =>
    match sizeAlign dm E t with
    | some (sz, al) =>
      lpack dm E u { p.close with
        ms := p.close.ms ++ [{ name := s!".{p.ms.length}", ty := t }]
        cur := (if u then 0 else alignUp p.close.cur al) + sz
        start := none } ms
    | none => none
  | p, .bits x k w :: ms =>
    if u then none else
    let st := p.start.getD p.cur
    let bp := if p.start.isNone then 8 * p.cur else p.bitpos
    let unit := 8 * dm.sizeOf k
    if w = 0 then lpack dm E u { p with start := some st, bitpos := alignUp bp unit } ms
    else
      let bp := if bp / unit ≠ (bp + w - 1) / unit then alignUp bp unit else bp
      let p' : LPack := match x with
        | some y =>
          { p with bfs := p.bfs ++ [{ name := y, run := s!".bf{p.runs}", bit := bp - 8 * st,
                                      width := w, kind := k }],
                   align := max p.align (dm.sizeOf k) }
        | none => p
      lpack dm E u { p' with start := some st, bitpos := bp + w } ms

/-- A member declaration of the fragment with the types `E`: an
ordinary member of a complete object type of the fragment
(§6.7.2.1p3); a bit-field of type `_Bool`, `int` or `unsigned int`
(§6.7.2.1p5, `bfType`) whose width is at most that of its type, and
positive if it has a name (§6.7.2.1p4); an anonymous structure or
union of a complete type (§6.7.2.1p13). No name is one of the
implementation, which begin with `.` (`isRunMember`, `isAnonMember`). -/
def lmemOk (dm : DataModel) (E : TypeEnv) : LMem → Bool
  | .plain x t _ => objTy E t && !Elab.isRunMember x && !x.startsWith "."
  | .bits x k w =>
    bfType k && decide (w ≤ (if k = .bool then 1 else dm.width k)) &&
      x.all fun y => decide (0 < w) && !Elab.isRunMember y && !y.startsWith "."
  | .anon t =>
    match t with
    | .composite .. => objTy E t
    | _ => false

/-- The names of the tags `σ` with the name `y` declaring the structure
or union type of the kind `k` and the core tag `c` (§6.2.1p7, §6.7.2.3p6):
a tag, or `tagOf none`, is in scope from the specifier that declares it
on, in its own member list too, whose type is not complete before the
end of that list (§6.7.2.1p8). -/
def PEnv.openTag (σ : PEnv) (y : String) (k : CompositeKind) (c : String) : PEnv :=
  { σ with stags := fun z => if z = y then some (k, c) else σ.stags z }

/-- The identifiers in scope `σ` after the definition at file scope of
the structure or union type of the kind `k` and the core tag `c`, which
the name `y` now names (its tag, or `tagOf none` for a type without a
tag), with the members `ms` (§6.7.2.1, §6.7.2.3p6), or `none` if the
definition is not of the fragment. The members are of the fragment
(`lmemOk`) and have distinct names (§6.7.2.1p1, §6.2.3p1), those of
its anonymous structures and unions among them (§6.7.2.1p13,
`LMem.names`). The type is
complete (§6.7.2.1p8), with the layout the implementation defines
(`lpack`; `TypeEnv.define`: the offsets of the members, the size and the
alignment, §6.7.2.1p11, p15–p17, §6.2.5p25; the psABI's), which needs a
core tag no type has yet (§6.7.2.3p1): its bit-fields are in the
members of the core type that hold their runs (`bits`). A member declared
`const` is `const`-qualified (§6.7.3). The core tag is not one the
implementation gives its own types (`implTag`). -/
def PEnv.defCore (dm : DataModel) (σ : PEnv) (k : CompositeKind) (y c : String)
    (ms : List LMem) : Option PEnv :=
  if !implTag c && ms.all (lmemOk dm σ.tags) && decide (ms.flatMap (LMem.names σ)).Nodup then
    match lpack dm σ.tags (k == .union) {} ms with
    | some p =>
      (TypeEnv.define dm σ.tags { kind := k, tag := c, members := p.final, align := p.align }).map
        fun E => { σ with
          tags := E
          stags := fun z => if z = y then some (k, c) else σ.stags z
          cq := fun k' tg f =>
            if k' = k ∧ tg = c then (((plainsOf ms).lookup f).map (·.2)).getD false
            else σ.cq k' tg f
          bits := if p.bfs.isEmpty then σ.bits else ((k, c), p.bfs) :: σ.bits }
    | none => none
  else none

mutual
/-- **The definition at file scope of a structure or union type**
(§6.7.2.1, §6.7.2.3p6), a union if `u`, with the tag `tag`, if any, and
the member declarations `members`: the identifiers in scope `σ` after
it, or `none` if it is not of the fragment. With a tag, no declaration
before it declares the tag (§6.7.2.3p1, p4), here or in a member list
that encloses it, and the tag has no `.`, as no identifier has
(§6.4.2.1p1): the tag declares a new type (§6.7.2.3p6), whose core tag
is the tag, unique at file scope. Without a tag the type is a new one
too (§6.7.2.3p6), whose core tag is unique (`Elab.blockTag` of the
number of the types declared before it without a tag or in a block),
and which the name `tagOf none` names, which no tag of the source is
(§6.4.2.1p1). The name is in scope from the specifier on
(`PEnv.openTag`, §6.2.1p7), for a type that is not complete before the
end of the member list (§6.7.2.1p8), so that no member of the fragment
can have it (§6.7.2.1p3, `lmemOk`). The member declarations come first
(`lfields`), and may define types themselves, whose names are then in
scope (§6.2.1p4: the scope of a member list is the scope that encloses
the specifier); then the type is complete (`PEnv.defCore`). -/
def ldefine (dm : DataModel) (σ : PEnv) (u : Bool) :
    Option String → List Ast.StructDecl → Option PEnv
  | some x, members =>
    if (σ.stags x).isNone && !x.toList.contains '.' then
      match lfields dm (σ.openTag x (if u then .union else .struct) x) members with
      | some (σ', ms) => σ'.defCore dm (if u then .union else .struct) x x ms
      | none => none
    else none
  | none, members =>
    match lfields dm ({ σ with ntag := σ.ntag + 1 }.openTag Elab.anonTag
        (if u then .union else .struct) (Elab.blockTag Elab.anonTag σ.ntag)) members with
    | some (σ', ms) =>
      σ'.defCore dm (if u then .union else .struct) Elab.anonTag (Elab.blockTag Elab.anonTag σ.ntag) ms
    | none => none

/-- The member declarations `members` of a structure or union type at
file scope, one after the other, with the identifiers in scope `σ`: each
a member declaration of the fragment (`lfield`, with the typedef names
in scope, §6.7.8p3), of a member of an
object type of the fragment with the types in scope there (`lmemOk`,
§6.7.2.1p3); or one that defines a structure or union type (`ldefine`),
whose name is in scope after it (§6.2.1p4, p7) and which then declares
the member as with that name (§6.7.2.3p9). The identifiers in scope
after them, and their members. -/
def lfields (dm : DataModel) (σ : PEnv) :
    List Ast.StructDecl → Option (PEnv × List LMem)
  | [] => some (σ, [])
  | .field specs ds :: rest =>
    match (match specs with
      | [.su u tag ms] =>
        (ldefine dm σ u tag ms).map fun σ1 => (σ1, Ast.StructDecl.field [.suRef u (tagOf tag)] ds)
      | _ => some (σ, .field specs ds)) with
    | some (σ1, d) =>
      match lfield σ1.stags σ1.tds d with
      | some m =>
        if lmemOk dm σ1.tags m then (lfields dm σ1 rest).map fun r => (r.1, m :: r.2)
        else none
      | none => none
    | none => none
  | .assert .. :: _ => none
end

/-- A declaration of the fragment at file scope that defines a structure
or union type (`ldefine`), with the identifiers in scope `σ`: with a tag
and without a declarator, or with the declarator of an object of the
type (§6.7.2.3p6), which is then declared as with the type the tag, or
`tagOf none`, now names (`ldecl`). A declaration without a declarator
that defines a type without a tag declares nothing, which a declaration
must (§6.7p2). The identifiers in scope after the definition, and the
object, if any. -/
def ltagDecl (dm : DataModel) (σ : PEnv) :
    Ast.Decl → Option (PEnv × Option (String × CType × Bool × Option Ast.Init))
  | .decl [.su u tag members] ds =>
    match ldefine dm σ u tag members, ds with
    | some σ1, [] => if tag.isSome then some (σ1, none) else none
    | some σ1, _ =>
      (ldecl dm σ1.ecs σ1.stags (fun _ => none) (.decl [.suRef u (tagOf tag)] ds)).map fun r => (σ1, some r)
    | none, _ => none
  | _ => none

/-- Whether `σ` declares `x` as a typedef name for the type `t`,
`const`-qualified or not (`c`): a typedef name may be declared again as
the same type (§6.7p3), which changes nothing. -/
def ltdefAgain (σ : PEnv) (x : String) (t : CType) (c : Bool) : Bool :=
  match σ.ids x with
  | some (.tdef t' c') => decide (t' = t ∧ c' = c)
  | _ => false

/-- A typedef declaration at file scope whose specifiers define a
structure or union type (§6.7.8, §6.7.2.1, §6.7.2.3p6): the storage-class
specifier `typedef` first (§6.7.1p5), then the definition of the type
(`ldefine`), with a tag or without, and one declarator, which declares a
typedef name as with the type the tag, or `tagOf none`, now names
(`ltdef`, §6.7.2.3p9). The identifiers in scope after the definition, and
the typedef name, the type it names and whether that type is
`const`-qualified. -/
def ltagTdef (dm : DataModel) (σ : PEnv) : Ast.Decl → Option (PEnv × String × CType × Bool)
  | .decl [.storage "typedef", .su u tag members] [d] =>
    match ldefine dm σ u tag members with
    | some σ1 => (ltdef dm σ1 (.decl [.storage "typedef", .suRef u (tagOf tag)] [d])).map fun r => (σ1, r)
    | none => none
  | _ => none

/-- A declaration with the storage-class specifier `extern` first
(§6.7.1), as the declaration without it. -/
def lextern : Ast.Decl → Option Ast.Decl
  | .decl (.storage "extern" :: specs) ds => some (.decl specs ds)
  | _ => none

/-- A declaration of an object of the fragment at file scope, with the
identifiers in scope `st`: a declaration of the fragment (`ldecl`); or
one with `extern` first and no initializer (§6.7.1, §6.9.2p1, p2), which
is then no definition. Its identifier, type, whether it is
`const`-qualified, its initializer, and whether it is declared with
`extern`. -/
def lfileDecl (ec : String → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Bool)) (dcl : Ast.Decl) :
    Option (String × CType × Bool × Option Ast.Init × Bool) :=
  match ldecl dm ec st td dcl with
  | some (x, t, c, init) => some (x, t, c, init, false)
  | none =>
    match lextern dcl with
    | some d =>
      match ldecl dm ec st td d with
      | some (x, t, c, none) => some (x, t, c, none, true)
      | _ => none
    | none => none

/-- Whether a type is an array of unknown size (§6.7.6.2p4), an
incomplete type (§6.2.5p22), which the fragment writes `.array t 0`. -/
def lincomplete : CType → Bool
  | .array _ 0 => true
  | _ => false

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

/-- The object of the first declaration of the identifier `x` at file
scope (§6.9.2), with the identifiers in scope `σ` and the objects `os`
declared before it, each with whether it is defined so far: an object of
the declared type `t`, `const`-qualified if `c` (§6.7.3), with the
initializer `init`, declared with `extern` if `ext`. It has static
storage duration (§6.2.4p3) and external linkage (§6.2.2p5), is at
`ptrs x`, and is in scope in its initializer (§6.2.1p7), with the
declared type, which `linitIOk` and `lstaticOk` say is of the fragment.
An array of unknown size is completed by its initializer (`ldim`,
§6.7.9p22), or, without one, at the end of the unit (`lfill`,
§6.9.2p2). The declaration is a definition unless it is declared with
`extern` (§6.9.2p1, p2). The identifiers in scope after it and the
objects. -/
def lnewObj (ptrs : String → Pointer) (σ : PEnv) (os : List (LObj × Bool)) (x : String)
    (t : CType) (c : Bool) (init : Option Ast.Init) (ext : Bool) :
    Option (PEnv × List (LObj × Bool)) :=
  let T := ldim dm (σ.ecsIn x) σ.tags t init
  let σ' := σ.bind x (.obj t c (ptrs x))
  if ldeclOk dm σ x (if init.isSome then T else lfill T) && init.all (linitIOk dm σ' T) &&
      init.all (lstaticOk T) && !implName x then
    some (σ.bind x (.obj T c (ptrs x)),
      os ++ [({ name := x, ty := T, init := init, σ := σ', const := c }, !ext)])
  else none

/-- The object `p` after a declaration of the identifier `x` at file
scope that declares it again (§6.2.2p2): of the composite type `C`
(§6.2.7p3), with the initializer `init` if it has one, in the scope `σ'`
of the declaration if so, or if the object has no initializer yet;
defined if it was, or if the declaration is a definition, not declared
with `extern` (§6.9.2p1, p2). Any other object is as it was. -/
def lupd (x : String) (C : CType) (init : Option Ast.Init) (σ' : PEnv) (ext : Bool)
    (p : LObj × Bool) : LObj × Bool :=
  if p.1.name = x then
    let o := p.1
    ({ o with ty := C, init := init.or o.init,
              σ := if init.isNone && o.init.isSome then o.σ else σ' }, p.2 || !ext)
  else p

/-- A declaration at file scope of the identifier `x` that an earlier
declaration declares as the object of the type `T0`, `const`-qualified
if `c0`, with the identifiers in scope `σ` and the objects `os` (§6.2.2p2,
§6.9.2): of the declared type `t`, `const`-qualified if `c`, with the
initializer `init`, declared with `extern` if `ext`. It declares the
same object (external linkage, §6.2.2p4, p5), with the same
qualification and a compatible type (§6.7p4, §6.7.3p10, `lcompat`), the
declared type completed by the initializer (§6.7.9p22); the identifier
has the composite type after it (§6.2.7p4, `lcomposite`), and in its
initializer, if any, where it is in scope (§6.2.1p7), the composite of
the type before and the declared type. At most one declaration of an
object has an initializer (§6.9p5); the object is of the fragment once
complete (`lfill`, §6.9.2p2). -/
def lredecl (ptrs : String → Pointer) (σ : PEnv) (os : List (LObj × Bool)) (x : String)
    (T0 : CType) (c0 : Bool) (t : CType) (c : Bool) (init : Option Ast.Init) (ext : Bool) :
    Option (PEnv × List (LObj × Bool)) :=
  let T := ldim dm (σ.ecsIn x) σ.tags t init
  let C := lcomposite T0 T
  let σ' := σ.bind x (.obj (lcomposite T0 t) c (ptrs x))
  if c0 == c && lcompat T0 T && ldeclOk dm σ x (if init.isSome then T else lfill C) &&
      init.all (linitIOk dm σ' T) && init.all (lstaticOk T) &&
      !(init.isSome && os.any fun p => p.1.name == x && p.1.init.isSome) then
    some (σ.bind x (.obj C c (ptrs x)), os.map (lupd x C init σ' ext))
  else none

/-- A declaration of an object at file scope of the identifier `x`, with
the identifiers in scope `σ` and the objects `os` declared before it: the
first declaration of `x` (`lnewObj`), or another declaration of the
object `x` denotes (`lredecl`, §6.2.2p2, §6.9.2). An identifier that
denotes a function is not declared as an object (§6.7p3). -/
def lobjDecl (ptrs : String → Pointer) (σ : PEnv) (os : List (LObj × Bool)) (x : String)
    (t : CType) (c : Bool) (init : Option Ast.Init) (ext : Bool) :
    Option (PEnv × List (LObj × Bool)) :=
  match σ.ids x with
  | none => lnewObj dm ptrs σ os x t c init ext
  | some (.obj T0 c0 _) => lredecl dm ptrs σ os x T0 c0 t c init ext
  | some _ => none

/-- The objects of a translation unit at its end (§6.9.2p2): each is
defined, by a declaration with an initializer or a tentative
definition, and an array of unknown size has one element (`lfill`). -/
def lfinish (os : List (LObj × Bool)) : Option (List LObj) :=
  if os.all (·.2) then some (os.map fun p => { p.1 with ty := lfill p.1.ty }) else none

/-- The function definitions and the objects with static storage
duration of a translation unit of the fragment (§6.9p1, §6.9.1, §6.9.2),
from the identifiers `σ` at file scope and the objects `os` declared
before, each with whether it is defined so far. Each external
declaration is one of:
* the definition of a function with a prototype (`lfunDecl`, `lfunOk`),
  in the scope of the declarations before it and of itself (§6.2.1p4,
  §6.9.1p11), whose identifier has no declaration before it or is
  declared as the same function of the same type (`ldeclared`: external
  linkage, §6.2.2p5, and compatible types, §6.2.7p2; the composite type
  is that type, §6.2.7p3), and which is the only definition of the
  function (§6.9p3, p5); the structure and union types its body
  declares (`tagsS`) are types of the unit, but their tags are not in
  scope after it (§6.2.1p4);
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
* the definition of a structure or union type (`ltagDecl`, §6.7.2.1,
  §6.7.2.3p6), with a tag or without, in scope for the declarations
  after it (§6.2.1p4), and not before it (§6.2.1p7: a function defined
  before it does not see it), without a declarator (with a tag) or with
  the declarator of an object of the type, which is then as a
  declaration of an object above;
* a declaration of enumeration constants (`lenumDecl`, §6.7.2.2), none
  of whose identifiers is declared before it (§6.7p3), in scope for the
  declarations after it (§6.2.1p4, p7);
* a typedef declaration (`ltdef`, §6.7.8), whose identifier is not
  declared before it or is a typedef name for the same type
  (`ltdefAgain`, §6.7p3), a typedef name for the declarations after it
  (§6.2.1p4, p7, §6.7.8p3);
* a typedef declaration whose specifiers define a structure or union
  type (`ltagTdef`), which is then as the definition of the type above
  followed by a typedef declaration of the type.
No function or object the unit declares has a name of the
implementation (`implName`).
Each function `x` is the function `x` of `PDen.fn`, whose frame takes
`frame x` (§5.2.4.1). At the end of the unit each object is defined
(§6.9.2p2, `lfinish`): an object only declared with `extern` is not of
the fragment. The function definitions, in order, and the objects, in
the order of their first declarations, each with its composite type, its
initializer, if any (§6.9.2p2: one definition of the object, with the
composite type and the initializer, or as if with `{ 0 }`). -/
def lunitA (dm : DataModel) (frame : String → Nat) (ptrs : String → Pointer) :
    PEnv → List (LObj × Bool) → Ast.TransUnit → Option (List (String × LFun) × List LObj)
  | _, os, [] => (lfinish os).map fun os' => ([], os')
  | σ, os, .decl _ dcl :: rest =>
    match lprotoOf σ.stags σ.tds dcl with
    | some (x, ret, tys) =>
      if (σ.ids x).isNone then
        (lunitA dm frame ptrs (σ.bind x (.fn x ret tys)) os rest).bind fun r =>
          match r.1.lookup x with
          | some f => if f.ret = ret ∧ f.params.map (·.2) = tys then some r else none
          | none => none
      else if ldeclared σ x ret tys then lunitA dm frame ptrs σ os rest
      else none
    | none =>
      match lfileDecl dm σ.ecs σ.stags σ.tds dcl with
      | some (x, t, c, init, ext) =>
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
            if (lenumDeclIds dcl).all (fun y => (σ.ids y).isNone) then
              lunitA dm frame ptrs σ1 os rest
            else none
          | none =>
            match ltdef dm σ dcl with
            | some (x, t, c) =>
              if (σ.ids x).isNone || ltdefAgain σ x t c then
                lunitA dm frame ptrs (σ.bind x (.tdef t c)) os rest
              else none
            | none =>
              match ltagTdef dm σ dcl with
              | some (σ1, x, t, c) =>
                if (σ1.ids x).isNone then lunitA dm frame ptrs (σ1.bind x (.tdef t c)) os rest
                else none
              | none => none
  | σ, os, .fn _ specs d [] body :: rest =>
    match lfunDecl dm σ.ecs σ.stags σ.tds specs d with
    | some (x, ret, params) =>
      let σ' := σ.bind x (.fn x ret (params.map (·.2)))
      if ((σ.ids x).isNone || ldeclared σ x ret (params.map (·.2))) && lfunOk dm σ' ret params body
        && !implName x
      then
        (lunitA dm frame ptrs (tagsS dm σ' (.compound body)) os rest).bind fun r =>
          if x ∈ r.1.map (·.1) then none
          else some ((x, { σ := σ', ret, params, body, frame := frame x }) :: r.1, r.2)
      else none
    | none => none
  | _, _, _ => none

/-- The identifiers `σ` with the implementation's own object at `p`
(`scratchId`, `Elab.scratchVar`): an `unsigned long long` with static
storage duration (§6.2.4p3), in scope in the whole translation unit. Its
name is no identifier (§6.4.2.1), so no declaration of the program
declares it and no expression of the program designates it. -/
def withScratch (σ : PEnv) (p : Pointer) : PEnv :=
  σ.bind scratchId (.obj (.int .ullong) false p)

/-- The implementation's own object at `p` (`withScratch`): where the
implementation keeps the value an assignment stores in a bit-field
(`qbfStore`). It has no initializer, so its bytes are zero when the
program starts (§6.7.9p10); what it holds is not observable
(§5.1.2.3p6). -/
def scratchObj (p : Pointer) : LObj :=
  { name := scratchId, ty := .int .ullong, init := none,
    σ := withScratch { ids := fun _ => none } p }

/-- The function definitions and the objects with static storage
duration of a translation unit of the fragment (§6.9p1, §6.9.1, §6.9.2),
from the identifiers `σ` at file scope (`lunitA`): the implementation's
own object (`scratchObj`, at `ptrs scratchId`) is declared before the
declarations of the unit, and is the first of its objects. It fits in
the data model (`ldeclOk`), as an object of each type of the fragment
does. -/
def lunit (dm : DataModel) (frame : String → Nat) (ptrs : String → Pointer) (σ : PEnv)
    (tu : Ast.TransUnit) : Option (List (String × LFun) × List LObj) :=
  if ldeclOk dm (scratchObj (ptrs scratchId)).σ scratchId (.int .ullong) then
    lunitA dm frame ptrs (withScratch σ (ptrs scratchId)) [(scratchObj (ptrs scratchId), true)] tu
  else none

/-- The program of the function definitions `fs`, with the room `room`
for the frames of the calls in progress (§5.2.4.1). -/
def LProg.ofList (fs : List (String × LFun)) (room : Nat) : LProg :=
  { funs := fun g => fs.lookup g, room }

/-- The type of the second parameter of `main` when it has parameters,
`char **` (§5.1.2.2.1p1: `char *argv[]`, adjusted by §6.7.6.3p7). -/
def argvParamTy : CType := .pointer {} (.pointer {} (.int .char))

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
the target's representations, in which both are all zero bytes). -/
def ZeroObjs (objs : List LObj) (ptrs : String → Pointer) (m0 : Mem) : Prop :=
  (∀ o ∈ objs, ∃ id a sz al, (ptrs o.name).prov = .alloc id ∧ m0.allocs[id]? = some a ∧
    a.base = (ptrs o.name).addr ∧ sizeAlign dm o.σ.tags o.ty = some (sz, al) ∧ a.size = sz ∧
    a.bytes = List.replicate sz (.byte 0 .empty) ∧ a.kind = .object ∧ a.live = true ∧
    a.readOnly = false) ∧
  ∀ o ∈ objs, ∀ o' ∈ objs, (ptrs o.name).prov = (ptrs o'.name).prov → o.name = o'.name

/-- The initializations of the objects `objs` with static storage
duration at the pointers `ptrs`, before the program starts (§5.1.2p1):
each object with an initializer is initialized as `linitI` says
(§6.7.9p8, p11, p17, p19); an object without one keeps its zero bytes
(§6.7.9p10). The initializers are constant expressions (§6.7.9p4), whose
values do not depend on the order. -/
def linitObjs (ptrs : String → Pointer) : List LObj → Mem → Except Err Mem
  | [], m => .ok m
  | o :: os, m => do
    let m ← match o.init with
      | some i => linitI dm o.σ m o.ty (ptrs o.name) i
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
