-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.PStmt
import safecc.Front.Elab.Basic
import safecc.Front.Sem.TEnv

/-!
# `switch`, labels, `goto` and `return`

The statements of `safecc.Front.Sem.PStmt` with `switch` statements
(§6.8.4.2), the `case` and `default` labels of their bodies, ordinary
labels (§6.8.1), `goto` (§6.8.6.1) and `return` (§6.8.6.4), over the
expressions of `safecc.Front.Sem.PEff`.

A `switch` jumps into its body (§6.8.4.2p4): to the statement after the
`case` label whose constant, converted to the promoted type of the
controlling expression, is its value, or else to the statement after the
`default` label, or else past the body (§6.8.4.2p5). The `case` and
`default` labels of a `switch` are those of its body that are not in
the body of a `switch` inside it (§6.8.4.2p3). So the semantics
(`LExec`) relates a memory, a statement and where its execution starts
(`none` at its beginning, `some t` at the label `t` inside it) to how
the execution ends. A jump into a loop body starts the body there, and
the loop goes on as usual after it (§6.8.5p4); a jump into a `for`
skips its first clause. `break` ends the `switch` (§6.8.6.3p2).

A `goto` jumps to the statement with its label (§6.8.6.1p2). It ends the
execution of the statements around it, as `break` does, up to the
smallest one that contains the label; that statement runs again from
the label (`LRun`, `LCatch`). `return` ends the execution of every
statement around it (§6.8.6.4p2): how a statement's execution ends
(`LRes`) is a jump out of it.

The constant expression of a `case` label is here an integer constant
or a character constant (§6.6p6, §6.4.4.1, §6.4.4.4).

A block declares objects (§6.8.2, §6.7): their lifetimes start as the
block is entered, from its beginning or by a jump to a label in it, and
end as its execution ends (§6.2.4p2, p6). So the block allocates them
first (`lalloc`) and they die when it ends (`lkill`). The identifier a
declaration declares is in scope from the declaration on (§6.2.1p4, p7):
the semantics relates the identifiers in scope too, `σ`, and a
declaration binds its identifier to its object for the block items after
it, whether its execution reaches the declaration or jumps past it. An
object declared without an initializer is indeterminate each time its
declaration is reached (§6.2.4p6, `lundef`); one with an initializer is
initialized there instead, as by simple assignment (§6.7.9p11, `linit`).
-/

namespace safecc.Front.Sem

open safecc.C

/-- A label a `switch` jumps to: the `case` label of the value `v`, for
a controlling expression of the promoted type `k`, or `default`. -/
inductive Tgt where
  | case (k : IntKind) (v : Int)
  | dflt
  /-- The ordinary label `l`, which a `goto` jumps to. -/
  | named (l : String)
  deriving DecidableEq

/-- A jump out of a statement: a `return` statement (§6.8.6.4p2), with
the value it returns and its type, the return type of the function, if
it has an expression; or a `goto` statement with its label (§6.8.6.1p2). -/
inductive Jump where
  | ret (v : Option (CType × SV))
  | goto (l : String)

/-- How the execution of a statement of the fragment ends: completed,
with the memory then (`SRes`); by a jump out of it, with the memory then;
with an undefined behaviour of the core semantics; with unsequenced
accesses (§6.5p2); or because the objects of a block do not fit in the
address space, a limit of the implementation (§5.2.4.1). -/
inductive LRes where
  | ok (o : Out) (m : Mem)
  | jump (j : Jump) (m : Mem)
  | ub (u : UB)
  | unseq
  | oom

/-- The end of an execution an expression's failure gives. -/
def lofErr : Err → LRes
  | .ub u => .ub u
  | .unseq => .unseq

/-- Whether an execution ended without completing: by a jump, or by a
failure. The statements around it end with it too. -/
def LRes.failed : LRes → Bool
  | .ok .. => false
  | _ => true

/-- Whether an execution ended with a failure. -/
def LRes.bad : LRes → Bool
  | .ub _ | .unseq | .oom => true
  | _ => false

variable (dm : DataModel) (σ : PEnv)

/-- The identifiers `σ` with `x` declared as `d`, which hides a
declaration of `x` in an enclosing scope (§6.2.1p4). -/
def PEnv.bind (σ : PEnv) (x : String) (d : PDen) : PEnv :=
  { σ with ids := fun y => if y = x then some d else σ.ids y }

/-- The identifiers `σ` after the enumerators `items` of an enumeration
(§6.7.2.2), where an enumerator without a value has the value `next`, or
`none` if they are not of the fragment. Each enumerator declares its
identifier an enumeration constant (§6.4.4.3p2, §6.7.2.2p3), in scope
just after the enumerator (§6.2.1p7), with the value of its integer
constant expression (`iceVal`, §6.6p6) or, without one, that of the
enumerator before it plus 1, or 0 for the first (§6.7.2.2p3); the value
is representable as an `int` (§6.7.2.2p2). -/
def lenumerators (dm : DataModel) (σ : PEnv) : List Ast.Enumerator → Int → Option PEnv
  | [], _ => some σ
  | .mk x v :: rest, next =>
    match (match v with
      | some e => (iceVal dm σ e).map (·.2)
      | none => some next) with
    | some w => if dm.inRange .int w then lenumerators dm (σ.bind x (.enumC w)) rest (w + 1) else none
    | none => none

/-- No identifier in scope and no tag (§6.2.1). -/
def PEnv.noIds : PEnv := { ids := fun _ => none }

/-- The enumeration constants in scope (§6.4.4.3, §6.7.2.2p3), with their
values: of the identifiers in scope, all that an integer constant
expression may use (§6.6p6). -/
def PEnv.ecs (σ : PEnv) : String → Option Int := fun x => enumOf (σ.ids x)

/-- The identifiers in scope that are the enumeration constants `ec`, and
no tag (§6.4.4.3): where the integer constant expressions of `case`
labels, of the sizes of arrays and of array designators are taken
(§6.6p6), with the enumeration constants in scope there. -/
def PEnv.ofEcs (ec : String → Option Int) : PEnv := { ids := fun x => (ec x).map .enumC }

/-- The value of an integer constant expression of the fragment (§6.6p6,
`iceVal`), with the enumeration constants `ec` in scope: integer,
character and enumeration constants (§6.4.4.1p5, §6.4.4.4p10,
§6.4.4.3p2), the operators of the fragment on them and casts of them to
integer types. It is the constant of a `case` label (§6.8.4.2p3), an
array designator (§6.7.9p6) and, but for an integer constant, which
needs no evaluation, the size of an array (§6.7.6.2p1, `lsize`). -/
def caseVal (ec : String → Option Int) (e : Ast.Expr) : Option Int :=
  (iceVal dm (PEnv.ofEcs ec) e).map (·.2)

/-- Whether `case e:` is the label `t`: its constant, converted to the
promoted type of the controlling expression, is the value (§6.8.4.2p5),
with the enumeration constants `ec` in scope. -/
def hitCase (ec : String → Option Int) (e : Ast.Expr) : Tgt → Bool
  | .case k v => (caseVal dm ec e).any fun w => dm.convert k w == v
  | _ => false

/-- The identifier a declarator declares (§6.7.6p2). -/
def ddName : Ast.DirectDecl → Option String
  | .ident x => some x
  | .paren (.mk _ d) => ddName d
  | .array d _ _ | .func d _ _ => ddName d
  | .none => none

/-- The identifiers the declarators `ds` declare (§6.7.6p2). -/
def declNames (ds : List Ast.InitDeclarator) : List String :=
  ds.filterMap fun d => match d.d with | .mk _ dd => ddName dd

/-- The enumeration constants in scope after declaration specifiers, with
`ec` in scope before them (§6.2.1p7): those of an enumeration
(`lenumerators`, §6.7.2.2p3) are added. -/
def ecSpecs (ec : String → Option Int) : List Ast.Spec → String → Option Int
  | [.enum _ items _] =>
    match lenumerators dm (PEnv.ofEcs ec) items 0 with
    | some σ1 => σ1.ecs
    | none => ec
  | _ => ec

/-- The enumeration constants in scope after the declaration `d`, with
`ec` in scope before it (§6.2.1p4, p7): those its specifiers declare
(`ecSpecs`, §6.7.2.2p3) are added; an identifier a declarator declares
hides an enumeration constant (§6.2.1p4). -/
def ecAfter (ec : String → Option Int) : Ast.Decl → String → Option Int
  | .decl specs ds => fun y => if y ∈ declNames ds then none else ecSpecs dm ec specs y
  | .assert .. => ec

mutual
/-- Whether the label `t` is in `s`, with the enumeration constants `ec`
in scope; a `case` or `default` label, outside the body of a `switch` in
`s` (§6.8.4.2p3). -/
def hasL (ec : String → Option Int) (t : Tgt) : Ast.Stmt → Bool
  | .labeled l b => t == .named l || hasL ec t b
  | .case e b => hitCase dm ec e t || hasL ec t b
  | .default b => t == .dflt || hasL ec t b
  | .compound items => hasLI ec t items
  | .ifThen _ b | .while _ b | .doWhile b _ | .for _ _ _ b => hasL ec t b
  | .forDecl d _ _ b => hasL (ecAfter dm ec d) t b
  | .ifElse _ a b => hasL ec t a || hasL ec t b
  | .switch _ b => match t with
    | .named _ => hasL ec t b
    | _ => false
  | _ => false

/-- Whether the label `t` is in the block items; a declaration declares
the identifiers of the items after it (`ecAfter`, §6.2.1p4). -/
def hasLI (ec : String → Option Int) (t : Tgt) : List Ast.BlockItem → Bool
  | [] => false
  | .stmt _ s :: rest => hasL ec t s || hasLI ec t rest
  | .decl _ d :: rest => hasLI (ecAfter dm ec d) t rest
end

mutual
/-- Whether an ordinary label is in `s` does not depend on the
enumeration constants in scope (§6.8.1). -/
theorem hasL_named (ec ec' : String → Option Int) (l : String) :
    ∀ s : Ast.Stmt, hasL dm ec (.named l) s = hasL dm ec' (.named l) s
  | .labeled _ b | .default b | .ifThen _ b | .while _ b | .doWhile b _ | .for _ _ _ b
  | .switch _ b => by simp only [hasL, hasL_named ec ec' l b]
  | .case e b => by simp only [hasL, hitCase, hasL_named ec ec' l b]
  | .forDecl d _ _ b => by simp only [hasL, hasL_named (ecAfter dm ec d) (ecAfter dm ec' d) l b]
  | .ifElse _ a b => by simp only [hasL, hasL_named ec ec' l a, hasL_named ec ec' l b]
  | .compound items => by simp only [hasL, hasLI_named ec ec' l items]
  | .expr _ | .goto _ | .continue | .break | .return _ => by simp only [hasL]

theorem hasLI_named (ec ec' : String → Option Int) (l : String) :
    ∀ items : List Ast.BlockItem, hasLI dm ec (.named l) items = hasLI dm ec' (.named l) items
  | [] => rfl
  | .stmt _ s :: rest => by simp only [hasLI, hasL_named ec ec' l s, hasLI_named ec ec' l rest]
  | .decl _ d :: rest => by simp only [hasLI, hasLI_named (ecAfter dm ec d) (ecAfter dm ec' d) l rest]
end

/-- The promoted type of the controlling expression of a `switch`, which
has integer type (§6.8.4.2p1, p5, §6.3.1.1p2). -/
def swKind (c : Ast.Expr) : Option IntKind :=
  match qty dm σ c with
  | some cl => match cl.vt with
    | .int k => some (dm.promote k)
    | _ => none
  | none => none

/-- The value a `return` statement returns, converted as if by
assignment to the return type `rt` (§6.8.6.4p3, §6.5.16.1p2): to an
integer of the integer type of `rt` (§6.3.1.3), or to a pointer if `rt`
is a pointer type; a structure or union of the return type is the bytes
of its object (§6.2.6.1p4), unchanged. So the result is always a value
of a scalar, structure or union return type. -/
def retConv (rt : CType) (v : SV) : SV :=
  match rt, v with
  | .int k, v => .int (dm.convert k v.toInt)
  | .pointer .., v => .ptr v.toPtr
  | .composite .., .agg bs => .agg bs
  | .composite .., _ => .agg []
  | _, v => v

/-- Whether the expression of a `return` statement is of the fragment:
of integer type, in a function that returns an integer type; of the
return type, a structure or union type; a pointer that may be assigned
to an object of the pointer return type, of that type or, where one of
the two points to `void`, of another (`ptrAsg`); or a null pointer
constant in a function that returns a pointer (§6.8.6.4p1, p3,
§6.5.16.1p1, §6.3.2.3p3). A pointer return type points to `void` or to
an object type of the types in scope (§6.2.5p1, §6.7.2.3p4), or to a
function type of the fragment (`fnTy`), which the
declarations of the fragment always give. -/
def retOk (e : Ast.Expr) : Bool :=
  match qty dm σ e with
  | some cl =>
    match σ.ret, cl.vt with
    | .int _, .int _ => true
    | .pointer q u, .pointer .. =>
      ptrAsg σ.ret cl.vt false && (u == .void || objTy σ.tags u || q == {} && fnTy σ.tags u)
    | .composite .., .composite .. => σ.ret == cl.vt
    | .pointer .., .int _ => nullConst dm σ e
    | _, _ => false
  | none => false

/-- What an identifier denotes, but where its object is. -/
def PDen.erase : PDen → PDen
  | .obj t c _ => .obj t c default
  | d => d

/-- The identifiers `σ`, but where their objects are: what the types of
expressions depend on. -/
def PEnv.erase (σ : PEnv) : PEnv := { σ with ids := fun y => (σ.ids y).map PDen.erase }

@[simp] theorem PEnv.erase_ecs (σ : PEnv) : σ.erase.ecs = σ.ecs := by
  funext y
  simp only [PEnv.ecs, PEnv.erase]
  rcases σ.ids y with _ | (_ | _ | _ | _) <;> rfl

@[simp] theorem PEnv.erase_tds (σ : PEnv) : σ.erase.tds = σ.tds := by
  funext y
  simp only [PEnv.tds, PEnv.erase]
  rcases σ.ids y with _ | (_ | _ | _ | _) <;> rfl

/-- The scalar types of the fragment: integer and pointer types
(§6.2.5p21). -/
def scalarTy : CType → Bool
  | .int _ | .pointer .. => true
  | _ => false

/-- The initializer of a scalar without the braces it may be enclosed in
(§6.7.9p11): `{ i }` is `i`. -/
def unbrace : Ast.Init → Ast.Init
  | .list [.mk [] i] _ => i
  | i => i

/-- The string literal an expression is, perhaps in parentheses
(§6.5.1p5, §6.4.5): the kind of its elements and their values. -/
def lstr : Ast.Expr → Option (IntKind × List Nat)
  | .string (.str k vs) => some (k, vs)
  | .paren e => lstr e
  | _ => none

/-- The initializer of an object of type `t` without the braces of a
scalar (`unbrace`): the braces of the initializer of an array are those
of its list (§6.7.9p16), and those of the initializer of a structure or
union those of the list of its members (§6.7.9p13, p16). A string
literal that initializes an array may be in braces or not (§6.7.9p14):
here it is. -/
def unbraceAt (t : CType) (i : Ast.Init) : Ast.Init :=
  match t with
  | .array .. =>
    match i with
    | .expr x => if (lstr x).isSome then .list [.mk [] (.expr x)] false else i
    | _ => i
  | .composite .. => i
  | _ => unbrace i

/-- The expressions of an initializer list without designators whose
elements are expressions, each of which may be enclosed in braces
(§6.7.9p11, p17). -/
def listExprs : List Ast.InitItem → Option (List Ast.Expr)
  | [] => some []
  | .mk [] i :: rest =>
    match unbrace i with
    | .expr e => (listExprs rest).map (e :: ·)
    | _ => none
  | _ => none

/-- The identifier a direct declarator of the fragment declares, and its
type, from the type `t` its pointer declarators give: array declarators
whose size `sz` takes, an integer constant expression (§6.6p6), is
greater than zero, without qualifiers, from the outside in (§6.7.6.2p1,
p3, §6.7.6p3). The array
declarator of the identifier itself may have no size: its type is then
an array of unknown size, `.array t 0`, an incomplete type (§6.7.6.2p4),
which an initializer completes (`ldim`, §6.7.9p22). The element type of
an array is complete (§6.7.6.2p1): no other array declarator may lack
the size. -/
def ldirect (sz : Ast.Expr → Option Int) : CType → Ast.DirectDecl → Option (String × CType)
  | t, .ident x => some (x, t)
  | t, .array (.ident x) [] none => some (x, .array t 0)
  | t, .array d [] (some e) =>
    match sz e with
    | some v => if 0 < v then ldirect sz (.array t v.toNat) d else none
    | none => none
  | _, _ => none

/-- The size of an array declarator that is an integer constant
(§6.4.4.1, §6.7.6.2p1), the sizes of the members of a structure or a
union of the fragment (`lmember`). -/
def litSize : Ast.Expr → Option Int
  | .const (.int v _) => some v
  | _ => none

/-- The size of an array declarator of a declaration of the fragment
(§6.7.6.2p1): an integer constant (`litSize`), or the value of an
integer constant expression (§6.6p6, `caseVal`). -/
def lsize (ec : String → Option Int) (e : Ast.Expr) : Option Int := (litSize e).or (caseVal dm ec e)

/-- The type of a parameter declared with the type `tc.1`, `const`-qualified
or not (`tc.2`) (§6.7.6.3p7), without its own qualifier, which is not part
of the type of the function (§6.7.6.3p15; `lqual`): an array type (named by a typedef name,
§6.7.8p3), of elements of an integer or pointer type, is adjusted to a
pointer to the element type, whose elements are `const`-qualified if the
array's are (§6.7.3p9), the pointer itself not `const`-qualified; a
function type (named by a typedef name) is adjusted to a pointer to the
function type (§6.7.6.3p8);
another type is the type of the parameter. -/
def ladjust : CType × Bool → Option CType
  | (.array e _, c) => if scalarTy e then some (.pointer { const := c } e) else none
  | (.function r ps v, c) => if c then none else some (.pointer {} (.function r ps v))
  | (t, _) => some t

/-- Whether a parameter declared with the type `tc.1`, `const`-qualified if
`tc.2`, is `const`-qualified (§6.7.3p6): the pointer to which an array type
is adjusted is not, as the qualifier is that of the elements (§6.7.3p9,
§6.7.6.3p7), nor that to which a function type is. -/
def lqual : CType × Bool → Bool
  | (.array .., _) | (.function .., _) => false
  | (_, c) => c

/-- Whether a function may return the type `t`: no array or function type
(§6.7.6.3p1). -/
def retTy : CType → Bool
  | .array .. | .function .. => false
  | _ => true

/-- Declaration specifiers that are the type specifier `void` alone
(§6.7.2p2). -/
def voidSpecs : List Ast.Spec → Bool
  | [.prim "void"] => true
  | _ => false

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
is not a definition (§6.7.6.3, §6.9.1): as `lfunDecl`, with the
unqualified version of the type the specifiers and the pointer declarators
give for the return type (§6.7.6.3p5), but the
parameters may be unnamed (`lprotoParams`); those that are named have
distinct identifiers (§6.7p3). The identifier, the return type and the
parameter types. -/
def lprotoDecl (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Bool))
    (specs : List Ast.Spec) :
    Ast.Declarator → Option (String × CType × List CType)
  | .mk ptrs (.func (.ident x) params false) =>
    match lbaseP st td specs ptrs with
    | some tc0 =>
      if ptrs.all (·.all (· == "const")) && retTy (ptrDecl tc0 ptrs).1 &&
          decide (params.filterMap paramIdent).Nodup then
        (lprotoParams st td params).map fun ts => (x, (ptrDecl tc0 ptrs).1, ts)
      else none
    | none =>
      if voidSpecs specs && ptrs.isEmpty && decide (params.filterMap paramIdent).Nodup then
        (lprotoParams st td params).map fun ts => (x, .void, ts)
      else none
  | _ => none

/-- The function type that the declaration specifiers `specs`, the pointer
declarators `ptrs` and the parameter type list `pps` of a function
declarator give (§6.7.6.3p5), as those of a function declaration of the
fragment do (`lprotoDecl`, in which the identifier does not matter). -/
def lfnTy (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Bool))
    (specs : List Ast.Spec) (ptrs : List (List String)) (pps : List Ast.Param) : Option CType :=
  (lprotoDecl st td specs (.mk ptrs (.func (.ident "") pps false))).map fun r =>
    .function r.2.1 r.2.2 false

/-- The declaration specifiers `specs`, which name a type, and a declarator
of a declaration of the fragment (§6.7.6), either
* an identifier with pointer declarators whose qualifiers are `const`
  (`ptrDecl`, §6.7.6.1p1) and array declarators (`ldirect`, §6.7.6.2p3),
  whose sizes `sz` gives, of the type of the specifiers (`lbaseP`); or
* such a declarator with at least one pointer declarator, in parentheses
  (§6.7.6p6) and followed by the parameter type list of a function with a
  prototype, `T (*x)(params)` or `T (*x[n])(params)`: of the function type
  `lfnTy` (§6.7.6.3p5), so a pointer to such a function, an array of them,
  or a pointer to such a pointer.
Its identifier, its type, and whether that type is `const`-qualified. -/
def ldeclr (sz : Ast.Expr → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Bool)) (specs : List Ast.Spec) :
    Ast.Declarator → Option (String × CType × Bool)
  | .mk ptrs (.func (.paren (.mk (q :: qs) dd)) pps false) =>
    match lfnTy st td specs ptrs pps with
    | some ft =>
      if (q :: qs).all (·.all (· == "const")) then
        let tc := ptrDecl (ft, false) (q :: qs)
        (ldirect sz tc.1 dd).map fun (x, t) => (x, t, tc.2)
      else none
    | none => none
  | .mk ptrs dd =>
    match lbaseP st td specs ptrs with
    | some tc0 =>
      -- not a declarator of a function, whose type a typedef name names
      if ptrs.all (·.all (· == "const")) && !(ptrs.isEmpty && funTy tc0.1) then
        let tc := ptrDecl tc0 ptrs
        (ldirect sz tc.1 dd).map fun (x, t) => (x, t, tc.2)
      else none
    | none => none

/-- The declaration specifiers `specs` and a declarator of a typedef
declaration of the fragment (§6.7.8): a declarator of a declaration of an
object (`ldeclr`), or that of a function with a prototype, `T x(params)`,
which gives a function type (`lfnTy`, §6.7.6.3p5). The identifier, the type
it names, and whether that type is `const`-qualified. -/
def ltdeclr (sz : Ast.Expr → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Bool)) (specs : List Ast.Spec) :
    Ast.Declarator → Option (String × CType × Bool)
  | .mk ptrs (.func (.ident x) pps false) =>
    (lfnTy st td specs ptrs pps).map fun t => (x, t, false)
  | d => ldeclr sz st td specs d

/-- A declaration of the fragment (§6.7): declaration specifiers that
name a type and one declarator (`ldeclr`, with the tags in scope `st` and
the typedef names `td`), an identifier with pointer and array
declarators, or a pointer to a function, whose array sizes are integer
constant expressions (`lsize`), with the enumeration constants `ec` in
scope (§6.6p6).
Its identifier, type,
whether it is `const`-qualified, and its initializer, without the braces
the initializer of a scalar may be enclosed in (§6.7.9p11, `unbrace`). -/
def ldecl (ec : String → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Bool)) :
    Ast.Decl → Option (String × CType × Bool × Option Ast.Init)
  | .decl specs [⟨d, init⟩] =>
    (ldeclr (lsize dm ec) st td specs d).map fun (x, t, c) => (x, t, c, init.map (unbraceAt t))
  | _ => none

/-- A member declaration of the fragment (§6.7.2.1p1), with the tags in
scope `st`: declaration specifiers that name a type and one
member declarator without a width (§6.7.2.1p9), as in a declaration of the
fragment (`ldeclr`), with array sizes that are integer constants
(`litSize`). Its
identifier, its type, and whether it is `const`-qualified (§6.7.3). -/
def lmember (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Bool)) :
    Ast.StructDecl → Option (String × CType × Bool)
  | .field specs [.mk d none] => ldeclr litSize st td specs d
  | _ => none

/-- The declaration specifiers `specs` and a member declarator of a member
declaration of the fragment (§6.7.2.1p1): as in a declaration of the
fragment (`ldeclr`), so that a member may be a pointer to a function; or
of the real floating type the specifiers name (`lmbase`), an identifier
with pointer declarators whose qualifiers are `const` and array
declarators (`ldirect`, whose sizes `sz` gives). Its identifier, its type, and whether it is
`const`-qualified (§6.7.3). -/
def lmdeclr (sz : Ast.Expr → Option Int) (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Bool))
    (specs : List Ast.Spec) (d : Ast.Declarator) : Option (String × CType × Bool) :=
  match ldeclr sz st td specs d with
  | some r => some r
  | none =>
    match lmbase st td specs, d with
    | some tc0, .mk ptrs dd =>
      if ptrs.all (·.all (· == "const")) then
        let tc := ptrDecl tc0 ptrs
        (ldirect sz tc.1 dd).map fun (x, t) => (x, t, tc.2)
      else none
    | none, _ => none

/-- The identifiers `σ` after the structure or union type of the kind `k`
and the core tag `c` is completed with the members `ms` (§6.7.2.1p8),
or `none` if the definition is not of the fragment: the type gets the
layout the implementation defines (`TypeEnv.define`: the offsets of the
members, the size and the alignment, §6.7.2.1p15–p17, §6.2.5p25; the
psABI's), which needs members (§6.7.2.1p8) of distinct names
(§6.7.2.1p1, §6.2.3p1), none a name of the implementation, which begin
with `.` (`isRunMember`, `isAnonMember`), of object types of the
fragment, which are complete (§6.7.2.1p3), and a type not complete yet, whose core tag is not one the
implementation gives its own types (`implTag`). A member declared
`const` is `const`-qualified (§6.7.3). -/
def PEnv.defineTag (dm : DataModel) (σ : PEnv) (k : CompositeKind) (c : String)
    (ms : List (String × CType × Bool)) : Option PEnv :=
  if !implTag c && ms.all (fun m => objTy σ.tags m.2.1 && !Elab.isRunMember m.1 &&
      !m.1.startsWith ".") then
    (TypeEnv.define dm σ.tags
      { kind := k, tag := c, members := ms.map fun m => { name := m.1, ty := m.2.1 } }).map
      fun E => { σ with
        tags := E
        cq := fun k' tg f =>
          if k' = k ∧ tg = c then ((ms.lookup f).map (·.2)).getD false else σ.cq k' tg f }
  else none

/-- The identifiers `σ` in a block after `struct x` or `union x` (`k`) is
declared there (§6.7.2.3p7): if the tag is declared in the block, it
declares what it did (§6.7.2.3p4); else it now declares a new type, not
complete yet, which hides a type of the tag in an enclosing scope
(§6.2.1p4), and whose core tag is unique (`Elab.blockTag`). -/
def PEnv.fwdTag (σ : PEnv) (k : CompositeKind) (x : String) : PEnv :=
  if x ∈ σ.here then σ
  else { σ with
    stags := fun y => if y = x then some (k, Elab.blockTag x σ.ntag) else σ.stags y
    ntag := σ.ntag + 1
    here := x :: σ.here }

/-- The identifiers `σ` in a block after the name `x` declares there a
new structure or union type of the kind `k`, not complete yet
(§6.7.2.3p6, p7), which hides a type of the name in an enclosing scope
(§6.2.1p4), and whose core tag is unique (`Elab.blockTag`). -/
def PEnv.freshTag (σ : PEnv) (k : CompositeKind) (x : String) : PEnv :=
  { σ with
    stags := fun y => if y = x then some (k, Elab.blockTag x σ.ntag) else σ.stags y
    ntag := σ.ntag + 1
    here := x :: σ.here }

/-- The identifiers `σ` after an enumeration specifier with the tag `o`,
if any, and an enumerator list (§6.7.2.2, §6.7.2.3p6): the tag now
declares the enumerated type in the current scope, and hides a tag of
an enclosing scope (§6.2.1p4); no structure or union type is in scope by
it any more. The enumerated type is `int` (§6.7.2.2p4, `lbase`): the
semantics do not keep the tags of the enumerations, whose uses
(§6.7.2.3p2, p3) are the elaborator's to check. -/
def PEnv.enumTag (σ : PEnv) : Option String → PEnv
  | none => σ
  | some x => { σ with
      stags := fun y => if y = x then none else σ.stags y
      here := x :: σ.here }

/-- The name by which the declarators of a definition of a structure or
union type with the tag `o`, if any, name the type: the tag, or, for a
type without a tag, `Elab.anonTag`, which is no tag of the source, as it
has a `.` (§6.4.2.1p1). -/
def tagOf : Option String → String
  | some x => x
  | none => Elab.anonTag

/-- A member declaration of the fragment (§6.7.2.1p1, p9): an ordinary
member `x` of type `t`, `const`-qualified or not (§6.7.3); a
bit-field of the declared type `k` and the width `w`, with a name or
without (§6.7.2.1p4, p12), `const`-qualified or not; or an anonymous
structure or union of the
type `t` (§6.7.2.1p13), whose members are members of the type that
contains it, `const`-qualified or not (then they are, §6.5.2.3p3); or a flexible array member `x`, an array of unknown size
of elements of type `t`, `const`-qualified or not (§6.7.2.1p18). -/
inductive LMem where
  | plain (x : String) (t : CType) (c : Bool)
  | bits (x : Option String) (k : IntKind) (w : Nat) (c : Bool)
  | anon (t : CType) (c : Bool)
  | flex (x : String) (t : CType) (c : Bool)

/-- A member declarator `x` of type `t`, `const`-qualified or not: a
flexible array member if `t` is an array of unknown size
(§6.7.2.1p18), an ordinary member otherwise. -/
def flexOr (x : String) (t : CType) (c : Bool) : LMem :=
  match t with
  | .array e 0 => .flex x e c
  | _ => .plain x t c

/-- Whether a member declaration is a flexible array member (§6.7.2.1p18). -/
def LMem.isFlex : LMem → Bool
  | .flex .. => true
  | _ => false

/-- Whether a member declaration is an anonymous structure or union (§6.7.2.1p13). -/
def LMem.isAnon : LMem → Bool
  | .anon .. => true
  | _ => false

/-- The name a member declaration declares, if any. -/
def LMem.name? : LMem → Option String
  | .plain x .. => some x
  | .bits x .. => x
  | .anon .. => none
  | .flex x .. => some x

/-- The names of the members a member declaration gives the type
(§6.7.2.1p13), with the identifiers in scope `σ`: its name, if any, or
those of the members of an anonymous structure or union
(`PEnv.srcNames`). -/
def LMem.names (σ : PEnv) : LMem → List String
  | .plain x .. => [x]
  | .bits x .. => x.toList
  | .anon t _ => σ.srcNames Elab.fuel t
  | .flex x .. => [x]

/-- Whether `t` is a real floating type (§6.2.5p10) or an array of a
known positive length of such a type (§6.7.6.2p1). -/
def fltTy : CType → Bool
  | .float _ => true
  | .array t n => n != 0 && fltTy t
  | _ => false

/-- A member declaration of the fragment in a block: not a flexible
array member, nor a member of a floating type or an array of one
(`fltTy`), which the fragment has only in the types of file scope. -/
def LMem.inBlock : LMem → Bool
  | .flex .. => false
  | .plain _ t _ => !fltTy t
  | _ => true

theorem LMem.isFlex_of_inBlock : ∀ {m : LMem}, m.inBlock = true → m.isFlex = false
  | .plain .., _ | .anon .., _ | .bits .., _ => rfl
  | .flex .., h => by simp [LMem.inBlock] at h

/-- The ordinary members of the member declarations `ms`: name, type and
whether `const`-qualified. -/
def plainsOf (ms : List LMem) : List (String × CType × Bool) :=
  ms.filterMap fun
    | .plain x t c => some (x, t, c)
    | _ => none

/-- A member declaration of the fragment at file scope (§6.7.2.1p1),
with the tags in scope `st` (`lmember`, and bit-fields): declaration specifiers that name a type (`lmbase`: as
`lbase`, or a real floating type) and one
member declarator. Without a width (§6.7.2.1p9), a declarator as in a
declaration of the fragment (`lmdeclr`): its
identifier, its type, and whether it is `const`-qualified (§6.7.3); an
array of unknown size is a flexible array member (§6.7.2.1p18,
`flexOr`). With a width, an integer constant expression (§6.7.2.1p4, `sz`), a bit-field
of an integer type, `const`-qualified or not, with an identifier
or without (§6.7.2.1p12). Without a declarator, an anonymous structure
or union (§6.7.2.1p13), `const`-qualified or not: `lfields` reads the definition of a structure or
union type without a tag (`ldefine`) and then the member declaration as
with the type the name `tagOf none` names, which no tag of the source
is (§6.4.2.1p1). -/
def lfield (sz : Ast.Expr → Option Int) (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Bool)) :
    Ast.StructDecl → Option LMem
  | .field specs [.mk d none] => (lmdeclr sz st td specs d).map fun (x, t, c) => flexOr x t c
  | .field specs [.mk (.mk [] dd) (some we)] =>
    match lbase st td specs, sz we with
    | some (.int k, q), some w =>
      if 0 ≤ w then
        match dd with
        | .ident x => some (.bits (some x) k w.toNat q)
        | .none => some (.bits none k w.toNat q)
        | _ => none
      else none
    | _, _ => none
  | .field specs [] =>
    match suSpecs specs with
    | some (_, y, _) =>
      if y = Elab.anonTag then
        match lbase st td specs with
        | some (.composite k c, q) => some (.anon (.composite k c) q)
        | _ => none
      else none
    | none => none
  | _ => none

/-- How far the layout of a structure or union has come
(§6.7.2.1p11, p15–p17; the psABI's): the members of the core type so
far (`ms`), the offset after them (`cur`), the next bit of the
bit-fields from the start of the structure (`bitpos`), the offset of
the run of bit-fields in progress (`start`), the number of runs and
other members of the implementation so far (`runs`), the named
bit-fields (`bfs`), the least alignment of the type, the flexible
array member, if any, with the alignment of its elements (`falign`), and
the names that are `const`-qualified but those of ordinary members
(`cqs`, §6.7.3): of the bit-fields, of the members of the core type that
hold bits of them, no value of which may be stored as a whole (§6.3.2.1p1),
and of the anonymous structures and unions. -/
structure LPack where
  ms : List Member := []
  cur : Nat := 0
  bitpos : Nat := 0
  start : Option Nat := none
  runs : Nat := 0
  bfs : List Elab.BitField := []
  align : Nat := 1
  flex : Option (String × CType × Bool) := none
  falign : Nat := 1
  cqs : List String := []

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
named bit-fields (`align`). A named bit-field of a union, like each of
its members, starts at the first bit of the union (§6.7.2.1p16), in a
member of the core type of its own; an unnamed bit-field of a union
with a width is not of the fragment.
An anonymous structure or union (§6.7.2.1p13) is laid out as an
ordinary member, which the implementation names `.i`, after the number
`i` of the members before it (`Elab.isAnonMember`). A flexible array
member (§6.7.2.1p18) is no member of the core type: the structure is
laid out as if it were omitted, but aligned as its elements are too
(`PEnv.defCore` puts it after the others). -/
def lpack (dm : DataModel) (E : TypeEnv) (u : Bool) : LPack → List LMem → Option LPack
  | p, [] => some p
  | p, .plain x t _ :: ms =>
    match sizeAlign dm E t with
    | some (sz, al) =>
      lpack dm E u { p.close with
        ms := p.close.ms ++ [{ name := x, ty := t }]
        cur := (if u then 0 else alignUp p.close.cur al) + sz
        start := none
        cqs := p.cqs } ms
    | none => none
  | p, .anon t c :: ms =>
    match sizeAlign dm E t with
    | some (sz, al) =>
      lpack dm E u { p.close with
        ms := p.close.ms ++ [{ name := s!".{p.ms.length}", ty := t }]
        cur := (if u then 0 else alignUp p.close.cur al) + sz
        start := none
        cqs := if c then s!".{p.ms.length}" :: p.cqs else p.cqs } ms
    | none => none
  | p, .bits x k w c :: ms =>
    if u then
      -- a bit-field of a union is at its first bit, in a member of its own
      if w = 0 then lpack dm E u p ms
      else
        match x with
        | some y =>
          lpack dm E u { p with
            ms := p.ms ++ [{ name := s!".bf{p.runs}", ty := .array (.int .uchar) ((w + 7) / 8) }]
            runs := p.runs + 1
            bfs := p.bfs ++ [{ name := y, run := s!".bf{p.runs}", bit := 0, width := w, kind := k }]
            align := max p.align (dm.sizeOf k)
            cqs := if c then y :: s!".bf{p.runs}" :: p.cqs else p.cqs } ms
        | none => none
    else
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
                   align := max p.align (dm.sizeOf k),
                   cqs := if c then y :: s!".bf{p.runs}" :: p.cqs else p.cqs }
        | none => p
      lpack dm E u { p' with start := some st, bitpos := bp + w } ms
  | p, .flex x t c :: ms =>
    match sizeAlign dm E t with
    | some (_, al) => lpack dm E u { p with flex := some (x, t, c), falign := al, align := max p.align al } ms
    | none => none

/-- Pointers that are not `volatile` to a structure or union type,
complete or not, or to a function type, and arrays of a known positive
length of them. A
pointer to an incomplete type is complete itself (§6.2.5p20), so a
structure may have a member that points to the structure, whose type is
complete only at the end of its member list (§6.7.2.1p8, §6.7.2.3p9):
`struct node { struct node *next; }`; and a member that points to a
function may have a parameter or the result of such a pointer type
(§6.7.6.3p4): `int (*f)(struct node *);`. Where such a member is used, the
type it points to is complete, or the use is not of the fragment
(`qty`, `laggOk`: `objTy`). -/
def incPtr : CType → Bool
  | .pointer q (.composite ..) | .pointer q (.function ..) => !q.volatile
  | .array t n => n != 0 && incPtr t
  | _ => false

/-- The types of the ordinary members of the fragment, with the
structure and union types `E`: the object types of the fragment
(`objTy`); the real floating types and the arrays of them (`fltTy`),
complete object types (§6.2.5p10, §6.7.2.1p3) whose sizes and
alignments the implementation defines (the psABI's: `sizeAlign`), which
the fragment lays out (§6.7.2.1p15–p17) but of which it has no value: no
expression of the fragment designates such a member (`pty`); and
pointers to structure or union types that need not be complete yet, or
to functions (`incPtr`, §6.2.5p20, §6.7.2.1p3). -/
def memTy (E : TypeEnv) (t : CType) : Bool := objTy E t || fltTy t || incPtr t

/-- A member declaration of the fragment with the types `E`: an
ordinary member of a complete type of the fragment (`memTy`: an object
type of the fragment, a real floating type or an array of one, or a
pointer to a structure or union type not yet complete, §6.7.2.1p3,
§6.2.5p20); a bit-field of an integer type
(§6.7.2.1p5: `_Bool`, `int`, `unsigned int`, and the others, which the
implementation has) whose width is at most that of its type, and
positive if it has a name (§6.7.2.1p4), of which an expression of the
fragment designates those of the types `bfType` (`bfOf`); an anonymous structure or
union of a complete type (§6.7.2.1p13); a flexible array member of
elements of a complete object type of the fragment (§6.7.2.1p18,
§6.7.6.2p1). No name is one of the
implementation, which begin with `.` (`isRunMember`, `isAnonMember`). -/
def lmemOk (dm : DataModel) (E : TypeEnv) : LMem → Bool
  | .plain x t _ => memTy E t && !Elab.isRunMember x && !x.startsWith "."
  | .bits x k w _ =>
    decide (w ≤ (if k = .bool then 1 else dm.width k)) &&
      x.all fun y => decide (0 < w) && !Elab.isRunMember y && !y.startsWith "."
  | .anon t _ =>
    match t with
    | .composite .. => objTy E t
    | _ => false
  | .flex x t _ => objTy E t && !Elab.isRunMember x && !x.startsWith "."

/-- The names of the tags `σ` with the name `y` declaring the structure
or union type of the kind `k` and the core tag `c` (§6.2.1p7, §6.7.2.3p6):
a tag, or `tagOf none`, is in scope from the specifier that declares it
on, in its own member list too, whose type is not complete before the
end of that list (§6.7.2.1p8). -/
def PEnv.openTag (σ : PEnv) (y : String) (k : CompositeKind) (c : String) : PEnv :=
  { σ with stags := fun z => if z = y then some (k, c) else σ.stags z }

/-- Whether the type `t` is, with at most `n` types nested, a structure
type with a flexible array member (§6.7.2.1p18), a union type with a
member of such a type, or an array of such a type: the types no member
of a structure and no element of an array may have (§6.7.2.1p3). -/
def PEnv.flexIn (σ : PEnv) : Nat → CType → Bool
  | n + 1, .composite k tag =>
    (σ.flex.lookup (k, tag)).isSome ||
      (k == .union && match σ.tags.find? k tag with
        | some ci => ci.decl.members.any fun m => σ.flexIn n m.ty
        | none => false)
  | n + 1, .array t _ => σ.flexIn n t
  | _, _ => false

/-- Whether `t` is, with at most `n` types nested, a structure type with
one of the flexible array members `fl` (§6.7.2.1p18), of the types `E`,
a union type with a member of such a type, or an array of such a type
(as `PEnv.flexIn`, of the parts of the identifiers it reads). -/
def flexInE (fl : List ((CompositeKind × String) × (String × CType × Bool × Bool × Nat)))
    (E : TypeEnv) : Nat → CType → Bool
  | n + 1, .composite k tag =>
    (fl.lookup (k, tag)).isSome ||
      (k == .union && match E.find? k tag with
        | some ci => ci.decl.members.any fun m => flexInE fl E n m.ty
        | none => false)
  | n + 1, .array t _ => flexInE fl E n t
  | _, _ => false

/-- Whether `t` is an array type whose elements are structures with one
of the flexible array members `fl`, unions with a member of such a type,
or arrays of such types: no object has such a type, as no element of an
array is such a structure (§6.7.2.1p3). -/
def flexArr (fl : List ((CompositeKind × String) × (String × CType × Bool × Bool × Nat)))
    (E : TypeEnv) : CType → Bool
  | .array t _ => flexInE fl E Elab.fuel t
  | _ => false

/-- The member declarations `ms` of a structure or union type of the
kind `k`, with the identifiers in scope `σ`, as §6.7.2.1p3 and p18 have
them: a flexible array member is the last member of a structure with
another named member (§6.7.2.1p18); no member of a structure, and no
element of an array member, has a type with a flexible array member
(`PEnv.flexIn`, §6.7.2.1p3). -/
def flexShape (σ : PEnv) (k : CompositeKind) (ms : List LMem) : Bool :=
  ms.dropLast.all (!·.isFlex) &&
  (!ms.any (·.isFlex) ||
    (k == .struct && decide (2 ≤ (ms.flatMap (LMem.names σ)).length))) &&
  ms.all fun
    | .plain _ (.array t _) _ => !σ.flexIn Elab.fuel t
    | .plain _ t _ | .anon t _ => k == .union || !σ.flexIn Elab.fuel t
    | _ => true

/-- The flexible array member of the structure type of the kind `k` and
the core tag `c` whose layout is `p`, if it has one (`PEnv.flex`,
§6.7.2.1p18): it is at the first offset after the other members
(`structOffsets`, with the types `E`) that the alignment of its elements
allows; it is not `volatile` in the fragment. -/
def flexEntry (dm : DataModel) (E : TypeEnv) (k : CompositeKind) (c : String) (p : LPack) :
    List ((CompositeKind × String) × (String × CType × Bool × Bool × Nat)) :=
  match p.flex with
  | some (x, t, q) =>
    [((k, c), x, t, q, false,
      alignUp (((structOffsets dm E p.final 0 1).map (·.2.1)).getD 0) p.falign)]
  | none => []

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
`const` is `const`-qualified (§6.7.3; `LPack.cqs`). The core tag is not one the
implementation gives its own types (`implTag`). -/
def PEnv.defCore (dm : DataModel) (σ : PEnv) (k : CompositeKind) (y c : String)
    (ms : List LMem) : Option PEnv :=
  if !implTag c && ms.all (lmemOk dm σ.tags) && decide (ms.flatMap (LMem.names σ)).Nodup &&
      flexShape σ k ms then
    match lpack dm σ.tags (k == .union) {} ms with
    | some p =>
      (TypeEnv.define dm σ.tags { kind := k, tag := c, members := p.final, align := p.align }).map
        fun E => { σ with
          tags := E
          stags := fun z => if z = y then some (k, c) else σ.stags z
          cq := fun k' tg f =>
            if k' = k ∧ tg = c then (((plainsOf ms).lookup f).map (·.2)).getD false || p.cqs.contains f
            else σ.cq k' tg f
          bits := if p.bfs.isEmpty then σ.bits else ((k, c), p.bfs) :: σ.bits
          flex := flexEntry dm σ.tags k c p ++ σ.flex }
    | none => none
  else none

mutual
/-- **The definition of a structure or union type** (§6.7.2.1,
§6.7.2.3p6), at file scope or, if `blk`, in a block, a union if `u`,
with the tag `tag`, if any, and the member declarations `members`: the
identifiers in scope `σ` after it, or `none` if it is not of the
fragment. With a tag, the tag declares a new type (§6.7.2.3p6): at file
scope no declaration before it declares the tag (§6.7.2.3p1, p4), here
or in a member list that encloses it, and the tag has no `.`, as no
identifier has (§6.4.2.1p1), and the core tag of the type is the tag,
unique at file scope; in a block the tag is not declared in the block
before (`PEnv.here`; a definition that completes a type the block
declares before is `PEnv.defAgain`), has no `.` either, and hides a declaration of the
tag in an enclosing scope (§6.2.1p4), and the core tag is unique
(`Elab.blockTag` of the number of the types declared before it without
a tag or in a block). Without a tag the type is a new one too
(§6.7.2.3p6), whose core tag is unique (`Elab.blockTag`), and which the
name `tagOf none` names, which no tag of the source is (§6.4.2.1p1).
The name is in scope from the specifier on (`PEnv.openTag`, §6.2.1p7),
for a type that is not complete before the end of the member list
(§6.7.2.1p8), so that no member of the fragment can have it (§6.7.2.1p3,
`lmemOk`); in a block it is declared there (`PEnv.here`). The member
declarations come first (`lfields`), and may define types themselves,
whose names are then in scope (§6.2.1p4: the scope of a member list is
the scope that encloses the specifier); then the type is complete
(`PEnv.defCore`). -/
def ldefine (dm : DataModel) (blk : Bool) (σ : PEnv) (u : Bool) :
    Option String → List Ast.StructDecl → Option PEnv
  | some x, members =>
    if blk then
      if x ∈ σ.here ∨ '.' ∈ x.toList then none
      else
        match lfields dm true ({ σ with ntag := σ.ntag + 1, here := x :: σ.here }.openTag x
            (if u then .union else .struct) (Elab.blockTag x σ.ntag)) members with
        | some (σ', ms) => σ'.defCore dm (if u then .union else .struct) x (Elab.blockTag x σ.ntag) ms
        | none => none
    else
    if (σ.stags x).isNone && !x.toList.contains '.' then
      match lfields dm false (σ.openTag x (if u then .union else .struct) x) members with
      | some (σ', ms) => σ'.defCore dm (if u then .union else .struct) x x ms
      | none => none
    else none
  | none, members =>
    match lfields dm blk
        ({ σ with ntag := σ.ntag + 1, here := (if blk then Elab.anonTag :: σ.here else σ.here) }.openTag
          Elab.anonTag (if u then .union else .struct) (Elab.blockTag Elab.anonTag σ.ntag)) members with
    | some (σ', ms) =>
      σ'.defCore dm (if u then .union else .struct) Elab.anonTag (Elab.blockTag Elab.anonTag σ.ntag) ms
    | none => none

/-- The member declarations `members` of a structure or union type, at
file scope or, if `blk`, in a block, one after the other, with the
identifiers in scope `σ`: each a member declaration of the fragment
(`lfield`, with the typedef names in scope at file scope, §6.7.8p3, and
the enumeration constants there in the sizes of arrays and the widths of
bit-fields, §6.6p6, `lsize`), of
a member of an object type of the fragment with the types in scope
there (`lmemOk`, §6.7.2.1p3), not a flexible array member in a block
(`LMem.inBlock`);
or one that defines a structure or union type (`ldefine`), with the
qualifier `const` before it or not (§6.7.3p5), whose name
is in scope after it (§6.2.1p4, p7) and which then declares the member
as with that name (§6.7.2.3p9). The identifiers in scope after them,
and their members. -/
def lfields (dm : DataModel) (blk : Bool) (σ : PEnv) :
    List Ast.StructDecl → Option (PEnv × List LMem)
  | [] => some (σ, [])
  | .field specs ds :: rest =>
    match (match specs with
      | [.su u tag ms] =>
        (ldefine dm blk σ u tag ms).map fun σ1 => (σ1, Ast.StructDecl.field [.suRef u (tagOf tag)] ds)
      | [.qual "const", .su u tag ms] =>
        (ldefine dm blk σ u tag ms).map fun σ1 =>
          (σ1, Ast.StructDecl.field [.qual "const", .suRef u (tagOf tag)] ds)
      | _ => some (σ, .field specs ds)) with
    | some (σ1, d) =>
      match lfield (lsize dm (if blk then fun _ => none else σ1.ecs)) σ1.stags (if blk then fun _ => none else σ1.tds) d with
      | some m =>
        if lmemOk dm σ1.tags m && (!blk || m.inBlock) then
          (lfields dm blk σ1 rest).map fun r => (r.1, m :: r.2)
        else none
      | none => none
    | none => none
  | .assert .. :: _ => none
end

/-- The identifiers `σ` in a block after the definition of a structure or
union type of the kind `k` with the tag `x` that completes the type the
tag declares in the block before (§6.7.2.3p4, p7, `PEnv.fwdTag`), with
the member declarations `members`, or `none` if it is not of the
fragment: the tag declares a type of the kind `k` (§6.7.2.3p2), which
is completed (`PEnv.defineTag`, §6.7.2.1p8) with the members, each of
the fragment (`lmember`). -/
def PEnv.defAgain (dm : DataModel) (σ : PEnv) (k : CompositeKind) (x : String)
    (members : List Ast.StructDecl) : Option PEnv :=
  match members.mapM (lmember σ.stags fun _ => none), σ.stags x with
  | some ms, some (k', c) => if k' = k then σ.defineTag dm k c ms else none
  | _, _ => none

/-- The identifiers `σ` in a block after the definition of a structure or
union type, a union if `u`, with the tag `o`, if any, and the member
declarations `members` (§6.7.2.1, §6.7.2.3p6), or `none` if it is not of
the fragment: with a tag that the block declares before, the definition
completes the type the tag declares (`PEnv.defAgain`, §6.7.2.3p4);
otherwise it declares a new type in the block, as `ldefine` says, whose
members may define types themselves (§6.2.1p4). -/
def PEnv.defBlock (dm : DataModel) (σ : PEnv) (u : Bool) (o : Option String)
    (members : List Ast.StructDecl) : Option PEnv :=
  match o with
  | some x =>
    if x ∈ σ.here then σ.defAgain dm (if u then .union else .struct) x members
    else ldefine dm true σ u (some x) members
  | none => ldefine dm true σ u none members

/-- A declaration of the fragment in a block that declares a structure or
union tag (§6.7.2.3): `struct x;` or `union x;` (`PEnv.fwdTag`,
§6.7.2.3p7); or the definition of a structure or union type
(`PEnv.defBlock`), with a tag and without a declarator, or with the
declarator of an object of the type, which is declared as with the type
the tag now declares (`ldecl`, §6.7.2.3p6), with the enumeration
constants in scope in the sizes of its arrays (§6.6p6), or, for a type without a tag,
`tagOf none`. A declaration without a declarator that defines a type
without a tag declares nothing, which a declaration must (§6.7p2).
The identifiers after the tag is declared, and the object, if any. -/
def ltagItem (dm : DataModel) (σ : PEnv) :
    Ast.Decl → Option (PEnv × Option (String × CType × Bool × Option Ast.Init))
  | .decl [.suRef u x] [] => some (σ.fwdTag (if u then .union else .struct) x, none)
  | .decl [.su u o members] ds =>
    match σ.defBlock dm u o members, ds with
    | some σ1, [] => if o.isSome then some (σ1, none) else none
    | some σ1, _ =>
      (ldecl dm σ1.ecs σ1.stags (fun _ => none) (.decl [.suRef u (tagOf o)] ds)).map fun r => (σ1, some r)
    | none, _ => none
  | _ => none

/-- The identifiers after a declaration in a block that declares a
structure, union or enumeration tag (§6.7.2.3), as far as the tags are
concerned: those of `ltagItem`, whatever its declarator (`ltagItem_tag`),
or of `PEnv.enumTag`. -/
def ltagOf (dm : DataModel) (σ : PEnv) : Ast.Decl → Option PEnv
  | .decl [.suRef u x] [] => some (σ.fwdTag (if u then .union else .struct) x)
  | .decl [.su u o members] ds =>
    match σ.defBlock dm u o members, ds with
    | some σ1, [] => if o.isSome then some σ1 else none
    | some σ1, _ => some σ1
    | none, _ => none
  | .decl [.enum o _ _] [] => some (σ.enumTag o)
  | _ => none

theorem ltagItem_tag {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    {o : Option (String × CType × Bool × Option Ast.Init)} (h : ltagItem dm σ d = some (σ1, o)) :
    ltagOf dm σ d = some σ1 := by
  unfold ltagItem at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    simp only [ltagOf]; rw [h.1]
  · simp only [ltagOf]
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        simp_all
      · cases h
    · obtain ⟨r, -, h⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h
      simp_all
    · cases h
  · cases h

/-- A declaration of the fragment that declares enumeration constants
(§6.7p2, §6.7.2.2): an enumeration, with a tag (`PEnv.enumTag`) or
without, and without a declarator, `enum { ... };` or `enum E { ... };`,
with the identifiers `σ`. The identifiers after it (`lenumerators`);
the declaration declares no object. -/
def lenumDecl (dm : DataModel) (σ : PEnv) : Ast.Decl → Option PEnv
  | .decl [.enum o items _] [] => lenumerators dm (σ.enumTag o) items 0
  | _ => none

/-- A typedef declaration of the fragment (§6.7.8), with the identifiers
`σ`: the storage-class specifier `typedef` first (§6.7.1p5), then
declaration specifiers and one declarator without an initializer
(`ltdeclr`), as in a declaration of an object of the fragment or of a
function, of an object type or a function type
of the fragment (`tdTy`). The identifier, the type it names (§6.7.8p3)
and whether that type is `const`-qualified. -/
def ltdef (dm : DataModel) (σ : PEnv) : Ast.Decl → Option (String × CType × Bool)
  | .decl (.storage "typedef" :: specs) [⟨d, none⟩] =>
    match ltdeclr (lsize dm σ.ecs) σ.stags σ.tds specs d with
    | some (x, t, c) => if tdTy σ.tags t c then some (x, t, c) else none
    | none => none
  | _ => none

/-- The identifiers `σ` after a typedef declaration of the fragment
(`ltdef`): its identifier is a typedef name, in scope just after its
declarator (§6.2.1p7), which hides a declaration of the identifier in an
enclosing scope (§6.2.1p4). The declaration declares no object. -/
def ltdefDecl (dm : DataModel) (σ : PEnv) (d : Ast.Decl) : Option PEnv :=
  (ltdef dm σ d).map fun (x, t, c) => σ.bind x (.tdef t c)

/-- The identifiers `σ` after the declaration of one more object with
static storage duration in a block (`PEnv.ntag`). -/
def PEnv.nextStat (σ : PEnv) : PEnv := { σ with ntag := σ.ntag + 1 }

/-- A declaration in a block with the storage-class specifier `static`
first (§6.7.1p1, p3), with the identifiers `σ`: the identifiers after the
structure or union type its specifiers define, if they do
(`PEnv.defBlock`, §6.7.2.3p6), perhaps after `const` (§6.7.3p5), and the
declaration without `static`, with the type the tag, or `tagOf none`, now
names (§6.7.2.3p9). -/
def lstatTy (dm : DataModel) (σ : PEnv) : Ast.Decl → Option (PEnv × Ast.Decl)
  | .decl [.storage "static", .su u o members] ds =>
    (σ.defBlock dm u o members).map fun σ1 => (σ1, .decl [.suRef u (tagOf o)] ds)
  | .decl [.storage "static", .qual "const", .su u o members] ds =>
    (σ.defBlock dm u o members).map fun σ1 => (σ1, .decl [.qual "const", .suRef u (tagOf o)] ds)
  | .decl (.storage "static" :: specs) ds => some (σ, .decl specs ds)
  | _ => none

/-- A declaration of the fragment in a block of an object with static
storage duration (§6.2.4p3, §6.7.1p3): the identifiers after the type it
defines, if any (`lstatTy`), and the object, as `ldecl` gives it: its
identifier, its declared type, whether that is `const`-qualified, and its
initializer. A function is not declared so (§6.7.1p7), as `ldecl` reads
no declarator of a function. -/
def lstatDecl (dm : DataModel) (σ : PEnv) (d : Ast.Decl) :
    Option (PEnv × String × CType × Bool × Option Ast.Init) :=
  match lstatTy dm σ d with
  | some (σ1, d') => (ldecl dm σ1.ecs σ1.stags σ1.tds d').map fun r => (σ1, r)
  | none => none

theorem ltdef_some {dm : DataModel} {σ : PEnv} {d : Ast.Decl} {x : String} {t : CType} {c : Bool}
    (h : ltdef dm σ d = some (x, t, c)) :
    ∃ specs dr, d = .decl (.storage "typedef" :: specs) [⟨dr, none⟩] ∧
      ltdeclr (lsize dm σ.ecs) σ.stags σ.tds specs dr = some (x, t, c) ∧ tdTy σ.tags t c = true := by
  unfold ltdef at h
  split at h
  · rename_i specs dr
    split at h
    · rename_i x' t' c' hd
      split at h
      · rename_i hot
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨specs, dr, rfl, hd, hot⟩
      · cases h
    · cases h
  · cases h

/-- `void` alone, followed by a pointer declarator, names the type
`void` (§6.7.2p2). -/
theorem voidSpecs_lbaseP {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {specs : List Ast.Spec} (h : voidSpecs specs = true) :
    lbaseP st td specs [[]] = some (.void, false) := by
  unfold voidSpecs at h
  split at h
  · have : primKind ["void"] = none := by decide
    simp [lbaseP, lbase, primSpecs, this]
  · cases h

/-- The specifiers of a function declaration of the fragment name a type. -/
theorem lprotoDecl_lbaseP {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {specs : List Ast.Spec} {d : Ast.Declarator}
    {r : String × CType × List CType} (h : lprotoDecl st td specs d = some r) :
    ∃ ps tc, lbaseP st td specs ps = some tc := by
  unfold lprotoDecl at h
  split at h
  · rename_i ptrs x' pps
    rcases hb : lbaseP st td specs ptrs with _ | tc
    · rw [hb] at h
      dsimp only at h
      split at h
      · rename_i hp
        simp only [Bool.and_eq_true] at hp
        exact ⟨_, _, voidSpecs_lbaseP hp.1.1⟩
      · cases h
    · exact ⟨_, _, hb⟩
  · cases h

/-- The specifiers of a declaration of the fragment name a type. -/
theorem ldeclr_lbaseP {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {specs : List Ast.Spec} {d : Ast.Declarator}
    {r : String × CType × Bool} (h : ldeclr sz st td specs d = some r) :
    ∃ ps tc, lbaseP st td specs ps = some tc := by
  unfold ldeclr at h
  split at h
  · split at h
    · rename_i hf
      obtain ⟨r', h1, -⟩ := Option.map_eq_some_iff.1 hf
      exact lprotoDecl_lbaseP h1
    · cases h
  · split at h
    · rename_i hb; exact ⟨_, _, hb⟩
    · cases h

theorem ltdeclr_lbaseP {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {specs : List Ast.Spec} {d : Ast.Declarator}
    {r : String × CType × Bool} (h : ltdeclr sz st td specs d = some r) :
    ∃ ps tc, lbaseP st td specs ps = some tc := by
  unfold ltdeclr at h
  split at h
  · obtain ⟨t, h1, -⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨r', h2, -⟩ := Option.map_eq_some_iff.1 h1
    exact lprotoDecl_lbaseP h2
  · exact ldeclr_lbaseP h

theorem ldecl_lbaseP {dm : DataModel} {ec : String → Option Int}
    {st : String → Option (CompositeKind × String)} {td : String → Option (CType × Bool)}
    {specs : List Ast.Spec} {ds : List Ast.InitDeclarator}
    {r : String × CType × Bool × Option Ast.Init} (h : ldecl dm ec st td (.decl specs ds) = some r) :
    ∃ ps tc, lbaseP st td specs ps = some tc := by
  unfold ldecl at h
  split at h
  · rename_i specs' d init he
    simp only [Ast.Decl.decl.injEq] at he
    obtain ⟨rfl, -⟩ := he
    obtain ⟨r', h1, -⟩ := Option.map_eq_some_iff.1 h
    exact ldeclr_lbaseP h1
  · cases h

/-- A declaration with a storage-class specifier first is not one of an
object of the fragment (`ldecl`). -/
theorem ldecl_storage {dm : DataModel} (ec : String → Option Int)
    (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Bool))
    (k : String) (specs : List Ast.Spec) (ds : List Ast.InitDeclarator) :
    ldecl dm ec st td (.decl (.storage k :: specs) ds) = none := by
  rcases h : ldecl dm ec st td (.decl (.storage k :: specs) ds) with _ | r
  · rfl
  · obtain ⟨ps, tc, hb⟩ := ldecl_lbaseP h
    simp [lbaseP, lbase, primSpecs, suSpecs, tdSpecs, enumSpecs] at hb

/-- A typedef declaration is not a declaration of an object. -/
theorem ldecl_ltdef {dm : DataModel} {σ : PEnv} {d : Ast.Decl} {r : String × CType × Bool}
    (h : ltdef dm σ d = some r) (ec : String → Option Int)
    (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Bool)) :
    ldecl dm ec st td d = none := by
  unfold ltdef at h
  split at h
  · exact ldecl_storage ec st td _ _ _
  · cases h

/-- A type that specifiers and declarators give without typedef names they
give with them (§6.7.8p3). -/
theorem lprotoParam_noTd {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {p : Ast.Param} {t : CType}
    (h : lprotoParam st (fun _ => none) p = some t) : lprotoParam st td p = some t := by
  obtain ⟨specs, ptrs, d⟩ := p
  rcases hb : lbaseP st (fun _ => none) specs ptrs with _ | tc
  · exfalso
    unfold lprotoParam at h
    dsimp only at h
    rw [hb] at h
    split at h <;> simp_all
  · unfold lprotoParam at h ⊢
    dsimp only at h ⊢
    rw [hb] at h
    rw [lbaseP_noTd hb]
    exact h

theorem mapM_mono {α β : Type} {f g : α → Option β} (hm : ∀ a b, f a = some b → g a = some b) :
    ∀ {l : List α} {L : List β}, l.mapM f = some L → l.mapM g = some L
  | [], _, h => h
  | a :: l, L, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨b, hb, L', hL, rfl⟩ := h
    exact ⟨b, hm a b hb, L', mapM_mono hm hL, rfl⟩

theorem lprotoParams_noTd {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {ps : List Ast.Param} {L : List CType}
    (h : lprotoParams st (fun _ => none) ps = some L) : lprotoParams st td ps = some L := by
  unfold lprotoParams at h ⊢
  split at h
  · cases h
  · exact h
  · exact mapM_mono (fun _ _ => lprotoParam_noTd) h

theorem lprotoDecl_noTd {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {specs : List Ast.Spec} {d : Ast.Declarator}
    {r : String × CType × List CType} (h : lprotoDecl st (fun _ => none) specs d = some r) :
    lprotoDecl st td specs d = some r := by
  unfold lprotoDecl at h ⊢
  split at h
  · rename_i ptrs x pps
    rcases hb : lbaseP st (fun _ => none) specs ptrs with _ | tc0 <;> rw [hb] at h <;>
      dsimp only at h
    · split at h
      · rename_i hp
        obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
        have hp' := hp
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hp'
        obtain ⟨⟨hv, rfl⟩, -⟩ := hp'
        have hn : lbaseP st td specs [] = none := by
          unfold voidSpecs at hv
          split at hv
          · have : primKind ["void"] = none := by decide
            simp [lbaseP, lbase, primSpecs, this]
          · cases hv
        simp only [hn, hp, ↓reduceIte, lprotoParams_noTd hL, Option.map_some]
      · cases h
    · rw [lbaseP_noTd hb]
      dsimp only
      split at h
      · rename_i hp
        obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
        simp only [hp, ↓reduceIte, lprotoParams_noTd hL, Option.map_some]
      · cases h
  · cases h

theorem lfnTy_noTd {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {specs : List Ast.Spec} {ptrs : List (List String)}
    {pps : List Ast.Param} {t : CType} (h : lfnTy st (fun _ => none) specs ptrs pps = some t) :
    lfnTy st td specs ptrs pps = some t := by
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [lfnTy, lprotoDecl_noTd hr, Option.map_some]

theorem ldeclr_noTd {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {specs : List Ast.Spec} {d : Ast.Declarator}
    {r : String × CType × Bool} (h : ldeclr sz st (fun _ => none) specs d = some r) :
    ldeclr sz st td specs d = some r := by
  unfold ldeclr at h ⊢
  split at h
  · split at h
    · rename_i hf
      rw [lfnTy_noTd hf]
      exact h
    · cases h
  · split at h
    · rename_i hb; simp only [lbaseP_noTd hb]; exact h
    · cases h

theorem ldecl_noTd {dm : DataModel} {ec : String → Option Int}
    {st : String → Option (CompositeKind × String)} {td : String → Option (CType × Bool)}
    {d : Ast.Decl} {r : String × CType × Bool × Option Ast.Init}
    (h : ldecl dm ec st (fun _ => none) d = some r) : ldecl dm ec st td d = some r := by
  unfold ldecl at h ⊢
  split at h
  · obtain ⟨r', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [ldeclr_noTd h1, Option.map_some]
  · cases h

/-- The enumerators of an enumeration declare enumeration constants and
nothing else (§6.7.2.2p3): the identifiers after them are those before,
but for some that now denote enumeration constants. -/
theorem lenumerators_some {dm : DataModel} :
    ∀ {σ σ1 : PEnv} {items : List Ast.Enumerator} {next : Int},
    lenumerators dm σ items next = some σ1 →
    ∃ f : String → Option PDen, σ1 = { σ with ids := f } ∧
      ∀ y, f y = σ.ids y ∨ ∃ v, f y = some (.enumC v)
  | σ, σ1, [], _, h => by
    simp only [lenumerators, Option.some.injEq] at h
    subst h
    exact ⟨σ.ids, rfl, fun _ => .inl rfl⟩
  | σ, σ1, .mk x v :: rest, next, h => by
    simp only [lenumerators] at h
    split at h
    · rename_i w _
      split at h
      · obtain ⟨f, rfl, hf⟩ := lenumerators_some h
        refine ⟨f, rfl, fun y => ?_⟩
        rcases hf y with e | e
        · by_cases hy : y = x
          · subst hy; exact .inr ⟨w, by rw [e]; simp [PEnv.bind]⟩
          · exact .inl (by rw [e]; simp [PEnv.bind, hy])
        · exact .inr e
      · cases h
    · cases h

/-- The identifiers an enumeration declares (§6.7.2.2p3), those of its
enumerators. -/
def lenumIds : List Ast.Enumerator → List String
  | [] => []
  | .mk x _ :: rest => x :: lenumIds rest

/-- The enumerators of an enumeration declare their own identifiers and
no other (§6.7.2.2p3): an identifier not among them denotes after them
what it denotes before. -/
theorem lenumerators_other {dm : DataModel} :
    ∀ {σ σ1 : PEnv} {items : List Ast.Enumerator} {next : Int},
    lenumerators dm σ items next = some σ1 → ∀ y, y ∉ lenumIds items → σ1.ids y = σ.ids y
  | σ, σ1, [], _, h, _, _ => by
    simp only [lenumerators, Option.some.injEq] at h
    subst h; rfl
  | σ, σ1, .mk x v :: rest, next, h, y, hy => by
    simp only [lenumIds, List.mem_cons, not_or] at hy
    simp only [lenumerators] at h
    split at h
    · split at h
      · rw [lenumerators_other h y hy.2]
        simp [PEnv.bind, hy.1]
      · cases h
    · cases h

theorem lenumerators_ret {dm : DataModel} {σ σ1 : PEnv} {items : List Ast.Enumerator} {next : Int}
    (h : lenumerators dm σ items next = some σ1) : σ1.ret = σ.ret := by
  obtain ⟨f, rfl, -⟩ := lenumerators_some h; rfl

theorem lenumDecl_some {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    (h : lenumDecl dm σ d = some σ1) :
    ∃ o items c, d = .decl [.enum o items c] [] ∧ lenumerators dm (σ.enumTag o) items 0 = some σ1 := by
  unfold lenumDecl at h
  split at h
  · exact ⟨_, _, _, rfl, h⟩
  · cases h

@[simp] theorem PEnv.enumTag_ids (σ : PEnv) (o : Option String) : (σ.enumTag o).ids = σ.ids := by
  cases o <;> rfl

@[simp] theorem PEnv.enumTag_ecs (σ : PEnv) (o : Option String) : (σ.enumTag o).ecs = σ.ecs := by
  cases o <;> rfl

@[simp] theorem PEnv.enumTag_tds (σ : PEnv) (o : Option String) : (σ.enumTag o).tds = σ.tds := by
  cases o <;> rfl

@[simp] theorem PEnv.enumTag_tags (σ : PEnv) (o : Option String) : (σ.enumTag o).tags = σ.tags := by
  cases o <;> rfl

@[simp] theorem PEnv.enumTag_ret (σ : PEnv) (o : Option String) : (σ.enumTag o).ret = σ.ret := by
  cases o <;> rfl

/-- The identifiers a declaration of enumeration constants declares
(§6.7.2.2p3, `lenumDecl`). -/
def lenumDeclIds : Ast.Decl → List String
  | .decl [.enum _ items _] [] => lenumIds items
  | _ => []

/-- A declaration of enumeration constants none of whose identifiers is
declared before it (§6.7p3) keeps what each identifier declared before
it denotes. -/
theorem lenumDecl_keep {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    (h : lenumDecl dm σ d = some σ1)
    (hf : (lenumDeclIds d).all (fun y => (σ.ids y).isNone) = true) :
    ∀ y, (σ.ids y).isSome = true → σ1.ids y = σ.ids y := by
  obtain ⟨o, items, c, rfl, h⟩ := lenumDecl_some h
  intro y hy
  rw [← PEnv.enumTag_ids σ o] at hy ⊢
  refine lenumerators_other h y fun hm => ?_
  have := List.all_eq_true.1 hf y hm
  simp only [Option.isNone_iff_eq_none] at this
  simp [this] at hy

/-- After a declaration of enumeration constants, the identifiers that
denote no enumeration constant denote what they did before it. -/
theorem lenumDecl_ids {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    (h : lenumDecl dm σ d = some σ1) :
    ∃ o, σ1 = { σ.enumTag o with ids := σ1.ids } ∧
      ∀ y, σ1.ids y = σ.ids y ∨ ∃ v, σ1.ids y = some (.enumC v) := by
  obtain ⟨o, _, _, -, h⟩ := lenumDecl_some h
  obtain ⟨f, rfl, hf⟩ := lenumerators_some h
  exact ⟨o, rfl, by simpa using hf⟩

theorem ltdefDecl_some {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    (h : ltdefDecl dm σ d = some σ1) :
    ∃ x t c, ltdef dm σ d = some (x, t, c) ∧ σ1 = σ.bind x (.tdef t c) := by
  obtain ⟨⟨x, t, c⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨x, t, c, h1, rfl⟩

/-- A typedef declaration declares no tag and no type. -/
theorem ltdefDecl_withTy {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    (h : ltdefDecl dm σ d = some σ1) : σ1 = σ1.withTy σ := by
  obtain ⟨x, t, c, -, rfl⟩ := ltdefDecl_some h
  rfl

theorem ltdefDecl_ret {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    (h : ltdefDecl dm σ d = some σ1) : σ1.ret = σ.ret := by
  obtain ⟨x, t, c, -, rfl⟩ := ltdefDecl_some h
  rfl

theorem PEnv.bind_ecs (σ : PEnv) (x : String) (d : PDen) :
    (σ.bind x d).ecs = fun y => if y = x then enumOf (some d) else σ.ecs y := by
  funext y
  simp only [PEnv.ecs, PEnv.bind]
  split <;> rfl

/-- The enumeration constants in scope in the initializer of the
declarator of `x`, with the identifiers `σ` in scope before it: `x`, in
scope there (§6.2.1p7), hides an enumeration constant (§6.2.1p4). -/
def PEnv.ecsIn (σ : PEnv) (x : String) : String → Option Int :=
  fun y => if y = x then none else σ.ecs y

theorem PEnv.ecsIn_congr {σ τ : PEnv} (h : σ.ecs = τ.ecs) (x : String) : σ.ecsIn x = τ.ecsIn x := by
  unfold PEnv.ecsIn; rw [h]

theorem PEnv.bind_obj_ecs (σ : PEnv) (x : String) (t : CType) (c : Bool) (p : Pointer) :
    (σ.bind x (.obj t c p)).ecs = σ.ecsIn x := by
  rw [PEnv.bind_ecs]; rfl

@[simp] theorem PEnv.erase_ecsIn (σ : PEnv) (x : String) : σ.erase.ecsIn x = σ.ecsIn x := by
  unfold PEnv.ecsIn; rw [PEnv.erase_ecs]

theorem ddName_ldirect {sz : Ast.Expr → Option Int} :
    ∀ {t : CType} {dd : Ast.DirectDecl} {x : String} {t' : CType},
    ldirect sz t dd = some (x, t') → ddName dd = some x
  | t, .ident y, x, t', h => by simp only [ldirect, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
  | t, .array d q e, x, t', h => by
    cases q with
    | cons _ _ => simp [ldirect] at h
    | nil =>
      cases e with
      | none => cases d <;> simp_all [ldirect, ddName]
      | some e =>
        simp only [ldirect] at h
        split at h
        · split at h
          · simp only [ddName]; exact ddName_ldirect h
          · cases h
        · cases h
  | t, .none, x, t', h | t, .paren _, x, t', h | t, .func .., x, t', h => by simp [ldirect] at h

/-- A declarator of the fragment declares the identifier `ldeclr` gives
(§6.7.6p2). -/
theorem ddName_ldeclr {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {specs : List Ast.Spec} {ptrs : List (List String)}
    {dd : Ast.DirectDecl} {x : String} {t : CType} {c : Bool}
    (h : ldeclr sz st td specs (.mk ptrs dd) = some (x, t, c)) : ddName dd = some x := by
  unfold ldeclr at h
  split at h
  · rename_i he
    simp only [Ast.Declarator.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    split at h
    · split at h
      · obtain ⟨⟨y, t'⟩, hd, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he
        simpa only [ddName] using ddName_ldirect hd
      · cases h
    · cases h
  · rename_i he
    simp only [Ast.Declarator.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    split at h
    · split at h
      · obtain ⟨⟨y, t'⟩, hd, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he
        exact ddName_ldirect hd
      · cases h
    · cases h

theorem ddName_ltdeclr {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {specs : List Ast.Spec} {ptrs : List (List String)}
    {dd : Ast.DirectDecl} {x : String} {t : CType} {c : Bool}
    (h : ltdeclr sz st td specs (.mk ptrs dd) = some (x, t, c)) : ddName dd = some x := by
  unfold ltdeclr at h
  split at h
  · rename_i he
    simp only [Ast.Declarator.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    obtain ⟨t', -, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    rfl
  · exact ddName_ldeclr h

/-- After a declaration of the fragment of the identifier `x` of an
object (`ldecl`), `x` is not an enumeration constant, and the others are
as before (§6.2.1p4). -/
theorem ecAfter_ldecl {σ : PEnv} {d : Ast.Decl} {x : String} {t : CType} {c : Bool}
    {i : Option Ast.Init} (h : ldecl dm σ.ecs σ.stags σ.tds d = some (x, t, c, i)) (T : CType) (c' : Bool)
    (p : Pointer) : ecAfter dm σ.ecs d = (σ.bind x (.obj T c' p)).ecs := by
  rw [PEnv.bind_ecs]
  unfold ldecl at h
  split at h
  · rename_i specs d init
    obtain ⟨⟨y, t', c1⟩, hd, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    obtain ⟨ps, tc, hb⟩ := ldeclr_lbaseP hd
    obtain ⟨ptrs, dd⟩ := d
    have hn := ddName_ldeclr hd
    funext z
    simp only [ecAfter, declNames, List.filterMap_cons, List.filterMap_nil, hn,
      List.mem_singleton]
    have hs : ecSpecs dm σ.ecs specs = σ.ecs := by
      unfold ecSpecs
      split
      · simp [lbaseP, lbase, primSpecs, suSpecs, tdSpecs, enumSpecs] at hb
      · rfl
    rw [hs]
    split <;> rfl
  · cases h

/-- A declaration of a structure or union tag without a declarator
declares no identifier (§6.7.2.3p7). -/
theorem ecAfter_suRef (ec : String → Option Int) (u : Bool) (x : String) :
    ecAfter dm ec (.decl [.suRef u x] []) = ec := by
  funext y; rfl

/-- The members of a structure or union are not in the identifiers
in scope (§6.2.3p1): the declaration declares the identifiers of its
declarators. -/
theorem ecAfter_su (ec : String → Option Int) (u : Bool) (x : Option String)
    (members : List Ast.StructDecl) (y : String) (ds : List Ast.InitDeclarator) :
    ecAfter dm ec (.decl [.su u x members] ds) = ecAfter dm ec (.decl [.suRef u y] ds) := rfl

/-- The enumeration constants after enumerators depend only on those
before (§6.6p6, §6.7.2.2p3). -/
theorem lenumerators_ecs {dm : DataModel} :
    ∀ {σ τ σ1 : PEnv} {items : List Ast.Enumerator} {next : Int}, τ.ecs = σ.ecs →
    lenumerators dm σ items next = some σ1 →
    ∃ τ1, lenumerators dm τ items next = some τ1 ∧ τ1.ecs = σ1.ecs
  | σ, τ, σ1, [], _, he, h => by
    simp only [lenumerators, Option.some.injEq] at h
    subst h
    exact ⟨τ, rfl, he⟩
  | σ, τ, σ1, .mk x v :: rest, next, he, h => by
    have hi : ∀ e, iceVal dm τ e = iceVal dm σ e :=
      iceVal_congrE dm σ (fun y => congrFun he y)
    have key : ∀ w, (if dm.inRange .int w then lenumerators dm (σ.bind x (.enumC w)) rest (w + 1)
        else none) = some σ1 → ∃ τ1, (if dm.inRange .int w then
          lenumerators dm (τ.bind x (.enumC w)) rest (w + 1) else none) = some τ1 ∧
          τ1.ecs = σ1.ecs := by
      intro w hw
      split at hw
      · rename_i hr
        simp only [hr, ↓reduceIte]
        refine lenumerators_ecs ?_ hw
        rw [PEnv.bind_ecs, PEnv.bind_ecs, he]
      · cases hw
    cases v with
    | none =>
      simp only [lenumerators] at h ⊢
      exact key _ h
    | some e =>
      simp only [lenumerators, hi] at h ⊢
      rcases hie : iceVal dm σ e with _ | ⟨k, w⟩
      · simp [hie] at h
      · simp only [hie, Option.map_some] at h ⊢
        exact key _ h

/-- A declaration of enumeration constants (`lenumDecl`) declares them
for what follows (§6.2.1p7). -/
theorem ecAfter_enum {σ σ1 : PEnv} {o : Option String} {items : List Ast.Enumerator} {c : Bool}
    (h : lenumerators dm (σ.enumTag o) items 0 = some σ1) :
    ecAfter dm σ.ecs (.decl [.enum o items c] []) = σ1.ecs := by
  obtain ⟨τ1, h1, h2⟩ := lenumerators_ecs (τ := PEnv.ofEcs σ.ecs)
    (by funext y; simp only [PEnv.ecs, PEnv.ofEcs, PEnv.enumTag_ids]; cases enumOf (σ.ids y) <;> rfl) h
  funext y
  simp only [ecAfter, declNames, List.filterMap_nil, List.not_mem_nil, ite_false, ecSpecs, h1, h2]

/-- A typedef declaration (`ltdef`) declares its identifier for what
follows, which hides an enumeration constant (§6.2.1p4, p7). -/
theorem ecAfter_tdef {σ : PEnv} {d : Ast.Decl} {x : String} {t : CType} {c : Bool}
    (h : ltdef dm σ d = some (x, t, c)) : ecAfter dm σ.ecs d = (σ.bind x (.tdef t c)).ecs := by
  obtain ⟨specs, dr, rfl, hd, -⟩ := ltdef_some h
  obtain ⟨ps, tc, hb⟩ := ltdeclr_lbaseP hd
  obtain ⟨ptrs, dd⟩ := dr
  have hn := ddName_ltdeclr hd
  have hs : ecSpecs dm σ.ecs (.storage "typedef" :: specs) = σ.ecs := by
    cases specs with
    | nil => rfl
    | cons sp rest =>
      cases sp <;> cases rest <;>
        first
        | rfl
        | simp [lbaseP, lbase, primSpecs, suSpecs, tdSpecs, enumSpecs] at hb
  rw [PEnv.bind_ecs]
  funext z
  simp only [ecAfter, declNames, List.filterMap_cons, List.filterMap_nil, hn, hs,
    List.mem_singleton]
  split <;> rfl

theorem enumOf_mapE (o : Option Int) : enumOf (o.map PDen.enumC) = o := by
  cases o <;> rfl

/-- An integer constant expression keeps its value where more
enumeration constants are in scope (§6.6p6). -/
theorem iceVal_ofEcs_mono {ec ec' : String → Option Int}
    (hm : ∀ x v, ec x = some v → ec' x = some v) :
    ∀ (e : Ast.Expr) (p : IntKind × Int), iceVal dm (PEnv.ofEcs ec) e = some p →
      iceVal dm (PEnv.ofEcs ec') e = some p
  | .ident x, p, h => by
    simp only [iceVal, PEnv.ofEcs, enumOf_mapE] at h ⊢
    split at h
    · cases h
    · rename_i hr
      simp only [hr, ↓reduceIte]
      rcases hx : ec x with _ | v
      · rw [hx] at h; cases h
      · rw [hx] at h; rw [hm x v hx]; exact h
  | .paren e, p, h => by
    rw [iceVal] at h ⊢; exact iceVal_ofEcs_mono hm e p h
  | .unary op e, p, h => by
    rw [iceVal] at h ⊢
    rcases he : iceVal dm (PEnv.ofEcs ec) e with _ | q
    · rw [he] at h; cases h
    · rw [he] at h; rw [iceVal_ofEcs_mono hm e q he]; exact h
  | .cast tn e, p, h => by
    rw [iceVal] at h ⊢
    rcases he : iceVal dm (PEnv.ofEcs ec) e with _ | q
    · rw [he] at h; split at h <;> simp_all
    · rw [he] at h; rw [iceVal_ofEcs_mono hm e q he]; exact h
  | .binary op a b, p, h => by
    rw [iceVal] at h ⊢
    rcases ha : iceVal dm (PEnv.ofEcs ec) a with _ | qa
    · rw [ha] at h; cases h
    rcases hb : iceVal dm (PEnv.ofEcs ec) b with _ | qb
    · rw [ha, hb] at h; cases h
    rw [ha, hb] at h
    rw [iceVal_ofEcs_mono hm a qa ha, iceVal_ofEcs_mono hm b qb hb]; exact h
  | .cond c a b, p, h => by
    rw [iceVal] at h ⊢
    rcases hc : iceVal dm (PEnv.ofEcs ec) c with _ | qc
    · rw [hc] at h; cases h
    rcases ha : iceVal dm (PEnv.ofEcs ec) a with _ | qa
    · rw [hc, ha] at h; cases h
    rcases hb : iceVal dm (PEnv.ofEcs ec) b with _ | qb
    · rw [hc, ha, hb] at h; cases h
    rw [hc, ha, hb] at h
    rw [iceVal_ofEcs_mono hm c qc hc, iceVal_ofEcs_mono hm a qa ha, iceVal_ofEcs_mono hm b qb hb]
    exact h
  | .const t, p, h => by cases t <;> simpa only [iceVal] using h
  | .sizeofE e, p, h => by
    rw [iceVal] at h ⊢
    rcases he : iceVal dm (PEnv.ofEcs ec) e with _ | q
    · rw [he] at h; cases h
    · rw [he] at h; rw [iceVal_ofEcs_mono hm e q he]; exact h
  | .sizeofT _, p, h | .alignofT _, p, h => by simpa only [iceVal] using h
  | .string _, p, h | .generic .., p, h | .index .., p, h | .call .., p, h | .member .., p, h
  | .postfix .., p, h | .compound .., p, h | .prefix .., p, h
  | .assign .., p, h | .comma .., p, h => by
    simp only [iceVal, reduceCtorEq] at h

theorem ldirect_mono {sz sz' : Ast.Expr → Option Int} (hm : ∀ e v, sz e = some v → sz' e = some v) :
    ∀ {t : CType} {dd : Ast.DirectDecl} {r : String × CType},
    ldirect sz t dd = some r → ldirect sz' t dd = some r
  | t, .array d q e, r, h => by
    cases q with
    | cons _ _ => simp [ldirect] at h
    | nil =>
      cases e with
      | none => cases d <;> simp_all [ldirect]
      | some e =>
        simp only [ldirect] at h ⊢
        rcases he : sz e with _ | v
        · rw [he] at h; cases h
        · rw [he] at h; rw [hm e v he]; dsimp only at h ⊢
          split at h
          · rename_i hv; simp only [hv, ↓reduceIte]; exact ldirect_mono hm h
          · cases h
  | t, .ident _, r, h => h
  | t, .none, r, h | t, .paren _, r, h | t, .func .., r, h => by simp [ldirect] at h

theorem ldeclr_mono {sz sz' : Ast.Expr → Option Int} (hm : ∀ e v, sz e = some v → sz' e = some v)
    {st : String → Option (CompositeKind × String)} {td : String → Option (CType × Bool)}
    {specs : List Ast.Spec} {d : Ast.Declarator} {r : String × CType × Bool}
    (h : ldeclr sz st td specs d = some r) : ldeclr sz' st td specs d = some r := by
  unfold ldeclr at h ⊢
  split at h
  · split at h
    · split at h
      · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
        simp only [*, ↓reduceIte]
        rw [ldirect_mono hm hq]; rfl
      · cases h
    · cases h
  · split at h
    · split at h
      · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
        simp only [*, ↓reduceIte]
        rw [ldirect_mono hm hq]; rfl
      · cases h
    · cases h

/-- A declaration of the fragment declares the same where more
enumeration constants are in scope (§6.7.6.2p1, §6.6p6). -/
theorem ldecl_mono {ec ec' : String → Option Int} (hm : ∀ x v, ec x = some v → ec' x = some v)
    {st : String → Option (CompositeKind × String)} {td : String → Option (CType × Bool)}
    {d : Ast.Decl} {r : String × CType × Bool × Option Ast.Init} (h : ldecl dm ec st td d = some r) :
    ldecl dm ec' st td d = some r := by
  have hs : ∀ e v, lsize dm ec e = some v → lsize dm ec' e = some v := by
    intro e v he
    unfold lsize caseVal at he ⊢
    rcases hl : litSize e with _ | w
    · rw [hl] at he
      simp only [Option.none_or] at he ⊢
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 he
      rw [iceVal_ofEcs_mono dm hm e p hp]; rfl
    · rw [hl] at he; exact he
  unfold ldecl at h ⊢
  split at h
  · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [ldeclr_mono hs hq, Option.map_some]
  · cases h

/-- The identifiers `σ` with the structure and union types of `σ'`, which
has more of them: the types that the text from `σ` to `σ'` declares are
not in scope after it (§6.2.1p4), but they are types of the translation
unit, with their own core tags (`Elab.blockTag`). -/
def PEnv.adopt (σ σ' : PEnv) : PEnv :=
  { σ with tags := σ'.tags, cq := σ'.cq, ntag := σ'.ntag, bits := σ'.bits, flex := σ'.flex }

@[simp] theorem PEnv.adopt_ecs (σ σ' : PEnv) : (σ.adopt σ').ecs = σ.ecs := rfl

/-- The identifiers `σ` as a block is entered: no tag is declared in it
yet (§6.2.1p4). -/
def PEnv.enter (σ : PEnv) : PEnv := { σ with here := [] }

@[simp] theorem PEnv.enter_tags (σ : PEnv) : σ.enter.tags = σ.tags := rfl
@[simp] theorem PEnv.enter_ids (σ : PEnv) : σ.enter.ids = σ.ids := rfl
@[simp] theorem PEnv.enter_ecs (σ : PEnv) : σ.enter.ecs = σ.ecs := rfl
@[simp] theorem PEnv.enter_tds (σ : PEnv) : σ.enter.tds = σ.tds := rfl
@[simp] theorem PEnv.enter_ecsIn (σ : PEnv) (x : String) : σ.enter.ecsIn x = σ.ecsIn x := rfl
@[simp] theorem PEnv.enter_stags (σ : PEnv) : σ.enter.stags = σ.stags := rfl
@[simp] theorem PEnv.enter_cq (σ : PEnv) : σ.enter.cq = σ.cq := rfl
@[simp] theorem PEnv.enter_ret (σ : PEnv) : σ.enter.ret = σ.ret := rfl
@[simp] theorem PEnv.enter_call (σ : PEnv) : σ.enter.call = σ.call := rfl
@[simp] theorem PEnv.enter_ntag (σ : PEnv) : σ.enter.ntag = σ.ntag := rfl
@[simp] theorem PEnv.enter_here (σ : PEnv) : σ.enter.here = [] := rfl

/-- The identifiers `σ` in a block after the declaration `d`, as far as
the types are concerned: the tags it declares (`ltagItem`), and, for the
declaration of an object with static storage duration (`lstatTy`), those
of the type it defines and one more such object (`PEnv.nextStat`). -/
def tagsD (dm : DataModel) (σ : PEnv) (d : Ast.Decl) : PEnv :=
  match ltagOf dm σ d with
  | some σ1 => σ1
  | none =>
    match lstatTy dm σ d with
    | some r => r.1.nextStat
    | none => σ

theorem tagsD_item {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    {o : Option (String × CType × Bool × Option Ast.Init)} (h : ltagItem dm σ d = some (σ1, o)) :
    tagsD dm σ d = σ1 := by
  unfold tagsD; rw [ltagItem_tag h]

/-- A declaration of enumeration constants declares no type, but its tag,
if any (`PEnv.enumTag`). -/
theorem lenumDecl_withTy {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    (h : lenumDecl dm σ d = some σ1) : σ1 = σ1.withTy (tagsD dm σ d) := by
  obtain ⟨o, items, c, rfl, h1⟩ := lenumDecl_some h
  obtain ⟨f, rfl, -⟩ := lenumerators_some h1
  cases o <;> rfl

/-- A typedef declaration declares no tag. -/
theorem tagsD_tdef {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl} (h : ltdefDecl dm σ d = some σ1) :
    tagsD dm σ d = σ := by
  obtain ⟨x, t, c, h1, -⟩ := ltdefDecl_some h
  obtain ⟨specs, ds, rfl, -⟩ := ltdef_some h1
  rfl

/-- What `lstatTy` reads: a declaration with `static` first, and the
definition of a type in it, if any. -/
theorem lstatTy_some {dm : DataModel} {σ σ1 : PEnv} {d d' : Ast.Decl}
    (h : lstatTy dm σ d = some (σ1, d')) :
    ∃ specs ds, d = .decl (.storage "static" :: specs) ds ∧
      ((σ1 = σ ∧ d' = .decl specs ds) ∨
        ∃ pre u o members, (pre = [] ∨ pre = [.qual "const"]) ∧ specs = pre ++ [.su u o members] ∧
          σ.defBlock dm u o members = some σ1 ∧ d' = .decl (pre ++ [.suRef u (tagOf o)]) ds) := by
  unfold lstatTy at h
  split at h
  · obtain ⟨σ2, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2
    exact ⟨_, _, rfl, .inr ⟨[], _, _, _, .inl rfl, rfl, h1, rfl⟩⟩
  · obtain ⟨σ2, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2
    exact ⟨_, _, rfl, .inr ⟨[.qual "const"], _, _, _, .inr rfl, rfl, h1, rfl⟩⟩
  · cases h
    exact ⟨_, _, rfl, .inl ⟨rfl, rfl⟩⟩
  · cases h

theorem lstatDecl_some {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    {r : String × CType × Bool × Option Ast.Init} (h : lstatDecl dm σ d = some (σ1, r)) :
    ∃ d', lstatTy dm σ d = some (σ1, d') ∧ ldecl dm σ1.ecs σ1.stags σ1.tds d' = some r := by
  unfold lstatDecl at h
  split at h
  · rename_i σ2 d' h1
    obtain ⟨r', h2, h3⟩ := Option.map_eq_some_iff.1 h
    cases h3
    exact ⟨d', h1, h2⟩
  · cases h

/-- A declaration with a storage-class specifier first declares no tag as
`ltagOf` has it. -/
theorem ltagOf_storage {dm : DataModel} {σ : PEnv} {k : String} {specs : List Ast.Spec}
    {ds : List Ast.InitDeclarator} : ltagOf dm σ (.decl (.storage k :: specs) ds) = none := rfl

theorem tagsD_stat {dm : DataModel} {σ σ1 : PEnv} {d d' : Ast.Decl}
    (h : lstatTy dm σ d = some (σ1, d')) : tagsD dm σ d = σ1.nextStat := by
  obtain ⟨specs, ds, rfl, -⟩ := lstatTy_some h
  simp only [tagsD, ltagOf_storage, h]

theorem tagsD_enum {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl} (h : lenumDecl dm σ d = some σ1) :
    ∃ o, tagsD dm σ d = σ.enumTag o := by
  obtain ⟨o, items, c, rfl, -⟩ := lenumDecl_some h
  exact ⟨o, rfl⟩

mutual
/-- The identifiers `σ` after the statement `s` with the structure and
union types its blocks declare (`PEnv.adopt`, §6.7.2.3); a statement
whose substatement is not a block is a block too (§6.8.4p3, §6.8.5p5),
but declares nothing there. -/
def tagsS (dm : DataModel) (σ : PEnv) : Ast.Stmt → PEnv
  | .compound items => σ.adopt (tagsI dm σ.enter items)
  | .ifThen _ t | .while _ t | .doWhile t _ | .for _ _ _ t | .labeled _ t | .case _ t
  | .default t | .switch _ t => tagsS dm σ t
  | .ifElse _ t e => tagsS dm (tagsS dm σ t) e
  | .forDecl d _ _ b => σ.adopt (tagsS dm (tagsD dm σ.enter d) b)
  | .expr _ | .goto _ | .continue | .break | .return _ => σ

/-- `tagsS` for block items: the identifiers after them, as far as the
tags are concerned. -/
def tagsI (dm : DataModel) (σ : PEnv) : List Ast.BlockItem → PEnv
  | [] => σ
  | .stmt _ s :: rest => tagsI dm (tagsS dm σ s) rest
  | .decl _ d :: rest => tagsI dm (tagsD dm σ d) rest
end

section
variable {dm : DataModel}

/-! ## Definitions of structure and union types -/

theorem names_sublist (σ : PEnv) : ∀ ms : List LMem,
    (ms.filterMap LMem.name?).Sublist (ms.flatMap (LMem.names σ))
  | [] => List.Sublist.slnil
  | .plain x t c :: ms => by
    simpa [LMem.name?, LMem.names] using names_sublist σ ms
  | .bits x k w c :: ms => by
    cases x with
    | none =>
      simp only [List.filterMap_cons, LMem.name?, LMem.names, List.flatMap_cons, Option.toList,
        List.nil_append]
      exact names_sublist σ ms
    | some y => simpa [LMem.name?, LMem.names] using names_sublist σ ms
  | .anon t c :: ms => by
    simp only [List.filterMap_cons, LMem.name?, List.flatMap_cons]
    exact (names_sublist σ ms).trans (List.sublist_append_right _ _)
  | .flex x t c :: ms => by
    simpa [LMem.name?, LMem.names] using names_sublist σ ms

theorem defCore_some {σ σ1 : PEnv} {k : CompositeKind} {y c : String}
    {ms : List LMem} (h : σ.defCore dm k y c ms = some σ1) :
    implTag c = false ∧
    (∀ m ∈ ms, lmemOk dm σ.tags m = true) ∧ (ms.filterMap LMem.name?).Nodup ∧
    ∃ p E, lpack dm σ.tags (k == .union) {} ms = some p ∧
      TypeEnv.define dm σ.tags { kind := k, tag := c, members := p.final, align := p.align } =
        some E ∧
      σ1 = { σ with
        tags := E
        stags := fun z => if z = y then some (k, c) else σ.stags z
        cq := fun k' tg f =>
          if k' = k ∧ tg = c then (((plainsOf ms).lookup f).map (·.2)).getD false || p.cqs.contains f
          else σ.cq k' tg f
        bits := if p.bfs.isEmpty then σ.bits else ((k, c), p.bfs) :: σ.bits
        flex := flexEntry dm σ.tags k c p ++ σ.flex } := by
  unfold PEnv.defCore at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
    split at h
    · rename_i p hp
      obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨hc.1.1.1, hc.1.1.2, (names_sublist σ ms).nodup hc.1.2, p, E, hp, hE, rfl⟩
    · cases h
  · cases h

/-- The shape of the member declarations of a definition with a
flexible array member (`flexShape`, §6.7.2.1p3, p18). -/
theorem defCore_flex {σ σ1 : PEnv} {k : CompositeKind} {y c : String}
    {ms : List LMem} (h : σ.defCore dm k y c ms = some σ1) :
    flexShape σ k ms = true ∧ (ms.flatMap (LMem.names σ)).Nodup := by
  unfold PEnv.defCore at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.2, hc.1.2⟩
  · cases h

/-- What `lfields` reads from one member declaration (§6.7.2.1p1): the
identifiers in scope after it, with the type it defines, if any
(§6.2.1p4), and its member. -/
def lfstep (dm : DataModel) (blk : Bool) (σ : PEnv) : Ast.StructDecl → Option (PEnv × LMem)
  | .field specs ds =>
    match (match specs with
      | [.su u tag ms] =>
        (ldefine dm blk σ u tag ms).map fun σ1 => (σ1, Ast.StructDecl.field [.suRef u (tagOf tag)] ds)
      | [.qual "const", .su u tag ms] =>
        (ldefine dm blk σ u tag ms).map fun σ1 =>
          (σ1, Ast.StructDecl.field [.qual "const", .suRef u (tagOf tag)] ds)
      | _ => some (σ, .field specs ds)) with
    | some (σ1, d) =>
      match lfield (lsize dm (if blk then fun _ => none else σ1.ecs)) σ1.stags (if blk then fun _ => none else σ1.tds) d with
      | some m => if lmemOk dm σ1.tags m && (!blk || m.inBlock) then some (σ1, m) else none
      | none => none
    | none => none
  | .assert .. => none

theorem lfields_cons_eq (blk : Bool) (σ : PEnv) (d : Ast.StructDecl) (rest : List Ast.StructDecl) :
    lfields dm blk σ (d :: rest) =
      (lfstep dm blk σ d).bind fun r => (lfields dm blk r.1 rest).map fun r' => (r'.1, r.2 :: r'.2) := by
  cases d with
  | assert => simp [lfields, lfstep]
  | field specs ds =>
    have hsimp : ∀ (σ1 : PEnv) (d : Ast.StructDecl), (match lfield (lsize dm (if blk then fun _ => none else σ1.ecs)) σ1.stags (if blk then fun _ => none else σ1.tds) d with
        | some m => if lmemOk dm σ1.tags m && (!blk || m.inBlock) then
            (lfields dm blk σ1 rest).map fun (r : PEnv × List LMem) => (r.1, m :: r.2) else none
        | none => none) = ((match lfield (lsize dm (if blk then fun _ => none else σ1.ecs)) σ1.stags (if blk then fun _ => none else σ1.tds) d with
          | some m => if lmemOk dm σ1.tags m && (!blk || m.inBlock) then some (σ1, m) else none
          | none => none).bind fun (r : PEnv × LMem) =>
            (lfields dm blk r.1 rest).map fun (r' : PEnv × List LMem) => (r'.1, r.2 :: r'.2)) := by
      intro σ1 d
      cases lfield (lsize dm (if blk then fun _ => none else σ1.ecs)) σ1.stags (if blk then fun _ => none else σ1.tds) d with
      | none => rfl
      | some m => simp only; split <;> simp
    by_cases hn : ∃ u tag ms, specs = [.su u tag ms]
    · obtain ⟨u, tag, ms, rfl⟩ := hn
      rw [lfields.eq_2]
      simp only [lfstep]
      cases ldefine dm blk σ u tag ms with
      | none => rfl
      | some σ1 => exact hsimp σ1 _
    by_cases hq : ∃ u tag ms, specs = [.qual "const", .su u tag ms]
    · obtain ⟨u, tag, ms, rfl⟩ := hq
      rw [lfields.eq_3]
      simp only [lfstep]
      cases ldefine dm blk σ u tag ms with
      | none => rfl
      | some σ1 => exact hsimp σ1 _
    · rw [lfields.eq_4 _ _ _ _ _ _ (fun u tag ms h => hn ⟨u, tag, ms, h⟩)
        (fun u tag ms h => hq ⟨u, tag, ms, h⟩)]
      simp only [lfstep]
      have e : (match specs with
          | [.su u tag ms] =>
            (ldefine dm blk σ u tag ms).map fun σ1 => (σ1, Ast.StructDecl.field [.suRef u (tagOf tag)] ds)
          | [.qual "const", .su u tag ms] =>
            (ldefine dm blk σ u tag ms).map fun σ1 =>
              (σ1, Ast.StructDecl.field [.qual "const", .suRef u (tagOf tag)] ds)
          | _ => some (σ, .field specs ds)) = some (σ, .field specs ds) := by
        split
        · rename_i u tag ms
          exact absurd ⟨u, tag, ms, rfl⟩ hn
        · rename_i u tag ms
          exact absurd ⟨u, tag, ms, rfl⟩ hq
        · rfl
      rw [e]
      exact hsimp σ _

/-- The specifiers before the definition of a structure or union type in a
member declaration of the fragment (`lfields`): none, or `const`
(§6.7.3). -/
def SuPre (pre : List Ast.Spec) : Prop := pre = [] ∨ pre = [.qual "const"]

/-- What `lfields` reads from a member declaration: a member declaration
of the fragment, or one that defines a type (`ldefine`) and declares a
member of it, as with its name. -/
theorem lfstep_some {blk : Bool} {σ σ1 : PEnv} {d : Ast.StructDecl} {m : LMem}
    (h : lfstep dm blk σ d = some (σ1, m)) :
    ∃ d', lfield (lsize dm (if blk then fun _ => none else σ1.ecs)) σ1.stags (if blk then fun _ => none else σ1.tds) d' = some m ∧ lmemOk dm σ1.tags m = true ∧
      (blk = true → m.inBlock = true) ∧
      ((σ1 = σ ∧ d' = d) ∨ ∃ u tag members ds pre, SuPre pre ∧ d = .field (pre ++ [.su u tag members]) ds ∧
        ldefine dm blk σ u tag members = some σ1 ∧ d' = .field (pre ++ [.suRef u (tagOf tag)]) ds) := by
  cases d with
  | assert => simp [lfstep] at h
  | field specs ds =>
  have key : ∀ σ1 d', (match specs with
      | [.su u tag ms] =>
        (ldefine dm blk σ u tag ms).map fun σ1 => (σ1, Ast.StructDecl.field [.suRef u (tagOf tag)] ds)
      | [.qual "const", .su u tag ms] =>
        (ldefine dm blk σ u tag ms).map fun σ1 =>
          (σ1, Ast.StructDecl.field [.qual "const", .suRef u (tagOf tag)] ds)
      | _ => some (σ, .field specs ds)) = some (σ1, d') →
      ((σ1 = σ ∧ d' = .field specs ds) ∨ ∃ u tag members ds' pre, SuPre pre ∧ Ast.StructDecl.field specs ds =
        .field (pre ++ [.su u tag members]) ds' ∧
        ldefine dm blk σ u tag members = some σ1 ∧ d' = .field (pre ++ [.suRef u (tagOf tag)]) ds') := by
    intro σ1 d' hst
    split at hst
    · rename_i u tag members
      obtain ⟨σ1', h1, he⟩ := Option.map_eq_some_iff.1 hst
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .inr ⟨u, tag, members, ds, [], .inl rfl, rfl, h1, rfl⟩
    · rename_i u tag members
      obtain ⟨σ1', h1, he⟩ := Option.map_eq_some_iff.1 hst
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .inr ⟨u, tag, members, ds, [.qual "const"], .inr rfl, rfl, h1, rfl⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      exact .inl ⟨rfl, rfl⟩
  simp only [lfstep] at h
  generalize hst : (match specs with
      | [.su u tag ms] =>
        (ldefine dm blk σ u tag ms).map fun σ1 => (σ1, Ast.StructDecl.field [.suRef u (tagOf tag)] ds)
      | [.qual "const", .su u tag ms] =>
        (ldefine dm blk σ u tag ms).map fun σ1 =>
          (σ1, Ast.StructDecl.field [.qual "const", .suRef u (tagOf tag)] ds)
      | _ => some (σ, .field specs ds)) = o at h
  rcases o with _ | ⟨σ1', d'⟩
  · cases h
  · simp only at h
    rcases hm : lfield (lsize dm (if blk then fun _ => none else σ1'.ecs)) σ1'.stags (if blk then fun _ => none else σ1'.tds) d' with _ | m'
    · rw [hm] at h; cases h
    · rw [hm] at h
      simp only at h
      split at h
      · rename_i hok
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
        exact ⟨d', hm, hok.1, fun hb => hok.2.resolve_left (by simp [hb]), key _ d' hst⟩
      · cases h

/-- What `lfields` reads from a member declaration and those after it. -/
theorem lfields_cons {blk : Bool} {σ σ2 : PEnv} {d : Ast.StructDecl}
    {rest : List Ast.StructDecl} {ms : List LMem} (h : lfields dm blk σ (d :: rest) = some (σ2, ms)) :
    ∃ σ1 m ms', lfstep dm blk σ d = some (σ1, m) ∧
      lfields dm blk σ1 rest = some (σ2, ms') ∧ ms = m :: ms' := by
  rw [lfields_cons_eq] at h
  obtain ⟨⟨σ1, m⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨σ3, ms'⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h2
  simp only [Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  exact ⟨σ1, m, ms', h1, h3, rfl⟩

theorem lfields_append (blk : Bool) :
    ∀ (σ : PEnv) (l1 l2 : List Ast.StructDecl),
    lfields dm blk σ (l1 ++ l2) = (lfields dm blk σ l1).bind fun r =>
      (lfields dm blk r.1 l2).map fun r' => (r'.1, r.2 ++ r'.2)
  | σ, [], l2 => by
    simp only [List.nil_append, lfields, Option.bind_some, List.nil_append]
    cases lfields dm blk σ l2 <;> simp
  | σ, d :: l1, l2 => by
    rw [List.cons_append, lfields_cons_eq, lfields_cons_eq]
    cases lfstep dm blk σ d with
    | none => rfl
    | some r =>
      simp only [Option.bind_some, lfields_append blk r.1 l1 l2]
      cases lfields dm blk r.1 l1 with
      | none => rfl
      | some r1 =>
        simp only [Option.bind_some, Option.map_some]
        cases lfields dm blk r1.1 l2 <;> simp

/-- What `ldefine` reads: the identifiers `σ0` as the member list begins,
of the same identifiers and types as `σ`, its members, and the type it
then completes, which the name `y` names, of the core tag `c`. -/
theorem ldefine_some {blk : Bool} {σ σ1 : PEnv} {u : Bool} {tag : Option String}
    {members : List Ast.StructDecl} (h : ldefine dm blk σ u tag members = some σ1) :
    ∃ σ0 y c σ' ms, lfields dm blk σ0 members = some (σ', ms) ∧
      σ'.defCore dm (if u then .union else .struct) y c ms = some σ1 ∧
      σ0.ids = σ.ids ∧ σ0.ret = σ.ret ∧ σ0.call = σ.call ∧ σ0.tags = σ.tags ∧ σ0.cq = σ.cq ∧
      σ0.bits = σ.bits ∧ σ.ntag ≤ σ0.ntag ∧ y = tagOf tag ∧ σ0.sigs = σ.sigs := by
  cases tag with
  | some x =>
    cases blk
    · simp only [ldefine, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · split at h
        · rename_i σ' ms hf
          exact ⟨_, _, _, σ', ms, hf, h, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl⟩
        · cases h
      · cases h
    · simp only [ldefine, ↓reduceIte] at h
      split at h
      · cases h
      · split at h
        · rename_i σ' ms hf
          exact ⟨_, _, _, σ', ms, hf, h, rfl, rfl, rfl, rfl, rfl, rfl, by simp [PEnv.openTag], rfl, rfl⟩
        · cases h
  | none =>
    unfold ldefine at h
    split at h
    · rename_i σ' ms hf
      exact ⟨_, _, _, σ', ms, hf, h, rfl, rfl, rfl, rfl, rfl, rfl, by simp [PEnv.openTag], rfl, rfl⟩
    · cases h

mutual
/-- A definition of a structure or union type declares no identifier
(§6.7.2.3p6), even with the types its members define. -/
theorem ldefine_ids : ∀ {blk : Bool} {σ σ1 : PEnv} {u : Bool} {tag : Option String}
    {members : List Ast.StructDecl}, ldefine dm blk σ u tag members = some σ1 →
    σ1.ids = σ.ids ∧ σ1.ret = σ.ret ∧ σ1.call = σ.call ∧ σ1.sigs = σ.sigs
  | blk, σ, σ1, u, tag, members, h => by
    obtain ⟨σ0, y, c, σ', ms, hf, hd, h1, h2, h3, -, -, -, -, -, h4⟩ := ldefine_some h
    obtain ⟨_, _, _, p, E, _, _, rfl⟩ := defCore_some hd
    have := lfields_ids hf
    exact ⟨this.1.trans h1, this.2.1.trans h2, this.2.2.1.trans h3, this.2.2.2.trans h4⟩

theorem lfields_ids : ∀ {blk : Bool} {σ σ2 : PEnv} {members : List Ast.StructDecl}
    {ms : List LMem}, lfields dm blk σ members = some (σ2, ms) →
    σ2.ids = σ.ids ∧ σ2.ret = σ.ret ∧ σ2.call = σ.call ∧ σ2.sigs = σ.sigs
  | blk, σ, σ2, [], ms, h => by
    simp only [lfields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl⟩
  | blk, σ, σ2, d :: rest, ms, h => by
    obtain ⟨σ1, m, ms', hs, hr, -⟩ := lfields_cons h
    have h2 := lfields_ids hr
    obtain ⟨d', -, -, -, hd⟩ := lfstep_some hs
    rcases hd with ⟨rfl, -⟩ | ⟨u, tag, members, ds, pre, hpre, rfl, h1, -⟩
    · exact h2
    rcases hpre with rfl | rfl <;>
    · have h1' := ldefine_ids h1
      exact ⟨h2.1.trans h1'.1, h2.2.1.trans h1'.2.1, h2.2.2.1.trans h1'.2.2.1,
        h2.2.2.2.trans h1'.2.2.2⟩
end

/-- Without flexible array members in the member declarations, the
layout has none. -/
theorem lpack_noFlex (dm : DataModel) (E : TypeEnv) (u : Bool) :
    ∀ (p : LPack) (ms : List LMem) (q : LPack), (∀ m ∈ ms, m.isFlex = false) →
      lpack dm E u p ms = some q → q.flex = p.flex
  | p, [], q, _, h => by simp only [lpack, Option.some.injEq] at h; rw [h]
  | p, .plain x t c :: ms, q, hb, h => by
    simp only [lpack] at h
    split at h
    · rw [lpack_noFlex dm E u _ ms q (fun m hm => hb m (List.mem_cons_of_mem _ hm)) h]
      unfold LPack.close; split <;> (try split) <;> rfl
    · cases h
  | p, .anon t c :: ms, q, hb, h => by
    simp only [lpack] at h
    split at h
    · rw [lpack_noFlex dm E u _ ms q (fun m hm => hb m (List.mem_cons_of_mem _ hm)) h]
      unfold LPack.close; split <;> (try split) <;> rfl
    · cases h
  | p, .bits x k w c :: ms, q, hb, h => by
    simp only [lpack] at h
    have hb' := fun m hm => hb m (List.mem_cons_of_mem _ hm)
    by_cases hu : u = true
    · rw [if_pos hu] at h
      by_cases hw : w = 0
      · rw [if_pos hw] at h
        exact lpack_noFlex dm E u _ ms q hb' h
      · rw [if_neg hw] at h
        rcases x with _ | y
        · cases h
        · exact (lpack_noFlex dm E u _ ms q hb' h :)
    rw [if_neg hu] at h
    split at h
    · rw [lpack_noFlex dm E u _ ms q hb' h]
    · rw [lpack_noFlex dm E u _ ms q hb' h]
      rcases x with _ | y <;> rfl
  | p, .flex .. :: ms, q, hb, h => by
    have := hb _ List.mem_cons_self
    simp [LMem.isFlex] at this

/-- A member declaration in a block is no flexible array member (`LMem.inBlock`). -/
theorem lfields_inBlock : ∀ {σ σ2 : PEnv} {members : List Ast.StructDecl}
    {ms : List LMem}, lfields dm true σ members = some (σ2, ms) → ∀ m ∈ ms, m.inBlock = true
  | σ, σ2, [], ms, h => by
    simp only [lfields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact fun _ h => (by cases h)
  | σ, σ2, d :: rest, ms, h => by
    obtain ⟨σ1, m, ms', hs, hr, rfl⟩ := lfields_cons h
    obtain ⟨d', -, -, hib, -⟩ := lfstep_some hs
    intro m' hm'
    rcases List.mem_cons.1 hm' with rfl | hm'
    · exact hib rfl
    · exact lfields_inBlock hr m' hm'

mutual
/-- A definition in a block keeps the tags declared in the block before
(§6.2.1p4): they stay declared there, and name the same types, but for
`tagOf none`, which a definition without a tag declares again. -/
theorem ldefine_here : ∀ {σ σ1 : PEnv} {u : Bool} {tag : Option String}
    {members : List Ast.StructDecl}, ldefine dm true σ u tag members = some σ1 →
    (∀ z ∈ σ.here, z ∈ σ1.here ∧ (z ≠ Elab.anonTag → σ1.stags z = σ.stags z)) ∧
      σ.ntag < σ1.ntag
  | σ, σ1, u, tag, members, h => by
    cases tag with
    | some x =>
      simp only [ldefine, ↓reduceIte] at h
      split at h
      · cases h
      rename_i hx
      split at h
      · rename_i σ' ms hf
        obtain ⟨-, -, -, p, E, -, -, rfl⟩ := defCore_some h
        obtain ⟨H, hn⟩ := lfields_here hf
        refine ⟨fun z hz => ?_, by simp only [PEnv.openTag] at hn; show σ.ntag < σ'.ntag; omega⟩
        have hzx : z ≠ x := fun e => hx (.inl (e ▸ hz))
        obtain ⟨h1, h2⟩ := H z (by simp [PEnv.openTag, hz])
        refine ⟨h1, fun hza => ?_⟩
        simp only [hzx, ↓reduceIte]
        rw [h2 hza]
        simp [PEnv.openTag, hzx]
      · cases h
    | none =>
      unfold ldefine at h
      split at h
      · rename_i σ' ms hf
        obtain ⟨-, -, -, p, E, -, -, rfl⟩ := defCore_some h
        obtain ⟨H, hn⟩ := lfields_here hf
        refine ⟨fun z hz => ?_, by simp only [PEnv.openTag] at hn; show σ.ntag < σ'.ntag; omega⟩
        obtain ⟨h1, h2⟩ := H z (by simp [PEnv.openTag, hz])
        refine ⟨h1, fun hza => ?_⟩
        simp only [hza, ↓reduceIte]
        rw [h2 hza]
        simp [PEnv.openTag, hza]
      · cases h

theorem lfields_here : ∀ {σ σ2 : PEnv} {members : List Ast.StructDecl}
    {ms : List LMem}, lfields dm true σ members = some (σ2, ms) →
    (∀ z ∈ σ.here, z ∈ σ2.here ∧ (z ≠ Elab.anonTag → σ2.stags z = σ.stags z)) ∧
      σ.ntag ≤ σ2.ntag
  | σ, σ2, [], ms, h => by
    simp only [lfields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun z hz => ⟨hz, fun _ => rfl⟩, Nat.le_refl _⟩
  | σ, σ2, d :: rest, ms, h => by
    obtain ⟨σ1, m, ms', hs, hr, -⟩ := lfields_cons h
    obtain ⟨H2, hn2⟩ := lfields_here hr
    obtain ⟨d', -, -, -, hd⟩ := lfstep_some hs
    rcases hd with ⟨rfl, -⟩ | ⟨u, tag, members, ds, pre, hpre, rfl, h1, -⟩
    · exact ⟨H2, hn2⟩
    rcases hpre with rfl | rfl <;>
    · obtain ⟨H1, hn1⟩ := ldefine_here h1
      refine ⟨fun z hz => ?_, by omega⟩
      obtain ⟨a1, b1⟩ := H1 z hz
      obtain ⟨a2, b2⟩ := H2 z a1
      exact ⟨a2, fun hza => (b2 hza).trans (b1 hza)⟩
end

end

theorem PEnv.withTy_withTy (σ τ ρ : PEnv) : (σ.withTy τ).withTy ρ = σ.withTy ρ := rfl

theorem PEnv.fwdTag_withTy (σ τ : PEnv) (k : CompositeKind) (x : String) :
    (σ.withTy τ).fwdTag k x = σ.withTy (τ.fwdTag k x) := by
  unfold PEnv.fwdTag
  by_cases h : x ∈ τ.here
  · simp only [PEnv.withTy_here, h, ite_true]
  · simp only [PEnv.withTy_here, h, ite_false]; rfl

theorem PEnv.freshTag_withTy (σ τ : PEnv) (k : CompositeKind) (x : String) :
    (σ.withTy τ).freshTag k x = σ.withTy (τ.freshTag k x) := rfl

theorem PEnv.fwdTag_fresh {σ : PEnv} {k : CompositeKind} {x : String} (h : x ∉ σ.here) :
    σ.fwdTag k x = σ.freshTag k x := by
  simp only [PEnv.fwdTag, h, ite_false]; rfl

theorem PEnv.defineTag_withTy (dm : DataModel) (σ τ : PEnv) (k : CompositeKind) (c : String)
    (ms : List (String × CType × Bool)) :
    (σ.withTy τ).defineTag dm k c ms = (τ.defineTag dm k c ms).map σ.withTy := by
  unfold PEnv.defineTag
  simp only [PEnv.withTy_tags]
  by_cases h : (!implTag c && ms.all fun m => objTy τ.tags m.2.1 && !Elab.isRunMember m.1 &&
      !m.1.startsWith ".") = true
  · simp only [h, ite_true]
    cases TypeEnv.define dm τ.tags _ <;> rfl
  · simp only [h, Bool.false_eq_true, ite_false]; rfl

theorem PEnv.defAgain_withTy (dm : DataModel) (σ τ : PEnv) (k : CompositeKind) (x : String)
    (members : List Ast.StructDecl) :
    (σ.withTy τ).defAgain dm k x members = (τ.defAgain dm k x members).map σ.withTy := by
  unfold PEnv.defAgain
  simp only [PEnv.withTy_stags]
  split
  · split
    · rw [PEnv.defineTag_withTy]
    · rfl
  · rfl

theorem PEnv.openTag_withTy (σ τ : PEnv) (y : String) (k : CompositeKind) (c : String) :
    (σ.withTy τ).openTag y k c = σ.withTy (τ.openTag y k c) := rfl

theorem PEnv.srcNames_withTy (σ τ : PEnv) : (σ.withTy τ).srcNames = τ.srcNames := by
  funext n t
  induction n generalizing t with
  | zero => simp [PEnv.srcNames]
  | succ n ih => cases t <;> simp [PEnv.srcNames, PEnv.srcFields, ih]

theorem PEnv.flexIn_withTy (σ τ : PEnv) : (σ.withTy τ).flexIn = τ.flexIn := by
  funext n t
  induction n generalizing t with
  | zero => simp [PEnv.flexIn]
  | succ n ih => cases t <;> simp [PEnv.flexIn, ih]

theorem flexShape_withTy (σ τ : PEnv) : flexShape (σ.withTy τ) = flexShape τ := by
  have hn : LMem.names (σ.withTy τ) = LMem.names τ := by
    funext m; cases m <;> simp only [LMem.names, PEnv.srcNames_withTy]
  funext k ms
  simp only [flexShape, hn, PEnv.flexIn_withTy]

theorem PEnv.defCore_withTy (dm : DataModel) (σ τ : PEnv) (k : CompositeKind) (y c : String)
    (ms : List LMem) :
    (σ.withTy τ).defCore dm k y c ms = (τ.defCore dm k y c ms).map σ.withTy := by
  have hn : LMem.names (σ.withTy τ) = LMem.names τ := by
    funext m; cases m <;> simp only [LMem.names, PEnv.srcNames_withTy]
  unfold PEnv.defCore
  simp only [PEnv.withTy_tags, hn, flexShape_withTy]
  split
  · split
    · cases TypeEnv.define dm τ.tags _ <;> rfl
    · rfl
  · rfl

theorem lfstep_field (dm : DataModel) (blk : Bool) (σ : PEnv) (specs : List Ast.Spec)
    (ds : List Ast.StructDeclarator) :
    lfstep dm blk σ (.field specs ds) = (match specs with
      | [.su u tag ms] =>
        (ldefine dm blk σ u tag ms).map fun σ1 => (σ1, Ast.StructDecl.field [.suRef u (tagOf tag)] ds)
      | [.qual "const", .su u tag ms] =>
        (ldefine dm blk σ u tag ms).map fun σ1 =>
          (σ1, Ast.StructDecl.field [.qual "const", .suRef u (tagOf tag)] ds)
      | _ => some (σ, .field specs ds)).bind fun r =>
        match lfield (lsize dm (if blk then fun _ => none else r.1.ecs)) r.1.stags (if blk then fun _ => none else r.1.tds) r.2 with
        | some m => if lmemOk dm r.1.tags m && (!blk || m.inBlock) then some (r.1, m) else none
        | none => none := by
  simp only [lfstep]
  split <;> rename_i heq <;> simp only [heq, Option.bind_some, Option.bind_none]

mutual
/-- A definition in a block reads only the tags and the types of the
identifiers in scope. -/
theorem ldefine_withTy (dm : DataModel) : ∀ (σ τ : PEnv) (u : Bool) (o : Option String)
    (members : List Ast.StructDecl),
    ldefine dm true (σ.withTy τ) u o members = (ldefine dm true τ u o members).map σ.withTy
  | σ, τ, u, some x, members => by
    by_cases hx : x ∈ τ.here ∨ '.' ∈ x.toList
    · simp only [ldefine, ↓reduceIte, PEnv.withTy_here, hx, Option.map_none]
    · simp only [ldefine, ↓reduceIte, PEnv.withTy_here, hx]
      rw [show ({ σ.withTy τ with ntag := (σ.withTy τ).ntag + 1, here := x :: τ.here } : PEnv).openTag x
          (if u then .union else .struct) (Elab.blockTag x (σ.withTy τ).ntag) =
          σ.withTy (({ τ with ntag := τ.ntag + 1, here := x :: τ.here } : PEnv).openTag x
          (if u then .union else .struct) (Elab.blockTag x τ.ntag)) from rfl, lfields_withTy]
      cases lfields dm true _ members with
      | none => rfl
      | some r => exact PEnv.defCore_withTy dm σ r.1 _ _ _ r.2
  | σ, τ, u, none, members => by
    simp only [ldefine, ↓reduceIte, PEnv.withTy_here]
    rw [show ({ σ.withTy τ with ntag := (σ.withTy τ).ntag + 1, here := Elab.anonTag :: τ.here } : PEnv).openTag
          Elab.anonTag (if u then .union else .struct) (Elab.blockTag Elab.anonTag (σ.withTy τ).ntag) =
          σ.withTy (({ τ with ntag := τ.ntag + 1, here := Elab.anonTag :: τ.here } : PEnv).openTag
          Elab.anonTag (if u then .union else .struct) (Elab.blockTag Elab.anonTag τ.ntag)) from rfl,
      lfields_withTy]
    cases lfields dm true _ members with
    | none => rfl
    | some r => exact PEnv.defCore_withTy dm σ r.1 _ _ _ r.2

theorem lfields_withTy (dm : DataModel) : ∀ (σ τ : PEnv) (members : List Ast.StructDecl),
    lfields dm true (σ.withTy τ) members =
      (lfields dm true τ members).map fun (r : PEnv × List LMem) => (σ.withTy r.1, r.2)
  | σ, τ, [] => by simp [lfields]
  | σ, τ, .assert .. :: _ => by simp [lfields]
  | σ, τ, .field specs ds :: rest => by
    rw [lfields_cons_eq, lfields_cons_eq]
    have hs : (match specs with
        | [.su u tag ms] =>
          (ldefine dm true (σ.withTy τ) u tag ms).map fun σ1 =>
            (σ1, Ast.StructDecl.field [.suRef u (tagOf tag)] ds)
        | [.qual "const", .su u tag ms] =>
          (ldefine dm true (σ.withTy τ) u tag ms).map fun σ1 =>
            (σ1, Ast.StructDecl.field [.qual "const", .suRef u (tagOf tag)] ds)
        | _ => some (σ.withTy τ, .field specs ds)) = (match specs with
        | [.su u tag ms] =>
          (ldefine dm true τ u tag ms).map fun σ1 => (σ1, Ast.StructDecl.field [.suRef u (tagOf tag)] ds)
        | [.qual "const", .su u tag ms] =>
          (ldefine dm true τ u tag ms).map fun σ1 =>
            (σ1, Ast.StructDecl.field [.qual "const", .suRef u (tagOf tag)] ds)
        | _ => some (τ, .field specs ds)).map fun (r : PEnv × Ast.StructDecl) => (σ.withTy r.1, r.2) := by
      split
      · rename_i u tag ms
        rw [ldefine_withTy dm σ τ u tag ms]
        cases ldefine dm true τ u tag ms <;> rfl
      · rename_i u tag ms
        rw [ldefine_withTy dm σ τ u tag ms]
        cases ldefine dm true τ u tag ms <;> rfl
      · rfl
    rw [lfstep_field, lfstep_field, hs]
    simp only [Option.bind_map, Option.map_bind, Option.bind_assoc]
    congr 1
    funext r
    obtain ⟨σ1, d⟩ := r
    simp only [Function.comp_def, PEnv.withTy_stags, PEnv.withTy_tags, ↓reduceIte]
    cases lfield (lsize dm fun _ => none) σ1.stags (fun _ => none) d with
    | none => rfl
    | some m =>
      simp only
      by_cases hc : (lmemOk dm σ1.tags m && (!true || m.inBlock)) = true
      · simp only [hc, ↓reduceIte, Option.bind_some, lfields_withTy dm σ σ1 rest, Option.map_map]
        rfl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.bind_none, Option.map_none]
end

theorem PEnv.defBlock_withTy (dm : DataModel) (σ τ : PEnv) (u : Bool) (x : Option String)
    (members : List Ast.StructDecl) :
    (σ.withTy τ).defBlock dm u x members = (τ.defBlock dm u x members).map σ.withTy := by
  unfold PEnv.defBlock
  cases x with
  | some x =>
    by_cases hx : x ∈ τ.here
    · simp only [PEnv.withTy_here, hx, ↓reduceIte]
      exact PEnv.defAgain_withTy dm σ τ _ x members
    · simp only [PEnv.withTy_here, hx, ↓reduceIte]
      exact ldefine_withTy dm σ τ u (some x) members
  | none => exact ldefine_withTy dm σ τ u none members

theorem PEnv.fwdTag_eq (σ : PEnv) (k : CompositeKind) (x : String) :
    σ.fwdTag k x = σ.withTy (σ.fwdTag k x) := by
  conv => lhs; rw [← PEnv.withTy_self σ]
  exact PEnv.fwdTag_withTy σ σ k x

@[simp] theorem PEnv.fwdTag_ids (σ : PEnv) (k : CompositeKind) (x : String) :
    (σ.fwdTag k x).ids = σ.ids := by rw [PEnv.fwdTag_eq]; rfl
@[simp] theorem PEnv.fwdTag_ret (σ : PEnv) (k : CompositeKind) (x : String) :
    (σ.fwdTag k x).ret = σ.ret := by rw [PEnv.fwdTag_eq]; rfl
@[simp] theorem PEnv.fwdTag_call (σ : PEnv) (k : CompositeKind) (x : String) :
    (σ.fwdTag k x).call = σ.call := by rw [PEnv.fwdTag_eq]; rfl

theorem PEnv.defBlock_eq {dm : DataModel} {σ σ1 : PEnv} {u : Bool} {x : Option String}
    {members : List Ast.StructDecl} (h : σ.defBlock dm u x members = some σ1) :
    σ1 = σ.withTy σ1 := by
  have h2 := PEnv.defBlock_withTy dm σ σ u x members
  rw [PEnv.withTy_self, h] at h2
  simp only [Option.map_some, Option.some.injEq] at h2
  exact h2

theorem PEnv.defBlock_ret {dm : DataModel} {σ σ1 : PEnv} {u : Bool} {x : Option String}
    {members : List Ast.StructDecl} (h : σ.defBlock dm u x members = some σ1) : σ1.ret = σ.ret := by
  rw [PEnv.defBlock_eq h]; rfl

theorem PEnv.defBlock_ids {dm : DataModel} {σ σ1 : PEnv} {u : Bool} {x : Option String}
    {members : List Ast.StructDecl} (h : σ.defBlock dm u x members = some σ1) : σ1.ids = σ.ids := by
  rw [PEnv.defBlock_eq h]; rfl

@[simp] theorem PEnv.fwdTag_ecs (σ : PEnv) (k : CompositeKind) (x : String) :
    (σ.fwdTag k x).ecs = σ.ecs := by unfold PEnv.ecs; rw [PEnv.fwdTag_ids]

theorem PEnv.defBlock_ecs {dm : DataModel} {σ σ1 : PEnv} {u : Bool} {x : Option String}
    {members : List Ast.StructDecl} (h : σ.defBlock dm u x members = some σ1) : σ1.ecs = σ.ecs := by
  unfold PEnv.ecs; rw [PEnv.defBlock_ids h]

theorem PEnv.defBlock_call {dm : DataModel} {σ σ1 : PEnv} {u : Bool} {x : Option String}
    {members : List Ast.StructDecl} (h : σ.defBlock dm u x members = some σ1) :
    σ1.call = σ.call := by
  rw [PEnv.defBlock_eq h]; rfl

theorem ltagItem_withTy (dm : DataModel) (σ τ : PEnv) (d : Ast.Decl) (he : σ.ecs = τ.ecs) :
    ltagItem dm (σ.withTy τ) d = (ltagItem dm τ d).map fun r => (σ.withTy r.1, r.2) := by
  unfold ltagItem
  split
  · simp [PEnv.fwdTag_withTy]
  · rw [PEnv.defBlock_withTy]
    rcases hd : τ.defBlock dm _ _ _ with _ | σ1
    · rfl
    · simp only [Option.map_some]
      split <;> simp_all
      subst_vars
      rw [PEnv.withTy_stags, show (σ.withTy σ1).ecs = σ1.ecs by
        rw [PEnv.defBlock_ecs hd, ← he]; rfl]
      cases ldecl dm σ1.ecs σ1.stags (fun _ => none) _ <;> rfl
  · rfl

/-- A declaration of a tag declares no ordinary identifier (§6.2.3p1). -/
theorem ltagItem_ids {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    {o : Option (String × CType × Bool × Option Ast.Init)} (h : ltagItem dm σ d = some (σ1, o)) :
    σ1.ids = σ.ids := by
  have h2 := ltagItem_withTy dm σ σ d rfl
  rw [PEnv.withTy_self, h] at h2
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
  rw [h2.1]; rfl

/-- The type that the declaration of an object with static storage
duration defines, if any, changes only the types and the tags. -/
theorem lstatTy_eq {dm : DataModel} {σ σ1 : PEnv} {d d' : Ast.Decl}
    (h : lstatTy dm σ d = some (σ1, d')) : σ1 = σ.withTy σ1 := by
  obtain ⟨specs, ds, -, ⟨rfl, -⟩ | ⟨pre, u, o, members, -, -, hb, -⟩⟩ := lstatTy_some h
  · rfl
  · exact PEnv.defBlock_eq hb

theorem lstatDecl_ids {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    {r : String × CType × Bool × Option Ast.Init} (h : lstatDecl dm σ d = some (σ1, r)) :
    σ1.ids = σ.ids := by
  obtain ⟨d', h1, -⟩ := lstatDecl_some h
  rw [lstatTy_eq h1]; rfl

theorem PEnv.enumTag_withTy (σ τ : PEnv) (o : Option String) :
    (σ.withTy τ).enumTag o = σ.withTy (τ.enumTag o) := by
  cases o <;> rfl

theorem ltagOf_withTy (dm : DataModel) (σ τ : PEnv) (d : Ast.Decl) :
    ltagOf dm (σ.withTy τ) d = (ltagOf dm τ d).map fun r => σ.withTy r := by
  unfold ltagOf
  split
  · simp [PEnv.fwdTag_withTy]
  · rw [PEnv.defBlock_withTy]
    cases τ.defBlock dm _ _ _ with
    | none => rfl
    | some σ1 =>
      simp only [Option.map_some]
      split <;> simp_all
  · simp [PEnv.enumTag_withTy]
  · rfl

theorem lstatTy_withTy (dm : DataModel) (σ τ : PEnv) (d : Ast.Decl) :
    lstatTy dm (σ.withTy τ) d = (lstatTy dm τ d).map fun r => (σ.withTy r.1, r.2) := by
  unfold lstatTy
  split
  · rw [PEnv.defBlock_withTy]
    cases τ.defBlock dm _ _ _ <;> rfl
  · rw [PEnv.defBlock_withTy]
    cases τ.defBlock dm _ _ _ <;> rfl
  · rfl
  · rfl

theorem lstatDecl_withTy (dm : DataModel) (σ τ : PEnv) (d : Ast.Decl) (he : σ.ecs = τ.ecs)
    (ht : σ.tds = τ.tds) :
    lstatDecl dm (σ.withTy τ) d = (lstatDecl dm τ d).map fun r => (σ.withTy r.1, r.2) := by
  unfold lstatDecl
  rw [lstatTy_withTy]
  rcases h : lstatTy dm τ d with _ | ⟨σ1, d'⟩
  · rfl
  · simp only [Option.map_some, PEnv.withTy_stags]
    have e := lstatTy_eq h
    rw [show (σ.withTy σ1).ecs = σ1.ecs by rw [e]; exact he,
      show (σ.withTy σ1).tds = σ1.tds by rw [e]; exact ht]
    cases ldecl dm σ1.ecs σ1.stags σ1.tds d' <;> rfl

theorem tagsD_withTy (dm : DataModel) (σ τ : PEnv) (d : Ast.Decl) :
    tagsD dm (σ.withTy τ) d = σ.withTy (tagsD dm τ d) := by
  unfold tagsD
  rw [ltagOf_withTy, lstatTy_withTy]
  cases ltagOf dm τ d with
  | none => cases lstatTy dm τ d <;> rfl
  | some r => rfl

mutual
theorem tagsS_withTy (dm : DataModel) : ∀ (σ τ : PEnv) (s : Ast.Stmt),
    tagsS dm (σ.withTy τ) s = σ.withTy (tagsS dm τ s)
  | σ, τ, .compound items => by
    simp only [tagsS]
    rw [show (σ.withTy τ).enter = σ.withTy τ.enter from rfl, tagsI_withTy dm σ τ.enter items]
    rfl
  | σ, τ, .ifThen _ t | σ, τ, .while _ t | σ, τ, .doWhile t _ | σ, τ, .for _ _ _ t
  | σ, τ, .labeled _ t | σ, τ, .case _ t | σ, τ, .default t | σ, τ, .switch _ t => by
    simp only [tagsS]; exact tagsS_withTy dm σ τ t
  | σ, τ, .ifElse _ t e => by
    simp only [tagsS]; rw [tagsS_withTy dm σ τ t, tagsS_withTy dm σ _ e]
  | σ, τ, .forDecl d _ _ b => by
    simp only [tagsS]
    rw [show (σ.withTy τ).enter = σ.withTy τ.enter from rfl, tagsD_withTy, tagsS_withTy dm σ _ b]
    rfl
  | σ, τ, .expr _ | σ, τ, .goto _ | σ, τ, .continue | σ, τ, .break | σ, τ, .return _ => rfl

theorem tagsI_withTy (dm : DataModel) : ∀ (σ τ : PEnv) (items : List Ast.BlockItem),
    tagsI dm (σ.withTy τ) items = σ.withTy (tagsI dm τ items)
  | σ, τ, [] => rfl
  | σ, τ, .stmt _ s :: rest => by
    simp only [tagsI]; rw [tagsS_withTy dm σ τ s, tagsI_withTy dm σ _ rest]
  | σ, τ, .decl _ d :: rest => by
    simp only [tagsI]; rw [tagsD_withTy, tagsI_withTy dm σ _ rest]
end

/-- The identifiers after a statement, but for the tags, are those
before it. -/
theorem tagsS_eq (dm : DataModel) (σ : PEnv) (s : Ast.Stmt) :
    tagsS dm σ s = σ.withTy (tagsS dm σ s) := by
  conv => lhs; rw [← PEnv.withTy_self σ]
  exact tagsS_withTy dm σ σ s

theorem tagsI_eq (dm : DataModel) (σ : PEnv) (items : List Ast.BlockItem) :
    tagsI dm σ items = σ.withTy (tagsI dm σ items) := by
  conv => lhs; rw [← PEnv.withTy_self σ]
  exact tagsI_withTy dm σ σ items

theorem PEnv.defineTag_bits {dm : DataModel} {σ σ1 : PEnv} {k : CompositeKind} {c : String}
    {ms : List (String × CType × Bool)} (h : σ.defineTag dm k c ms = some σ1) : σ1.bits = σ.bits := by
  unfold PEnv.defineTag at h
  split at h
  · obtain ⟨E, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  · cases h

theorem PEnv.defAgain_bits {dm : DataModel} {σ σ1 : PEnv} {k : CompositeKind} {x : String}
    {members : List Ast.StructDecl} (h : σ.defAgain dm k x members = some σ1) : σ1.bits = σ.bits := by
  unfold PEnv.defAgain at h
  split at h
  · split at h
    · exact PEnv.defineTag_bits h
    · cases h
  · cases h


@[simp] theorem tagsS_ids (dm : DataModel) (σ : PEnv) (s : Ast.Stmt) : (tagsS dm σ s).ids = σ.ids := by
  rw [tagsS_eq]; rfl
@[simp] theorem tagsS_ecs (dm : DataModel) (σ : PEnv) (s : Ast.Stmt) : (tagsS dm σ s).ecs = σ.ecs := by
  unfold PEnv.ecs; rw [tagsS_ids]
@[simp] theorem tagsS_ret (dm : DataModel) (σ : PEnv) (s : Ast.Stmt) : (tagsS dm σ s).ret = σ.ret := by
  rw [tagsS_eq]; rfl
@[simp] theorem tagsS_call (dm : DataModel) (σ : PEnv) (s : Ast.Stmt) :
    (tagsS dm σ s).call = σ.call := by
  rw [tagsS_eq]; rfl
@[simp] theorem tagsI_ids (dm : DataModel) (σ : PEnv) (items : List Ast.BlockItem) :
    (tagsI dm σ items).ids = σ.ids := by
  rw [tagsI_eq]; rfl
@[simp] theorem tagsI_ecs (dm : DataModel) (σ : PEnv) (items : List Ast.BlockItem) :
    (tagsI dm σ items).ecs = σ.ecs := by
  unfold PEnv.ecs; rw [tagsI_ids]
@[simp] theorem tagsI_ret (dm : DataModel) (σ : PEnv) (items : List Ast.BlockItem) :
    (tagsI dm σ items).ret = σ.ret := by
  rw [tagsI_eq]; rfl
@[simp] theorem tagsI_call (dm : DataModel) (σ : PEnv) (items : List Ast.BlockItem) :
    (tagsI dm σ items).call = σ.call := by
  rw [tagsI_eq]; rfl

/-- The tags in scope after a statement are those before it (§6.2.1p4). -/
theorem tagsS_scope (dm : DataModel) : ∀ (σ : PEnv) (s : Ast.Stmt),
    (tagsS dm σ s).stags = σ.stags ∧ (tagsS dm σ s).here = σ.here
  | σ, .compound items => ⟨rfl, rfl⟩
  | σ, .ifThen _ t | σ, .while _ t | σ, .doWhile t _ | σ, .for _ _ _ t
  | σ, .labeled _ t | σ, .case _ t | σ, .default t | σ, .switch _ t => by
    simp only [tagsS]; exact tagsS_scope dm σ t
  | σ, .ifElse _ t e => by
    simp only [tagsS]
    obtain ⟨h1, h2⟩ := tagsS_scope dm σ t
    obtain ⟨h3, h4⟩ := tagsS_scope dm (tagsS dm σ t) e
    exact ⟨h3.trans h1, h4.trans h2⟩
  | σ, .forDecl d _ _ b => ⟨rfl, rfl⟩
  | σ, .expr _ | σ, .goto _ | σ, .continue | σ, .break | σ, .return _ => ⟨rfl, rfl⟩

@[simp] theorem tagsS_stags (dm : DataModel) (σ : PEnv) (s : Ast.Stmt) :
    (tagsS dm σ s).stags = σ.stags := (tagsS_scope dm σ s).1
@[simp] theorem tagsS_here (dm : DataModel) (σ : PEnv) (s : Ast.Stmt) :
    (tagsS dm σ s).here = σ.here := (tagsS_scope dm σ s).2

/-- `σ` binds `x` to `d` after a statement if it does before it. -/
theorem tagsS_bind (dm : DataModel) (σ : PEnv) (x : String) (d : PDen) (s : Ast.Stmt) :
    tagsS dm (σ.bind x d) s = (tagsS dm σ s).bind x d := by
  rw [show σ.bind x d = (σ.bind x d).withTy σ from rfl, tagsS_withTy, tagsS_eq dm σ s]
  rfl

theorem tagsI_bind (dm : DataModel) (σ : PEnv) (x : String) (d : PDen) (items : List Ast.BlockItem) :
    tagsI dm (σ.bind x d) items = (tagsI dm σ items).bind x d := by
  rw [show σ.bind x d = (σ.bind x d).withTy σ from rfl, tagsI_withTy, tagsI_eq dm σ items]
  rfl

/-- Allocate the objects of the types `ts`, as a block is entered
(§6.2.4p6): the memory then and pointers to them, or `none` if they do
not fit in the address space. -/
def lalloc (E : TypeEnv) : Mem → List CType → Option (Mem × List Pointer)
  | m, [] => some (m, [])
  | m, t :: ts =>
    match sizeAlign dm E t with
    | some (sz, a) =>
      match m.alloc .object sz a false with
      | some (m', id) =>
        (lalloc E m' ts).map fun r => (r.1, ⟨.alloc id, m'.allocs[id]!.base⟩ :: r.2)
      | none => none
    | none => none

/-- The memory after the lifetimes of the objects at `ps` end, as the
execution of their block ends (§6.2.4p2, p6), the last first. -/
def lkillM (ps : List Pointer) (m : Mem) : Mem :=
  ps.foldr (fun p m => match p.prov with
    | .alloc id => m.kill id
    | .empty => m) m

/-- How the execution of a block ends whose objects are at `ps`: their
lifetimes end. -/
def lkill (ps : List Pointer) : LRes → LRes
  | .ok o m => .ok o (lkillM ps m)
  | .jump j m => .jump j (lkillM ps m)
  | r => r

/-- The memory after the object of type `t` at `p` becomes indeterminate,
as its declaration is reached without an initializer (§6.2.4p6). -/
def lundef (E : TypeEnv) (m : Mem) (p : Pointer) (t : CType) : Except UB Mem :=
  match sizeAlign dm E t with
  | some (sz, a) => m.storeBytes p (List.replicate sz .uninit) a
  | none => .ok m

/-- Whether an object of type `t` has no bit-field (§6.7.2.1p9, p10):
none of its structures and unions has a member the implementation
gives the bit-fields (`Elab.isRunMember`). An automatic object
without an initializer is of the fragment if it has none: the
elaborator gives the bytes of the bit-fields of one the value zero, of
which §6.7.9p10 says nothing. -/
def lnoBits (E : TypeEnv) : Nat → CType → Bool
  | n + 1, .array t _ => lnoBits E n t
  | n + 1, .composite k tag =>
    match E.find? k tag with
    | some ci => ci.decl.members.all fun m => !Elab.isRunMember m.name && lnoBits E n m.ty
    | none => true
  | _, _ => true

/-- Whether the declaration of an object `x` of type `t` is of the
fragment: `x` may be used in an expression, `t` is an object type of
the fragment, not an array of structures with a flexible array member
(§6.7.2.1p3, `flexArr`), and its size fits in `ptrdiff_t`. -/
def ldeclOk (x : String) (t : CType) : Bool :=
  !(reserved x || flexArr σ.flex σ.tags t) && objTy σ.tags t &&
    (sizeAlign dm σ.tags t).any fun p => decide ((p.1 : Int) ≤ dm.maxValue (pdKind dm))

/-- The store of the value `r2` gives in the object of type `t` that `r1`
designates, as by simple assignment (§6.5.16.1p2, `qrun`); the memory
after it. -/
def lstore (σ : PEnv) (m : Mem) (t : CType) (r1 r2 : Mem → Except Err (SV × Mem × BFoot)) :
    Except Err Mem :=
  (qstore dm σ t false r1 r2
    (fun _ m2 p v => do
      let m' ← pstore dm σ m2 t p (match t with
        | .int k => .int (dm.convert k v.toInt)
        | _ => v)
      let w ← lconv dm σ m' (some (.lv t false)) (.ptr p)
      pure (w, m')) m).map (·.2.1)

/-- The initialization of the object of type `t` at `p` with the
expression `e`, in the scope of the identifier of the object (§6.2.1p7):
the value of `e`, converted as for simple assignment (§6.7.9p11,
§6.5.16.1p2; `ptrConvRun` for a pointer of another type), is stored in the object, as by an assignment expression
(`qrun`). An object with an initializer does not become indeterminate
where its declaration is reached: the initialization is performed
instead (§6.2.4p6). As for an assignment, a side effect of `e` on the
object is unsequenced with the store (§6.5p2): the semantics leaves it
undefined. -/
def linit (σ : PEnv) (m : Mem) (t : CType) (p : Pointer) (e : Ast.Expr) : Except Err Mem :=
  lstore dm σ m t (fun m => .ok (.ptr p, m, {})) (ptrConvRun dm σ t (qty dm σ e) fun m => qval dm σ m e)

/-- The zero of a scalar type: `0` or a null pointer (§6.7.9p10). -/
def lzero : CType → SV
  | .pointer .. => .ptr .null
  | _ => .int 0

/-- Whether the expression `e` may initialize an object of type `t`
(§6.7.9p11, p13, §6.5.16.1p1): an integer an integer object, a pointer
that may be assigned to it (`ptrAsg`: of its type or, where one of the
two points to `void`, of another) or a null pointer constant
(§6.3.2.3p3) a pointer object, a structure or union of the type of a
structure or union object. -/
def linitOk (σ : PEnv) (t : CType) (e : Ast.Expr) : Bool :=
  match qty dm σ e with
  | some cl =>
    match t, cl.vt with
    | .int _, .int _ => true
    | .pointer .., .pointer .. => ptrAsg t cl.vt false
    | .pointer .., .int _ => nullConst dm σ e
    | .composite .., .composite .. => cl.vt == t
    | _, _ => false
  | none => false

/-! ### Initializer lists (§6.7.9p17–p21) -/

/-- A step from an object to one of its subobjects: element `i` of an
array whose elements have type `t` (§6.5.2.1p2), or the member at offset
`o` of a structure or union (§6.5.2.3p3, §6.7.2.1p15, p16). -/
inductive LStep where
  | elem (t : CType) (i : Nat)
  | mem (o : Nat)

/-- The subobject one step from the object that `r` designates: `r[i]`,
that is `*(r + i)` (§6.5.2.1p2, §6.5.6p8), or the member at offset `o`
(§6.5.2.3p3). -/
def lstep (r : Mem → Except Err (SV × Mem × BFoot)) : LStep → Mem → Except Err (SV × Mem × BFoot)
  | .elem t i => qbin r (fun m => .ok (.int i, m, {})) fun m v1 v2 => padd dm σ m t v1.toPtr v2.toInt
  | .mem o => qmap r fun _ v =>
    .ok (.ptr { v.toPtr with addr := (v.toPtr.addr + o) % 2 ^ (8 * dm.sizeofPointer) })

/-- The subobject that the steps `path` lead to from the object at `p`. -/
def lat (p : Pointer) (path : List LStep) : Mem → Except Err (SV × Mem × BFoot) :=
  path.foldl (lstep dm σ) fun m => .ok (.ptr p, m, {})

/-- An expression of an initializer list and the scalar subobject, or the
subobject of structure or union type, it
initializes (§6.7.9p13, p17): at the offset `off` of the object, of type
`ty`, which the steps `path` lead to; or a mark that a union is
initialized through one of its members. -/
structure LLeaf where
  off : Nat
  ty : CType
  path : List LStep
  e : Ast.Expr
  /-- The value of a character of a string literal that initializes an
  array (§6.7.9p14): the scalar gets it, not the value of `e`. -/
  cv : Option Int
  /-- A mark, not a value: the union of type `ty` at `off` is
  initialized through its member `pk` (§6.7.9p17). -/
  pk : Option Nat
  /-- For a bit-field (§6.7.2.1p9): where its bits are, the first and
  their number, in the bytes that hold it, which `path` leads to; `ty`
  is its declared type. -/
  bf : Option (Nat × Nat) := none

/-- The bit-fields of the structure and union types (§6.7.2.1p11, the
psABI's layout, `PEnv.bits`): for each type, its bit-fields, each in a
member of the core type that holds it. -/
abbrev LBits := List ((CompositeKind × String) × List Elab.BitField)

/-- A member of a structure or union type as the source declares it
(§6.7.2.1p15): a member of the core type, with its number and offset
there, or a bit-field (§6.7.2.1p9) in such a member. -/
inductive LFld where
  | plain (idx : Nat) (off : Nat) (m : Member)
  | bits (idx : Nat) (off : Nat) (b : Elab.BitField)

/-- The name of a member. -/
def LFld.name : LFld → String
  | .plain _ _ m => m.name
  | .bits _ _ b => b.name

/-- The members of the structure or union type `k tag`, of the structure
and union types `E` and their bit-fields `B`, in the order of their
declarations (§6.7.2.1p15), as an initializer list has them: a member of
the core type, with its number and offset there, or a bit-field, with
the number and offset of the member of the core type that holds it
(`Elab.isRunMember`). An unnamed bit-field is no member (§6.7.2.1p12),
nor in `B`. -/
def lflds (E : TypeEnv) (B : LBits) (k : CompositeKind) (tag : String) :
    Option (List LFld) :=
  match E.find? k tag with
  | none => none
  | some ci =>
    let bfs := (B.lookup (k, tag)).getD []
    some ((List.range ci.decl.members.length).zip (ci.decl.members.zip ci.offsets) |>.flatMap
      fun (i, m, off) =>
        if Elab.isRunMember m.name then (bfs.filter (·.run == m.name)).map (LFld.bits i off ·)
        else [LFld.plain i off m])

/-- A bit-field of the fragment (`bfOf`): its declared type is one of
`bfType` (§6.7.2.1p5), its width is positive and at most
that of the type (§6.7.2.1p4), it lies inside an `unsigned int` from the
byte of its first bit, and the bytes that hold it are at offsets that
`ptrdiff_t` represents. -/
def lbfOk (b : Elab.BitField) : Bool :=
  bfType b.kind && decide (0 < b.width) && decide (b.width ≤ dm.width b.kind) &&
    decide (b.bit % 8 + b.width ≤ dm.width .uint) &&
    decide (((b.bit / 8 + bfCount b.bit b.width : Nat) : Int) ≤ dm.maxValue (pdKind dm))

/-- The number of subobjects of an aggregate or union of type `t`, of
the structure and union types `E` and their bit-fields `B`, for an
initializer list: the elements of an array, the members of a structure,
named bit-fields included and unnamed ones not (§6.7.9p9), the first
member of a union (§6.7.9p17). A structure or union without a named
member is not of the fragment (§6.7.2.1p8). -/
def lcount (E : TypeEnv) (B : LBits) : CType → Option Nat
  | .array _ n => some n
  | .composite k tag => (lflds E B k tag).bind fun fs =>
    if fs.isEmpty then none else some (if k == .union then min 1 fs.length else fs.length)
  | _ => some 0

/-- Subobject `i` of the aggregate or union of type `t` at the offset
`off`, which `path` leads to: its offset, its type and the steps to it,
element `i` of an array (§6.5.2.1p3) or member `i` of a structure or
union (§6.7.2.1p15, p16). -/
def lsub (E : TypeEnv) (t : CType) (off : Nat) (path : List LStep) (i : Nat) :
    Option (Nat × CType × List LStep) :=
  match t with
  | .array elem _ => some (off + i * szOf dm E elem, elem, path ++ [.elem elem i])
  | .composite k tag =>
    match E.find? k tag with
    | some ci =>
      match ci.decl.members[i]?, ci.offsets[i]? with
      | some m, some o => some (off + o, m.ty, path ++ [.mem o])
      | _, _ => none
    | none => none
  | _ => none

/-- Subobject `i` of the aggregate or union of type `t` at the offset
`off`, which `path` leads to, for an initializer list (§6.7.9p17): element
`i` of an array (§6.5.2.1p3), or member `i` of a structure or union as
the source declares them (`lflds`, §6.7.2.1p15, p16). Its offset, its type
(the declared type of a bit-field), the steps to it (for a bit-field, to
the member of the core type that holds it), for a bit-field where its
bits are there (§6.7.2.1p11), and the number of the member of the core
type. A bit-field must be one of the fragment (`lbfOk`). -/
def lfsub (E : TypeEnv) (B : LBits) (t : CType) (off : Nat) (path : List LStep) (i : Nat) :
    Option (Nat × CType × List LStep × Option (Nat × Nat) × Nat) :=
  match t with
  | .array elem _ => some (off + i * szOf dm E elem, elem, path ++ [.elem elem i], none, i)
  | .composite k tag =>
    match lflds E B k tag with
    | some fs =>
      match fs[i]? with
      | some (.plain j o m) => some (off + o, m.ty, path ++ [.mem o], none, j)
      | some (.bits j o b) =>
        if lbfOk dm b then some (off + o, .int b.kind, path ++ [.mem o], some (b.bit, b.width), j)
        else none
      | none => none
    | none => none
  | _ => none

/-- The leaves of the initializer of a bit-field (`lfsub`): they say where
its bits are. -/
def lbits : Option (Nat × Nat) → List LLeaf → List LLeaf
  | none, ls => ls
  | some b, ls => ls.map fun l => { l with bf := some b }

/-- The subobject of the current object, of type `t`, that a designation
designates (§6.7.9p17): `[k]` element `k` of an array, `k` an integer
constant expression that is not negative (§6.7.9p6), with the
enumeration constants `ec` in scope (`caseVal`, §6.6p6); `.m` the member `m` of a
structure or of a union (§6.7.9p7); no designator the next subobject,
`idx`. With the designators after the first, which are for that
subobject (§6.7.9p18). -/
def ldesig (ec : String → Option Int) (E : TypeEnv) (B : LBits) (t : CType) (idx : Nat) :
    List Ast.Designator → Option (Nat × List Ast.Designator)
  | [] => some (idx, [])
  | .index e :: ds =>
    match t, caseVal dm ec e with
    | .array .., some v => if v < 0 then none else some (v.toNat, ds)
    | _, _ => none
  | .field f :: ds =>
    match t with
    | .composite k tag =>
      match lflds E B k tag with
      | some fs => (fs.findIdx? (·.name == f)).map (·, ds)
      | none => none
    | _ => none

/-- Whether the subobject `idx` of the current object, of type `t` with
`count` subobjects, is past its end: a union takes one initializer, unless
designated (§6.7.9p17); `nodesig` says that there is no designation. -/
def lfull (t : CType) (nodesig : Bool) (idx count : Nat) : Bool :=
  match t with
  | .composite .union _ => nodesig && decide (1 ≤ idx)
  | _ => decide (count ≤ idx)

/-- Whether the initializer `i` for a subobject of type `t` starts a list
without braces for it (§6.7.9p20): an expression for an array, or for a
structure or union but one of its type, which `ok t e` says and which
initializes it as a whole (§6.7.9p13); not a string literal,
which initializes an array of characters as a whole (§6.7.9p14), and
which starts no list without braces in the fragment. -/
def lelide (ok : CType → Ast.Expr → Bool) (i : Ast.Init) (t : CType) : Bool :=
  match i, t with
  | .expr x, .array .. => (lstr x).isNone
  | .expr x, .composite .. => (lstr x).isNone && !ok t x
  | _, _ => false

/-- Whether a string literal whose elements have kind `k` may initialize
an array whose elements have kind `e` (§6.7.9p14, p15): a character
string literal an array of a character type, a wide string literal an
array of a compatible type, here of the same size and signedness, but
not `_Bool`. -/
def lstrFits (k e : IntKind) : Bool :=
  if k == .char then e == .char || e == .schar || e == .uchar
  else dm.sizeOf k == dm.sizeOf e && dm.isSigned k == dm.isSigned e && e != .bool

/-- A string literal that the initializer `i` of an object of type `t`
is, perhaps in braces (§6.7.9p14): for an array whose elements have an
integer type, the kind of its elements, its length, the literal, the kind
of its elements and their values. -/
def lstrOf : CType → Ast.Init → Option (IntKind × Nat × Ast.Expr × IntKind × List Nat)
  | .array (.int k) len, .expr x | .array (.int k) len, .list [.mk [] (.expr x)] _ =>
    (lstr x).map fun (k', vs) => (k, len, x, k', vs)
  | _, _ => none

/-- The leaves of the string literal `x`, of the values `vs`, that
initializes the array of `len` elements of kind `k` at the offset `off`,
which `path` leads to: successive characters of the literal, the
terminating null character too if there is room, initialize the
elements of the array, from the first on (§6.7.9p14). A literal longer
than the array is not allowed (§6.7.9p2). -/
def lchars (E : TypeEnv) (k : IntKind) (len off : Nat) (path : List LStep) (x : Ast.Expr)
    (vs : List Nat) : Option (List LLeaf) :=
  if len < vs.length then none else
  let all := if vs.length < len then vs ++ [0] else vs
  some ((List.range all.length).zip all |>.map fun (i, v) =>
    ⟨off + i * szOf dm E (.int k), .int k, path ++ [.elem (.int k) i], x, some (v : Int), none, none⟩)

/-- The mark that the union of type `t` at the offset `off`, which `path`
leads to, is initialized through its member `j` (§6.7.9p17); nothing for
an aggregate. -/
def lmark (t : CType) (off : Nat) (path : List LStep) (j : Nat) : List LLeaf :=
  match t with
  | .composite .union _ => [⟨off, t, path, .ident "", none, some j, none⟩]
  | _ => []

mutual
/-- The leaves of the initializer `i` of the subobject of type `t` at the
offset `off`, which `path` leads to, of the structure and union types
`E`, where `ok t e` says whether the expression `e` may initialize a
scalar of type `t`, or is of the structure or union type `t`: an expression
initializes a scalar (§6.7.9p11), and
may be in braces (§6.7.9p11), or a structure or union of its type
(§6.7.9p13); a list in braces initializes an array, a
structure or a union (`llist`, §6.7.9p16, p17); a string literal,
perhaps in braces, an array of characters (`lchars`, §6.7.9p14). Another
expression for an array, and an empty list
(§6.7.9p1), are not of the fragment. -/
def lobj (ec : String → Option Int) (E : TypeEnv) (B : LBits) (ok : CType → Ast.Expr → Bool) :
    Nat → CType → Nat → List LStep → Ast.Init → Option (List LLeaf)
  | 0, _, _, _, _ => none
  | n + 1, t, off, path, i =>
    match lstrOf t i with
    | some (k, len, x, k', vs) => if lstrFits dm k' k then lchars dm E k len off path x vs else none
    | none =>
    match t, i with
    | .array .., .list items _ | .composite .., .list items _ =>
      if items.isEmpty then none else
      match llist ec E B ok n t off path items true true with
      | some (ls, []) => some ls
      | _ => none
    | .array .., .expr _ => none
    | _, .expr x => if ok t x then some [⟨off, t, path, x, none, none, none⟩] else none
    | _, .list [.mk [] i'] _ => lobj ec E B ok n t off path i'
    | _, .list .. => none
  termination_by structural n _ _ _ _ => n

/-- The leaves of the initializers `items` for the subobjects of the
aggregate or union of type `t`, from the first on (§6.7.9p17). With
`braced` the list has its own braces; without, an initializer of an
enclosing list started it, for a subaggregate without braces, and it
takes only as many initializers as the subaggregate has subobjects
(§6.7.9p20); `first` says that a designation of the first item is for
this aggregate. With the initializers left over. -/
def llist (ec : String → Option Int) (E : TypeEnv) (B : LBits) (ok : CType → Ast.Expr → Bool) :
    Nat → CType → Nat → List LStep → List Ast.InitItem → Bool → Bool →
    Option (List LLeaf × List Ast.InitItem)
  | 0, _, _, _, _, _, _ => none
  | n + 1, t, off, path, items, braced, first =>
    match lcount E B t with
    | some count => litems ec E B ok n t off path items braced first 0 count
    | none => none
  termination_by structural n _ _ _ _ _ _ => n

/-- The loop of `llist`: `idx` is the next subobject of the current
object (§6.7.9p17), which has `count`. A designation is for the
innermost list with braces (§6.7.9p17, p20): a list without braces ends
at an item with one, unless it is its first. A designation makes the
subobject it designates the current one, and the rest of the
designators are for it; the initializers after it go on with the
subobject after (§6.7.9p17, p18). A union takes one initializer, for
its first member or the one designated (§6.7.9p17), which a mark
(`lmark`) before the leaves of the member records. An expression for an aggregate or union
starts a list without braces for it, which takes the initializers it
needs (§6.7.9p20). Past the last subobject, a list with braces has too
many initializers (§6.7.9p2), and one without ends. -/
def litems (ec : String → Option Int) (E : TypeEnv) (B : LBits) (ok : CType → Ast.Expr → Bool) :
    Nat → CType → Nat → List LStep → List Ast.InitItem → Bool → Bool → Nat → Nat →
    Option (List LLeaf × List Ast.InitItem)
  | 0, _, _, _, _, _, _, _, _ => none
  | _ + 1, _, _, _, [], _, _, _, _ => some ([], [])
  | n + 1, t, off, path, .mk desig i :: rest, braced, first, idx, count =>
    if !desig.isEmpty && !(braced || first) then some ([], .mk desig i :: rest) else
    match ldesig dm ec E B t idx desig with
    | none => none
    | some (idx, desig') =>
      if lfull t desig.isEmpty idx count then
        if !desig.isEmpty || braced then none else some ([], .mk desig i :: rest)
      else
      match lfsub dm E B t off path idx with
      | none => none
      | some (soff, sty, spath, bf, j) =>
        if !desig'.isEmpty then
          match llist ec E B ok n sty soff spath (.mk desig' i :: rest) false true with
          | some (ls, rest') =>
            (litems ec E B ok n t off path rest' braced false (idx + 1) count).map
              fun r => (lmark t off path j ++ lbits bf ls ++ r.1, r.2)
          | none => none
        else if lelide ok i sty then
          match llist ec E B ok n sty soff spath (.mk [] i :: rest) false false with
          | some (ls, rest') =>
            if rest.length + 1 ≤ rest'.length then none else
            (litems ec E B ok n t off path rest' braced false (idx + 1) count).map
              fun r => (lmark t off path j ++ lbits bf ls ++ r.1, r.2)
          | none => none
        else
          match lobj ec E B ok n sty soff spath i with
          | some ls =>
            (litems ec E B ok n t off path rest braced false (idx + 1) count).map
              fun r => (lmark t off path j ++ lbits bf ls ++ r.1, r.2)
          | none => none
  termination_by structural n _ _ _ _ _ _ _ _ => n
end

/-- The scalar subobjects of the object of type `t` at the offset `off`,
which `path` leads to, in order, with their offsets, types and the steps
to them: those of its elements or members, or of the member of a union
it is initialized through, `pk off t` (§6.7.9p10, p17, p21). -/
def lscalars (E : TypeEnv) (pk : Nat → CType → Nat) :
    Nat → CType → Nat → List LStep → List (Nat × CType × List LStep)
  | 0, _, _, _ => []
  | n + 1, t, off, path =>
    let sub (i : Nat) : List (Nat × CType × List LStep) :=
      match lsub dm E t off path i with
      | some (o, t', p') => lscalars E pk n t' o p'
      | none => []
    match t with
    | .composite .union _ => sub (pk off t)
    | .array _ len => (List.range len).flatMap sub
    | .composite k tag =>
      match E.find? k tag with
      | some ci => (List.range ci.decl.members.length).flatMap sub
      | none => []
    | _ => [(off, t, path)]

/-- Whether a leaf of `ls`, not a mark nor a bit-field, initializes a
byte of the scalar at the offset `off` of type `t` (§6.7.9p19). A
bit-field leaves the other bits of the bytes that hold it as they are
(§3.14p2), so that they are zeroed as the other scalars. -/
def lcovers (E : TypeEnv) (ls : List LLeaf) (off : Nat) (t : CType) : Bool :=
  ls.any fun l => l.pk.isNone && l.bf.isNone && decide (l.off < off + szOf dm E t) &&
    decide (off < l.off + szOf dm E l.ty)

/-- The bytes that hold the bit-fields of the object of type `t` at the
offset `off`, which `path` leads to, of its elements and members, and of
every member of its unions, each as an `unsigned char` (§6.2.6.1p4): the
bytes of the members of the core type that hold them
(`Elab.isRunMember`), each member at its offset (§6.7.2.1p15, p16). -/
def lruns (E : TypeEnv) : Nat → CType → Nat → List LStep → List (Nat × CType × List LStep)
  | 0, _, _, _ => []
  | n + 1, .array elem len, off, path =>
    (List.range len).flatMap fun i =>
      lruns E n elem (off + i * szOf dm E elem) (path ++ [.elem elem i])
  | n + 1, .composite k tag, off, path =>
    match E.find? k tag with
    | some ci => ci.decl.members.flatMap fun m =>
      match memberOffset? E k tag m.name with
      | some (o, _) =>
        match Elab.isRunMember m.name, m.ty with
        | true, .array _ len =>
          (List.range len).map fun i => (off + o + i, .int .uchar, path ++ [.mem o, .elem (.int .uchar) i])
        | _, _ => lruns E n m.ty (off + o) (path ++ [.mem o])
      | none => []
    | none => []
  | _ + 1, _, _, _ => []

/-- The member through which the leaves `ls` initialize the union of type
`t` at the offset `off`: that of its mark, or the first (§6.7.9p17). -/
def lpick (ls : List LLeaf) (off : Nat) (t : CType) : Nat :=
  ((ls.filter fun l => decide (l.off = off) && decide (l.ty = t)).findSome? (·.pk)).getD 0

/-- Whether the marks of `ls` initialize each union through one member:
an initializer for another member of a union than an earlier one
overrides it (§6.7.9p19), which is not of the fragment. -/
def lpkOk (ls : List LLeaf) : Bool :=
  ls.all fun l => ls.all fun l' =>
    !(l.pk.isSome && l'.pk.isSome && decide (l.off = l'.off) && decide (l.ty = l'.ty)) ||
      decide (l.pk = l'.pk)

/-- Whether an initializer list for an object of type `t` is of the
fragment as far as the type goes: its scalars are integers and pointers
of the fragment, its arrays have a length greater than zero that is a
value of `ptrdiff_t`, and its structures and unions are complete and
have members (§6.7.2.1p8), those of a union with distinct names, each at
an offset of its layout (§6.7.2.1p16). The members of the core type that
hold bit-fields are arrays of `unsigned char` (`lflds`). -/
def laggOk (E : TypeEnv) : Nat → CType → Bool
  | 0, _ => false
  | _ + 1, .int _ => true
  | _ + 1, .pointer q t => objTy E (.pointer q t)
  | n + 1, .array t len =>
    len != 0 && decide ((len : Int) ≤ dm.maxValue (pdKind dm)) && laggOk E n t
  | n + 1, .composite k tag =>
    match E.find? k tag with
    | some ci => !ci.decl.members.isEmpty &&
      ci.decl.members.all (fun m => laggOk E n m.ty) &&
      (k != .union || (ci.offsets.length == ci.decl.members.length &&
        decide (ci.decl.members.map (·.name)).Nodup))
    | none => false
  | _ + 1, _ => false

/-- Whether `t` is a structure or union type. -/
def compTy : CType → Bool
  | .composite .. => true
  | _ => false

/-- Whether the expression `e` initializes a scalar of type `t` of the
fragment (§6.7.9p11), or a structure or union of the type `t` as a whole,
with its value (§6.7.9p13). -/
def lok (σ : PEnv) (t : CType) (e : Ast.Expr) : Bool := (scalarTy t || compTy t) && linitOk dm σ t e

/-- Each scalar of `zs` gets the value zero, in order (§6.7.9p10, p21). -/
def lzeros (σ : PEnv) (p : Pointer) : List (Nat × CType × List LStep) → Mem → Except Err Mem
  | [], m => .ok m
  | (_, t, path) :: zs, m => do
    let m ← lstore dm σ m t (lat dm σ p path) fun m => .ok (lzero t, m, {})
    lzeros σ p zs m

/-- The value a leaf gives its scalar: a character of a string literal
(§6.7.9p14), or the value of its expression (§6.7.9p11). -/
def lval (l : LLeaf) (m : Mem) : Except Err (SV × Mem × BFoot) :=
  match l.cv with
  | some v => .ok (.int v, m, {})
  | none => qval dm σ m l.e

/-- Each leaf of `ls` stores the value of its expression in its scalar, or
its structure or union,
as by simple assignment (§6.7.9p11, §6.5.16.1p2; `ptrConvRun` for a
pointer of another type), in order; a mark stores nothing. A leaf of a
bit-field stores as a simple assignment to the bit-field does
(`qbfStore`, §6.7.2.1p10, §6.3.1.3): the value converted to its declared
type, its bits in the bytes that hold it, the other bits as they were,
through the implementation's own object (`scratchPtr`); without that
object in scope the list is not of the fragment (`linitIOk`). -/
def lleaves (σ : PEnv) (p : Pointer) : List LLeaf → Mem → Except Err Mem
  | [], m => .ok m
  | l :: ls, m =>
    match l.pk with
    | some _ => lleaves σ p ls m
    | none =>
      match l.bf with
      | none => do
        let m ← lstore dm σ m l.ty (lat dm σ p l.path) (ptrConvRun dm σ l.ty (qty dm σ l.e) (lval dm σ l))
        lleaves σ p ls m
      | some (bit, w) =>
        match l.ty, scratchPtr σ with
        | .int k, some ps => do
          let (_, m, _) ← qbfStore dm ⟨0, bit, w, k⟩ ps (lat dm σ p l.path) (lval dm σ l) m
          lleaves σ p ls m
        | _, _ => .ok m

/-- How deep an initializer may nest: a limit of the implementation
(§5.2.4.1). -/
def lfuel : Nat := 100000

/-- The initialization of the object of type `t` at `p` with the
initializer `i`. An expression initializes it as `linit` says. A list
initializes the scalars its leaves designate (`lobj`, §6.7.9p17–p20),
and the other scalars, of the object, of its elements and members, and
of the member of a union it is initialized through (`lpick`), are initialized as objects with static
storage duration, with zero (§6.7.9p10, p19, p21); as the implementation
does, before the leaves, which are stored in order. Before those, the
bytes that hold bit-fields (`lruns`), of every member of its unions too,
are zeroed: the bits there that are no bit-field's are unnamed
bit-fields or padding, whose values the standard leaves unspecified
(§6.2.6.1p6, §6.7.9p9), and the implementation stores a bit-field
by reading the bytes that hold it. A later leaf for a
scalar overrides an earlier one (§6.7.9p19): both are evaluated and
stored, which the standard allows (§6.7.9p23 footnote 151: an overridden
initializer may or may not be evaluated). The bytes of a union beyond
that member are left as they are: indeterminate in a block
(§6.2.6.1p7), zero for an object with static storage duration, which
starts with zero bytes (§6.7.9p10). The evaluations of the expressions
of a list are indeterminately sequenced (§6.7.9p23): they are evaluated
in order. -/
def linitI (σ : PEnv) (m : Mem) (t : CType) (p : Pointer) : Ast.Init → Except Err Mem
  | .expr e => linit dm σ m t p e
  | .list items b =>
    match lobj dm σ.ecs σ.tags σ.bits (lok dm σ) lfuel t 0 [] (.list items b) with
    | some ls => do
      let m ← lzeros dm σ p (lruns dm σ.tags lfuel t 0 []) m
      let m ← lzeros dm σ p ((lscalars dm σ.tags (lpick ls) lfuel t 0 []).filter
        fun z => !lcovers dm σ.tags ls z.1 z.2.1) m
      lleaves dm σ p ls m
    | none => .ok m

/-- Whether the steps `path` select members only, no element of an array
(§6.5.2.3p3). -/
def lmemPath (path : List LStep) : Bool :=
  path.all fun st => match st with
    | .mem _ => true
    | .elem .. => false

/-- One more than the index of the element of an array (§6.5.2.1p2), `k`
steps from the object, that the leaf `l` is in; zero if it is in none. -/
def lidx (k : Nat) (l : LLeaf) : Nat :=
  match l.path[k]? with
  | some (.elem _ i) => i + 1
  | _ => 0

/-- One more than the largest index of an element of an array with a
leaf, where `k` steps lead to the array from the object: the number of
elements up to the last one with an initializer (§6.7.9p22). -/
def lspan (k : Nat) (ls : List LLeaf) : Nat :=
  ls.foldr (fun l n => max (lidx k l) n) 0

/-- Whether the leaves `ls` for an object of type `t` with structures or
unions initialized as a whole (§6.7.9p13) are of the fragment: none is the
object itself, which its list does not initialize so (§6.7.9p16); and for an
array, they reach its last element, so that they are those of an array of
unknown size too, which then gets this size (`ldim`, §6.7.9p22: which
initializers a structure takes depends there on the types of the
expressions, which `ldim` does not have). -/
def lwholeOk (t : CType) (ls : List LLeaf) : Bool :=
  ls.all (fun l => l.pk.isSome || l.ty != t) &&
    (ls.all (fun l => l.pk.isSome || scalarTy l.ty) || match t with
      | .array _ n => lspan 0 ls == n
      | _ => true)

/-- Whether the initializer `i` may initialize an object of type `t`: an
expression as `linitOk` says, or a list for an array, a structure or a
union of the fragment (`laggOk`) whose leaves (`lobj`), not marks, are at least one,
each of which may initialize its scalar (`lok`), which lies in the
object (a bit-field: the bytes that hold it), and which initialize each
union through one member (`lpkOk`) (§6.7.9p2, p11, p16, p17), and those of
structures and unions as `lwholeOk` says. A leaf of a
bit-field needs the implementation's own object (`lleaves`); a bit-field
in an element of an array is not of the fragment (`lmemPath`). -/
def linitIOk (σ : PEnv) (t : CType) : Ast.Init → Bool
  | .expr e => linitOk dm σ t e
  | .list items b =>
    laggOk dm σ.tags lfuel t && (match t with
      | .array .. | .composite .. => true
      | _ => false) &&
    match lobj dm σ.ecs σ.tags σ.bits (lok dm σ) lfuel t 0 [] (.list items b) with
    | some ls => ls.any (·.pk.isNone) && lpkOk ls &&
      (ls.all fun l => (match l.bf with
        | some (bit, w) => decide (l.off + bit / 8 + bfCount bit w ≤ szOf dm σ.tags t) &&
          (scratchPtr σ).isSome && lmemPath l.path
        | none => decide (l.off + szOf dm σ.tags l.ty ≤ szOf dm σ.tags t))) && lwholeOk t ls
    | none => false

/-- More elements than an array of the fragment may have: one more than
the largest value of `ptrdiff_t` (§6.5.6p9, §7.19p2; `laggOk`,
`ldeclOk`). An array of unknown size is read with this many (`ldim`,
§6.7.9p22). -/
def lmax : Nat := (dm.maxValue (pdKind dm)).toNat + 1

/-- The type of the object that a declaration of the type `t` with the
initializer `i` declares, of the structure and union types `E` and their
bit-fields `B`, with the
enumeration constants `ec` in scope in the initializer (§6.6p6): an
array of unknown size is completed by its initializer, at the end of
it (§6.7.9p22). Its size is then that of the largest indexed element
with an initializer, of the leaves of the list (`lobj`, §6.7.9p17,
p20, whatever their expressions, each taken for a scalar, `lwholeOk`), or for a string literal its length
with its null character (§6.7.9p14). A list whose leaves are not of
the fragment leaves the type incomplete, which is then not of the
fragment (`ldeclOk`). Any other type is complete already: `t`. -/
def ldim (ec : String → Option Int) (E : TypeEnv) (B : LBits) (t : CType) : Option Ast.Init → CType
  | none => t
  | some i =>
    match t with
    | .array e 0 =>
      match lobj dm ec E B (fun t _ => scalarTy t) lfuel (.array e (lmax dm)) 0 [] i with
      | some ls => .array e (lspan 0 ls)
      | none => t
    | _ => t

/-- An initializer of an object with static storage duration of the
fragment of the type `t`, of the structure and union types `E`: not an
expression of structure or union type, which is no constant expression
(§6.6p7, §6.7.9p4); a list for an object without bit-fields
(`lnoBits`). -/
def lstaticOk (E : TypeEnv) (t : CType) : Ast.Init → Bool
  | .expr _ => match t with
    | .composite .. => false
    | _ => true
  | .list .. => lnoBits E Elab.fuel t

/-- The identifiers `σ` in a block after a declaration of an object with
static storage duration of the fragment (`lstatDecl`): its identifier,
which has no linkage (§6.2.2p6), denotes, from just after the declarator
to the end of the block (§6.2.1p4, p7), an object of the program that
lives during its whole execution (§6.2.4p3), the one of the name
`Elab.statName` gives it, at its pointer (`PEnv.stats`), of the declared
type, which its initializer completes (§6.7.9p22) and which is complete
(§6.7p7). The initializer is of the fragment (`linitIOk`, `lstaticOk`),
with the identifier in scope in it, of the declared type (§6.2.1p7); it is
not evaluated here (§5.1.2p1). -/
def lstatItem (σ : PEnv) (d : Ast.Decl) : Option PEnv :=
  match lstatDecl dm σ d with
  | some (σ1, x, t, c, i) =>
    match σ1.stats (Elab.statName x σ1.ntag) with
    | some p =>
      if ldeclOk dm σ1 x (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) &&
          i.all (linitIOk dm (σ1.nextStat.bind x (.obj t c p)) (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i)) &&
          i.all (lstaticOk σ1.tags (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i)) then
        some (σ1.nextStat.bind x (.obj (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) c p))
      else none
    | none => none
  | none => none

theorem lstatItem_some {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    (h : lstatItem dm σ d = some σ1) :
    ∃ σ2 x t c i p, lstatDecl dm σ d = some (σ2, x, t, c, i) ∧
      σ2.stats (Elab.statName x σ2.ntag) = some p ∧
      ldeclOk dm σ2 x (ldim dm (σ2.ecsIn x) σ2.tags σ2.bits t i) = true ∧
      (∀ i', i = some i' → linitIOk dm (σ2.nextStat.bind x (.obj t c p)) (ldim dm (σ2.ecsIn x) σ2.tags σ2.bits t i) i' = true ∧
        lstaticOk σ2.tags (ldim dm (σ2.ecsIn x) σ2.tags σ2.bits t i) i' = true) ∧
      σ1 = σ2.nextStat.bind x (.obj (ldim dm (σ2.ecsIn x) σ2.tags σ2.bits t i) c p) := by
  unfold lstatItem at h
  split at h
  · rename_i σ2 x t c i h1
    split at h
    · rename_i p hp
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true] at hok
        exact ⟨σ2, x, t, c, i, p, h1, hp, hok.1.1, fun i' hi => by subst hi; exact ⟨hok.1.2, hok.2⟩,
          (Option.some.inj h).symm⟩
      · cases h
    · cases h
  · cases h

/-- A declaration of an object with static storage duration has `static`
first (§6.7.1p1). -/
theorem lstatItem_storage {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    (h : lstatItem dm σ d = some σ1) :
    ∃ specs ds, d = .decl (.storage "static" :: specs) ds := by
  obtain ⟨σ2, x, t, c, i, p, h1, -⟩ := lstatItem_some h
  obtain ⟨d', h2, -⟩ := lstatDecl_some h1
  obtain ⟨specs, ds, h3, -⟩ := lstatTy_some h2
  exact ⟨specs, ds, h3⟩

theorem lstatItem_ret {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    (h : lstatItem dm σ d = some σ1) : σ1.ret = σ.ret := by
  obtain ⟨σ2, x, t, c, i, p, h1, -, -, -, rfl⟩ := lstatItem_some h
  obtain ⟨d', h2, -⟩ := lstatDecl_some h1
  rw [lstatTy_eq h2]; rfl

/-- A declaration with `static` first is no declaration of an object that
the block allocates (`ldecl`). -/
theorem ldecl_lstatItem {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    (h : lstatItem dm σ d = some σ1) (ec : String → Option Int)
    (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Bool)) :
    ldecl dm ec st td d = none := by
  obtain ⟨specs, ds, rfl⟩ := lstatItem_storage h
  exact ldecl_storage ec st td _ _ _

/-- After a declaration of an object with static storage duration, its
identifier is no enumeration constant, and the others are as before
(§6.2.1p4). -/
theorem ecAfter_stat {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    (h : lstatItem dm σ d = some σ1) : ecAfter dm σ.ecs d = σ1.ecs := by
  obtain ⟨σ2, x, t, c, i, p, h1, -, -, -, rfl⟩ := lstatItem_some h
  obtain ⟨d', h2, h3⟩ := lstatDecl_some h1
  have e := ecAfter_ldecl dm h3 t c p
  have hec : σ2.ecs = σ.ecs := by rw [lstatTy_eq h2]; rfl
  have hid : ∀ specs ds, d' = .decl specs ds → ecSpecs dm σ2.ecs specs = σ2.ecs := by
    rintro specs ds rfl
    obtain ⟨ps, tc, hb⟩ := ldecl_lbaseP h3
    unfold ecSpecs
    split
    · simp [lbaseP, lbase, primSpecs, suSpecs, tdSpecs, enumSpecs] at hb
    · rfl
  have key : ∀ specs specs' ds, d' = .decl specs' ds →
      ecAfter dm σ.ecs (.decl (.storage "static" :: specs) ds) = ecAfter dm σ2.ecs d' := by
    rintro specs specs' ds rfl
    funext y
    simp only [ecAfter, hid specs' ds rfl]
    rw [← hec]; rfl
  obtain ⟨specs, ds, rfl, ⟨-, hd⟩ | ⟨pre, u, o, members, -, -, -, hd⟩⟩ := lstatTy_some h2
  · rw [key specs _ ds hd, e, PEnv.bind_ecs, PEnv.bind_ecs]; rfl
  · rw [key specs _ ds hd, e, PEnv.bind_ecs, PEnv.bind_ecs]; rfl

/-- The types of the objects the declarations of block items declare,
in order, completed by their initializers (`ldim`, §6.7.9p22), which
are allocated as the block is entered (§6.2.4p6), but those with static
storage duration, which the program has (`lstatDecl`, §6.2.4p3), with the identifiers
`σ`: those of the declarations of tags (`ltagItem`) and of the types
declared in the statements before them (`tagsS`) count, and the
enumeration constants and typedef names in scope at each declaration
(`lenumDecl`, `ltdefDecl`, §6.2.1p4, p7), which the sizes of its arrays
(§6.7.6.2p1) and its specifiers (§6.7.8p3) may use. -/
def blockTys (σ : PEnv) : List Ast.BlockItem → List CType
  | [] => []
  | .decl _ d :: rest =>
    match ldecl dm σ.ecs σ.stags σ.tds d with
    | some (x, t, c, i) => ldim dm (σ.ecsIn x) σ.tags σ.bits t i :: blockTys (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t i) c default)) rest
    | none =>
      match ltagItem dm σ d with
      | some (σ1, some (x, t, c, i)) =>
        ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i :: blockTys (σ1.bind x (.obj (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) c default)) rest
      | some (σ1, none) => blockTys σ1 rest
      | none =>
        match lenumDecl dm σ d with
        | some σ1 => blockTys σ1 rest
        | none =>
          match ltdefDecl dm σ d with
          | some σ1 => blockTys σ1 rest
          | none =>
            match lstatDecl dm σ d with
            | some (σ1, x, t, c, i) =>
              blockTys (σ1.nextStat.bind x (.obj (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) c default)) rest
            | none => blockTys σ rest
  | .stmt _ s :: rest => blockTys (tagsS dm σ s) rest

/-- A `for` statement whose first clause is a declaration, as the block
it is equivalent to: the scope of the identifiers the declaration
declares is the rest of the declaration and the whole loop, and the
declaration is reached before the first evaluation of the controlling
expression (§6.8.5.3p1). -/
def forBlock (d : Ast.Decl) (c st : Option Ast.Expr) (b : Ast.Stmt) : List Ast.BlockItem :=
  [.decl 0 d, .stmt 0 (.for none c st b)]

mutual
/-- The labels of the `switch` statement whose body is `s` that belong to
it, where the controlling expression has the promoted type `k`, with
the enumeration constants `ec` in scope (`hasL`): the constant of each
`case` label, converted to `k` (§6.8.4.2p5), and each `default` label;
not those in the body of a `switch` statement in `s`, which belong to
that one (§6.8.4.2p3). -/
def swLabels (k : IntKind) (ec : String → Option Int) : Ast.Stmt → List Tgt
  | .labeled _ b => swLabels k ec b
  | .case e b =>
    ((caseVal dm ec e).map fun w => Tgt.case k (dm.convert k w)).toList ++ swLabels k ec b
  | .default b => .dflt :: swLabels k ec b
  | .compound items => swLabelsI k ec items
  | .ifThen _ b | .while _ b | .doWhile b _ | .for _ _ _ b => swLabels k ec b
  | .forDecl d _ _ b => swLabels k (ecAfter dm ec d) b
  | .ifElse _ a b => swLabels k ec a ++ swLabels k ec b
  | _ => []

/-- The labels of block items that belong to the `switch` statement they
are in (`swLabels`); a declaration declares the identifiers of the items
after it (`ecAfter`, §6.2.1p4). -/
def swLabelsI (k : IntKind) (ec : String → Option Int) : List Ast.BlockItem → List Tgt
  | [] => []
  | .stmt _ s :: rest => swLabels k ec s ++ swLabelsI k ec rest
  | .decl _ d :: rest => swLabelsI k (ecAfter dm ec d) rest
end

/-- Whether the labels of the `switch` statement with the controlling
expression `c` and the body `b`, with the identifiers `σ`, are distinct
(§6.8.4.2p3): no two of its `case` constants have the same value once
converted to the promoted type of `c`, and it has at most one `default`
label. -/
def lswOk (σ : PEnv) (c : Ast.Expr) (b : Ast.Stmt) : Bool :=
  match swKind dm σ c with
  | some k => decide (swLabels dm k σ.ecs b).Nodup
  | none => false

/-- `break` ends the `switch` (§6.8.6.3p2). -/
def brkN : LRes → LRes
  | .ok .brk m => .ok .normal m
  | r => r

mutual
/-- Whether a statement is of the fragment, with the identifiers `σ`. -/
def lstmtOk (σ : PEnv) : Ast.Stmt → Bool
  | .expr none | .break | .continue | .goto _ | .return none => true
  | .expr (some e) => peffOk dm σ e
  | .return (some e) => retOk dm σ e
  | .ifThen c t => pcondOk dm σ c && lstmtOk σ t
  | .ifElse c t e => pcondOk dm σ c && lstmtOk σ t && lstmtOk (tagsS dm σ t) e
  | .while c b => pcondOk dm σ c && lstmtOk σ b
  -- the controlling expression is reached after the body, with the types
  -- it declares (`tagsS`)
  | .doWhile b c => pcondOk dm (tagsS dm σ b) c && lstmtOk σ b
  | .for i c st b =>
    i.all (peffOk dm σ) && c.all (pcondOk dm σ) && st.all (peffOk dm σ) && lstmtOk σ b
  | .compound items => litemsOk σ.enter items
  | .forDecl d c st b =>
    -- `litemsOk σ.enter (forBlock d c st b)`, where the declaration
    -- declares an object (`lstmtOk_forDecl`, §6.8.5p3)
    Elab.itemNoLit (.decl 0 d) &&
    match ldecl dm σ.ecs σ.stags σ.tds d with
    | some (x, t, k, none) =>
      ldeclOk dm σ.enter x t && lnoBits σ.tags Elab.fuel t &&
        (c.all (pcondOk dm (σ.enter.bind x (.obj t k default))) &&
        st.all (peffOk dm (σ.enter.bind x (.obj t k default))) &&
        lstmtOk (σ.enter.bind x (.obj t k default)) b)
    | some (x, t, k, some i) =>
      ldeclOk dm σ.enter x (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) &&
        linitIOk dm (σ.enter.bind x (.obj t k default)) (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) i &&
        (c.all (pcondOk dm (σ.enter.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) k default))) &&
          st.all (peffOk dm (σ.enter.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) k default))) &&
          lstmtOk (σ.enter.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) k default)) b)
    | _ => false
  | .labeled _ b | .default b => lstmtOk σ b
  | .case e b => (caseVal dm σ.ecs e).isSome && lstmtOk σ b
  | .switch c b => (swKind dm σ c).isSome && lstmtOk σ b && lswOk dm σ c b

/-- Whether block items are of the fragment: statements, and
declarations of the fragment, without an initializer or with one; the
identifier a declaration declares is in scope after its declarator
(§6.2.1p4, p7), with the type of the declaration in its initializer,
and with the type the initializer completes after it (`ldim`,
§6.7.9p22); and declarations of enumeration constants (`lenumDecl`) and
typedef declarations (`ltdefDecl`), whose identifiers are in scope after
them (§6.2.1p7); and declarations of objects with static storage duration
(`lstatItem`), whose initializers the program evaluates before it starts
(§5.1.2p1). No item has a compound literal whose object the block
allocates (`Elab.itemLit`, §6.5.2.5p5). -/
def litemsOk (σ : PEnv) : List Ast.BlockItem → Bool
  | [] => true
  | .stmt l s :: rest => Elab.itemNoLit (.stmt l s) && lstmtOk σ s && litemsOk (tagsS dm σ s) rest
  | .decl l d :: rest =>
    Elab.itemNoLit (.decl l d) &&
    match ldecl dm σ.ecs σ.stags σ.tds d with
    | some (x, t, c, none) =>
      ldeclOk dm σ x t && lnoBits σ.tags Elab.fuel t && litemsOk (σ.bind x (.obj t c default)) rest
    | some (x, t, c, some i) =>
      ldeclOk dm σ x (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) &&
        linitIOk dm (σ.bind x (.obj t c default)) (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) i &&
        litemsOk (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) c default)) rest
    | none =>
      match ltagItem dm σ d with
      | some (σ1, none) => litemsOk σ1 rest
      | some (σ1, some (x, t, c, none)) =>
        ldeclOk dm σ1 x t && lnoBits σ1.tags Elab.fuel t &&
          litemsOk (σ1.bind x (.obj t c default)) rest
      | some (σ1, some (x, t, c, some i)) =>
        ldeclOk dm σ1 x (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t (some i)) &&
          linitIOk dm (σ1.bind x (.obj t c default)) (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t (some i)) i &&
          litemsOk (σ1.bind x (.obj (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t (some i)) c default)) rest
      | none =>
        match lenumDecl dm σ d with
        | some σ1 => litemsOk σ1 rest
        | none =>
          match ltdefDecl dm σ d with
          | some σ1 => litemsOk σ1 rest
          | none =>
            match lstatItem dm σ d with
            | some σ1 => litemsOk σ1 rest
            | none => false
end

/-- The left operand of a conjunction that holds. -/
theorem band_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> simp_all

/-- The right operand of a conjunction that holds. -/
theorem band_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> simp_all

theorem litemsOk_stmt {dm : DataModel} {σ : PEnv} {l : Nat} {s : Ast.Stmt} {rest : List Ast.BlockItem} :
    litemsOk dm σ (.stmt l s :: rest) = true ↔ Elab.itemNoLit (.stmt l s) = true ∧
      lstmtOk dm σ s = true ∧ litemsOk dm (tagsS dm σ s) rest = true := by
  simp [litemsOk, Bool.and_assoc]

theorem litemsOk_lit {dm : DataModel} {σ : PEnv} {it : Ast.BlockItem} {rest : List Ast.BlockItem}
    (h : litemsOk dm σ (it :: rest) = true) : Elab.itemLit it = false := by
  apply Elab.itemLit_of_noLit
  cases it <;> simp only [litemsOk, Bool.and_eq_true] at h
  · exact h.1
  · exact h.1.1

mutual
/-- The execution of a statement from its beginning (`none`) or from the
label `t` in it (`some t`), in memory `m`, ends with `r`. From the
beginning, the rules are those of `Exec`, and:
- a labeled statement executes the statement after its label (§6.8.1p4);
- `switch` evaluates its controlling expression, converts it to its
  promoted type, and executes its body from the `case` label of that
  value, or else from `default`, or else not at all (§6.8.4.2p4, p5);
  a `break` in the body ends the `switch` (`brkN`, §6.8.6.3p2).
- `goto` jumps out of the statement with its label (§6.8.6.1p2), and
  `return` jumps out of it (§6.8.6.4p2), with the value of its
  expression converted to the return type of the function (§6.8.6.4p3),
  a pointer to another pointer type as `ptrConvRun` says (§6.5.16.1p2);
- a compound statement allocates the objects its declarations declare,
  executes its block items, and ends their lifetimes (§6.2.4p6), or ends
  with `oom` if they do not fit in the address space; a `for` statement
  whose first clause is a declaration runs as the block it is equivalent
  to (`forBlock`, §6.8.5.3p1);
- what follows a substatement, the second substatement of `if` and the
  controlling expression of `do`, has the structure and union types the
  substatement declares (`tagsS`), whose tags are not in scope there
  (§6.2.1p4) but which are types of the program.
A substatement runs as `LRun` says. From a label: the statement whose
label it is runs from its beginning; a `switch` runs its body from an
ordinary label;
a compound statement runs from the block item with the label, then the
items after it (§6.8p3); `if` runs the substatement with the label; a
loop runs its body from the label, then goes on as after its body
(§6.8.5p4). -/
inductive LExec : PEnv → Mem → Ast.Stmt → Option Tgt → LRes → Prop
  | null {σ m} : LExec σ m (.expr none) none (.ok .normal m)
  | expr {σ m e m'} : peff dm σ m e = .ok m' → LExec σ m (.expr (some e)) none (.ok .normal m')
  | exprErr {σ m e x} : peff dm σ m e = .error x → LExec σ m (.expr (some e)) none (lofErr x)
  | ifThenT {σ m c t x m1 r} : pcval dm σ m c = .ok (x, m1) → x ≠ 0 → LRun σ m1 t none r →
      LExec σ m (.ifThen c t) none r
  | ifThenF {σ m c t m1} : pcval dm σ m c = .ok (0, m1) → LExec σ m (.ifThen c t) none (.ok .normal m1)
  | ifThenErr {σ m c t x} : pcval dm σ m c = .error x → LExec σ m (.ifThen c t) none (lofErr x)
  | ifElseT {σ m c t e x m1 r} : pcval dm σ m c = .ok (x, m1) → x ≠ 0 → LRun σ m1 t none r →
      LExec σ m (.ifElse c t e) none r
  | ifElseF {σ m c t e m1 r} : pcval dm σ m c = .ok (0, m1) → LRun (tagsS dm σ t) m1 e none r →
      LExec σ m (.ifElse c t e) none r
  | ifElseErr {σ m c t e x} : pcval dm σ m c = .error x → LExec σ m (.ifElse c t e) none (lofErr x)
  | whileF {σ m c b m1} : pcval dm σ m c = .ok (0, m1) → LExec σ m (.while c b) none (.ok .normal m1)
  | whileErr {σ m c b x} : pcval dm σ m c = .error x → LExec σ m (.while c b) none (lofErr x)
  | whileBrk {σ m c b x m1 m'} : pcval dm σ m c = .ok (x, m1) → x ≠ 0 →
      LRun σ m1 b none (.ok .brk m') → LExec σ m (.while c b) none (.ok .normal m')
  | whileBodyErr {σ m c b x m1 r} : pcval dm σ m c = .ok (x, m1) → x ≠ 0 → LRun σ m1 b none r →
      r.failed = true → LExec σ m (.while c b) none r
  | whileNext {σ m c b x m1 o m' r} : pcval dm σ m c = .ok (x, m1) → x ≠ 0 →
      LRun σ m1 b none (.ok o m') → o ≠ .brk → LExec σ m' (.while c b) none r →
      LExec σ m (.while c b) none r
  | doBrk {σ m b c m'} : LRun σ m b none (.ok .brk m') → LExec σ m (.doWhile b c) none (.ok .normal m')
  | doBodyErr {σ m b c r} : LRun σ m b none r → r.failed = true → LExec σ m (.doWhile b c) none r
  | doF {σ m b c o m' m1} : LRun σ m b none (.ok o m') → o ≠ .brk → pcval dm (tagsS dm σ b) m' c = .ok (0, m1) →
      LExec σ m (.doWhile b c) none (.ok .normal m1)
  | doCondErr {σ m b c o m' x} : LRun σ m b none (.ok o m') → o ≠ .brk → pcval dm (tagsS dm σ b) m' c = .error x →
      LExec σ m (.doWhile b c) none (lofErr x)
  | doNext {σ m b c o m' x m1 r} : LRun σ m b none (.ok o m') → o ≠ .brk → pcval dm (tagsS dm σ b) m' c = .ok (x, m1) →
      x ≠ 0 → LExec σ m1 (.doWhile b c) none r → LExec σ m (.doWhile b c) none r
  | forInit {σ m i c st b m1 r} : peff dm σ m i = .ok m1 → LExec σ m1 (.for none c st b) none r →
      LExec σ m (.for (some i) c st b) none r
  | forInitErr {σ m i c st b x} : peff dm σ m i = .error x →
      LExec σ m (.for (some i) c st b) none (lofErr x)
  | forF {σ m c st b m1} : condv (pcval dm σ) m c = .ok (0, m1) →
      LExec σ m (.for none c st b) none (.ok .normal m1)
  | forCondErr {σ m c st b x} : condv (pcval dm σ) m c = .error x →
      LExec σ m (.for none c st b) none (lofErr x)
  | forBrk {σ m c st b x m1 m'} : condv (pcval dm σ) m c = .ok (x, m1) → x ≠ 0 →
      LRun σ m1 b none (.ok .brk m') → LExec σ m (.for none c st b) none (.ok .normal m')
  | forBodyErr {σ m c st b x m1 r} : condv (pcval dm σ) m c = .ok (x, m1) → x ≠ 0 → LRun σ m1 b none r →
      r.failed = true → LExec σ m (.for none c st b) none r
  | forStepErr {σ m c st b x m1 o m' y} : condv (pcval dm σ) m c = .ok (x, m1) → x ≠ 0 →
      LRun σ m1 b none (.ok o m') → o ≠ .brk → stepv (peff dm σ) m' st = .error y →
      LExec σ m (.for none c st b) none (lofErr y)
  | forNext {σ m c st b x m1 o m' m'' r} : condv (pcval dm σ) m c = .ok (x, m1) → x ≠ 0 →
      LRun σ m1 b none (.ok o m') → o ≠ .brk → stepv (peff dm σ) m' st = .ok m'' →
      LExec σ m'' (.for none c st b) none r → LExec σ m (.for none c st b) none r
  | brk {σ m} : LExec σ m .break none (.ok .brk m)
  | cont {σ m} : LExec σ m .continue none (.ok .cont m)
  | goto {σ m l} : LExec σ m (.goto l) none (.jump (.goto l) m)
  | ret {σ m} : LExec σ m (.return none) none (.jump (.ret none) m)
  | retv {σ m e v m' fp} : ptrConvRun dm σ σ.ret (qty dm σ e) (fun m => qval dm σ m e) m = .ok (v, m', fp) →
      LExec σ m (.return (some e)) none (.jump (.ret (some (σ.ret, retConv dm σ.ret v))) m')
  | retvErr {σ m e x} : ptrConvRun dm σ σ.ret (qty dm σ e) (fun m => qval dm σ m e) m = .error x →
      LExec σ m (.return (some e)) none (lofErr x)
  | block {σ m items m1 ps r} :
      lalloc dm (tagsI dm σ.enter items).tags m (blockTys dm σ.enter items) = some (m1, ps) →
      LItemsRun σ.enter ps m1 items none r → LExec σ m (.compound items) none (lkill ps r)
  | blockOom {σ m items t} : lalloc dm (tagsI dm σ.enter items).tags m (blockTys dm σ.enter items) = none →
      LExec σ m (.compound items) t .oom
  | forDecl {σ m d c st b t r} :
      LExec σ m (.compound [.decl 0 d, .stmt 0 (.for none c st b)]) t r →
      LExec σ m (.forDecl d c st b) t r
  | labeled {σ m l b r} : LRun σ m b none r → LExec σ m (.labeled l b) none r
  | case {σ m e b r} : LRun σ m b none r → LExec σ m (.case e b) none r
  | default {σ m b r} : LRun σ m b none r → LExec σ m (.default b) none r
  | switchErr {σ m c b x} : pcval dm σ m c = .error x → LExec σ m (.switch c b) none (lofErr x)
  | switchNone {σ m c b k x m1} : swKind dm σ c = some k → pcval dm σ m c = .ok (x, m1) →
      hasL dm σ.ecs (.case k (dm.convert k x)) b = false → hasL dm σ.ecs .dflt b = false →
      LExec σ m (.switch c b) none (.ok .normal m1)
  | switchCase {σ m c b k x m1 r} : swKind dm σ c = some k → pcval dm σ m c = .ok (x, m1) →
      hasL dm σ.ecs (.case k (dm.convert k x)) b = true →
      LRun σ m1 b (some (.case k (dm.convert k x))) r → LExec σ m (.switch c b) none (brkN r)
  | switchDflt {σ m c b k x m1 r} : swKind dm σ c = some k → pcval dm σ m c = .ok (x, m1) →
      hasL dm σ.ecs (.case k (dm.convert k x)) b = false → hasL dm σ.ecs .dflt b = true →
      LRun σ m1 b (some .dflt) r → LExec σ m (.switch c b) none (brkN r)
  -- from a label
  | labeledHit {σ m l b r} : LRun σ m b none r → LExec σ m (.labeled l b) (some (.named l)) r
  | labeledL {σ m l b t r} : t ≠ .named l → LRun σ m b (some t) r →
      LExec σ m (.labeled l b) (some t) r
  | switchL {σ m c b l r} : LRun σ m b (some (.named l)) r →
      LExec σ m (.switch c b) (some (.named l)) (brkN r)
  | caseHit {σ m e b t r} : hitCase dm σ.ecs e t = true → LRun σ m b none r →
      LExec σ m (.case e b) (some t) r
  | caseL {σ m e b t r} : hitCase dm σ.ecs e t = false → LRun σ m b (some t) r →
      LExec σ m (.case e b) (some t) r
  | defaultHit {σ m b r} : LRun σ m b none r → LExec σ m (.default b) (some .dflt) r
  | defaultL {σ m b t r} : t ≠ .dflt → LRun σ m b (some t) r → LExec σ m (.default b) (some t) r
  | blockL {σ m items t m1 ps r} :
      lalloc dm (tagsI dm σ.enter items).tags m (blockTys dm σ.enter items) = some (m1, ps) →
      LItemsRun σ.enter ps m1 items (some t) r → LExec σ m (.compound items) (some t) (lkill ps r)
  | ifThenL {σ m c b t r} : hasL dm σ.ecs t b = true → LRun σ m b (some t) r →
      LExec σ m (.ifThen c b) (some t) r
  | ifElseL1 {σ m c a b t r} : hasL dm σ.ecs t a = true → LRun σ m a (some t) r →
      LExec σ m (.ifElse c a b) (some t) r
  | ifElseL2 {σ m c a b t r} : hasL dm σ.ecs t a = false → LRun (tagsS dm σ a) m b (some t) r →
      LExec σ m (.ifElse c a b) (some t) r
  | whileLBrk {σ m c b t m'} : LRun σ m b (some t) (.ok .brk m') →
      LExec σ m (.while c b) (some t) (.ok .normal m')
  | whileLErr {σ m c b t r} : LRun σ m b (some t) r → r.failed = true →
      LExec σ m (.while c b) (some t) r
  | whileLNext {σ m c b t o m' r} : LRun σ m b (some t) (.ok o m') → o ≠ .brk →
      LExec σ m' (.while c b) none r → LExec σ m (.while c b) (some t) r
  | doLBrk {σ m b c t m'} : LRun σ m b (some t) (.ok .brk m') →
      LExec σ m (.doWhile b c) (some t) (.ok .normal m')
  | doLErr {σ m b c t r} : LRun σ m b (some t) r → r.failed = true →
      LExec σ m (.doWhile b c) (some t) r
  | doLF {σ m b c t o m' m1} : LRun σ m b (some t) (.ok o m') → o ≠ .brk → pcval dm (tagsS dm σ b) m' c = .ok (0, m1) →
      LExec σ m (.doWhile b c) (some t) (.ok .normal m1)
  | doLCondErr {σ m b c t o m' x} : LRun σ m b (some t) (.ok o m') → o ≠ .brk →
      pcval dm (tagsS dm σ b) m' c = .error x → LExec σ m (.doWhile b c) (some t) (lofErr x)
  | doLNext {σ m b c t o m' x m1 r} : LRun σ m b (some t) (.ok o m') → o ≠ .brk →
      pcval dm (tagsS dm σ b) m' c = .ok (x, m1) → x ≠ 0 → LExec σ m1 (.doWhile b c) none r →
      LExec σ m (.doWhile b c) (some t) r
  | forInitL {σ m i c st b t r} : LExec σ m (.for none c st b) (some t) r →
      LExec σ m (.for (some i) c st b) (some t) r
  | forLBrk {σ m c st b t m'} : LRun σ m b (some t) (.ok .brk m') →
      LExec σ m (.for none c st b) (some t) (.ok .normal m')
  | forLErr {σ m c st b t r} : LRun σ m b (some t) r → r.failed = true →
      LExec σ m (.for none c st b) (some t) r
  | forLStepErr {σ m c st b t o m' y} : LRun σ m b (some t) (.ok o m') → o ≠ .brk →
      stepv (peff dm σ) m' st = .error y → LExec σ m (.for none c st b) (some t) (lofErr y)
  | forLNext {σ m c st b t o m' m'' r} : LRun σ m b (some t) (.ok o m') → o ≠ .brk →
      stepv (peff dm σ) m' st = .ok m'' → LExec σ m'' (.for none c st b) none r →
      LExec σ m (.for none c st b) (some t) r

/-- The execution of a statement, where a `goto` out of the execution
from its beginning or from a label (`LExec`) to a label in the statement
runs the statement again from that label (§6.8.6.1p2). -/
inductive LRun : PEnv → Mem → Ast.Stmt → Option Tgt → LRes → Prop
  | run {σ m st t r0 r} : LExec σ m st t r0 → LCatch σ st r0 r → LRun σ m st t r

/-- How the execution of `st` ends when an execution of it ends with
`r0`: a `goto` to a label in `st` runs `st` again from the label. -/
inductive LCatch : PEnv → Ast.Stmt → LRes → LRes → Prop
  | pass {σ st r} : (∀ l m, r = .jump (.goto l) m → hasL dm σ.ecs (.named l) st = false) →
      LCatch σ st r r
  | again {σ st l m r} : hasL dm σ.ecs (.named l) st = true → LRun σ m st (some (.named l)) r →
      LCatch σ st (.jump (.goto l) m) r

/-- The execution of block items from their beginning or from a label
in them (§6.8p3), with the identifiers `σ` and the objects `ps` of the
declarations among them: a declaration binds its identifier to the next
object for the items after it (§6.2.1p4, p7), and, where it is reached,
makes it indeterminate or initializes it (§6.2.4p6); a declaration of
enumeration constants (`lenumDecl`) declares them for the items after it
(§6.7.2.2p3), and a typedef declaration (`ltdef`) its typedef name
(§6.7.8p3); neither does anything where it is reached. Nor does the
declaration of an object with static storage duration (`lstatItem`),
which is initialized before the program starts, and not where its
declaration is reached (§5.1.2p1, §6.2.4p3, §6.8p3): it only makes its
identifier denote the object for the items after it. -/
inductive LItems : PEnv → List Pointer → Mem → List Ast.BlockItem → Option Tgt → LRes → Prop
  | nil {σ m} : LItems σ [] m [] none (.ok .normal m)
  | next {σ ps m l s rest m' r} : LRun σ m s none (.ok .normal m') →
      LItemsRun (tagsS dm σ s) ps m' rest none r →
      LItems σ ps m (.stmt l s :: rest) none r
  | stop {σ ps m l s rest r} : LRun σ m s none r → (∀ m', r ≠ .ok .normal m') →
      LItems σ ps m (.stmt l s :: rest) none r
  | nextL {σ ps m l s rest t m' r} : hasL dm σ.ecs t s = true → LRun σ m s (some t) (.ok .normal m') →
      LItemsRun (tagsS dm σ s) ps m' rest none r → LItems σ ps m (.stmt l s :: rest) (some t) r
  | stopL {σ ps m l s rest t r} : hasL dm σ.ecs t s = true → LRun σ m s (some t) r →
      (∀ m', r ≠ .ok .normal m') → LItems σ ps m (.stmt l s :: rest) (some t) r
  | skipL {σ ps m l s rest t r} : hasL dm σ.ecs t s = false → LItemsRun (tagsS dm σ s) ps m rest (some t) r →
      LItems σ ps m (.stmt l s :: rest) (some t) r
  | decl {σ p ps m l d rest x t c m1 r} : ldecl dm σ.ecs σ.stags σ.tds d = some (x, t, c, none) →
      lundef dm σ.tags m p t = .ok m1 → LItemsRun (σ.bind x (.obj t c p)) ps m1 rest none r →
      LItems σ (p :: ps) m (.decl l d :: rest) none r
  | declErr {σ p ps m l d rest x t c u} : ldecl dm σ.ecs σ.stags σ.tds d = some (x, t, c, none) →
      lundef dm σ.tags m p t = .error u → LItems σ (p :: ps) m (.decl l d :: rest) none (.ub u)
  | declI {σ p ps m l d rest x t c i m1 r} : ldecl dm σ.ecs σ.stags σ.tds d = some (x, t, c, some i) →
      linitI dm (σ.bind x (.obj t c p)) m (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) p i = .ok m1 →
      LItemsRun (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) c p)) ps m1 rest none r →
      LItems σ (p :: ps) m (.decl l d :: rest) none r
  | declIErr {σ p ps m l d rest x t c i u} : ldecl dm σ.ecs σ.stags σ.tds d = some (x, t, c, some i) →
      linitI dm (σ.bind x (.obj t c p)) m (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) p i = .error u →
      LItems σ (p :: ps) m (.decl l d :: rest) none (lofErr u)
  | declL {σ p ps m l d rest x t c i tg r} : ldecl dm σ.ecs σ.stags σ.tds d = some (x, t, c, i) →
      LItemsRun (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t i) c p)) ps m rest (some tg) r →
      LItems σ (p :: ps) m (.decl l d :: rest) (some tg) r
  | fwd {σ ps m l u x rest tg r} :
      LItemsRun (σ.fwdTag (if u then .union else .struct) x) ps m rest tg r →
      LItems σ ps m (.decl l (.decl [.suRef u x] []) :: rest) tg r
  | tagDef {σ ps m l u o members ds rest tg σ1 r} :
      σ.defBlock dm u o members = some σ1 →
      LItems σ1 ps m (.decl l (.decl [.suRef u (tagOf o)] ds) :: rest) tg r →
      LItems σ ps m (.decl l (.decl [.su u o members] ds) :: rest) tg r
  | enumD {σ ps m l o items c rest tg σ1 r} : lenumerators dm (σ.enumTag o) items 0 = some σ1 →
      LItemsRun σ1 ps m rest tg r →
      LItems σ ps m (.decl l (.decl [.enum o items c] []) :: rest) tg r
  | tdefD {σ ps m l d rest tg x t c r} : ltdef dm σ d = some (x, t, c) →
      LItemsRun (σ.bind x (.tdef t c)) ps m rest tg r →
      LItems σ ps m (.decl l d :: rest) tg r
  | statD {σ ps m l d rest tg σ1 r} : lstatItem dm σ d = some σ1 →
      LItemsRun σ1 ps m rest tg r →
      LItems σ ps m (.decl l d :: rest) tg r

/-- `LRun` for block items. -/
inductive LItemsRun : PEnv → List Pointer → Mem → List Ast.BlockItem → Option Tgt → LRes → Prop
  | run {σ ps m items t r0 r} : LItems σ ps m items t r0 → LCatchI σ ps items r0 r → LItemsRun σ ps m items t r

/-- `LCatch` for block items. -/
inductive LCatchI : PEnv → List Pointer → List Ast.BlockItem → LRes → LRes → Prop
  | pass {σ ps items r} : (∀ l m, r = .jump (.goto l) m → hasLI dm σ.ecs (.named l) items = false) →
      LCatchI σ ps items r r
  | again {σ ps items l m r} : hasLI dm σ.ecs (.named l) items = true →
      LItemsRun σ ps m items (some (.named l)) r → LCatchI σ ps items (.jump (.goto l) m) r
end

end safecc.Front.Sem
