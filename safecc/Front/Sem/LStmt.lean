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

The constant expression of a `case` label is an integer constant
expression of the fragment (`caseVal`, §6.8.4.2p3, §6.6p6).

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
accesses (§6.5p2); because the objects of a block do not fit in the
address space, a limit of the implementation (§5.2.4.1); or because an object of
the implementation was overwritten (`Err.clobbered`). -/
inductive LRes where
  | ok (o : Out) (m : Mem)
  | jump (j : Jump) (m : Mem)
  | ub (u : UB)
  | unseq
  | oom
  | clobbered

/-- The end of an execution an expression's failure gives. -/
def lofErr : Err → LRes
  | .ub u => .ub u
  | .unseq => .unseq
  | .room => .oom
  | .clobbered => .clobbered

/-- Whether an execution ended without completing: by a jump, or by a
failure. The statements around it end with it too. -/
def LRes.failed : LRes → Bool
  | .ok .. => false
  | _ => true

/-- Whether an execution ended with a failure. -/
def LRes.bad : LRes → Bool
  | .ub _ | .unseq | .oom | .clobbered => true
  | _ => false

variable (dm : DataModel) (σ : PEnv)

/-- The identifiers `σ` with `x` declared as `d`, which hides a
declaration of `x` in an enclosing scope (§6.2.1p4). -/
def PEnv.bind (σ : PEnv) (x : String) (d : PDen) : PEnv :=
  { σ with ids := fun y => if y = x then some d else σ.ids y }

/-- The operands of `sizeof` in the integer constant expressions of the
fragment (§6.6p6) that are lvalues: an identifier, an element `E[c]` of an
array or of what a pointer points to, with `c` an integer constant
expression, `*E` and a member, in parentheses or not. The operand is not
evaluated (§6.5.3.4p2, §6.6p6). -/
def szShape : Ast.Expr → Bool
  | .ident _ => true
  | .paren e | .unary "*" e | .member e _ _ => szShape e
  | .index a i => szShape a && (iceVal dm σ i).isSome
  | _ => false

/-- The values of the `sizeof` and `_Alignof` expressions in an integer
constant expression (§6.6p6, §6.5.3.4p2, p3), and of `offsetof` as
`<stddef.h>` expands it, an integer constant expression of the type
`size_t` (`(size_t)&((T *)0)->m`, `offAddr`, §7.19p3), with the
identifiers, the tags and the types in scope `σ`: the size of the type of the object that
the operand, an lvalue (`szShape`), designates (`pty`), not converted
(§6.3.2.1p2, p3), and the size or the alignment of the type a type name
names (`ltyName`, §6.7.7p2), where the type is complete (`szVal`,
§6.5.3.4p1). -/
def szScope : Ast.Expr → Option Nat
  | .sizeofE e =>
    if szShape dm σ e then
      match pty dm σ e with
      | some (.lv t _) => szVal dm σ.tags false t
      | _ => none
    else none
  | .sizeofT tn => (ltyName σ.stags σ.tds tn).bind (szVal dm σ.tags false)
  | .alignofT tn => (ltyName σ.stags σ.tds tn).bind (szVal dm σ.tags true)
  | .cast tn e => offCast dm σ tn e
  | _ => none

/-- The type of the controlling expression `c` of a generic selection in an integer
constant expression (§6.5.1.1p2), converted as a value is (§6.3.2.1p2, p3), where
`c`, which is not evaluated (§6.5.1.1p3), is itself an integer constant expression,
`gen` giving the values of the generic selections in it, or an lvalue of the form
`szShape`. -/
def genCtlTy (gen : Ast.Expr → Option (IntKind × Int)) (c : Ast.Expr) : Option CType :=
  match iceValS dm σ σ.tds (szScope dm σ) gen c with
  | some (k, _) => some (.int k)
  | none =>
    if szShape dm σ c then
      match pty dm σ c with
      | some (.lv t q) => some (Cl.lv t q).vt
      | _ => none
    else none

/-- The type and the value of a generic selection in an integer constant expression
(§6.6p6, §6.5.1.1p4), with the identifiers `σ` in scope: those of the expression of the
association that it takes for the type of its controlling expression (`genIx`,
`genCtlTy`). The expressions of all associations are integer constant expressions,
in which generic selections nest up to a depth that the number gives. -/
def genScope : Nat → Ast.Expr → Option (IntKind × Int)
  | d + 1, .generic c as =>
    let val (a : Ast.GenericAssoc) : Option (IntKind × Int) := match a with
      | .mk _ e => iceValS dm σ σ.tds (szScope dm σ) (genScope d) e
    match genCtlTy dm σ (genScope d) c with
    | some ct =>
      if objTy σ.tags ct && genOk σ as && as.all fun a => (val a).isSome then
        (genIx σ ct as).bind fun i => as[i]?.bind val
      else none
    | none => none
  | _, _ => none

/-- How deep generic selections nest in the integer constant expressions of the
fragment (`genScope`). -/
def genDepth : Nat := 4

/-- The type and the value of an integer constant expression of the
fragment with the identifiers `σ` in scope (§6.6p6): as `iceVal`, with
casts to the types typedef names in scope name (§6.7.8p3), with
`sizeof` of the objects and `sizeof` and `_Alignof` of the types in scope
and `offsetof` (`szScope`), and with generic selections (`genScope`): the values of
enumerators (§6.7.2.2p2), the sizes of the
arrays declarators declare (§6.7.6.2p1) and the expressions of static
assertions (§6.7.10p1). -/
def iceT (e : Ast.Expr) : Option (IntKind × Int) :=
  iceValS dm σ σ.tds (szScope dm σ) (genScope dm σ genDepth) e

/-- A static assertion of the fragment (§6.7.10), with the identifiers
`σ`: its constant expression is an integer constant expression
(§6.7.10p1, §6.6p6) of the fragment (`iceT`), whose value does not
compare equal to 0 (§6.7.10p2). A static assertion whose value is 0
violates the constraint (§6.7.10p2), and one whose expression is not an
integer constant expression the syntax (§6.7.10p1): neither is of the
fragment. It declares nothing (§6.7p2). -/
def lassertOk (dm : DataModel) (σ : PEnv) : Ast.Decl → Bool
  | .assert e _ =>
    match iceT dm σ e with
    | some (_, v) => v != 0
    | none => false
  | .decl .. => false

theorem lassertOk_some {dm : DataModel} {σ : PEnv} {d : Ast.Decl} (h : lassertOk dm σ d = true) :
    ∃ e msg k v, d = .assert e msg ∧ iceT dm σ e = some (k, v) ∧ v ≠ 0 := by
  unfold lassertOk at h
  split at h
  · rename_i e msg
    split at h
    · rename_i k v hv
      exact ⟨e, msg, k, v, rfl, hv, by simpa using h⟩
    · cases h
  · cases h

/-- The identifiers `σ` after the enumerators `items` of an enumeration
(§6.7.2.2), where an enumerator without a value has the value `next`, or
`none` if they are not of the fragment. Each enumerator declares its
identifier an enumeration constant (§6.4.4.3p2, §6.7.2.2p3), in scope
just after the enumerator (§6.2.1p7), with the value of its integer
constant expression (`iceT`, §6.6p6) or, without one, that of the
enumerator before it plus 1, or 0 for the first (§6.7.2.2p3); the value
is representable as an `int` (§6.7.2.2p2). -/
def lenumerators (dm : DataModel) (σ : PEnv) : List Ast.Enumerator → Int → Option PEnv
  | [], _ => some σ
  | .mk x v :: rest, next =>
    match (match v with
      | some e => (iceT dm σ e).map (·.2)
      | none => some next) with
    | some w => if dm.inRange .int w then lenumerators dm (σ.bind x (.enumC w)) rest (w + 1) else none
    | none => none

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
of its object (§6.2.6.1p4), unchanged, and so is a value of a floating return
type, whose encoding has the bits of the type. So the result is always a value
of a scalar, structure or union return type. -/
def retConv (rt : CType) (v : SV) : SV :=
  match rt, v with
  | .int k, v => if k.isChar then v.conv dm k else .int (dm.convert k v.toInt)
  | .pointer .., v => .ptr v.toPtr
  | .composite .., .agg bs => .agg bs
  | .composite .., _ => .agg []
  | .float k, v => .flt k (v.toBits % 2 ^ (8 * fltSize k))
  | _, v => v

theorem retConv_int (k : IntKind) (v : SV) :
    retConv dm (.int k) v = if k.isChar then v.conv dm k else .int (dm.convert k v.toInt) := by
  cases v <;> rfl

/-- Whether the expression of a `return` statement is of the fragment:
of integer type, in a function that returns an integer type; of the
return type, a structure or union type; of an integer or a floating type,
in a function that returns one; a pointer in a function that returns a `_Bool` (§6.3.1.2p1); a pointer that may be assigned
to an object of the pointer return type, of that type or, where one of
the two points to `void`, of another (`ptrAsg`); or a null pointer
constant in a function that returns a pointer (§6.8.6.4p1, p3,
§6.5.16.1p1, §6.3.2.3p3). A pointer return type points to `void`, to
an object type of the types in scope (§6.2.5p1, §6.7.2.3p4) or an array of
unknown size (`opTy`), or to a
function type of the fragment (`fnTy`), which the
declarations of the fragment always give. -/
def retOk (e : Ast.Expr) : Bool :=
  match qty dm σ e with
  | some cl =>
    match σ.ret, cl.vt with
    | .int _, .int _ | .int _, .float _ => true
    | .int k, .pointer .. => k == .bool
    | .float k, .int _ | .float k, .float _ => fragFlt k
    | .pointer q u, .pointer .. =>
      ptrAsg σ.ret cl.vt false (voidNull dm σ e == some true) && (u == .void || opTy σ.tags u || q == {} && fnTy σ.tags u)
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
def PEnv.erase (σ : PEnv) : PEnv :=
  { σ with ids := fun y => (σ.ids y).map PDen.erase, file := fun y => (σ.file y).map fun r => (r.1, r.2.1, default) }

@[simp] theorem PEnv.erase_ecs (σ : PEnv) : σ.erase.ecs = σ.ecs := by
  funext y
  simp only [PEnv.ecs, PEnv.erase]
  rcases σ.ids y with _ | (_ | _ | _ | _) <;> rfl

@[simp] theorem PEnv.erase_tds (σ : PEnv) : σ.erase.tds = σ.tds := by
  funext y
  simp only [PEnv.tds, PEnv.erase]
  rcases σ.ids y with _ | (_ | _ | _ | _) <;> rfl

/-- The classification of a compound literal in the scope of other
identifiers, which denote the same but for where the objects are: the
same, where those of the expressions of its list are. -/
theorem qty_lit_congr {dm : DataModel} {σ σ' : PEnv}
    (hid : ∀ y, (σ'.ids y).map PDen.erase = (σ.ids y).map PDen.erase) (ht : σ'.tags = σ.tags)
    (hb : σ'.bits = σ.bits) (hq : σ'.cq = σ.cq) (hn : ∀ e, nullConst dm σ' e = nullConst dm σ e)
    (hv : ∀ e, voidNull dm σ' e = voidNull dm σ e)
    {specs : List Ast.Spec} {d : Ast.Declarator} {items : List Ast.InitItem} {b : Bool}
    (ih : (∃ t c p, d.name?.bind σ.ids = some (.obj t c p)) → qtyTab dm σ' items = qtyTab dm σ items) :
    qty dm σ' (.compound (.mk specs d) items b) = qty dm σ (.compound (.mk specs d) items b) := by
  have he : σ'.ecs = σ.ecs := by
    funext y
    have := hid y
    simp only [PEnv.ecs]
    rcases h1 : σ'.ids y with _ | (_ | _ | _ | _) <;> rcases h2 : σ.ids y with _ | (_ | _ | _ | _) <;>
      simp_all [PDen.erase, enumOf]
  have hs : (scratchPtr σ').isSome = (scratchPtr σ).isSome := by
    have := hid scratchId
    unfold scratchPtr
    rcases h1 : σ'.ids scratchId with _ | (_ | _ | _ | _) <;>
      rcases h2 : σ.ids scratchId with _ | (_ | _ | _ | _) <;>
      simp_all [PDen.erase]
    repeat' split
    all_goals simp_all
  rw [qty, qty]
  simp only [linitIOkQ_congr he ht hb hq hs hn hv, ht]
  rcases hd : d.name? with _ | y
  · rfl
  · have := hid y
    simp only [hd, Option.bind_some] at ih ⊢
    rcases h1 : σ'.ids y with _ | (_ | _ | _ | _) <;> rcases h2 : σ.ids y with _ | (_ | _ | _ | _) <;>
      simp only [h1, h2, Option.map_some, Option.map_none, PDen.erase, Option.some.injEq,
        reduceCtorEq, PDen.obj.injEq] at this ⊢
    rw [ih ⟨_, _, _, h2⟩, this.1, this.2.1]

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

/-- The size of an array declarator of a member or of a parameter of the
fragment (§6.7.6.2p1): an integer constant (`litSize`), or the value of an
integer constant expression (§6.6p6, `caseVal`). -/
def lsize (ec : String → Option Int) (e : Ast.Expr) : Option Int := (litSize e).or (caseVal dm ec e)

/-- The size of an array declarator of a declaration of the fragment of an
object or a typedef name (§6.7.6.2p1): an integer constant (`litSize`), or
the value of an integer constant expression with the identifiers `σ` in
scope (`iceT`, §6.6p6). -/
def lsizeT (σ : PEnv) (e : Ast.Expr) : Option Int := (litSize e).or ((iceT dm σ e).map (·.2))

/-- The values of `sizeof` and `_Alignof` of a type name (§6.5.3.4p2, p3)
with the tags, the typedef names and the types in scope `σ`, where the
type is complete (`szVal`, §6.5.3.4p1): in the member declarations of a
structure or union its own type is not (§6.7.2.1p8). -/
def szTypes (σ : PEnv) : Ast.Expr → Option Nat
  | .sizeofT tn => (ltyName σ.stags σ.tds tn).bind (szVal dm σ.tags false)
  | .alignofT tn => (ltyName σ.stags σ.tds tn).bind (szVal dm σ.tags true)
  | _ => none

/-- The size of an array declarator of a member of the fragment
(§6.7.6.2p1), with the identifiers `σ` in scope: an integer constant
(`litSize`), or the value of an integer constant expression (§6.6p6)
with the enumeration constants, the typedef names and the sizes of the
types in scope (`szTypes`). -/
def lsizeM (σ : PEnv) (e : Ast.Expr) : Option Int :=
  (litSize e).or ((iceValS dm (PEnv.ofEcs σ.ecs) σ.tds (szTypes dm σ) (fun _ => none) e).map (·.2))

/-- The type of a parameter declared with the type `tc.1` and the
qualifiers `tc.2` (§6.7.6.3p7), without its own qualifiers, which are not part
of the type of the function (§6.7.6.3p15; `lqual`): an array type (named by a typedef name,
§6.7.8p3), also of arrays, structures or unions, is adjusted to a
pointer to the element type, with the qualifiers of the array's elements
(§6.7.3p9), the pointer itself not qualified; a
function type (named by a typedef name) is adjusted to a pointer to the
function type (§6.7.6.3p8);
another type is the type of the parameter. -/
def ladjust : CType × Qual → Option CType
  | (.array e _, c) => some (.pointer c.quals e)
  | (.function r ps v, c) => if c ≠ {} then none else some (.pointer {} (.function r ps v))
  | (t, _) => some t

/-- The qualifiers of a parameter declared with the type `tc.1` and the
qualifiers `tc.2` (§6.7.3p6): the pointer to which an array type
is adjusted has none, as the qualifiers are those of the elements
(§6.7.3p9, §6.7.6.3p7), nor has that to which a function type is. -/
def lqual : CType × Qual → Qual
  | (.array .., _) | (.function .., _) => {}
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

/-- Whether a parameter of a function may be declared as an array of
elements of the type `t` in the fragment (§6.7.6.2p1): of a scalar type, a structure or union type, or
of arrays of a known size, as a typedef name may name them (§6.7.8p3). An
array type of unknown size is incomplete (§6.7.6.2p4). That a structure or union type is complete here is a
constraint (§6.7.6.2p1) that is left to the implementation: the parameter is a pointer to the type in any case. -/
def parElTy : CType → Bool
  | .array _ n => n != 0
  | .composite .. => true
  | t => scalarTy t

/-- The size of the array declarator of a parameter of a function
declarator that is not part of a definition (§6.7.6.2p1): none, or an
integer constant (`litSize`, §6.4.4.1) greater than zero. -/
def protoSize : Option Ast.Expr → Bool
  | none => true
  | some e => (litSize e).any (0 < ·)

/-- The type of a parameter declaration of a function declarator that is
not part of a definition (§6.7.6.3): declaration specifiers that name a
type (`lbase`) and a declarator, abstract or not, of pointer declarators
whose qualifiers are `const` or `restrict` (`ptrDecl`), either
* the identifier, or none, itself, the parameter of the type `ladjust`
  gives; or
* an array declarator of the identifier, or of none, without
  qualifiers, of a size that is none or an integer constant greater than
  zero (`protoSize`), whose elements are of a scalar type or arrays
  (`parElTy`): the parameter is adjusted to a pointer to the element type, not
  `const`-qualified (§6.7.6.3p7), so `int []` declares an `int *`.
The identifier, if any, has function prototype scope (§6.2.1p4) and does
not matter. -/
def lprotoParam (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual)) :
    Ast.Param → Option CType
  | .mk specs (.mk ptrs d) =>
    match d, lbaseP st td specs ptrs with
    | .ident _, some tc0 | .none, some tc0 =>
      if ptrs.all pquOk then ladjust (ptrDecl tc0 ptrs) else none
    | .array (.ident _) [] sz, some tc0 | .array .none [] sz, some tc0 =>
      let tc := ptrDecl tc0 ptrs
      if ptrs.all pquOk && parElTy tc.1 && protoSize sz then
        some (.pointer tc.2.quals tc.1)
      else none
    | _, _ => none

/-- The identifier of a parameter declaration, if it has one (§6.7.6.3p6,
§6.7.7). -/
def paramIdent : Ast.Param → Option String
  | .mk _ (.mk _ (.ident x)) => some x
  | _ => none

/-- What the identifiers name, `f`, where one more declaration, of `x` if it has an
identifier, hides what `x` named (§6.2.1p4). -/
def hideId {α : Type} (f : String → Option α) : Option String → String → Option α
  | some x => fun y => if y = x then none else f y
  | none => f

/-- The identifier of a parameter, if it has one (§6.7.6p1). -/
def parName : Ast.Param → Option String
  | .mk _ d => d.name?

/-- The parameter declarations of a function declaration of the fragment
(`lprotoParam`), one after the other: each is in scope in those after it
(§6.2.1p4, p7), so that a typedef name does not name its type there if a
parameter has that name. -/
def lprotoParamL (st : String → Option (CompositeKind × String)) :
    (String → Option (CType × Qual)) → List Ast.Param → Option (List CType)
  | _, [] => some []
  | td, p :: ps => (lprotoParam st td p).bind fun t => (lprotoParamL st (hideId td (parName p)) ps).map (t :: ·)

/-- The parameter type list of a function declaration of the fragment:
`void`, for no parameters (§6.7.6.3p10), or parameter declarations
(`lprotoParamL`). An empty list declares no prototype (§6.7.6.3p14) and is
not of the fragment. The types of the parameters. -/
def lprotoParams (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual)) :
    List Ast.Param → Option (List CType)
  | [] => none
  | [.mk [.prim "void"] (.mk [] .none)] => some []
  | ps => lprotoParamL st td ps

/-- The parameters of a function whose parameter type list declares `ps` and
ends in `, ...` where `va` (§6.7.6.3p9): then the function takes a variable
number of arguments after those for them, and the type of the function has a
last parameter `a` for these, of the type `argsTy`, which no type of
the source is. So the type differs from that of every function that takes a
fixed number of arguments, or has other parameters (§6.7.6.3p15). At least
one parameter comes before the ellipsis (§6.7.6p1). -/
def lellipsis {α : Type} (va : Bool) (a : α) (ps : List α) : Option (List α) :=
  if va then if ps.isEmpty then none else some (ps ++ [a]) else some ps

theorem lellipsis_some {α : Type} {va : Bool} {a : α} {ps qs : List α} (h : lellipsis va a ps = some qs) :
    qs = if va then ps ++ [a] else ps := by
  unfold lellipsis at h
  cases va
  · cases h; rfl
  · simp only [↓reduceIte] at h
    split at h
    · cases h
    · cases h; rfl

theorem lellipsis_ne {α : Type} {va : Bool} {a : α} {ps qs : List α} (h : lellipsis va a ps = some qs) :
    (va && ps.isEmpty) = false := by
  cases va with
  | false => rfl
  | true =>
    cases ps with
    | nil => cases h
    | cons => rfl

@[simp] theorem lellipsis_false {α : Type} (a : α) (ps : List α) : lellipsis false a ps = some ps := rfl

/-- The declarator of a declaration of a function of the fragment that
is not a definition (§6.7.6.3, §6.9.1): as `lfunDecl`, with the
unqualified version of the type the specifiers and the pointer declarators
give for the return type (§6.7.6.3p5), but the
parameters may be unnamed (`lprotoParams`); those that are named have
distinct identifiers (§6.7p3). The parameter type list may end in `, ...`
(`lellipsis`). The identifier, the return type and the parameter types. -/
def lprotoDecl (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual))
    (specs : List Ast.Spec) :
    Ast.Declarator → Option (String × CType × List CType)
  | .mk ptrs (.func (.ident x) params va) =>
    match lbaseP st td specs ptrs with
    | some tc0 =>
      if ptrs.all pquOk && retTy (ptrDecl tc0 ptrs).1 &&
          decide (params.filterMap paramIdent).Nodup then
        ((lprotoParams st td params).bind (lellipsis va argsTy)).map fun ts => (x, (ptrDecl tc0 ptrs).1, ts)
      else none
    | none =>
      if voidSpecs specs && ptrs.isEmpty && decide (params.filterMap paramIdent).Nodup then
        ((lprotoParams st td params).bind (lellipsis va argsTy)).map fun ts => (x, .void, ts)
      else none
  | _ => none

/-- The function type that the declaration specifiers `specs`, the pointer
declarators `ptrs` and the parameter type list `pps` of a function
declarator give (§6.7.6.3p5), as those of a function declaration of the
fragment do (`lprotoDecl`, in which the identifier does not matter). With an empty list it is the type without a
prototype, of the same return type (§6.7.6.3p14). -/
def lfnTy (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual))
    (specs : List Ast.Spec) (ptrs : List (List String)) : List Ast.Param → Option CType
  | [] =>
    (lprotoDecl st td specs (.mk ptrs (.func (.ident "") [.mk [.prim "void"] (.mk [] .none)] false))).map fun r =>
      .function r.2.1 [] true
  | pps =>
    (lprotoDecl st td specs (.mk ptrs (.func (.ident "") pps false))).map fun r =>
      .function r.2.1 r.2.2 false

/-- The declaration specifiers `specs`, which name a type, and a declarator
(§6.7.6), either
* an identifier with pointer declarators whose qualifiers are `const` or `restrict`
  (`ptrDecl`, §6.7.6.1p1) and array declarators (`ldirect`, §6.7.6.2p3),
  whose sizes `sz` gives, of the type of the specifiers (`lbaseP`); or
* such a declarator with at least one pointer declarator, in parentheses
  (§6.7.6p6) and followed by the parameter type list of a function, which
  may be empty, `T (*x)(params)` or `T (*x[n])(params)`: of the function type
  `lfnTy` (§6.7.6.3p5), so a pointer to such a function, an array of them,
  or a pointer to such a pointer.
Its identifier, its type, and the qualifiers of that type. -/
def ldeclr1 (sz : Ast.Expr → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Qual)) (specs : List Ast.Spec) :
    Ast.Declarator → Option (String × CType × Qual)
  | .mk ptrs (.func (.paren (.mk (q :: qs) dd)) pps false) =>
    match lfnTy st td specs ptrs pps with
    | some ft =>
      if (q :: qs).all pquOk && !restrictFn ft (q :: qs) then
        let tc := ptrDecl (ft, {}) (q :: qs)
        (ldirect sz tc.1 dd).map fun (x, t) => (x, t, tc.2)
      else none
    | none => none
  | .mk ptrs dd =>
    match lbaseP st td specs ptrs with
    | some tc0 =>
      -- not a declarator of a function, whose type a typedef name names
      if ptrs.all pquOk && !(ptrs.isEmpty && funTy tc0.1) then
        let tc := ptrDecl tc0 ptrs
        (ldirect sz tc.1 dd).map fun (x, t) => (x, t, tc.2)
      else none
    | none => none

/-- A direct declarator of an array whose innermost part is a declarator
with at least one pointer declarator in parentheses, `(*d)[n1][n2]`
(§6.7.6p6, §6.7.6.2p3), from the type `t`: the type of the array, from the
outermost size on, each an integer constant expression greater than zero
(§6.7.6.2p1), whose values `sz` gives, and the pointer declarators and the
direct declarator in the parentheses, which declare a pointer to the array,
an array of such pointers or a pointer to such a pointer (§6.7.6.1p1). -/
def lptrArr (sz : Ast.Expr → Option Int) :
    CType → Ast.DirectDecl → Option (CType × List (List String) × Ast.DirectDecl)
  | t, .paren (.mk (q :: qs) d) => some (t, q :: qs, d)
  | t, .array d [] (some e) =>
    match sz e with
    | some v => if 0 < v then lptrArr sz (.array t v.toNat) d else none
    | none => none
  | _, _ => none

/-- Whether an array may have elements of the type `t` (§6.7.6.2p1), as far as the type itself says it: no function,
not `void`, and no array of unknown size. That a structure or union type is complete is said by `ldeclOk`, or left to the
implementation where the array is only pointed to. -/
def lelTy : CType → Bool
  | .void | .function .. => false
  | .array _ n => n != 0
  | _ => true

mutual
/-- The identifier that a declarator declares, the type that it gives it, from the type `tc` of the specifiers, and the
qualifiers of that type (§6.7.6p5): the pointer declarators first, each making a pointer (§6.7.6.1p1), of which the first
may not be a `restrict`-qualified one to a function (§6.7.3p2); then the direct declarator. -/
def ldcl (sz : Ast.Expr → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Qual)) : CType × Qual → Ast.Declarator → Option (String × CType × Qual)
  | tc, .mk ptrs d => if ptrs.all pquOk && !restrictFn tc.1 ptrs then ldclD sz st td (ptrDecl tc ptrs) d else none

/-- `ldcl` for a direct declarator, from the outside in: an array of `sz` elements, more than none, or of an unknown number of
them, which is the incomplete type `.array t 0` (§6.7.6.2p4), of a type that an array may have (`lelTy`, §6.7.6.2p1), whose qualifiers are those of the elements (§6.7.3p9); a function that returns neither an array nor a
function (`retTy`, §6.7.6.3p1), with a parameter type list of the fragment (`lprotoParams`), which may end in `, ...`
(`lellipsis`, §6.7.6.3p9), or an empty list, whose return type is unqualified (§6.7.6.3p5); a declarator in parentheses (§6.7.6p6); the identifier. -/
def ldclD (sz : Ast.Expr → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Qual)) : CType × Qual → Ast.DirectDecl → Option (String × CType × Qual)
  | tc, .ident x => some (x, tc)
  | tc, .paren d => ldcl sz st td tc d
  | tc, .array d [] (some e) =>
    match sz e with
    | some v => if 0 < v && lelTy tc.1 then ldclD sz st td (.array tc.1 v.toNat, tc.2) d else none
    | none => none
  | tc, .array d [] none => if lelTy tc.1 then ldclD sz st td (.array tc.1 0, tc.2) d else none
  -- no information about the parameters (§6.7.6.3p14)
  | tc, .func d [] false => if retTy tc.1 then ldclD sz st td (.function tc.1 [] true, {}) d else none
  | tc, .func d pps va =>
    match (lprotoParams st td pps).bind (lellipsis va argsTy) with
    | some ts => if retTy tc.1 && decide (pps.filterMap paramIdent).Nodup then ldclD sz st td (.function tc.1 ts false, {}) d else none
    | none => none
  | _, _ => none
end

/-- The declaration of an object by a declarator of any form (`ldcl`), from specifiers that name a type (`lbaseP`) or
`void` (`voidSpecs`): its type is neither `void` nor that of a function (§6.7p7, §6.2.5p1). -/
def ldeclr2 (sz : Ast.Expr → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Qual)) (specs : List Ast.Spec) (d : Ast.Declarator) : Option (String × CType × Qual) :=
  match (if voidSpecs specs then some (.void, {}) else lbaseP st td specs d.1) with
  | some tc =>
    match ldcl sz st td tc d with
    | some r => if funTy r.2.1 || r.2.1 == .void then none else some r
    | none => none
  | none => none

/-- The declaration specifiers `specs`, which name a type, and a declarator
of a declaration of the fragment (§6.7.6): one that `ldeclr1` reads, or a
pointer to an array, `T (*x)[n]` (`lptrArr`), whose elements have the
qualifiers that the specifiers and the pointer declarators before
the parentheses give (§6.7.3p9). Its identifier, its type, and the
qualifiers of that type. -/
def ldeclr12 (sz : Ast.Expr → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Qual)) (specs : List Ast.Spec) (d : Ast.Declarator) :
    Option (String × CType × Qual) :=
  match ldeclr1 sz st td specs d with
  | some r => some r
  | none =>
    match d with
    | .mk ptrs dd =>
      match lbaseP st td specs ptrs with
      | some tc0 =>
        if ptrs.all pquOk && !(ptrs.isEmpty && funTy tc0.1) then
          let tc := ptrDecl tc0 ptrs
          match lptrArr sz tc.1 dd with
          | some (t, q :: qs, d') =>
            if (q :: qs).all pquOk then
              let tc' := ptrDecl (t, tc.2) (q :: qs)
              (ldirect sz tc'.1 d').map fun (x, t) => (x, t, tc'.2)
            else none
          | _ => none
        else none
      | none => none

/-- The declaration specifiers `specs` and a declarator of a declaration of the fragment (§6.7.6): those of
`ldeclr12`, which are the usual ones, or any other (`ldeclr2`), as `int (*(*p)(int))(int)`. Its identifier, its type,
and the qualifiers of that type. -/
def ldeclr (sz : Ast.Expr → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Qual)) (specs : List Ast.Spec) (d : Ast.Declarator) :
    Option (String × CType × Qual) :=
  match ldeclr12 sz st td specs d with
  | some r => some r
  | none => ldeclr2 sz st td specs d

theorem ldeclr_cases {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {d : Ast.Declarator}
    {r : String × CType × Qual} (h : ldeclr sz st td specs d = some r) :
    ldeclr12 sz st td specs d = some r ∨ ldeclr2 sz st td specs d = some r := by
  unfold ldeclr at h
  split at h
  · rename_i h1; cases h; exact .inl h1
  · exact .inr h

/-- What `ldeclr2` reads. -/
theorem ldeclr2_some {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {d : Ast.Declarator}
    {x : String} {t : CType} {c : Qual} (h : ldeclr2 sz st td specs d = some (x, t, c)) :
    ∃ tc, (specs = [.prim "void"] ∧ tc = (.void, {}) ∨ ∃ ps, lbaseP st td specs ps = some tc) ∧
      ldcl sz st td tc d = some (x, t, c) ∧ funTy t = false := by
  unfold ldeclr2 at h
  split at h
  · rename_i tc hb
    split at h
    · rename_i r hr
      split at h
      · cases h
      · rename_i hf
        cases h
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hf
        refine ⟨tc, ?_, hr, hf.1⟩
        split at hb
        · rename_i hv
          cases hb
          refine .inl ⟨?_, rfl⟩
          unfold voidSpecs at hv
          split at hv
          · rfl
          · cases hv
        · exact .inr ⟨_, hb⟩
    · cases h
  · cases h

/-- What a pointer to an array reads (`ldeclr12`). -/
theorem ldeclr12_some {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {d : Ast.Declarator}
    {r : String × CType × Qual} (h : ldeclr12 sz st td specs d = some r) :
    ldeclr1 sz st td specs d = some r ∨
    ∃ ptrs dd tc0 t q qs d', d = .mk ptrs dd ∧ lbaseP st td specs ptrs = some tc0 ∧
      ptrs.all pquOk = true ∧
      lptrArr sz (ptrDecl tc0 ptrs).1 dd = some (t, q :: qs, d') ∧
      (q :: qs).all pquOk = true ∧
      (ldirect sz (ptrDecl (t, (ptrDecl tc0 ptrs).2) (q :: qs)).1 d').map (fun (x, u) =>
        (x, u, (ptrDecl (t, (ptrDecl tc0 ptrs).2) (q :: qs)).2)) = some r := by
  obtain ⟨ptrs, dd⟩ := d
  unfold ldeclr12 at h
  rcases h1 : ldeclr1 sz st td specs (.mk ptrs dd) with _ | r1 <;> rw [h1] at h
  · right
    dsimp only at h
    rcases hb : lbaseP st td specs ptrs with _ | tc0 <;> rw [hb] at h
    · cases h
    dsimp only at h
    split at h
    · rename_i hp
      rcases ha : lptrArr sz (ptrDecl tc0 ptrs).1 dd with _ | ⟨t, _ | ⟨q, qs⟩, d'⟩ <;> rw [ha] at h
      · cases h
      · cases h
      dsimp only at h
      split at h
      · rename_i hq
        exact ⟨_, _, tc0, t, q, qs, d', rfl, hb, (Bool.and_eq_true_iff.1 hp).1, ha, hq, h⟩
      · cases h
    · cases h
  · cases h; exact .inl rfl

/-- The declaration specifiers `specs` and a declarator of a typedef
declaration of the fragment (§6.7.8): a declarator of a declaration of an
object (`ldeclr`), or that of a function with a prototype, `T x(params)`,
which gives a function type (`lfnTy`, §6.7.6.3p5), or without one, `T x()` (`ldcl`, §6.7.6.3p14). The identifier, the type
it names, and the qualifiers of that type. -/
def ltdeclr (sz : Ast.Expr → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Qual)) (specs : List Ast.Spec) :
    Ast.Declarator → Option (String × CType × Qual)
  | .mk ptrs (.func (.ident x) [] false) =>
    (if voidSpecs specs then some (.void, {}) else lbaseP st td specs ptrs).bind fun tc =>
      ldcl sz st td tc (.mk ptrs (.func (.ident x) [] false))
  | .mk ptrs (.func (.ident x) pps false) =>
    (lfnTy st td specs ptrs pps).map fun t => (x, t, {})
  | d => ldeclr sz st td specs d

/-- A declaration of the fragment (§6.7): declaration specifiers that
name a type and one declarator (`ldeclr`, with the tags in scope `st` and
the typedef names `td`), an identifier with pointer and array
declarators, or a pointer to a function, whose array sizes are integer
constant expressions, whose values `sz` gives (`lsizeT`, §6.6p6).
Its identifier, type,
the qualifiers of the type, and its initializer, without the braces
the initializer of a scalar may be enclosed in (§6.7.9p11, `unbrace`). -/
def ldecl (sz : Ast.Expr → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Qual)) :
    Ast.Decl → Option (String × CType × Qual × Option Ast.Init)
  | .decl specs [⟨d, init⟩] =>
    (ldeclr sz st td specs d).map fun (x, t, c) => (x, t, c, init.map (unbraceAt t))
  | _ => none

/-- A member declaration of the fragment (§6.7.2.1p1), with the tags in
scope `st`: declaration specifiers that name a type and one
member declarator without a width (§6.7.2.1p9), as in a declaration of the
fragment (`ldeclr`), with array sizes that `sz` gives. Its
identifier, its type, and its qualifiers (§6.7.3). -/
def lmember (sz : Ast.Expr → Option Int) (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual)) :
    Ast.StructDecl → Option (String × CType × Qual)
  | .field specs [.mk d none] => ldeclr sz st td specs d
  | _ => none

/-- The declaration specifiers `specs` and a member declarator of a member
declaration of the fragment (§6.7.2.1p1): as in a declaration of the
fragment (`ldeclr`), so that a member may be a pointer to a function; or
of the type the specifiers name (`lbase`), an identifier
with pointer declarators whose qualifiers are `const` or `restrict` and array
declarators (`ldirect`, whose sizes `sz` gives). Its identifier, its type, and its
qualifiers (§6.7.3). -/
def lmdeclr (sz : Ast.Expr → Option Int) (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual))
    (specs : List Ast.Spec) (d : Ast.Declarator) : Option (String × CType × Qual) :=
  match ldeclr sz st td specs d with
  | some r => some r
  | none =>
    match lbase st td specs, d with
    | some tc0, .mk ptrs dd =>
      if ptrs.all pquOk then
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
implementation gives its own types (`implTag`). A member has the
qualifiers it is declared with (§6.7.3). -/
def PEnv.defineTag (dm : DataModel) (σ : PEnv) (k : CompositeKind) (c : String)
    (ms : List (String × CType × Qual)) : Option PEnv :=
  if !implTag c && ms.all (fun m => objTy σ.tags m.2.1 && !Elab.isRunMember m.1 &&
      !m.1.startsWith ".") then
    (TypeEnv.define dm σ.tags
      { kind := k, tag := c, members := ms.map fun m => { name := m.1, ty := m.2.1 } }).map
      fun E => { σ with
        tags := E
        cq := fun k' tg f =>
          if k' = k ∧ tg = c then ((ms.lookup f).map (·.2)).getD {} else σ.cq k' tg f }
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
member `x` of type `t` with the qualifiers `c` (§6.7.3); a
bit-field of the declared type `k` and the width `w`, with a name or
without (§6.7.2.1p4, p12), and the qualifiers `c`; or an anonymous
structure or union of the
type `t` (§6.7.2.1p13), whose members are members of the type that
contains it, `const`-qualified or not (then they are, §6.5.2.3p3); or a flexible array member `x`, an array of unknown size
of elements of type `t` with the qualifiers `c` (§6.7.2.1p18). But for a
bit-field, which may have none (§6.7.5p2), `a` is the strictest alignment
of the alignment specifiers of the declaration (§6.7.5p6), or 0 if they
ask for none; and `n` says whether a volatile access takes the whole unit of the
bit-field (`Ast.unitWidth`). -/
inductive LMem where
  | plain (x : String) (t : CType) (c : Qual) (a : Nat)
  | bits (x : Option String) (k : IntKind) (w : Nat) (c : Qual) (n : Bool)
  | anon (t : CType) (c : Bool) (a : Nat)
  | flex (x : String) (t : CType) (c : Qual) (a : Nat)

/-- A member declarator `x` of type `t` with the qualifiers `c`, with
the alignment `a`: a flexible array member if `t` is an array of unknown
size (§6.7.2.1p18), an ordinary member otherwise. -/
def flexOr (x : String) (t : CType) (c : Qual) (a : Nat) : LMem :=
  match t with
  | .array e 0 => .flex x e c a
  | _ => .plain x t c a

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
  | .anon t .. => σ.srcNames Elab.fuel t
  | .flex x .. => [x]

/-- A member declaration of the fragment in a block: not a flexible
array member. -/
def LMem.inBlock : LMem → Bool
  | .flex .. => false
  | _ => true

theorem LMem.isFlex_of_inBlock : ∀ {m : LMem}, m.inBlock = true → m.isFlex = false
  | .plain .., _ | .anon .., _ | .bits .., _ => rfl
  | .flex .., h => by simp [LMem.inBlock] at h

/-- The names of the bit-fields of the member declarations `ms` that are declared `volatile`
(§6.7.3). -/
def volBits (ms : List LMem) : List String :=
  ms.filterMap fun
    | .bits x _ _ c _ => if c.volatile then x else none
    | _ => none

/-- The ordinary members of the member declarations `ms`: name, type and
qualifiers. -/
def plainsOf (ms : List LMem) : List (String × CType × Qual) :=
  ms.filterMap fun
    | .plain x t c _ => some (x, t, c)
    | _ => none

/-- A member declaration of the fragment at file scope (§6.7.2.1p1),
with the tags in scope `st` (`lmember`, and bit-fields): declaration specifiers that name a type (`lmbase`: as
`lbase`, or a real floating type) and one
member declarator. Without a width (§6.7.2.1p9), a declarator as in a
declaration of the fragment (`lmdeclr`): its
identifier, its type, and its qualifiers (§6.7.3); an
array of unknown size is a flexible array member (§6.7.2.1p18,
`flexOr`). With a width, an integer constant expression (§6.7.2.1p4, `sz`), a bit-field
of an integer type, qualified or not, with an identifier
or without (§6.7.2.1p12). Without a declarator, an anonymous structure
or union (§6.7.2.1p13), `const`-qualified or not (the fragment has no
`volatile` ones): `lfields` reads the definition of a structure or
union type without a tag (`ldefine`) and then the member declaration as
with the type the name `tagOf none` names, which no tag of the source
is (§6.4.2.1p1). The alignment specifiers of the declaration, which are not
among the specifiers here, ask for the alignment `al`, or there are none
(`lalign`, §6.7.5); a bit-field may have none (§6.7.5p2). -/
def lfield (al : Option Nat) (sz : Ast.Expr → Option Int) (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual)) :
    Ast.StructDecl → Option LMem
  | .field specs [.mk d none] =>
    (lmdeclr sz st td specs d).map fun (x, t, c) => flexOr x t c (al.getD 0)
  | .field specs [.mk (.mk [] dd) (some we)] =>
    match lbase st td specs, sz (Ast.widthOf we).2 with
    | some (.int k, q), some w =>
      if 0 ≤ w ∧ al = none then
        match dd with
        | .ident x => some (.bits (some x) k w.toNat q (Ast.widthOf we).1)
        | .none => some (.bits none k w.toNat q (Ast.widthOf we).1)
        | _ => none
      else none
    | _, _ => none
  | .field specs [] =>
    match suSpecs specs with
    | some (_, y, _) =>
      if y = Elab.anonTag then
        match lbase st td specs with
        | some (.composite k c, q) =>
          if q.volatile then none else some (.anon (.composite k c) q.const (al.getD 0))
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
  flex : Option (String × CType × Qual) := none
  falign : Nat := 1
  cqs : List String := []

/-- The run of bit-fields in progress ends (before an ordinary member,
§6.7.2.1p11): its bytes, from its offset to the byte of its last bit,
are a member of the core type, an array of `unsigned char`, which no
member of the source is called (`isRunMember`). -/
def LPack.close (p : LPack) (lim : Option Nat) : LPack :=
  match p.start with
  | some st =>
    let len := Elab.runLen p.bfs s!".bf{p.runs}" st p.bitpos lim
    if len = 0 then p
    else { p with ms := p.ms ++ [{ name := s!".bf{p.runs}", ty := .array (.int .uchar) len }],
                  cur := st + len, runs := p.runs + 1 }
  | none => p

/-- A member of the type's alignment `al` that is declared with the
alignment `a` (§6.7.5p6, 0 for none) comes next, at an offset that is a
multiple of both. If that is not the next offset a multiple of `al`, the
bytes before it are padding (§6.7.2.1p15), a member of the core type that
no member of the source is called (`isRunMember`); so the core type has the
member at that offset, though its type does not ask for it. -/
def LPack.pad (p : LPack) (al a : Nat) : LPack :=
  if alignUp p.cur (max al a) > alignUp p.cur al then
    { p with ms := p.ms ++ [{ name := s!".bf{p.runs}", ty := .array (.int .uchar) (alignUp p.cur (max al a) - p.cur) }],
             cur := alignUp p.cur (max al a), runs := p.runs + 1 }
  else p

/-- The layout `p` with an ordinary member of the size `sz` and the
alignment `al` next, declared with the alignment `a` (`LPack.pad`), as the
member `m` of the core type: after the bit-fields before it, at the next
offset the alignments allow in a structure, at offset 0 in a union
(`u`, §6.7.2.1p15, p16). The type is aligned as the member is
(§6.7.5p6). -/
def LPack.add (p : LPack) (u : Bool) (sz al a : Nat) (m : Member) (cqs : List String) : LPack :=
  let c := p.close (some (if u then 0 else alignUp ((p.bitpos + 7) / 8) (max al a)))
  let p' := if u then c else c.pad al a
  { p' with
    ms := p'.ms ++ [m]
    cur := (if u then 0 else alignUp c.cur (max al a)) + sz
    start := none
    align := max p.align a
    cqs := cqs }

/-- The members of the core type at the end of the layout: the run of
bit-fields in progress is the last, if it has bytes. It ends where the
flexible array member begins, if there is one (§6.7.2.1p18). -/
def LPack.final (p : LPack) : List Member :=
  match p.start with
  | some st =>
    let len := Elab.runLen p.bfs s!".bf{p.runs}" st p.bitpos
      (if p.flex.isSome then some (alignUp ((p.bitpos + 7) / 8) p.falign) else none)
    if len > 0 then p.ms ++ [{ name := s!".bf{p.runs}", ty := .array (.int .uchar) len }]
    else p.ms
  | none => p.ms

/-- **The layout of the members `ms` of a structure (`u` false) or union
(`u` true)** (§6.7.2.1p11, p15–p17; implementation-defined, the
psABI's, RISC-V ELF psABI, "Bit-fields"), with the types `E`. An
ordinary member of a structure is at the next offset its type's
alignment and that of its alignment specifiers allow (§6.7.5p6), after the
bit-fields before it; that of a union at
offset 0 (`LPack.add`). The bit-fields of a structure that follow each other are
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
  | p, .plain x t _ a :: ms =>
    match sizeAlign dm E t with
    | some (sz, al) => lpack dm E u (p.add u sz al a { name := x, ty := t } p.cqs) ms
    | none => none
  | p, .anon t c a :: ms =>
    match sizeAlign dm E t with
    | some (sz, al) =>
      lpack dm E u (p.add u sz al a { name := s!".{p.ms.length}", ty := t }
        (if c then s!".{p.ms.length}" :: p.cqs else p.cqs)) ms
    | none => none
  | p, .bits x k w c n :: ms =>
    if u then
      -- a bit-field of a union is at its first bit, in a member of its own
      if w = 0 then lpack dm E u p ms
      else
        match x with
        | some y =>
          lpack dm E u { p with
            ms := p.ms ++ [{ name := s!".bf{p.runs}", ty := .array (.int .uchar) (max ((w + 7) / 8) (if n then dm.sizeOf k else 0)) }]
            runs := p.runs + 1
            bfs := p.bfs ++ [{ name := y, run := s!".bf{p.runs}", bit := 0, width := w, kind := k, unit := if n then dm.sizeOf k else 0 }]
            align := max p.align (dm.sizeOf k)
            cqs := if c.const then y :: s!".bf{p.runs}" :: p.cqs else p.cqs } ms
        | none => none
    else
    let st := p.start.getD p.cur
    let bp := if p.start.isNone then 8 * p.cur else p.bitpos
    let unit := 8 * dm.sizeOf k
    if w = 0 then
      -- if units are taken as wholes, the run ends: the bit-fields behind it are
      -- another memory location (§3.14p3)
      if n then
        let len := alignUp bp unit / 8 - st
        lpack dm E u { p with
          ms := if len > 0 then p.ms ++ [{ name := s!".bf{p.runs}", ty := .array (.int .uchar) len }] else p.ms
          runs := if len > 0 then p.runs + 1 else p.runs
          cur := alignUp bp unit / 8
          bitpos := alignUp bp unit
          start := none } ms
      else lpack dm E u { p with start := some st, bitpos := alignUp bp unit } ms
    else
      let bp := if bp / unit ≠ (bp + w - 1) / unit then alignUp bp unit else bp
      let p' : LPack := match x with
        | some y =>
          { p with bfs := p.bfs ++ [{ name := y, run := s!".bf{p.runs}", bit := bp - 8 * st,
                                      width := w, kind := k, unit := if n then dm.sizeOf k else 0 }],
                   align := max p.align (dm.sizeOf k),
                   cqs := if c.const then y :: s!".bf{p.runs}" :: p.cqs else p.cqs }
        | none => p
      lpack dm E u { p' with start := some st, bitpos := bp + w } ms
  | p, .flex x t c a :: ms =>
    match sizeAlign dm E t with
    | some (_, al) =>
      lpack dm E u { p with flex := some (x, t, c), falign := max a al, align := max (max p.align a) (max a al) } ms
    | none => none

/-- Pointers to a structure or union type, qualified or not,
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
  | .pointer _ (.composite ..) | .pointer _ (.function ..) => true
  | .array t n => n != 0 && incPtr t
  | _ => false

/-- The types of the ordinary members of the fragment, with the
structure and union types `E`: the object types of the fragment
(`objTy`); and pointers to structure or union types that need not be
complete yet, or to functions (`incPtr`, §6.2.5p20, §6.7.2.1p3). -/
def memTy (E : TypeEnv) (t : CType) : Bool := objTy E t || incPtr t

/-- Alignment specifiers that ask for the alignment `a`, or 0, may stand in
the declaration of a member or an object of type `t` (§6.7.5p4): they do
not ask for less than the type needs. -/
def alOk (dm : DataModel) (E : TypeEnv) (t : CType) (a : Nat) : Bool :=
  a == 0 || match sizeAlign dm E t with
    | some (_, al) => decide (al ≤ a)
    | none => false

/-- A member declaration of the fragment with the types `E`: an
ordinary member of a complete type of the fragment (`memTy`: an object
type of the fragment, a real floating type or an array of one, or a
pointer to a structure or union type not yet complete, §6.7.2.1p3,
§6.2.5p20); a bit-field of an integer type
(§6.7.2.1p5: `_Bool`, `int`, `unsigned int`, and the others, which the
implementation has) whose width is at most that of its type, and
positive if it has a name (§6.7.2.1p4); an anonymous structure or
union of a complete type (§6.7.2.1p13); a flexible array member of
elements of a complete object type of the fragment (§6.7.2.1p18,
§6.7.6.2p1). None is declared with a weaker alignment than that of its type
(`alOk`, §6.7.5p4). No name is one of the
implementation, which begin with `.` (`isRunMember`, `isAnonMember`). -/
def lmemOk (dm : DataModel) (E : TypeEnv) : LMem → Bool
  | .plain x t _ a => memTy E t && !Elab.isRunMember x && !x.startsWith "." && alOk dm E t a
  | .bits x k w _ _ =>
    decide (w ≤ (if k = .bool then 1 else dm.width k)) &&
      x.all fun y => decide (0 < w) && !Elab.isRunMember y && !y.startsWith "."
  | .anon t _ a =>
    match t with
    | .composite .. => objTy E t && alOk dm E t a
    | _ => false
  | .flex x t _ a => objTy E t && !Elab.isRunMember x && !x.startsWith "." && alOk dm E t a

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
    | .plain _ (.array t _) .. => !σ.flexIn Elab.fuel t
    | .plain _ t .. | .anon t .. => k == .union || !σ.flexIn Elab.fuel t
    | _ => true

/-- The flexible array member of the structure type of the kind `k` and
the core tag `c` whose layout is `p`, if it has one (`PEnv.flex`,
§6.7.2.1p18): it is at the first offset after the other members
(`structOffsets`, with the types `E`) that the alignment of its elements
allows. -/
def flexEntry (dm : DataModel) (E : TypeEnv) (k : CompositeKind) (c : String) (p : LPack) :
    List ((CompositeKind × String) × (String × CType × Bool × Bool × Nat)) :=
  match p.flex with
  | some (x, t, q) =>
    [((k, c), x, t, q.const, q.volatile,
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
members of the core type that hold their runs (`bits`). A member has the
qualifiers it is declared with (§6.7.3; `LPack.cqs`, `volBits`). The core tag is not one the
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
            if k' = k ∧ tg = c then Qual.or ((((plainsOf ms).lookup f).map (·.2)).getD {}) { const := p.cqs.contains f, volatile := (volBits ms).contains f }
            else σ.cq k' tg f
          bits := if p.bfs.isEmpty then σ.bits else ((k, c), p.bfs) :: σ.bits
          flex := flexEntry dm σ.tags k c p ++ σ.flex }
    | none => none
  else none

/-- Whether a declaration specifier is an alignment specifier (§6.7.5p1). -/
def isAl : Ast.Spec → Bool
  | .alignasT _ | .alignasE _ => true
  | _ => false

/-- Whether a declaration specifier may declare a tag or enumeration
constants (§6.7.2.1, §6.7.2.2, §6.7.2.3p7). -/
def isTagSpec : Ast.Spec → Bool
  | .su .. | .suRef .. | .enum .. => true
  | _ => false

/-- The alignment an alignment specifier asks for (§6.7.5p3, p5), with the
tags `st`, the typedef names `td` and the types `E` in scope: that of the
type a type name of the fragment (`ltyName`) names, `_Alignas(T)`, which
is `_Alignas(_Alignof(T))`; or the value `sz` gives an integer constant
expression, one of the alignments the implementation has, the powers of two
up to 16, the alignment of `max_align_t` (the psABI's, §6.2.8p2, p3); or 0,
which has no effect (§6.7.5p6). -/
def lalignOf (dm : DataModel) (sz : Ast.Expr → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Qual)) (E : TypeEnv) : Ast.Spec → Option Nat
  | .alignasT tn =>
    match ltyName st td tn with
    | some t => (sizeAlign dm E t).map (·.2)
    | none => none
  | .alignasE e =>
    match sz e with
    | some v => if v ∈ [0, 1, 2, 4, 8, 16] then some v.toNat else none
    | none => none
  | _ => none

/-- The alignment that the alignment specifiers among the declaration
specifiers `ss` ask for, each of an alignment that `f` gives (`lalignOf`):
the strictest one (§6.7.5p6), or `none` if there are none; and the other
specifiers. Those of the fragment come before a specifier with a tag or an
enumerator list, which may declare what they would name. -/
def lalign (f : Ast.Spec → Option Nat) : List Ast.Spec → Option (Option Nat × List Ast.Spec)
  | [] => some (none, [])
  | s :: ss =>
    if isAl s then
      match f s, lalign f ss with
      | some a, some (o, ss') => some (some (max a (o.getD 0)), ss')
      | _, _ => none
    else if isTagSpec s then if ss.any isAl then none else some (none, s :: ss)
    else (lalign f ss).map fun r => (r.1, s :: r.2)

/-- The alignment specifiers of a member declaration (`lalign`), with the
identifiers in scope `σ`. -/
def PEnv.malign (dm : DataModel) (σ : PEnv) : List Ast.Spec → Option (Option Nat × List Ast.Spec) :=
  lalign (lalignOf dm (lsizeM dm σ) σ.stags σ.tds σ.tags)

/-- Declaration specifiers of the fragment that define a structure or union
type (§6.7.2.1p1), with the qualifiers `const` and `volatile`, each at most once, before the
definition or not (§6.7.3p5): the qualifiers, whether it is a union, its tag, if
any, and its member declarations. -/
def lsuDef : List Ast.Spec → Option (List Ast.Spec × Bool × Option String × List Ast.StructDecl)
  | [.su u tag ms] => some ([], u, tag, ms)
  | [.qual "const", .su u tag ms] => some ([.qual "const"], u, tag, ms)
  | [.qual "volatile", .su u tag ms] => some ([.qual "volatile"], u, tag, ms)
  | [.qual "const", .qual "volatile", .su u tag ms] => some ([.qual "const", .qual "volatile"], u, tag, ms)
  | [.qual "volatile", .qual "const", .su u tag ms] => some ([.qual "volatile", .qual "const"], u, tag, ms)
  | _ => none

/-- The specifiers before the definition of a structure or union type in a
declaration of the fragment (`lsuDef`), but alignment specifiers and storage classes:
none, or qualifiers (§6.7.3). -/
def SuPre (pre : List Ast.Spec) : Prop :=
  pre = [] ∨ pre = [.qual "const"] ∨ pre = [.qual "volatile"] ∨ pre = [.qual "const", .qual "volatile"] ∨
    pre = [.qual "volatile", .qual "const"]

/-- The qualifiers that the specifiers before a definition are (`SuPre`). -/
def preQual (pre : List Ast.Spec) : Qual := (qualSpecs pre).getD {}

theorem lsuDef_some {ss pre : List Ast.Spec} {u : Bool} {tag : Option String} {ms : List Ast.StructDecl}
    (h : lsuDef ss = some (pre, u, tag, ms)) : ss = pre ++ [.su u tag ms] ∧ SuPre pre := by
  unfold lsuDef at h
  split at h <;> cases h <;> exact ⟨rfl, by simp [SuPre]⟩

theorem lalign_size {f : Ast.Spec → Option Nat} : ∀ {ss : List Ast.Spec} {o : Option Nat}
    {ss' : List Ast.Spec}, lalign f ss = some (o, ss') → sizeOf ss' ≤ sizeOf ss
  | [], o, ss', h => by simp only [lalign, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact Nat.le_refl _
  | s :: ss, o, ss', h => by
    unfold lalign at h
    split at h
    · split at h
      · rename_i h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        have := lalign_size h1
        rw [← h.2]; simp only [List.cons.sizeOf_spec]; omega
      · cases h
    · split at h
      · split at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]; exact Nat.le_refl _
      · obtain ⟨⟨o1, ss1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at h2
        have := lalign_size h1
        rw [← h2.2]; simp only [List.cons.sizeOf_spec]; omega

/-- The members of a definition that the specifiers of a member declaration
have are smaller than the declaration. -/
theorem malign_size {dm : DataModel} {σ : PEnv} {specs ss : List Ast.Spec} {al : Option Nat} {pre : List Ast.Spec} {u : Bool}
    {tag : Option String} {ms : List Ast.StructDecl} (h1 : σ.malign dm specs = some (al, ss))
    (h2 : lsuDef ss = some (pre, u, tag, ms)) : 1 + sizeOf ms < sizeOf specs := by
  have := lalign_size h1
  obtain ⟨rfl, hp⟩ := lsuDef_some h2
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp at this <;> omega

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
termination_by _ members => (sizeOf members, 1)

/-- The member declarations `members` of a structure or union type, at
file scope or, if `blk`, in a block, one after the other, with the
identifiers in scope `σ`: each a member declaration of the fragment
(`lfield`, with the typedef names in scope there, §6.7.8p3, and
the enumeration constants in the sizes of arrays and the widths of
bit-fields, §6.6p6, `lsize`), of
a member of an object type of the fragment with the types in scope
there (`lmemOk`, §6.7.2.1p3), not a flexible array member in a block
(`LMem.inBlock`);
or one that defines a structure or union type (`ldefine`), with
qualifiers before it or not (`lsuDef`, §6.7.3p5), whose name
is in scope after it (§6.2.1p4, p7) and which then declares the member
as with that name (§6.7.2.3p9). A declaration may have alignment
specifiers (`PEnv.malign`, §6.7.5), before the definition of a type if it
has one. The identifiers in scope after them,
and their members. -/
def lfields (dm : DataModel) (blk : Bool) (σ : PEnv) :
    List Ast.StructDecl → Option (PEnv × List LMem)
  | [] => some (σ, [])
  | .field specs ds :: rest =>
    match h1 : σ.malign dm specs with
    | none => none
    | some (al, ss) =>
      match (match h2 : lsuDef ss with
        | some (pre, u, tag, ms) =>
          (ldefine dm blk σ u tag ms).map fun σ1 =>
            (σ1, Ast.StructDecl.field (pre ++ [Ast.Spec.suRef u (tagOf tag)]) ds)
        | none => some (σ, .field ss ds)) with
      | some (σ1, d) =>
        match lfield al (lsizeM dm σ1) σ1.stags σ1.tds d with
        | some m =>
          if lmemOk dm σ1.tags m && (!blk || m.inBlock) then
            (lfields dm blk σ1 rest).map fun (r : PEnv × List LMem) => (r.1, m :: r.2)
          else none
        | none => none
      | none => none
  | .assert .. :: _ => none
termination_by members => (sizeOf members, 0)
decreasing_by
  · have := malign_size h1 h2
    apply Prod.Lex.left
    simp only [List.cons.sizeOf_spec, Ast.StructDecl.field.sizeOf_spec]
    omega
  · apply Prod.Lex.left
    simp only [List.cons.sizeOf_spec]
    omega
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
  match members.mapM (lmember (lsizeM dm σ) σ.stags σ.tds), σ.stags x with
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

/-- The alignment specifiers among the declaration specifiers of an object
(`lalign`, §6.7.5), with the identifiers in scope `σ`: the strictest
alignment they ask for, if there are any (§6.7.5p6), and the other
specifiers. -/
def PEnv.oalign (dm : DataModel) (σ : PEnv) : List Ast.Spec → Option (Option Nat × List Ast.Spec) :=
  lalign (lalignOf dm (lsizeT dm σ) σ.stags σ.tds σ.tags)

/-- The storage of an automatic object of the complete type `t` that is declared
with the alignment `a` (§6.7.5p6), with the identifiers `σ`: the identifiers after
it, and the type the implementation allocates. If `a` is stricter than the
alignment of `t`, that is a structure of its own with the object as its one
member (`Elab.padDef`), at its beginning (§6.7.2.1p15), and padding after it, which
no name of the program denotes; the structure is a type of the program that no
tag of the source names, and its size is one that a `ptrdiff_t` holds (§6.5.6p9).
Otherwise it is `t` itself. -/
def PEnv.padTy (dm : DataModel) (σ : PEnv) (t : CType) (a : Nat) : Option (PEnv × CType) :=
  match sizeAlign dm σ.tags t with
  | some (_, b) =>
    if a ≤ b then some (σ, t)
    else
      match TypeEnv.define dm σ.tags (Elab.padDef (Elab.blockTag (Elab.padTag a) σ.ntag) t a) with
      | some E =>
        if (sizeAlign dm E (.composite .struct (Elab.blockTag (Elab.padTag a) σ.ntag))).any
            (fun r => decide ((r.1 : Int) ≤ dm.maxValue (pdKind dm))) then
          some ({ σ with tags := E, ntag := σ.ntag + 1 },
            .composite .struct (Elab.blockTag (Elab.padTag a) σ.ntag))
        else none
      | none => none
  | none => none

/-- A declaration in a block of an automatic object with alignment specifiers
(§6.7.5), with the identifiers `σ`: the declaration without them (`PEnv.oalign`),
which declares an object of the same type (§6.7.5p6), and the identifiers after its
storage (`PEnv.padTy`), with which the declaration has the same type. They ask for no less than the type needs (`alOk`, §6.7.5p4),
which is an object type of the fragment, complete without the initializer. The storage-class specifier `register`
is not of the fragment with them (§6.7.5p2), nor is any other here. -/
def lalignD (dm : DataModel) (σ : PEnv) : Ast.Decl → Option (PEnv × Ast.Decl)
  | .decl specs ds =>
    match σ.oalign dm specs with
    | some (some a, ss) =>
      match ldecl (lsizeT dm σ) σ.stags σ.tds (.decl ss ds) with
      | some (_, t, _, _) =>
        if objTy σ.tags t && alOk dm σ.tags t a then
          match σ.padTy dm t a with
          | some (σ1, _) =>
            if (ldecl (lsizeT dm σ1) σ1.stags σ1.tds (.decl ss ds)).map (·.2.1) == some t then
              some (σ1, .decl ss ds) else none
          | none => none
        else none
      | none => none
    | _ => none
  | _ => none

/-- The type of what a block allocates for the automatic object of type `t` that
the declaration `d` declares, with the identifiers `σ` before it: that of its
storage, if the declaration has alignment specifiers (`PEnv.padTy`, §6.7.5p6),
otherwise `t`. -/
def lstoreTy (dm : DataModel) (σ : PEnv) (t : CType) : Ast.Decl → CType
  | .decl specs _ =>
    match σ.oalign dm specs with
    | some (some a, _) => ((σ.padTy dm t a).map (·.2)).getD t
    | _ => t
  | _ => t

/-- A declaration of the fragment in a block that declares a structure or
union tag (§6.7.2.3): `struct x;` or `union x;` (`PEnv.fwdTag`,
§6.7.2.3p7); or the definition of a structure or union type
(`PEnv.defBlock`), with a tag and without a declarator, or with the
declarator of an object of the type, which is declared as with the type
the tag now declares (`ldecl`, §6.7.2.3p6), with the enumeration
constants in scope in the sizes of its arrays (§6.6p6), or, for a type without a tag,
`tagOf none`. A declaration without a declarator that defines a type
without a tag declares nothing, which a declaration must (§6.7p2).
A declaration of an object with alignment specifiers (`lalignD`, §6.7.5) is one
too: its storage may be of a type of its own.
The identifiers after the tag is declared, and the object, if any. -/
def ltagItem (dm : DataModel) (σ : PEnv) :
    Ast.Decl → Option (PEnv × Option (String × CType × Qual × Option Ast.Init))
  | .decl [.suRef u x] [] => some (σ.fwdTag (if u then .union else .struct) x, none)
  | .decl [.su u o members] ds =>
    match σ.defBlock dm u o members, ds with
    | some σ1, [] => if o.isSome then some (σ1, none) else none
    | some σ1, _ =>
      (ldecl (lsizeT dm σ1) σ1.stags σ1.tds (.decl [.suRef u (tagOf o)] ds)).map fun r => (σ1, some r)
    | none, _ => none
  | d =>
    match lalignD dm σ d with
    | some (σ1, d') => (ldecl (lsizeT dm σ1) σ1.stags σ1.tds d').map fun r => (σ1, some r)
    | none => none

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
and the qualifiers of that type. -/
def ltdef (dm : DataModel) (σ : PEnv) : Ast.Decl → Option (String × CType × Qual)
  | .decl (.storage "typedef" :: specs) [⟨d, none⟩] =>
    match ltdeclr (lsizeT dm σ) σ.stags σ.tds specs d with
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

/-- The declaration specifiers `specs` of a declaration in a block after
`static`, with the declarators `ds` and the identifiers `σ`: the
identifiers after the structure or union type they define, if they do
(`PEnv.defBlock`, §6.7.2.3p6), perhaps after qualifiers (`lsuDef`, §6.7.3p5), and the
declaration without `static`, with the type the tag, or `tagOf none`, now
names (§6.7.2.3p9). -/
def lstatSpecs (dm : DataModel) (σ : PEnv) (ds : List Ast.InitDeclarator) (specs : List Ast.Spec) :
    Option (PEnv × Ast.Decl) :=
  match lsuDef specs with
  | some (pre, u, o, members) =>
    (σ.defBlock dm u o members).map fun σ1 => (σ1, .decl (pre ++ [.suRef u (tagOf o)]) ds)
  | none => some (σ, .decl specs ds)

/-- A declaration in a block with the storage-class specifier `static`
first (§6.7.1p1, p3), with the identifiers `σ`, as `lstatSpecs` reads its
other specifiers but the alignment specifiers (`PEnv.oalign`), which do not
matter for the type (§6.7.5p6). -/
def lstatTy (dm : DataModel) (σ : PEnv) : Ast.Decl → Option (PEnv × Ast.Decl)
  | .decl (.storage "static" :: specs) ds =>
    match σ.oalign dm specs with
    | some (_, ss) => lstatSpecs dm σ ds ss
    | none => none
  | _ => none

/-- The alignment that the alignment specifiers of a declaration in a block
with `static` first ask for (§6.7.5p6), or 0 without one. -/
def lstatAl (dm : DataModel) (σ : PEnv) : Ast.Decl → Nat
  | .decl (.storage "static" :: specs) _ => ((σ.oalign dm specs).bind (·.1)).getD 0
  | _ => 0

/-- A declaration of the fragment in a block of an object with static
storage duration (§6.2.4p3, §6.7.1p3): the identifiers after the type it
defines, if any (`lstatTy`), and the object, as `ldecl` gives it: its
identifier, its declared type, the qualifiers of that, and its
initializer. A function is not declared so (§6.7.1p7), as `ldecl` reads
no declarator of a function. -/
def lstatDecl (dm : DataModel) (σ : PEnv) (d : Ast.Decl) :
    Option (PEnv × String × CType × Qual × Option Ast.Init) :=
  match lstatTy dm σ d with
  | some (σ1, d') => (ldecl (lsizeT dm σ1) σ1.stags σ1.tds d').map fun r => (σ1, r)
  | none => none

/-- A declaration of the fragment in a block of an object with `extern`, which
has linkage (§6.2.2p4) and no initializer (§6.7.9p5): its identifier, its type
and the qualifiers of that, as `ldecl` gives them. -/
def lextDecl (dm : DataModel) (σ : PEnv) : Ast.Decl → Option (String × CType × Qual)
  | .decl (.storage "extern" :: specs) ds =>
    match ldecl (lsizeT dm σ) σ.stags σ.tds (.decl specs ds) with
    | some (x, t, c, none) => some (x, t, c)
    | _ => none
  | _ => none

theorem lextDecl_some {dm : DataModel} {σ : PEnv} {d : Ast.Decl} {x : String} {t : CType} {c : Qual}
    (h : lextDecl dm σ d = some (x, t, c)) :
    ∃ specs ds, d = .decl (.storage "extern" :: specs) ds ∧
      ldecl (lsizeT dm σ) σ.stags σ.tds (.decl specs ds) = some (x, t, c, none) := by
  unfold lextDecl at h
  split at h
  · split at h
    · rename_i h1
      cases h
      exact ⟨_, _, rfl, h1⟩
    · cases h
  · cases h

theorem ltdef_some {dm : DataModel} {σ : PEnv} {d : Ast.Decl} {x : String} {t : CType} {c : Qual}
    (h : ltdef dm σ d = some (x, t, c)) :
    ∃ specs dr, d = .decl (.storage "typedef" :: specs) [⟨dr, none⟩] ∧
      ltdeclr (lsizeT dm σ) σ.stags σ.tds specs dr = some (x, t, c) ∧ tdTy σ.tags t c = true := by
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
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} (h : voidSpecs specs = true) :
    lbaseP st td specs [[]] = some (.void, {}) := by
  unfold voidSpecs at h
  split at h
  · have : primTy ["void"] = none := by decide
    simp [lbaseP, lbase, primSpecs, this]
  · cases h

/-- The specifiers of a function declaration of the fragment name a type. -/
theorem lprotoDecl_lbaseP {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {d : Ast.Declarator}
    {r : String × CType × List CType} (h : lprotoDecl st td specs d = some r) :
    ∃ ps tc, lbaseP st td specs ps = some tc := by
  unfold lprotoDecl at h
  split at h
  · rename_i ptrs x' pps va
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

theorem lfnTy_lbaseP {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {ptrs : List (List String)}
    {pps : List Ast.Param} {t : CType} (h : lfnTy st td specs ptrs pps = some t) :
    ∃ ps tc, lbaseP st td specs ps = some tc := by
  unfold lfnTy at h
  split at h <;>
  · obtain ⟨r', h1, -⟩ := Option.map_eq_some_iff.1 h
    exact lprotoDecl_lbaseP h1

theorem ldeclr1_lbaseP {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {d : Ast.Declarator}
    {r : String × CType × Qual} (h : ldeclr1 sz st td specs d = some r) :
    ∃ ps tc, lbaseP st td specs ps = some tc := by
  unfold ldeclr1 at h
  split at h
  · split at h
    · rename_i hf
      exact lfnTy_lbaseP hf
    · cases h
  · split at h
    · rename_i hb; exact ⟨_, _, hb⟩
    · cases h

/-- The specifiers of a declaration of the fragment name a type. -/
theorem ldeclr_lbaseP {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {d : Ast.Declarator}
    {r : String × CType × Qual} (h : ldeclr sz st td specs d = some r) :
    ∃ ps tc, lbaseP st td specs ps = some tc := by
  rcases ldeclr_cases h with h | h
  rotate_left
  · obtain ⟨tc, hb, -⟩ := ldeclr2_some (x := _) (t := _) (c := _) h
    rcases hb with ⟨rfl, -⟩ | ⟨ps, hb⟩
    · exact ⟨_, _, voidSpecs_lbaseP rfl⟩
    · exact ⟨ps, tc, hb⟩
  rcases ldeclr12_some h with h | ⟨ptrs, dd, tc0, t, q, qs, d', rfl, hb, -⟩
  · exact ldeclr1_lbaseP h
  · exact ⟨_, _, hb⟩

theorem ltdeclr_lbaseP {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {d : Ast.Declarator}
    {r : String × CType × Qual} (h : ltdeclr sz st td specs d = some r) :
    ∃ ps tc, lbaseP st td specs ps = some tc := by
  unfold ltdeclr at h
  split at h
  · obtain ⟨tc, h1, -⟩ := Option.bind_eq_some_iff.1 h
    split at h1
    · rename_i hv
      exact ⟨_, _, voidSpecs_lbaseP hv⟩
    · exact ⟨_, _, h1⟩
  · obtain ⟨t, h1, -⟩ := Option.map_eq_some_iff.1 h
    exact lfnTy_lbaseP h1
  · exact ldeclr_lbaseP h

theorem ldecl_lbaseP {sz : Ast.Expr → Option Int}
    {st : String → Option (CompositeKind × String)} {td : String → Option (CType × Qual)}
    {specs : List Ast.Spec} {ds : List Ast.InitDeclarator}
    {r : String × CType × Qual × Option Ast.Init} (h : ldecl sz st td (.decl specs ds) = some r) :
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
theorem ldecl_storage (sz : Ast.Expr → Option Int)
    (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual))
    (k : String) (specs : List Ast.Spec) (ds : List Ast.InitDeclarator) :
    ldecl sz st td (.decl (.storage k :: specs) ds) = none := by
  rcases h : ldecl sz st td (.decl (.storage k :: specs) ds) with _ | r
  · rfl
  · obtain ⟨ps, tc, hb⟩ := ldecl_lbaseP h
    simp [lbaseP, lbase, primSpecs, suSpecs, tdSpecs, enumSpecs] at hb

/-- A typedef declaration is not a declaration of an object. -/
theorem ldecl_ltdef {dm : DataModel} {σ : PEnv} {d : Ast.Decl} {r : String × CType × Qual}
    (h : ltdef dm σ d = some r) (sz : Ast.Expr → Option Int)
    (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual)) :
    ldecl sz st td d = none := by
  unfold ltdef at h
  split at h
  · exact ldecl_storage sz st td _ _ _
  · cases h

/-- A type that specifiers and declarators give without typedef names they
give with them (§6.7.8p3). -/
theorem lprotoParam_noTd {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {p : Ast.Param} {t : CType}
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

theorem lprotoParamL_noTd {st : String → Option (CompositeKind × String)} :
    ∀ {ps : List Ast.Param} {td : String → Option (CType × Qual)} {L : List CType},
      lprotoParamL st (fun _ => none) ps = some L → lprotoParamL st td ps = some L
  | [], _, _, h => h
  | p :: ps, td, L, h => by
    have e : hideId (fun _ => (none : Option (CType × Qual))) (parName p) = fun _ => none := by
      cases parName p <;> simp [hideId]
    simp only [lprotoParamL, Option.bind_eq_some_iff, Option.map_eq_some_iff, e] at h ⊢
    obtain ⟨t, h1, L', h2, rfl⟩ := h
    exact ⟨t, lprotoParam_noTd h1, L', lprotoParamL_noTd h2, rfl⟩

theorem lprotoParams_noTd {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {ps : List Ast.Param} {L : List CType}
    (h : lprotoParams st (fun _ => none) ps = some L) : lprotoParams st td ps = some L := by
  unfold lprotoParams at h ⊢
  split at h
  · cases h
  · exact h
  · exact lprotoParamL_noTd h

theorem lprotoDecl_noTd {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {d : Ast.Declarator}
    {r : String × CType × List CType} (h : lprotoDecl st (fun _ => none) specs d = some r) :
    lprotoDecl st td specs d = some r := by
  unfold lprotoDecl at h ⊢
  split at h
  · rename_i ptrs x pps va
    rcases hb : lbaseP st (fun _ => none) specs ptrs with _ | tc0 <;> rw [hb] at h <;>
      dsimp only at h
    · split at h
      · rename_i hp
        obtain ⟨L, hL', rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨L0, hL, hva⟩ := Option.bind_eq_some_iff.1 hL'
        have hp' := hp
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hp'
        obtain ⟨⟨hv, rfl⟩, -⟩ := hp'
        have hn : lbaseP st td specs [] = none := by
          unfold voidSpecs at hv
          split at hv
          · have : primTy ["void"] = none := by decide
            simp [lbaseP, lbase, primSpecs, this]
          · cases hv
        simp only [hn, hp, ↓reduceIte, lprotoParams_noTd hL, Option.bind_some, hva, Option.map_some]
      · cases h
    · rw [lbaseP_noTd hb]
      dsimp only
      split at h
      · rename_i hp
        obtain ⟨L, hL', rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨L0, hL, hva⟩ := Option.bind_eq_some_iff.1 hL'
        simp only [hp, ↓reduceIte, lprotoParams_noTd hL, Option.bind_some, hva, Option.map_some]
      · cases h
  · cases h

theorem lfnTy_noTd {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {ptrs : List (List String)}
    {pps : List Ast.Param} {t : CType} (h : lfnTy st (fun _ => none) specs ptrs pps = some t) :
    lfnTy st td specs ptrs pps = some t := by
  cases pps with
  | nil =>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [lfnTy, lprotoDecl_noTd hr, Option.map_some]
  | cons p pps =>
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [lfnTy, lprotoDecl_noTd hr, Option.map_some]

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

theorem PEnv.bind_obj_ecs (σ : PEnv) (x : String) (t : CType) (c : Qual) (p : Pointer) :
    (σ.bind x (.obj t c p)).ecs = σ.ecsIn x := by
  rw [PEnv.bind_ecs]; rfl

@[simp] theorem PEnv.erase_ecsIn (σ : PEnv) (x : String) : σ.erase.ecsIn x = σ.ecsIn x := by
  unfold PEnv.ecsIn; rw [PEnv.erase_ecs]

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

/-- What `lstatTy` reads: a declaration with `static` first, and the
definition of a type in it, if any. -/
theorem lstatTy_some {dm : DataModel} {σ σ1 : PEnv} {d d' : Ast.Decl}
    (h : lstatTy dm σ d = some (σ1, d')) :
    ∃ specs0 ds al specs, d = .decl (.storage "static" :: specs0) ds ∧
      σ.oalign dm specs0 = some (al, specs) ∧
      ((σ1 = σ ∧ d' = .decl specs ds) ∨
        ∃ pre u o members, SuPre pre ∧ specs = pre ++ [.su u o members] ∧
          σ.defBlock dm u o members = some σ1 ∧ d' = .decl (pre ++ [.suRef u (tagOf o)]) ds) := by
  unfold lstatTy at h
  split at h
  · rename_i specs0 ds
    split at h
    · rename_i al ss hal
      refine ⟨specs0, ds, al, ss, rfl, hal, ?_⟩
      unfold lstatSpecs at h
      split at h
      · rename_i hsu
        obtain ⟨σ2, h1, h2⟩ := Option.map_eq_some_iff.1 h
        cases h2
        exact .inr ⟨_, _, _, _, (lsuDef_some hsu).2, (lsuDef_some hsu).1, h1, rfl⟩
      · cases h
        exact .inl ⟨rfl, rfl⟩
    · cases h
  · cases h

theorem lstatDecl_some {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    {r : String × CType × Qual × Option Ast.Init} (h : lstatDecl dm σ d = some (σ1, r)) :
    ∃ d', lstatTy dm σ d = some (σ1, d') ∧ ldecl (lsizeT dm σ1) σ1.stags σ1.tds d' = some r := by
  unfold lstatDecl at h
  split at h
  · rename_i σ2 d' h1
    obtain ⟨r', h2, h3⟩ := Option.map_eq_some_iff.1 h
    cases h3
    exact ⟨d', h1, h2⟩
  · cases h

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

/-- **The identifiers in scope after the declaration `d` in a block**,
with `σ` in scope before it (§6.2.1p4, p7), but where the objects are (a
default pointer), which no type depends on: the identifier of an object
(`ldecl`), of the type its initializer completes (`ldim`, §6.7.9p22), after
the tag its specifiers declare, if any (`ltagItem`, §6.7.2.3); enumeration
constants (`lenumDecl`, §6.7.2.2p3); a typedef name (`ltdefDecl`,
§6.7.8p3); or the identifier of an object with static storage duration
(`lstatDecl`, §6.2.4p3); or that of an object of the program declared with
`extern` (`lextDecl`, §6.2.2p4). A declaration that is not of the fragment declares
nothing here, but for the type its specifiers define. -/
def scopeD (dm : DataModel) (σ : PEnv) (d : Ast.Decl) : PEnv :=
  match ldecl (lsizeT dm σ) σ.stags σ.tds d with
  | some (x, t, c, i) => σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t i) c default)
  | none =>
    match ltagItem dm σ d with
    | some (σ1, some (x, t, c, i)) =>
      σ1.bind x (.obj (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) c default)
    | some (σ1, none) => σ1
    | none =>
      match lenumDecl dm σ d with
      | some σ1 => σ1
      | none =>
        match ltdefDecl dm σ d with
        | some σ1 => σ1
        | none =>
          match lstatDecl dm σ d with
          | some (σ1, x, t, c, i) =>
            σ1.nextStat.bind x (.obj (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) c default)
          | none =>
            match lextDecl dm σ d with
            | some (x, t, c) => σ.bind x (.obj t c default)
            | none =>
              match d with
              | .decl [.su u o members] _ => (σ.defBlock dm u o members).getD σ
              | _ => σ

/-- Whether declaration specifiers define a structure, a union or an enumeration
(§6.7.2.1, §6.7.2.2), and so declare a tag or enumeration constants. -/
def definesTy : List Ast.Spec → Bool
  | [] => false
  | .su .. :: _ | .enum .. :: _ => true
  | _ :: ss => definesTy ss

theorem qualSpecs_defines : ∀ {ss : List Ast.Spec}, definesTy ss = true → qualSpecs ss = none
  | [], h => by cases h
  | s :: ss, h => by
    cases s <;> simp only [definesTy] at h <;> simp only [qualSpecs]
    rw [qualSpecs_defines h]; split <;> rfl

theorem primSpecs_defines : ∀ {ss : List Ast.Spec}, definesTy ss = true → primSpecs ss = none
  | [], h => by cases h
  | s :: ss, h => by
    cases s <;> simp only [definesTy] at h <;> simp only [primSpecs]
    all_goals (rw [primSpecs_defines h]; first | rfl | (split <;> rfl))

theorem suSpecs_defines : ∀ {ss : List Ast.Spec}, definesTy ss = true → suSpecs ss = none
  | [], h => by cases h
  | s :: ss, h => by
    cases s <;> simp only [definesTy] at h <;> simp only [suSpecs]
    all_goals first | (rw [qualSpecs_defines h]; rfl) | (rw [suSpecs_defines h]; split <;> rfl)

theorem tdSpecs_defines : ∀ {ss : List Ast.Spec}, definesTy ss = true → tdSpecs ss = none
  | [], h => by cases h
  | s :: ss, h => by
    cases s <;> simp only [definesTy] at h <;> simp only [tdSpecs]
    all_goals first | (rw [qualSpecs_defines h]; rfl) | (rw [tdSpecs_defines h]; split <;> rfl)

theorem enumSpecs_defines : ∀ {ss : List Ast.Spec}, definesTy ss = true → enumSpecs ss = none
  | [], h => by cases h
  | s :: ss, h => by
    cases s <;> simp only [definesTy] at h <;> simp only [enumSpecs]
    all_goals first | (rw [qualSpecs_defines h]; rfl) | (rw [enumSpecs_defines h]; split <;> rfl)

theorem qualSpecs_al : ∀ {ss : List Ast.Spec}, ss.any isAl = true → qualSpecs ss = none
  | [], h => by cases h
  | s :: ss, h => by
    cases s <;> simp only [List.any_cons, isAl, Bool.false_or, Bool.true_or] at h <;> simp only [qualSpecs]
    rw [qualSpecs_al h]; split <;> rfl

theorem primSpecs_al : ∀ {ss : List Ast.Spec}, ss.any isAl = true → primSpecs ss = none
  | [], h => by cases h
  | s :: ss, h => by
    cases s <;> simp only [List.any_cons, isAl, Bool.false_or, Bool.true_or] at h <;> simp only [primSpecs]
    all_goals (rw [primSpecs_al h]; first | rfl | (split <;> rfl))

theorem suSpecs_al : ∀ {ss : List Ast.Spec}, ss.any isAl = true → suSpecs ss = none
  | [], h => by cases h
  | s :: ss, h => by
    cases s <;> simp only [List.any_cons, isAl, Bool.false_or, Bool.true_or] at h <;> simp only [suSpecs]
    all_goals first | (rw [qualSpecs_al h]; rfl) | (rw [suSpecs_al h]; split <;> rfl)

theorem tdSpecs_al : ∀ {ss : List Ast.Spec}, ss.any isAl = true → tdSpecs ss = none
  | [], h => by cases h
  | s :: ss, h => by
    cases s <;> simp only [List.any_cons, isAl, Bool.false_or, Bool.true_or] at h <;> simp only [tdSpecs]
    all_goals first | (rw [qualSpecs_al h]; rfl) | (rw [tdSpecs_al h]; split <;> rfl)

theorem enumSpecs_al : ∀ {ss : List Ast.Spec}, ss.any isAl = true → enumSpecs ss = none
  | [], h => by cases h
  | s :: ss, h => by
    cases s <;> simp only [List.any_cons, isAl, Bool.false_or, Bool.true_or] at h <;> simp only [enumSpecs]
    all_goals first | (rw [qualSpecs_al h]; rfl) | (rw [enumSpecs_al h]; split <;> rfl)

/-- A declaration with alignment specifiers is not one of `ldecl`. -/
theorem ldecl_al (sz : Ast.Expr → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Qual)) {specs : List Ast.Spec} (h : specs.any isAl = true)
    (ds : List Ast.InitDeclarator) : ldecl sz st td (.decl specs ds) = none := by
  rcases h0 : ldecl sz st td (.decl specs ds) with _ | r
  · rfl
  · obtain ⟨ps, tc, hb⟩ := ldecl_lbaseP h0
    simp [lbaseP, lbase, primSpecs_al h, suSpecs_al h, tdSpecs_al h, enumSpecs_al h] at hb

/-- There is an alignment where there is an alignment specifier. -/
theorem lalign_isSome {f : Ast.Spec → Option Nat} : ∀ {ss : List Ast.Spec} {o : Option Nat}
    {ss' : List Ast.Spec}, lalign f ss = some (o, ss') → o.isSome = ss.any isAl
  | [], o, ss', h => by simp only [lalign, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
  | s :: ss, o, ss', h => by
    unfold lalign at h
    split at h
    · rename_i hs
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.any_cons, hs]; rfl
      · cases h
    · rename_i hs
      split at h
      · split at h
        · cases h
        · rename_i hn
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1, List.any_cons, Bool.eq_false_iff.2 hs, Bool.eq_false_iff.2 hn]; rfl
      · obtain ⟨⟨o1, ss1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at h2
        rw [← h2.1, List.any_cons, lalign_isSome h1, Bool.eq_false_iff.2 hs, Bool.false_or]

/-- A declaration of the fragment with alignment specifiers in a block
(`lalignD`): its parts. -/
theorem lalignD_some {dm : DataModel} {σ σ1 : PEnv} {d d' : Ast.Decl} (h : lalignD dm σ d = some (σ1, d')) :
    ∃ specs ds a ss x t c i ty, d = .decl specs ds ∧ specs.any isAl = true ∧
      σ.oalign dm specs = some (some a, ss) ∧ d' = .decl ss ds ∧
      ldecl (lsizeT dm σ) σ.stags σ.tds d' = some (x, t, c, i) ∧ (objTy σ.tags t && alOk dm σ.tags t a) = true ∧
      σ.padTy dm t a = some (σ1, ty) ∧ (ldecl (lsizeT dm σ1) σ1.stags σ1.tds d').map (·.2.1) = some t := by
  unfold lalignD at h
  split at h
  · rename_i specs ds
    split at h
    · rename_i a ss ha
      split at h
      · rename_i x t c i hd
        split at h
        · rename_i hok
          split at h
          · rename_i σ2 ty h1
            split at h
            · rename_i he
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨specs, ds, a, ss, x, t, c, i, ty, rfl, (lalign_isSome ha).symm, ha, rfl, hd, hok, h1,
                by simpa using he⟩
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- The storage of an object with alignment specifiers (`PEnv.padTy`): that of the
type of the object, or a structure that the program has besides its other types. -/
theorem PEnv.padTy_some {dm : DataModel} {σ σ1 : PEnv} {t ty : CType} {a : Nat}
    (h : σ.padTy dm t a = some (σ1, ty)) : (σ1 = σ ∧ ty = t) ∨
      ∃ E sz al, TypeEnv.define dm σ.tags (Elab.padDef (Elab.blockTag (Elab.padTag a) σ.ntag) t a) = some E ∧
        σ1 = { σ with tags := E, ntag := σ.ntag + 1 } ∧
        ty = .composite .struct (Elab.blockTag (Elab.padTag a) σ.ntag) ∧
        sizeAlign dm E ty = some (sz, al) ∧ (sz : Int) ≤ dm.maxValue (pdKind dm) := by
  unfold PEnv.padTy at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact .inl ⟨h.1.symm, h.2.symm⟩
    · split at h
      · rename_i E hE
        split at h
        · rename_i hs
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rcases h1 : sizeAlign dm E (.composite .struct (Elab.blockTag (Elab.padTag a) σ.ntag)) with
            _ | ⟨sz, al⟩
          · rw [h1] at hs; cases hs
          · rw [h1] at hs
            exact .inr ⟨E, sz, al, hE, rfl, rfl, h1, by simpa using hs⟩
        · cases h
      · cases h
  · cases h

@[simp] theorem lalignD_storage (dm : DataModel) (σ : PEnv) (k : String) (specs : List Ast.Spec)
    (ds : List Ast.InitDeclarator) : lalignD dm σ (.decl (.storage k :: specs) ds) = none := by
  rcases h : lalignD dm σ (.decl (.storage k :: specs) ds) with _ | ⟨σ1, d'⟩
  · rfl
  obtain ⟨specs', ds', a, ss, x, t, c, i, ty, he, -, ha, rfl, hd, -⟩ := lalignD_some h
  cases he
  simp only [PEnv.oalign, lalign, isAl, isTagSpec, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff,
    Prod.mk.injEq] at ha
  obtain ⟨r, -, -, rfl⟩ := ha
  rw [ldecl_storage] at hd; cases hd

@[simp] theorem lalignD_assert (dm : DataModel) (σ : PEnv) (e : Ast.Expr) (msg : Token) :
    lalignD dm σ (.assert e msg) = none := rfl

theorem lalignD_ldecl {dm : DataModel} {σ : PEnv} {d : Ast.Decl} {r : PEnv × Ast.Decl}
    (h : lalignD dm σ d = some r) (sz : Ast.Expr → Option Int)
    (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual)) :
    ldecl sz st td d = none := by
  obtain ⟨specs, ds, a, ss, x, t, c, i, ty, rfl, hal, -⟩ := lalignD_some h
  exact ldecl_al sz st td hal ds

/-- A declaration without alignment specifiers is not one of `lalignD`. -/
theorem lalignD_none {dm : DataModel} {σ : PEnv} {specs : List Ast.Spec} (h : specs.any isAl = false)
    (ds : List Ast.InitDeclarator) : lalignD dm σ (.decl specs ds) = none := by
  rcases h1 : lalignD dm σ (.decl specs ds) with _ | ⟨σ1, d'⟩
  · rfl
  obtain ⟨specs', ds', a, ss, x, t, c, i, ty, he, hal, -⟩ := lalignD_some h1
  cases he
  rw [h] at hal; cases hal

@[simp] theorem lalignD_enum (dm : DataModel) (σ : PEnv) (o : Option String) (items : List Ast.Enumerator)
    (c : Bool) (ds : List Ast.InitDeclarator) : lalignD dm σ (.decl [.enum o items c] ds) = none :=
  lalignD_none rfl ds

/-- What `ltagItem` says of a declaration with alignment specifiers. -/
theorem ltagItem_al {dm : DataModel} {σ : PEnv} {specs : List Ast.Spec} (h : specs.any isAl = true)
    (ds : List Ast.InitDeclarator) : ltagItem dm σ (.decl specs ds) =
      match lalignD dm σ (.decl specs ds) with
      | some (σ1, d') => (ldecl (lsizeT dm σ1) σ1.stags σ1.tds d').map fun r => (σ1, some r)
      | none => none := by
  unfold ltagItem
  split
  · rename_i he; cases he; exact absurd h (by simp [isAl])
  · rename_i he; cases he; exact absurd h (by simp [isAl])
  · rfl

/-- A declaration that starts with a storage-class specifier declares no tag. -/
theorem ltagItem_storage (dm : DataModel) (σ : PEnv) (k : String) (specs : List Ast.Spec)
    (ds : List Ast.InitDeclarator) : ltagItem dm σ (.decl (.storage k :: specs) ds) = none := by
  simp only [ltagItem, lalignD_storage]

@[simp] theorem lstoreTy_su (dm : DataModel) (σ : PEnv) (t : CType) (u : Bool) (o : Option String)
    (members : List Ast.StructDecl) (ds : List Ast.InitDeclarator) :
    lstoreTy dm σ t (.decl [.su u o members] ds) = t := by
  simp [lstoreTy, PEnv.oalign, lalign, isAl, isTagSpec]

theorem ltagItem_enum (dm : DataModel) (σ : PEnv) (o : Option String) (items : List Ast.Enumerator) (c : Bool)
    (ds : List Ast.InitDeclarator) : ltagItem dm σ (.decl [.enum o items c] ds) = none := by
  simp only [ltagItem, lalignD_enum]

/-- A type name of the fragment defines no type (§6.7.7): the scopes of an
expression are those of the statement it is in. -/
theorem ltyName_defines {st : String → Option (CompositeKind × String)} {td : String → Option (CType × Qual)}
    {specs : List Ast.Spec} {d : Ast.Declarator} (h : definesTy specs = true) :
    ltyName st td (.mk specs d) = none := by
  obtain ⟨ptrs, dd⟩ := d
  cases dd <;> simp [ltyName, lbaseP, lbase, primSpecs_defines h, suSpecs_defines h, tdSpecs_defines h,
    enumSpecs_defines h]

mutual
/-- The identifiers `σ` after the statement `s` with the structure and
union types its blocks declare (`PEnv.adopt`, §6.7.2.3). A selection or an
iteration statement is a block, and so is each of its substatements (§6.8.4p3,
§6.8.5p5): what an expression of it declares would not be in scope after it. No
expression of the fragment declares a tag or an enumeration constant, as the type
names in it define no type (`ltyName_defines`). -/
def tagsS (dm : DataModel) (σ : PEnv) : Ast.Stmt → PEnv
  | .compound items => σ.adopt (tagsI dm σ.enter items)
  | .ifThen _ t | .while _ t | .doWhile t _ | .for _ _ _ t | .labeled _ t | .case _ t
  | .default t | .switch _ t => tagsS dm σ t
  | .ifElse _ t e => tagsS dm (tagsS dm σ t) e
  | .forDecl d _ _ b => σ.adopt (tagsS dm (scopeD dm σ.enter d) b)
  | .expr _ | .goto _ | .continue | .break | .return _ => σ

/-- The identifiers in scope after block items (`scopeD`, §6.2.1p4), with
the structure and union types the blocks in them declare (`tagsS`). -/
def tagsI (dm : DataModel) (σ : PEnv) : List Ast.BlockItem → PEnv
  | [] => σ
  | .stmt _ s :: rest => tagsI dm (tagsS dm σ s) rest
  | .decl _ d :: rest => tagsI dm (scopeD dm σ d) rest
end

mutual
/-- Whether the label `t` is in `s`, with the identifiers `σ`
in scope; a `case` or `default` label, outside the body of a `switch` in
`s` (§6.8.4.2p3). -/
def hasL (σ : PEnv) (t : Tgt) : Ast.Stmt → Bool
  | .labeled l b => t == .named l || hasL σ t b
  | .case e b => hitCase dm σ.ecs e t || hasL σ t b
  | .default b => t == .dflt || hasL σ t b
  | .compound items => hasLI σ.enter t items
  | .ifThen _ b | .while _ b | .doWhile b _ | .for _ _ _ b => hasL σ t b
  | .forDecl d _ _ b => hasL (scopeD dm σ.enter d) t b
  | .ifElse _ a b => hasL σ t a || hasL (tagsS dm σ a) t b
  | .switch _ b => match t with
    | .named _ => hasL σ t b
    | _ => false
  | _ => false

/-- Whether the label `t` is in the block items; a declaration declares
the identifiers of the items after it (`scopeD`, §6.2.1p4). -/
def hasLI (σ : PEnv) (t : Tgt) : List Ast.BlockItem → Bool
  | [] => false
  | .stmt _ s :: rest => hasL σ t s || hasLI (tagsS dm σ s) t rest
  | .decl _ d :: rest => hasLI (scopeD dm σ d) t rest
end

mutual
/-- Whether an ordinary label is in `s` does not depend on the
identifiers in scope (§6.8.1). -/
theorem hasL_named (σ τ : PEnv) (l : String) :
    ∀ s : Ast.Stmt, hasL dm σ (.named l) s = hasL dm τ (.named l) s
  | .labeled _ b | .default b | .ifThen _ b | .while _ b | .doWhile b _ | .for _ _ _ b
  | .switch _ b => by simp only [hasL, hasL_named σ τ l b]
  | .case e b => by simp only [hasL, hitCase, hasL_named σ τ l b]
  | .forDecl d _ _ b => by
    simp only [hasL, hasL_named (scopeD dm σ.enter d) (scopeD dm τ.enter d) l b]
  | .ifElse _ a b => by
    simp only [hasL, hasL_named σ τ l a, hasL_named (tagsS dm σ a) (tagsS dm τ a) l b]
  | .compound items => by simp only [hasL, hasLI_named σ.enter τ.enter l items]
  | .expr _ | .goto _ | .continue | .break | .return _ => by simp only [hasL]

theorem hasLI_named (σ τ : PEnv) (l : String) :
    ∀ items : List Ast.BlockItem, hasLI dm σ (.named l) items = hasLI dm τ (.named l) items
  | [] => rfl
  | .stmt _ s :: rest => by
    simp only [hasLI, hasL_named σ τ l s, hasLI_named (tagsS dm σ s) (tagsS dm τ s) l rest]
  | .decl _ d :: rest => by
    simp only [hasLI, hasLI_named (scopeD dm σ d) (scopeD dm τ d) l rest]
end

section
variable {dm : DataModel}

/-! ## Definitions of structure and union types -/

theorem names_sublist (σ : PEnv) : ∀ ms : List LMem,
    (ms.filterMap LMem.name?).Sublist (ms.flatMap (LMem.names σ))
  | [] => List.Sublist.slnil
  | .plain x t c a :: ms => by
    simpa [LMem.name?, LMem.names] using names_sublist σ ms
  | .bits x k w c n :: ms => by
    cases x with
    | none =>
      simp only [List.filterMap_cons, LMem.name?, LMem.names, List.flatMap_cons, Option.toList,
        List.nil_append]
      exact names_sublist σ ms
    | some y => simpa [LMem.name?, LMem.names] using names_sublist σ ms
  | .anon t c a :: ms => by
    simp only [List.filterMap_cons, LMem.name?, List.flatMap_cons]
    exact (names_sublist σ ms).trans (List.sublist_append_right _ _)
  | .flex x t c a :: ms => by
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
          if k' = k ∧ tg = c then Qual.or ((((plainsOf ms).lookup f).map (·.2)).getD {}) { const := p.cqs.contains f, volatile := (volBits ms).contains f }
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
    match σ.malign dm specs with
    | none => none
    | some (al, ss) =>
      match (match lsuDef ss with
        | some (pre, u, tag, ms) =>
          (ldefine dm blk σ u tag ms).map fun σ1 =>
            (σ1, Ast.StructDecl.field (pre ++ [Ast.Spec.suRef u (tagOf tag)]) ds)
        | none => some (σ, .field ss ds)) with
      | some (σ1, d) =>
        match lfield al (lsizeM dm σ1) σ1.stags σ1.tds d with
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
    rw [lfields.eq_2]
    simp only [lfstep]
    split
    · rename_i h1; simp only [h1]; rfl
    · rename_i al ss h1
      simp only [h1]
      have e : (match h2 : lsuDef ss with
          | some (pre, u, tag, ms) =>
            (ldefine dm blk σ u tag ms).map fun σ1 =>
              (σ1, Ast.StructDecl.field (pre ++ [Ast.Spec.suRef u (tagOf tag)]) ds)
          | none => some (σ, .field ss ds)) = (match lsuDef ss with
          | some (pre, u, tag, ms) =>
            (ldefine dm blk σ u tag ms).map fun σ1 =>
              (σ1, Ast.StructDecl.field (pre ++ [Ast.Spec.suRef u (tagOf tag)]) ds)
          | none => some (σ, .field ss ds)) := by
        split <;> rename_i h2 <;> simp only [h2]
      rw [e]
      split
      · rename_i σ1 d _
        cases lfield al (lsizeM dm σ1) σ1.stags σ1.tds d with
        | none => rfl
        | some m => simp only; split <;> simp
      · rfl

/-- What `lfields` reads from a member declaration, of the specifiers `ss`
but for its alignment specifiers, which ask for the alignment `al`: a
member declaration of the fragment, or one that defines a type
(`ldefine`) and declares a member of it, as with its name. -/
theorem lfstep_some {blk : Bool} {σ σ1 : PEnv} {d : Ast.StructDecl} {m : LMem}
    (h : lfstep dm blk σ d = some (σ1, m)) :
    ∃ d' al specs ss ds, lfield al (lsizeM dm σ1) σ1.stags σ1.tds d' = some m ∧
      lmemOk dm σ1.tags m = true ∧
      (blk = true → m.inBlock = true) ∧ d = .field specs ds ∧ σ.malign dm specs = some (al, ss) ∧
      ((σ1 = σ ∧ d' = .field ss ds) ∨ ∃ u tag members pre, SuPre pre ∧ ss = pre ++ [.su u tag members] ∧
        ldefine dm blk σ u tag members = some σ1 ∧ d' = .field (pre ++ [.suRef u (tagOf tag)]) ds ∧
        sizeOf members < sizeOf d) := by
  cases d with
  | assert => simp [lfstep] at h
  | field specs ds =>
  simp only [lfstep] at h
  split at h
  · cases h
  rename_i al ss h1
  split at h
  · rename_i σ1' d' hst
    split at h
    · rename_i m' hm
      split at h
      · rename_i hok
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
        refine ⟨d', al, specs, ss, ds, hm, hok.1, fun hb => hok.2.resolve_left (by simp [hb]), rfl, h1, ?_⟩
        split at hst
        · rename_i pre u tag ms h2
          obtain ⟨σ2, h3, he⟩ := Option.map_eq_some_iff.1 hst
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine .inr ⟨u, tag, ms, _, (lsuDef_some h2).2, (lsuDef_some h2).1, h3, rfl, ?_⟩
          have := malign_size h1 h2
          simp only [Ast.StructDecl.field.sizeOf_spec]
          omega
        · simp only [Option.some.injEq, Prod.mk.injEq] at hst
          obtain ⟨rfl, rfl⟩ := hst
          exact .inl ⟨rfl, rfl⟩
      · cases h
    · cases h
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
    obtain ⟨d', _, _, _, _, -, -, -, -, -, hd⟩ := lfstep_some hs
    rcases hd with ⟨rfl, -⟩ | ⟨u, tag, members, pre, -, rfl, h1, -, hlt⟩
    · exact h2
    · have h1' := ldefine_ids h1
      exact ⟨h2.1.trans h1'.1, h2.2.1.trans h1'.2.1, h2.2.2.1.trans h1'.2.2.1,
        h2.2.2.2.trans h1'.2.2.2⟩
end

/-- An ordinary member next in a layout leaves its flexible array member. -/
theorem LPack.add_flex (p : LPack) (u : Bool) (sz al a : Nat) (m : Member) (cqs : List String) :
    (p.add u sz al a m cqs).flex = p.flex := by
  unfold LPack.add LPack.pad LPack.close
  cases u <;> dsimp only <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> (try split) <;> (try split) <;> rfl

/-- Without flexible array members in the member declarations, the
layout has none. -/
theorem lpack_noFlex (dm : DataModel) (E : TypeEnv) (u : Bool) :
    ∀ (p : LPack) (ms : List LMem) (q : LPack), (∀ m ∈ ms, m.isFlex = false) →
      lpack dm E u p ms = some q → q.flex = p.flex
  | p, [], q, _, h => by simp only [lpack, Option.some.injEq] at h; rw [h]
  | p, .plain x t c a :: ms, q, hb, h => by
    simp only [lpack] at h
    split at h
    · rw [lpack_noFlex dm E u _ ms q (fun m hm => hb m (List.mem_cons_of_mem _ hm)) h, LPack.add_flex]
    · cases h
  | p, .anon t c a :: ms, q, hb, h => by
    simp only [lpack] at h
    split at h
    · rw [lpack_noFlex dm E u _ ms q (fun m hm => hb m (List.mem_cons_of_mem _ hm)) h, LPack.add_flex]
    · cases h
  | p, .bits x k w c n :: ms, q, hb, h => by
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
    · split at h <;> rw [lpack_noFlex dm E u _ ms q hb' h]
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
    obtain ⟨d', _, _, _, _, -, -, hib, -⟩ := lfstep_some hs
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
    obtain ⟨d', _, _, _, _, -, -, -, -, -, hd⟩ := lfstep_some hs
    rcases hd with ⟨rfl, -⟩ | ⟨u, tag, members, pre, -, rfl, h1, -, hlt⟩
    · exact ⟨H2, hn2⟩
    · obtain ⟨H1, hn1⟩ := ldefine_here h1
      refine ⟨fun z hz => ?_, by omega⟩
      obtain ⟨a1, b1⟩ := H1 z hz
      obtain ⟨a2, b2⟩ := H2 z a1
      exact ⟨a2, fun hza => (b2 hza).trans (b1 hza)⟩
end

end

/-! ### Scopes that differ in where the objects are

What the text of a block declares does not depend on where its objects
are, on the function it is in, nor on what the functions of the program
do (`PEnv.Sim`). -/

/-- Each identifier denotes the same in `σ` and `τ`, but for where the
objects are. -/
def PEnv.SE (σ τ : PEnv) : Prop := ∀ y, (σ.ids y).map PDen.erase = (τ.ids y).map PDen.erase

/-- `σ` and `τ` are the same scope of the text of a program: each
identifier denotes the same, but for where the objects are, and the tags
and the types are the same. -/
structure PEnv.Sim (σ τ : PEnv) : Prop where
  ids : σ.SE τ
  ty : σ.withTy τ = σ

theorem PEnv.SE.refl (σ : PEnv) : σ.SE σ := fun _ => rfl
theorem PEnv.SE.symm {σ τ : PEnv} (h : σ.SE τ) : τ.SE σ := fun y => (h y).symm
theorem PEnv.SE.of_ids {σ τ : PEnv} (h : σ.ids = τ.ids) : σ.SE τ := fun y => by rw [h]
theorem PEnv.Sim.refl (σ : PEnv) : σ.Sim σ := ⟨.refl σ, rfl⟩

theorem PEnv.SE.withTy {σ τ : PEnv} (h : σ.SE τ) : (σ.withTy τ).Sim τ := ⟨h, rfl⟩

theorem PEnv.SE.ecs {σ τ : PEnv} (h : σ.SE τ) : σ.ecs = τ.ecs := by
  funext y
  have := h y
  simp only [PEnv.ecs]
  rcases h1 : σ.ids y with _ | (_ | _ | _ | _) <;> rcases h2 : τ.ids y with _ | (_ | _ | _ | _) <;>
    simp_all [PDen.erase, enumOf]

theorem PEnv.SE.tds {σ τ : PEnv} (h : σ.SE τ) : σ.tds = τ.tds := by
  funext y
  have := h y
  simp only [PEnv.tds]
  rcases h1 : σ.ids y with _ | (_ | _ | _ | _) <;> rcases h2 : τ.ids y with _ | (_ | _ | _ | _) <;>
    simp_all [PDen.erase]

/-- Two declarations of an identifier as the same, but for where an
object is, keep scopes the same. -/
theorem PEnv.SE.bind {σ τ : PEnv} (h : σ.SE τ) (x : String) {d d' : PDen} (hd : d.erase = d'.erase) :
    (σ.bind x d).SE (τ.bind x d') := fun y => by
  simp only [PEnv.bind]
  split
  · simp [hd]
  · exact h y

theorem PEnv.Sim.withTy {σ τ : PEnv} (h : σ.Sim τ) : σ = σ.withTy τ := h.ty.symm
theorem PEnv.Sim.ecs {σ τ : PEnv} (h : σ.Sim τ) : σ.ecs = τ.ecs := h.ids.ecs
theorem PEnv.Sim.tds {σ τ : PEnv} (h : σ.Sim τ) : σ.tds = τ.tds := h.ids.tds
theorem PEnv.Sim.tags {σ τ : PEnv} (h : σ.Sim τ) : σ.tags = τ.tags := by rw [h.withTy]; rfl
theorem PEnv.Sim.cq {σ τ : PEnv} (h : σ.Sim τ) : σ.cq = τ.cq := by rw [h.withTy]; rfl
theorem PEnv.Sim.stags {σ τ : PEnv} (h : σ.Sim τ) : σ.stags = τ.stags := by rw [h.withTy]; rfl
theorem PEnv.Sim.bits {σ τ : PEnv} (h : σ.Sim τ) : σ.bits = τ.bits := by rw [h.withTy]; rfl
theorem PEnv.Sim.flex {σ τ : PEnv} (h : σ.Sim τ) : σ.flex = τ.flex := by rw [h.withTy]; rfl
theorem PEnv.Sim.ntag {σ τ : PEnv} (h : σ.Sim τ) : σ.ntag = τ.ntag := by rw [h.withTy]; rfl
theorem PEnv.Sim.here {σ τ : PEnv} (h : σ.Sim τ) : σ.here = τ.here := by rw [h.withTy]; rfl

theorem PEnv.Sim.symm {σ τ : PEnv} (h : σ.Sim τ) : τ.Sim σ := by
  refine ⟨h.ids.symm, ?_⟩
  rw [h.withTy]; rfl

/-- The types of a scope are those of the same scope. -/
theorem PEnv.Sim.withTy_eq {σ τ : PEnv} (h : σ.Sim τ) (ρ : PEnv) : ρ.withTy σ = ρ.withTy τ := by
  rw [h.withTy]; rfl

theorem PEnv.Sim.trans {σ τ ρ : PEnv} (h : σ.Sim τ) (h' : τ.Sim ρ) : σ.Sim ρ := by
  refine ⟨fun y => (h.ids y).trans (h'.ids y), ?_⟩
  conv => rhs; rw [h.withTy, h'.withTy]
  rfl

theorem PEnv.Sim.bind {σ τ : PEnv} (h : σ.Sim τ) (x : String) {d d' : PDen}
    (hd : d.erase = d'.erase) : (σ.bind x d).Sim (τ.bind x d') :=
  ⟨h.ids.bind x hd, by conv => rhs; rw [h.withTy]
                       rfl⟩

theorem PEnv.Sim.enter {σ τ : PEnv} (h : σ.Sim τ) : σ.enter.Sim τ.enter :=
  ⟨h.ids, by conv => rhs; rw [h.withTy]
             rfl⟩

/-- The classification of an expression without side effects does not
depend on where the objects are. -/
theorem pty_congr {dm : DataModel} {σ τ : PEnv} (h : σ.SE τ) (ht : σ.tags = τ.tags)
    (hm : σ.member? = τ.member?) (e : Ast.Expr) :
    pty dm σ e = pty dm τ e := by
  have hx : ∀ x, pty dm σ (.ident x) = pty dm τ (.ident x) := by
    intro x
    simp only [pty, ht]
    have := h x
    rcases h1 : σ.ids x with _ | (_ | _ | _ | _) <;> rcases h2 : τ.ids x with _ | (_ | _ | _ | _) <;>
      simp_all [PDen.erase]
  induction e using pty.induct (dm := dm) (σ := τ)
  all_goals first
    | exact hx _
    | (rw [pty, pty]; done)
    | (rw [pty, pty]; simp_all [ht]; done)
    | (simp_all [pty, ht]; done)

theorem iceVal_se {dm : DataModel} {σ τ : PEnv} (h : σ.SE τ) (e : Ast.Expr) :
    iceVal dm σ e = iceVal dm τ e := iceVal_congrE dm τ (fun y => congrFun h.ecs y) e

theorem szShape_se {dm : DataModel} {σ τ : PEnv} (h : σ.SE τ) (e : Ast.Expr) :
    szShape dm σ e = szShape dm τ e := by
  induction e using szShape.induct <;> simp_all [szShape, iceVal_se h]

theorem offBase_congr {σ τ : PEnv} (hs : σ.stags = τ.stags) (hd : σ.tds = τ.tds) (e : Ast.Expr) :
    offBase σ e = offBase τ e := by
  induction e using offBase.induct (σ := τ) <;> simp_all [offBase]

theorem offLv_congr {dm : DataModel} {σ τ : PEnv} (h : σ.SE τ) (ht : σ.tags = τ.tags)
    (hs : σ.stags = τ.stags) (hm : σ.member? = τ.member?) (hf : σ.flex = τ.flex) (e : Ast.Expr) :
    offLv dm σ e = offLv dm τ e := by
  induction e using offLv.induct (dm := dm) (σ := τ) <;>
    simp_all [offLv, offMem, PEnv.flexOf?, offBase_congr hs h.tds, iceVal_se h]

theorem offAddr_congr {dm : DataModel} {σ τ : PEnv} (h : σ.SE τ) (ht : σ.tags = τ.tags)
    (hs : σ.stags = τ.stags) (hm : σ.member? = τ.member?) (hf : σ.flex = τ.flex) (e : Ast.Expr) :
    offAddr dm σ e = offAddr dm τ e := by
  induction e using offAddr.induct (dm := dm) (σ := τ) <;>
    simp_all [offAddr, offLv_congr h ht hs hm hf]

/-- The integer constant expressions do not depend on where the objects
are (§6.6p6). -/
theorem iceT_congr {dm : DataModel} {σ τ : PEnv} (h : σ.SE τ) (ht : σ.tags = τ.tags)
    (hs : σ.stags = τ.stags) (hm : σ.member? = τ.member?) (hf : σ.flex = τ.flex) : iceT dm σ = iceT dm τ := by
  have hz : szScope dm σ = szScope dm τ := by
    funext e
    cases e <;> simp only [szScope, szShape_se h, pty_congr h ht hm, ht, hs, h.tds, offCast,
      offAddr_congr h ht hs hm hf]
  have hv : ∀ g, iceValS dm σ τ.tds (szScope dm τ) g = iceValS dm τ τ.tds (szScope dm τ) g := fun g =>
    funext (iceValS_congrE dm τ _ _ _ fun y => congrFun h.ecs y)
  have hc : genCtlTy dm σ = genCtlTy dm τ := by
    funext g c
    simp only [genCtlTy, szShape_se h, pty_congr h ht hm, hz, h.tds, hv]
  have hn : genOk σ = genOk τ := by
    funext as; simp only [genOk, genNames, ht, hs, h.tds]
  have hx : genIx σ = genIx τ := by
    funext ct as; simp only [genIx, hs, h.tds]
  have hg : ∀ d, genScope dm σ d = genScope dm τ d := by
    intro d
    induction d with
    | zero => funext e; simp only [genScope]
    | succ d ih =>
      funext e
      cases e <;> simp only [genScope, hz, h.tds, hc, hn, hx, ht, ih, hv]
  funext e
  simp only [iceT, hz, h.tds, hg]
  exact iceValS_congrE dm τ _ _ _ (fun y => congrFun h.ecs y) e

theorem iceT_sim {dm : DataModel} {σ τ : PEnv} (h : σ.Sim τ) : iceT dm σ = iceT dm τ :=
  iceT_congr h.ids h.tags h.stags (member_congr h.tags h.cq h.bits h.flex) h.flex

/-- A static assertion does not depend on where the objects are. -/
theorem lassertOk_sim {dm : DataModel} {σ τ : PEnv} (h : σ.Sim τ) (d : Ast.Decl) :
    lassertOk dm σ d = lassertOk dm τ d := by
  unfold lassertOk; rw [iceT_sim h]

@[simp] theorem iceT_enter (dm : DataModel) (σ : PEnv) : iceT dm σ.enter = iceT dm σ :=
  iceT_congr (.refl σ) rfl rfl (member_congr rfl rfl rfl rfl) rfl

@[simp] theorem lsizeT_enter (dm : DataModel) (σ : PEnv) : lsizeT dm σ.enter = lsizeT dm σ := by
  funext e; simp only [lsizeT, iceT_enter]

theorem lsizeT_sim {dm : DataModel} {σ τ : PEnv} (h : σ.Sim τ) : lsizeT dm σ = lsizeT dm τ := by
  funext e; simp only [lsizeT, iceT_sim h]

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
    (ms : List (String × CType × Qual)) :
    (σ.withTy τ).defineTag dm k c ms = (τ.defineTag dm k c ms).map σ.withTy := by
  unfold PEnv.defineTag
  simp only [PEnv.withTy_tags]
  by_cases h : (!implTag c && ms.all fun m => objTy τ.tags m.2.1 && !Elab.isRunMember m.1 &&
      !m.1.startsWith ".") = true
  · simp only [h, ite_true]
    cases TypeEnv.define dm τ.tags _ <;> rfl
  · simp only [h, Bool.false_eq_true, ite_false]; rfl

theorem lsizeM_withTy (dm : DataModel) {σ τ : PEnv} (he : σ.ecs = τ.ecs) (ht : σ.tds = τ.tds) :
    lsizeM dm (σ.withTy τ) = lsizeM dm τ := by
  have hz : szTypes dm (σ.withTy τ) = szTypes dm τ := by
    funext e
    unfold szTypes
    simp only [PEnv.withTy_stags, PEnv.withTy_tags, show (σ.withTy τ).tds = τ.tds from ht]
  funext e
  unfold lsizeM
  rw [hz, show (σ.withTy τ).ecs = τ.ecs from he, show (σ.withTy τ).tds = τ.tds from ht]

theorem PEnv.defAgain_withTy (dm : DataModel) (σ τ : PEnv) (k : CompositeKind) (x : String)
    (members : List Ast.StructDecl) (he : σ.ecs = τ.ecs) (ht : σ.tds = τ.tds) :
    (σ.withTy τ).defAgain dm k x members = (τ.defAgain dm k x members).map σ.withTy := by
  unfold PEnv.defAgain
  simp only [PEnv.withTy_stags, lsizeM_withTy dm he ht, show (σ.withTy τ).tds = τ.tds from ht]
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

theorem PEnv.malign_withTy (dm : DataModel) {σ τ : PEnv} (he : σ.ecs = τ.ecs) (ht : σ.tds = τ.tds) :
    (σ.withTy τ).malign dm = τ.malign dm := by
  unfold PEnv.malign
  rw [lsizeM_withTy dm he ht, show (σ.withTy τ).tds = τ.tds from ht,
    PEnv.withTy_stags, PEnv.withTy_tags]

mutual
/-- A definition in a block reads only the tags, the types, the
enumeration constants and the typedef names in scope. -/
theorem ldefine_withTy (dm : DataModel) : ∀ (σ τ : PEnv) (u : Bool) (o : Option String)
    (members : List Ast.StructDecl), σ.ecs = τ.ecs → σ.tds = τ.tds →
    ldefine dm true (σ.withTy τ) u o members = (ldefine dm true τ u o members).map σ.withTy
  | σ, τ, u, some x, members, he, ht => by
    by_cases hx : x ∈ τ.here ∨ '.' ∈ x.toList
    · simp only [ldefine, ↓reduceIte, PEnv.withTy_here, hx, Option.map_none]
    · simp only [ldefine, ↓reduceIte, PEnv.withTy_here, hx]
      rw [show ({ σ.withTy τ with ntag := (σ.withTy τ).ntag + 1, here := x :: τ.here } : PEnv).openTag x
          (if u then .union else .struct) (Elab.blockTag x (σ.withTy τ).ntag) =
          σ.withTy (({ τ with ntag := τ.ntag + 1, here := x :: τ.here } : PEnv).openTag x
          (if u then .union else .struct) (Elab.blockTag x τ.ntag)) from rfl, lfields_withTy dm σ _ _ (by exact he) (by exact ht)]
      cases lfields dm true _ members with
      | none => rfl
      | some r => exact PEnv.defCore_withTy dm σ r.1 _ _ _ r.2
  | σ, τ, u, none, members, he, ht => by
    simp only [ldefine, ↓reduceIte, PEnv.withTy_here]
    rw [show ({ σ.withTy τ with ntag := (σ.withTy τ).ntag + 1, here := Elab.anonTag :: τ.here } : PEnv).openTag
          Elab.anonTag (if u then .union else .struct) (Elab.blockTag Elab.anonTag (σ.withTy τ).ntag) =
          σ.withTy (({ τ with ntag := τ.ntag + 1, here := Elab.anonTag :: τ.here } : PEnv).openTag
          Elab.anonTag (if u then .union else .struct) (Elab.blockTag Elab.anonTag τ.ntag)) from rfl,
      lfields_withTy dm σ _ _ (by exact he) (by exact ht)]
    cases lfields dm true _ members with
    | none => rfl
    | some r => exact PEnv.defCore_withTy dm σ r.1 _ _ _ r.2

theorem lfields_withTy (dm : DataModel) : ∀ (σ τ : PEnv) (members : List Ast.StructDecl),
    σ.ecs = τ.ecs → σ.tds = τ.tds →
    lfields dm true (σ.withTy τ) members =
      (lfields dm true τ members).map fun (r : PEnv × List LMem) => (σ.withTy r.1, r.2)
  | σ, τ, [], _, _ => by simp [lfields]
  | σ, τ, .assert .. :: _, _, _ => by simp [lfields]
  | σ, τ, .field specs ds :: rest, he, ht => by
    rw [lfields_cons_eq, lfields_cons_eq]
    have hF : ∀ (o : Option Nat) (r : PEnv × Ast.StructDecl), r.1.ids = τ.ids →
        ((match lfield o (lsizeM dm (σ.withTy r.1)) (σ.withTy r.1).stags (σ.withTy r.1).tds r.2 with
          | some m => if lmemOk dm (σ.withTy r.1).tags m && (!true || m.inBlock) then
              some (σ.withTy r.1, m) else none
          | none => none).bind fun (r : PEnv × LMem) => (lfields dm true r.1 rest).map fun (r' : PEnv × List LMem) => (r'.1, r.2 :: r'.2)) =
        ((match lfield o (lsizeM dm r.1) r.1.stags r.1.tds r.2 with
          | some m => if lmemOk dm r.1.tags m && (!true || m.inBlock) then some (r.1, m) else none
          | none => none).bind fun (r : PEnv × LMem) => (lfields dm true r.1 rest).map fun (r' : PEnv × List LMem) =>
            (r'.1, r.2 :: r'.2)).map fun (r : PEnv × List LMem) => (σ.withTy r.1, r.2) := by
      rintro o ⟨σ1, d⟩ hid
      simp only at hid
      have he1 : σ.ecs = σ1.ecs := by rw [he]; unfold PEnv.ecs; rw [hid]
      have ht1 : σ.tds = σ1.tds := by rw [ht]; unfold PEnv.tds; rw [hid]
      simp only [PEnv.withTy_stags, PEnv.withTy_tags,
        lsizeM_withTy dm he1 ht1, show (σ.withTy σ1).tds = σ1.tds from ht1]
      cases lfield o (lsizeM dm σ1) σ1.stags σ1.tds d with
      | none => rfl
      | some m =>
        by_cases hc : (lmemOk dm σ1.tags m && (!true || m.inBlock)) = true
        · simp only [hc, ↓reduceIte, Option.bind_some, lfields_withTy dm σ σ1 rest he1 ht1, Option.map_map]
          rfl
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.bind_none, Option.map_none]
    simp only [lfstep, PEnv.malign_withTy dm he ht]
    rcases h1 : τ.malign dm specs with _ | ⟨o, ss⟩
    · rfl
    simp only
    rcases h2 : lsuDef ss with _ | ⟨q, u, tag, ms⟩
    · exact hF o (τ, .field ss ds) rfl
    · have := malign_size h1 h2
      simp only [ldefine_withTy dm σ τ u tag ms he ht]
      rcases hd : ldefine dm true τ u tag ms with _ | σ1
      · rfl
      · exact hF o (σ1, _) (ldefine_ids hd).1
end

theorem PEnv.defBlock_withTy (dm : DataModel) (σ τ : PEnv) (u : Bool) (x : Option String)
    (members : List Ast.StructDecl) (he : σ.ecs = τ.ecs) (ht : σ.tds = τ.tds) :
    (σ.withTy τ).defBlock dm u x members = (τ.defBlock dm u x members).map σ.withTy := by
  unfold PEnv.defBlock
  cases x with
  | some x =>
    by_cases hx : x ∈ τ.here
    · simp only [PEnv.withTy_here, hx, ↓reduceIte]
      exact PEnv.defAgain_withTy dm σ τ _ x members he ht
    · simp only [PEnv.withTy_here, hx, ↓reduceIte]
      exact ldefine_withTy dm σ τ u (some x) members he ht
  | none => exact ldefine_withTy dm σ τ u none members he ht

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
  have h2 := PEnv.defBlock_withTy dm σ σ u x members rfl rfl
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

/-- The scopes `σ.withTy ρ` and `ρ`, for a scope `ρ` with the identifiers
of `τ`, are the same where those of `σ` are the same as those of `τ`. -/
theorem PEnv.SE.withTy_ids {σ τ ρ : PEnv} (h : σ.SE τ) (hi : ρ.ids = τ.ids) : (σ.withTy ρ).Sim ρ :=
  PEnv.SE.withTy fun y => by rw [hi]; exact h y

/-- The alignment specifiers of an object ask for the same in the same
scopes. -/
theorem PEnv.Sim.oalign {dm : DataModel} {σ τ : PEnv} (h : σ.Sim τ) : σ.oalign dm = τ.oalign dm := by
  unfold PEnv.oalign
  rw [lsizeT_sim h, h.stags, h.tds, h.tags]

theorem PEnv.oalign_withTy (dm : DataModel) (σ τ : PEnv) (h : σ.SE τ) :
    (σ.withTy τ).oalign dm = τ.oalign dm := (h.withTy_ids rfl).oalign

/-- The storage of an object with alignment specifiers is the same in the same
scopes. -/
theorem PEnv.padTy_withTy (dm : DataModel) (σ τ : PEnv) (t : CType) (a : Nat) :
    (σ.withTy τ).padTy dm t a = (τ.padTy dm t a).map fun r => (σ.withTy r.1, r.2) := by
  unfold PEnv.padTy
  simp only [PEnv.withTy_tags, PEnv.withTy_ntag]
  split
  · split
    · rfl
    · split
      · split <;> rename_i hs <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] <;> rfl
      · rfl
  · rfl

theorem PEnv.padTy_ids {dm : DataModel} {σ σ1 : PEnv} {t ty : CType} {a : Nat}
    (h : σ.padTy dm t a = some (σ1, ty)) : σ1.ids = σ.ids := by
  rcases PEnv.padTy_some h with ⟨rfl, -⟩ | ⟨E, sz, al, -, rfl, -⟩ <;> rfl

theorem lalignD_withTy (dm : DataModel) (σ τ : PEnv) (d : Ast.Decl) (h : σ.SE τ) :
    lalignD dm (σ.withTy τ) d = (lalignD dm τ d).map fun r => (σ.withTy r.1, r.2) := by
  have hS := h.withTy_ids (show τ.ids = τ.ids from rfl)
  unfold lalignD
  split
  · rw [PEnv.oalign_withTy dm σ τ h, lsizeT_sim hS, hS.tds, PEnv.withTy_stags, PEnv.withTy_tags]
    split
    · split
      · split
        · rw [PEnv.padTy_withTy]
          rcases hp : τ.padTy dm _ _ with _ | ⟨σ1, ty⟩
          · rfl
          · have hS1 := h.withTy_ids (PEnv.padTy_ids hp)
            simp only [Option.map_some]
            rw [lsizeT_sim hS1, hS1.tds, PEnv.withTy_stags]
            split <;> rfl
        · rfl
      · rfl
    · rfl
  · rfl

theorem lalignD_ids {dm : DataModel} {σ σ1 : PEnv} {d d' : Ast.Decl} (h : lalignD dm σ d = some (σ1, d')) :
    σ1.ids = σ.ids := by
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, h1, -⟩ := lalignD_some h
  exact PEnv.padTy_ids h1

/-- The declaration of an object with alignment specifiers changes only the types
and the tags. -/
theorem lalignD_eq {dm : DataModel} {σ σ1 : PEnv} {d d' : Ast.Decl} (h : lalignD dm σ d = some (σ1, d')) :
    σ1 = σ.withTy σ1 := by
  have h2 := lalignD_withTy dm σ σ d (.refl σ)
  rw [PEnv.withTy_self, h] at h2
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
  exact h2.1

theorem lalignD_ret {dm : DataModel} {σ σ1 : PEnv} {d d' : Ast.Decl} (h : lalignD dm σ d = some (σ1, d')) :
    σ1.ret = σ.ret := by rw [lalignD_eq h]; rfl

theorem lalignD_call {dm : DataModel} {σ σ1 : PEnv} {d d' : Ast.Decl} (h : lalignD dm σ d = some (σ1, d')) :
    σ1.call = σ.call := by rw [lalignD_eq h]; rfl

theorem lstoreTy_sim {dm : DataModel} {σ τ : PEnv} (h : σ.Sim τ) (t : CType) (d : Ast.Decl) :
    lstoreTy dm σ t d = lstoreTy dm τ t d := by
  unfold lstoreTy
  split
  · rw [h.oalign]
    split
    · rw [h.withTy, PEnv.padTy_withTy]
      cases τ.padTy dm t _ <;> rfl
    · rfl
  · rfl

theorem ltagItem_withTy (dm : DataModel) (σ τ : PEnv) (d : Ast.Decl) (h : σ.SE τ) :
    ltagItem dm (σ.withTy τ) d = (ltagItem dm τ d).map fun r => (σ.withTy r.1, r.2) := by
  unfold ltagItem
  split
  · simp [PEnv.fwdTag_withTy]
  · rw [PEnv.defBlock_withTy _ _ _ _ _ _ h.ecs h.tds]
    rcases hd : τ.defBlock dm _ _ _ with _ | σ1
    · rfl
    · have hS := h.withTy_ids (PEnv.defBlock_ids hd)
      simp only [Option.map_some]
      split <;> simp_all
      subst_vars
      rw [lsizeT_sim hS, hS.tds, PEnv.withTy_stags]
      cases ldecl (lsizeT dm σ1) σ1.stags σ1.tds _ <;> rfl
  · rw [lalignD_withTy _ _ _ _ h]
    rcases hd : lalignD dm τ d with _ | ⟨σ1, d'⟩
    · rfl
    · have hS := h.withTy_ids (lalignD_ids hd)
      simp only [Option.map_some]
      rw [lsizeT_sim hS, hS.tds, PEnv.withTy_stags]
      cases ldecl (lsizeT dm σ1) σ1.stags σ1.tds _ <;> rfl

/-- A declaration of a tag declares no ordinary identifier (§6.2.3p1). -/
theorem ltagItem_ids {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    {o : Option (String × CType × Qual × Option Ast.Init)} (h : ltagItem dm σ d = some (σ1, o)) :
    σ1.ids = σ.ids := by
  have h2 := ltagItem_withTy dm σ σ d (.refl σ)
  rw [PEnv.withTy_self, h] at h2
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
  rw [h2.1]; rfl

/-- The type that the declaration of an object with static storage
duration defines, if any, changes only the types and the tags. -/
theorem lstatTy_eq {dm : DataModel} {σ σ1 : PEnv} {d d' : Ast.Decl}
    (h : lstatTy dm σ d = some (σ1, d')) : σ1 = σ.withTy σ1 := by
  obtain ⟨_, _, _, _, -, -, ⟨rfl, -⟩ | ⟨pre, u, o, members, -, -, hb, -⟩⟩ := lstatTy_some h
  · rfl
  · exact PEnv.defBlock_eq hb

theorem lstatDecl_ids {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    {r : String × CType × Qual × Option Ast.Init} (h : lstatDecl dm σ d = some (σ1, r)) :
    σ1.ids = σ.ids := by
  obtain ⟨d', h1, -⟩ := lstatDecl_some h
  rw [lstatTy_eq h1]; rfl

theorem PEnv.enumTag_withTy (σ τ : PEnv) (o : Option String) :
    (σ.withTy τ).enumTag o = σ.withTy (τ.enumTag o) := by
  cases o <;> rfl

theorem lstatAl_sim {dm : DataModel} {σ τ : PEnv} (h : σ.Sim τ) (d : Ast.Decl) :
    lstatAl dm σ d = lstatAl dm τ d := by
  unfold lstatAl; rw [h.oalign]

theorem lstatTy_withTy (dm : DataModel) (σ τ : PEnv) (d : Ast.Decl) (h : σ.SE τ) :
    lstatTy dm (σ.withTy τ) d = (lstatTy dm τ d).map fun r => (σ.withTy r.1, r.2) := by
  unfold lstatTy
  rw [PEnv.oalign_withTy dm σ τ h]
  split
  rotate_left
  · rfl
  split
  rotate_left
  · rfl
  unfold lstatSpecs
  split
  · rw [PEnv.defBlock_withTy _ _ _ _ _ _ h.ecs h.tds]
    cases τ.defBlock dm _ _ _ <;> rfl
  · rfl

theorem lstatDecl_withTy (dm : DataModel) (σ τ : PEnv) (d : Ast.Decl) (h : σ.SE τ) :
    lstatDecl dm (σ.withTy τ) d = (lstatDecl dm τ d).map fun r => (σ.withTy r.1, r.2) := by
  unfold lstatDecl
  rw [lstatTy_withTy _ _ _ _ h]
  rcases h1 : lstatTy dm τ d with _ | ⟨σ1, d'⟩
  · rfl
  · have hS := h.withTy_ids (show σ1.ids = τ.ids by rw [lstatTy_eq h1]; rfl)
    simp only [Option.map_some, PEnv.withTy_stags]
    rw [lsizeT_sim hS, hS.tds]
    cases ldecl (lsizeT dm σ1) σ1.stags σ1.tds d' <;> rfl

/-- Enumerators declare the same in the same scopes (§6.7.2.2p3). -/
theorem lenumerators_sim {dm : DataModel} :
    ∀ {σ τ : PEnv} (items : List Ast.Enumerator) (next : Int), σ.Sim τ →
    (lenumerators dm σ items next = none ∧ lenumerators dm τ items next = none) ∨
    ∃ σ1 τ1, lenumerators dm σ items next = some σ1 ∧ lenumerators dm τ items next = some τ1 ∧ σ1.Sim τ1
  | σ, τ, [], _, h => .inr ⟨σ, τ, rfl, rfl, h⟩
  | σ, τ, .mk x v :: rest, next, h => by
    simp only [lenumerators, iceT_sim h]
    split
    · split
      · exact lenumerators_sim rest _ (h.bind x rfl)
      · exact .inl ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩

theorem PEnv.Sim.enumTag {σ τ : PEnv} (h : σ.Sim τ) (o : Option String) :
    (σ.enumTag o).Sim (τ.enumTag o) := by
  refine ⟨?_, ?_⟩
  · intro y; rw [PEnv.enumTag_ids, PEnv.enumTag_ids]; exact h.ids y
  · conv => rhs; rw [h.withTy]
    cases o <;> rfl

theorem lenumDecl_sim {dm : DataModel} {σ τ : PEnv} (h : σ.Sim τ) (d : Ast.Decl) :
    (lenumDecl dm σ d = none ∧ lenumDecl dm τ d = none) ∨
    ∃ σ1 τ1, lenumDecl dm σ d = some σ1 ∧ lenumDecl dm τ d = some τ1 ∧ σ1.Sim τ1 := by
  unfold lenumDecl
  split
  · exact lenumerators_sim _ _ (h.enumTag _)
  · exact .inl ⟨rfl, rfl⟩

theorem ltdef_sim {dm : DataModel} {σ τ : PEnv} (h : σ.Sim τ) (d : Ast.Decl) :
    ltdef dm σ d = ltdef dm τ d := by
  unfold ltdef; simp only [lsizeT_sim h, h.tds, h.stags, h.tags]

theorem lextDecl_sim {dm : DataModel} {σ τ : PEnv} (h : σ.Sim τ) (d : Ast.Decl) :
    lextDecl dm σ d = lextDecl dm τ d := by
  unfold lextDecl; simp only [lsizeT_sim h, h.tds, h.stags]

/-- A declaration declares the same in the same scopes. -/
theorem scopeD_sim {dm : DataModel} {σ τ : PEnv} (h : σ.Sim τ) (d : Ast.Decl) :
    (scopeD dm σ d).Sim (scopeD dm τ d) := by
  have hw : ∀ {α : Type} (o : Option (PEnv × α)), (∀ r, o = some r → r.1.ids = τ.ids) →
      o = none ∨ ∃ r, o = some r ∧ (σ.withTy r.1).Sim r.1 := by
    intro α o ho
    rcases o with _ | r
    · exact .inl rfl
    · exact .inr ⟨r, rfl, h.ids.withTy_ids (ho r rfl)⟩
  unfold scopeD
  simp only [lsizeT_sim h, h.stags, h.tds, h.tags, h.bits, PEnv.ecsIn_congr h.ecs]
  split
  · exact h.bind _ rfl
  · have e1 : ltagItem dm σ d = (ltagItem dm τ d).map fun r => (σ.withTy r.1, r.2) := by
      rw [← ltagItem_withTy dm σ τ d h.ids, h.ty]
    have e2 : lstatDecl dm σ d = (lstatDecl dm τ d).map fun r => (σ.withTy r.1, r.2) := by
      rw [← lstatDecl_withTy dm σ τ d h.ids, h.ty]
    rw [e1]
    rcases hw (ltagItem dm τ d) (fun r hr => ltagItem_ids (o := r.2) hr) with h1 | ⟨⟨σ1, o⟩, h1, hS⟩
    · rw [h1]
      simp only [Option.map_none]
      rcases lenumDecl_sim (dm := dm) h d with ⟨h2, h3⟩ | ⟨σ2, τ2, h2, h3, hS⟩
      · rw [h2, h3]
        simp only [ltdefDecl, ltdef_sim h]
        rcases ltdef dm τ d with _ | ⟨x, t, c⟩
        · simp only [Option.map_none]
          rw [e2]
          rcases hw (lstatDecl dm τ d) (fun r hr => lstatDecl_ids (r := r.2) hr) with
            h4 | ⟨⟨σ1, x, t, c, i⟩, h4, hS⟩
          · rw [h4]
            simp only [Option.map_none, lextDecl_sim h]
            split
            · exact h.bind _ rfl
            split
            · rename_i u o members ds _ _
              rw [show σ.defBlock dm u o members = (τ.defBlock dm u o members).map σ.withTy by
                rw [← PEnv.defBlock_withTy dm σ τ u o members h.ecs h.tds, h.ty]]
              rcases h5 : τ.defBlock dm u o members with _ | σ1
              · exact h
              · exact h.ids.withTy_ids (PEnv.defBlock_ids h5)
            · exact h
          · rw [h4]
            simp only [Option.map_some, PEnv.withTy_tags, PEnv.withTy_bits,
              PEnv.ecsIn_congr hS.ecs x]
            have hS' : (σ.withTy σ1).nextStat.Sim σ1.nextStat := ⟨hS.ids, rfl⟩
            exact hS'.bind x rfl
        · exact h.bind x rfl
      · rw [h2, h3]; exact hS
    · rw [h1]
      rcases o with _ | ⟨x, t, c, i⟩
      · exact hS
      · simp only [Option.map_some, PEnv.withTy_tags, PEnv.withTy_bits, PEnv.ecsIn_congr hS.ecs x]
        exact hS.bind x rfl

theorem PEnv.Sim.adopt {σ τ σ' τ' : PEnv} (h : σ.Sim τ) (h' : σ'.Sim τ') :
    (σ.adopt σ').Sim (τ.adopt τ') := by
  refine ⟨h.ids, ?_⟩
  simp only [PEnv.adopt, PEnv.withTy, h.stags, h.here, h'.tags, h'.cq, h'.ntag, h'.bits, h'.flex]

mutual
/-- A statement declares the same types in the same scopes. -/
theorem tagsS_sim {dm : DataModel} : ∀ {σ τ : PEnv} (_ : σ.Sim τ) (s : Ast.Stmt),
    (tagsS dm σ s).Sim (tagsS dm τ s)
  | σ, τ, h, .compound items => h.adopt (tagsI_sim h.enter items)
  | σ, τ, h, .ifThen _ t | σ, τ, h, .while _ t | σ, τ, h, .doWhile t _ | σ, τ, h, .for _ _ _ t
  | σ, τ, h, .labeled _ t | σ, τ, h, .case _ t | σ, τ, h, .default t | σ, τ, h, .switch _ t => by
    simp only [tagsS]; exact tagsS_sim h t
  | σ, τ, h, .ifElse _ t e => by
    simp only [tagsS]; exact tagsS_sim (tagsS_sim h t) e
  | σ, τ, h, .forDecl d _ _ b => h.adopt (tagsS_sim (scopeD_sim h.enter d) b)
  | σ, τ, h, .expr _ | σ, τ, h, .goto _ | σ, τ, h, .continue | σ, τ, h, .break
  | σ, τ, h, .return _ => h

theorem tagsI_sim {dm : DataModel} : ∀ {σ τ : PEnv} (_ : σ.Sim τ) (items : List Ast.BlockItem),
    (tagsI dm σ items).Sim (tagsI dm τ items)
  | σ, τ, h, [] => h
  | σ, τ, h, .stmt _ s :: rest => by simp only [tagsI]; exact tagsI_sim (tagsS_sim h s) rest
  | σ, τ, h, .decl _ d :: rest => by simp only [tagsI]; exact tagsI_sim (scopeD_sim h d) rest
end

mutual
/-- A label is in a statement or not in the same scopes. -/
theorem hasL_sim {dm : DataModel} (t : Tgt) : ∀ {σ τ : PEnv} (_ : σ.Sim τ) (s : Ast.Stmt),
    hasL dm σ t s = hasL dm τ t s
  | σ, τ, h, .labeled _ b | σ, τ, h, .default b | σ, τ, h, .ifThen _ b | σ, τ, h, .while _ b
  | σ, τ, h, .doWhile b _ | σ, τ, h, .for _ _ _ b | σ, τ, h, .switch _ b => by
    simp only [hasL, hasL_sim t h b]
  | σ, τ, h, .case e b => by simp only [hasL, h.ecs, hasL_sim t h b]
  | σ, τ, h, .forDecl d _ _ b => by simp only [hasL, hasL_sim t (scopeD_sim h.enter d) b]
  | σ, τ, h, .ifElse _ a b => by simp only [hasL, hasL_sim t h a, hasL_sim t (tagsS_sim h a) b]
  | σ, τ, h, .compound items => by simp only [hasL, hasLI_sim t h.enter items]
  | σ, τ, h, .expr _ | σ, τ, h, .goto _ | σ, τ, h, .continue | σ, τ, h, .break
  | σ, τ, h, .return _ => by simp only [hasL]

theorem hasLI_sim {dm : DataModel} (t : Tgt) : ∀ {σ τ : PEnv} (_ : σ.Sim τ)
    (items : List Ast.BlockItem), hasLI dm σ t items = hasLI dm τ t items
  | _, _, _, [] => rfl
  | σ, τ, h, .stmt _ s :: rest => by
    simp only [hasLI, hasL_sim t h s, hasLI_sim t (tagsS_sim h s) rest]
  | σ, τ, h, .decl _ d :: rest => by simp only [hasLI, hasLI_sim t (scopeD_sim h d) rest]
end

/-- The identifiers after a statement, but for the types, are those
before it. -/
theorem tagsS_eq (dm : DataModel) : ∀ (σ : PEnv) (s : Ast.Stmt),
    tagsS dm σ s = σ.withTy (tagsS dm σ s)
  | σ, .compound items | σ, .forDecl d _ _ b => rfl
  | σ, .ifThen _ t | σ, .while _ t | σ, .doWhile t _ | σ, .for _ _ _ t
  | σ, .labeled _ t | σ, .case _ t | σ, .default t | σ, .switch _ t => by
    simp only [tagsS]; exact tagsS_eq dm σ t
  | σ, .ifElse _ t e => by
    simp only [tagsS]
    have h1 := tagsS_eq dm σ t
    have h2 := tagsS_eq dm (tagsS dm σ t) e
    generalize tagsS dm σ t = X at h1 h2 ⊢
    generalize tagsS dm X e = Y at h2 ⊢
    rw [h2, h1]; rfl
  | σ, .expr _ | σ, .goto _ | σ, .continue | σ, .break | σ, .return _ => rfl

theorem PEnv.defineTag_bits {dm : DataModel} {σ σ1 : PEnv} {k : CompositeKind} {c : String}
    {ms : List (String × CType × Qual)} (h : σ.defineTag dm k c ms = some σ1) : σ1.bits = σ.bits := by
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

/-! ### What a declaration of each kind declares (`scopeD`) -/

theorem scopeD_ldecl {σ : PEnv} {d : Ast.Decl} {x : String} {t : CType} {c : Qual}
    {i : Option Ast.Init} (h : ldecl (lsizeT dm σ) σ.stags σ.tds d = some (x, t, c, i)) :
    scopeD dm σ d = σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t i) c default) := by
  simp only [scopeD, h]

/-- A static assertion declares nothing (§6.7p2). -/
theorem scopeD_assert (dm : DataModel) (σ : PEnv) (e : Ast.Expr) (msg : Token) :
    scopeD dm σ (.assert e msg) = σ := by
  simp [scopeD, ldecl, ltagItem, lenumDecl, ltdefDecl, ltdef, lstatDecl, lstatTy, lextDecl]

theorem scopeD_tdef {σ : PEnv} {d : Ast.Decl} {x : String} {t : CType} {c : Qual}
    (h : ltdef dm σ d = some (x, t, c)) : scopeD dm σ d = σ.bind x (.tdef t c) := by
  obtain ⟨specs, dr, rfl, -⟩ := ltdef_some h
  simp only [scopeD, ldecl_storage, ltagItem_storage, lenumDecl, ltdefDecl, h, Option.map_some]

theorem scopeD_enum {σ σ1 : PEnv} {o : Option String} {items : List Ast.Enumerator} {c : Bool}
    (h : lenumerators dm (σ.enumTag o) items 0 = some σ1) :
    scopeD dm σ (.decl [.enum o items c] []) = σ1 := by
  simp only [scopeD, ldecl, ltagItem_enum, lenumDecl, h]

/-- Allocate the objects of the types `ts`, as a block is entered
(§6.2.4p6): the memory then and pointers to them, or `none` if they do
not fit in the address space. -/
def lalloc (E : TypeEnv) : Mem → List CType → Option (Mem × List Pointer)
  | m, [] => some (m, [])
  | m, t :: ts =>
    match sizeAlign dm E t with
    | some (sz, a) =>
      match m.alloc .object sz a false (Interp.freshBytes t sz) with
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
  | some (sz, a) => m.storeBytes p (Interp.staleBytes t sz) a
  | none => .ok m

/-- Whether an object of type `t` has no bit-field (§6.7.2.1p9, p10):
none of its structures and unions has a member the implementation
gives the bit-fields (`Elab.isRunMember`). -/
def lnoBits (E : TypeEnv) : Nat → CType → Bool
  | n + 1, .array t _ => lnoBits E n t
  | n + 1, .composite k tag =>
    match E.find? k tag with
    | some ci => ci.decl.members.all fun m => !Elab.isRunMember m.name && lnoBits E n m.ty
    | none => true
  | _, _ => true

/-- The bytes that hold the bit-fields of an object of type `t` (`lruns`). -/
def lbitRuns (E : TypeEnv) (t : CType) : List (Nat × CType × List LStep) :=
  if lnoBits E Elab.fuel t then [] else lruns dm E lfuel t 0 []

/-- Whether an automatic object of type `t` may be declared without an
initializer in the fragment: one without bit-fields, or one of the types that
an initializer list may initialize (`laggOk`), as the implementation initializes
the bytes that hold bit-fields (`lundefB`). -/
def lnewOk (E : TypeEnv) (t : CType) : Bool := lnoBits E Elab.fuel t || laggOk dm E lfuel t

/-- The memory after the declaration of the object of type `t` at `p` is
reached without an initializer (§6.2.4p6): the object is indeterminate
(`lundef`), but the bytes that hold bit-fields are zero. The value of a
bit-field is then as indeterminate as before (§6.7.9p10, §3.19.2): zero is what
the implementation gives it. A program that uses it although its behaviour is
then undefined (§6.3.2.1p2: an object whose address is not taken) is given this
value here, as the memory has no byte of which some bits only are indeterminate,
and a store to a bit-field keeps the other bits of its bytes (`bfByte`,
§6.7.2.1p11). -/
def lundefB (m : Mem) (p : Pointer) (t : CType) : Except Err Mem := do
  let m ← lift (lundef dm σ.tags m p t)
  lzeros dm σ p (lbitRuns dm σ.tags t) m

/-- Whether the declaration of an object `x` of type `t` is of the
fragment: `x` may be used in an expression, `t` is an object type of
the fragment, not an array of structures with a flexible array member
(§6.7.2.1p3, `flexArr`), and its size fits in `ptrdiff_t`. -/
def ldeclOk (x : String) (t : CType) : Bool :=
  !(reserved x || flexArr σ.flex σ.tags t) && objTy σ.tags t &&
    (sizeAlign dm σ.tags t).any fun p => decide ((p.1 : Int) ≤ dm.maxValue (pdKind dm))

/-- The initialization of the object of type `t` at `p` with the
expression `e`, in the scope of the identifier of the object (§6.2.1p7):
the value of `e`, converted as for simple assignment (§6.7.9p11,
§6.5.16.1p2; `ptrConvRun` for a pointer of another type), is stored in the object, as by an assignment expression
(`qrun`). An object with an initializer does not become indeterminate
where its declaration is reached: the initialization is performed
instead (§6.2.4p6). The initializer is a full expression (§6.8p4), so the
side effects of `e`, on the object too, come before the store (`settled`),
as in `int x = x = 3;`. -/
def linit (σ : PEnv) (m : Mem) (t : CType) (p : Pointer) (e : Ast.Expr) : Except Err Mem :=
  lstore dm σ m t (fun m => .ok (.ptr p, m, {}))
    (settled (ptrConvRun dm (σ.fpAt dm e) t (qty dm σ e) fun m => qval dm σ m e))

/-- Whether the expression `e` may initialize an object of type `t`
(§6.7.9p11, p13, §6.5.16.1p1): an integer an integer object, a pointer
that may be assigned to it (`ptrAsg`: of its type or, where one of the
two points to `void`, of another) or a null pointer constant
(§6.3.2.3p3) a pointer object, a structure or union of the type of a
structure or union object, an integer or a floating value an object of an
integer or a floating type, a pointer a `_Bool` (§6.3.1.2p1). -/
def linitOk (σ : PEnv) (t : CType) (e : Ast.Expr) : Bool :=
  match qty dm σ e with
  | some cl =>
    match t, cl.vt with
    | .int _, .int _ | .int _, .float _ => true
    | .int k, .pointer .. => k == .bool
    | .float k, .int _ | .float k, .float _ => fragFlt k
    | .pointer .., .pointer .. => ptrAsg t cl.vt false (voidNull dm σ e == some true)
    | .pointer .., .int _ => nullConst dm σ e
    | .composite .., .composite .. => cl.vt == t
    | _, _ => false
  | none => false

/-- Whether the expression `e` initializes a scalar of type `t` of the
fragment (§6.7.9p11), or a structure or union of the type `t` as a whole,
with its value (§6.7.9p13). -/
def lok (σ : PEnv) (t : CType) (e : Ast.Expr) : Bool := (scalarTy t || compTy t) && linitOk dm σ t e

/-- The value a leaf gives its scalar: a character of a string literal
(§6.7.9p14), or the value of its expression (§6.7.9p11). -/
def lval (l : LLeaf) (m : Mem) : Except Err (SV × Mem × BFoot) :=
  match l.cv with
  | some v => .ok (.int v, m, {})
  | none => qval dm σ m l.e

/-- Each leaf of `ls` stores the value of its expression in its scalar, or
its structure or union,
as by simple assignment (§6.7.9p11, §6.5.16.1p2; `lleafRun`), in order; a mark stores nothing. A leaf of a
bit-field stores as a simple assignment to the bit-field does
(`qbfStoreR`, §6.7.2.1p10, §6.3.1.3), after its value is evaluated: the value converted to its declared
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
        let m ← lstore dm σ m l.ty (lat dm σ p l.path) (lleafRun dm σ (qty dm σ l.e) l (lval dm σ l))
        lleaves σ p ls m
      | some (bit, w) =>
        match l.ty, scratchPtr σ with
        | .int k, some ps => do
          let (_, m, _) ← qbfStoreR dm ⟨0, bit, w, k⟩ ps (lat dm σ p l.path) (qnum (lleafRun dm σ (qty dm σ l.e) l (lval dm σ l))) m
          lleaves σ p ls m
        | _, _ => .ok m

/-- The initialization of the object of type `t` at `p` with the
initializer `i`. An expression initializes it as `linit` says. A list
initializes the scalars its leaves designate (`lobj`, §6.7.9p17–p20), but
for those that a later initializer for another member of a union overrides
(`lover`, §6.7.9p19),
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
in order. A side effect of one of them on the scalar that it initializes is
unsequenced with the store here (`lstore`). -/
def linitI (σ : PEnv) (m : Mem) (t : CType) (p : Pointer) : Ast.Init → Except Err Mem
  | .expr e => linit dm σ m t p e
  | .list items b =>
    match lobj dm σ.ecs σ.tags σ.bits (lok dm σ) lfuel t 0 [] (.list items b) with
    | some ls0 => do
      let ls := lover dm σ.tags ls0
      let m ← lzeros dm σ p (lruns dm σ.tags lfuel t 0 []) m
      let m ← lzeros dm σ p ((lscalars dm σ.tags (lpick ls) lfuel t 0 []).filter
        fun z => !lcovers dm σ.tags ls z.1 z.2.1) m
      lleaves dm σ p ls m
    | none => .ok m

/-- Whether the identifier `x` denotes an object of a volatile type
(§6.7.3p7). -/
def PEnv.volId (σ : PEnv) (x : String) : Bool :=
  match σ.ids x with
  | some (.obj _ c _) => c.volatile
  | _ => false

/-- The store that initializes a scalar, a structure or a union of type `t` (`lstore`,
§6.7.9p11, p13), where `vol` says whether it is volatile. An automatic object is initialized
while the program runs (§6.2.4p6), and the implementation performs the initialization of a
volatile scalar as an access to it, which §6.7.3p7 leaves to it: a store of its value, as by
assignment (`vasgn`, `vasgnP`). A structure or union that is initialized as a whole gets its
bytes, which is no access to a volatile object here, as in an assignment. -/
def lstoreI (σ : PEnv) (vol : Bool) (m : Mem) (t : CType) (r1 r2 : Mem → Except Err (SV × Mem × BFoot)) :
    Except Err Mem :=
  match vol, t with
  | true, .int k => (qstore dm σ (.int k) false r1 r2 (fun m p v => vasgn dm σ k m p v) m).map (·.2.1)
  | true, .pointer q u =>
    (qstore dm σ (.pointer q u) false r1 r2 (fun m p v => vasgnP dm σ (.pointer q u) m p v) m).map (·.2.1)
  | true, .float k => (qstore dm σ (.float k) false r1 r2 (fun m p v => vasgnP dm σ (.float k) m p v) m).map (·.2.1)
  | _, t => lstore dm σ m t r1 r2

/-- As `lzeros`, for the scalars of an object that is volatile if `vol` (§6.7.9p21,
§6.7.3p7, `lstoreI`). -/
def lzerosI (σ : PEnv) (vol : Bool) (p : Pointer) : List (Nat × CType × List LStep) → Mem → Except Err Mem
  | [], m => .ok m
  | (_, t, path) :: zs, m => do
    let m ← lstoreI dm σ vol m t (lat dm σ p path) (lzeroRun dm σ.fst t)
    lzerosI σ vol p zs m

/-- As `lleaves`, for the leaves of a volatile object, none of a bit-field (`linitVOk`):
each stores its value in one access (§6.7.3p7, `lstoreI`). -/
def lleavesV (σ : PEnv) (p : Pointer) : List LLeaf → Mem → Except Err Mem
  | [], m => .ok m
  | l :: ls, m =>
    match l.pk with
    | some _ => lleavesV σ p ls m
    | none => do
      let m ← lstoreI dm σ true m l.ty (lat dm σ p l.path) (lleafRun dm σ (qty dm σ l.e) l (lval dm σ l))
      lleavesV σ p ls m

/-- As `linitI`, for a volatile object (§6.7.9, §6.7.3p7): each scalar of it, or structure or
union, that the initializer sets is set by one store (`lstoreI`), the zeros of those that a list
leaves out too. The qualifier of an array is that of its elements (§6.7.3p9), and the members of a
volatile structure are volatile (§6.5.2.3p3). The bytes that hold bit-fields are zeroed first, as
in `linitI`, which is no access; the bit-fields, which the list leaves out (`linitVOk`), are then
set to zero by one store of each of these bytes, which are among the scalars (`lscalars`). -/
def linitV (σ : PEnv) (m : Mem) (t : CType) (p : Pointer) : Ast.Init → Except Err Mem
  | .expr e =>
    lstoreI dm σ true m t (fun m => .ok (.ptr p, m, {}))
      (settled (ptrConvRun dm (σ.fpAt dm e) t (qty dm σ e) fun m => qval dm σ m e))
  | .list items b =>
    match lobj dm σ.ecs σ.tags σ.bits (lok dm σ) lfuel t 0 [] (.list items b) with
    | some ls0 => do
      let ls := lover dm σ.tags ls0
      let m ← lzeros dm σ p (lruns dm σ.tags lfuel t 0 []) m
      let m ← lzerosI dm σ true p ((lscalars dm σ.tags (lpick ls) lfuel t 0 []).filter
        fun z => !lcovers dm σ.tags ls z.1 z.2.1) m
      lleavesV dm σ p ls m
    | none => .ok m

/-- What reaching the declaration of the object `x` of type `t` at `p`
with the initializer `i` does to it (§6.8p3, §6.2.4p6): it initializes
it, as `linitI` says, or `linitV` for a volatile object. The declaration of the object of a compound
literal (`Ast.litDecl`) does nothing: that object is initialized each
time the literal is reached, not the declaration (§6.2.4p6: "each time
the declaration or compound literal is reached"), and keeps its value
until then. -/
def linitD (σ : PEnv) (m : Mem) (x : String) (t : CType) (p : Pointer) (i : Ast.Init) :
    Except Err Mem :=
  if Elab.isLitName x then .ok m
  else if σ.volId x then linitV dm σ m t p i
  else linitI dm σ m t p i

/-- Whether the initializer `i` may initialize an object of type `t`: an
expression as `linitOk` says, or a list for an array, a structure or a
union of the fragment (`laggOk`) whose leaves (`lobj`), not marks, are at least one,
each of which may initialize its scalar (`lok`), which lies in the
object (a bit-field: the bytes that hold it), but for those overridden
(`lover`), and which initialize each
union through one member (`lpkOk`) (§6.7.9p2, p11, p16, p17, p19), and those of
structures and unions as `lwholeOk` says. A leaf of a
bit-field needs the implementation's own object (`lleaves`). -/
def linitIOk (σ : PEnv) (t : CType) : Ast.Init → Bool
  | .expr e => linitOk dm σ t e
  | .list items b =>
    laggOk dm σ.tags lfuel t && (match t with
      | .array .. | .composite .. => true
      | _ => false) &&
    match lobj dm σ.ecs σ.tags σ.bits (lok dm σ) lfuel t 0 [] (.list items b) with
    | some ls0 =>
      let ls := lover dm σ.tags ls0
      ls.any (·.pk.isNone) && lpkOk ls &&
      (ls.all fun l => (match l.bf with
        | some (bit, w) => decide (l.off + bit / 8 + bfCount bit w ≤ szOf dm σ.tags t) &&
          (scratchPtr σ).isSome
        | none => decide (l.off + szOf dm σ.tags l.ty ≤ szOf dm σ.tags t))) && lwholeOk t ls0
    | none => false

/-- Whether the implementation sets a volatile object of type `t` by the one store
`lstoreI` says: all but `long double`, which it sets by two. -/
def volSet : CType → Bool
  | .float .longDouble => false
  | _ => true

/-- Whether the initializer `i`, which may initialize an object of type `t` (`linitIOk`), may
initialize a volatile one of the fragment (`linitV`): no scalar that it sets, or leaves to be
zero (§6.7.9p21), is a `long double` (`volSet`), and it sets no bit-field. -/
def linitVOk (σ : PEnv) (t : CType) : Ast.Init → Bool
  | .expr _ => volSet t
  | .list items b =>
    match lobj dm σ.ecs σ.tags σ.bits (lok dm σ) lfuel t 0 [] (.list items b) with
    | some ls0 =>
      let ls := lover dm σ.tags ls0
      (ls.all fun l => l.pk.isSome || (l.bf.isNone && volSet l.ty)) &&
      ((lscalars dm σ.tags (lpick ls) lfuel t 0 []).filter
        fun z => !lcovers dm σ.tags ls z.1 z.2.1).all fun z => volSet z.2.1
    | none => false

/-- Whether the initializer `i` may initialize the automatic object `x` of
type `t` (`linitIOk`), and if it is volatile, by the stores of `linitV` (`linitVOk`). -/
def linitDOk (σ : PEnv) (x : String) (t : CType) (i : Ast.Init) : Bool :=
  linitIOk dm σ t i && (!σ.volId x || linitVOk dm σ t i)

/-- `linitIOk` for an object with static storage duration (§6.7.9p4): a leaf of a
bit-field needs no object of the implementation (`lleafS`), and may be in an
element of an array. -/
def linitSOk (σ : PEnv) (t : CType) : Ast.Init → Bool
  | .expr e => linitOk dm σ t e
  | .list items b =>
    laggOk dm σ.tags lfuel t && (match t with
      | .array .. | .composite .. => true
      | _ => false) &&
    match lobj dm σ.ecs σ.tags σ.bits (lok dm σ) lfuel t 0 [] (.list items b) with
    | some ls0 =>
      let ls := lover dm σ.tags ls0
      ls.any (·.pk.isNone) && lpkOk ls &&
      (ls.all fun l => (match l.bf with
        | some (bit, w) => decide (l.off + bit / 8 + bfCount bit w ≤ szOf dm σ.tags t)
        | none => decide (l.off + szOf dm σ.tags l.ty ≤ szOf dm σ.tags t))) && lwholeOk t ls0
    | none => false

/-- An initializer of an object with static storage duration of the
fragment of the type `t`: not an expression of structure or union type, which is
no constant expression (§6.6p7, §6.7.9p4). -/
def lstaticOk (_ : TypeEnv) (t : CType) : Ast.Init → Bool
  | .expr _ => match t with
    | .composite .. => false
    | _ => true
  | .list .. => true

/-- The identifiers `σ` in a block after a declaration of an object with
static storage duration of the fragment (`lstatDecl`): its identifier,
which has no linkage (§6.2.2p6), denotes, from just after the declarator
to the end of the block (§6.2.1p4, p7), an object of the program that
lives during its whole execution (§6.2.4p3), the one of the name
`Elab.statName` gives it, at its pointer (`PEnv.stats`), of the declared
type, which its initializer completes (§6.7.9p22) and which is complete
(§6.7p7). Its alignment specifiers ask for no less than its type needs
(`lstatAl`, `alOk`, §6.7.5p4). The initializer is of the fragment (`linitSOk`, `lstaticOk`),
with the identifier in scope in it, of the declared type (§6.2.1p7); it is
not evaluated here (§5.1.2p1). -/
def lstatItem (σ : PEnv) (d : Ast.Decl) : Option PEnv :=
  match lstatDecl dm σ d with
  | some (σ1, x, t, c, i) =>
    match σ1.stats (Elab.statName x σ1.ntag) with
    | some p =>
      if ldeclOk dm σ1 x (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) &&
          i.all (linitSOk dm (σ1.nextStat.bind x (.obj t c p)) (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i)) &&
          i.all (lstaticOk σ1.tags (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i)) &&
          alOk dm σ1.tags (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) (lstatAl dm σ d) then
        some (σ1.nextStat.bind x (.obj (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) c p))
      else none
    | none => none
  | none => none

theorem lstatItem_some {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    (h : lstatItem dm σ d = some σ1) :
    ∃ σ2 x t c i p, lstatDecl dm σ d = some (σ2, x, t, c, i) ∧
      σ2.stats (Elab.statName x σ2.ntag) = some p ∧
      ldeclOk dm σ2 x (ldim dm (σ2.ecsIn x) σ2.tags σ2.bits t i) = true ∧
      (∀ i', i = some i' → linitSOk dm (σ2.nextStat.bind x (.obj t c p)) (ldim dm (σ2.ecsIn x) σ2.tags σ2.bits t i) i' = true ∧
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
        exact ⟨σ2, x, t, c, i, p, h1, hp, hok.1.1.1, fun i' hi => by subst hi; exact ⟨hok.1.1.2, hok.1.2⟩,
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
  obtain ⟨specs, ds, _, _, h3, -⟩ := lstatTy_some h2
  exact ⟨specs, ds, h3⟩

theorem lstatItem_ret {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    (h : lstatItem dm σ d = some σ1) : σ1.ret = σ.ret := by
  obtain ⟨σ2, x, t, c, i, p, h1, -, -, -, rfl⟩ := lstatItem_some h
  obtain ⟨d', h2, -⟩ := lstatDecl_some h1
  rw [lstatTy_eq h2]; rfl

/-- A declaration with `static` first is no declaration of an object that
the block allocates (`ldecl`). -/
theorem ldecl_lstatItem {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    (h : lstatItem dm σ d = some σ1) (sz : Ast.Expr → Option Int)
    (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual)) :
    ldecl sz st td d = none := by
  obtain ⟨specs, ds, rfl⟩ := lstatItem_storage h
  exact ldecl_storage sz st td _ _ _

/-- The identifiers `σ` in a block after a declaration of an object of the
fragment with `extern` (`lextDecl`): its identifier has the linkage of the
declaration at file scope before the function (§6.2.2p4), and denotes, from just
after the declarator to the end of the block (§6.2.1p4, p7), the object that one
declares (§6.2.2p2, `PEnv.file`), whether or not the identifier is visible there.
The type is the one of that declaration (§6.7p4, §6.2.7p2, p4). No identifier of
the source has a `.` (§6.4.2.1p1, `Elab.dotted`). -/
def lextItem (σ : PEnv) (d : Ast.Decl) : Option PEnv :=
  match lextDecl dm σ d with
  | some (x, t, c) =>
    match σ.file x with
    | some (t', c', p) =>
      if t' == t && c' == c && ldeclOk dm σ x t && !Elab.dotted x then some (σ.bind x (.obj t c p)) else none
    | none => none
  | none => none

theorem lextItem_some {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl} (h : lextItem dm σ d = some σ1) :
    ∃ x t c p, lextDecl dm σ d = some (x, t, c) ∧ σ.file x = some (t, c, p) ∧
      ldeclOk dm σ x t = true ∧ Elab.dotted x = false ∧ σ1 = σ.bind x (.obj t c p) := by
  unfold lextItem at h
  split at h
  · rename_i x t c h1
    split at h
    · rename_i t' c' p h2
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
        obtain ⟨⟨⟨rfl, rfl⟩, h3⟩, h4⟩ := hok
        exact ⟨x, t', c', p, h1, h2, h3, h4, (Option.some.inj h).symm⟩
      · cases h
    · cases h
  · cases h

/-- A declaration with `extern` of the fragment has it first (§6.7.1p1). -/
theorem lextItem_storage {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl} (h : lextItem dm σ d = some σ1) :
    ∃ specs ds, d = .decl (.storage "extern" :: specs) ds := by
  obtain ⟨x, t, c, p, h1, -⟩ := lextItem_some h
  obtain ⟨specs, ds, rfl, -⟩ := lextDecl_some h1
  exact ⟨specs, ds, rfl⟩

theorem lextItem_ret {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl} (h : lextItem dm σ d = some σ1) :
    σ1.ret = σ.ret := by
  obtain ⟨x, t, c, p, -, -, -, -, rfl⟩ := lextItem_some h
  rfl

theorem ldecl_lextItem {dm : DataModel} {σ σ1 : PEnv} {d : Ast.Decl}
    (h : lextItem dm σ d = some σ1) (sz : Ast.Expr → Option Int)
    (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual)) :
    ldecl sz st td d = none := by
  obtain ⟨specs, ds, rfl⟩ := lextItem_storage h
  exact ldecl_storage sz st td _ _ _

/-- A declaration of the fragment with alignment specifiers in a block
(`lalignD`) is no typedef declaration, nor one with `static` or `extern`. -/
theorem lalignD_others {dm : DataModel} {σ : PEnv} {d : Ast.Decl} {r : PEnv × Ast.Decl}
    (h : lalignD dm σ d = some r) :
    ltdef dm σ d = none ∧ lstatItem dm σ d = none ∧ lextItem dm σ d = none := by
  refine ⟨?_, ?_, ?_⟩
  · rcases h1 : ltdef dm σ d with _ | ⟨x, t, c⟩
    · rfl
    · obtain ⟨specs, dr, rfl, -⟩ := ltdef_some h1
      rw [lalignD_storage] at h; cases h
  · rcases h1 : lstatItem dm σ d with _ | σ1
    · rfl
    · obtain ⟨specs, ds, rfl⟩ := lstatItem_storage h1
      rw [lalignD_storage] at h; cases h
  · rcases h1 : lextItem dm σ d with _ | σ1
    · rfl
    · obtain ⟨specs, ds, rfl⟩ := lextItem_storage h1
      rw [lalignD_storage] at h; cases h

/-- A declaration has one storage-class specifier (§6.7.1p2). -/
theorem lstatItem_ext {dm : DataModel} {σ : PEnv} {specs : List Ast.Spec} {ds : List Ast.InitDeclarator} :
    lstatItem dm σ (.decl (.storage "extern" :: specs) ds) = none := by
  simp [lstatItem, lstatDecl, lstatTy]

/-- The types of the objects the declarations of block items declare,
in order, completed by their initializers (`ldim`, §6.7.9p22), which
are allocated as the block is entered (§6.2.4p6), but those with static
storage duration, which the program has (`lstatDecl`, `lextDecl`, §6.2.4p3), with the identifiers
`σ`: those of the declarations of tags (`ltagItem`) and of the types
declared in the statements before them (`tagsS`) count, and the
enumeration constants and typedef names in scope at each declaration
(`lenumDecl`, `ltdefDecl`, §6.2.1p4, p7), which the sizes of its arrays
(§6.7.6.2p1) and its specifiers (§6.7.8p3) may use. For an object with alignment
specifiers it is the type of its storage (`lstoreTy`, §6.7.5p6). -/
def blockTys (σ : PEnv) : List Ast.BlockItem → List CType
  | [] => []
  | .decl _ d :: rest =>
    match ldecl (lsizeT dm σ) σ.stags σ.tds d with
    | some (x, t, c, i) => ldim dm (σ.ecsIn x) σ.tags σ.bits t i :: blockTys (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t i) c default)) rest
    | none =>
      match ltagItem dm σ d with
      | some (σ1, some (x, t, c, i)) =>
        lstoreTy dm σ (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) d :: blockTys (σ1.bind x (.obj (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) c default)) rest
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
            | none =>
              match lextDecl dm σ d with
              | some (x, t, c) => blockTys (σ.bind x (.obj t c default)) rest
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
the identifiers `σ` in scope (`hasL`): the constant of each
`case` label, converted to `k` (§6.8.4.2p5), and each `default` label;
not those in the body of a `switch` statement in `s`, which belong to
that one (§6.8.4.2p3). -/
def swLabels (k : IntKind) (σ : PEnv) : Ast.Stmt → List Tgt
  | .labeled _ b => swLabels k σ b
  | .case e b =>
    ((caseVal dm σ.ecs e).map fun w => Tgt.case k (dm.convert k w)).toList ++ swLabels k σ b
  | .default b => .dflt :: swLabels k σ b
  | .compound items => swLabelsI k σ.enter items
  | .ifThen _ b | .while _ b | .doWhile b _ | .for _ _ _ b => swLabels k σ b
  | .forDecl d _ _ b => swLabels k (scopeD dm σ.enter d) b
  | .ifElse _ a b => swLabels k σ a ++ swLabels k (tagsS dm σ a) b
  | _ => []

/-- The labels of block items that belong to the `switch` statement they
are in (`swLabels`); a declaration declares the identifiers of the items
after it (`scopeD`, §6.2.1p4). -/
def swLabelsI (k : IntKind) (σ : PEnv) : List Ast.BlockItem → List Tgt
  | [] => []
  | .stmt _ s :: rest => swLabels k σ s ++ swLabelsI k (tagsS dm σ s) rest
  | .decl _ d :: rest => swLabelsI k (scopeD dm σ d) rest
end

mutual
/-- The labels of a statement are the same in the same scopes. -/
theorem swLabels_sim (k : IntKind) : ∀ {σ τ : PEnv} (_ : σ.Sim τ) (s : Ast.Stmt),
    swLabels dm k σ s = swLabels dm k τ s
  | σ, τ, h, .labeled _ b | σ, τ, h, .default b | σ, τ, h, .ifThen _ b | σ, τ, h, .while _ b
  | σ, τ, h, .doWhile b _ | σ, τ, h, .for _ _ _ b => by
    simp only [swLabels, swLabels_sim k h b]
  | σ, τ, h, .case e b => by simp only [swLabels, h.ecs, swLabels_sim k h b]
  | σ, τ, h, .forDecl d _ _ b => by simp only [swLabels, swLabels_sim k (scopeD_sim h.enter d) b]
  | σ, τ, h, .ifElse _ a b => by
    simp only [swLabels, swLabels_sim k h a, swLabels_sim k (tagsS_sim h a) b]
  | σ, τ, h, .compound items => by simp only [swLabels, swLabelsI_sim k h.enter items]
  | σ, τ, h, .expr _ | σ, τ, h, .goto _ | σ, τ, h, .continue | σ, τ, h, .break
  | σ, τ, h, .return _ | σ, τ, h, .switch _ _ => by simp only [swLabels]

theorem swLabelsI_sim (k : IntKind) : ∀ {σ τ : PEnv} (_ : σ.Sim τ)
    (items : List Ast.BlockItem), swLabelsI dm k σ items = swLabelsI dm k τ items
  | _, _, _, [] => rfl
  | σ, τ, h, .stmt _ s :: rest => by
    simp only [swLabelsI, swLabels_sim k h s, swLabelsI_sim k (tagsS_sim h s) rest]
  | σ, τ, h, .decl _ d :: rest => by simp only [swLabelsI, swLabelsI_sim k (scopeD_sim h d) rest]
end

/-- Whether the labels of the `switch` statement with the controlling
expression `c` and the body `b`, with the identifiers `σ`, are distinct
(§6.8.4.2p3): no two of its `case` constants have the same value once
converted to the promoted type of `c`, and it has at most one `default`
label. -/
def lswOk (σ : PEnv) (c : Ast.Expr) (b : Ast.Stmt) : Bool :=
  match swKind dm σ c with
  | some k => decide (swLabels dm k σ b).Nodup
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
    match ldecl (lsizeT dm σ) σ.stags σ.tds d with
    | some (x, t, k, none) =>
      ldeclOk dm σ.enter x t && lnewOk dm σ.tags t &&
        (c.all (pcondOk dm (σ.enter.bind x (.obj t k default))) &&
        st.all (peffOk dm (σ.enter.bind x (.obj t k default))) &&
        lstmtOk (σ.enter.bind x (.obj t k default)) b)
    | some (x, t, k, some i) =>
      ldeclOk dm σ.enter x (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) &&
        linitDOk dm (σ.enter.bind x (.obj t k default)) x (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) i &&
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
(§5.1.2p1); declarations of objects with `extern` (`lextItem`); and static
assertions that hold (`lassertOk`). -/
def litemsOk (σ : PEnv) : List Ast.BlockItem → Bool
  | [] => true
  | .stmt _ s :: rest => lstmtOk σ s && litemsOk (tagsS dm σ s) rest
  | .decl _ d :: rest =>
    match ldecl (lsizeT dm σ) σ.stags σ.tds d with
    | some (x, t, c, none) =>
      ldeclOk dm σ x t && lnewOk dm σ.tags t && litemsOk (σ.bind x (.obj t c default)) rest
    | some (x, t, c, some i) =>
      ldeclOk dm σ x (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) &&
        linitDOk dm (σ.bind x (.obj t c default)) x (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) i &&
        litemsOk (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) c default)) rest
    | none =>
      match ltagItem dm σ d with
      | some (σ1, none) => litemsOk σ1 rest
      | some (σ1, some (x, t, c, none)) =>
        ldeclOk dm σ1 x t && lnewOk dm σ1.tags t &&
          litemsOk (σ1.bind x (.obj t c default)) rest
      | some (σ1, some (x, t, c, some i)) =>
        ldeclOk dm σ1 x (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t (some i)) &&
          linitDOk dm (σ1.bind x (.obj t c default)) x (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t (some i)) i &&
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
            | none =>
              match lextItem dm σ d with
              | some σ1 => litemsOk σ1 rest
              -- a static assertion that holds (§6.7.10), which declares nothing
              | none => lassertOk dm σ d && litemsOk σ rest
end

/-- The left operand of a conjunction that holds. -/
theorem band_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> simp_all

/-- The right operand of a conjunction that holds. -/
theorem band_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> simp_all

theorem litemsOk_stmt {dm : DataModel} {σ : PEnv} {l : Nat} {s : Ast.Stmt} {rest : List Ast.BlockItem} :
    litemsOk dm σ (.stmt l s :: rest) = true ↔ lstmtOk dm σ s = true ∧ litemsOk dm (tagsS dm σ s) rest = true := by
  simp [litemsOk]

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
  | retv {σ m e v m' fp} : ptrConvRun dm (σ.fpAt dm e) σ.ret (qty dm σ e) (fun m => qval dm σ m e) m = .ok (v, m', fp) →
      LExec σ m (.return (some e)) none (.jump (.ret (some (σ.ret, retConv dm σ.ret v))) m')
  | retvErr {σ m e x} : ptrConvRun dm (σ.fpAt dm e) σ.ret (qty dm σ e) (fun m => qval dm σ m e) m = .error x →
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
      hasL dm σ (.case k (dm.convert k x)) b = false → hasL dm σ .dflt b = false →
      LExec σ m (.switch c b) none (.ok .normal m1)
  | switchCase {σ m c b k x m1 r} : swKind dm σ c = some k → pcval dm σ m c = .ok (x, m1) →
      hasL dm σ (.case k (dm.convert k x)) b = true →
      LRun σ m1 b (some (.case k (dm.convert k x))) r → LExec σ m (.switch c b) none (brkN r)
  | switchDflt {σ m c b k x m1 r} : swKind dm σ c = some k → pcval dm σ m c = .ok (x, m1) →
      hasL dm σ (.case k (dm.convert k x)) b = false → hasL dm σ .dflt b = true →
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
  | ifThenL {σ m c b t r} : hasL dm σ t b = true → LRun σ m b (some t) r →
      LExec σ m (.ifThen c b) (some t) r
  | ifElseL1 {σ m c a b t r} : hasL dm σ t a = true → LRun σ m a (some t) r →
      LExec σ m (.ifElse c a b) (some t) r
  | ifElseL2 {σ m c a b t r} : hasL dm σ t a = false → LRun (tagsS dm σ a) m b (some t) r →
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
  | pass {σ st r} : (∀ l m, r = .jump (.goto l) m → hasL dm σ (.named l) st = false) →
      LCatch σ st r r
  | again {σ st l m r} : hasL dm σ (.named l) st = true → LRun σ m st (some (.named l)) r →
      LCatch σ st (.jump (.goto l) m) r

/-- The execution of block items from their beginning or from a label
in them (§6.8p3), with the identifiers `σ` and the objects `ps` of the
declarations among them: a declaration binds its identifier to the next
object for the items after it (§6.2.1p4, p7), and, where it is reached,
makes it indeterminate or initializes it (§6.2.4p6), but for the object
of a compound literal, which the literal initializes (`linitD`); a declaration of
enumeration constants (`lenumDecl`) declares them for the items after it
(§6.7.2.2p3), and a typedef declaration (`ltdef`) its typedef name
(§6.7.8p3); neither does anything where it is reached. Nor does the
declaration of an object with static storage duration (`lstatItem`),
which is initialized before the program starts, and not where its
declaration is reached (§5.1.2p1, §6.2.4p3, §6.8p3): it only makes its
identifier denote the object for the items after it. So does a declaration of an
object with `extern` (`lextItem`, §6.2.2p4). The declaration of an object with
alignment specifiers (`lalignD`, §6.7.5) does what it does without them: they
matter for where the object is, which the block has allocated (`blockTys`). -/
inductive LItems : PEnv → List Pointer → Mem → List Ast.BlockItem → Option Tgt → LRes → Prop
  | nil {σ m} : LItems σ [] m [] none (.ok .normal m)
  | next {σ ps m l s rest m' r} : LRun σ m s none (.ok .normal m') →
      LItemsRun (tagsS dm σ s) ps m' rest none r →
      LItems σ ps m (.stmt l s :: rest) none r
  | stop {σ ps m l s rest r} : LRun σ m s none r → (∀ m', r ≠ .ok .normal m') →
      LItems σ ps m (.stmt l s :: rest) none r
  | nextL {σ ps m l s rest t m' r} : hasL dm σ t s = true → LRun σ m s (some t) (.ok .normal m') →
      LItemsRun (tagsS dm σ s) ps m' rest none r → LItems σ ps m (.stmt l s :: rest) (some t) r
  | stopL {σ ps m l s rest t r} : hasL dm σ t s = true → LRun σ m s (some t) r →
      (∀ m', r ≠ .ok .normal m') → LItems σ ps m (.stmt l s :: rest) (some t) r
  | skipL {σ ps m l s rest t r} : hasL dm σ t s = false → LItemsRun (tagsS dm σ s) ps m rest (some t) r →
      LItems σ ps m (.stmt l s :: rest) (some t) r
  | decl {σ p ps m l d rest x t c m1 r} : ldecl (lsizeT dm σ) σ.stags σ.tds d = some (x, t, c, none) →
      lundefB dm (σ.bind x (.obj t c p)) m p t = .ok m1 → LItemsRun (σ.bind x (.obj t c p)) ps m1 rest none r →
      LItems σ (p :: ps) m (.decl l d :: rest) none r
  | declErr {σ p ps m l d rest x t c u} : ldecl (lsizeT dm σ) σ.stags σ.tds d = some (x, t, c, none) →
      lundefB dm (σ.bind x (.obj t c p)) m p t = .error u → LItems σ (p :: ps) m (.decl l d :: rest) none (lofErr u)
  | declI {σ p ps m l d rest x t c i m1 r} : ldecl (lsizeT dm σ) σ.stags σ.tds d = some (x, t, c, some i) →
      linitD dm (σ.bind x (.obj t c p)) m x (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) p i = .ok m1 →
      LItemsRun (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) c p)) ps m1 rest none r →
      LItems σ (p :: ps) m (.decl l d :: rest) none r
  | declIErr {σ p ps m l d rest x t c i u} : ldecl (lsizeT dm σ) σ.stags σ.tds d = some (x, t, c, some i) →
      linitD dm (σ.bind x (.obj t c p)) m x (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) p i = .error u →
      LItems σ (p :: ps) m (.decl l d :: rest) none (lofErr u)
  | declL {σ p ps m l d rest x t c i tg r} : ldecl (lsizeT dm σ) σ.stags σ.tds d = some (x, t, c, i) →
      LItemsRun (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t i) c p)) ps m rest (some tg) r →
      LItems σ (p :: ps) m (.decl l d :: rest) (some tg) r
  | fwd {σ ps m l u x rest tg r} :
      LItemsRun (σ.fwdTag (if u then .union else .struct) x) ps m rest tg r →
      LItems σ ps m (.decl l (.decl [.suRef u x] []) :: rest) tg r
  | tagDef {σ ps m l u o members ds rest tg σ1 r} :
      σ.defBlock dm u o members = some σ1 →
      LItems σ1 ps m (.decl l (.decl [.suRef u (tagOf o)] ds) :: rest) tg r →
      LItems σ ps m (.decl l (.decl [.su u o members] ds) :: rest) tg r
  | alignD {σ ps m l d d' rest tg σ1 r} : lalignD dm σ d = some (σ1, d') →
      LItems σ1 ps m (.decl l d' :: rest) tg r → LItems σ ps m (.decl l d :: rest) tg r
  | enumD {σ ps m l o items c rest tg σ1 r} : lenumerators dm (σ.enumTag o) items 0 = some σ1 →
      LItemsRun σ1 ps m rest tg r →
      LItems σ ps m (.decl l (.decl [.enum o items c] []) :: rest) tg r
  | tdefD {σ ps m l d rest tg x t c r} : ltdef dm σ d = some (x, t, c) →
      LItemsRun (σ.bind x (.tdef t c)) ps m rest tg r →
      LItems σ ps m (.decl l d :: rest) tg r
  | statD {σ ps m l d rest tg σ1 r} : lstatItem dm σ d = some σ1 →
      LItemsRun σ1 ps m rest tg r →
      LItems σ ps m (.decl l d :: rest) tg r
  | extD {σ ps m l d rest tg σ1 r} : lextItem dm σ d = some σ1 →
      LItemsRun σ1 ps m rest tg r →
      LItems σ ps m (.decl l d :: rest) tg r
  | assertD {σ ps m l e msg rest tg r} : LItemsRun σ ps m rest tg r →
      LItems σ ps m (.decl l (.assert e msg) :: rest) tg r

/-- `LRun` for block items. -/
inductive LItemsRun : PEnv → List Pointer → Mem → List Ast.BlockItem → Option Tgt → LRes → Prop
  | run {σ ps m items t r0 r} : LItems σ ps m items t r0 → LCatchI σ ps items r0 r → LItemsRun σ ps m items t r

/-- `LCatch` for block items. -/
inductive LCatchI : PEnv → List Pointer → List Ast.BlockItem → LRes → LRes → Prop
  | pass {σ ps items r} : (∀ l m, r = .jump (.goto l) m → hasLI dm σ (.named l) items = false) →
      LCatchI σ ps items r r
  | again {σ ps items l m r} : hasLI dm σ (.named l) items = true →
      LItemsRun σ ps m items (some (.named l)) r → LCatchI σ ps items (.jump (.goto l) m) r
end

end safecc.Front.Sem
