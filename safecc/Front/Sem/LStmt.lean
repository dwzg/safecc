-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.PStmt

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

/-- The value of the constant expression of a `case` label of the
fragment: an integer or character constant of its type (§6.4.4.1p5,
§6.4.4.4p10). -/
def caseVal : Ast.Expr → Option Int
  | .const (.int v k) | .const (.char v k) => if dm.inRange k v then some v else none
  | _ => none

/-- Whether `case e:` is the label `t`: its constant, converted to the
promoted type of the controlling expression, is the value (§6.8.4.2p5). -/
def hitCase (e : Ast.Expr) : Tgt → Bool
  | .case k v => (caseVal dm e).any fun w => dm.convert k w == v
  | _ => false

mutual
/-- Whether the label `t` is in `s`; a `case` or `default` label, outside
the body of a `switch` in `s` (§6.8.4.2p3). -/
def hasL (t : Tgt) : Ast.Stmt → Bool
  | .labeled l b => t == .named l || hasL t b
  | .case e b => hitCase dm e t || hasL t b
  | .default b => t == .dflt || hasL t b
  | .compound items => hasLI t items
  | .ifThen _ b | .while _ b | .doWhile b _ | .for _ _ _ b | .forDecl _ _ _ b => hasL t b
  | .ifElse _ a b => hasL t a || hasL t b
  | .switch _ b => match t with
    | .named _ => hasL t b
    | _ => false
  | _ => false

/-- Whether the label `t` is in the block items. -/
def hasLI (t : Tgt) : List Ast.BlockItem → Bool
  | [] => false
  | .stmt _ s :: rest => hasL t s || hasLI t rest
  | .decl .. :: rest => hasLI t rest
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
is a pointer type; a structure or union of the return type unchanged.
So the result is always a value of a scalar return type. -/
def retConv (rt : CType) (v : SV) : SV :=
  match rt with
  | .int k => .int (dm.convert k v.toInt)
  | .pointer .. => .ptr v.toPtr
  | _ => v

/-- Whether the expression of a `return` statement is of the fragment:
of integer type, in a function that returns an integer type, or of the
return type, a pointer, structure or union type (§6.8.6.4p1, p3,
§6.5.16.1p1). -/
def retOk (e : Ast.Expr) : Bool :=
  match qty dm σ e with
  | some cl =>
    match σ.ret, cl.vt with
    | .int _, .int _ => true
    | .pointer .., .pointer .. | .composite .., .composite .. => σ.ret == cl.vt
    | _, _ => false
  | none => false

/-- The identifiers `σ` with `x` declared as `d`, which hides a
declaration of `x` in an enclosing scope (§6.2.1p4). -/
def PEnv.bind (σ : PEnv) (x : String) (d : PDen) : PEnv :=
  { σ with ids := fun y => if y = x then some d else σ.ids y }

/-- What an identifier denotes, but where its object is. -/
def PDen.erase : PDen → PDen
  | .obj t c _ => .obj t c default
  | d => d

/-- The identifiers `σ`, but where their objects are: what the types of
expressions depend on. -/
def PEnv.erase (σ : PEnv) : PEnv := { σ with ids := fun y => (σ.ids y).map PDen.erase }

/-- The integer types and the multisets of type specifiers that name
them (§6.7.2p2). -/
def kindSpellings : List (List String × IntKind) :=
  [(["char"], .char), (["signed", "char"], .schar), (["unsigned", "char"], .uchar),
   (["short"], .short), (["signed", "short"], .short), (["short", "int"], .short),
   (["signed", "short", "int"], .short),
   (["unsigned", "short"], .ushort), (["unsigned", "short", "int"], .ushort),
   (["int"], .int), (["signed"], .int), (["signed", "int"], .int),
   (["unsigned"], .uint), (["unsigned", "int"], .uint),
   (["long"], .long), (["signed", "long"], .long), (["long", "int"], .long),
   (["signed", "long", "int"], .long),
   (["unsigned", "long"], .ulong), (["unsigned", "long", "int"], .ulong),
   (["long", "long"], .llong), (["signed", "long", "long"], .llong),
   (["long", "long", "int"], .llong), (["signed", "long", "long", "int"], .llong),
   (["unsigned", "long", "long"], .ullong), (["unsigned", "long", "long", "int"], .ullong),
   (["_Bool"], .bool)]

/-- The integer type the type specifiers `ks` name, in any order
(§6.7.2p2). -/
def primKind (ks : List String) : Option IntKind :=
  (kindSpellings.find? fun w => ks.isPerm w.1).map (·.2)

/-- The type specifiers of declaration specifiers of the fragment, type
specifiers and `const`, and whether `const` is among them (§6.7.3p5); or
`none` for another specifier. -/
def primSpecs : List Ast.Spec → Option (List String × Bool)
  | [] => some ([], false)
  | .prim k :: ss => (primSpecs ss).map fun r => (k :: r.1, r.2)
  | .qual "const" :: ss => (primSpecs ss).map fun r => (r.1, true)
  | _ => none

/-- Specifiers that are all `const` qualifiers (§6.7.3). -/
def constSpecs : List Ast.Spec → Bool
  | [] => true
  | .qual "const" :: ss => constSpecs ss
  | _ => false

/-- Declaration specifiers that name a structure or union type by its
tag (§6.7.2.1, §6.7.2.3p7): one `struct tag` or `union tag`, with
`const` qualifiers before or after it (§6.7.2p2, §6.7.3). Whether it is
a union, the tag, and whether the type is `const`-qualified. -/
def suSpecs : List Ast.Spec → Option (Bool × String × Bool)
  | [] => none
  | .suRef u tag :: ss => if constSpecs ss then some (u, tag, !ss.isEmpty) else none
  | .qual "const" :: ss => (suSpecs ss).map fun r => (r.1, r.2.1, true)
  | _ => none

/-- The scalar types of the fragment: integer and pointer types
(§6.2.5p21). -/
def scalarTy : CType → Bool
  | .int _ | .pointer .. => true
  | _ => false

/-- The type of the identifier that declaration specifiers of the
fragment and the pointer declarators `ptrs` declare, and whether it is
`const`-qualified (§6.7.2p2, §6.7.3, §6.7.6.1p1): the specifiers give
a type (`lbase`), `const` or not; each pointer declarator, from the
specifiers on, makes the type a pointer to it, qualified with its
qualifiers. -/
def ptrDecl : CType × Bool → List (List String) → CType × Bool
  | tc, [] => tc
  | (t, c), q :: qs => ptrDecl (.pointer { const := c } t, q.contains "const") qs

/-- The initializer of a scalar without the braces it may be enclosed in
(§6.7.9p11): `{ i }` is `i`. -/
def unbrace : Ast.Init → Ast.Init
  | .list [.mk [] i] _ => i
  | i => i

/-- The initializer of an object of type `t` without the braces of a
scalar (`unbrace`): the braces of the initializer of an array are those
of its list (§6.7.9p16), and those of the initializer of a structure or
union those of the list of its members (§6.7.9p13, p16). -/
def unbraceAt (t : CType) (i : Ast.Init) : Ast.Init :=
  match t with
  | .array .. | .composite .. => i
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
whose size is an integer constant greater than zero, without
qualifiers, from the outside in (§6.7.6.2p1, p3, §6.7.6p3). -/
def ldirect : CType → Ast.DirectDecl → Option (String × CType)
  | t, .ident x => some (x, t)
  | t, .array d [] (some (.const (.int v _))) => if 0 < v then ldirect (.array t v) d else none
  | _, _ => none

/-- The type that declaration specifiers of the fragment give, and
whether it is `const`-qualified: an integer type (`primSpecs`,
§6.7.2p2), or the structure or union type that a tag in scope declares
(`suSpecs`, `st`, §6.7.2.3p4, p7). -/
def lbase (st : String → Option (CompositeKind × String)) (specs : List Ast.Spec) :
    Option (CType × Bool) :=
  match primSpecs specs with
  | some (ks, c) => (primKind ks).map fun k => (.int k, c)
  | none =>
    match suSpecs specs with
    | some (u, tag, c) =>
      match st tag with
      | some (k, core) => if k = (if u then .union else .struct) then some (.composite k core, c) else none
      | none => none
    | none => none

/-- A declaration of the fragment (§6.7): declaration specifiers that
name a type (`lbase`, with the tags in scope `st`), and one declarator, an identifier with
pointer declarators whose qualifiers are `const` and array declarators
(`ldirect`). Its identifier, type,
whether it is `const`-qualified, and its initializer, without the braces
the initializer of a scalar may be enclosed in (§6.7.9p11, `unbrace`). -/
def ldecl (st : String → Option (CompositeKind × String)) :
    Ast.Decl → Option (String × CType × Bool × Option Ast.Init)
  | .decl specs [⟨.mk ptrs dd, init⟩] =>
    match lbase st specs with
    | some tc0 =>
      if ptrs.all (·.all (· == "const")) then
        let tc := ptrDecl tc0 ptrs
        (ldirect tc.1 dd).map fun (x, t) => (x, t, tc.2, init.map (unbraceAt t))
      else none
    | none => none
  | _ => none

/-- The types of the objects the declarations of block items declare,
in order. -/
def blockTys (st : String → Option (CompositeKind × String)) : List Ast.BlockItem → List CType
  | [] => []
  | .decl _ d :: rest =>
    match ldecl st d with
    | some (_, t, _) => t :: blockTys st rest
    | none => blockTys st rest
  | .stmt .. :: rest => blockTys st rest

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

/-- Whether the declaration of an object `x` of type `t` is of the
fragment: `x` may be used in an expression, `t` is an object type of
the fragment, and its size fits in `ptrdiff_t`. -/
def ldeclOk (x : String) (t : CType) : Bool :=
  !reserved x && objTy σ.tags t &&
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
§6.5.16.1p2), is stored in the object, as by an assignment expression
(`qrun`). An object with an initializer does not become indeterminate
where its declaration is reached: the initialization is performed
instead (§6.2.4p6). As for an assignment, a side effect of `e` on the
object is unsequenced with the store (§6.5p2): the semantics leaves it
undefined. -/
def linit (σ : PEnv) (m : Mem) (t : CType) (p : Pointer) (e : Ast.Expr) : Except Err Mem :=
  lstore dm σ m t (fun m => .ok (.ptr p, m, {})) (fun m => qval dm σ m e)

/-- Element `i` of the array of elements of type `t` at `p`, as `p[i]`
designates it (§6.5.2.1p2, §6.5.6p8). -/
def lelem (σ : PEnv) (t : CType) (p : Pointer) (i : Nat) : Mem → Except Err (SV × Mem × BFoot) :=
  qbin (fun m => .ok (.ptr p, m, {})) (fun m => .ok (.int i, m, {}))
    fun m v1 v2 => padd dm σ m t v1.toPtr v2.toInt

/-- The zero of a scalar type: `0` or a null pointer (§6.7.9p10). -/
def lzero : CType → SV
  | .pointer .. => .ptr .null
  | _ => .int 0

/-- Elements `is` of the array of elements of type `t` at `p` get the
value zero, in order (§6.7.9p10, p21). -/
def lzeros (σ : PEnv) (t : CType) (p : Pointer) : List Nat → Mem → Except Err Mem
  | [], m => .ok m
  | i :: is, m => do
    let m ← lstore dm σ m t (lelem dm σ t p i) fun m => .ok (lzero t, m, {})
    lzeros σ t p is m

/-- Elements `i`, `i + 1`, … of the array of elements of type `t` at `p`
are initialized with the expressions `es`, in order (§6.7.9p17). -/
def linits (σ : PEnv) (t : CType) (p : Pointer) : Nat → List Ast.Expr → Mem → Except Err Mem
  | _, [], m => .ok m
  | i, e :: es, m => do
    let m ← lstore dm σ m t (lelem dm σ t p i) fun m => qval dm σ m e
    linits σ t p (i + 1) es m

/-- The member at offset `o` of the structure at `p` (§6.5.2.3p3,
§6.7.2.1p15). -/
def lmem (p : Pointer) (o : Nat) : Mem → Except Err (SV × Mem × BFoot) :=
  qmap (fun m => .ok (.ptr p, m, {})) fun _ v =>
    .ok (.ptr { v.toPtr with addr := (v.toPtr.addr + o) % 2 ^ (8 * dm.sizeofPointer) })

/-- The members `mos`, each with its offset, of the structure at `p` get
the value zero, in order (§6.7.9p10, p21). -/
def lmzeros (σ : PEnv) (p : Pointer) : List (Member × Nat) → Mem → Except Err Mem
  | [], m => .ok m
  | (mb, o) :: mos, m => do
    let m ← lstore dm σ m mb.ty (lmem dm p o) fun m => .ok (lzero mb.ty, m, {})
    lmzeros σ p mos m

/-- The first members `mos` of the structure at `p` are initialized with
the expressions `es`, in order (§6.7.9p17). -/
def lminits (σ : PEnv) (p : Pointer) : List (Member × Nat) → List Ast.Expr → Mem → Except Err Mem
  | (mb, o) :: mos, e :: es, m => do
    let m ← lstore dm σ m mb.ty (lmem dm p o) fun m => qval dm σ m e
    lminits σ p mos es m
  | _, _, m => .ok m

/-- The initialization of the object of type `t` at `p` with the
initializer `i`. An expression initializes it as `linit` says. A list
of `k` expressions initializes the first `k` elements of an array, or
the first `k` members of a structure, in
order (§6.7.9p17, p19), and the others are initialized as objects with
static storage duration, with zero (§6.7.9p10, p21); as the
implementation does, before the elements of the list. The evaluations of
the expressions of a list are indeterminately sequenced (§6.7.9p23):
they are evaluated in order. -/
def linitI (σ : PEnv) (m : Mem) (t : CType) (p : Pointer) : Ast.Init → Except Err Mem
  | .expr e => linit dm σ m t p e
  | .list items _ =>
    match t, listExprs items with
    | .array elem len, some es => do
      let m ← lzeros dm σ elem p (List.range' es.length (len - es.length)) m
      linits dm σ elem p 0 es m
    | .composite .struct tag, some es =>
      match σ.tags.find? .struct tag with
      | some ci => do
        let m ← lmzeros dm σ p ((ci.decl.members.zip ci.offsets).drop es.length) m
        lminits dm σ p (ci.decl.members.zip ci.offsets) es m
      | none => .ok m
    | _, _ => .ok m

/-- Whether the expression `e` may initialize an object of type `t`
(§6.7.9p11, p13, §6.5.16.1p1): an integer an integer object, a pointer
of the type of a pointer object, a structure or union of the type of a
structure or union object. -/
def linitOk (σ : PEnv) (t : CType) (e : Ast.Expr) : Bool :=
  match qty dm σ e with
  | some cl =>
    match t, cl.vt with
    | .int _, .int _ => true
    | .pointer .., .pointer .. => cl.vt == t
    | .composite .., .composite .. => cl.vt == t
    | _, _ => false
  | none => false

/-- Whether the initializer `i` may initialize an object of type `t`: an
expression as `linitOk` says, or a list of at least one and at most as
many expressions as an array of scalars has elements, each of which may
initialize an element, or as a structure whose members are scalars has
members, each of which may initialize its member (§6.7.9p2, p11, p17). -/
def linitIOk (σ : PEnv) (t : CType) : Ast.Init → Bool
  | .expr e => linitOk dm σ t e
  | .list items _ =>
    match t, listExprs items with
    | .array elem len, some es =>
      scalarTy elem && !es.isEmpty && decide (es.length ≤ len) && es.all (linitOk dm σ elem)
    | .composite .struct tag, some es =>
      match σ.tags.find? .struct tag with
      | some ci =>
        ci.decl.members.all (fun mb => scalarTy mb.ty && objTy σ.tags mb.ty) && !es.isEmpty &&
          decide (es.length ≤ ci.decl.members.length) &&
          (ci.decl.members.zip es).all fun (mb, e) => linitOk dm σ mb.ty e
      | none => false
    | _, _ => false

/-- A `for` statement whose first clause is a declaration, as the block
it is equivalent to: the scope of the identifiers the declaration
declares is the rest of the declaration and the whole loop, and the
declaration is reached before the first evaluation of the controlling
expression (§6.8.5.3p1). -/
def forBlock (d : Ast.Decl) (c st : Option Ast.Expr) (b : Ast.Stmt) : List Ast.BlockItem :=
  [.decl 0 d, .stmt 0 (.for none c st b)]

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
  | .ifElse c t e => pcondOk dm σ c && lstmtOk σ t && lstmtOk σ e
  | .while c b | .doWhile b c => pcondOk dm σ c && lstmtOk σ b
  | .for i c st b =>
    i.all (peffOk dm σ) && c.all (pcondOk dm σ) && st.all (peffOk dm σ) && lstmtOk σ b
  | .compound items => litemsOk σ items
  | .forDecl d c st b =>
    -- `litemsOk σ (forBlock d c st b)` (`lstmtOk_forDecl`)
    match ldecl σ.stags d with
    | some (x, t, k, none) =>
      ldeclOk dm σ x t && (c.all (pcondOk dm (σ.bind x (.obj t k default))) &&
        st.all (peffOk dm (σ.bind x (.obj t k default))) &&
        lstmtOk (σ.bind x (.obj t k default)) b)
    | some (x, t, k, some i) =>
      ldeclOk dm σ x t && linitIOk dm (σ.bind x (.obj t k default)) t i &&
        (c.all (pcondOk dm (σ.bind x (.obj t k default))) &&
          st.all (peffOk dm (σ.bind x (.obj t k default))) &&
          lstmtOk (σ.bind x (.obj t k default)) b)
    | _ => false
  | .labeled _ b | .default b => lstmtOk σ b
  | .case e b => (caseVal dm e).isSome && lstmtOk σ b
  | .switch c b => (swKind dm σ c).isSome && lstmtOk σ b

/-- Whether block items are of the fragment: statements, and
declarations of the fragment, without an initializer or with an
expression; the identifier a declaration declares is in scope after its
declarator (§6.2.1p4, p7). -/
def litemsOk (σ : PEnv) : List Ast.BlockItem → Bool
  | [] => true
  | .stmt _ s :: rest => lstmtOk σ s && litemsOk σ rest
  | .decl _ d :: rest =>
    match ldecl σ.stags d with
    | some (x, t, c, none) => ldeclOk dm σ x t && litemsOk (σ.bind x (.obj t c default)) rest
    | some (x, t, c, some i) =>
      ldeclOk dm σ x t && linitIOk dm (σ.bind x (.obj t c default)) t i &&
        litemsOk (σ.bind x (.obj t c default)) rest
    | _ => false
end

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
  expression converted to the return type of the function (§6.8.6.4p3);
- a compound statement allocates the objects its declarations declare,
  executes its block items, and ends their lifetimes (§6.2.4p6), or ends
  with `oom` if they do not fit in the address space; a `for` statement
  whose first clause is a declaration runs as the block it is equivalent
  to (`forBlock`, §6.8.5.3p1).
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
  | ifElseF {σ m c t e m1 r} : pcval dm σ m c = .ok (0, m1) → LRun σ m1 e none r →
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
  | doF {σ m b c o m' m1} : LRun σ m b none (.ok o m') → o ≠ .brk → pcval dm σ m' c = .ok (0, m1) →
      LExec σ m (.doWhile b c) none (.ok .normal m1)
  | doCondErr {σ m b c o m' x} : LRun σ m b none (.ok o m') → o ≠ .brk → pcval dm σ m' c = .error x →
      LExec σ m (.doWhile b c) none (lofErr x)
  | doNext {σ m b c o m' x m1 r} : LRun σ m b none (.ok o m') → o ≠ .brk → pcval dm σ m' c = .ok (x, m1) →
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
  | retv {σ m e v m' fp} : qval dm σ m e = .ok (v, m', fp) →
      LExec σ m (.return (some e)) none (.jump (.ret (some (σ.ret, retConv dm σ.ret v))) m')
  | retvErr {σ m e x} : qval dm σ m e = .error x → LExec σ m (.return (some e)) none (lofErr x)
  | block {σ m items m1 ps r} : lalloc dm σ.tags m (blockTys σ.stags items) = some (m1, ps) →
      LItemsRun σ ps m1 items none r → LExec σ m (.compound items) none (lkill ps r)
  | blockOom {σ m items t} : lalloc dm σ.tags m (blockTys σ.stags items) = none →
      LExec σ m (.compound items) t .oom
  | forDecl {σ m d c st b t r} :
      LExec σ m (.compound [.decl 0 d, .stmt 0 (.for none c st b)]) t r →
      LExec σ m (.forDecl d c st b) t r
  | labeled {σ m l b r} : LRun σ m b none r → LExec σ m (.labeled l b) none r
  | case {σ m e b r} : LRun σ m b none r → LExec σ m (.case e b) none r
  | default {σ m b r} : LRun σ m b none r → LExec σ m (.default b) none r
  | switchErr {σ m c b x} : pcval dm σ m c = .error x → LExec σ m (.switch c b) none (lofErr x)
  | switchNone {σ m c b k x m1} : swKind dm σ c = some k → pcval dm σ m c = .ok (x, m1) →
      hasL dm (.case k (dm.convert k x)) b = false → hasL dm .dflt b = false →
      LExec σ m (.switch c b) none (.ok .normal m1)
  | switchCase {σ m c b k x m1 r} : swKind dm σ c = some k → pcval dm σ m c = .ok (x, m1) →
      hasL dm (.case k (dm.convert k x)) b = true →
      LRun σ m1 b (some (.case k (dm.convert k x))) r → LExec σ m (.switch c b) none (brkN r)
  | switchDflt {σ m c b k x m1 r} : swKind dm σ c = some k → pcval dm σ m c = .ok (x, m1) →
      hasL dm (.case k (dm.convert k x)) b = false → hasL dm .dflt b = true →
      LRun σ m1 b (some .dflt) r → LExec σ m (.switch c b) none (brkN r)
  -- from a label
  | labeledHit {σ m l b r} : LRun σ m b none r → LExec σ m (.labeled l b) (some (.named l)) r
  | labeledL {σ m l b t r} : t ≠ .named l → LRun σ m b (some t) r →
      LExec σ m (.labeled l b) (some t) r
  | switchL {σ m c b l r} : LRun σ m b (some (.named l)) r →
      LExec σ m (.switch c b) (some (.named l)) (brkN r)
  | caseHit {σ m e b t r} : hitCase dm e t = true → LRun σ m b none r →
      LExec σ m (.case e b) (some t) r
  | caseL {σ m e b t r} : hitCase dm e t = false → LRun σ m b (some t) r →
      LExec σ m (.case e b) (some t) r
  | defaultHit {σ m b r} : LRun σ m b none r → LExec σ m (.default b) (some .dflt) r
  | defaultL {σ m b t r} : t ≠ .dflt → LRun σ m b (some t) r → LExec σ m (.default b) (some t) r
  | blockL {σ m items t m1 ps r} : lalloc dm σ.tags m (blockTys σ.stags items) = some (m1, ps) →
      LItemsRun σ ps m1 items (some t) r → LExec σ m (.compound items) (some t) (lkill ps r)
  | ifThenL {σ m c b t r} : hasL dm t b = true → LRun σ m b (some t) r →
      LExec σ m (.ifThen c b) (some t) r
  | ifElseL1 {σ m c a b t r} : hasL dm t a = true → LRun σ m a (some t) r →
      LExec σ m (.ifElse c a b) (some t) r
  | ifElseL2 {σ m c a b t r} : hasL dm t a = false → LRun σ m b (some t) r →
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
  | doLF {σ m b c t o m' m1} : LRun σ m b (some t) (.ok o m') → o ≠ .brk → pcval dm σ m' c = .ok (0, m1) →
      LExec σ m (.doWhile b c) (some t) (.ok .normal m1)
  | doLCondErr {σ m b c t o m' x} : LRun σ m b (some t) (.ok o m') → o ≠ .brk →
      pcval dm σ m' c = .error x → LExec σ m (.doWhile b c) (some t) (lofErr x)
  | doLNext {σ m b c t o m' x m1 r} : LRun σ m b (some t) (.ok o m') → o ≠ .brk →
      pcval dm σ m' c = .ok (x, m1) → x ≠ 0 → LExec σ m1 (.doWhile b c) none r →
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
  | pass {σ st r} : (∀ l m, r = .jump (.goto l) m → hasL dm (.named l) st = false) →
      LCatch σ st r r
  | again {σ st l m r} : hasL dm (.named l) st = true → LRun σ m st (some (.named l)) r →
      LCatch σ st (.jump (.goto l) m) r

/-- The execution of block items from their beginning or from a label
in them (§6.8p3), with the identifiers `σ` and the objects `ps` of the
declarations among them: a declaration binds its identifier to the next
object for the items after it (§6.2.1p4, p7), and, where it is reached,
makes it indeterminate or initializes it (§6.2.4p6). -/
inductive LItems : PEnv → List Pointer → Mem → List Ast.BlockItem → Option Tgt → LRes → Prop
  | nil {σ m} : LItems σ [] m [] none (.ok .normal m)
  | next {σ ps m l s rest m' r} : LRun σ m s none (.ok .normal m') → LItemsRun σ ps m' rest none r →
      LItems σ ps m (.stmt l s :: rest) none r
  | stop {σ ps m l s rest r} : LRun σ m s none r → (∀ m', r ≠ .ok .normal m') →
      LItems σ ps m (.stmt l s :: rest) none r
  | nextL {σ ps m l s rest t m' r} : hasL dm t s = true → LRun σ m s (some t) (.ok .normal m') →
      LItemsRun σ ps m' rest none r → LItems σ ps m (.stmt l s :: rest) (some t) r
  | stopL {σ ps m l s rest t r} : hasL dm t s = true → LRun σ m s (some t) r →
      (∀ m', r ≠ .ok .normal m') → LItems σ ps m (.stmt l s :: rest) (some t) r
  | skipL {σ ps m l s rest t r} : hasL dm t s = false → LItemsRun σ ps m rest (some t) r →
      LItems σ ps m (.stmt l s :: rest) (some t) r
  | decl {σ p ps m l d rest x t c m1 r} : ldecl σ.stags d = some (x, t, c, none) →
      lundef dm σ.tags m p t = .ok m1 → LItemsRun (σ.bind x (.obj t c p)) ps m1 rest none r →
      LItems σ (p :: ps) m (.decl l d :: rest) none r
  | declErr {σ p ps m l d rest x t c u} : ldecl σ.stags d = some (x, t, c, none) →
      lundef dm σ.tags m p t = .error u → LItems σ (p :: ps) m (.decl l d :: rest) none (.ub u)
  | declI {σ p ps m l d rest x t c i m1 r} : ldecl σ.stags d = some (x, t, c, some i) →
      linitI dm (σ.bind x (.obj t c p)) m t p i = .ok m1 →
      LItemsRun (σ.bind x (.obj t c p)) ps m1 rest none r →
      LItems σ (p :: ps) m (.decl l d :: rest) none r
  | declIErr {σ p ps m l d rest x t c i u} : ldecl σ.stags d = some (x, t, c, some i) →
      linitI dm (σ.bind x (.obj t c p)) m t p i = .error u →
      LItems σ (p :: ps) m (.decl l d :: rest) none (lofErr u)
  | declL {σ p ps m l d rest x t c i tg r} : ldecl σ.stags d = some (x, t, c, i) →
      LItemsRun (σ.bind x (.obj t c p)) ps m rest (some tg) r →
      LItems σ (p :: ps) m (.decl l d :: rest) (some tg) r

/-- `LRun` for block items. -/
inductive LItemsRun : PEnv → List Pointer → Mem → List Ast.BlockItem → Option Tgt → LRes → Prop
  | run {σ ps m items t r0 r} : LItems σ ps m items t r0 → LCatchI σ ps items r0 r → LItemsRun σ ps m items t r

/-- `LCatch` for block items. -/
inductive LCatchI : PEnv → List Pointer → List Ast.BlockItem → LRes → LRes → Prop
  | pass {σ ps items r} : (∀ l m, r = .jump (.goto l) m → hasLI dm (.named l) items = false) →
      LCatchI σ ps items r r
  | again {σ ps items l m r} : hasLI dm (.named l) items = true →
      LItemsRun σ ps m items (some (.named l)) r → LCatchI σ ps items (.jump (.goto l) m) r
end

end safecc.Front.Sem
