-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.PBase
import safecc.Front.AstEq
import safecc.Front.Split

/-!
# Initializer lists

The subobjects the initializers of a list are for (`lobj`,
§6.7.9p17–p22), with what the list leaves out (`lscalars`, §6.7.9p21), as
the initialization of an object by a declaration
(`safecc.Front.Sem.LStmt`, `linitI`) and by a compound literal
(`safecc.Front.Sem.PEff`, §6.5.2.5) both take them. Whether an expression
may initialize a subobject, and its value, are parameters here: the
expressions of the list of a compound literal are evaluated by the
semantics of the expression the literal is in (`linitF`).
-/

namespace safecc.Front.Sem

open safecc.C

variable (dm : DataModel) (σ : PEnv)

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

/-- The scalar types of the fragment: integer types, floating types
(`fragFlt`) and pointer types (§6.2.5p18, p21). -/
def scalarTy : CType → Bool
  | .int _ | .pointer .. => true
  | .float k => fragFlt k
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

/-- The store of the value `r2` gives in the object of type `t` that `r1`
designates, as by simple assignment (§6.5.16.1p2, `qrun`); the memory
after it. -/
def lstore (σ : PEnv) (m : Mem) (t : CType) (r1 r2 : Mem → Except Err (SV × Mem × BFoot)) :
    Except Err Mem :=
  (qstore dm σ t false r1 r2
    (fun m2 p v => do
      let m' ← pstore dm σ m2 t p (match t with
        | .int k => v.conv dm k
        | _ => v)
      let w ← lconv dm σ m' (some (.lv t {})) (.ptr p)
      pure (w, m')) m).map (·.2.1)

/-- The zero of a scalar type: `0`, the positive zero of a floating type,
whose encoding is 0 (§F.2), or a null pointer (§6.7.9p10). -/
def lzero : CType → SV
  | .pointer .. => .ptr .null
  | .float k => .flt k 0
  | _ => .int 0

/-- The evaluation of the zero of a scalar type (`lzero`), where `st` is the
storage of the operations: the implementation may use some for a constant of
type `long double` (`FOp.ldc`). -/
def lzeroRun (st : FpStore) (t : CType) (m : Mem) : Except Err (SV × Mem × BFoot) :=
  match t with
  | .float .longDouble => do
    let (w, m1) ← runOp dm st (.ldc 0) m
    pure (w, m1, {})
  | t => .ok (lzero t, m, {})

theorem lzeroRun_nld {st : FpStore} {t : CType} (h : t ≠ .float .longDouble) :
    lzeroRun dm st t = fun m => .ok (lzero t, m, {}) := by
  funext m
  unfold lzeroRun
  split
  · exact absurd rfl h
  · rfl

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

/-- The path to the member `f` of the structure or union type `k tag`, of
the structure and union types `E` and their bit-fields `B`, with at most
`n` types nested (§6.7.2.1p13): the member itself, where the type declares
it (`lflds`), or else an anonymous structure or union member
(`Elab.isAnonMember`) and the path in it, whose members are members of the
type that contains it. -/
def lfpath (E : TypeEnv) (B : LBits) : Nat → CompositeKind → String → String → Option (List String)
  | 0, _, _, _ => none
  | n + 1, k, tag, f =>
    match lflds E B k tag with
    | none => none
    | some fs =>
      if fs.any (·.name == f) then some [f]
      else fs.findSome? fun
        | .plain _ _ m =>
          match Elab.isAnonMember m.name, m.ty with
          | true, .composite k' tag' => (lfpath E B n k' tag' f).map (m.name :: ·)
          | _, _ => none
        | .bits .. => none

/-- The subobject of the current object, of type `t`, that a designation
designates (§6.7.9p17): `[k]` element `k` of an array, `k` an integer
constant expression that is not negative (§6.7.9p6), with the
enumeration constants `ec` in scope (`caseVal`, §6.6p6); `.m` the member `m` of a
structure or of a union (§6.7.9p7), or, if `m` is a member of an anonymous
structure or union member, that member, and `.m` in it (`lfpath`,
§6.7.2.1p13); no designator the next subobject, `idx`. With the designators after the first, which are for that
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
      match lflds E B k tag, lfpath E B Elab.fuel k tag f with
      | some fs, some (g :: path) =>
        (fs.findIdx? (·.name == g)).map (·, path.map Ast.Designator.field ++ ds)
      | _, _ => none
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

/-- Whether the leaf `x` lies in the object of type `t` at the offset `off`
(§6.7.9p19): a value, in the bytes of it, those that hold the bits of a
bit-field (§6.7.2.1p11); a mark, of a union in it, or of the object. -/
def linside (E : TypeEnv) (off : Nat) (t : CType) (x : LLeaf) : Bool :=
  match x.pk, x.bf with
  | some _, _ => decide (off ≤ x.off) && decide (x.off < off + szOf dm E t) ||
      decide (x.off = off) && decide (x.ty = t)
  | none, some (bit, w) =>
    decide (off ≤ x.off + bit / 8) &&
      decide (x.off + bit / 8 + (bit % 8 + w + 7) / 8 ≤ off + szOf dm E t)
  | none, none => decide (off ≤ x.off) && decide (x.off + szOf dm E x.ty ≤ off + szOf dm E t)

/-- The leaves `acc` before the leaf `l`, and it: a mark that a union is
initialized through another member than before overrides what was listed
for the union (§6.7.9p19), so that the leaves in it are none any more. -/
def lover1 (E : TypeEnv) (acc : List LLeaf) (l : LLeaf) : List LLeaf :=
  match l.pk with
  | some j =>
    if acc.any fun x => x.pk.any (· != j) && decide (x.off = l.off) && decide (x.ty = l.ty) then
      acc.filter (fun x => !linside dm E l.off l.ty x) ++ [l]
    else acc ++ [l]
  | none => acc ++ [l]

/-- The leaves of an initializer list that initialize the object
(§6.7.9p19): of those listed, `ls`, in order, an initializer for another
member of a union than an earlier one overrides all that was listed for
the union before (`lover1`), and the rest of the new member is initialized
implicitly (§6.7.9p21). The expressions of the initializers overridden are
not evaluated, as the standard allows (§6.7.9p19, footnote 151). -/
def lover (E : TypeEnv) (ls : List LLeaf) : List LLeaf := ls.foldl (lover1 dm E) []

theorem lover1_sub {dm : DataModel} {E : TypeEnv} {acc : List LLeaf} {l x : LLeaf} (h : x ∈ lover1 dm E acc l) :
    x ∈ acc ∨ x = l := by
  unfold lover1 at h
  split at h
  · split at h
    · rcases List.mem_append.1 h with h | h
      · exact .inl (List.mem_filter.1 h).1
      · exact .inr (List.mem_singleton.1 h)
    · simpa using h
  · simpa using h

/-- The leaves that are not overridden are leaves of the list. -/
theorem lover_sub {dm : DataModel} {E : TypeEnv} {ls : List LLeaf} {x : LLeaf} (h : x ∈ lover dm E ls) : x ∈ ls := by
  have key : ∀ (ls acc : List LLeaf), x ∈ ls.foldl (lover1 dm E) acc → x ∈ acc ∨ x ∈ ls := by
    intro ls
    induction ls with
    | nil => intro acc h; exact .inl h
    | cons l ls ih =>
      intro acc h
      rcases ih _ h with h | h
      · rcases lover1_sub h with h | rfl
        · exact .inl h
        · exact .inr (List.mem_cons_self ..)
      · exact .inr (List.mem_cons_of_mem _ h)
  exact (key ls [] h).resolve_left (by simp)

/-- The member through which the leaves `ls` initialize the union of type
`t` at the offset `off`: that of its mark, or the first (§6.7.9p17). -/
def lpick (ls : List LLeaf) (off : Nat) (t : CType) : Nat :=
  ((ls.filter fun l => decide (l.off = off) && decide (l.ty = t)).findSome? (·.pk)).getD 0

/-- Whether the marks of `ls` initialize each union through one member, as
those of the leaves that `lover` leaves do (§6.7.9p19). -/
def lpkOk (ls : List LLeaf) : Bool :=
  ls.all fun l => ls.all fun l' =>
    !(l.pk.isSome && l'.pk.isSome && decide (l.off = l'.off) && decide (l.ty = l'.ty)) ||
      decide (l.pk = l'.pk)

/-- Whether an initializer list for an object of type `t` is of the
fragment as far as the type goes: its scalars are those of `scalarTy`, its arrays have a length greater than zero that is a
value of `ptrdiff_t`, and its structures and unions are complete and
have members (§6.7.2.1p8), those of a union with distinct names, each at
an offset of its layout (§6.7.2.1p16). The members of the core type that
hold bit-fields are arrays of `unsigned char` (`lflds`). -/
def laggOk (E : TypeEnv) : Nat → CType → Bool
  | 0, _ => false
  | _ + 1, .int _ => true
  | _ + 1, .float k => fragFlt k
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

/-- Each scalar of `zs` gets the value zero, in order (§6.7.9p10, p21). -/
def lzeros (σ : PEnv) (p : Pointer) : List (Nat × CType × List LStep) → Mem → Except Err Mem
  | [], m => .ok m
  | (_, t, path) :: zs, m => do
    let m ← lstore dm σ m t (lat dm σ p path) (lzeroRun dm σ.fst t)
    lzeros σ p zs m

/-- How deep an initializer may nest: a limit of the implementation
(§5.2.4.1). -/
def lfuel : Nat := 100000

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

/-! ### The initialization by the expressions of a list

The expressions of the initializer list of a compound literal are
subexpressions of the expression the literal is in. What the semantics
knows of each, its classification and its value, is given here as a
function: `Q` and `V`. For a declaration they are `qty` and `qval`
(`linitI`, `linitIOk`). -/

/-- What the table `tab` has for the expression `e`, or `d` if it has
nothing. -/
def tabE {α : Type} (d : α) : List (Ast.Expr × α) → Ast.Expr → α
  | [], _ => d
  | (x, a) :: tab, e => if Ast.eqE x e then a else tabE d tab e

/-- Whether the expression `e`, of the classification `Q e`, may
initialize an object of type `t` (§6.7.9p11, p13, §6.5.16.1p1), as
`linitOk` says. -/
def linitOkQ (Q : Ast.Expr → Option Cl) (t : CType) (e : Ast.Expr) : Bool :=
  match Q e with
  | some cl =>
    match t, cl.vt with
    | .int _, .int _ | .int _, .float _ => true
    | .float k, .int _ | .float k, .float _ => fragFlt k
    | .pointer .., .pointer .. => ptrAsg t cl.vt false (voidNull dm σ e == some true)
    | .pointer .., .int _ => nullConst dm σ e
    | .composite .., .composite .. => cl.vt == t
    | _, _ => false
  | none => false

/-- Whether the expression `e` initializes a scalar of type `t` of the
fragment, or a structure or union of the type `t` as a whole, as `lok`
says. -/
def lokQ (Q : Ast.Expr → Option Cl) (t : CType) (e : Ast.Expr) : Bool :=
  (scalarTy t || compTy t) && linitOkQ dm σ Q t e

/-- Whether the initializer `i`, whose expressions have the
classifications `Q`, may initialize an object of type `t`, as `linitIOk`
says. -/
def linitIOkQ (Q : Ast.Expr → Option Cl) (t : CType) : Ast.Init → Bool
  | .expr e => linitOkQ dm σ Q t e && aggFree σ (Q e)
  | .list items b =>
    laggOk dm σ.tags lfuel t && (match t with
      | .array .. | .composite .. => true
      | _ => false) &&
    match lobj dm σ.ecs σ.tags σ.bits (lokQ dm σ Q) lfuel t 0 [] (.list items b) with
    | some ls0 =>
      let ls := lover dm σ.tags ls0
      ls.any (·.pk.isNone) && lpkOk ls &&
      (ls.all fun l => (match l.bf with
        | some (bit, w) => decide (l.off + bit / 8 + bfCount bit w ≤ szOf dm σ.tags t) &&
          (scratchPtr σ).isSome && lmemPath l.path
        | none => decide (l.off + szOf dm σ.tags l.ty ≤ szOf dm σ.tags t))) && lwholeOk t ls0 &&
      ls0.all fun l => l.pk.isSome || aggFree σ (Q l.e)
    | none => false

/-- The store `lstore` makes, with its accesses but the store itself
among those that are pending: the initialization of the object of a
compound literal comes before the value computation of the literal,
which designates the initialized object (§6.5.2.5p4). -/
def lstoreF (m : Mem) (t : CType) (r1 r2 : Mem → Except Err (SV × Mem × BFoot)) :
    Except Err (Mem × BFoot) :=
  (qstore dm σ t false r1 r2
    (fun m2 p v => do
      let m' ← pstore dm σ m2 t p (match t with
        | .int k => v.conv dm k
        | _ => v)
      let w ← lconv dm σ m' (some (.lv t {})) (.ptr p)
      pure (w, m')) m).map fun r => (r.2.1, { r.2.2 with pend := r.2.2.pend.drop 1 })

/-- The value a leaf gives its scalar, as `lval`, where `V` gives the
values of the expressions. -/
def lvalV (V : Ast.Expr → Mem → Except Err (SV × Mem × BFoot)) (l : LLeaf) (m : Mem) :
    Except Err (SV × Mem × BFoot) :=
  match l.cv with
  | some v => .ok (.int v, m, {})
  | none => V l.e m

/-- The value of the leaf `l`, whose expression has the classification `c`
and is evaluated by `r`, converted as if by assignment to the type of its
scalar (§6.7.9p11, §6.5.16.1p2, `ptrConvRun`); the value of a character of a
string literal has the type of the element already (§6.7.9p14). -/
def lleafRun (c : Option Cl) (l : LLeaf) (r : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) :=
  if l.cv.isSome then r else ptrConvRun dm (σ.fpAt dm l.e) l.ty c r

/-- The leaves `ls` stored in order, as `lleaves` stores them, with their
accesses together. The evaluations of the initializers of a list are
indeterminately sequenced with each other (§6.7.9p23), so they do not
clash; a side effect of one is pending for what the literal is an operand
of (§6.5p2). -/
def lleavesF (Q : Ast.Expr → Option Cl) (V : Ast.Expr → Mem → Except Err (SV × Mem × BFoot))
    (p : Pointer) : List LLeaf → Mem → Except Err (Mem × BFoot)
  | [], m => .ok (m, {})
  | l :: ls, m =>
    match l.pk with
    | some _ => lleavesF Q V p ls m
    | none =>
      match l.bf with
      | none => do
        let (m, f) ← lstoreF dm σ m l.ty (lat dm σ p l.path)
          (lleafRun dm σ (Q l.e) l (lvalV V l))
        let (m, g) ← lleavesF Q V p ls m
        pure (m, f.union g)
      | some (bit, w) =>
        match l.ty, scratchPtr σ with
        | .int k, some ps => do
          let (_, m, f) ← qbfStore dm ⟨0, bit, w, k⟩ ps (lat dm σ p l.path) (qnum (lleafRun dm σ (Q l.e) l (lvalV V l))) m
          let (m, g) ← lleavesF Q V p ls m
          pure (m, { f with pend := f.pend.drop 1 }.union g)
        | _, _ => .ok (m, {})

/-- The initialization of the object of type `t` at `p` of a compound
literal by the initializer `i` (§6.5.2.5p4, p5, §6.7.9), as `linitI`
initializes the object of a declaration, with its accesses. A list
modifies the whole object (§6.7.9p19, p21): the scalars it leaves out
too. The expressions of the list are no full expressions (§6.8p4), so an
access of one of them is unsequenced with the evaluations the literal is
unsequenced with (§6.5p2). -/
def linitF (Q : Ast.Expr → Option Cl) (V : Ast.Expr → Mem → Except Err (SV × Mem × BFoot))
    (m : Mem) (t : CType) (p : Pointer) : Ast.Init → Except Err (Mem × BFoot)
  | .expr e => lstoreF dm σ m t (fun m => .ok (.ptr p, m, {})) (ptrConvRun dm (σ.fpAt dm e) t (Q e) (V e))
  | .list items b =>
    match lobj dm σ.ecs σ.tags σ.bits (lokQ dm σ Q) lfuel t 0 [] (.list items b) with
    | some ls0 => do
      let ls := lover dm σ.tags ls0
      let m ← lzeros dm σ p (lruns dm σ.tags lfuel t 0 []) m
      let m ← lzeros dm σ p ((lscalars dm σ.tags (lpick ls) lfuel t 0 []).filter
        fun z => !lcovers dm σ.tags ls z.1 z.2.1) m
      let (m, f) ← lleavesF dm σ Q V p ls m
      pure (m, { f with wr := (p, szOf dm σ.tags t) :: f.wr })
    | none => .ok (m, {})

/-- `linitIOkQ` depends on the identifiers in scope only through the
enumeration constants, the types and whether the implementation's object
is in scope. -/
theorem linitIOkQ_congr {dm : DataModel} {σ σ' : PEnv} (he : σ'.ecs = σ.ecs) (ht : σ'.tags = σ.tags)
    (hb : σ'.bits = σ.bits) (hq : σ'.cq = σ.cq) (hs : (scratchPtr σ').isSome = (scratchPtr σ).isSome)
    (hn : ∀ e, nullConst dm σ' e = nullConst dm σ e)
    (hv : ∀ e, voidNull dm σ' e = voidNull dm σ e) (Q : Ast.Expr → Option Cl) (t : CType)
    (i : Ast.Init) : linitIOkQ dm σ' Q t i = linitIOkQ dm σ Q t i := by
  have h1 : linitOkQ dm σ' Q = linitOkQ dm σ Q := by
    funext t e; simp only [linitOkQ, hn, hv]
  have h2 : lokQ dm σ' Q = lokQ dm σ Q := by
    funext t e; simp only [lokQ, h1]
  cases i with
  | expr e => simp only [linitIOkQ, h1, aggFree_congr ht hq]
  | list items b => simp only [linitIOkQ, he, ht, hb, hs, h2, aggFree_congr ht hq]

end safecc.Front.Sem
