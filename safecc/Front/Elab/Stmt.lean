-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Elab.Expr

/-!
# Elaboration of initializers, declarations, statements and programs

* **Initializers** (C17 §6.7.9). An initializer is read as a list of
  leaves: a subobject, by its offset and its lvalue, with the value it
  gets (`initObject`, with designators, §6.7.9p17, and elided braces,
  §6.7.9p20). For an object with static storage duration the values are
  constants (§6.7.9p4) and become `InitItem`s; for an automatic object
  they become assignments at the declaration, after assignments of zero
  to the scalars the initializer does not name (§6.7.9p19, p21). A later
  leaf for the same subobject overrides an earlier one (§6.7.9p19), and
  an initializer for another member of a union all that was listed for
  the union (`resolveUnions`).
* **Declarations** (§6.7). An object of a block gets a core name of its
  own (`localName`) and is declared at the head of the core block, which
  is where its lifetime starts (§6.2.4p6); a declaration without an
  initializer becomes `uninit`, which makes the value indeterminate each
  time it is reached (§6.8p3). An object of a block with `static` is an
  object of the program under another name.
* **Statements** (§6.8) map to the core statements one to one; the
  clauses of `for` are a block (§6.8.5p5). The constraints on `case`,
  `default`, `break`, `continue`, `goto` and `return` are checked.
* **Programs** (§6.9). Declarations of the same object or function have
  to give it the same type (§6.2.7p2 leaves other cases undefined);
  tentative definitions (§6.9.2p2) become zero-initialised objects. There
  is one translation unit: an object or function that is used has to be
  defined in it, and `main` is `int main(void)` (§5.1.2.2.1).

Not supported yet: block-scope `extern` declarations of objects, and what
`safecc.Front.Elab.Expr` lists.
-/

namespace safecc.Front.Elab

open safecc.C

/-- A leaf of an initializer: the subobject at byte offset `off` of the
object, designated by the core lvalue `lv`, of type `ty`, gets the value
of `val` (already converted to `ty`). A leaf with `pick` is a mark, not a
value: the union at `off` of type `ty` is initialized through its member
number `pick` from here on (§6.7.9p17). -/
structure Leaf where
  off : Nat
  ty : CType
  lv : Expr
  val : Expr
  pick : Option Nat := none

/-- A statement list as one statement. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (seqs ss)

/-- The string literal an initializer expression is, if it is one,
perhaps in parentheses (§6.7.9p14). -/
def asString : Ast.Expr → Option (IntKind × List Nat)
  | .string (.str k vs) => some (k, vs)
  | .paren e => asString e
  | _ => none

/-- Whether a string literal with elements of kind `k` may initialize an
array with elements of kind `e` (§6.7.9p14–p15). -/
def stringFits (dm : DataModel) (k e : IntKind) : Bool :=
  if k == .char then e == .char || e == .schar || e == .uchar
  else dm.sizeOf k == dm.sizeOf e && dm.isSigned k == dm.isSigned e && e != .bool

/-- Element `i` of the array `lv` with elements of type `elem`. -/
def elemLv (dm : DataModel) (elem : CType) (lv : Expr) (i : Nat) : Expr :=
  .deref (.ptrAdd elem (.decay lv) (.intConst (ptrdiffKind dm) i))

/-- The number of subobjects an aggregate or union type has for an
initializer list: the elements, the members, or the first member of a
union (§6.7.9p17). -/
def subCount (t : CType) : E Nat := do
  match t with
  | .array _ n => return n
  | .composite k tag =>
    match (← get).tenv.find? k tag with
    | some ci => return if k == .union then 1 else ci.decl.members.length
    | none => err s!"an initializer for the incomplete type {t}"
  | _ => return 0

/-- Subobject `i` of the aggregate at `off`: its offset, type and lvalue. -/
def subObject (t : CType) (off : Nat) (lv : Expr) (i : Nat) : E (Nat × CType × Expr) := do
  let s ← get
  match t with
  | .array elem _ => return (off + i * (← sizeOf elem), elem, elemLv s.dm elem lv i)
  | .composite k tag =>
    match s.tenv.find? k tag with
    | some ci =>
      match ci.decl.members[i]?, ci.offsets[i]? with
      | some m, some o => return (off + o, m.ty, .member lv k tag m.name)
      | _, _ => err "elaboration: no such member"
    | none => err s!"an initializer for the incomplete type {t}"
  | _ => err "elaboration: not an aggregate"

/-- The leaves of a string literal that initializes an array of `n`
elements of kind `e` (`n` is 0 for an array of unknown size): one for each
character, and the terminating zero if there is room (§6.7.9p14). Returns
the number of elements with them. -/
def stringLeaves (e : IntKind) (n : Nat) (off : Nat) (lv : Expr) (vs : List Nat) :
    E (List Leaf × Nat) := do
  let dm := (← get).dm
  if n != 0 && vs.length > n then err "a string literal longer than the array it initializes (C17 6.7.9p2)"
  let size := dm.sizeOf e
  let all := if n == 0 || vs.length < n then vs ++ [0] else vs
  let leaves := (List.range all.length).zip all |>.map fun (i, v) =>
    { off := off + i * size, ty := .int e, lv := elemLv dm (.int e) lv i,
      val := .intConst e (dm.convert e v) : Leaf }
  return (leaves, all.length)

mutual
/-- The leaves of the initializer `i` for the object of type `t` at
`off`. For an array of unknown size, also its number of elements. -/
def initObject : Nat → CType → Nat → Expr → Ast.Init → E (List Leaf × Nat)
  | 0, _, _, _, _ => err "elaboration: out of fuel"
  | n + 1, t, off, lv, i => do
    match t, i with
    | .array (.int e) len, .expr x =>
      match asString x with
      | some (k, vs) =>
        if !stringFits (← get).dm k e then err "a string literal of the wrong kind for the array"
        stringLeaves e len off lv vs
      | none => err "an array is initialized with an expression (C17 6.7.9p16)"
    | .array (.int e) len, .list [.mk [] (.expr x)] _ =>
      -- a string literal in braces (§6.7.9p14), or a list of one element
      match asString x with
      | some (k, vs) =>
        if stringFits (← get).dm k e then stringLeaves e len off lv vs
        else err "a string literal of the wrong kind for the array"
      | none =>
        let (ls, _, used) ← initList n t off lv [.mk [] (.expr x)] true true
        return (ls, used)
    | .array .., .expr _ => err "an array is initialized with an expression (C17 6.7.9p16)"
    | .composite .., .expr x =>
      let v ← rval (← elabExpr n x)
      return ([{ off := off, ty := t, lv := lv, val := ← convertTo t v "initialization" }], 0)
    | .array .., .list items _ | .composite .., .list items _ =>
      let (ls, rest, used) ← initList n t off lv items true true
      if !rest.isEmpty then err "too many initializers (C17 6.7.9p2)"
      return (ls, used)
    | _, .expr x =>
      let v ← rval (← elabExpr n x)
      return ([{ off := off, ty := t, lv := lv, val := ← convertTo t v "initialization" }], 0)
    | _, .list [.mk [] i'] _ => initObject n t off lv i'   -- a scalar in braces (§6.7.9p11)
    | _, .list .. => err "a scalar is initialized with a list of several initializers (C17 6.7.9p11)"

/-- The leaves of the initializers `items` for the subobjects of the
aggregate or union of type `t` at `off`, from subobject 0 on
(§6.7.9p17–p22). `braced` says that the list has its own braces: then a
designator is for this aggregate. Without, the list was started by an
initializer of an enclosing list (§6.7.9p20) and takes only as many
initializers as the aggregate has subobjects; `first` then says that a
designator of the first item is for this aggregate. Returns the
initializers left over, and the number of elements used. -/
def initList : Nat → CType → Nat → Expr → List Ast.InitItem → Bool → Bool →
    E (List Leaf × List Ast.InitItem × Nat)
  | 0, _, _, _, _, _, _ => err "elaboration: out of fuel"
  | n + 1, t, off, lv, items, braced, first => do
    let count ← subCount t
    let unbounded := isIncompleteArray t
    initItems n t off lv items braced first 0 0 count unbounded []

/-- The loop of `initList`: `idx` is the next subobject, `used` the
number of elements so far. -/
def initItems : Nat → CType → Nat → Expr → List Ast.InitItem → Bool → Bool → Nat → Nat → Nat →
    Bool → List Leaf → E (List Leaf × List Ast.InitItem × Nat)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => err "elaboration: out of fuel"
  | _, _, _, _, [], _, _, _, used, _, _, acc => return (acc, [], used)
  | n + 1, t, off, lv, .mk desig i :: rest, braced, first, idx, used, count, unbounded, acc => do
    -- a designator belongs to the innermost list with braces
    if !desig.isEmpty && !(braced || first) then return (acc, .mk desig i :: rest, used)
    let (idx, desig') ← (match desig with
      | [] => pure (idx, [])
      | .index e :: ds => do
        match t with
        | .array .. =>
          let (_, v) ← elabICE n e "an array designator"
          if v < 0 then err "a negative array designator (C17 6.7.9p6)"
          pure (v.toNat, ds)
        | _ => err "an array designator for an object that is not an array (C17 6.7.9p6)"
      | .field f :: ds => do
        match t with
        | .composite k tag =>
          match (← get).tenv.find? k tag with
          | some ci =>
            match ci.decl.members.findIdx? (·.name == f) with
            | some j => pure (j, ds)
            | none => err s!"a designator for '{f}', which is no member of {t} (C17 6.7.9p7)"
          | none => err s!"an initializer for the incomplete type {t}"
        | _ => err "a member designator for an object that is not a structure or union (C17 6.7.9p7)"
      : E (Nat × List Ast.Designator))
    -- a union takes one initializer, for its first member or a designated one
    let isUnion := match t with
      | .composite .union _ => true
      | _ => false
    let full := if isUnion then desig.isEmpty && idx ≥ 1 else !unbounded && idx ≥ count
    if full then
      if !desig.isEmpty then err "a designator for no subobject of the object (C17 6.7.9p6)"
      else if braced then err "too many initializers (C17 6.7.9p2)"
      else return (acc, .mk desig i :: rest, used)
    let (soff, sty, slv) ← subObject t off lv idx
    let acc := if isUnion then acc ++ [{ off := off, ty := t, lv := lv, val := lv, pick := some idx }]
      else acc
    let scalarOrWhole (x : Ast.Expr) : E Bool := do
      -- whether the expression initializes the subobject as a whole
      match sty with
      | .array (.int _) _ => return (asString x).isSome
      | .array .. => return false
      | .composite .. =>
        let s0 ← get
        let v ← rval (← elabExpr n x)
        set s0
        return v.t == sty
      | _ => return true
    if !desig'.isEmpty then
      -- the rest of the designator list is for the subobject (§6.7.9p18)
      let (ls, rest', _) ← initList n sty soff slv (.mk desig' i :: rest) false true
      initItems n t off lv rest' braced false (idx + 1) (max used (idx + 1)) count unbounded
        (acc ++ ls)
    else
      match i with
      | .list .. =>
        let (ls, _) ← initObject n sty soff slv i
        initItems n t off lv rest braced false (idx + 1) (max used (idx + 1)) count unbounded
          (acc ++ ls)
      | .expr x =>
        if ← scalarOrWhole x then
          let (ls, _) ← initObject n sty soff slv i
          initItems n t off lv rest braced false (idx + 1) (max used (idx + 1)) count unbounded
            (acc ++ ls)
        else
          -- braces are elided: the subobject takes the initializers it needs (§6.7.9p20)
          let (ls, rest', _) ← initList n sty soff slv (.mk [] i :: rest) false false
          if rest'.length ≥ (rest.length + 1) then
            err s!"an initializer of the wrong type for a subobject of type {sty}"
          initItems n t off lv rest' braced false (idx + 1) (max used (idx + 1)) count unbounded
            (acc ++ ls)
end

/-- The members through which the unions of an object are initialized: by
offset and type, the number of the member. -/
abbrev Picks := List ((Nat × CType) × Nat)

/-- Read the marks of the leaves (`Leaf.pick`): the leaves that give
values, and the member each union is initialized through at the end. An
initializer for another member of a union than the one before overrides
what was listed for the union (§6.7.9p19): the leaves inside it are
dropped, so that the rest of the new member is initialized implicitly
(§6.7.9p21) and nothing of the old one stays. -/
def resolveUnions (leaves : List Leaf) : E (List Leaf × Picks) := do
  let mut out : Array Leaf := #[]
  let mut picks : Picks := []
  for l in leaves do
    match l.pick with
    | none => out := out.push l
    | some j =>
      match picks.lookup (l.off, l.ty) with
      | some j' =>
        if j' != j then
          let size ← sizeOf l.ty
          let mut kept : Array Leaf := #[]
          for x in out do
            if !(l.off ≤ x.off && x.off + (← sizeOf x.ty) ≤ l.off + size) then kept := kept.push x
          out := kept
          picks := picks.filter fun ((o, t), _) => !(l.off ≤ o && o < l.off + size) || (o, t) == (l.off, l.ty)
      | none => pure ()
      picks := ((l.off, l.ty), j) :: picks.filter (·.1 != (l.off, l.ty))
  return (out.toList, picks)

/-- The scalar subobjects of an object of type `t` at `off`, for implicit
initialization (§6.7.9p10, p21): of a union, those of the member it is
initialized through (`picks`), or of its first member. -/
def scalarLeaves (picks : Picks) : Nat → CType → Nat → Expr → E (List (Nat × CType × Expr))
  | 0, _, _, _ => err "elaboration: out of fuel"
  | n + 1, t, off, lv => do
    match t with
    | .composite .union _ =>
      let (soff, sty, slv) ← subObject t off lv ((picks.lookup (off, t)).getD 0)
      scalarLeaves picks n sty soff slv
    | .array _ _ | .composite .. =>
      let count ← subCount t
      let mut acc := []
      for i in List.range count do
        let (soff, sty, slv) ← subObject t off lv i
        acc := acc ++ (← scalarLeaves picks n sty soff slv)
      return acc
    | _ => return [(off, t, lv)]

/-- The type of an object once its initializer is known: an array of
unknown size gets its size (§6.7.9p22). -/
def completeArray (t : CType) (used : Nat) : CType :=
  match t with
  | .array elem 0 => .array elem used
  | t => t

/-- The zero of a scalar type (§6.7.9p10). -/
def zeroOf (t : CType) : E Expr :=
  match t with
  | .int k => pure (.intConst k 0)
  | .pointer .. => pure (.nullPtr t)
  | _ => err "floating-point values are not supported"

/-- The statements that initialize the automatic object `lv` of type `t`
with `i`, and the completed type. -/
def autoInit (t : QType) (lv : Expr) (i : Ast.Init) : E (List Stmt × CType) := do
  let (leaves, used) ← initObject fuel t.ty 0 lv i
  let (leaves, picks) ← resolveUnions leaves
  let ty := completeArray t.ty used
  if ← hasVolatileMember ty then
    err s!"an initializer for an automatic object of type {ty}, which has a volatile member, \
      is not supported"
  let store (ty : CType) (lv val : Expr) : E Stmt := do
    let r ← assignEV { e := lv, t := ty, lv := true, volatile := t.volatile } val
    return .expr r.e
  let mut out : List Stmt := []
  -- zero what the initializer leaves out, if it is a list for an aggregate
  let aggregate := match ty with
    | .array .. | .composite .. => true
    | _ => false
  let whole := leaves.any fun l => l.off == 0 && l.ty == ty
  if aggregate && !whole then
    let mut covered : List (Nat × Nat) := []
    for l in leaves do covered := (l.off, ← sizeOf l.ty) :: covered
    for (off, sty, slv) in ← scalarLeaves picks fuel ty 0 lv do
      let size ← sizeOf sty
      if !covered.any (fun (o, s) => o < off + size && off < o + s) then
        out := out ++ [← store sty slv (← zeroOf sty)]
  for l in leaves do out := out ++ [← store l.ty l.lv l.val]
  return (out, ty)

/-- The constant initializer of an object with static storage duration
(§6.7.9p4), and the completed type. -/
def staticInit (t : QType) (i : Ast.Init) : E (List InitItem × CType) := do
  let (leaves, used) ← initObject fuel t.ty 0 (.var "") i
  let (leaves, _) ← resolveUnions leaves
  let dm := (← get).dm
  let mut items : List InitItem := []
  for l in leaves do
    match l.ty, ← cval l.val with
    | .int k, some (.int _ v) => items := items ++ [.int l.off k v]
    | .pointer .., some (.addr (some x) d) =>
      if d < 0 then err "an address constant before the start of its object is not supported"
      noteRef x
      items := items ++ [.addr l.off x d.toNat]
    | .pointer .., some (.addr none v) => items := items ++ [.int l.off (sizeKind dm) v]
    | _, _ => err "the initializer of an object with static storage duration is not a constant \
        expression (C17 6.7.9p4)"
  return (items, completeArray t.ty used)

/-- Declare a function of type `ty` (§6.7.6.3), or define it. -/
def declareFun (x : String) (ty : CType) (define : Bool) : E Unit := do
  let s ← get
  if s.objs.any (·.name == x) then err s!"'{x}' is declared as an object and as a function"
  match s.funSigs.findIdx? (·.name == x) with
  | some i =>
    let f := s.funSigs[i]!
    if f.ty != ty then
      err s!"'{x}' is declared with the types {f.ty} and {ty} (C17 6.7p4)"
    if f.defined && define then err s!"the function '{x}' is defined twice (C17 6.9p3)"
    set { s with funSigs := s.funSigs.set! i { f with defined := f.defined || define } }
  | none => set { s with funSigs := s.funSigs.push { name := x, ty := ty, defined := define } }

/-- Declare or define the object `name` with static storage duration
(§6.9.2): `init` is the initializer of a definition, `tentative` tells a
definition without one. Returns its type after this declaration, the
composite of the types of its declarations (§6.2.7p4). -/
def declareObj (name : Ident) (ty : QType) (init : Option (List InitItem)) (tentative : Bool) :
    E QType := do
  let s ← get
  if s.funSigs.any (·.name == name) then err s!"'{name}' is declared as a function and as an object"
  match s.objs.findIdx? (·.name == name) with
  | some i =>
    let o := s.objs[i]!
    if !compatible o.ty.ty ty.ty || o.ty.const != ty.const || o.ty.volatile != ty.volatile then
      err s!"'{name}' is declared with the types {o.ty.ty} and {ty.ty} (C17 6.7p4)"
    if o.init.isSome && init.isSome then err s!"the object '{name}' is defined twice (C17 6.9p5)"
    -- the composite type (§6.2.7p3): the size of the array, if one declaration has it
    let ty' := if isIncompleteArray o.ty.ty then ty else o.ty
    let o' := { o with ty := ty', init := init <|> o.init, tentative := o.tentative || tentative }
    set { s with objs := s.objs.set! i o' }
    return ty'
  | none =>
    set { s with objs := s.objs.push { name := name, ty := ty, init := init, tentative := tentative } }
    return ty

/-- A declaration (§6.7), at file scope or in a block: the statements
that initialize the automatic objects it declares. -/
def elabDecl (d : Ast.Decl) : E (List Stmt) := do
  match d with
  | .assert e msg => elabAssert fuel e msg; return []
  | .decl specs ds =>
    let file ← atFileScope
    -- `struct s;` declares a new type in this scope (§6.7.2.3p7)
    match specs, ds with
    | [.suRef u tag], [] =>
      if (← lookupTagHere tag).isNone then
        let core ← newCoreTag tag
        bindTag tag { isEnum := false, kind := if u then .union else .struct, core := core }
      return []
    | _, _ => pure ()
    -- §6.7p2: a declaration declares a declarator, a tag or enumeration constants
    let declares : Ast.Spec → Bool
      | .su _ (some _) _ | .suRef .. | .enum .. => true
      | _ => false
    if ds.isEmpty && !specs.any declares then err "a declaration that declares nothing (C17 6.7p2)"
    let info ← elabSpecs fuel specs
    let mut out : List Stmt := []
    for ⟨d, init⟩ in ds do
      let di ← elabDeclarator fuel info.ty d
      let some x := di.name | err "a declarator without an identifier"
      let isVar : Binding → Bool
        | .var _ _ true => true
        | _ => false
      let isFun : Binding → Bool
        | .func .. => true
        | _ => false
      if info.storage == some "typedef" then
        if init.isSome then err s!"the typedef '{x}' has an initializer (C17 6.7.9p3)"
        -- §6.7p3: a typedef name may be declared again as the same type
        checkFree x fun
          | .typedef t => t.ty == di.ty.ty && t.const == di.ty.const && t.volatile == di.ty.volatile
          | _ => false
        bindId x (.typedef di.ty)
      else if isFunc di.ty.ty then
        if init.isSome then err s!"the function '{x}' has an initializer (C17 6.7.9p3)"
        if !file && (info.storage.isSome && info.storage != some "extern") then
          err s!"the function '{x}' is declared in a block with a storage-class specifier \
            other than extern (C17 6.7.1p7)"
        checkFree x isFun
        declareFun x di.ty.ty false
        bindId x (.func x di.ty.ty)
      else if file then
        if info.storage == some "auto" || info.storage == some "register" then
          err s!"'{x}' is declared at file scope with '{info.storage.getD ""}' (C17 6.9p2)"
        checkFree x isVar
        match init with
        | some i =>
          -- the object is in scope in its initializer (§6.2.1p7)
          let ty ← declareObj x di.ty none false
          bindId x (.var x ty true)
          let (items, ty) ← staticInit di.ty i
          let ty ← declareObj x { di.ty with ty := ty } (some items) false
          bindId x (.var x ty true)
        | none =>
          let ty ← declareObj x di.ty none (info.storage != some "extern")
          bindId x (.var x ty true)
      else if info.storage == some "extern" then
        err s!"the declaration of '{x}' in a block with extern is not supported"
      else if info.storage == some "static" then
        checkFree x
        let g ← globalName s!"{(← get).fname}.{x}"
        let _ ← declareObj g di.ty none true
        bindId x (.var g di.ty true)
        match init with
        | some i =>
          let (items, ty) ← staticInit di.ty i
          let ty ← declareObj g { di.ty with ty := ty } (some items) false
          bindId x (.var g ty true)
        | none => pure ()
      else
        checkFree x
        let c ← localName x
        bindId x (.var c di.ty false)
        let mut ty := di.ty.ty
        match init with
        | some i =>
          let (stmts, ty') ← autoInit di.ty (.var c) i
          out := out ++ stmts
          bindId x (.var c { di.ty with ty := ty' } false)
          ty := ty'
        | none => out := out ++ [.uninit c di.ty.ty]
        if !(← isComplete ty) then
          err s!"the object '{x}' has the incomplete type {ty} (C17 6.7p7)"
        modify fun s =>
          match s.blocks with
          | b :: bs => { s with blocks := (b ++ [(c, ty)]) :: bs }
          | [] => s
    return out

/-- Run `p` as the contents of a block (§6.8.2): its scope, and its
objects at the head of the core block. -/
def inBlock (p : E (List Stmt)) : E Stmt := do
  modify fun s => { s with blocks := [] :: s.blocks }
  let stmts ← inScope p
  let s ← get
  set { s with blocks := s.blocks.drop 1 }
  match s.blocks.head? with
  | some [] | none => return seqs stmts
  | some decls => return .block decls (seqs stmts)

/-- A controlling expression (§6.8.4.1p1, §6.8.5p2): of scalar type. -/
def elabCond (e : Ast.Expr) (what : String) : E Expr := do
  let v ← rval (← elabExpr fuel e)
  requireScalar v what
  return v.e

/-- An expression evaluated for its effects (§6.8.3p2). -/
def elabEffect (e : Ast.Expr) : E Expr := do return (← rval (← elabExpr fuel e)).e

/-- Run `p` as the body of a loop. -/
def inLoop {α : Type} (p : E α) : E α := do
  modify fun s => { s with loops := s.loops + 1 }
  let r ← p
  modify fun s => { s with loops := s.loops - 1 }
  return r

mutual
/-- A statement (§6.8). -/
def elabStmt : Nat → Ast.Stmt → E Stmt
  | 0, _ => err "elaboration: out of fuel"
  | n + 1, s => do
    match s with
    | .labeled l b =>
      if (← get).labels.contains l then err s!"the label '{l}' is defined twice (C17 6.8.1p3)"
      modify fun s => { s with labels := l :: s.labels }
      return .labeled (.named l) (← elabStmt n b)
    | .case e b =>
      let st ← get
      match st.switches with
      | [] => err "a case label outside a switch statement (C17 6.8.1p2)"
      | (k, cs, dflt, outer) :: rest =>
        let (_, v) ← elabICE fuel e "the expression of a case label"
        let v := st.dm.convert k v
        if cs.contains v then err s!"the case value {v} appears twice (C17 6.8.4.2p3)"
        modify fun s => { s with switches := (k, v :: cs, dflt, outer) :: rest }
        return .labeled (.caseOf v) (← elabStmt n b)
    | .default b =>
      match (← get).switches with
      | [] => err "a default label outside a switch statement (C17 6.8.1p2)"
      | (k, cs, dflt, outer) :: rest =>
        if dflt then err "a switch statement with two default labels (C17 6.8.4.2p3)"
        modify fun s => { s with switches := (k, cs, true, outer) :: rest }
        return .labeled .defaultCase (← elabStmt n b)
    | .compound items => inBlock (elabItems n items)
    | .expr none => return .skip
    | .expr (some e) => return .expr (← elabEffect e)
    | .ifThen c t =>
      let c ← elabCond c "the condition of an if statement"
      return .ite c (← inBlock (do return [← elabStmt n t])) .skip
    | .ifElse c t e =>
      let c ← elabCond c "the condition of an if statement"
      let t ← inBlock (do return [← elabStmt n t])
      return .ite c t (← inBlock (do return [← elabStmt n e]))
    | .switch c b =>
      let v ← rval (← elabExpr fuel c)
      let st ← get
      let k := st.dm.promote (← kindOf v "the expression of a switch statement")
      set { st with switches := (k, [], false, st.loops) :: st.switches, loops := 0 }
      let b ← inBlock (do return [← elabStmt n b])
      modify fun s => { s with switches := s.switches.drop 1, loops := st.loops }
      return .switch k (toKind k v) b
    | .while c b =>
      let c ← elabCond c "the condition of a while statement"
      return .while c (← inLoop (inBlock (do return [← elabStmt n b])))
    | .doWhile b c =>
      let b ← inLoop (inBlock (do return [← elabStmt n b]))
      return .doWhile b (← elabCond c "the condition of a do statement")
    | .for i c st b =>
      let i ← i.mapM elabEffect
      let c ← c.mapM (elabCond · "the condition of a for statement")
      let st ← st.mapM elabEffect
      let b ← inLoop (inBlock (do return [← elabStmt n b]))
      return seqs ((i.map Stmt.expr).toList ++ [.for c st b])
    | .forDecl d c st b =>
      inBlock do
        let init ← elabDecl d
        let c ← c.mapM (elabCond · "the condition of a for statement")
        let st ← st.mapM elabEffect
        let b ← inLoop (inBlock (do return [← elabStmt n b]))
        return init ++ [.for c st b]
    | .goto l =>
      modify fun s => { s with gotos := l :: s.gotos }
      return .goto l
    | .continue =>
      if (← get).loops == 0 && ((← get).switches.all fun (_, _, _, outer) => outer == 0) then
        err "a continue statement outside a loop (C17 6.8.6.2p1)"
      return .continue
    | .break =>
      if (← get).loops == 0 && (← get).switches.isEmpty then
        err "a break statement outside a loop or switch (C17 6.8.6.3p1)"
      return .break
    | .return none =>
      if (← get).ret != .void then
        err "a return statement without an expression in a function that returns a value \
          (C17 6.8.6.4p1)"
      return .return none
    | .return (some e) =>
      let ret := (← get).ret
      if ret == .void then
        err "a return statement with an expression in a function that returns void (C17 6.8.6.4p1)"
      let v ← rval (← elabExpr fuel e)
      return .return (some (← convertTo ret v "return"))

/-- The items of a block (§6.8.2). -/
def elabItems : Nat → List Ast.BlockItem → E (List Stmt)
  | 0, _ => err "elaboration: out of fuel"
  | _, [] => return []
  | n + 1, .decl d :: rest => do
    let s ← elabDecl d
    return s ++ (← elabItems n rest)
  | n + 1, .stmt s :: rest => do
    let s ← elabStmt n s
    return s :: (← elabItems n rest)
end

/-- A function definition (§6.9.1). -/
def elabFun (specs : List Ast.Spec) (d : Ast.Declarator) (body : List Ast.BlockItem) : E Unit := do
  let info ← elabSpecs fuel specs
  match info.storage with
  | none | some "static" | some "extern" => pure ()
  | some k => err s!"the storage-class specifier '{k}' in a function definition (C17 6.9.1p4)"
  let di ← elabDeclarator fuel info.ty d
  let some x := di.name | err "a function definition without a name"
  let (.function ret _ _) := di.ty.ty | err s!"'{x}' is defined with a body but is not a function"
  let some params := di.params
    | err s!"the function '{x}' gets its type from a typedef (C17 6.9.1p2)"
  match ret with
  | .void => pure ()
  | t => if !(← isComplete t) then err s!"the function '{x}' returns the incomplete type {t}"
  checkFree x fun
    | .func .. => true
    | _ => false
  declareFun x di.ty.ty true
  bindId x (.func x di.ty.ty)
  modify fun s => { s with fname := x, ret := ret, used := [], blocks := [[]], labels := [],
                           gotos := [], loops := 0, switches := [] }
  let (ps, stmts) ← inScope do
    let mut ps : List (Ident × CType) := []
    for (name, t) in params do
      let some p := name | err "a parameter without a name in a function definition (C17 6.9.1p5)"
      if !(← isComplete t.ty) then err s!"the parameter '{p}' has the incomplete type {t.ty}"
      checkFree p
      let c ← localName p
      bindId p (.var c t false)
      ps := ps ++ [(c, t.ty)]
    return (ps, ← elabItems fuel body)
  let s ← get
  for l in s.gotos do
    if !s.labels.contains l then err s!"goto to the label '{l}', which is not defined (C17 6.8.6.1p1)"
  let decls := s.blocks.head?.getD []
  let f : FunDef := { name := x, ret := ret, params := ps, body := .block decls (seqs stmts) }
  set { s with funs := s.funs.push f, fname := "", blocks := [] }

/-- The core program of a translation unit (§6.9), for the data model
`dm`. -/
def elabProgram (dm : DataModel) (tu : Ast.TransUnit) : Except String Program := do
  let run : E Unit := do
    for d in tu do
      match d with
      | .fn specs d body => elabFun specs d body
      | .decl d => let _ ← elabDecl d
  let ((), s) ← run.run { dm := dm }
  -- one translation unit: what is used is defined here
  for f in s.funSigs do
    if !f.defined && s.refs.contains f.name then
      throw s!"the function '{f.name}' is used but not defined"
  match s.funSigs.find? (·.name == "main") with
  | some f =>
    if !f.defined then throw "the function 'main' is not defined"
    if f.ty != .function (.int .int) [] false then
      throw "main is not defined as int main(void), the only form supported (C17 5.1.2.2.1)"
  | none => throw "the program has no function 'main' (C17 5.1.2.2.1)"
  let mut globals : List GlobalVar := []
  for o in s.objs do
    if o.init.isNone && !o.tentative then
      if s.refs.contains o.name then
        throw s!"the object '{o.name}' is used but not defined"
    else
      if (sizeAlign dm s.tenv o.ty.ty).isNone then
        throw s!"the object '{o.name}' has the incomplete type {o.ty.ty} (C17 6.9.2p3)"
      globals := globals ++
        [{ name := o.name, ty := o.ty.ty, readOnly := o.ty.const, init := o.init.getD [] }]
  return { composites := s.composites.toList, globals := globals, funs := s.funs.toList,
           main := "main" }

end safecc.Front.Elab

namespace safecc.Front

/-- The core program of the file `path` with text `src`, for target `t`:
translation phases 1 to 7 (`parseFile`), then elaboration. -/
def elabFile {m : Type → Type} [Monad m] (t : Target) (read : String → m (Option String))
    (path src : String) : m (Except String safecc.C.Program) := do
  match ← parseFile t read path src with
  | .error e => pure (.error e)
  | .ok tu => pure (Elab.elabProgram t.dataModel tu)

end safecc.Front
