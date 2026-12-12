-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Elab.Basic
import safecc.Front.Parse

/-!
# Elaboration: values, conversions and operators

What the elaboration of expressions (`safecc.Front.Elab.Expr`) is built
from, without recursion on the syntax: elaborated expressions with their
types (`EV`), lvalue conversion and the conversions of arrays and
function designators (C17 §6.3.2.1), conversion as if by assignment
(§6.5.16.1), the types that type specifiers name (§6.7.2p2), and the
operators on elaborated operands with their constraints (§6.5).
-/

namespace safecc.Front.Elab

open safecc.C

/-- An elaborated expression: a core expression and its type. For an
lvalue (`lv`), the core expression designates the object and `const` and
`volatile` are the qualifiers of its type. For a function designator
(`fn`), the core expression is the function's address and `t` the
function type. `nullVoid` marks a null pointer constant of type `void *`
(§6.3.2.3p3). `temp` marks a member of a structure value that is not an
lvalue (§6.5.2.3p3): the core expression designates it in a temporary
object (§6.2.4p8), but it is no lvalue for `&` or assignment. -/
structure EV where
  e : Expr
  t : CType
  lv : Bool := false
  const : Bool := false
  volatile : Bool := false
  fn : Bool := false
  nullVoid : Bool := false
  temp : Bool := false
  deriving Inhabited

/-- The value of a core expression, if it is a constant expression. -/
def cval (e : Expr) : E (Option CVal) := do
  let s ← get
  return constVal s.dm s.tenv (fun x => s.isGlobalName x) e

/-- The value of an expression that is an integer constant expression. -/
def intConstOf (v : EV) : E (Option Int) := do
  if v.lv || v.fn || !isInt v.t then return none
  match ← cval v.e with
  | some (.int _ x) => return some x
  | _ => return none

/-- Whether an expression is a null pointer constant (§6.3.2.3p3). -/
def isNullConst (v : EV) : E Bool := do
  if v.nullVoid then return true
  return (← intConstOf v) == some 0

/-- Lvalue conversion, array-to-pointer conversion and
function-to-pointer conversion (§6.3.2.1p2–p4). -/
def rval (v : EV) : E EV := do
  if v.fn then return { e := v.e, t := .pointer {} v.t }
  if !v.lv then return v
  match v.t with
  | .array elem _ =>
    return { e := .decay v.e, t := .pointer { const := v.const, volatile := v.volatile } elem }
  | .int k => return { e := if v.volatile then .vload k v.e else .load v.t v.e, t := v.t }
  | .pointer .. | .composite .. =>
    if v.volatile then err "volatile objects that are not of integer type are not supported"
    if !(← isComplete v.t) then err s!"an object of the incomplete type {v.t} has no value"
    if ← hasVolatileMember v.t then
      err s!"the value of an object of type {v.t}, which has a volatile member, is not supported"
    return { e := .load v.t v.e, t := v.t }
  | .float _ => err "floating-point values are not supported"
  | _ => err s!"an object of type {v.t} has no value"

/-- An integer expression converted to kind `k` (§6.3.1.3). -/
def toKind (k : IntKind) (v : EV) : Expr :=
  if v.t == .int k then v.e else .cast v.t (.int k) v.e

def kindOf (v : EV) (what : String) : E IntKind :=
  match v.t with
  | .int k => pure k
  | t => err s!"{what} has type {t}, not an integer type"

/-- Whether two types are compatible (§6.2.7), as far as the core types
tell: the same type, or arrays of compatible elements one of which has no
known size. -/
def compatible : CType → CType → Bool
  | .array a n, .array b m => (n == m || n == 0 || m == 0) && compatible a b
  | .pointer q a, .pointer r b => q == r && compatible a b
  | a, b => a == b

/-- Conversion as if by assignment to an object of type `dst`
(§6.5.16.1p1–p2), of an expression that is not an lvalue. -/
def convertTo (dst : CType) (v : EV) (what : String) : E Expr := do
  match dst, v.t with
  | .int k, .int _ => return toKind k v
  | .int .bool, .pointer .. => return .cast v.t dst v.e
  | .pointer q a, .pointer r b =>
    -- a null pointer constant converts to any pointer type (§6.3.2.3p3)
    if v.nullVoid then return .nullPtr dst
    -- compatible types, or a pointer to an object type and a pointer to void
    if !(compatible a b || (a == .void && !isFunc b) || (b == .void && !isFunc a)) then
      err s!"{what}: the pointer types {v.t} and {dst} are not compatible (C17 6.5.16.1p1)"
    if (r.const && !q.const) || (r.volatile && !q.volatile) then
      err s!"{what}: the conversion from {v.t} to {dst} discards qualifiers (C17 6.5.16.1p1)"
    return if v.t == dst then v.e else .cast v.t dst v.e
  | .pointer .., .int _ =>
    if ← isNullConst v then return .nullPtr dst
    else err s!"{what}: an integer is converted to the pointer type {dst} without a cast"
  | .composite k tag, .composite k' tag' =>
    if k == k' && tag == tag' then return v.e
    else err s!"{what}: the types {v.t} and {dst} are not compatible"
  | _, _ => err s!"{what}: a value of type {v.t} is not converted to {dst} (C17 6.5.16.1p1)"

/-- The type specifiers of §6.7.2p2 that are keywords, counted. -/
structure PrimCount where
  void : Nat := 0
  char : Nat := 0
  short : Nat := 0
  int : Nat := 0
  long : Nat := 0
  signed : Nat := 0
  unsigned : Nat := 0
  bool : Nat := 0
  float : Nat := 0
  double : Nat := 0
  other : Nat := 0

def PrimCount.add (c : PrimCount) : String → PrimCount
  | "void" => { c with void := c.void + 1 }
  | "char" => { c with char := c.char + 1 }
  | "short" => { c with short := c.short + 1 }
  | "int" => { c with int := c.int + 1 }
  | "long" => { c with long := c.long + 1 }
  | "signed" => { c with signed := c.signed + 1 }
  | "unsigned" => { c with unsigned := c.unsigned + 1 }
  | "_Bool" => { c with bool := c.bool + 1 }
  | "float" => { c with float := c.float + 1 }
  | "double" => { c with double := c.double + 1 }
  | _ => { c with other := c.other + 1 }

def PrimCount.total (c : PrimCount) : Nat :=
  c.void + c.char + c.short + c.int + c.long + c.signed + c.unsigned + c.bool + c.float +
    c.double + c.other

/-- The type a multiset of type specifier keywords names (§6.7.2p2). -/
def PrimCount.type (c : PrimCount) : Except String CType :=
  let u := c.unsigned == 1
  let signOk := c.signed + c.unsigned ≤ 1
  if c.other > 0 then .error "complex types are not supported"
  else if c.void == 1 && c.total == 1 then .ok .void
  else if c.bool == 1 && c.total == 1 then .ok (.int .bool)
  else if c.float == 1 && c.total == 1 then .ok (.float .float)
  else if c.double == 1 && c.total == 1 then .ok (.float .double)
  else if c.double == 1 && c.long == 1 && c.total == 2 then .ok (.float .longDouble)
  else if c.void > 0 || c.bool > 0 || c.float > 0 || c.double > 0 || !signOk || c.int > 1 then
    .error "an invalid combination of type specifiers (C17 6.7.2p2)"
  else if c.char == 1 && c.short + c.int + c.long == 0 then
    .ok (.int (if u then .uchar else if c.signed == 1 then .schar else .char))
  else if c.char > 0 then .error "an invalid combination of type specifiers (C17 6.7.2p2)"
  else if c.short == 1 && c.long == 0 then .ok (.int (if u then .ushort else .short))
  else if c.short > 0 then .error "an invalid combination of type specifiers (C17 6.7.2p2)"
  else if c.long == 0 then .ok (.int (if u then .uint else .int))
  else if c.long == 1 then .ok (.int (if u then .ulong else .long))
  else if c.long == 2 then .ok (.int (if u then .ullong else .llong))
  else .error "an invalid combination of type specifiers (C17 6.7.2p2)"

/-- What declaration specifiers say (§6.7): the type, the storage-class
specifier if any, and the function specifiers. -/
structure SpecInfo where
  ty : QType
  storage : Option String := none
  isInline : Bool := false
  noreturn : Bool := false

/-- An elaborated declarator: the identifier, if any, its type, and, if
the identifier is declared as a function, its parameters. -/
structure DeclInfo where
  name : Option String
  ty : QType
  params : Option (List (Option String × QType)) := none

/-- A new tag for the core program, for the source tag `x`. -/
def newCoreTag (x : String) : E String := do
  let s ← get
  let c := freshName x (fun c => s.coreTags.contains c) (s.coreTags.length + 1) 0
  set { s with coreTags := c :: s.coreTags }
  return c

/-- The member `f` of a structure or union type: its type. -/
def memberType (k : CompositeKind) (tag f : String) : E CType := do
  match memberOffset? (← get).tenv k tag f with
  | some (_, t) => return t
  | none =>
    if ((← get).tenv.find? k tag).isNone then err s!"the type {CType.composite k tag} is incomplete"
    else err s!"{CType.composite k tag} has no member '{f}'"

/-- Whether a member name is that of an anonymous structure or union
(§6.7.2.1p13): the elaborator names such a member `.i`, which no member of
the source is called. -/
def isAnonMember (f : String) : Bool := f.startsWith "."

/-- The path to the member `f` of a structure or union type: the members
to select in turn, through anonymous structures and unions, whose members
are members of the type that contains them (§6.7.2.1p13). -/
def memberPath (tenv : TypeEnv) : Nat → CompositeKind → String → String → Option (List String)
  | 0, _, _, _ => none
  | n + 1, k, tag, f =>
    match tenv.find? k tag with
    | none => none
    | some ci =>
      if ci.decl.members.any (·.name == f) then some [f]
      else ci.decl.members.findSome? fun m =>
        match isAnonMember m.name, m.ty with
        | true, .composite k' tag' => (memberPath tenv n k' tag' f).map (m.name :: ·)
        | _, _ => none

/-- The names of the members of a structure or union type, with those of
its anonymous structures and unions (§6.7.2.1p13). -/
def memberNames (tenv : TypeEnv) : Nat → CType → List String
  | n + 1, .composite k tag =>
    match tenv.find? k tag with
    | none => []
    | some ci => ci.decl.members.flatMap fun m =>
        if isAnonMember m.name then memberNames tenv n m.ty else [m.name]
  | _, _ => []

/-- The member `f` of the structure or union `v` (§6.5.2.3): it has the
qualifiers of `v` too (§6.5.2.3p3). -/
def selectMember (v : EV) (f : String) : E EV := do
  match v.t with
  | .composite k tag =>
    let some path := memberPath (← get).tenv fuel k tag f
      | do let _ ← memberType k tag f
           err s!"{v.t} has no member '{f}'"
    let mut v := v
    for g in path do
      match v.t with
      | .composite k tag =>
        let t ← memberType k tag g
        let (c, vol) ← memberQual k tag g
        v := { e := .member v.e k tag g, t := t, lv := true, const := v.const || c,
               volatile := v.volatile || vol, temp := v.temp }
      | _ => err "elaboration: a member of an object that is no structure"
    return v
  | t => err s!"a member of an expression of type {t}, not a structure or union (C17 6.5.2.3p1)"

/-- The parameter type for a declared type (§6.7.6.3p7–p8): an array
becomes a pointer to its element, a function a pointer to it. -/
def adjustParam (t : QType) : QType :=
  match t.ty with
  | .array elem _ => { ty := .pointer { const := t.const, volatile := t.volatile } elem }
  | .function .. => { ty := .pointer {} t.ty }
  | _ => t

def arithOp : Ast.BinOp → Option DataModel.ArithOp
  | .mul => some .mul | .div => some .div | .rem => some .rem | .add => some .add
  | .sub => some .sub | .shl => some .shl | .shr => some .shr | .band => some .band
  | .bxor => some .bxor | .bor => some .bor
  | _ => none

def cmpOp : Ast.BinOp → Option DataModel.CmpOp
  | .lt => some .lt | .gt => some .gt | .le => some .le | .ge => some .ge
  | .eq => some .eq | .ne => some .ne
  | _ => none

def assignArith : String → Option DataModel.ArithOp
  | "*=" => some .mul | "/=" => some .div | "%=" => some .rem | "+=" => some .add
  | "-=" => some .sub | "<<=" => some .shl | ">>=" => some .shr | "&=" => some .band
  | "^=" => some .bxor | "|=" => some .bor
  | _ => none

/-- An integer operator on two integer operands (§6.5.5 to §6.5.12): the
usual arithmetic conversions, or for a shift the promotions of each
operand (§6.5.7p3). -/
def intBinop (op : DataModel.ArithOp) (a b : EV) : E EV := do
  let dm := (← get).dm
  let ka ← kindOf a "an operand"
  let kb ← kindOf b "an operand"
  if op.isShift then
    let k := dm.promote ka
    return { e := .binop op k (toKind k a) (toKind (dm.promote kb) b), t := .int k }
  else
    let k := dm.commonKind ka kb
    return { e := .binop op k (toKind k a) (toKind k b), t := .int k }

/-- The element type of a pointer for arithmetic: a complete object type
(§6.5.6p2–p3). -/
def elemOf (v : EV) : E CType := do
  match v.t with
  | .pointer _ t =>
    if !(← isComplete t) then err s!"arithmetic on a pointer to the incomplete type {t}"
    return t
  | t => err s!"expected a pointer, not {t}"

/-- `p + n` or `p - n` for a pointer `p` (§6.5.6p8). For `-`, the integer
is negated in `ptrdiff_t`: where that overflows, `p - n` is undefined as
well. -/
def ptrPlus (p n : EV) (neg : Bool) : E EV := do
  let elem ← elemOf p
  let _ ← kindOf n "the integer operand"
  let pd := ptrdiffKind (← get).dm
  let n' := if neg then .unop .neg pd (toKind pd n) else n.e
  return { e := .ptrAdd elem p.e n', t := p.t }

/-- `a + b` (§6.5.6). -/
def addEV (a b : EV) : E EV := do
  match a.t, b.t with
  | .int _, .int _ => intBinop .add a b
  | .pointer .., .int _ => ptrPlus a b false
  | .int _, .pointer .. => ptrPlus b a false
  | _, _ => err s!"invalid operands of +: {a.t} and {b.t}"

/-- `*p` for a pointer value `p` (§6.5.3.2p4). -/
def derefEV (p : EV) : E EV := do
  match p.t with
  | .pointer q t =>
    if isFunc t then return { e := p.e, t := t, fn := true }
    if t == .void then err "a pointer to void is dereferenced"
    return { e := .deref p.e, t := t, lv := true, const := q.const, volatile := q.volatile }
  | t => err s!"the operand of * has type {t}, not a pointer type"

/-- A comparison (§6.5.8, §6.5.9). -/
def cmpEV (op : DataModel.CmpOp) (a b : EV) : E EV := do
  let eq := op == .eq || op == .ne
  match a.t, b.t with
  | .int ka, .int kb =>
    let k := (← get).dm.commonKind ka kb
    return { e := .cmp op k (toKind k a) (toKind k b), t := tInt }
  | .pointer _ ta, .pointer _ tb =>
    -- §6.5.8p2: pointers to compatible object types; §6.5.9p2: to compatible
    -- types, or one to an object type and one to void, or one a null
    -- pointer constant
    let ok := if eq then
        compatible ta tb || (ta == .void && !isFunc tb) || (tb == .void && !isFunc ta) ||
          a.nullVoid || b.nullVoid
      else compatible ta tb && !isFunc ta
    if ok then return { e := .ptrCmp op a.e b.e, t := tInt }
    else err s!"comparison of the pointer types {a.t} and {b.t} (C17 6.5.8p2, 6.5.9p2)"
  | .pointer .., .int _ =>
    if eq && (← isNullConst b) then return { e := .ptrCmp op a.e (.nullPtr a.t), t := tInt }
    else err "comparison of a pointer and an integer"
  | .int _, .pointer .. =>
    if eq && (← isNullConst a) then return { e := .ptrCmp op (.nullPtr b.t) b.e, t := tInt }
    else err "comparison of an integer and a pointer"
  | _, _ => err s!"invalid operands of a comparison: {a.t} and {b.t}"

def requireScalar (v : EV) (what : String) : E Unit :=
  if v.t.isScalar then pure () else err s!"{what} has type {v.t}, not a scalar type"

/-- Check that an lvalue can be assigned to (§6.3.2.1p1, §6.5.16p2). -/
def requireModifiable (v : EV) : E Unit := do
  if !v.lv || v.temp then err "the left operand of an assignment is not an lvalue (C17 6.5.16p2)"
  if v.const then err "assignment to an object of const-qualified type (C17 6.5.16p2)"
  match v.t with
  | .array .. => err "assignment to an array (C17 6.5.16p2)"
  | _ => pure ()
  if !(← isComplete v.t) then err s!"assignment to an object of the incomplete type {v.t}"
  if ← hasConstMember v.t then
    err s!"assignment to an object of type {v.t}, which has a const member (C17 6.5.16p2)"

/-- Simple assignment of a converted value (§6.5.16.1). -/
def assignEV (l : EV) (r : Expr) : E EV := do
  match l.t with
  | .int k => return { e := if l.volatile then .vstore k l.e r else .assign l.t l.e r, t := l.t }
  | _ =>
    if l.volatile then err "volatile objects that are not of integer type are not supported"
    return { e := .assign l.t l.e r, t := l.t }

/-- A new object of the current function for a value the elaborator has
to keep: declared in the innermost block. -/
def tempVar (t : CType) : E Ident := do
  let c ← localName "tmp"
  let s ← get
  match s.blocks with
  | b :: bs => set { s with blocks := (b ++ [(c, t)]) :: bs }
  | [] => err "an expression that needs a temporary object outside a function"
  return c

/-- Whether evaluating a core lvalue twice is the same as evaluating it
once: it names an object, or a member of one. -/
def simpleLv : Expr → Bool
  | .var _ => true
  | .member e _ _ _ => simpleLv e
  | _ => false

/-- `l op= r`, `++` and `--` for a volatile object of integer kind `lk`
(§6.5.16.2p3): `l` is evaluated once, the object is read once and written
once (§6.7.3p7). The address of `l` is kept in a temporary object if `l`
is not simple, and so is the value read, for the result of the postfix
operators (§6.5.2.4p2). -/
def volatileOpEV (op : DataModel.ArithOp) (post : Bool) (lk : IntKind) (l r : EV) : E EV := do
  let dm := (← get).dm
  let rk ← kindOf r "the right operand"
  let pt : CType := .pointer { volatile := true } l.t
  let (pre, lv) ← (if simpleLv l.e then pure (none, l.e) else do
    let c ← tempVar pt
    pure (some (Expr.assign pt (.var c) (.addrOf l.e)), Expr.deref (.load pt (.var c)))
    : E (Option Expr × Expr))
  let old ← tempVar l.t
  let cur : EV := { e := .load l.t (.var old), t := l.t }
  let val : EV :=
    if op.isShift then
      let k := dm.promote lk
      { e := .binop op k (toKind k cur) (toKind (dm.promote rk) r), t := .int k }
    else
      let k := dm.commonKind lk rk
      { e := .binop op k (toKind k cur) (toKind k r), t := .int k }
  let read := Expr.assign l.t (.var old) (.vload lk lv)
  let write := Expr.vstore lk lv (toKind lk val)
  let body := if post then Expr.comma read (.comma write cur.e) else .comma read write
  return { e := match pre with
                | some a => .comma a body
                | none => body,
           t := l.t }

/-- `l op= r` (§6.5.16.2), and `++` and `--` with `r` 1 (§6.5.2.4,
§6.5.3.1): `post` gives the value before the assignment. -/
def assignOpEV (op : DataModel.ArithOp) (post : Bool) (l r : EV) : E EV := do
  requireModifiable l
  let dm := (← get).dm
  match l.t with
  | .int lk =>
    if l.volatile then return ← volatileOpEV op post lk l r
    let rk ← kindOf r "the right operand"
    if op.isShift then
      return { e := .assignOp lk op (dm.promote lk) post l.e (toKind (dm.promote rk) r), t := l.t }
    else
      let ck := dm.commonKind lk rk
      return { e := .assignOp lk op ck post l.e (toKind ck r), t := l.t }
  | .pointer _ elem =>
    if l.volatile then err "volatile objects that are not of integer type are not supported"
    if op != .add && op != .sub then err "invalid compound assignment to a pointer"
    if !(← isComplete elem) then err s!"arithmetic on a pointer to the incomplete type {elem}"
    let _ ← kindOf r "the right operand"
    let pd := ptrdiffKind dm
    let n := if op == .sub then .unop .neg pd (toKind pd r) else r.e
    return { e := .ptrAssignAdd elem post l.e n, t := l.t }
  | t => err s!"invalid compound assignment to an object of type {t}"

/-- The characters of a string literal token, for a message. -/
def strText : Token → String
  | .str _ vs => String.ofList (vs.map fun v => Char.ofNat v)
  | _ => ""


end safecc.Front.Elab
