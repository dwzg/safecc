-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Elab.Basic
import safecc.Front.Parse

/-!
# Elaboration of types and expressions

The meaning of type names, declaration specifiers and declarators
(C17 §6.7) as core types, and of expressions (§6.5) as core expressions
in which every conversion the standard performs implicitly is written
out: lvalue conversion, array-to-pointer and function-to-pointer
conversion (§6.3.2.1), the integer promotions (§6.3.1.1), the usual
arithmetic conversions (§6.3.1.8), and conversion as if by assignment
(§6.5.16.1) of arguments, operands and returned values. Constraints are
checked; a violation is an error.

Types and expressions depend on each other (array sizes, `sizeof`), so
the functions are in one recursion, on fuel that bounds its depth.

Not supported yet (an error says so): floating-point values (the types
can be named: objects of them have a size, an alignment and no value that
an expression could use), complex types, bit-fields, anonymous structure
and union members, flexible array members, the value of a structure with
a volatile member as a whole, variably modified types, compound literals,
functions with a variable number of arguments or without a prototype
(`()` declares no parameters), volatile objects that are not of integer
type, and `_Alignas`, `_Atomic` and `_Thread_local`.

Implementation-defined: an enumerated type is compatible with `int`
(§6.7.2.2p4).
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

mutual
/-- The type declaration specifiers or a specifier-qualifier list give
(§6.7, §6.7.2, §6.7.3). -/
def elabSpecs : Nat → List Ast.Spec → E SpecInfo
  | 0, _ => err "elaboration: out of fuel"
  | n + 1, ss => do
    let mut prim : PrimCount := {}
    let mut ty : Option QType := none
    let mut info : SpecInfo := { ty := default }
    let mut const := false
    let mut volatile := false
    for s in ss do
      match s with
      | .storage k =>
        if k == "_Thread_local" then err "_Thread_local is not supported"
        if info.storage.isSome then err "more than one storage-class specifier (C17 6.7.1p2)"
        info := { info with storage := some k }
      | .prim k => prim := prim.add k
      | .qual k =>
        if k == "const" then const := true
        else if k == "volatile" then volatile := true
        else if k == "restrict" then pure ()
        else err "_Atomic is not supported"
      | .func k =>
        if k == "inline" then info := { info with isInline := true }
        else info := { info with noreturn := true }
      | .alignasT _ | .alignasE _ => err "_Alignas is not supported"
      | .typedefName x =>
        if ty.isSome then err "more than one type in declaration specifiers (C17 6.7.2p2)"
        match ← lookupId x with
        | some (.typedef t) => ty := some t
        | _ => err s!"'{x}' is not a typedef name"
      | .su u tag members =>
        if ty.isSome then err "more than one type in declaration specifiers (C17 6.7.2p2)"
        ty := some { ty := ← elabStruct n u tag members }
      | .suRef u tag =>
        if ty.isSome then err "more than one type in declaration specifiers (C17 6.7.2p2)"
        let kind : CompositeKind := if u then .union else .struct
        match ← lookupTag tag with
        | some ti =>
          if ti.isEnum || ti.kind != kind then err s!"the tag '{tag}' is of another kind (C17 6.7.2.3p2)"
          ty := some { ty := .composite kind ti.core }
        | none =>
          let core ← newCoreTag tag
          bindTag tag { isEnum := false, kind := kind, core := core }
          ty := some { ty := .composite kind core }
      | .enum tag items _ =>
        if ty.isSome then err "more than one type in declaration specifiers (C17 6.7.2p2)"
        match tag with
        | some x =>
          if (← lookupTagHere x).isSome then err s!"the tag '{x}' is declared again (C17 6.7.2.3p1)"
          bindTag x { isEnum := true, kind := .struct, core := x }
        | none => pure ()
        elabEnumerators n items 0
        ty := some { ty := tInt }
      | .enumRef tag =>
        if ty.isSome then err "more than one type in declaration specifiers (C17 6.7.2p2)"
        match ← lookupTag tag with
        | some ti =>
          if !ti.isEnum then err s!"the tag '{tag}' is of another kind (C17 6.7.2.3p2)"
          ty := some { ty := tInt }
        | none => err s!"the enumeration '{tag}' is not declared (C17 6.7.2.3p3)"
    let base ← (match ty with
      | some t =>
        if prim.total > 0 then err "more than one type in declaration specifiers (C17 6.7.2p2)"
        else pure t
      | none =>
        if prim.total == 0 then err "a declaration without a type specifier (C17 6.7.2p2)"
        else match prim.type with
          | .ok t => pure { ty := t }
          | .error e => err e : E QType)
    return { info with ty := { ty := base.ty, const := base.const || const,
                               volatile := base.volatile || volatile } }

/-- The enumerators of an enumeration (§6.7.2.2): each is an `int`
constant, the value before plus 1 unless it gives its own. -/
def elabEnumerators : Nat → List Ast.Enumerator → Int → E Unit
  | 0, _, _ => err "elaboration: out of fuel"
  | _, [], _ => pure ()
  | n + 1, .mk x v :: rest, next => do
    let val ← (match v with
      | some e => do
        let (_, c) ← elabICE n e s!"the value of the enumerator '{x}'"
        pure c
      | none => pure next : E Int)
    if !decide ((← get).dm.inRange .int val) then
      err s!"the value of the enumerator '{x}' is not representable as an int (C17 6.7.2.2p2)"
    checkFree x
    bindId x (.enumConst val)
    elabEnumerators n rest (val + 1)

/-- A structure or union specifier with a member list (§6.7.2.1): the
type is complete at the closing brace. -/
def elabStruct : Nat → Bool → Option String → List Ast.StructDecl → E CType
  | 0, _, _, _ => err "elaboration: out of fuel"
  | n + 1, u, tag, members => do
    let kind : CompositeKind := if u then .union else .struct
    let core ← (match tag with
      | some x => do
        match ← lookupTagHere x with
        | some ti =>
          if ti.isEnum || ti.kind != kind then
            err s!"the tag '{x}' is of another kind (C17 6.7.2.3p2)"
          if ((← get).tenv.find? kind ti.core).isSome then
            err s!"the type {CType.composite kind ti.core} is defined again (C17 6.7.2.3p1)"
          pure ti.core
        | none =>
          let core ← newCoreTag x
          bindTag x { isEnum := false, kind := kind, core := core }
          pure core
      | none => newCoreTag "anon" : E String)
    let mut ms : List Member := []
    for m in members do
      match m with
      | .assert e msg => elabAssert n e msg
      | .field ss ds =>
        let info ← elabSpecs n ss
        if ds.isEmpty then err "anonymous structure and union members are not supported"
        for d in ds do
          match d with
          | .mk _ (some _) => err "bit-fields are not supported"
          | .mk d none =>
            let di ← elabDeclarator n info.ty d
            match di.name with
            | none => err "a member without a name"
            | some x =>
              if ms.any (·.name == x) then err s!"the member '{x}' is declared twice (C17 6.7.2.1p13)"
              if !(← isComplete di.ty.ty) then
                err s!"the member '{x}' has the incomplete or function type {di.ty.ty} \
                  (C17 6.7.2.1p3; flexible array members are not supported)"
              if di.ty.const || di.ty.volatile then
                modify fun s => { s with memberQuals :=
                  ((kind, core, x), di.ty.const, di.ty.volatile) :: s.memberQuals }
              ms := ms ++ [{ name := x, ty := di.ty.ty }]
    let d : CompositeDef := { kind := kind, tag := core, members := ms }
    let s ← get
    match TypeEnv.define s.dm s.tenv d with
    | some tenv => set { s with tenv := tenv, composites := s.composites.push d }
    | none => err s!"the definition of {CType.composite kind core} is not valid"
    return .composite kind core

/-- `_Static_assert` (§6.7.10): the expression is an integer constant
expression that is not 0. -/
def elabAssert : Nat → Ast.Expr → Token → E Unit
  | 0, _, _ => err "elaboration: out of fuel"
  | n + 1, e, msg => do
    let (_, v) ← elabICE n e "the expression of _Static_assert"
    if v == 0 then err s!"static assertion failed: {strText msg} (C17 6.7.10p2)"

/-- An integer constant expression (§6.6p6): its type and value. -/
def elabICE : Nat → Ast.Expr → String → E (IntKind × Int)
  | 0, _, _ => err "elaboration: out of fuel"
  | n + 1, e, what => do
    let v ← rval (← elabExpr n e)
    match v.t, ← cval v.e with
    | .int k, some (.int _ x) => return (k, x)
    | _, _ => err s!"{what} is not an integer constant expression (C17 6.6p6)"

/-- A type name (§6.7.7). -/
def elabTypeName : Nat → Ast.TypeName → E QType
  | 0, _ => err "elaboration: out of fuel"
  | n + 1, .mk ss d => do
    let info ← elabSpecs n ss
    return (← elabDeclarator n info.ty d).ty

/-- The type a declarator gives its identifier, from the type of the
specifiers (§6.7.6): first the pointers, then the array and function
declarators from the outside in. -/
def elabDeclarator : Nat → QType → Ast.Declarator → E DeclInfo
  | 0, _, _ => err "elaboration: out of fuel"
  | n + 1, base, .mk ptrs d => do
    let mut t := base
    for q in ptrs do
      if q.contains "_Atomic" then err "_Atomic is not supported"
      t := { ty := .pointer { const := t.const, volatile := t.volatile } t.ty,
             const := q.contains "const", volatile := q.contains "volatile" }
    elabDirect n t d

def elabDirect : Nat → QType → Ast.DirectDecl → E DeclInfo
  | 0, _, _ => err "elaboration: out of fuel"
  | _ + 1, t, .none => return { name := none, ty := t }
  | _ + 1, t, .ident x => return { name := some x, ty := t }
  | n + 1, t, .paren d => elabDeclarator n t d
  | n + 1, t, .array d quals size => do
    if !quals.isEmpty then err "type qualifiers in an array declarator are not supported"
    if isIncompleteArray t.ty || !(← isComplete t.ty) then
      err s!"an array of elements of the incomplete or function type {t.ty} (C17 6.7.6.2p1)"
    let len ← (match size with
      | none => pure 0
      | some e => do
        let (_, v) ← elabICE n e "the size of an array (variable length arrays are not supported)"
        if v ≤ 0 then err "the size of an array is not greater than zero (C17 6.7.6.2p1)"
        pure v.toNat : E Nat)
    elabDirect n { t with ty := .array t.ty len } d
  | n + 1, t, .func d ps variadic => do
    if variadic then err "functions with a variable number of arguments are not supported"
    if isFunc t.ty then err "a function that returns a function (C17 6.7.6.3p1)"
    match t.ty with
    | .array .. => err "a function that returns an array (C17 6.7.6.3p1)"
    | _ => pure ()
    let params ← inScope (elabParams n ps)
    let params := match params with
      | [(none, { ty := .void, const := false, volatile := false })] => []
      | ps => ps
    if params.any fun (_, pt) => pt.ty == .void then err "a parameter of type void (C17 6.7.6.3p10)"
    let isFloat : CType → Bool
      | .float _ => true
      | _ => false
    if isFloat t.ty || params.any (fun (_, pt) => isFloat pt.ty) then
      err "functions with floating-point parameters or results are not supported"
    let fty : CType := .function t.ty (params.map (·.2.ty)) false
    let r ← elabDirect n { ty := fty } d
    return if Parse.isJustName d then { r with params := some params } else r

/-- The parameters of a function declarator, their types adjusted
(§6.7.6.3p7–p8). -/
def elabParams : Nat → List Ast.Param → E (List (Option String × QType))
  | 0, _ => err "elaboration: out of fuel"
  | _, [] => return []
  | n + 1, .mk ss d :: rest => do
    let info ← elabSpecs n ss
    match info.storage with
    | none | some "register" => pure ()
    | some k => err s!"the storage-class specifier '{k}' in a parameter declaration (C17 6.7.6.3p2)"
    let di ← elabDeclarator n info.ty d
    return (di.name, adjustParam di.ty) :: (← elabParams n rest)

/-- The arguments of a call, converted to the parameter types as if by
assignment (§6.5.2.2p7). -/
def elabArgs : Nat → List Ast.Expr → List CType → Nat → E (List Expr)
  | 0, _, _, _ => err "elaboration: out of fuel"
  | _, [], [], _ => return []
  | n + 1, a :: as, p :: ps, i => do
    let v ← rval (← elabExpr n a)
    let e ← convertTo p v s!"argument {i}"
    return e :: (← elabArgs n as ps (i + 1))
  | _, _, _, _ => err "a call with the wrong number of arguments (C17 6.5.2.2p2)"

/-- An expression (§6.5), before lvalue conversion. -/
def elabExpr : Nat → Ast.Expr → E EV
  | 0, _ => err "elaboration: out of fuel"
  | n + 1, e => do
    let dm := (← get).dm
    match e with
    | .ident x =>
      match ← lookupId x with
      | some (.var core t static) =>
        if static then noteRef core
        return { e := .var core, t := t.ty, lv := true, const := t.const, volatile := t.volatile }
      | some (.enumConst v) => return { e := .intConst .int v, t := tInt }
      | some (.func core t) =>
        noteRef core
        return { e := .funcAddr core, t := t, fn := true }
      | some (.typedef _) => err s!"the typedef name '{x}' is used as an expression"
      | none => err s!"'{x}' is not declared (C17 6.5.1p2)"
    | .const (.int v k) => return { e := .intConst k v, t := .int k }
    | .const (.char v k) => return { e := .intConst k v, t := .int k }
    | .const _ => err "floating constants are not supported"
    | .string (.str k vals) =>
      -- §6.4.5p6: an array of static storage duration with the characters and a zero
      let name ← globalName ".str"
      let size := dm.sizeOf k
      let items := (List.range vals.length).zip vals |>.map fun (i, v) =>
        InitItem.int (i * size) k (dm.convert k v)
      let ty : CType := .array (.int k) (vals.length + 1)
      modify fun s => { s with
        objs := s.objs.push { name := name, ty := { ty := ty, const := true }, init := some items } }
      noteRef name
      return { e := .var name, t := ty, lv := true }
    | .string _ => err "elaboration: a string literal without its characters"
    | .paren e => elabExpr n e
    | .index a i =>
      let a ← rval (← elabExpr n a)
      let i ← rval (← elabExpr n i)
      derefEV (← addEV a i)
    | .call f args =>
      let f ← rval (← elabExpr n f)
      match f.t with
      | .pointer _ (.function r ps false) =>
        let as ← elabArgs n args ps 1
        return { e := .call (.function r ps false) f.e as, t := r }
      | t => err s!"a call of an expression of type {t}, not a function (C17 6.5.2.2p1)"
    | .member e arrow f =>
      let v ← (if arrow then do derefEV (← rval (← elabExpr n e)) else elabExpr n e : E EV)
      -- §6.5.2.3p3: a structure value that is not an lvalue (the result of a
      -- call, an assignment, `?:` or a comma) is kept in a temporary object
      -- (§6.2.4p8), whose member the expression designates
      let v ← (match v.lv, v.t with
        | false, .composite .. => do
          if ← hasVolatileMember v.t then
            err s!"the value of an object of type {v.t}, which has a volatile member, is not supported"
          let c ← tempVar v.t
          pure { e := .deref (.comma (.assign v.t (.var c) v.e) (.addrOf (.var c))), t := v.t,
                 lv := true, temp := true }
        | _, _ => pure v : E EV)
      match v.t with
      | .composite k tag =>
        let t ← memberType k tag f
        -- the member has the qualifiers of the structure too (§6.5.2.3p3)
        let (c, vol) ← memberQual k tag f
        return { e := .member v.e k tag f, t := t, lv := true, const := v.const || c,
                 volatile := v.volatile || vol, temp := v.temp }
      | t => err s!"a member of an expression of type {t}, not a structure or union (C17 6.5.2.3p1)"
    | .postfix dec e =>
      let l ← elabExpr n e
      assignOpEV (if dec then .sub else .add) true l { e := .intConst .int 1, t := tInt }
    | .prefix dec e =>
      let l ← elabExpr n e
      assignOpEV (if dec then .sub else .add) false l { e := .intConst .int 1, t := tInt }
    | .compound .. => err "compound literals are not supported"
    | .unary "&" e =>
      let v ← elabExpr n e
      if v.fn then return { e := v.e, t := .pointer {} v.t }
      if !v.lv || v.temp then err "the operand of & is not an lvalue (C17 6.5.3.2p1)"
      return { e := .addrOf v.e, t := .pointer { const := v.const, volatile := v.volatile } v.t }
    | .unary "*" e => derefEV (← rval (← elabExpr n e))
    | .unary "!" e =>
      let v ← rval (← elabExpr n e)
      requireScalar v "the operand of !"
      return { e := .lnot v.e, t := tInt }
    | .unary op e =>
      let v ← rval (← elabExpr n e)
      let k := dm.promote (← kindOf v s!"the operand of {op}")
      let e' := toKind k v
      if op == "+" then return { e := e', t := .int k }
      else if op == "-" then return { e := .unop .neg k e', t := .int k }
      else if op == "~" then return { e := .unop .bnot k e', t := .int k }
      else err s!"elaboration: unknown unary operator {op}"
    | .sizeofE e =>
      -- the operand is not evaluated (§6.5.3.4p2): what it would add to the
      -- program (a string literal's array) is dropped
      let s0 ← get
      let v ← elabExpr n e
      modify fun s => { s with objs := s0.objs, refs := s0.refs }
      if v.fn then err "sizeof a function (C17 6.5.3.4p1)"
      return { e := .intConst (sizeKind dm) (← sizeOf v.t), t := .int (sizeKind dm) }
    | .sizeofT t =>
      let t ← elabTypeName n t
      return { e := .intConst (sizeKind dm) (← sizeOf t.ty), t := .int (sizeKind dm) }
    | .alignofT t =>
      let t ← elabTypeName n t
      return { e := .intConst (sizeKind dm) (← alignOf t.ty), t := .int (sizeKind dm) }
    | .cast tn e =>
      let t := (← elabTypeName n tn).ty
      let v ← rval (← elabExpr n e)
      match t, v.t with
      | .void, _ => return { e := .cast v.t .void v.e, t := .void }
      | .int k, .int _ => return { e := toKind k v, t := t }
      | .int _, .pointer .. => return { e := .cast v.t t v.e, t := t }
      | .pointer q _, .int _ =>
        if ← isNullConst v then
          return { e := .nullPtr t, t := t, nullVoid := isVoidPtr t && q == {} }
        else return { e := .cast v.t t v.e, t := t }
      | .pointer .., .pointer .. =>
        return { e := if v.t == t then v.e else .cast v.t t v.e, t := t }
      | _, _ => err s!"a cast from {v.t} to {t} (C17 6.5.4p2)"
    | .binary op a b =>
      let a ← rval (← elabExpr n a)
      let b ← rval (← elabExpr n b)
      match op with
      | .land | .lor =>
        requireScalar a "an operand of a logical operator"
        requireScalar b "an operand of a logical operator"
        return { e := if op == .land then .logAnd a.e b.e else .logOr a.e b.e, t := tInt }
      | .add => addEV a b
      | .sub =>
        match a.t, b.t with
        | .pointer _ ta, .pointer _ tb =>
          if !compatible ta tb then err s!"subtraction of the pointer types {a.t} and {b.t}"
          let elem ← elemOf a
          let pd := ptrdiffKind dm
          -- the core gives the difference as a `long`
          let d : EV := { e := .ptrDiff elem a.e b.e, t := .int .long }
          return { e := toKind pd d, t := .int pd }
        | .pointer .., .int _ => ptrPlus a b true
        | _, _ => intBinop .sub a b
      | op =>
        match arithOp op, cmpOp op with
        | some aop, _ => intBinop aop a b
        | _, some cop => cmpEV cop a b
        | _, _ => err "elaboration: unknown binary operator"
    | .cond c a b =>
      let c ← rval (← elabExpr n c)
      requireScalar c "the first operand of ?:"
      let a ← rval (← elabExpr n a)
      let b ← rval (← elabExpr n b)
      -- §6.5.15p3, p5, p6
      match a.t, b.t with
      | .int ka, .int kb =>
        let k := dm.commonKind ka kb
        return { e := .cond c.e (toKind k a) (toKind k b), t := .int k }
      | .void, .void => return { e := .cond c.e a.e b.e, t := .void }
      | .pointer qa ta, .pointer qb tb =>
        let q : Quals := { const := qa.const || qb.const, volatile := qa.volatile || qb.volatile }
        let t ← (if a.nullVoid then pure (.pointer q tb)
          else if b.nullVoid then pure (.pointer q ta)
          else if compatible ta tb then pure (.pointer q ta)
          else if (ta == .void && !isFunc tb) || (tb == .void && !isFunc ta) then
            pure (.pointer q .void)
          else err s!"the operands of ?: have the pointer types {a.t} and {b.t} (C17 6.5.15p3)"
          : E CType)
        let conv (v : EV) : Expr :=
          if v.nullVoid then .nullPtr t else if v.t == t then v.e else .cast v.t t v.e
        return { e := .cond c.e (conv a) (conv b), t := t }
      | .pointer .., .int _ =>
        if ← isNullConst b then return { e := .cond c.e a.e (.nullPtr a.t), t := a.t }
        else err "the operands of ?: are a pointer and an integer (C17 6.5.15p3)"
      | .int _, .pointer .. =>
        if ← isNullConst a then return { e := .cond c.e (.nullPtr b.t) b.e, t := b.t }
        else err "the operands of ?: are an integer and a pointer (C17 6.5.15p3)"
      | ta, tb =>
        if ta == tb then return { e := .cond c.e a.e b.e, t := ta }
        else err s!"the operands of ?: have the types {ta} and {tb} (C17 6.5.15p3)"
    | .assign "=" l r =>
      let l ← elabExpr n l
      requireModifiable l
      let r ← rval (← elabExpr n r)
      assignEV l (← convertTo l.t r "assignment")
    | .assign op l r =>
      let l ← elabExpr n l
      let r ← rval (← elabExpr n r)
      match assignArith op with
      | some aop => assignOpEV aop false l r
      | none => err s!"elaboration: unknown assignment operator {op}"
    | .comma a b =>
      let a ← rval (← elabExpr n a)
      let b ← rval (← elabExpr n b)
      return { e := .comma a.e b.e, t := b.t }
end

/-- Fuel for the recursion on syntax trees: more than their depth. -/
def fuel : Nat := 100000

end safecc.Front.Elab
