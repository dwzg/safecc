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
object (§6.2.4p8), but it is no lvalue for `&` or assignment. For a
bit-field (§6.7.2.1p10), `bits` has its first bit and its width in the
array of `unsigned char` that the core expression designates
(`BitField`), and `t` is its declared type. `src` is the expression, where
a conversion of its value may be computed at translation (`arithConv`,
§6.6p2); of an lvalue of a bit-field, that of its structure, where that has
side effects by its form (`Sem.pureE`). `unit` is what an access to a volatile
bit-field accesses (`bitUnit`). -/
structure EV where
  e : Expr
  t : CType
  lv : Bool := false
  const : Bool := false
  volatile : Bool := false
  fn : Bool := false
  nullVoid : Bool := false
  temp : Bool := false
  bits : Option (Nat × Nat) := none
  src : Option Ast.Expr := none
  unit : Option (IntKind × Nat × Nat) := none
  deriving Inhabited

/-- Element `i` of the array `lv` with elements of type `elem`. -/
def elemLv (dm : DataModel) (elem : CType) (lv : Expr) (i : Nat) : Expr :=
  .deref (.ptrAdd elem (.decay lv) (.intConst (ptrdiffKind dm) i))

/-! ## Bit-fields (§6.7.2.1)

A bit-field of width `w` that starts at bit `bit` of an array of
`unsigned char` lies in the bytes `bit / 8` to `(bit + w - 1) / 8`, at
most eight (the layout keeps it inside a unit of its declared type). It is
read by loading these bytes, and written by storing them: a byte it shares
is loaded first, for the bits that stay.

An access to a volatile bit-field (§6.7.3p7: what an access to a volatile object is,
is implementation-defined) is one access to its unit (`bitUnit`): the
aligned sequence of bytes as wide as its declared type that contains it, or a narrower
one if another member lies in that. A read is one load. An assignment evaluates its right
operand, loads the unit, for the bits that stay (they are part of the
same memory location, §3.14p3), and stores it; so do a compound assignment, `++`
and `--`, whose load gives the old value too. A bit-field that fills its unit is
assigned without a load. Where a bit-field crosses the boundary of every narrower
unit, it is accessed through its bytes, each by a volatile access of one byte, in the order of
their addresses. -/

/-- What an access to a volatile bit-field accesses: the widest unit, not wider than
the declared type `k`, at an offset in the structure that is a multiple of its size, that
contains the bit-field and lies in the run of bit-fields, of `len` bytes from the
offset `off` of the structure (`runLen`): no other member has a byte of it. The bit-field
has the first bit `bit` of the run and the width `w`. The unsigned kind of the
unit, its offset in the run, and the first bit of the bit-field in the unit. -/
def bitUnit (dm : DataModel) (off len bit w : Nat) (k : IntKind) : Option (IntKind × Nat × Nat) :=
  [IntKind.ullong, .uint, .ushort, .uchar].findSome? fun uk =>
    let s := dm.sizeOf uk
    let o := (off + bit / 8) / s * s
    if s ≤ dm.sizeOf k ∧ off ≤ o ∧ o + s ≤ off + len ∧ 8 * off + bit + w ≤ 8 * (o + s) then
      some (uk, o - off, 8 * off + bit - 8 * o)
    else none

/-- The unit of the kind `uk` at the byte `o` of the array of `unsigned char` that
`lv` designates. The first one is found without arithmetic on the pointer, which is
undefined for the address of a device (§6.5.6p8). -/
def unitLv (dm : DataModel) (uk : IntKind) (o : Nat) (lv : Expr) : Expr :=
  let uc : CType := .int .uchar
  .deref (.cast (.pointer {} uc) (.pointer {} (.int uk)) (if o == 0 then .decay lv else .ptrAdd uc (.decay lv) (.intConst (ptrdiffKind dm) o)))

/-- The kind in which the bits of a unit of the kind `uk` are computed with. -/
def unitWork (uk : IntKind) : IntKind := if uk == .ullong then .ullong else .uint

/-- The volatile load of a unit, of the kind `unitWork`. -/
def unitLoad (dm : DataModel) (uk : IntKind) (o : Nat) (lv : Expr) : Expr :=
  let v : Expr := .vload (.int uk) (unitLv dm uk o lv)
  if uk == unitWork uk then v else .cast (.int uk) (.int (unitWork uk)) v

/-- The bits of a bit-field of the width `w` from the bit `sh` on of a unit `raw`. -/
def unitField (dm : DataModel) (uk : IntKind) (raw : Expr) (sh w : Nat) : Expr :=
  let wk := unitWork uk
  let x := if sh == 0 then raw else .binop .shr wk raw (.intConst .int sh)
  if w == dm.width wk then x else .binop .band wk x (.intConst wk (2 ^ w - 1))

/-- The type of the value of a bit-field of declared kind `k` and width `w`: the
promoted type (§6.3.1.1p2), as the bit-field has a type of `w` bits
(§6.7.2.1p10), whatever the rank of `k`: for a signed one `int` if it is no wider
than that; for an unsigned one `int` if it is narrower, and `unsigned int` if it
is as wide. A wider bit-field has its declared type (implementation-defined,
§6.7.2.1p5). -/
def bitKind (dm : DataModel) (k : IntKind) (w : Nat) : IntKind :=
  if dm.isSigned k then
    if w ≤ dm.width .int then .int else k
  else if w < dm.width .int then .int
  else if w ≤ dm.width .uint then .uint else k

/-- The unsigned kind in which the bytes of a bit-field are put together:
`unsigned int` if it has room for them, else `unsigned long long`. -/
def bitWork (dm : DataModel) (bit w : Nat) : IntKind :=
  if bit % 8 + w ≤ dm.width .uint then .uint else .ullong

/-- The value of a bit-field of declared kind `k` from its `w` bits `x`,
an expression of kind `wk` less than `2 ^ w`: converted to `bitKind`,
after sign extension if `k` is signed (two's complement, §6.2.6.2p2). -/
def bitValue (dm : DataModel) (wk : IntKind) (x : Expr) (w : Nat) (k : IntKind) : Expr :=
  let rk := bitKind dm k w
  let to (src : IntKind) (e : Expr) : Expr := if src == rk then e else .cast (.int src) (.int rk) e
  if !dm.isSigned k then to wk x
  else
    let sk : IntKind := if wk == .uint then .int else .llong
    if w ≥ dm.width wk then to sk (.cast (.int wk) (.int sk) x)
    else
      let m : Int := 2 ^ (w - 1)
      to sk (.binop .sub sk (.cast (.int wk) (.int sk) (.binop .bxor wk x (.intConst wk m)))
        (.intConst sk m))

/-- Of the bytes of the bit-field at bit `bit`, of width `w`, those with
the numbers `is` (0 is its first byte), put together in the kind
`bitWork`: byte `i` at the bits from `8 * i`, zero for the others. `vol`
makes each read a volatile access. -/
def bitBytes (dm : DataModel) (byte : Nat → Expr) (bit w : Nat) (vol : Bool) (is : List Nat) :
    Expr :=
  let wk := bitWork dm bit w
  let part (i : Nat) : Expr :=
    let lv := byte (bit / 8 + i)
    let b : Expr := .cast (.int .uchar) (.int wk)
      (if vol then .vload (.int .uchar) lv else .load (.int .uchar) lv)
    if i == 0 then b else .binop .shl wk b (.intConst .int (8 * i))
  match is with
  | [] => .intConst wk 0
  | i :: rest => rest.foldl (fun acc j => .binop .bor wk acc (part j)) (part i)

/-- The number of bytes that hold the bit-field at bit `bit` of width `w`. -/
def bitCount (bit w : Nat) : Nat := (bit % 8 + w + 7) / 8

/-- The bits of the bit-field at bit `bit`, of width `w`, from its bytes
put together (`bitBytes`): an expression of kind `bitWork` less than
`2 ^ w`. -/
def bitField (dm : DataModel) (raw : Expr) (bit w : Nat) : Expr :=
  let wk := bitWork dm bit w
  let sh := bit % 8
  let n := bitCount bit w
  let shifted := if sh == 0 then raw else .binop .shr wk raw (.intConst .int sh)
  if sh + w == 8 * n && n * 8 == dm.width wk && sh == 0 then shifted
  else .binop .band wk shifted (.intConst wk (2 ^ w - 1))

/-- The bits of the bit-field at bit `bit`, of width `w`, in the bytes that
`byte` designates: an expression of kind `bitWork` less than `2 ^ w`. -/
def bitLoad (dm : DataModel) (byte : Nat → Expr) (bit w : Nat) (vol : Bool := false) : Expr :=
  bitField dm (bitBytes dm byte bit w vol (List.range (bitCount bit w))) bit w

/-- The assignments that store `us` in the bit-field at bit `bit`, of
width `w`: `us` is an expression of kind `bitWork` without effects, the
new bits at their place in the bytes of the bit-field (shifted left by
`bit % 8`) and zero elsewhere. -/
def bitStores (dm : DataModel) (byte : Nat → Expr) (bit w : Nat) (us : Expr) : List Expr :=
  let wk := bitWork dm bit w
  let sh := bit % 8
  let n := (sh + w + 7) / 8
  (List.range n).map fun i =>
    let lo := max sh (8 * i) - 8 * i
    let hi := min (sh + w) (8 * i + 8) - 8 * i
    let lv := byte (bit / 8 + i)
    let piece : Expr := if i == 0 then us else .binop .shr wk us (.intConst .int (8 * i))
    let uc (e : Expr) : Expr := .cast (.int wk) (.int .uchar) e
    if lo == 0 && hi == 8 then .assign (.int .uchar) lv (uc piece)
    else
      let mask : Int := 2 ^ hi - 2 ^ lo
      let keep : Expr := .binop .band wk (.cast (.int .uchar) (.int wk) (.load (.int .uchar) lv))
        (.intConst wk (255 - mask))
      .assign (.int .uchar) lv (uc (.binop .bor wk keep (.binop .band wk piece (.intConst wk mask))))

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

/-- Whether a core expression is an integer constant expression
(§6.6p6): integer constants (to which the elaborator folds enumeration
constants, character constants and `sizeof`, §6.6p6) and the integer
operators and casts from an integer type to an integer type on them. An
address constant (§6.6p9) is none, nor is an integer cast from one, as
in `(int)(char *)0` or `!&x`: their operands are not those of §6.6p6. A
floating constant cast to an integer type is left out: such a constant
expression is not taken for a null pointer constant. -/
def iceExpr : Expr → Bool
  | .intConst .. => true
  | .unop _ _ e | .lnot e => iceExpr e
  | .cast (.int _) (.int _) e => iceExpr e
  | .binop _ _ a b | .cmp _ _ a b | .logAnd a b | .logOr a b => iceExpr a && iceExpr b
  | .cond c a b => iceExpr c && iceExpr a && iceExpr b
  | _ => false

/-- Whether a core expression designates no object and no function and
calls nothing: if it is a constant expression (§6.6), what it evaluates
to does not depend on where the objects and the functions are. -/
def closedConst : Expr → Bool
  | .intConst .. | .nullPtr _ => true
  | .deref e | .addrOf e | .decay e | .unop _ _ e | .lnot e | .cast _ _ e
  | .member e _ _ _ => closedConst e
  | .binop _ _ a b | .cmp _ _ a b | .ptrAdd _ a b | .logAnd a b | .logOr a b =>
    closedConst a && closedConst b
  | .cond c a b => closedConst c && closedConst a && closedConst b
  | _ => false

/-- Whether an expression is a null pointer constant (§6.3.2.3p3): an
integer constant expression (`iceExpr`, §6.6p6) with the value 0, or
such an expression cast to `void *` (`nullVoid`). -/
def isNullConst (v : EV) : E Bool := do
  if v.nullVoid then return true
  return iceExpr v.e && (← intConstOf v) == some 0

/-- A new object of the current function for a value the elaborator has
to keep: declared in the innermost block. Its name is one that a program may
not use (§7.1.3p1), so that the safe profile knows it (`Safe.ownName`). -/
def tempVar (t : CType) : E Ident := do
  let c ← localName "__safecc_tmp"
  let s ← get
  match s.blocks with
  | b :: bs => set { s with blocks := (b ++ [(c, t)]) :: bs }
  | [] => err "an expression that needs a temporary object outside a function"
  return c

/-- The elaborator's own object for a value that it computes and uses at
once, between two points of the evaluation where no expression of the
source is evaluated and no function is called: the new value of a
bit-field that an assignment stores (`bitAssign`), converted to the
object's type. One object serves the function: no two such values are kept
at the same time (§5.1.2.3p6: what it holds is not observable). It is an automatic object
(§6.2.4p5), so a function that is called, or a handler that interrupts this one (§5.2.3), has one of its own.
`Ast.valueDecls` declares it in the functions that may need it; in another this is a temporary object
(`tempVar`). Outside the functions no expression that needs it is evaluated (§6.6p3, §6.5.3.4p2). -/
def scratchVar : E Ident := do
  match ← lookupId scratchName with
  | some (.var c _ _) => return c
  | _ => if (← get).blocks.isEmpty then return scratchName else tempVar (.int .ullong)

/-- Whether evaluating a core lvalue twice is the same as evaluating it
once: it names an object, or a member of one. -/
def simpleLv : Expr → Bool
  | .var _ => true
  | .member e _ _ _ => simpleLv e
  | _ => false

/-- Whether a core expression has no effects and calls no function, so
that evaluating it again, with nothing stored in between, gives the same
again. -/
def effectFree : Expr → Bool
  | .intConst .. | .nullPtr _ | .var _ | .funcAddr _ => true
  | .deref e | .member e _ _ _ | .load _ e | .addrOf e | .decay e | .unop _ _ e | .lnot e
  | .cast _ _ e => effectFree e
  | .binop _ _ a b | .cmp _ _ a b | .ptrCmp _ a b | .ptrAdd _ a b | .ptrDiff _ a b
  | .logAnd a b | .logOr a b => effectFree a && effectFree b
  | .cond c a b => effectFree c && effectFree a && effectFree b
  | _ => false

/-- Whether a core expression has no effects and reads no object, so that it
gives the same however often it is evaluated, whatever is stored in between:
the address of an object, or of an element or a member of one at a fixed
place in it. -/
def fixedLv : Expr → Bool
  | .intConst .. | .nullPtr _ | .var _ | .funcAddr _ => true
  | .deref e | .member e _ _ _ | .addrOf e | .decay e | .cast _ _ e => fixedLv e
  | .ptrAdd _ a b => fixedLv a && fixedLv b
  | _ => false

/-- For the safe profile: as `effectFree`, but a comma operator may be in the
expression, that checks a pointer (`nullGuard`). -/
def guardFree : Expr → Bool
  | .intConst .. | .nullPtr _ | .var _ | .funcAddr _ => true
  | .deref e | .member e _ _ _ | .load _ e | .addrOf e | .decay e | .unop _ _ e | .lnot e
  | .cast _ _ e => guardFree e
  | .binop _ _ a b | .cmp _ _ a b | .ptrCmp _ a b | .ptrAdd _ a b | .ptrDiff _ a b
  | .logAnd a b | .logOr a b | .comma a b => guardFree a && guardFree b
  | .cond c a b => guardFree c && guardFree a && guardFree b
  | _ => false

/-- The elaborator's object of the name `pn` for an address (`placeNm`), if it
is there, for an assignment to the bit-field `l` that keeps it there, by its way
(`Sem.bfWay`). -/
def bitPlace (l : EV) (way : Sem.LvWay) (pn : String) : E (Option Ident) := do
  if (way == .after || way == .before) && (!l.volatile || l.unit.isSome) then
    match ← lookupId pn with
    | some (.var c _ _) => pure (some c)
    | _ => pure none
  else pure none

/-- An lvalue for `l` that may be evaluated more than once: `l.e` if it
is simple; else the address of `l.e` is kept in a temporary object, by
the assignment that is returned to be evaluated first. -/
def onceLv (l : EV) : E (Option Expr × Expr) := do
  if simpleLv l.e then return (none, l.e)
  let pt : CType := .pointer { const := l.const, volatile := l.volatile } l.t
  let c ← tempVar pt
  return (some (.assign pt (.var c) (.addrOf l.e)), .deref (.load pt (.var c)))

/-- `e` after what `onceLv` asks to evaluate first. -/
def afterPre (pre : Option Expr) (e : Expr) : Expr :=
  match pre with
  | some a => .comma a e
  | none => e

/-- A call of the function `name` for floating arithmetic
(`safecc.Front.Elab.Fp`), or its value if the arguments are constants
(§6.6p5). A constant of type `long double` is the call that makes it
from the halves of its encoding (`ldConst`). -/
def fpCall (name : String) (ret : CType) (ps : List CType) (args : List Expr) : E Expr := do
  let e : Expr := .call (.function ret ps false) (.funcAddr (Fp.pre ++ name)) args
  match ← cval e with
  | some (.int k v) => return .intConst k v
  | some (.quad b) =>
    return .call (.function (.float .longDouble) [.int .ullong, .int .ullong] false)
      (.funcAddr (Fp.pre ++ "mk128"))
      [.intConst .ullong (b % 2 ^ 64 : Nat), .intConst .ullong (b / 2 ^ 64 : Nat)]
  | _ => return e

/-- The constant of type `long double` with the encoding `bits`. -/
def ldConst (bits : Nat) : Expr :=
  .call (.function (Fp.coreTy (.float .longDouble)) [.int .ullong, .int .ullong] false)
    (.funcAddr (Fp.pre ++ "mk128"))
    [.intConst .ullong (bits % 2 ^ 64 : Nat), .intConst .ullong (bits / 2 ^ 64 : Nat)]

/-- Half `i` (0 the low one, 1 the high one) of the encoding of the
`long double` object, of type `t`, that the core lvalue `lv` designates:
an `unsigned long long`, as the core program has it (`Fp.ldDef`). -/
def ldHalf (dm : DataModel) (t : CType) (lv : Expr) (i : Nat) : Expr :=
  let p : Expr := .cast (.pointer {} t) (.pointer {} (.int .ullong)) (.addrOf lv)
  .deref (if i == 0 then p else .ptrAdd (.int .ullong) p (.intConst (ptrdiffKind dm) i))

/-- The value of the volatile object of the type `t`, `long double`, that the core lvalue `lv`,
without effects, designates: its two halves are read, the low one first, by one access each
(§6.7.3p7, implementation-defined). -/
def ldLoad (dm : DataModel) (t : CType) (lv : Expr) : Expr :=
  .call (.function (Fp.coreTy t) [.int .ullong, .int .ullong] false) (.funcAddr (Fp.pre ++ "mk128"))
    [.vload (.int .ullong) (ldHalf dm t lv 0), .vload (.int .ullong) (ldHalf dm t lv 1)]

/-- The member `m` of the structure or union that `e` gives, by the core lvalue
`b`, which notes `e` for a bit-field, if `e` has side effects by its form or `b`
is not to be evaluated twice (`EV.src`, `effectFree`): the bytes of the bit-field
are accessed one after the other. In the safe profile `b` may check a pointer
(`nullGuard`), so that the same operands are marked with the checks and without. -/
def markSrc (e : Ast.Expr) (b : Expr) (m : EV) : E EV := do
  let free := effectFree b || ((← get).guard && guardFree b)
  return if m.bits.isSome && !(Sem.pureE e && free) then { m with src := some e } else m

/-- Lvalue conversion, array-to-pointer conversion and
function-to-pointer conversion (§6.3.2.1p2–p4). -/
def rval (v : EV) : E EV := do
  if v.fn then return { e := v.e, t := .pointer {} v.t }
  if !v.lv then return v
  match v.bits, v.t with
  | some (bit, w), .int k =>
    let dm := (← get).dm
    let uc : CType := .int .uchar
    let rk := bitKind dm k w
    if let some (uk, o, sh) := v.unit then
      return { e := bitValue dm (unitWork uk) (unitField dm uk (unitLoad dm uk o v.e) sh w) w k, t := .int rk }
    -- the lvalue has side effects (`EV.src`): it is evaluated once, and the
    -- address of its bytes kept in the elaborator's object for it
    let pl : Option Ident ← (if v.src.isSome then bitPlace v .after placeName else pure none)
    if let some c := pl then
      let pt : CType := .pointer {} uc
      return { e := .comma (.assign pt (.var c) (.decay v.e))
                 (bitValue dm (bitWork dm bit w)
                   (bitLoad dm (fun i => elemLv dm uc (.deref (.load pt (.var c))) i) bit w false) w k),
               t := .int rk }
    if effectFree v.e || bit % 8 + w ≤ 8 then
      let byte (i : Nat) : Expr := elemLv dm uc v.e i
      return { e := bitValue dm (bitWork dm bit w) (bitLoad dm byte bit w v.volatile) w k,
               t := .int rk }
    -- the lvalue has no effects, and nothing is stored between its evaluations
    else if (← get).guard && guardFree v.e then
      let byte (i : Nat) : Expr := elemLv dm uc v.e i
      return { e := bitValue dm (bitWork dm bit w) (bitLoad dm byte bit w v.volatile) w k,
               t := .int rk }
    else
      -- the lvalue is evaluated once: the address of its bytes is kept
      let pt : CType := .pointer {} uc
      let c ← tempVar pt
      let byte (i : Nat) : Expr :=
        .deref (.ptrAdd uc (.load pt (.var c)) (.intConst (ptrdiffKind dm) i))
      return { e := .comma (.assign pt (.var c) (.decay v.e))
                 (bitValue dm (bitWork dm bit w) (bitLoad dm byte bit w v.volatile) w k),
               t := .int rk }
  | _, _ => pure ()
  match v.t with
  | .array elem _ =>
    return { e := .decay v.e, t := .pointer { const := v.const, volatile := v.volatile } elem }
  | .int _ | .pointer .. =>
    return { e := if v.volatile then .vload v.t v.e else .load v.t v.e, t := v.t }
  | .composite .. =>
    if !(← isComplete v.t) then err s!"an object of the incomplete type {v.t} has no value"
    -- §6.7.3p7, implementation-defined: the value of a structure or union
    -- as a whole is read from its bytes; that is no access to a volatile
    -- member, or to the object if it is volatile itself
    return { e := .load v.t v.e, t := v.t }
  | .float k =>
    -- the encoding is read (`safecc.Front.Elab.Fp`)
    match Fp.repr k with
    | some rk => return { e := if v.volatile then .vload (.int rk) v.e else .load v.t v.e, t := v.t }
    | none =>
      if !v.volatile then return { e := .load v.t v.e, t := v.t }
      -- a volatile `long double` is read as its two halves, the low one
      -- first (§6.7.3p7, implementation-defined)
      let dm := (← get).dm
      -- an lvalue without effects is evaluated for each half
      if effectFree v.e then return { e := ldLoad dm v.t v.e, t := v.t }
      let (pre, lv) ← onceLv v
      return { e := afterPre pre (ldLoad dm v.t lv), t := v.t }
  | _ => err s!"an object of type {v.t} has no value"

/-- An integer expression converted to kind `k` (§6.3.1.3). -/
def toKind (k : IntKind) (v : EV) : Expr :=
  if v.t == .int k then v.e else .cast v.t (.int k) v.e

def kindOf (v : EV) (what : String) : E IntKind :=
  match v.t with
  | .int k => pure k
  | t => err s!"{what} has type {t}, not an integer type"

/-! ## Floating types

A value of a floating type is, in the core program, the integer of its
encoding, and an operation on it is a call (`safecc.Front.Elab.Fp`). -/

/-- For a floating type: the size in the names of its functions, its
letter there, and the type of its values in the calls: the type of the core
program that holds the encoding (`Fp.coreTy`). -/
def fpInfo (fk : FloatKind) : E (String × String × CType) :=
  match fk with
  | .float => pure ("32", "f", .int .uint)
  | .double => pure ("64", "d", .int .ullong)
  | .longDouble => pure ("128", "q", Fp.coreTy (.float .longDouble))

/-- A constant that is computed at translation (`Sem.fcVal`, §6.6p2, p8):
of a floating type, the integer of its encoding. -/
def cstE : Sem.CstV → E Expr
  | .int k x => return .intConst k x
  | .flt .float b => return .intConst .uint b
  | .flt .double b => return .intConst .ullong b
  | .flt .longDouble b => return ldConst b

/-- A call of the function `name` for floating arithmetic
(`safecc.Front.Elab.Fp`), which works on the encodings. -/
def fpEmit (name : String) (ret : CType) (ps : List CType) (args : List Expr) : Expr :=
  .call (.function (Fp.coreTy ret) (ps.map Fp.coreTy) false) (.funcAddr (Fp.pre ++ name)) args

/-- The conversion of the value `v` of an arithmetic type to the
arithmetic type `dst` (§6.3.1.2–§6.3.1.5). From a floating type to an
integer type other than `_Bool` the fraction is discarded; the value goes
through `long long`, or `unsigned long long` for a type that has values
beyond it. Where the type does not have the integral part the behaviour is
undefined (§6.3.1.4p1), and the function that is called
divides by zero (`Fp.limPos`, `Fp.limNeg`): with run-time checks that
ends the program.
Where `c` is the value of the operand, a constant, the
conversion is computed here (§6.6p2). -/
def arithConvC (dst : CType) (v : EV) (c : Option Sem.CstV) : E Expr := do
  let dm := (← get).dm
  if dst == v.t then return v.e
  match c.bind (·.conv dm dst) with
  | some c => cstE c
  | none =>
  match dst, v.t with
  | .int k, .int _ => return toKind k v
  | .float fk, .int k =>
    let (_, c, R) ← fpInfo fk
    if dm.isSigned k then return fpEmit ("i2" ++ c) R [.int .llong] [toKind .llong v]
    else return fpEmit ("u2" ++ c) R [.int .ullong] [toKind .ullong v]
  | .int k, .float fk =>
    let (sz, c, R) ← fpInfo fk
    if k == .bool then
      return .cast tInt dst (fpEmit ("nz" ++ sz) tInt [R] [v.e])
    else if fk == .longDouble then
      let U : CType := .int .ullong
      let ps := Fp.limPos (Fp.format fk) (dm.isSigned k) (dm.width k)
      let ng := Fp.limNeg (Fp.format fk) (dm.isSigned k) (dm.width k)
      let args := [v.e, .intConst .ullong (ps / 2 ^ 64 : Nat), .intConst .ullong (ng / 2 ^ 64 : Nat),
        .intConst .ullong (ng % 2 ^ 64 : Nat)]
      if dm.isSigned k || dm.width k < 64 then
        return toKind k { e := fpEmit "q2ic" (.int .llong) [R, U, U, U] args, t := .int .llong }
      else
        return toKind k { e := fpEmit "q2uc" U [R, U, U, U] args, t := U }
    else
      let bk : IntKind := if fk == .float then .uint else .ullong
      let args := [v.e, .intConst bk (Fp.limPos (Fp.format fk) (dm.isSigned k) (dm.width k)),
        .intConst bk (Fp.limNeg (Fp.format fk) (dm.isSigned k) (dm.width k))]
      if dm.isSigned k || dm.width k < 64 then
        return toKind k { e := fpEmit (c ++ "2ic") (.int .llong) [R, R, R] args, t := .int .llong }
      else
        return toKind k { e := fpEmit (c ++ "2uc") (.int .ullong) [R, R, R] args, t := .int .ullong }
  | .float a, .float b =>
    let (_, ca, Ra) ← fpInfo a
    let (_, cb, Rb) ← fpInfo b
    return fpEmit (cb ++ "2" ++ ca) Ra [Rb] [v.e]
  | _, _ => err s!"a value of type {v.t} is not converted to {dst}"

/-- `arithConvC` for an operand whose expression says whether it is a
constant (`EV.src`). -/
def arithConv (dst : CType) (v : EV) : E Expr := do
  let dm := (← get).dm
  arithConvC dst v (v.src.bind (Sem.fcVal dm))

/-- Whether the floating value `v` compares unequal to 0 (§6.5.3.3p5,
§6.5.13p3, §6.5.14p3, §6.5.15p4, §6.8.4.1p2, §6.8.5p4). -/
def fpTruth (v : EV) : E Expr :=
  match v.t with
  | .float fk => do
    let (sz, _, R) ← fpInfo fk
    return fpEmit ("nz" ++ sz) tInt [R] [v.e]
  | _ => return v.e

/-- The value of the scalar `v` where it is compared with zero: the
operand of `!`, `&&`, `||`, the first of `?:`, a controlling expression
(§6.5.3.3p5, §6.5.13p3, §6.5.14p3, §6.5.15p4, §6.8.4.1p2, §6.8.5p4). -/
def truth (v : EV) : E Expr := do
  match v.t with
  | .float _ => fpTruth v
  -- for the safe profile, a pointer is compared with a null pointer, as the
  -- standard says (`safecc.Safe.nullTest`)
  | .pointer .. => if (← get).guard then return .ptrCmp .ne v.e (.nullPtr v.t) else return v.e
  | _ => return v.e

/-- The common real type of two arithmetic types (§6.3.1.8p1). -/
def commonType (a b : CType) : E CType := do
  match a, b with
  | .int ka, .int kb => return .int ((← get).dm.commonKind ka kb)
  | .float x, .float y =>
    return .float (if x == .longDouble || y == .longDouble then .longDouble
      else if x == .double || y == .double then .double else .float)
  | .float x, .int _ | .int _, .float x => return .float x
  | _, _ => err s!"operands of the types {a} and {b}, which are not both arithmetic types"

/-- `-v` for a floating `v` (§6.5.3.3p3): the sign bit of the encoding
changes. -/
def fpNegC (v : EV) (c : Option Sem.CstV) : E EV := do
  let dm := (← get).dm
  match c.bind (·.neg dm) with
  | some c => return { e := ← cstE c, t := v.t }
  | none =>
  match v.t with
  | .float .longDouble => return { e := fpEmit "neg128" v.t [v.t] [v.e], t := v.t }
  | .float .float => return { e := .binop .bxor .uint v.e (.intConst .uint (2 ^ 31)), t := v.t }
  | .float .double => return { e := .binop .bxor .ullong v.e (.intConst .ullong (2 ^ 63)), t := v.t }
  | _ => err "elaboration: fpNeg"

/-- The type of a function that returns `r` and is declared without a
prototype (`r f()`, §6.7.6.3p14): nothing is said about its parameters.
No function with a prototype has a variable number of arguments and no
named parameter (§6.7.6.3), so its core type is free for this. The core
program has it in pointer types only; a call has the type its arguments
give it. -/
def noProto (r : CType) : CType := .function r [] true

def isNoProto : CType → Bool
  | .function _ [] true => true
  | _ => false

/-- Whether `e` is the address of a function by its name and `t` a type of pointers to functions: converted to `t` it is
the same pointer (§6.3.2.3p8), so that a call through it is one of a function the program names. -/
def namesFn (t : CType) (e : Expr) : Bool :=
  match t, e with
  | .pointer _ (.function ..), .funcAddr _ => true
  | _, _ => false

/-- The type of an argument after the default argument promotions
(§6.5.2.2p6): the integer promotions, and `float` to `double`. -/
def promoteArg (dm : DataModel) : CType → CType
  | .int k => .int (dm.promote k)
  | .float .float => .float .double
  | t => t

mutual
/-- The composite type of two compatible types (§6.2.7p3): an array has the
size that one of them says, a function the parameters of the type with a
prototype, and what the types are derived from is composite in turn. -/
def compositeTy : CType → CType → CType
  | .array a n, .array b m => .array (compositeTy a b) (if n == 0 then m else n)
  | .pointer q a, .pointer _ b => .pointer q (compositeTy a b)
  | .function r ps v, .function r' ps' v' =>
    if ps.isEmpty && v then .function (compositeTy r r') ps' v'
    else if ps'.isEmpty && v' then .function (compositeTy r r') ps v
    else .function (compositeTy r r') (compositeTys ps ps') v
  | a, _ => a

/-- The composite types of the parameters (§6.2.7p3). -/
def compositeTys : List CType → List CType → List CType
  | a :: as, b :: bs => compositeTy a b :: compositeTys as bs
  | as, _ => as
end

mutual
theorem compositeTy_self : ∀ t : CType, compositeTy t t = t
  | .void | .int _ | .float _ | .composite .. => by simp [compositeTy]
  | .array t n => by simp [compositeTy, compositeTy_self t]
  | .pointer _ t => by simp [compositeTy, compositeTy_self t]
  | .function r ps v => by simp [compositeTy, compositeTy_self r, compositeTys_self ps]

theorem compositeTys_self : ∀ ts : List CType, compositeTys ts ts = ts
  | [] => by simp [compositeTys]
  | t :: ts => by simp [compositeTys, compositeTy_self t, compositeTys_self ts]
end

/-- Conversion as if by assignment to an object of type `dst`
(§6.5.16.1p1–p2), of an expression that is not an lvalue. -/
def convertTo (dst : CType) (v : EV) (what : String) : E Expr := do
  match dst, v.t with
  | .int k, .int _ => return toKind k v
  | .int _, .float _ | .float _, .int _ | .float _, .float _ => arithConv dst v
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

/-- The argument `v` of a call without a prototype for a parameter of the type `p`, with
the type that the call gives the parameter, where it is not passed as by assignment. An
argument of another type makes the call undefined if it is executed (`oldFits`, §6.5.2.2p6):
it is passed as it is, and the call has another type than the function (§6.5.2.2p9). But where
one type is signed and the other the corresponding unsigned one, the call is defined for a
value that both have (§6.5.2.2p6), which is not negative in the signed type. A
pointer to a qualified character type may be passed for one to an unqualified type
(§6.5.2.2p6), which an assignment does not allow (§6.5.16.1p1). -/
def oldArg (p : CType) (v : EV) : Option (CType × Expr) :=
  if v.t == .void then none
  else if !oldFits p v.t then
    match p, v.t with
    | .int a, .int b =>
      -- the types are the signed and the unsigned type of one rank: `v` in the
      -- signed one, shifted by 0, which is undefined for a negative value (§6.5.7p4)
      let k : IntKind → IntKind := fun k => if selfPromoting (.int k) then k else .int
      match [IntKind.int, .long, .llong].find? fun s => s.toUnsigned == (k a).toUnsigned with
      | some s =>
        if (k a).toUnsigned == (k b).toUnsigned then
          some (p, toKind a { e := .binop .shl s (toKind s v) (.intConst s 0), t := .int s })
        else some (v.t, v.e)
      | none => some (v.t, v.e)
    | _, _ => some (v.t, v.e)
  else match p, v.t with
    | .pointer q _, .pointer r _ =>
      if (r.const && !q.const) || (r.volatile && !q.volatile) then some (p, .cast v.t p v.e) else none
    | _, _ => none

/-- The value `v` of the argument `a` converted to the type `p` of its parameter, as if by
assignment (§6.5.2.2p7), or with `o` passed without a prototype (`oldArg`, §6.5.2.2p6), and the
type of the parameter that the call has. -/
def convertArg (o : Bool) (p : CType) (v : EV) (a : Ast.Expr) (what : String) : E (CType × Expr) :=
  match (if o then oldArg p v else none) with
  | some r => pure r
  | none => do return (p, ← convertTo p { v with src := some a } what)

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
specifier if any (other than `_Thread_local`, which may stand with
`static` or `extern`, §6.7.1p2), and the function specifiers. -/
structure SpecInfo where
  ty : QType
  storage : Option String := none
  threadLocal : Bool := false
  /-- The strictest alignment of the alignment specifiers (§6.7.5p6), or
  0 if there is none or they are `_Alignas(0)`. -/
  align : Nat := 0
  /-- Whether there is an alignment specifier, `_Alignas(0)` too, which has
  no effect (§6.7.5p6) but may not stand where none may (§6.7.5p2). -/
  alignas : Bool := false
  isInline : Bool := false
  noreturn : Bool := false

/-- An elaborated declarator: the identifier, if any, its type, and, if
the identifier is declared as a function, its parameters. -/
structure DeclInfo where
  name : Option String
  ty : QType
  params : Option (List (Option String × QType)) := none
  /-- The parameters declared with `__counted_by`, by their positions
  (`FunSig.counts`). -/
  counts : List (Nat × Nat) := []
  /-- What the declarations of the parameters declare besides them, tags and
  enumeration constants. In a function definition their scope is the body's
  (§6.2.1p4); elsewhere it ends with the declarator. -/
  scope : Scope := {}

/-- A new tag for the core program, for a type of kind `kind` with the
source tag `x`. -/
def newCoreTag (x : String) (kind : CompositeKind := .struct) : E String := do
  let s ← get
  let (c, i) := freshFrom x (fun c => s.coreTags.contains c) (s.coreTags.length + 1)
    ((s.tagNext.lookup x).getD 0)
  set { s with coreTags := c :: s.coreTags, tagSrc := (c, kind, x, s.unit) :: s.tagSrc,
               tagNext := (x, i + 1) :: s.tagNext.filter (·.1 != x) }
  return c

/-- A new tag for the core program, for a type of kind `kind` with the
source tag `x` declared in block scope, in prototype scope or without a
tag: `blockTag` of the number of such types before it. -/
def newBlockTag (x : String) (kind : CompositeKind := .struct) : E String := do
  let s ← get
  let c := blockTag x s.tagCount
  if s.coreTags.contains c || s.tenv.any (·.decl.tag == c) || s.memberQuals.any (·.1.2.1 == c) then
    err s!"elaboration: the tag {c} is taken"
  set { s with coreTags := c :: s.coreTags, tagSrc := (c, kind, x, s.unit) :: s.tagSrc,
               tagCount := s.tagCount + 1 }
  return c

/-- A new tag for the core program, for a type of kind `kind` with the
source tag `x`: `newCoreTag` at file scope, `newBlockTag` elsewhere. -/
def newTag (x : String) (kind : CompositeKind := .struct) : E String := do
  if (← atFileScope) then newCoreTag x kind else newBlockTag x kind

/-- The type of the core object for an object of type `t` that is
declared with the alignment `a` (`_Alignas`, §6.7.5): `t`, or if `a` is
stricter than the alignment of `t`, a structure with one member of type
`t` and the least alignment `a` (`CompositeDef.align`). The object is at
the start of the structure, so the core lvalue that names the one names
the other. -/
def alignedType (t : CType) (a : Nat) : E CType := do
  if a ≤ (← alignOf t) then return t
  let s ← get
  match s.aligned.lookup (t, a) with
  | some tag => return .composite .struct tag
  | none =>
    let tag ← newCoreTag s!".align{a}"
    let d : CompositeDef := { kind := .struct, tag := tag, members := [{ name := "v", ty := t }], align := a }
    let s ← get
    match TypeEnv.define s.dm s.tenv d with
    | some tenv =>
      set { s with tenv := tenv, composites := s.composites.push d,
                   aligned := ((t, a), tag) :: s.aligned }
      return .composite .struct tag
    | none => err s!"elaboration: an object of type {t} with the alignment {a}"

/-- The type of the core object for an automatic object of the complete type
`t` that is declared with the alignment `a` (§6.7.5p6), as `alignedType`, but
of a type of its own (`newBlockTag`); or `none`, if the alignment is not
stricter than that of `t`, or `t` is not complete. -/
def padType (t : CType) (a : Nat) : E (Option CType) := do
  let s ← get
  match sizeAlign s.dm s.tenv t with
  | none => return none
  | some (_, b) =>
    if a ≤ b then return none
    let tag ← newBlockTag (padTag a)
    let s ← get
    match TypeEnv.define s.dm s.tenv (padDef tag t a) with
    | some E =>
      set { s with tenv := E, composites := s.composites.push (padDef tag t a) }
      return some (.composite .struct tag)
    | none => err s!"elaboration: an object of type {t} with the alignment {a}"

/-- §6.7.5p4: an alignment specifier does not ask for less than the type
`t` of `what` needs. An array is aligned as its elements. -/
def checkAlignas (a : Nat) (t : CType) (what : String) : E Unit := do
  if a == 0 then return
  let rec elem : CType → CType
    | .array e _ => elem e
    | t => t
  if !(← isComplete (elem t)) then return
  let need ← alignOf (elem t)
  if a < need then
    err s!"{what} is declared with the alignment {a}, less than the {need} of its type \
      (C17 6.7.5p4)"

/-- The member `f` of a structure or union type: its type. -/
def memberType (k : CompositeKind) (tag f : String) : E CType := do
  match memberOffset? (← get).tenv k tag f with
  | some (_, t) => return t
  | none =>
    if ((← get).tenv.find? k tag).isNone then err s!"the type {CType.composite k tag} is incomplete"
    else err s!"{CType.composite k tag} has no member '{f}'"

/-- A member of a structure or union type as the source has it: a member
of the core type, with its number and its offset there, or a bit-field in
such a member. -/
inductive Field where
  | plain (idx : Nat) (off : Nat) (m : Member)
  | bits (idx : Nat) (off : Nat) (b : BitField)

def Field.name : Field → String
  | .plain _ _ m => m.name
  | .bits _ _ b => b.name

/-- The members of a complete structure or union type, in the order of
their declarations; unnamed bit-fields are no members (§6.7.2.1p12). -/
def St.fields (s : St) (k : CompositeKind) (tag : String) : Option (List Field) :=
  match s.tenv.find? k tag with
  | none => none
  | some ci =>
    let bfs := (s.bitFields.lookup (k, tag)).getD []
    some ((List.range ci.decl.members.length).zip (ci.decl.members.zip ci.offsets) |>.flatMap
      fun (i, m, off) =>
        if isRunMember m.name then (bfs.filter (·.run == m.name)).map (Field.bits i off ·)
        else [Field.plain i off m])

/-- The path to the member `f` of a structure or union type: the members
to select in turn, through anonymous structures and unions, whose members
are members of the type that contains them (§6.7.2.1p13). -/
def memberPath (s : St) : Nat → CompositeKind → String → String → Option (List String)
  | 0, _, _, _ => none
  | n + 1, k, tag, f =>
    match s.fields k tag with
    | none => none
    | some fields =>
      if fields.any (·.name == f) || ((s.flex.lookup (k, tag)).map (·.1)) == some f then some [f]
      else fields.findSome? fun
        | .plain _ _ m =>
          match isAnonMember m.name, m.ty with
          | true, .composite k' tag' => (memberPath s n k' tag' f).map (m.name :: ·)
          | _, _ => none
        | .bits .. => none

/-- The names of the members of a structure or union type, with those of
its anonymous structures and unions (§6.7.2.1p13). -/
def memberNames (s : St) : Nat → CType → List String
  | n + 1, .composite k tag =>
    match s.fields k tag with
    | none => []
    | some fields => (fields.flatMap fun
        | .plain _ _ m => if isAnonMember m.name then memberNames s n m.ty else [m.name]
        | .bits _ _ b => [b.name]) ++ ((s.flex.lookup (k, tag)).map (·.1)).toList
  | _, _ => []

/-- The member `f` of the structure or union `v` (§6.5.2.3): it has the
qualifiers of `v` too (§6.5.2.3p3). -/
def selectMember (v : EV) (f : String) : E EV := do
  match v.t with
  | .composite k tag =>
    let some path := memberPath (← get) fuel k tag f
      | do if ((← get).tenv.find? k tag).isNone then err s!"the type {v.t} is incomplete"
           err s!"{v.t} has no member '{f}'"
    let mut v := v
    for g in path do
      match v.t with
      | .composite k tag =>
        -- §6.7.2.1p18: a flexible array member is an array of unknown
        -- size at its offset; the core type has no member for it
        match (← get).flex.lookup (k, tag) with
        | some (x, elem, c, vol, off) =>
          if x == g then
            let dm := (← get).dm
            let pu : CType := .pointer {} (.int .uchar)
            let addr : Expr := .ptrAdd (.int .uchar) (.cast (.pointer {} v.t) pu (.addrOf v.e))
              (.intConst (ptrdiffKind dm) off)
            v := { e := .deref (.cast pu (.pointer {} elem) addr), t := .array elem 0, lv := true,
                   const := v.const || c, volatile := v.volatile || vol, temp := v.temp }
            continue
        | none => pure ()
        let (c, vol) ← memberQual k tag g
        match ((← get).fields k tag).bind (·.find? (·.name == g)) with
        | some (.plain _ _ m) =>
          v := { e := .member v.e k tag g, t := m.ty, lv := true, const := v.const || c,
                 volatile := v.volatile || vol, temp := v.temp }
        | some (.bits _ _ b) =>
          let dm := (← get).dm
          let unit := match memberOffset? (← get).tenv k tag b.run with
            | some (off, .array _ len) => bitUnit dm off len b.bit b.width b.kind
            | _ => none
          v := { e := .member v.e k tag b.run, t := .int b.kind, lv := true, const := v.const || c,
                 volatile := v.volatile || vol, temp := v.temp, bits := some (b.bit, b.width),
                 unit := if v.volatile || vol then unit else none }
        | none => err "elaboration: no such member"
      | _ => err "elaboration: a member of an object that is no structure"
    return v
  | t => err s!"a member of an expression of type {t}, not a structure or union (C17 6.5.2.3p1)"

/-- For a core expression `e` of the structure or union type `k tag` whose
value is that of an object: an expression that evaluates as `e` does and
gives the address of the object, whose bytes are then the value of `e`.
`none` for other expressions, as a call. -/
def valAddr (k : CompositeKind) (tag : String) : Expr → Option Expr
  | .load (.composite k' tag') lv =>
    if k' = k ∧ tag' = tag then some (.addrOf lv) else none
  | .comma a b => (valAddr k tag b).map (.comma a ·)
  | .cond c a b =>
    match valAddr k tag a, valAddr k tag b with
    | some x, some y => some (.cond c x y)
    | _, _ => none
  | .assign (.composite k' tag') l r =>
    if k' = k ∧ tag' = tag ∧ simpleLv l then
      some (.comma (.assign (.composite k tag) l r) (.addrOf l))
    else none
  | _ => none

mutual
/-- For a core lvalue: the expression that evaluates it, and then `rd` of an
lvalue of the same object that may be evaluated more than once (`simpleLv`).
`none` where it has no such form. -/
def lvRead (rd : Expr → Expr) : Expr → Option Expr
  | .var x => some (rd (.var x))
  | .member e k tag f => lvRead (fun l => rd (.member l k tag f)) e
  | .deref a => adRead rd a
  | _ => none

/-- As `lvRead`, for the address `a` of the object. -/
def adRead (rd : Expr → Expr) : Expr → Option Expr
  | .addrOf lv => lvRead rd lv
  | .comma x a => (adRead rd a).map (.comma x ·)
  | .cond c a b =>
    match adRead rd a, adRead rd b with
    | some x, some y => some (.cond c x y)
    | _, _ => none
  | _ => none
end

/-- The member `f` of the structure or union value `v` that is no lvalue
(§6.5.2.3p3), kept in a temporary object (§6.2.4p8). -/
def tempMember (v : EV) (f : String) : E EV := do
  let c ← tempVar v.t
  selectMember { e := .deref (.comma (.assign v.t (.var c) v.e) (.addrOf (.var c))), t := v.t,
                 lv := true, temp := true } f

/-- The member `f` of the structure or union value `v` that is no lvalue
(§6.5.2.3p3), as of the result of an assignment, `?:` or a comma: a value,
read from the object `v` is the value of (`valAddr`) at once, so before
anything can modify that object. An array member, which is converted to a
pointer into the value (§6.3.2.1p3), a `volatile` member and the member of the
result of a call are those of a temporary object (`tempMember`).
The value of a bit-field, whose bytes are read one by one, is read from
the object where the way to it has a simple end (`lvRead`). -/
def valMember (v : EV) (f : String) : E EV := do
  let a := match v.t with
    | .composite k tag => valAddr k tag v.e
    | _ => none
  match a with
  | some a =>
    let m ← selectMember { e := .deref a, t := v.t, lv := true } f
    match m.t, m.bits, m.volatile with
    | .int kb, some (bit, w), false =>
      let dm := (← get).dm
      match lvRead (fun lv => bitValue dm (bitWork dm bit w)
          (bitLoad dm (fun i => elemLv dm (.int .uchar) lv i) bit w false) w kb) m.e with
      | some e => return { e := e, t := .int (bitKind dm kb w) }
      | none => tempMember v f
    | .int _, none, false | .pointer .., none, false | .composite .., none, false
    | .float _, none, false => rval m
    | _, _, _ => tempMember v f
  | none => tempMember v f

/-! ## Passing arguments

The core language and the compiler pass at most eight arguments, in
registers. A function with more parameters, or with a variable number of
arguments (§6.7.6.3p9), gets its first seven arguments so and the others
in a block: an array of 8-byte slots in an object of the caller, whose
address is the last argument. An argument takes the slots its size
needs, from an even slot if its type is aligned to 16 bytes (`slotAt`).

The type of a function with a variable number of arguments has a last
parameter for that address, of the type `argsTy`. In a definition with at
most seven other parameters it is a parameter like them, with the name
`argsName`; and in a call where `Ast.nameUnit` has put the arguments after
the named ones in the place of its argument (`Ast.Expr.trailing`), it is an
argument like the others. The other cases are those of `callForm` and
`blockPtr`.
This is not the calling convention of the psABI, which matters only
once code that safecc did not compile is linked with the program. -/

/-- The type of a pointer to a slot of a block of arguments: `va_list` in
`<stdarg.h>`. -/
def slotPtr : CType := .pointer {} (.int .ullong)

/-- How many of the parameters `ps` of a function are parameters of the
core function: all of up to eight, or seven and a block for the others
and for the arguments after them (`variadic`). -/
def regParams (ps : List CType) (variadic : Bool) : Nat :=
  if !variadic && ps.length ≤ 8 then ps.length else 7

/-- Whether a function takes a block of arguments. -/
def hasBlock (ps : List CType) (variadic : Bool) : Bool := variadic || ps.length > 8

mutual
/-- A type without the sizes of the arrays that are pointed to in it, and
without the prototypes that a type without one may be compatible with: the
same for all types that are compatible with it (§6.2.7p1). -/
def loose : CType → CType
  | .pointer q t => .pointer q (match loose t with
    | .array e _ => .array e 0
    | .function r ps v => if protoFitsNone ps v then noProto r else .function r ps v
    | u => u)
  | .array t n => .array (loose t) n
  | .function r ps v => .function (loose r) (looses ps) v
  | t => t

def looses : List CType → List CType
  | [] => []
  | t :: ts => loose t :: looses ts
end

/-- The type of the parameter that points to the block of arguments: for a
function with a variable number of them and at most seven parameters
`argsTy`, and otherwise a pointer to a structure without content whose tag, which no program can
write, gives the types of the parameters in the block (`loose`) and says whether
more arguments follow. So functions whose types are not compatible keep
types that differ in the core language, and a call through a pointer of
the wrong type stays the undefined behaviour that the interpreter reports
(§6.5.2.2p9). -/
def blockPtr (ps : List CType) (variadic : Bool) : CType :=
  if variadic && ps.length ≤ 7 then argsTy else
  .pointer {} (.composite .struct
    (".args(" ++ ", ".intercalate ((ps.drop 7).map (toString ∘ loose) ++ if variadic then ["..."] else [])
      ++ ")"))

/-- The type of the core function for a function type of the source. -/
def coreFunType (r : CType) (ps : List CType) (variadic : Bool) : CType :=
  .function r
    (ps.take (regParams ps variadic) ++ if hasBlock ps variadic then [blockPtr ps variadic] else [])
    false

/-- The slots an argument of type `t` takes in a block. -/
def slotsOf (t : CType) : E Nat := do return ((← sizeOf t) + 7) / 8

/-- The slot of an argument of type `t` that follows `off` slots of
other arguments: the next one, or for a type that is aligned to 16 bytes
(`long double`, and what has a member of it) the next even one. A block
with such an argument is aligned to 16 bytes, so the argument is. -/
def slotAt (off : Nat) (t : CType) : E Nat := do
  return if (← alignOf t) > 8 then (off + 1) / 2 * 2 else off

/-- The object of type `t` at slot `off` of the block whose first slot
`base` points to. -/
def slotLv (dm : DataModel) (t : CType) (base : Expr) (off : Nat) : Expr :=
  let p : Expr := if off == 0 then base
    else .ptrAdd (.int .ullong) base (.intConst (ptrdiffKind dm) off)
  .deref (if t == .int .ullong then p else .cast slotPtr (.pointer {} t) p)

/-- Whether the arguments of a call end in those after the named ones as
one argument (`Ast.Expr.trailing`). -/
def endsTrailing (as : List Ast.Expr) : Bool :=
  match as.getLast? with
  | some (.trailing ..) => true
  | _ => false

/-- The arguments of a call one by one: those after the named ones not as
one argument (`Ast.Expr.trailing`). -/
def flatArgs (as : List Ast.Expr) : List Ast.Expr :=
  match as.getLast? with
  | some (.trailing _ bs) => as.dropLast ++ bs
  | _ => as

/-- The arguments of a call of a function with the parameter types `ps`
(`variadic` for a type without a prototype, `noProto`), as the call passes
them, the types of the parameters they are for, and whether there may be
more arguments than parameters. Where the arguments after the named ones
are one argument (`Ast.Expr.trailing`), and the registers hold all, the
call is one of a function with a fixed number of arguments. -/
def callForm (as : List Ast.Expr) (ps : List CType) (variadic : Bool) :
    List Ast.Expr × List CType × Bool :=
  if ps.getLast? = some argsTy then
    if endsTrailing as ∧ as.length = ps.length ∧ ps.length ≤ 8 then (as, ps, variadic)
    else (flatArgs as, ps.dropLast, true)
  else (flatArgs as, ps, variadic)

/-- The assignments that store the arguments `as`, each of its type, in the array of slots `c`,
of which the first `i` are taken (`slotPos`, `slotEnd`). -/
def argStores (dm : DataModel) (E : TypeEnv) (c : Ident) : List (CType × Expr) → Nat → List Expr
  | [], _ => []
  | (t, e) :: as, i =>
    .assign t (.deref (.cast slotPtr (.pointer {} t)
      (.ptrAdd (.int .ullong) (.decay (.var c)) (.intConst (ptrdiffKind dm) (slotPos dm E t i))))) e ::
      argStores dm E c as (slotEnd dm E t i)

/-- The address of a new block of the caller that holds the arguments `as`,
of the type `bt`: an expression that stores them there, one after the
other. -/
def placeArgs (bt : CType) (as : List (CType × Expr)) : E Expr := do
  if as.isEmpty then return .nullPtr bt
  let dm := (← get).dm
  let mut total := 0
  let mut wide := false
  let mut placed : List (Nat × CType × Expr) := []
  for (t, e) in as do
    let off ← slotAt total t
    if (← alignOf t) > 8 then wide := true
    placed := placed ++ [(off, t, e)]
    total := off + (← slotsOf t)
  -- the block is aligned as its strictest argument is
  let blk ← tempVar (← alignedType (.array (.int .ullong) total) (if wide then 16 else 8))
  let base : Expr := .decay (.var blk)
  let stores := placed.map fun (off, t, e) => Expr.assign t (slotLv dm t base off) e
  return stores.foldr (fun st acc => Expr.comma st acc) (.cast slotPtr bt base)

/-- The parameter type for a declared type (§6.7.6.3p7–p8): an array
becomes a pointer to its element, a function a pointer to it. -/
def adjustParam (t : QType) : QType :=
  match t.ty with
  | .array elem _ => { ty := .pointer { const := t.const, volatile := t.volatile } elem }
  | .function .. => { ty := .pointer {} t.ty }
  | _ => t

/-- Whether a direct declarator is the identifier or nothing, perhaps in
parentheses: no type derivation. -/
def bareDecl : Ast.DirectDecl → Bool
  | .ident _ | .none => true
  | .paren (.mk [] (.ident _)) | .paren (.mk [] .none) => true
  | _ => false

mutual
/-- A function definition's declarator without its identifier list, and
the identifiers (§6.9.1p6): the list of the function declarator next to
the name. -/
def stripIdents : Ast.Declarator → Ast.Declarator × Option (List String)
  | .mk ptrs d => let (d, ids) := stripDirectIdents d; (.mk ptrs d, ids)

def stripDirectIdents : Ast.DirectDecl → Ast.DirectDecl × Option (List String)
  | .func d ps v =>
    if Parse.isJustName d then
      match Ast.identList? ps with
      | some ids => (.func d [] v, some ids)
      | none => (.func d ps v, none)
    else let (d, ids) := stripDirectIdents d; (.func d ps v, ids)
  | .array d q size => let (d, ids) := stripDirectIdents d; (.array d q size, ids)
  | .paren d => let (d, ids) := stripIdents d; (.paren d, ids)
  | d => (d, none)
end

mutual
/-- A parameter's declarator without the type qualifiers and `static` of
its outermost array type derivation, and those (§6.7.6.2p1, §6.7.6.3p7):
the array declarator next to the identifier. Elsewhere they stay, and
are an error. -/
def stripArrayQuals : Ast.Declarator → Ast.Declarator × List String
  | .mk ptrs d => let (d, q) := stripDirectQuals d; (.mk ptrs d, q)

def stripDirectQuals : Ast.DirectDecl → Ast.DirectDecl × List String
  | .array d q size =>
    if bareDecl d then (.array d [] size, q)
    else let (d, q') := stripDirectQuals d; (.array d q size, q')
  | .paren d => let (d, q) := stripArrayQuals d; (.paren d, q)
  | .func d ps v => let (d, q) := stripDirectQuals d; (.func d ps v, q)
  | d => (d, [])
end

/-- A parameter's declarator without the `__counted_by ( n )` of the
pointer the parameter is, which `paramCounts` reads. Elsewhere it stays,
and is an error: only a parameter is declared so. -/
def stripCount : Ast.Declarator → Ast.Declarator
  | .mk ptrs d =>
    match bareDecl d, ptrs.reverse with
    | true, q :: rest => .mk ((q.filter fun k => (Ast.countedBy? k).isNone) :: rest).reverse d
    | _, _ => .mk ptrs d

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

/-- An operator on two arithmetic operands, one of them of a floating type
(§6.5.5, §6.5.6): the usual arithmetic conversions (§6.3.1.8), and only
`+ - * /`, the others take integers (§6.5.5p2, §6.5.7p2, §6.5.10p2). `ca`
and `cb` are the values of the operands where they are constants. -/
def fpArith (op : DataModel.ArithOp) (a b : EV) (ca cb : Option Sem.CstV) : E EV := do
  let dm := (← get).dm
  let t ← commonType a.t b.t
  match t, Sem.FArith.of op with
  | .float fk, some f =>
    match ca.bind fun x => cb.bind fun y => x.arith dm op y with
    | some c => return { e := ← cstE c, t := t }
    | none =>
      let (sz, _, R) ← fpInfo fk
      let x ← arithConvC t a ca
      let y ← arithConvC t b cb
      return { e := fpEmit (f.name ++ sz) R [R, R] [x, y], t := t }
  | _, _ => err s!"an operator on integers has operands of the types {a.t} and {b.t}"

/-- A comparison of two arithmetic operands, one of them of a floating
type (§6.5.8p3, §6.5.9p4): the usual arithmetic conversions. `ca` and `cb`
are the values of the operands where they are constants. -/
def fpCmp (op : DataModel.CmpOp) (a b : EV) (ca cb : Option Sem.CstV) : E EV := do
  let dm := (← get).dm
  let t ← commonType a.t b.t
  match t with
  | .float fk =>
    -- a comparison of constants is computed here (§6.6p2, `Sem.fcVal`)
    if let some c := ca.bind fun x => cb.bind fun y => x.cmp dm op y then
      return { e := ← cstE c, t := tInt }
    let (sz, _, R) ← fpInfo fk
    let x ← arithConvC t a ca
    let y ← arithConvC t b cb
    return { e := fpEmit (Sem.cmpName op ++ sz) tInt [R, R] [x, y], t := tInt }
  | _ => err "elaboration: fpCmp"

/-- An arithmetic operator on two arithmetic operands (§6.5.5, §6.5.6):
the usual arithmetic conversions (§6.3.1.8); for floating operands only
`+ - * /`, the others take integers (§6.5.5p2, §6.5.7p2, §6.5.10p2). -/
def arithBinop (op : DataModel.ArithOp) (a b : EV) : E EV := do
  if !(isFloat a.t || isFloat b.t) || !(isArith a.t && isArith b.t) then return ← intBinop op a b
  let dm := (← get).dm
  fpArith op a b (a.src.bind (Sem.fcVal dm)) (b.src.bind (Sem.fcVal dm))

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

/-- For the safe profile: the value of an integer constant expression (`iceExpr`, §6.6p6). Another expression that the
elaborator could evaluate, as `2.5 || x`, stays with a check: the comparison with the program without checks
(`Front.Guard.constVal?`) knows the integer operators only. -/
def iceOf (v : EV) : E (Option Int) := do
  if iceExpr v.e then intConstOf v else return none

/-- The index `i` of an array of `len` elements, checked: the safe profile
(`safecc.Safe.guardBound`) takes an array only with such an index. It is
`((i << 0) + c) - c` in a signed type with the largest value `max`, where
`c = max - (len - 1)`. The shift is undefined for a negative `i`
(§6.5.7p4) and the addition for `i > len - 1` (§6.5p5): there the checked
semantics ends the program, and the subscript would be undefined as well
(§6.5.2.1p2, §6.5.6p8). Otherwise the value is `i`. The type is
`ptrdiff_t`, or `long long` for an index of a longer type; an index of an
unsigned type that this type cannot represent becomes negative
(§6.3.1.3p3, J.3.5). An index that is a constant inside the array stays
as it is, in `ptrdiff_t`. -/
def guardIndex (len : Nat) (i : EV) : E EV := do
  let dm := (← get).dm
  match i.t with
  | .int ki =>
    let pd := ptrdiffKind dm
    -- a constant (§6.6p6) inside the array needs no check
    let i ← (match ← iceOf i with
      | some v => pure (if dm.inRange ki v then { i with e := .intConst ki v } else i)
      | none => pure i)
    if let .intConst _ v := i.e then
      if 0 ≤ v ∧ v < len ∧ dm.inRange pd v then return { e := .intConst pd v, t := .int pd }
    let k := if dm.sizeOf ki ≤ dm.sizeOf pd then pd else .llong
    let c := dm.maxValue k - ((len : Int) - 1)
    if len = 0 ∨ c < 0 then return i
    return { e := .binop .sub k (.binop .add k (.binop .shl k (toKind k i) (.intConst .int 0))
               (.intConst k c)) (.intConst k c),
             t := .int k }
  | _ => return i

/-- For the safe profile: an argument `a + K` for a parameter declared with
`__counted_by`, `a` an array and `K` an integer constant expression (§6.6p6,
§6.5.6p8), with `K` as a constant. -/
def constTail : Expr → E Expr
  | .cast s d e => do return .cast s d (← constTail e)
  | .ptrAdd t (.decay l) n => do
    let pd := ptrdiffKind (← get).dm
    match ← (if iceExpr n then cval n else return none) with
    | some (.int _ v) =>
      return .ptrAdd t (.decay l) (if (← get).dm.inRange pd v then .intConst pd v else n)
    | _ => return .ptrAdd t (.decay l) n
  | e => return e

/-- For the safe profile: `a[i]` as the operand of `&` (§6.5.3.2p3), where
`i` is a constant that is the number of elements of the array `a`: the
pointer one past the last element (§6.5.6p8) is no index out of range, and
the constant stays as it is. The check of the profile takes such a pointer
where nothing is accessed through it (`safecc.Safe.tailPlace`), or rejects the
program. Any other `e` stays, with the index checked (`guardIndex`). -/
def onePast (dm : DataModel) (e : Expr) : Expr :=
  let past (t : CType) (p i : Expr) (v c : Int) : Expr :=
    if 0 < v ∧ dm.inRange (ptrdiffKind dm) v ∧ v + c = dm.maxValue (ptrdiffKind dm) + 1 then
      .deref (.ptrAdd t p (.intConst (ptrdiffKind dm) v))
    else .deref (.ptrAdd t p i)
  match e with
  | .deref (.ptrAdd t p (.binop .sub k (.binop .add k1 (.binop .shl k2 (.intConst k3 v) z) c1) (.intConst k4 c))) =>
    past t p (.binop .sub k (.binop .add k1 (.binop .shl k2 (.intConst k3 v) z) c1) (.intConst k4 c)) v c
  | .deref (.ptrAdd t p (.binop .sub k (.binop .add k1 (.binop .shl k2 (.cast s d (.intConst k3 v)) z) c1)
      (.intConst k4 c))) =>
    past t p (.binop .sub k (.binop .add k1 (.binop .shl k2 (.cast s d (.intConst k3 v)) z) c1)
      (.intConst k4 c)) v c
  | e => e

/-- The value `i` checked against the parameter `cn` of type `kn`, which
says how many elements a parameter declared with `__counted_by` points
to: the safe profile (`safecc.Safe.cguard`) takes a subscript of such a
pointer, and a count that is passed on with it, only so. It is
`((i << 0) + c) - c` in `ptrdiff_t`, or in `long long` if the index or the
count has a longer type, where `c` is `max - (cn - 1)` for an
index (`strict`), which has to be less than `cn`, and `max - cn` for a
count, which may be `cn`. The shift is undefined for a negative `i`
(§6.5.7p4), the addition where `i` is too large (§6.5p5), and `c` itself
where `cn` is less than that; there the checked semantics ends the
program. Otherwise the value is `i`. -/
def guardCount (cn : Ident) (kn : IntKind) (strict : Bool) (i : EV) : E EV := do
  let dm := (← get).dm
  match i.t with
  | .int ki =>
    let pd := ptrdiffKind dm
    let pd := if dm.sizeOf ki ≤ dm.sizeOf pd ∧ dm.sizeOf kn ≤ dm.sizeOf pd then pd else .llong
    let n := toKind pd { e := .load (.int kn) (.var cn), t := .int kn }
    let top : Expr := .intConst pd (dm.maxValue pd)
    let c : Expr :=
      if strict then .binop .sub pd top (.binop .sub pd n (.intConst pd 1))
      else .binop .sub pd top n
    return { e := .binop .sub pd (.binop .add pd (.binop .shl pd (toKind pd i) (.intConst .int 0)) c) c,
             t := .int pd }
  | _ => return i

/-- `a + b` (§6.5.6). -/
def addEV (a b : EV) : E EV := do
  match a.t, b.t with
  | .pointer .., .int _ => ptrPlus a b false
  | .int _, .pointer .. => ptrPlus b a false
  | ta, tb =>
    if isArith ta && isArith tb then arithBinop .add a b
    else err s!"invalid operands of +: {a.t} and {b.t}"

/-- Whether a binary operator converts its operands to a floating type
(§6.3.1.8p1): not `&&` or `||`, and arithmetic operands, one of them of a
floating type. -/
def fltOps (op : Ast.BinOp) (a b : EV) : Bool :=
  (isFloat a.t || isFloat b.t) && isArith a.t && isArith b.t && op != .land && op != .lor

/-- A binary operator on operands that it converts to a floating type
(`fltOps`). -/
def fpBinary (op : Ast.BinOp) (a b : EV) : E EV := do
  let dm := (← get).dm
  match arithOp op, cmpOp op with
  | some aop, _ => fpArith aop a b (a.src.bind (Sem.fcVal dm)) (b.src.bind (Sem.fcVal dm))
  | _, some cop => fpCmp cop a b (a.src.bind (Sem.fcVal dm)) (b.src.bind (Sem.fcVal dm))
  | _, _ => err "elaboration: unknown binary operator"

/-- The pointer `p` an object holds, checked not to be a null pointer:
`(1 / (p != 0), p)`. The division is undefined where `p` is null
(§6.5.5p5): there the checked semantics ends the program, and `*p` would
be undefined as well (§6.5.3.2p4). The safe profile
(`safecc.Safe.chkLv`) takes `*p` for such a `p` only so. -/
def nullGuard (pt : CType) (p : Expr) : Expr :=
  .comma (.binop .div .int (.intConst .int 1) (.ptrCmp .ne p (.nullPtr pt))) p

/-- Whether `p` is the value of an object of pointer type, maybe converted, whose lvalue may be
evaluated twice (`guardFree`). -/
def heldPtr : Expr → Bool
  | .load (.pointer _ _) lv => guardFree lv
  | .cast _ (.pointer _ _) p => heldPtr p
  | _ => false

/-- `*p` for a pointer value `p` (§6.5.3.2p4); for the safe profile, with
`p` checked (`nullGuard`) where it is the value of an object (`heldPtr`). -/
def derefEV (p : EV) : E EV := do
  match p.t with
  | .pointer q t =>
    if isFunc t then return { e := p.e, t := t, fn := true }
    if t == .void then err "a pointer to void is dereferenced"
    let g := (← get).guard
    let e := if g && heldPtr p.e then nullGuard p.t p.e else p.e
    return { e := .deref e, t := t, lv := true, const := q.const, volatile := q.volatile }
  | t => err s!"the operand of * has type {t}, not a pointer type"

/-- A comparison (§6.5.8, §6.5.9). -/
def cmpEV (op : DataModel.CmpOp) (a b : EV) : E EV := do
  let eq := op == .eq || op == .ne
  if (isFloat a.t || isFloat b.t) && isArith a.t && isArith b.t then
    let dm := (← get).dm
    return ← fpCmp op a b (a.src.bind (Sem.fcVal dm)) (b.src.bind (Sem.fcVal dm))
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

/-- Whether the expression is the object that keeps the value of a call
(`Ast.callDecl`), which the elaborator assigns to where the call is
evaluated: that is its initialization (§6.2.4p8), so that it may be of a
`const`-qualified type or have a `const` member. -/
def isCallObj : Ast.Expr → Bool
  | .ident x => isLitName x
  | _ => false

/-- `requireModifiable` for the value `v` of the left operand `e` of an
assignment, but for the object that keeps the value of a call. -/
def requireModifiableE (e : Ast.Expr) (v : EV) : E Unit :=
  if isCallObj e then pure () else requireModifiable v

/-- The right operand `r` of a compound assignment, evaluated before the
object is read (§6.5.16.2p3): kept in a temporary object by the assignment
that is returned to be evaluated first, unless it is a constant. -/
def keepRhs (r : EV) : E (Option Expr × EV) := do
  let dm := (← get).dm
  let const := match r.e with
    | .intConst .. => true
    | _ => (r.src.bind (Sem.fcVal dm)).isSome
  if const then return (none, r)
  let c ← tempVar r.t
  return (some (.assign r.t (.var c) r.e), { r with e := .load r.t (.var c) })

/-- As `bitAssign`, for a volatile bit-field, by one access to its unit `u` (`bitUnit`):
the unit is stored with the new bits, and the others as they are loaded, after `stash`
and `new` are evaluated; a bit-field that fills its unit is stored without a load.
Unless `simple`, `new` uses the value that the bit-field has: then the unit is loaded before,
once, and kept in the elaborator's object for it (`unitName`), or a temporary object where
the unit does not declare it. The value of the expression is computed from the bits
that are stored, or with `post` from those that were there. -/
def unitAssign (l : EV) (u : IntKind × Nat × Nat) (new : EV → E Expr) (post : Bool) (simple : Bool)
    (place : Option Ident) (stash : Option Expr) (first : Bool) : E EV := do
  let (some (_, w), CType.int k) := (l.bits, l.t) | err "elaboration: not a bit-field"
  let dm := (← get).dm
  let (uk, o, sh) := u
  let wk := unitWork uk
  let ull : CType := .int .ullong
  let pt : CType := .pointer {} (.int .uchar)
  let to (a b : IntKind) (e : Expr) : Expr := if a == b then e else .cast (.int a) (.int b) e
  let (pre, lv) ← (match place with
    | some c =>
      let put : Expr := .assign pt (.var c) (.decay l.e)
      pure (if first then put :: stash.toList else stash.toList ++ [put], .deref (.load pt (.var c)))
    | none =>
      if fixedLv l.e then pure (stash.toList, l.e)
      else do
        let c ← tempVar pt
        pure (.assign pt (.var c) (.decay l.e) :: stash.toList, .deref (.load pt (.var c)))
    : E (List Expr × Expr))
  let tmp ← scratchVar
  let load := unitLoad dm uk o lv
  let (rd, raw) ← (if simple then pure ([], load) else do
      let c ← (do match ← lookupId unitName with
        | some (.var c _ _) => pure c
        | _ => tempVar ull : E Ident)
      pure ([Expr.assign ull (.var c) (to wk .ullong load)], to .ullong wk (.load ull (.var c)))
    : E (List Expr × Expr))
  let old := bitValue dm wk (unitField dm uk raw sh w) w k
  let v ← new { e := old, t := .int (bitKind dm k w) }
  let bits := to k wk (.cast ull (.int k) (.load ull (.var tmp)))
  let bits := if w ≥ dm.width wk then bits else .binop .band wk bits (.intConst wk (2 ^ w - 1))
  let here := if sh == 0 then bits else .binop .shl wk bits (.intConst .int sh)
  let keep : Int := 2 ^ dm.width wk - 1 - (2 ^ w - 1) * 2 ^ sh
  let val := if w == 8 * dm.sizeOf uk then here
    else .binop .bor wk (.binop .band wk raw (.intConst wk keep)) here
  let stores : List Expr := rd ++ [.assign ull (.var tmp) (to k .ullong v),
    .vstore (.int uk) (unitLv dm uk o lv) (to wk uk val)]
  return { e := (pre ++ stores).foldr Expr.comma (if post then old else bitValue dm wk bits w k),
           t := .int (bitKind dm k w) }

/-- An assignment to the bit-field `l` (§6.5.16, §6.5.2.4, §6.5.3.1):
`new` gives the value to store, converted to the declared type, from the
value the bit-field has. `l` is evaluated once (§6.5.16p3, §6.5.16.2p3): its
bytes are read and stored one after the other, and a store may change an
object that `l` reads, as `v[0].f` in `v[v[0].f].f = 257`. The address of its
bytes is kept in the object `place` of the elaborator (`bitPlace`), or else in
a temporary object, unless it is fixed (`fixedLv`). `stash` is evaluated
before the bit-field is read: the right operand, kept for `new`; with `place`
it is evaluated before `l` too, as the right operand may have an assignment
that uses the same object, but for `first`, after `l`, which may call a function
that uses that of the right operand (the operands are unsequenced, §6.5.16p3). The
value of the expression is that of the bit-field after the assignment
(§6.5.16p3), or with `post` the one before (§6.5.2.4p2), which is kept
in the elaborator's own object (`scratchVar`) for a bit-field that is
not volatile, the new value computed from it for each byte. `simple`
says that `new` does not use the value the bit-field has: a volatile
bit-field is then not read, but for the bytes it shares (`Bit-fields`), after `new`
is evaluated. -/
def bitAssign (l : EV) (new : EV → E Expr) (post : Bool) (simple : Bool := false)
    (place : Option Ident := none) (stash : Option Expr := none) (first : Bool := false) : E EV := do
  if let some u := l.unit then return ← unitAssign l u new post simple place stash first
  let (some (bit, w), CType.int k) := (l.bits, l.t) | err "elaboration: not a bit-field"
  let dm := (← get).dm
  let uc : CType := .int .uchar
  let ull : CType := .int .ullong
  let wk := bitWork dm bit w
  let rk := bitKind dm k w
  let pt : CType := .pointer {} uc
  let (pre0, lv) ← (match place with
    | some c =>
      let put : Expr := .assign pt (.var c) (.decay l.e)
      pure (if first then put :: stash.toList else stash.toList ++ [put], .deref (.load pt (.var c)))
    | none =>
      if fixedLv l.e then pure (stash.toList, l.e)
      else do
        let c ← tempVar pt
        pure (.assign pt (.var c) (.decay l.e) :: stash.toList, .deref (.load pt (.var c)))
    : E (List Expr × Expr))
  let mut pre : List Expr := pre0
  let byte : Nat → Expr := fun i => elemLv dm uc lv i
  -- a volatile bit-field: its bytes, read once and put together
  let sh := bit % 8
  let n := bitCount bit w
  let raw ← (if l.volatile then do
      let c ← tempVar (.int wk)
      let whole (i : Nat) : Bool := 8 * i ≥ sh && 8 * i + 8 ≤ sh + w
      let which := if simple then (List.range n).filter (!whole ·) else List.range n
      pure (some (c, Expr.assign (.int wk) (.var c) (bitBytes dm byte bit w true which)))
    else pure none : E (Option (Ident × Expr)))
  -- a simple assignment reads the bytes that the bit-field shares only when the
  -- new value is known: the right operand may store to the other members in them
  -- (§6.5.16p3: the store comes after the value computations of the operands)
  let rd : List Expr := (raw.map (·.2)).toList
  if !simple then pre := pre ++ rd
  let read := match raw with
    | some (c, _) => bitValue dm wk (bitField dm (.load (.int wk) (.var c)) bit w) w k
    | none => bitValue dm wk (bitLoad dm byte bit w) w k
  -- the elaborator's own object: the new value, kept until it is stored
  -- and the value of the expression is computed, or with `post` the value
  -- before
  let tmp ← scratchVar
  let keep := post && !l.volatile
  let mut cur : EV := { e := read, t := .int rk }
  if post then
    if keep then
      pre := pre ++ [.assign ull (.var tmp) (.cast (.int rk) ull read)]
      let u : Expr := .load ull (.var tmp)
      cur := { e := .cast ull (.int rk) u, t := .int rk }
    else
      let old ← tempVar (.int rk)
      pre := pre ++ [.assign (.int rk) (.var old) read]
      cur := { e := .load (.int rk) (.var old), t := .int rk }
  let v ← new cur
  -- `stored` gives the bits of the new value, at their place in the bytes
  let set := Expr.assign ull (.var tmp) (.cast (.int k) ull v)
  let u : Expr := if keep then v else
    let u : Expr := .load ull (.var tmp)
    .cast ull (.int k) u
  let u : Expr := if k == wk then u else .cast (.int k) (.int wk) u
  let u := if w ≥ dm.width wk then u else .binop .band wk u (.intConst wk (2 ^ w - 1))
  let stored := if bit % 8 == 0 then u else .binop .shl wk u (.intConst .int (bit % 8))
  let stores := match raw with
    | some (c, _) =>
      -- the bytes with the new bits, each written by a volatile access
      let rawV : Expr := .load (.int wk) (.var c)
      let keep : Int := 2 ^ dm.width wk - 1 - (2 ^ w - 1) * 2 ^ sh
      Expr.assign (.int wk) (.var c)
          (.binop .bor wk (.binop .band wk rawV (.intConst wk keep)) stored) ::
        (List.range n).map fun i =>
          Expr.vstore (.int .uchar) (byte (bit / 8 + i)) (.cast (.int wk) (.int .uchar)
            (if i == 0 then rawV else .binop .shr wk rawV (.intConst .int (8 * i))))
    | none => bitStores dm byte bit w stored
  let result :=
    if post then cur.e
    else bitValue dm wk (if bit % 8 == 0 then stored
      else .binop .shr wk stored (.intConst .int (bit % 8))) w k
  return { e := (pre ++ (if keep then [] else [set]) ++ (if simple then rd else []) ++ stores).foldr (fun a acc => Expr.comma a acc)
             result, t := .int rk }

/-- The store of the value in the elaborator's object `c` for one of type `long double` in the
volatile object of this type, `t`, that the core lvalue `lv` designates, as it is read (`rval`): the halves
are stored, the low one first, by one access each (§6.7.3p7, implementation-defined). The value is the one
stored, which is not read back (§6.5.16p3). `lv` is evaluated for each half, the second time after
the first store, which may change an object that the lvalue of the source reads, as `d` in
`p->self->d = 1.0L` for a union: so `lv` reads the address where the elaborator keeps it. -/
def ldPut (dm : DataModel) (t : CType) (c : Ident) (lv : Expr) : Expr :=
  let half (i : Nat) : Expr :=
    .vstore (.int .ullong) (ldHalf dm t lv i) (.load (.int .ullong) (ldHalf dm t (.var c) i))
  .comma (half 0) (.comma (half 1) (.load t (.var c)))

/-- The assignment of `x` to the volatile object of the type `t`, `long double`, that the core
lvalue `lv`, without effects, designates (§6.5.16.1): `x` is kept in the elaborator's object `c` for such a value
and then the address in the object `place` for one (`ldPut`). -/
def ldAssign (dm : DataModel) (t : CType) (c place : Ident) (lv x : Expr) : Expr :=
  let pt : CType := .pointer {} t
  .comma (.assign t (.var c) x) (.comma (.assign pt (.var place) (.addrOf lv)) (ldPut dm t c (.deref (.load pt (.var place)))))

/-- The elaborator's object for a value of type `long double` (`wideName`), if the function has it. -/
def wideVar : E (Option Ident) := do
  match ← lookupId wideName with
  | some (.var c _ _) => return some c
  | _ => return none

/-- Simple assignment of a converted value (§6.5.16.1); `way` and `pn` as for
`bitPlace`. -/
def assignEV (l : EV) (r : Expr) (way : Sem.LvWay := .none) (pn : String := placeName) : E EV := do
  if l.bits.isSome then
    let pl ← bitPlace l way pn
    match (if l.unit.isSome then some pl else pl.map some), l.t with
    | some pl, .int k =>
      -- the right operand first, kept in the elaborator's own object
      let tmp ← scratchVar
      let ull : CType := .int .ullong
      let u : Expr := .load ull (.var tmp)
      return ← bitAssign l (fun _ => pure (if k == .ullong then u else .cast ull (.int k) u)) false true
        pl (some (.assign ull (.var tmp) (if k == .ullong then r else .cast (.int k) ull r))) (way == .before)
    | _, _ => return ← bitAssign l (fun _ => pure r) false true
  if !l.volatile then return { e := .assign l.t l.e r, t := l.t }
  match l.t with
  | .int _ | .pointer .. => return { e := .vstore l.t l.e r, t := l.t }
  | .float fk =>
    match Fp.repr fk with
    | some k => return { e := .vstore (.int k) l.e r, t := l.t }
    | none =>
      -- as it is read (`rval`): the two halves are stored, the low one first
      let dm := (← get).dm
      if effectFree l.e then
        if let some c ← wideVar then
          if let some (.var place _ _) ← lookupId placeName then
            return { e := ldAssign dm l.t c place l.e r, t := l.t }
      let (pre, lv) ← onceLv l
      let c ← tempVar l.t
      let val : Expr := .load l.t (.var c)
      let half (name : String) : E Expr := fpCall name (.int .ullong) [l.t] [val]
      return { e := afterPre pre (.comma (.assign l.t (.var c) r)
                 (.comma (.vstore (.int .ullong) (ldHalf dm l.t lv 0) (← half "lo128"))
                   (.comma (.vstore (.int .ullong) (ldHalf dm l.t lv 1) (← half "hi128")) val))), t := l.t }
  -- a structure or union as a whole: its bytes are stored (see `rval`)
  | _ => return { e := .assign l.t l.e r, t := l.t }

/-- `l op= r`, `++` and `--` for a volatile object of integer kind `lk`
(§6.5.16.2p3): `l` is evaluated once, the object is read once, after the
right operand (`keepRhs`), and written once (§6.7.3p7). The address of `l` is kept in a temporary object if `l`
is not simple, and so is the value read, for the result of the postfix
operators (§6.5.2.4p2). -/
def volatileOpEV (op : DataModel.ArithOp) (post : Bool) (lk : IntKind) (l r : EV) : E EV := do
  let dm := (← get).dm
  let rk ← kindOf r "the right operand"
  let (pre, lv) ← onceLv l
  let (stash, r) ← keepRhs r
  let old ← tempVar l.t
  let cur : EV := { e := .load l.t (.var old), t := l.t }
  let val : EV :=
    if op.isShift then
      let k := dm.promote lk
      { e := .binop op k (toKind k cur) (toKind (dm.promote rk) r), t := .int k }
    else
      let k := dm.commonKind lk rk
      { e := .binop op k (toKind k cur) (toKind k r), t := .int k }
  let read := Expr.assign l.t (.var old) (.vload (.int lk) lv)
  let write := Expr.vstore (.int lk) lv (toKind lk val)
  let body := if post then Expr.comma read (.comma write cur.e) else .comma read write
  return { e := afterPre pre (afterPre stash body), t := l.t }

/-- `l op= r`, `++` and `--` for a volatile object of integer kind `lk`
through an lvalue without effects (`effectFree`; §6.5.16.2p3, §6.5.2.4p2,
§6.5.3.1p2), without a temporary object of the function. The lvalue is
evaluated once for the store and once for the read, with nothing but that
between them, so that both designate one object; the object is read once and
then written once (§6.7.3p7). The right operand is evaluated before: with
`stash` it is kept in the elaborator's own object (`scratchVar`), and
otherwise it has no effects either, so that evaluating it after the read is
the same. With `post` the value is the one the object had: `op` adds or
subtracts 1, and the opposite operation on the value stored, converted as
the store converts it, gives the value before (`lk` is not `_Bool`). -/
def volatileOnce (op : DataModel.ArithOp) (post : Bool) (lk : IntKind) (l r : EV) (stash : Bool) :
    E EV := do
  let dm := (← get).dm
  let rk ← kindOf r "the right operand"
  let ull : CType := .int .ullong
  let (pre, r) ← (if stash then do
      let tmp ← scratchVar
      let u : Expr := .load ull (.var tmp)
      pure (some (.assign ull (.var tmp) (if rk == .ullong then r.e else .cast (.int rk) ull r.e)),
        { e := if rk == .ullong then u else .cast ull (.int rk) u, t := .int rk })
    else pure (none, r) : E (Option Expr × EV))
  let val (op : DataModel.ArithOp) (cur : EV) : EV :=
    if op.isShift then
      let k := dm.promote lk
      { e := .binop op k (toKind k cur) (toKind (dm.promote rk) r), t := .int k }
    else
      let k := dm.commonKind lk rk
      { e := .binop op k (toKind k cur) (toKind k r), t := .int k }
  let write : EV := { e := .vstore (.int lk) l.e (toKind lk (val op { e := .vload (.int lk) l.e, t := l.t })), t := l.t }
  let res := if post then toKind lk (val (if op == .add then .sub else .add) write) else write.e
  return { e := afterPre pre res, t := l.t }

/-- As `volatileOnce`, for a volatile object of a pointer type, to elements of type `elem`
(§6.5.6p8): `op` adds or subtracts `r` elements. With `post` the value is the pointer stored,
moved back. -/
def volatileOnceP (op : DataModel.ArithOp) (post : Bool) (elem : CType) (l r : EV) (stash : Bool) :
    E EV := do
  let dm := (← get).dm
  let rk ← kindOf r "the right operand"
  let ull : CType := .int .ullong
  let (pre, r) ← (if stash then do
      let tmp ← scratchVar
      let u : Expr := .load ull (.var tmp)
      pure (some (.assign ull (.var tmp) (if rk == .ullong then r.e else .cast (.int rk) ull r.e)),
        { e := if rk == .ullong then u else .cast ull (.int rk) u, t := .int rk })
    else pure (none, r) : E (Option Expr × EV))
  let pd := ptrdiffKind dm
  let move (sub : Bool) (p : Expr) : Expr :=
    .ptrAdd elem p (if sub then .unop .neg pd (toKind pd r) else r.e)
  let write : Expr := .vstore l.t l.e (move (op == .sub) (.vload l.t l.e))
  return { e := afterPre pre (if post then move (op == .add) write else write), t := l.t }

/-- As `volatileOnce` or `volatileOnceP` (`once`), for an lvalue that may have effects: it is
evaluated once, before the right operand, and its address is kept in the object `pn` (`placeNm`),
through which the object is read and stored. Nothing if the unit or the function does not
have that object. -/
def volatilePlace (once : EV → E EV) (pn : String) (l : EV) : E (Option EV) := do
  match ← lookupId pn with
  | some (.var place _ _) =>
    let pt : CType := .pointer {} l.t
    let v ← once { l with e := .deref (.load pt (.var place)) }
    return some { v with e := .comma (.assign pt (.var place) (.addrOf l.e)) v.e }
  | _ => return none

/-- `l op= r` for a volatile object that is not an integer, and `++` and
`--`: `l` is evaluated once, then `stash`, which keeps the right operand
for `new` (`keepRhs`); the object is read once and written once.
`new` gives the value to store from the value read, which is kept in a
temporary object; so is the value stored, which is the result unless
`post`. -/
def volatileUpdate (post : Bool) (l : EV) (stash : Option Expr) (new : EV → E Expr) : E EV := do
  let (pre, lv) ← onceLv l
  let lv' : EV := { l with e := lv }
  let old ← tempVar l.t
  let cur : EV := { e := .load l.t (.var old), t := l.t }
  let read := Expr.assign l.t (.var old) (← rval lv').e
  let n ← new cur
  let body ← (if post then do
      pure (Expr.comma read (.comma (← assignEV lv' n).e cur.e))
    else do
      let res ← tempVar l.t
      let resV : Expr := .load l.t (.var res)
      pure (Expr.comma read (.comma (.assign l.t (.var res) n)
        (.comma (← assignEV lv' resV).e resV))) : E Expr)
  return { e := afterPre pre (afterPre stash body), t := l.t }

/-- How a value of the floating type `k` is kept in the elaborator's own object
for it: the expression that stores one, and the one that reads it again. It is
kept as an integer in `scratchVar` where it fits, and a `long double` in the
object `wideName`; nothing if the unit does not have that. -/
def stashF (k : FloatKind) : E (Option ((Expr → Expr) × Expr)) := do
  match Fp.repr k with
  | some rk =>
    let tmp ← scratchVar
    let ull : CType := .int .ullong
    let u : Expr := .load ull (.var tmp)
    return some (fun y => .assign ull (.var tmp) (if rk == .ullong then y else .cast (.int rk) ull y),
      if rk == .ullong then u else .cast ull (.int rk) u)
  | none =>
    match ← lookupId wideName with
    | some (.var c _ _) => return some (fun y => .assign (.float k) (.var c) y, .load (.float k) (.var c))
    | _ => return none

/-- The integer type by which the implementation accesses a volatile object of the
arithmetic type `t`, if one such access is enough (`Fp.repr`, §6.7.3p7). -/
def fltRepr (t : CType) : Option IntKind :=
  match t with
  | .int k => some k
  | .float k => Fp.repr k
  | _ => none

/-- The value of the object of type `t` that the core lvalue `lv` designates, a
volatile one if `vol` and `t` is one of `fltRepr`. -/
def accLoad (vol : Bool) (t : CType) (lv : Expr) : Expr :=
  match vol, fltRepr t with
  | true, some rk => .vload (.int rk) lv
  | _, _ => .load t lv

/-- The store of `x` in the object of type `t` that the core lvalue `lv` designates, as
`accLoad`. -/
def accStore (vol : Bool) (t : CType) (lv x : Expr) : Expr :=
  match vol, fltRepr t with
  | true, some rk => .vstore (.int rk) lv x
  | _, _ => .assign t lv x

/-- The update of the object of type `t`, a volatile one if `vol` (`accLoad`), that the
core lvalue `lv` designates, for `l op= r` where `l` or `r` has a floating type (§6.5.16.2p3): `fk` is the
common real type (§6.3.1.8p1), and `y` the value of `r` in it. The first
expression, if any, keeps `y` in the elaborator's own object (`stashF`), and is
evaluated first; the second reads the object, computes and stores, with no call
of a function of the source. With `post`, for `++` and `--`, the value is the
old one (§6.5.2.4p2), which is kept instead when it is read; `y` is then a
constant. `lv` is evaluated twice. Nothing if the unit has no object for the
value. -/
def fpUpdate (vol : Bool) (op : DataModel.ArithOp) (post : Bool) (fk : FloatKind) (t : CType) (lv y : Expr) :
    E (Option (Option Expr × Expr)) := do
  let some (st, rd) ← stashF fk | return none
  -- a volatile `long double` is accessed by its halves, through an address that is kept (`fpPlaceOp`)
  if vol && (fltRepr t).isNone then
    let some c ← wideVar | return none
    if post then return none
    let dm := (← get).dm
    let v ← fpArith op { e := ldLoad dm t lv, t := t } { e := rd, t := .float fk } none none
    return some (some (st y), .comma (.assign t (.var c) (← convertTo t v "assignment")) (ldPut dm t c lv))
  let cur : Expr := accLoad vol t lv
  let v ← (if post then fpArith op { e := .comma (st cur) rd, t := t } { e := y, t := .float fk } none none
    else fpArith op { e := cur, t := t } { e := rd, t := .float fk } none none : E EV)
  let x ← convertTo t v "assignment"
  return some (if post then (none, .comma (accStore vol t lv x) rd) else (some (st y), accStore vol t lv x))

/-- `l op= r` where `l` or `r` has a floating type (§6.5.16.2p3), or `l++` or
`l--` (`post`), with `l` evaluated once: its address is kept in the object
`pn` (`placeNm`), through which the object is read and stored (`fpUpdate`). With
`before`, and for `post`, `l` is evaluated before `r`, and otherwise after its
value is kept (`Sem.LvWay`). Nothing if the unit does not have the objects. -/
def fpPlaceOp (op : DataModel.ArithOp) (post before : Bool) (pn : String) (l r : EV) : E (Option EV) := do
  let dm := (← get).dm
  match ← commonType l.t r.t, ← lookupId pn with
  | .float fk, some (.var place _ _) =>
    let y ← arithConvC (.float fk) r (r.src.bind (Sem.fcVal dm))
    let pt : CType := .pointer {} l.t
    let some (st, body) ← fpUpdate l.volatile op post fk l.t (.deref (.load pt (.var place))) y | return none
    let put : Expr := .assign pt (.var place) (.addrOf l.e)
    return some { e := if before || post then .comma put (afterPre st body) else afterPre st (.comma put body),
                  t := l.t }
  | _, _ => return none

/-- Whether the identifier `x`, if it designates an object, does one of no
floating type (`Sem.formWay`). -/
def nfVar (s : St) (x : String) : Option Bool :=
  match (s.ids.findSome? (·.lookup x) : Option Binding) with
  | some (.var _ t _) => some (!isFloat t.ty)
  | _ => none

/-- `l op= r` where `l` or `r` has a floating type (§6.5.16.2p3):
`l = l op r` with `l` evaluated once, and with `post` its old value
(§6.5.2.4p2), for `l++` and `l--`. `way` says how, by the form of the operands
(`Sem.formWay`): an `l` without side effects is evaluated twice, both times
after `r`, with no call of a function of the source in between, so that it
designates one object; the elaborator does not do so for one with a volatile
access (`effectFree`). Otherwise the address of `l` is kept in the elaborator's
object for it (`fpPlaceOp`). Both ways read a volatile object once and store it once
(`accLoad`). Where neither will do, the address and the
values are kept in temporary ones. `bway` and `pn` are as for `bitPlace`. -/
def fpAssignOp (op : DataModel.ArithOp) (post : Bool) (l r : EV) (way bway : Sem.LvWay) (pn : String) : E EV := do
  let new (r cur : EV) : E Expr := do convertTo l.t (← arithBinop op cur r) "assignment"
  if l.bits.isSome then
    let .float fk ← commonType l.t r.t | err "elaboration: fpAssignOp"
    -- the value of `r` is kept in the elaborator's own object, and the
    -- bit-field is a value of its declared type
    if let some (st, rd) ← stashF fk then
      let y ← arithConvC (.float fk) r (r.src.bind (Sem.fcVal (← get).dm))
      let lk := match l.t with
        | .int k => k
        | _ => .int
      return ← bitAssign l (fun cur => do
          let v ← fpArith op { e := toKind lk cur, t := l.t } { e := rd, t := .float fk } none none
          convertTo l.t v "assignment")
        post (place := ← bitPlace l bway pn) (stash := some (st y)) (first := bway == .before)
    let (stash, r) ← keepRhs r
    return ← bitAssign l (new r) post (place := ← bitPlace l bway pn) (stash := stash) (first := bway == .before)
  let guard := (← get).guard
  -- a volatile `long double`, which is stored by its halves: its address is kept (`ldPut`)
  let halves := l.volatile && (fltRepr l.t).isNone
  if l.volatile && (guard || halves && (post || !effectFree l.e)) then
    let (stash, r) ← keepRhs r
    return ← volatileUpdate post l stash (new r)
  if !guard then
    if way == .twice && effectFree l.e && !halves then
      let dm := (← get).dm
      let .float fk ← commonType l.t r.t | err "elaboration: fpAssignOp"
      let y ← arithConvC (.float fk) r (r.src.bind (Sem.fcVal dm))
      if let some (st, body) ← fpUpdate l.volatile op post fk l.t l.e y then
        return { e := afterPre st body, t := l.t }
    else if way != .none then
      if let some e ← fpPlaceOp op post (way == .before) pn l r then return e
  else
    -- the same for the safe profile, where an lvalue without side effects may
    -- check a pointer (`nullGuard`)
    if way == .twice && (effectFree l.e || guardFree l.e) then
      let dm := (← get).dm
      let .float fk ← commonType l.t r.t | err "elaboration: fpAssignOp"
      let y ← arithConvC (.float fk) r (r.src.bind (Sem.fcVal dm))
      if let some (st, body) ← fpUpdate l.volatile op post fk l.t l.e y then
        return { e := afterPre st body, t := l.t }
    else if way != .none then
      if let some e ← fpPlaceOp op post (way == .before) pn l r then return e
  if l.volatile then
    let (stash, r) ← keepRhs r
    return ← volatileUpdate post l stash (new r)
  -- an lvalue without side effects is evaluated twice, after `r`
  -- (for the safe profile, also one that only checks a pointer, `nullGuard`)
  let (pre, lv) ← (if effectFree l.e then pure (none, l.e)
    else do
      if (← get).guard && guardFree l.e then return (none, l.e)
      onceLv l : E (Option Expr × Expr))
  let cur ← rval { e := lv, t := l.t, lv := true }
  let body ← (if post then do
      let old ← tempVar l.t
      let oldV : EV := { e := .load l.t (.var old), t := l.t }
      let n ← new r oldV
      pure (Expr.comma (.assign l.t (.var old) cur.e) (.comma (.assign l.t lv n) oldV.e))
    else do
      let dm := (← get).dm
      let .float fk ← commonType l.t r.t | err "elaboration: fpAssignOp"
      let y ← arithConvC (.float fk) r (r.src.bind (Sem.fcVal dm))
      match ← fpUpdate false op false fk l.t lv y with
      | some (st, body) => pure (afterPre st body)
      | none =>
        let (stash, r) ← keepRhs r
        pure (afterPre stash (.assign l.t lv (← new r cur))) : E Expr)
  return { e := afterPre pre body, t := l.t }

/-- `l op= r` (§6.5.16.2), and `++` and `--` with `r` 1 (§6.5.2.4,
§6.5.3.1): `post` gives the value before the assignment; `way` as for
`fpAssignOp`, `bway` and `pn` as for `bitPlace`. -/
def assignOpEV (op : DataModel.ArithOp) (post : Bool) (l r : EV) (way : Sem.LvWay := .none)
    (bway : Sem.LvWay := .none) (pn : String := placeName) : E EV := do
  requireModifiable l
  let dm := (← get).dm
  if isFloat l.t || (isInt l.t && isFloat r.t) then
    -- the right operand of `++` and `--` is the constant 1 (§6.5.3.1p2)
    return ← fpAssignOp op post l { r with src := r.src.or (some (.const (.int 1 .int))) } way bway pn
  match l.t with
  | .int lk =>
    if l.bits.isSome then
      -- `l = l op r` with `l` evaluated once (§6.5.16.2p3)
      let rk ← kindOf r "the right operand"
      -- the right operand is evaluated before the bit-field is read
      -- (§6.5.16.2p3), and kept in the elaborator's own object until then
      let pl ← bitPlace l bway pn
      let mut stash : Option Expr := none
      let mut r := r
      if !post then
        let tmp ← scratchVar
        let ull : CType := .int .ullong
        stash := some (.assign ull (.var tmp) (if rk == .ullong then r.e else .cast (.int rk) ull r.e))
        let u : Expr := .load ull (.var tmp)
        r := { e := if rk == .ullong then u else .cast ull (.int rk) u, t := .int rk }
      return ← bitAssign l (fun cur => do
        let ck ← kindOf cur "the left operand"
        let val : EV :=
          if op.isShift then
            let k := dm.promote ck
            { e := .binop op k (toKind k cur) (toKind (dm.promote rk) r), t := .int k }
          else
            let k := dm.commonKind ck rk
            { e := .binop op k (toKind k cur) (toKind k r), t := .int k }
        return toKind lk val) post (place := pl) (stash := stash) (first := bway == .before)
    if l.volatile then
      if !(post && lk == .bool) then
        -- the same with the checks of the safe profile (`nullGuard`) as without them
        let guard := (← get).guard
        let free (e : Expr) : Bool := effectFree e || guard && guardFree e
        -- the value of the right operand is kept if it may have effects
        let quiet := (match r.src with
          | some e => Sem.quietE e
          | none => true) && free r.e
        -- by the form of the lvalue, as the semantics (`Sem.vtwice`)
        if way == .twice && free l.e then
          return ← volatileOnce op post lk l r !quiet
        if let some v ← volatilePlace (fun l => volatileOnce op post lk l r !quiet) pn l then return v
        if effectFree l.e then
          return ← volatileOnce op post lk l r !quiet
      return ← volatileOpEV op post lk l r
    let rk ← kindOf r "the right operand"
    if op.isShift then
      return { e := .assignOp lk op (dm.promote lk) post l.e (toKind (dm.promote rk) r), t := l.t }
    else
      let ck := dm.commonKind lk rk
      return { e := .assignOp lk op ck post l.e (toKind ck r), t := l.t }
  | .pointer _ elem =>
    if op != .add && op != .sub then err "invalid compound assignment to a pointer"
    if !(← isComplete elem) then err s!"arithmetic on a pointer to the incomplete type {elem}"
    let _ ← kindOf r "the right operand"
    let pd := ptrdiffKind dm
    let count (r : EV) : Expr := if op == .sub then .unop .neg pd (toKind pd r) else r.e
    if l.volatile then
      if !(← get).guard then
        -- as for a volatile integer
        let quiet := (match r.src with
          | some e => Sem.quietE e
          | none => true) && effectFree r.e
        if way == .twice && effectFree l.e then
          return ← volatileOnceP op post elem l r !quiet
        if let some v ← volatilePlace (fun l => volatileOnceP op post elem l r !quiet) pn l then return v
      let (stash, r) ← keepRhs r
      return ← volatileUpdate post l stash fun cur => pure (.ptrAdd elem cur.e (count r))
    let n := count r
    return { e := .ptrAssignAdd elem post l.e n, t := l.t }
  | t => err s!"invalid compound assignment to an object of type {t}"

/-- The characters of a string literal token, for a message. -/
def strText : Token → String
  | .str _ vs => String.ofList (vs.map fun v => Char.ofNat v)
  | _ => ""


end safecc.Front.Elab
