-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Ast
import safecc.Front.Elab.Fp
import safecc.Front.Sem.Float

/-!
# The arithmetic constant expressions that are computed at translation

An implementation may evaluate a constant expression during translation
(§6.6p2). This says which it does, for operations on floating types
(§6.6p8): those of expressions that are built from constants alone
(`fcVal`). The elaborator puts their value in the program, and the
semantics gives them no storage (`Sem.FpStore`), as nothing is done for
them when the program runs. What an expression evaluates to does not
depend on it: the value here is the one that the semantics gives
(`fcVal_run`).

Neither an enumeration constant nor `sizeof` is among them, so the
function needs no scope. An operation without a value, as one whose
behaviour is undefined, is left to the execution (§6.6p4).
-/

namespace safecc.Front.Sem

open safecc.C

/-- The floating types of the fragment (§6.2.5p10): `float` and `double`. -/
def fragFlt : FloatKind → Bool
  | .float | .double => true
  | .longDouble => false

/-- The size and the alignment of a floating type (the psABI's). -/
def fltSize : FloatKind → Nat
  | .float => 4
  | .double => 8
  | .longDouble => 16

/-- The type and the value of a floating constant of the fragment, by its
spelling (§6.4.4.2p3, p4, `Elab.Fp.literal`): `double`, or `float` with
the suffix `f`; the nearest value of the type. -/
def fltConst (sp : String) : Option (FloatKind × Nat) :=
  match Elab.Fp.literal sp with
  | .ok (k, b) => if fragFlt k ∧ b < 2 ^ (8 * fltSize k) then some (k, b) else none
  | .error _ => none

/-- The common real type of two floating types (§6.3.1.8p1). -/
def fcommon : FloatKind → FloatKind → FloatKind
  | .longDouble, _ | _, .longDouble => .longDouble
  | .double, _ | _, .double => .double
  | .float, .float => .float

/-- The value of a constant, with its type. -/
inductive CstV where
  | int (k : IntKind) (x : Int)
  | flt (k : FloatKind) (bits : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The type of a constant. -/
def CstV.ty : CstV → CType
  | .int k _ => .int k
  | .flt k _ => .float k

/-- The operation on floating types that an arithmetic operator is
(§6.5.5p2, §6.5.6p2). -/
def FArith.of : DataModel.ArithOp → Option FArith
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .div => some .div
  | _ => none

/-- The operators in the names of the functions that compute them
(`Elab.Fp.helpers`). -/
def FArith.name : FArith → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div"

def cmpName : DataModel.CmpOp → String
  | .lt => "lt" | .gt => "gt" | .le => "le" | .ge => "ge" | .eq => "eq" | .ne => "ne"

variable (dm : DataModel)

/-- The operation that converts a value of one arithmetic type to another,
where one of them is a floating type and they differ (§6.3.1.4,
§6.3.1.5; to `_Bool`, §6.3.1.2). -/
def convOp (t : CType) : CstV → Option FOp
  | .int i x =>
    match t with
    | .float k => some (.ofInt i k x)
    | _ => none
  | .flt k b =>
    match t with
    | .float k' => if k = k' then none else some (.conv k k' b)
    | .int i => some (.toInt k i b)
    | _ => none

/-- A value of an operation, of the arithmetic type `t`. -/
def FVal.cst (t : CType) : FVal → Option CstV
  | .int x =>
    match t with
    | .int i => some (.int i x)
    | _ => none
  | .flt k b => if t = .float k then some (.flt k b) else none

/-- A constant converted to the arithmetic type `t` (§6.3.1.3–§6.3.1.5). -/
def CstV.conv (t : CType) (c : CstV) : Option CstV :=
  if c.ty = t then some c else
  match convOp t c with
  | some o => (o.val dm).bind (·.cst t)
  | none =>
    match t, c with
    | .int k, .int _ x => some (.int k (dm.convert k x))
    | _, _ => none

/-- An arithmetic operator on two constants, with the usual arithmetic
conversions (§6.5.5, §6.5.6, §6.3.1.8): for integers those of `+`, `-`
and `*`, and a shift, a division and the others too. -/
def CstV.arith (op : DataModel.ArithOp) : CstV → CstV → Option CstV
  | .int ka x, .int kb y =>
    let k := if op.isShift then dm.promote ka else dm.commonKind ka kb
    let y := if op.isShift then dm.convert (dm.promote kb) y else dm.convert k y
    match dm.arith op k (dm.convert k x) y with
    | .ok z => some (.int k z)
    | .error _ => none
  | a, b =>
    let k := match a, b with
      | .flt ka _, .flt kb _ => fcommon ka kb
      | .flt k _, _ | _, .flt k _ => k
      | _, _ => .double
    match FArith.of op, a.conv dm (.float k), b.conv dm (.float k) with
    | some f, some (.flt _ x), some (.flt _ y) => some (.flt k (f.eval (fmtOf k) x y))
    | _, _, _ => none

/-- `-c` (§6.5.3.3p3). -/
def CstV.neg : CstV → Option CstV
  | .int k x =>
    match dm.neg (dm.promote k) (dm.convert (dm.promote k) x) with
    | .ok z => some (.int (dm.promote k) z)
    | .error _ => none
  | .flt k b => some (.flt k (Ieee.neg (fmtOf k) b))

/-- `+c` (§6.5.3.3p2). -/
def CstV.pos : CstV → CstV
  | .int k x => .int (dm.promote k) (dm.convert (dm.promote k) x)
  | c => c

/-- The arithmetic operator of a binary operator, or `none`. -/
def cstOp : Ast.BinOp → Option DataModel.ArithOp
  | .mul => some .mul | .div => some .div | .rem => some .rem | .add => some .add
  | .sub => some .sub | .shl => some .shl | .shr => some .shr | .band => some .band
  | .bxor => some .bxor | .bor => some .bor
  | _ => none

/-- The expressions whose form shows no side effect but a volatile access
(§5.1.2.3p2): built from identifiers, integer constants, members,
subscripts, casts, `*`, `&` and the unary and binary arithmetic operators, with
no assignment, increment or call. For the right operand of a compound
assignment to a volatile object the elaborator keeps the value in an
object unless it is of this form and has no volatile access
(`Elab.volatileOnce`). -/
def quietE : Ast.Expr → Bool
  | .ident _ | .const (.int ..) | .const (.char ..) => true
  | .paren e | .member e _ _ | .cast _ e => quietE e
  | .unary op e => (op == "*" || op == "&" || op == "+" || op == "-" || op == "~") && quietE e
  | .index a b => quietE a && quietE b
  | .binary op a b => (cstOp op).isSome && quietE a && quietE b
  | _ => false

/-- The arithmetic types that `fcVal` converts to, by their type
specifiers (§6.7.2p2). -/
def castPrims : List (List String × CType) := [
  (["float"], .float .float), (["double"], .float .double),
  (["_Bool"], .int .bool), (["char"], .int .char),
  (["signed", "char"], .int .schar), (["unsigned", "char"], .int .uchar),
  (["short"], .int .short), (["unsigned", "short"], .int .ushort),
  (["int"], .int .int), (["signed"], .int .int), (["unsigned"], .int .uint), (["unsigned", "int"], .int .uint),
  (["long"], .int .long), (["unsigned", "long"], .int .ulong),
  (["long", "long"], .int .llong), (["unsigned", "long", "long"], .int .ullong)]

/-- The names of the type specifiers `ss`, if all are keywords of
arithmetic types. -/
def primNames : List Ast.Spec → Option (List String)
  | [] => some []
  | .prim k :: ss => (primNames ss).map (k :: ·)
  | _ => none

/-- The arithmetic type that a type name of such specifiers names. -/
def castNum : Ast.TypeName → Option CType
  | .mk ss (.mk [] .none) => (primNames ss).bind fun ks => castPrims.lookup ks
  | _ => none

/-- **The value of an expression that is built from constants** (§6.6p8):
integer, character and floating constants (§6.4.4), in parentheses, with
unary `+` and `-`, the binary arithmetic operators, and casts to the
arithmetic types that a list of keywords names (`castPrims`). -/
def fcVal : Ast.Expr → Option CstV
  | .const (.int v k) | .const (.char v k) => if dm.inRange k v then some (.int k v) else none
  | .const (.float sp) => (fltConst sp).map fun r => .flt r.1 r.2
  | .paren e => fcVal e
  | .unary op e =>
    if op = "-" then (fcVal e).bind (·.neg dm)
    else if op = "+" then (fcVal e).map (·.pos dm)
    else none
  | .binary op a b =>
    match cstOp op, fcVal a, fcVal b with
    | some aop, some x, some y => CstV.arith dm aop x y
    | _, _, _ => none
  | .cast tn e =>
    match castNum tn with
    | some t => (fcVal e).bind (·.conv dm t)
    | none => none
  | _ => none

end safecc.Front.Sem
