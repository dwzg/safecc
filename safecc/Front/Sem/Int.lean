-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Ast
import safecc.C.Memory

/-!
# The surface semantics of integer expressions

A semantics of a fragment of the surface language (`safecc.Front.Ast`),
written from the standard clause by clause, against which the elaborator
(`safecc.Front.Elab`) is proved (`safecc.Front.Sem.ElabInt`). The
elaborator writes every implicit conversion of an expression out in the
core program; here they are where the standard puts them, in the
operators.

The fragment: expressions of integer type without side effects. Integer
and character constants (§6.4.4.1p5, §6.4.4.4p10), identifiers of
objects of integer type and enumeration constants (§6.5.1p2,
§6.4.4.3p2), parentheses (§6.5.1p5), the unary operators `+ - ~ !`
(§6.5.3.3), the binary operators `* / % + - << >> < > <= >= == != & ^ |
&& ||` (§6.5.5 to §6.5.14), the conditional operator (§6.5.15) and the
comma operator (§6.5.17).

The arithmetic on values (`DataModel.arith`, `neg`, `bnot`, `cmp`,
`convert`), and the memory an object is read from (`Mem.loadBytes`,
`Mem.decodeInt`, §6.3.2.1p2), are those of the core semantics: what is
defined here is the surface structure, the types of expressions and
which conversion applies where.
-/

namespace safecc.Front.Sem

open safecc.C

/-- What an identifier denotes in the fragment (§6.2.1p1): an object of
an integer type, at an address, or an enumeration constant. -/
inductive Den where
  | obj (k : IntKind) (p : Pointer)
  | enumC (v : Int)

/-- The identifiers in scope (§6.2.1p4). -/
abbrev Denv := String → Option Den

/-- The name that `va_start` of `<stdarg.h>` expands to for the value it
gives its first operand (§7.16.1.4); not an identifier of the program
(§7.1.3p1). -/
def reserved (x : String) : Bool := x == "__safecc_va_start"

/-- Whether an expression is the arguments of a call after those for the
parameters of the function (`Ast.Expr.trailing`, §6.5.2.2p7). -/
def isTrailing : Ast.Expr → Bool
  | .trailing .. => true
  | _ => false

variable (dm : DataModel) (σ : Denv)

/-- The type of an expression of the fragment, which is an integer type,
or `none` for an expression outside it.
- A constant has the type its token says (§6.4.4.1p5, §6.4.4.4p10), and
  is in the fragment where its value is a value of the type.
- An identifier has the type of the object it designates (§6.5.1p2); an
  enumeration constant has type `int` (§6.4.4.3p2), and a value of it
  (§6.7.2.2p2).
- `+e`, `-e` and `~e` have the promoted type of `e` (§6.5.3.3p2–p4);
  `!e` has type `int` (§6.5.3.3p5).
- The multiplicative, additive and bitwise operators have the type of
  the usual arithmetic conversions (§6.3.1.8, §6.5.5p3, §6.5.6p4,
  §6.5.10p3, §6.5.11p3, §6.5.12p3); a shift has the promoted type of its
  left operand (§6.5.7p3); relational, equality and logical operators
  have type `int` (§6.5.8p6, §6.5.9p3, §6.5.13p3, §6.5.14p3).
- `c ? a : b` has the type of the usual arithmetic conversions of `a`
  and `b` (§6.5.15p5); `a, b` has the type of `b` (§6.5.17p2). -/
def ty : Ast.Expr → Option IntKind
  | .const (.int v k) => if dm.inRange k v then some k else none
  | .const (.char v k) => if dm.inRange k v then some k else none
  | .ident x =>
    if reserved x then none
    else match σ x with
      | some (.obj k _) => some k
      | some (.enumC v) => if dm.inRange .int v then some .int else none
      | none => none
  | .paren e => ty e
  | .unary op e =>
    match ty e with
    | some k =>
      if op = "+" ∨ op = "-" ∨ op = "~" then some (dm.promote k)
      else if op = "!" then some .int
      else none
    | none => none
  | .binary op a b =>
    match ty a, ty b with
    | some ka, some kb =>
      match op with
      | .shl | .shr => some (dm.promote ka)
      | .mul | .div | .rem | .add | .sub | .band | .bxor | .bor => some (dm.commonKind ka kb)
      | .lt | .gt | .le | .ge | .eq | .ne | .land | .lor => some .int
    | _, _ => none
  | .cond c a b =>
    match ty c, ty a, ty b with
    | some _, some ka, some kb => some (dm.commonKind ka kb)
    | _, _, _ => none
  | .comma a b =>
    match ty a, ty b with
    | some _, some kb => some kb
    | _, _ => none
  | _ => none

/-- The value of the object of integer type `k` at `p` (§6.3.2.1p2): its
bytes, read as a value of the type (§6.2.6.2). -/
def readInt (m : Mem) (k : IntKind) (p : Pointer) : Except UB Int := do
  let bs ← m.loadBytes p (dm.sizeOf k) (dm.sizeOf k)
  Mem.decodeInt dm k bs

/-- The arithmetic operator of a binary operator of the fragment. -/
def arithOf : Ast.BinOp → Option DataModel.ArithOp
  | .mul => some .mul | .div => some .div | .rem => some .rem | .add => some .add
  | .sub => some .sub | .shl => some .shl | .shr => some .shr | .band => some .band
  | .bxor => some .bxor | .bor => some .bor
  | _ => none

/-- The comparison of a binary operator of the fragment. -/
def cmpOf : Ast.BinOp → Option DataModel.CmpOp
  | .lt => some .lt | .gt => some .gt | .le => some .le | .ge => some .ge
  | .eq => some .eq | .ne => some .ne
  | _ => none

/-- `0` or `1` for a truth value (§6.5.3.3p5, §6.5.8p6, §6.5.13p3). -/
def bit (b : Bool) : Int := if b then 1 else 0

/-- The value of an expression of the fragment in memory `m`, or the
undefined behaviour of its evaluation. The operands of an operator are
evaluated from left to right: the expressions have no side effects, so
the order shows only in which undefined behaviour is reported first.
- An operand is converted to the type the operator says (§6.3.1.1p2,
  §6.3.1.8p1), as by `DataModel.convert` (§6.3.1.3).
- `!e` is `0 == e` (§6.5.3.3p5).
- `&&` and `||` evaluate their second operand only where the first does
  not decide the result (§6.5.13p4, §6.5.14p4); `?:` evaluates only the
  operand it selects (§6.5.15p4); `,` evaluates its left operand as a
  void expression first (§6.5.17p2). -/
def val (m : Mem) : Ast.Expr → Except UB Int
  | .const (.int v _) => pure v
  | .const (.char v _) => pure v
  | .ident x =>
    match σ x with
    | some (.obj k p) => readInt dm m k p
    | some (.enumC v) => pure v
    | none => pure 0
  | .paren e => val m e
  | .unary op e => do
    let x ← val m e
    let k := dm.promote ((ty dm σ e).getD .int)
    if op = "-" then dm.neg k (dm.convert k x)
    else if op = "~" then pure (dm.bnot k (dm.convert k x))
    else if op = "!" then pure (bit (x == 0))
    else pure (dm.convert k x)
  | .binary op a b => do
    let ka := (ty dm σ a).getD .int
    let kb := (ty dm σ b).getD .int
    let k := dm.commonKind ka kb
    let x ← val m a
    match op with
    | .land => if x == 0 then pure 0 else do return bit ((← val m b) != 0)
    | .lor => if x == 0 then do return bit ((← val m b) != 0) else pure 1
    | op =>
      let y ← val m b
      match arithOf op, cmpOf op with
      | some aop, _ =>
        if aop.isShift then
          dm.arith aop (dm.promote ka) (dm.convert (dm.promote ka) x)
            (dm.convert (dm.promote kb) y)
        else dm.arith aop k (dm.convert k x) (dm.convert k y)
      | none, some cop => pure (DataModel.cmp cop (dm.convert k x) (dm.convert k y))
      | none, none => pure 0
  | .cond c a b => do
    let k := dm.commonKind ((ty dm σ a).getD .int) ((ty dm σ b).getD .int)
    let x ← val m c
    if x != 0 then return dm.convert k (← val m a) else return dm.convert k (← val m b)
  | .comma a b => do
    let _ ← val m a
    val m b
  | _ => pure 0

end safecc.Front.Sem
