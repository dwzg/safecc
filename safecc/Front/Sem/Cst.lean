-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Ast
import safecc.Front.Headers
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

An operation without a value, as one whose behaviour is undefined, is left
to the execution (§6.6p4). Enumeration constants are among them only in the
initializers of objects with static storage duration (`trCst`), and of `sizeof`
only that of a type that keywords name.
-/

namespace safecc.Front.Sem

open safecc.C

/-- The floating types of the fragment (§6.2.5p10). -/
def fragFlt : FloatKind → Bool := fun _ => true

/-- The name that `va_start` of `<stdarg.h>` expands to for the value it
gives its first operand (§7.16.1.4); not an identifier of the program
(§7.1.3p1). -/
def reserved (x : String) : Bool := x == "__safecc_va_start"

/-- `0` or `1` for a truth value (§6.5.3.3p5, §6.5.8p6, §6.5.13p3). -/
def bit (b : Bool) : Int := if b then 1 else 0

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

/-- A comparison of two constants (§6.5.8p6, §6.5.9p3), with the usual
arithmetic conversions (§6.5.8p3, §6.5.9p4, §6.3.1.8): an `int`, 1 or 0. -/
def CstV.cmp (op : DataModel.CmpOp) : CstV → CstV → Option CstV
  | .int ka x, .int kb y =>
    let k := dm.commonKind ka kb
    some (.int .int (DataModel.cmp op (dm.convert k x) (dm.convert k y)))
  | a, b =>
    let k := match a, b with
      | .flt ka _, .flt kb _ => fcommon ka kb
      | .flt k _, _ | _, .flt k _ => k
      | _, _ => .double
    match a.conv dm (.float k), b.conv dm (.float k) with
    | some (.flt _ x), some (.flt _ y) => ((FOp.cmp op k x y).val dm).bind (·.cst (.int .int))
    | _, _ => none

/-- The type of a conditional operator whose second and third operands are
the constants `a` and `b` (§6.5.15p5): that of the usual arithmetic
conversions (§6.3.1.8p1). -/
def CstV.common : CstV → CstV → CType
  | .int ka _, .int kb _ => .int (dm.commonKind ka kb)
  | .flt ka _, .flt kb _ => .float (fcommon ka kb)
  | .flt k _, .int .. | .int .., .flt k _ => .float k

/-- `-c` (§6.5.3.3p3). -/
def CstV.neg : CstV → Option CstV
  | .int k x =>
    match dm.neg (dm.promote k) (dm.convert (dm.promote k) x) with
    | .ok z => some (.int (dm.promote k) z)
    | .error _ => none
  | .flt k b => some (.flt k (Ieee.neg (fmtOf k) b))

/-- Whether a constant compares unequal to 0, as `!`, `&&`, `||` and `?:` ask
(§6.5.3.3p5, §6.5.13p3, §6.5.14p3, §6.5.15p4); of a floating type only with
`ld` (`fcValG`): when the program runs the comparison is an operation. -/
def CstV.truth (ld : Bool) : CstV → Option Bool
  | .int _ x => some (x != 0)
  | .flt k b => if ld then some (Ieee.nonzero (fmtOf k) b) else none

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

/-- The comparison of a binary operator, or `none`. -/
def cstCmp : Ast.BinOp → Option DataModel.CmpOp
  | .lt => some .lt | .gt => some .gt | .le => some .le | .ge => some .ge
  | .eq => some .eq | .ne => some .ne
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

/-- An expression whose evaluation has no side effect and calls no
function, as its form shows (§5.1.2.3p2): of identifiers, integer
constants, members, subscripts, casts, the unary `*`, `&`, `+`, `-` and `~`, and the binary
arithmetic operators, the same as `quietE` takes. As an
lvalue it may be evaluated twice (§6.5.16.2p3) where nothing is stored in
between. -/
def pureE : Ast.Expr → Bool
  | .ident _ | .const (.int ..) | .const (.char ..) => true
  | .paren e | .member e _ _ | .cast _ e => pureE e
  | .unary op e => (op == "*" || op == "&" || op == "+" || op == "-" || op == "~") && pureE e
  | .index a i => pureE a && pureE i
  | .binary op a b => (cstOp op).isSome && pureE a && pureE b
  | _ => false

theorem quietE_pureE : ∀ e, quietE e = true → pureE e = true := by
  intro e
  induction e using quietE.induct <;> intro h <;> simp_all [quietE, pureE]

/-- An expression that designates the same object however often it is
evaluated, whatever the memory, with no effect: an identifier, or a
member (`.`) of such an expression, in parentheses or not. -/
def bfBase : Ast.Expr → Bool
  | .ident _ => true
  | .paren e => bfBase e
  | .member e false _ => bfBase e
  | _ => false

/-- An expression of constants, identifiers that `P` holds of and operators, none
of which has a side effect or gives a value of a floating type, as its form shows,
where `P` holds of no object of such a type. -/
def intS (P : String → Bool) : Ast.Expr → Bool
  | .ident x => P x
  | .const (.int ..) | .const (.char ..) => true
  | .paren e | .unary _ e => intS P e
  | .binary _ a b => intS P a && intS P b
  | _ => false

theorem intS_mono {P Q : String → Bool} (h : ∀ x, P x = true → Q x = true) :
    ∀ e, intS P e = true → intS Q e = true := by
  intro e
  induction e using intS.induct <;> intro he <;> simp_all [intS]

/-- An expression whose evaluation calls no function and has no side effects, as
its form shows, but those of `x++`, `x--`, `++x`, `--x`, `x = e` and `x op= e` on
identifiers `x` that `P` holds of, the last with an `e` of integers (`intS`). Where `P` says that `x` is no object of a floating type
(`nfId`), it leaves the implementation's object for a value (`Elab.scratchName`)
as it is: `x++` on one of a floating type keeps the old value there. -/
def stepS (P : String → Bool) : Ast.Expr → Bool
  | .ident _ | .const _ | .sizeofE _ | .sizeofT _ | .alignofT _ => true
  | .postfix _ (.ident x) | .prefix _ (.ident x) => P x
  | .assign op (.ident x) e => P x && (if op == "=" then stepS P e else intS P e)
  | .paren e | .member e _ _ | .cast _ e | .unary _ e => stepS P e
  | .index a b | .binary _ a b | .comma a b => stepS P a && stepS P b
  | .cond a b c => stepS P a && stepS P b && stepS P c
  | _ => false

theorem stepS_mono {P Q : String → Bool} (h : ∀ x, P x = true → Q x = true) :
    ∀ e, stepS P e = true → stepS Q e = true := by
  intro e
  induction e using stepS.induct <;> intro he <;>
    first
    | (simp_all [stepS]; done)
    | (rename_i op x e ih
       simp only [stepS, Bool.and_eq_true] at he ⊢
       refine ⟨h x he.1, ?_⟩
       split at he <;> rename_i ho <;> simp only [ho, Bool.false_eq_true, ↓reduceIte]
       · exact ih he.2
       · exact intS_mono h e he.2)

/-- An expression whose evaluation calls no function and has no side effects
but those of `x++`, `x--`, `++x`, `--x` and `x = e` on identifiers `x`, as its form
shows, and that selects a member of nothing with side effects (a bit-field is
then read through that object): so it leaves the implementation's object for the
address of an lvalue (`Elab.placeName`) as it is. -/
def calmE : Ast.Expr → Bool
  | .ident _ | .const _ | .string _ | .sizeofE _ | .sizeofT _ | .alignofT _ => true
  | .postfix _ (.ident _) | .prefix _ (.ident _) => true
  | .assign op (.ident _) e => op == "=" && calmE e
  | .member e _ _ => pureE e
  | .paren e | .cast _ e | .unary _ e => calmE e
  | .index a b | .binary _ a b | .comma a b => calmE a && calmE b
  | .cond a b c => calmE a && calmE b && calmE c
  | _ => false

/-- Whether an expression is a member (§6.5.2.3), in parentheses or not. -/
def memE : Ast.Expr → Bool
  | .member .. => true
  | .paren e => memE e
  | _ => false

/-- Whether the assignment `l op r` may have to keep the address that `l` gives
while `r` is evaluated, in an object that is not one for the whole unit, as `r`
may call a function or keep another address (`calmE`), by their form alone. A
simple assignment keeps an address for a bit-field only. Not every one of these
keeps its address: `l` may be evaluated after `r` (`formWay`), or twice. That is
known by the types only, and the levels need not be next to each other. -/
def keepsE (op : String) (l r : Ast.Expr) : Bool :=
  (op != "=" || memE l) && !bfBase l && !calmE r

mutual
/-- How deep the assignments of an expression nest that keep an address while
their right operands are evaluated (`keepsE`), each in the right operand of the
one before. The level of the assignment `l op r` is `keepD r`: those in `r` have a
smaller one, and those in `l` are finished when its address is kept. -/
def keepD : Ast.Expr → Nat
  | .assign op l r => max (keepD l) (if keepsE op l r then keepD r + 1 else keepD r)
  | .paren e | .member e _ _ | .cast _ e | .unary _ e | .prefix _ e | .postfix _ e => keepD e
  | .index a b | .binary _ a b | .comma a b => max (keepD a) (keepD b)
  | .cond a b c => max (keepD a) (max (keepD b) (keepD c))
  | .call f as => max (keepD f) (keepDL as)
  | .trailing _ as => keepDL as
  | .compound _ items _ => keepDI items
  | .generic _ as => keepDG as
  | _ => 0

/-- `keepD` for the arguments of a call. -/
def keepDL : List Ast.Expr → Nat
  | [] => 0
  | e :: es => max (keepD e) (keepDL es)

/-- `keepD` for the expressions of an initializer list. -/
def keepDI : List Ast.InitItem → Nat
  | [] => 0
  | .mk _ (.expr e) :: rest => max (keepD e) (keepDI rest)
  | .mk _ (.list items _) :: rest => max (keepDI items) (keepDI rest)

/-- `keepD` for the expressions of generic associations. -/
def keepDG : List Ast.GenericAssoc → Nat
  | [] => 0
  | .mk _ e :: rest => max (keepD e) (keepDG rest)
end

/-- How the implementation finds the object of `E1 op= E2`, `++E1`, `--E1`,
`E1++` or `E1--` where an operand has a floating type (§6.5.16.2p3, §6.5.2.4p2,
§6.5.3.1p2). The core language has no such operation on floating types: the
object is read, the operation is a call, and the object is stored, so its
address is needed twice.
- `twice`: `E1` has no side effect, and is evaluated for each, after `E2`.
- `after`: `E1` is evaluated once, after `E2`, and its address kept in the
  implementation's own object (`Elab.placeName`).
- `before`: the same, but before `E2`. Where `E2` may call a function or keep an
  address itself (`calmE`), the object that keeps the address is one of the
  function for the level of the assignment (`Elab.placeNm`).
- `none`: no such way. The program is outside the fragment. -/
inductive LvWay
  | twice
  | after
  | before
  | none
deriving DecidableEq, Repr

/-- The way for `E1`, `l`, and `E2`, `r`, by their form (§6.5.16p3: the
evaluations of the operands are unsequenced). `P` says whether an identifier
designates an object of no floating type, if that is known. An `E1` with side
effects is evaluated after `E2`, if it leaves the object where the
implementation keeps the value of `E2` as it is (`stepS`): what checks the
address, for the safe profile, is then followed by the access. Else it is
evaluated first.
There is no way where it depends on an identifier that `P` does not know. -/
def formWay (P : String → Option Bool) (l r : Ast.Expr) : LvWay :=
  if pureE l then .twice
  else if stepS (fun x => P x == some true) l then .after
  else if stepS (fun x => P x != some false) l then .none
  else .before

/-- The way does not change where the types of more identifiers are known, if
there is one. -/
theorem formWay_mono {P Q : String → Option Bool} (h : ∀ x b, P x = some b → Q x = some b) {l r : Ast.Expr}
    (hw : formWay P l r ≠ .none) : formWay Q l r = formWay P l r := by
  have m1 : stepS (fun x => P x == some true) l = true → stepS (fun x => Q x == some true) l = true :=
    stepS_mono (fun x hx => by simpa using h x true (by simpa using hx)) l
  have m2 : stepS (fun x => Q x != some false) l = true → stepS (fun x => P x != some false) l = true :=
    stepS_mono (fun x hx => by
      simp only [bne_iff_ne, ne_eq] at hx ⊢
      exact fun e => hx (h x false e)) l
  have m3 : stepS (fun x => Q x == some true) l = true → stepS (fun x => Q x != some false) l = true :=
    stepS_mono (fun x hx => by
      simp only [beq_iff_eq, bne_iff_ne, ne_eq] at hx ⊢
      rw [hx]; simp) l
  unfold formWay at hw ⊢
  by_cases h1 : pureE l = true
  · simp only [h1, ↓reduceIte]
  by_cases h2 : stepS (fun x => P x == some true) l = true
  · simp only [h1, h2, m1 h2, ↓reduceIte]
  by_cases h3 : stepS (fun x => P x != some false) l = true
  · simp [h1, h2, h3] at hw
  · have h4 : ¬ stepS (fun x => Q x != some false) l = true := fun e => h3 (m2 e)
    have h5 : ¬ stepS (fun x => Q x == some true) l = true := fun e => h4 (m3 e)
    simp only [h1, h2, h3, h4, h5, ↓reduceIte]

/-- The way for an assignment to the bit-field `l`, `l = r` or `l op= r`: `twice`
where the program names the object that `l` is a member of (`bfBase`), at whose
bytes it is; else its address is kept, as the bytes that hold the bit-field are
read and stored one after the other. An `l` without side effects is evaluated
after `r`. -/
def bfWay (P : String → Option Bool) (l r : Ast.Expr) : LvWay :=
  if bfBase l then .twice else if pureE l then .after else formWay P l r

theorem bfWay_mono {P Q : String → Option Bool} (h : ∀ x b, P x = some b → Q x = some b) {l r : Ast.Expr}
    (hw : bfWay P l r ≠ .none) : bfWay Q l r = bfWay P l r := by
  unfold bfWay at hw ⊢
  by_cases h1 : bfBase l = true
  · simp only [h1, ↓reduceIte]
  by_cases h2 : pureE l = true
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    exact formWay_mono h hw

theorem bfWay_cases {P : String → Option Bool} {l r : Ast.Expr} (hw : bfWay P l r ≠ .none) :
    bfBase l = true ∧ bfWay P l r = .twice ∨
      bfBase l = false ∧ (bfWay P l r = .after ∨ bfWay P l r = .before) := by
  unfold bfWay at hw ⊢
  cases h1 : bfBase l with
  | true => exact .inl ⟨rfl, rfl⟩
  | false =>
    refine .inr ⟨rfl, ?_⟩
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    cases h2 : pureE l with
    | true => exact .inl rfl
    | false =>
      simp only [h2, Bool.false_eq_true, ↓reduceIte, formWay] at hw ⊢
      split
      · exact .inl rfl
      · split
        · simp_all
        · exact .inr rfl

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

/-- The arithmetic type that a type name of such specifiers names, with
`long double` if `ld`. -/
def castNum (ld : Bool) : Ast.TypeName → Option CType
  | .mk ss (.mk [] .none) => (primNames ss).bind fun ks =>
      (if ld then (["long", "double"], .float .longDouble) :: castPrims else castPrims).lookup ks
  | _ => none

/-- The size of an arithmetic type (§6.2.6.1p4), which is its alignment too (the
psABI's). -/
def numSize : CType → Nat
  | .int k => dm.sizeOf k
  | .float k => fltSize k
  | _ => 0

/-- **The value of an expression that is built from constants** (§6.6p8):
integer, character and floating constants (§6.4.4) and the enumeration
constants `ec` (§6.4.4.3p2), in parentheses, with
unary `+` and `-`, the binary arithmetic operators and the comparisons, casts to the
arithmetic types that a list of keywords names (`castPrims`), `sizeof` of such a
type (§6.5.3.4p2), `~`, `!`, `&&`, `||` and the conditional operator. Of the operands of
`?:`, `&&` and `||` not all are evaluated (§6.5.13p4, §6.5.14p4, §6.5.15p4), but
all must have a value here. With `ld`, a comparison of a floating value with 0 by
one of these four (`CstV.truth`), and constants of type `long double` and casts to it too: those of
the initializer of an object with static storage duration (§6.7.9p4), which is
computed before the program starts. In other expressions they are left to the
execution, as the implementation makes a value of that type when the program
runs (`FOp.ldc`). -/
def fcValG (ld : Bool) (ec : String → Option Int) : Ast.Expr → Option CstV
  | .const (.int v k) | .const (.char v k) => if dm.inRange k v then some (.int k v) else none
  | .const (.float sp) => (fltConst sp).bind fun r => if r.1 = .longDouble && !ld then none else some (.flt r.1 r.2)
  | .ident x => if reserved x then none else (ec x).bind fun v => if dm.inRange .int v then some (.int .int v) else none
  | .paren e => fcValG ld ec e
  | .unary op e =>
    if op = "-" then (fcValG ld ec e).bind (·.neg dm)
    else if op = "+" then (fcValG ld ec e).map (·.pos dm)
    else if op = "!" then ((fcValG ld ec e).bind (·.truth ld)).map fun b => .int .int (bit !b)
    else match fcValG ld ec e with
      | some (.int k x) =>
        if op = "~" then some (.int (dm.promote k) (dm.bnot (dm.promote k) (dm.convert (dm.promote k) x)))
        else none
      | _ => none
  | .binary op a b =>
    match cstOp op, fcValG ld ec a, fcValG ld ec b with
    | some aop, some x, some y => CstV.arith dm aop x y
    | none, some x, some y =>
      match cstCmp op with
      | some cop => CstV.cmp dm cop x y
      | none =>
        match x.truth ld, y.truth ld with
        | some x, some y => some (.int .int (bit (if op = .land then x && y else x || y)))
        | _, _ => none
    | _, _, _ => none
  | .cond c a b =>
    match fcValG ld ec c, fcValG ld ec a, fcValG ld ec b with
    | some x, some y, some z => (x.truth ld).bind fun x => (if x then y else z).conv dm (CstV.common dm y z)
    | _, _, _ => none
  | .cast tn e =>
    match castNum ld tn with
    | some t => (fcValG ld ec e).bind (·.conv dm t)
    | none => none
  | .sizeofT tn =>
    match castNum true tn with
    | some t =>
      if dm.inRange (Front.ptrKind dm).toUnsigned (numSize dm t) then
        some (.int (Front.ptrKind dm).toUnsigned (numSize dm t))
      else none
    | none => none
  | _ => none

/-- The value of an expression that is built from constants, none of them a
`long double` nor an enumeration constant (`fcValG`): the function needs no
scope. An operation on another constant has the same value when the program
runs. -/
abbrev fcVal (e : Ast.Expr) : Option CstV := fcValG dm false (fun _ => none) e

/-- The value of a floating constant, in parentheses or not, that is no `long
double`: the operand that a cast to an integer type may have in an integer
constant expression (§6.6p6). -/
def fltImm : Ast.Expr → Option CstV
  | .const (.float sp) => fcVal dm (.const (.float sp))
  | .paren e => fltImm e
  | _ => none

/-- The constant that the expression `e` gives an object of the type `t` with
static storage duration that it initializes (§6.7.9p4, p11), with the
enumeration constants `ec` in scope: that of an
expression built from constants (`fcValG`), converted to the type
(§6.5.16.1p2). None for another initializer, as an address constant. -/
def trCst (ec : String → Option Int) (t : CType) (e : Ast.Expr) : Option CstV :=
  (fcValG dm true ec e).bind (·.conv dm t)

end safecc.Front.Sem
