-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Interp

/-!
# 64-bit integers on RV32: types and names

What the lowering of `safecc.Front.Wide` does to types, initializers and
names, and which programs it leaves as they are (`narrowProg`).
-/

namespace safecc.Front.Wide

open safecc.C

/-- The tag of the structure that stands for a wide integer, and the
prefix of the names of the functions on it: identifiers that are reserved
for the implementation (§7.1.3). -/
def tag : String := "__safecc_ll"

/-- The structure type that stands for a wide integer. -/
def S : CType := .composite .struct tag

def U : CType := .int .uint
def I : CType := .int .int

section
variable (dm : DataModel)

/-- Whether integers of kind `k` do not fit a register of 32 bits. -/
def wide (k : IntKind) : Bool := dm.width k > 32

/-- Whether a type is a wide integer type. -/
def wideT : CType → Bool
  | .int k => wide dm k
  | _ => false

mutual
/-- A type, with the structure for every wide integer type in it. -/
def ty : CType → CType
  | .int k => if wide dm k then S else .int k
  | .pointer q t => .pointer q (ty t)
  | .array t n => .array (ty t) n
  | .function r ps v => .function (ty r) (tys ps) v
  | t => t
def tys : List CType → List CType
  | [] => []
  | t :: ts => ty t :: tys ts
end

/-- The integer kind of the value of an expression of integer type. -/
def kindOf : Expr → Option IntKind
  | .intConst k _ => some k
  | .load (.int k) _ => some k
  | .unop _ k _ | .binop _ k _ _ => some k
  | .lnot _ | .cmp .. | .ptrCmp .. | .logAnd .. | .logOr .. => some .int
  | .cast _ (.int k) _ => some k
  | .cond _ e1 _ => kindOf e1
  | .assign (.int k) _ _ => some k
  | .ptrDiff .. => some .long
  | .assignOp lk .. => some lk
  | .vload (.int k) _ | .vstore (.int k) _ _ => some k
  | .comma _ e2 => kindOf e2
  | .call (.function (.int k) _ _) _ _ => some k
  | _ => none

/-- Whether the value of an expression is a wide integer. -/
def wideE (e : Expr) : Bool :=
  match kindOf e with
  | some k => wide dm k
  | none => false

/-- Whether evaluating an expression changes nothing and gives the same
result, or fails the same way, whenever nothing has changed in between:
it is made of names, members (§6.5.2.3p3), elements (§6.5.2.1p2), objects
pointers point to, values of objects that are not volatile, constants and
integer arithmetic. Such an lvalue may be evaluated where its object is
read and again where it is assigned. -/
def simpleLv : Expr → Bool
  | .var _ => true
  | .intConst _ _ => true
  | .member e _ _ _ => simpleLv e
  | .deref e => simpleLv e
  | .load _ e => simpleLv e
  | .decay e => simpleLv e
  | .ptrAdd _ e g => simpleLv e && simpleLv g
  | .unop _ _ e => simpleLv e
  | .binop _ _ a b => simpleLv a && simpleLv b
  | .cast (.int _) (.int _) e => simpleLv e
  | _ => false

/-- An item of an initializer: a wide integer is its two words, the low
one first. -/
def item : InitItem → List InitItem
  | .int off k v =>
    if wide dm k then
      let n := (v % 2 ^ 64).toNat
      [.int off .uint (n % 2 ^ 32 : Nat), .int (off + 4) .uint (n / 2 ^ 32 : Nat)]
    else [.int off k v]
  | i => [i]

end

/-- Whether a name is one of those this pass adds. -/
def reserved (x : String) : Bool := x.startsWith tag

mutual
/-- Whether an integer type wider than 32 bits does not occur in a type. -/
def narrowTy (dm : DataModel) : CType → Bool
  | .int k => !wide dm k
  | .pointer _ t | .array t _ => narrowTy dm t
  | .function r ps _ => narrowTy dm r && narrowTys dm ps
  | _ => true
def narrowTys (dm : DataModel) : List CType → Bool
  | [] => true
  | t :: ts => narrowTy dm t && narrowTys dm ts
end

mutual
/-- Whether an expression has no integer wider than 32 bits: no such type
and no operator on one. -/
def narrowExpr (dm : DataModel) : Expr → Bool
  | .intConst k _ => !wide dm k
  | .nullPtr t => narrowTy dm t
  | .var _ | .funcAddr _ => true
  | .deref e | .member e _ _ _ | .addrOf e | .decay e | .lnot e => narrowExpr dm e
  | .load t e | .vload t e => narrowTy dm t && narrowExpr dm e
  | .unop _ k e => !wide dm k && narrowExpr dm e
  | .binop _ k a b | .cmp _ k a b => !wide dm k && narrowExpr dm a && narrowExpr dm b
  | .ptrCmp _ a b | .logAnd a b | .logOr a b | .comma a b => narrowExpr dm a && narrowExpr dm b
  | .ptrAdd t a b | .ptrDiff t a b | .assign t a b | .ptrAssignAdd t _ a b
  | .vstore t a b =>
    narrowTy dm t && narrowExpr dm a && narrowExpr dm b
  | .cast s d e => narrowTy dm s && narrowTy dm d && narrowExpr dm e
  | .cond c a b => narrowExpr dm c && narrowExpr dm a && narrowExpr dm b
  | .assignOp lk _ ck _ a b => !wide dm lk && !wide dm ck && narrowExpr dm a && narrowExpr dm b
  | .call t f args => narrowTy dm t && narrowExpr dm f && narrowExprs dm args
def narrowExprs (dm : DataModel) : List Expr → Bool
  | [] => true
  | e :: es => narrowExpr dm e && narrowExprs dm es
end

/-- Whether a statement has no integer wider than 32 bits. -/
def narrowStmt (dm : DataModel) : Stmt → Bool
  | .skip | .break | .continue | .goto _ => true
  | .expr e => narrowExpr dm e
  | .return e => e.all (narrowExpr dm)
  | .seq a b => narrowStmt dm a && narrowStmt dm b
  | .ite c a b => narrowExpr dm c && narrowStmt dm a && narrowStmt dm b
  | .while c b | .doWhile b c => narrowExpr dm c && narrowStmt dm b
  | .for c s b => c.all (narrowExpr dm) && s.all (narrowExpr dm) && narrowStmt dm b
  | .block ds b => ds.all (fun d => narrowTy dm d.2) && narrowStmt dm b
  | .labeled _ s => narrowStmt dm s
  | .switch k e b => !wide dm k && narrowExpr dm e && narrowStmt dm b
  | .uninit _ t => narrowTy dm t

/-- Whether the functions of a program have no integer wider than 32 bits,
and no initializer has one: `lower` leaves such a program as it is. An
object with static storage duration, or a member, may have such a type:
no function reads or writes it as an integer (the elaborator's own
object, `Elab.scratchName`, is one in every program), and the compiler
needs only its size. -/
def narrowProg (dm : DataModel) (p : Program) : Bool :=
  p.globals.all (fun g => g.init.all fun
    | .int _ k _ => !wide dm k
    | .addr .. => true) &&
  p.funs.all fun f => narrowTy dm f.ret && f.params.all (fun d => narrowTy dm d.2) && narrowStmt dm f.body

end safecc.Front.Wide
