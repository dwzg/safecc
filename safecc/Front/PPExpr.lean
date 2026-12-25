-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Grammar
import safecc.C.Integers

/-!
# `#if` expressions

`evalIf` evaluates the controlling expression of `#if` and `#elif` after
macro replacement (C17 §6.10.1p4). The preprocessing tokens become tokens
(`ifToken`), identifiers the constant 0. The tokens are parsed as a
`constant-expression` of the grammar (`PExpr`), and the result is checked
against the grammar as the parser's is (`Tree.check`). The value is that of
an integer constant expression (§6.6) in which every signed integer type
behaves as `intmax_t` and every unsigned one as `uintmax_t`, by the
arithmetic of the program (`DataModel.arith`).

A comma operator may occur in an operand that is not evaluated (§6.6p3).
`&&`, `||` and `?:` evaluate only the operands they need (§6.5.13, §6.5.14,
§6.5.15), so a division by zero in an operand that is not evaluated is no
error.

That the value is the one of §6.10.1 is proved in `safecc.Front.PP.If`.
-/

namespace safecc.Front

open safecc.C
open safecc.C.DataModel (ArithOp CmpOp)

/-! ## Types -/

/-- The two types that integers have in `#if` (§6.10.1p4). -/
inductive MaxTy where
  | intmax
  | uintmax
  deriving DecidableEq, Repr

namespace MaxTy

/-- A type with the range of `intmax_t` or `uintmax_t` (§7.20.1.5), which have
the width of `long long` on every target. -/
def kind : MaxTy → IntKind
  | .intmax => .llong
  | .uintmax => .ullong

/-- What an integer type of the program behaves as (§6.10.1p4). -/
def of (dm : DataModel) (k : IntKind) : MaxTy := if dm.isSigned k then .intmax else .uintmax

/-- The common type of two operands (§6.3.1.8p1): the ranks are equal, so it is
the unsigned one if there is one. -/
def common : MaxTy → MaxTy → MaxTy
  | .intmax, .intmax => .intmax
  | _, _ => .uintmax

end MaxTy

/-! ## Tokens -/

/-- The type of an integer constant in `#if` (§6.10.1p4, §6.4.4.1p5): the first
of its list that can represent the value, where the types have the ranges of
`intmax_t` and `uintmax_t`. -/
def ifConstKind (dm : DataModel) (c : IntConst) : Option IntKind :=
  (intConstKinds c).find? fun k => (c.value : Int) ≤ dm.maxValue (MaxTy.of dm k).kind

/-- The token that a preprocessing token becomes in `#if` (§6.10.1p2, p4). A
character constant has the value and the type that it has in the program
(implementation-defined, J.3.11). -/
def ifToken (dm : DataModel) (t : Tok) : Except String Token :=
  match t.kind with
  | .ident => .ok (.int 0 .int)
  | .ppNumber =>
    match intConst t.s.toList with
    | some c =>
      match ifConstKind dm c with
      | some k => .ok (.int c.value k)
      | none => .error s!"#if: the integer constant {t.s} is too large (C17 6.4.4p2)"
    | none => .error s!"#if: '{t.s}' is not an integer constant (C17 6.6p6)"
  | .charConst => charToken dm t.s
  | .punct => .ok (.punct (undigraph t.s))
  | .stringLit | .other | .lone => .error s!"#if: unexpected '{t.s}'"

/-- The tokens of a controlling expression. -/
def ifTokens (dm : DataModel) : List Tok → Except String (List Token)
  | [] => .ok []
  | t :: ts =>
    match ifToken dm t with
    | .error e => .error e
    | .ok k => (ifTokens dm ts).map (k :: ·)

/-! ## Expressions -/

/-- A binary operator. -/
inductive IfBin where
  | arith (o : ArithOp)
  | cmp (o : CmpOp)
  | land
  | lor
  | comma
  deriving DecidableEq

/-- A unary operator (§6.5.3.3). -/
inductive IfUn where
  | plus
  | neg
  | compl
  | not
  deriving DecidableEq

/-- The spelling of an operator (§6.5.5 to §6.5.12). -/
def arithSym : ArithOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .rem => "%"
  | .shl => "<<" | .shr => ">>" | .band => "&" | .bor => "|" | .bxor => "^"

/-- The spelling of a comparison (§6.5.8, §6.5.9). -/
def cmpSym : CmpOp → String
  | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">=" | .eq => "==" | .ne => "!="

def IfBin.sym : IfBin → String
  | .arith o => arithSym o
  | .cmp o => cmpSym o
  | .land => "&&"
  | .lor => "||"
  | .comma => ","

def IfUn.sym : IfUn → String
  | .plus => "+" | .neg => "-" | .compl => "~" | .not => "!"

/-- The nonterminals of expressions (§6.5), the loosest first. The first right-hand
side of each is the next one. -/
def exprNTs : List NT :=
  [.expression, .assignmentExpression, .conditionalExpression, .logicalOrExpression,
   .logicalAndExpression, .inclusiveOrExpression, .exclusiveOrExpression, .andExpression,
   .equalityExpression, .relationalExpression, .shiftExpression, .additiveExpression,
   .multiplicativeExpression, .castExpression, .unaryExpression, .postfixExpression,
   .primaryExpression, .constant]

/-- The nonterminal of a level. -/
def lvNT (l : Nat) : NT := exprNTs.getD l .constant

/-- The level of an operator: its place in `exprNTs`. -/
def IfBin.lv : IfBin → Nat
  | .comma => 0
  | .lor => 3
  | .land => 4
  | .arith .bor => 5
  | .arith .bxor => 6
  | .arith .band => 7
  | .cmp .eq | .cmp .ne => 8
  | .cmp _ => 9
  | .arith .shl | .arith .shr => 10
  | .arith .add | .arith .sub => 11
  | .arith .mul | .arith .div | .arith .rem => 12

/-- The binary operators but for the comma. -/
def binOps : List IfBin :=
  [.arith .add, .arith .sub, .arith .mul, .arith .div, .arith .rem, .arith .shl, .arith .shr,
   .arith .band, .arith .bor, .arith .bxor, .cmp .lt, .cmp .le, .cmp .gt, .cmp .ge, .cmp .eq,
   .cmp .ne, .land, .lor]

/-- A controlling expression. -/
inductive PExpr where
  | int (v : Nat) (k : IntKind)
  | char (v : Int) (k : IntKind)
  | paren (a : PExpr)
  | un (o : IfUn) (a : PExpr)
  | bin (o : IfBin) (a b : PExpr)
  | cond (c a b : PExpr)

/-- The level of the nonterminal that an expression is made by. -/
def PExpr.lv : PExpr → Nat
  | .int .. | .char .. => 17
  | .paren _ => 16
  | .un .. => 14
  | .bin o _ _ => o.lv
  | .cond .. => 2

/-- A tree of level `l + n` as one of level `l`. -/
def liftTree : Nat → Nat → Tree → Tree
  | 0, _, t => t
  | n + 1, l, t => .node (lvNT l) [liftTree n (l + 1) t]

/-- The derivation tree of an expression, from the nonterminal of its level. -/
def PExpr.core : PExpr → Tree
  | .int v k => .node .constant [.leaf (.int v k)]
  | .char v k => .node .constant [.leaf (.char v k)]
  | .paren a => .node .primaryExpression [.leaf (.punct "("), liftTree a.lv 0 a.core, .leaf (.punct ")")]
  | .un o a => .node .unaryExpression [.node .unaryOperator [.leaf (.punct o.sym)],
      liftTree (a.lv - 13) 13 a.core]
  | .bin o a b => .node (lvNT o.lv) [liftTree (a.lv - o.lv) o.lv a.core, .leaf (.punct o.sym),
      liftTree (b.lv - (o.lv + 1)) (o.lv + 1) b.core]
  | .cond c a b => .node .conditionalExpression [liftTree (c.lv - 3) 3 c.core, .leaf (.punct "?"),
      liftTree a.lv 0 a.core, .leaf (.punct ":"), liftTree (b.lv - 2) 2 b.core]

/-- The derivation tree of an expression from `constant-expression` (§6.6p1). -/
def PExpr.tree (e : PExpr) : Tree := .node .constantExpression [liftTree (e.lv - 2) 2 e.core]

/-! ## Parsing -/

mutual
/-- A constant, a parenthesized expression, or a unary operator applied to
one (§6.5.1, §6.5.3.3). -/
def parseUnary : Nat → List Token → Except String (PExpr × List Token)
  | 0, _ => .error "#if: expression too deep"
  | _ + 1, [] => .error "#if: missing operand"
  | n + 1, t :: ts =>
    match t with
    | .int v k => .ok (.int v k, ts)
    | .char v k => .ok (.char v k, ts)
    | .punct "(" => do
      let (e, ts) ← parseComma n ts
      match ts with
      | .punct ")" :: ts => pure (.paren e, ts)
      | _ => .error "#if: missing )"
    | t =>
      match [IfUn.plus, .neg, .compl, .not].find? fun o => t = .punct o.sym with
      | some o => do
        let (e, ts) ← parseUnary n ts
        pure (.un o e, ts)
      | none => .error s!"#if: unexpected '{t.show}'"

/-- Binary operators of level at least `p`, after `lhs`. -/
def parseBin : Nat → Nat → PExpr → List Token → Except String (PExpr × List Token)
  | 0, _, _, _ => .error "#if: expression too deep"
  | n + 1, p, lhs, ts =>
    match ts with
    | t :: rest =>
      match binOps.find? fun o => t = .punct o.sym with
      | some o =>
        if o.lv < p then .ok (lhs, ts)
        else do
          let (rhs, rest) ← parseUnary n rest
          let (rhs, rest) ← parseBin n (o.lv + 1) rhs rest
          parseBin n p (.bin o lhs rhs) rest
      | none => .ok (lhs, ts)
    | [] => .ok (lhs, [])

/-- `expression` (§6.5.17). There is no assignment here, as no operand is an
lvalue. -/
def parseComma : Nat → List Token → Except String (PExpr × List Token)
  | 0, _ => .error "#if: expression too deep"
  | n + 1, ts => do
    let (a, ts) ← parseCond n ts
    parseCommas n a ts

/-- The rest of an `expression` after `lhs`. -/
def parseCommas : Nat → PExpr → List Token → Except String (PExpr × List Token)
  | 0, _, _ => .error "#if: expression too deep"
  | n + 1, lhs, ts =>
    match ts with
    | .punct "," :: ts => do
      let (b, ts) ← parseCond n ts
      parseCommas n (.bin .comma lhs b) ts
    | ts => .ok (lhs, ts)

/-- `conditional-expression` (§6.5.15). -/
def parseCond : Nat → List Token → Except String (PExpr × List Token)
  | 0, _ => .error "#if: expression too deep"
  | n + 1, ts => do
    let (lhs, ts) ← parseUnary n ts
    let (c, ts) ← parseBin n 3 lhs ts
    match ts with
    | .punct "?" :: ts => do
      let (a, ts) ← parseComma n ts
      match ts with
      | .punct ":" :: ts => do
        let (b, ts) ← parseCond n ts
        pure (.cond c a b, ts)
      | _ => .error "#if: missing :"
    | ts => pure (c, ts)
end

/-- Parse a controlling expression. That the result stands for a derivation of
the tokens is checked, as for the parser of phase 7 (`safecc.Front.parse`). -/
def parseIf (ts : List Token) : Except String PExpr := do
  if ts.isEmpty then throw "#if: no expression"
  let (e, rest) ← parseCond (8 * ts.length + 8) ts
  match rest with
  | [] =>
    if e.tree.check (.n .constantExpression) ∧ e.tree.yield = ts then pure e
    else throw "internal error: #if: the expression is no derivation of its tokens"
  | t :: _ => throw s!"#if: unexpected '{t.show}'"

/-! ## Values -/

/-- The type of an expression, evaluated or not (§6.5.3.3, §6.5.5 to §6.5.17):
that of `!`, comparisons, `&&` and `||` is `int`; a shift has the type of its
left operand. -/
def PExpr.ty (dm : DataModel) : PExpr → MaxTy
  | .int _ k | .char _ k => .of dm k
  | .paren a => a.ty dm
  | .un .not _ => .intmax
  | .un _ a => a.ty dm
  | .bin (.arith o) a b => if o.isShift then a.ty dm else .common (a.ty dm) (b.ty dm)
  | .bin (.cmp _) _ _ | .bin .land _ _ | .bin .lor _ _ => .intmax
  | .bin .comma _ b => b.ty dm
  | .cond _ a b => .common (a.ty dm) (b.ty dm)

/-- An operation without a defined result. -/
def ifUB {α : Type} (x : Except UB α) : Except String α :=
  match x with
  | .ok a => .ok a
  | .error .signedOverflow => .error "#if: signed overflow (undefined, C17 6.5p5)"
  | .error .divByZero => .error "#if: division by zero (undefined, C17 6.5.5p5)"
  | .error .divOverflow => .error "#if: signed overflow (undefined, C17 6.5.5p6)"
  | .error .shiftCount => .error "#if: shift count out of range (undefined, C17 6.5.7p3)"
  | .error _ => .error "#if: left shift of a negative value, or signed overflow (undefined, C17 6.5.7p4)"

/-- The value of a controlling expression (§6.10.1p4, §6.6). -/
def PExpr.eval (dm : DataModel) : PExpr → Except String Int
  | .int v _ => .ok v
  | .char v _ => .ok v
  | .paren a => a.eval dm
  | .un o a => do
    let x ← a.eval dm
    match o with
    | .plus => pure x
    | .neg => ifUB (dm.neg (a.ty dm).kind x)
    | .compl => pure (dm.bnot (a.ty dm).kind x)
    | .not => pure (if x = 0 then 1 else 0)
  | .bin (.arith o) a b => do
    let x ← a.eval dm
    let y ← b.eval dm
    if o.isShift then ifUB (dm.arith o (a.ty dm).kind x y)
    else
      let k := (MaxTy.common (a.ty dm) (b.ty dm)).kind
      ifUB (dm.arith o k (dm.convert k x) (dm.convert k y))
  | .bin (.cmp o) a b => do
    let x ← a.eval dm
    let y ← b.eval dm
    let k := (MaxTy.common (a.ty dm) (b.ty dm)).kind
    pure (DataModel.cmp o (dm.convert k x) (dm.convert k y))
  | .bin .land a b => do
    let x ← a.eval dm
    if x = 0 then pure 0 else do let y ← b.eval dm; pure (if y = 0 then 0 else 1)
  | .bin .lor a b => do
    let x ← a.eval dm
    if x ≠ 0 then pure 1 else do let y ← b.eval dm; pure (if y = 0 then 0 else 1)
  | .bin .comma _ _ => .error "#if: a comma operator in an operand that is evaluated (C17 6.6p3)"
  | .cond c a b => do
    let x ← c.eval dm
    let r ← if x ≠ 0 then a.eval dm else b.eval dm
    pure (dm.convert (MaxTy.common (a.ty dm) (b.ty dm)).kind r)

/-- The value of a controlling expression's tokens, after `defined` and
macro replacement: whether it is nonzero (§6.10.1p3). -/
def evalIf (dm : DataModel) (ts : List Tok) : Except String Bool := do
  let ks ← ifTokens dm ts
  let e ← parseIf ks
  let v ← e.eval dm
  pure (v ≠ 0)

end safecc.Front
