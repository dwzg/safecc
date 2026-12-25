-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Literal

/-!
# Preprocessing tokens in context, and `#if` expressions

`Tok` is a preprocessing token as the preprocessor sees it: its class and
spelling, whether white space precedes it, whether it starts a line, and
whether it is a macro's name that must stay as it is (§6.10.3.4p2).

`evalIf` evaluates the controlling expression of `#if` and `#elif` after
macro replacement (C17 §6.10.1p4): an integer constant expression (§6.6)
in which every integer type behaves as `intmax_t` or `uintmax_t` (64 bits
on every safecc target), identifiers are 0, and character constants have
the values they have in the program; `u` and `U` ones have an unsigned type
(§6.4.4.4p11). A comma operator may occur in an operand that is not
evaluated (§6.6p3). `&&`, `||` and `?:` evaluate only the
operands they need (§6.5.13, §6.5.14, §6.5.15), so a division by zero in
an operand that is not evaluated is no error. Overflow of a signed
operation, division by zero and a shift by a negative or too large count
are undefined (§6.5p5, §6.5.5p5, §6.5.7p3) and reported.
-/

namespace safecc.Front

/-- A preprocessing token in context. -/
structure Tok where
  kind : Kind
  s : String
  /-- White space (or a new-line) precedes it. -/
  sp : Bool := false
  /-- It is the first token of a source line. -/
  bol : Bool := false
  /-- The physical line it is on. -/
  line : Nat := 0
  /-- It is a macro's name that was found while that macro was being replaced,
  and is no longer available for replacement (§6.10.3.4p2). -/
  fixed : Bool := false
  deriving Repr, Inhabited, BEq

namespace Tok

def isPunct (t : Tok) (p : String) : Bool := t.kind == .punct && t.s == p

/-- `#`, or its digraph `%:` (§6.4.6p3). -/
def isHash (t : Tok) : Bool := t.isPunct "#" || t.isPunct "%:"

/-- `##`, or its digraph `%:%:`. -/
def isHashHash (t : Tok) : Bool := t.isPunct "##" || t.isPunct "%:%:"

def isIdent (t : Tok) (name : String) : Bool := t.kind == .ident && t.s == name

end Tok

/-! ## Values -/

/-- A value of `#if` arithmetic: of type `intmax_t` or `uintmax_t`. -/
structure PVal where
  v : Int
  uns : Bool
  deriving Repr, DecidableEq

def maxS : Int := 2 ^ 63 - 1
def minS : Int := -(2 ^ 63)
def modU : Int := 2 ^ 64

/-- Convert to `uintmax_t` (§6.3.1.3p2). -/
def PVal.toU (a : PVal) : PVal := { v := a.v % modU, uns := true }

/-- The result of a signed operation, or the error of its overflow. -/
def signedResult (v : Int) : Except String PVal :=
  if minS ≤ v ∧ v ≤ maxS then .ok { v, uns := false }
  else .error "#if: signed overflow (undefined, C17 6.5p5)"

/-- The usual arithmetic conversions (§6.3.1.8) of two values. -/
def conv (a b : PVal) : PVal × PVal :=
  if a.uns || b.uns then (a.toU, b.toU) else (a, b)

/-- The bits of a value, as an unsigned 64-bit number. -/
def bits (a : PVal) : Nat := (a.v % modU).toNat

/-- A value from 64 bits, of the given signedness. -/
def ofBits (n : Nat) (uns : Bool) : PVal :=
  if uns || n < 2 ^ 63 then { v := n, uns } else { v := (n : Int) - modU, uns }

def boolVal (b : Bool) : PVal := { v := if b then 1 else 0, uns := false }

/-! ## Expressions -/

/-- A controlling expression. -/
inductive PExpr where
  | num (v : PVal)
  | un (op : String) (a : PExpr)
  | bin (op : String) (a b : PExpr)
  | cond (c a b : PExpr)

/-- Whether an expression has type `uintmax_t` (§6.5.3.3, §6.5.15p5: the
result of `!`, comparisons, `&&` and `||` is signed; a shift has the type
of its left operand). -/
def PExpr.uns : PExpr → Bool
  | .num v => v.uns
  | .un "!" _ => false
  | .un _ a => a.uns
  | .bin op a b =>
    if op ∈ ["<", ">", "<=", ">=", "==", "!=", "&&", "||"] then false
    else if op = "<<" ∨ op = ">>" then a.uns
    else if op = "," then b.uns
    else a.uns || b.uns
  | .cond _ a b => a.uns || b.uns

/-- The binary operators by precedence (§6.5.5 to §6.5.14), loosest first. -/
def precOf (op : String) : Option Nat :=
  match op with
  | "||" => some 1 | "&&" => some 2 | "|" => some 3 | "^" => some 4 | "&" => some 5
  | "==" | "!=" => some 6 | "<" | ">" | "<=" | ">=" => some 7 | "<<" | ">>" => some 8
  | "+" | "-" => some 9 | "*" | "/" | "%" => some 10
  | _ => none

/-- The value of an integer constant in `#if` (§6.10.1p4, §6.4.4.1p5–p6):
`uintmax_t` if it has `u`, or if it is octal or hexadecimal and too large
for `intmax_t`. -/
def constVal (s : String) : Except String PVal :=
  match intConst s.toList with
  | some c =>
    if c.unsigned then
      if c.value < 2 ^ 64 then .ok { v := c.value, uns := true }
      else .error "#if: integer constant too large"
    else if c.value ≤ 2 ^ 63 - 1 then .ok { v := c.value, uns := false }
    else if !c.decimal ∧ c.value < 2 ^ 64 then .ok { v := c.value, uns := true }
    else .error "#if: integer constant too large (C17 6.4.4.1p6)"
  | none => .error s!"#if: '{s}' is not an integer constant"

/-- The value of a character constant in `#if`: as in the program
(§6.10.1p4). A plain one has type `int` and the value of its one `char`,
which is unsigned on RISC-V, or of its several bytes (`multiChar`); `L`,
`u` and `U` ones the value of their last character. Their types are
`wchar_t`, which is `int` on RISC-V, and `char16_t` and `char32_t`, which are
unsigned (§6.4.4.4p11). -/
def charVal (s : String) : Except String PVal := do
  let (pre, us) ← charUnits s.toList
  if pre = "" then
    match ← charBytes us with
    | [] => .error "#if: an empty character constant"
    | [v] => .ok { v := v, uns := false }
    | bs => .ok { v := multiChar bs, uns := false }
  else
    match us.getLast? with
    | some (_, v) =>
      if pre = "L" then .ok { v := if v < 2 ^ 31 then v else (v : Int) - 2 ^ 32, uns := false }
      else .ok { v := v, uns := true }
    | none => .error "#if: an empty character constant"

mutual
/-- `primary`, a parenthesised expression, or a unary operator applied to
one (§6.5.1, §6.5.3.3). -/
def parseUnary : Nat → List Tok → Except String (PExpr × List Tok)
  | 0, _ => .error "#if: expression too deep"
  | _ + 1, [] => .error "#if: missing operand"
  | n + 1, t :: ts =>
    match t.kind with
    | .ppNumber => do let v ← constVal t.s; pure (.num v, ts)
    | .charConst => do let v ← charVal t.s; pure (.num v, ts)
    | .ident => pure (.num { v := 0, uns := false }, ts)
    | .punct =>
      if t.s = "(" then do
        let (e, ts) ← parseComma n ts
        match ts with
        | r :: ts => if r.isPunct ")" then pure (e, ts) else .error "#if: missing )"
        | [] => .error "#if: missing )"
      else if t.s ∈ ["+", "-", "~", "!"] then do
        let (e, ts) ← parseUnary n ts
        pure (.un t.s e, ts)
      else .error s!"#if: unexpected '{t.s}'"
    | _ => .error s!"#if: unexpected '{t.s}'"

/-- Binary operators of precedence at least `p`, after `lhs`. -/
def parseBin : Nat → Nat → PExpr → List Tok → Except String (PExpr × List Tok)
  | 0, _, _, _ => .error "#if: expression too deep"
  | n + 1, p, lhs, ts =>
    match ts with
    | t :: rest =>
      match (if t.kind = .punct then precOf t.s else none) with
      | some q =>
        if q < p then .ok (lhs, ts)
        else do
          let (rhs, rest) ← parseUnary n rest
          let (rhs, rest) ← parseTighter n q rhs rest
          parseBin n p (.bin t.s lhs rhs) rest
      | none => .ok (lhs, ts)
    | [] => .ok (lhs, [])

/-- Operators binding tighter than precedence `q`, after `lhs`. -/
def parseTighter : Nat → Nat → PExpr → List Tok → Except String (PExpr × List Tok)
  | 0, _, _, _ => .error "#if: expression too deep"
  | n + 1, q, lhs, ts => parseBin n (q + 1) lhs ts

/-- `expression` (§6.5.17): conditional expressions with commas between them.
There is no assignment here, as no operand is an lvalue. -/
def parseComma : Nat → List Tok → Except String (PExpr × List Tok)
  | 0, _ => .error "#if: expression too deep"
  | n + 1, ts => do
    let (a, ts) ← parseCond n ts
    match ts with
    | c :: ts' =>
      if c.isPunct "," then do
        let (b, ts) ← parseComma n ts'
        pure (.bin "," a b, ts)
      else pure (a, ts)
    | [] => pure (a, [])

/-- `conditional-expression` (§6.5.15). -/
def parseCond : Nat → List Tok → Except String (PExpr × List Tok)
  | 0, _ => .error "#if: expression too deep"
  | n + 1, ts => do
    let (lhs, ts) ← parseUnary n ts
    let (c, ts) ← parseBin n 1 lhs ts
    match ts with
    | q :: ts =>
      if q.isPunct "?" then do
        let (a, ts) ← parseComma n ts
        match ts with
        | k :: ts =>
          if k.isPunct ":" then do
            let (b, ts) ← parseCond n ts
            pure (.cond c a b, ts)
          else .error "#if: missing :"
        | [] => .error "#if: missing :"
      else pure (c, q :: ts)
    | [] => pure (c, [])
end

/-- A binary arithmetic, comparison or bitwise operator after the usual
arithmetic conversions (§6.5.5 to §6.5.12). -/
def arith (op : String) (x y : PVal) : Except String PVal :=
  let (x, y) := conv x y
  let u := x.uns
  let res (r : Int) : Except String PVal :=
    if u then .ok { v := r % modU, uns := true } else signedResult r
  match op with
  | "+" => res (x.v + y.v)
  | "-" => res (x.v - y.v)
  | "*" => res (x.v * y.v)
  | "/" =>
    if y.v = 0 then .error "#if: division by zero (undefined, C17 6.5.5p5)"
    else res (x.v.tdiv y.v)
  | "%" =>
    if y.v = 0 then .error "#if: division by zero (undefined, C17 6.5.5p5)"
    else if u = false ∧ x.v = minS ∧ y.v = -1 then
      .error "#if: signed overflow (undefined, C17 6.5.5p6)"
    else res (x.v.tmod y.v)
  | "<" => .ok (boolVal (decide (x.v < y.v)))
  | ">" => .ok (boolVal (decide (x.v > y.v)))
  | "<=" => .ok (boolVal (decide (x.v ≤ y.v)))
  | ">=" => .ok (boolVal (decide (x.v ≥ y.v)))
  | "==" => .ok (boolVal (x.v == y.v))
  | "!=" => .ok (boolVal (x.v != y.v))
  | "&" => .ok (ofBits (bits x &&& bits y) u)
  | "^" => .ok (ofBits (bits x ^^^ bits y) u)
  | "|" => .ok (ofBits (bits x ||| bits y) u)
  | _ => .error s!"#if: unknown operator {op}"

/-- Evaluate a controlling expression (§6.10.1p4, §6.6). -/
def PExpr.eval : PExpr → Except String PVal
  | .num v => .ok v
  | .un op a => do
    let x ← a.eval
    match op with
    | "+" => pure x
    | "-" => if x.uns then pure { v := (-x.v) % modU, uns := true } else signedResult (-x.v)
    | "~" => pure (ofBits (2 ^ 64 - 1 - bits x) x.uns)
    | _ => pure (boolVal (x.v == 0))
  | .cond c a b => do
    let x ← c.eval
    let r ← if x.v ≠ 0 then a.eval else b.eval
    pure (if a.uns || b.uns then r.toU else r)
  | .bin "&&" a b => do
    let x ← a.eval
    if x.v = 0 then pure (boolVal false) else do let y ← b.eval; pure (boolVal (y.v ≠ 0))
  | .bin "||" a b => do
    let x ← a.eval
    if x.v ≠ 0 then pure (boolVal true) else do let y ← b.eval; pure (boolVal (y.v ≠ 0))
  | .bin "," _ _ => .error "#if: a comma operator in an operand that is evaluated (C17 6.6p3)"
  | .bin op a b => do
    let x ← a.eval
    let y ← b.eval
    if op = "<<" ∨ op = ">>" then
      if y.v < 0 ∨ y.v ≥ 64 then .error "#if: shift count out of range (undefined, C17 6.5.7p3)"
      else
        let k := y.v.toNat
        if op = "<<" then
          if x.uns then pure { v := (x.v * 2 ^ k) % modU, uns := true }
          else if x.v < 0 then .error "#if: left shift of a negative value (undefined, C17 6.5.7p4)"
          else signedResult (x.v * 2 ^ k)
        else pure { v := x.v / 2 ^ k, uns := x.uns }
    else arith op x y

/-- The value of a controlling expression's tokens, after `defined` and
macro replacement: whether it is nonzero (§6.10.1p4). -/
def evalIf (ts : List Tok) : Except String Bool := do
  if ts.isEmpty then throw "#if: no expression"
  let (e, rest) ← parseCond (8 * ts.length + 8) ts
  match rest with
  | [] => let v ← e.eval; pure (v.v ≠ 0)
  | t :: _ => throw s!"#if: unexpected '{t.s}'"

end safecc.Front
