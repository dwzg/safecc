-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Lex

/-!
# The values of constants

The value and form of an integer constant (C17 §6.4.4.1) from a pp-number,
and the values of the characters of character constants and string
literals (§6.4.4.4, §6.4.5), escape sequences and universal character
names (§6.4.3) decoded. The preprocessor uses them in `#if` (§6.10.1);
translation phases 5 to 7 will use them for the program's constants.
-/

namespace safecc.Front

/-- An integer constant (§6.4.4.1): its value, whether its suffix has `u`,
and how many `l`s it has (0, 1 or 2). -/
structure IntConst where
  value : Nat
  unsigned : Bool
  longs : Nat
  /-- Decimal (`true`) or octal or hexadecimal (`false`), which decides the
  list of types it may take (§6.4.4.1p5). -/
  decimal : Bool
  deriving Repr, DecidableEq

/-- The value of a digit in base `b`, if it is one. -/
def digitVal (b : Nat) (c : Char) : Option Nat :=
  let v := if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
    else if 'a' ≤ c ∧ c ≤ 'z' then c.toNat - 'a'.toNat + 10
    else if 'A' ≤ c ∧ c ≤ 'Z' then c.toNat - 'A'.toNat + 10
    else 100
  if v < b then some v else none

/-- The value of digits in base `b`, if they all are digits of it. -/
def digitsVal (b : Nat) (ds : List Char) : Option Nat :=
  ds.foldl (fun acc c => do let a ← acc; let d ← digitVal b c; pure (a * b + d)) (some 0)

/-- An integer suffix (§6.4.4.1p1): `u` or `U`, and `l`, `L`, `ll` or `LL`,
in either order. -/
def intSuffix (s : List Char) : Option (Bool × Nat) :=
  let longs : List Char → Option Nat
    | [] => some 0
    | ['l'] | ['L'] => some 1
    | ['l', 'l'] | ['L', 'L'] => some 2
    | _ => none
  match s with
  | 'u' :: r | 'U' :: r => (longs r).map (true, ·)
  | _ =>
    match s.reverse with
    | 'u' :: r | 'U' :: r => (longs r.reverse).map (true, ·)
    | _ => (longs s).map (false, ·)

/-- The integer constant a pp-number spells, if it spells one (§6.4.4.1):
a decimal constant starts with a nonzero digit, an octal one with 0, a
hexadecimal one with `0x` or `0X` and at least one digit. -/
def intConst (s : List Char) : Option IntConst :=
  let (base, body, dec) : Nat × List Char × Bool :=
    match s with
    | '0' :: 'x' :: r | '0' :: 'X' :: r => (16, r, false)
    | '0' :: r => (8, '0' :: r, false)
    | r => (10, r, true)
  let ds := body.takeWhile (fun c => (digitVal base c).isSome)
  let suf := body.drop ds.length
  if ds.isEmpty then none
  else do
    let v ← digitsVal base ds
    let (u, l) ← intSuffix suf
    pure { value := v, unsigned := u, longs := l, decimal := dec }

/-- The value of a simple escape sequence's letter (§5.2.2, §6.4.4.4p3). -/
def simpleEscape : Char → Option Nat
  | '\'' => some 39 | '"' => some 34 | '?' => some 63 | '\\' => some 92
  | 'a' => some 7 | 'b' => some 8 | 'f' => some 12 | 'n' => some 10
  | 'r' => some 13 | 't' => some 9 | 'v' => some 11
  | _ => none

/-- Decode the c-chars or s-chars between the quotes: each source character
gives its code point, each escape sequence its value (§6.4.4.4p6–p9: an
octal escape takes at most three digits, a hexadecimal one all the
digits that follow), each universal character name its code point
(§6.4.3). Fails on an invalid escape. -/
def decodeChars : Nat → List Char → Except String (List Nat)
  | 0, _ => .error "literal: out of fuel"
  | _, [] => .ok []
  | n + 1, '\\' :: c :: r =>
    match simpleEscape c with
    | some v => (decodeChars n r).map (v :: ·)
    | none =>
      if c = 'x' then
        let ds := r.takeWhile fun d => (digitVal 16 d).isSome
        match digitsVal 16 ds with
        | some v => if ds.isEmpty then .error "literal: \\x without digits"
            else (decodeChars n (r.drop ds.length)).map (v :: ·)
        | none => .error "literal: bad hexadecimal escape"
      else if c = 'u' ∨ c = 'U' then
        let k := if c = 'u' then 4 else 8
        match digitsVal 16 (r.take k) with
        | some v => if (r.take k).length = k then (decodeChars n (r.drop k)).map (v :: ·)
            else .error "literal: short universal character name"
        | none => .error "literal: bad universal character name"
      else
        let ds := (c :: r).take 3 |>.takeWhile fun d => (digitVal 8 d).isSome
        match digitsVal 8 ds with
        | some v => if ds.isEmpty then .error s!"literal: unknown escape sequence \\{c}"
            else (decodeChars n ((c :: r).drop ds.length)).map (v :: ·)
        | none => .error "literal: bad octal escape"
  | n + 1, c :: r => (decodeChars n r).map (c.toNat :: ·)

/-- A character constant (§6.4.4.4): its prefix (`""`, `"L"`, `"u"` or
`"U"`) and the values of its c-chars. -/
def charConst (s : List Char) : Except String (String × List Nat) :=
  let (pre, r) : String × List Char := match s with
    | 'L' :: r => ("L", r) | 'u' :: r => ("u", r) | 'U' :: r => ("U", r) | r => ("", r)
  match r with
  | '\'' :: body =>
    if body.getLast? = some '\'' then
      (decodeChars (body.length + 1) body.dropLast).map (pre, ·)
    else .error "literal: bad character constant"
  | _ => .error "literal: bad character constant"

end safecc.Front
