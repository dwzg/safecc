-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Lex

/-!
# The values of constants

The value and form of an integer constant (C17 §6.4.4.1) from a pp-number,
and the values of the characters of character constants and string
literals (§6.4.4.4, §6.4.5), escape sequences and universal character
names (§6.4.3) decoded. The preprocessor uses them in `#if` (§6.10.1);
translation phases 5 to 7 (`safecc.Front.Token`) use them for the program's
constants.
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

/-- Whether a universal character name may name the code point `v`
(§6.4.3p2): not below `00A0`, other than `$`, `@` and the grave accent,
not a surrogate, and (ISO/IEC 10646) at most `10FFFF`. -/
def ucnOk (v : Nat) : Bool :=
  (v ≥ 0xA0 || v = 0x24 || v = 0x40 || v = 0x60) && !(0xD800 ≤ v && v ≤ 0xDFFF) && v ≤ 0x10FFFF

/-- Decode the c-chars or s-chars between the quotes (§6.4.4.4p6–p9). Each
gives a pair: `(false, c)` for a character with code point `c` (a source
character, a simple escape sequence, or a universal character name,
§6.4.3), and `(true, v)` for an octal or hexadecimal escape sequence
with value `v` (an octal escape takes at most three digits, a
hexadecimal one all the digits that follow). Fails on an invalid escape. -/
def decodeUnits : Nat → List Char → Except String (List (Bool × Nat))
  | 0, _ => .error "literal: out of fuel"
  | _, [] => .ok []
  | n + 1, '\\' :: c :: r =>
    match simpleEscape c with
    | some v => (decodeUnits n r).map ((false, v) :: ·)
    | none =>
      if c = 'x' then
        let ds := r.takeWhile fun d => (digitVal 16 d).isSome
        match digitsVal 16 ds with
        | some v => if ds.isEmpty then .error "literal: \\x without digits"
            else (decodeUnits n (r.drop ds.length)).map ((true, v) :: ·)
        | none => .error "literal: bad hexadecimal escape"
      else if c = 'u' ∨ c = 'U' then
        let k := if c = 'u' then 4 else 8
        match digitsVal 16 (r.take k) with
        | some v =>
          if (r.take k).length ≠ k then .error "literal: short universal character name"
          else if !ucnOk v then
            .error "literal: a universal character name for a character it may not name \
              (C17 6.4.3p2)"
          else (decodeUnits n (r.drop k)).map ((false, v) :: ·)
        | none => .error "literal: bad universal character name"
      else
        let ds := (c :: r).take 3 |>.takeWhile fun d => (digitVal 8 d).isSome
        match digitsVal 8 ds with
        | some v => if ds.isEmpty then .error s!"literal: unknown escape sequence \\{c}"
            else (decodeUnits n ((c :: r).drop ds.length)).map ((true, v) :: ·)
        | none => .error "literal: bad octal escape"
  | n + 1, c :: r =>
    if c = '\\' then .error "literal: nothing behind a backslash"
    else (decodeUnits n r).map ((false, c.toNat) :: ·)

/-- The values of the c-chars or s-chars between the quotes: the code
point of each character, the value of each numeric escape sequence. -/
def decodeChars (n : Nat) (s : List Char) : Except String (List Nat) :=
  (decodeUnits n s).map (·.map (·.2))

/-- A character constant (§6.4.4.4): its prefix (`""`, `"L"`, `"u"` or
`"U"`) and its c-chars, decoded (`decodeUnits`). -/
def charUnits (s : List Char) : Except String (String × List (Bool × Nat)) :=
  let (pre, r) : String × List Char := match s with
    | 'L' :: r => ("L", r) | 'u' :: r => ("u", r) | 'U' :: r => ("U", r) | r => ("", r)
  match r with
  | '\'' :: body =>
    if body.getLast? = some '\'' then
      (decodeUnits (body.length + 1) body.dropLast).map (pre, ·)
    else .error "literal: bad character constant"
  | _ => .error "literal: bad character constant"

/-- A character constant (§6.4.4.4): its prefix and the values of its
c-chars. -/
def charConst (s : List Char) : Except String (String × List Nat) :=
  (charUnits s).map fun (pre, us) => (pre, us.map (·.2))

/-- The UTF-8 encoding of a code point (RFC 3629, section 3). -/
def utf8 (c : Nat) : List Nat :=
  if c < 0x80 then [c]
  else if c < 0x800 then [0xC0 + c / 0x40, 0x80 + c % 0x40]
  else if c < 0x10000 then [0xE0 + c / 0x1000, 0x80 + c / 0x40 % 0x40, 0x80 + c % 0x40]
  else [0xF0 + c / 0x40000, 0x80 + c / 0x1000 % 0x40, 0x80 + c / 0x40 % 0x40, 0x80 + c % 0x40]

/-- The bytes of an integer character constant: an escape sequence is
one, in the range of `unsigned char` (§6.4.4.4p9), and a character the
bytes of its UTF-8 encoding. -/
def charBytes : List (Bool × Nat) → Except String (List Nat)
  | [] => .ok []
  | (esc, v) :: us => do
    let rest ← charBytes us
    if esc then
      if v < 256 then .ok (v :: rest)
      else .error "an escape sequence is out of range (C17 6.4.4.4p9)"
    else if v > 0x10FFFF then .error "a character beyond U+10FFFF"
    else .ok (utf8 v ++ rest)

/-- The value of an integer character constant of several bytes
(§6.4.4.4p10, implementation-defined): the number they are the digits of
in base 256, in the 32 bits of an `int`. -/
def multiChar (bs : List Nat) : Int :=
  let n : Nat := bs.foldl (fun (a b : Nat) => (a * 256 + b) % 2 ^ 32) 0
  if n ≥ 2 ^ 31 then (n : Int) - 2 ^ 32 else n

/-- A string literal (§6.4.5): its encoding prefix (`""`, `"u8"`, `"u"`,
`"U"` or `"L"`) and its s-chars, decoded (`decodeUnits`). -/
def stringUnits (s : List Char) : Except String (String × List (Bool × Nat)) :=
  let (pre, r) : String × List Char := match s with
    | 'u' :: '8' :: r => ("u8", r)
    | 'L' :: r => ("L", r) | 'u' :: r => ("u", r) | 'U' :: r => ("U", r) | r => ("", r)
  match r with
  | '"' :: body =>
    if body.getLast? = some '"' then
      (decodeUnits (body.length + 1) body.dropLast).map (pre, ·)
    else .error "literal: bad string literal"
  | _ => .error "literal: bad string literal"

end safecc.Front
