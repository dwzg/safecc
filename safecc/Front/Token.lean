-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Tok
import safecc.C.ImplDefined

/-!
# Tokens: translation phases 5 to 7

Translation phases 5 to 7 of C17 §5.1.1.2p1, up to the point where the
tokens are "syntactically and semantically analyzed":

* **Phase 5.** The characters and escape sequences of character constants
  and string literals become members of the execution character set
  (§6.4.4.4, §6.4.5).
* **Phase 6.** Adjacent string literals are concatenated (§6.4.5p5).
* **Phase 7.** Each preprocessing token becomes a token (§6.4p1): a
  keyword (§6.4.1), an identifier, a constant with its value and type
  (§6.4.4), a string literal with the values of its array (§6.4.5p6), or
  a punctuator. A preprocessing token that has not the form of a token
  is an error (§6.4p2).

Implementation-defined choices (J.3.4):

* The execution character set is Unicode, in UTF-8: a character of a
  character string literal gives the bytes of its UTF-8 encoding
  (RFC 3629), in `char16_t` strings its UTF-16 code units, and in
  `wchar_t` and `char32_t` strings its code point.
* `wchar_t` is `int`, `char16_t` is `unsigned short` and `char32_t` is
  `unsigned int` (the RISC-V psABI and `<stdint.h>`'s least types).
* An integer character constant of more than one character, or of a
  character that is not one byte (it stands for the bytes of its UTF-8
  encoding), has the value of its bytes as the digits of a number in
  base 256, the first one the most significant, reduced to the 32 bits of
  an `int` (§6.4.4.4p10): `'ab'` is `0x6162`. A wide character constant
  of more than one character has the value of its last one
  (§6.4.4.4p11).
* String literals with different encoding prefixes are not concatenated
  (§6.4.5p5).

`safecc.Front.TokenSpec` specifies the phases, and `tokens_iff` says that `tokens` is what the
specification says.

Floating constants are recognised (§6.4.4.2), so that they are told from
malformed numbers, and kept as their spelling; the elaborator gives them
their type and value (`safecc.Front.Elab.Fp.literal`).
-/

namespace safecc.Front

open safecc.C

/-- A token (§6.4p1). -/
inductive Token where
  /-- A keyword (§6.4.1). -/
  | kw (s : String)
  /-- An identifier (§6.4.2). -/
  | ident (s : String)
  /-- An integer constant: its value and its type (§6.4.4.1p5). -/
  | int (v : Nat) (k : IntKind)
  /-- A floating constant (§6.4.4.2), as it is spelled. -/
  | float (s : String)
  /-- A character constant: its value and its type (§6.4.4.4p10–p11). -/
  | char (v : Int) (k : IntKind)
  /-- A string literal, after concatenation: the element type of its
  array and the elements, without the terminating zero (§6.4.5p6). -/
  | str (k : IntKind) (vals : List Nat)
  /-- A punctuator (§6.4.6); a digraph is its equivalent (§6.4.6p3). -/
  | punct (s : String)
  deriving DecidableEq, Repr, Inhabited

/-- The keywords of §6.4.1p1. -/
def keywords : List String :=
  ["auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else",
   "enum", "extern", "float", "for", "goto", "if", "inline", "int", "long", "register",
   "restrict", "return", "short", "signed", "sizeof", "static", "struct", "switch", "typedef",
   "union", "unsigned", "void", "volatile", "while", "_Alignas", "_Alignof", "_Atomic", "_Bool",
   "_Complex", "_Generic", "_Imaginary", "_Noreturn", "_Static_assert", "_Thread_local"]

/-- The keywords safecc adds, among the identifiers §7.1.3p1 reserves for
the implementation: `__counted_by`, which says of a parameter of pointer
type how many elements it points to (`safecc.Front.Grammar`,
`type-qualifier`). -/
def extKeywords : List String := ["__counted_by"]

/-- A token as the user wrote it, more or less, for diagnostics. -/
def Token.show : Token → String
  | .kw s | .ident s | .float s | .punct s => s
  | .int v _ => toString v
  | .char v _ => s!"character constant {v}"
  | .str .. => "string literal"

/-! ## Integer constants -/

/-- The types an integer constant may take, in order (§6.4.4.1p5). -/
def intConstKinds (c : IntConst) : List IntKind :=
  match c.unsigned, c.longs, c.decimal with
  | false, 0, true => [.int, .long, .llong]
  | false, 0, false => [.int, .uint, .long, .ulong, .llong, .ullong]
  | true, 0, _ => [.uint, .ulong, .ullong]
  | false, 1, true => [.long, .llong]
  | false, 1, false => [.long, .ulong, .llong, .ullong]
  | true, 1, _ => [.ulong, .ullong]
  | false, _, true => [.llong]
  | false, _, false => [.llong, .ullong]
  | true, _, _ => [.ullong]

/-- The type of an integer constant: the first of its list that can
represent its value (§6.4.4.1p5). There are no extended integer types, so
a constant that fits none has no type, which violates §6.4.4p2. -/
def intConstKind (dm : DataModel) (c : IntConst) : Option IntKind :=
  (intConstKinds c).find? fun k => (c.value : Int) ≤ dm.maxValue k

/-! ## Floating constants -/

open Re in
/-- `floating-constant` (§6.4.4.2). -/
def floatRe : Re :=
  let digits := plus (.chr isDigit)
  let hexDigits := plus (.chr isHex)
  let sign := opt (.chr fun c => c == '+' || c == '-')
  let exp := .seq (.chr fun c => c == 'e' || c == 'E') (.seq sign digits)
  let binExp := .seq (.chr fun c => c == 'p' || c == 'P') (.seq sign digits)
  let suffix := opt (.chr fun c => c == 'f' || c == 'l' || c == 'F' || c == 'L')
  let frac := .alt (.seq (opt digits) (.seq (lit '.') digits)) (.seq digits (lit '.'))
  let hexFrac := .alt (.seq (opt hexDigits) (.seq (lit '.') hexDigits)) (.seq hexDigits (lit '.'))
  let hexPrefix := .seq (lit '0') (.chr fun c => c == 'x' || c == 'X')
  .alt (.seq (.alt (.seq frac (opt exp)) (.seq digits exp)) suffix)
    (.seq hexPrefix (.seq (.alt hexFrac hexDigits) (.seq binExp suffix)))

/-! ## Characters of the execution character set -/

/-- The UTF-16 encoding of a code point (ISO/IEC 10646, UTF-16). -/
def utf16 (c : Nat) : List Nat :=
  if c < 0x10000 then [c] else [0xD800 + (c - 0x10000) / 0x400, 0xDC00 + (c - 0x10000) % 0x400]

/-- The element type of a string literal with an encoding prefix
(§6.4.5p6), and of a character constant with it (§6.4.4.4p11). -/
def prefixKind : String → IntKind
  | "L" => .int
  | "u" => .ushort
  | "U" => .uint
  | _ => .char

/-- The array elements one s-char gives in a string literal of element
type `k` (§6.4.5p6). A numeric escape sequence is one element and has to
be in the range of the unsigned type of the element's size (§6.4.4.4p9);
a character is encoded. -/
def strUnits (dm : DataModel) (k : IntKind) (u : Bool × Nat) : Except String (List Nat) :=
  let (esc, v) := u
  if esc then
    if v < 2 ^ (8 * dm.sizeOf k) then .ok [v]
    else .error "an escape sequence is out of range (C17 6.4.4.4p9)"
  else if v > 0x10FFFF then .error "a character beyond U+10FFFF"
  else if k = .char then .ok (utf8 v)
  else if k = .ushort then .ok (utf16 v)
  else .ok [v]

/-- The value and type of a character constant (§6.4.4.4p10–p11). An
integer character constant has type `int`; its value is that of the
`char` holding its one character, converted to `int`, or `multiChar` of
its bytes if they are several. A wide one has the type of its prefix and
the value of its character, the last one if they are several. -/
def charToken (dm : DataModel) (s : String) : Except String Token := do
  let (pre, us) ← charUnits s.toList
  let k := prefixKind pre
  if pre = "" then
    match ← charBytes us with
    | [] => .error "an empty character constant"
    | [v] => .ok (.char (if dm.charIsSigned ∧ v ≥ 128 then (v : Int) - 256 else v) .int)
    | bs => .ok (.char (multiChar bs) .int)
  else
    match us.getLast? with
    | none => .error "an empty character constant"
    | some (_, v) =>
      -- the range is asked of each of them, and the last one has the value
      if us.all (fun (esc, v) => if esc then v < 2 ^ (8 * dm.sizeOf k) else v ≤ 0x10FFFF) ∧
          v < 2 ^ (8 * dm.sizeOf k) then
        .ok (.char (if dm.isSigned k ∧ (v : Int) > dm.maxValue k
          then (v : Int) - 2 ^ (8 * dm.sizeOf k) else v) k)
      else .error "a character constant is out of range of its type (C17 6.4.4.4p9)"

/-! ## Phases 5 to 7 -/

/-- A token and the source line it is on. -/
structure LTok where
  tok : Token
  line : Nat
  deriving Repr, Inhabited

/-- The punctuator a digraph stands for (§6.4.6p3). -/
def undigraph : String → String
  | "<:" => "[" | ":>" => "]" | "<%" => "{" | "%>" => "}" | "%:" => "#" | "%:%:" => "##"
  | s => s

/-- The encoding prefix of adjacent string literals with these prefixes (§6.4.5p5): the one that some of
them have, `""` if none has one. There is none if they have different ones. -/
def joinPrefix : List String → Option String
  | [] => some ""
  | p :: ps =>
    match joinPrefix ps with
    | none => none
    | some q => if p = "" then some q else if q = "" ∨ q = p then some p else none

/-- Adjacent string literals as one (phase 6, §6.4.5p5): the element type and the elements. Each literal
is decoded by itself, and encoded with the prefix that they have together. -/
def joinStrings (dm : DataModel) (l : List Tok) : Except String (IntKind × List Nat) := do
  let ps ← l.mapM fun t => stringUnits t.s.toList
  match joinPrefix (ps.map (·.1)) with
  | none => throw "string literals with different encoding prefixes are not concatenated"
  | some q =>
    let vs ← (ps.map (·.2)).flatten.mapM (strUnits dm (prefixKind q))
    return (prefixKind q, vs.flatten)

/-- Phases 5 to 7 on the preprocessing tokens of a translation unit. The
fuel bounds the number of tokens. -/
def tokensAux (dm : DataModel) : Nat → List Tok → Array LTok → Except String (Array LTok)
  | _, [], out => .ok out
  | 0, _, _ => .error "tokens: out of fuel"
  | n + 1, t :: ts, out =>
    let fail {α : Type} (msg : String) : Except String α := .error s!"line {t.line}: {msg}"
    let emit (k : Token) := tokensAux dm n ts (out.push { tok := k, line := t.line })
    match t.kind with
    | .ident => emit (if t.s ∈ keywords ∨ t.s ∈ extKeywords then .kw t.s else .ident t.s)
    | .ppNumber =>
      match intConst t.s.toList with
      | some c =>
        match intConstKind dm c with
        | some k => emit (.int c.value k)
        | none => fail s!"the integer constant {t.s} is too large for its type (C17 6.4.4p2)"
      | none =>
        if floatRe.accepts t.s.toList then emit (.float t.s)
        else fail s!"'{t.s}' is not a constant (C17 6.4p2)"
    | .charConst =>
      match charToken dm t.s with
      | .ok k => emit k
      | .error e => fail e
    | .stringLit =>
      -- the literals that follow it
      let more := ts.takeWhile (·.kind == .stringLit)
      match joinStrings dm (t :: more) with
      | .ok (k, vs) =>
        tokensAux dm n (ts.drop more.length) (out.push { tok := .str k vs, line := t.line })
      | .error e => fail e
    | .punct => emit (.punct (undigraph t.s))
    | .other => fail s!"stray '{t.s}' in the program (C17 6.4p2)"
    | .lone => fail loneMsg

/-- Translation phases 5 to 7: the tokens of a translation unit, from its
preprocessing tokens. -/
def tokens (dm : DataModel) (ts : List Tok) : Except String (Array LTok) :=
  tokensAux dm (ts.length + 1) ts #[]

end safecc.Front
