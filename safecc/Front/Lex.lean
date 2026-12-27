-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Regex

/-!
# Lexing: translation phases 1 to 3

The first three translation phases of C17 §5.1.1.2p1:

1. **Trigraphs** (§5.2.1.1) are replaced by the characters they stand for
   (`trigraphs`). Source characters are taken to be Unicode scalar values
   (the multibyte mapping of phase 1 is implementation-defined), and a
   carriage return followed by a new-line is one new-line.
2. **Line splicing.** Each backslash immediately followed by a new-line is
   deleted (`splice`). A non-empty file must end in a new-line that is not
   preceded by a backslash (§5.1.1.2p2); `phases12` reports a file that
   does not.
3. **Preprocessing tokens** (§6.4). The text is decomposed into
   preprocessing tokens, white space and new-lines (`lex`). Comments
   (§6.4.9) are white space. Each class of preprocessing token is a
   regular expression transcribed from the grammar of §6.4 (`kindRe`),
   and the next token is the longest prefix that is a preprocessing token
   (§6.4p4, `Lexes.tok`).

`lex_sound` proves that a successful `lex` meets the declarative
specification `Lexes`, and `Lexes.spelling` that the items' spellings are
exactly the input.

Not yet handled: header names (§6.4.7), which are recognised only inside
`#include` and are left to the preprocessor, which keeps each token's
spelling; and the constraints of §6.4.3 on which universal character
names may appear. Implementation-defined characters in identifiers
(§6.4.2.1p3) are not accepted.
-/

namespace safecc.Front

open Re

/-! ## Phases 1 and 2 -/

/-- The character a trigraph `??c` stands for (§5.2.1.1p1). -/
def trigraph : Char → Option Char
  | '=' => some '#' | '(' => some '[' | '/' => some '\\' | ')' => some ']'
  | '\'' => some '^' | '<' => some '{' | '!' => some '|' | '>' => some '}'
  | '-' => some '~' | _ => none

/-- Phase 1: replace trigraphs, and a carriage return before a new-line
(an end-of-line indicator) by nothing. -/
def trigraphs : List Char → List Char
  | [] => []
  | '?' :: '?' :: c :: cs =>
    match trigraph c with
    | some d => d :: trigraphs cs
    | none => '?' :: trigraphs ('?' :: c :: cs)
  | '\r' :: '\n' :: cs => '\n' :: trigraphs cs
  | c :: cs => c :: trigraphs cs

/-- Phase 2: delete each backslash immediately followed by a new-line. -/
def splice : List Char → List Char
  | [] => []
  | '\\' :: '\n' :: cs => splice cs
  | c :: cs => c :: splice cs

/-- Phases 1 and 2, with the check of §5.1.1.2p2: a non-empty source file
ends in a new-line, not preceded by a backslash. -/
def phases12 (src : List Char) : Except String (List Char) :=
  let cs := trigraphs src
  if cs = [] then .ok []
  else if cs.getLast? ≠ some '\n' ∨ (cs.length ≥ 2 ∧ cs[cs.length - 2]? = some '\\') then
    .error "lex: the source file does not end in a new-line, or ends in a backslash and \
      a new-line (C17 5.1.1.2p2)"
  else .ok (splice cs)

/-! ## Character classes -/

/-- White space other than new-line (§6.4p3): space, horizontal tab,
vertical tab, form feed. -/
def isSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\x0b' || c == '\x0c'

/-- `digit` (§6.4.2.1). -/
def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- `nondigit` (§6.4.2.1): `_`, `a` to `z`, `A` to `Z`. -/
def isNondigit (c : Char) : Bool := c == '_' || ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

/-- `hexadecimal-digit` (§6.4.4.1). -/
def isHex (c : Char) : Bool := isDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- `octal-digit` (§6.4.4.1). -/
def isOctal (c : Char) : Bool := '0' ≤ c && c ≤ '7'

/-! ## The classes of preprocessing tokens -/

/-- `hex-quad` (§6.4.3). -/
def hexQuad : Re := .seq (.chr isHex) (.seq (.chr isHex) (.seq (.chr isHex) (.chr isHex)))

/-- `universal-character-name` (§6.4.3): `\u` hex-quad, `\U` hex-quad hex-quad. -/
def ucn : Re :=
  .alt (.seq (word ['\\', 'u']) hexQuad) (.seq (word ['\\', 'U']) (.seq hexQuad hexQuad))

/-- `identifier-nondigit` (§6.4.2.1): a nondigit or a universal character name. -/
def identNondigit : Re := .alt (.chr isNondigit) ucn

/-- `identifier` (§6.4.2.1). -/
def identRe : Re := .seq identNondigit (.star (.alt identNondigit (.chr isDigit)))

/-- `pp-number` (§6.4.8): a digit, or `.` and a digit, then digits,
identifier-nondigits, `e`, `E`, `p` or `P` with a sign, and periods. -/
def ppNumRe : Re :=
  .seq (.alt (.chr isDigit) (.seq (lit '.') (.chr isDigit)))
    (.star (any [.chr isDigit, identNondigit,
      .seq (.chr fun c => c == 'e' || c == 'E' || c == 'p' || c == 'P')
        (.chr fun c => c == '+' || c == '-'),
      lit '.']))

/-- `escape-sequence` (§6.4.4.4): simple, octal (one to three digits),
hexadecimal, and universal character names. -/
def escapeRe : Re :=
  any [.seq (lit '\\') (.chr fun c => "'\"?\\abfnrtv".toList.contains c),
    .seq (lit '\\') (.seq (.chr isOctal) (opt (.seq (.chr isOctal) (opt (.chr isOctal))))),
    .seq (word ['\\', 'x']) (plus (.chr isHex)),
    ucn]

/-- `c-char` (§6.4.4.4) for quote `q`, or `s-char` (§6.4.5) for `"`: any
character but the quote, backslash and new-line, or an escape sequence. -/
def quotedChar (q : Char) : Re := .alt (.chr fun c => c != q && c != '\\' && c != '\n') escapeRe

/-- `character-constant` (§6.4.4.4): an optional `L`, `u` or `U`, and one or
more c-chars between single quotes. -/
def charRe : Re :=
  .seq (opt (.chr fun c => c == 'L' || c == 'u' || c == 'U'))
    (.seq (lit '\'') (.seq (plus (quotedChar '\'')) (lit '\'')))

/-- `string-literal` (§6.4.5): an optional encoding prefix `u8`, `u`, `U` or
`L`, and s-chars between double quotes. -/
def stringRe : Re :=
  .seq (opt (any [word ['u', '8'], lit 'u', lit 'U', lit 'L']))
    (.seq (lit '"') (.seq (.star (quotedChar '"')) (lit '"')))

/-- The punctuators of §6.4.6p1, digraphs included. -/
def punctuators : List String :=
  ["[", "]", "(", ")", "{", "}", ".", "->", "++", "--", "&", "*", "+", "-", "~", "!",
   "/", "%", "<<", ">>", "<", ">", "<=", ">=", "==", "!=", "^", "|", "&&", "||",
   "?", ":", ";", "...", "=", "*=", "/=", "%=", "+=", "-=", "<<=", ">>=", "&=", "^=", "|=",
   ",", "#", "##", "<:", ":>", "<%", "%>", "%:", "%:%:"]

/-- `punctuator` (§6.4.6). -/
def punctRe : Re := any (punctuators.map fun p => word p.toList)

/-- A non-white-space character that is no other preprocessing token
(§6.4p1, the last alternative of `preprocessing-token`). -/
def otherRe : Re := .chr fun c => !isSpace c && c != '\n'

/-- The classes of preprocessing tokens (§6.4p1), header names aside, and `lone`: a `'` or
`"` without its partner. What a file with one means is undefined (§6.4p3). It is a token here
only so that the preprocessor can skip it, as it does in `#if 0` ... `don't` ... `#endif`
(`safecc.Front.PP.Exec`); anywhere else it is an error. -/
inductive Kind where
  | ident | ppNumber | charConst | stringLit | punct | other | lone
  deriving DecidableEq, Repr, Inhabited

/-- The regular expression of each class. -/
def kindRe : Kind → Re
  | .ident => identRe
  | .ppNumber => ppNumRe
  | .charConst => charRe
  | .stringLit => stringRe
  | .punct => punctRe
  | .other => otherRe
  | .lone => .empty

/-- The classes, in the order `classify` tries them. `lone` is none that a spelling has. -/
def kinds : List Kind := [.ident, .ppNumber, .charConst, .stringLit, .punct, .other]

/-- `preprocessing-token` (§6.4p1). -/
def ppTokenRe : Re := any (kinds.map kindRe)

/-- The class of a preprocessing token's spelling: the first of the classes of
§6.4p1, in their order there, whose syntax it has. So a token is of the last
one, "each non-white-space character that cannot be one of the above", only if
it is of no other. -/
def classify (p : List Char) : Option Kind := kinds.find? fun k => (kindRe k).accepts p

theorem any_of_mem {rs : List Re} {r : Re} (hr : r ∈ rs) {w : List Char} (h : Matches r w) :
    Matches (any rs) w := by
  induction rs with
  | nil => cases hr
  | cons s rs ih =>
    rcases List.mem_cons.mp hr with rfl | hm
    · exact .altL h
    · exact .altR (ih hm)

theorem classify_spec {p : List Char} {k : Kind} (h : classify p = some k) :
    Matches (kindRe k) p ∧ Matches ppTokenRe p := by
  unfold classify at h
  have h0 : (kindRe k).accepts p = true := List.find?_some (p := fun k => (kindRe k).accepts p) h
  have h1 := (accepts_iff _ _).mp h0
  exact ⟨h1, any_of_mem (List.mem_map_of_mem (List.mem_of_find?_eq_some h)) h1⟩

theorem other_one {q : List Char} (h : classify q = some .other) : ∃ c, q = [c] := by
  have := (classify_spec h).1
  simp only [kindRe, otherRe] at this
  cases this; exact ⟨_, rfl⟩

/-! ## Literals without a choice

After `\0` in `\012`, the digits `1` and `2` can belong to the escape sequence or be characters of their own. That does not
change which texts are literals, but the derivatives (`Re.deriv`) keep each possibility, and each escape sequence multiplies them:
a string literal with 14 of them took more than ten seconds. An escape sequence of one digit describes the same literals, with
nothing to choose. -/

/-- `escapeRe` with one octal or hexadecimal digit: another one is a character of its own. -/
def escapeFast : Re :=
  any [.seq (lit '\\') (.chr fun c => "'\"?\\abfnrtv".toList.contains c),
    .seq (lit '\\') (.chr isOctal),
    .seq (word ['\\', 'x']) (.chr isHex),
    ucn]

/-- `quotedChar` with `escapeFast`. -/
def quotedFast (q : Char) : Re := .alt (.chr fun c => c != q && c != '\\' && c != '\n') escapeFast

def charFast : Re :=
  .seq (opt (.chr fun c => c == 'L' || c == 'u' || c == 'U'))
    (.seq (lit '\'') (.seq (plus (quotedFast '\'')) (lit '\'')))

def stringFast : Re :=
  .seq (opt (any [word ['u', '8'], lit 'u', lit 'U', lit 'L']))
    (.seq (lit '"') (.seq (.star (quotedFast '"')) (lit '"')))

/-- `kindRe` with the literals without a choice. -/
def kindFast : Kind → Re
  | .charConst => charFast
  | .stringLit => stringFast
  | k => kindRe k

theorem isHex_of_octal {c : Char} (h : isOctal c = true) : isHex c = true := by
  simp only [isOctal, isHex, isDigit, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  exact .inl (.inl ⟨h.1, Char.le_trans h.2 (by decide)⟩)

/-- A digit of an escape sequence is a character that a literal may have by itself. -/
theorem quoted_hex {q c : Char} (hq : q = '\'' ∨ q = '"') (h : isHex c = true) : Matches (quotedFast q) [c] := by
  refine .altL (.chr ?_)
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rintro rfl
  · rcases hq with rfl | rfl <;> exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- Digits after the first one. -/
theorem quoted_digits {q : Char} (hq : q = '\'' ∨ q = '"') : ∀ {w : List Char}, (∀ c ∈ w, isHex c = true) →
    Matches (.star (quotedFast q)) w
  | [], _ => .starNil
  | _ :: _, h => .starCons (u := [_]) (quoted_hex hq (h _ (.head _))) (quoted_digits hq fun c hc => h c (.tail _ hc))

theorem chr_inv {p : Char → Bool} {w : List Char} (h : Matches (.chr p) w) : ∃ c, w = [c] ∧ p c = true := by
  cases h; exact ⟨_, rfl, ‹_›⟩

theorem star_chr {p : Char → Bool} {w : List Char} (h : Matches (.star (.chr p)) w) : ∀ c ∈ w, p c = true := by
  generalize hx : Re.star (.chr p) = x at h
  induction h with
  | starNil => intro c hc; cases hc
  | starCons ha _ _ ih =>
    cases hx
    obtain ⟨d, rfl, hd⟩ := chr_inv ha
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hd
    · exact ih rfl c hc
  | _ => cases hx

/-- Each word of `quotedChar` is one or more words of `quotedFast`. -/
theorem quoted_fast {q : Char} (hq : q = '\'' ∨ q = '"') {w : List Char} (h : Matches (quotedChar q) w) :
    Matches (plus (quotedFast q)) w := by
  have one : ∀ {w}, Matches (quotedFast q) w → Matches (plus (quotedFast q)) w := fun {w} h => by
    have := Matches.seq h (.starNil (r := quotedFast q)); rwa [List.append_nil] at this
  cases h with
  | altL h => exact one (.altL h)
  | altR h =>
    cases h with
    | altL h => exact one (.altR (.altL h))
    | altR h =>
      cases h with
      | altL h =>
        -- an octal one
        obtain ⟨u, v, rfl, h1, h2⟩ := seq_inv h
        obtain ⟨d, t, rfl, h3, h4⟩ := seq_inv h2
        have ht : ∀ c ∈ t, isHex c = true := by
          cases h4 with
          | altL h => cases h; intro c hc; cases hc
          | altR h =>
            obtain ⟨a, b, rfl, h5, h6⟩ := seq_inv h
            obtain ⟨x, rfl, hx⟩ := chr_inv h5
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact isHex_of_octal hx
            · cases h6 with
              | altL h => cases h; cases hc
              | altR h => obtain ⟨y, rfl, hy⟩ := chr_inv h; rw [List.mem_singleton.mp hc]; exact isHex_of_octal hy
        rw [← List.append_assoc]
        exact .seq (.altR (.altR (.altL (.seq h1 h3)))) (quoted_digits hq ht)
      | altR h =>
        cases h with
        | altL h =>
          -- a hexadecimal one
          obtain ⟨u, v, rfl, h1, h2⟩ := seq_inv h
          obtain ⟨d, t, rfl, h3, h4⟩ := seq_inv h2
          rw [← List.append_assoc]
          exact .seq (.altR (.altR (.altR (.altL (.seq h1 h3))))) (quoted_digits hq (star_chr h4))
        | altR h => exact one (.altR (.altR (.altR (.altR h))))

/-- Each word of `quotedFast` is one of `quotedChar`. -/
theorem fast_quoted {q : Char} {w : List Char} (h : Matches (quotedFast q) w) : Matches (quotedChar q) w := by
  cases h with
  | altL h => exact .altL h
  | altR h =>
    refine .altR ?_
    cases h with
    | altL h => exact .altL h
    | altR h =>
      refine .altR ?_
      cases h with
      | altL h =>
        obtain ⟨u, v, rfl, h1, h2⟩ := seq_inv h
        refine .altL (.seq h1 ?_)
        have := Matches.seq h2 (.altL (s := .seq (.chr isOctal) (opt (.chr isOctal))) .eps); rwa [List.append_nil] at this
      | altR h =>
        refine .altR ?_
        cases h with
        | altL h =>
          obtain ⟨u, v, rfl, h1, h2⟩ := seq_inv h
          refine .altL (.seq h1 ?_)
          have := Matches.seq h2 (.starNil (r := .chr isHex)); rwa [List.append_nil] at this
        | altR h => exact .altR h

theorem plus_star {r : Re} {w : List Char} (h : Matches (plus r) w) : Matches (.star r) w := by
  obtain ⟨u, v, rfl, h1, h2⟩ := seq_inv h; exact .starCons h1 h2

theorem one_plus {r : Re} {w : List Char} (h : Matches r w) : Matches (plus r) w := by
  have := Matches.seq h (.starNil (r := r)); rwa [List.append_nil] at this

/-- The literals without a choice are the literals. -/
theorem kindFast_iff (k : Kind) (w : List Char) : Matches (kindFast k) w ↔ Matches (kindRe k) w := by
  cases k with
  | charConst =>
    refine seq_congr (fun _ => .rfl) (seq_congr (fun _ => .rfl) (seq_congr (fun w => ⟨?_, ?_⟩) fun _ => .rfl)) w
    · exact plus_mono fun w h => one_plus (fast_quoted h)
    · exact plus_mono fun w h => quoted_fast (.inl rfl) h
  | stringLit =>
    refine seq_congr (fun _ => .rfl) (seq_congr (fun _ => .rfl) (seq_congr (fun w => ⟨?_, ?_⟩) fun _ => .rfl)) w
    · exact star_mono fun w h => plus_star (one_plus (fast_quoted h))
    · exact star_mono fun w h => plus_star (quoted_fast (.inr rfl) h)
  | _ => exact .rfl

theorem any_map_congr {α : Type} {f g : α → Re} {w : List Char} (h : ∀ a, Matches (f a) w ↔ Matches (g a) w) :
    ∀ l : List α, Matches (any (l.map f)) w ↔ Matches (any (l.map g)) w
  | [] => .rfl
  | a :: l => by
    have ih := any_map_congr h l
    constructor
    · intro hw
      cases hw with
      | altL hw => exact .altL ((h a).mp hw)
      | altR hw => exact .altR (ih.mp hw)
    · intro hw
      cases hw with
      | altL hw => exact .altL ((h a).mpr hw)
      | altR hw => exact .altR (ih.mpr hw)

/-- `classify` with the literals without a choice. -/
def classifyFast (p : List Char) : Option Kind := kinds.find? fun k => (kindFast k).accepts p

@[csimp] theorem classify_eq_fast : @classify = @classifyFast := by
  funext p
  unfold classify classifyFast
  congr 1
  funext k
  exact (accepts_congr (kindFast_iff k) p).symm

/-- The length of the longest preprocessing token (§6.4p4) at the start of a text, if one is there. -/
def tokenLength (cs : List Char) : Option Nat := longestPrefix ppTokenRe cs

/-- `ppTokenRe` with the literals without a choice. -/
def ppTokenFast : Re := any (kinds.map kindFast)

/-- `tokenLength` with the literals without a choice. -/
def tokenLengthFast (cs : List Char) : Option Nat := longestPrefix ppTokenFast cs

@[csimp] theorem tokenLength_eq_fast : @tokenLength = @tokenLengthFast := by
  funext cs
  exact (longestPrefix_congr (fun _ => any_map_congr (fun k => kindFast_iff k _) kinds) cs).symm

/-! ## Phase 3: the specification -/

/-- What phase 3 produces: a preprocessing token of a class with its
spelling, white space (with its spelling: blanks or a comment), or a
new-line. -/
inductive Item where
  | tok (k : Kind) (s : List Char)
  | ws (s : List Char)
  | nl
  deriving DecidableEq, Repr

/-- The characters an item stands for. -/
def Item.spelling : Item → List Char
  | .tok _ s => s
  | .ws s => s
  | .nl => ['\n']

/-- White space, not a new-line. -/
def Item.isWs : Item → Bool
  | .ws _ => true
  | _ => false

/-- A text in which `*/` does not occur. -/
def NoClose (b : List Char) : Prop := ∀ x y, b ≠ x ++ '*' :: '/' :: y

/-- Where a preprocessing token starts: not at white space, a new-line or
a comment (§6.4.9p1, p2). -/
def StartsTok : List Char → Prop
  | [] => False
  | c :: cs => isSpace c = false ∧ c ≠ '\n' ∧ ¬ (c = '/' ∧ (cs.head? = some '*' ∨ cs.head? = some '/'))

/-- No prefix of `s` longer than `n` is a preprocessing token (§6.4p4). -/
def Longest (s : List Char) (n : Nat) : Prop :=
  ∀ m, n < m → m ≤ s.length → ¬ Matches ppTokenRe (s.take m)

/-- The decomposition of phase 3 (§5.1.1.2p1(3), §6.4, §6.4.9): white
space, comments (from `/*` to the first `*/`, or from `//` to the
new-line), new-lines, and the longest preprocessing tokens, each with its
class. A `'` or `"` that no preprocessing token begins with is `lone`. The standard makes
the behaviour undefined (§6.4p3), and so this rule defines more than it does. -/
inductive Lexes : List Char → List Item → Prop
  | nil : Lexes [] []
  | nl {cs : List Char} {is : List Item} : Lexes cs is → Lexes ('\n' :: cs) (.nl :: is)
  | space {c : Char} {cs : List Char} {is : List Item} :
      isSpace c = true → Lexes cs is → Lexes (c :: cs) (.ws [c] :: is)
  | block {b cs : List Char} {is : List Item} : NoClose b → Lexes cs is →
      Lexes ('/' :: '*' :: (b ++ '*' :: '/' :: cs)) (.ws ('/' :: '*' :: (b ++ ['*', '/'])) :: is)
  | line {b cs : List Char} {is : List Item} : '\n' ∉ b → (cs = [] ∨ cs.head? = some '\n') →
      Lexes cs is → Lexes ('/' :: '/' :: (b ++ cs)) (.ws ('/' :: '/' :: b) :: is)
  | tok {k : Kind} {p cs : List Char} {is : List Item} : StartsTok (p ++ cs) →
      classify p = some k → p ≠ ['\''] → p ≠ ['"'] → Longest (p ++ cs) p.length →
      Lexes cs is → Lexes (p ++ cs) (.tok k p :: is)
  | lone {q : Char} {cs : List Char} {is : List Item} : q = '\'' ∨ q = '"' → Longest (q :: cs) 1 →
      Lexes cs is → Lexes (q :: cs) (.tok .lone [q] :: is)

/-- The items' spellings are the text. -/
theorem Lexes.spelling {cs : List Char} {is : List Item} (h : Lexes cs is) :
    is.flatMap Item.spelling = cs := by
  induction h with
  | nil => rfl
  | nl _ ih => simp [Item.spelling, ih]
  | space _ _ ih => simp [Item.spelling, ih]
  | block _ _ ih => simp [Item.spelling, ih]
  | line _ _ _ ih => simp [Item.spelling, ih]
  | tok _ _ _ _ _ _ ih => simp [Item.spelling, ih]
  | lone _ _ _ ih => simp [Item.spelling, ih]

/-! ## Phase 3: the lexer -/

/-- The text of a block comment after `/*`: up to the first `*/`, and
what follows it. -/
def blockEnd : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
    if c = '*' ∧ cs.head? = some '/' then some ([], cs.tail)
    else (blockEnd cs).map fun (b, r) => (c :: b, r)

theorem blockEnd_spec : ∀ {cs b r : List Char}, blockEnd cs = some (b, r) →
    cs = b ++ '*' :: '/' :: r ∧ NoClose b
  | [], _, _, h => by simp [blockEnd] at h
  | c :: cs, b, r, h => by
    simp only [blockEnd] at h
    split at h
    · rename_i hc
      cases h
      obtain ⟨rfl, hh⟩ := hc
      cases cs with
      | nil => cases hh
      | cons d cs =>
        cases hh
        exact ⟨rfl, fun x y he => by cases x <;> simp at he⟩
    · rename_i hc
      cases hb : blockEnd cs with
      | none => rw [hb] at h; cases h
      | some p =>
        obtain ⟨b', r'⟩ := p
        rw [hb] at h
        cases h
        obtain ⟨rfl, hn⟩ := blockEnd_spec hb
        refine ⟨rfl, fun x y he => ?_⟩
        cases x with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at he
          obtain ⟨rfl, he⟩ := he
          cases b' with
          | nil => simp_all
          | cons e b' =>
            simp only [List.cons.injEq] at he
            exact hc ⟨rfl, by simp [he.1]⟩
        | cons e x =>
          simp only [List.cons_append, List.cons.injEq] at he
          exact hn x y he.2

/-- Phase 3 with at most `n` items. -/
def go : Nat → List Char → Except String (List Item)
  | _, [] => .ok []
  | 0, _ :: _ => .error "lex: out of fuel"
  | n + 1, c :: cs =>
    if c = '\n' then (go n cs).map (.nl :: ·)
    else if isSpace c then (go n cs).map (.ws [c] :: ·)
    else if c = '/' ∧ cs.head? = some '*' then
      match blockEnd cs.tail with
      | some (b, r) => (go n r).map (.ws ('/' :: '*' :: (b ++ ['*', '/'])) :: ·)
      | none => .error "lex: unterminated comment (C17 6.4.9)"
    else if c = '/' ∧ cs.head? = some '/' then
      (go n (cs.tail.dropWhile (· != '\n'))).map
        (.ws ('/' :: '/' :: cs.tail.takeWhile (· != '\n')) :: ·)
    else
      match tokenLength (c :: cs) with
      | some m =>
        match classify ((c :: cs).take m) with
        | some k =>
          let k := if k = .other ∧ (c = '\'' ∨ c = '"') then .lone else k
          (go n ((c :: cs).drop m)).map (.tok k ((c :: cs).take m) :: ·)
        | none => .error "lex: no class for a token"
      | none => .error "lex: no preprocessing token"

/-- Phase 3: the items of a text after phases 1 and 2. -/
def lex (cs : List Char) : Except String (List Item) := go cs.length cs

/-- The message for a `'` or `"` without its partner. -/
def loneMsg : String := "lex: an unmatched ' or \" (undefined, C17 6.4p3)"

/-- A `'` or `"` without its partner. -/
def Item.isLone : Item → Bool
  | .tok .lone _ => true
  | _ => false

/-- Phases 1 to 3 of a source file. A `'` or `"` without its partner is an error here, where
nothing is skipped. -/
def lexFile (src : List Char) : Except String (List Item) := do
  let is ← lex (← phases12 src)
  if is.any Item.isLone then throw loneMsg
  pure is

theorem map_ok {α β ε : Type} {f : α → β} {x : Except ε α} {y : β} (h : x.map f = .ok y) :
    ∃ a, x = .ok a ∧ y = f a := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, (Except.ok.inj h).symm⟩

theorem takeWhile_dropWhile (p : Char → Bool) (cs : List Char) :
    (cs.dropWhile p = [] ∨ ∃ c, (cs.dropWhile p).head? = some c ∧ p c = false) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.dropWhile_cons]
    split
    · exact ih
    · rename_i h; exact .inr ⟨c, rfl, by simpa using h⟩

theorem go_sound : ∀ (n : Nat) (cs : List Char) (is : List Item), go n cs = .ok is → Lexes cs is
  | n, [], is, h => by cases n <;> (simp only [go] at h; cases h; exact .nil)
  | 0, _ :: _, _, h => by simp [go] at h
  | n + 1, c :: cs, is, h => by
    simp only [go] at h
    split at h
    · rename_i hc; subst hc
      obtain ⟨is', h1, rfl⟩ := map_ok h
      exact .nl (go_sound n cs is' h1)
    split at h
    · rename_i _ hs
      obtain ⟨is', h1, rfl⟩ := map_ok h
      exact .space hs (go_sound n cs is' h1)
    split at h
    · rename_i _ _ hb
      obtain ⟨rfl, hh⟩ := hb
      cases cs with
      | nil => cases hh
      | cons d cs =>
        cases hh
        split at h
        · rename_i b r he
          obtain ⟨rfl, hn⟩ := blockEnd_spec he
          obtain ⟨is', h1, rfl⟩ := map_ok h
          exact .block hn (go_sound n r is' h1)
        · cases h
    split at h
    · rename_i _ _ _ hl
      obtain ⟨rfl, hh⟩ := hl
      cases cs with
      | nil => cases hh
      | cons d cs =>
        cases hh
        obtain ⟨is', h1, rfl⟩ := map_ok h
        have he : cs = cs.takeWhile (· != '\n') ++ cs.dropWhile (· != '\n') :=
          (List.takeWhile_append_dropWhile).symm
        have hl := Lexes.line (b := cs.takeWhile (· != '\n')) (cs := cs.dropWhile (· != '\n'))
          (fun hm => by
            have := List.all_eq_true.mp (List.all_takeWhile (p := (· != '\n')) (l := cs)) _ hm
            simp at this)
          (by
            rcases takeWhile_dropWhile (· != '\n') cs with h0 | ⟨e, he, hp⟩
            · exact .inl h0
            · right; rw [he]; simpa using hp)
          (go_sound n _ is' h1)
        simp only [List.tail_cons]
        rwa [← he] at hl
    · rename_i hn hs hb hl
      split at h
      · rename_i m hm
        obtain ⟨hlen, _, hmax⟩ := longestPrefix_some hm
        split at h
        · rename_i k hk
          obtain ⟨is', h1, rfl⟩ := map_ok h
          have hcs : (c :: cs).take m ++ (c :: cs).drop m = c :: cs := List.take_append_drop _ _
          have hlen' : ((c :: cs).take m).length = m := by simp at hlen ⊢; omega
          by_cases hq : k = .other ∧ (c = '\'' ∨ c = '"')
          · -- a quote without its partner
            rw [ite_eq_left hq]
            obtain ⟨rfl, hq⟩ := hq
            obtain ⟨d, hd⟩ := other_one hk
            rw [hd] at hcs hlen' ⊢
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hcs
            obtain ⟨rfl, hcs⟩ := hcs
            have hm1 : m = 1 := by simpa using hlen'.symm
            subst hm1
            have := go_sound n _ is' h1
            rw [hcs] at this
            exact .lone hq hmax this
          · rw [ite_eq_right hq]
            have hne : ∀ q : Char, (q = '\'' ∨ q = '"') → (c :: cs).take m ≠ [q] := by
              intro q hq' e
              have h1 : c = q := by
                have := congrArg List.head? e
                cases m with
                | zero => simp at e
                | succ m => simpa using this
              refine hq ⟨?_, h1 ▸ hq'⟩
              rw [e] at hk
              rcases hq' with rfl | rfl
              · exact Option.some.inj (hk.symm.trans (by decide))
              · exact Option.some.inj (hk.symm.trans (by decide))
            have ht := Lexes.tok (k := k) (p := (c :: cs).take m) (cs := (c :: cs).drop m)
              (by
                rw [hcs]
                refine ⟨by simpa using hs, hn, fun ⟨h1, h2⟩ => ?_⟩
                rcases h2 with h2 | h2
                · exact hb ⟨h1, h2⟩
                · exact hl ⟨h1, h2⟩)
              hk (hne _ (.inl rfl)) (hne _ (.inr rfl))
              (by
                rw [hcs]
                intro m' h1 h2
                exact hmax m' (by omega) h2)
              (go_sound n _ is' h1)
            rwa [hcs] at ht
        · cases h
      · cases h

/-- A successful `lex` meets the specification of phase 3. -/
theorem lex_sound {cs : List Char} {is : List Item} (h : lex cs = .ok is) : Lexes cs is :=
  go_sound _ _ _ h

end safecc.Front
