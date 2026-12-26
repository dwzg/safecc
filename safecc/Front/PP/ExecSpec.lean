-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.IfSpec
import safecc.Front.PP.LineSpec
import safecc.Front.PP.Flag

/-!
# Phase 4: the directives and the files (C17 §6.10)

`Phase4` relates a source file, with the files that it can include, to the
preprocessing tokens after translation phase 4. It rests on the specifications of
the lines of a file (`FileIs`), of macro replacement (`Repl`) and of the condition
of `#if` (`Controls`).

`Exec st ls st' out` says that the lines `ls` of a group give the tokens `out`, and
change the state from `st` to `st'`: the macros and the presumed name and line
number. The productions of §6.10p1 and the rules for them:

| Production | Where |
|---|---|
| `preprocessing-file`, `group` | `Exec` on all lines of a file; `Group`, a list of lines in which every if-section is complete |
| `group-part` | a rule of `Exec`, which says what the first lines give and goes on with the others |
| `if-section` | `Exec.ifTrue`, `Exec.ifFalse`: the line `#if` (`Cond`), a group, and the rest of the section; skipped: `Group.ifSection` |
| `if-group` | the line and the group in these rules |
| `elif-groups`, `elif-group` | `Section.elifTrue`, `Section.elifFalse`; behind the group that is processed: `Tail.elifGroup` |
| `else-group` | `Section.elseGroup`; behind the group that is processed: `Tail.elseGroup`. Only `#endif` can follow its group |
| `endif-line` | `Section.endif`, `Tail.endif` |
| `control-line` | `Exec.incl`, `Exec.define`, `Exec.undef`, `Exec.line`, `Exec.pragma`, `Exec.null`; for `#error` there is no rule |
| `text-line` | `Exec.text`, for all that follow one another |
| `# non-directive` | no rule: undefined (§6.10p9) |

An if-section is split into its parts by the lines alone, without a tree. That there
is one split is a part of the proof that the result is unique
(`safecc.Front.PP.phase4_unique`). A section has its parts in one list of lines, those
of one file, so none can begin in one file and end in another.

* **Skipped groups.** Of a group that is skipped only `Group` is asked. This looks at
  the names of the directives and at nothing else (§6.10p4, §6.10.1p6). A condition, a
  header, an `#error` or an unknown directive in it has no effect, whatever it is.
* **`#elif` behind the group that is processed.** Its condition is not evaluated, and
  may be anything. C11 left this open; C17 says it since defect report 412: "any
  following groups are skipped and their controlling directives are processed as if
  they were in a group that is skipped" (§6.10.1p6).
* **A `'` or `"` without its partner**, as in `don't`, may stand in a skipped group and
  nowhere else. Here the specification defines more than the standard, which leaves the
  behaviour undefined in both places (§6.4p3), as phase 3 is before there are groups. But
  programs have it, and compilers take it. Phase 3 makes a token of it (`Lexes.lone`);
  a skipped group is a `Group`, which does not look at it; and a line that is processed
  has none (`SLine.NoLone`).
* **Text lines** that follow one another are replaced as one text, since the arguments
  of an invocation can go over lines, where a new-line is white space (§6.10.3p10). A
  directive ends that text. An invocation that is not complete before it, or before
  the end of a file, has no meaning (§6.10.3p4, p11).

What is undefined, and what violates a constraint, has no rule.

**What the implementation defines** is taken from the functions of safecc, and is
trusted: the headers (`builtinHeader`, §6.10.2p2) with their contents, the predefined
macros with their values (`predefined`, §6.10.8) and the reserved names (`reserved`), the
spelling of `__FILE__` (`strTok`), and the place of the files: `"name"` is searched for
next to the file that has the directive, then among the headers. The files are a
function from their paths to their characters.
-/

namespace safecc.Front.PP

open safecc.C (DataModel)
open safecc.Front (Item Lexes builtinHeader predefined reserved strTok stringUnits digitsVal dirOf)

/-! ## The state -/

/-- What the directives change: the macro definitions, the path of the file, by which
others are found, its presumed name (§6.10.8.1, `__FILE__`), and what is to be added
to the number of a line to get its presumed number (§6.10.4). -/
structure State where
  macros : String → Option Def
  path : String
  file : String
  delta : Int

/-- What macro replacement depends on. -/
def State.ctx (st : State) : Ctx where
  macros := st.macros
  file := (strTok st.file).s
  number l := toString ((l : Int) + st.delta)

/-- The macro `n` gets the definition `d`, or none. -/
def State.set (st : State) (n : String) (d : Option Def) : State :=
  { st with macros := fun m => if m = n then d else st.macros m }

/-! ## Lines (§6.10p2, p3) -/

/-- What a line is. A directive has the text behind its name. -/
inductive LineKind where
  /-- a text line; an empty line is one -/
  | text
  /-- `#` alone (§6.10.7) -/
  | null
  /-- a directive with the name `n` -/
  | named (n : String) (args : Text)
  /-- `#` and something that is no name -/
  | other

instance (t : PTok) : Decidable t.IsHash := inferInstanceAs (Decidable (_ ∨ _))

/-- A line whose first token is `#` is a directive. The first identifier behind that is
its name. -/
def SLine.kind (l : SLine) : LineKind :=
  match l.text with
  | .tok h :: r =>
    if h.IsHash then
      match noLead r with
      | [] => .null
      | .tok d :: a => if d.kind = .ident then .named d.s (noLead a) else .other
      | _ => .other
    else .text
  | _ => .text

/-- The items of a line behind its `#`. -/
def SLine.afterHash (l : SLine) : List Item :=
  ((l.items.map Prod.fst).dropWhile Item.isWs).drop 1

/-- §6.10p5: "The only white-space characters that shall appear between preprocessing
tokens within a preprocessing directive ... are space and horizontal-tab". Comments have
become spaces. -/
def SLine.SpaceOk (l : SLine) : Prop :=
  .ws ['\x0b'] ∉ l.afterHash ∧ .ws ['\x0c'] ∉ l.afterHash

/-- The line has no `'` or `"` without its partner (§6.4p3). -/
def SLine.NoLone (l : SLine) : Prop := ∀ i ∈ l.items, i.1.isLone = false

/-- What a directive that is processed has to be, apart from its tokens. -/
def SLine.Proper (l : SLine) : Prop := l.NoLone ∧ l.SpaceOk

/-- `__VA_ARGS__` does not occur. It "shall occur only in the replacement-list of a function-like macro that
uses the ellipsis notation in the parameters" (§6.10.3p5, a constraint). So it can be no name of a macro
in `#define`, `#undef`, `#ifdef`, `#ifndef` or behind `defined`, and no parameter, and it can stand neither in
`#if`, `#elif`, `#include`, `#line` and `#pragma`, nor in text. It is our reading that it can also neither be in
the string of a `_Pragma` nor come from `##` (`Pasted`), of which p5 does not speak; gcc and clang do the same. For
a group that is skipped nothing of this holds: its directives are processed "only to determine the name
that identifies the directive", and "the rest of the directives' preprocessing tokens are ignored, as are the other
preprocessing tokens in the group" (§6.10.1p6). gcc and clang say nothing there, too. -/
def NoVa (ts : Text) : Prop := ∀ t, .tok t ∈ ts → ¬ (t.kind = .ident ∧ t.s = "__VA_ARGS__")

/-- The tokens of a text. -/
def toksOf (ts : Text) : List PTok := ts.filterMap fun | .tok t => some t | _ => none

/-! ## Groups (§6.10p1) -/

/-- `#if`, `#ifdef` or `#ifndef`. -/
def SLine.Opens (l : SLine) : Prop := ∃ n a, l.kind = .named n a ∧ n ∈ ["if", "ifdef", "ifndef"]

/-- `#elif`, `#else` or `#endif`. -/
def SLine.Closes (l : SLine) : Prop := ∃ n a, l.kind = .named n a ∧ n ∈ ["elif", "else", "endif"]

/-- The line `#n` with nothing behind it (§6.10p1), if that matters. -/
def SLine.Bare (l : SLine) (n : String) (strict : Bool) : Prop :=
  ∃ a, l.kind = .named n a ∧ (strict = true → a = [] ∧ l.Proper)

mutual
/-- Lines in which every if-section is complete. -/
inductive Group : List SLine → Prop
  | nil : Group []
  | line {l : SLine} {ls : List SLine} : ¬ l.Opens → ¬ l.Closes → Group ls → Group (l :: ls)
  | ifSection {i : SLine} {g tl ls : List SLine} : i.Opens → Group g → Tail false tl → Group ls →
      Group (i :: g ++ tl ++ ls)

/-- What follows a group of an if-section, if it is skipped: `#elif` groups, perhaps an
`#else` group, and the `#endif`. `strict` is whether the section stands in a group that
is processed; then nothing may stand behind `#else` and `#endif`. In a skipped group
"the directive syntax is relaxed to allow any sequence of preprocessing tokens"
(§6.10p4). -/
inductive Tail : Bool → List SLine → Prop
  | endif {strict : Bool} {e : SLine} : e.Bare "endif" strict → Tail strict [e]
  | elseGroup {strict : Bool} {e f : SLine} {g : List SLine} : e.Bare "else" strict → Group g →
      f.Bare "endif" strict → Tail strict (e :: g ++ [f])
  | elifGroup {strict : Bool} {e : SLine} {a : Text} {g tl : List SLine} : e.kind = .named "elif" a → Group g →
      Tail strict tl → Tail strict (e :: g ++ tl)
end

/-! ## `#define` (§6.10.3) -/

/-- The parameters of a macro and whether `...` ends them, as they stand between the
parentheses (§6.10p1, §6.10.3p10). -/
inductive ParamList : List PTok → List String → Bool → Prop
  | none : ParamList [] [] false
  | dots {d : PTok} : d.Is "..." → ParamList [d] [] true
  | last {x : PTok} : x.kind = .ident → ParamList [x] [x.s] false
  | more {x c : PTok} {ts : List PTok} {ps : List String} {va : Bool} : x.kind = .ident → c.Is "," →
      ts ≠ [] → ParamList ts ps va → ParamList (x :: c :: ts) (x.s :: ps) va

/-- The constraints on a replacement list: `##` neither first nor last (§6.10.3.3p1), and
`__VA_ARGS__` only with `...` (§6.10.3p5). -/
def BodyOk (va : Bool) (body : Text) : Prop :=
  (∀ t r, body = .tok t :: r → ¬ t.IsPaste) ∧ (∀ t r, body = r ++ [.tok t] → ¬ t.IsPaste) ∧
    (va = false → NoVa body)

/-- In a function-like macro a parameter follows each `#` (§6.10.3.2p1). -/
def HashOk (ps : List String) (body : Text) : Prop :=
  ∀ a h r, body = a ++ .tok h :: r → h.IsHash → ∃ x r', noLead r = .tok x :: r' ∧ x.kind = .ident ∧ x.s ∈ ps

/-- The text `args` behind `#define` defines `n` as `d`. The replacement list is without the
white space around it (§6.10.3p7). Where its tokens stand in the file does not matter: they
get the line of the name that they replace. -/
inductive Defines : Text → String → Def → Prop
  /-- An object-like macro with nothing to replace it. -/
  | empty {n : PTok} : n.kind = .ident → Defines [.tok n] n.s (.obj [])
  /-- An object-like macro (§6.10.3p9): "There shall be white space between the
  identifier and the replacement list" (p3). -/
  | obj {n : PTok} {body : Text} : n.kind = .ident → body ≠ [] → BodyOk false body →
      Defines (.tok n :: .ws :: body) n.s (.obj (onLine 0 body))
  /-- A function-like macro (§6.10.3p10): the `(` is "not immediately preceded by white
  space" (§6.10p1). The parameters are different names (p6) and none is `__VA_ARGS__` (p5). -/
  | fn {n l r : PTok} {inner body : Text} {ps : List String} {va : Bool} : n.kind = .ident → l.Is "(" →
      r.Is ")" → ParamList (toksOf inner) ps va → ps.Nodup → "__VA_ARGS__" ∉ ps →
      BodyOk va (noLead body) → HashOk (params ps va) (noLead body) →
      Defines (.tok n :: .tok l :: inner ++ .tok r :: body) n.s (.fn ps va (onLine 0 (noLead body)))

/-! ## `#include` (§6.10.2) -/

/-- The characters of a line behind the name of the directive. -/
def SLine.afterName (l : SLine) : List Item :=
  ((l.afterHash.dropWhile Item.isWs).drop 1).dropWhile Item.isWs

/-- The characters are white space, comments too. -/
def AllSpace (cs : List Char) : Prop := ∃ is, Lexes cs is ∧ ∀ i ∈ is, i.isWs = true

/-- Neither `//` nor `/*` occurs. -/
def NoComment (h : List Char) : Prop := ∀ a b, h ≠ a ++ '/' :: '/' :: b ∧ h ≠ a ++ '/' :: '*' :: b

/-- The characters between the delimiters of a header name (§6.4.7p1). It is undefined what
the directive does if `'`, `\`, `//` or `/*` is among them, or `"` between `<` and `>`
(§6.4.7p3). -/
def NameOk (angle : Bool) (h : List Char) : Prop :=
  h ≠ [] ∧ '\n' ∉ h ∧ '\'' ∉ h ∧ '\\' ∉ h ∧ '"' ∉ h ∧ (angle = true → '>' ∉ h) ∧ NoComment h

/-- The characters are a header name and white space (§6.10.2p2, p3). -/
def HasName (cs : List Char) (angle : Bool) (name : List Char) : Prop :=
  ∃ a, cs = (if angle then '<' else '"') :: name ++ (if angle then '>' else '"') :: a ∧
    NameOk angle name ∧ AllSpace a

/-- The spelling of a text, with a space for white space. -/
def spelling (ts : Text) : List Char :=
  ts.flatMap fun | .tok t => t.s.toList | .ws => [' '] | _ => []

/-- The characters begin with something in `<` and `>`, or in quotes, that is a header name with white space
behind it (§6.10.2p2, p3), or else has characters with which the behaviour is undefined, whatever is behind
it (§6.4.7p3): the delimiters are looked for in the characters, before there are other tokens. -/
def HasForm (cs : List Char) : Prop :=
  ∃ (angle : Bool) (name a : List Char), cs = (if angle then '<' else '"') :: name ++ (if angle then '>' else '"') :: a ∧
    (if angle then '>' else '"') ∉ name ∧ (AllSpace a ∨ ¬ NameOk angle name)

/-- The name of the header or file of an `#include`, and whether it is in `<` and `>`. -/
inductive IncludeName (χ : Choices) (Γ : Ctx) (l : SLine) (args : Text) : Bool → List Char → Prop
  | direct {angle : Bool} {name : List Char} : HasName (l.afterName.flatMap Item.spelling) angle name →
      IncludeName χ Γ l args angle name
  /-- §6.10.2p4: a line "that does not match one of the two previous forms". A line that begins with
  characters for which the behaviour is undefined, as `<F("a")>` (§6.4.7p3), has no meaning, whatever the
  macros in it are (`HasForm`). After macro replacement the line "shall match" one. How tokens make a
  header name is defined by the implementation: here it is their spelling, with a space where white space
  was. -/
  | computed {o : Text} {angle : Bool} {name : List Char} :
      ¬ HasForm (l.afterName.flatMap Item.spelling) → Repl χ Γ [] args o →
      HasName (spelling (noLead (squeeze o))) angle name → IncludeName χ Γ l args angle name

/-- The file or header with that name: its path, and its characters. -/
inductive Found (t : Target) (files : String → Option String) (st : State) : Bool → String → String → String → Prop
  /-- §6.10.2p3: a file next to the one that has the directive. -/
  | file {name src : String} : files (dirOf st.path ++ name) = some src →
      Found t files st false name (dirOf st.path ++ name) src
  /-- §6.10.2p2; p3: "if the search fails, the directive is reprocessed as if it read"
  the name in `<` and `>`. -/
  | header {angle : Bool} {name src : String} : (angle = false → files (dirOf st.path ++ name) = none) →
      builtinHeader t name = some src → Found t files st angle name ("<" ++ name ++ ">") src

/-! ## `#line` (§6.10.4) -/

/-- What `#line` says after macro replacement: a line number, from 1 to 2147483647 and
decimal also after a 0 (p3), and perhaps a presumed file name, the contents of a character
string literal (p1, p4). -/
inductive LineArgs : List PTok → Nat → Option String → Prop
  | number {d : PTok} {n : Nat} : digitsVal 10 d.s.toList = some n → 0 < n → n ≤ 2147483647 →
      LineArgs [d] n none
  | name {d f : PTok} {n : Nat} {us : List (Bool × Nat)} : digitsVal 10 d.s.toList = some n → 0 < n →
      n ≤ 2147483647 → f.kind = .stringLit → stringUnits f.s.toList = .ok ("", us) →
      LineArgs [d, f] n (some (String.ofList (us.map fun c => Char.ofNat c.2)))

/-! ## Pragmas (§6.10.6, §6.10.9) -/

/-- Pragmas that have a form that they may have. All are ignored: those of §6.10.6p2 ask for
what is the case, and any other that the implementation does not know "is ignored" (p1). -/
def PragmaOk (ts : List (Kind × String)) : Prop :=
  ts.head? = some (.ident, "STDC") → ∃ a b,
    ts = [(.ident, "STDC"), (.ident, a), (.ident, b)] ∧
      a ∈ ["FP_CONTRACT", "FENV_ACCESS", "CX_LIMITED_RANGE"] ∧ b ∈ ["ON", "OFF", "DEFAULT"]

/-- The class and the spelling of tokens. -/
def classed (ts : List PTok) : List (Kind × String) := ts.map fun t => (t.kind, t.s)

/-- The characters of a string literal without its prefix and quotes, and with `"` and `\` for
`\"` and `\\` (§6.10.9p1). -/
def unquote : List Char → List Char
  | '\\' :: '"' :: r => '"' :: unquote r
  | '\\' :: '\\' :: r => '\\' :: unquote r
  | c :: r => c :: unquote r
  | [] => []

/-- `destringize s` for the spelling `s` of a string literal. -/
def destringize (s : List Char) : List Char :=
  unquote (((s.dropWhile (· ≠ '"')).drop 1).dropLast)

/-- The tokens of some items. -/
def itemToks (is : List Item) : List (Kind × String) :=
  is.filterMap fun | .tok k s => some (k, String.ofList s) | _ => none

/-- The `_Pragma` operators of the tokens are executed: each is removed with its operand, a
string literal in parentheses. "The resulting sequence of characters is processed through
translation phase 3 to produce preprocessing tokens that are executed as if they were the
pp-tokens in a pragma directive" (§6.10.9p1). -/
inductive Pragmas : List PTok → List PTok → Prop
  | nil : Pragmas [] []
  | keep {t : PTok} {ts out : List PTok} : ¬ (t.kind = .ident ∧ t.s = "_Pragma") → Pragmas ts out →
      Pragmas (t :: ts) (t :: out)
  | op {t l s r : PTok} {is : List Item} {ts out : List PTok} : t.kind = .ident → t.s = "_Pragma" →
      l.Is "(" → s.kind = .stringLit → r.Is ")" → Lexes (destringize s.s.toList) is →
      (∀ i ∈ is, i.isLone = false) → (.ident, "__VA_ARGS__") ∉ itemToks is →
      PragmaOk (itemToks is) → Pragmas ts out → Pragmas (t :: l :: s :: r :: ts) out

/-! ## The directives -/

/-- The text of some text lines: a new-line is white space (§6.10.3p10). -/
def joined (ls : List SLine) : Text := ls.flatMap fun l => if l.text = [] then [] else .ws :: l.text

/-- The condition of an `#if`, `#ifdef` or `#ifndef` line. -/
inductive Cond (χ : Choices) (dm : DataModel) (Γ : Ctx) (l : SLine) : Bool → Prop
  | expr {a : Text} {b : Bool} : l.kind = .named "if" a → l.Proper → NoVa a → Controls χ dm Γ a b →
      Cond χ dm Γ l b
  /-- §6.10.1p5 -/
  | ifdef {x : PTok} : l.kind = .named "ifdef" [.tok x] → l.Proper → x.kind = .ident →
      x.s ≠ "__VA_ARGS__" → Cond χ dm Γ l (Γ.defined x.s)
  | ifndef {x : PTok} : l.kind = .named "ifndef" [.tok x] → l.Proper → x.kind = .ident →
      x.s ≠ "__VA_ARGS__" → Cond χ dm Γ l (!Γ.defined x.s)

mutual
/-- **What the lines of a group give** (§6.10): from the state `st`, the tokens `out` and the
state `st'`. -/
inductive Exec (χ : Choices) (t : Target) (files : String → Option String) :
    State → List SLine → State → List PTok → Prop
  | nil {st : State} : Exec χ t files st [] st []
  /-- Text lines, up to the next directive or the end (§6.10p3, §6.10.3). -/
  | text {st st' : State} {ts rest : List SLine} {o : Text} {o' out : List PTok} : ts ≠ [] →
      (∀ l ∈ ts, l.kind = .text ∧ l.NoLone ∧ NoVa l.text) → (∀ l, rest.head? = some l → l.kind ≠ .text) →
      Repl χ st.ctx [] (joined ts) o → Pragmas (toksOf o) o' → Exec χ t files st rest st' out →
      Exec χ t files st (ts ++ rest) st' (o' ++ out)
  /-- §6.10.7 -/
  | null {st st' : State} {l : SLine} {ls : List SLine} {out : List PTok} : l.kind = .null → l.Proper →
      Exec χ t files st ls st' out → Exec χ t files st (l :: ls) st' out
  /-- §6.10.6. No macro is replaced in it, which the implementation may choose (footnote 178). -/
  | pragma {st st' : State} {l : SLine} {a : Text} {ls : List SLine} {out : List PTok} :
      l.kind = .named "pragma" a → l.Proper → NoVa a → PragmaOk (classed (toksOf a)) →
      Exec χ t files st ls st' out → Exec χ t files st (l :: ls) st' out
  /-- §6.10.3p2, p7 to p10. A macro may only be defined again as what it is: the same
  parameters and the same replacement list, where "all white-space separations are considered
  identical" (p1, p2). No name of §6.10.8p2 may be defined. -/
  | define {st st' : State} {l : SLine} {a : Text} {n : String} {d : Def} {ls : List SLine}
      {out : List PTok} : l.kind = .named "define" a → l.Proper → Defines a n d → n ∉ reserved →
      n ≠ "__VA_ARGS__" → (st.macros n = none ∨ st.macros n = some d) →
      Exec χ t files (st.set n (some d)) ls st' out → Exec χ t files st (l :: ls) st' out
  /-- §6.10.3.5p2: "It is ignored if the specified identifier is not currently defined as a
  macro name." -/
  | undef {st st' : State} {l : SLine} {x : PTok} {ls : List SLine} {out : List PTok} :
      l.kind = .named "undef" [.tok x] → l.Proper → x.kind = .ident → x.s ∉ reserved →
      x.s ≠ "__VA_ARGS__" → Exec χ t files (st.set x.s none) ls st' out →
      Exec χ t files st (l :: ls) st' out
  /-- §6.10.4: the next line gets the number `n`, and the file a presumed name. -/
  | line {st st' : State} {l : SLine} {a o : Text} {n : Nat} {f : Option String} {ls : List SLine}
      {out : List PTok} : l.kind = .named "line" a → l.Proper → NoVa a → Repl χ st.ctx [] a o →
      LineArgs (toksOf o) n f →
      Exec χ t files { st with delta := (n : Int) - l.next, file := f.getD st.file } ls st' out →
      Exec χ t files st (l :: ls) st' out
  /-- §6.10.2: the directive is replaced by "the entire contents" of the header or file. Its
  macros stay. The path, the presumed name and the line numbers are its own, and those of this
  file go on behind the directive. -/
  | incl {st st1 st' : State} {l : SLine} {a : Text} {angle : Bool} {name : List Char}
      {path src : String} {inner ls : List SLine} {o out : List PTok} : l.kind = .named "include" a →
      l.Proper → NoVa a → IncludeName χ st.ctx l a angle name →
      Found t files st angle (String.ofList name) path src → FileIs src.toList inner →
      Exec χ t files { st with path, file := path, delta := 0 } inner st1 o →
      Exec χ t files { st1 with path := st.path, file := st.file, delta := st.delta } ls st' out →
      Exec χ t files st (l :: ls) st' (o ++ out)
  /-- An if-section whose first condition holds (§6.10.1p6): its group is processed, and the
  others are skipped. -/
  | ifTrue {st st1 st' : State} {i : SLine} {g tl ls : List SLine} {o out : List PTok} :
      Cond χ t.dataModel st.ctx i true → Group g → Tail true tl → Exec χ t files st g st1 o →
      Exec χ t files st1 ls st' out → Exec χ t files st (i :: g ++ tl ++ ls) st' (o ++ out)
  /-- An if-section whose first condition does not hold: its group is skipped. -/
  | ifFalse {st st1 st' : State} {i : SLine} {g tl ls : List SLine} {o out : List PTok} :
      Cond χ t.dataModel st.ctx i false → Group g → Section χ t files st tl st1 o →
      Exec χ t files st1 ls st' out → Exec χ t files st (i :: g ++ tl ++ ls) st' (o ++ out)

/-- What the rest of an if-section gives, as long as no condition held: "Each directive's
condition is checked in order" (§6.10.1p6). -/
inductive Section (χ : Choices) (t : Target) (files : String → Option String) :
    State → List SLine → State → List PTok → Prop
  | endif {st : State} {e : SLine} : e.Bare "endif" true → Section χ t files st [e] st []
  | elseGroup {st st' : State} {e f : SLine} {g : List SLine} {o : List PTok} : e.Bare "else" true → Group g →
      f.Bare "endif" true → Exec χ t files st g st' o → Section χ t files st (e :: g ++ [f]) st' o
  | elifTrue {st st' : State} {e : SLine} {a : Text} {g tl : List SLine} {o : List PTok} :
      e.kind = .named "elif" a → e.Proper → NoVa a → Controls χ t.dataModel st.ctx a true → Group g →
      Tail true tl → Exec χ t files st g st' o → Section χ t files st (e :: g ++ tl) st' o
  | elifFalse {st st' : State} {e : SLine} {a : Text} {g tl : List SLine} {o : List PTok} :
      e.kind = .named "elif" a → e.Proper → NoVa a → Controls χ t.dataModel st.ctx a false → Group g →
      Section χ t files st tl st' o → Section χ t files st (e :: g ++ tl) st' o
end

/-- The state at the beginning of a translation unit. -/
def start (t : Target) (path : String) : State where
  macros n := ((predefined t).lookup n).map Macro.def
  path := path
  file := path
  delta := 0

/-- **Translation phase 4** (C17 §5.1.1.2p1(4), §6.10), with the phases before it: the file `path`
with the characters `src` gives the preprocessing tokens `out`, with the choices `χ` in macro
replacement and the files `files`. -/
def Phase4 (χ : Choices) (t : Target) (files : String → Option String) (path src : String)
    (out : List PTok) : Prop :=
  ∃ ls st, FileIs src.toList ls ∧ Exec χ t files (start t path) ls st out

end safecc.Front.PP
