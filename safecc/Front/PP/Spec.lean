-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Lex

/-!
# What macro replacement is (C17 §6.10.3)

A specification of macro replacement, written from the text of the standard:
`Repl` relates a text to the text after all macros in it have been replaced.
It is meant to be read beside §6.10.3.1 to §6.10.3.4, clause by clause; that
the preprocessor (`safecc.Front.expand`) meets it is proved in
`safecc.Front.PP.Sound`, and that it gives one result in
`safecc.Front.PP.Unique`.

* **Texts.** A text (`Text`) is a list of elements: preprocessing tokens and
  white space, and three things that exist only during replacement: the
  placemarkers of §6.10.3.3p2, the `##` operators of a replacement list (which
  are not tokens spelled `##` that come from an argument, §6.10.3.3p3), and
  marks that say where the replacement of a macro ends.
* **The macro being replaced.** §6.10.3.4p2 forbids to replace a macro's name
  that is found "during this scan of the replacement list (not including the
  rest of the source file's preprocessing tokens)", also in nested
  replacements. When the name of `M` is replaced, its replacement goes into the
  text with the mark `stop M` behind it. So `M` is being replaced at a place
  if a `stop M` lies ahead of it. A nested replacement needs no words of its
  own, since its marks lie before that of the outer one.
* **Arguments** are replaced "as if they formed the rest of the preprocessing
  file" (§6.10.3.1p1), but within the replacements that are under way where
  they stand: `A` are the macros whose marks lie behind the argument.

## What the standard leaves open

`Choices` answers what the standard does not say, and `Choices.safecc` is what
safecc does. The theorems about safecc are about these choices. **A program
whose meaning depends on them can have another meaning, or none, with another
translator that conforms to the standard**:

* the order of the `##` operators, and that of `#` and `##`, is unspecified
  (§6.10.3.2p2, §6.10.3.3p3). safecc performs `#` first and `##` from the left.
  With `1 ## e ## +` that gives `1e+`. From the right, `e+` is no token and the
  behaviour is undefined, so by the standard the program has no meaning that
  can be relied on;
* an invocation whose arguments reach over the end of a replacement may be
  nested in it or not (§6.10.3.4p4). For safecc it is not;
* the line of a `__LINE__` that a replacement of several lines puts into the
  text. For safecc it is that of the macro's name.

The standard has no words for the white space during replacement, though `#`
makes it visible (§6.10.3.2p2). It is part of the text here: what stands
around a macro name, a parameter or a placemarker stays when they are replaced
by nothing.
-/

namespace safecc.Front.PP

open safecc.Front (Kind classify)

/-! ## Texts -/

/-- A preprocessing token (§6.4p1): its class and spelling, the line it is on,
and whether it is a macro's name that is "no longer available for further
replacement" (§6.10.3.4p2). -/
structure PTok where
  kind : Kind
  s : String
  line : Nat := 0
  fixed : Bool := false
  deriving DecidableEq, Repr

/-- The punctuator `p`. -/
def PTok.Is (t : PTok) (p : String) : Prop := t.kind = .punct ∧ t.s = p

instance (t : PTok) (p : String) : Decidable (t.Is p) := inferInstanceAs (Decidable (_ ∧ _))

/-- `#` or its other spelling `%:` (§6.4.6p3). -/
def PTok.IsHash (t : PTok) : Prop := t.Is "#" ∨ t.Is "%:"

/-- `##` or its other spelling `%:%:` (§6.4.6p3). -/
def PTok.IsPaste (t : PTok) : Prop := t.Is "##" ∨ t.Is "%:%:"

/-- An element of a text. -/
inductive Elt where
  /-- a preprocessing token -/
  | tok (t : PTok)
  /-- white space -/
  | ws
  /-- the end of the replacement of the macro `m` -/
  | stop (m : String)
  /-- a placemarker (§6.10.3.3p2) -/
  | pm
  /-- a `##` operator of a replacement list (§6.10.3.3) -/
  | paste
  deriving DecidableEq, Repr

abbrev Text := List Elt

/-- The macros whose replacements end in a text, the innermost first. -/
def stops (ts : Text) : List String := ts.filterMap fun | .stop m => some m | _ => none

/-- Neither a token nor a placemarker or operator: what may stand between two
tokens that follow one another. -/
def Elt.isBlank : Elt → Bool
  | .ws | .stop _ => true
  | _ => false

/-- The text has only white space, and ends of replacements. -/
def Blank (ts : Text) : Prop := ∀ e ∈ ts, e.isBlank = true

/-- The next token of a text is a `(` (§6.10.3p10). -/
def BeforeParen (ts : Text) : Prop :=
  ∃ b t r, ts = b ++ .tok t :: r ∧ Blank b ∧ t.Is "("

/-- The text without the white space before its first token. -/
def dropLead : Text → Text
  | .ws :: ts => dropLead ts
  | .stop m :: ts => .stop m :: dropLead ts
  | ts => ts

/-- The text without the white space after its last token. -/
def dropTrail : Text → Text
  | [] => []
  | .ws :: ts => if ts.all Elt.isBlank then dropTrail ts else .ws :: dropTrail ts
  | e :: ts => e :: dropTrail ts

/-- The text without the white space before its first and after its last
token. -/
def trim (ts : Text) : Text := dropTrail (dropLead ts)

/-- The tokens and white space of a text, without marks. -/
def bare (ts : Text) : Text := ts.filter fun | .stop _ => false | _ => true

/-! ## Macros -/

/-- A macro definition: object-like (§6.10.3p9), or function-like
(§6.10.3p10) with its parameters, whether these end with `...`, and its
replacement list. A replacement list has only tokens and white space, none at
its ends (§6.10.3p7). -/
inductive Def where
  | obj (body : Text)
  | fn (ps : List String) (variadic : Bool) (body : Text)

/-- What macro replacement depends on: the definitions; and, for `__FILE__` and
`__LINE__` (§6.10.8.1), the character string literal for the presumed name of
the file and, for a line of the file, the integer constant for its presumed
number (§6.10.4). -/
structure Ctx where
  macros : String → Option Def
  file : String
  number : Nat → String

/-- The parameters: `__VA_ARGS__` is treated as one (§6.10.3.1p2). -/
def params (ps : List String) (variadic : Bool) : List String :=
  if variadic then ps ++ ["__VA_ARGS__"] else ps

/-- What the standard leaves to the translator (see above). -/
structure Choices where
  /-- Which of the `##` operators of a list is performed next, by the number of
  those before it (§6.10.3.3p3: "unspecified"). -/
  paste : Text → Nat
  /-- Whether `#` is performed before a `##` next to it (§6.10.3.2p2:
  "unspecified"). If not, the behaviour is undefined, as the `#` is then
  followed by no parameter. -/
  hashFirst : Bool
  /-- Whether the invocation of the macro named by the token, with the text
  behind that, is nested in the replacement that ends at the given one of the
  marks that the invocation reaches over (§6.10.3.4p4). -/
  nested : PTok → Text → Nat → Bool
  /-- The line of what replaces an invocation. -/
  line : PTok → Text → Nat

/-- What safecc does: `#` first, then `##` from the left; an invocation that
reaches over the end of a replacement is not nested in it; and everything is on
the line of the macro's name. -/
def Choices.safecc : Choices where
  paste _ := 0
  hashFirst := true
  nested _ _ _ := false
  line t _ := t.line

/-! ## The arguments of an invocation (§6.10.3p10–p12) -/

/-- A text in which every parenthesis has its partner. `c` says whether commas
may occur outside parentheses. -/
inductive Balanced : Bool → Text → Prop
  | nil {c : Bool} : Balanced c []
  | blank {c : Bool} {e : Elt} {ts : Text} : e.isBlank = true → Balanced c ts → Balanced c (e :: ts)
  | tok {c : Bool} {t : PTok} {ts : Text} : ¬ t.Is "(" → ¬ t.Is ")" → (t.Is "," → c = true) →
      Balanced c ts → Balanced c (.tok t :: ts)
  | paren {c : Bool} {l r : PTok} {ts us : Text} : l.Is "(" → r.Is ")" → Balanced true ts →
      Balanced c us → Balanced c (.tok l :: ts ++ .tok r :: us)

/-- The text is the arguments with a comma between each and the next. -/
inductive Joined : List Text → Text → Prop
  | one {a : Text} : Joined [a] a
  | cons {a : Text} {as : List Text} {c : PTok} {ts : Text} : c.Is "," → Joined as ts →
      Joined (a :: as) (a ++ .tok c :: ts)

/-- `inner`, what is between the parentheses, is the arguments `args` of a
macro with the parameters `ps` (§6.10.3p4, p11, p12).

* Without parameters there is nothing between the parentheses.
* Otherwise the arguments are separated by the commas outside inner
  parentheses, and there are as many as parameters.
* With `...` there are more arguments than parameters, and the ones after
  those for the parameters are merged with their commas to a single one. -/
inductive Args : List String → Bool → Text → List Text → Prop
  | none {inner : Text} : Blank inner → Args [] false inner []
  | some {ps : List String} {inner : Text} {args : List Text} : ps ≠ [] → Joined args inner →
      (∀ a ∈ args, Balanced false a) → args.length = ps.length → Args ps false inner args
  | variadic {ps : List String} {inner va : Text} {args : List Text} : Joined (args ++ [va]) inner →
      (∀ a ∈ args, Balanced false a) → Balanced true va → args.length = ps.length →
      Args ps true inner (args ++ [va])

/-- The macros that are being replaced where each of the arguments of `inner`
stands: those whose marks lie behind it, in `inner` or in `A`, which are the
ones behind `inner`. -/
def around (A : List String) : List Text → List (Text × List String)
  | [] => []
  | a :: as => (a, stops as.flatten ++ A) :: around A as

/-! ## Substitution (§6.10.3.1 to §6.10.3.3) -/

/-- The spelling of a token in the string that `#` makes (§6.10.3.2p2): a `\`
is inserted before each `"` and `\` of a character constant or string
literal. -/
def quoted (t : PTok) : List Char :=
  if t.kind = .stringLit ∨ t.kind = .charConst then
    t.s.toList.flatMap fun c => if c = '"' ∨ c = '\\' then ['\\', c] else [c]
  else t.s.toList

/-- `s` is what `#` makes of an argument between the quotes (§6.10.3.2p2): the
spellings of its tokens, and a single space for each occurrence of white space
between them. -/
inductive Spells : Text → List Char → Prop
  | nil : Spells [] []
  | tok {t : PTok} {ts : Text} {s : List Char} : Spells ts s → Spells (.tok t :: ts) (quoted t ++ s)
  | ws {ts : Text} {s : List Char} : ts.head? ≠ some .ws → Spells ts s → Spells (.ws :: ts) (' ' :: s)
  | more {ts : Text} {s : List Char} : Spells (.ws :: ts) s → Spells (.ws :: .ws :: ts) s

/-- The last token of a text is a `##`. -/
def AfterPaste (ts : Text) : Prop := ∃ r t b, ts = r ++ .tok t :: b ∧ Blank b ∧ t.IsPaste

/-- The first token of a text is a `##`. -/
def BeforePaste (ts : Text) : Prop := ∃ b t r, ts = b ++ .tok t :: r ∧ Blank b ∧ t.IsPaste

/-- The first text has a universal character name, or the beginning of one, `\u`
or `\U` (§6.4.3). -/
def HasUcn (s : List Char) : Prop := ∃ a c b, s = a ++ '\\' :: c :: b ∧ (c = 'u' ∨ c = 'U')

/-- What `##` makes of the two operands (§6.10.3.3p3). Two placemarkers give
one, and a placemarker and a token the token. Two tokens give the one with both
spellings, which "is available for further macro replacement". There is none if
these are no preprocessing token, or form a universal character name
(§5.1.1.2p1(4)): the behaviour is undefined. Nor is there one if they form the identifier
`__VA_ARGS__`, which "shall occur only in the replacement-list" of a macro with `...` (§6.10.3p5, a
constraint). That says nothing of what `##` gives. It is our reading that the identifier then occurs in
the text; gcc and clang reject it, too. -/
inductive Pasted : Elt → Elt → Elt → Prop
  | both : Pasted .pm .pm .pm
  | left {t : PTok} : Pasted (.tok t) .pm (.tok t)
  | right {t : PTok} : Pasted .pm (.tok t) (.tok t)
  | tok {a b : PTok} {k : Kind} : classify (a.s.toList ++ b.s.toList) = some k →
      (HasUcn (a.s.toList ++ b.s.toList) → HasUcn a.s.toList ∨ HasUcn b.s.toList) →
      a.s ++ b.s ≠ "__VA_ARGS__" →
      Pasted (.tok a) (.tok b) (.tok { kind := k, s := a.s ++ b.s, line := a.line })

/-- The `##` operators of a list are performed one after the other, in the
order that `χ` chooses, and then the placemarkers are removed (§6.10.3.3p3,
§6.10.3.4p1). White space around an operator goes with it. -/
inductive Pastes (χ : Choices) : Text → Text → Prop
  | done {ts : Text} : Elt.paste ∉ ts → Pastes χ ts (ts.filter (· ≠ .pm))
  | step {l r b b' out : Text} {x y z : Elt} : Blank b → Blank b' → Pasted x y z →
      l.count .paste = χ.paste (l ++ x :: b ++ .paste :: b' ++ y :: r) →
      Pastes χ (l ++ z :: r) out →
      Pastes χ (l ++ x :: b ++ .paste :: b' ++ y :: r) out

/-- The text with all its tokens on the line `n`. -/
def onLine (n : Nat) (ts : Text) : Text :=
  ts.map fun | .tok t => .tok { t with line := n } | e => e

/-! ## Replacement (§6.10.3.1, §6.10.3.4) -/

/-- `t` is a macro's name for which `Γ` has the definition `d`, and is available
for replacement. -/
def Names (Γ : Ctx) (t : PTok) (d : Def) : Prop :=
  t.kind = .ident ∧ t.fixed = false ∧ t.s ≠ "__LINE__" ∧ t.s ≠ "__FILE__" ∧ Γ.macros t.s = some d

mutual
/-- **Macro replacement** (§6.10.3): with the choices `χ` and the definitions
`Γ`, the text `ts` is completely macro-replaced to `out`. `A` are the macros
that are being replaced around `ts`. -/
inductive Repl (χ : Choices) (Γ : Ctx) : List String → Text → Text → Prop
  | nil {A : List String} : Repl χ Γ A [] []
  | ws {A : List String} {ts out : Text} : Repl χ Γ A ts out → Repl χ Γ A (.ws :: ts) (.ws :: out)
  /-- The end of a replacement is passed. -/
  | stop {A : List String} {m : String} {ts out : Text} : Repl χ Γ A ts out →
      Repl χ Γ A (.stop m :: ts) out
  /-- A token that is no macro's name, or one that is no longer available
  (§6.10.3.4p2, last sentence), stays. -/
  | keep {A : List String} {t : PTok} {ts out : Text} : (∀ d, ¬ Names Γ t d) →
      (t.kind = .ident → t.fixed = false → t.s ≠ "__LINE__" ∧ t.s ≠ "__FILE__") →
      Repl χ Γ A ts out → Repl χ Γ A (.tok t :: ts) (.tok t :: out)
  /-- `__LINE__` is the presumed number of its line (§6.10.8.1). -/
  | line {A : List String} {t : PTok} {ts out : Text} : t.kind = .ident → t.fixed = false →
      t.s = "__LINE__" → Repl χ Γ A ts out →
      Repl χ Γ A (.tok t :: ts) (.tok { t with kind := .ppNumber, s := Γ.number t.line } :: out)
  /-- `__FILE__` is the presumed name of the file (§6.10.8.1). -/
  | file {A : List String} {t : PTok} {ts out : Text} : t.kind = .ident → t.fixed = false →
      t.s = "__FILE__" → Repl χ Γ A ts out →
      Repl χ Γ A (.tok t :: ts) (.tok { t with kind := .stringLit, s := Γ.file } :: out)
  /-- The name of a macro that is being replaced is not replaced, and is no
  longer available, "even if [it is] later (re)examined in contexts in which
  that macro name preprocessing token would otherwise have been replaced"
  (§6.10.3.4p2). -/
  | self {A : List String} {t : PTok} {d : Def} {ts out : Text} : Names Γ t d →
      t.s ∈ stops ts ++ A → Repl χ Γ A ts out →
      Repl χ Γ A (.tok t :: ts) (.tok { t with fixed := true } :: out)
  /-- The name of a function-like macro without a `(` as the next token is no
  invocation (§6.10.3p10). -/
  | alone {A : List String} {t : PTok} {ps : List String} {va : Bool} {body ts out : Text} :
      Names Γ t (.fn ps va body) → t.s ∉ stops ts ++ A → ¬ BeforeParen ts →
      Repl χ Γ A ts out → Repl χ Γ A (.tok t :: ts) (.tok t :: out)
  /-- The name of an object-like macro is replaced by the replacement list, in
  which the `##` have been performed; that is then rescanned with the rest
  (§6.10.3p9, §6.10.3.4p1). -/
  | obj {A : List String} {t : PTok} {body ts els r out : Text} : Names Γ t (.obj body) →
      t.s ∉ stops ts ++ A → Subst χ Γ false [] [] [] body els → Pastes χ els r →
      Repl χ Γ A (onLine (χ.line t []) r ++ .stop t.s :: ts) out →
      Repl χ Γ A (.tok t :: ts) out
  /-- An invocation of a function-like macro is replaced by the replacement
  list, in which the arguments have been substituted and `#` and `##`
  performed; that is then rescanned with the rest (§6.10.3p10, §6.10.3.4p1).
  `b ++ .tok l :: inner ++ [.tok r]` is the rest of the invocation; its marks are
  those of the replacements whose ends it reaches over. -/
  | call {A : List String} {t l r : PTok} {ps : List String} {va : Bool}
      {body b inner after els res out : Text} {args : List Text} : Names Γ t (.fn ps va body) →
      t.s ∉ stops (b ++ .tok l :: inner ++ .tok r :: after) ++ A →
      Blank b → l.Is "(" → r.Is ")" → Args ps va inner args →
      Subst χ Γ true (params ps va) (around (stops after ++ A) args) [] body els →
      Pastes χ els res →
      Repl χ Γ A (onLine (χ.line t (b ++ .tok l :: inner ++ [.tok r])) res ++ .stop t.s ::
        (((stops (b ++ inner)).zipIdx.filter fun (_, i) =>
          χ.nested t (b ++ .tok l :: inner ++ .tok r :: after) i).map fun (m, _) => .stop m) ++
        after) out →
      Repl χ Γ A (.tok t :: b ++ .tok l :: inner ++ .tok r :: after) out

/-- **Argument substitution** (§6.10.3.1, §6.10.3.2 and §6.10.3.3p2) in the
replacement list `pre ++ post`, of which `pre` is done: `post` becomes `out`,
in which the `##` operators have still to be performed. `fn` is whether the
macro is function-like, `ps` are its parameters, and `args` the arguments, each
with the macros that are being replaced where it stands. -/
inductive Subst (χ : Choices) (Γ : Ctx) :
    Bool → List String → List (Text × List String) → Text → Text → Text → Prop
  | nil {fn : Bool} {ps : List String} {args : List (Text × List String)} {pre : Text} :
      Subst χ Γ fn ps args pre [] []
  | ws {fn : Bool} {ps : List String} {args : List (Text × List String)} {pre post out : Text} :
      Subst χ Γ fn ps args (pre ++ [.ws]) post out →
      Subst χ Γ fn ps args pre (.ws :: post) (.ws :: out)
  /-- In a function-like macro, `#` and the parameter after it are replaced by a
  string literal with the spelling of the argument (§6.10.3.2p2). There is
  none, and the behaviour is undefined, if the result is no valid one. -/
  | hash {fn : Bool} {ps : List String} {args : List (Text × List String)}
      {pre b post out arg : Text} {h p : PTok} {i : Nat} {A : List String} {s : List Char} :
      fn = true → h.IsHash → Blank b → p.kind = .ident → ps.idxOf? p.s = some i →
      args[i]? = some (arg, A) → (AfterPaste pre ∨ BeforePaste post → χ.hashFirst = true) →
      Spells (bare (trim arg)) s → classify ('"' :: s ++ ['"']) = some .stringLit →
      Subst χ Γ fn ps args (pre ++ .tok h :: b ++ [.tok p]) post out →
      Subst χ Γ fn ps args pre (.tok h :: b ++ .tok p :: post)
        (.tok { kind := .stringLit, s := String.ofList ('"' :: s ++ ['"']) } :: out)
  /-- A `##` of the replacement list is an operator (§6.10.3.3p3). -/
  | paste {fn : Bool} {ps : List String} {args : List (Text × List String)} {pre post out : Text}
      {t : PTok} : t.IsPaste → Subst χ Γ fn ps args (pre ++ [.tok t]) post out →
      Subst χ Γ fn ps args pre (.tok t :: post) (.paste :: out)
  /-- A parameter next to a `##` is replaced by the tokens of the argument as
  they are, or by a placemarker if there are none (§6.10.3.3p2). -/
  | operand {fn : Bool} {ps : List String} {args : List (Text × List String)}
      {pre post out arg : Text} {p : PTok} {i : Nat} {A : List String} :
      p.kind = .ident → ps.idxOf? p.s = some i → args[i]? = some (arg, A) →
      (AfterPaste pre ∨ BeforePaste post) →
      Subst χ Γ fn ps args (pre ++ [.tok p]) post out →
      Subst χ Γ fn ps args pre (.tok p :: post)
        ((if bare (trim arg) = [] then [.pm] else bare (trim arg)) ++ out)
  /-- Any other parameter is replaced by the argument "after all macros contained
  therein have been expanded", "as if they formed the rest of the
  preprocessing file" (§6.10.3.1p1). -/
  | param {fn : Bool} {ps : List String} {args : List (Text × List String)}
      {pre post out arg arg' : Text} {p : PTok} {i : Nat} {A : List String} :
      p.kind = .ident → ps.idxOf? p.s = some i → args[i]? = some (arg, A) →
      ¬ AfterPaste pre → ¬ BeforePaste post → Repl χ Γ A (trim arg) arg' →
      Subst χ Γ fn ps args (pre ++ [.tok p]) post out →
      Subst χ Γ fn ps args pre (.tok p :: post) (arg' ++ out)
  /-- Any other token stays. -/
  | other {fn : Bool} {ps : List String} {args : List (Text × List String)} {pre post out : Text}
      {t : PTok} : (t.kind = .ident → ps.idxOf? t.s = none) → (fn = true → ¬ t.IsHash) →
      ¬ t.IsPaste → Subst χ Γ fn ps args (pre ++ [.tok t]) post out →
      Subst χ Γ fn ps args pre (.tok t :: post) (.tok t :: out)
end

end safecc.Front.PP
