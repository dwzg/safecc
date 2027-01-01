-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PPExpr
import safecc.Front.Headers

/-!
# Preprocessing: translation phase 4

Translation phase 4 of C17 §5.1.1.2p1: preprocessing directives (§6.10)
are executed and macros are replaced (§6.10.3), and `#include` brings in
other files, which go through phases 1 to 4 in turn.

* **Lines.** After phase 3, the text is a list of lines (`Line`); each
  token records whether white space precedes it (§6.10.3.2p2 counts a
  new-line as white space in arguments) and its physical line, counting
  the new-lines removed by line splicing.
* **Directives** (§6.10p2) are lines whose first token is `#`: `#define`
  and `#undef` (§6.10.3, §6.10.3.5), conditional inclusion (§6.10.1),
  `#include` (§6.10.2), `#line` (§6.10.4), `#error` (§6.10.5), `#pragma`
  (§6.10.6, all ignored) and the null directive (§6.10.7). In a skipped
  group only the conditional directives are looked at.
* **Macro replacement** (§6.10.3.1 to §6.10.3.4) replaces a macro's name,
  with its arguments for a function-like macro, by its replacement list:
  parameters by their fully replaced arguments, except next to `#`
  (stringizing, §6.10.3.2) and `##` (pasting, §6.10.3.3, with
  placemarkers for empty arguments), and rescans the result with the rest
  of the text. A mark in the text (`Elt.stop`) shows where the replacement of
  a macro ends. While the mark is ahead, the macro is being replaced, and its
  name is not replaced; a name found so stays as it is for good
  (§6.10.3.4p2). Where the arguments of an invocation reach over the end of a
  replacement, the standard leaves open whether the invocation is nested in it
  (§6.10.3.4p4); here it is not, so that more is replaced, as by gcc and
  clang.
* **Predefined macros** (§6.10.8): `__FILE__`, `__LINE__`, `__STDC__`,
  `__STDC_HOSTED__` (0: freestanding), `__STDC_VERSION__`, `__DATE__` and
  `__TIME__` (a fixed date and time: the translator has no clock, which
  §6.10.8.1 allows), the conditional feature macros of §6.10.8.3 for
  what safecc lacks, `__riscv` and `__riscv_xlen`, `__safecc__`, and of those
  that gcc and clang define the ones on the sizes of types and the order of bytes.
* **Files.** `preprocess` reads files through a function in any monad,
  so the library does no I/O; `#include <...>` finds the freestanding
  headers (`safecc.Front.builtinHeader`), `#include "..."` the file
  relative to the including one, then the built-in headers.

An argument is replaced only for a parameter that stands alone (§6.10.3.1p1):
what is wrong in an argument that is stringized, pasted or not used is no
error. White space is part of the text: what stands around a macro stays when
the macro is replaced by nothing (`substitute`).

Every error the standard makes a constraint violation or undefined
behaviour in phase 4 that the preprocessor can see is reported: an
invalid `#define`, a redefinition that differs (§6.10.3p2), a wrong number
of arguments (§6.10.3p4), a paste or stringizing that does not give a
valid token (§6.10.3.2p2, §6.10.3.3p3), `defined` produced by macro
replacement in `#if` (§6.10.1p4), and unbalanced conditionals.

The `_Pragma` operator (§6.10.9) is removed with its operand, like the
directive it stands for (`dropPragmas`).

Not yet: `#include` of computed forms other than a string literal or
`<` ... `>`.
-/

namespace safecc.Front

/-! ## Lines -/

/-- A logical source line: its tokens, its items (for header names), and the
physical number of the line after it, which is further on where a line splice
or a comment joins several lines. -/
structure Line where
  toks : List Tok
  items : List Item
  next : Nat

/-- The number of the physical line of each character that line splicing
leaves (§5.1.1.2p1(2), §6.10.4p2), where the text starts on line `n`. -/
def lineNos : Nat → List Char → List Nat
  | _, [] => []
  | n, '\\' :: '\n' :: r => lineNos (n + 1) r
  | n, c :: r => n :: lineNos (if c = '\n' then n + 1 else n) r

/-- Group the items of phase 3 into lines. `ns` are the line numbers of the
characters from the next item on, of which the last is a new-line: a token is on the line of its first one.
`toks` and `items` are those of the line so far, in reverse, and `ws` is
whether white space precedes the next token. -/
def toLines : List Item → List Nat → List Tok → List Item → Bool → List Line
  | [], _, _, _, _ => []
  | it :: rest, ns, toks, items, ws =>
    let ns' := ns.drop it.spelling.length
    match it with
    | .nl =>
      { toks := toks.reverse, items := items.reverse, next := ns.headD 0 + 1 } :: toLines rest ns' [] [] true
    | .ws _ => toLines rest ns' toks (it :: items) true
    | .tok k s =>
      let t : Tok := { kind := k, s := String.ofList s, sp := ws, bol := toks.isEmpty, line := ns.headD 0 }
      toLines rest ns' (t :: toks) (it :: items) false

/-- Phases 1 to 3 of a file, as lines. -/
def fileLines (src : String) : Except String (List Line) := do
  let cs ← phases12 src.toList
  let items ← lex cs
  if items ≠ [] ∧ items.getLast? ≠ some .nl then throw "internal error: the last line does not end"
  pure (toLines items (lineNos 1 (trigraphs src.toList)) [] [] true)

/-! ## Macros -/

/-- A macro definition (§6.10.3): its parameters if function-like, whether
it takes `...`, and its replacement list. -/
structure Macro where
  params : Option (List String)
  variadic : Bool
  body : List Tok
  deriving DecidableEq

/-- The context of macro replacement: the macros, the presumed file name
and the offset of presumed line numbers (`#line`). -/
structure Env where
  macros : List (String × Macro)
  file : String
  lineDelta : Int

/-- The names `__LINE__` and `__FILE__`, whose replacement depends on where
they are (§6.10.8.1). -/
def dynamicMacros : List String := ["__LINE__", "__FILE__"]

/-- Whether a name is a macro (`defined`, §6.10.1p1). -/
def Env.defined (e : Env) (n : String) : Bool := (e.macros.lookup n).isSome || n ∈ dynamicMacros

/-- A string literal token of a text: `"` and `\` are escaped, and control
characters are octal escape sequences. -/
def strTok (s : String) : Tok :=
  let oct (n : Nat) := s!"\\{n / 64}{n / 8 % 8}{n % 8}"
  { kind := .stringLit,
    s := "\"" ++ String.join (s.toList.map fun c =>
      if c = '"' then "\\\"" else if c = '\\' then "\\\\"
      else if c.toNat < 32 then oct c.toNat else c.toString) ++ "\"" }

/-- An element of a text during macro replacement: a token, or the end of the
replacement of the macro `m`. -/
inductive Elt where
  | tok (t : Tok)
  | stop (m : String)

/-- The tokens of a text. -/
def Elt.toks (ts : List Elt) : List Tok := ts.filterMap fun | .tok t => some t | .stop _ => none

/-- How many replacements end in a text. -/
def Elt.stops (ts : List Elt) : Nat := ts.countP fun | .stop _ => true | .tok _ => false

/-- The arguments of a function-like macro's invocation after its `(`
(§6.10.3p10–p11): the arguments, split at the commas outside nested
parentheses, the commas, and the text after the `)`. The ends of
replacements stay in the arguments. -/
def collectArgs : List Elt → Nat → List Elt → List (List Elt) → List Tok →
    Except String (List (List Elt) × List Tok × List Elt)
  | [], _, _, _, _ => .error "preprocess: unterminated macro invocation, or a directive in its \
      arguments (C17 6.10.3p4, p11)"
  | .stop m :: ts, depth, cur, args, commas => collectArgs ts depth (.stop m :: cur) args commas
  | .tok t :: ts, depth, cur, args, commas =>
    if t.isPunct ")" ∧ depth = 0 then .ok ((cur.reverse :: args).reverse, commas.reverse, ts)
    else if t.isPunct "," ∧ depth = 0 then collectArgs ts depth [] (cur.reverse :: args) (t :: commas)
    else if t.isPunct "(" then collectArgs ts (depth + 1) (.tok t :: cur) args commas
    else if t.isPunct ")" then collectArgs ts (depth - 1) (.tok t :: cur) args commas
    else collectArgs ts depth (.tok t :: cur) args commas

/-- The arguments by parameter (§6.10.3p4, p12): as many as the
parameters, and for `...` the rest joined with their commas. -/
def matchArgs (name : String) (ps : List String) (variadic : Bool) (args : List (List Elt))
    (commas : List Tok) : Except String (List (List Elt)) :=
  let n := ps.length
  if !variadic then
    if n = 0 then
      match args with
      | [a] => if (Elt.toks a).isEmpty then .ok []
          else .error s!"preprocess: {name} takes no arguments (C17 6.10.3p4)"
      | _ => .error s!"preprocess: {name} takes no arguments (C17 6.10.3p4)"
    else if args.length = n then .ok args
    else .error s!"preprocess: {name} takes {n} arguments (C17 6.10.3p4)"
  else if args.length > n then
    let rest := args.drop n
    let cs := commas.drop n
    let va := (rest.zip (cs.map some ++ [none])).flatMap fun (a, c) =>
      a ++ (match c with | some c => [.tok c] | none => [])
    .ok (args.take n ++ [va])
  else .error s!"preprocess: {name} needs more arguments than parameters (C17 6.10.3p4)"

/-- White space (`b`) before a text: the first token has it before it. If the
text is empty, it is left over, as the second component. -/
def before (b : Bool) : List Tok → List Tok × Bool
  | [] => ([], b)
  | t :: ts => ({ t with sp := t.sp || b } :: ts, false)

/-- The spelling of a token in the string that `#` makes (§6.10.3.2p2): `"` and
`\` are escaped in string literals and character constants. -/
def quoteTok (t : Tok) : List Char :=
  if t.kind = .stringLit ∨ t.kind = .charConst then
    t.s.toList.flatMap fun c => if c = '"' ∨ c = '\\' then ['\\', c] else [c]
  else t.s.toList

/-- The spelling of an argument in the string that `#` makes (§6.10.3.2p2): one
space where white space separated tokens. `sp` is whether that before the
first token counts. -/
def quoteToks : Bool → List Tok → List Char
  | _, [] => []
  | sp, t :: ts => (if sp && t.sp then [' '] else []) ++ quoteTok t ++ quoteToks true ts

/-- `#` applied to an argument (§6.10.3.2p2): a string literal of its
spelling. -/
def stringize (ts : List Tok) : Except String Tok :=
  let s := '"' :: quoteToks false ts ++ ['"']
  match classify s with
  | some .stringLit => .ok { kind := .stringLit, s := String.ofList s }
  | _ => .error s!"preprocess: # gives an invalid string literal {String.ofList s} \
      (undefined, C17 6.10.3.2p2)"

/-- Whether a spelling has a universal character name (§6.4.3). -/
def hasUcn : List Char → Bool
  | '\\' :: c :: r => c == 'u' || c == 'U' || hasUcn (c :: r)
  | _ :: r => hasUcn r
  | [] => false

/-- The token two tokens pasted by `##` form (§6.10.3.3p3), if one. A paste
that forms a universal character name is undefined (§5.1.1.2p1(4)). -/
def glue (a b : Tok) : Except String Tok :=
  let s := a.s.toList ++ b.s.toList
  if hasUcn s && !(hasUcn a.s.toList || hasUcn b.s.toList) then
    .error s!"preprocess: ## forms a universal character name (undefined, C17 5.1.1.2p1)"
  else if a.s ++ b.s = "__VA_ARGS__" then
    .error "preprocess: ## forms __VA_ARGS__ outside a variadic macro (C17 6.10.3p5)"
  else
  match classify s with
  | some k => .ok { a with kind := k, s := a.s ++ b.s, fixed := false }
  | none => .error s!"preprocess: ## of '{a.s}' and '{b.s}' is no token (undefined, C17 6.10.3.3p3)"

/-- An element of a replacement list during substitution: a token, a
placemarker (§6.10.3.3p2) with whether white space precedes it, or a `##`
operator. -/
inductive El where
  | tok (t : Tok)
  | pm (sp : Bool)
  | paste

/-- White space before the rest of a replacement list: the next element has
it before it, and the end of the list keeps it for what follows the macro.
White space around `##` separates nothing. -/
def El.before (b : Bool) : List El × Bool → List El × Bool
  | ([], e) => ([], e || b)
  | (.tok t :: r, e) => (.tok { t with sp := t.sp || b } :: r, e)
  | (.pm sp :: r, e) => (.pm (sp || b) :: r, e)
  | (.paste :: r, e) => (.paste :: r, e)

/-- The place of the parameter that a token names. -/
def paramIdx (ps : List String) (t : Tok) : Option Nat :=
  if t.kind = .ident then ps.idxOf? t.s else none

/-- What precedes a place of a replacement list: a `##`, or a `#` with white
space before it or not, or neither. -/
inductive Prev where
  | other
  | paste
  | hash (sp : Bool)

/-- Whether a list starts with `##`. -/
def nextPaste : List Tok → Bool
  | n :: _ => n.isHashHash
  | [] => false

/-- What stands for a parameter next to a `##` (§6.10.3.3p2): the tokens of the
argument, or a placemarker. `sp` is whether white space precedes the
parameter. -/
def operand (sp : Bool) : List Tok → List El
  | a :: as => .tok { a with sp } :: as.map El.tok
  | [] => [.pm sp]

/-- Substitute the arguments for the parameters of a replacement list
(§6.10.3.1, §6.10.3.2): `raw` are the arguments as written, `exp` fully
replaced, with whether white space is left at their ends. A parameter next
to `##` takes its raw argument, a placemarker if empty; after `#`, the
stringized raw argument. The second result is whether white space is left at
the end of the list.

The standard has no words for white space during replacement, but `#` makes
it visible (§6.10.3.2p2). It is treated as part of the text here: what
stands around a macro name, a parameter or a placemarker stays when they
are replaced by nothing. -/
def substitute (ps : List String) (fn : Bool) (raw : List (List Tok)) (exp : List (List Tok × Bool)) :
    List Tok → Prev → Except String (List El × Bool)
  | [], .hash _ => .error "preprocess: # is not followed by a parameter (C17 6.10.3.2p1)"
  | [], _ => .ok ([], false)
  | t :: rest, .hash sp =>
    match paramIdx ps t with
    | none => .error "preprocess: # is not followed by a parameter (C17 6.10.3.2p1)"
    | some i =>
      match stringize (raw.getD i []) with
      | .error e => .error e
      | .ok st => (substitute ps fn raw exp rest .other).map fun r => (.tok { st with sp } :: r.1, r.2)
  | t :: rest, prev =>
    if fn ∧ t.isHash then substitute ps fn raw exp rest (.hash t.sp)
    else if t.isHashHash then
      (substitute ps fn raw exp rest .paste).map fun r => (.paste :: r.1, r.2)
    else
      match paramIdx ps t with
      | none => (substitute ps fn raw exp rest .other).map fun r => (.tok t :: r.1, r.2)
      | some i =>
        (substitute ps fn raw exp rest .other).map fun r =>
          if prev matches .paste || nextPaste rest then (operand t.sp (raw.getD i []) ++ r.1, r.2)
          else
            let arg := exp.getD i ([], false)
            let r := El.before arg.2 r
            El.before t.sp (arg.1.map El.tok ++ r.1, r.2)

/-- The tokens of a list without its placemarkers (§6.10.3.3p3), and whether
white space is left at its end, with `e` for the end of the list. -/
def unplace (e : Bool) : List El → List Tok × Bool
  | [] => ([], e)
  | .tok t :: r => let (ts, e) := unplace e r; (t :: ts, e)
  | .pm sp :: r => let (ts, e) := unplace e r; let (ts, e') := before sp ts; (ts, e || e')
  | .paste :: r => unplace e r

/-- Perform the `##` operations, left to right, and remove the
placemarkers (§6.10.3.3p2–p4). `e` is whether white space is left at the
end of the list, as is the second result. -/
def pasteAll (e : Bool) : List El → List El → Except String (List Tok × Bool)
  | [], acc => .ok (unplace e acc.reverse)
  | .paste :: x :: rest, l :: acc =>
    match l, x with
    | .pm sp, .tok b => pasteAll e rest (.tok { b with sp } :: acc)
    | l, .pm _ => pasteAll e rest (l :: acc)
    | .tok a, .tok b => do let c ← glue a b; pasteAll e rest (.tok c :: acc)
    | _, _ => .error "preprocess: misplaced ##"
  | .paste :: _, _ => .error "preprocess: ## at the edge of a replacement list (C17 6.10.3.3p1)"
  | x :: rest, acc => pasteAll e rest (x :: acc)


/-- The parameters of a function-like macro that its replacement list uses
other than next to `#` and `##`: only for them are the macros in the argument
replaced (§6.10.3.1p1). -/
def plainParams (ps : List String) : List Tok → Prev → List String
  | [], _ => []
  | _ :: rest, .hash _ => plainParams ps rest .other
  | t :: rest, prev =>
    if t.isHash then plainParams ps rest (.hash t.sp)
    else if t.isHashHash then plainParams ps rest .paste
    else if (paramIdx ps t).isSome ∧ !(prev matches .paste || nextPaste rest) then
      t.s :: plainParams ps rest .other
    else plainParams ps rest .other

/-- White space (`b`) before a text: the next token has it before it. If there
is none, it is left over, as the second component. -/
def Elt.before (b : Bool) : List Elt → List Elt × Bool
  | [] => ([], b)
  | .tok t :: ts => (.tok { t with sp := t.sp || b } :: ts, false)
  | .stop m :: ts => let (ts, b) := Elt.before b ts; (.stop m :: ts, b)

/-- A text without the white space before its first token. -/
def Elt.strip : List Elt → List Elt
  | .tok t :: ts => .tok { t with sp := false } :: ts
  | .stop m :: ts => .stop m :: Elt.strip ts
  | [] => []

/-- The text after the next token, if that is a `(`, and how many ends of
replacements come before it (§6.10.3.4p1: the replacement is rescanned along
with all the tokens after it). -/
def Elt.paren : List Elt → Option (List Elt × Nat)
  | .stop _ :: ts => (Elt.paren ts).map fun (r, k) => (r, k + 1)
  | .tok t :: ts => if t.isPunct "(" then some (ts, 0) else none
  | [] => none

/-- The text in which the macro name `t`, with its arguments, is replaced by
`body`, which has white space left at its end if `b`: `rest` follows. The
other components are whether white space is left before the whole and after
it. -/
def resume (t : Tok) (body : List Tok) (b : Bool) (rest : List Elt) : List Elt × Bool × Bool :=
  match body with
  | [] => (.stop t.s :: rest, t.sp || b, false)
  | a :: as =>
    let (rest, b) := Elt.before b rest
    let body := { a with bol := a.bol || t.bol, line := t.line } :: as.map ({ · with line := t.line })
    (body.map .tok ++ .stop t.s :: rest, t.sp, b)

/-! ## Limits

What the preprocessor rejects though it has a meaning (`safecc.Front.PP.preprocess_complete`). §5.2.4.1p1 asks an
implementation for 15 nesting levels of `#include` and 63 of conditional inclusion. -/

/-- How deep `#include` may nest (§5.2.4.1p1 asks for 15). -/
def maxIncludes : Nat := 200

/-- How deep the groups that are processed may nest, those of all files together that are being
read (§5.2.4.1p1 asks for 63). -/
def maxGroups : Nat := 4000

/-- The steps of the preprocessor: one for each line and directive, and for a text whose macros are replaced one
for each token that is looked at. A text gets those that the lines before it left, but does not take them from the lines
behind it, so this bounds what each text costs and not all of them together. Macros can double a text again and
again: 25 of them reach the limit. What that costs is measured in docs/planning/14-preprocessor.md. -/
def maxSteps : Nat := 100000000

/-- The messages for the limits. -/
def includeLimit : String := s!"preprocess: #include is nested more than {maxIncludes} deep (C17 5.2.4.1p1)"

def groupLimit : String := s!"preprocess: #if is nested more than {maxGroups} deep (C17 5.2.4.1p1)"

def stepLimit : String := s!"preprocess: more than {maxSteps} steps (a limit of safecc)"

def limits : List String := [includeLimit, groupLimit, stepLimit]

mutual
/-- Macro-replace `ts` (§6.10.3.4), appending to `out`: each name of a macro
that is not being replaced is replaced, and the result rescanned with the
text that follows. `act` are the macros being replaced: those whose
replacements end in `ts`, in this order, and those around it. `w` is whether
white space is left from what was replaced since the last token put out, and
`e` whether some is left at the end of `ts`; the second result is whether
some is left at the end. -/
def expand (env : Env) : Nat → List String → List Elt → Bool → Bool → Array Tok →
    Except String (Array Tok × Bool)
  | 0, _, _, _, _, _ => .error stepLimit
  | _, _, [], w, e, out => .ok (out, w || e)
  | n + 1, act, .stop _ :: rest, w, e, out => expand env n act.tail rest w e out
  | n + 1, act, .tok t :: rest, w, e, out =>
    let put (t : Tok) := out.push { t with sp := t.sp || w }
    if t.kind ≠ .ident ∨ t.fixed then expand env n act rest false e (put t)
    else if t.s = "__LINE__" then
      expand env n act rest false e (put { t with kind := .ppNumber, s := toString (t.line + env.lineDelta) })
    else if t.s = "__FILE__" then
      expand env n act rest false e (put { t with kind := .stringLit, s := (strTok env.file).s })
    else
      match env.macros.lookup t.s with
      | none => expand env n act rest false e (put t)
      | some m =>
        if t.s ∈ act then expand env n act rest false e (put { t with fixed := true })
        else
        match m.params with
        | none => do
          let (els, b) ← substitute [] false [] [] m.body .other
          let (body, b) ← pasteAll b els []
          let (ts, w', e') := resume t body b rest
          expand env n (t.s :: act) ts (w || w') (e || e') out
        | some ps =>
          match Elt.paren rest with
          | some (rest', k) => do
            let (all, commas, after) ← collectArgs rest' 0 [] [] []
            let args ← matchArgs t.s ps m.variadic all commas
            let ps' := ps ++ (if m.variadic then ["__VA_ARGS__"] else [])
            let plain := plainParams ps' m.body .other
            -- the replacements that end before a place of the text are over there
            let act := act.drop k
            let exp ← expandArgs env n act (args.zip (ps'.map (· ∈ plain)))
            let act := act.drop (all.map Elt.stops).sum
            let (els, b) ← substitute ps' true (args.map Elt.toks) exp m.body .other
            let (body, b) ← pasteAll b els []
            let (ts, w', e') := resume t body b after
            expand env n (t.s :: act) ts (w || w') (e || e') out
          | none => expand env n act rest false e (put t)

/-- Fully replace each argument (§6.10.3.1p1), without the white space
before and after it. `act` are the macros being replaced at the first
argument. An argument that is not needed so (`false`) is left out: an error in
it is none. -/
def expandArgs (env : Env) :
    Nat → List String → List (List Elt × Bool) → Except String (List (List Tok × Bool))
  | 0, _, _ => .error stepLimit
  | _, _, [] => .ok []
  | n + 1, act, (a, needed) :: as => do
    let x ← if needed then expand env n act (Elt.strip a) false false #[] else pure (#[], false)
    let xs ← expandArgs env n (act.drop (Elt.stops a)) as
    pure ((x.1.toList, x.2) :: xs)
end

/-- `ts` with all macros replaced. -/
def expandAll (env : Env) (n : Nat) (ts : List Tok) : Except String (List Tok) := do
  let (out, _) ← expand env n [] (ts.map .tok) false false #[]
  pure out.toList

/-! ## Directives -/

/-- Tokens without white space before the first. -/
def noSpace : List Tok → List Tok
  | t :: ts => { t with sp := false } :: ts
  | [] => []

/-- One of the names follows each `#` (§6.10.3.2p1). -/
def hashesOk (ps : List String) : List Tok → Bool
  | [] => true
  | [h] => !h.isHash
  | h :: x :: r => (!h.isHash || (x.kind == .ident && ps.contains x.s)) && hashesOk ps (x :: r)

/-- Parse `#define` (§6.10.3p1–p7, §6.10.3.2p1, §6.10.3.3p1): the name and
the definition. The lines of its tokens are left out, so that two definitions are
identical (§6.10.3p1, p2) if they are equal. -/
def parseDefine : List Tok → Except String (String × Macro)
  | [] => .error "preprocess: #define without a name"
  | n :: rest => do
    if n.kind ≠ .ident then throw "preprocess: #define without a name (C17 6.10.3)"
    if n.s = "defined" ∨ n.s = "__VA_ARGS__" then
      throw s!"preprocess: #define {n.s} (C17 6.10.8p2, 6.10.3p5)"
    match rest with
    | lp :: r =>
      if lp.isPunct "(" ∧ !lp.sp then do
        -- a function-like macro: the parameters, then the replacement list
        let rec params : List Tok → List String → Except String (List String × Bool × List Tok)
          | [], _ => .error "preprocess: unterminated parameter list"
          | t :: ts, acc =>
            if t.isPunct ")" ∧ acc.isEmpty then .ok ([], false, ts)
            else if t.isPunct "..." then
              match ts with
              | c :: ts' => if c.isPunct ")" then .ok (acc.reverse, true, ts')
                  else .error "preprocess: ... must be the last parameter"
              | [] => .error "preprocess: unterminated parameter list"
            else if t.kind = .ident ∧ t.s ≠ "__VA_ARGS__" ∧ t.s ∉ acc then
              match ts with
              | c :: ts' =>
                if c.isPunct ")" then .ok ((t.s :: acc).reverse, false, ts')
                else if c.isPunct "," then params ts' (t.s :: acc)
                else .error "preprocess: bad parameter list"
              | [] => .error "preprocess: unterminated parameter list"
            else .error "preprocess: bad parameter list (C17 6.10.3p6)"
        let (ps, va, body) ← params r []
        let body := noSpace (body.map ({ · with line := 0 }))
        let ps' := ps ++ (if va then ["__VA_ARGS__"] else [])
        -- `#` is followed by a parameter
        if !hashesOk ps' body then throw "preprocess: # is not followed by a parameter (C17 6.10.3.2p1)"
        if (body.head?.any (·.isHashHash)) || (body.getLast?.any (·.isHashHash)) then
          throw "preprocess: ## at the edge of a replacement list (C17 6.10.3.3p1)"
        if !va ∧ body.any (·.isIdent "__VA_ARGS__") then
          throw "preprocess: __VA_ARGS__ outside a variadic macro (C17 6.10.3p5)"
        pure (n.s, { params := some ps, variadic := va, body })
      else do
        if !lp.sp then throw "preprocess: no white space after the macro name (C17 6.10.3p3)"
        let body := noSpace ((lp :: r).map ({ · with line := 0 }))
        if (body.head?.any (·.isHashHash)) || (body.getLast?.any (·.isHashHash)) then
          throw "preprocess: ## at the edge of a replacement list (C17 6.10.3.3p1)"
        if body.any (·.isIdent "__VA_ARGS__") then
          throw "preprocess: __VA_ARGS__ outside a variadic macro (C17 6.10.3p5)"
        pure (n.s, { params := none, variadic := false, body })
    | [] => pure (n.s, { params := none, variadic := false, body := [] })

/-- Replace `defined X` and `defined ( X )` by 1 or 0 (§6.10.1p1). -/
def replaceDefined (env : Env) : List Tok → Except String (List Tok)
  | [] => .ok []
  | t :: rest =>
    if t.isIdent "defined" then
      match rest with
      | a :: rest' =>
        if a.kind = .ident then do
          let r ← replaceDefined env rest'
          pure ({ t with kind := .ppNumber, s := if env.defined a.s then "1" else "0" } :: r)
        else if a.isPunct "(" then
          match rest' with
          | b :: c :: rest'' =>
            if b.kind = .ident ∧ c.isPunct ")" then do
              let r ← replaceDefined env rest''
              pure ({ t with kind := .ppNumber, s := if env.defined b.s then "1" else "0" } :: r)
            else .error "preprocess: bad defined (C17 6.10.1p1)"
          | _ => .error "preprocess: bad defined (C17 6.10.1p1)"
        else .error "preprocess: bad defined (C17 6.10.1p1)"
      | [] => .error "preprocess: bad defined (C17 6.10.1p1)"
    else do
      let r ← replaceDefined env rest
      pure (t :: r)

/-- The value of a controlling expression (§6.10.1p4): `defined`, then
macro replacement, for which there are `n` steps; `defined` must not result from it. -/
def condValue (dm : C.DataModel) (env : Env) (n : Nat) (ts : List Tok) : Except String Bool := do
  let ts ← replaceDefined env ts
  let ts ← expandAll env n ts
  if ts.any (·.isIdent "defined") then
    throw "preprocess: defined produced by macro replacement in #if (undefined, C17 6.10.1p4)"
  evalIf dm ts

/-! ## Files -/

/-- A computation that asks for files: it has a result or an error, or it needs the text
of a file, `none` if there is no such file, and goes on with that. -/
inductive Ask (α : Type) where
  | done (a : α)
  | fail (e : String)
  | need (path : String) (k : Option String → Ask α)

namespace Ask

variable {α β : Type}

def bind : Ask α → (α → Ask β) → Ask β
  | .done a, f => f a
  | .fail e, _ => .fail e
  | .need p k, f => .need p fun c => (k c).bind f

/-- The result, where the files are a function. -/
def ans (files : String → Option String) : Ask α → Except String α
  | .done a => .ok a
  | .fail e => .error e
  | .need p k => (k (files p)).ans files

/-- The result, where files are read. A file is read once: `known` are those read so far, so
that a path has one text throughout. -/
def go {m : Type → Type} [Monad m] (read : String → m (Option String)) :
    List (String × Option String) → Ask α → m (Except String α)
  | _, .done a => pure (.ok a)
  | _, .fail e => pure (.error e)
  | known, .need p k =>
    match known.lookup p with
    | some c => (k c).go read known
    | none => do
      let c ← read p
      (k c).go read ((p, c) :: known)

end Ask

/-- The directory of a path, with its `/`. -/
def dirOf (path : String) : String :=
  match (path.toList.reverse.dropWhile (· != '/')) with
  | [] => ""
  | r => String.ofList r.reverse

/-- The white space of a header name's delimiters and what lies between them is no matter of
phase 3 (§6.4.7), so it is read from the characters. Neither `//` nor `/*` occurs. -/
def noComment : List Char → Bool
  | '/' :: c :: r => c != '/' && c != '*' && noComment (c :: r)
  | _ :: r => noComment r
  | [] => true

/-- The characters of a header name (§6.4.7p1, p3). -/
def nameOk (angle : Bool) (h : List Char) : Bool :=
  !h.isEmpty && !h.contains '\n' && !h.contains '\'' && !h.contains '\\' && !h.contains '"' &&
    !(angle && h.contains '>') && noComment h

/-- A header name (§6.10.2p2, p3) with white space behind it: whether it is in `<` and `>`, and
the name. An error if there are characters between the delimiters for which the behaviour is
undefined, whatever is behind them (§6.4.7p3); else nothing if the characters have not this form. -/
def headerName (cs : List Char) : Except String (Option (Bool × String)) :=
  let find (angle : Bool) (r : List Char) : Except String (Option (Bool × String)) :=
    let close := if angle then '>' else '"'
    let h := r.takeWhile (· != close)
    match r.drop h.length with
    | c :: a =>
      if c = close then
        if nameOk angle h then
          match lex a with
          | .error _ => .ok none
          | .ok is => .ok (if is.all Item.isWs then some (angle, String.ofList h) else none)
        else .error "preprocess: a header name is empty or has ', \\, \", // or /* in it (undefined, C17 6.4.7p3)"
      else .ok none
    | [] => .ok none
  match cs with
  | '<' :: r => find true r
  | '"' :: r => find false r
  | _ => .ok none

/-- The spelling of tokens, with a space where white space is. -/
def spellToks : List Tok → List Char
  | [] => []
  | t :: ts => (if t.sp then [' '] else []) ++ t.s.toList ++ spellToks ts

/-- The items of a line behind its `#`. -/
def Line.afterHash (l : Line) : List Item := (l.items.dropWhile Item.isWs).drop 1

/-- The characters of a line behind the name of the directive. -/
def Line.afterName (l : Line) : List Char :=
  (((l.afterHash.dropWhile Item.isWs).drop 1).dropWhile Item.isWs).flatMap Item.spelling

/-- The name in an `#include` line (§6.10.2p2 to p4): as it stands there, or else after macro
replacement of the tokens `args`, in `n` steps, which are then spelled with a space for white space. -/
def includeName (env : Env) (n : Nat) (l : Line) (args : List Tok) : Except String (Bool × String) :=
  match headerName l.afterName with
  | .error e => .error e
  | .ok (some r) => .ok r
  | .ok none =>
    match expandAll env n args with
    | .error e => .error e
    | .ok ts =>
      match headerName (spellToks (noSpace ts)) with
      | .error e => .error e
      | .ok (some r) => .ok r
      | .ok none => .error "preprocess: #include without a header name (C17 6.10.2)"

/-- The predefined macros of §6.10.8 for target `t`. Beside those of the standard, they are names that
programs test which are written for gcc and clang, with the values that gcc gives them for the same
data model: the names are reserved (§7.1.3p1). -/
def predefined (t : Target) : List (String × Macro) :=
  let obj (s : String) (k : Kind) : Macro := { params := none, variadic := false, body := [{ kind := k, s }] }
  [("__STDC__", obj "1" .ppNumber), ("__STDC_HOSTED__", obj "0" .ppNumber),
   ("__STDC_VERSION__", obj "201710L" .ppNumber),
   ("__DATE__", obj "\"Jan  1 1970\"" .stringLit), ("__TIME__", obj "\"00:00:00\"" .stringLit),
   ("__STDC_UTF_16__", obj "1" .ppNumber), ("__STDC_UTF_32__", obj "1" .ppNumber),
   ("__STDC_NO_ATOMICS__", obj "1" .ppNumber), ("__STDC_NO_COMPLEX__", obj "1" .ppNumber),
   ("__STDC_NO_THREADS__", obj "1" .ppNumber), ("__STDC_NO_VLA__", obj "1" .ppNumber),
   ("__riscv", obj "1" .ppNumber), ("__riscv_xlen", obj (toString t.xlen) .ppNumber),
   ("__safecc__", obj "1" .ppNumber),
   ("__CHAR_BIT__", obj "8" .ppNumber),
   ("__SIZEOF_SHORT__", obj (toString (t.dataModel.sizeOf .short)) .ppNumber),
   ("__SIZEOF_INT__", obj (toString (t.dataModel.sizeOf .int)) .ppNumber),
   ("__SIZEOF_LONG__", obj (toString (t.dataModel.sizeOf .long)) .ppNumber),
   ("__SIZEOF_LONG_LONG__", obj (toString (t.dataModel.sizeOf .llong)) .ppNumber),
   ("__SIZEOF_POINTER__", obj (toString t.dataModel.sizeofPointer) .ppNumber),
   ("__ORDER_LITTLE_ENDIAN__", obj "1234" .ppNumber), ("__ORDER_BIG_ENDIAN__", obj "4321" .ppNumber),
   ("__BYTE_ORDER__", obj "1234" .ppNumber)] ++
  if t.dataModel.sizeOf .long = 8 then [("_LP64", obj "1" .ppNumber), ("__LP64__", obj "1" .ppNumber)] else []

/-- The names a program must not define or undefine (§6.10.8p2): `defined`
and those of §6.10.8.1 to §6.10.8.3, also the ones that safecc does not
define. -/
def reserved : List String :=
  ["defined", "__LINE__", "__FILE__", "__DATE__", "__TIME__", "__STDC__", "__STDC_HOSTED__",
   "__STDC_VERSION__", "__STDC_ISO_10646__", "__STDC_MB_MIGHT_NEQ_WC__", "__STDC_UTF_16__",
   "__STDC_UTF_32__", "__STDC_ANALYZABLE__", "__STDC_IEC_559__", "__STDC_IEC_559_COMPLEX__",
   "__STDC_LIB_EXT1__", "__STDC_NO_ATOMICS__", "__STDC_NO_COMPLEX__", "__STDC_NO_THREADS__",
   "__STDC_NO_VLA__"]

/-- What `#line` gives after macro replacement (§6.10.4p3, p4): the line
number, whose digits are decimal also after a `0`, from 1 to 2147483647, and
the presumed file name, if there is one: the characters of the string
literal, its escape sequences decoded. -/
def lineArgs (ts : List Tok) : Except String (Nat × Option String) := do
  let bad {α : Type} : Except String α := throw "preprocess: bad #line (C17 6.10.4)"
  match ts with
  | num :: rest =>
    let some n := digitsVal 10 num.s.toList | bad
    if n = 0 ∨ n > 2147483647 then
      throw s!"preprocess: line number {num.s} is out of range (undefined, C17 6.10.4p3)"
    match rest with
    | [] => pure (n, none)
    | [f] =>
      if f.kind = .stringLit then
        let (pre, cs) ← stringUnits f.s.toList
        if pre = "" then pure (n, some (String.ofList (cs.map fun c => Char.ofNat c.2)))
        else bad
      else bad
    | _ => bad
  | [] => bad

/-! ### Pragmas -/

/-- Whether a pragma has a form that it may have: after `STDC` one of three (§6.10.6p2). -/
def pragmaOk : List (Kind × String) → Bool
  | (.ident, "STDC") :: r =>
    match r with
    | [(.ident, a), (.ident, b)] =>
      ["FP_CONTRACT", "FENV_ACCESS", "CX_LIMITED_RANGE"].contains a && ["ON", "OFF", "DEFAULT"].contains b
    | _ => false
  | _ => true

/-- The characters of a string literal between its quotes, with `"` and `\` for `\"` and `\\`
(§6.10.9p1). -/
def unquote : List Char → List Char
  | '\\' :: '"' :: r => '"' :: unquote r
  | '\\' :: '\\' :: r => '\\' :: unquote r
  | c :: r => c :: unquote r
  | [] => []

/-- What a `_Pragma` operator with the string literal `s` says (§6.10.9p1). -/
def destringize (s : List Char) : List Char := unquote (((s.dropWhile (· ≠ '"')).drop 1).dropLast)

/-- The classes and spellings of the tokens of some items. -/
def itemToks (is : List Item) : List (Kind × String) :=
  is.filterMap fun | .tok k s => some (k, String.ofList s) | _ => none

/-- The `_Pragma` operator (§6.10.9): the four tokens `_Pragma ( string-literal )` in text after
macro replacement stand for a `#pragma` directive with the content of the string literal, and are
removed. Every pragma is ignored (§6.10.6p1 leaves all but the `STDC` ones to the implementation,
and those ask for what is the case here: no contraction, no access to the floating-point
environment), so nothing is put in their place. The other tokens go to `out`. -/
def dropPragmas : List Tok → Array Tok → Except String (Array Tok)
  | [], out => .ok out
  | t :: rest, out =>
    if t.isIdent "_Pragma" then
      match rest with
      | l :: s :: r :: rest' =>
        if l.isPunct "(" ∧ s.kind = .stringLit ∧ r.isPunct ")" then
          match lex (destringize s.s.toList) with
          | .ok is =>
            if is.any Item.isLone then .error loneMsg
            else if (itemToks is).contains (.ident, "__VA_ARGS__") then
              .error "preprocess: __VA_ARGS__ outside a variadic macro (C17 6.10.3p5)"
            else if pragmaOk (itemToks is) then dropPragmas rest' out
            else .error "preprocess: _Pragma with STDC in no form of C17 6.10.6p2"
          | .error e => .error e
        else .error "preprocess: _Pragma is not followed by ( string-literal ) (C17 6.10.9)"
      | _ => .error "preprocess: _Pragma is not followed by ( string-literal ) (C17 6.10.9)"
    else dropPragmas rest (out.push t)

/-! ### Lines -/

/-- What a line is (§6.10p1 to p3): a text line, `#` alone, a directive with its name and the
tokens behind it, or `#` with something that is no name. -/
inductive Line.Kind where
  | text
  | null
  | named (n : String) (args : List Tok)
  | other

def Line.kind (l : Line) : Line.Kind :=
  match l.toks with
  | h :: r =>
    if h.isHash then
      match r with
      | [] => .null
      | d :: a => if d.kind = .ident then .named d.s (noSpace a) else .other
    else .text
  | [] => .text

/-- §6.10p5: between the tokens of a directive there is no white space but spaces and
horizontal tabs. -/
def Line.spaceOk (l : Line) : Bool :=
  l.afterHash.all fun i => i != .ws ['\x0b'] && i != .ws ['\x0c']

/-- A line that is processed has no `'` or `"` without its partner (§6.4p3). -/
def Line.noLone (l : Line) : Bool := l.items.all fun i => !i.isLone

/-- What a directive that is processed has to be: `n` is its name. -/
def Line.proper (l : Line) (n : String) : Except String Unit :=
  if !l.noLone then .error loneMsg
  else if !l.spaceOk then .error s!"preprocess: #{n}: a vertical tab or form feed (C17 6.10p5)"
  else .ok ()

/-- The directives that make if-sections. -/
inductive CondDir where
  | opens
  | elif
  | else
  | endif

def Line.cond (l : Line) : Option CondDir :=
  match l.kind with
  | .named n _ =>
    if n = "if" ∨ n = "ifdef" ∨ n = "ifndef" then some .opens
    else if n = "elif" then some .elif
    else if n = "else" then some .else
    else if n = "endif" then some .endif
    else none
  | _ => none

/-- `#else` and `#endif` have nothing behind them (§6.10p1). -/
def Line.bare (l : Line) : Except String Unit :=
  match l.kind with
  | .named n [] => l.proper n
  | .named n _ => .error s!"preprocess: extra tokens after #{n} (C17 6.10p1)"
  | _ => .error "preprocess: a directive is missing"

/-- `#elif` or `#else` behind `#else`. -/
def afterElse {α : Type} (n : String) : Except String α :=
  .error s!"preprocess: #{n} after #else (C17 6.10p1)"

/-- Skip a group (§6.10.1p6): the lines from the `#elif`, `#else` or `#endif` on that ends it,
or none if there is none. Only the names of the directives are looked at. `open_` has for each
if-section inside that is open whether its `#else` was seen. -/
def skipGroup : List Bool → List Line → Except String (List Line)
  | _, [] => .ok []
  | open_, l :: ls =>
    match l.cond with
    | none => skipGroup open_ ls
    | some .opens => skipGroup (false :: open_) ls
    | some .elif =>
      match open_ with
      | [] => .ok (l :: ls)
      | seen :: _ => if seen then afterElse "elif" else skipGroup open_ ls
    | some .else =>
      match open_ with
      | [] => .ok (l :: ls)
      | seen :: r => if seen then afterElse "else" else skipGroup (true :: r) ls
    | some .endif =>
      match open_ with
      | [] => .ok (l :: ls)
      | _ :: r => skipGroup r ls

/-- An `#if` without its `#endif`. -/
def unterminated {α : Type} : Except String α :=
  .error "preprocess: a file ends in an #if without its #endif (C17 6.10p1)"

/-- Skip the rest of an if-section behind the group that was processed: the lines behind its
`#endif`. `seen` is whether its `#else` was seen, `open_` as for `skipGroup`. The condition of an
`#elif` is not looked at (§6.10.1p6). -/
def skipRest : Bool → List Bool → List Line → Except String (List Line)
  | _, _, [] => unterminated
  | seen, open_, l :: ls =>
    match l.cond with
    | none => skipRest seen open_ ls
    | some .opens => skipRest seen (false :: open_) ls
    | some .elif =>
      match open_ with
      | [] => if seen then afterElse "elif" else skipRest seen [] ls
      | s :: _ => if s then afterElse "elif" else skipRest seen open_ ls
    | some .else =>
      match open_ with
      | [] =>
        if seen then afterElse "else"
        else match l.bare with
          | .ok () => skipRest true [] ls
          | .error e => .error e
      | s :: r => if s then afterElse "else" else skipRest seen (true :: r) ls
    | some .endif =>
      match open_ with
      | [] => match l.bare with
        | .ok () => .ok ls
        | .error e => .error e
      | _ :: r => skipRest seen r ls

/-! ### Directives -/

/-- The state of phase 4. -/
structure St where
  env : Env
  /-- The path of the file being read. (`Env.file` is its presumed name.) -/
  path : String

/-- A line in a group that is processed: white space (§6.10p5), and `__VA_ARGS__` (§6.10.3p5), which can
stand in no directive but `#define`. In a group that is skipped nobody asks: "directives are processed
only to determine the name that identifies the directive" (§6.10.1p6). -/
def Line.check (l : Line) (n : String) (args : List Tok) : Except String Unit :=
  match l.proper n with
  | .error e => .error e
  | .ok () =>
    if args.any (·.isIdent "__VA_ARGS__") then
      .error "preprocess: __VA_ARGS__ outside a variadic macro (C17 6.10.3p5)"
    else .ok ()

/-- The condition of an `#if`, `#ifdef` or `#ifndef` line (§6.10.1p3 to p5). -/
def Line.holds (dm : C.DataModel) (env : Env) (steps : Nat) (l : Line) : Except String Bool :=
  match l.kind with
  | .named n args =>
    match l.check n args with
    | .error e => .error e
    | .ok () =>
      if n = "if" then condValue dm env steps args
      else match args with
        | [a] =>
          if a.kind = .ident then .ok (env.defined a.s == (n == "ifdef"))
          else .error s!"preprocess: #{n} needs an identifier (C17 6.10.1)"
        | _ => .error s!"preprocess: #{n} needs one identifier (C17 6.10.1)"
  | _ => .error "preprocess: a directive is missing"

/-- Execute a directive that changes the state and gives no tokens (§6.10.3, §6.10.3.5, §6.10.4 to
§6.10.7). -/
def control (st : St) (steps : Nat) (l : Line) : Except String St :=
  match l.kind with
  | .null => (l.proper "").map fun _ => st
  | .named "pragma" args =>
    match l.check "pragma" args with
    | .error e => .error e
    | .ok () =>
      if pragmaOk (args.map fun t => (t.kind, t.s)) then .ok st
      else .error "preprocess: #pragma STDC in no form of C17 6.10.6p2"
  | .named "define" args =>
    match l.proper "define" with
    | .error e => .error e
    | .ok () =>
    match parseDefine args with
    | .error e => .error e
    | .ok (nm, mac) =>
      if nm ∈ reserved then .error s!"preprocess: #define {nm} (C17 6.10.8p2)"
      else match st.env.macros.lookup nm with
      | some old =>
        if old = mac then .ok st else .error s!"preprocess: {nm} redefined differently (C17 6.10.3p2)"
      | none => .ok { st with env := { st.env with macros := (nm, mac) :: st.env.macros } }
  | .named "undef" args =>
    match l.check "undef" args with
    | .error e => .error e
    | .ok () =>
      match args with
      | [a] =>
        if a.kind ≠ .ident then .error "preprocess: #undef needs an identifier (C17 6.10.3.5)"
        else if a.s ∈ reserved then .error s!"preprocess: #undef {a.s} (C17 6.10.8p2)"
        else .ok { st with env := { st.env with macros := st.env.macros.filter (·.1 != a.s) } }
      | _ => .error "preprocess: #undef needs one identifier (C17 6.10.3.5)"
  | .named "line" args =>
    match l.check "line" args with
    | .error e => .error e
    | .ok () =>
      match expandAll st.env steps args with
      | .error e => .error e
      | .ok ts =>
        match lineArgs ts with
        | .error e => .error e
        | .ok (n, file) =>
          .ok { st with env := { st.env with lineDelta := (n : Int) - l.next, file := file.getD st.env.file } }
  | .named "error" args =>
    .error s!"#error {String.intercalate " " (args.map (·.s))} (C17 6.10.5)"
  | .named n _ => .error s!"preprocess: unknown directive #{n} (undefined, C17 6.10p9)"
  | _ => .error "preprocess: # is not followed by the name of a directive (undefined, C17 6.10p9)"

/-- Replace the macros in the text lines read last (`pend`; §6.10.3.4: a macro's arguments may span
lines, so lines are replaced together, up to the next directive), and put the tokens to `out`. -/
def flush (st : St) (n : Nat) (pend out : Array Tok) : Except String (Array Tok) :=
  if pend.isEmpty then .ok out
  else match expandAll st.env n pend.toList with
    | .error e => .error e
    | .ok ts => dropPragmas ts out

/-- What a group gives: the state and the tokens behind it, and the lines that are left: from the
`#elif`, `#else` or `#endif` on that ends it, or none at the end of the file. -/
structure Result where
  st : St
  out : Array Tok
  rest : List Line

/-- Behind the group of an if-section that was processed: skip the others. `seen` is whether it was
that of the `#else`. -/
def Result.skip (seen : Bool) (r : Result) : Ask Result :=
  match skipRest seen [] r.rest with
  | .error e => .fail e
  | .ok rest => .done { r with rest }

/-- The end of an included file: go on in the state `st` of the file that includes it, but for the
macros. -/
def Result.back (st : St) (r : Result) : St :=
  { r.st with env := { r.st.env with file := st.env.file, lineDelta := st.env.lineDelta }, path := st.path }

/-- At the end of a file every if-section is complete (§6.10p1). -/
def Result.atEnd (r : Result) : Ask Result :=
  match r.rest with
  | [] => .done r
  | _ => .fail "preprocess: #elif, #else or #endif without its #if (C17 6.10p1)"

/-- What a header or file with the name `name` is, for `#include` (§6.10.2p2, p3): its path and its
text. A name in quotes is searched for next to the file that has the directive, and `c` is what is
there. -/
def found (t : Target) (st : St) (angle : Bool) (name : String) (c : Option String) :
    Except String (String × String) :=
  match (if angle then none else c), builtinHeader t name with
  | some src, _ => .ok (dirOf st.path ++ name, src)
  | none, some src => .ok ("<" ++ name ++ ">", src)
  | none, none => .error s!"preprocess: cannot find header {name} (C17 6.10.2p1)"

mutual
/-- Process the lines of a group (§6.10). `pend` are the tokens of the text lines read last, and
`out` those of the file and of the group so far. `di` and `dc` are how deep this is in included
files and in groups. -/
def exec (t : Target) : Nat → Nat → Nat → List Line → St → Array Tok → Array Tok → Ask Result
  | 0, _, _, _, _, _, _ => .fail stepLimit
  | n + 1, di, dc, lines, st, pend, out =>
    match lines with
    | [] =>
      match flush st n pend out with
      | .error e => .fail e
      | .ok out => .done { st, out, rest := [] }
    | l :: ls =>
      match l.kind with
      | .text =>
        if !l.noLone then .fail loneMsg
        else if l.toks.any (·.isIdent "__VA_ARGS__") then
          .fail "preprocess: __VA_ARGS__ outside a variadic macro (C17 6.10.3p5)"
        else exec t n di dc ls st (pend ++ l.toks.toArray) out
      | .named "include" args =>
        match flush st n pend out, l.check "include" args, includeName st.env n l args with
        | .error e, _, _ | _, .error e, _ | _, _, .error e => .fail e
        | .ok out, .ok (), .ok (angle, name) =>
          if angle then
            match include_ t n di dc st angle name none out with
            | .done r => exec t n di dc ls (r.back st) #[] r.out
            | .fail e => .fail e
            | .need p k => .need p fun c => (k c).bind fun r => exec t n di dc ls (r.back st) #[] r.out
          else .need (dirOf st.path ++ name) fun c =>
            (include_ t n di dc st angle name c out).bind fun r => exec t n di dc ls (r.back st) #[] r.out
      | _ =>
        match flush st n pend out with
        | .error e => .fail e
        | .ok out =>
          match l.cond with
          | none =>
            match control st n l with
            | .error e => .fail e
            | .ok st => exec t n di dc ls st #[] out
          | some .opens =>
            match l.holds t.dataModel st.env n with
            | .error e => .fail e
            | .ok b =>
              match section_ t n di dc (if b then .inl ls else .inr ls) st out with
              | .done r => exec t n di dc r.rest r.st #[] r.out
              | .fail e => .fail e
              | .need p k => .need p fun c => (k c).bind fun r => exec t n di dc r.rest r.st #[] r.out
          | some _ => .done { st, out, rest := l :: ls }

/-- Process the file or header `name` for a line in the state `st`; `c` is the text of the file. -/
def include_ (t : Target) : Nat → Nat → Nat → St → Bool → String → Option String → Array Tok → Ask Result
  | 0, _, _, _, _, _, _, _ => .fail stepLimit
  | n + 1, di, dc, st, angle, name, c, out =>
    if di ≥ maxIncludes then
      .fail includeLimit
    else match found t st angle name c with
    | .error e => .fail e
    | .ok (path, src) =>
      match fileLines src with
      | .error e => .fail e
      | .ok lines =>
        (exec t n (di + 1) dc lines { env := { st.env with file := path, lineDelta := 0 }, path } #[] out).bind
          Result.atEnd

/-- Process an if-section behind a line whose condition is known: it holds, and the lines behind it
are its group (`inl`), or it does not, and that group is skipped (`inr`). The lines of the result are
those behind the `#endif`. -/
def section_ (t : Target) : Nat → Nat → Nat → List Line ⊕ List Line → St → Array Tok → Ask Result
  | 0, _, _, _, _, _ => .fail stepLimit
  | n + 1, di, dc, .inl ls, st, out =>
    if dc ≥ maxGroups then .fail groupLimit
    else (exec t n di (dc + 1) ls st #[] out).bind (Result.skip false)
  | n + 1, di, dc, .inr ls, st, out =>
    match skipGroup [] ls with
    | .error e => .fail e
    | .ok [] => match (unterminated : Except String Unit) with | .error e => .fail e | .ok () => .fail ""
    | .ok (l :: ls) =>
      match l.kind with
      | .named "elif" args =>
        match l.check "elif" args with
        | .error e => .fail e
        | .ok () =>
          match condValue t.dataModel st.env n args with
          | .error e => .fail e
          | .ok b => section_ t n di dc (if b then .inl ls else .inr ls) st out
      | .named "else" _ =>
        match l.bare with
        | .error e => .fail e
        | .ok () =>
          if dc ≥ maxGroups then .fail groupLimit
          else (exec t n di (dc + 1) ls st #[] out).bind (Result.skip true)
      | _ =>
        match l.bare with
        | .error e => .fail e
        | .ok () => .done { st, out, rest := ls }
end

/-- Preprocess the file `path` with the text `src` for the target `t`: the preprocessing tokens of the
translation unit (§5.1.1.2p1(4)). It asks for the files that `#include` names. -/
def preprocessAsk (t : Target) (path src : String) : Ask (Array Tok) :=
  match fileLines src with
  | .error e => .fail e
  | .ok lines =>
    ((exec t maxSteps 0 0 lines { env := { macros := predefined t, file := path, lineDelta := 0 }, path } #[] #[]).bind
      Result.atEnd).bind fun r => .done r.out

/-- The same, reading included files with `read`. -/
def preprocess {m : Type → Type} [Monad m] (t : Target) (read : String → m (Option String))
    (path src : String) : m (Except String (Array Tok)) :=
  (preprocessAsk t path src).go read []

/-- Whether two adjacent tokens could read as other tokens without a space
between them: only after a punctuator, an identifier or a pp-number. -/
def mayMerge (p t : Tok) : Bool :=
  match p.kind, t.kind with
  | .punct, .punct => true
  | .punct, .ppNumber => true
  | .ident, _ | .ppNumber, _ => t.kind != .punct || t.s.startsWith "." || t.s.startsWith "+" ||
      t.s.startsWith "-"
  | .other, _ => true
  | _, _ => false

/-- The text of preprocessed tokens: a new-line before each token that
started a source line, a space where white space was, and a space where
two tokens would otherwise read as one. -/
def render (ts : Array Tok) : String :=
  let (s, _) := ts.foldl (init := ("", (none : Option Tok))) fun (acc, prev) t =>
    let sep :=
      match prev with
      | none => ""
      | some p =>
        if t.bol then "\n"
        else if t.sp then " "
        else if !mayMerge p t then ""
        -- three periods would be one token, though two are not
        else if p.s = "." ∧ t.s = "." then " "
        else match lex (p.s ++ t.s).toList with
          | .ok [.tok _ _, .tok _ _] => ""
          | _ => " "
    (acc ++ sep ++ t.s, some t)
  s ++ "\n"

end safecc.Front
