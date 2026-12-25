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
  what safecc lacks, `__riscv` and `__riscv_xlen`, and `__safecc__`.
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

/-- A logical source line: its tokens, its items (for header names), its
physical line number, and that of the line after it, which is further on
where a line splice or a comment joins several lines. -/
structure Line where
  toks : List Tok
  items : List Item
  line : Nat
  next : Nat

/-- The positions in the text after line splicing at which a backslash and
a new-line were removed (§5.1.1.2p1(2)). -/
def spliceSites : List Char → Nat → List Nat
  | [], _ => []
  | '\\' :: '\n' :: r, i => i :: spliceSites r i
  | _ :: r, i => spliceSites r (i + 1)

/-- The number of new-lines in a text. -/
def countNl (s : List Char) : Nat := s.count '\n'

/-- Group the items of phase 3 into lines. `sites` are the splice
positions, `pos` the position of the next item, `nl` the new-lines
before it. -/
def toLines (sites : List Nat) : List Item → Nat → Nat → List Tok → List Item → Bool →
    Nat → List Line
  | [], _, _, toks, items, _, ln =>
    if toks.isEmpty then []
    else [{ toks := toks.reverse, items := items.reverse, line := ln, next := ln + 1 }]
  | it :: rest, pos, nl, toks, items, ws, ln =>
    let phys := 1 + nl + (sites.filter (· ≤ pos)).length
    let len := it.spelling.length
    match it with
    | .nl =>
      { toks := toks.reverse, items := items.reverse, line := ln, next := phys + 1 } ::
        toLines sites rest (pos + 1) (nl + 1) [] [] true (phys + 1)
    | .ws s => toLines sites rest (pos + len) (nl + countNl s) toks (it :: items) true ln
    | .tok k s =>
      let t : Tok := { kind := k, s := String.ofList s, sp := ws, bol := toks.isEmpty, line := phys }
      toLines sites rest (pos + len) nl (t :: toks) (it :: items) false
        (if toks.isEmpty then phys else ln)

/-- Phases 1 to 3 of a file, as lines. -/
def fileLines (src : String) : Except String (List Line) := do
  let cs ← phases12 src.toList
  let items ← lex cs
  let sites := spliceSites (trigraphs src.toList) 0
  pure (toLines sites items 0 0 [] [] true 1)

/-! ## Macros -/

/-- A macro definition (§6.10.3): its parameters if function-like, whether
it takes `...`, and its replacement list. -/
structure Macro where
  params : Option (List String)
  variadic : Bool
  body : List Tok
  deriving BEq

/-- Two definitions are the same (§6.10.3p2): the same parameters and the
same replacement list, with white space in the same places. -/
def Macro.same (a b : Macro) : Bool :=
  a.params == b.params && a.variadic == b.variadic && a.body.length == b.body.length &&
    (a.body.zip b.body).zipIdx.all fun ((x, y), i) =>
      x.kind == y.kind && x.s == y.s && (i == 0 || x.sp == y.sp)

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

/-- The tokens of a number. -/
def numTok (n : Int) : Tok := { kind := .ppNumber, s := toString n }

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
  | 0, _, _, _, _, _ => .error "preprocess: macro replacement too deep"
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
  | 0, _, _ => .error "preprocess: macro replacement too deep"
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

/-- Parse `#define` (§6.10.3p1–p7, §6.10.3.2p1, §6.10.3.3p1): the name and
the definition. -/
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
        let body := match body with | b :: bs => { b with sp := false } :: bs | [] => []
        let ps' := ps ++ (if va then ["__VA_ARGS__"] else [])
        -- `#` is followed by a parameter
        let hashOk := (body.zip (body.drop 1 ++ [default])).all fun (a, b) =>
          !a.isHash || (b.kind == .ident && b.s ∈ ps')
        if !hashOk then throw "preprocess: # is not followed by a parameter (C17 6.10.3.2p1)"
        if (body.head?.any (·.isHashHash)) || (body.getLast?.any (·.isHashHash)) then
          throw "preprocess: ## at the edge of a replacement list (C17 6.10.3.3p1)"
        if !va ∧ body.any (·.isIdent "__VA_ARGS__") then
          throw "preprocess: __VA_ARGS__ outside a variadic macro (C17 6.10.3p5)"
        pure (n.s, { params := some ps, variadic := va, body })
      else do
        if !lp.sp then throw "preprocess: no white space after the macro name (C17 6.10.3p3)"
        let body := { lp with sp := false } :: r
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
          pure ({ numTok (if env.defined a.s then 1 else 0) with sp := t.sp } :: r)
        else if a.isPunct "(" then
          match rest' with
          | b :: c :: rest'' =>
            if b.kind = .ident ∧ c.isPunct ")" then do
              let r ← replaceDefined env rest''
              pure ({ numTok (if env.defined b.s then 1 else 0) with sp := t.sp } :: r)
            else .error "preprocess: bad defined (C17 6.10.1p1)"
          | _ => .error "preprocess: bad defined (C17 6.10.1p1)"
        else .error "preprocess: bad defined (C17 6.10.1p1)"
      | [] => .error "preprocess: bad defined (C17 6.10.1p1)"
    else do
      let r ← replaceDefined env rest
      pure (t :: r)

/-- The fuel of macro replacement for `n` tokens. -/
def fuelFor (n : Nat) : Nat := 1000000 + 64 * n

/-- The value of a controlling expression (§6.10.1p4): `defined`, then
macro replacement; `defined` must not result from it. -/
def condValue (env : Env) (ts : List Tok) : Except String Bool := do
  let ts ← replaceDefined env ts
  let ts ← expandAll env (fuelFor ts.length) ts
  if ts.any (·.isIdent "defined") then
    throw "preprocess: defined produced by macro replacement in #if (undefined, C17 6.10.1p4)"
  evalIf ts

/-- A group of an if-section (§6.10.1): whether its lines are processed,
whether a group of the section was already taken (or none can be),
and whether `#else` was seen. -/
structure Cond where
  on : Bool
  done : Bool
  seenElse : Bool

/-- The value of `#ifdef X` or `#ifndef X` (§6.10.1p5). -/
def ifdefValue (env : Env) (name : String) : List Tok → Except String Bool
  | [a] =>
    if a.kind = .ident then .ok (env.defined a.s == (name == "ifdef"))
    else .error s!"preprocess: #{name} needs an identifier (C17 6.10.1)"
  | _ => .error s!"preprocess: #{name} needs one identifier (C17 6.10.1)"

/-- The state of phase 4. -/
structure St where
  env : Env
  /-- The path of the file being read. (`Env.file` is its presumed name.) -/
  path : String
  conds : List Cond := []
  pending : Array Tok := #[]
  out : Array Tok := #[]
  depth : Nat := 0

/-- The work list: lines of a file, and the ends of included files (to
restore the file and its presumed name, and check the conditionals). -/
inductive Work where
  | line (l : Line)
  | leave (path file : String) (delta : Int) (conds : Nat) (depth : Nat)

/-- The `_Pragma` operator (§6.10.9): the four tokens
`_Pragma ( string-literal )` in text after macro replacement stand for a
`#pragma` directive with the content of the string literal, and are
removed. Every pragma is ignored (§6.10.6p1 leaves all but the `STDC`
ones to the implementation, and those ask for what is the case here: no
contraction, no access to the floating-point environment), so nothing is
put in their place. -/
def dropPragmas (ts : Array Tok) : Except String (Array Tok) := do
  let bad : Except String (Array Tok × Nat) :=
    throw "preprocess: _Pragma is not followed by ( string-literal ) (C17 6.10.9)"
  -- how many tokens of the operator have been seen
  let (out, seen) ← ts.foldlM (init := ((#[] : Array Tok), 0)) fun (out, seen) t =>
    match seen with
    | 0 => if t.kind = .ident ∧ t.s = "_Pragma" then pure (out, 1) else pure (out.push t, 0)
    | 1 => if t.kind = .punct ∧ t.s = "(" then pure (out, 2) else bad
    | 2 => if t.kind = .stringLit then pure (out, 3) else bad
    | _ => if t.kind = .punct ∧ t.s = ")" then pure (out, 0) else bad
  if seen != 0 then
    throw "preprocess: _Pragma is not followed by ( string-literal ) (C17 6.10.9)"
  return out

/-- Replace the pending text lines' macros (§6.10.3.4: a macro's
arguments may span lines, so lines are replaced together, up to the next
directive). -/
def St.flush (st : St) : Except String St := do
  if st.pending.isEmpty then pure st
  else
    let out ← expandAll st.env (fuelFor st.pending.size) st.pending.toList
    pure { st with pending := #[], out := st.out ++ (← dropPragmas out.toArray) }

/-- Whether the lines are being processed: every group around them is. -/
def St.active (st : St) : Bool := st.conds.all (·.on)

/-- The directory of a path, with its `/`. -/
def dirOf (path : String) : String :=
  match (path.toList.reverse.dropWhile (· != '/')) with
  | [] => ""
  | r => String.ofList r.reverse

/-- The header name of `#include` (§6.10.2p2–p4): from the line's text for
`< ... >`, from a string literal, or after macro replacement. Whether it
is the `<...>` form, and the name. -/
def headerName (env : Env) (items : List Item) (ts : List Tok) : Except String (Bool × String) := do
  -- the text after `include`
  let text := (items.dropWhile fun i => match i with
      | .tok .ident s => s != "include".toList | _ => true).drop 1 |>.flatMap Item.spelling
  let text := text.dropWhile isSpace
  match text with
  | '<' :: r =>
    let name := r.takeWhile (· != '>')
    let after := (r.dropWhile (· != '>')).drop 1
    if name.length = r.length then throw "preprocess: bad #include (C17 6.10.2)"
    -- only white space, that is, comments too, follows the name
    if (← lex after).all fun | .ws _ => true | _ => false then pure (true, String.ofList name)
    else throw "preprocess: extra tokens after #include (C17 6.10.2)"
  | _ =>
    match ts with
    | [t] =>
      if t.kind = .stringLit ∧ t.s.startsWith "\"" then
        pure (false, String.ofList ((t.s.toList.drop 1).dropLast))
      else expanded
    | _ => expanded
where
  expanded : Except String (Bool × String) := do
    let ts ← expandAll env (fuelFor ts.length) ts
    match ts with
    | [t] =>
      if t.kind = .stringLit ∧ t.s.startsWith "\"" then
        pure (false, String.ofList ((t.s.toList.drop 1).dropLast))
      else throw "preprocess: bad #include (C17 6.10.2p4)"
    | t :: rest =>
      if t.isPunct "<" ∧ (rest.getLast?.any (·.isPunct ">")) then
        let inner := rest.dropLast
        pure (true, String.join (inner.zipIdx.map fun (x, i) => (if i > 0 ∧ x.sp then " " else "") ++ x.s))
      else throw "preprocess: bad #include (C17 6.10.2p4)"
    | [] => throw "preprocess: #include without a header name (C17 6.10.2)"

/-- The predefined macros of §6.10.8 for target `t`. -/
def predefined (t : Target) : List (String × Macro) :=
  let obj (s : String) (k : Kind) : Macro := { params := none, variadic := false, body := [{ kind := k, s }] }
  [("__STDC__", obj "1" .ppNumber), ("__STDC_HOSTED__", obj "0" .ppNumber),
   ("__STDC_VERSION__", obj "201710L" .ppNumber),
   ("__DATE__", obj "\"Jan  1 1970\"" .stringLit), ("__TIME__", obj "\"00:00:00\"" .stringLit),
   ("__STDC_UTF_16__", obj "1" .ppNumber), ("__STDC_UTF_32__", obj "1" .ppNumber),
   ("__STDC_NO_ATOMICS__", obj "1" .ppNumber), ("__STDC_NO_COMPLEX__", obj "1" .ppNumber),
   ("__STDC_NO_THREADS__", obj "1" .ppNumber), ("__STDC_NO_VLA__", obj "1" .ppNumber),
   ("__riscv", obj "1" .ppNumber), ("__riscv_xlen", obj (toString t.xlen) .ppNumber),
   ("__safecc__", obj "1" .ppNumber)]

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
      if f.kind = .stringLit ∧ f.s.startsWith "\"" then
        let (_, cs) ← stringUnits f.s.toList
        pure (n, some (String.ofList (cs.map fun c => Char.ofNat c.2)))
      else bad
    | _ => bad
  | [] => bad

section
variable {m : Type → Type} [Monad m]

/-- Execute the work list: directives, and text lines collected for
replacement. `read` gives a file's text by its path. -/
def run (t : Target) (read : String → m (Option String)) :
    Nat → List Work → St → ExceptT String m St
  | 0, _, _ => throw "preprocess: out of fuel"
  | _ + 1, [], st => pure st
  | n + 1, .leave path file delta conds depth :: ws, st => do
    let st ← liftExcept st.flush
    if st.conds.length ≠ conds then
      throw s!"preprocess: unterminated #if in {st.env.file} (C17 6.10.1)"
    run t read n ws { st with env := { st.env with file, lineDelta := delta }, path, depth }
  | n + 1, .line l :: ws, st =>
    match l.toks with
    | h :: d :: args =>
      if h.isHash then directive n l d args ws st
      else text n l ws st
    | [h] => if h.isHash then do
          let st ← liftExcept st.flush
          run t read n ws st
        else text n l ws st
    | [] => run t read n ws st
where
  liftExcept {α : Type} (x : Except String α) : ExceptT String m α :=
    match x with | .ok a => pure a | .error e => throw e
  text (n : Nat) (l : Line) (ws : List Work) (st : St) : ExceptT String m St :=
    if st.active then
      if l.toks.any (·.isIdent "__VA_ARGS__") then
        throw "preprocess: __VA_ARGS__ outside a variadic macro (C17 6.10.3p5)"
      else run t read n ws { st with pending := st.pending ++ l.toks.toArray }
    else run t read n ws st
  directive (n : Nat) (l : Line) (d : Tok) (args : List Tok) (ws : List Work) (st : St) :
      ExceptT String m St := do
    let st ← liftExcept st.flush
    let name := if d.kind = .ident then d.s else ""
    let parentOn := st.conds.drop 1 |>.all (·.on)
    if st.active ∧ name ∉ ["define", "error", "pragma"] ∧ args.any (·.isIdent "__VA_ARGS__") then
      throw "preprocess: __VA_ARGS__ outside a variadic macro (C17 6.10.3p5)"
    match name with
    | "if" | "ifdef" | "ifndef" =>
      if !st.active then run t read n ws { st with conds := ⟨false, true, false⟩ :: st.conds }
      else do
        let v ← liftExcept (if name = "if" then condValue st.env args else ifdefValue st.env name args)
        run t read n ws { st with conds := ⟨v, v, false⟩ :: st.conds }
    | "elif" =>
      match st.conds with
      | c :: cs =>
        if c.seenElse then throw "preprocess: #elif after #else (C17 6.10.1)"
        else if !parentOn ∨ c.done then run t read n ws { st with conds := { c with on := false } :: cs }
        else do
          let v ← liftExcept (condValue st.env args)
          run t read n ws { st with conds := ⟨v, v, false⟩ :: cs }
      | [] => throw "preprocess: #elif without #if (C17 6.10.1)"
    | "else" =>
      match st.conds with
      | c :: cs =>
        if c.seenElse then throw "preprocess: #else after #else (C17 6.10.1)"
        else if !args.isEmpty ∧ parentOn then throw "preprocess: extra tokens after #else (C17 6.10.1)"
        else run t read n ws { st with conds := ⟨parentOn ∧ !c.done, true, true⟩ :: cs }
      | [] => throw "preprocess: #else without #if (C17 6.10.1)"
    | "endif" =>
      match st.conds with
      | _ :: cs =>
        if !args.isEmpty ∧ parentOn then throw "preprocess: extra tokens after #endif (C17 6.10.1)"
        else run t read n ws { st with conds := cs }
      | [] => throw "preprocess: #endif without #if (C17 6.10.1)"
    | _ =>
      if !st.active then run t read n ws st
      else match name with
      | "define" => do
        let (nm, mac) ← liftExcept (parseDefine args)
        if nm ∈ reserved then throw s!"preprocess: #define {nm} (C17 6.10.8p2)"
        match st.env.macros.lookup nm with
        | some old =>
          if old.same mac then run t read n ws st
          else throw s!"preprocess: {nm} redefined differently (C17 6.10.3p2)"
        | none =>
          run t read n ws { st with env := { st.env with macros := (nm, mac) :: st.env.macros } }
      | "undef" =>
        match args with
        | [a] =>
          if a.kind ≠ .ident then throw "preprocess: #undef needs an identifier (C17 6.10.3.5)"
          else if a.s ∈ reserved then throw s!"preprocess: #undef {a.s} (C17 6.10.8p2)"
          else
            let env := { st.env with macros := st.env.macros.filter (·.1 != a.s) }
            run t read n ws { st with env }
        | _ => throw "preprocess: #undef needs one identifier (C17 6.10.3.5)"
      | "include" => do
        let (angle, hn) ← liftExcept (headerName st.env l.items args)
        if st.depth ≥ 200 then throw "preprocess: #include nested too deeply"
        let local_ := dirOf st.path ++ hn
        let found ← if angle then pure none else read local_
        let (path, src) ← match found with
          | some s => pure (local_, s)
          | none => match builtinHeader t hn with
            | some s => pure ("<" ++ hn ++ ">", s)
            | none => throw s!"preprocess: cannot find header {hn}"
        let lines ← liftExcept (fileLines src)
        let back := Work.leave st.path st.env.file st.env.lineDelta st.conds.length st.depth
        run t read n (lines.map Work.line ++ back :: ws)
          { st with env := { st.env with file := path, lineDelta := 0 }, path, depth := st.depth + 1 }
      | "line" => do
        let ts ← liftExcept (expandAll st.env (fuelFor args.length) args)
        let (num, file) ← liftExcept (lineArgs ts)
        run t read n ws { st with env := { st.env with
          lineDelta := (num : Int) - l.next, file := file.getD st.env.file } }
      | "error" =>
        throw s!"#error {String.intercalate " " (args.map (·.s))} (C17 6.10.5)"
      | "pragma" => run t read n ws st
      | _ => throw s!"preprocess: unknown directive #{d.s}"

end

/-- Preprocess the file `path` with text `src` for target `t`, reading
included files with `read`: the preprocessing tokens of the translation
unit. -/
def preprocess {m : Type → Type} [Monad m] (t : Target) (read : String → m (Option String))
    (path src : String) : m (Except String (Array Tok)) := do
  match fileLines src with
  | .error e => pure (.error e)
  | .ok lines =>
    let st : St := { env := { macros := predefined t, file := path, lineDelta := 0 }, path }
    let r ← (run t read 100000000 (lines.map Work.line ++ [Work.leave path path 0 0 0]) st).run
    pure (r.map (·.out))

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
