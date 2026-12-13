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
  of the text. Each token carries the names of the macros whose
  replacement produced it (its hide set); such a name is not replaced
  again, which is the rule of §6.10.3.4p2.
* **Predefined macros** (§6.10.8): `__FILE__`, `__LINE__`, `__STDC__`,
  `__STDC_HOSTED__` (0: freestanding), `__STDC_VERSION__`, `__DATE__` and
  `__TIME__` (a fixed date and time: the translator has no clock, which
  §6.10.8.1 allows), the conditional feature macros of §6.10.8.3 for
  what safecc lacks, `__riscv` and `__riscv_xlen`, and `__safecc__`.
* **Files.** `preprocess` reads files through a function in any monad,
  so the library does no I/O; `#include <...>` finds the freestanding
  headers (`safecc.Front.builtinHeader`), `#include "..."` the file
  relative to the including one, then the built-in headers.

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

/-- A logical source line: its tokens, its items (for header names), and
its physical line number. -/
structure Line where
  toks : List Tok
  items : List Item
  line : Nat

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
    if toks.isEmpty then [] else [{ toks := toks.reverse, items := items.reverse, line := ln }]
  | it :: rest, pos, nl, toks, items, ws, ln =>
    let phys := 1 + nl + (sites.filter (· ≤ pos)).length
    let len := it.spelling.length
    match it with
    | .nl =>
      { toks := toks.reverse, items := items.reverse, line := ln } ::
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

/-- A string literal token of a text, escaping `"` and `\`. -/
def strTok (s : String) : Tok :=
  { kind := .stringLit,
    s := "\"" ++ String.join (s.toList.map fun c =>
      if c = '"' then "\\\"" else if c = '\\' then "\\\\" else c.toString) ++ "\"" }

/-- The arguments of a function-like macro's invocation after its `(`
(§6.10.3p10–p11): the arguments, split at the commas outside nested
parentheses, the commas, the `)`, and the tokens after it. -/
def collectArgs : List Tok → Nat → List Tok → List (List Tok) → List Tok →
    Except String (List (List Tok) × List Tok × Tok × List Tok)
  | [], _, _, _, _ => .error "preprocess: unterminated macro invocation (C17 6.10.3p4)"
  | t :: ts, depth, cur, args, commas =>
    if t.isPunct ")" ∧ depth = 0 then .ok ((cur.reverse :: args).reverse, commas.reverse, t, ts)
    else if t.isPunct "," ∧ depth = 0 then collectArgs ts depth [] (cur.reverse :: args) (t :: commas)
    else if t.isPunct "(" then collectArgs ts (depth + 1) (t :: cur) args commas
    else if t.isPunct ")" then collectArgs ts (depth - 1) (t :: cur) args commas
    else collectArgs ts depth (t :: cur) args commas

/-- The arguments by parameter (§6.10.3p4, p12): as many as the
parameters, and for `...` the rest joined with their commas. -/
def matchArgs (name : String) (ps : List String) (variadic : Bool) (args : List (List Tok))
    (commas : List Tok) : Except String (List (List Tok)) :=
  let n := ps.length
  if !variadic then
    if n = 0 then
      match args with
      | [[]] => .ok []
      | _ => .error s!"preprocess: {name} takes no arguments (C17 6.10.3p4)"
    else if args.length = n then .ok args
    else .error s!"preprocess: {name} takes {n} arguments (C17 6.10.3p4)"
  else if args.length > n then
    let rest := args.drop n
    let cs := commas.drop n
    let va := (rest.zip (cs.map some ++ [none])).flatMap fun (a, c) =>
      a ++ (match c with | some c => [c] | none => [])
    .ok (args.take n ++ [va])
  else .error s!"preprocess: {name} needs more arguments than parameters (C17 6.10.3p4)"

/-- `#` applied to an argument (§6.10.3.2p2): a string literal of its
spelling, one space where white space separated tokens, with `"` and `\`
escaped in string literals and character constants. -/
def stringize (ts : List Tok) : Except String Tok := do
  let body := String.join (ts.zipIdx.map fun (t, i) =>
    (if i > 0 ∧ t.sp then " " else "") ++
      (if t.kind = .stringLit ∨ t.kind = .charConst then
        String.join (t.s.toList.map fun c =>
          if c = '"' then "\\\"" else if c = '\\' then "\\\\" else c.toString)
      else t.s))
  let s := "\"" ++ body ++ "\""
  match lex s.toList with
  | .ok [.tok .stringLit _] => pure { kind := .stringLit, s }
  | _ => throw s!"preprocess: # gives an invalid string literal {s} (undefined, C17 6.10.3.2p2)"

/-- The token two tokens pasted by `##` form (§6.10.3.3p3), if one. -/
def glue (a b : Tok) : Except String Tok :=
  let s := a.s ++ b.s
  match lex s.toList with
  | .ok [.tok k s'] => .ok { a with kind := k, s := String.ofList s', hide := [] }
  | _ => .error s!"preprocess: ## of '{a.s}' and '{b.s}' is no token (undefined, C17 6.10.3.3p3)"

/-- An element of a replacement list during substitution: a token, a
placemarker (§6.10.3.3p2), or a `##` operator. -/
inductive El where
  | tok (t : Tok)
  | pm
  | paste

/-- Substitute the arguments for the parameters of a replacement list
(§6.10.3.1, §6.10.3.2): `raw` are the arguments as written, `exp` fully
replaced. A parameter next to `##` takes its raw argument, a placemarker
if empty; after `#`, the stringized raw argument. -/
def substitute (ps : List String) (fn : Bool) (raw exp : List (List Tok)) :
    List Tok → Bool → Except String (List El)
  | [], _ => .ok []
  | t :: rest, prevPaste =>
    let idx (s : String) : Option Nat := ps.idxOf? s
    if fn ∧ t.isHash then
      match rest with
      | a :: rest' =>
        match (if a.kind = .ident then idx a.s else none) with
        | some i => do
          let st ← stringize (raw.getD i [])
          let r ← substitute ps fn raw exp rest' false
          pure (.tok { st with sp := t.sp } :: r)
        | none => .error "preprocess: # is not followed by a parameter (C17 6.10.3.2p1)"
      | [] => .error "preprocess: # is not followed by a parameter (C17 6.10.3.2p1)"
    else if t.isHashHash then do
      let r ← substitute ps fn raw exp rest true
      pure (.paste :: r)
    else
      match (if t.kind = .ident then idx t.s else none) with
      | some i => do
        let nextPaste := match rest with | n :: _ => n.isHashHash | [] => false
        let r ← substitute ps fn raw exp rest false
        let arg := if prevPaste || nextPaste then raw.getD i [] else exp.getD i []
        let arg := match arg with
          | a :: as => { a with sp := t.sp } :: as
          | [] => []
        if (prevPaste || nextPaste) && arg.isEmpty then pure (.pm :: r)
        else pure (arg.map El.tok ++ r)
      | none => do
        let r ← substitute ps fn raw exp rest false
        pure (.tok t :: r)

/-- Perform the `##` operations, left to right, and remove the
placemarkers (§6.10.3.3p2–p4). -/
def pasteAll : List El → List El → Except String (List Tok)
  | [], acc => .ok (acc.reverse.filterMap fun | .tok t => some t | _ => none)
  | .paste :: x :: rest, l :: acc =>
    match l, x with
    | .pm, x => pasteAll rest (x :: acc)
    | l, .pm => pasteAll rest (l :: acc)
    | .tok a, .tok b => do let c ← glue a b; pasteAll rest (.tok c :: acc)
    | _, _ => .error "preprocess: misplaced ##"
  | .paste :: _, _ => .error "preprocess: ## at the edge of a replacement list (C17 6.10.3.3p1)"
  | e :: rest, acc => pasteAll rest (e :: acc)

/-- The tokens of a number. -/
def numTok (n : Int) : Tok := { kind := .ppNumber, s := toString n }

mutual
/-- Macro-replace `ts` (§6.10.3.4), appending to `out`: each name of a
macro not in its token's hide set is replaced, and the result rescanned
with the tokens that follow. -/
def expand (env : Env) : Nat → List Tok → Array Tok → Except String (Array Tok)
  | 0, _, _ => .error "preprocess: macro replacement too deep"
  | _, [], out => .ok out
  | n + 1, t :: rest, out =>
    if t.kind ≠ .ident ∨ t.s ∈ t.hide then expand env n rest (out.push t)
    else if t.s = "__LINE__" then
      expand env n rest (out.push { numTok (t.line + env.lineDelta) with sp := t.sp, bol := t.bol })
    else if t.s = "__FILE__" then
      expand env n rest (out.push { strTok env.file with sp := t.sp, bol := t.bol })
    else
      match env.macros.lookup t.s with
      | none => expand env n rest (out.push t)
      | some m =>
        match m.params with
        | none => do
          let els ← substitute [] false [] [] m.body false
          let body ← pasteAll els []
          let body := mark t t.sp (t.s :: t.hide) body
          expand env n (body ++ rest) out
        | some ps =>
          match rest with
          | lp :: rest' =>
            if !lp.isPunct "(" then expand env n rest (out.push t)
            else do
              let (args, commas, rp, after) ← collectArgs rest' 0 [] [] []
              let args ← matchArgs t.s ps m.variadic args commas
              let exp ← expandArgs env n args
              let ps' := ps ++ (if m.variadic then ["__VA_ARGS__"] else [])
              let els ← substitute ps' true args exp m.body false
              let body ← pasteAll els []
              let hs := t.s :: t.hide.filter (· ∈ rp.hide)
              let body := mark t t.sp hs body
              expand env n (body ++ after) out
          | [] => expand env n rest (out.push t)

/-- Fully replace each argument (§6.10.3.1p1). -/
def expandArgs (env : Env) : Nat → List (List Tok) → Except String (List (List Tok))
  | 0, _ => .error "preprocess: macro replacement too deep"
  | _, [] => .ok []
  | n + 1, a :: as => do
    let x ← expand env n a #[]
    let xs ← expandArgs env n as
    pure (x.toList :: xs)

/-- Add the hide set `hs` to the tokens of a replacement; the first takes
the white space before the macro's name. -/
def mark (t : Tok) (sp : Bool) (hs : List String) : List Tok → List Tok
  | [] => []
  | a :: as =>
    { a with sp := sp, bol := t.bol, line := t.line, hide := hs ++ a.hide } ::
      as.map fun b => { b with line := t.line, hide := hs ++ b.hide }
end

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
  let ts ← expand env (fuelFor ts.length) ts #[]
  if ts.any (·.isIdent "defined") then
    throw "preprocess: defined produced by macro replacement in #if (undefined, C17 6.10.1p4)"
  evalIf ts.toList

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
  conds : List Cond := []
  pending : Array Tok := #[]
  out : Array Tok := #[]
  depth : Nat := 0

/-- The work list: lines of a file, and the ends of included files (to
restore the presumed file and check the conditionals). -/
inductive Work where
  | line (l : Line)
  | leave (file : String) (delta : Int) (conds : Nat) (depth : Nat)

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
    let out ← expand st.env (fuelFor st.pending.size) st.pending.toList #[]
    pure { st with pending := #[], out := st.out ++ (← dropPragmas out) }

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
    if (after.filter (fun c => !isSpace c)).isEmpty ∨ (after.dropWhile isSpace).take 2 = ['/', '/'] ∨
        (after.dropWhile isSpace).take 2 = ['/', '*'] then
      pure (true, String.ofList name)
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
    let ts ← expand env (fuelFor ts.length) ts #[]
    match ts.toList with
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

/-- The names a program must not define or undefine (§6.10.8p2). -/
def reserved : List String :=
  ["defined", "__LINE__", "__FILE__", "__DATE__", "__TIME__", "__STDC__", "__STDC_HOSTED__",
   "__STDC_VERSION__"]

section
variable {m : Type → Type} [Monad m]

/-- Execute the work list: directives, and text lines collected for
replacement. `read` gives a file's text by its path. -/
def run (t : Target) (read : String → m (Option String)) :
    Nat → List Work → St → ExceptT String m St
  | 0, _, _ => throw "preprocess: out of fuel"
  | _ + 1, [], st => pure st
  | n + 1, .leave file delta conds depth :: ws, st => do
    let st ← liftExcept st.flush
    if st.conds.length ≠ conds then
      throw s!"preprocess: unterminated #if in {st.env.file} (C17 6.10.1)"
    run t read n ws { st with env := { st.env with file, lineDelta := delta }, depth }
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
    if st.active then run t read n ws { st with pending := st.pending ++ l.toks.toArray }
    else run t read n ws st
  directive (n : Nat) (l : Line) (d : Tok) (args : List Tok) (ws : List Work) (st : St) :
      ExceptT String m St := do
    let st ← liftExcept st.flush
    let name := if d.kind = .ident then d.s else ""
    let parentOn := st.conds.drop 1 |>.all (·.on)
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
        else if !args.isEmpty ∧ st.active then throw "preprocess: extra tokens after #else"
        else run t read n ws { st with conds := ⟨parentOn ∧ !c.done, true, true⟩ :: cs }
      | [] => throw "preprocess: #else without #if (C17 6.10.1)"
    | "endif" =>
      match st.conds with
      | _ :: cs =>
        if !args.isEmpty ∧ st.active then throw "preprocess: extra tokens after #endif"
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
        let local_ := dirOf st.env.file ++ hn
        let found ← if angle then pure none else read local_
        let (path, src) ← match found with
          | some s => pure (local_, s)
          | none => match builtinHeader t hn with
            | some s => pure ("<" ++ hn ++ ">", s)
            | none => throw s!"preprocess: cannot find header {hn}"
        let lines ← liftExcept (fileLines src)
        let back := Work.leave st.env.file st.env.lineDelta st.conds.length st.depth
        run t read n (lines.map Work.line ++ back :: ws)
          { st with env := { st.env with file := path, lineDelta := 0 }, depth := st.depth + 1 }
      | "line" => do
        let ts ← liftExcept (expand st.env (fuelFor args.length) args #[])
        match ts.toList with
        | num :: rest =>
          match intConst num.s.toList, rest with
          | some c, [] =>
            run t read n ws { st with env := { st.env with lineDelta := (c.value : Int) - (l.line + 1) } }
          | some c, [f] =>
            if f.kind = .stringLit ∧ f.s.startsWith "\"" then
              run t read n ws { st with env := { st.env with
                lineDelta := (c.value : Int) - (l.line + 1),
                file := String.ofList ((f.s.toList.drop 1).dropLast) } }
            else throw "preprocess: bad #line (C17 6.10.4)"
          | _, _ => throw "preprocess: bad #line (C17 6.10.4)"
        | [] => throw "preprocess: bad #line (C17 6.10.4)"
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
    let st : St := { env := { macros := predefined t, file := path, lineDelta := 0 } }
    let r ← (run t read 100000000 (lines.map Work.line ++ [Work.leave path 0 0 0]) st).run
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
        else match lex (p.s ++ t.s).toList with
          | .ok [.tok _ _, .tok _ _] => ""
          | _ => " "
    (acc ++ sep ++ t.s, some t)
  s ++ "\n"

end safecc.Front
