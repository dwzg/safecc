-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Ast
import safecc.Front.Preprocess
import safecc.Front.ScopeCheck
import safecc.Front.Taken

/-!
# Parsing

The parser: from the tokens of a translation unit (`safecc.Front.Token`)
to its syntax tree (`safecc.Front.Ast`), by the phrase structure grammar
of C17 Annex A.2 (`safecc.Front.Grammar`).

* **Method.** Recursive descent, one function for a nonterminal or a few;
  the binary operators of §6.5.5 to §6.5.14 are read by their levels
  (`binary`). The functions are structurally recursive on fuel, which
  bounds the depth of the recursion; `parse` gives enough for any input.
* **Typedef names.** `typedef-name: identifier` (§6.7.8) makes the
  grammar ambiguous: `T * x;` declares `x` if `T` is a typedef name, and
  is an expression if not. The parser keeps the ordinary identifiers that
  are visible (§6.2.1, §6.2.3; `Scoping.Env`) with, for each, whether it is
  declared as a typedef name; an identifier is a typedef name where the innermost
  declaration of it says so (§6.7.8p3), and, in declaration specifiers,
  only if no type specifier came before (§6.7.2p2 allows a typedef name
  only alone). In a parameter declaration, an identifier that can be a
  typedef name or a parameter name is a typedef name (§6.7.6.3p11). A
  declarator's identifier is in scope from the end of the declarator
  (§6.2.1p7). The scope of the parameter list of a function definition goes
  on in the body (§6.2.1p4), with the enumeration constants declared in it.
* **Soundness.** `parse` checks that the syntax tree stands for a
  derivation of the tokens from `translation-unit` (`Tree.check`), and for
  the one that the standard means where the grammar has several
  (`Scoping.right`). So `parse_sound` holds whatever the functions here do.
* **Completeness.** The checks never fail on the parser's results, and the
  parser accepts every program that has a derivation which the standard means, but
  for the forms of `safecc.Front.Taken` (`parse_iff` in `safecc.Front.Complete`). So the
  fuel is enough for any input.

What the parser refuses, though it has a derivation, is in `safecc.Front.Taken`.
-/

namespace safecc.Front.Parse

open safecc.Front safecc.Front.Ast

/-- The state of the parser: the tokens that remain, the ordinary identifiers
that are visible, what the parameter type list next to the identifier of the last
declarator declares, and the line of the last token read. -/
structure PState where
  toks : List LTok
  names : Scoping.Env
  params : Scoping.Scope := []
  last : Nat := 0

abbrev P := StateT PState (Except String)

/-- The next token. -/
def peek : P (Option Token) := do return (← get).toks.head?.map (·.tok)

/-- The token `i` places ahead. -/
def peekAt (i : Nat) : P (Option Token) := do return (← get).toks[i]?.map (·.tok)

/-- Read a token. -/
def advance : P Unit :=
  modify fun s =>
    match s.toks with
    | t :: ts => { s with toks := ts, last := t.line }
    | [] => s

/-- The line of the next token. -/
def line : P Nat := do
  let s ← get
  return (s.toks.head?.map (·.line)).getD s.last

/-- A syntax error at the next token. -/
def fail {α : Type} (msg : String) : P α := do
  let s ← get
  match s.toks with
  | t :: _ => throw s!"line {t.line}: syntax error at '{t.tok.show}': {msg}"
  | [] => throw s!"line {s.last}: syntax error at the end of the input: {msg}"

def isP (p : String) : P Bool := do return (← peek) == some (.punct p)
def isK (k : String) : P Bool := do return (← peek) == some (.kw k)

/-- Read the punctuator `p` if it is next. -/
def eatP (p : String) : P Bool := do
  if ← isP p then advance; return true else return false

def eatK (k : String) : P Bool := do
  if ← isK k then advance; return true else return false

def expectP (p : String) : P Unit := do
  if !(← eatP p) then fail s!"expected '{p}'"

def expectK (k : String) : P Unit := do
  if !(← eatK k) then fail s!"expected '{k}'"

def expectIdent : P String := do
  match ← peek with
  | some (.ident x) => advance; return x
  | _ => fail "expected an identifier"

/-- Declare `x` in the innermost scope, as a typedef name or not. -/
def declare (x : String) (td : Bool) : P Unit := modify fun s => { s with names := s.names.declare x td }

/-- An identifier that is declared here. A program does not declare `__func__`,
which the implementation declares in each function definition (§6.4.2.2p1) and
which is reserved (§7.1.3p1: the behaviour of a program that declares it is
undefined, p2). -/
def notFunc (x : String) : P Unit := do
  if x == funcName then fail s!"'{x}' is declared, a reserved identifier (C17 6.4.2.2, 7.1.3p2)"

/-- Run `p` in a new scope (a block, §6.2.1p4, or a function prototype), in which
`names` are declared. -/
def inScope {α : Type} (p : P α) (names : Scoping.Scope := []) : P α := do
  let old := (← get).names
  modify fun s => { s with names := old.into names }
  let r ← p
  modify fun s => { s with names := old }
  return r

def storageKws : List String := ["typedef", "extern", "static", "_Thread_local", "auto", "register"]
def primKws : List String :=
  ["void", "char", "short", "int", "long", "float", "double", "signed", "unsigned", "_Bool",
   "_Complex"]
def qualKws : List String := ["const", "restrict", "volatile", "_Atomic"]
def funcKws : List String := ["inline", "_Noreturn"]
def assignOps : List String := ["=", "*=", "/=", "%=", "+=", "-=", "<<=", ">>=", "&=", "^=", "|="]
def unaryOps : List String := ["&", "*", "+", "-", "~", "!"]

/-- Whether a token starts declaration specifiers or a type name. -/
def startsType (names : Scoping.Env) : Option Token → Bool
  | some (.kw k) =>
    k ∈ storageKws || k ∈ primKws || k ∈ qualKws || k ∈ funcKws ||
      k ∈ ["struct", "union", "enum", "_Alignas"]
  | some (.ident x) => names.typedef x
  | _ => false

/-- Whether the token `i` places ahead starts a type. -/
def typeAt (i : Nat) : P Bool := do return startsType (← get).names (← peekAt i)

/-- How a declarator is read: with an identifier (§6.7.6), without
(§6.7.7), or either way (a parameter declaration, §6.7.6.3). -/
inductive DMode where
  | concrete | abstract | either
  deriving DecidableEq

mutual
/-- The identifier a declarator declares, if any. -/
def declName : Declarator → Option String
  | .mk _ d => directName d

def directName : DirectDecl → Option String
  | .none => none
  | .ident x => some x
  | .paren d => declName d
  | .array d _ _ => directName d
  | .func d _ _ => directName d
end

mutual
/-- Whether a direct declarator is just the identifier, perhaps in
parentheses (§6.7.6p6), as many as there are. -/
def isJustName : DirectDecl → Bool
  | .ident _ => true
  | .paren d => isJustNameD d
  | .none | .array .. | .func .. => false

/-- The same for a declarator. -/
@[simp] def isJustNameD : Declarator → Bool
  | .mk [] d => isJustName d
  | .mk (_ :: _) _ => false
end

mutual
/-- The parameters of the function a declarator declares: those of the
function declarator next to the identifier (§6.9.1p2). -/
def declParams : Declarator → List Param
  | .mk _ d => directParams d

def directParams : DirectDecl → List Param
  | .none | .ident _ => []
  | .paren d => declParams d
  | .array d _ _ => directParams d
  | .func d ps _ => if isJustName d then ps else directParams d
end

/-- The identifier a parameter declares, if any. -/
def paramName : Param → Option String
  | .mk _ d => declName d

/-- Type qualifiers, as many as follow; `__counted_by ( n )` among them
(`Ast.countedQual`). -/
def quals : Nat → List String → P (List String)
  | 0, _ => throw "parse: out of fuel"
  | n + 1, acc => do
    match ← peek with
    | some (.kw k) =>
      if k ∈ qualKws then
        if k == "_Atomic" && (← peekAt 1) == some (.punct "(") then
          fail "_Atomic before '(' begins a type specifier, which cannot stand here (C17 6.7.2.4p4)"
        advance; quals n (acc ++ [k])
      else if k = "__counted_by" then
        advance
        expectP "("
        let x ← expectIdent
        expectP ")"
        quals n (acc ++ [countedQual x])
      else return acc
    | _ => return acc

/-- `pointer` (§6.7.6), if any: the qualifiers of each `*`. -/
def pointers : Nat → List (List String) → P (List (List String))
  | 0, _ => throw "parse: out of fuel"
  | n + 1, acc => do
    if ← eatP "*" then
      let q ← quals n []
      pointers n (acc ++ [q])
    else return acc

mutual
/-- `expression` (§6.5.17). -/
def expr : Nat → P Expr
  | 0 => throw "parse: out of fuel"
  | n + 1 => do exprRest n (← assign n)

def exprRest : Nat → Expr → P Expr
  | 0, _ => throw "parse: out of fuel"
  | n + 1, e => do
    if ← eatP "," then exprRest n (.comma e (← assign n)) else return e

/-- `assignment-expression` (§6.5.16). The left operand of an assignment
operator has to be a `unary-expression`. -/
def assign : Nat → P Expr
  | 0 => throw "parse: out of fuel"
  | n + 1 => do
    let c ← cond n
    match ← peek with
    | some (.punct p) =>
      if p ∈ assignOps then
        if c.level < 14 then fail "the left operand of an assignment is not a unary expression"
        advance
        return .assign p c (← assign n)
      else return c
    | _ => return c

/-- `conditional-expression` (§6.5.15), which is also
`constant-expression` (§6.6). -/
def cond : Nat → P Expr
  | 0 => throw "parse: out of fuel"
  | n + 1 => do
    let c ← binary n 3
    if ← eatP "?" then
      let a ← expr n
      expectP ":"
      return .cond c a (← cond n)
    else return c

/-- An expression of the binary operators of level `lvl` and tighter
(§6.5.5 to §6.5.14). -/
def binary : Nat → Nat → P Expr
  | 0, _ => throw "parse: out of fuel"
  | n + 1, lvl => do binaryRest n lvl (← cast n)

/-- The operators that follow the left operand `l`: each takes a right
operand of the next level, and operators associate to the left. -/
def binaryRest : Nat → Nat → Expr → P Expr
  | 0, _, _ => throw "parse: out of fuel"
  | n + 1, lvl, l => do
    match ← peek with
    | some (.punct p) =>
      match BinOp.all.find? (·.sym == p) with
      | some op =>
        if op.level ≥ lvl then
          advance
          let r ← binary n (op.level + 1)
          binaryRest n lvl (.binary op l r)
        else return l
      | none => return l
    | _ => return l

/-- `cast-expression` (§6.5.4). A parenthesised type name starts a cast
or, before a brace, a compound literal (§6.5.2.5). -/
def cast : Nat → P Expr
  | 0 => throw "parse: out of fuel"
  | n + 1 => do
    if (← isP "(") && (← typeAt 1) then
      let t ← parenType n
      if ← isP "{" then postfixRest n (← compoundLit n t)
      else return .cast t (← cast n)
    else unary n

/-- `( type-name )`. -/
def parenType : Nat → P TypeName
  | 0 => throw "parse: out of fuel"
  | n + 1 => do
    expectP "("
    let t ← typeName n
    expectP ")"
    return t

/-- The braces of a compound literal of type `t` (§6.5.2.5). -/
def compoundLit : Nat → TypeName → P Expr
  | 0, _ => throw "parse: out of fuel"
  | n + 1, t => do
    expectP "{"
    let (items, comma) ← initItems n []
    return .compound t items comma

/-- `unary-expression` (§6.5.3). -/
def unary : Nat → P Expr
  | 0 => throw "parse: out of fuel"
  | n + 1 => do
    match ← peek with
    | some (.punct "++") => advance; return .prefix false (← unary n)
    | some (.punct "--") => advance; return .prefix true (← unary n)
    | some (.kw "sizeof") =>
      advance
      if (← isP "(") && (← typeAt 1) then
        let t ← parenType n
        if ← isP "{" then return .sizeofE (← postfixRest n (← compoundLit n t))
        else return .sizeofT t
      else return .sizeofE (← unary n)
    | some (.kw "_Alignof") => advance; return .alignofT (← parenType n)
    | some (.punct p) =>
      if p ∈ unaryOps then advance; return .unary p (← cast n)
      else postfixRest n (← primary n)
    | _ => postfixRest n (← primary n)

/-- The postfix operators after the postfix expression `e` (§6.5.2). -/
def postfixRest : Nat → Expr → P Expr
  | 0, _ => throw "parse: out of fuel"
  | n + 1, e => do
    match ← peek with
    | some (.punct "[") =>
      advance
      let i ← expr n
      expectP "]"
      postfixRest n (.index e i)
    | some (.punct "(") =>
      advance
      if ← eatP ")" then postfixRest n (.call e [])
      else
        let a ← args n []
        postfixRest n (.call e a)
    | some (.punct ".") => advance; postfixRest n (.member e false (← expectIdent))
    | some (.punct "->") => advance; postfixRest n (.member e true (← expectIdent))
    | some (.punct "++") => advance; postfixRest n (.postfix false e)
    | some (.punct "--") => advance; postfixRest n (.postfix true e)
    | _ => return e

/-- `argument-expression-list` and the closing parenthesis (§6.5.2). -/
def args : Nat → List Expr → P (List Expr)
  | 0, _ => throw "parse: out of fuel"
  | n + 1, acc => do
    let a ← assign n
    if ← eatP "," then args n (acc ++ [a])
    else
      expectP ")"
      return acc ++ [a]

/-- `primary-expression` (§6.5.1), and a compound literal where a cast
cannot be. -/
def primary : Nat → P Expr
  | 0 => throw "parse: out of fuel"
  | n + 1 => do
    match ← peek with
    | some (.ident x) =>
      if (← get).names.typedef x then fail "a type name where an expression is expected"
      advance
      return .ident x
    | some (.int v k) => advance; return .const (.int v k)
    | some (.float s) => advance; return .const (.float s)
    | some (.char v k) => advance; return .const (.char v k)
    | some (.str k vs) => advance; return .string (.str k vs)
    | some (.punct "(") =>
      if ← typeAt 1 then
        let t ← parenType n
        if ← isP "{" then compoundLit n t
        else fail "a cast where a unary expression is expected"
      else
        advance
        let e ← expr n
        expectP ")"
        return .paren e
    | some (.kw "_Generic") =>
      advance
      expectP "("
      let c ← assign n
      expectP ","
      let assocs ← genericAssocs n []
      expectP ")"
      return .generic c assocs
    | _ => fail "expected an expression"

/-- `generic-assoc-list` (§6.5.1.1). -/
def genericAssocs : Nat → List GenericAssoc → P (List GenericAssoc)
  | 0, _ => throw "parse: out of fuel"
  | n + 1, acc => do
    let t ← if ← eatK "default" then pure none else some <$> typeName n
    expectP ":"
    let acc := acc ++ [.mk t (← assign n)]
    if ← eatP "," then genericAssocs n acc else return acc

/-- `type-name` (§6.7.7). -/
def typeName : Nat → P TypeName
  | 0 => throw "parse: out of fuel"
  | n + 1 => do
    let ss ← specs n false false []
    let d ← declarator n .abstract
    return .mk ss d

/-- `declaration-specifiers` (§6.7) if `decl`, else
`specifier-qualifier-list` (§6.7.2.1): `seen` says whether a type
specifier has been read. `restrict` there qualifies the type that the type
specifiers give, which is no pointer type unless a typedef name names it
(§6.7.3p2, a constraint). -/
def specs : Nat → Bool → Bool → List Spec → P (List Spec)
  | 0, _, _, _ => throw "parse: out of fuel"
  | n + 1, decl, seen, acc => do
    let stop : P (List Spec) := do
      if acc.isEmpty then fail "expected a type"
      if !seen then fail "no type specifier in a declaration or type name (C17 6.7.2p2)"
      if acc.any (fun | .qual k => k == "restrict" | _ => false) &&
          !acc.any (fun | .typedefName _ => true | _ => false) then
        fail "'restrict' on a type that is no pointer type (C17 6.7.3p2)"
      return acc
    -- a typedef name is the only type specifier
    let another : P Unit := do
      if acc.any (fun | .typedefName _ => true | _ => false) then
        fail "a type specifier beside a typedef name (C17 6.7.2p2)"
    match ← peek with
    | some (.kw k) =>
      if k ∈ storageKws then
        if !decl then fail "a storage-class specifier in a type name or member declaration"
        advance; specs n decl seen (acc ++ [.storage k])
      else if k ∈ funcKws then
        if !decl then fail "a function specifier in a type name or member declaration"
        advance; specs n decl seen (acc ++ [.func k])
      else if k ∈ primKws then another; advance; specs n decl true (acc ++ [.prim k])
      else if k ∈ qualKws then
        if k == "_Atomic" && (← peekAt 1) == some (.punct "(") then
          fail "_Atomic ( type-name ) is not supported"
        advance; specs n decl seen (acc ++ [.qual k])
      else if k == "struct" || k == "union" then
        another; advance
        let s ← structSpec n (k == "union")
        specs n decl true (acc ++ [s])
      else if k == "enum" then
        another; advance
        let s ← enumSpec n
        specs n decl true (acc ++ [s])
      else if k == "_Alignas" then
        advance
        expectP "("
        let s ← (do
          if ← typeAt 0 then return .alignasT (← typeName n)
          else return .alignasE (← cond n) : P Spec)
        expectP ")"
        specs n decl seen (acc ++ [s])
      else stop
    | some (.ident x) =>
      if !seen && (← get).names.typedef x then
        advance; specs n decl true (acc ++ [.typedefName x])
      else stop
    | _ => stop

/-- What follows `struct` or `union` (§6.7.2.1). -/
def structSpec : Nat → Bool → P Spec
  | 0, _ => throw "parse: out of fuel"
  | n + 1, u => do
    let tag ← (do
      match ← peek with
      | some (.ident x) => advance; return some x
      | _ => return none : P (Option String))
    if ← eatP "{" then
      if ← isP "}" then fail "a structure or union without members (C17 6.7.2.1)"
      return .su u tag (← structDecls n [])
    else
      match tag with
      | some x => return .suRef u x
      | none => fail "expected a tag or '{'"

/-- `struct-declaration-list` and the closing brace (§6.7.2.1). -/
def structDecls : Nat → List StructDecl → P (List StructDecl)
  | 0, _ => throw "parse: out of fuel"
  | n + 1, acc => do
    if ← eatP "}" then return acc
    else if ← eatK "_Static_assert" then
      let (e, msg) ← assertRest n
      structDecls n (acc ++ [.assert e msg])
    else
      let ss ← specs n false false []
      if ← eatP ";" then structDecls n (acc ++ [.field ss []])
      else
        let ds ← structDeclarators n []
        structDecls n (acc ++ [.field ss ds])

/-- `struct-declarator-list` and the semicolon (§6.7.2.1). -/
def structDeclarators : Nat → List StructDeclarator → P (List StructDeclarator)
  | 0, _ => throw "parse: out of fuel"
  | n + 1, acc => do
    let d ← (do
      if ← isP ":" then return .mk [] .none else declarator n .concrete : P Declarator)
    let w ← (do
      if ← eatP ":" then return some (← cond n) else return none : P (Option Expr))
    if ← eatP "," then structDeclarators n (acc ++ [.mk d w])
    else
      expectP ";"
      return acc ++ [.mk d w]

/-- What follows `_Static_assert` (§6.7.10). -/
def assertRest : Nat → P (Expr × Token)
  | 0 => throw "parse: out of fuel"
  | n + 1 => do
    expectP "("
    let e ← cond n
    expectP ","
    match ← peek with
    | some (.str k vs) =>
      advance
      expectP ")"
      expectP ";"
      return (e, .str k vs)
    | _ => fail "expected a string literal"

/-- What follows `enum` (§6.7.2.2). -/
def enumSpec : Nat → P Spec
  | 0 => throw "parse: out of fuel"
  | n + 1 => do
    let tag ← (do
      match ← peek with
      | some (.ident x) => advance; return some x
      | _ => return none : P (Option String))
    if ← eatP "{" then
      let (items, comma) ← enumerators n []
      return .enum tag items comma
    else
      match tag with
      | some x => return .enumRef x
      | none => fail "expected a tag or '{'"

/-- `enumerator-list`, a comma or none, and the closing brace (§6.7.2.2).
An enumeration constant is in scope from the end of its enumerator
(§6.2.1p7). The
last argument holds those read so far, the last one first. -/
def enumerators : Nat → List Enumerator → P (List Enumerator × Bool)
  | 0, _ => throw "parse: out of fuel"
  | n + 1, acc => do
    let x ← expectIdent
    notFunc x
    let v ← (do
      if ← eatP "=" then return some (← cond n) else return none : P (Option Expr))
    declare x false
    let acc := .mk x v :: acc
    if ← eatP "," then
      if ← eatP "}" then return (acc.reverse, true) else enumerators n acc
    else
      expectP "}"
      return (acc.reverse, false)

/-- `declarator` (§6.7.6) or `abstract-declarator` (§6.7.7), by the mode;
an abstract declarator may be empty. -/
def declarator : Nat → DMode → P Declarator
  | 0, _ => throw "parse: out of fuel"
  | n + 1, mode => do
    let ps ← pointers n []
    let d ← directDecl n mode
    return .mk ps d

/-- `direct-declarator` or `direct-abstract-declarator`. In a declarator
that may be abstract, a parenthesis before `)` or a type starts a
parameter list (§6.7.6.3p11). -/
def directDecl : Nat → DMode → P DirectDecl
  | 0, _ => throw "parse: out of fuel"
  | n + 1, mode => do
    match ← peek with
    | some (.ident x) =>
      if mode == .abstract then fail "an identifier in a type name"
      notFunc x
      advance
      declSuffix n (.ident x)
    | some (.punct "(") =>
      if mode != .concrete && ((← typeAt 1) || (← peekAt 1) == some (.punct ")")) then
        declSuffix n .none
      else
        advance
        let d ← declarator n mode
        if d.isEmpty then fail "expected a declarator"
        expectP ")"
        declSuffix n (.paren d)
    | _ =>
      if mode == .concrete then fail "expected an identifier or '('"
      else declSuffix n .none

/-- The array and function declarators after the direct declarator `d`
(§6.7.6.2, §6.7.6.3). -/
def declSuffix : Nat → DirectDecl → P DirectDecl
  | 0, _ => throw "parse: out of fuel"
  | n + 1, d => do
    if ← eatP "[" then
      -- `static` before or after the qualifiers (§6.7.6.2p1) is kept among
      -- them, where it stood
      let st ← eatK "static"
      let q ← quals n []
      let q ← (do
        if st then return "static" :: q
        else if ← eatK "static" then return q ++ ["static"]
        else return q : P (List String))
      if (← isP "*") && (← peekAt 1) == some (.punct "]") then
        fail "'*' in an array declarator: variable length arrays are not supported \
          (__STDC_NO_VLA__ is defined)"
      if ← eatP "]" then
        if q.contains "static" then fail "expected the size of the array after 'static'"
        declSuffix n (.array d q none)
      else
        -- a declarator of a member in the size has parameters of its own
        let old := (← get).params
        let e ← assign n
        modify fun s => { s with params := old }
        expectP "]"
        declSuffix n (.array d q (some e))
    else if ← eatP "(" then
      if ← eatP ")" then declSuffix n (.func d [] false)
      else
        if !(← typeAt 0) then
          -- an identifier list (§6.7.6): parameters without specifiers
          let ids ← identList n []
          return ← declSuffix n (.func d (ids.map fun x => .mk [] (.mk [] (.ident x))) false)
        -- a function prototype has its own scope (§6.2.1p4). In a definition the
        -- one next to the identifier goes on in the body (`external`), so it
        -- is kept, and not those in the parameters or behind it
        let old := (← get).params
        let (ps, v, here) ← inScope do
          let (ps, v) ← params n []
          return (ps, v, (← get).names.top)
        modify fun s => { s with params := if isJustName d then here else old }
        declSuffix n (.func d ps v)
    else return d

/-- `identifier-list` and the closing parenthesis (§6.7.6). -/
def identList : Nat → List String → P (List String)
  | 0, _ => throw "parse: out of fuel"
  | n + 1, acc => do
    match ← peek with
    | some (.ident x) =>
      if (← get).names.typedef x then
        fail "a typedef name in an identifier list (C17 6.9.1p6)"
      notFunc x
      advance
      if ← eatP "," then identList n (acc ++ [x])
      else
        expectP ")"
        return acc ++ [x]
    | _ => fail "expected a parameter declaration or an identifier"

/-- `parameter-type-list` and the closing parenthesis (§6.7.6). -/
def params : Nat → List Param → P (List Param × Bool)
  | 0, _ => throw "parse: out of fuel"
  | n + 1, acc => do
    let ss ← specs n true false []
    let d ← declarator n .either
    match declName d with
    | some x => declare x false
    | none => pure ()
    let acc := acc ++ [.mk ss d]
    if ← eatP "," then
      if ← eatP "..." then
        expectP ")"
        return (acc, true)
      else params n acc
    else
      expectP ")"
      return (acc, false)

/-- `initializer` (§6.7.9). -/
def initializer : Nat → P Init
  | 0 => throw "parse: out of fuel"
  | n + 1 => do
    if ← eatP "{" then
      let (items, comma) ← initItems n []
      return .list items comma
    else return .expr (← assign n)

/-- `initializer-list`, a comma or none, and the closing brace (§6.7.9). The
last argument holds those read so far, the last one first. -/
def initItems : Nat → List InitItem → P (List InitItem × Bool)
  | 0, _ => throw "parse: out of fuel"
  | n + 1, acc => do
    let ds ← designators n []
    if !ds.isEmpty then expectP "="
    let i ← initializer n
    let acc := .mk ds i :: acc
    if ← eatP "," then
      if ← eatP "}" then return (acc.reverse, true) else initItems n acc
    else
      expectP "}"
      return (acc.reverse, false)

/-- `designator-list` (§6.7.9), if any. -/
def designators : Nat → List Designator → P (List Designator)
  | 0, _ => throw "parse: out of fuel"
  | n + 1, acc => do
    if ← eatP "[" then
      let e ← cond n
      expectP "]"
      designators n (acc ++ [.index e])
    else if ← eatP "." then
      designators n (acc ++ [.field (← expectIdent)])
    else return acc
end

/-- Whether declaration specifiers have `typedef` (§6.7.8). -/
def isTypedefDecl (ss : List Spec) : Bool :=
  ss.any fun
    | .storage "typedef" => true
    | _ => false

/-- The rest of an `init-declarator-list` after the declarator `d`, and
the semicolon (§6.7). The identifier is declared before its initializer
is read (§6.2.1p7). -/
def initDeclarators : Nat → Bool → Declarator → List InitDeclarator → P (List InitDeclarator)
  | 0, _, _, _ => throw "parse: out of fuel"
  | n + 1, td, d, acc => do
    match declName d with
    | some x => declare x td
    | none => pure ()
    let i ← (do
      if ← eatP "=" then return some (← initializer n) else return none : P (Option Init))
    let acc := acc ++ [{ d := d, init := i }]
    if ← eatP "," then
      let d' ← declarator n .concrete
      initDeclarators n td d' acc
    else
      expectP ";"
      return acc

/-- `declaration` (§6.7). -/
def declaration (n : Nat) : P Decl := do
  if ← eatK "_Static_assert" then
    let (e, msg) ← assertRest n
    return .assert e msg
  let ss ← specs n true false []
  if ← eatP ";" then return .decl ss []
  let d ← declarator n .concrete
  return .decl ss (← initDeclarators n (isTypedefDecl ss) d [])

/-- Whether a declaration starts here, and not a statement: declaration
specifiers or `_Static_assert`, but not a label (§6.8.1). -/
def declNext : P Bool := do
  if (← isK "_Static_assert") then return true
  if (← peekAt 1) == some (.punct ":") then return false
  typeAt 0

/-- `expression` if one is there: not before the token `stop`. -/
def exprOpt (n : Nat) (stop : String) : P (Option Expr) := do
  if ← isP stop then return none else return some (← expr n)

mutual
/-- `statement` (§6.8). A selection or iteration statement, and each of
its substatements, is a block (§6.8.4p3, §6.8.5p5). -/
def stmt : Nat → P Stmt
  | 0 => throw "parse: out of fuel"
  | n + 1 => do
    match ← peek with
    | some (.ident x) =>
      if (← peekAt 1) == some (.punct ":") then
        advance; advance
        return .labeled x (← stmt n)
      else exprStmt n
    | some (.kw "case") =>
      advance
      let e ← cond n
      expectP ":"
      return .case e (← stmt n)
    | some (.kw "default") =>
      advance
      expectP ":"
      return .default (← stmt n)
    | some (.punct "{") =>
      advance
      return .compound (← inScope (blockItems n []))
    | some (.punct ";") => advance; return .expr none
    | some (.kw "if") =>
      advance
      inScope do
        expectP "("
        let c ← expr n
        expectP ")"
        let t ← inScope (stmt n)
        if ← eatK "else" then return .ifElse c t (← inScope (stmt n))
        else return .ifThen c t
    | some (.kw "switch") =>
      advance
      inScope do
        expectP "("
        let c ← expr n
        expectP ")"
        return .switch c (← inScope (stmt n))
    | some (.kw "while") =>
      advance
      inScope do
        expectP "("
        let c ← expr n
        expectP ")"
        return .while c (← inScope (stmt n))
    | some (.kw "do") =>
      advance
      inScope do
        let s ← inScope (stmt n)
        expectK "while"
        expectP "("
        let c ← expr n
        expectP ")"
        expectP ";"
        return .doWhile s c
    | some (.kw "for") =>
      advance
      inScope do
        expectP "("
        if ← declNext then
          let d ← declaration n
          let c ← exprOpt n ";"
          expectP ";"
          let st ← exprOpt n ")"
          expectP ")"
          return .forDecl d c st (← inScope (stmt n))
        else
          let i ← exprOpt n ";"
          expectP ";"
          let c ← exprOpt n ";"
          expectP ";"
          let st ← exprOpt n ")"
          expectP ")"
          return .for i c st (← inScope (stmt n))
    | some (.kw "goto") =>
      advance
      let l ← expectIdent
      expectP ";"
      return .goto l
    | some (.kw "continue") => advance; expectP ";"; return .continue
    | some (.kw "break") => advance; expectP ";"; return .break
    | some (.kw "return") =>
      advance
      let e ← exprOpt n ";"
      expectP ";"
      return .return e
    | _ => exprStmt n

/-- `expression ;` (§6.8.3). -/
def exprStmt : Nat → P Stmt
  | 0 => throw "parse: out of fuel"
  | n + 1 => do
    let e ← expr n
    expectP ";"
    return .expr (some e)

/-- `block-item-list`, if any, and the closing brace (§6.8.2). The
last argument holds those read so far, the last one first. -/
def blockItems : Nat → List BlockItem → P (List BlockItem)
  | 0, _ => throw "parse: out of fuel"
  | n + 1, acc => do
    if ← eatP "}" then return acc.reverse
    let l ← line
    if ← declNext then blockItems n (.decl l (← declaration n) :: acc)
    else blockItems n (.stmt l (← stmt n) :: acc)
end

/-- `declaration-list` (§6.9.1), if any, up to the brace of the body. -/
def krDecls : Nat → List Decl → P (List Decl)
  | 0, _ => throw "parse: out of fuel"
  | n + 1, acc => do
    if ← isP "{" then return acc
    if !(← declNext) then fail "expected the declaration of a parameter or the body of the function"
    krDecls n (acc ++ [← declaration n])

/-- `external-declaration` (§6.9). After the first declarator, a brace
starts the body of a function definition (§6.9.1), and so does a declaration
if the declarator has an identifier list. Without either it is a declaration, also with an
identifier list: §6.7.6.3p3 does not allow that, and the elaborator says so. What its parameter list
declares, the parameters and the enumeration constants in their types, is in
scope in the body (§6.2.1p4), and not in the rest of the declarator. -/
def external (n : Nat) : P ExtDecl := do
  let l ← line
  if ← isK "_Static_assert" then return .decl l (← declaration n)
  let ss ← specs n true false []
  if ← eatP ";" then return .decl l (.decl ss [])
  modify fun s => { s with params := [] }
  let d ← declarator n .concrete
  let ps := (← get).params
  -- §6.9.1: after an identifier list come the declarations of the
  -- parameters and the body
  let old := (identList? (declParams d)).isSome
  if (← isP "{") || (old && (← declNext)) then
    match declName d with
    | some x => declare x false
    | none => pure ()
    -- the identifiers of an identifier list are declared by the declarations
    -- behind it, and are no typedef names here (§6.9.1p6)
    let (kr, body) ← inScope (names := ps) do
      let kr ← (if old then krDecls n [] else pure [] : P (List Decl))
      expectP "{"
      return (kr, ← inScope (blockItems n []))
    return .fn l ss d kr body
  else return .decl l (.decl ss (← initDeclarators n (isTypedefDecl ss) d []))

/-- `translation-unit` (§6.9): external declarations to the end of the
tokens. The
last argument holds those read so far, the last one first. -/
def transUnit : Nat → Nat → List ExtDecl → P (List ExtDecl)
  | 0, _, _ => throw "parse: out of fuel"
  | k + 1, n, acc => do
    if (← peek).isNone then
      if acc.isEmpty then fail "a translation unit needs a declaration (C17 6.9)"
      return acc.reverse
    else transUnit k n ((← external n) :: acc)

/-- Parse, without the check. -/
def parseRaw (ts : List LTok) : Except String TransUnit :=
  let n := 64 + 32 * ts.length
  (transUnit n n [] |>.run { toks := ts, names := .initial }).map (·.1)

end safecc.Front.Parse

namespace safecc.Front

open Ast in
/-- Parse the tokens of a translation unit (§6.9). The result is checked
to stand for a derivation of the tokens, by the rules that say which one
the standard means (`Scoping.Scoped`), and that the parser takes
(`Scoping.taken`). `safecc.Front.Complete`: the checks do not fail, and what has such a
derivation is parsed. -/
def parse (ts : List LTok) : Except String TransUnit := do
  let tu ← Parse.parseRaw ts
  let t := TransUnit.tree tu
  if t.check (.n .translationUnit) && t.yield == ts.map (·.tok) then
    if Scoping.right t then
      if Scoping.taken t then pure tu
      else throw "parse: internal error: the syntax tree is one that the parser refuses"
    else throw "parse: internal error: the syntax tree is not the derivation that C17 6.2.1 means"
  else throw "parse: internal error: the syntax tree is not a derivation of the tokens"

open Ast in
/-- The parser is sound: the syntax tree it gives stands for a derivation of
the tokens from `translation-unit` in the grammar of Annex A.2, and for the one
that the standard means (`Scoping.Right`): an identifier is a typedef name in it
where its innermost declaration says so (§6.7.8p3), and so on. -/
theorem parse_sound {ts : List LTok} {tu : TransUnit} (h : parse ts = .ok tu) :
    Scoping.Right (ts.map (·.tok)) (TransUnit.tree tu) := by
  unfold parse at h
  cases hr : Parse.parseRaw ts with
  | error e => simp [hr, bind, Except.bind] at h
  | ok tu' =>
    simp only [hr, bind, Except.bind] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      split at h
      · rename_i hr
        split at h
        · cases h
          exact ⟨hc.2 ▸ Tree.check_sound _ _ hc.1, Scoping.right_sound hr⟩
        · cases h
      · cases h
    · cases h

open Ast in
/-- The parser takes the derivation of its result. -/
theorem parse_taken {ts : List LTok} {tu : TransUnit} (h : parse ts = .ok tu) :
    Scoping.taken (TransUnit.tree tu) = true := by
  unfold parse at h
  cases hr : Parse.parseRaw ts with
  | error e => simp [hr, bind, Except.bind] at h
  | ok tu' =>
    simp only [hr, bind, Except.bind] at h
    split at h
    · split at h
      · split at h
        · cases h; assumption
        · cases h
      · cases h
    · cases h

open Ast in
/-- Translation phases 1 to 7 on the file `path` with text `src`, for
target `t` (§5.1.1.2p1): preprocess it, asking for the files that it includes,
convert the preprocessing tokens to tokens, and parse them. -/
def parseFileAsk (t : Target) (path src : String) : Ask TransUnit :=
  (preprocessAsk t path src).bind fun pp =>
    match tokens t.dataModel pp.toList >>= fun ts => parse ts.toList with
    | .ok tu => .done tu
    | .error e => .fail e

open Ast in
/-- The same, reading included files with `read`. -/
def parseFile {m : Type → Type} [Monad m] (t : Target) (read : String → m (Option String))
    (path src : String) : m (Except String TransUnit) :=
  (parseFileAsk t path src).go read []

end safecc.Front
