-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Token

/-!
# The phrase structure grammar of C

The phrase structure grammar of C17 Annex A.2 (clauses 6.5 to 6.9), as a
table of productions (`rules`), and what it means for a string of tokens
to be derived from a nonterminal with a given derivation tree
(`Derives`). This is the specification of the parser
(`safecc.Front.Parse`): every production of Annex A.2 is here, also those
of constructs the parser does not accept yet.

* **Symbols.** A terminal is a class of tokens (`Term`): one keyword, one
  punctuator, or any identifier, integer constant, floating constant,
  character constant or string literal. The nonterminals (`NT`) have the
  names of the standard, in camel case.
* **Optional symbols.** The standard marks an optional symbol with the
  subscript "opt" (§6.1p1). A right-hand side here is a list of items,
  each a symbol or an optional symbol (`RhsItem`), and stands for the
  right-hand sides with each optional symbol present or absent
  (`alternatives`).
* **Derivations.** `Derives s ts t`: the tokens `ts` are derived from the
  symbol `s`, and `t` is the derivation tree. `Tree.check` decides whether
  a tree is a derivation tree, and `check_sound` proves it right; the
  parser's result is checked with it, so the parser's soundness does not
  depend on how the parser is written.

The lexical grammar (Annex A.1) is `safecc.Front.Lex` and
`safecc.Front.Token`; of it, only `constant` (§6.4.4) and
`enumeration-constant` (§6.4.4.3) are nonterminals here.
-/

namespace safecc.Front

/-- A class of tokens: a terminal symbol of the grammar. -/
inductive Term where
  /-- The keyword `s`. -/
  | kw (s : String)
  /-- The punctuator `s`. -/
  | punct (s : String)
  /-- `identifier` (§6.4.2.1). -/
  | ident
  /-- `integer-constant` (§6.4.4.1). -/
  | intConst
  /-- `floating-constant` (§6.4.4.2). -/
  | floatConst
  /-- `character-constant` (§6.4.4.4). -/
  | charConst
  /-- `string-literal` (§6.4.5). -/
  | string
  deriving DecidableEq, Repr, Inhabited

/-- Whether a token is of a class. -/
def Term.matches : Term → Token → Bool
  | .kw s, .kw s' => s == s'
  | .punct s, .punct s' => s == s'
  | .ident, .ident _ => true
  | .intConst, .int .. => true
  | .floatConst, .float _ => true
  | .charConst, .char .. => true
  | .string, .str .. => true
  | _, _ => false

/-- The nonterminals of Annex A.2, with `constant` and
`enumeration-constant` of A.1.5. -/
inductive NT where
  -- A.1.5
  | constant | enumerationConstant
  -- A.2.1 Expressions
  | primaryExpression | genericSelection | genericAssocList | genericAssociation
  | postfixExpression | argumentExpressionList | unaryExpression | unaryOperator
  | castExpression | multiplicativeExpression | additiveExpression | shiftExpression
  | relationalExpression | equalityExpression | andExpression | exclusiveOrExpression
  | inclusiveOrExpression | logicalAndExpression | logicalOrExpression
  | conditionalExpression | assignmentExpression | assignmentOperator | expression
  | constantExpression
  -- A.2.2 Declarations
  | declaration | declarationSpecifiers | initDeclaratorList | initDeclarator
  | storageClassSpecifier | typeSpecifier | structOrUnionSpecifier | structOrUnion
  | structDeclarationList | structDeclaration | specifierQualifierList
  | structDeclaratorList | structDeclarator | enumSpecifier | enumeratorList | enumerator
  | atomicTypeSpecifier | typeQualifier | functionSpecifier | alignmentSpecifier
  | declarator | directDeclarator | pointer | typeQualifierList | parameterTypeList
  | parameterList | parameterDeclaration | identifierList | typeName | abstractDeclarator
  | directAbstractDeclarator | typedefName | initializer | initializerList | designation
  | designatorList | designator | staticAssertDeclaration
  -- A.2.3 Statements
  | statement | labeledStatement | compoundStatement | blockItemList | blockItem
  | expressionStatement | selectionStatement | iterationStatement | jumpStatement
  -- A.2.4 External definitions
  | translationUnit | externalDeclaration | functionDefinition | declarationList
  deriving DecidableEq, Repr, Inhabited

/-- A grammar symbol: a terminal or a nonterminal. -/
inductive Sym where
  | t (c : Term)
  | n (x : NT)
  deriving DecidableEq, Repr, Inhabited

/-- An item of a right-hand side: a symbol, or an optional symbol (the
subscript "opt" of §6.1p1). -/
inductive RhsItem where
  | s (x : Sym)
  | o (x : Sym)
  deriving DecidableEq, Repr, Inhabited

/-- The right-hand sides a list of items stands for: each optional symbol
present or absent. -/
def alternatives : List RhsItem → List (List Sym)
  | [] => [[]]
  | .s x :: r => (alternatives r).map (x :: ·)
  | .o x :: r => (alternatives r).map (x :: ·) ++ alternatives r

namespace Rule

/-- The keyword `s`. -/
def K (s : String) : RhsItem := .s (.t (.kw s))
/-- The punctuator `s`. -/
def P (s : String) : RhsItem := .s (.t (.punct s))
/-- A terminal class. -/
def T (c : Term) : RhsItem := .s (.t c)
/-- A nonterminal. -/
def N (x : NT) : RhsItem := .s (.n x)
/-- An optional nonterminal. -/
def O (x : NT) : RhsItem := .o (.n x)
/-- An optional identifier. -/
def OId : RhsItem := .o (.t .ident)
/-- "one of" these keywords. -/
def oneOfK (l : List String) : List (List RhsItem) := l.map fun s => [K s]
/-- "one of" these punctuators. -/
def oneOfP (l : List String) : List (List RhsItem) := l.map fun s => [P s]

end Rule

open Rule in
/-- The productions of Annex A.2: the right-hand sides of each
nonterminal, in the order of the standard. -/
def rules : NT → List (List RhsItem)
  -- §6.4.4
  | .constant => [[T .intConst], [T .floatConst], [N .enumerationConstant], [T .charConst]]
  -- §6.4.4.3
  | .enumerationConstant => [[T .ident]]
  -- §6.5.1
  | .primaryExpression =>
    [[T .ident], [N .constant], [T .string], [P "(", N .expression, P ")"], [N .genericSelection]]
  -- §6.5.1.1
  | .genericSelection =>
    [[K "_Generic", P "(", N .assignmentExpression, P ",", N .genericAssocList, P ")"]]
  | .genericAssocList =>
    [[N .genericAssociation], [N .genericAssocList, P ",", N .genericAssociation]]
  | .genericAssociation =>
    [[N .typeName, P ":", N .assignmentExpression], [K "default", P ":", N .assignmentExpression]]
  -- §6.5.2
  | .postfixExpression =>
    [[N .primaryExpression],
     [N .postfixExpression, P "[", N .expression, P "]"],
     [N .postfixExpression, P "(", O .argumentExpressionList, P ")"],
     [N .postfixExpression, P ".", T .ident],
     [N .postfixExpression, P "->", T .ident],
     [N .postfixExpression, P "++"],
     [N .postfixExpression, P "--"],
     [P "(", N .typeName, P ")", P "{", N .initializerList, P "}"],
     [P "(", N .typeName, P ")", P "{", N .initializerList, P ",", P "}"]]
  | .argumentExpressionList =>
    [[N .assignmentExpression], [N .argumentExpressionList, P ",", N .assignmentExpression]]
  -- §6.5.3
  | .unaryExpression =>
    [[N .postfixExpression],
     [P "++", N .unaryExpression],
     [P "--", N .unaryExpression],
     [N .unaryOperator, N .castExpression],
     [K "sizeof", N .unaryExpression],
     [K "sizeof", P "(", N .typeName, P ")"],
     [K "_Alignof", P "(", N .typeName, P ")"]]
  | .unaryOperator => oneOfP ["&", "*", "+", "-", "~", "!"]
  -- §6.5.4
  | .castExpression => [[N .unaryExpression], [P "(", N .typeName, P ")", N .castExpression]]
  -- §6.5.5
  | .multiplicativeExpression =>
    [[N .castExpression],
     [N .multiplicativeExpression, P "*", N .castExpression],
     [N .multiplicativeExpression, P "/", N .castExpression],
     [N .multiplicativeExpression, P "%", N .castExpression]]
  -- §6.5.6
  | .additiveExpression =>
    [[N .multiplicativeExpression],
     [N .additiveExpression, P "+", N .multiplicativeExpression],
     [N .additiveExpression, P "-", N .multiplicativeExpression]]
  -- §6.5.7
  | .shiftExpression =>
    [[N .additiveExpression],
     [N .shiftExpression, P "<<", N .additiveExpression],
     [N .shiftExpression, P ">>", N .additiveExpression]]
  -- §6.5.8
  | .relationalExpression =>
    [[N .shiftExpression],
     [N .relationalExpression, P "<", N .shiftExpression],
     [N .relationalExpression, P ">", N .shiftExpression],
     [N .relationalExpression, P "<=", N .shiftExpression],
     [N .relationalExpression, P ">=", N .shiftExpression]]
  -- §6.5.9
  | .equalityExpression =>
    [[N .relationalExpression],
     [N .equalityExpression, P "==", N .relationalExpression],
     [N .equalityExpression, P "!=", N .relationalExpression]]
  -- §6.5.10
  | .andExpression => [[N .equalityExpression], [N .andExpression, P "&", N .equalityExpression]]
  -- §6.5.11
  | .exclusiveOrExpression =>
    [[N .andExpression], [N .exclusiveOrExpression, P "^", N .andExpression]]
  -- §6.5.12
  | .inclusiveOrExpression =>
    [[N .exclusiveOrExpression], [N .inclusiveOrExpression, P "|", N .exclusiveOrExpression]]
  -- §6.5.13
  | .logicalAndExpression =>
    [[N .inclusiveOrExpression], [N .logicalAndExpression, P "&&", N .inclusiveOrExpression]]
  -- §6.5.14
  | .logicalOrExpression =>
    [[N .logicalAndExpression], [N .logicalOrExpression, P "||", N .logicalAndExpression]]
  -- §6.5.15
  | .conditionalExpression =>
    [[N .logicalOrExpression],
     [N .logicalOrExpression, P "?", N .expression, P ":", N .conditionalExpression]]
  -- §6.5.16
  | .assignmentExpression =>
    [[N .conditionalExpression],
     [N .unaryExpression, N .assignmentOperator, N .assignmentExpression]]
  | .assignmentOperator =>
    oneOfP ["=", "*=", "/=", "%=", "+=", "-=", "<<=", ">>=", "&=", "^=", "|="]
  -- §6.5.17
  | .expression => [[N .assignmentExpression], [N .expression, P ",", N .assignmentExpression]]
  -- §6.6
  | .constantExpression => [[N .conditionalExpression]]
  -- §6.7
  | .declaration =>
    [[N .declarationSpecifiers, O .initDeclaratorList, P ";"], [N .staticAssertDeclaration]]
  | .declarationSpecifiers =>
    [[N .storageClassSpecifier, O .declarationSpecifiers],
     [N .typeSpecifier, O .declarationSpecifiers],
     [N .typeQualifier, O .declarationSpecifiers],
     [N .functionSpecifier, O .declarationSpecifiers],
     [N .alignmentSpecifier, O .declarationSpecifiers]]
  | .initDeclaratorList => [[N .initDeclarator], [N .initDeclaratorList, P ",", N .initDeclarator]]
  | .initDeclarator => [[N .declarator], [N .declarator, P "=", N .initializer]]
  -- §6.7.1
  | .storageClassSpecifier =>
    oneOfK ["typedef", "extern", "static", "_Thread_local", "auto", "register"]
  -- §6.7.2
  | .typeSpecifier =>
    oneOfK ["void", "char", "short", "int", "long", "float", "double", "signed", "unsigned",
      "_Bool", "_Complex"] ++
    [[N .atomicTypeSpecifier], [N .structOrUnionSpecifier], [N .enumSpecifier], [N .typedefName]]
  -- §6.7.2.1
  | .structOrUnionSpecifier =>
    [[N .structOrUnion, OId, P "{", N .structDeclarationList, P "}"], [N .structOrUnion, T .ident]]
  | .structOrUnion => oneOfK ["struct", "union"]
  | .structDeclarationList =>
    [[N .structDeclaration], [N .structDeclarationList, N .structDeclaration]]
  | .structDeclaration =>
    [[N .specifierQualifierList, O .structDeclaratorList, P ";"], [N .staticAssertDeclaration]]
  | .specifierQualifierList =>
    [[N .typeSpecifier, O .specifierQualifierList],
     [N .typeQualifier, O .specifierQualifierList],
     [N .alignmentSpecifier, O .specifierQualifierList]]
  | .structDeclaratorList =>
    [[N .structDeclarator], [N .structDeclaratorList, P ",", N .structDeclarator]]
  | .structDeclarator => [[N .declarator], [O .declarator, P ":", N .constantExpression]]
  -- §6.7.2.2
  | .enumSpecifier =>
    [[K "enum", OId, P "{", N .enumeratorList, P "}"],
     [K "enum", OId, P "{", N .enumeratorList, P ",", P "}"],
     [K "enum", T .ident]]
  | .enumeratorList => [[N .enumerator], [N .enumeratorList, P ",", N .enumerator]]
  | .enumerator =>
    [[N .enumerationConstant], [N .enumerationConstant, P "=", N .constantExpression]]
  -- §6.7.2.4
  | .atomicTypeSpecifier => [[K "_Atomic", P "(", N .typeName, P ")"]]
  -- §6.7.3
  -- `__counted_by ( identifier )` is safecc's: it says of a parameter of
  -- pointer type that it points to as many elements as the parameter
  -- named (an extension, §J.5; the spelling is that of clang's
  -- `-fbounds-safety`)
  | .typeQualifier =>
    oneOfK ["const", "restrict", "volatile", "_Atomic"] ++
      [[K "__counted_by", P "(", T .ident, P ")"]]
  -- §6.7.4
  | .functionSpecifier => oneOfK ["inline", "_Noreturn"]
  -- §6.7.5
  | .alignmentSpecifier =>
    [[K "_Alignas", P "(", N .typeName, P ")"], [K "_Alignas", P "(", N .constantExpression, P ")"]]
  -- §6.7.6
  | .declarator => [[O .pointer, N .directDeclarator]]
  | .directDeclarator =>
    [[T .ident],
     [P "(", N .declarator, P ")"],
     [N .directDeclarator, P "[", O .typeQualifierList, O .assignmentExpression, P "]"],
     [N .directDeclarator, P "[", K "static", O .typeQualifierList, N .assignmentExpression, P "]"],
     [N .directDeclarator, P "[", N .typeQualifierList, K "static", N .assignmentExpression, P "]"],
     [N .directDeclarator, P "[", O .typeQualifierList, P "*", P "]"],
     [N .directDeclarator, P "(", N .parameterTypeList, P ")"],
     [N .directDeclarator, P "(", O .identifierList, P ")"]]
  | .pointer => [[P "*", O .typeQualifierList], [P "*", O .typeQualifierList, N .pointer]]
  | .typeQualifierList => [[N .typeQualifier], [N .typeQualifierList, N .typeQualifier]]
  | .parameterTypeList => [[N .parameterList], [N .parameterList, P ",", P "..."]]
  | .parameterList =>
    [[N .parameterDeclaration], [N .parameterList, P ",", N .parameterDeclaration]]
  | .parameterDeclaration =>
    [[N .declarationSpecifiers, N .declarator], [N .declarationSpecifiers, O .abstractDeclarator]]
  | .identifierList => [[T .ident], [N .identifierList, P ",", T .ident]]
  -- §6.7.7
  | .typeName => [[N .specifierQualifierList, O .abstractDeclarator]]
  | .abstractDeclarator => [[N .pointer], [O .pointer, N .directAbstractDeclarator]]
  | .directAbstractDeclarator =>
    [[P "(", N .abstractDeclarator, P ")"],
     [O .directAbstractDeclarator, P "[", O .typeQualifierList, O .assignmentExpression, P "]"],
     [O .directAbstractDeclarator, P "[", K "static", O .typeQualifierList,
       N .assignmentExpression, P "]"],
     [O .directAbstractDeclarator, P "[", N .typeQualifierList, K "static",
       N .assignmentExpression, P "]"],
     [O .directAbstractDeclarator, P "[", P "*", P "]"],
     [O .directAbstractDeclarator, P "(", O .parameterTypeList, P ")"]]
  -- §6.7.8
  | .typedefName => [[T .ident]]
  -- §6.7.9
  | .initializer =>
    [[N .assignmentExpression],
     [P "{", N .initializerList, P "}"],
     [P "{", N .initializerList, P ",", P "}"]]
  | .initializerList =>
    [[O .designation, N .initializer], [N .initializerList, P ",", O .designation, N .initializer]]
  | .designation => [[N .designatorList, P "="]]
  | .designatorList => [[N .designator], [N .designatorList, N .designator]]
  | .designator => [[P "[", N .constantExpression, P "]"], [P ".", T .ident]]
  -- §6.7.10
  | .staticAssertDeclaration =>
    [[K "_Static_assert", P "(", N .constantExpression, P ",", T .string, P ")", P ";"]]
  -- §6.8
  | .statement =>
    [[N .labeledStatement], [N .compoundStatement], [N .expressionStatement],
     [N .selectionStatement], [N .iterationStatement], [N .jumpStatement]]
  -- §6.8.1
  | .labeledStatement =>
    [[T .ident, P ":", N .statement],
     [K "case", N .constantExpression, P ":", N .statement],
     [K "default", P ":", N .statement]]
  -- §6.8.2
  | .compoundStatement => [[P "{", O .blockItemList, P "}"]]
  | .blockItemList => [[N .blockItem], [N .blockItemList, N .blockItem]]
  | .blockItem => [[N .declaration], [N .statement]]
  -- §6.8.3
  | .expressionStatement => [[O .expression, P ";"]]
  -- §6.8.4
  | .selectionStatement =>
    [[K "if", P "(", N .expression, P ")", N .statement],
     [K "if", P "(", N .expression, P ")", N .statement, K "else", N .statement],
     [K "switch", P "(", N .expression, P ")", N .statement]]
  -- §6.8.5
  | .iterationStatement =>
    [[K "while", P "(", N .expression, P ")", N .statement],
     [K "do", N .statement, K "while", P "(", N .expression, P ")", P ";"],
     [K "for", P "(", O .expression, P ";", O .expression, P ";", O .expression, P ")",
       N .statement],
     [K "for", P "(", N .declaration, O .expression, P ";", O .expression, P ")", N .statement]]
  -- §6.8.6
  | .jumpStatement =>
    [[K "goto", T .ident, P ";"], [K "continue", P ";"], [K "break", P ";"],
     [K "return", O .expression, P ";"]]
  -- §6.9
  | .translationUnit => [[N .externalDeclaration], [N .translationUnit, N .externalDeclaration]]
  | .externalDeclaration => [[N .functionDefinition], [N .declaration]]
  -- §6.9.1
  | .functionDefinition =>
    [[N .declarationSpecifiers, N .declarator, O .declarationList, N .compoundStatement]]
  | .declarationList => [[N .declaration], [N .declarationList, N .declaration]]

/-- The right-hand sides of a nonterminal, optional symbols expanded. -/
def prods (x : NT) : List (List Sym) := (rules x).flatMap alternatives

/-- All nonterminals. -/
def NT.all : List NT := (List.range 81).map NT.ofNat

/-- `prods` of each nonterminal. -/
def prodsTable : Array (List (List Sym)) := (NT.all.map prods).toArray

/-- `prods`, looked up. -/
def prodsFast (x : NT) : List (List Sym) := prodsTable[x.ctorIdx]?.getD []

/-- The compiled check of a tree (`Tree.wf`) asks for the productions at each node: they are computed once. -/
@[csimp] theorem prods_eq_fast : @prods = @prodsFast := by
  funext x; cases x <;> rfl

/-! ## Derivations -/

/-- A derivation tree: a token at each leaf, and at each inner node a
nonterminal and the trees of the symbols of one of its right-hand sides. -/
inductive Tree where
  | leaf (t : Token)
  | node (x : NT) (kids : List Tree)
  deriving Inhabited

mutual
/-- `Derives s ts t`: the symbol `s` derives the tokens `ts`, with
derivation tree `t` (§6.1: a terminal derives a token of its class; a
nonterminal derives what the symbols of one of its right-hand sides
derive, in order). -/
inductive Derives : Sym → List Token → Tree → Prop
  | leaf {c : Term} {t : Token} : c.matches t = true → Derives (.t c) [t] (.leaf t)
  | node {x : NT} {rhs : List Sym} {ts : List Token} {kids : List Tree} :
    rhs ∈ prods x → DerivesList rhs ts kids → Derives (.n x) ts (.node x kids)

/-- A list of symbols derives the concatenation of what its symbols
derive. -/
inductive DerivesList : List Sym → List Token → List Tree → Prop
  | nil : DerivesList [] [] []
  | cons {s : Sym} {ss : List Sym} {ts ts' : List Token} {t : Tree} {kids : List Tree} :
    Derives s ts t → DerivesList ss ts' kids → DerivesList (s :: ss) (ts ++ ts') (t :: kids)
end

mutual
/-- The tokens at the leaves of a tree, from left to right, before `acc`. -/
def Tree.yieldAcc : Tree → List Token → List Token
  | .leaf t, acc => t :: acc
  | .node _ kids, acc => Tree.yieldAccList kids acc

def Tree.yieldAccList : List Tree → List Token → List Token
  | [], acc => acc
  | t :: ts, acc => t.yieldAcc (Tree.yieldAccList ts acc)
end

/-- The tokens at the leaves of a tree, from left to right. -/
def Tree.yield (t : Tree) : List Token := t.yieldAcc []

/-- Whether the root of a tree is a symbol: a token of the terminal's
class, or a node of the nonterminal. -/
def Tree.root : Sym → Tree → Bool
  | .t c, .leaf t => c.matches t
  | .n x, .node y _ => x == y
  | _, _ => false

/-- Whether the roots of trees are the symbols of a right-hand side. -/
def Tree.roots : List Sym → List Tree → Bool
  | [], [] => true
  | s :: ss, t :: ts => t.root s && Tree.roots ss ts
  | _, _ => false

mutual
/-- Whether every node of a tree is made by a production: the roots of
its children are the symbols of a right-hand side of its nonterminal.
Each node is looked at once. -/
def Tree.wf : Tree → Bool
  | .leaf _ => true
  | .node x kids => (prods x).any (Tree.roots · kids) && Tree.wfList kids

def Tree.wfList : List Tree → Bool
  | [] => true
  | t :: ts => t.wf && Tree.wfList ts
end

/-- Whether a tree is a derivation tree from a symbol. -/
def Tree.check (s : Sym) (t : Tree) : Bool := t.root s && t.wf

mutual
theorem Tree.yieldAcc_eq (t : Tree) (acc : List Token) : t.yieldAcc acc = t.yield ++ acc := by
  cases t with
  | leaf t => simp [Tree.yield, Tree.yieldAcc]
  | node x kids =>
    simp only [Tree.yield, Tree.yieldAcc]
    rw [Tree.yieldAccList_eq kids acc]

theorem Tree.yieldAccList_eq (ts : List Tree) (acc : List Token) :
    Tree.yieldAccList ts acc = Tree.yieldAccList ts [] ++ acc := by
  cases ts with
  | nil => simp [Tree.yieldAccList]
  | cons t ts =>
    simp only [Tree.yieldAccList]
    rw [Tree.yieldAcc_eq t (Tree.yieldAccList ts acc), Tree.yieldAcc_eq t (Tree.yieldAccList ts []),
      Tree.yieldAccList_eq ts acc, List.append_assoc]
end

mutual
theorem Tree.wf_sound (s : Sym) (t : Tree) (hr : t.root s = true) (h : t.wf = true) :
    Derives s t.yield t := by
  cases t with
  | leaf tk =>
    cases s with
    | t c => exact .leaf (by simpa [Tree.root] using hr)
    | n x => simp [Tree.root] at hr
  | node y kids =>
    cases s with
    | t c => simp [Tree.root] at hr
    | n x =>
      simp only [Tree.root, beq_iff_eq] at hr
      subst hr
      simp only [Tree.wf, Bool.and_eq_true, List.any_eq_true] at h
      obtain ⟨⟨rhs, hm, hs⟩, hk⟩ := h
      exact .node hm (Tree.wfList_sound rhs kids hs hk)

theorem Tree.wfList_sound (ss : List Sym) (ts : List Tree) (hr : Tree.roots ss ts = true)
    (h : Tree.wfList ts = true) : DerivesList ss (Tree.yieldAccList ts []) ts := by
  cases ts with
  | nil =>
    cases ss with
    | nil => exact .nil
    | cons s ss => simp [Tree.roots] at hr
  | cons t ts =>
    cases ss with
    | nil => simp [Tree.roots] at hr
    | cons s ss =>
      simp only [Tree.roots, Bool.and_eq_true] at hr
      simp only [Tree.wfList, Bool.and_eq_true] at h
      simp only [Tree.yieldAccList]
      rw [Tree.yieldAcc_eq]
      exact .cons (Tree.wf_sound s t hr.1 h.1) (Tree.wfList_sound ss ts hr.2 h.2)
end

/-- A tree that passes the check is a derivation tree of its leaves. -/
theorem Tree.check_sound (s : Sym) (t : Tree) (h : t.check s = true) : Derives s t.yield t := by
  simp only [Tree.check, Bool.and_eq_true] at h
  exact Tree.wf_sound s t h.1 h.2

/-! ## Printing derivation trees -/

/-- The name of a nonterminal as the standard writes it. -/
def NT.name (x : NT) : String :=
  if x = .staticAssertDeclaration then "static_assert-declaration" else
  let s := (toString (repr x)).splitOn "." |>.getLastD ""
  String.ofList (s.toList.flatMap fun c => if c.isUpper then ['-', c.toLower] else [c])

mutual
/-- A derivation tree as text: `(nonterminal child ...)`. A node with one
child that is a node is not shown (the chain productions, such as an
`additive-expression` that is a `multiplicative-expression`). -/
def Tree.render : Tree → String
  | .leaf t => t.show
  | .node _ [.node y kids] => Tree.render (.node y kids)
  | .node x kids => "(" ++ x.name ++ Tree.renderList kids ++ ")"

def Tree.renderList : List Tree → String
  | [] => ""
  | t :: ts => " " ++ t.render ++ Tree.renderList ts
end

end safecc.Front
