-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Grammar

/-!
# Which derivation is the right one

The grammar of C17 Annex A.2 (`safecc.Front.Grammar`) gives some programs more than one derivation:
`T * x;` is a declaration of `x` or a multiplication. The text of the standard chooses. `Scoped` says
which trees it means, and `Right` is the specification of the parser: a derivation of the tokens that
is `Scoped`.

* **Typedef names.** `typedef-name: identifier` is for an identifier that is a typedef name where it
  stands (§6.7.8p3), and `primary-expression: identifier` for another one (§6.5.1p2). What an
  identifier is follows from the declarations before it and their scopes (§6.2.1): `Scoped Γ t Γ'`
  reads the tree `t` from left to right, where `Γ` says it of each identifier before `t` and `Γ'`
  behind it.
* **Specifiers.** Where a list of specifiers has no type specifier yet, a typedef name belongs to it,
  and else it does not (§6.7.2p2, `oneType`).
* **Parameters.** "If, in a parameter declaration, an identifier can be treated either as a typedef
  name or as a parameter name, it shall be taken as a typedef name" (§6.7.6.3p11). It can be treated
  so where it stands directly behind a parenthesis, which then begins a parameter type list. What
  stands behind it does not matter, though one could read the sentence so. Where `T` is a
  typedef name:
  - `int f(int (T))` has a parameter without a name, a function of `T` that returns `int`;
  - `int f(int (T[3]))` too, a function of an array of `T`;
  - `int f(int T)` has a parameter with the name `T`: a list with `int` can have no typedef name;
  - `int f(int (*)(T))` has a parameter without a name, a pointer to a function of `T`; behind `(*)` no
    name can stand;
  - `int f(int (*T))` has a parameter with the name `T`: a parameter type list cannot begin with `*`.
* **`else`** belongs to the "lexically nearest preceding `if` that is allowed by the syntax"
  (§6.8.4.1p3), so the first substatement of an `if` with `else` does not end in one without. Here
  too, what stands behind the `else` does not matter.
* **Enumeration constants.** The grammar derives the use of one in two ways, as
  `primary-expression: identifier` and as `constant: enumeration-constant`. Both mean the same: the
  value of the constant, of type `int` (§6.4.4.3p2, §6.7.2.2p3), and what an identifier names is
  found by its scope in either case. `Scoped` has only the first, so that there is one derivation.
* **`_Atomic (`** begins a type specifier with a type name (§6.7.2.4p4), so an `_Atomic` directly before
  `(` is no type qualifier (`atomicParen`). `int _Atomic (x);` and `int *_Atomic (x);` have no derivation
  then: in the first one §6.7.2p2 allows no other specifier beside `int`, and none can follow the `*` of the
  second one. gcc and clang take both as declarations of `x` with a qualified type.

`safecc.Front.Scope.OneTree.right_unique`: these rules leave a program at most one derivation, so none is
missing. `parse` gives it (`parse_sound`).

`Scoped` does not say that an identifier in an expression is declared, nor any other constraint: they
have no part in the choice of the derivation, and the elaborator checks them.
-/

namespace safecc.Front.Scoping

open safecc.Front

/-- The ordinary identifiers that are declared in one scope so far, the last one first, and whether each
is declared as a typedef name. Tags, members and labels have name spaces of their own (§6.2.3p1) and are
not in it. -/
abbrev Scope := List (String × Bool)

/-- The scopes that contain a place of the program, the innermost first (§6.2.1p4). -/
abbrev Names := List Scope

/-- Whether `x` is a typedef name: what its innermost declaration says, which hides the others
(§6.2.1p4, §6.7.8p3). -/
def Names.typedef (Γ : Names) (x : String) : Bool :=
  match Γ.findSome? (·.lookup x) with
  | some b => b
  | none => false

/-- `x` is declared in the innermost scope, as a typedef name if `td`. -/
def Names.declare (x : String) (td : Bool) : Names → Names
  | s :: Γ => ((x, td) :: s) :: Γ
  | [] => [[(x, td)]]

/-- What is declared before a translation unit begins: `__builtin_va_list`, the type of `va_list` in
`<stdarg.h>` (§7.16). -/
def initial : Names := [[("__builtin_va_list", true)]]

/-! ## Parts of a declaration -/

mutual
/-- The identifier that a declarator declares (§6.7.6); an abstract declarator has none. -/
def nameOf : Tree → Option String
  | .leaf _ => none
  | .node .declarator ts => nameLast ts
  | .node .directDeclarator [.leaf (.ident x)] => some x
  | .node .directDeclarator (.leaf _ :: d :: _) => nameOf d
  | .node .directDeclarator (d :: _) => nameOf d
  | .node _ _ => none

/-- That of the last of the trees: a `declarator` has a `pointer` before its `direct-declarator`. -/
def nameLast : List Tree → Option String
  | [] => none
  | [d] => nameOf d
  | _ :: ts => nameLast ts
end

mutual
/-- Whether the identifier that a declarator declares stands directly behind a parenthesis; `b` says it of
the declarator. -/
def behindParen (b : Bool) : Tree → Bool
  | .leaf _ => false
  | .node .declarator ts => behindParenLast b ts
  | .node .directDeclarator [.leaf (.ident _)] => b
  | .node .directDeclarator (.leaf _ :: d :: _) => behindParen true d
  | .node .directDeclarator (d :: _) => behindParen b d
  | .node _ _ => false

/-- The same for the last of the trees; what stands before it is a `pointer`. -/
def behindParenLast (b : Bool) : List Tree → Bool
  | [] => false
  | [d] => behindParen b d
  | _ :: ts => behindParenLast false ts
end

mutual
/-- Whether a declarator is an identifier, perhaps in parentheses. -/
def isName : Tree → Bool
  | .leaf _ => false
  | .node .declarator [d] => isName d
  | .node .directDeclarator [.leaf (.ident _)] => true
  | .node .directDeclarator [.leaf _, d, _] => isName d
  | .node _ _ => false
end

/-- Whether a tree is an opening parenthesis. -/
def isParen : Tree → Bool
  | .leaf (.punct "(") => true
  | _ => false

/-- The specifiers of a `declaration-specifiers` or `specifier-qualifier-list` (§6.7, §6.7.2.1), each a
tree of `type-specifier`, `storage-class-specifier` and so on. -/
def specs : Tree → List Tree
  | .node _ [s] => [s]
  | .node _ [s, r] => s :: specs r
  | _ => []

/-- Whether a specifier is a type specifier (§6.7.2p1). -/
def isType : Tree → Bool
  | .node .typeSpecifier _ => true
  | _ => false

/-- Whether a specifier is a typedef name or an atomic type specifier (§6.7.2.4). -/
def standsAlone : Tree → Bool
  | .node .typeSpecifier [.node .typedefName _] => true
  | .node .typeSpecifier [.node .atomicTypeSpecifier _] => true
  | _ => false

/-- §6.7.2p2: "At least one type specifier shall be given", and in the lists that follow there a typedef
name or an atomic type specifier is the only one. The elaborator checks the lists of the others. -/
def oneType (t : Tree) : Bool :=
  match (specs t).filter isType with
  | [] => false
  | [_] => true
  | ss => !ss.any standsAlone

/-- Whether declaration specifiers have `typedef` (§6.7.8p3). -/
def hasTypedef (t : Tree) : Bool :=
  (specs t).any fun
    | .node .storageClassSpecifier [.leaf (.kw "typedef")] => true
    | _ => false

mutual
/-- Whether a statement ends in an `if` statement without `else`, to which an `else` behind the
statement would belong (§6.8.4.1p3). -/
def openIf : Tree → Bool
  | .leaf _ => false
  | .node .selectionStatement [.leaf (.kw "if"), _, _, _, _] => true
  | .node .selectionStatement ts => openIfLast ts
  | .node .statement ts => openIfLast ts
  | .node .labeledStatement ts => openIfLast ts
  | .node .iterationStatement ts => openIfLast ts
  | .node _ _ => false

/-- The same for the last of the trees. -/
def openIfLast : List Tree → Bool
  | [] => false
  | [t] => openIf t
  | _ :: ts => openIfLast ts
end

/-- Whether these are the parts of an `if` statement with `else` whose first substatement ends in one
without. -/
def dangling : List Tree → Bool
  | [.leaf (.kw "if"), _, _, _, s, _, _] => openIf s
  | _ => false

/-- Whether a tree is a statement. -/
def isStmt : Tree → Bool
  | .node .statement _ => true
  | _ => false

/-- Whether a node has no rule of its own in `Scoped`. A `declaration` or `struct-declaration` that is a
`_Static_assert` (§6.7.10) has none. -/
def plain : NT → List Tree → Bool
  | .typedefName, _ | .enumerationConstant, _ | .enumerator, _ | .initDeclaratorList, _
  | .initDeclarator, _ | .parameterDeclaration, _ | .typeName, _ | .identifierList, _
  | .parameterTypeList, _ | .compoundStatement, _ | .selectionStatement, _
  | .iterationStatement, _ | .functionDefinition, _ => false
  | .primaryExpression, [.leaf (.ident _)] => false
  | .constant, [.node .enumerationConstant _] => false
  | .declaration, ts | .structDeclaration, ts =>
    match ts with
    | [.node .staticAssertDeclaration _] => true
    | _ => false
  | _, _ => true

/-! ## The rules -/

mutual
/-- `Scoped Γ t Γ'`: where `Γ` holds before it, `t` is a tree that the standard means, and `Γ'` holds
behind it. -/
inductive Scoped : Names → Tree → Names → Prop
  | leaf {Γ : Names} {t : Token} : Scoped Γ (.leaf t) Γ
  /-- §6.7.8p3: a typedef name is an identifier that is declared as one. -/
  | typedefName {Γ : Names} {x : String} : Γ.typedef x = true →
      Scoped Γ (.node .typedefName [.leaf (.ident x)]) Γ
  /-- §6.5.1p2: an identifier that is an expression names an object or a function (or an enumeration
  constant). -/
  | name {Γ : Names} {x : String} : Γ.typedef x = false →
      Scoped Γ (.node .primaryExpression [.leaf (.ident x)]) Γ
  /-- §6.9.1p6: "An identifier declared as a typedef name shall not be redeclared as a parameter". -/
  | identifiers {Γ Γ' : Names} {ts : List Tree} : (∀ x, .leaf (.ident x) ∈ ts → Γ.typedef x = false) →
      ScopedList Γ ts Γ' → Scoped Γ (.node .identifierList ts) Γ'
  /-- §6.2.1p7: the scope of an enumeration constant begins behind its enumerator, with the value. -/
  | enumerator {Γ Γ' : Names} {x : String} {val : List Tree} : ScopedList Γ val Γ' →
      Scoped Γ (.node .enumerator (.node .enumerationConstant [.leaf (.ident x)] :: val))
        (Γ'.declare x false)
  /-- §6.7: the specifiers and the declarators, if there are any. -/
  | declaration {Γ Γ₁ Γ' : Names} {ss : Tree} {ds : List Tree} : oneType ss = true → Scoped Γ ss Γ₁ →
      InitsList (hasTypedef ss) Γ₁ ds Γ' → Scoped Γ (.node .declaration (ss :: ds)) Γ'
  /-- §6.7.2.1: a member is no ordinary identifier (§6.2.3p1), so its declaration declares none. -/
  | members {Γ Γ' : Names} {ss : Tree} {ds : List Tree} : oneType ss = true →
      ScopedList Γ (ss :: ds) Γ' → Scoped Γ (.node .structDeclaration (ss :: ds)) Γ'
  /-- §6.7.7. -/
  | typeName {Γ Γ' : Names} {ss : Tree} {d : List Tree} : oneType ss = true →
      ScopedList Γ (ss :: d) Γ' → Scoped Γ (.node .typeName (ss :: d)) Γ'
  /-- §6.7.6: a parameter with a name, which is in scope behind its declarator (§6.2.1p7). The condition
  on it is that of §6.7.6.3p11. -/
  | parameter {Γ Γ₁ Γ' : Names} {ss d : Tree} {x : String} : oneType ss = true → Scoped Γ ss Γ₁ →
      nameOf d = some x → (Γ₁.typedef x = true → behindParen false d = false) → Scoped Γ₁ d Γ' →
      Scoped Γ (.node .parameterDeclaration [ss, d]) (Γ'.declare x false)
  /-- §6.7.6: a parameter without a name. -/
  | unnamed {Γ Γ' : Names} {ss : Tree} {d : List Tree} : oneType ss = true →
      (∀ t ∈ d, nameOf t = none) → ScopedList Γ (ss :: d) Γ' →
      Scoped Γ (.node .parameterDeclaration (ss :: d)) Γ'
  /-- §6.2.1p4: the parameter type list of a function declarator is a scope. What is declared in it, `Γ'`,
  is not in scope behind it. -/
  | parameters {Γ Γ' : Names} {ts : List Tree} : ScopedList ([] :: Γ) ts Γ' →
      Scoped Γ (.node .parameterTypeList ts) Γ
  /-- §6.8.2p2: a compound statement is a block. -/
  | compound {Γ Γ' : Names} {ts : List Tree} : ScopedList ([] :: Γ) ts Γ' →
      Scoped Γ (.node .compoundStatement ts) Γ
  /-- §6.8.4p3: a selection statement is a block, and so are its substatements (`Parts`). -/
  | selection {Γ Γ' : Names} {ts : List Tree} : dangling ts = false → Parts ([] :: Γ) ts Γ' →
      Scoped Γ (.node .selectionStatement ts) Γ
  /-- §6.8.5p5: the same for an iteration statement. -/
  | iteration {Γ Γ' : Names} {ts : List Tree} : Parts ([] :: Γ) ts Γ' →
      Scoped Γ (.node .iterationStatement ts) Γ
  /-- §6.9.1. The function is declared behind its declarator (§6.2.1p7). What its parameter type list
  declares has block scope in the body, too (§6.2.1p4), where it hides the function; `body` has the
  declarations of the parameters of an identifier list (§6.9.1p6) before the compound statement. -/
  | function {Γ Γ₁ Γ₂ Γ' : Names} {ps : Scope} {ss d : Tree} {x : String} {body : List Tree} :
      oneType ss = true → Scoped Γ ss Γ₁ → Scoped Γ₁ d Γ₂ → nameOf d = some x →
      Params Γ₁ d ps → ScopedList (ps :: Γ₂.declare x false) body Γ' →
      Scoped Γ (.node .functionDefinition (ss :: d :: body)) (Γ₂.declare x false)
  /-- The parts of every other node, from left to right. -/
  | plain {Γ Γ' : Names} {x : NT} {ts : List Tree} : plain x ts = true → ScopedList Γ ts Γ' →
      Scoped Γ (.node x ts) Γ'

/-- Trees from left to right. -/
inductive ScopedList : Names → List Tree → Names → Prop
  | nil {Γ : Names} : ScopedList Γ [] Γ
  | cons {Γ Γ₁ Γ' : Names} {t : Tree} {ts : List Tree} : Scoped Γ t Γ₁ → ScopedList Γ₁ ts Γ' →
      ScopedList Γ (t :: ts) Γ'

/-- The parts of a selection or iteration statement. Each substatement is a block of its own; what the
other parts declare is in scope in those that follow. -/
inductive Parts : Names → List Tree → Names → Prop
  | nil {Γ : Names} : Parts Γ [] Γ
  | block {Γ Γ₁ Γ' : Names} {t : Tree} {ts : List Tree} : isStmt t = true → Scoped ([] :: Γ) t Γ₁ →
      Parts Γ ts Γ' → Parts Γ (t :: ts) Γ'
  | part {Γ Γ₁ Γ' : Names} {t : Tree} {ts : List Tree} : isStmt t = false → Scoped Γ t Γ₁ →
      Parts Γ₁ ts Γ' → Parts Γ (t :: ts) Γ'

/-- The declarators of a declaration, whose specifiers have `typedef` if `td`. Each declares its
identifier where it is complete: behind the declarator and before the initializer (§6.2.1p7). -/
inductive Inits : Bool → Names → Tree → Names → Prop
  | leaf {td : Bool} {Γ : Names} {t : Token} : Inits td Γ (.leaf t) Γ
  | list {td : Bool} {Γ Γ' : Names} {ts : List Tree} : InitsList td Γ ts Γ' →
      Inits td Γ (.node .initDeclaratorList ts) Γ'
  | declarator {td : Bool} {Γ Γ₁ Γ' : Names} {d : Tree} {x : String} {val : List Tree} : Scoped Γ d Γ₁ →
      nameOf d = some x → ScopedList (Γ₁.declare x td) val Γ' →
      Inits td Γ (.node .initDeclarator (d :: val)) Γ'

/-- `Inits` from left to right. -/
inductive InitsList : Bool → Names → List Tree → Names → Prop
  | nil {td : Bool} {Γ : Names} : InitsList td Γ [] Γ
  | cons {td : Bool} {Γ Γ₁ Γ' : Names} {t : Tree} {ts : List Tree} : Inits td Γ t Γ₁ →
      InitsList td Γ₁ ts Γ' → InitsList td Γ (t :: ts) Γ'

/-- `Params Γ d s`: `s` is the scope of the parameter type list that stands next to the identifier of the
declarator `d`, the parameters of the function that `d` declares (§6.9.1p2). It is empty if there is
none. Other parameter lists, as those of the function to which `d` returns a pointer, have scopes that
end in the declarator. -/
inductive Params : Names → Tree → Scope → Prop
  | leaf {Γ : Names} {t : Token} : Params Γ (.leaf t) []
  | here {Γ Γ' : Names} {d l r : Tree} {ts : List Tree} : isName d = true →
      ScopedList ([] :: Γ) ts Γ' →
      Params Γ (.node .directDeclarator [d, l, .node .parameterTypeList ts, r]) (Γ'.headD [])
  | none {Γ : Names} {d : Tree} {ts : List Tree} : isName d = true →
      (∀ l r us, ts ≠ [l, .node .parameterTypeList us, r]) →
      Params Γ (.node .directDeclarator (d :: ts)) []
  | outer {Γ : Names} {s : Scope} {d : Tree} {ts : List Tree} : isName d = false → isParen d = false →
      Params Γ d s → Params Γ (.node .directDeclarator (d :: ts)) s
  | paren {Γ : Names} {s : Scope} {d r : Tree} : Params Γ d s →
      Params Γ (.node .directDeclarator [.leaf (.punct "("), d, r]) s
  | declarator {Γ : Names} {s : Scope} {d : Tree} : Params Γ d s → Params Γ (.node .declarator [d]) s
  | pointer {Γ : Names} {s : Scope} {p d : Tree} : Params Γ d s → Params Γ (.node .declarator [p, d]) s
end

mutual
/-- The tokens of a tree from left to right, before `acc`, each with whether it is an `_Atomic` that is a
type qualifier (§6.7.3p1). -/
def atomics : Tree → List (Token × Bool) → List (Token × Bool)
  | .leaf t, acc => (t, false) :: acc
  | .node .typeQualifier [.leaf (.kw "_Atomic")], acc => (.kw "_Atomic", true) :: acc
  | .node _ ts, acc => atomicsList ts acc

/-- The same for trees from left to right. -/
def atomicsList : List Tree → List (Token × Bool) → List (Token × Bool)
  | [], acc => acc
  | t :: ts, acc => atomics t (atomicsList ts acc)
end

/-- Whether a marked token stands directly before a `(`. -/
def markedParen : List (Token × Bool) → Bool
  | (_, true) :: (.punct "(", _) :: _ => true
  | _ :: ts => markedParen ts
  | [] => false

/-- Whether an `_Atomic` directly before a `(` is a type qualifier in the tree. §6.7.2.4p4: "If the
`_Atomic` keyword is immediately followed by a left parenthesis, it is interpreted as a type specifier
(with a type name), not as a type qualifier." -/
def atomicParen (t : Tree) : Bool := markedParen (atomics t [])

/-- `t` is the derivation that the standard means for the tokens `ts` of a translation unit: one in the
grammar of Annex A.2, by the rules above. -/
def Right (ts : List Token) (t : Tree) : Prop :=
  Derives (.n .translationUnit) ts t ∧ (∃ Γ, Scoped initial t Γ) ∧ atomicParen t = false

end safecc.Front.Scoping
