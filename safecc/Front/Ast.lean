-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Grammar

/-!
# The surface syntax of C

The syntax trees the parser builds (`safecc.Front.Parse`) and the
elaborator reads: C as it is written, before any meaning is given to it.
Each tree stands for one derivation in the grammar of C17 Annex A.2
(`safecc.Front.Grammar`), which the functions named `tree` give: so a
syntax tree records the parentheses, the order of the declaration
specifiers and the trailing commas of the source, and its leaves are the
tokens of the source, in order.

The trees are smaller than the derivations in three ways.

* An expression that is derived through the chain of productions from
  `expression` down to `primary-expression` (§6.5) is one node; the chain
  is put back by `Expr.at`.
* The lists the grammar defines by left recursion (`argument-expression-list`,
  `block-item-list`, ...) are Lean lists (`leftList`).
* A declarator and an abstract declarator (§6.7.6, §6.7.7) are one type,
  `Declarator`, whose innermost part is an identifier or nothing.

Not every syntax tree stands for a derivation: for example `a + b` as the
left operand of `*` without parentheses does not. `Tree.check` tells, and
the parser checks its result with it.

Constructs of Annex A.2 that have no syntax tree yet: `_Atomic ( type-name )` (§6.7.2.4), `static` and `*` in
array declarators (§6.7.6.2), and
identifier lists and declaration lists in function declarators and
definitions (§6.7.6.3, §6.9.1), except the empty list `()`.
-/

namespace safecc.Front.Ast

open safecc.Front

/-! ## Operators and the levels of expressions -/

/-- The binary operators of §6.5.5 to §6.5.14. -/
inductive BinOp where
  | mul | div | rem | add | sub | shl | shr | lt | gt | le | ge | eq | ne
  | band | bxor | bor | land | lor
  deriving DecidableEq, Repr, Inhabited

/-- The punctuator of a binary operator. -/
def BinOp.sym : BinOp → String
  | .mul => "*" | .div => "/" | .rem => "%" | .add => "+" | .sub => "-"
  | .shl => "<<" | .shr => ">>" | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">="
  | .eq => "==" | .ne => "!=" | .band => "&" | .bxor => "^" | .bor => "|"
  | .land => "&&" | .lor => "||"

/-- The binary operators. -/
def BinOp.all : List BinOp :=
  [.mul, .div, .rem, .add, .sub, .shl, .shr, .lt, .gt, .le, .ge, .eq, .ne, .band, .bxor, .bor,
   .land, .lor]

/-- The nonterminals of expressions, from `expression` (level 0) to
`primary-expression` (level 16): each has a production that makes it the
next one (§6.5.1 to §6.5.17). -/
def levelNT : Nat → NT
  | 0 => .expression | 1 => .assignmentExpression | 2 => .conditionalExpression
  | 3 => .logicalOrExpression | 4 => .logicalAndExpression | 5 => .inclusiveOrExpression
  | 6 => .exclusiveOrExpression | 7 => .andExpression | 8 => .equalityExpression
  | 9 => .relationalExpression | 10 => .shiftExpression | 11 => .additiveExpression
  | 12 => .multiplicativeExpression | 13 => .castExpression | 14 => .unaryExpression
  | 15 => .postfixExpression | _ => .primaryExpression

/-- The level of the nonterminal whose production a binary operator is in. -/
def BinOp.level : BinOp → Nat
  | .mul | .div | .rem => 12
  | .add | .sub => 11
  | .shl | .shr => 10
  | .lt | .gt | .le | .ge => 9
  | .eq | .ne => 8
  | .band => 7 | .bxor => 6 | .bor => 5 | .land => 4 | .lor => 3

/-! ## Syntax trees -/

mutual
/-- Expressions (§6.5). -/
inductive Expr where
  /-- An identifier (§6.5.1). -/
  | ident (x : String)
  /-- An integer, floating or character constant (§6.5.1). -/
  | const (t : Token)
  /-- A string literal (§6.5.1). -/
  | string (t : Token)
  /-- `( e )` (§6.5.1). -/
  | paren (e : Expr)
  /-- `_Generic ( c , assocs )` (§6.5.1.1). -/
  | generic (c : Expr) (assocs : List GenericAssoc)
  /-- `a [ i ]` (§6.5.2.1). -/
  | index (a i : Expr)
  /-- `f ( args )` (§6.5.2.2). -/
  | call (f : Expr) (args : List Expr)
  /-- `e . f`, or `e -> f` (§6.5.2.3). -/
  | member (e : Expr) (arrow : Bool) (f : String)
  /-- `e ++`, or `e --` (§6.5.2.4). -/
  | postfix (dec : Bool) (e : Expr)
  /-- `( t ) { items }`, with a comma before the brace or not (§6.5.2.5). -/
  | compound (t : TypeName) (items : List InitItem) (comma : Bool)
  /-- `++ e`, or `-- e` (§6.5.3.1). -/
  | prefix (dec : Bool) (e : Expr)
  /-- A unary operator `&`, `*`, `+`, `-`, `~` or `!` and its operand
  (§6.5.3.2, §6.5.3.3). -/
  | unary (op : String) (e : Expr)
  /-- `sizeof e` (§6.5.3.4). -/
  | sizeofE (e : Expr)
  /-- `sizeof ( t )` (§6.5.3.4). -/
  | sizeofT (t : TypeName)
  /-- `_Alignof ( t )` (§6.5.3.4). -/
  | alignofT (t : TypeName)
  /-- `( t ) e` (§6.5.4). -/
  | cast (t : TypeName) (e : Expr)
  /-- `a op b` (§6.5.5 to §6.5.14). -/
  | binary (op : BinOp) (a b : Expr)
  /-- `c ? a : b` (§6.5.15). -/
  | cond (c a b : Expr)
  /-- `l op r` for an assignment operator (§6.5.16). -/
  | assign (op : String) (l r : Expr)
  /-- `a , b` (§6.5.17). -/
  | comma (a b : Expr)
  /-- The arguments `as` of a call after those for the parameters of a
  function that takes a variable number of them (§6.5.2.2p7), as one
  argument, and the name `x` of the object that keeps them for the called
  function (§7.16p3). There is no syntax for it: the parser gives the
  arguments of a call as they are written, and `nameUnit` puts it in their
  place. -/
  | trailing (x : String) (as : List Expr)

/-- A generic association (§6.5.1.1): a type name, or `default`, and an
expression. -/
inductive GenericAssoc where
  | mk (t : Option TypeName) (e : Expr)

/-- A type name (§6.7.7): a specifier-qualifier list and an abstract
declarator, which may be empty. -/
inductive TypeName where
  | mk (specs : List Spec) (d : Declarator)

/-- A declaration specifier (§6.7), or an element of a
specifier-qualifier list (§6.7.2.1). -/
inductive Spec where
  /-- A storage-class specifier (§6.7.1). -/
  | storage (kw : String)
  /-- A type specifier that is a keyword (§6.7.2). -/
  | prim (kw : String)
  /-- A type qualifier (§6.7.3). -/
  | qual (kw : String)
  /-- A function specifier (§6.7.4). -/
  | func (kw : String)
  /-- `struct` or `union`, a tag or none, and the member declarations in
  braces (§6.7.2.1). -/
  | su (union : Bool) (tag : Option String) (members : List StructDecl)
  /-- `struct` or `union` and a tag (§6.7.2.1, §6.7.2.3). -/
  | suRef (union : Bool) (tag : String)
  /-- `enum`, a tag or none, and the enumerators in braces, with a
  trailing comma or not (§6.7.2.2). -/
  | enum (tag : Option String) (items : List Enumerator) (comma : Bool)
  /-- `enum` and a tag (§6.7.2.2, §6.7.2.3). -/
  | enumRef (tag : String)
  /-- A typedef name (§6.7.8). -/
  | typedefName (x : String)
  /-- `_Alignas ( t )` (§6.7.5). -/
  | alignasT (t : TypeName)
  /-- `_Alignas ( e )` (§6.7.5). -/
  | alignasE (e : Expr)

/-- A member declaration of a structure or union (§6.7.2.1). -/
inductive StructDecl where
  | field (specs : List Spec) (ds : List StructDeclarator)
  /-- `_Static_assert ( e , msg ) ;` (§6.7.10). -/
  | assert (e : Expr) (msg : Token)

/-- A member's declarator, with the width of a bit-field or none; with a
width the declarator may be empty (§6.7.2.1). -/
inductive StructDeclarator where
  | mk (d : Declarator) (width : Option Expr)

/-- An enumerator, with its value or none (§6.7.2.2). -/
inductive Enumerator where
  | mk (x : String) (v : Option Expr)

/-- A declarator or an abstract declarator (§6.7.6, §6.7.7): its
pointers, each with its type qualifiers, in the order of the source, and
the direct declarator. -/
inductive Declarator where
  | mk (ptrs : List (List String)) (d : DirectDecl)

/-- A direct declarator or a direct abstract declarator (§6.7.6, §6.7.7). -/
inductive DirectDecl where
  /-- Nothing: the innermost part of an abstract declarator. -/
  | none
  /-- The identifier that is declared. -/
  | ident (x : String)
  /-- `( d )`. -/
  | paren (d : Declarator)
  /-- `d [ quals size ]` (§6.7.6.2). `static` is among the qualifiers,
  first or last, as in the source. -/
  | array (d : DirectDecl) (quals : List String) (size : Option Expr)
  /-- `d ( params )`, with `, ...` or not; no parameters stand for
  `d ( )` (§6.7.6.3). -/
  | func (d : DirectDecl) (params : List Param) (variadic : Bool)
  -- an identifier list (`d ( a , b )`, §6.7.6) is kept as parameters
  -- without declaration specifiers

/-- A parameter declaration (§6.7.6.3): its declarator may be abstract. -/
inductive Param where
  | mk (specs : List Spec) (d : Declarator)

/-- An initializer (§6.7.9). -/
inductive Init where
  | expr (e : Expr)
  /-- `{ items }`, with a comma before the brace or not. -/
  | list (items : List InitItem) (comma : Bool)

/-- An initializer with its designators, if any (§6.7.9). -/
inductive InitItem where
  | mk (desig : List Designator) (i : Init)

/-- A designator: `[ e ]` or `. x` (§6.7.9). -/
inductive Designator where
  | index (e : Expr)
  | field (x : String)
end

instance : Inhabited Expr := ⟨.ident ""⟩
instance : Inhabited DirectDecl := ⟨.none⟩
instance : Inhabited Declarator := ⟨.mk [] .none⟩
instance : Inhabited TypeName := ⟨.mk [] default⟩
instance : Inhabited Init := ⟨.expr default⟩

/-- A declarator and its initializer, if any (§6.7). -/
structure InitDeclarator where
  d : Declarator
  init : Option Init

/-- A declaration (§6.7). -/
inductive Decl where
  | decl (specs : List Spec) (ds : List InitDeclarator)
  /-- `_Static_assert ( e , msg ) ;` (§6.7.10). -/
  | assert (e : Expr) (msg : Token)

mutual
/-- Statements (§6.8). -/
inductive Stmt where
  /-- `l : s` (§6.8.1). -/
  | labeled (l : String) (s : Stmt)
  /-- `case e : s` (§6.8.1). -/
  | case (e : Expr) (s : Stmt)
  /-- `default : s` (§6.8.1). -/
  | default (s : Stmt)
  /-- `{ items }` (§6.8.2). -/
  | compound (items : List BlockItem)
  /-- `e ;`, or `;` (§6.8.3). -/
  | expr (e : Option Expr)
  /-- `if ( c ) t` (§6.8.4.1). -/
  | ifThen (c : Expr) (t : Stmt)
  /-- `if ( c ) t else e` (§6.8.4.1). -/
  | ifElse (c : Expr) (t e : Stmt)
  /-- `switch ( c ) s` (§6.8.4.2). -/
  | switch (c : Expr) (s : Stmt)
  /-- `while ( c ) s` (§6.8.5.1). -/
  | while (c : Expr) (s : Stmt)
  /-- `do s while ( c ) ;` (§6.8.5.2). -/
  | doWhile (s : Stmt) (c : Expr)
  /-- `for ( init ; c ; step ) s` (§6.8.5.3). -/
  | for (init c step : Option Expr) (s : Stmt)
  /-- `for ( d c ; step ) s`, where the declaration `d` ends in `;`
  (§6.8.5.3). -/
  | forDecl (d : Decl) (c step : Option Expr) (s : Stmt)
  /-- `goto l ;` (§6.8.6.1). -/
  | goto (l : String)
  /-- `continue ;` (§6.8.6.2). -/
  | continue
  /-- `break ;` (§6.8.6.3). -/
  | break
  /-- `return e ;`, or `return ;` (§6.8.6.4). -/
  | return (e : Option Expr)

/-- A block item (§6.8.2), with the line of its first token, for
messages. -/
inductive BlockItem where
  | decl (line : Nat) (d : Decl)
  | stmt (line : Nat) (s : Stmt)
end

instance : Inhabited Stmt := ⟨.break⟩

/-- An external declaration (§6.9): a function definition, with the block
items of its body (§6.9.1), or a declaration; with the line of its first
token, for messages. -/
inductive ExtDecl where
  /-- `kr` is the declaration list of a definition with an identifier
  list (§6.9.1p6). -/
  | fn (line : Nat) (specs : List Spec) (d : Declarator) (kr : List Decl) (body : List BlockItem)
  | decl (line : Nat) (d : Decl)

/-- A translation unit (§6.9). -/
abbrev TransUnit := List ExtDecl

/-- The width `w` of a bit-field whose unit a volatile access takes as a whole: the
translator marks it so in every structure and union type of a program that may access a
bit-field as a volatile object (`safecc.Front.Units`). No program can write
the operator. -/
def unitWidth (w : Expr) : Expr := .unary ".unit" w

/-- The width that `unitWidth` marks, and whether it does. -/
def widthOf : Expr → Bool × Expr
  | .unary ".unit" w => (true, w)
  | w => (false, w)

/-- The callee `f` of a call of a function whose definition has an identifier list
(§6.9.1p6), which the translator writes with a prototype (`safecc.Front.Rewrite`,
`oldUnit`): a call without a prototype in scope is undefined unless the promoted
types of its arguments are those of the parameters (§6.5.2.2p6). No program can write
the operator. -/
def oldCallee (f : Expr) : Expr := .unary ".old" f

/-- Whether `oldCallee` marks the callee of a call, and the callee without the mark. -/
def oldFn : Expr → Bool × Expr
  | .unary ".old" f => (true, f)
  | f => (false, f)

/-- The identifier that each function definition declares as an array of the
characters of the function's name (§6.4.2.2p1, `funcUnit`). It is reserved
(§7.1.3p1): the parser rejects a program that declares it. -/
def funcName : String := "__func__"

/-! ## The derivation a syntax tree stands for -/

/-- The leaf of a keyword. -/
def kw (s : String) : Tree := .leaf (.kw s)
/-- The leaf of a punctuator. -/
def pt (s : String) : Tree := .leaf (.punct s)
/-- The leaf of an identifier. -/
def idt (x : String) : Tree := .leaf (.ident x)
/-- The leaf of an optional identifier. -/
def idOpt : Option String → List Tree
  | some x => [idt x]
  | .none => []

/-- `[t]` if `b`, else nothing. -/
def optIf (b : Bool) (t : Tree) : List Tree := if b then [t] else []

/-- A list that the grammar defines by left recursion, `list: item` and
`list: list sep item`, for the nonterminal `x`: each item is given as the
trees of its symbols. -/
def leftList (x : NT) (sep : List Tree) : List (List Tree) → Tree
  | [] => .node x []
  | i :: is => is.foldl (fun acc i => .node x (acc :: sep ++ i)) (.node x i)

/-- Each tree as an item of one symbol. -/
def single (ts : List Tree) : List (List Tree) := ts.map fun t => [t]

/-- Wrap a tree of level `lvl` in the chain productions of the `k` levels
above it. -/
def liftN : Nat → Nat → Tree → Tree
  | 0, _, t => t
  | k + 1, lvl, t => liftN k (lvl - 1) (.node (levelNT (lvl - 1)) [t])

/-- The tree at level `lo` of an expression whose own tree `t` is at
level `hi`: the chain productions from `lo` to `hi` are added. If `hi` is
looser than `lo` the tree is left as it is, and is no derivation. -/
def lift (lo hi : Nat) (t : Tree) : Tree := liftN (hi - lo) hi t

/-- The level of the production an expression is made by. -/
def Expr.level : Expr → Nat
  | .ident _ | .const _ | .string _ | .paren _ | .generic .. => 16
  | .index .. | .call .. | .member .. | .postfix .. | .compound .. => 15
  | .trailing .. => 1
  | .prefix .. | .unary .. | .sizeofE _ | .sizeofT _ | .alignofT _ => 14
  | .cast .. => 13
  | .binary op _ _ => op.level
  | .cond .. => 2
  | .assign .. => 1
  | .comma .. => 0

/-- The identifier a parameter without declaration specifiers stands for:
the parser keeps an identifier list (§6.7.6) as such parameters. -/
def Param.ident? : Param → Option String
  | .mk [] (.mk [] (.ident x)) => some x
  | _ => none

/-- The identifiers, if the parameters are an identifier list. -/
def identList? (ps : List Param) : Option (List String) :=
  if ps.isEmpty then none else ps.mapM Param.ident?

/-- How the qualifier `__counted_by ( n )` stands among the qualifiers of
a `*`, which are keywords otherwise: the keyword, a space, which no
keyword has, and the identifier. -/
def countedQual (n : String) : String := "__counted_by " ++ n

/-- The identifier of the qualifier `__counted_by ( n )`
(`countedQual`). -/
def countedBy? (q : String) : Option String :=
  if q.startsWith "__counted_by " then some (String.ofList (q.toList.drop "__counted_by ".length))
  else none

/-- The parameter that says how many elements the pointer of these
qualifiers points to, if they say so. -/
def countOf (qs : List String) : Option String := qs.findSome? countedBy?

/-- `type-qualifier` (§6.7.3): a keyword, or `__counted_by ( n )`. -/
def qualTree (q : String) : Tree :=
  match countedBy? q with
  | some n => .node .typeQualifier [kw "__counted_by", pt "(", idt n, pt ")"]
  | none => .node .typeQualifier [kw q]

/-- `type-qualifier-list` (§6.7.6), if there are qualifiers. -/
def qualList (qs : List String) : List Tree :=
  if qs.isEmpty then []
  else [leftList .typeQualifierList [] (single (qs.map qualTree))]

/-- What stands before the size in an array declarator (§6.7.6.2p1):
type qualifiers, with `static` before or after them where the parser
found it. -/
def arrayQuals (qs : List String) : List Tree :=
  match qs with
  | "static" :: r => kw "static" :: qualList r
  | _ => if qs.getLast? == some "static" then qualList qs.dropLast ++ [kw "static"]
         else qualList qs

/-- `pointer` (§6.7.6). -/
def pointerTree : List (List String) → Tree
  | [] => .node .pointer []
  | [q] => .node .pointer (pt "*" :: qualList q)
  | q :: r => .node .pointer (pt "*" :: qualList q ++ [pointerTree r])

/-- `pointer`, if there are pointers. -/
def pointerOpt (ptrs : List (List String)) : List Tree :=
  if ptrs.isEmpty then [] else [pointerTree ptrs]

/-- Whether a direct declarator is nothing. -/
def DirectDecl.isNone : DirectDecl → Bool
  | .none => true
  | _ => false

/-- Whether a declarator is empty: an absent abstract declarator. -/
def Declarator.isEmpty : Declarator → Bool
  | .mk ptrs d => ptrs.isEmpty && d.isNone

mutual
/-- Whether a declarator declares an identifier, that is, is not abstract. -/
def Declarator.hasName : Declarator → Bool
  | .mk _ d => d.hasName

def DirectDecl.hasName : DirectDecl → Bool
  | .none => false
  | .ident _ => true
  | .paren d => d.hasName
  | .array d _ _ => d.hasName
  | .func d _ _ => d.hasName
end

mutual
/-- The derivation of an expression from the nonterminal of its level. -/
def Expr.raw : Expr → Tree
  | .ident x => .node .primaryExpression [idt x]
  | .const t => .node .primaryExpression [.node .constant [.leaf t]]
  | .string t => .node .primaryExpression [.leaf t]
  | .paren e => .node .primaryExpression [pt "(", lift 0 e.level e.raw, pt ")"]
  | .index a i =>
    .node .postfixExpression [lift 15 a.level a.raw, pt "[", lift 0 i.level i.raw, pt "]"]
  | .call f args =>
    .node .postfixExpression (lift 15 f.level f.raw :: pt "(" ::
      (if args.isEmpty then []
        else [leftList .argumentExpressionList [pt ","] (single (Expr.raws 1 args))]) ++ [pt ")"])
  | .member e arrow f =>
    .node .postfixExpression [lift 15 e.level e.raw, pt (if arrow then "->" else "."), idt f]
  | .postfix dec e =>
    .node .postfixExpression [lift 15 e.level e.raw, pt (if dec then "--" else "++")]
  | .generic c assocs =>
    .node .primaryExpression [.node .genericSelection
      [kw "_Generic", pt "(", lift 1 c.level c.raw, pt ",",
        leftList .genericAssocList [pt ","] (single (GenericAssoc.trees assocs)), pt ")"]]
  | .compound t items comma =>
    .node .postfixExpression ([pt "(", t.tree, pt ")", pt "{",
      leftList .initializerList [pt ","] (InitItem.trees items)] ++ optIf comma (pt ",") ++ [pt "}"])
  | .prefix dec e =>
    .node .unaryExpression [pt (if dec then "--" else "++"), lift 14 e.level e.raw]
  | .unary op e =>
    .node .unaryExpression [.node .unaryOperator [pt op], lift 13 e.level e.raw]
  | .sizeofE e => .node .unaryExpression [kw "sizeof", lift 14 e.level e.raw]
  | .sizeofT t => .node .unaryExpression [kw "sizeof", pt "(", t.tree, pt ")"]
  | .alignofT t => .node .unaryExpression [kw "_Alignof", pt "(", t.tree, pt ")"]
  | .cast t e => .node .castExpression [pt "(", t.tree, pt ")", lift 13 e.level e.raw]
  | .binary op a b =>
    .node (levelNT op.level)
      [lift op.level a.level a.raw, pt op.sym, lift (op.level + 1) b.level b.raw]
  | .cond c a b =>
    .node .conditionalExpression
      [lift 3 c.level c.raw, pt "?", lift 0 a.level a.raw, pt ":", lift 2 b.level b.raw]
  | .assign op l r =>
    .node .assignmentExpression
      [lift 14 l.level l.raw, .node .assignmentOperator [pt op], lift 1 r.level r.raw]
  | .comma a b => .node .expression [lift 0 a.level a.raw, pt ",", lift 1 b.level b.raw]
  | .trailing _ as => leftList .argumentExpressionList [pt ","] (single (Expr.raws 1 as))

/-- `generic-association` (§6.5.1.1). -/
def GenericAssoc.tree : GenericAssoc → Tree
  | .mk (some t) e => .node .genericAssociation [t.tree, pt ":", lift 1 e.level e.raw]
  | .mk .none e => .node .genericAssociation [kw "default", pt ":", lift 1 e.level e.raw]

def GenericAssoc.trees : List GenericAssoc → List Tree
  | [] => []
  | a :: as => a.tree :: GenericAssoc.trees as

/-- The derivations of expressions from the nonterminal of level `lvl`. -/
def Expr.raws (lvl : Nat) : List Expr → List Tree
  | [] => []
  | e :: es => lift lvl e.level e.raw :: Expr.raws lvl es

/-- `type-name` (§6.7.7). -/
def TypeName.tree : TypeName → Tree
  | .mk specs d =>
    .node .typeName (Spec.list .specifierQualifierList specs ::
      (if d.isEmpty then [] else [d.absTree]))

/-- The derivation of a specifier from `storage-class-specifier`,
`type-specifier`, `type-qualifier`, `function-specifier` or
`alignment-specifier`. -/
def Spec.tree : Spec → Tree
  | .storage k => .node .storageClassSpecifier [kw k]
  | .prim k => .node .typeSpecifier [kw k]
  | .qual k => .node .typeQualifier [kw k]
  | .func k => .node .functionSpecifier [kw k]
  | .su u tag members =>
    .node .typeSpecifier [.node .structOrUnionSpecifier
      (.node .structOrUnion [kw (if u then "union" else "struct")] :: idOpt tag ++
        [pt "{", leftList .structDeclarationList [] (single (StructDecl.trees members)), pt "}"])]
  | .suRef u tag =>
    .node .typeSpecifier [.node .structOrUnionSpecifier
      [.node .structOrUnion [kw (if u then "union" else "struct")], idt tag]]
  | .enum tag items comma =>
    .node .typeSpecifier [.node .enumSpecifier
      (kw "enum" :: idOpt tag ++
        [pt "{", leftList .enumeratorList [pt ","] (single (Enumerator.trees items))] ++
        optIf comma (pt ",") ++ [pt "}"])]
  | .enumRef tag => .node .typeSpecifier [.node .enumSpecifier [kw "enum", idt tag]]
  | .typedefName x => .node .typeSpecifier [.node .typedefName [idt x]]
  | .alignasT t => .node .alignmentSpecifier [kw "_Alignas", pt "(", t.tree, pt ")"]
  | .alignasE e =>
    .node .alignmentSpecifier
      [kw "_Alignas", pt "(", .node .constantExpression [lift 2 e.level e.raw], pt ")"]

/-- `declaration-specifiers` (§6.7) or `specifier-qualifier-list`
(§6.7.2.1), by the nonterminal `x`: a specifier and the rest of the list. -/
def Spec.list (x : NT) : List Spec → Tree
  | [] => .node x []
  | [s] => .node x [s.tree]
  | s :: ss => .node x [s.tree, Spec.list x ss]

/-- `struct-declaration` (§6.7.2.1). -/
def StructDecl.tree : StructDecl → Tree
  | .field specs ds =>
    .node .structDeclaration (Spec.list .specifierQualifierList specs ::
      (if ds.isEmpty then []
        else [leftList .structDeclaratorList [pt ","] (single (StructDeclarator.trees ds))]) ++
      [pt ";"])
  | .assert e msg =>
    .node .structDeclaration [.node .staticAssertDeclaration
      [kw "_Static_assert", pt "(", .node .constantExpression [lift 2 e.level e.raw], pt ",",
        .leaf msg, pt ")", pt ";"]]

def StructDecl.trees : List StructDecl → List Tree
  | [] => []
  | d :: ds => d.tree :: StructDecl.trees ds

/-- `struct-declarator` (§6.7.2.1). -/
def StructDeclarator.tree : StructDeclarator → Tree
  | .mk d .none => .node .structDeclarator [d.tree]
  | .mk d (some w) =>
    .node .structDeclarator ((if d.isEmpty then [] else [d.tree]) ++
      [pt ":", .node .constantExpression [lift 2 w.level w.raw]])

def StructDeclarator.trees : List StructDeclarator → List Tree
  | [] => []
  | d :: ds => d.tree :: StructDeclarator.trees ds

/-- `enumerator` (§6.7.2.2). -/
def Enumerator.tree : Enumerator → Tree
  | .mk x .none => .node .enumerator [.node .enumerationConstant [idt x]]
  | .mk x (some v) =>
    .node .enumerator [.node .enumerationConstant [idt x], pt "=",
      .node .constantExpression [lift 2 v.level v.raw]]

def Enumerator.trees : List Enumerator → List Tree
  | [] => []
  | d :: ds => d.tree :: Enumerator.trees ds

/-- `declarator` (§6.7.6). -/
def Declarator.tree : Declarator → Tree
  | .mk ptrs d => .node .declarator (pointerOpt ptrs ++ [d.tree])

/-- `direct-declarator` (§6.7.6). -/
def DirectDecl.tree : DirectDecl → Tree
  | .none => .node .directDeclarator []
  | .ident x => .node .directDeclarator [idt x]
  | .paren d => .node .directDeclarator [pt "(", d.tree, pt ")"]
  | .array d quals size =>
    .node .directDeclarator (d.tree :: pt "[" :: arrayQuals quals ++
      (match size with
        | some e => [lift 1 e.level e.raw]
        | .none => []) ++ [pt "]"])
  | .func d params variadic =>
    .node .directDeclarator (d.tree :: pt "(" ::
      (if params.isEmpty then []
       else match identList? params with
         | some ids => [leftList .identifierList [pt ","] (single (ids.map idt))]
         | .none => [Param.list params variadic]) ++ [pt ")"])

/-- `abstract-declarator` (§6.7.7), for a declarator that is not empty. -/
def Declarator.absTree : Declarator → Tree
  | .mk ptrs d =>
    .node .abstractDeclarator (pointerOpt ptrs ++ (if d.isNone then [] else [d.absTree]))

/-- `direct-abstract-declarator` (§6.7.7). -/
def DirectDecl.absTree : DirectDecl → Tree
  | .none => .node .directAbstractDeclarator []
  | .ident x => .node .directAbstractDeclarator [idt x]
  | .paren d => .node .directAbstractDeclarator [pt "(", d.absTree, pt ")"]
  | .array d quals size =>
    .node .directAbstractDeclarator ((if d.isNone then [] else [d.absTree]) ++ pt "[" ::
      arrayQuals quals ++
      (match size with
        | some e => [lift 1 e.level e.raw]
        | .none => []) ++ [pt "]"])
  | .func d params variadic =>
    .node .directAbstractDeclarator ((if d.isNone then [] else [d.absTree]) ++ pt "(" ::
      (if params.isEmpty then [] else [Param.list params variadic]) ++ [pt ")"])

/-- `parameter-declaration` (§6.7.6): with a declarator if it declares an
identifier, else with an abstract declarator or none. -/
def Param.tree : Param → Tree
  | .mk specs d =>
    .node .parameterDeclaration (Spec.list .declarationSpecifiers specs ::
      (if d.hasName then [d.tree] else if d.isEmpty then [] else [d.absTree]))

def Param.trees : List Param → List Tree
  | [] => []
  | p :: ps => p.tree :: Param.trees ps

/-- `parameter-type-list` (§6.7.6). -/
def Param.list (ps : List Param) (variadic : Bool) : Tree :=
  .node .parameterTypeList (leftList .parameterList [pt ","] (single (Param.trees ps)) ::
    (if variadic then [pt ",", pt "..."] else []))

/-- `initializer` (§6.7.9). -/
def Init.tree : Init → Tree
  | .expr e => .node .initializer [lift 1 e.level e.raw]
  | .list items comma =>
    .node .initializer (pt "{" :: leftList .initializerList [pt ","] (InitItem.trees items) ::
      optIf comma (pt ",") ++ [pt "}"])

/-- The symbols of one item of an `initializer-list` (§6.7.9): its
designation, if any, and its initializer. -/
def InitItem.tree : InitItem → List Tree
  | .mk desig i =>
    (if desig.isEmpty then []
      else [.node .designation
        [leftList .designatorList [] (single (Designator.trees desig)), pt "="]]) ++ [i.tree]

def InitItem.trees : List InitItem → List (List Tree)
  | [] => []
  | i :: is => i.tree :: InitItem.trees is

/-- `designator` (§6.7.9). -/
def Designator.tree : Designator → Tree
  | .index e => .node .designator [pt "[", .node .constantExpression [lift 2 e.level e.raw], pt "]"]
  | .field x => .node .designator [pt ".", idt x]

def Designator.trees : List Designator → List Tree
  | [] => []
  | d :: ds => d.tree :: Designator.trees ds
end

/-- The derivation of an expression from the nonterminal of level `lvl`
(`levelNT`). -/
def Expr.at (lvl : Nat) (e : Expr) : Tree := lift lvl e.level e.raw

/-- `expression` (§6.5.17), if there is one. -/
def Expr.opt : Option Expr → List Tree
  | some e => [e.at 0]
  | .none => []

/-- `static_assert-declaration` (§6.7.10). -/
def assertTree (e : Expr) (msg : Token) : Tree :=
  .node .staticAssertDeclaration
    [kw "_Static_assert", pt "(", .node .constantExpression [e.at 2], pt ",", .leaf msg, pt ")",
      pt ";"]

/-- `init-declarator` (§6.7). -/
def InitDeclarator.tree (i : InitDeclarator) : Tree :=
  match i.init with
  | .none => .node .initDeclarator [i.d.tree]
  | some v => .node .initDeclarator [i.d.tree, pt "=", v.tree]

/-- `declaration` (§6.7). -/
def Decl.tree : Decl → Tree
  | .decl specs ds =>
    .node .declaration (Spec.list .declarationSpecifiers specs ::
      (if ds.isEmpty then []
        else [leftList .initDeclaratorList [pt ","] (single (ds.map (·.tree)))]) ++ [pt ";"])
  | .assert e msg => .node .declaration [assertTree e msg]

mutual
/-- `statement` (§6.8). -/
def Stmt.tree : Stmt → Tree
  | .labeled l s => .node .statement [.node .labeledStatement [idt l, pt ":", s.tree]]
  | .case e s =>
    .node .statement [.node .labeledStatement
      [kw "case", .node .constantExpression [e.at 2], pt ":", s.tree]]
  | .default s => .node .statement [.node .labeledStatement [kw "default", pt ":", s.tree]]
  | .compound items => .node .statement [BlockItem.block items]
  | .expr e => .node .statement [.node .expressionStatement (Expr.opt e ++ [pt ";"])]
  | .ifThen c t =>
    .node .statement [.node .selectionStatement [kw "if", pt "(", c.at 0, pt ")", t.tree]]
  | .ifElse c t e =>
    .node .statement [.node .selectionStatement
      [kw "if", pt "(", c.at 0, pt ")", t.tree, kw "else", e.tree]]
  | .switch c s =>
    .node .statement [.node .selectionStatement [kw "switch", pt "(", c.at 0, pt ")", s.tree]]
  | .while c s =>
    .node .statement [.node .iterationStatement [kw "while", pt "(", c.at 0, pt ")", s.tree]]
  | .doWhile s c =>
    .node .statement [.node .iterationStatement
      [kw "do", s.tree, kw "while", pt "(", c.at 0, pt ")", pt ";"]]
  | .for i c st s =>
    .node .statement [.node .iterationStatement
      (kw "for" :: pt "(" :: Expr.opt i ++ pt ";" :: Expr.opt c ++ pt ";" :: Expr.opt st ++
        [pt ")", s.tree])]
  | .forDecl d c st s =>
    .node .statement [.node .iterationStatement
      (kw "for" :: pt "(" :: d.tree :: Expr.opt c ++ pt ";" :: Expr.opt st ++ [pt ")", s.tree])]
  | .goto l => .node .statement [.node .jumpStatement [kw "goto", idt l, pt ";"]]
  | .continue => .node .statement [.node .jumpStatement [kw "continue", pt ";"]]
  | .break => .node .statement [.node .jumpStatement [kw "break", pt ";"]]
  | .return e => .node .statement [.node .jumpStatement (kw "return" :: Expr.opt e ++ [pt ";"])]

/-- `block-item` (§6.8.2). -/
def BlockItem.tree : BlockItem → Tree
  | .decl _ d => .node .blockItem [d.tree]
  | .stmt _ s => .node .blockItem [s.tree]

def BlockItem.trees : List BlockItem → List Tree
  | [] => []
  | i :: is => i.tree :: BlockItem.trees is

/-- `compound-statement` (§6.8.2). -/
def BlockItem.block (items : List BlockItem) : Tree :=
  .node .compoundStatement (pt "{" ::
    (if items.isEmpty then [] else [leftList .blockItemList [] (single (BlockItem.trees items))]) ++
    [pt "}"])
end

/-- `external-declaration` (§6.9). -/
def ExtDecl.tree : ExtDecl → Tree
  | .fn _ specs d kr body =>
    .node .externalDeclaration [.node .functionDefinition
      (Spec.list .declarationSpecifiers specs :: d.tree ::
        (if kr.isEmpty then [] else [leftList .declarationList [] (single (kr.map Decl.tree))]) ++
        [BlockItem.block body])]
  | .decl _ d => .node .externalDeclaration [d.tree]

/-- `translation-unit` (§6.9). -/
def TransUnit.tree (tu : TransUnit) : Tree :=
  leftList .translationUnit [] (single (tu.map (·.tree)))

end safecc.Front.Ast
