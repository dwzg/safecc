-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Ast
import safecc.Front.Elab.Basic

/-!
# Declarations with one declarator each

A declaration may declare several identifiers, with a list of
declarators after its declaration specifiers (§6.7p1, init-declarator-
list), and a member declaration several members (§6.7.2.1p1,
struct-declarator-list). Each declarator declares one identifier with the
type the declaration specifiers and it give (§6.7.6p2, p4); the scope of
the identifier begins just after its declarator (§6.2.1p7), and the end
of each full declarator is a sequence point (§6.7.6p3), at which its
initializer has been evaluated (§6.8p4). So such a declaration means
what the declarations with one declarator each mean, one after the other,
with the same specifiers, but for a structure, union or enumeration type
the specifiers define (§6.7.2.1, §6.7.2.2, §6.7.2.3p6): the first
declaration defines it, the others refer to it by its tag (§6.7.2.3p9).

`splitUnit` rewrites a translation unit so: the declarations of its
blocks and of file scope, and the member declarations of the structure
and union types they define. A structure or union type without a tag,
which no tag of the source can name (§6.7.2.3p5), the declarations after
the first name by `Elab.anonTag`, the name the elaborator, and the surface
semantics (`Sem.tagOf`), give such a type in the scope of its definition
right after it, until the next such definition: `struct { int a; } x, y;`
is `struct { int a; } x; struct .anon y;`. An enumerated type without a
tag they name by `int`, the integer type the implementation makes each
enumerated type compatible with (§6.7.2.2p4), as the elaborator gives
each enumerated type. It keeps a declaration whole where the specifiers
would not mean the same again:
* they define a structure or union type without a tag and a declarator
  defines one too, in a type name or a compound literal (`Expr.hasSu`),
  which `Elab.anonTag` would then name;
* they have an alignment specifier (§6.7.5) that may not mean the same after a
  declarator (`Spec.alAgain`): its operand names an identifier a declarator
  declares, defines a type, or has a type name in an expression;
* they name a typedef name a declarator of the declaration declares
  (§6.2.1p4: it would hide the typedef name from the specifiers of the
  declarations after it).

A `for` statement whose declaration has several declarators (§6.8.5.3p1)
it rewrites to the block it is equivalent to: the scope of the
identifiers the declaration declares is the rest of the declaration and
the whole loop (§6.8.5.3p1), and the declaration is reached once, before
the first evaluation of the controlling expression; so
`for (int i = 0, j = 1; c; st) s` is `{ int i = 0; int j = 1; for (; c; st) s }`,
whose declaration is then rewritten as any other of a block (`forSplit`).
It keeps a `for` statement whose declaration has a storage-class
specifier other than `auto` and `register` whole, so that the elaborator
still rejects it (§6.8.5p3), as it keeps one whose declaration has one
declarator.

An enumeration that the specifiers of a declaration define, together with
a declarator or in the member list of a structure or union they define
(§6.7.2.2, §6.7.2.1p1), it defines in a declaration of its own before the
declaration (`outDecl`), which then refers to the type by the tag, or by
`int` (`Spec.again`): `typedef enum { A, B } t;` is `enum { A, B };
typedef int t;` and `struct s { int n; enum e { A, B } k; };` is
`enum e { A, B }; struct s { int n; enum e k; };`. The tag and the
constants have the scope that encloses the declaration in both, a member
list being no scope of its own (§6.2.1p4), and begin only earlier
(§6.2.1p7), which nothing tells: the enumeration is moved only over
specifiers and members that mention none of the identifiers it declares,
and its values are formed from constants and enumeration constants alone.

The function specifier `inline` of a function that is declared with
`static` it leaves out (`dropInline`, §6.7.4): it makes the function an
inline function, of which it suggests that calls be fast, which is no part
of what the program means (§6.7.4p6); any function with internal linkage
may be one, and its definition is a definition as without `inline`: only a
function with external linkage may have an inline definition, which
provides no external definition and has constraints of its own (§6.7.4p3,
p7). `inline` stays, for the elaborator to check, where no `static` is
with it, where a declarator declares no function (§6.7.4p2) and for `main`
(§6.7.4p4).

Both the elaborator and the surface semantics take a translation unit
so rewritten.
-/

namespace safecc.Front.Ast

/-- A declaration specifier for the declarations after the first that a
declaration with several declarators is rewritten to: the definition of
a structure, union or enumeration type with a tag is a reference to it by
the tag (§6.7.2.3p9); that of a structure or union type without a tag a
reference to it by `Elab.anonTag`, if `plain` (no declarator defines
such a type, `Expr.hasSu`); that of an enumerated type without a tag
`int`, the type the implementation makes it compatible with
(§6.7.2.2p4); none if the specifier cannot be given again (a type
without a tag otherwise, §6.7.2.3p5). An alignment specifier is given again as it
is, where it means the same (`Spec.alAgain`). -/
def Spec.again (plain : Bool) : Spec → Option Spec
  | .su u (some x) _ => some (.suRef u x)
  | .su u none _ => if plain then some (.suRef u Elab.anonTag) else none
  | .enum (some x) _ _ => some (.enumRef x)
  | .enum none _ _ => some (.prim "int")
  | s => some s

mutual
/-- Whether an expression has a structure or union specifier with a
member list (§6.7.2.1) in a type name (§6.7.7) or a compound literal
(§6.5.2.5): one that defines a structure or union type. -/
def Expr.hasSu : Expr → Bool
  | .ident _ | .const _ | .string _ => false
  | .paren e | .member e _ _ | .postfix _ e | .prefix _ e | .unary _ e | .sizeofE e => e.hasSu
  | .generic c as => c.hasSu || assocsHasSu as
  | .index a b | .binary _ a b | .assign _ a b | .comma a b => a.hasSu || b.hasSu
  | .call f args => f.hasSu || exprsHasSu args
  | .trailing _ args => exprsHasSu args
  | .compound t items _ => t.hasSu || itemsHasSu items
  | .sizeofT t | .alignofT t => t.hasSu
  | .cast t e => t.hasSu || e.hasSu
  | .cond c a b => c.hasSu || a.hasSu || b.hasSu

/-- `Expr.hasSu` for some expression of a list. -/
def exprsHasSu : List Expr → Bool
  | [] => false
  | e :: es => e.hasSu || exprsHasSu es

/-- `Expr.hasSu` for some generic association of a list. -/
def assocsHasSu : List GenericAssoc → Bool
  | [] => false
  | .mk t e :: as => (match t with | some t => t.hasSu | none => false) || e.hasSu ||
    assocsHasSu as

/-- `Expr.hasSu` for a type name. -/
def TypeName.hasSu : TypeName → Bool
  | .mk ss d => specsHasSu ss || d.hasSu

/-- Whether declaration specifiers have a structure or union specifier
with a member list, also in the operand of an alignment specifier or the
value of an enumerator. -/
def specsHasSu : List Spec → Bool
  | [] => false
  | .su .. :: _ => true
  | .alignasT t :: ss => t.hasSu || specsHasSu ss
  | .alignasE e :: ss => e.hasSu || specsHasSu ss
  | .enum _ items _ :: ss => enumsHasSu items || specsHasSu ss
  | _ :: ss => specsHasSu ss

/-- `Expr.hasSu` for the values of enumerators. -/
def enumsHasSu : List Enumerator → Bool
  | [] => false
  | .mk _ (some e) :: rest => e.hasSu || enumsHasSu rest
  | .mk _ none :: rest => enumsHasSu rest

/-- `Expr.hasSu` for a declarator: in the sizes of its arrays and its
parameter declarations. -/
def Declarator.hasSu : Declarator → Bool
  | .mk _ d => d.hasSu

/-- `Expr.hasSu` for a direct declarator. -/
def DirectDecl.hasSu : DirectDecl → Bool
  | .none | .ident _ => false
  | .paren d => d.hasSu
  | .array d _ size => d.hasSu || (match size with | some e => e.hasSu | none => false)
  | .func d ps _ => d.hasSu || paramsHasSu ps

/-- `Expr.hasSu` for parameter declarations. -/
def paramsHasSu : List Param → Bool
  | [] => false
  | .mk ss d :: ps => specsHasSu ss || d.hasSu || paramsHasSu ps

/-- `Expr.hasSu` for an initializer. -/
def Init.hasSu : Init → Bool
  | .expr e => e.hasSu
  | .list items _ => itemsHasSu items

/-- `Expr.hasSu` for initializers with their designators. -/
def itemsHasSu : List InitItem → Bool
  | [] => false
  | .mk ds i :: rest => desigsHasSu ds || i.hasSu || itemsHasSu rest

/-- `Expr.hasSu` for designators. -/
def desigsHasSu : List Designator → Bool
  | [] => false
  | .index e :: ds => e.hasSu || desigsHasSu ds
  | .field _ :: ds => desigsHasSu ds
end

/-- Whether a declarator of a declaration, or its initializer, defines a
structure or union type (`Expr.hasSu`). -/
def InitDeclarator.hasSu (d : InitDeclarator) : Bool :=
  d.d.hasSu || match d.init with | some i => i.hasSu | none => false

/-- Whether a member declarator, or its width, defines a structure or
union type (`Expr.hasSu`). -/
def StructDeclarator.hasSu : StructDeclarator → Bool
  | .mk d w => d.hasSu || match w with | some e => e.hasSu | none => false

mutual
/-- The identifier a declarator declares (§6.7.6), if any. -/
def Declarator.name? : Declarator → Option String
  | .mk _ d => d.name?

/-- The identifier a direct declarator declares (§6.7.6), if any. -/
def DirectDecl.name? : DirectDecl → Option String
  | .none => none
  | .ident x => some x
  | .paren d => d.name?
  | .array d _ _ => d.name?
  | .func d _ _ => d.name?
end

/-- The identifiers at the leaves of the derivation tree `t`; `none` when
the fuel runs out. -/
def treeIds : Nat → Tree → Option (List String)
  | 0, _ => none
  | _ + 1, .leaf (.ident y) => some [y]
  | _ + 1, .leaf _ => some []
  | n + 1, .node _ kids =>
    kids.foldl (fun acc t => acc.bind fun a => (treeIds n t).map (a ++ ·)) (some [])

/-- Whether an expression is formed from constants and identifiers with
operators alone: it has no type name, which could name or define a type
(§6.7.7). -/
def Expr.noType : Expr → Bool
  | .ident _ | .const _ => true
  | .paren e | .unary _ e => e.noType
  | .binary _ a b => a.noType && b.noType
  | .cond c a b => c.noType && a.noType && b.noType
  | _ => false

/-- Whether an alignment specifier (§6.7.5) means the same after the declarations of
`names`: its operand is a type name that defines no type, or an expression without
type names (`Expr.noType`), and mentions none of `names`. Any other specifier does
as far as it is one. -/
def Spec.alAgain (names : List String) (s : Spec) : Bool :=
  let unnamed := (treeIds 1000 s.tree).any fun ids => ids.all fun x => !names.contains x
  match s with
  | .alignasT (.mk ss _) => unnamed && !specsHasSu [s] && ss.all fun
    | .enum .. => false
    | _ => true
  | .alignasE e => unnamed && e.noType
  | _ => true

/-- The declaration specifiers for the declarations after the first that
a declaration with the specifiers `specs` and the declarators that
declare `names` is rewritten to, if it is (`Spec.again`), and if no
typedef name of `specs` is one of `names` (§6.2.1p4), and each alignment specifier
means the same after them (`Spec.alAgain`); `plain` if no
declarator defines a structure or union type (`Spec.again`). -/
def specsAgain (specs : List Spec) (names : List String) (plain : Bool) :
    Option (List Spec) :=
  if specs.any (fun | .typedefName x => names.contains x | s => !s.alAgain names) then none
  else specs.mapM (Spec.again plain)

/-- Member declarations with the specifiers `ss` for the first member
declarator and `later` for the others, one declarator each. -/
def fieldsOne (ss later : List Spec) : List StructDeclarator → List StructDecl
  | [] => [.field ss []]
  | [d] => [.field ss [d]]
  | d :: ds => .field ss [d] :: fieldsOne later later ds

/-- Declarations with the specifiers `ss` for the first declarator and
`later` for the others, one declarator each. -/
def declsOne (ss later : List Spec) : List InitDeclarator → List Decl
  | [] => [.decl ss []]
  | [d] => [.decl ss [d]]
  | d :: ds => .decl ss [d] :: declsOne later later ds

mutual
/-- A declaration specifier with the member declarations of the
structure or union type it defines rewritten (`splitFields`). -/
def splitSpec : Spec → Spec
  | .su u x ms => .su u x (splitFields ms)
  | s => s

/-- `splitSpec` for each specifier. -/
def splitSpecs : List Spec → List Spec
  | [] => []
  | s :: ss => splitSpec s :: splitSpecs ss

/-- Member declarations (§6.7.2.1p1) with one member declarator each,
where the specifiers can be given again (`specsAgain`). -/
def splitFields : List StructDecl → List StructDecl
  | [] => []
  | .field ss ds :: rest =>
    let ss' := splitSpecs ss
    (match specsAgain ss' [] (!ds.any StructDeclarator.hasSu) with
     | some later => fieldsOne ss' later ds
     | none => [.field ss' ds]) ++ splitFields rest
  | .assert e msg :: rest => .assert e msg :: splitFields rest
end

/-- Whether a specifier defines an enumeration (§6.7.2.2). -/
def Spec.isEnum : Spec → Bool
  | .enum .. => true
  | _ => false

mutual
/-- Whether a specifier defines an enumeration, itself or in the member
list of a structure or union it defines. -/
def specHasEnum : Spec → Bool
  | .enum .. => true
  | .su _ _ ms => fieldsHasEnum ms
  | _ => false

/-- `specHasEnum` for one of a list of specifiers. -/
def specsHasEnum : List Spec → Bool
  | [] => false
  | s :: ss => specHasEnum s || specsHasEnum ss

/-- `specHasEnum` for the specifiers of a member declaration. -/
def fieldsHasEnum : List StructDecl → Bool
  | [] => false
  | .field ss _ :: rest => specsHasEnum ss || fieldsHasEnum rest
  | .assert .. :: rest => fieldsHasEnum rest
end

/-- Whether an enumeration that one of `ss` defines is the only type
specifier among them (§6.7.2p2), and no alignment specifier is: the
others are storage-class and function specifiers and qualifiers. -/
def enumAlone (ss : List Spec) : Bool :=
  (ss.filter Spec.isEnum).length == 1 && ss.all fun
    | .enum .. | .storage _ | .qual _ | .func _ => true
    | _ => false

/-- The identifiers an enumeration specifier with the tag `o` and the
enumerators `items` declares (§6.7.2.2p3, §6.7.2.3p6). -/
def enumNames (o : Option String) (items : List Enumerator) : List String :=
  o.toList ++ items.map fun | .mk x _ => x

mutual
/-- The enumerations that a declaration specifier defines in the member
list of a structure or union, in order, each as a declaration of its own,
and the specifier that refers to them instead (`outSpecs`); `seen` has the
identifiers mentioned before it in the declaration, and the last result
those after it. -/
def outSpec (seen : List String) : Spec → Option (List Decl × Spec × List String)
  | .su u x ms =>
    (outFields (x.toList ++ seen) ms).map fun (es, ms', seen') => (es, .su u x ms', seen')
  | s => (treeIds 1000 s.tree).map fun ids => ([], s, ids ++ seen)

/-- `outSpec` for each specifier of a list; and the enumerations the
specifiers of the list define, if `alone` (`enumAlone`), which the tag or
`int` (`Spec.again`) then names. `none` if an enumeration cannot be moved
out: an identifier it declares is mentioned before it, a value has a type
name (`Expr.noType`), or another type specifier is with it. -/
def outSpecs (alone : Bool) (seen : List String) :
    List Spec → Option (List Decl × List Spec × List String)
  | [] => some ([], [], seen)
  | .enum o items c :: ss =>
    if alone && (enumNames o items).all (fun x => !seen.contains x) &&
        items.all (fun | .mk _ v => v.all Expr.noType) then
      (outSpecs alone (enumNames o items ++ seen) ss).map fun (es, ss', seen') =>
        (.decl [.enum o items c] [] :: es,
          (match o with | some x => .enumRef x | none => .prim "int") :: ss', seen')
    else none
  | s :: ss =>
    match outSpec seen s with
    | some (es, s', seen1) =>
      (outSpecs alone seen1 ss).map fun (es', ss', seen') => (es ++ es', s' :: ss', seen')
    | none => none

/-- `outSpecs` for the specifiers of each member declaration; `none` for
an enumeration in one that declares no member (§6.7.2.1p2). -/
def outFields (seen : List String) :
    List StructDecl → Option (List Decl × List StructDecl × List String)
  | [] => some ([], [], seen)
  | .field ss ds :: rest =>
    if ds.isEmpty && ss.any Spec.isEnum then none
    else
      match outSpecs (enumAlone ss) seen ss, treeIds 1000 (.node .structDeclaratorList (StructDeclarator.trees ds)) with
      | some (es, ss', seen1), some ids =>
        (outFields (ids ++ seen1) rest).map fun (es', rest', seen') =>
          (es ++ es', .field ss' ds :: rest', seen')
      | _, _ => none
  | .assert e msg :: rest =>
    match treeIds 1000 (e.at 1) with
    | some ids => (outFields (ids ++ seen) rest).map fun (es, rest', seen') =>
        (es, .assert e msg :: rest', seen')
    | none => none
end

/-- The enumerations that the specifiers `specs` of a declaration define
which has declarators unless `bare`, in order, each as a declaration of
its own to stand before the declaration, and the specifiers that refer
to them instead; none, and the specifiers as they are, if one cannot be
moved out (`outSpecs`), or if the declaration is only the definition of
an enumeration. -/
def outDecl (specs : List Spec) (bare : Bool) : List Decl × List Spec :=
  if !specsHasEnum specs || bare && specs.any Spec.isEnum then ([], specs)
  else
    match outSpecs (enumAlone specs) [] specs with
    | some (e :: es, specs', _) => (e :: es, specs')
    | _ => ([], specs)

/-- Whether a declarator is that of a function other than `main`, or of a
function that returns a pointer to a function (§6.7.6.3p1). -/
def Declarator.isFun : Declarator → Bool
  | .mk _ (.func (.ident x) _ _) => x != "main"
  | .mk _ (.func (.paren (.mk (_ :: _) (.func (.ident x) _ _))) _ _) => x != "main"
  | _ => false

/-- Whether a specifier is `inline` (§6.7.4p1). -/
def Spec.isInline : Spec → Bool
  | .func k => k == "inline"
  | _ => false

/-- The declaration specifiers `specs` of a declaration that declares only
functions if `fn`, other than `main`, without `inline`, if `static` is
among them (§6.7.4p6, p7: the module documentation says why the meaning is
the same); the specifiers as they are otherwise. -/
def dropInline (specs : List Spec) (fn : Bool) : List Spec :=
  if fn && specs.any (fun | .storage k => k == "static" | _ => false) then
    specs.filter (!·.isInline)
  else specs

/-- A declaration (§6.7p1) as declarations with one declarator each, where
the specifiers can be given again (`specsAgain`); the specifiers with
their member declarations rewritten (`splitSpecs`), the enumerations
they define before it (`outDecl`), and without `inline` where a function is
declared with `static` (`dropInline`). -/
def splitDecl : Decl → List Decl
  | .decl specs ds =>
    let r := outDecl (dropInline specs (!ds.isEmpty && ds.all (·.d.isFun))) ds.isEmpty
    let ss := splitSpecs r.2
    r.1 ++ match specsAgain ss (ds.filterMap (·.d.name?)) (!ds.any InitDeclarator.hasSu) with
    | some later => declsOne ss later ds
    | none => [.decl ss ds]
  | .assert e msg => [.assert e msg]

/-- Whether the declaration of a `for` statement is rewritten with the
statement to a block (§6.8.5.3p1): it has several declarators, and no
storage-class specifier other than `auto` and `register` (§6.8.5p3,
which the elaborator checks of a declaration it keeps). -/
def forSplit : Decl → Bool
  | .decl specs (_ :: _ :: _) =>
    specs.all fun | .storage s => s == "auto" || s == "register" | _ => true
  | _ => false

mutual
/-- A statement with the declarations of its blocks rewritten
(`splitDecl`). The declaration of a `for` statement is kept whole, but
for one with several declarators (`forSplit`), which is rewritten with
the statement to the block it is equivalent to (§6.8.5.3p1). -/
def splitStmt : Stmt → Stmt
  | .labeled l s => .labeled l (splitStmt s)
  | .case e s => .case e (splitStmt s)
  | .default s => .default (splitStmt s)
  | .compound items => .compound (splitItems items)
  | .ifThen c t => .ifThen c (splitStmt t)
  | .ifElse c t e => .ifElse c (splitStmt t) (splitStmt e)
  | .switch c s => .switch c (splitStmt s)
  | .while c s => .while c (splitStmt s)
  | .doWhile s c => .doWhile (splitStmt s) c
  | .for i c st s => .for i c st (splitStmt s)
  | .forDecl d c st s =>
    if forSplit d then
      .compound ((splitDecl d).map (.decl 0) ++ [.stmt 0 (.for none c st (splitStmt s))])
    else .forDecl d c st (splitStmt s)
  | s@(.expr _) | s@(.goto _) | s@.continue | s@.break | s@(.return _) => s

/-- Block items with their declarations rewritten (`splitDecl`), each
with the line of the declaration it comes from. -/
def splitItems : List BlockItem → List BlockItem
  | [] => []
  | .decl l d :: rest => (splitDecl d).map (.decl l) ++ splitItems rest
  | .stmt l s :: rest => .stmt l (splitStmt s) :: splitItems rest
end

/-- Whether a declaration is the definition of an enumeration with one
declarator and nothing more, which the surface semantics takes whole at
file scope (`Sem.lenumObj`). -/
def Decl.enumObj : Decl → Bool
  | .decl [.enum ..] [_] => true
  | _ => false

/-- An external declaration (§6.9) as external declarations whose
declarations have one declarator each (`splitDecl`), in the body of a
function definition too, whose specifiers are without `inline` if `static`
is with it (`dropInline`); the definition of an enumeration with one
declarator (`Decl.enumObj`) as it is. -/
def splitExt : ExtDecl → List ExtDecl
  | .fn l specs d kr body =>
    [.fn l (splitSpecs (dropInline specs d.isFun)) d kr (splitItems body)]
  | .decl l d => if d.enumObj then [.decl l d] else (splitDecl d).map (.decl l)

/-- A translation unit (§6.9) whose declarations have one declarator
each, where the specifiers can be given again (`splitExt`). -/
def splitUnit (tu : TransUnit) : TransUnit := tu.flatMap splitExt

/-! ## Declarations that already have one declarator each

`splitUnit` leaves a translation unit whose declarations and member
declarations have at most one declarator each as it is (`splitUnit_single`). -/

mutual
/-- A declaration specifier whose member declarations, if any, have at
most one member declarator each, and that defines no enumeration
(`outDecl`) and is not `inline` (`dropInline`). -/
def specSingle : Spec → Bool
  | .su _ _ ms => fieldsSingle ms
  | .enum .. => false
  | .func k => k != "inline"
  | _ => true

/-- `specSingle` for each specifier. -/
def specsSingle : List Spec → Bool
  | [] => true
  | s :: ss => specSingle s && specsSingle ss

/-- Member declarations with at most one member declarator each. -/
def fieldsSingle : List StructDecl → Bool
  | [] => true
  | .field ss ds :: rest => decide (ds.length ≤ 1) && specsSingle ss && fieldsSingle rest
  | .assert .. :: rest => fieldsSingle rest
end

/-- Whether the specifiers are the definition of an enumeration alone. -/
def enumDef : List Spec → Bool
  | [.enum ..] => true
  | _ => false

/-- A declaration with at most one declarator, whose specifiers are
`specsSingle`, or the definition of an enumeration without a declarator. -/
def declSingle : Decl → Bool
  | .decl specs ds =>
    decide (ds.length ≤ 1) && (specsSingle specs || ds.isEmpty && enumDef specs)
  | .assert .. => true

mutual
/-- A statement whose blocks have declarations with at most one
declarator each (`declSingle`). -/
def stmtSingle : Stmt → Bool
  | .labeled _ s | .case _ s | .default s | .ifThen _ s | .switch _ s | .while _ s
  | .doWhile s _ | .for _ _ _ s => stmtSingle s
  | .forDecl d _ _ s => !forSplit d && stmtSingle s
  | .ifElse _ t e => stmtSingle t && stmtSingle e
  | .compound items => itemsSingle items
  | .expr _ | .goto _ | .continue | .break | .return _ => true

/-- `stmtSingle` for block items. -/
def itemsSingle : List BlockItem → Bool
  | [] => true
  | .decl _ d :: rest => declSingle d && itemsSingle rest
  | .stmt _ s :: rest => stmtSingle s && itemsSingle rest
end

/-- An external declaration whose declarations have at most one
declarator each. -/
def extSingle : ExtDecl → Bool
  | .fn _ specs _ _ body => specsSingle specs && itemsSingle body
  | .decl _ d => d.enumObj || declSingle d

theorem fieldsOne_single (ss later : List Spec) (ds : List StructDeclarator)
    (h : ds.length ≤ 1) : fieldsOne ss later ds = [.field ss ds] := by
  match ds, h with
  | [], _ => rfl
  | [_], _ => rfl

theorem declsOne_single (ss later : List Spec) (ds : List InitDeclarator)
    (h : ds.length ≤ 1) : declsOne ss later ds = [.decl ss ds] := by
  match ds, h with
  | [], _ => rfl
  | [_], _ => rfl

mutual
theorem splitSpec_single : ∀ s : Spec, specSingle s = true → splitSpec s = s
  | .su u x ms, h => by
    simp only [specSingle] at h
    simp only [splitSpec, splitFields_single ms h]
  | .storage _, _ | .prim _, _ | .qual _, _ | .func _, _ | .suRef .., _
  | .enumRef _, _ | .typedefName _, _ | .alignasT _, _ | .alignasE _, _ => rfl

theorem splitSpecs_single : ∀ ss : List Spec, specsSingle ss = true → splitSpecs ss = ss
  | [], _ => rfl
  | s :: ss, h => by
    simp only [specsSingle, Bool.and_eq_true] at h
    simp only [splitSpecs, splitSpec_single s h.1, splitSpecs_single ss h.2]

theorem splitFields_single : ∀ ms : List StructDecl, fieldsSingle ms = true → splitFields ms = ms
  | [], _ => rfl
  | .field ss ds :: rest, h => by
    simp only [fieldsSingle, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [splitFields, splitSpecs_single ss h2, splitFields_single rest h3]
    split <;> simp [fieldsOne_single _ _ _ h1]
  | .assert e msg :: rest, h => by
    simp only [fieldsSingle] at h
    simp only [splitFields, splitFields_single rest h]
end

theorem dropInline_single : ∀ {ss : List Spec} (b : Bool), specsSingle ss = true →
    dropInline ss b = ss := by
  have h : ∀ ss : List Spec, specsSingle ss = true → ss.filter (!·.isInline) = ss := by
    intro ss
    induction ss with
    | nil => intro _; rfl
    | cons s ss ih =>
      intro h
      simp only [specsSingle, Bool.and_eq_true] at h
      have hs : s.isInline = false := by
        cases s <;> first | rfl | (simp only [specSingle, bne_iff_ne, ne_eq] at h; simp [Spec.isInline, h.1])
      simp [hs, ih h.2]
  intro ss b hs
  unfold dropInline
  split
  · exact h ss hs
  · rfl

mutual
theorem specHasEnum_single : ∀ s : Spec, specSingle s = true → specHasEnum s = false
  | .su _ _ ms, h => by
    simp only [specSingle] at h
    simp only [specHasEnum, fieldsHasEnum_single ms h]
  | .storage _, _ | .prim _, _ | .qual _, _ | .func _, _ | .suRef .., _ | .enumRef _, _
  | .typedefName _, _ | .alignasT _, _ | .alignasE _, _ => rfl

theorem specsHasEnum_single : ∀ ss : List Spec, specsSingle ss = true → specsHasEnum ss = false
  | [], _ => rfl
  | s :: ss, h => by
    simp only [specsSingle, Bool.and_eq_true] at h
    simp only [specsHasEnum, specHasEnum_single s h.1, specsHasEnum_single ss h.2, Bool.or_self]

theorem fieldsHasEnum_single : ∀ ms : List StructDecl, fieldsSingle ms = true → fieldsHasEnum ms = false
  | [], _ => rfl
  | .field ss ds :: rest, h => by
    simp only [fieldsSingle, Bool.and_eq_true] at h
    simp only [fieldsHasEnum, specsHasEnum_single ss h.1.2, fieldsHasEnum_single rest h.2, Bool.or_self]
  | .assert .. :: rest, h => by
    simp only [fieldsSingle] at h
    simp only [fieldsHasEnum, fieldsHasEnum_single rest h]
end

/-- Specifiers that are `specsSingle` have no enumeration to move out. -/
theorem outDecl_single {specs : List Spec} {b : Bool} (hs : specsSingle specs = true) :
    outDecl specs b = ([], specs) := by
  simp [outDecl, specsHasEnum_single specs hs]

/-- A declaration with at most one declarator is not rewritten with its
`for` statement. -/
theorem forSplit_single {d : Decl} (h : declSingle d = true) : forSplit d = false := by
  match d with
  | .decl _ [] | .decl _ [_] | .assert .. => rfl
  | .decl _ (_ :: _ :: _) => simp [declSingle] at h

theorem splitDecl_single (d : Decl) (h : declSingle d = true) : splitDecl d = [d] := by
  cases d with
  | decl specs ds =>
    simp only [declSingle, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨hl, h | ⟨he, h⟩⟩ := h
    · simp only [splitDecl, dropInline_single _ h, outDecl_single h, splitSpecs_single specs h,
        List.nil_append]
      split <;> simp [declsOne_single _ _ _ hl]
    · unfold enumDef at h
      split at h
      · simp only [splitDecl, he, Bool.not_true, Bool.false_and, dropInline, Bool.false_eq_true, outDecl, List.any_cons, Spec.isEnum, Bool.true_or, Bool.and_self,
          Bool.or_true, ↓reduceIte, splitSpecs, splitSpec, List.nil_append]
        split <;> simp [declsOne_single _ _ _ hl]
      · cases h
  | assert => rfl

mutual
theorem splitStmt_single : ∀ s : Stmt, stmtSingle s = true → splitStmt s = s
  | .labeled _ s, h | .case _ s, h | .default s, h | .ifThen _ s, h | .switch _ s, h
  | .while _ s, h | .doWhile s _, h | .for _ _ _ s, h => by
    simp only [stmtSingle] at h
    simp only [splitStmt, splitStmt_single s h]
  | .forDecl d _ _ s, h => by
    simp only [stmtSingle, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [splitStmt, h.1, splitStmt_single s h.2, Bool.false_eq_true, ↓reduceIte]
  | .ifElse _ t e, h => by
    simp only [stmtSingle, Bool.and_eq_true] at h
    simp only [splitStmt, splitStmt_single t h.1, splitStmt_single e h.2]
  | .compound items, h => by
    simp only [stmtSingle] at h
    simp only [splitStmt, splitItems_single items h]
  | .expr _, _ | .goto _, _ | .continue, _ | .break, _ | .return _, _ => rfl

theorem splitItems_single : ∀ items : List BlockItem, itemsSingle items = true →
    splitItems items = items
  | [], _ => rfl
  | .decl l d :: rest, h => by
    simp only [itemsSingle, Bool.and_eq_true] at h
    simp [splitItems, splitDecl_single d h.1, splitItems_single rest h.2]
  | .stmt l s :: rest, h => by
    simp only [itemsSingle, Bool.and_eq_true] at h
    simp only [splitItems, splitStmt_single s h.1, splitItems_single rest h.2]
end

/-- A translation unit whose declarations have at most one declarator
each is its own `splitUnit`. -/
theorem splitUnit_single : ∀ tu : TransUnit, tu.all extSingle = true → splitUnit tu = tu
  | [], _ => rfl
  | e :: tu, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := splitUnit_single tu h.2
    simp only [splitUnit, List.flatMap_cons] at ih ⊢
    rw [ih]
    cases e with
    | fn l specs d kr body =>
      simp only [extSingle, Bool.and_eq_true] at h
      simp [splitExt, dropInline_single _ h.1.1, splitSpecs_single specs h.1.1,
        splitItems_single body h.1.2]
    | decl l d =>
      simp only [extSingle, Bool.or_eq_true] at h
      by_cases ho : d.enumObj = true
      · simp [splitExt, ho]
      · simp [splitExt, ho, splitDecl_single d (h.1.resolve_left ho)]

end safecc.Front.Ast
