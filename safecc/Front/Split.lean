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
* they have an alignment specifier (§6.7.5), whose operand may name an
  identifier a declarator declares;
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
without a tag otherwise, §6.7.2.3p5, or an alignment specifier,
§6.7.5). -/
def Spec.again (plain : Bool) : Spec → Option Spec
  | .su u (some x) _ => some (.suRef u x)
  | .su u none _ => if plain then some (.suRef u Elab.anonTag) else none
  | .enum (some x) _ _ => some (.enumRef x)
  | .enum none _ _ => some (.prim "int")
  | .alignasT _ | .alignasE _ => none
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

/-- The declaration specifiers for the declarations after the first that
a declaration with the specifiers `specs` and the declarators that
declare `names` is rewritten to, if it is (`Spec.again`), and if no
typedef name of `specs` is one of `names` (§6.2.1p4); `plain` if no
declarator defines a structure or union type (`Spec.again`). -/
def specsAgain (specs : List Spec) (names : List String) (plain : Bool) :
    Option (List Spec) :=
  if specs.any (fun | .typedefName x => names.contains x | _ => false) then none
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

/-- A declaration (§6.7p1) as declarations with one declarator each, where
the specifiers can be given again (`specsAgain`); the specifiers with
their member declarations rewritten (`splitSpecs`). -/
def splitDecl : Decl → List Decl
  | .decl specs ds =>
    let ss := splitSpecs specs
    match specsAgain ss (ds.filterMap (·.d.name?)) (!ds.any InitDeclarator.hasSu) with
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

/-- An external declaration (§6.9) as external declarations whose
declarations have one declarator each (`splitDecl`), in the body of a
function definition too. -/
def splitExt : ExtDecl → List ExtDecl
  | .fn l specs d kr body => [.fn l (splitSpecs specs) d kr (splitItems body)]
  | .decl l d => (splitDecl d).map (.decl l)

/-- A translation unit (§6.9) whose declarations have one declarator
each, where the specifiers can be given again (`splitExt`). -/
def splitUnit (tu : TransUnit) : TransUnit := tu.flatMap splitExt

/-! ## Declarations that already have one declarator each

`splitUnit` leaves a translation unit whose declarations and member
declarations have at most one declarator each as it is (`splitUnit_single`). -/

mutual
/-- A declaration specifier whose member declarations, if any, have at
most one member declarator each. -/
def specSingle : Spec → Bool
  | .su _ _ ms => fieldsSingle ms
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

/-- A declaration with at most one declarator, whose specifiers are
`specsSingle`. -/
def declSingle : Decl → Bool
  | .decl specs ds => decide (ds.length ≤ 1) && specsSingle specs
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
  | .decl _ d => declSingle d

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
  | .storage _, _ | .prim _, _ | .qual _, _ | .func _, _ | .suRef .., _ | .enum .., _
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

/-- A declaration with at most one declarator is not rewritten with its
`for` statement. -/
theorem forSplit_single {d : Decl} (h : declSingle d = true) : forSplit d = false := by
  match d with
  | .decl _ [] | .decl _ [_] | .assert .. => rfl
  | .decl _ (_ :: _ :: _) => simp [declSingle] at h

theorem splitDecl_single (d : Decl) (h : declSingle d = true) : splitDecl d = [d] := by
  cases d with
  | decl specs ds =>
    simp only [declSingle, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [splitDecl, splitSpecs_single specs h.2]
    split <;> simp [declsOne_single _ _ _ h.1]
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
      simp [splitExt, splitSpecs_single specs h.1.1, splitItems_single body h.1.2]
    | decl l d =>
      simp only [extSingle] at h
      simp [splitExt, splitDecl_single d h.1]

end safecc.Front.Ast
