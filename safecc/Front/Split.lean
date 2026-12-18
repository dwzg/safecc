-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Ast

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
and union types they define. It keeps a declaration whole where the
specifiers would not mean the same again:
* they define a structure, union or enumeration type without a tag, which
  every declarator shares and a tag cannot name (§6.7.2.3p5);
* they have an alignment specifier (§6.7.5), whose operand may name an
  identifier a declarator declares;
* they name a typedef name a declarator of the declaration declares
  (§6.2.1p4: it would hide the typedef name from the specifiers of the
  declarations after it).

Both the elaborator and the surface semantics take a translation unit
so rewritten.
-/

namespace safecc.Front.Ast

/-- A declaration specifier for the declarations after the first that a
declaration with several declarators is rewritten to: the definition of
a structure, union or enumeration type with a tag is a reference to it by
the tag (§6.7.2.3p9); none if the specifier cannot be given again (a
type without a tag, §6.7.2.3p5, or an alignment specifier, §6.7.5). -/
def Spec.again : Spec → Option Spec
  | .su u (some x) _ => some (.suRef u x)
  | .su _ none _ => none
  | .enum (some x) _ _ => some (.enumRef x)
  | .enum none _ _ => none
  | .alignasT _ | .alignasE _ => none
  | s => some s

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
typedef name of `specs` is one of `names` (§6.2.1p4). -/
def specsAgain (specs : List Spec) (names : List String) : Option (List Spec) :=
  if specs.any (fun | .typedefName x => names.contains x | _ => false) then none
  else specs.mapM Spec.again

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
    (match specsAgain ss' [] with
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
    match specsAgain ss (ds.filterMap (·.d.name?)) with
    | some later => declsOne ss later ds
    | none => [.decl ss ds]
  | .assert e msg => [.assert e msg]

mutual
/-- A statement with the declarations of its blocks rewritten
(`splitDecl`). The declaration of a `for` statement is kept whole. -/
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
  | .forDecl d c st s => .forDecl d c st (splitStmt s)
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
  | .doWhile s _ | .for _ _ _ s | .forDecl _ _ _ s => stmtSingle s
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
  | .while _ s, h | .doWhile s _, h | .for _ _ _ s, h | .forDecl _ _ _ s, h => by
    simp only [stmtSingle] at h
    simp only [splitStmt, splitStmt_single s h]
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
