-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Rewrite

/-!
# Which programs access bit-fields as volatile objects

A volatile access to a bit-field is an access to the unit of its declared type
that holds it (§6.7.3p7: what an access is, is implementation-defined;
docs/planning/10-volatile.md). It loads the padding of the unit too, so the
core type of a structure has to give these bytes to the run of bit-fields: then an
automatic object that is not initialized gets zeros there (`Elab.bitZero`).

It does so where the program can access a bit-field as a volatile object at all
(`needsUnits`): where it declares a bit-field `volatile`, or has a
`volatile`-qualified structure or union type with bit-fields. An object in which
nothing is volatile may be accessed through a pointer to such a type
(§6.3.2.3p2), so this is asked of the whole program, and then every bit-field of it is
marked (`markUnits`, `unitWidth`). Any other program is left as it is.
-/

namespace safecc.Front.Ast

/-- What is known of the types with names: the tags of the structure and union types with
bit-fields, at any depth, the typedef names of types made of them, and the
typedef names of `volatile`-qualified types. -/
structure BitTypes where
  tags : List String := []
  tds : List String := []
  vols : List String := []

/-- Whether a specifier is the qualifier `volatile` or names a type that is qualified so
(§6.7.3p1). -/
def BitTypes.vol (T : BitTypes) : Spec → Bool
  | .qual k => k == "volatile"
  | .typedefName x => T.vols.contains x
  | _ => false

mutual
/-- Whether a specifier is of a type that has bit-fields, at any depth. -/
def BitTypes.bits (T : BitTypes) : Spec → Bool
  | .su _ _ ms => T.bitsM ms
  | .suRef _ t => T.tags.contains t
  | .typedefName x => T.tds.contains x
  | _ => false

def BitTypes.bitsS (T : BitTypes) : List Spec → Bool
  | [] => false
  | s :: ss => T.bits s || T.bitsS ss

def BitTypes.bitsM (T : BitTypes) : List StructDecl → Bool
  | [] => false
  | .field ss ds :: ms => (ds.any fun | .mk _ w => w.isSome) || T.bitsS ss || T.bitsM ms
  | .assert .. :: ms => T.bitsM ms
end

mutual
/-- The types with names after a specifier: the tags that it defines, those in its
members first. -/
def BitTypes.spec (T : BitTypes) : Spec → BitTypes
  | .su _ t ms =>
    let T := T.members ms
    match t with
    | some t => if T.bitsM ms then { T with tags := t :: T.tags } else T
    | none => T
  | _ => T

def BitTypes.specs (T : BitTypes) : List Spec → BitTypes
  | [] => T
  | s :: ss => (T.spec s).specs ss

def BitTypes.members (T : BitTypes) : List StructDecl → BitTypes
  | [] => T
  | .field ss _ :: ms => (T.specs ss).members ms
  | .assert .. :: ms => T.members ms
end

/-- The types with names after a declaration (§6.7.8p3). -/
def BitTypes.decl (T : BitTypes) : Decl → BitTypes
  | .decl ss ds =>
    let T := T.specs ss
    if ss.any fun | .storage k => k == "typedef" | _ => false then
      let xs := ds.filterMap (·.d.name?)
      { T with tds := if T.bitsS ss then xs ++ T.tds else T.tds,
               vols := if ss.any T.vol then xs ++ T.vols else T.vols }
    else T
  | .assert .. => T

/-- Whether specifiers give a `volatile`-qualified type with bit-fields. -/
def BitTypes.both (T : BitTypes) (ss : List Spec) : Bool := ss.any T.vol && T.bitsS ss

/-- Whether a specifier defines a structure or union type with a bit-field that is
`volatile`, or with a member of a `volatile`-qualified type with bit-fields. -/
def BitTypes.volMem (T : BitTypes) : Spec → Bool
  | .su _ _ ms => ms.any fun
    | .field ss ds => T.both ss || ss.any T.vol && ds.any fun | .mk _ w => w.isSome
    | .assert .. => false
  | _ => false

/-- Whether an expression has a type name of a `volatile`-qualified type with
bit-fields: a cast or a compound literal. -/
def BitTypes.volE (T : BitTypes) : Expr → Bool
  | .cast (.mk ss _) _ | .compound (.mk ss _) _ _ => T.both ss
  | _ => false

mutual
/-- The parameters in a declarator (§6.7.6.3). -/
def Declarator.params : Declarator → List Param
  | .mk _ d => d.params

def DirectDecl.params : DirectDecl → List Param
  | .none | .ident _ => []
  | .paren d => d.params
  | .array d _ _ => d.params
  | .func d ps _ => ps ++ d.params
end

/-- The declarations of an external declaration, those of a function definition
with it, and its parameters as declarations. -/
def ExtDecl.declsIn (e : ExtDecl) : List Decl :=
  (match e with
    | .fn _ ss d kr _ => (.decl ss [] :: d.params.map fun | .mk ss d => .decl ss [⟨d, none⟩]) ++ kr
    | .decl .. => []) ++ e.allDecls.map (·.2)

/-- Whether a unit can access a bit-field as a volatile object. -/
def needsUnits (tu : TransUnit) : Bool :=
  let ds := tu.flatMap ExtDecl.declsIn
  let T := ds.foldl BitTypes.decl {}
  !(T.tags.isEmpty && T.tds.isEmpty && !ds.any fun | .decl ss _ => T.bitsS ss | .assert .. => false) &&
    ((ds.any fun
      | .decl ss ds => T.both ss || ds.any fun d => d.d.params.any fun | .mk ss _ => T.both ss
      | .assert .. => false) || tu.any (someX T.volE T.volMem))

mutual
/-- A specifier with the widths of all bit-fields marked (`unitWidth`). -/
def markSpec : Spec → Spec
  | .su u t ms => .su u t (markMembers ms)
  | s => s

def markSpecs : List Spec → List Spec
  | [] => []
  | s :: ss => markSpec s :: markSpecs ss

def markMembers : List StructDecl → List StructDecl
  | [] => []
  | .field ss ds :: ms =>
    .field (markSpecs ss) (ds.map fun | .mk d w => .mk d (w.map fun w => unitWidth (widthOf w).2)) :: markMembers ms
  | m :: ms => m :: markMembers ms
end

/-- `markSpec` in a declaration. -/
def markDecl : Decl → Decl
  | .decl ss ds => .decl (markSpecs ss) ds
  | d => d

mutual
/-- `markSpec` in the declarations of a statement. -/
def markStmt : Stmt → Stmt
  | .labeled l s => .labeled l (markStmt s)
  | .case e s => .case e (markStmt s)
  | .default s => .default (markStmt s)
  | .compound is => .compound (markItems is)
  | .ifThen c t => .ifThen c (markStmt t)
  | .ifElse c t e => .ifElse c (markStmt t) (markStmt e)
  | .switch c s => .switch c (markStmt s)
  | .while c s => .while c (markStmt s)
  | .doWhile s c => .doWhile (markStmt s) c
  | .for i c st s => .for i c st (markStmt s)
  | .forDecl d c st s => .forDecl (markDecl d) c st (markStmt s)
  | s => s

def markItems : List BlockItem → List BlockItem
  | [] => []
  | .decl l d :: is => .decl l (markDecl d) :: markItems is
  | .stmt l s :: is => .stmt l (markStmt s) :: markItems is
end

/-- A unit with the widths of all its bit-fields marked. -/
def markUnits (tu : TransUnit) : TransUnit := tu.map fun
  | .fn l ss d kr body => .fn l (markSpecs ss) d (kr.map markDecl) (markItems body)
  | .decl l d => .decl l (markDecl d)

/-- The unit with its bit-fields marked, if it needs that and has one declarator in each
declaration (`extSingle`). -/
def volUnit (tu : TransUnit) : TransUnit :=
  if needsUnits tu && tu.all extSingle then markUnits tu else tu

/-- A unit with more than one declarator in a declaration is left as it is. -/
theorem volUnit_multi {tu : TransUnit} (h : tu.all extSingle = false) : volUnit tu = tu := by
  simp [volUnit, h]

/-- So is one that cannot access a bit-field as a volatile object. -/
theorem volUnit_same {tu : TransUnit} (h : needsUnits tu = false) : volUnit tu = tu := by
  simp [volUnit, h]

end safecc.Front.Ast
