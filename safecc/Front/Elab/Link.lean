-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Elab.Stmt
import safecc.Front.NameLits
import safecc.Front.Fp.Link
import safecc.Front.Fp.LdOk

/-!
# Translation units and the program

A program is a set of translation units (§5.1.1.1). Each is elaborated
on its own, with its own file scope; then the units are put together as
translation phase 8 says (§5.1.1.2): the references to an object or
function with external linkage are resolved to its definition.

* **Linkage** (§6.2.2). An identifier with external linkage is the same
  object or function in every unit; one with internal linkage is one of
  the unit (`linkName`).
* **Types across units** (§6.2.7p1). A structure or union type that two
  units declare is two types, which are compatible if their tags are the
  same and, when both are complete, their members correspond. The core
  program has one type for them (`mergeTags`).
* **Definitions** (§6.9p5). An object or function with external linkage
  that is used has one external definition in the program. An inline
  definition (§6.7.4p7) is not one, and a call may use the external
  definition instead of it: so every call does, and the inline
  definitions are not part of the core program.
* **Declarations** of the same object or function in two units have
  compatible types; §6.2.7p2 leaves other programs undefined, and they
  are rejected.
-/

namespace safecc.Front.Elab

open safecc.C

/-! ## The types of two translation units -/

/-- Whether a character is one of a tag of the core program. -/
def isTagChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.'

/-- The tag `t` of the core program with `ren` of the tags in it: `t`
itself is one, or it is the tag of a block of arguments, which spells
the types of the arguments (`blockPtr`). -/
def renameTag (ren : String → String) (t : String) : String :=
  if !t.startsWith ".args(" then ren t
  else
    -- a tag follows `struct` or `union` and a space
    let step (acc : String × String × String) (w : List Char) : String × String × String :=
      let (out, p2, p1) := acc
      let w := String.ofList w
      let w' := if p1 == " " && (p2 == "struct" || p2 == "union") then ren w else w
      (out ++ w', p1, w)
    ((t.toList.splitBy fun a b => isTagChar a == isTagChar b).foldl step ("", "", "")).1

/-- A structure or union type of the program: its tag in the core
program, its kind, its tag in the source, its translation unit, and its
definition if it is complete. -/
structure TagRec where
  core : String
  kind : CompositeKind
  src : String
  unit : Nat
  defn : Option CompositeDef

/-- The structure and union types of the program: the complete ones in
the order they were completed, then the others. -/
def tagRecs (s : St) : List TagRec :=
  let complete := s.composites.toList.filterMap fun d =>
    (s.tagSrc.lookup d.tag).map fun (k, src, u) =>
      ({ core := d.tag, kind := k, src := src, unit := u, defn := some d } : TagRec)
  let rest := s.tagSrc.reverse.filterMap fun (c, k, src, u) =>
    if s.composites.any (·.tag == c) then none
    else some ({ core := c, kind := k, src := src, unit := u, defn := none } : TagRec)
  complete ++ rest

/-- What two complete types of two units have in common if they are
compatible (§6.2.7p1), given the tags `cls` of the types that count as
one: the members in order with their names, types and alignment, the
widths of the bit-fields, the flexible array member, and the qualifiers
of the members. -/
def tagSig (s : St) (cls : String → String) (d : CompositeDef) :
    CompositeDef × List BitField × Option (String × CType × Bool × Bool × Nat) ×
      List (String × Bool × Bool) :=
  let ty := Fp.tagTy cls
  ({ d with tag := "", members := d.members.map fun m => { m with ty := ty m.ty } },
   (s.bitFields.lookup (d.kind, d.tag)).getD [],
   (s.flex.lookup (d.kind, d.tag)).map (fun (f, t, c, v, off) => (f, ty t, c, v, off)),
   (s.memberQuals.filter fun q => q.1.1 == d.kind && q.1.2.1 == d.tag).map fun q => (q.1.2.2, q.2))

/-- One step of telling apart the types that are not compatible: `cls`
gives each type the first of those it counts as one with. Complete types
stay together if what they have in common (`tagSig`) is equal. A type
that is not complete is compatible with every type of its tag (§6.2.7p1);
it stays with the complete ones if they are still one. -/
def refineTags (s : St) (recs : List TagRec) (cls : List (String × String)) :
    List (String × String) :=
  let cl (t : String) : String := (cls.lookup t).getD t
  let keyed := recs.map fun r => (r.core, cl r.core, r.defn.map (tagSig s cl))
  let complete := keyed.filter (·.2.2.isSome)
  let others := keyed.filter (·.2.2.isNone)
  let cnew := complete.map fun k =>
    (k.1, ((complete.find? fun k' => k'.2 == k.2).map (·.1)).getD k.1)
  let inew := others.map fun k =>
    let reps := ((complete.filter (·.2.1 == k.2.1)).map fun k' => (cnew.lookup k'.1).getD k'.1).eraseDups
    match reps with
    | [r] => (k.1, r)
    | _ => (k.1, ((others.find? (·.2.1 == k.2.1)).map (·.1)).getD k.1)
  cnew ++ inew

/-- `refineTags` until nothing changes. -/
def fixTags (s : St) (recs : List TagRec) : Nat → List (String × String) → List (String × String)
  | 0, cls => cls
  | n + 1, cls =>
    let cls' := refineTags s recs cls
    if cls' == cls then cls else fixTags s recs n cls'

/-- The types of two translation units that are compatible (§6.2.7p1)
are one type of the core program: the tags of the types that are not the
first of those they are one with, each with the tag of the first. A type
is one with the first type that it is compatible with if that is a type
of another unit, or one of the same unit that a type of another unit is
compatible with.
Types count as compatible if their kinds and tags are the same, or both
have no tag, and, when both are complete, the members are the same in
this order, given the types that are compatible. Where the standard asks
for less (members of compatible types, the members of a union in any
order), the types stay two. -/
def mergeTags (s : St) : List (String × String) :=
  let recs := tagRecs s
  let init := recs.map fun r =>
    (r.core, ((recs.find? fun r' => r'.kind == r.kind && r'.src == r.src).map (·.core)).getD r.core)
  let cls := fixTags s recs (recs.length + 1) init
  let unitOf (t : String) : Nat := ((recs.find? (·.core == t)).map (·.unit)).getD 0
  cls.filter fun (c, r) =>
    c != r && (cls.filter (·.2 == r)).any fun (c', _) => unitOf c' != unitOf r

/-! ## Translation units -/

/-- The end of a translation unit: what is asked of the functions it
declares, and a new file scope for the next unit (§6.2.1p4). -/
def closeUnit : E Unit := do
  modify fun s => { s with line := 0, fname := "" }
  let s ← get
  for (x, c, internal) in s.links.reverse do
    match s.funIdx c with
    | some i =>
      let f := s.funSigs[i]!
      if internal then
        -- §6.9p3: an identifier with internal linkage that is used is defined in the unit
        if !f.defined && s.refs.contains c then
          err s!"the function '{x}' is used but not defined"
      else
        -- §6.7.4p7: an inline function with external linkage is defined in the unit
        if f.anyInline && !f.defined then
          err s!"the function '{x}' is declared with inline and is not defined in the \
            translation unit (C17 6.7.4p7)"
        if f.defined && f.inlineOnly then
          if let some bad := f.inlBad then
            err s!"the inline definition of '{x}', a function with external linkage, {bad} \
              (C17 6.7.4p3)"
    | none => pure ()
  set { s with ids := [[]], tags := [[]], links := [], unit := s.unit + 1 }

/-- The name of an object or function for a message: the name in the
core program without what tells the translation unit (`linkName`). -/
def shownName (s : St) (c : Ident) : String :=
  if !s.multi then c
  else
    match (c.splitOn ".u").reverse with
    | n :: rest => if !rest.isEmpty && !n.isEmpty && n.all Char.isDigit
                   then ".u".intercalate rest.reverse else c
    | [] => c

/-- §6.9.2p2 and EXAMPLE 2 of §6.9.2p5: an object of array type of unknown
size that has only tentative definitions, with external linkage, is
defined as if with the initializer `{ 0 }`, so its array has one element. -/
def completeTentative (d : GlobalObj) : GlobalObj :=
  match d.ty.ty with
  | .array e 0 =>
    if d.tentative && d.init.isNone && !d.internal then
      { d with ty := { d.ty with ty := .array e 1 } } else d
  | _ => d

theorem completeTentative_sized {dm : DataModel} {env : TypeEnv} {d : GlobalObj}
    (h : (sizeAlign dm env d.ty.ty).isSome = true) : completeTentative d = d := by
  unfold completeTentative
  split
  · rename_i e h0; rw [h0] at h; simp [sizeAlign] at h
  · rfl

/-- The object among `objs` whose type in a block (`GlobalObj.inner`) is not
compatible with that of another of its declarations (§6.2.7p2), if there is one,
with the two types: `rty` gives the types as those of the whole program. -/
def innerBad (rty : CType → CType) (objs : List GlobalObj) : Option (Ident × CType × CType) :=
  objs.findSome? fun o => o.inner.bind fun u => objs.findSome? fun g =>
    if g.name == o.name && (g.unit == o.unit || !g.internal && !o.internal) then
      ([(completeTentative g).ty.ty] ++ g.inner.toList).findSome? fun t =>
        if compatible (rty u) (rty t) then none else some (o.name, u, t)
    else none

/-- The program of the translation units that were elaborated
(translation phase 8, §5.1.1.2). -/
def link (s : St) : Except String Program := do
  let dm := s.dm
  let merged := if s.multi then mergeTags s else []
  let ren : String → String := renameTag fun t => (merged.lookup t).getD t
  let rty : CType → CType := if s.multi then Fp.tagTy ren else id
  -- for the messages: types with the tags of the source, and the files of the units
  let showTy (t : QType) : String :=
    (if t.const then "const " else "") ++ (if t.volatile then "volatile " else "") ++
      toString (Fp.tagTy (fun c => ((s.tagSrc.lookup c).map (·.2.1)).getD c) t.ty)
  let file (u : Nat) : String := s.files[u]?.getD ""
  -- the functions, and for each that is defined the unit whose definition is taken
  let sigs := s.funSigs.toList
  let mut keep : List (Ident × Nat) := []
  for f in sigs do
    let group := if s.multi then sigs.filter (·.name == f.name) else [f]
    if group.head?.map (·.unit) != some f.unit then continue
    if s.multi && s.objs.any (·.name == f.name) then
      throw s!"'{f.name}' is declared as an object and as a function (C17 6.2.7p2)"
    -- §6.2.7p2: the declarations of a function have compatible types
    for g in group do
      for h in group do
        if g.unit < h.unit && !funCompatible (rty g.ty) (g.old.map (·.map rty)) (rty h.ty)
            (h.old.map (·.map rty)) then
          throw s!"'{f.name}' is declared with the type {showTy { ty := g.ty }} in {file g.unit} \
            and with the type {showTy { ty := h.ty }} in {file h.unit} (C17 6.2.7p2)"
    -- §6.9p5, §6.7.4p7: one external definition; an inline definition is none
    let isInline (g : FunSig) : Bool := g.inlineOnly && !g.internal
    let external := group.filter fun g => g.defined && !isInline g
    match external with
    | g :: h :: _ =>
      throw s!"the function '{f.name}' is defined in {file g.unit} and in {file h.unit} \
        (C17 6.9p5)"
    | [g] => keep := (f.name, g.unit) :: keep
    | [] =>
      if s.refs.contains f.name then
        if group.any (·.defined) then
          throw s!"the function '{f.name}' is used and has no external definition, only an \
            inline definition (C17 6.7.4p7, 6.9p5)"
        throw s!"the function '{f.name}' is used but not defined"
  -- §5.1.2.2.1: `int main(void)` or `int main(int argc, char *argv[])`
  let argvT : CType := .pointer {} (.pointer {} (.int .char))
  let mainArgs : CType := .function (.int .int) [.int .int, argvT] false
  let mains := sigs.filter fun f => f.name == "main" && !f.internal
  if mains.isEmpty then throw "the program has no function 'main' (C17 5.1.2.2.1)"
  let withArgs ← (match mains.find? fun f => keep.contains (f.name, f.unit) with
    | some f =>
      -- a definition without a prototype has the type of its parameters
      let ty := match f.old, f.ty with
        | some ps, .function r _ _ => if isNoProto f.ty then .function r ps false else f.ty
        | _, t => t
      if ty == .function (.int .int) [] false then pure false
      else if ty == mainArgs then pure true
      else throw "main is not defined as int main(void) or int main(int, char **) \
        (C17 5.1.2.2.1)"
    | none => throw "the function 'main' is not defined" : Except String Bool)
  let funs := (s.funs.toList.zip s.funUnits.toList).filterMap fun (d, u) =>
    if keep.contains (d.name, u) then some d else none
  -- the objects
  let objs := s.objs.toList
  if let some (x, t, u) := innerBad rty objs then
    throw s!"'{shownName s x}' is declared with the type {showTy { ty := t }} in a block and with \
      the type {showTy { ty := u }} (C17 6.2.7p2)"
  let mut globals : Array GlobalVar := #[]
  for o in objs do
    let group := if s.multi then objs.filter (·.name == o.name) else [o]
    if group.head?.map (·.unit) != some o.unit then continue
    let x := shownName s o.name
    -- §6.2.7p2: the declarations of an object have compatible types
    for g in group do
      for h in group do
        if g.unit < h.unit && (!compatible (rty g.ty.ty) (rty h.ty.ty) || g.ty.const != h.ty.const
            || g.ty.volatile != h.ty.volatile) then
          throw s!"'{x}' is declared with the type {showTy g.ty} in {file g.unit} and with the \
            type {showTy h.ty} in {file h.unit} (C17 6.2.7p2)"
    -- §6.9p5: one definition; a tentative definition is one (§6.9.2p2)
    match group.filter fun g => g.init.isSome || g.tentative with
    | [] => if s.refs.contains o.name then throw s!"the object '{x}' is used but not defined"
    | [d₀] =>
      -- §6.9.2p2, EXAMPLE 2 of §6.9.2p5: an array of unknown size that is
      -- only tentatively defined, with external linkage, has one element
      let d := completeTentative d₀
      if (sizeAlign dm s.tenv d.ty.ty).isNone then
        throw s!"the object '{x}' has the incomplete type {d.ty.ty} (C17 6.9.2p3)"
      -- §6.7.5p7: a declaration has the alignment specifier of the definition, or none
      for g in group do
        if g.align != 0 && g.align != d.align then
          throw s!"the object '{x}' is declared with an alignment specifier in {file g.unit} that \
            its definition in {file d.unit} does not have (C17 6.7.5p7)"
      globals := globals.push
        { name := d.name, ty := d.ty.ty, readOnly := d.ty.const, init := d.init.getD [],
          -- §6.7.5p6: the strictest alignment its declarations ask for
          align := group.foldl (fun a g => max a g.align) 0 }
    | g :: h :: _ =>
      throw s!"the object '{x}' is defined in {file g.unit} and in {file h.unit} (C17 6.9p5)"
  -- one definition for the types that are one
  let composites := s.composites.toList.filter fun d => ren d.tag == d.tag
  let done (p : Program) : Program := if s.multi then Fp.mapProgram rty ren p else p
  if !withArgs then
    return done { composites := composites, globals := globals.toList, funs := funs,
                  main := "main" }
  -- The program is started without arguments: `argc` is 0 and `argv[0]` a
  -- null pointer (§5.1.2.2.1p2). The entry point is a function that calls
  -- `main` so; reaching the end of `main` returns 0 (§5.1.2.2.3).
  let argv : GlobalVar := { name := ".argv", ty := .array (.pointer {} (.int .char)) 1 }
  let call : Expr := .call mainArgs (.funcAddr "main") [.intConst .int 0, .decay (.var ".argv")]
  let entry : FunDef :=
    { name := ".start", ret := .int .int, params := [], body := Stmt.return (some call) }
  let ret0 : Stmt := Stmt.return (some (.intConst .int 0))
  let funs := funs.map fun f =>
    if f.name == "main" then { f with body := .seq f.body ret0 } else f
  return done { composites := composites, globals := globals.toList ++ [argv],
                funs := funs ++ [entry], main := ".start" }

/-- The core program of translation units (§6.9), each with the name of
its file, for the data model `dm`. An error in a unit of several names
the file. With `guard`, the indices of arrays are checked (`guardIndex`),
as the safe profile takes them. Each declaration is
first given one declarator (`Ast.splitUnit`, §6.7p1, §6.7.2.1p1). With the
functions for floating arithmetic that the program calls
(`Front.Fp.fpUses`). -/
def elabUnits (dm : DataModel) (tus : List (String × Ast.TransUnit)) (guard : Bool := false) :
    Except String (Program × List String) := do
  let multi := tus.length > 1
  -- all units of a program agree on what a volatile access to a bit-field is
  -- (`Ast.volUnit`)
  let tus := if multi && tus.any (fun (_, tu) => Ast.needsUnits (Ast.splitUnit tu)) then
      tus.map fun (file, tu) => (file, Ast.markUnits (Ast.splitUnit tu))
    else tus
  let run : E Unit := do
    for (file, tu) in tus do
      let unit : E Unit := do
        -- each declaration with one declarator (§6.7p1, `Ast.splitUnit`),
        -- after the arrays of the string literals (§6.4.5p6,
        -- `Ast.strDecls`): `Ast.unitDecls`
        for d in Ast.unitDecls (Ast.splitUnit tu) (solo := !multi) do
          match d with
          | .fn l specs d kr body =>
            modify fun s => { s with line := l }
            elabFun specs d kr body
          | .decl l d =>
            modify fun s => { s with line := l }
            let _ ← elabDecl d
        closeUnit
      if multi then
        try unit catch e => throw s!"{file}: {e}"
      else unit
  -- the names are for the messages about several units: the program of
  -- one unit does not depend on the name of its file
  let files := if multi then (tus.map (·.1)).toArray else #[""]
  let ((), s) ← run.run
    { dm := dm, multi := multi, files := files, guard := guard }
  let p ← link s
  let used := Front.Fp.fpUses p
  return (Front.Fp.withLd p used, used)

/-- The core program of one translation unit. -/
def elabUnit (dm : DataModel) (tu : Ast.TransUnit) : Except String (Program × List String) :=
  elabUnits dm [("", tu)]

/-- The core program of translation units for the target `t`: floating
values are the integers of their encodings, or structures of two for
`long double`, and the functions for floating arithmetic that the
program calls are part of it, with those they call (`Front.Fp.needed`).
`safecc.Front.Fp.Correct` and `safecc.Front.Fp.Correct128` prove that
they compute what the model of `safecc.C.Ieee` says, and
`safecc.Front.Fp.Map` that replacing the floating types keeps the meaning
of the program. A program with a `long double` has the structure for it
(`Front.Fp.withLd_ok`). -/
def elabProgram (t : Target) (tus : List (String × Ast.TransUnit)) (guard : Bool := false) :
    Except String Program := do
  let (p, used) ← elabUnits t.dataModel tus guard
  let p := Fp.coreProgram p
  if used.isEmpty then return p
  if p.funs.any (·.name.startsWith Fp.pre) then
    throw s!"an identifier that starts with {Fp.pre} is reserved for floating-point arithmetic"
  return { p with funs := Front.Fp.needed used ++ p.funs }

end safecc.Front.Elab

namespace safecc.Front

/-- The error for a translation unit that declares a name of the implementation (§7.1.3p2, `Ast.reservedDecl`), with
the file's name if there are several. -/
def reservedError (tus : List (String × Ast.TransUnit)) : Option String :=
  tus.findSome? fun (path, tu) => (Ast.reservedDecl tu).map fun x =>
    (if tus.length > 1 then path ++ ": " else "") ++
      s!"{x} is declared, and the names that begin with __safecc_ are reserved for the implementation (C17 7.1.3p1, p2)"

/-- The core program of the files `files`, each a path with its text and
a translation unit of the program, for target `t`: translation phases 1
to 7 for each (`parseFile`), then elaboration. An error in a file of
several names the file. With `guard`, the indices of arrays are checked
(`Elab.guardIndex`), as the safe profile takes them. With `own` the texts are the implementation's, which declare its
names. -/
def elabFiles {m : Type → Type} [Monad m] (t : Target) (read : String → m (Option String))
    (files : List (String × String)) (guard : Bool := false) (own : Bool := false) :
    m (Except String safecc.C.Program) := do
  let mut tus : List (String × Ast.TransUnit) := []
  for (path, src) in files do
    match ← parseFile t read path src with
    | .error e => return .error (if files.length > 1 then s!"{path}: {e}" else e)
    | .ok tu => tus := tus ++ [(path, tu)]
  if !own then
    if let some e := reservedError tus then return .error e
  if tus.length > 1 then
    if let some x := Ast.threadMixed (tus.map fun (_, tu) => Ast.splitUnit tu) then
      return .error s!"'{x}' is declared with _Thread_local and without it (C17 6.7.1p3)"
  return Elab.elabProgram t tus guard

/-- The core program of the file `path` with text `src`, the one
translation unit of a program. -/
def elabFile {m : Type → Type} [Monad m] (t : Target) (read : String → m (Option String))
    (path src : String) (guard : Bool := false) (own : Bool := false) :
    m (Except String safecc.C.Program) :=
  elabFiles t read [(path, src)] guard own

end safecc.Front
