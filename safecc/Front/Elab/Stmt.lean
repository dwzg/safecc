-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Elab.Expr
import safecc.Front.Elab.FastInit

/-!
# Elaboration of declarations, statements and programs

* **Declarations** (§6.7). An object of a block gets a core name of its
  own (`localName`) and is declared at the head of the core block, which
  is where its lifetime starts (§6.2.4p6); a declaration without an
  initializer becomes `uninit`, which makes the value indeterminate each
  time it is reached (§6.8p3). An object of a block with `static` is an
  object of the program under another name; one with `extern` is the
  object of the program of that name (§6.2.2p4).
* **Statements** (§6.8) map to the core statements one to one; the
  clauses of `for` are a block (§6.8.5p5). The constraints on `case`,
  `default`, `break`, `continue`, `goto` and `return` are checked.
* **External declarations** (§6.9). Declarations of the same object or
  function in a translation unit have to give it the same type (§6.2.7p2
  leaves other cases undefined); each identifier with linkage has a name
  in the core program that tells which object or function of the program
  it is (`linkName`, §6.2.2). `safecc.Front.Elab.Link` puts the
  translation units together.

Not supported yet: what `safecc.Front.Elab.Expr` lists.
-/

namespace safecc.Front.Elab

open safecc.C

/-- A statement list as one statement. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (seqs ss)

/-- The statements that initialize the automatic object `lv` of type `t`
with `i`, and the completed type. -/
def autoInit (t : QType) (lv : Expr) (i : Ast.Init) : E (List Stmt × CType) := do
  let (leaves, used) ← initObject fuel t.ty 0 lv i
  let (es, ty) ← autoStores t lv leaves used
  return (es.map Stmt.expr, ty)

/-- The initialization of the automatic object `x`, the core object `c`
of type `t`, where its declaration with the initializer `i` is reached,
and the completed type (`autoInit`). The declaration of the object of a
compound literal (`isLitName`, `Ast.litDecl`) initializes nothing: only
the type is taken (§6.7.9p22), and the state is as it was. -/
def declInit (x : String) (t : QType) (c : Ident) (i : Ast.Init) : E (List Stmt × CType) := do
  if isLitName x then
    if !isIncompleteArray t.ty && !(← isComplete t.ty) then
      err s!"a compound literal of the incomplete type {t.ty} (C17 6.5.2.5p1)"
    let s ← get
    let (_, ty) ← autoInit t (.var c) i
    set s
    return ([], ty)
  else autoInit t (.var c) i

/-- The constant initializer of an object with static storage duration
(§6.7.9p4), and the completed type. -/
def staticInit (t : QType) (i : Ast.Init) : E (List InitItem × CType) := do
  let (leaves, used) ← initObject fuel t.ty 0 (.var "") i
  staticItems t leaves used

/-- The linkage that a declaration gives the identifier `x` (§6.2.2p3–p5),
as the name of the object or function in the core program: `storage` is
the storage-class specifier of the declaration, which is at file scope or
has `extern` or declares a function, and `isFun` tells a function. An
identifier with external linkage has its own name there. So has one with
internal linkage if the program is one translation unit; in a program of
several its name tells the unit, as it is an object or function of its
own in each (§6.2.2p2). A unit that has the identifier with both linkages
is undefined (§6.2.2p7) and rejected. -/
def linkName (x : String) (storage : Option String) (isFun : Bool) : E Ident := do
  let s ← get
  let prior := s.links.lookup x
  -- §6.2.2p4, p5: with `extern`, and for a function without a storage-class
  -- specifier, the linkage of a prior declaration that is visible
  let bound : Option Binding := s.ids.findSome? (·.lookup x)
  let visible : Option Bool :=
    match prior, bound with
    | some (c, i), some (.var c' _ true) => if c == c' then some i else none
    | some (c, i), some (.func c' _) => if c == c' then some i else none
    | _, _ => none
  let internal :=
    if storage == some "static" then true
    else if storage == some "extern" || isFun then visible.getD false
    else false
  match prior with
  | some (c, i) =>
    if i != internal then
      err s!"'{x}' is declared with internal and with external linkage (C17 6.2.2p7)"
    return c
  | none =>
    let c := if internal && s.multi then s!"{x}.u{s.unit}" else x
    set { s with links := (x, c, internal) :: s.links }
    return c

/-- Whether two declarations of a function give it compatible types
(§6.2.7p2, §6.7.6.3p15): the type of each and, if it is of a definition
without a prototype, the promoted types of the parameters. -/
def funCompatible (t : CType) (told : Option (List CType)) (u : CType)
    (uold : Option (List CType)) : Bool :=
  -- a type without a prototype and one with: the parameters are their own
  -- promotions, or, if the first is that of a definition, the promoted
  -- types of its parameters
  let fits (proto : CType) (old : Option (List CType)) : Bool :=
    match proto, old with
    | .function _ ps v, some qs => !v && compatibles ps qs
    | .function _ ps v, none => protoFitsNone ps v
    | _, _ => false
  let ret : CType → CType
    | .function r _ _ => r
    | t => t
  if !compatible (ret t) (ret u) then false
  else match isNoProto t, isNoProto u with
    | true, true => true
    | true, false => fits u told
    | false, true => fits t uold
    | false, false => compatible t u

/-- Declare the function `x` with the type `ty` (§6.7.6.3), or define it;
`c` is its name in the core program, and `old` gives the promoted types
of the parameters of a definition without a prototype. `file` tells a
declaration at file scope, `inl` one with `inline`, and `ext` one with
`extern` (§6.7.4p7). Returns the type after this declaration, the
composite of the types of its declarations in the translation unit
(§6.2.7p4). -/
def declareFun (x : String) (c : Ident) (ty : CType) (define : Bool)
    (old : Option (List CType) := none) (file : Bool := true) (inl : Bool := false)
    (ext : Bool := false) (counts : List (Nat × Nat) := []) : E CType := do
  let s ← get
  if (s.objIdx c).isSome then err s!"'{x}' is declared as an object and as a function"
  let only := !file || (inl && !ext)
  match s.funIdx c with
  | some i =>
    let f := s.funSigs[i]!
    if !funCompatible f.ty f.old ty old then
      err s!"'{x}' is declared with the types {f.ty} and {ty} (C17 6.7p4)"
    if f.defined && define then err s!"the function '{x}' is defined twice (C17 6.9p3)"
    -- the composite type (§6.2.7p3), with a prototype if one has it
    let ty' := compositeTy f.ty ty
    -- the declarations that say which parameters count which say the same
    if !f.counts.isEmpty && !counts.isEmpty && f.counts != counts then
      err s!"'{x}' is declared with __counted_by for other parameters than before"
    let f' : FunSig :=
      { f with ty := ty', defined := f.defined || define, old := f.old <|> old,
               inlineOnly := f.inlineOnly && only, anyInline := f.anyInline || inl,
               counts := if counts.isEmpty then f.counts else counts }
    set { s with funSigs := s.funSigs.set! i f' }
    return ty'
  | none =>
    let f : FunSig :=
      { name := c, ty := ty, defined := define, old := old, unit := s.unit,
        internal := s.links.any fun l => l.2.1 == c && l.2.2,
        inlineOnly := only, anyInline := inl, counts := counts }
    set { s with funSigs := s.funSigs.push f }
    return ty

/-- Declare or define the object `x` with static storage duration
(§6.9.2), whose name in the core program is `name`: `init` is the
initializer of a definition, `tentative` tells a definition without one.
Returns its type after this declaration, the composite of the types of
its declarations in the translation unit (§6.2.7p4). -/
def declareObj (x : String) (name : Ident) (ty : QType) (init : Option (List InitItem))
    (tentative : Bool) : E QType := do
  let s ← get
  if (s.funIdx name).isSome then err s!"'{x}' is declared as a function and as an object"
  match s.objIdx name with
  | some i =>
    let o := s.objs[i]!
    if !compatible o.ty.ty ty.ty || o.ty.const != ty.const || o.ty.volatile != ty.volatile then
      err s!"'{x}' is declared with the types {o.ty.ty} and {ty.ty} (C17 6.7p4)"
    if o.init.isSome && init.isSome then err s!"the object '{x}' is defined twice (C17 6.9p5)"
    -- the composite type (§6.2.7p3)
    let ty' := { o.ty with ty := compositeTy o.ty.ty ty.ty }
    let o' := { o with ty := ty', init := init <|> o.init, tentative := o.tentative || tentative }
    set { s with objs := s.objs.set! i o' }
    return ty'
  | none =>
    let o : GlobalObj :=
      { name := name, ty := ty, init := init, tentative := tentative, unit := s.unit,
        internal := s.links.any fun l => l.2.1 == name && l.2.2 }
    set { s with objs := s.objs.push o }
    return ty

/-- `declareObj` for a declaration in a block with `extern` (§6.2.2p4): the size
of an array that no declaration at file scope before says is the size in this
block only (§6.2.7p4), and goes to `GlobalObj.inner`. -/
def declareInner (x : String) (name : Ident) (ty : QType) : E QType := do
  let s ← get
  let old := (s.objIdx name).map (s.objs[·]!)
  match ty.ty with
  | .array e (_ + 1) =>
    if old.any (!isIncompleteArray ·.ty.ty) then return ← declareObj x name ty none false
    let _ ← declareObj x name { ty with ty := .array e 0 } none false
    if let some u := old.bind (·.inner) then
      if !compatible u ty.ty then
        err s!"'{x}' is declared with the types {u} and {ty.ty} (C17 6.2.7p2)"
    modify fun s => { s with objs := s.objs.map fun o =>
      if o.name == name && o.unit == s.unit then { o with inner := some ty.ty } else o }
    return ty
  | _ => declareObj x name ty none false

/-- The init-declarators `ds` of a declaration (§6.7) whose declaration
specifiers give `info`, at file scope (`file`) or in a block: the
statements that initialize the automatic objects they declare. -/
def elabDeclarators (file : Bool) (info : SpecInfo) (ds : List Ast.InitDeclarator) :
    E (List Stmt) := do
    if ds.isEmpty && (info.isInline || info.noreturn) then
      err "a function specifier in a declaration that declares no function (C17 6.7.4p2)"
    let mut out : List Stmt := []
    for ⟨d, init⟩ in ds do
      let di ← elabDeclarator fuel info.ty d
      let some x := di.name | err "a declarator without an identifier"
      -- §6.7.4p2, p4: function specifiers are for functions, and not for `main`
      if info.isInline || info.noreturn then
        if info.storage == some "typedef" || !isFunc di.ty.ty then
          err s!"'{x}' is declared with a function specifier and is not a function (C17 6.7.4p2)"
        if x == "main" && info.storage != some "static" then
          err "a declaration of main has a function specifier (C17 6.7.4p4)"
      let isVar : Binding → Bool
        | .var _ _ true => true
        | _ => false
      let isFun : Binding → Bool
        | .func .. => true
        | _ => false
      -- §6.7.1p3, p4: _Thread_local is for objects, in a block with static
      -- or extern, and on every declaration of the object or on none
      if info.threadLocal then
        if isFunc di.ty.ty then
          err s!"the function '{x}' is declared with _Thread_local (C17 6.7.1p4)"
        if !file && info.storage.isNone then
          err s!"'{x}' is declared in a block with _Thread_local and neither static nor extern \
            (C17 6.7.1p3)"
      let noteThread (c : Ident) : E Unit := do
        match (← get).threads.lookup c with
        | some tl =>
          if tl != info.threadLocal then
            err s!"'{x}' is declared with _Thread_local and without it (C17 6.7.1p3)"
        | none => modify fun s => { s with threads := (c, info.threadLocal) :: s.threads }
      -- §6.7.5p2, p4: an alignment specifier is for an object that is not
      -- declared with register, and asks for no less than its type needs
      if info.alignas then
        if info.storage == some "typedef" || info.storage == some "register" || isFunc di.ty.ty then
          err s!"'{x}' is declared with an alignment specifier and is a typedef name, a function \
            or an object declared with register (C17 6.7.5p2)"
        checkAlignas info.align di.ty.ty s!"'{x}'"
      -- the alignment of an object with static storage duration
      let setAlign (name : Ident) : E Unit :=
        modify fun s => { s with objs := s.objs.map fun o =>
          if o.name == name && o.unit == s.unit then { o with align := max o.align info.align }
          else o }
      if info.storage == some "typedef" then
        if init.isSome then err s!"the typedef '{x}' has an initializer (C17 6.7.9p3)"
        -- §6.7p3: a typedef name may be declared again as the same type
        checkFree x fun
          | .typedef t => t.ty == di.ty.ty && t.const == di.ty.const && t.volatile == di.ty.volatile
          | _ => false
        bindId x (.typedef di.ty)
      else if isFunc di.ty.ty then
        if init.isSome then
          err (if isLitName x then "a compound literal of a function type (C17 6.5.2.5p1)"
            else s!"the function '{x}' has an initializer (C17 6.7.9p3)")
        if !file && (info.storage.isSome && info.storage != some "extern") then
          err s!"the function '{x}' is declared in a block with a storage-class specifier \
            other than extern (C17 6.7.1p7)"
        checkFree x isFun
        let c ← linkName x info.storage true
        let ext := info.storage == some "extern"
        bindId x (.func c (← declareFun x c di.ty.ty false none file info.isInline ext di.counts))
      else if file then
        if info.storage == some "auto" || info.storage == some "register" then
          err s!"'{x}' is declared at file scope with '{info.storage.getD ""}' (C17 6.9p2)"
        checkFree x isVar
        let c ← linkName x info.storage false
        noteThread c
        match init with
        | some i =>
          -- the object is in scope in its initializer (§6.2.1p7)
          let ty ← declareObj x c di.ty none false
          bindId x (.var c ty true)
          let (items, ty) ← staticInit di.ty i
          let ty ← declareObj x c { di.ty with ty := ty } (some items) false
          bindId x (.var c ty true)
        | none =>
          let ty ← declareObj x c di.ty none (info.storage != some "extern")
          bindId x (.var c ty true)
        setAlign c
      else if info.storage == some "extern" then
        -- §6.2.2p4: the object of the program with this name, or the one
        -- of the translation unit if a declaration with internal linkage
        -- is visible
        if init.isSome then
          err s!"'{x}' is declared in a block with extern and has an initializer (C17 6.7.9p5)"
        let c ← linkName x info.storage false
        checkFree x fun
          | .var c' _ true => c' == c
          | _ => false
        noteThread c
        -- the composite type with that of the declaration that is visible, if
        -- one is (§6.2.7p4), not of those in the scopes of other blocks
        let vis ← lookupId x
        let ty ← declareInner x c di.ty
        let ty := if isIncompleteArray di.ty.ty then (match vis with
          | some (.var c' t true) => if c' == c then t else di.ty
          | _ => di.ty) else ty
        bindId x (.var c ty true)
        setAlign c
      else if info.storage == some "static" then
        checkFree x
        let g ← newStat x
        let _ ← declareObj x g di.ty none true
        bindId x (.var g di.ty true)
        if info.threadLocal then noteThread g
        -- §6.7.4p3: not in an inline definition with external linkage
        if !di.ty.const then
          let bad := s!"defines the object '{x}' with static storage duration"
          modify fun s => { s with inlBad := s.inlBad <|> some bad }
        match init with
        | some i =>
          let (items, ty) ← staticInit di.ty i
          let ty ← declareObj x g { di.ty with ty := ty } (some items) false
          bindId x (.var g ty true)
        | none =>
          -- §6.7p7: the type is complete by the end of the declarator
          if isIncompleteArray di.ty.ty then
            err s!"the object '{x}' has the incomplete type {di.ty.ty} (C17 6.7p7)"
        setAlign g
      else
        checkFree x
        let c ← localName (autoName x)
        bindId x (.var c di.ty false)
        if info.storage == some "register" then
          modify fun s => { s with registers := c :: s.registers }
        let mut ty := di.ty.ty
        match init with
        | some i =>
          let (stmts, ty') ← declInit x di.ty c i
          -- one statement: the initialization of the object (§6.7.9p23)
          out := out ++ [seqs stmts]
          bindId x (.var c { di.ty with ty := ty' } false)
          ty := ty'
        | none =>
          -- one statement: the object is indeterminate (§6.2.4p6)
          let zeros ← bitZero fuel di.ty.ty (.var c)
          out := out ++ [seqs (.uninit c di.ty.ty :: zeros.map fun e => Stmt.expr e)]
        if !(← isComplete ty) then
          err s!"the object '{x}' has the incomplete type {ty} (C17 6.7p7)"
        modify fun s =>
          match s.blocks with
          | b :: bs => { s with blocks := (b ++ [(c, ty)]) :: bs }
          | [] => s
    return out

/-- The objects of the enclosing blocks after the last object of the innermost
one gets the type `w`, if there is one. -/
def retype (w : Option CType) (bs : List (List (Ident × CType))) : List (List (Ident × CType)) :=
  match w, bs with
  | some t, b :: bs => (match b.getLast? with
    | some (c, _) => b.dropLast ++ [(c, t)]
    | none => b) :: bs
  | _, bs => bs

/-- The init-declarators `ds` of a declaration in a block of automatic objects
with alignment specifiers (§6.7.5), whose declaration specifiers give `info`: each
as without them, but that its core object, which has at least the alignment they
ask for (§6.7.5p6), may be larger (`padType`). The type of the object is known
from its declarator, which is read once for it, or if that leaves the size of an array
open, from its initializer (§6.7.9p22). -/
def elabAligned (info : SpecInfo) : List Ast.InitDeclarator → E (List Stmt)
  | [] =>
    if info.isInline || info.noreturn then
      err "a function specifier in a declaration that declares no function (C17 6.7.4p2)"
    else return []
  | ⟨d, init⟩ :: ds => do
    let s ← get
    let di ← elabDeclarator fuel info.ty d
    let some x := di.name | err "a declarator without an identifier"
    -- §6.7.5p2, p4: an alignment specifier is for an object, and asks for no
    -- less than its type needs
    if isFunc di.ty.ty then
      err s!"'{x}' is declared with an alignment specifier and is a function (C17 6.7.5p2)"
    checkAlignas info.align di.ty.ty s!"'{x}'"
    set s
    let w ← padType di.ty.ty info.align
    let out ← elabDeclarators false { info with align := 0, alignas := false } [⟨d, init⟩]
    modify fun s => { s with blocks := retype w s.blocks }
    if isIncompleteArray di.ty.ty then
      match (← get).blocks.head?.bind (·.getLast?) with
      | some (_, t) =>
        let w ← padType t info.align
        modify fun s => { s with blocks := retype w s.blocks }
      | none => pure ()
    return out ++ (← elabAligned info ds)

/-- A declaration (§6.7), at file scope or in a block: the statements
that initialize the automatic objects it declares. -/
def elabDecl (d : Ast.Decl) : E (List Stmt) := do
  match d with
  | .assert e msg => elabAssert fuel e msg; return []
  | .decl specs ds =>
    let file ← atFileScope
    -- `struct s;` declares a new type in this scope (§6.7.2.3p7)
    match specs, ds with
    | [.suRef u tag], [] =>
      let kind : CompositeKind := if u then .union else .struct
      match ← lookupTagHere tag with
      | none =>
        let core ← if file then newCoreTag tag kind else newBlockTag tag kind
        bindTag tag { isEnum := false, kind := kind, core := core }
      | some ti =>
        if ti.isEnum || ti.kind != kind then err s!"the tag '{tag}' is of another kind (C17 6.7.2.3p2)"
      return []
    | _, _ => pure ()
    -- §6.7p2: a declaration declares a declarator, a tag or enumeration constants
    let declares : Ast.Spec → Bool
      | .su _ (some _) _ | .suRef .. | .enum .. => true
      | _ => false
    if ds.isEmpty && !specs.any declares then err "a declaration that declares nothing (C17 6.7p2)"
    let info ← elabSpecs fuel specs
    if !file && info.alignas && !info.threadLocal && (info.storage.isNone || info.storage == some "auto") then
      elabAligned info ds
    else elabDeclarators file info ds

/-- Run `p` as the contents of a block (§6.8.2): its scope, and its
objects at the head of the core block. -/
def inBlock (p : E (List Stmt)) : E Stmt := do
  modify fun s => { s with blocks := [] :: s.blocks }
  let stmts ← inScope p
  let s ← get
  set { s with blocks := s.blocks.drop 1 }
  match s.blocks.head? with
  | some [] | none => return seqs stmts
  | some decls => return .block decls (seqs stmts)

/-- A controlling expression (§6.8.4.1p1, §6.8.5p2): of scalar type. -/
def elabCond (e : Ast.Expr) (what : String) : E Expr := do
  let v ← rval (← elabExpr fuel e)
  requireScalar v what
  truth v

/-- An expression evaluated for its effects (§6.8.3p2). -/
def elabEffect (e : Ast.Expr) : E Expr := do return (← rval (← elabExpr fuel e)).e

/-- A statement that is a block (§6.8.4p3, §6.8.5p5): a selection or an iteration
statement, with its expressions, or a substatement of one. -/
def oneBlock (p : E Stmt) : E Stmt := inBlock (do return [← p])

/-- Run `p` as the body of a loop. -/
def inLoop {α : Type} (p : E α) : E α := do
  modify fun s => { s with loops := s.loops + 1 }
  let r ← p
  modify fun s => { s with loops := s.loops - 1 }
  return r

/-- A `for` statement (§6.8.5.3) with the expressions `i`, `c` and `st` and the
body `b`, but for its block. -/
def forStmt (i c st : Option Ast.Expr) (b : E Stmt) : E Stmt := do
  let i ← i.mapM elabEffect
  let c ← c.mapM (elabCond · "the condition of a for statement")
  let st ← st.mapM elabEffect
  let b ← inLoop (oneBlock b)
  return seqs ((i.map Stmt.expr).toList ++ [.for c st b])

mutual
/-- A statement (§6.8). -/
def elabStmt : Nat → Ast.Stmt → E Stmt
  | 0, _ => err "elaboration: out of fuel"
  | n + 1, s => do
    match s with
    | .labeled l b =>
      if (← get).labels.contains l then err s!"the label '{l}' is defined twice (C17 6.8.1p3)"
      modify fun s => { s with labels := l :: s.labels }
      return .labeled (.named l) (← elabStmt n b)
    | .case e b =>
      let st ← get
      match st.switches with
      | [] => err "a case label outside a switch statement (C17 6.8.1p2)"
      | (k, cs, dflt, outer) :: rest =>
        let (_, v) ← elabICE fuel e "the expression of a case label"
        let v := st.dm.convert k v
        if cs.contains v then err s!"the case value {v} appears twice (C17 6.8.4.2p3)"
        modify fun s => { s with switches := (k, v :: cs, dflt, outer) :: rest }
        return .labeled (.caseOf v) (← elabStmt n b)
    | .default b =>
      match (← get).switches with
      | [] => err "a default label outside a switch statement (C17 6.8.1p2)"
      | (k, cs, dflt, outer) :: rest =>
        if dflt then err "a switch statement with two default labels (C17 6.8.4.2p3)"
        modify fun s => { s with switches := (k, cs, true, outer) :: rest }
        return .labeled .defaultCase (← elabStmt n b)
    | .compound items => inBlock (elabItems n items)
    | .expr none => return .skip
    | .expr (some e) => return .expr (← elabEffect e)
    -- §6.8.4p3, §6.8.5p5: a selection or an iteration statement is a block, and so
    -- is each of its substatements
    | .ifThen c t => oneBlock do
      let c ← elabCond c "the condition of an if statement"
      return .ite c (← oneBlock (elabStmt n t)) .skip
    | .ifElse c t e => oneBlock do
      let c ← elabCond c "the condition of an if statement"
      let t ← oneBlock (elabStmt n t)
      return .ite c t (← oneBlock (elabStmt n e))
    | .switch c b => oneBlock do
      let v ← rval (← elabExpr fuel c)
      let st ← get
      let k := st.dm.promote (← kindOf v "the expression of a switch statement")
      set { st with switches := (k, [], false, st.loops) :: st.switches, loops := 0 }
      let b ← oneBlock (elabStmt n b)
      modify fun s => { s with switches := s.switches.drop 1, loops := st.loops }
      return .switch k (toKind k v) b
    | .while c b => oneBlock do
      let c ← elabCond c "the condition of a while statement"
      return .while c (← inLoop (oneBlock (elabStmt n b)))
    | .doWhile b c => oneBlock do
      let b ← inLoop (oneBlock (elabStmt n b))
      return .doWhile b (← elabCond c "the condition of a do statement")
    | .for i c st b => oneBlock (forStmt i c st (elabStmt n b))
    | .forDecl d c st b =>
      inBlock do
        -- §6.8.5p3: the declaration declares objects of storage class auto or register
        match d with
        | .decl specs _ =>
          let other : Ast.Spec → Bool
            | .storage "auto" | .storage "register" => false
            | .storage _ => true
            | _ => false
          if specs.any other then
            err "the declaration of a for statement has a storage-class specifier other than \
              auto and register (C17 6.8.5p3)"
        | .assert .. => pure ()
        let init ← elabDecl d
        return init ++ [← forStmt none c st (elabStmt n b)]
    | .goto l =>
      modify fun s => { s with gotos := l :: s.gotos }
      return .goto l
    | .continue =>
      if (← get).loops == 0 && ((← get).switches.all fun (_, _, _, outer) => outer == 0) then
        err "a continue statement outside a loop (C17 6.8.6.2p1)"
      return .continue
    | .break =>
      if (← get).loops == 0 && (← get).switches.isEmpty then
        err "a break statement outside a loop or switch (C17 6.8.6.3p1)"
      return .break
    | .return none =>
      if (← get).ret != .void then
        err "a return statement without an expression in a function that returns a value \
          (C17 6.8.6.4p1)"
      return .return none
    | .return (some e) =>
      let ret := (← get).ret
      if ret == .void then
        err "a return statement with an expression in a function that returns void (C17 6.8.6.4p1)"
      let v ← rval (← elabExpr fuel e)
      return .return (some (← convertTo ret { v with src := some e } "return"))

/-- The items of a block (§6.8.2). -/
def elabItems : Nat → List Ast.BlockItem → E (List Stmt)
  | 0, _ => err "elaboration: out of fuel"
  | _, [] => return []
  | n + 1, .decl l d :: rest => do
    modify fun s => { s with line := l }
    let s ← elabDecl d
    return s ++ (← elabItems n rest)
  | n + 1, .stmt l s :: rest => do
    modify fun st => { st with line := l }
    let s ← elabStmt n s
    return s :: (← elabItems n rest)
end

mutual
/-- The identifier a declarator declares (§6.7.6), if any. -/
def declaratorName : Ast.Declarator → Option String
  | .mk _ d => directName d

def directName : Ast.DirectDecl → Option String
  | .none => none
  | .ident x => some x
  | .paren d => declaratorName d
  | .array d _ _ => directName d
  | .func d _ _ => directName d
end

/-- The identifiers a declaration declares with `extern`. -/
def declExterns : Ast.Decl → List String
  | .decl specs ds =>
    let isExtern : Ast.Spec → Bool
      | .storage "extern" => true
      | _ => false
    if specs.any isExtern then ds.filterMap fun d => declaratorName d.d else []
  | .assert .. => []

mutual
/-- The identifiers that the blocks of a statement declare with `extern`
(§6.2.2p4): they name objects of the program, so the objects of the
function get other core names. -/
def stmtExterns : Ast.Stmt → List String
  | .labeled _ s | .case _ s | .default s | .ifThen _ s | .switch _ s | .while _ s
  | .doWhile s _ | .for _ _ _ s => stmtExterns s
  | .ifElse _ t e => stmtExterns t ++ stmtExterns e
  | .forDecl d _ _ s => declExterns d ++ stmtExterns s
  | .compound items => itemsExterns items
  | .expr _ | .goto _ | .continue | .break | .return _ => []

def itemsExterns : List Ast.BlockItem → List String
  | [] => []
  | .decl _ d :: rest => declExterns d ++ itemsExterns rest
  | .stmt _ s :: rest => stmtExterns s ++ itemsExterns rest
end

/-- A function definition (§6.9.1). -/
def elabFun (specs : List Ast.Spec) (d : Ast.Declarator) (kr : List Ast.Decl)
    (body : List Ast.BlockItem) : E Unit := do
  let info ← elabSpecs fuel specs
  if info.threadLocal then
    err "the storage-class specifier '_Thread_local' in a function definition (C17 6.7.1p4)"
  if info.alignas then err "an alignment specifier for a function (C17 6.7.5p2)"
  match info.storage with
  | none | some "static" | some "extern" => pure ()
  | some k => err s!"the storage-class specifier '{k}' in a function definition (C17 6.9.1p4)"
  let (d, ids) := stripIdents d
  let di ← elabDeclarator fuel info.ty d
  let some x := di.name | err "a function definition without a name"
  let (.function ret cps _) := di.ty.ty
    | err s!"'{x}' is defined with a body but is not a function"
  if x == "main" && info.storage != some "static" && (info.isInline || info.noreturn) then
    err "a declaration of main has a function specifier (C17 6.7.4p4)"
  let some params := di.params
    | err s!"the function '{x}' gets its type from a typedef (C17 6.9.1p2)"
  match ret with
  | .void => pure ()
  | t => if !(← isComplete t) then err s!"the function '{x}' returns the incomplete type {t}"
  -- §6.9.1p6: a definition without a prototype. The declarations after
  -- the declarator give the types of the identifiers of the list; `()` is
  -- an empty list. The function is called with promoted arguments
  -- (§6.5.2.2p6), so those are the types of the core parameters, and a
  -- parameter of another type is an object that gets the converted value.
  let old := isNoProto di.ty.ty
  let dm := (← get).dm
  let mut params := params
  -- the parameters that are declared with `register` (§6.7.6.3p2)
  let mut regs : List String := (Parse.declParams d).filterMap fun p =>
    match p with
    | .mk ss _ => if ss.any (fun s => match s with | .storage "register" => true | _ => false)
                  then Parse.paramName p else none
  -- the scope of what the declarations of the parameters declare is that of the
  -- body (§6.2.1p4)
  let mut sc := di.scope
  if old then
    let ids := ids.getD []
    let mut declared : List (String × QType) := []
    modify fun s => { s with ids := [] :: s.ids, tags := [] :: s.tags }
    for k in kr do
      match k with
      | .assert .. => err "a static assertion among the declarations of parameters (C17 6.9.1p6)"
      | .decl ss ds =>
        let pinfo ← elabSpecs fuel ss
        if pinfo.isInline || pinfo.noreturn then
          err "a function specifier in the declaration of a parameter (C17 6.7.4p2)"
        if pinfo.threadLocal || pinfo.alignas || (pinfo.storage.isSome && pinfo.storage != some "register") then
          err "the declaration of a parameter has a storage-class specifier other than register \
            or an alignment specifier (C17 6.9.1p6)"
        if ds.isEmpty then err "a declaration that declares no parameter (C17 6.9.1p6)"
        for ⟨pd, init⟩ in ds do
          if init.isSome then err "the declaration of a parameter has an initializer (C17 6.9.1p6)"
          let pdi ← elabDeclarator fuel pinfo.ty pd
          let some p := pdi.name | err "a declarator without an identifier"
          if pinfo.storage.isSome then regs := p :: regs
          if !ids.contains p then
            err s!"'{p}' is declared as a parameter and is not in the identifier list (C17 6.9.1p6)"
          if declared.any (·.1 == p) then err s!"the parameter '{p}' is declared twice"
          declared := declared ++ [(p, adjustParam pdi.ty)]
          bindParam p (adjustParam pdi.ty)
    let s ← get
    set { s with ids := s.ids.drop 1, tags := s.tags.drop 1 }
    sc := { ids := (s.ids.head?.getD []).filter (!isParam ·), tags := s.tags.head?.getD [] }
    params := []
    for p in ids do
      if (ids.filter (· == p)).length > 1 then
        err s!"the parameter '{p}' is twice in the identifier list (C17 6.7.6.3)"
      match declared.lookup p with
      | some t => params := params ++ [(some p, t)]
      | none => err s!"the parameter '{p}' is not declared (C17 6.9.1p6)"
  else if !kr.isEmpty then err "declarations of parameters after a parameter type list"
  let cps := if old then params.map fun (_, t) => promoteArg dm t.ty else cps
  -- with a variable number of arguments and more than seven parameters,
  -- the parameter for the others is the one for those that are not passed
  -- in registers (`blockPtr`)
  let variadic := decide (cps.getLast? = some argsTy ∧ cps.length > 8)
  let cps := if variadic then cps.dropLast else cps
  params := if variadic then params.dropLast else params
  checkFree x fun
    | .func .. => true
    | _ => false
  let c ← linkName x info.storage true
  if !di.counts.isEmpty && (old || hasBlock cps variadic || cps.getLast? == some argsTy) then
    err s!"the function '{x}' has parameters declared with __counted_by, and more parameters \
      than are passed in registers, or a variable number of them"
  bindId x (.func c (← declareFun x c di.ty.ty true (if old then some cps else none) true
    info.isInline (info.storage == some "extern") di.counts))
  let refs0 := (← get).refs.length
  modify fun s => { s with fname := x, ret := ret, used := itemsExterns body, blocks := [[]],
                           labels := [],
                           gotos := [], loops := 0, switches := [], va := none, registers := [],
                           inlBad := none, counts := [] }
  let ((ps, stmts), _) ← withScope sc do
    -- The first parameters are those of the core function. The others
    -- are objects of its outermost block, which get their values from
    -- the block of arguments (`blockPtr`) at the start.
    let k := regParams cps variadic
    let mut ps : List (Ident × CType) := []
    let mut rest : List (Ident × CType) := []
    -- parameters of a definition without a prototype whose type is not
    -- its promotion: the object, its type, and the promoted parameter
    let mut narrow : List (Ident × CType × Ident × CType) := []
    for (name, t) in params do
      let some p := name | err "a parameter without a name in a function definition (C17 6.9.1p5)"
      if !(← isComplete t.ty) then err s!"the parameter '{p}' has the incomplete type {t.ty}"
      checkFree p
      let c ← localName (paramName p)
      let pt := if old then promoteArg dm t.ty else t.ty
      if pt == t.ty then
        bindId p (.var c t false)
        if regs.contains p then modify fun s => { s with registers := c :: s.registers }
      else
        let o ← localName p
        bindId p (.var o t false)
        if regs.contains p then modify fun s => { s with registers := o :: s.registers }
        narrow := narrow ++ [(o, t.ty, c, pt)]
      if ps.length < k then ps := ps ++ [(c, pt)] else rest := rest ++ [(c, pt)]
    -- the parameters declared with `__counted_by`, for the subscripts of
    -- the body and for the check of the safe profile
    modify fun s => { s with counts := di.counts.filterMap fun (i, j) =>
      match ps[i]?, ps[j]? with
      | some (p, _), some (cn, .int kn) => some (p, cn, kn)
      | _, _ => none }
    let mut copies : List Stmt := []
    if hasBlock cps variadic then
      let bp ← localName "args"
      let bt := blockPtr cps variadic
      ps := ps ++ [(bp, bt)]
      let mut off := 0
      for (c, t) in rest do
        off ← slotAt off t
        copies := copies ++ [.expr (.assign t (.var c)
          (.load t (slotLv dm t (.cast bt slotPtr (.load bt (.var bp))) off)))]
        off := off + (← slotsOf t)
      modify fun s =>
        { s with va := if variadic then some (bp, bt, off) else none,
                 blocks := match s.blocks with
                   | b :: bs => (b ++ rest) :: bs
                   | [] => [rest] }
    for (o, t, c, pt) in narrow do
      copies := copies ++ [.expr (.assign t (.var o)
        (← convertTo t { e := .load pt (.var c), t := pt } "a parameter"))]
    modify fun s =>
      { s with blocks := match s.blocks with
                 | b :: bs => (b ++ narrow.map fun (o, t, _, _) => (o, t)) :: bs
                 | [] => [] }
    return (ps, copies ++ (← elabItems fuel body))
  let s ← get
  for l in s.gotos do
    if !s.labels.contains l then err s!"goto to the label '{l}', which is not defined (C17 6.8.6.1p1)"
  let decls := s.blocks.head?.getD []
  let f : FunDef := { name := c, ret := ret, params := ps, body := .block decls (seqs stmts),
                      counts := s.counts.map fun (p, cn, _) => (p, cn) }
  -- §6.7.4p3: what an inline definition with external linkage may not have
  let used := s.refs.take (s.refs.length - refs0)
  let bad := s.inlBad <|> (s.links.reverse.find? fun l => l.2.2 && used.contains l.2.1).map fun l =>
    s!"refers to '{l.1}', which has internal linkage"
  let sigs := match s.funIdx c with
    | some i => s.funSigs.modify i fun g => { g with inlBad := bad }
    | none => s.funSigs
  set { s with funs := s.funs.push f, funUnits := s.funUnits.push s.unit, funSigs := sigs,
               fname := "", blocks := [] }

end safecc.Front.Elab
