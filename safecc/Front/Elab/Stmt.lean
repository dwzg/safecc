-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Elab.Expr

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
* **Programs** (§6.9). Declarations of the same object or function have
  to give it the same type (§6.2.7p2 leaves other cases undefined);
  tentative definitions (§6.9.2p2) become zero-initialised objects. There
  is one translation unit: an object or function that is used has to be
  defined in it, and `main` is `int main(void)` (§5.1.2.2.1).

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

/-- The constant initializer of an object with static storage duration
(§6.7.9p4), and the completed type. -/
def staticInit (t : QType) (i : Ast.Init) : E (List InitItem × CType) := do
  let (leaves, used) ← initObject fuel t.ty 0 (.var "") i
  staticItems t leaves used

/-- Declare a function of type `ty` (§6.7.6.3), or define it; `old` gives
the promoted types of the parameters of a definition without a prototype.
Returns its type after this declaration, the composite of the types of
its declarations (§6.2.7p4). -/
def declareFun (x : String) (ty : CType) (define : Bool) (old : Option (List CType) := none) :
    E CType := do
  let s ← get
  if s.objs.any (·.name == x) then err s!"'{x}' is declared as an object and as a function"
  match s.funSigs.findIdx? (·.name == x) with
  | some i =>
    let f := s.funSigs[i]!
    -- §6.7.6.3p15: a type without a prototype and one with: the parameters
    -- are their own promotions, or, if the first is that of a definition,
    -- the promoted types of its parameters
    let fits (proto : CType) (old : Option (List CType)) : Bool :=
      match proto, old with
      | .function _ ps v, some qs => !v && ps == qs
      | .function _ ps v, none => protoFitsNone ps v
      | _, _ => false
    let ret : CType → CType
      | .function r _ _ => r
      | t => t
    let ok :=
      if ret f.ty != ret ty then false
      else match isNoProto f.ty, isNoProto ty with
        | true, true => true
        | true, false => fits ty f.old
        | false, true => fits f.ty old
        | false, false => f.ty == ty
    if !ok then
      err s!"'{x}' is declared with the types {f.ty} and {ty} (C17 6.7p4)"
    if f.defined && define then err s!"the function '{x}' is defined twice (C17 6.9p3)"
    -- the composite type (§6.2.7p3) is the one with the prototype
    let ty' := if isNoProto f.ty then ty else f.ty
    let f' : FunSig := { f with ty := ty', defined := f.defined || define, old := f.old <|> old }
    set { s with funSigs := s.funSigs.set! i f' }
    return ty'
  | none =>
    set { s with funSigs := s.funSigs.push { name := x, ty := ty, defined := define, old := old } }
    return ty

/-- Declare or define the object `name` with static storage duration
(§6.9.2): `init` is the initializer of a definition, `tentative` tells a
definition without one. Returns its type after this declaration, the
composite of the types of its declarations (§6.2.7p4). -/
def declareObj (name : Ident) (ty : QType) (init : Option (List InitItem)) (tentative : Bool) :
    E QType := do
  let s ← get
  if s.funSigs.any (·.name == name) then err s!"'{name}' is declared as a function and as an object"
  match s.objs.findIdx? (·.name == name) with
  | some i =>
    let o := s.objs[i]!
    if !compatible o.ty.ty ty.ty || o.ty.const != ty.const || o.ty.volatile != ty.volatile then
      err s!"'{name}' is declared with the types {o.ty.ty} and {ty.ty} (C17 6.7p4)"
    if o.init.isSome && init.isSome then err s!"the object '{name}' is defined twice (C17 6.9p5)"
    -- the composite type (§6.2.7p3): the size of the array, if one declaration has it
    let ty' := if isIncompleteArray o.ty.ty then ty else o.ty
    let o' := { o with ty := ty', init := init <|> o.init, tentative := o.tentative || tentative }
    set { s with objs := s.objs.set! i o' }
    return ty'
  | none =>
    set { s with objs := s.objs.push { name := name, ty := ty, init := init, tentative := tentative } }
    return ty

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
      if (← lookupTagHere tag).isNone then
        let core ← newCoreTag tag
        bindTag tag { isEnum := false, kind := if u then .union else .struct, core := core }
      return []
    | _, _ => pure ()
    -- §6.7p2: a declaration declares a declarator, a tag or enumeration constants
    let declares : Ast.Spec → Bool
      | .su _ (some _) _ | .suRef .. | .enum .. => true
      | _ => false
    if ds.isEmpty && !specs.any declares then err "a declaration that declares nothing (C17 6.7p2)"
    let info ← elabSpecs fuel specs
    let mut out : List Stmt := []
    for ⟨d, init⟩ in ds do
      let di ← elabDeclarator fuel info.ty d
      let some x := di.name | err "a declarator without an identifier"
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
      if (file || info.storage == some "extern") && info.storage != some "typedef"
          && !isFunc di.ty.ty then
        match (← get).threads.lookup x with
        | some tl =>
          if tl != info.threadLocal then
            err s!"'{x}' is declared with _Thread_local and without it (C17 6.7.1p3)"
        | none => modify fun s => { s with threads := (x, info.threadLocal) :: s.threads }
      -- §6.7.5p2, p4: an alignment specifier is for an object that is not
      -- declared with register, and asks for no less than its type needs
      if info.align != 0 then
        if info.storage == some "typedef" || info.storage == some "register" || isFunc di.ty.ty then
          err s!"'{x}' is declared with an alignment specifier and is a typedef name, a function \
            or an object declared with register (C17 6.7.5p2)"
        checkAlignas info.align di.ty.ty s!"'{x}'"
      -- the alignment of an object with static storage duration
      let setAlign (name : Ident) : E Unit :=
        modify fun s => { s with objs := s.objs.map fun o =>
          if o.name == name then { o with align := max o.align info.align } else o }
      if info.storage == some "typedef" then
        if init.isSome then err s!"the typedef '{x}' has an initializer (C17 6.7.9p3)"
        -- §6.7p3: a typedef name may be declared again as the same type
        checkFree x fun
          | .typedef t => t.ty == di.ty.ty && t.const == di.ty.const && t.volatile == di.ty.volatile
          | _ => false
        bindId x (.typedef di.ty)
      else if isFunc di.ty.ty then
        if init.isSome then err s!"the function '{x}' has an initializer (C17 6.7.9p3)"
        if !file && (info.storage.isSome && info.storage != some "extern") then
          err s!"the function '{x}' is declared in a block with a storage-class specifier \
            other than extern (C17 6.7.1p7)"
        checkFree x isFun
        bindId x (.func x (← declareFun x di.ty.ty false))
      else if file then
        if info.storage == some "auto" || info.storage == some "register" then
          err s!"'{x}' is declared at file scope with '{info.storage.getD ""}' (C17 6.9p2)"
        checkFree x isVar
        match init with
        | some i =>
          -- the object is in scope in its initializer (§6.2.1p7)
          let ty ← declareObj x di.ty none false
          bindId x (.var x ty true)
          let (items, ty) ← staticInit di.ty i
          let ty ← declareObj x { di.ty with ty := ty } (some items) false
          bindId x (.var x ty true)
        | none =>
          let ty ← declareObj x di.ty none (info.storage != some "extern")
          bindId x (.var x ty true)
        setAlign x
      else if info.storage == some "extern" then
        -- §6.2.2p4: the object of the program with this name
        if init.isSome then
          err s!"'{x}' is declared in a block with extern and has an initializer (C17 6.7.9p5)"
        checkFree x fun
          | .var c _ true => c == x
          | _ => false
        let ty ← declareObj x di.ty none false
        bindId x (.var x ty true)
        setAlign x
      else if info.storage == some "static" then
        checkFree x
        let g ← globalName s!"{(← get).fname}.{x}"
        let _ ← declareObj g di.ty none true
        bindId x (.var g di.ty true)
        match init with
        | some i =>
          let (items, ty) ← staticInit di.ty i
          let ty ← declareObj g { di.ty with ty := ty } (some items) false
          bindId x (.var g ty true)
        | none => pure ()
        setAlign g
      else
        checkFree x
        let c ← localName x
        bindId x (.var c di.ty false)
        if info.storage == some "register" then
          modify fun s => { s with registers := c :: s.registers }
        let mut ty := di.ty.ty
        match init with
        | some i =>
          let (stmts, ty') ← autoInit di.ty (.var c) i
          out := out ++ stmts
          bindId x (.var c { di.ty with ty := ty' } false)
          ty := ty'
        | none =>
          out := out ++ [.uninit c di.ty.ty] ++
            (← bitZero fuel di.ty.ty (.var c)).map fun e => Stmt.expr e
        if !(← isComplete ty) then
          err s!"the object '{x}' has the incomplete type {ty} (C17 6.7p7)"
        let cty ← alignedType ty info.align
        modify fun s =>
          match s.blocks with
          | b :: bs => { s with blocks := (b ++ [(c, cty)]) :: bs }
          | [] => s
    return out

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

/-- Run `p` as the body of a loop. -/
def inLoop {α : Type} (p : E α) : E α := do
  modify fun s => { s with loops := s.loops + 1 }
  let r ← p
  modify fun s => { s with loops := s.loops - 1 }
  return r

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
    | .ifThen c t =>
      let c ← elabCond c "the condition of an if statement"
      return .ite c (← inBlock (do return [← elabStmt n t])) .skip
    | .ifElse c t e =>
      let c ← elabCond c "the condition of an if statement"
      let t ← inBlock (do return [← elabStmt n t])
      return .ite c t (← inBlock (do return [← elabStmt n e]))
    | .switch c b =>
      let v ← rval (← elabExpr fuel c)
      let st ← get
      let k := st.dm.promote (← kindOf v "the expression of a switch statement")
      set { st with switches := (k, [], false, st.loops) :: st.switches, loops := 0 }
      let b ← inBlock (do return [← elabStmt n b])
      modify fun s => { s with switches := s.switches.drop 1, loops := st.loops }
      return .switch k (toKind k v) b
    | .while c b =>
      let c ← elabCond c "the condition of a while statement"
      return .while c (← inLoop (inBlock (do return [← elabStmt n b])))
    | .doWhile b c =>
      let b ← inLoop (inBlock (do return [← elabStmt n b]))
      return .doWhile b (← elabCond c "the condition of a do statement")
    | .for i c st b =>
      let i ← i.mapM elabEffect
      let c ← c.mapM (elabCond · "the condition of a for statement")
      let st ← st.mapM elabEffect
      let b ← inLoop (inBlock (do return [← elabStmt n b]))
      return seqs ((i.map Stmt.expr).toList ++ [.for c st b])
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
        let c ← c.mapM (elabCond · "the condition of a for statement")
        let st ← st.mapM elabEffect
        let b ← inLoop (inBlock (do return [← elabStmt n b]))
        return init ++ [.for c st b]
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
      return .return (some (← convertTo ret v "return"))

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
  if info.align != 0 then err "an alignment specifier for a function (C17 6.7.5p2)"
  match info.storage with
  | none | some "static" | some "extern" => pure ()
  | some k => err s!"the storage-class specifier '{k}' in a function definition (C17 6.9.1p4)"
  let (d, ids) := stripIdents d
  let di ← elabDeclarator fuel info.ty d
  let some x := di.name | err "a function definition without a name"
  let (.function ret cps variadic) := di.ty.ty
    | err s!"'{x}' is defined with a body but is not a function"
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
  if old then
    let ids := ids.getD []
    let mut declared : List (String × QType) := []
    for k in kr do
      match k with
      | .assert .. => err "a static assertion among the declarations of parameters (C17 6.9.1p6)"
      | .decl ss ds =>
        let pinfo ← elabSpecs fuel ss
        if pinfo.threadLocal || pinfo.align != 0 || (pinfo.storage.isSome && pinfo.storage != some "register") then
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
    params := []
    for p in ids do
      if (ids.filter (· == p)).length > 1 then
        err s!"the parameter '{p}' is twice in the identifier list (C17 6.7.6.3)"
      match declared.lookup p with
      | some t => params := params ++ [(some p, t)]
      | none => err s!"the parameter '{p}' is not declared (C17 6.9.1p6)"
  else if !kr.isEmpty then err "declarations of parameters after a parameter type list"
  let cps := if old then params.map fun (_, t) => promoteArg dm t.ty else cps
  let variadic := !old && variadic
  checkFree x fun
    | .func .. => true
    | _ => false
  bindId x (.func x (← declareFun x di.ty.ty true (if old then some cps else none)))
  modify fun s => { s with fname := x, ret := ret, used := itemsExterns body, blocks := [[]],
                           labels := [],
                           gotos := [], loops := 0, switches := [], va := none, registers := [] }
  let (ps, stmts) ← inScope do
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
      let c ← localName p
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
  let f : FunDef := { name := x, ret := ret, params := ps, body := .block decls (seqs stmts) }
  set { s with funs := s.funs.push f, fname := "", blocks := [] }

/-- The core program of a translation unit (§6.9), for the data model
`dm`. -/
def elabUnit (dm : DataModel) (tu : Ast.TransUnit) : Except String (Program × List String) := do
  let run : E Unit := do
    for d in tu do
      match d with
      | .fn l specs d kr body =>
        modify fun s => { s with line := l }
        elabFun specs d kr body
      | .decl l d =>
        modify fun s => { s with line := l }
        let _ ← elabDecl d
    -- the core types of the objects that are declared with an alignment
    for o in (← get).objs do
      if o.align != 0 && (sizeAlign dm (← get).tenv o.ty.ty).isSome then
        let cty ← alignedType o.ty.ty o.align
        modify fun s => { s with objs := s.objs.map fun o' =>
          if o'.name == o.name then { o' with ty := { o'.ty with ty := cty } } else o' }
  let ((), s) ← run.run { dm := dm }
  -- one translation unit: what is used is defined here
  for f in s.funSigs do
    if !f.defined && s.refs.contains f.name then
      throw s!"the function '{f.name}' is used but not defined"
  -- §5.1.2.2.1: `int main(void)` or `int main(int argc, char *argv[])`
  let argvT : CType := .pointer {} (.pointer {} (.int .char))
  let mainArgs : CType := .function (.int .int) [.int .int, argvT] false
  let withArgs ← (match s.funSigs.find? (·.name == "main") with
    | some f =>
      -- a definition without a prototype has the type of its parameters
      let ty := match f.old, f.ty with
        | some ps, .function r _ _ => if isNoProto f.ty then .function r ps false else f.ty
        | _, t => t
      if !f.defined then throw "the function 'main' is not defined"
      else if ty == .function (.int .int) [] false then pure false
      else if ty == mainArgs then pure true
      else throw "main is not defined as int main(void) or int main(int, char **) \
        (C17 5.1.2.2.1)"
    | none => throw "the program has no function 'main' (C17 5.1.2.2.1)" : Except String Bool)
  let mut globals : List GlobalVar := []
  for o in s.objs do
    if o.init.isNone && !o.tentative then
      if s.refs.contains o.name then
        throw s!"the object '{o.name}' is used but not defined"
    else
      if (sizeAlign dm s.tenv o.ty.ty).isNone then
        throw s!"the object '{o.name}' has the incomplete type {o.ty.ty} (C17 6.9.2p3)"
      globals := globals ++
        [{ name := o.name, ty := o.ty.ty, readOnly := o.ty.const, init := o.init.getD [] }]
  -- the structure that holds a `long double`, before the types that have
  -- a member of it
  let composites := (if s.ld then [Fp.ldDef] else []) ++ s.composites.toList
  if !withArgs then
    return ({ composites := composites, globals := globals, funs := s.funs.toList,
              main := "main" }, s.fpUsed)
  -- The program is started without arguments: `argc` is 0 and `argv[0]` a
  -- null pointer (§5.1.2.2.1p2). The entry point is a function that calls
  -- `main` so; reaching the end of `main` returns 0 (§5.1.2.2.3).
  let argv : GlobalVar := { name := ".argv", ty := .array (.pointer {} (.int .char)) 1 }
  let call : Expr := .call mainArgs (.funcAddr "main") [.intConst .int 0, .decay (.var ".argv")]
  let entry : FunDef :=
    { name := ".start", ret := .int .int, params := [], body := Stmt.return (some call) }
  let ret0 : Stmt := Stmt.return (some (.intConst .int 0))
  let funs := s.funs.toList.map fun f =>
    if f.name == "main" then { f with body := .seq f.body ret0 } else f
  return ({ composites := composites, globals := globals ++ [argv],
            funs := funs ++ [entry], main := ".start" }, s.fpUsed)

/-- The core program of a translation unit for the target `t`: floating
values are the integers of their encodings, or structures of two for
`long double`, and the functions for floating arithmetic that the
program calls are part of it (`safecc.Front.Elab.Fp`). -/
def elabProgram (t : Target) (tu : Ast.TransUnit) : Except String Program := do
  let (p, used) ← elabUnit t.dataModel tu
  let p := Fp.coreProgram p
  if used.isEmpty then return p
  if p.funs.any (·.name.startsWith Fp.pre) then
    throw s!"an identifier that starts with {Fp.pre} is reserved for floating-point arithmetic"
  let fail {α : Type} (e : String) : Except String α :=
    throw s!"the functions for floating-point arithmetic: {e}"
  match Id.run (parseFile t (fun _ => (none : Option String)) "<floating-point arithmetic>"
      (Fp.source used)) with
  | .error e => fail e
  | .ok rtu =>
    match elabUnit t.dataModel rtu with
    | .error e => fail e
    | .ok (rt, _) =>
      return { p with funs := (Fp.coreProgram rt).funs.filter (·.name != "main") ++ p.funs }

end safecc.Front.Elab

namespace safecc.Front

/-- The core program of the file `path` with text `src`, for target `t`:
translation phases 1 to 7 (`parseFile`), then elaboration. -/
def elabFile {m : Type → Type} [Monad m] (t : Target) (read : String → m (Option String))
    (path src : String) : m (Except String safecc.C.Program) := do
  match ← parseFile t read path src with
  | .error e => pure (.error e)
  | .ok tu => pure (Elab.elabProgram t tu)

end safecc.Front
