-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Elab.Init
import safecc.Front.Split

/-!
# Elaboration: values, conversions and operators

The meaning of type names, declaration specifiers and declarators
(C17 §6.7) as core types, and of expressions (§6.5) as core expressions
in which every conversion the standard performs implicitly is written
out: lvalue conversion, array-to-pointer and function-to-pointer
conversion (§6.3.2.1), the integer promotions (§6.3.1.1), the usual
arithmetic conversions (§6.3.1.8), and conversion as if by assignment
(§6.5.16.1) of arguments, operands and returned values. Constraints are
checked; a violation is an error.

Types and expressions depend on each other (array sizes, `sizeof`), so
the functions are in one recursion, on fuel that bounds its depth.

Values of the types `float` and `double` are integers here, those of
type `long double` structures of two, and their operations calls
(`safecc.Front.Elab.Fp`, `Conv.lean`).

Not supported (an error says so): complex types, variably modified
types and `_Atomic`.

There is one thread: an object with thread storage duration
(`_Thread_local`, §6.2.4p4) is an object with static storage duration.

Implementation-defined: an enumerated type is compatible with `int`
(§6.7.2.2p4).
-/

namespace safecc.Front.Elab

open safecc.C

/-- The core tag of the type of kind `kind` that a structure or union
specifier with a member list and the tag `tag`, if any, defines: that
of the type the tag declares in the current scope, which is not
complete (§6.7.2.3p4); or a new one, of a new type (§6.7.2.3p6), which
the tag then declares, in scope in the member list (§6.2.1p7). Without
a tag the type is always a new one (§6.7.2.3p6), which the name `.anon`
then declares in the current scope, as a tag would: no tag of the source
is that name, which has a `.` (§6.4.2.1p1), so none can refer to the
type, but the declarators of the declaration name it as they name a
type with a tag (`anonTag`). -/
def structCore (kind : CompositeKind) : Option String → E String
  | some x => do
    match ← lookupTagHere x with
    | some ti =>
      if ti.isEnum || ti.kind != kind then
        err s!"the tag '{x}' is of another kind (C17 6.7.2.3p2)"
      if ((← get).tenv.find? kind ti.core).isSome then
        err s!"the type {CType.composite kind ti.core} is defined again (C17 6.7.2.3p1)"
      pure ti.core
    | none =>
      let core ← newTag x kind
      bindTag x { isEnum := false, kind := kind, core := core }
      pure core
  | none => do
    let core ← newBlockTag anonTag kind
    bindTag anonTag { isEnum := false, kind := kind, core := core }
    pure core

/-- Whether the pointer declarators `ptrs` make a `restrict`-qualified pointer to
the type `t` that is a function type (§6.7.3p2): the first of them does, as the
others make pointers to pointers. -/
def fnRestrict (t : CType) : List (List String) → Bool
  | [] => false
  | q :: _ => isFunc t && q.contains "restrict"

/-- Whether `restrict` may qualify the type `t` (§6.7.3p2): a pointer to an
object type, or an array, whose elements it then qualifies (§6.7.3p9). -/
def restrictOk : CType → Bool
  | .array t _ => restrictOk t
  | .pointer _ t => !isFunc t
  | _ => false

/-- The type that a typedef name among the specifiers `ss` with `restrict` names
is one that it may qualify (`restrictOk`); the parser rejects `restrict` with
the other type specifiers. -/
def checkRestrict : List Ast.Spec → E Unit
  | [] => pure ()
  | .typedefName x :: ss => do
    match ← lookupId x with
    | some (.typedef t) =>
      if !restrictOk t.ty then
        err s!"'restrict' on the type {t.ty}, not a pointer to an object type (C17 6.7.3p2)"
    | _ => pure ()
    checkRestrict ss
  | _ :: ss => checkRestrict ss

/-- The first of the names that is there again, or that `here` binds. -/
def dupName (here : List (String × Binding)) : List String → Option String
  | [] => none
  | x :: xs => if xs.contains x || (here.lookup x).isSome then some x else dupName here xs

/-- Whether a binding in the scope of a parameter list is that of a parameter
(`bindParam`): the other declarations there are of enumeration constants. -/
def isParam : String × Binding → Bool
  | (_, .var ..) => true
  | _ => false

/-- The parameter `x`, if it has a name, of the type `t` is in scope from the end
of its declarator on, in the rest of its list (§6.2.1p7). A constant expression
there may use its type only. -/
def bindParam (x : Option String) (t : QType) : E Unit :=
  match x with
  | some x => bindId x (.var x t false)
  | none => pure ()

/-- The names of the parameters `ps` of a function declarator, whose scope is the
current one, are declared once there (§6.7p3, §6.2.1p4): no other parameter has
the name, and no enumeration constant of a specifier in the list (§6.7.2.2p3). -/
def checkParams (ps : List (Option String × QType)) : E Unit := do
  match dupName (((← get).ids.headD []).filter (!isParam ·)) (ps.filterMap (·.1)) with
  | some x => err s!"'{x}' is declared twice in a parameter list (C17 6.7p3)"
  | none => pure ()

/-- The parameters that `p` elaborates, whose names are checked (`checkParams`). -/
def checkedParams (p : E (List (Option String × QType))) : E (List (Option String × QType)) := do
  let r ← p
  checkParams r
  return r

/-- The types that the generic associations of a list name (§6.5.1.1), `none` for
`default`, `ts` being those before them, and `ty` what a type name names:
complete object types, no two compatible, and one `default` at most
(§6.5.1.1p2). -/
def genTypes (ty : Ast.TypeName → E QType) : List Ast.GenericAssoc → List (Option QType) → E (List (Option QType))
  | [], ts => return ts
  | .mk (some tn) _ :: as, ts => do
    let t ← ty tn
    if isFunc t.ty || !(← isComplete t.ty) then
      err s!"the type {t.ty} in a generic association is not a complete object type \
        (C17 6.5.1.1p2)"
    if ts.any fun
        | some u => u.const == t.const && u.volatile == t.volatile && compatible u.ty t.ty
        | none => false then
      err s!"two generic associations with compatible types: {t.ty} (C17 6.5.1.1p2)"
    genTypes ty as (ts ++ [some t])
  | .mk none _ :: as, ts => do
    if ts.any (·.isNone) then err "two default generic associations (C17 6.5.1.1p2)"
    genTypes ty as (ts ++ [none])

/-- The type that a controlling expression with the value `v` has after lvalue
conversion, array-to-pointer and function-to-pointer conversion (§6.5.1.1p2). -/
def genCtl (v : EV) : CType :=
  if v.fn then .pointer {} v.t
  else match v.lv, v.t with
    | true, .array elem _ => .pointer { const := v.const, volatile := v.volatile } elem
    | _, t => t

/-- Which of the generic associations with the types `ts` a controlling
expression of the type `ct` selects (§6.5.1.1p3): that of the compatible type, or
else the default one. -/
def genSel (ct : CType) (ts : List (Option QType)) : Option Nat :=
  match ts.findIdx? fun
      | some t => !t.const && !t.volatile && compatible t.ty ct
      | none => false with
  | some i => some i
  | none => ts.findIdx? (·.isNone)

/-- Elaborates the expressions of generic associations that are not selected, by
`ex`, and drops what they would add to the program (§6.5.1.1p3). -/
def genDrop (ex : Ast.Expr → E EV) : List Ast.GenericAssoc → E Unit
  | [] => return
  | .mk _ e :: as => do
    let s ← get
    let _ ← ex e
    modify fun s1 => { s1 with objs := s.objs, refs := s.refs, blocks := s.blocks }
    genDrop ex as

/-- Elaborates the expressions of the generic associations of a list, by `ex`: the
value is that of number `i`, and the others are dropped (`genDrop`). -/
def genValue (ex : Ast.Expr → E EV) : List Ast.GenericAssoc → Nat → E EV
  | [], _ => err "elaboration: no such generic association"
  | .mk _ e :: as, 0 => do
    let v ← ex e
    genDrop ex as
    return v
  | a :: as, i + 1 => do
    genDrop ex [a]
    genValue ex as i

/-- The parameters that `p` elaborates in a scope of their own (`checkedParams`),
and what else their declarations declare there (`DeclInfo.scope`). -/
def paramList (p : E (List (Option String × QType))) : E (List (Option String × QType) × Scope) := do
  let (r, sc) ← withScope {} (checkedParams p)
  return (r, { sc with ids := sc.ids.filter (!isParam ·) })

mutual
/-- The type declaration specifiers or a specifier-qualifier list give
(§6.7, §6.7.2, §6.7.3). -/
def elabSpecs : Nat → List Ast.Spec → E SpecInfo
  | 0, _ => err "elaboration: out of fuel"
  | n + 1, ss => do
    let mut prim : PrimCount := {}
    let mut ty : Option QType := none
    let mut info : SpecInfo := { ty := default }
    let mut const := false
    let mut volatile := false
    for s in ss do
      match s with
      | .storage k =>
        -- §6.7.1p2: one storage-class specifier, except that _Thread_local
        -- may appear with static or extern
        let withThread (k : Option String) : Bool := k.isNone || k == some "static" || k == some "extern"
        if k == "_Thread_local" then
          if info.threadLocal || !withThread info.storage then
            err "more than one storage-class specifier (C17 6.7.1p2)"
          info := { info with threadLocal := true }
        else
          if info.storage.isSome || (info.threadLocal && !withThread (some k)) then
            err "more than one storage-class specifier (C17 6.7.1p2)"
          info := { info with storage := some k }
      | .prim k => prim := prim.add k
      | .qual k =>
        if k == "const" then const := true
        else if k == "volatile" then volatile := true
        else if k == "restrict" then checkRestrict ss
        else err "_Atomic is not supported"
      | .func k =>
        if k == "inline" then info := { info with isInline := true }
        else info := { info with noreturn := true }
      -- §6.7.5: the alignment of a type, or an integer constant expression
      -- that is a valid alignment or 0, which has no effect (§6.7.5p6)
      | .alignasT tn =>
        let a ← alignOf (← elabTypeName n tn).ty
        info := { info with align := max info.align a, alignas := true }
      | .alignasE e =>
        let (_, v) ← elabICE n e "the operand of _Alignas"
        if !(v ∈ [0, 1, 2, 4, 8, 16]) then
          err s!"the alignment {v}: the alignments are the powers of two up to 16, that of \
            max_align_t (C17 6.7.5p3)"
        info := { info with align := max info.align v.toNat, alignas := true }
      | .typedefName x =>
        if ty.isSome then err "more than one type in declaration specifiers (C17 6.7.2p2)"
        match ← lookupId x with
        | some (.typedef t) => ty := some t
        | _ => err s!"'{x}' is not a typedef name"
      | .su u tag members =>
        if ty.isSome then err "more than one type in declaration specifiers (C17 6.7.2p2)"
        ty := some { ty := ← elabStruct n u tag members }
      | .suRef u tag =>
        if ty.isSome then err "more than one type in declaration specifiers (C17 6.7.2p2)"
        let kind : CompositeKind := if u then .union else .struct
        match ← lookupTag tag with
        | some ti =>
          if ti.isEnum || ti.kind != kind then err s!"the tag '{tag}' is of another kind (C17 6.7.2.3p2)"
          ty := some { ty := .composite kind ti.core }
        | none =>
          let core ← newTag tag kind
          bindTag tag { isEnum := false, kind := kind, core := core }
          ty := some { ty := .composite kind core }
      | .enum tag items _ =>
        if ty.isSome then err "more than one type in declaration specifiers (C17 6.7.2p2)"
        match tag with
        | some x =>
          if (← lookupTagHere x).isSome then err s!"the tag '{x}' is declared again (C17 6.7.2.3p1)"
          bindTag x { isEnum := true, kind := .struct, core := x }
        | none => pure ()
        elabEnumerators n items 0
        ty := some { ty := tInt }
      | .enumRef tag =>
        if ty.isSome then err "more than one type in declaration specifiers (C17 6.7.2p2)"
        match ← lookupTag tag with
        | some ti =>
          if !ti.isEnum then err s!"the tag '{tag}' is of another kind (C17 6.7.2.3p2)"
          ty := some { ty := tInt }
        | none => err s!"the enumeration '{tag}' is not declared (C17 6.7.2.3p3)"
    let base ← (match ty with
      | some t =>
        if prim.total > 0 then err "more than one type in declaration specifiers (C17 6.7.2p2)"
        else pure t
      | none =>
        if prim.total == 0 then err "a declaration without a type specifier (C17 6.7.2p2)"
        else match prim.type with
          | .ok t => pure { ty := t }
          | .error e => err e : E QType)
    return { info with ty := { ty := base.ty, const := base.const || const,
                               volatile := base.volatile || volatile } }

/-- The enumerators of an enumeration (§6.7.2.2): each is an `int`
constant, the value before plus 1 unless it gives its own. -/
def elabEnumerators : Nat → List Ast.Enumerator → Int → E Unit
  | 0, _, _ => err "elaboration: out of fuel"
  | _, [], _ => pure ()
  | n + 1, .mk x v :: rest, next => do
    let val ← (match v with
      | some e => do
        let (_, c) ← elabICE n e s!"the value of the enumerator '{x}'"
        pure c
      | none => pure next : E Int)
    if !decide ((← get).dm.inRange .int val) then
      err s!"the value of the enumerator '{x}' is not representable as an int (C17 6.7.2.2p2)"
    checkFree x
    bindId x (.enumConst val)
    elabEnumerators n rest (val + 1)

/-- A structure or union specifier with a member list (§6.7.2.1): the
type is complete at the closing brace. -/
def elabStruct : Nat → Bool → Option String → List Ast.StructDecl → E CType
  | 0, _, _, _ => err "elaboration: out of fuel"
  | n + 1, u, tag, members => do
    let kind : CompositeKind := if u then .union else .struct
    let core ← structCore kind tag
    let mut ms : List Member := []
    -- the names of the members, with those of anonymous structures and unions
    let mut names : List String := []
    -- The layout of bit-fields (§6.7.2.1p11, implementation-defined; as the
    -- psABI has it): they are allocated from the least significant bit of
    -- the first byte on, each inside a unit of its declared type, which is
    -- aligned as that type is; the structure is aligned as the declared
    -- types of its named bit-fields are. The bit-fields that follow each
    -- other are kept in one member of the core type, a run: an array of
    -- unsigned char from the end of the member before (`start`) to the
    -- byte of their last bit. `cur` is the end of the members so far and
    -- `bitpos` the next bit, both from the start of the structure.
    let mut cur := 0
    let mut bitpos := 0
    let mut start : Option Nat := none
    let mut runs := 0
    let mut bfs : List BitField := []
    let mut pads : List Member := []
    let mut minAlign := 1
    -- §6.7.2.1p18: the flexible array member, which is the last member
    let mut flexM : Option (String × CType × Bool × Bool) := none
    let mut flexAlign := 1
    let afterFlex : E Unit :=
      err "a flexible array member is not the last member of its structure (C17 6.7.2.1p18)"
    for m in members do
      match m with
      | .assert e msg => elabAssert n e msg
      | .field ss ds =>
        if flexM.isSome then afterFlex
        let info ← elabSpecs n ss
        -- an ordinary member, after the bit-fields before it
        let plain (ms : List Member) (cur bitpos : Nat) (start : Option Nat) (runs : Nat)
            (bfs : List BitField) (x : String) (t : CType) (req : Nat) : E (List Member × Nat × Nat) := do
          let al ← alignOf t
          let (ms, cur, runs) : List Member × Nat × Nat := match start with
            | some st =>
              let len := runLen bfs s!".bf{runs}" st bitpos
                (some (if u then 0 else alignUp ((bitpos + 7) / 8) (max al req)))
              if len == 0 then (ms, cur, runs)
              else (ms ++ [({ name := s!".bf{runs}", ty := .array (.int .uchar) len } : Member)],
                    st + len, runs + 1)
            | none => (ms, cur, runs)
          let off := if u then 0 else alignUp cur (max al req)
          -- a member with a stricter alignment than its type (`_Alignas`,
          -- §6.7.5) comes after padding: a member without a name of the source
          let (ms, runs) : List Member × Nat :=
            if off > alignUp cur al then
              (ms ++ [({ name := s!".bf{runs}", ty := .array (.int .uchar) (off - cur) } : Member)],
               runs + 1)
            else (ms, runs)
          return (ms ++ [({ name := x, ty := t } : Member)], off + (← sizeOf t), runs)
        if ds.isEmpty then
          -- §6.7.2.1p13: an anonymous structure or union, a member that the
          -- core type names `.i`; its members are members of this type
          let anon : Ast.Spec → Bool
            | .su _ none _ => true
            | _ => false
          if !ss.any anon then err "a member declaration that declares no member (C17 6.7.2.1p2)"
          if !u && hasFlex (← get) fuel info.ty.ty then
            err "a structure with a flexible array member is a member of a structure \
              (C17 6.7.2.1p3)"
          let x := s!".{ms.length}"
          for f in memberNames (← get) fuel info.ty.ty do
            if names.contains f then err s!"the member '{f}' is declared twice (C17 6.7.2.1p13)"
            names := f :: names
          if info.ty.const || info.ty.volatile then
            modify fun s => { s with memberQuals :=
              ((kind, core, x), info.ty.const, info.ty.volatile) :: s.memberQuals }
          checkAlignas info.align info.ty.ty "an anonymous member"
          minAlign := max minAlign info.align
          let (ms', cur', runs') ← plain ms cur bitpos start runs bfs x info.ty.ty info.align
          ms := ms'; cur := cur'; runs := runs'; start := none
        for d in ds do
          if flexM.isSome then afterFlex
          match d with
          | .mk d (some width) =>
            -- §6.7.2.1p4–p5: a bit-field of an integer type; its width is
            -- an integer constant expression from 0 to the width of the type
            if info.alignas then err "an alignment specifier for a bit-field (C17 6.7.5p2)"
            let di ← elabDeclarator n info.ty d
            let (.int k) := di.ty.ty
              | err s!"a bit-field of type {di.ty.ty}, not an integer type (C17 6.7.2.1p5)"
            let (whole, width) := Ast.widthOf width
            let (_, wv) ← elabICE n width "the width of a bit-field"
            let dm := (← get).dm
            let bits := if k == .bool then 1 else dm.width k
            if wv < 0 || wv > bits then
              err s!"the width {wv} of a bit-field of type {di.ty.ty} (C17 6.7.2.1p4)"
            let w := wv.toNat
            if w == 0 && di.name.isSome then
              err "a bit-field of width 0 with a declarator (C17 6.7.2.1p4)"
            let unit := 8 * dm.sizeOf k
            if u then
              -- each member of a union starts at its first bit
              if w > 0 then
                let run := s!".bf{runs}"
                runs := runs + 1
                let mem : Member := { name := run, ty := .array (.int .uchar) (max ((w + 7) / 8) (if whole then dm.sizeOf k else 0)) }
                match di.name with
                | some x =>
                  if names.contains x then err s!"the member '{x}' is declared twice (C17 6.7.2.1p13)"
                  names := x :: names
                  bfs := bfs ++ [{ name := x, run := run, bit := 0, width := w, kind := k, unit := if whole then dm.sizeOf k else 0 }]
                  minAlign := max minAlign (dm.sizeOf k)
                  ms := ms ++ [mem]
                  if di.ty.const || di.ty.volatile then
                    modify fun s => { s with memberQuals :=
                      ((kind, core, x), di.ty.const, di.ty.volatile) ::
                        (if di.ty.const then [((kind, core, run), true, false)] else []) ++ s.memberQuals }
                | none => pads := pads ++ [mem]
            else
              let st := start.getD cur
              if start.isNone then bitpos := 8 * cur
              start := some st
              if w == 0 then
                bitpos := alignUp bitpos unit
                if whole then
                  -- the bit-fields behind it are another memory location (§3.14p3)
                  let len := bitpos / 8 - st
                  if len > 0 then
                    ms := ms ++ [({ name := s!".bf{runs}", ty := .array (.int .uchar) len } : Member)]
                    runs := runs + 1
                  cur := bitpos / 8
                  start := none
              else
                if bitpos / unit != (bitpos + w - 1) / unit then bitpos := alignUp bitpos unit
                match di.name with
                | some x =>
                  if names.contains x then err s!"the member '{x}' is declared twice (C17 6.7.2.1p13)"
                  names := x :: names
                  let run := s!".bf{runs}"
                  bfs := bfs ++ [{ name := x, run := run, bit := bitpos - 8 * st, width := w,
                                   kind := k, unit := if whole then dm.sizeOf k else 0 }]
                  minAlign := max minAlign (dm.sizeOf k)
                  if di.ty.const || di.ty.volatile then
                    modify fun s => { s with memberQuals :=
                      ((kind, core, x), di.ty.const, di.ty.volatile) ::
                        (if di.ty.const then [((kind, core, run), true, false)] else []) ++ s.memberQuals }
                | none => pure ()
                bitpos := bitpos + w
          | .mk d none =>
            let di ← elabDeclarator n info.ty d
            match di.name with
            | none => err "a member without a name"
            | some x =>
              if names.contains x then err s!"the member '{x}' is declared twice (C17 6.7.2.1p13)"
              names := x :: names
              match u, di.ty.ty with
              | false, .array elem 0 =>
                checkAlignas info.align elem s!"the member '{x}'"
                minAlign := max minAlign info.align
                if names.length < 2 then
                  err s!"the flexible array member '{x}' is in a structure with no other named \
                    member (C17 6.7.2.1p18)"
                flexM := some (x, elem, di.ty.const, di.ty.volatile)
                flexAlign := max info.align (← alignOf elem)
                minAlign := max minAlign flexAlign
                continue
              | _, _ => pure ()
              if !(← isComplete di.ty.ty) then
                err s!"the member '{x}' has the incomplete or function type {di.ty.ty} \
                  (C17 6.7.2.1p3)"
              if !u && hasFlex (← get) fuel di.ty.ty then
                err s!"the member '{x}' is a structure with a flexible array member \
                  (C17 6.7.2.1p3)"
              if di.ty.const || di.ty.volatile then
                modify fun s => { s with memberQuals :=
                  ((kind, core, x), di.ty.const, di.ty.volatile) :: s.memberQuals }
              checkAlignas info.align di.ty.ty s!"the member '{x}'"
              minAlign := max minAlign info.align
              let (ms', cur', runs') ← plain ms cur bitpos start runs bfs x di.ty.ty info.align
              ms := ms'; cur := cur'; runs := runs'; start := none
    -- the bit-fields at the end
    match start with
    | some st =>
      let len := runLen bfs s!".bf{runs}" st bitpos
        (if flexM.isSome then some (alignUp ((bitpos + 7) / 8) flexAlign) else none)
      if len > 0 then ms := ms ++ [{ name := s!".bf{runs}", ty := .array (.int .uchar) len }]
    | none => pure ()
    if names.isEmpty then
      err s!"{CType.composite kind core} has no named member (C17 6.7.2.1p8)"
    let d : CompositeDef := { kind := kind, tag := core, members := ms ++ pads, align := minAlign }
    let s ← get
    match TypeEnv.define s.dm s.tenv d with
    | some tenv =>
      set { s with tenv := tenv, composites := s.composites.push d,
                   bitFields := if bfs.isEmpty then s.bitFields else ((kind, core), bfs) :: s.bitFields }
    | none => err s!"the definition of {CType.composite kind core} is not valid"
    -- a type without a tag is the one `anonTag` names after its definition
    -- (`structCore`), also where the types without a tag its members
    -- define have taken the name since
    match tag with
    | none =>
      let ti : TagInfo := { isEnum := false, kind := kind, core := core }
      if (← lookupTagHere anonTag) ≠ some ti then bindTag anonTag ti
    | some _ => pure ()
    match flexM with
    | some (x, elem, c, v) =>
      -- after the members before it, aligned as its elements are
      let endOff := match structOffsets s.dm s.tenv ms 0 1 with
        | some (_, e, _) => e
        | none => 0
      let off := alignUp endOff flexAlign
      modify fun s => { s with flex := ((kind, core), x, elem, c, v, off) :: s.flex }
    | none => pure ()
    return .composite kind core

/-- `_Static_assert` (§6.7.10): the expression is an integer constant
expression that is not 0. -/
def elabAssert : Nat → Ast.Expr → Token → E Unit
  | 0, _, _ => err "elaboration: out of fuel"
  | n + 1, e, msg => do
    let (_, v) ← elabICE n e "the expression of _Static_assert"
    if v == 0 then err s!"static assertion failed: {strText msg} (C17 6.7.10p2)"

/-- An integer constant expression (§6.6p6): its type and value. -/
def elabICE : Nat → Ast.Expr → String → E (IntKind × Int)
  | 0, _, _ => err "elaboration: out of fuel"
  | n + 1, e, what => do
    let v ← rval (← elabExpr n e)
    match v.t, ← cval v.e with
    | .int k, some (.int _ x) => return (k, x)
    | _, _ => err s!"{what} is not an integer constant expression (C17 6.6p6)"

/-- A type name (§6.7.7). -/
def elabTypeName : Nat → Ast.TypeName → E QType
  | 0, _ => err "elaboration: out of fuel"
  | n + 1, .mk ss d => do
    let info ← elabSpecs n ss
    if info.alignas then
      err "an alignment specifier in a type name that is not that of a compound literal \
        (C17 6.7.5p2)"
    return (← elabDeclarator n info.ty d).ty

/-- The type a declarator gives its identifier, from the type of the
specifiers (§6.7.6): first the pointers, then the array and function
declarators from the outside in. -/
def elabDeclarator : Nat → QType → Ast.Declarator → E DeclInfo
  | 0, _, _ => err "elaboration: out of fuel"
  | n + 1, base, .mk ptrs d => do
    if fnRestrict base.ty ptrs then
      err "'restrict' on a pointer to a function (C17 6.7.3p2)"
    let mut t := base
    for q in ptrs do
      if q.contains "_Atomic" then err "_Atomic is not supported"
      -- `__counted_by ( n )` is for the pointer a parameter is
      -- (`paramCounts`, `stripCount`)
      if (Ast.countOf q).isSome then
        err "__counted_by is for a parameter of pointer type"
      t := { ty := .pointer { const := t.const, volatile := t.volatile } t.ty,
             const := q.contains "const", volatile := q.contains "volatile" }
    elabDirect n t d

def elabDirect : Nat → QType → Ast.DirectDecl → E DeclInfo
  | 0, _, _ => err "elaboration: out of fuel"
  | _ + 1, t, .none => return { name := none, ty := t }
  | _ + 1, t, .ident x => return { name := some x, ty := t }
  | n + 1, t, .paren d => elabDeclarator n t d
  | n + 1, t, .array d quals size => do
    if !quals.isEmpty then
      err "type qualifiers or 'static' in an array declarator that is not the outermost array \
        type of a parameter (C17 6.7.6.2p1)"
    if isIncompleteArray t.ty || !(← isComplete t.ty) then
      err s!"an array of elements of the incomplete or function type {t.ty} (C17 6.7.6.2p1)"
    if hasFlex (← get) fuel t.ty then
      err s!"an array of elements of the type {t.ty}, which has a flexible array member \
        (C17 6.7.2.1p3)"
    let len ← (match size with
      | none => pure 0
      | some e => do
        let (_, v) ← elabICE n e "the size of an array (variable length arrays are not supported)"
        if v ≤ 0 then err "the size of an array is not greater than zero (C17 6.7.6.2p1)"
        pure v.toNat : E Nat)
    elabDirect n { t with ty := .array t.ty len } d
  | n + 1, t, .func d ps variadic => do
    if isFunc t.ty then err "a function that returns a function (C17 6.7.6.3p1)"
    match t.ty with
    | .array .. => err "a function that returns an array (C17 6.7.6.3p1)"
    | _ => pure ()
    if (Ast.identList? ps).isSome then
      err "an identifier list in a function declarator that is not part of a definition \
        (C17 6.7.6.3p3)"
    if ps.isEmpty then
      -- §6.7.6.3p14: no information about the parameters
      let r ← elabDirect n { ty := noProto t.ty } d
      return if Parse.isJustName d then { r with params := some [] } else r
    let (params, sc) ← paramList (elabParams n ps)
    let params := match params with
      | [(none, { ty := .void, const := false, volatile := false })] => []
      | ps => ps
    if params.any fun (_, pt) => pt.ty == .void then err "a parameter of type void (C17 6.7.6.3p10)"
    if variadic && params.isEmpty then
      err "a parameter type list of void and an ellipsis (C17 6.7.6.3p10)"
    -- §6.7.6.3p9: with an ellipsis, a last parameter for the arguments
    -- after those for the others
    let params := if variadic then params ++ [(some argsName, { ty := argsTy })] else params
    let fty : CType := .function t.ty (params.map (·.2.ty)) false
    let r ← elabDirect n { ty := fty } d
    if Parse.isJustName d then
      return { r with params := some params, counts := ← paramCounts ps params, scope := sc }
    else return r

/-- The parameters a function declarator declares with `__counted_by`,
by their positions: `T *__counted_by(n) p` says that `p` points to the
first of `n` elements, where `n` is a parameter of an integer type. -/
def paramCounts (ps : List Ast.Param) (params : List (Option String × QType)) :
    E (List (Nat × Nat)) := do
  let mut out : List (Nat × Nat) := []
  for (p, i) in ps.zipIdx do
    match p with
    | .mk _ (.mk ptrs _) =>
      match ptrs.getLast?.bind Ast.countOf with
      | none => pure ()
      | some x =>
        let some j := params.findIdx? (·.1 == some x)
          | err s!"__counted_by({x}): '{x}' is not a parameter of the function"
        match params[i]?, params[j]? with
        | some (_, { ty := .pointer _ te, .. }), some (_, { ty := .int _, .. }) =>
          if isFunc te || te == .void then
            err s!"__counted_by({x}) for a pointer that does not point to objects"
          out := out ++ [(i, j)]
        | _, _ =>
          err s!"__counted_by({x}) is for a parameter of pointer type, and '{x}' has to be a \
            parameter of an integer type"
  return out

/-- The parameters of a function declarator, their types adjusted
(§6.7.6.3p7–p8). -/
def elabParams : Nat → List Ast.Param → E (List (Option String × QType))
  | 0, _ => err "elaboration: out of fuel"
  | _, [] => return []
  | n + 1, .mk ss d :: rest => do
    let info ← elabSpecs n ss
    if info.threadLocal then
      err "the storage-class specifier '_Thread_local' in a parameter declaration (C17 6.7.6.3p2)"
    if info.alignas then err "an alignment specifier for a parameter (C17 6.7.5p2)"
    if info.isInline || info.noreturn then
      err "a function specifier in a parameter declaration (C17 6.7.4p2)"
    match info.storage with
    | none | some "register" => pure ()
    | some k => err s!"the storage-class specifier '{k}' in a parameter declaration (C17 6.7.6.3p2)"
    -- §6.7.6.3p7: the qualifiers of the outermost array declarator are
    -- those of the pointer; `static` promises elements, and changes nothing
    let (d, q) := stripArrayQuals d
    if q.contains "_Atomic" then err "_Atomic is not supported"
    if (Ast.countOf q).isSome then err "__counted_by is for a parameter of pointer type"
    let di ← elabDeclarator n info.ty (stripCount d)
    let t := adjustParam di.ty
    let t := if q.isEmpty then t
      else { t with const := q.contains "const", volatile := q.contains "volatile" }
    bindParam di.name t
    return (di.name, t) :: (← elabParams n rest)

/-- The arguments of a call, converted to the parameter types as if by
assignment (§6.5.2.2p7). -/
def elabArgs : Nat → Bool → List Ast.Expr → List CType → Nat → E (List (CType × Expr))
  | 0, _, _, _, _ => err "elaboration: out of fuel"
  | _, _, [], [], _ => return []
  | n + 1, o, a :: as, p :: ps, i => do
    let v ← rval (← elabExpr n a)
    let e ← convertArg o p v a s!"argument {i}"
    return e :: (← elabArgs n o as ps (i + 1))
  | _, _, _, _, _ => err "a call with the wrong number of arguments (C17 6.5.2.2p2)"

/-- The arguments of a call after those for the parameters of the function
(§6.5.2.2p7), each with its type after the default argument promotions
(§6.5.2.2p6), converted to it. -/
def elabTrailing : Nat → List Ast.Expr → E (List (CType × Expr))
  | 0, _ => err "elaboration: out of fuel"
  | _, [] => return []
  | n + 1, a :: as => do
    let v ← rval (← elabExpr n a)
    match v.t with
    | .int _ | .float _ | .pointer .. | .composite .. => pure ()
    | t => err s!"an argument of type {t}"
    let t := promoteArg (← get).dm v.t
    let e ← convertTo t { v with src := some a } "an argument"
    return (t, e) :: (← elabTrailing n as)

/-- The arguments of a call of a function with parameters declared with
`__counted_by` (`counts`, by their positions), for the safe profile:
converted like the others (`elabArgs`), and the argument for a count is
checked (`guardIndex`, `guardCount`) not to be more than the number of
elements the argument for its pointer points to, where the elaborator
sees that number: the pointer is an array (§6.3.2.1p3), which has as many
elements as its type says, or a parameter of the calling function that is
declared with `__counted_by` itself. A count that is a constant within
the array, or the very parameter that counts the pointer passed on, needs
no check. -/
def elabCounted : Nat → List Ast.Expr → List CType → List (Nat × Nat) → E (List Expr)
  | 0, _, _, _ => err "elaboration: out of fuel"
  | n + 1, as, ps, counts => do
    if as.length != ps.length then err "a call with the wrong number of arguments (C17 6.5.2.2p2)"
    -- each argument: its type before lvalue conversion, its value, and
    -- the value converted to the type of the parameter
    let mut pre : Array (CType × Expr × Expr) := #[]
    for ((a, p), i) in (as.zip ps).zipIdx do
      let a0 ← elabExpr n a
      let v ← rval a0
      pre := pre.push (a0.t, v.e, ← convertTo p { v with src := some a } s!"argument {i + 1}")
    let s ← get
    let mut out := pre.map (·.2.2)
    for j in (counts.map (·.2)).eraseDups do
      let some (CType.int kc) := ps[j]? | continue
      let some (_, _, ej) := pre[j]? | continue
      -- the elements the pointers this parameter counts point to
      let mut lens : List Nat := []
      let mut vars : List (Ident × IntKind) := []
      let mut known := true
      for (i, j') in counts do
        if j' == j then
          match pre[i]? with
          | some (.array _ len, _, _) => lens := len :: lens
          | some (_, .load _ (.var q), _) =>
            match s.counts.lookup q with
            | some c => vars := c :: vars
            | none => known := false
          | _ => known := false
      let cnt : EV := { e := ej, t := .int kc }
      match known, lens, vars with
      | true, len :: more, [] =>
        let len := more.foldl min len
        match ← iceOf cnt with
        | some c =>
          if 0 ≤ c ∧ c ≤ len then out := out.set! j (.intConst kc c)
          else out := out.set! j (toKind kc (← guardIndex (len + 1) cnt))
        | none => out := out.set! j (toKind kc (← guardIndex (len + 1) cnt))
      | true, [], (cn, kn) :: more =>
        if more.all (· == (cn, kn)) then
          let same := match ej with
            | .load (.int k') (.var c') => k' == kn && c' == cn
            | _ => false
          if !same then out := out.set! j (toKind kc (← guardCount cn kn false cnt))
      | _, _, _ =>
        -- a constant, for a pointer the check of the profile finds the number for
        if let some c ← iceOf cnt then
          if s.dm.inRange kc c then out := out.set! j (.intConst kc c)
    for i in (counts.map (·.1)).eraseDups do
      if let some e := out[i]? then out := out.set! i (← constTail e)
    return out.toList

/-- An expression (§6.5), before lvalue conversion. -/
def elabExpr : Nat → Ast.Expr → E EV
  | 0, _ => err "elaboration: out of fuel"
  | n + 1, e => do
    let dm := (← get).dm
    match e with
    | .ident "__safecc_va_start" =>
      -- what `va_start` of `<stdarg.h>` assigns (§7.16.1.4): the address of
      -- the first argument after the named ones, in the block of arguments
      match ← lookupId argsName with
      | some (.var c t _) => return { e := .cast t.ty slotPtr (.load t.ty (.var c)), t := slotPtr }
      | _ =>
      match (← get).va with
      | some (bp, bt, off) =>
        let base : Expr := .cast bt slotPtr (.load bt (.var bp))
        return { e := if off == 0 then base
                   else .ptrAdd (.int .ullong) base (.intConst (ptrdiffKind dm) off),
                 t := slotPtr }
      | none => err "va_start in a function without a variable number of arguments (C17 7.16.1.4)"
    | .ident x =>
      match ← lookupId x with
      | some (.var core t static) =>
        if static then noteRef core
        return { e := .var core, t := t.ty, lv := true, const := t.const, volatile := t.volatile }
      | some (.enumConst v) => return { e := .intConst .int v, t := tInt }
      | some (.func core t) =>
        noteRef core
        return { e := .funcAddr core, t := t, fn := true }
      | some (.typedef _) => err s!"the typedef name '{x}' is used as an expression"
      | none => err s!"'{x}' is not declared (C17 6.5.1p2)"
    | .const (.int v k) => return { e := .intConst k v, t := .int k }
    | .const (.char v k) => return { e := .intConst k v, t := .int k }
    | .const (.float sp) =>
      -- §6.4.4.2: the encoding of the nearest value of the type
      match Fp.literal sp with
      | .ok (fk, bits) =>
        match Fp.repr fk with
        | some k => return { e := .intConst k bits, t := .float fk }
        | none => return { e := ldConst bits, t := .float fk }
      | .error e => err e
    | .const _ => err "elaboration: unknown constant"
    | .string (.str k vals) =>
      -- §6.4.5p6: the array of the literal that the unit declares
      -- (`Ast.strDecls`), of the type `char [N]`, or the one of its prefix, not `const`-qualified
      match ← lookupId (strName k vals) with
      | some (.var core t _) =>
        noteRef core
        return { e := .var core, t := t.ty, lv := true }
      | _ =>
      -- §6.4.5p6: an array of static storage duration with the characters and a zero
      let name ← globalName ".str"
      let size := dm.sizeOf k
      let items := (List.range vals.length).zip vals |>.map fun (i, v) =>
        InitItem.int (i * size) k (dm.convert k v)
      let ty : CType := .array (.int k) (vals.length + 1)
      let o : GlobalObj :=
        { name := name, ty := { ty := ty, const := true }, init := some items, unit := (← get).unit }
      modify fun s => { s with objs := s.objs.push o }
      noteRef name
      return { e := .var name, t := ty, lv := true }
    | .string _ => err "elaboration: a string literal without its characters"
    | .paren e => elabExpr n e
    | .index a i =>
      let a0 ← elabExpr n a
      let a ← rval a0
      let i ← rval (← elabExpr n i)
      -- for the safe profile, the index of an array is checked; also where
      -- the subscript is the operand of `&` (§6.5.3.2p3), because a pointer
      -- of the profile points to an object
      let i ← (match a0.t, a.e with
        | .array _ len, _ => do if (← get).guard then guardIndex len i else pure i
        -- a parameter declared with `__counted_by`: the index is checked
        -- against the parameter that says how many elements there are
        | .pointer .., .load _ (.var p) => do
          let s ← get
          match s.counts.lookup p with
          | some (cn, kn) => if s.guard then guardCount cn kn true i else pure i
          | none => pure i
        | _, _ => pure i)
      derefEV (← addEV a i)
    | .call f args =>
      -- a function that is called without a prototype (`Ast.oldCallee`)
      let old := (Ast.oldFn f).1
      let f ← rval (← elabExpr n (Ast.oldFn f).2)
      match f.t with
      | .pointer _ (.function r ps noProto) =>
        let (args, ps, variadic) := callForm args ps noProto
        -- §6.5.2.2p6: a function without a prototype is called with the
        -- default argument promotions of all arguments. The core call has
        -- the type they give: a definition with other parameters makes the
        -- call undefined, which the interpreter reports.
        let none := ps.isEmpty && noProto
        if args.length < ps.length then
          err "a call with the wrong number of arguments (C17 6.5.2.2p2)"
        -- the parameters of the function that are declared with
        -- `__counted_by`, if the call names it
        let counts ← (match f.e with
          | .funcAddr c => do
            let s ← get
            pure (((s.funIdx c).map fun i => s.funSigs[i]!.counts).getD [])
          | _ => pure [] : E (List (Nat × Nat)))
        let named ← (if (← get).guard && !counts.isEmpty && !variadic then
            return ps.zip (← elabCounted n args ps counts)
          else elabArgs n old (args.take ps.length) ps 1)
        -- without a prototype, the types that the arguments give the call
        let ps := if old then named.map (·.1) else ps
        let named := named.map (·.2)
        -- the arguments after the named ones get the default argument
        -- promotions (§6.5.2.2p7)
        if !variadic && args.length > ps.length then
          err "a call with the wrong number of arguments (C17 6.5.2.2p2)"
        if !variadic && !hasBlock ps variadic then
          return { e := .call (coreFunType r ps variadic) f.e named, t := r }
        let extra ← elabTrailing n (args.drop ps.length)
        let (ps, variadic, named) :=
          if none then (extra.map (·.1), false, extra.map (·.2)) else (ps, variadic, named)
        let extra := if none then [] else extra
        let cty := coreFunType r ps variadic
        if !hasBlock ps variadic then return { e := .call cty f.e named, t := r }
        -- the arguments that are not passed in registers go into a block
        -- of the caller (`Passing arguments`)
        let k := regParams ps variadic
        let p ← placeArgs (blockPtr ps variadic) ((ps.drop k).zip (named.drop k) ++ extra)
        return { e := .call cty f.e (named.take k ++ [p]), t := r }
      | t => err s!"a call of an expression of type {t}, not a function (C17 6.5.2.2p1)"
    | .trailing x as => do
      -- the arguments of a call after the named ones (`Ast.nameUnit`): the
      -- address of the object `x`, an array of slots that a declaration of
      -- the innermost enclosing block declares, with each stored in one of
      -- them, or more where it needs more; or of another object, where that one has no room for them
      if as.isEmpty then return { e := .nullPtr argsTy, t := argsTy }
      let es ← elabTrailing n as
      match ← lookupId x with
      | some (.var c { ty := T, .. } false) =>
        let s ← get
        if slotsFit s.dm s.tenv (es.map (·.1)) T then
          return { e := (argStores dm s.tenv c es 0).foldr (fun st acc => Expr.comma st acc)
                     (.cast slotPtr argsTy (.decay (.var c))), t := argsTy }
        else return { e := ← placeArgs argsTy es, t := argsTy }
      | _ => err "elaboration: the object for the arguments of a call is not declared"
    | .member e arrow f =>
      let v ← (if arrow then do derefEV (← rval (← elabExpr n e)) else elabExpr n e : E EV)
      -- §6.5.2.3p3: a structure value that is not an lvalue (the result of a
      -- call, an assignment, `?:` or a comma)
      match v.lv, v.t with
      | false, .composite .. => valMember v f
      | _, _ => markSrc e v.e (← selectMember v f)
    | .postfix dec e =>
      let l ← elabExpr n e
      assignOpEV (if dec then .sub else .add) true l { e := .intConst .int 1, t := tInt }
        (Sem.formWay (nfVar (← get)) e (.const (.int 1 .int))) (Sem.bfWay (nfVar (← get)) e (.const (.int 1 .int)))
    | .prefix dec e =>
      let l ← elabExpr n e
      assignOpEV (if dec then .sub else .add) false l { e := .intConst .int 1, t := tInt }
        (Sem.formWay (nfVar (← get)) e (.const (.int 1 .int))) (Sem.bfWay (nfVar (← get)) e (.const (.int 1 .int)))
    | .generic c assocs =>
      -- §6.5.1.1p3: the controlling expression is not evaluated, and neither
      -- are the expressions that are not selected: what they would add to the
      -- program is dropped
      let s0 ← get
      let cv ← elabExpr n c
      modify fun s => { s with objs := s0.objs, refs := s0.refs, blocks := s0.blocks }
      let ct := genCtl cv
      let types ← genTypes (elabTypeName n) assocs []
      match genSel ct types with
      | some i => genValue (elabExpr n) assocs i
      | none =>
        err s!"no generic association for the type {ct} of the controlling expression \
          (C17 6.5.1.1p2)"
    | .compound tn items comma =>
      -- §6.5.2.5: an unnamed object that the initializer list initializes
      -- its type name may have an alignment specifier (§6.7.5p2)
      let .mk tss td := tn
      match td.name? with
      | some x =>
        -- a named literal (`Ast.nameUnit`): the object of that name, which
        -- a declaration of the innermost enclosing block declares
        -- (automatic storage duration, §6.5.2.5p5) with the type of the
        -- type name, completed by the list (§6.7.9p22); it is initialized
        -- each time the literal is evaluated (§6.2.4p6)
        match ← lookupId x with
        | some (.var c t false) =>
          let (leaves, used) ← initObject n t.ty 0 (.var c) (.list items comma)
          let (stores, ty) ← autoStores t (.var c) leaves used
          let e := stores.foldr (fun st acc => Expr.comma st acc) (.addrOf (.var c))
          return { e := .deref e, t := ty, lv := true, const := t.const, volatile := t.volatile }
        | _ => err "elaboration: the object of a compound literal is not declared"
      | none =>
        let tinfo ← elabSpecs n tss
        let t := (← elabDeclarator n tinfo.ty td).ty
        checkAlignas tinfo.align t.ty "a compound literal"
        if isFunc t.ty then err "a compound literal of a function type (C17 6.5.2.5p1)"
        let unknown := match t.ty with
          | .array _ 0 => true
          | _ => false
        if !unknown && !(← isComplete t.ty) then
          err s!"a compound literal of the incomplete type {t.ty} (C17 6.5.2.5p1)"
        if (← get).blocks.isEmpty then
          -- outside the body of a function: static storage duration (§6.5.2.5p5),
          -- and the initializers are constant expressions (§6.5.2.5p3)
          let name ← globalName ".compound"
          let o : GlobalObj := { name := name, ty := t, tentative := true, unit := (← get).unit }
          modify fun s => { s with objs := s.objs.push o }
          let (leaves, used) ← initObject n t.ty 0 (.var name) (.list items comma)
          let (inits, ty) ← staticItems t leaves used
          modify fun s => { s with objs := s.objs.map fun o =>
            if o.name == name then { o with ty := { t with ty := ty }, init := some inits,
                                            tentative := false, align := tinfo.align } else o }
          noteRef name
          return { e := .var name, t := ty, lv := true, const := t.const, volatile := t.volatile }
        else
          -- in a function: automatic storage duration of the enclosing block
          -- (§6.5.2.5p5), initialized each time the literal is evaluated
          let c ← localName "lit"
          let (leaves, used) ← initObject n t.ty 0 (.var c) (.list items comma)
          let (stores, ty) ← autoStores t (.var c) leaves used
          let cty ← alignedType ty tinfo.align
          modify fun s =>
            match s.blocks with
            | b :: bs => { s with blocks := (b ++ [(c, cty)]) :: bs }
            | [] => s
          let e := stores.foldr (fun st acc => Expr.comma st acc) (.addrOf (.var c))
          return { e := .deref e, t := ty, lv := true, const := t.const, volatile := t.volatile }
    | .unary "&" e =>
      let v ← elabExpr n e
      if v.fn then return { e := v.e, t := .pointer {} v.t }
      if v.bits.isSome then err "the operand of & is a bit-field (C17 6.5.3.2p1)"
      if !v.lv || v.temp then err "the operand of & is not an lvalue (C17 6.5.3.2p1)"
      -- the object, or the one a member of which is designated
      let rec root : Expr → Option Ident
        | .var x => some x
        | .member e _ _ _ => root e
        | _ => none
      if (root v.e).any (← get).registers.contains then
        err "the operand of & designates an object that is declared with register (C17 6.5.3.2p1)"
      return { e := .addrOf (if (← get).guard then onePast dm v.e else v.e),
               t := .pointer { const := v.const, volatile := v.volatile } v.t }
    | .unary "*" e => derefEV (← rval (← elabExpr n e))
    | .unary "!" e =>
      let v ← rval (← elabExpr n e)
      requireScalar v "the operand of !"
      return { e := .lnot (← truth v), t := tInt }
    | .unary op e =>
      let v ← rval (← elabExpr n e)
      -- §6.5.3.3p1: `+` and `-` take an arithmetic operand, `~` an integer
      if isFloat v.t && op == "+" then return v
      if isFloat v.t && op == "-" then return ← fpNegC v (Sem.fcVal dm e)
      let k := dm.promote (← kindOf v s!"the operand of {op}")
      let e' := toKind k v
      if op == "+" then return { e := e', t := .int k }
      else if op == "-" then return { e := .unop .neg k e', t := .int k }
      else if op == "~" then return { e := .unop .bnot k e', t := .int k }
      else err s!"elaboration: unknown unary operator {op}"
    | .sizeofE e =>
      -- the operand is not evaluated (§6.5.3.4p2): what it would add to the
      -- program (a string literal's array) is dropped
      let s0 ← get
      let v ← elabExpr n e
      modify fun s => { s with objs := s0.objs, refs := s0.refs, blocks := s0.blocks }
      if v.fn then err "sizeof a function (C17 6.5.3.4p1)"
      if v.bits.isSome then err "sizeof a bit-field (C17 6.5.3.4p1)"
      return { e := .intConst (sizeKind dm) (← sizeOf v.t), t := .int (sizeKind dm) }
    | .sizeofT t =>
      let t ← elabTypeName n t
      return { e := .intConst (sizeKind dm) (← sizeOf t.ty), t := .int (sizeKind dm) }
    | .alignofT t =>
      let t ← elabTypeName n t
      return { e := .intConst (sizeKind dm) (← alignOf t.ty), t := .int (sizeKind dm) }
    | .cast tn e =>
      let t := (← elabTypeName n tn).ty
      let v ← rval (← elabExpr n e)
      match t, v.t with
      | .void, _ => return { e := .cast v.t .void v.e, t := .void }
      | .int k, .int _ => return { e := toKind k v, t := t }
      | .int k, .pointer .. =>
        -- an address without an object is its integer: `offsetof` (§7.19p3)
        -- is a constant in the core program too
        match ← cval v.e with
        | some (.addr none a) =>
          if closedConst v.e then return { e := .intConst k ((← get).dm.convert k a), t := t }
          else return { e := .cast v.t t v.e, t := t }
        | _ => return { e := .cast v.t t v.e, t := t }
      | .pointer q _, .int _ =>
        if ← isNullConst v then
          return { e := .nullPtr t, t := t, nullVoid := isVoidPtr t && q == {} }
        else return { e := .cast v.t t v.e, t := t }
      | .pointer .., .pointer .. =>
        return { e := if v.t == t || namesFn t v.e then v.e else .cast v.t t v.e, t := t }
      | .int _, .float _ | .float _, .int _ | .float _, .float _ =>
        return { e := ← arithConv t { v with src := some e }, t := t }
      | .pointer .., .float _ | .float _, .pointer .. =>
        err s!"a cast from {v.t} to {t} (C17 6.5.4p4)"
      | _, _ => err s!"a cast from {v.t} to {t} (C17 6.5.4p2)"
    | .binary op ea eb =>
      let a ← rval (← elabExpr n ea)
      let b ← rval (← elabExpr n eb)
      -- §6.3.1.8: the usual arithmetic conversions to a floating type
      if fltOps op a b then
        return ← fpBinary op { a with src := some ea } { b with src := some eb }
      match op with
      | .land | .lor =>
        requireScalar a "an operand of a logical operator"
        requireScalar b "an operand of a logical operator"
        let x ← truth a
        let y ← truth b
        return { e := if op == .land then .logAnd x y else .logOr x y, t := tInt }
      | .add =>
        -- for the safe profile, a parameter declared with `__counted_by`
        -- moved on by a constant is checked not to go past one after the
        -- last element its count says it points to (§6.5.6p8)
        let s ← get
        match a.t, a.e, b.e with
        | .pointer .., .load _ (.var p), .intConst _ v =>
          let pd := ptrdiffKind dm
          match s.counts.lookup p with
          | some (cn, kn) =>
            if s.guard && decide (0 ≤ v) && decide (dm.inRange pd v) then
              addEV a (← guardCount cn kn false { e := .intConst pd v, t := .int pd })
            else addEV a b
          | none => addEV a b
        | _, _, _ => addEV a b
      | .sub =>
        match a.t, b.t with
        | .pointer _ ta, .pointer _ tb =>
          if !compatible ta tb then err s!"subtraction of the pointer types {a.t} and {b.t}"
          let elem ← elemOf a
          let pd := ptrdiffKind dm
          -- the core gives the difference as a `long`
          let d : EV := { e := .ptrDiff elem a.e b.e, t := .int .long }
          return { e := toKind pd d, t := .int pd }
        | .pointer .., .int _ => ptrPlus a b true
        | _, _ => arithBinop .sub a b
      | op =>
        match arithOp op, cmpOp op with
        | some aop, _ => arithBinop aop a b
        | _, some cop => cmpEV cop a b
        | _, _ => err "elaboration: unknown binary operator"
    | .cond c ea eb =>
      let c ← rval (← elabExpr n c)
      requireScalar c "the first operand of ?:"
      let c : EV := { c with e := ← truth c }
      let a ← rval (← elabExpr n ea)
      let b ← rval (← elabExpr n eb)
      -- §6.5.15p3, p5, p6
      if (isFloat a.t || isFloat b.t) && isArith a.t && isArith b.t then
        let t ← commonType a.t b.t
        let x ← arithConv t { a with src := some ea }
        let y ← arithConv t { b with src := some eb }
        return { e := .cond c.e x y, t := t }
      match a.t, b.t with
      | .int ka, .int kb =>
        let k := dm.commonKind ka kb
        return { e := .cond c.e (toKind k a) (toKind k b), t := .int k }
      | .void, .void => return { e := .cond c.e a.e b.e, t := .void }
      | .pointer qa ta, .pointer qb tb =>
        let q : Quals := { const := qa.const || qb.const, volatile := qa.volatile || qb.volatile }
        let t ← (if a.nullVoid then pure (.pointer q tb)
          else if b.nullVoid then pure (.pointer q ta)
          else if compatible ta tb then pure (.pointer q (compositeTy ta tb))
          else if (ta == .void && !isFunc tb) || (tb == .void && !isFunc ta) then
            pure (.pointer q .void)
          else err s!"the operands of ?: have the pointer types {a.t} and {b.t} (C17 6.5.15p3)"
          : E CType)
        let conv (v : EV) : Expr :=
          if v.nullVoid then .nullPtr t else if v.t == t then v.e else .cast v.t t v.e
        return { e := .cond c.e (conv a) (conv b), t := t }
      | .pointer .., .int _ =>
        if ← isNullConst b then return { e := .cond c.e a.e (.nullPtr a.t), t := a.t }
        else err "the operands of ?: are a pointer and an integer (C17 6.5.15p3)"
      | .int _, .pointer .. =>
        if ← isNullConst a then return { e := .cond c.e (.nullPtr b.t) b.e, t := b.t }
        else err "the operands of ?: are an integer and a pointer (C17 6.5.15p3)"
      | ta, tb =>
        if ta == tb then return { e := .cond c.e a.e b.e, t := ta }
        else err s!"the operands of ?: have the types {ta} and {tb} (C17 6.5.15p3)"
    | .assign "=" l er =>
      let v ← elabExpr n l
      requireModifiableE l v
      let r ← rval (← elabExpr n er)
      assignEV v (← convertTo v.t { r with src := some er } "assignment")
        (Sem.bfWay (nfVar (← get)) l er) (placeNm (Sem.formWay (nfVar (← get)) l er) er)
    | .assign op el er =>
      let l ← elabExpr n el
      let r ← rval (← elabExpr n er)
      match assignArith op with
      | some aop =>
        assignOpEV aop false l { r with src := some er } (Sem.formWay (nfVar (← get)) el er)
          (Sem.bfWay (nfVar (← get)) el er) (placeNm (placeWay (l.volatile && (l.bits.isNone && (!isFloat l.t && !isFloat r.t))) (Sem.formWay (nfVar (← get)) el er)) er)
      | none => err s!"elaboration: unknown assignment operator {op}"
    | .comma a b =>
      let a ← rval (← elabExpr n a)
      let b ← rval (← elabExpr n b)
      return { e := .comma a.e b.e, t := b.t }

/-- The leaves of the initializer `i` for the object of type `t` at
`off`. For an array of unknown size, also its number of elements. -/
def initObject : Nat → CType → Nat → Expr → Ast.Init → E (List Leaf × Nat)
  | 0, _, _, _, _ => err "elaboration: out of fuel"
  | n + 1, t, off, lv, i => do
    match t, i with
    | .array (.int e) len, .expr x =>
      match asString x with
      | some (k, vs) =>
        if !stringFits (← get).dm k e then err "a string literal of the wrong kind for the array"
        stringLeaves e len off lv vs
      | none => err "an array is initialized with an expression (C17 6.7.9p16)"
    | .array (.int e) len, .list [.mk [] (.expr x)] _ =>
      -- a string literal in braces (§6.7.9p14), or a list of one element
      match asString x with
      | some (k, vs) =>
        if stringFits (← get).dm k e then stringLeaves e len off lv vs
        else err "a string literal of the wrong kind for the array"
      | none =>
        let (ls, _, used) ← initList n t off lv [.mk [] (.expr x)] true true
        return (ls, used)
    | .array .., .expr _ => err "an array is initialized with an expression (C17 6.7.9p16)"
    | .composite .., .expr x =>
      let v ← rval (← elabExpr n x)
      let val ← convertTo t { v with src := some x } "initialization"
      return ([{ off := off, ty := t, lv := lv, val := val, src := some x }], 0)
    | .array .., .list items _ | .composite .., .list items _ =>
      let (ls, rest, used) ← initList n t off lv items true true
      if !rest.isEmpty then err "too many initializers (C17 6.7.9p2)"
      return (ls, used)
    | _, .expr x =>
      let v ← rval (← elabExpr n x)
      let val ← convertTo t { v with src := some x } "initialization"
      return ([{ off := off, ty := t, lv := lv, val := val, src := some x }], 0)
    | _, .list [.mk [] i'] _ => initObject n t off lv i'   -- a scalar in braces (§6.7.9p11)
    | _, .list .. => err "a scalar is initialized with a list of several initializers (C17 6.7.9p11)"

/-- The leaves of the initializers `items` for the subobjects of the
aggregate or union of type `t` at `off`, from subobject 0 on
(§6.7.9p17–p22). `braced` says that the list has its own braces: then a
designator is for this aggregate. Without, the list was started by an
initializer of an enclosing list (§6.7.9p20) and takes only as many
initializers as the aggregate has subobjects; `first` then says that a
designator of the first item is for this aggregate. Returns the
initializers left over, and the number of elements used. -/
def initList : Nat → CType → Nat → Expr → List Ast.InitItem → Bool → Bool →
    E (List Leaf × List Ast.InitItem × Nat)
  | 0, _, _, _, _, _, _ => err "elaboration: out of fuel"
  | n + 1, t, off, lv, items, braced, first => do
    let count ← fieldCount t
    let unbounded := isIncompleteArray t
    initItems n t off lv items braced first 0 0 count unbounded []

/-- The loop of `initList`: `idx` is the next subobject, `used` the
number of elements so far. -/
def initItems : Nat → CType → Nat → Expr → List Ast.InitItem → Bool → Bool → Nat → Nat → Nat →
    Bool → List Leaf → E (List Leaf × List Ast.InitItem × Nat)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => err "elaboration: out of fuel"
  | _, _, _, _, [], _, _, _, used, _, _, acc => return (acc, [], used)
  | n + 1, t, off, lv, .mk desig i :: rest, braced, first, idx, used, count, unbounded, acc => do
    -- a designator belongs to the innermost list with braces
    if !desig.isEmpty && !(braced || first) then return (acc, .mk desig i :: rest, used)
    let (idx, desig') ← (match desig with
      | [] => pure (idx, [])
      | .index e :: ds => do
        match t with
        | .array .. =>
          let (_, v) ← elabICE n e "an array designator"
          if v < 0 then err "a negative array designator (C17 6.7.9p6)"
          pure (v.toNat, ds)
        | _ => err "an array designator for an object that is not an array (C17 6.7.9p6)"
      | .field f :: ds => do
        match t with
        | .composite k tag =>
          match (← get).fields k tag with
          | some fs =>
            -- a member of an anonymous structure or union is designated
            -- through it (§6.7.2.1p13); a flexible array member is not
            -- initialized (§6.7.2.1p18)
            match memberPath { (← get) with flex := [] } fuel k tag f with
            | some (g :: path) =>
              match fs.findIdx? (·.name == g) with
              | some j => pure (j, path.map Ast.Designator.field ++ ds)
              | none => err "elaboration: no such member"
            | _ => err s!"a designator for '{f}', which is no member of {t} (C17 6.7.9p7)"
          | none => err s!"an initializer for the incomplete type {t}"
        | _ => err "a member designator for an object that is not a structure or union (C17 6.7.9p7)"
      : E (Nat × List Ast.Designator))
    -- a union takes one initializer, for its first member or a designated one
    let isUnion := match t with
      | .composite .union _ => true
      | _ => false
    let full := if isUnion then desig.isEmpty && idx ≥ 1 else !unbounded && idx ≥ count
    if full then
      if !desig.isEmpty then err "a designator for no subobject of the object (C17 6.7.9p6)"
      else if braced then err "too many initializers (C17 6.7.9p2)"
      else return (acc, .mk desig i :: rest, used)
    let (soff, sty, slv, bits, member) ← fieldObject t off lv idx
    let acc := if isUnion then acc ++ [{ off := off, ty := t, lv := lv, val := lv, pick := some member }]
      else acc
    -- the leaf of a bit-field says where its bits are
    let mark (ls : List Leaf) : List Leaf := match bits with
      | some b => ls.map fun l => { l with bits := some b }
      | none => ls
    let scalarOrWhole (x : Ast.Expr) : E Bool := do
      -- whether the expression initializes the subobject as a whole
      match sty with
      | .array (.int _) _ => return (asString x).isSome
      | .array .. => return false
      | .composite .. =>
        let s0 ← get
        let v ← rval (← elabExpr n x)
        set s0
        return v.t == sty
      | _ => return true
    if !desig'.isEmpty then
      -- the rest of the designator list is for the subobject (§6.7.9p18)
      let (ls, rest', _) ← initList n sty soff slv (.mk desig' i :: rest) false true
      initItems n t off lv rest' braced false (idx + 1) (max used (idx + 1)) count unbounded
        (acc ++ mark ls)
    else
      match i with
      | .list .. =>
        let (ls, _) ← initObject n sty soff slv i
        initItems n t off lv rest braced false (idx + 1) (max used (idx + 1)) count unbounded
          (acc ++ mark ls)
      | .expr x =>
        if ← scalarOrWhole x then
          let (ls, _) ← initObject n sty soff slv i
          initItems n t off lv rest braced false (idx + 1) (max used (idx + 1)) count unbounded
            (acc ++ mark ls)
        else
          -- braces are elided: the subobject takes the initializers it needs (§6.7.9p20)
          let (ls, rest', _) ← initList n sty soff slv (.mk [] i :: rest) false false
          if rest'.length ≥ (rest.length + 1) then
            err s!"an initializer of the wrong type for a subobject of type {sty}"
          initItems n t off lv rest' braced false (idx + 1) (max used (idx + 1)) count unbounded
            (acc ++ mark ls)
end

end safecc.Front.Elab
