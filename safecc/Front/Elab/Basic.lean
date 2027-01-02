-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Ast
import safecc.Front.Headers
import safecc.C.Syntax
import safecc.Front.Elab.Fp
import safecc.Front.Sem.Cst
import Std.Data.HashSet.Lemmas

/-!
# Elaboration: environment, types and constant expressions

What the elaborator (`safecc.Front.Elab`) keeps while it turns syntax trees
(`safecc.Front.Ast`) into the core language (`safecc.C.Syntax`), and the
helpers that do not depend on the syntax.

* **Scopes** (C17 §6.2.1). Ordinary identifiers and tags have their own
  name spaces (§6.2.3) and nested scopes. The core language has no scopes
  for tags and one name for each object of a function, so the elaborator
  gives a tag or an object of an inner scope a core name of its own when
  the source name is taken (`freshName`); an object of a block with static
  storage duration and the array of a string literal get a name that is
  no identifier (`statName`, `strName`, `globalName`).
* **Types.** A `QType` is a core type with the qualifiers of the object
  (§6.7.3); core types keep qualifiers only on what pointers point to. An
  array of unknown size (§6.7.6.2p4) is an array of 0 elements here; C has
  no arrays of length 0 (§6.7.6.2p1).
* **Constant expressions** (§6.6). `constVal` evaluates a core expression
  that is an integer constant expression, an arithmetic constant
  expression of integer type, or an address constant (§6.6p7–p9), with
  the operations of the semantics (`DataModel.arith`): it gives no value
  where the semantics has undefined behaviour.
-/

namespace safecc.Front.Elab

open safecc.C

/-- A type with the qualifiers of the object it is the type of (§6.7.3). -/
structure QType where
  ty : CType
  const : Bool := false
  volatile : Bool := false
  deriving Inhabited

/-- What an ordinary identifier stands for (§6.2.3). -/
inductive Binding where
  /-- A typedef name (§6.7.8). -/
  | typedef (t : QType)
  /-- An enumeration constant (§6.7.2.2). -/
  | enumConst (v : Int)
  /-- An object, with its name in the core program; `static` tells an
  object with static storage duration. -/
  | var (core : Ident) (t : QType) (static : Bool)
  /-- A function, with its type. -/
  | func (core : Ident) (t : CType)

/-- A tag (§6.7.2.3): of an enumeration, or of a structure or union with
its tag in the core program. -/
structure TagInfo where
  isEnum : Bool
  kind : CompositeKind
  core : String
  deriving DecidableEq

/-- An object with static storage duration (§6.2.4p3). `init` is its
initializer, once it has a definition with one; `tentative` says that it
has a definition without (§6.9.2p2); with neither it is only declared. -/
structure GlobalObj where
  name : Ident
  ty : QType
  init : Option (List InitItem) := none
  tentative : Bool := false
  /-- The alignment its declarations ask for (`_Alignas`, §6.7.5), or 0. -/
  align : Nat := 0
  /-- The translation unit of these declarations (§5.1.1.1): an object
  with external linkage has an entry for each unit that declares it. -/
  unit : Nat := 0
  /-- Whether the identifier has internal linkage (§6.2.2p3). -/
  internal : Bool := false
  /-- The type that declarations in blocks give, of an array whose size the
  declarations at file scope before them do not say: it is the type of the
  identifier in those blocks only (§6.2.7p4), and has to be compatible with
  that of the other declarations (§6.2.7p2). -/
  inner : Option CType := none
  deriving Inhabited

/-- A bit-field (§6.7.2.1p10) of declared integer kind `kind` and of
`width` bits. The core type keeps the bit-fields that follow each other in
a member `run`, an array of `unsigned char`; the bit-field starts at bit
`bit` of it, where bit `8 * i + j` is bit `j` of byte `i`, counted from
the least significant one. -/
structure BitField where
  name : String
  run : String
  bit : Nat
  width : Nat
  kind : IntKind
  /-- The size of the unit of the declared type (§6.7.2.1p11) if a volatile access takes
  it as a whole (`Ast.unitWidth`), else 0: then the run has the unit's bytes, but for
  those of other members (`runLen`). -/
  unit : Nat := 0
  deriving Inhabited, DecidableEq

/-- The end of the last unit (§6.7.2.1p11) of the bit-fields `bfs` that are in the
member `run` of the core type, which starts at the offset `st`, and that take
their whole units; 0 if there is none. A unit is at an offset that is a multiple of its
size. -/
def runEnd (bfs : List BitField) (run : String) (st : Nat) : Nat :=
  (bfs.filter fun b => b.unit != 0 && b.run == run).foldl
    (fun m b => max m (((8 * st + b.bit) / (8 * b.unit) + 1) * b.unit)) 0

/-- The length of the member `run` of the core type, which holds the bit-fields from
the offset `st` to the bit `bitpos` of the structure (§6.7.2.1p11): up to the byte of the last
bit, and with the padding behind it that belongs to a unit (`runEnd`), but not
beyond `lim`, where another member may start. -/
def runLen (bfs : List BitField) (run : String) (st bitpos : Nat) (lim : Option Nat) : Nat :=
  let u := runEnd bfs run st
  max ((bitpos + 7) / 8) (match lim with
    | some l => min u l
    | none => u) - st

/-- A program without such bit-fields has runs up to their last bits. -/
theorem runLen_plain {bfs : List BitField} (h : bfs.all (·.unit == 0) = true)
    (run : String) (st bitpos : Nat) (lim : Option Nat) :
    runLen bfs run st bitpos lim = (bitpos + 7) / 8 - st := by
  have e : (bfs.filter fun b => b.unit != 0 && b.run == run) = [] := by
    rw [List.filter_eq_nil_iff]
    intro b hb
    have := List.all_eq_true.1 h b hb
    simp only [beq_iff_eq] at this
    simp [this]
  have e0 : runEnd bfs run st = 0 := by rw [runEnd, e]; rfl
  unfold runLen
  rw [e0]
  cases lim <;> simp

/-- Whether a member of a core type is one that holds bit-fields: the
elaborator names it `.bfN`, which no member of the source is called. -/
def isRunMember (f : String) : Bool := f.startsWith ".bf"

/-- Whether a member name is that of an anonymous structure or union
(§6.7.2.1p13): the elaborator names such a member `.i`, which no member of
the source is called. -/
def isAnonMember (f : String) : Bool := f.startsWith "." && !isRunMember f

/-- The core tag of the structure or union type that is the `n`-th
declared in block scope, in prototype scope or without a tag (§6.2.1p4,
§6.7.2.3p5–p7: each such declaration declares a new type), whose tag in
the source is `x` (`anonTag` for none). A tag of the source has no `.`
(§6.4.2.1p1), so no type declared at file scope has it. -/
def blockTag (x : String) (n : Nat) : String := x ++ ".b" ++ toString n

/-- The name, as a tag, of the structure that holds an automatic object with
the alignment `a` (`padDef`): no tag of the source has a `.` (§6.4.2.1p1). -/
def padTag (a : Nat) : String := ".align" ++ toString a

/-- The structure with the tag `c` that holds an automatic object of type `t`
that is declared with the alignment `a`, stricter than that of `t`
(`_Alignas`, §6.7.5p6): the object is its one member, at its beginning
(§6.7.2.1p15), and its alignment is `a`. -/
def padDef (c : String) (t : CType) (a : Nat) : CompositeDef :=
  { kind := .struct, tag := c, members := [{ name := "v", ty := t }], align := a }

/-- The name the elaborator gives, as a tag, to a structure or union
type without a tag (§6.7.2.3p6) in the scope of its declaration
(`structCore`): no tag of the source is `.anon`, which has a `.`
(§6.4.2.1p1). -/
def anonTag : String := ".anon"

/-- A function as a translation unit declares it, and whether the unit
defines it. -/
structure FunSig where
  name : Ident
  ty : CType
  defined : Bool
  /-- If the function is defined without a prototype (§6.9.1p6): the
  types of its parameters after the default argument promotions. -/
  old : Option (List CType) := none
  /-- The translation unit of these declarations (§5.1.1.1): a function
  with external linkage has an entry for each unit that declares it. -/
  unit : Nat := 0
  /-- Whether the identifier has internal linkage (§6.2.2p3). -/
  internal : Bool := false
  /-- Whether every declaration at file scope so far has `inline` and not
  `extern`: then a definition is an inline definition (§6.7.4p7); and
  whether one has `inline`. -/
  inlineOnly : Bool := true
  anyInline : Bool := false
  /-- What an inline definition with external linkage may not have and
  the body of the definition has (§6.7.4p3). -/
  inlBad : Option String := none
  /-- The parameters declared with `__counted_by`, by their positions:
  that of the pointer, and that of the parameter that says how many
  elements it points to. -/
  counts : List (Nat × Nat) := []
  deriving Inhabited

/-- The state of the elaborator. -/
structure St where
  dm : DataModel
  /-- The layouts of the complete structure and union types. -/
  tenv : TypeEnv := []
  /-- Their definitions, in the order they were completed. -/
  composites : Array CompositeDef := #[]
  /-- The members with a qualified type (§6.7.3), which core types do not
  record: of which type, its name, and whether it is const and volatile. -/
  memberQuals : List ((CompositeKind × String × String) × Bool × Bool) := []
  /-- The bit-fields of the structure and union types (§6.7.2.1), which
  core types do not have (`BitField`). -/
  bitFields : List ((CompositeKind × String) × List BitField) := []
  /-- The tags used in the core program. -/
  coreTags : List String := []
  /-- For each of them: the kind of the type, the tag in the source or
  what stands for none, and the translation unit. -/
  tagSrc : List (String × CompositeKind × String × Nat) := []
  /-- Where the search for a new name starts (`newCoreTag`, `globalName`):
  for a tag of the source, and for the name of an object, the number
  after the last one that was given. -/
  tagNext : List (String × Nat) := []
  nameNext : List (String × Nat) := []
  /-- How many structure and union types have been declared in block
  scope, in prototype scope or without a tag (`newBlockTag`), and how
  many objects with static storage duration in block scope (`newStat`):
  the number that makes the core tag of the next type (`blockTag`) or the
  name of the next object (`statName`) unique. -/
  tagCount : Nat := 0
  /-- The number of the translation unit being elaborated, and whether
  the program has more than one. -/
  unit : Nat := 0
  multi : Bool := false
  /-- Whether the index of an array is checked where the array is
  subscripted (`guardIndex`): the program is elaborated for the safe
  profile (`safecc.Safe.check`). That includes a subscript that is the
  operand of `&`: in the profile a pointer points to an object, so
  `&a[i]` is the address of an element. The pointer one past the last
  element, which `&a[len]` is in C (§6.5.3.2p3, §6.5.6p8), is not a
  pointer of the profile, and the checked semantics ends the program
  there. -/
  guard : Bool := false
  /-- The parameters of the function being elaborated that are declared
  with `__counted_by`, by their names in the core program: the pointer,
  the parameter that says how many elements it points to, and the type of
  that one. -/
  counts : List (Ident × Ident × IntKind) := []
  /-- The names of the files of the translation units, for messages. -/
  files : Array String := #[]
  /-- The identifiers with linkage that the translation unit has declared
  (§6.2.2): the name in the core program, and whether the linkage is
  internal. -/
  links : List (String × Ident × Bool) := []
  /-- The scopes of tags, innermost first. -/
  tags : List (List (String × TagInfo)) := [[]]
  /-- The scopes of ordinary identifiers, innermost first. -/
  ids : List (List (String × Binding)) := [[]]
  objs : Array GlobalObj := #[]
  funSigs : Array FunSig := #[]
  funs : Array FunDef := #[]
  /-- The translation unit of each of `funs`. -/
  funUnits : Array Nat := #[]
  /-- The objects and functions that expressions refer to. -/
  refs : List Ident := []
  /-- The function being elaborated: its name, its return type, the core
  names of its objects, the declarations of the blocks around the current
  point (innermost first), and its labels: defined, and used by `goto`. -/
  fname : String := ""
  /-- The line of the block item or external declaration being elaborated. -/
  line : Nat := 0
  ret : CType := .void
  used : List Ident := []
  blocks : List (List (Ident × CType)) := []
  labels : List String := []
  gotos : List String := []
  /-- In a function with a variable number of arguments: the parameter
  that points to the block of arguments, its type, and the slot of the
  first argument after the named ones (`blockPtr`), where the function has
  more than seven named ones; with fewer, the parameter is an identifier
  in scope (`argsName`). -/
  va : Option (Ident × CType × Nat) := none
  /-- The objects of the function being elaborated that are declared with
  `register` (§6.7.1p6), by their names in the core program: `&` takes
  no address of them (§6.5.3.2p1). -/
  registers : List Ident := []
  /-- What the body of the function being elaborated has that an inline
  definition with external linkage may not have (§6.7.4p3). -/
  inlBad : Option String := none
  /-- The flexible array member (§6.7.2.1p18) of the structure types
  that have one: its name, its element type, whether that is const and
  volatile, and its offset. The core type has no such member. -/
  flex : List ((CompositeKind × String) × (String × CType × Bool × Bool × Nat)) := []
  /-- The structure types that give an object of a type a stricter
  alignment (`alignedType`). -/
  aligned : List ((CType × Nat) × String) := []
  /-- The objects with static or thread storage duration that were
  declared, and whether with `_Thread_local` (§6.7.1p3). -/
  threads : List (Ident × Bool) := []
  /-- How many loops are around the current point, inside the innermost
  `switch` or the function; and for each `switch` around it, innermost
  first: the promoted type of its expression, the values of its `case`
  labels, whether it has a `default` label, and the loop count outside. -/
  loops : Nat := 0
  switches : List (IntKind × List Int × Bool × Nat) := []

abbrev E := StateT St (Except String)

/-- Fuel for the recursion on syntax trees: more than their depth. -/
def fuel : Nat := 100000

/-- An error: a constraint violation, or something not supported. -/
def err {α : Type} (msg : String) : E α := do
  let s ← get
  let msg := if s.fname.isEmpty then msg else s!"in function '{s.fname}': {msg}"
  throw (if s.line == 0 then msg else s!"line {s.line}: {msg}")

/-! ## Scopes -/

def lookupId (x : String) : E (Option Binding) := do
  return (← get).ids.findSome? (·.lookup x)

/-- The enumeration constants in scope (§6.4.4.3p2), with their values. -/
def St.ecs (s : St) (x : String) : Option Int :=
  match (s.ids.findSome? (·.lookup x) : Option Binding) with
  | some (.enumConst v) => some v
  | _ => none

def lookupTag (x : String) : E (Option TagInfo) := do
  return (← get).tags.findSome? (·.lookup x)

/-- The binding of `x` in the innermost scope, if it has one there. -/
def lookupIdHere (x : String) : E (Option Binding) := do
  return (← get).ids.head?.bind (·.lookup x)

def lookupTagHere (x : String) : E (Option TagInfo) := do
  return (← get).tags.head?.bind (·.lookup x)

def bindId (x : String) (b : Binding) : E Unit :=
  modify fun s =>
    match s.ids with
    | f :: fs => { s with ids := ((x, b) :: f) :: fs }
    | [] => { s with ids := [[(x, b)]] }

def bindTag (x : String) (t : TagInfo) : E Unit :=
  modify fun s =>
    match s.tags with
    | f :: fs => { s with tags := ((x, t) :: f) :: fs }
    | [] => { s with tags := [[(x, t)]] }

/-- What the declarations in one scope declare: the ordinary identifiers and the
tags (§6.2.3). -/
structure Scope where
  ids : List (String × Binding) := []
  tags : List (String × TagInfo) := []
  deriving Inhabited

/-- Run `p` in the scope `sc`, which has the declarations made in it so far, and
give the scope after it too (§6.2.1p4). -/
def withScope {α : Type} (sc : Scope) (p : E α) : E (α × Scope) := do
  modify fun s => { s with ids := sc.ids :: s.ids, tags := sc.tags :: s.tags }
  let r ← p
  let s ← get
  set { s with ids := s.ids.drop 1, tags := s.tags.drop 1 }
  return (r, { ids := s.ids.head?.getD [], tags := s.tags.head?.getD [] })

/-- Run `p` in a new scope (§6.2.1p4). -/
def inScope {α : Type} (p : E α) : E α := do
  modify fun s => { s with ids := [] :: s.ids, tags := [] :: s.tags }
  let r ← p
  modify fun s => { s with ids := s.ids.drop 1, tags := s.tags.drop 1 }
  return r

/-- Whether the current scope is file scope. -/
def atFileScope : E Bool := do return (← get).ids.length ≤ 1

/-- The first of `x`, `x__1`, `x__2`, ... that `taken` does not hold of. -/
def freshName (x : String) (taken : String → Bool) : Nat → Nat → String
  | 0, i => s!"{x}__{i}"
  | fuel + 1, i =>
    let c := if i = 0 then x else s!"{x}__{i}"
    if taken c then freshName x taken fuel (i + 1) else c

/-- As `freshName`, from `i` on, and with the number of the name. -/
def freshFrom (x : String) (taken : String → Bool) : Nat → Nat → String × Nat
  | 0, i => (s!"{x}__{i}", i)
  | fuel + 1, i =>
    let c := if i = 0 then x else s!"{x}__{i}"
    if taken c then freshFrom x taken fuel (i + 1) else (c, i)

/-- Whether a name has a `.`, as no identifier of the source has
(§6.4.2.1). Such a name is one that the elaborator gives, of an object
with static storage duration or a function (`statName`, `strName`,
`globalName`): an object of a function never has one (`localName`). -/
def dotted (x : Ident) : Bool := x.toList.contains '.'

/-- Whether a name is that of an object with static storage duration or
of a function in the core program, or one that only such an object or
function may have (`dotted`). -/
def St.isGlobalName (s : St) (x : Ident) : Bool :=
  s.objs.any (·.name == x) || s.funSigs.any (·.name == x) || dotted x

/-- A core name for an object `x` of the current function: `x` itself
unless an object of the function, or one of the program, has it. The
names that are taken are fewer than the names it tries, so one of these
is free; the check is a safeguard. -/
def localName (x : String) : E Ident := do
  let s ← get
  let taken := fun c => s.used.contains c || s.isGlobalName c
  let c := freshName x taken (s.used.length + s.objs.size + s.funSigs.size + 1) 0
  if taken c then err s!"no core name for the object '{x}'"
  set { s with used := c :: s.used }
  return c

/-! For the compiled compiler: where the first name is taken, the names that
are taken go to a hash set, so that the names `localName` tries cost constant
time each. Blocks that declare the same identifier make it try as many names
as there are such blocks. -/

/-- The name that `localName` finds for `x`. -/
def St.freshLocal (s : St) (x : String) : String :=
  if s.used.contains x || s.isGlobalName x then
    let names := Std.HashSet.ofList
      (s.used ++ (s.objs.toList.map (·.name) ++ s.funSigs.toList.map (·.name)))
    freshName x (fun c => names.contains c || dotted c)
      (s.used.length + s.objs.size + s.funSigs.size + 1) 0
  else x

theorem St.freshLocal_eq (s : St) (x : String) : s.freshLocal x =
    freshName x (fun c => s.used.contains c || s.isGlobalName c)
      (s.used.length + s.objs.size + s.funSigs.size + 1) 0 := by
  have h : (fun c => (Std.HashSet.ofList (s.used ++
      (s.objs.toList.map (·.name) ++ s.funSigs.toList.map (·.name)))).contains c || dotted c) =
      fun c => s.used.contains c || s.isGlobalName c := by
    funext c
    have h1 : (s.funSigs.toList.map (·.name)).contains c = s.funSigs.any (·.name == c) := by
      rw [List.contains_eq_any_beq, List.any_map, ← Array.any_toList]
      exact congrArg _ (funext fun y => Bool.beq_comm)
    have h2 : (s.objs.toList.map (·.name)).contains c = s.objs.any (·.name == c) := by
      rw [List.contains_eq_any_beq, List.any_map, ← Array.any_toList]
      exact congrArg _ (funext fun y => Bool.beq_comm)
    simp only [Std.HashSet.contains_ofList, List.contains_append, h1, h2, St.isGlobalName,
      Bool.or_assoc]
  unfold St.freshLocal
  dsimp only
  rw [h]
  split
  · rfl
  · rename_i hx
    simp only [freshName, ↓reduceIte, hx, Bool.false_eq_true]

/-- `localName` with `St.freshLocal`. -/
def localNameFast (x : String) : E Ident := do
  let s ← get
  let c := s.freshLocal x
  if s.used.contains c || s.isGlobalName c then err s!"no core name for the object '{x}'"
  set { s with used := c :: s.used }
  return c

@[csimp] theorem localName_eq_fast : @localName = @localNameFast := by
  funext x
  unfold localName localNameFast
  simp only [St.freshLocal_eq]

/-- The type specifiers of the integer type `k` (§6.7.2p2). -/
def kindSpecs : IntKind → List String
  | .bool => ["_Bool"]
  | .char => ["char"]
  | .schar => ["signed", "char"]
  | .uchar => ["unsigned", "char"]
  | .short => ["short"]
  | .ushort => ["unsigned", "short"]
  | .int => ["int"]
  | .uint => ["unsigned", "int"]
  | .long => ["long"]
  | .ulong => ["unsigned", "long"]
  | .llong => ["long", "long"]
  | .ullong => ["unsigned", "long", "long"]

/-- The name of the array of the string literal whose elements have the type `k` and the
values `vs` (§6.4.5p6), where the name of a character string literal does not say the type: the elaborator declares one
such array for each literal of a translation unit before its
declarations (`Ast.strDecls`), and a literal designates it. Identical
literals designate the same array, which §6.4.5p7 permits. Its name has
a `.`, so no identifier of the source is that name (§6.4.2.1). -/
def strName (k : IntKind) (vs : List Nat) : String :=
  ".lit" ++ (if k == .char then "" else "." ++ String.join (kindSpecs k)) ++ String.join (vs.map fun v => "." ++ toString v)

/-- The name in the core program of the object with static storage
duration that a block declares with the identifier `x` (§6.2.4p3,
§6.7.1p3), where `n` is the number of the structure and union types and
such objects declared before (`St.tagCount`): `x.n`, which no identifier
of the source is (§6.4.2.1). The number makes it unique, as each such
declaration declares an object of its own (§6.2.2p6: its identifier has
no linkage). -/
def statName (x : String) (n : Nat) : String := x ++ "." ++ toString n

/-- The name of a new object with static storage duration that a block
declares with the identifier `x` (`statName`). No other object or
function has it; the check is a safeguard. -/
def newStat (x : String) : E Ident := do
  let s ← get
  let c := statName x s.tagCount
  if s.objs.any (·.name == c) || s.funSigs.any (·.name == c) then
    err s!"no core name for the object '{x}'"
  set { s with tagCount := s.tagCount + 1 }
  return c

/-- The name of the implementation's object that keeps the address of an lvalue
that an assignment must not evaluate twice (§6.5.16.2p3): that of `E1` in
`E1 op= E2`, where an operand has a floating type and `E1` has a side effect
(`Sem.formWay`), and that of a bit-field of a structure that is not an object
the program names, as the bytes of the bit-field are stored one after the
other. It is a pointer to `void`, an automatic object of the function, which
`Ast.valueDecls` declares in one that has such an assignment. It starts
with a `.`, so no identifier of the source is that name (§6.4.2.1p1). -/
def placeName : String := ".place"

/-- How many levels of nested assignments of a function have an object for the
address of an lvalue (`keptName`). A deeper one has none: the elaborator then
uses temporary objects (`tempVar`). -/
def keptMax : Nat := 4

/-- The name of the object that keeps the address of an lvalue while the right
operand of the assignment is evaluated, where that may call a function or keep
other addresses (`Sem.calmE`): `n` is the level of the assignment (`Sem.keepD`).
It is an automatic object of the function (`Ast.keepUnit`), so that each call has
its own, and starts with a `.`, so no identifier of the source is that name
(§6.4.2.1p1). -/
def keptName (n : Nat) : String := ".kept" ++ toString n

/-- The name of the implementation's object that keeps the address of an lvalue
that is found by the way `w` of `Sem.formWay`, `r` being the right operand: `placeName`, if `r` is evaluated before, or leaves it as it is (`Sem.calmE`); else that
of the function for the level of the assignment. The latter outlives the calls in
`r`, as each call of a function has objects of its own (§6.2.4p7), and the
assignments in `r`, which have smaller levels. -/
def placeNm (w : Sem.LvWay) (r : Ast.Expr) : String :=
  match w with
  | .before => if Sem.calmE r then placeName else keptName (Sem.keepD r)
  | _ => placeName

/-- The way for the name of the object (`placeNm`): the address of a volatile object
of integer or pointer type (`vol`, where no operand has a floating type) that is not evaluated twice is kept before the right operand is evaluated,
whatever its form (`volatilePlace`). (That of a volatile bit-field is kept as that of any
bit-field, `bitPlace`.) -/
def placeWay (vol : Bool) (w : Sem.LvWay) : Sem.LvWay := if vol then .before else w

/-- Whether an identifier is a name of `keptName`. -/
def isKeptName (x : String) : Bool := x.startsWith ".kept"

/-- The name of the elaborator's own object `.scratch`, an `unsigned long
long`, an automatic object of the function (`Ast.valueDecls`): no identifier of the source has it
(§6.4.2.1). -/
def scratchName : String := ".scratch"

/-- The name of the implementation's object that keeps a value of type
`long double`, which does not fit in the one of `scratchName`, while an
assignment `E1 op= E2` evaluates `E1` (§6.5.16.2p3), and the old value of `E++`
(§6.5.2.4p2). `Ast.valueDecls` declares it, an automatic object, in a
function that has such an operator, if the unit names the type. No identifier of the source
is that name (§6.4.2.1p1). -/
def wideName : String := ".wide"

/-- The elaborator's own object for the unit of a volatile bit-field that a compound
assignment, `++` or `--` has loaded and stores again (`unitAssign`), an
`unsigned long long`, an automatic object of the function (`Ast.valueDecls`), whose name
no program can write (§6.4.2.1). -/
def unitName : String := ".unit"

/-- What the names of the objects of compound literals start with
(`litName`). -/
def litPre : String := ".unnamed."

/-- The name of the object of the compound literal number `n` of a
function (§6.5.2.5p4, an unnamed object), which `Ast.nameUnit` declares:
the literal designates the object of that name. It starts with a `.`, so
no identifier of the source is that name (§6.4.2.1p1), nor is that of the
array of a string literal (`strName`, which starts with `.lit`), of an
object of a block with static storage duration (`statName`, which starts
with its identifier) or of another object of the implementation
(`scratchName`, `.start`). -/
def litName (n : Nat) : String := litPre ++ toString n

/-- Whether an identifier is the name of the object of a compound literal
(`litName`): its declaration does not initialize it (§6.2.4p6: the
initialization is performed each time the literal is reached). -/
def isLitName (x : String) : Bool := x.startsWith litPre

/-- The name of the object number `n` of a translation unit for a compound
literal outside the body of a function, which has static storage duration
(§6.5.2.5p5) and is initialized as any such object is, before program startup
(§5.1.2p1): `Ast.statUnit` declares it, and the literal is replaced by its name,
which no identifier of the source is (§6.4.2.1p1). -/
def statLitName (n : Nat) : String := ".static." ++ toString n

/-- The core names of the implementation's objects that keep a value in a function (`Ast.valueDecls`): no
program may declare them (§7.1.3p1, `Ast.reservedDecl`), so the safe profile knows the objects by them (`Safe.ownName`). -/
def valueNames : List (String × Ident) :=
  [(scratchName, "__safecc_value"), (wideName, "__safecc_wide"), (unitName, "__safecc_unit"), (placeName, "__safecc_place")]

/-- What the core name of the automatic object `x` of a function is made
from (`localName`): its identifier, or `lit` for the object of a compound
literal, `kept` for one that keeps an address and that of `valueNames` for one that keeps a value, as no object of
a function has a name with a `.` (`dotted`). -/
def autoName (x : String) : String :=
  if isLitName x then "lit" else if isKeptName x then "kept" else (valueNames.lookup x).getD x

/-- The name of the last parameter that the implementation gives a function
that takes a variable number of arguments (§6.7.6.3p9): it points to the
arguments after those for the parameters the function declares
(`safecc.C.argsTy`). No identifier of the source is that name (§6.4.2.1p1). -/
def argsName : String := ".args"

/-- The integer type `k` after the integer promotions (§6.3.1.1p2) where `int` has all values of the
types of lower rank, as in every data model here. -/
def oldKind : IntKind → IntKind
  | .bool | .char | .schar | .uchar | .short | .ushort => .int
  | k => k

/-- Whether an argument of the type `vt` is right for a parameter of the type `p` of a
function that is called without a prototype (§6.5.2.2p6): the types are the same after
the default argument promotions, or both are pointers to a character type or `void`,
qualified or not. (The third case of the clause, an integer whose value both the
signed and the unsigned type have, depends on the value: `oldSign`, `oldBoth`.) -/
def oldFits (p vt : CType) : Bool :=
  let bytes : CType → Bool
    | .void | .int .char | .int .schar | .int .uchar => true
    | _ => false
  match p, vt with
  | .int a, .int b => oldKind a == oldKind b
  | .float a, .float b => (if a == .float then .double else a) == (if b == .float then .double else b)
  | .pointer q a, .pointer r b => (q == r && a == b) || (bytes a && bytes b)
  | p, vt => p == vt

/-- Whether, after the default argument promotions, one of the types `p` of a parameter and `vt` of its
argument is a signed integer type and the other the corresponding unsigned one: a call without a
prototype is then defined for a value that both have (`oldBoth`, §6.5.2.2p6). -/
def oldSign (p vt : CType) : Bool :=
  match p, vt with
  | .int a, .int b => oldKind a != oldKind b && (oldKind a).toUnsigned == (oldKind b).toUnsigned
  | _, _ => false

/-- Whether the integer types `p` and `vt`, after the integer promotions, both have the value `x`
(§6.5.2.2p6). -/
def oldBoth (dm : DataModel) (p vt : CType) (x : Int) : Bool :=
  match p, vt with
  | .int a, .int b => decide (dm.inRange (oldKind a) x) && decide (dm.inRange (oldKind b) x)
  | _, _ => true

/-- Whether an object of the type `t` fits in one element of the array that
holds the arguments of a call after the named ones (`Ast.argsDecl`): eight
bytes, aligned to a multiple of eight. -/
def oneSlot (dm : DataModel) (E : TypeEnv) (t : CType) : Bool :=
  match sizeAlign dm E t with
  | some (n, a) => decide (n ≤ 8 ∧ a ≤ 8)
  | none => false

/-- The element of the array that holds the arguments of a call after the named ones (§7.16p3)
in which an argument of the type `t` begins, if the ones before it take the first `i`: the next, or
the next even one for a type aligned to more than eight bytes (`long double`, and what has a member of it;
§6.2.8p1). -/
def slotPos (dm : DataModel) (E : TypeEnv) (t : CType) (i : Nat) : Nat :=
  match sizeAlign dm E t with
  | some (_, a) => if a > 8 then (i + 1) / 2 * 2 else i
  | none => i

/-- The number of elements that are taken after an argument of the type `t`, if `i` are before it. -/
def slotEnd (dm : DataModel) (E : TypeEnv) (t : CType) (i : Nat) : Nat :=
  slotPos dm E t i + match sizeAlign dm E t with
    | some (n, _) => max 1 ((n + 7) / 8)
    | none => 1

/-- The number of elements that are taken after arguments of the types `ts`, if `i` are before them. -/
def slotsEnd (dm : DataModel) (E : TypeEnv) : List CType → Nat → Nat
  | [], i => i
  | t :: ts, i => slotsEnd dm E ts (slotEnd dm E t i)

/-- Whether the arguments of the types `ts` fit in an object of the type `T` that `Ast.nameUnit` declares for
them: an array of `unsigned long long`, for arguments that take one element each (`oneSlot`), or one of
`long double`, each of which is as large as two elements and aligned to 16 bytes. -/
def slotsFit (dm : DataModel) (E : TypeEnv) (ts : List CType) : CType → Bool
  | .array (.int .ullong) n => ts.all (oneSlot dm E) && decide (ts.length ≤ n)
  | .array (.float .longDouble) n =>
    ts.all (fun t => (sizeAlign dm E t).any fun (_, a) => decide (a ≤ 16)) && decide (slotsEnd dm E ts 0 ≤ 2 * n)
  | _ => false

/-- The parameter of a function that is a structure of its parameters after the
seventh (`Ast.packUnit`): no identifier of the source has this name
(§6.4.2.1). -/
def packVar : String := ".rest"

/-- What the core name of the parameter `x` of a function is made from
(`localName`): as `autoName`. -/
def paramName (x : String) : String := if x == argsName then "args" else if x == packVar then "rest" else x

/-- A core name for an object with static storage duration that the source
does not name (the array of a string literal, §6.4.5p6, or a compound
literal, §6.5.2.5p5): `x.1`, `x.2`, ... No identifier of the
source has such a name (§6.4.2.1). -/
def globalName (x : String) : E Ident := do
  let s ← get
  let rec go : Nat → Nat → String × Nat
    | 0, i => (s!"{x}.{i}", i)
    | fuel + 1, i => if s.objs.any (·.name == s!"{x}.{i}") then go fuel (i + 1) else (s!"{x}.{i}", i)
  -- the search starts after the last name that was given for `x`
  let (c, i) := go (s.objs.size + 1) ((s.nameNext.lookup x).getD 1)
  set { s with nameNext := (x, i + 1) :: s.nameNext.filter (·.1 != x) }
  return c

/-- Check that the identifier `x` can be declared in the current scope
(§6.7p3: an identifier with no linkage has one declaration in a scope and
name space, but for a typedef name declared again as the same type): it
has no declaration there, or one that `again` holds of. -/
def checkFree (x : String) (again : Binding → Bool := fun _ => false) : E Unit := do
  match ← lookupIdHere x with
  | some b => if again b then pure () else err s!"'{x}' is declared twice in a scope (C17 6.7p3)"
  | none => pure ()

/-- The declarations of the current translation unit of the object with
the core name `name`: their place in `objs`. -/
def St.objIdx (s : St) (name : Ident) : Option Nat :=
  s.objs.findIdx? fun o => o.name == name && o.unit == s.unit

/-- The declarations of the current translation unit of the function
with the core name `name`: their place in `funSigs`. -/
def St.funIdx (s : St) (name : Ident) : Option Nat :=
  s.funSigs.findIdx? fun f => f.name == name && f.unit == s.unit

def noteRef (x : Ident) : E Unit := modify fun s => { s with refs := x :: s.refs }

/-! ## Types -/

/-- The integer type of the size of a pointer: `ptrdiff_t` (§7.19), as
`<stddef.h>` has it. -/
def ptrdiffKind (dm : DataModel) : IntKind := ptrKind dm

/-- `size_t` (§7.19), the type of `sizeof` (§6.5.3.4p5). -/
def sizeKind (dm : DataModel) : IntKind := (ptrKind dm).toUnsigned

def tInt : CType := .int .int

def isInt : CType → Bool
  | .int _ => true
  | _ => false

def isFloat : CType → Bool
  | .float _ => true
  | _ => false

/-- Arithmetic types (§6.2.5p18). -/
def isArith (t : CType) : Bool := isInt t || isFloat t

def isPtr : CType → Bool
  | .pointer .. => true
  | _ => false

def isVoidPtr : CType → Bool
  | .pointer _ .void => true
  | _ => false

def isFunc : CType → Bool
  | .function .. => true
  | _ => false

/-- Whether `t` is a structure type with a flexible array member, or a
union type with a member that is such a type, however deep: no member of
a structure and no element of an array has such a type (§6.7.2.1p3). -/
def hasFlex (s : St) : Nat → CType → Bool
  | n + 1, .composite k tag =>
    (s.flex.lookup (k, tag)).isSome ||
      (k == .union && match s.tenv.find? k tag with
        | some ci => ci.decl.members.any fun m => hasFlex s n m.ty
        | none => false)
  | _, _ => false

/-- Whether an array type has an unknown size. -/
def isIncompleteArray : CType → Bool
  | .array _ 0 => true
  | _ => false

/-- `sizeof` of a complete object type. -/
def sizeOf (t : CType) : E Nat := do
  let s ← get
  match sizeAlign s.dm s.tenv t with
  | some (n, _) => return n
  | none => err s!"the type {t} is incomplete or not an object type"

def alignOf (t : CType) : E Nat := do
  let s ← get
  match sizeAlign s.dm s.tenv t with
  | some (_, a) => return a
  | none => err s!"the type {t} is incomplete or not an object type"

/-- Whether a type is a complete object type (§6.2.5p1). -/
def isComplete (t : CType) : E Bool := do
  let s ← get
  return (sizeAlign s.dm s.tenv t).isSome

/-- The qualifiers of member `f` of a structure or union type: const and
volatile. -/
def memberQual (k : CompositeKind) (tag f : String) : E (Bool × Bool) := do
  return ((← get).memberQuals.lookup (k, tag, f)).getD (false, false)

/-- Whether an object of type `t` has a member, at any depth, that is
const (`pick` the first) or volatile (the second) (§6.3.2.1p1). -/
def hasQualMember (s : St) (pick : Bool × Bool → Bool) : Nat → CType → Bool
  | 0, _ => true
  | n + 1, .array t _ => hasQualMember s pick n t
  | n + 1, .composite k tag =>
    match s.tenv.find? k tag with
    | some ci => ci.decl.members.any fun m =>
        pick ((s.memberQuals.lookup (k, tag, m.name)).getD (false, false)) ||
          hasQualMember s pick n m.ty
    | none => false
  | _, _ => false

def hasConstMember (t : CType) : E Bool := do
  let s ← get
  return hasQualMember s (·.1) (s.composites.size + 8) t

/-! ## Constant expressions -/

/-- The value of a constant expression: an integer of a kind, or an
address: an object with static storage duration or a function, or no
object (an integer converted to a pointer), and an offset in bytes
(§6.6p7, p9). A value of type `float` or `double` is the integer of its
encoding, and one of type `long double` is its encoding, `quad`
(`safecc.Front.Elab.Fp`). -/
inductive CVal where
  | int (k : IntKind) (v : Int)
  | addr (base : Option Ident) (off : Int)
  | quad (bits : Nat)
  deriving Repr, Inhabited

/-- Whether a constant is not 0, a null pointer or a null address. A
`long double` is compared with zero by a call, whose value is an
integer. -/
def CVal.truth : CVal → Option Bool
  | .quad _ => none
  | .int _ v => some (v != 0)
  | .addr none off => some (off != 0)
  | .addr (some _) _ => none

def okVal {α : Type} : Except UB α → Option α
  | .ok v => some v
  | .error _ => none

mutual
/-- The address an lvalue of a constant expression designates (§6.6p9):
`static x` tells whether `x` has static storage duration. -/
def constAddr (dm : DataModel) (tenv : TypeEnv) (static : Ident → Bool) :
    Expr → Option (Option Ident × Int)
  | .var x => if static x then some (some x, 0) else none
  | .deref e =>
    match constVal dm tenv static e with
    | some (.addr b off) => some (b, off)
    | _ => none
  | .member e k tag f =>
    -- the address of a member of an object at an integer address is taken
    -- in the address space, as the core takes it (`Interp.memberPtr`)
    match constAddr dm tenv static e, memberOffset? tenv k tag f with
    | some (none, off), some (o, _) => some (none, (off + o) % 2 ^ (8 * dm.sizeofPointer))
    | some (b, off), some (o, _) => some (b, off + o)
    | _, _ => none
  | _ => none

/-- The value of a core expression that is a constant expression (§6.6). -/
def constVal (dm : DataModel) (tenv : TypeEnv) (static : Ident → Bool) : Expr → Option CVal
  | .intConst k v => if decide (dm.inRange k v) then some (.int k v) else none
  | .nullPtr _ => some (.addr none 0)
  | .addrOf e | .decay e => (constAddr dm tenv static e).map fun (b, off) => .addr b off
  | .funcAddr f => some (.addr (some f) 0)
  | .unop op k e =>
    match constVal dm tenv static e with
    | some (.int _ v) =>
      match op with
      | .neg => (okVal (dm.neg k v)).map (.int k)
      | .bnot => some (.int k (dm.bnot k v))
    | _ => none
  | .lnot e =>
    match (constVal dm tenv static e).bind CVal.truth with
    | some b => some (.int .int (if b then 0 else 1))
    | none => none
  | .binop op k a b =>
    match constVal dm tenv static a, constVal dm tenv static b with
    | some (.int _ x), some (.int _ y) => (okVal (dm.arith op k x y)).map (.int k)
    | _, _ => none
  | .cmp op _ a b =>
    match constVal dm tenv static a, constVal dm tenv static b with
    | some (.int _ x), some (.int _ y) => some (.int .int (DataModel.cmp op x y))
    | _, _ => none
  | .ptrAdd elem p n =>
    match constVal dm tenv static p, constVal dm tenv static n, sizeAlign dm tenv elem with
    | some (.addr b off), some (.int _ i), some (s, _) => some (.addr b (off + i * s))
    | _, _, _ => none
  | .cast _ dst e =>
    match dst, constVal dm tenv static e with
    | .int k, some (.int _ v) => some (.int k (dm.convert k v))
    | .int k, some (.addr none off) =>
      if k = .bool then some (.int k (if off = 0 then 0 else 1))
      else if decide (dm.inRange k off) then some (.int k off) else none
    | .pointer .., some (.int _ v) =>
      some (.addr none ((dm.convert (sizeKind dm) v)))
    | .pointer .., some (.addr b off) => some (.addr b off)
    | _, _ => none
  | .logAnd a b =>
    match (constVal dm tenv static a).bind CVal.truth with
    | some false => some (.int .int 0)
    | some true =>
      ((constVal dm tenv static b).bind CVal.truth).map fun t => .int .int (if t then 1 else 0)
    | none => none
  | .logOr a b =>
    match (constVal dm tenv static a).bind CVal.truth with
    | some true => some (.int .int 1)
    | some false =>
      ((constVal dm tenv static b).bind CVal.truth).map fun t => .int .int (if t then 1 else 0)
    | none => none
  | .cond c a b =>
    match (constVal dm tenv static c).bind CVal.truth with
    | some true => constVal dm tenv static a
    | some false => constVal dm tenv static b
    | none => none
  | .call _ (.funcAddr f) args =>
    -- a floating operation on constants (§6.6p5): its value by the model
    if f.startsWith Fp.pre then
      (constInts dm tenv static args).bind fun vs =>
        (Fp.eval (f.drop Fp.pre.length).toString vs).map fun
          | .int k v => .int k v
          | .quad b => .quad b
    else none
  | _ => none

/-- The values of expressions that all are integer constants or
constants of type `long double`, whose value is the encoding. -/
def constInts (dm : DataModel) (tenv : TypeEnv) (static : Ident → Bool) :
    List Expr → Option (List Int)
  | [] => some []
  | e :: es =>
    match constVal dm tenv static e, constInts dm tenv static es with
    | some (.int _ v), some vs => some (v :: vs)
    | some (.quad b), some vs => some ((b : Int) :: vs)
    | _, _ => none
end

end safecc.Front.Elab
