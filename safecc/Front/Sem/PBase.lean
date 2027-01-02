-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.PAssign
import safecc.Front.Sem.Effect
import safecc.Front.Sem.BitField

/-!
# Pointers and arrays with side effects: what the semantics is made of

The definitions the surface semantics of expressions with side effects
(`safecc.Front.Sem.PEff`) and of initializer lists
(`safecc.Front.Sem.InitList`) are made of, which do not refer to it: the
bytes an evaluation accesses (`BFoot`), type names, bit-fields, and how
the evaluations of operands combine, given as functions of the memory.
-/

namespace safecc.Front.Sem

open safecc.C

/-- What an access touches: `len` bytes at a pointer, and of an access to a bit-field its bits, the
first one, counted from the pointer (§6.7.2.1p11), and how many. Bit-fields may share a byte, and are
different scalar objects (§6.5p2). -/
structure Span where
  ptr : Pointer
  len : Nat
  bits : Option (Nat × Nat) := none

/-- Whether two accesses touch a byte in common: in the same object, at
overlapping addresses. -/
def Span.overlaps (a b : Span) : Bool :=
  a.1.prov == b.1.prov && a.1.addr < b.1.addr + b.2 && b.1.addr < a.1.addr + a.2

/-- Whether an access of `xs` touches a byte an access of `ys` does. -/
def hits (xs ys : List Span) : Bool := xs.any fun a => ys.any a.overlaps

/-- Whether two accesses are to the same scalar object or to overlapping ones (§6.5p2): they touch a
byte in common, and if both are to bit-fields, a bit. -/
def Span.meets (a b : Span) : Bool :=
  a.overlaps b && match a.bits, b.bits with
    | some (i, v), some (j, w) =>
      8 * a.1.addr + i < 8 * b.1.addr + j + w && 8 * b.1.addr + j < 8 * a.1.addr + i + v
    | _, _ => true

/-- Whether an access of `xs` is to an object that an access of `ys` is to (`Span.meets`). -/
def meets (xs ys : List Span) : Bool := xs.any fun a => ys.any a.meets

/-- The bytes an evaluation reads, the bytes it modifies, and those of
its modifications that no sequence point inside it orders before its
value computation. -/
structure BFoot where
  rd : List Span := []
  wr : List Span := []
  pend : List Span := []

/-- The accesses of two unsequenced evaluations together. -/
def BFoot.union (a b : BFoot) : BFoot := ⟨a.rd ++ b.rd, a.wr ++ b.wr, a.pend ++ b.pend⟩

/-- The accesses of an evaluation, a sequence point, then another. -/
def BFoot.seq (a b : BFoot) : BFoot := ⟨a.rd ++ b.rd, a.wr ++ b.wr, b.pend⟩

/-- The accesses of an evaluation followed by a sequence point. -/
def BFoot.settle (a : BFoot) : BFoot := ⟨a.rd, a.wr, []⟩

/-- Whether two unsequenced evaluations conflict (§6.5p2): one modifies
an object the other reads or modifies. -/
def BFoot.clash (a b : BFoot) : Bool := meets a.wr b.rd || meets a.wr b.wr || meets b.wr a.rd

/-! ### Type names -/

/-- The integer types and the multisets of type specifiers that name
them (§6.7.2p2). -/
def kindSpellings : List (List String × IntKind) :=
  [(["char"], .char), (["signed", "char"], .schar), (["unsigned", "char"], .uchar),
   (["short"], .short), (["signed", "short"], .short), (["short", "int"], .short),
   (["signed", "short", "int"], .short),
   (["unsigned", "short"], .ushort), (["unsigned", "short", "int"], .ushort),
   (["int"], .int), (["signed"], .int), (["signed", "int"], .int),
   (["unsigned"], .uint), (["unsigned", "int"], .uint),
   (["long"], .long), (["signed", "long"], .long), (["long", "int"], .long),
   (["signed", "long", "int"], .long),
   (["unsigned", "long"], .ulong), (["unsigned", "long", "int"], .ulong),
   (["long", "long"], .llong), (["signed", "long", "long"], .llong),
   (["long", "long", "int"], .llong), (["signed", "long", "long", "int"], .llong),
   (["unsigned", "long", "long"], .ullong), (["unsigned", "long", "long", "int"], .ullong),
   (["_Bool"], .bool)]

/-- The integer type the type specifiers `ks` name, in any order
(§6.7.2p2). -/
def primKind (ks : List String) : Option IntKind :=
  (kindSpellings.find? fun w => ks.isPerm w.1).map (·.2)

/-- The type qualifiers `const` and `volatile` (§6.7.3p1), or `none` for
another one: `restrict` qualifies pointer types only (§6.7.3p2), and is of
the fragment in a pointer declarator (`pquOk`), and
`_Atomic` is optional (§6.10.8.3). -/
def qualOf : String → Option Qual
  | "const" => some { const := true }
  | "volatile" => some { volatile := true }
  | _ => none

/-- The type specifiers of declaration specifiers of the fragment, type
specifiers and the qualifiers `const` and `volatile`, and which of these
are among them (§6.7.3p5); or `none` for another specifier. -/
def primSpecs : List Ast.Spec → Option (List String × Qual)
  | [] => some ([], {})
  | .prim k :: ss => (primSpecs ss).map fun r => (k :: r.1, r.2)
  | .qual q :: ss =>
    match qualOf q with
    | some c => (primSpecs ss).map fun r => (r.1, c.or r.2)
    | none => none
  | _ => none

/-- The qualifiers that specifiers which are all `const` or `volatile`
give (§6.7.3p5), or `none` for others. -/
def qualSpecs : List Ast.Spec → Option Qual
  | [] => some {}
  | .qual q :: ss =>
    match qualOf q with
    | some c => (qualSpecs ss).map c.or
    | none => none
  | _ => none

/-- Declaration specifiers that name a structure or union type by its
tag (§6.7.2.1, §6.7.2.3p7): one `struct tag` or `union tag`, with the
qualifiers `const` and `volatile` before or after it (§6.7.2p2, §6.7.3).
Whether it is a union, the tag, and the qualifiers of the type. -/
def suSpecs : List Ast.Spec → Option (Bool × String × Qual)
  | [] => none
  | .suRef u tag :: ss => (qualSpecs ss).map fun c => (u, tag, c)
  | .qual q :: ss =>
    match qualOf q with
    | some c => (suSpecs ss).map fun r => (r.1, r.2.1, c.or r.2.2)
    | none => none
  | _ => none

/-- Declaration specifiers that name an enumerated type by its tag
(§6.7.2.2, §6.7.2.3p7): one `enum tag`, with the qualifiers `const` and
`volatile` before or after it (§6.7.2p2, §6.7.3). The tag, and the
qualifiers of the type. -/
def enumSpecs : List Ast.Spec → Option (String × Qual)
  | [] => none
  | .enumRef tag :: ss => (qualSpecs ss).map fun c => (tag, c)
  | .qual q :: ss =>
    match qualOf q with
    | some c => (enumSpecs ss).map fun r => (r.1, c.or r.2)
    | none => none
  | _ => none

/-- Whether the qualifiers of a pointer declarator are of the fragment
(§6.7.6.1p1, §6.7.3p1): `const`, `volatile` and `restrict`, each as often as it is there
(§6.7.3p5). `restrict` does not change the type the semantics gives the
pointer, nor what an access through it means: the promise a
`restrict`-qualified pointer makes of the accesses to its object
(§6.7.3.1p4), which "a translator is free to ignore" (§6.7.3.1p6), the
fragment does not look at. A program that breaks the promise, whose behaviour
is undefined, has here the meaning it has without `restrict`, so that the
theorems say something of it too (§3.4.3p2 allows any behaviour); of a
program that keeps it, `restrict` says nothing that its other parts do not. -/
def pquOk (q : List String) : Bool := q.all fun k => k == "const" || k == "volatile" || k == "restrict"

/-- The type of the identifier that declaration specifiers of the
fragment and the pointer declarators `ptrs` declare, and its qualifiers
(§6.7.2p2, §6.7.3, §6.7.6.1p1): the specifiers give a type (`lbase`),
qualified or not; each pointer declarator, from the specifiers on, makes
the type a pointer to it, qualified with its qualifiers. Those of the
fragment are `const`, `volatile` and `restrict` (`pquOk`), of which the type keeps the first two. -/
def ptrDecl : CType × Qual → List (List String) → CType × Qual
  | tc, [] => tc
  | (t, c), q :: qs => ptrDecl (.pointer c.quals t, { const := q.contains "const", volatile := q.contains "volatile" }) qs

/-- Declaration specifiers that name a type by a typedef name (§6.7.8p3):
one typedef name, with the qualifiers `const` and `volatile` before or
after it (§6.7.2p2, §6.7.3). The name, and the qualifiers among the
specifiers. -/
def tdSpecs : List Ast.Spec → Option (String × Qual)
  | [] => none
  | .typedefName x :: ss => (qualSpecs ss).map fun c => (x, c)
  | .qual q :: ss =>
    match qualOf q with
    | some c => (tdSpecs ss).map fun r => (r.1, c.or r.2)
    | none => none
  | _ => none

/-- The qualifiers of the fragment. -/
theorem qualOf_some {q : String} {c : Qual} (h : qualOf q = some c) :
    (q = "const" ∧ c = { const := true }) ∨ (q = "volatile" ∧ c = { volatile := true }) := by
  unfold qualOf at h
  split at h <;> cases h
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

theorem primSpecs_qual {q : String} {ss : List Ast.Spec} {r : List String × Qual} :
    primSpecs (.qual q :: ss) = some r ↔
      ∃ c r', qualOf q = some c ∧ primSpecs ss = some r' ∧ r = (r'.1, c.or r'.2) := by
  simp only [primSpecs]
  rcases qualOf q with _ | c
  · simp
  · rcases primSpecs ss with _ | r'
    · simp
    · simp only [Option.map_some, Option.some.injEq]
      exact ⟨fun h => ⟨c, r', rfl, rfl, h.symm⟩, fun ⟨_, _, h1, h2, h3⟩ => by rw [h1, h2, h3]⟩

theorem qualSpecs_qual {q : String} {ss : List Ast.Spec} {r : Qual} :
    qualSpecs (.qual q :: ss) = some r ↔
      ∃ c r', qualOf q = some c ∧ qualSpecs ss = some r' ∧ r = c.or r' := by
  simp only [qualSpecs]
  rcases qualOf q with _ | c
  · simp
  · rcases qualSpecs ss with _ | r'
    · simp
    · simp only [Option.map_some, Option.some.injEq]
      exact ⟨fun h => ⟨c, r', rfl, rfl, h.symm⟩, fun ⟨_, _, h1, h2, h3⟩ => by rw [h1, h2, h3]⟩

theorem suSpecs_qual {q : String} {ss : List Ast.Spec} {r : Bool × String × Qual} :
    suSpecs (.qual q :: ss) = some r ↔
      ∃ c r', qualOf q = some c ∧ suSpecs ss = some r' ∧ r = (r'.1, r'.2.1, c.or r'.2.2) := by
  simp only [suSpecs]
  rcases qualOf q with _ | c
  · simp
  · rcases suSpecs ss with _ | r'
    · simp
    · simp only [Option.map_some, Option.some.injEq]
      exact ⟨fun h => ⟨c, r', rfl, rfl, h.symm⟩, fun ⟨_, _, h1, h2, h3⟩ => by rw [h1, h2, h3]⟩

theorem enumSpecs_qual {q : String} {ss : List Ast.Spec} {r : String × Qual} :
    enumSpecs (.qual q :: ss) = some r ↔
      ∃ c r', qualOf q = some c ∧ enumSpecs ss = some r' ∧ r = (r'.1, c.or r'.2) := by
  simp only [enumSpecs]
  rcases qualOf q with _ | c
  · simp
  · rcases enumSpecs ss with _ | r'
    · simp
    · simp only [Option.map_some, Option.some.injEq]
      exact ⟨fun h => ⟨c, r', rfl, rfl, h.symm⟩, fun ⟨_, _, h1, h2, h3⟩ => by rw [h1, h2, h3]⟩

theorem tdSpecs_qual {q : String} {ss : List Ast.Spec} {r : String × Qual} :
    tdSpecs (.qual q :: ss) = some r ↔
      ∃ c r', qualOf q = some c ∧ tdSpecs ss = some r' ∧ r = (r'.1, c.or r'.2) := by
  simp only [tdSpecs]
  rcases qualOf q with _ | c
  · simp
  · rcases tdSpecs ss with _ | r'
    · simp
    · simp only [Option.map_some, Option.some.injEq]
      exact ⟨fun h => ⟨c, r', rfl, rfl, h.symm⟩, fun ⟨_, _, h1, h2, h3⟩ => by rw [h1, h2, h3]⟩

/-- The spellings of the real floating types (§6.7.2p2, §6.2.5p10). -/
def floatSpellings : List (List String × FloatKind) :=
  [(["float"], .float), (["double"], .double), (["long", "double"], .longDouble)]

/-- The real floating type the type specifiers `ks` name, in any order
(§6.7.2p2). -/
def primFloat (ks : List String) : Option FloatKind :=
  (floatSpellings.find? fun w => ks.isPerm w.1).map (·.2)

/-- The arithmetic type of the fragment the type specifiers `ks` name, in
any order (§6.7.2p2): an integer type, or a floating type of `fragFlt`. -/
def primTy (ks : List String) : Option CType :=
  match primKind ks with
  | some k => some (.int k)
  | none =>
    match primFloat ks with
    | some k => if fragFlt k then some (.float k) else none
    | none => none

/-- The type that declaration specifiers of the fragment give, and its
qualifiers (§6.7.3): an arithmetic type (`primSpecs`,
`primTy`, §6.7.2p2), the structure or union type that a tag in scope declares
(`suSpecs`, `st`, §6.7.2.3p4, p7), or the type a typedef name in scope
names (`tdSpecs`, `td`, §6.7.8p3), with its qualifiers and those of the
specifiers (§6.7.3p5; for an array type, they are those of its elements,
§6.7.3p9; a function type has no qualifiers, §6.7.3p9); or an enumerated type named by its tag (`enumSpecs`), which
is `int`, the type the implementation makes compatible with each
enumerated type (§6.7.2.2p4). That the tag is that of an enumeration in
scope (§6.7.2.3p2, p3) is the elaborator's to check: these semantics are
those of the programs it accepts. -/
def lbase (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual))
    (specs : List Ast.Spec) : Option (CType × Qual) :=
  match primSpecs specs with
  | some (ks, c) => (primTy ks).map fun t => (t, c)
  | none =>
    match suSpecs specs with
    | some (u, tag, c) =>
      match st tag with
      | some (k, core) => if k = (if u then .union else .struct) then some (.composite k core, c) else none
      | none => none
    | none =>
      match tdSpecs specs with
      | some (x, c) =>
        match td x with
        | some (t, c') => if c ≠ {} ∧ funTy t then none else some (t, c'.or c)
        | none => none
      | none =>
        match enumSpecs specs with
        | some (_, c) => some (.int .int, c)
        | none => none

/-- Whether the pointer declarators `ptrs` after specifiers that name the type
`t` make a `restrict`-qualified pointer to a function type, which none may be
(§6.7.3p2). The first of them does; the others make pointers to pointers. -/
def restrictFn (t : CType) : List (List String) → Bool
  | [] => false
  | q :: _ => funTy t && q.contains "restrict"

@[simp] theorem restrictFn_nil (t : CType) : restrictFn t [] = false := rfl

@[simp] theorem restrictFn_comp (k : CompositeKind) (tag : String) (ptrs : List (List String)) :
    restrictFn (.composite k tag) ptrs = false := by cases ptrs <;> rfl

/-- The type that declaration specifiers of the fragment give, followed
by the pointer declarators `ptrs`, which make no `restrict`-qualified pointer to a
function (`restrictFn`), and its qualifiers:
that of `lbase`; or `void`, qualified or not (§6.7.2p2, §6.7.3), where
there is a pointer declarator, which makes of it a pointer to `void`,
an object type (§6.2.5p19, p28, §6.7.6.1p1). `void` alone is not the
type of an object (§6.2.5p19). -/
def lbaseP (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual))
    (specs : List Ast.Spec) (ptrs : List (List String)) : Option (CType × Qual) :=
  match lbase st td specs with
  | some tc => if restrictFn tc.1 ptrs then none else some tc
  | none =>
    match primSpecs specs with
    | some (ks, c) => if ks = ["void"] ∧ ptrs ≠ [] then some (.void, c) else none
    | none => none

/-- The type a type name of the fragment names (§6.7.7p2): specifiers
that name a type (`lbaseP`) and an abstract declarator of pointer
declarators whose qualifiers are `const` or `restrict` (`ptrDecl`, §6.7.6.1p1). The
qualifiers of the type do not matter to a cast, which converts to the
unqualified version of the type (§6.5.4p5), so only the type is kept. -/
def ltyName (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual)) :
    Ast.TypeName → Option CType
  | .mk specs (.mk ptrs .none) =>
    match lbaseP st td specs ptrs with
    | some tc0 => if ptrs.all pquOk then some (ptrDecl tc0 ptrs).1 else none
    | none => none
  | _ => none

/-- The type a type name of the fragment names (`ltyName`), with its qualifiers
(§6.7.3), which matter to a generic association (§6.5.1.1p2). -/
def ltyNameQ (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual)) :
    Ast.TypeName → Option (CType × Qual)
  | .mk specs (.mk ptrs .none) =>
    match lbaseP st td specs ptrs with
    | some tc0 => if ptrs.all pquOk then some (ptrDecl tc0 ptrs) else none
    | none => none
  | _ => none

/-- Whether a type name is `void` (§6.7.2p2, §6.7.7). -/
def voidName : Ast.TypeName → Bool
  | .mk [.prim "void"] (.mk [] .none) => true
  | _ => false

/-- The left operand of a comma operator evaluated as a void expression
(§6.5.17p2): the operand of a cast to `void` (§6.5.4p2, §6.3.2.2p1),
which is evaluated for its side effects; or the operand itself. -/
def voidArg : Ast.Expr → Ast.Expr
  | .cast tn e => if voidName tn then e else .cast tn e
  | e => e

/-- The conversion of `v` to a pointer to objects of type `t`, of the
structure and union types `E`, by a cast (§6.5.4p5), in the memory `m`:
- a pointer to an object type is the same pointer, whose behaviour is
  undefined if it is not correctly aligned for `t` (§6.3.2.3p7, §6.2.8p1;
  the alignment the implementation defines, the psABI's);
- an integer gives the pointer the implementation defines (§6.3.2.3p5):
  the integer, taken modulo the address space (`unsigned long` has the
  width of a pointer), is the address, and the provenance is that of the
  object whose address was exposed by a conversion to an integer and
  whose bytes, or the byte past them, the address designates, if one is
  live, as in TS 6010 (`Mem.intToPtr`); the integer 0 gives the null
  pointer, so that a null pointer constant gives it too (§6.3.2.3p3). The
  pointer is not checked for alignment: §6.3.2.3p5 leaves the result to
  the implementation, which does not make it undefined. -/
def pconv (dm : DataModel) (E : TypeEnv) (t : CType) (m : Mem) (v : SV) : Except UB SV :=
  match v with
  | .ptr p =>
    match sizeAlign dm E t with
    | some (_, al) =>
      if p != .null ∧ al ≠ 0 ∧ p.addr % al ≠ 0 then throw .misaligned else pure (.ptr p)
    | none => pure (.ptr p)
  | v => pure (.ptr (m.intToPtr (dm.convert .ulong v.toInt).toNat))

/-- The conversion of the pointer `p` to the integer type `k` by a cast
(§6.5.4p5), in the memory `m`: the value and the memory after it.
- To `_Bool`: 0 for a null pointer, 1 otherwise (§6.3.1.2p1); the
  comparison of a pointer to an object whose lifetime has ended is
  undefined (§6.2.4p2).
- To another integer type: the integer the implementation defines
  (§6.3.2.3p6): the address of `p`; the behaviour is undefined if it is
  not in the range of `k` (§6.3.2.3p6). The conversion exposes the object
  `p` points to, as in TS 6010 (`Mem.ptrToInt`): converting the address
  back to a pointer gives a pointer to it (§6.3.2.3p5, `pconv`). -/
def pToInt (dm : DataModel) (k : IntKind) (m : Mem) (p : Pointer) : Except UB (SV × Mem) :=
  if k = .bool then (fun b => (.int (if b then 0 else 1), m)) <$> m.ptrEq p .null
  else
    let r := m.ptrToInt p
    if dm.inRange k r.2 then pure (.int r.2, r.1) else throw .ptrToIntRange

/-! ### Expressions -/

variable (dm : DataModel) (σ : PEnv)

/-- The value of an enumeration constant an identifier denotes
(§6.4.4.3p2), if it denotes one. -/
def enumOf : Option PDen → Option Int
  | some (.enumC v) => some v
  | _ => none

/-- The size (`al` false) or the alignment (`al` true) of a complete
object type `t`, with the structure and union types `E` (§6.5.3.4p2, p3,
§6.2.8p1), which the implementation defines (the psABI's: `sizeAlign`),
where `size_t` (`szKind`) represents it (§6.5.3.4p5); `none` for an
incomplete type, which `sizeof` and `_Alignof` do not take (§6.5.3.4p1). -/
def szVal (E : TypeEnv) (al : Bool) (t : CType) : Option Nat :=
  (sizeAlign dm E t).bind fun r =>
    let z : Nat := if al then r.2 else r.1
    if dm.inRange (szKind dm) (z : Int) then some z else none

/-- The type and the value of an integer constant expression of the
fragment (§6.6p6): integer constants, character constants and
enumeration constants (§6.4.4.1, §6.4.4.4, §6.4.4.3), and the operators
of the fragment on them (§6.6p3: not the comma operator, nor an
assignment, an increment or a call), with casts of them, and of floating
constants (`fltImm`, §6.3.1.4p1), to integer types;
`sizeof` of such an expression, whose type is an integer type, and
`sizeof` and `_Alignof` of a type name of the fragment without tags and
typedef names, values of type `size_t` (§6.5.3.4p2, p3, p5, §6.6p6: the
operand of `sizeof` is not evaluated); or `none`. The value is that of
the evaluation of the expression (§6.6p11), with the type the operators
give it (§6.3.1.1, §6.3.1.8). An expression whose evaluation is
undefined, as a division by zero or an overflow, has no value: it is
not a constant expression (§6.6p4). A cast may name an integer type by the
typedef names `td` (§6.7.8p3). `sz` gives the values of other
`sizeof` and `_Alignof` expressions (§6.6p6), and of the casts that are
no casts of integers, as `offsetof` expands to (§7.19p3), and `gen` those of the
generic selections (§6.5.1.1). The two operands of `&&`, `||` and
the three of `?:` must have values. -/
def iceValS (td : String → Option (CType × Qual)) (sz : Ast.Expr → Option Nat)
    (gen : Ast.Expr → Option (IntKind × Int)) : Ast.Expr → Option (IntKind × Int)
  | .const (.int v k) | .const (.char v k) => if dm.inRange k v then some (k, v) else none
  | .ident x =>
    if reserved x then none
    else match enumOf (σ.ids x) with
      | some v => if dm.inRange .int v then some (.int, v) else none
      | none => none
  | .paren e => iceValS td sz gen e
  | .unary op e =>
    match iceValS td sz gen e with
    | some (k, x) =>
      let k' := dm.promote k
      if op = "+" then some (k', dm.convert k' x)
      else if op = "-" then (dm.neg k' (dm.convert k' x)).toOption.map ((k', ·))
      else if op = "~" then some (k', dm.bnot k' (dm.convert k' x))
      else if op = "!" then some (.int, bit (x == 0))
      else none
    | none => none
  | .cast tn e =>
    match ltyName σ.stags td tn, iceValS td sz gen e, fltImm dm e with
    | some (.int k), some (_, x), _ => some (k, dm.convert k x)
    -- a floating constant that is the operand of a cast (§6.3.1.4p1)
    | some (.int k), none, some c =>
      match c.conv dm (.int k) with
      | some (.int _ x) => some (k, x)
      | _ => none
    | _, _, _ => (sz (.cast tn e)).map fun n : Nat => (szKind dm, (n : Int))
  | .binary op a b =>
    match iceValS td sz gen a, iceValS td sz gen b with
    | some (ka, x), some (kb, y) =>
      match op with
      | .land => some (.int, bit (x != 0 && y != 0))
      | .lor => some (.int, bit (x != 0 || y != 0))
      | op =>
        let k := dm.commonKind ka kb
        match arithOf op, cmpOf op with
        | some aop, _ =>
          if aop.isShift then
            (dm.arith aop (dm.promote ka) (dm.convert (dm.promote ka) x)
              (dm.convert (dm.promote kb) y)).toOption.map ((dm.promote ka, ·))
          else (dm.arith aop k (dm.convert k x) (dm.convert k y)).toOption.map ((k, ·))
        | none, some cop => some (.int, DataModel.cmp cop (dm.convert k x) (dm.convert k y))
        | none, none => none
    | _, _ => none
  | .cond c a b =>
    match iceValS td sz gen c, iceValS td sz gen a, iceValS td sz gen b with
    | some (_, x), some (ka, y), some (kb, z) =>
      let k := dm.commonKind ka kb
      some (k, dm.convert k (if x != 0 then y else z))
    | _, _, _ => none
  | .sizeofE e =>
    match iceValS td sz gen e with
    | some (k, _) => (szVal dm [] false (.int k)).map fun n : Nat => (szKind dm, (n : Int))
    | none => (sz (.sizeofE e)).map fun n : Nat => (szKind dm, (n : Int))
  | .sizeofT tn =>
    match ltyName (fun _ => none) (fun _ => none) tn with
    | some t => (szVal dm [] false t).map fun n : Nat => (szKind dm, (n : Int))
    | none => (sz (.sizeofT tn)).map fun n : Nat => (szKind dm, (n : Int))
  | .alignofT tn =>
    match ltyName (fun _ => none) (fun _ => none) tn with
    | some t => (szVal dm [] true t).map fun n : Nat => (szKind dm, (n : Int))
    | none => (sz (.alignofT tn)).map fun n : Nat => (szKind dm, (n : Int))
  | .generic c as => gen (.generic c as)
  | _ => none

/-- The integer constant expressions whose `sizeof` and `_Alignof` are of
types without tags and typedef names (`iceValS`, §6.6p6): the null pointer
constants (§6.3.2.3p3), `case` labels (§6.8.4.2p3) and array designators
(§6.7.9p6) of the fragment. -/
abbrev iceVal : Ast.Expr → Option (IntKind × Int) := iceValS dm σ (fun _ => none) (fun _ => none) fun _ => none

/-- The integer constant expressions do not depend on the objects in
scope, only on the enumeration constants and the tags. -/
theorem iceValS_congr {σ' : PEnv} (hid : ∀ x, enumOf (σ'.ids x) = enumOf (σ.ids x))
    (hst : σ'.stags = σ.stags) (td : String → Option (CType × Qual))
    (sz : Ast.Expr → Option Nat) (gen : Ast.Expr → Option (IntKind × Int)) (e : Ast.Expr) :
    iceValS dm σ' td sz gen e = iceValS dm σ td sz gen e := by
  induction e using iceValS.induct (dm := dm) (σ := σ) (td := td) (sz := sz) (gen := gen) <;>
    rw [iceValS, iceValS] <;> simp_all

theorem iceVal_congr {σ' : PEnv} (hid : ∀ x, enumOf (σ'.ids x) = enumOf (σ.ids x))
    (hst : σ'.stags = σ.stags) (e : Ast.Expr) : iceVal dm σ' e = iceVal dm σ e :=
  iceValS_congr dm σ hid hst _ _ _ e

/-- Specifiers that give an integer type give it whatever the tags in
scope (§6.7.2p2): only a structure or union specifier needs them. -/
theorem lbase_int {st st' : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec}
    {k : IntKind} {c : Qual} (h : lbase st td specs = some (.int k, c)) :
    lbase st' td specs = some (.int k, c) := by
  unfold lbase at h ⊢
  rcases hp : primSpecs specs with _ | ⟨ks, c'⟩ <;> simp only [hp] at h ⊢
  · rcases hs : suSpecs specs with _ | ⟨u, tag, c'⟩ <;> simp only [hs] at h ⊢
    · exact h
    rcases e : st tag with _ | ⟨k', core⟩ <;> rw [e] at h
    · cases h
    · simp only at h; split at h <;> simp at h
  · exact h

theorem ptrDecl_ne_int : ∀ (tc : CType × Qual) (q : List String) (qs : List (List String))
    (k : IntKind), (ptrDecl tc (q :: qs)).1 ≠ .int k
  | (t, c), q, [], k => by simp [ptrDecl]
  | (t, c), q, q' :: qs, k => by
    rw [ptrDecl]
    exact ptrDecl_ne_int _ q' qs k

/-- A type name that names an integer type names it whatever the tags in
scope (§6.7.7p2). -/
theorem ltyName_int {st st' : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {tn : Ast.TypeName}
    {k : IntKind} (h : ltyName st td tn = some (.int k)) : ltyName st' td tn = some (.int k) := by
  unfold ltyName at h ⊢
  split at h
  · rename_i specs ptrs
    split at h
    · rename_i tc0 hb
      split at h
      · rename_i hq
        simp only [Option.some.injEq] at h
        cases ptrs with
        | cons q qs => exact absurd h (ptrDecl_ne_int _ q qs k)
        | nil =>
          simp only [ptrDecl] at h
          obtain ⟨t0, c0⟩ := tc0
          simp only at h
          subst h
          unfold lbaseP at hb ⊢
          split at hb
          · rename_i tc hb2
            cases hb
            rw [lbase_int hb2]
            simp [ptrDecl, restrictFn]
          · split at hb
            · split at hb <;> simp_all
            · cases hb
      · cases h
    · cases h
  · cases h

/-- Specifiers that give a type without typedef names give it whatever
the typedef names in scope (§6.7.8p3). -/
theorem lbase_noTd {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {r : CType × Qual}
    (h : lbase st (fun _ => none) specs = some r) : lbase st td specs = some r := by
  unfold lbase at h ⊢
  rcases hp : primSpecs specs with _ | ⟨ks, c⟩ <;> simp only [hp] at h ⊢
  · rcases hs : suSpecs specs with _ | ⟨u, tag, c⟩ <;> simp only [hs] at h ⊢
    · rcases ht : tdSpecs specs with _ | ⟨y, c⟩ <;> simp only [ht] at h ⊢
      · exact h
      · simp at h
    · exact h
  · exact h

theorem lbaseP_noTd {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {ptrs : List (List String)}
    {r : CType × Qual} (h : lbaseP st (fun _ => none) specs ptrs = some r) :
    lbaseP st td specs ptrs = some r := by
  unfold lbaseP at h ⊢
  rcases hb : lbase st (fun _ => none) specs with _ | r'
  · rw [hb] at h
    have hp : primSpecs specs = none ∨ lbase st td specs = none := by
      unfold lbase at hb ⊢
      rcases hp : primSpecs specs with _ | ⟨ks, c⟩
      · exact .inl rfl
      · right; simp only [hp] at hb ⊢; exact hb
    rcases hp with hp | hp
    · simp [hp] at h
    · rw [hp]; exact h
  · rw [hb] at h; rw [lbase_noTd hb]; exact h

/-- A type name without typedef names names its type whatever the
typedef names in scope (§6.7.8p3). -/
theorem ltyName_noTd {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {tn : Ast.TypeName} {t : CType}
    (h : ltyName st (fun _ => none) tn = some t) : ltyName st td tn = some t := by
  unfold ltyName at h ⊢
  split at h
  · split at h
    · rename_i hb; rw [lbaseP_noTd hb]; exact h
    · cases h
  · cases h

/-- Specifiers that give a type without structure or union tags give it
whatever the tags in scope (§6.7.2.3p7). -/
theorem lbase_noSt {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {r : CType × Qual}
    (h : lbase (fun _ => none) td specs = some r) : lbase st td specs = some r := by
  unfold lbase at h ⊢
  rcases hp : primSpecs specs with _ | ⟨ks, c⟩ <;> simp only [hp] at h ⊢
  · rcases hs : suSpecs specs with _ | ⟨u, tag, c⟩ <;> simp only [hs] at h ⊢
    · exact h
    · simp at h
  · exact h

theorem lbaseP_noSt {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {ptrs : List (List String)}
    {r : CType × Qual} (h : lbaseP (fun _ => none) td specs ptrs = some r) :
    lbaseP st td specs ptrs = some r := by
  unfold lbaseP at h ⊢
  rcases hb : lbase (fun _ => none) td specs with _ | r'
  · rw [hb] at h
    rcases hp : primSpecs specs with _ | ⟨ks, c⟩
    · simp [hp] at h
    · have : lbase st td specs = none := by
        unfold lbase at hb ⊢; simp only [hp] at hb ⊢; exact hb
      rw [this]; rw [hp] at h; exact h
  · rw [hb] at h; rw [lbase_noSt hb]; exact h

/-- A type name without structure or union tags names its type whatever
the tags in scope (§6.7.2.3p7, §6.7.7p2). -/
theorem ltyName_noSt {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {tn : Ast.TypeName} {t : CType}
    (h : ltyName (fun _ => none) td tn = some t) : ltyName st td tn = some t := by
  unfold ltyName at h ⊢
  split at h
  · split at h
    · rename_i hb; rw [lbaseP_noSt hb]; exact h
    · cases h
  · cases h

theorem ltyName_int_iff (st st' : String → Option (CompositeKind × String))
    (td : String → Option (CType × Qual)) (tn : Ast.TypeName)
    (k : IntKind) : ltyName st td tn = some (.int k) ↔ ltyName st' td tn = some (.int k) :=
  ⟨ltyName_int, ltyName_int⟩

/-- The integer constant expressions do not depend on the objects in
scope, nor on the tags, only on the enumeration constants (§6.6p6): a
cast in one is to an integer type (`ltyName_int`). -/
theorem iceValS_congrE {σ' : PEnv} (td : String → Option (CType × Qual))
    (sz : Ast.Expr → Option Nat) (gen : Ast.Expr → Option (IntKind × Int)) (hid : ∀ x, enumOf (σ'.ids x) = enumOf (σ.ids x)) :
    ∀ (e : Ast.Expr), iceValS dm σ' td sz gen e = iceValS dm σ td sz gen e
  | .cast tn e => by
    rw [iceValS, iceValS, iceValS_congrE td sz gen hid e]
    rcases h : ltyName σ.stags td tn with _ | t
    · rcases h' : ltyName σ'.stags td tn with _ | t'
      · rfl
      · cases t' <;> try rfl
        rw [ltyName_int h'] at h; cases h
    · cases t
      case int k => rw [ltyName_int h]
      all_goals
        rcases h' : ltyName σ'.stags td tn with _ | t'
        · rfl
        · cases t' <;> try rfl
          rw [ltyName_int h'] at h; cases h
  | .const t => by cases t <;> simp only [iceValS]
  | .ident x => by rw [iceValS, iceValS, hid]
  | .paren e => by rw [iceValS, iceValS, iceValS_congrE td sz gen hid e]
  | .unary op e => by rw [iceValS, iceValS, iceValS_congrE td sz gen hid e]
  | .binary op a b => by rw [iceValS, iceValS, iceValS_congrE td sz gen hid a, iceValS_congrE td sz gen hid b]
  | .cond c a b => by
    rw [iceValS, iceValS, iceValS_congrE td sz gen hid c, iceValS_congrE td sz gen hid a, iceValS_congrE td sz gen hid b]
  | .sizeofE e => by rw [iceValS, iceValS, iceValS_congrE td sz gen hid e]
  | .sizeofT _ | .alignofT _ => by simp only [iceValS]
  | .string _ | .generic .. | .index .. | .call .. | .member .. | .postfix ..
  | .trailing .. | .compound .. | .prefix .. | .assign .. | .comma .. => by
    simp only [iceValS]

theorem iceVal_congrE {σ' : PEnv} (hid : ∀ x, enumOf (σ'.ids x) = enumOf (σ.ids x))
    (e : Ast.Expr) : iceVal dm σ' e = iceVal dm σ e := iceValS_congrE dm σ _ _ _ hid e

/-- Whether an expression is a null pointer constant (§6.3.2.3p3): an
integer constant expression with the value 0 (`iceVal`, §6.6p6). -/
def nullConst (e : Ast.Expr) : Bool :=
  match iceVal dm σ e with
  | some (_, 0) => true
  | _ => false

theorem nullConst_congr {σ' : PEnv} (hid : ∀ x, enumOf (σ'.ids x) = enumOf (σ.ids x))
    (hst : σ'.stags = σ.stags) (e : Ast.Expr) : nullConst dm σ' e = nullConst dm σ e := by
  simp only [nullConst, iceVal_congr dm σ hid hst]

/-- Whether a value of type `vt` may be assigned to an object of the
pointer type `t` (§6.5.16.1p1), `nz` saying whether the expression is a
null pointer constant: a pointer of type `t`, or to a type compatible with the one `t` points to
(§6.2.7p1, as `int (*)[3]` and `int (*)[]`); a pointer to a type and
`t` a pointer to a qualified version of it (§6.5.16.1p1, second bullet,
as `int *` to `const int *`); a pointer to an object type and `t` a
pointer to `void`, or a pointer to `void` and `t` a pointer to an object
type (§6.5.16.1p1, third bullet); in both cases `t` points to a type
with all the qualifiers of the type `vt` points to, `const` and
`volatile`; or a null pointer constant (§6.5.16.1p1, last but one
bullet, §6.3.2.3p3), an integer constant expression with the value 0, or
such an expression cast to `void *` where `nv` (`voidNull`), which may be
assigned to a pointer to a function too. -/
def ptrAsg (t vt : CType) (nz nv : Bool) : Bool :=
  vt == t || match vt with
    | .int _ => nz
    | .pointer r b =>
      match t with
      | .pointer q a =>
        nv || (compatible a b || (a == .void && !funTy b) || (b == .void && !funTy a)) &&
          (q.const || !r.const) && (q.volatile || !r.volatile)
      | _ => false
    | _ => false

/-- Whether an argument of the classification `c` may be passed to a
parameter of the type `t`, as by assignment (§6.5.2.2p7, §6.5.16.1p1),
`nz` and `nv` saying whether it is a null pointer constant, as for `ptrAsg`:
an integer to an
integer, a pointer to a pointer of its type or a null pointer constant
(`ptrAsg`), a structure or union to one of its type, whose value is a
copy (§6.5.2.2p4); an integer or a floating value to an integer or a
floating type; and a pointer to a `_Bool` (§6.5.16.1p1, the last bullet). -/
def argOk : Option Cl → Bool → Bool → CType → Bool
  | some c, _, _, .int k => match c.vt with
    | .int _ | .float _ => true
    | .pointer .. => k == .bool
    | _ => false
  | some c, _, _, .float _ => match c.vt with
    | .int _ | .float _ => true
    | _ => false
  | some c, nz, nv, t@(.pointer ..) => ptrAsg t c.vt nz nv
  | some c, _, _, t@(.composite ..) => c.vt == t
  | _, _, _, _ => false

/-- The type of a value of the type `t` after the default argument
promotions (§6.5.2.2p6): an integer after the integer promotions, a
`float` as a `double`, and any other value as it is. -/
def argPromote (dm : DataModel) : CType → CType
  | .int k => .int (dm.promote k)
  | .float .float => .float .double
  | t => t

/-- The type of an argument of the classification `c`, for no parameter of
the function, after the default argument promotions (`argPromote`,
§6.5.2.2p6). -/
def trailTy (dm : DataModel) (c : Option Cl) : CType := argPromote dm ((c.map Cl.vt).getD (.int .int))

/-- Whether an argument of the classification `c`, for no parameter of a
function that takes a variable number of arguments (§6.5.2.2p7), is of the
fragment: its value, promoted (`argPromote`), has an object type (`qrunTrail`). -/
def trailOk (dm : DataModel) (σ : PEnv) (c : Option Cl) : Bool :=
  match c with
  | some cl =>
    let t := trailTy dm c
    valTy cl.vt && objTy σ.tags t
  | none => false

theorem trailOk_congr {dm : DataModel} {σ σ' : PEnv} (ht : σ'.tags = σ.tags) :
    trailOk dm σ' = trailOk dm σ := by
  funext c
  simp only [trailOk, ht]

/-- Whether an expression is a cast (§6.5.4). Of the expressions of the
fragment only a cast, in parentheses or not, may be a null pointer
constant of a pointer type, `(void *)0` (§6.3.2.3p3, §6.5.1p5). -/
def castE : Ast.Expr → Bool
  | .cast .. => true
  | .paren e => castE e
  | _ => false

/-- Whether a type is a scalar type of the fragment, an integer, a
floating or a pointer type (§6.2.5p21): the type an operand of `!`, `&&` or `||` and
the first operand of `?:` must have (§6.5.3.3p1, §6.5.13p2, §6.5.14p2,
§6.5.15p2). -/
def testTy : CType → Bool
  | .int _ | .float _ | .pointer .. => true
  | _ => false

/-- The type of an operand that the first operand of `?:` compares with
0 (§6.5.15p4) is taken to have: an integer type itself, and a pointer
type `int`, the type of its comparison with 0 (§6.5.9p3, `qtest`). -/
def condTy : CType → CType
  | .pointer .. | .float _ => .int .int
  | t => t

/-- Whether an operand of pointer type of a conditional operator is a
null pointer constant of type `void *`: an integer constant expression
with the value 0 (`iceVal`, §6.6p6) cast to `void *` (§6.3.2.3p3), in
parentheses or not (§6.5.1p5). `some true` if it is; `some false` if it
is not, for an expression that is not a cast to `void *` (`castE`), nor
one of an integer constant expression of the fragment; and `none` for a
cast to `void *` of another expression, which the fragment takes beside
a pointer of another type only where it does not matter (`condPtr`). -/
def voidNull : Ast.Expr → Option Bool
  | .paren e => voidNull e
  | .cast tn e =>
    if ltyName σ.stags (fun _ => none) tn = some (.pointer {} .void) then
      match iceVal dm σ e with
      | some (_, x) => some (x == 0)
      | none => none
    else if (ltyName σ.stags (fun _ => none) tn).isSome then some false
    else none
  | _ => some false

/-- Whether an operand is a null pointer constant of type `void *` does
not depend on the objects in scope, only on the enumeration constants and
the tags (`iceVal_congr`). -/
theorem voidNull_congr {σ' : PEnv} (hid : ∀ x, enumOf (σ'.ids x) = enumOf (σ.ids x))
    (hst : σ'.stags = σ.stags) (e : Ast.Expr) : voidNull dm σ' e = voidNull dm σ e := by
  induction e using voidNull.induct (dm := dm) (σ := σ) <;>
    simp_all [voidNull, iceVal_congr dm σ hid hst]

/-- The type of a conditional operator whose second and third operands
are pointers, to `ta` with the qualifiers `qa` and to `tb` with the
qualifiers `qb` (§6.5.15p3, p6): a pointer to the type both point to; if
one operand is a null pointer constant of type `void *`, a pointer to
the type the other points to; otherwise, where one points to `void` and
the other to an object type, a pointer to `void`; each with the
qualifiers of both (§6.5.15p6). `na` and `nb` say whether the operands
are null pointer constants of type `void *` (`voidNull`); where that is
not known, the fragment takes them beside a pointer to another type
only if that one is such a constant. -/
def condPtr (qa : Quals) (ta : CType) (qb : Quals) (tb : CType) (na nb : Option Bool) :
    Option CType :=
  let q : Quals := { const := qa.const || qb.const, volatile := qa.volatile || qb.volatile }
  if ta = tb then some (.pointer q ta)
  else match na, nb with
    | some true, _ => some (.pointer q tb)
    | some false, some true => some (.pointer q ta)
    | some false, some false =>
      if ta = .void ∨ tb = .void then some (.pointer q .void) else none
    | _, _ => none

/-- The classification of a cast to the type name `tn` of an operand of
the classification `c` (§6.5.4p2, p3): of an integer or a pointer to an
object type to an integer type, or of a pointer to an object type or an
integer to a pointer to an object type, a value of that type; or of an
integer or a floating value to an integer or a floating type. -/
def castCl (tn : Ast.TypeName) (c : Option Cl) : Option Cl :=
  match ltyName σ.stags σ.tds tn, c with
  | some (.int k), some c =>
    match c.vt with
    | .int _ | .pointer .. | .float _ => some (.rv (.int k))
    | _ => none
  | some (.float k), some c =>
    match c.vt with
    | .int _ | .float _ => if fragFlt k then some (.rv (.float k)) else none
    | _ => none
  | some (.pointer q t), some c =>
    if objTy σ.tags (.pointer q t) then
      match c.vt with
      | .pointer .. | .int _ => some (.rv (.pointer q t))
      | _ => none
    else none
  | _, _ => none

/-- The function an identifier `f` that is not reserved denotes (§6.5.1p2),
where the callee of a call is one: its name, its return type and its
parameter types. Another callee is an expression whose value is a pointer
to a function (§6.5.2.2p1). -/
def fnId (f : Ast.Expr) : Option (String × CType × List CType) :=
  match (Ast.oldFn f).2 with
  | .ident x =>
    if reserved x then none
    else match σ.ids x with
      | some (.fn g r ps _) => some (g, r, ps)
      | _ => none
  | _ => none

/-- The classification `c` of the expression that denotes the called function, with the
type that a call gives it whose arguments have the types `as` after the default argument
promotions (§6.5.2.2p6): where it is a pointer to a function without a prototype, and
there are arguments, a pointer to a function with parameters of these types. The
behaviour is defined where the type of the definition is compatible with that type, and
undefined where the number of the arguments or the type of one is another
(§6.5.2.2p6, p9, `callVia`). (For a function whose definition has no prototype, §6.5.2.2p6
also allows an argument of the signed type for a parameter of the corresponding unsigned
one, or the other way round, if both have the value, and a pointer to a character type for
one to `void`, or the other way round; that gives no meaning to such a call here.) -/
def callTy (c : Option Cl) (as : Unit → List CType) : Option Cl :=
  match c.map Cl.vt with
  | some (.pointer pq (.function r [] true)) =>
    match as () with
    | [] => c
    | t :: ts => some (.rv (.pointer pq (.function r (t :: ts) false)))
  | _ => c

/-- The classification of a call of the function an identifier `f`
denotes (`fnId`), or of the function that the expression `f` of the
classification `c`, of a pointer-to-function type of the fragment, points
to (`objTy`; §6.5.2.2p1: the expression that denotes the called function
has the type pointer to function, a function designator converted so by
§6.3.2.1p4, an lvalue of that type converted to its value by
§6.3.2.1p2), whose arguments may be passed to the parameters of the
types `ps` when `q ps`, none for a pointer to a function without a prototype, which is called
without arguments then (`callTy`, §6.5.2.2p6): a value of its return type, for a function that returns a scalar or a structure or union (`valTy`)
(§6.5.2.2p1, p2, p5), whose parameters are of object types of the fragment
where it is called (a structure they point to may have been completed
since the function was declared, §6.7.2.3p4). -/
def callCl (f : Ast.Expr) (c : Option Cl) (q : List CType → Bool) : Option Cl :=
  match fnId σ f with
  | some (_, r, ps) =>
    if valTy r && objTy σ.tags r && ps.all (objTy σ.tags) && q ps then some (.rv r) else none
  | none =>
    match c.map Cl.vt with
    | some (.pointer pq (.function r ps v)) =>
      if objTy σ.tags (.pointer pq (.function r ps v)) && valTy r && objTy σ.tags r && q ps
      then some (.rv r) else none
    | _ => none

/-- The parameter types of the function that returns `void` an
identifier `f` denotes, with a prototype (§6.7.6.3p1, §6.5.2.2p5), where
they are object types of the fragment (as for `callCl`), or
that the expression `f` of the classification `c`, of a
pointer-to-function type of the fragment, points to (`objTy`,
§6.5.2.2p1), or `none`. -/
def vret (f : Ast.Expr) (c : Option Cl) : Option (List CType) :=
  match fnId σ f with
  | some (_, .void, ps) => if ps.all (objTy σ.tags) then some ps else none
  | some _ => none
  | none =>
    match c.map Cl.vt with
    | some (.pointer pq (.function .void ps v)) =>
      if objTy σ.tags (.pointer pq (.function .void ps v)) then some ps else none
    | _ => none

/-- Whether a call of the function an identifier `f` denotes, or an
expression `f` of a pointer-to-function type points to, is a call
of a function that returns `void` (`vret`), whose arguments may be
passed to its parameters when `q` says so (§6.5.2.2p1, p2): an
expression of type `void` (§6.5.2.2p5), which may only be evaluated as
a void expression (§6.3.2.2p1). -/
def vcallB (f : Ast.Expr) (c : Option Cl) (q : List CType → Bool) : Bool :=
  match vret σ f c with
  | some ps => q ps
  | none => false

/-! ### Bit-fields -/

/-- The bit-field `f` of the structure or union type `k tag` (§6.7.2.1p9)
where the type has it (§6.7.2.1p11: the psABI's layout, `PEnv.bits`): its
bits from bit `bit` of the member of the core type that holds its run,
at the offset `off` of the structure; or `none` where `f` is a member of
the core type, or no one bit-field has that
name, held by a member of the elaborator's (`Elab.isRunMember`), nor one
that is declared `volatile` (`bfOfV`). A bit-field of the layout lies inside a unit of its declared type,
whose width it does not exceed (§6.7.2.1p4), and at an offset that
`ptrdiff_t` represents (`PEnv.defCore` keeps the size of a structure so). -/
def bfOf (k : CompositeKind) (tag f : String) : Option BitF :=
  match memberOffset? σ.tags k tag f, (σ.cq k tag f).volatile with
  | some _, _ | _, true => none
  | none, false =>
    match ((σ.bits.lookup (k, tag)).getD []).filter (·.name == f) with
    | [b] =>
      match memberOffset? σ.tags k tag b.run with
      | some (o, _) =>
        if Elab.isRunMember b.run && decide (0 < b.width) &&
            decide (b.width ≤ dm.width b.kind) &&
            decide (b.bit % 8 + b.width ≤ dm.width .ullong) &&
            decide (((b.bit / 8 + bfCount b.bit b.width : Nat) : Int) ≤ dm.maxValue (pdKind dm))
        then some ⟨o, b.bit, b.width, b.kind⟩ else none
      | none => none
    | _ => none

/-- The identifier of the implementation's own object (`Elab.scratchVar`),
which no program can write (§6.4.2.1): an `unsigned long long` with
static storage duration where it is in scope. -/
def scratchId : String := ".scratch"

/-- The implementation's own object, if it is in scope: where the
elaborator keeps the value that an assignment stores in a bit-field. -/
def scratchPtr : Option Pointer :=
  match σ.ids scratchId with
  | some (.obj (.int .ullong) ⟨false, false⟩ p) => some p
  | _ => none

/-- The implementation's object of the name `x` for the address of an lvalue, a
pointer to `void`, if it is in scope. No program can write its name (§6.4.2.1), so
none designates it. -/
def placeAt (x : String) : Option Pointer :=
  match σ.ids x with
  | some (.obj (.pointer ⟨false, false, false⟩ .void) ⟨false, false⟩ p) => some p
  | _ => none

/-- The implementation's object for the address of an lvalue that an assignment
must not evaluate twice (`Ast.valueDecls`), if it is in scope. -/
def placePtr : Option Pointer := placeAt σ Elab.placeName

/-- The implementation's object for a value of type `long double`
(`Ast.valueDecls`), if it is in scope. No program can write its name
(§6.4.2.1), so none designates it. -/
def widePtr : Option Pointer :=
  match σ.ids Elab.wideName with
  | some (.obj (.float .longDouble) ⟨false, false⟩ p) => some p
  | _ => none

/-- Where the implementation keeps a value of the floating type `k` of an
assignment: in the object of `scratchPtr` as an integer, where it fits, and
otherwise in that of `widePtr`. -/
def stashPtr (k : FloatKind) : Option Pointer :=
  if k = .longDouble then widePtr σ else scratchPtr σ

/-- The type of an assignment to the bit-field `b` (§6.5.16p3, §6.3.1.1p2),
if there is one, whose right operand is classified `c`: an integer
(§6.5.16.1p1), where the implementation's object is in scope. -/
def bfAsg (b : Option BitF) (c : Option Cl) : Option IntKind :=
  match b, c.map Cl.vt with
  | some b, some (.int _) =>
    if (scratchPtr σ).isSome then some (bfKind dm b.kind b.width) else none
  | _, _ => none

/-- The function a function designator of the fragment designates
(§6.3.2.1p4): an identifier that denotes a function (§6.5.1p2), in
parentheses or not (§6.5.1p5); its name, its return type and its
parameter types. -/
def fnDes : Ast.Expr → Option (String × CType × List CType)
  | .ident x =>
    if reserved x then none
    else match σ.ids x with
      | some (.fn g r ps _) => some (g, r, ps)
      | _ => none
  | .paren e => fnDes e
  | _ => none

/-- An expression `*E`, in parentheses or not (§6.5.1p5). Where `qty` gives
it a value, not an lvalue, `E` points to a function and `*E` is a function
designator (§6.5.3.2p4). Or a generic selection, which is a function designator
if the expression that it selects is one (§6.5.1.1p4). -/
def derefE : Ast.Expr → Bool
  | .unary "*" _ => true
  | .paren e => derefE e
  | .generic .. => true
  | _ => false

/-- Which function a designator designates depends only on the
identifiers in scope. -/
theorem fnDes_congr {σ' : PEnv} (h : ∀ x, σ'.ids x = σ.ids x) : fnDes σ' = fnDes σ := by
  funext e
  induction e using fnDes.induct (σ := σ) <;> simp_all [fnDes]

/-- The pointer to the function `g` in the memory `m`: to the first
allocation of the function (§6.2.4p2: a function exists throughout the
execution; `AllocKind.function`), at its base, from the allocation of
index `i` on. -/
def fnAtFrom (g : String) : List Allocation → Nat → Option Pointer
  | [], _ => none
  | a :: as, i => if a.kind = .function g then some ⟨.alloc i, a.base⟩ else fnAtFrom g as (i + 1)

/-- The pointer to the function `g` in the memory `m` (§6.3.2.1p4): to
its allocation (`fnAtFrom`). -/
def fnAt (m : Mem) (g : String) : Option Pointer := fnAtFrom g m.allocs 0

/-- A member of a structure or union (§6.5.2.3), in parentheses or not. -/
def bfExpr : Ast.Expr → Bool
  | .member .. => true
  | .paren e => bfExpr e
  | _ => false

/-- The type of an expression of the classification `c`, as the operand
of `sizeof` has it: not converted (§6.5.3.4p2, §6.3.2.1p2–p4). -/
def Cl.ty : Cl → CType
  | .lv t _ => t
  | .rv t => t

/-- The classification of `sizeof` or `_Alignof` of the type `t`
(§6.5.3.4p2, p3, p5): a value of type `size_t`, where `t` is complete
and `size_t` represents the value (`szVal`). -/
def szCl (E : TypeEnv) (al : Bool) (t : CType) : Option Cl :=
  (szVal dm E al t).map fun _ => .rv (.int (szKind dm))

/-- The value of `sizeof` or `_Alignof` of the type `t`, as `szCl` takes
it (§6.5.3.4p2, p3). -/
def szNum (E : TypeEnv) (al : Bool) (t : CType) : Int := ((szVal dm E al t).getD 0 : Nat)

theorem szCl_some {E : TypeEnv} {al : Bool} {t : CType} {c : Cl} (h : szCl dm E al t = some c) :
    c = .rv (.int (szKind dm)) ∧ ∃ z, szVal dm E al t = some z ∧ szNum dm E al t = z := by
  unfold szCl at h
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨rfl, z, hz, by simp [szNum, hz]⟩

/-- The bytes the lvalue conversion of `v`, of classification `c`, reads
(§6.3.2.1p2): those of the object, but for an array (§6.3.2.1p3). -/
def rdOf (c : Option Cl) (v : SV) : List Span :=
  match c with
  | some (.lv (.array ..) _) => []
  | some (.lv t _) => [⟨v.toPtr, szOf dm σ.tags t, none⟩]
  | _ => []

/-- The value of an operation as a value of the fragment. -/
def FVal.sv : FVal → SV
  | .int x => .int x
  | .flt k b => .flt k b

/-- An operation in the memory `m`, with the storage `st` (`fpRun`): a
value, and the memory with the dead objects of the storage. Undefined
where the operation has no value (§6.3.1.4p1). -/
def runOp (dm : DataModel) (st : FpStore) (o : FOp) (m : Mem) : Except Err (SV × Mem) :=
  match fpRun dm st o m with
  | .ok (v, m') => .ok (v.sv, m')
  | .error .undef => .error (.ub .floatToInt)
  | .error .noRoom => .error .room

/-! ### Accesses to volatile objects

What an access to a volatile object is, is implementation-defined
(§6.7.3p7). Of the objects of the fragment, those of integer type are
accessed so: the lvalue conversion of a volatile lvalue of integer type
(§6.3.2.1p2) is one access that reads all bytes of the object, and a store
to it one that writes them all. Nothing else is: not `&E`, not the
conversion of an array to a pointer (§6.3.2.1p3), not the operand of
`sizeof` (§6.5.3.4p2), and an assignment does not read the object back
(§6.5.16p3: its value is the value stored).

Each access is a side effect (§5.1.2.3p2) and observable behaviour
(§5.1.2.3p6). It is recorded where it happens, with its address, size and
value, in the memory (`Mem.events`, the last first), as the core semantics
does. Accesses to different volatile objects by operands that are
unsequenced (§6.5p3), as in `v + w`, happen in an order the standard leaves
unspecified; the semantics gives the order the implementation uses (from
left to right, but where the pointer operand comes first), which is one of
those the standard allows (§5.1.2.3p6 with §6.5p3).

The value of an object that is read is the one last stored: that it may
change in ways unknown to the implementation (§6.7.3p7) has no source here,
as the environment of the program is no part of the semantics. -/

/-- The integer type of the volatile object that an lvalue of the
classification `c` designates, if it does. -/
def vkind : Option Cl → Option IntKind
  | some (.lv (.int k) ⟨_, true⟩) => some k
  | _ => none

/-- The type of the volatile object that an lvalue of the classification `c`
designates, where its conversion accesses it (§5.1.2.3p2, §6.7.3p7): an integer or
a pointer type, or a floating type. -/
def vty : Option Cl → Option CType
  | some (.lv t ⟨_, true⟩) =>
    match t with
    | .int _ | .pointer .. | .float _ => some t
    | _ => none
  | _ => none

/-- The size of the volatile object of type `t` (§6.5.3.4p2), one of `vty`. -/
def vsize : CType → Nat
  | .int k => dm.sizeOf k
  | .float k => fltSize k
  | _ => dm.sizeofPointer

/-- The number with which the access to a volatile object of type `t`, one of `vty`, is
observed (§5.1.2.3p6): the value, the address that a pointer has, or the encoding of a
floating value (§6.2.6.1p1). -/
def vseen (t : CType) (v : SV) : Int :=
  match t with
  | .int _ => v.toInt
  | .float _ => v.toBits
  | _ => v.toPtr.addr

/-- The events of an access `ev` to a volatile object of type `t`, one of `vty`, at the address `a`,
that is observed with the number `x` (`vseen`), the last one first (`Interp.accessEvents`). A
`long double` is accessed in two halves of 64 bits, the low one first: what an access is, is
implementation-defined (§6.7.3p7). -/
def vevents (ev : Nat → Nat → Int → Event) (t : CType) (a : Nat) (x : Int) : List Event :=
  match t with
  | .float .longDouble =>
    Interp.accessEvents dm.sizeofPointer ev (a + 8) 8 (x / 2 ^ 64) ++ Interp.accessEvents dm.sizeofPointer ev a 8 (x % 2 ^ 64)
  | t => Interp.accessEvents dm.sizeofPointer ev a (vsize dm t) x

/-- The memory `m` with the events `es` of an access to a volatile object, the last one first
(`Interp.accessEvents`), after those before it (§5.1.2.3p6). -/
def emitEv (m : Mem) (es : List Event) : Mem := { m with events := es ++ m.events }

/-- The memory after the lvalue conversion of `v`, of the classification
`c`, gave `w`: a volatile object was read (§5.1.2.3p2, §6.7.3p7). -/
def vrdMem (c : Option Cl) (v w : SV) (m : Mem) : Mem :=
  match vty c with
  | some t => emitEv m (vevents dm .vread t v.toPtr.addr (vseen t w))
  | none => m

/-- The bytes that the lvalue conversion of `v`, of the classification
`c`, accesses as a side effect (§5.1.2.3p2: "accessing a volatile object"
is one): those of a volatile object. As a side effect on a scalar object
it is undefined where it is unsequenced with another one on the object, or
with a value computation that uses its value (§6.5p2). So `v + v` is
undefined for a volatile `v`. It is not among the pending modifications:
it is the value computation of the operand, after which an assignment
stores (§6.5.16p3), so `v = v + 1` is defined. -/
def vrdOf (c : Option Cl) (v : SV) : List Span :=
  match vty c with
  | some t => [⟨v.toPtr, vsize dm t, none⟩]
  | none => []

/-- The memory after the implementation puts together the value `w` of a volatile `long double`, of the
classification `c`, from the halves that it read: an operation of its own, which computes nothing, with the
storage `st` (`FOp.ldc`). -/
def vjoin (st : FpStore) (c : Option Cl) (w : SV) (m : Mem) : Except Err Mem :=
  match vty c with
  | some (.float .longDouble) => (runOp dm st (.ldc w.toBits) m).map (·.2)
  | _ => pure m

/-- Lvalue conversion of a result of the classification `c`, with the
read it makes, and the access to a volatile object. -/
def qconv (c : Option Cl) (r : SV × Mem × BFoot) : Except Err (SV × Mem × BFoot) := do
  let (v, m, f) := r
  let w ← lift (lconv dm σ m c v)
  let m1 ← vjoin dm σ.fst c w (vrdMem dm c v w m)
  pure (w, m1, { f with rd := rdOf dm σ c v ++ f.rd, wr := vrdOf dm c v ++ f.wr })

/-- An evaluation by `r` whose value is used as a number (`SV.num`), or is a
pointer. -/
def qnum (r : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (v, m1, f) ← r m
  let w ← lift v.num
  pure (w, m1, f)

/-- An evaluation by `r` whose value is converted to the integer type `k`: a
character type keeps the byte that the value may carry (§6.2.6.1p4), any other
takes the number. -/
def qnumFor (k : IntKind) (r : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  if k.isChar then r else qnum r

/-- Lvalue conversion of an operand that is used as a number, or that is a
pointer (`qconv`, `SV.num`). -/
def qconvN (c : Option Cl) (r : SV × Mem × BFoot) : Except Err (SV × Mem × BFoot) := do
  let (v, m, f) ← qconv dm σ c r
  let w ← lift v.num
  pure (w, m, f)

theorem vkind_none {t : CType} {c : Qual} (h : c.volatile = false) : vkind (some (.lv t c)) = none := by
  obtain ⟨a, b⟩ := c
  cases (show b = false from h)
  unfold vkind
  split
  · rename_i heq; cases heq
  · rfl

@[simp] theorem vkind_noneC : vkind none = none := rfl
@[simp] theorem vkind_int {k : IntKind} {a : Bool} : vkind (some (.lv (.int k) ⟨a, true⟩)) = some k := rfl
@[simp] theorem vkind_ptr {q : Quals} {t : CType} {c : Qual} : vkind (some (.lv (.pointer q t) c)) = none := rfl
@[simp] theorem vkind_arr {t : CType} {n : Nat} {c : Qual} : vkind (some (.lv (.array t n) c)) = none := rfl
@[simp] theorem vkind_agg {k : CompositeKind} {tag : String} {c : Qual} :
    vkind (some (.lv (.composite k tag) c)) = none := rfl
@[simp] theorem vkind_flt {k : FloatKind} {c : Qual} : vkind (some (.lv (.float k) c)) = none := rfl
@[simp] theorem vkind_nv {t : CType} {a : Bool} : vkind (some (.lv t ⟨a, false⟩)) = none := vkind_none rfl
@[simp] theorem vkind_rv {t : CType} : vkind (some (.rv t)) = none := rfl

theorem vkind_some {c : Option Cl} {k : IntKind} (h : vkind c = some k) :
    ∃ b, c = some (.lv (.int k) ⟨b, true⟩) := by
  unfold vkind at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

theorem vty_none {t : CType} {c : Qual} (h : c.volatile = false) : vty (some (.lv t c)) = none := by
  obtain ⟨a, b⟩ := c
  cases (show b = false from h)
  rfl

@[simp] theorem vty_noneC : vty none = none := rfl
@[simp] theorem vty_int {k : IntKind} {a : Bool} : vty (some (.lv (.int k) ⟨a, true⟩)) = some (.int k) := rfl
@[simp] theorem vty_ptr {q : Quals} {t : CType} {a : Bool} :
    vty (some (.lv (.pointer q t) ⟨a, true⟩)) = some (.pointer q t) := rfl
@[simp] theorem vty_arr {t : CType} {n : Nat} {c : Qual} : vty (some (.lv (.array t n) c)) = none := by
  obtain ⟨a, b⟩ := c; cases b <;> rfl
@[simp] theorem vty_agg {k : CompositeKind} {tag : String} {c : Qual} :
    vty (some (.lv (.composite k tag) c)) = none := by
  obtain ⟨a, b⟩ := c; cases b <;> rfl
@[simp] theorem vty_f {k : FloatKind} {a : Bool} : vty (some (.lv (.float k) ⟨a, true⟩)) = some (.float k) := rfl
@[simp] theorem vty_nv {t : CType} {a : Bool} : vty (some (.lv t ⟨a, false⟩)) = none := rfl
@[simp] theorem vty_rv {t : CType} : vty (some (.rv t)) = none := rfl

/-- An lvalue that is not volatile, and a value, are converted without an
access to a volatile object. -/
theorem qconv_none {c : Option Cl} (h : vty c = none) (r : SV × Mem × BFoot) :
    qconv dm σ c r = (do
      let w ← lift (lconv dm σ r.2.1 c r.1)
      pure (w, r.2.1, { r.2.2 with rd := rdOf dm σ c r.1 ++ r.2.2.rd })) := by
  simp only [qconv, vjoin, vrdMem, vrdOf, h, List.nil_append]
  rfl

/-- A read of the volatile object of type `k` at `p` in the memory `m`
(§6.3.2.1p2, §6.7.3p7): the value, and the memory with the access. The access
is observed with a number, so there must be one. The object may be a register of a device (`readVol`). -/
def vget (k : IntKind) (m : Mem) (p : Pointer) : Except UB (SV × Mem) := do
  let v ← readVol dm σ m k p
  let _ ← v.num
  pure (v, emitEv m (Interp.accessEvents dm.sizeofPointer .vread p.addr (dm.sizeOf k) v.toInt))

/-- The memory after the value `v` of the type `k` is stored in the volatile object at `p`
(§6.5.16.1p2), which lies in memory or is a register of a device (`devAt`). A store in a register
changes no object; its address has to be aligned for the type (§6.3.2.3p7). -/
def writeVol (m : Mem) (k : IntKind) (p : Pointer) (v : SV) : Except UB Mem :=
  if devAt dm σ p (dm.sizeOf k) then (if p.addr % dm.sizeOf k ≠ 0 then throw .misaligned else pure m)
  else writeSV dm m k p v

/-- A store of the value `x` of the type `k` in the volatile object at `p`
(§6.5.16.1p2, §6.7.3p7), one access: the memory after it. -/
def vput (k : IntKind) (m : Mem) (p : Pointer) (v : SV) : Except UB Mem := do
  let m' ← writeVol dm σ m k p v
  pure (emitEv m' (Interp.accessEvents dm.sizeofPointer .vwrite p.addr (dm.sizeOf k) v.toInt))

/-- The store of a simple assignment to the volatile object of type `k` at
`p` (§6.5.16.1p2): the value `v` converted to `k`, in one access; the value
of the expression is the value stored, which is not read back
(§6.5.16p3). -/
def vasgn (k : IntKind) (m : Mem) (p : Pointer) (v : SV) : Except UB (SV × Mem) := do
  let _ ← v.num
  let m' ← vput dm σ k m p (v.conv dm k)
  pure (v.conv dm k, m')

/-- As `vasgn`, for a volatile object of the type `t` that is a pointer type, `float` or
`double` (§6.5.16.1p2): the bytes of the pointer, or of the encoding, are stored in one
access, which is observed with the address or the encoding (`vseen`). The value of the
expression is the value stored. -/
def vasgnP (t : CType) (m : Mem) (p : Pointer) (v : SV) : Except UB (SV × Mem) := do
  let m' ← pstore dm σ m t p v
  pure ((match t with
    | .float _ => v
    | _ => .ptr v.toPtr), emitEv m' (Interp.accessEvents dm.sizeofPointer .vwrite p.addr (vsize dm t) (vseen t v)))

/-- The update of a compound assignment `E op= y` (`post` false), or of
`E++` (`post` true, `y` 1), of the volatile object of type `k` at `p`, `y`
of type `kr` (§6.5.16.2p3, §6.5.2.4p2, §6.5.3.1p2): the object is read in
one access, and then written in one. The value of `E++` is the number that
was read, without the byte (`SV.byte`): the implementation computes it from
the new value. -/
def vupd (k : IntKind) (aop : DataModel.ArithOp) (kr : IntKind) (post : Bool) (m : Mem) (p : Pointer)
    (y : SV) : Except UB (SV × Mem) := do
  let (old, m1) ← vget dm σ k m p
  let res ← arithE dm aop k kr old.toInt y.toInt
  let new := dm.convert k res
  let m2 ← vput dm σ k m1 p (.int new)
  pure (.int (if post then old.toInt else new), m2)

/-- The integer kind of the value of an expression of the
classification `c`, or `int`. -/
def kindOfCl (c : Option Cl) : IntKind :=
  match c.map Cl.vt with
  | some (.int k) => k
  | _ => .int

/-! ### How the accesses of operands combine -/

/-- An evaluation by `r`, then a step `g` on its value that touches no
object (a conversion, an operator of one operand, the address of a
member), which may depend on the memory `r` leaves. -/
def qmap (r : Mem → Except Err (SV × Mem × BFoot)) (g : Mem → SV → Except UB SV) :
    Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (v, m1, f) ← r m
  let w ← lift (g m1 v)
  pure (w, m1, f)

/-- The value that `va_start` gives its first operand (§7.16.1.4p3): a
pointer to the first of the arguments of the call of the function that are
for none of its parameters, as a pointer to `unsigned long long`, the type
`va_list` of `<stdarg.h>`. It is read from the parameter of the
implementation, the object at `p`, that holds it (`Elab.argsName`). -/
def vaStartRun (p : Pointer) : Mem → Except Err (SV × Mem × BFoot) :=
  qmap (fun m => qconv dm σ (some (.lv argsTy {})) (.ptr p, m, {}))
    fun m1 v => pconv dm σ.tags (.int .ullong) m1 v

/-- An evaluation by `r`, then a step `g` on its value that touches no
bytes but may change the memory otherwise (a conversion of a pointer to
an integer, which exposes the object, `pToInt`). -/
def qmapM (r : Mem → Except Err (SV × Mem × BFoot)) (g : Mem → SV → Except UB (SV × Mem)) :
    Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (v, m1, f) ← r m
  let (w, m2) ← lift (g m1 v)
  pure (w, m2, f)

/-- Two unsequenced operands (§6.5p3), evaluated from left to right, then
the operator `g` on their values. Their accesses must not clash (§6.5p2). -/
def qbin (r1 r2 : Mem → Except Err (SV × Mem × BFoot)) (g : Mem → SV → SV → Except UB SV) :
    Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (v1, m1, f1) ← r1 m
  let (v2, m2, f2) ← r2 m1
  if f1.clash f2 then throw .unseq
  let w ← lift (g m2 v1 v2)
  pure (w, m2, f1.union f2)

/-- An evaluation by `r` after one with the accesses `f` and a sequence
point (§5.1.2.3p3). -/
def qseq (f : BFoot) (r : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (v, m1, f1) ← r m
  pure (v, m1, f.seq f1)

/-- An evaluation by `r` and the sequence point after a full expression
(§6.8p4, §5.1.2.3p3). -/
def settled (r : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (v, m1, f) ← r m
  pure (v, m1, f.settle)

/-- An update of the object of type `t` an lvalue designates: the lvalue
by `r1` and the right operand by `r2`, unsequenced (§6.5.16p3), then the
update `g`, given the memory after both, which it changes, and in which a
compound assignment (`cmp`) reads the object: a function that the right
operand calls does not run between the read and the store (§6.5.16.2p3).
- The value computations of the operands must not clash (§6.5p2).
- The store is sequenced after their value computations (§6.5.16p3),
  not after their side effects: it must not touch the bytes of a
  modification they leave pending.
- The read of a compound assignment is the value computation of its
  left operand (§6.5.16.2p3), unsequenced with the right operand: that
  must not modify the object, but in a function that it calls, whose
  accesses are not among those of the operand (§6.5.2.2p10). -/
def qstore (t : CType) (cmp : Bool) (r1 r2 : Mem → Except Err (SV × Mem × BFoot))
    (g : Mem → Pointer → SV → Except UB (SV × Mem)) :
    Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (p, m1, fl) ← r1 m
  let (v, m2, fr) ← r2 m1
  let sp : Span := ⟨p.toPtr, szOf dm σ.tags t, none⟩
  if fl.clash fr || meets [sp] (fl.pend ++ fr.pend) || (cmp && meets [sp] fr.wr) then throw .unseq
  let (w, m3) ← lift (g m2 p.toPtr v)
  pure (w, m3, ⟨(if cmp then [sp] else []) ++ fl.rd ++ fr.rd, sp :: (fl.wr ++ fr.wr),
    sp :: (fl.pend ++ fr.pend)⟩)

/-- A compound assignment `E op= y` (`post` false), or `E++` (`post`
true, `y` 1), on the object of type `t` at `p`, in the memory `m` after
the right operand (§6.5.16.2p3, §6.5.2.4p2, §6.5.3.1p2): the integer
update of `update`, or the pointer one of `pupdate`. The object is read
and stored in `m`, so that the operation is a single evaluation with
respect to a function that the right operand calls (§6.5.16.2p3): the call
comes before it, as the store needs its value. -/
def qupd (t : CType) (aop : DataModel.ArithOp) (kr : IntKind) (post : Bool)
    (m : Mem) (p : Pointer) (y : SV) : Except UB (SV × Mem) :=
  match t with
  | .int k => do
    let old ← readSV dm m k p
    let _ ← old.num
    let res ← arithE dm aop k kr old.toInt y.toInt
    let new := dm.convert k res
    let m' ← writeInt dm m k p new
    pure (if post then old else .int new, m')
  | .pointer q t' => do
    let old ← readPtr dm m p
    let new ← m.move (8 * dm.sizeofPointer) old (if aop = .sub then -y.toInt else y.toInt) (szOf dm σ.tags t')
    let m' ← pstore dm σ m (.pointer q t') p (.ptr new)
    pure (.ptr (if post then old else new), m')
  | _ => pure (.int 0, m)

/-- The update of a compound assignment `E += y` or `E -= y` (`post` false), or of `E++` or `E--`
(`post` true, `y` 1), of the volatile object of type `q t *` at `p` (§6.5.16.2p3, §6.5.6p8,
§6.5.2.4p2, §6.5.3.1p2), as `vupd`: the pointer is read in one access, moved by `y` elements, and
stored in one. -/
def vupdP (q : Quals) (t : CType) (aop : DataModel.ArithOp) (post : Bool) (m : Mem) (p : Pointer) (y : SV) :
    Except UB (SV × Mem) := do
  let old ← readPtr dm m p
  let m1 := emitEv m (Interp.accessEvents dm.sizeofPointer .vread p.addr dm.sizeofPointer old.addr)
  let new ← m1.move (8 * dm.sizeofPointer) old (if aop = .sub then -y.toInt else y.toInt) (szOf dm σ.tags t)
  let (_, m2) ← vasgnP dm σ (.pointer q t) m1 p (.ptr new)
  pure (.ptr (if post then old else new), m2)

/-- The update of the volatile object of the integer or pointer type `t` at `p`. -/
def vupdT (t : CType) (aop : DataModel.ArithOp) (kr : IntKind) (post : Bool) (m : Mem) (p : Pointer) (y : SV) :
    Except UB (SV × Mem) :=
  match t with
  | .int k => vupd dm σ k aop kr post m p y
  | .pointer q t' => vupdP dm σ q t' aop post m p y
  | _ => pure (.int 0, m)

/-- The memory after the implementation keeps the integer `x` in its own
object at `stash`, an `unsigned long long` (`Elab.scratchVar`), if it does. -/
def keepInt (stash : Option Pointer) (m : Mem) (x : Int) : Except Err Mem :=
  match stash with
  | some ps => lift (writeInt dm m .ullong ps (dm.convert .ullong x))
  | none => .ok m

/-- A compound assignment `E1 op= E2` (or `++` and `--`, with `E2` 1) to a
volatile object of the integer or pointer type `t` (§6.5.16.2p3, §6.5.2.4p2, §6.5.3.1p2), `E1` by
`r1`, which gives the object, and `E2`, of type `kr`, by `r2`:
- `E2` is evaluated first (the operands are unsequenced, §6.5.16p3), so that
  a function it calls does not run between the read and the store
  (§6.5.16.2p3). The implementation may keep its value (`keepInt`).
- Then `E1` is evaluated, once, and gives the object, at `p`; it is read
  once and written once (`vupdT`).
- The accesses of `E1`, the read of the object among them, must not clash
  with those of `E2` (§6.5p2), nor the store touch a modification that is
  pending (`qstore`, §6.5.16p3). -/
def qvupd (stash : Option Pointer) (t : CType) (aop : DataModel.ArithOp) (kr : IntKind) (post : Bool)
    (r1 r2 : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (y, m1, fr) ← r2 m
  let m2 ← keepInt dm stash m1 y.toInt
  let (p, m3, fl) ← r1 m2
  qstore dm σ t true (fun m => pure (p, m, fl)) (fun m => pure (y, m, fr))
    (fun m p y => vupdT dm σ t aop kr post m p y) m3

/-- Whether an expression of the classification `c`, whose evaluation has
an access to a volatile object if `b`, has one with its lvalue conversion
(§5.1.2.3p2); `none` for one of a floating or a structure or union type. -/
def volConv : Option Bool → Option Cl → Option Bool
  | some b, some c =>
    match c.vt with
    | .int _ | .pointer .. => some (b || (vty (some c)).isSome)
    | _ => none
  | _, _ => none

/-- As `volConv`, for the first operand of `E->f` (`arrow`), which is converted; that of
`E.f` is not (§6.3.2.1p2). -/
def volBase (arrow : Bool) (b : Option Bool) (c : Option Cl) : Option Bool :=
  if arrow then volConv b c else b

/-- Whether one of two operands has a volatile access. -/
def volOr : Option Bool → Option Bool → Option Bool
  | some a, some b => some (a || b)
  | _, _ => none

/-- Whether an expression of the classification `c` has an integer type. -/
def intCl (c : Option Cl) : Bool :=
  match c.map Cl.vt with
  | some (.int _) => true
  | _ => false

/-- Whether an expression of the classification `c` has a pointer type,
converted from an array or not (§6.3.2.1p3). -/
def ptrCl (c : Option Cl) : Bool :=
  match c.map Cl.vt with
  | some (.pointer ..) => true
  | _ => false

/-! ### Operations on floating types (§6.3.1.4, §6.3.1.5, §6.5.5, §6.5.6) -/

/-- A value of the arithmetic type `t`. -/
def SV.cst (t : CType) (v : SV) : CstV :=
  match t with
  | .float k => .flt k v.toBits
  | .int k => .int k v.toInt
  | _ => .int .int v.toInt

/-- An evaluation by `r` of an operand of the type `vt`, then its
conversion to the arithmetic type `t` where one of the two is a floating
type and they differ (`convOp`, §6.3.1.4, §6.3.1.5); otherwise the value
as it is. -/
def fpConv (dm : DataModel) (st : FpStore) (t vt : CType) (r : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (v, m1, f) ← r m
  match convOp t (v.cst vt) with
  | some o =>
    let (w, m2) ← runOp dm st o m1
    pure (w, m2, f)
  | none => pure (v, m1, f)

/-- An operator on two operands of floating type, or on one and an
integer, by `r1` and `r2` of the types `t1` and `t2` (§6.5.5, §6.5.6,
§6.5.8, §6.5.9): the operands are unsequenced (§6.5p3), so their accesses
must not clash (§6.5p2); each is converted to the type `k`, the common
real type (§6.3.1.8p1), and `op` is the operation on their encodings.
`st` is the storage of the operation, `s1` and `s2` that of the
conversions. -/
def fpBin (dm : DataModel) (st s1 s2 : FpStore) (k : FloatKind) (op : Nat → Nat → FOp) (t1 t2 : CType)
    (r1 r2 : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (v1, m1, f1) ← fpConv dm s1 (.float k) t1 r1 m
  let (v2, m2, f2) ← fpConv dm s2 (.float k) t2 r2 m1
  if f1.clash f2 then throw .unseq
  let (w, m3) ← runOp dm st (op v1.toBits v2.toBits) m2
  pure (w, m3, f1.union f2)

/-- An evaluation by `r` of an operand of the floating type `k`, then the
operation `op` on its encoding. -/
def fpUn (dm : DataModel) (st : FpStore) (op : Nat → FOp) (r : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (v, m1, f) ← r m
  let (w, m2) ← runOp dm st (op v.toBits) m1
  pure (w, m2, f)

/-- Whether `t` is a floating type (§6.2.5p10). -/
def fltTyp : CType → Bool
  | .float _ => true
  | _ => false

/-- The common real type of two arithmetic types, one of them a floating
type (§6.3.1.8p1). -/
def fcomTy : CType → CType → FloatKind
  | .float a, .float b => fcommon a b
  | .float a, _ | _, .float a => a
  | _, _ => .double

/-- The storage of an operation that is computed at translation (`fcVal`),
where `st` is that of the operations when the program runs: none; but where
its value is a `long double`, that of the constant (`FOp.ldc`). -/
def cstStore (dm : DataModel) (st : FpStore) : FpStore := fun o m =>
  match o.val dm with
  | some (.flt .longDouble b) => st (.ldc b) m
  | _ => some []

/-- The identifiers in scope for an expression `e` whose value is
converted: an operation on a value that is computed at translation
(`fcVal`, §6.6p2, p8) uses the storage of a constant at most (`cstStore`). -/
def PEnv.fpAt (dm : DataModel) (σ : PEnv) (e : Ast.Expr) : PEnv :=
  { σ with fst := if (fcVal dm e).isSome then cstStore dm σ.fst else σ.fst }

/-- Whether a value of type `vt` converted to the type `t` is converted
between two arithmetic types, one of them a floating type (§6.3.1.4,
§6.3.1.5). -/
def fltConv : CType → CType → Bool
  | .float _, .float _ | .float _, .int _ | .int _, .float _ => true
  | _, _ => false

/-- Whether a value of the type `vt` converted to the type `t` as if by assignment is a pointer converted to `_Bool`
(§6.5.16.1p1, the last bullet, §6.3.1.2p1). -/
def toBool : CType → CType → Bool
  | .int k, .pointer .. => k == .bool
  | _, _ => false

/-- The floating type of an expression of the classification `c`, if it
has one. -/
def fltOf (c : Option Cl) : Option FloatKind :=
  match c.map Cl.vt with
  | some (.float k) => some k
  | _ => none

/-- The value `v` of an argument, converted as if by assignment to the
type `t` of its parameter (§6.5.2.2p7, §6.5.16.1p2, §6.3.1.3): an integer
to the kind of an integer parameter; a pointer stays as it is, and a
null pointer constant becomes the null pointer (§6.3.2.3p3). -/
def argConv (t : CType) (v : SV) : SV :=
  match t with
  | .int k => v.conv dm k
  | .pointer .. => .ptr v.toPtr
  | _ => v

/-- The value `w` of an argument of the type `vt`, converted to the type `t` of its parameter (`argConv`).
With `o` the function is called without a prototype: where one type is signed and the other the corresponding
unsigned one (`Elab.oldSign`), a value that one of them does not have makes the call undefined (§6.5.2.2p6). -/
def argVal (o : Bool) (t vt : CType) (w : SV) : Except UB SV :=
  if o && Elab.oldSign t vt && !Elab.oldBoth dm t vt w.toInt then .error .callMismatch else .ok (argConv dm t w)

/-- An argument by `r1`, then the others by `R`: they are unsequenced
(§6.5.2.2p10), so their accesses must not clash (§6.5p2). -/
def qargsCons (r1 : Mem → Except Err (SV × Mem × BFoot))
    (R : Mem → Except Err (List SV × Mem × BFoot)) (m : Mem) :
    Except Err (List SV × Mem × BFoot) := do
  let (v, m1, f1) ← r1 m
  let (vs, m2, f2) ← R m1
  if f1.clash f2 then throw .unseq
  pure (v :: vs, m2, f1.union f2)

/-- The object of type `t` that is element `i` of the array of `unsigned
long long` at `p` where the implementation keeps the arguments of a call
that are for no parameter (§7.16p3, `Ast.argsDecl`): its address. -/
def slotRun (t : CType) (p : Pointer) (i : Nat) (m : Mem) : Except Err (SV × Mem × BFoot) := do
  let q ← lift (padd dm σ m (.int .ullong) p i)
  let q ← lift (pconv dm σ.tags t m q)
  pure (q, m, {})

/-- An argument of a call that is for no parameter (§6.5.2.2p7), by `r1`,
which evaluates it and stores its value where the implementation keeps it,
and then the ones after it, by `R`: the memory after them, and their
accesses. The evaluations of the arguments are unsequenced (§6.5.2.2p10), so
their accesses must not clash (§6.5p2). -/
def qtrailCons (r1 : Mem → Except Err (Mem × BFoot)) (R : Mem → Except Err (Mem × BFoot)) (m : Mem) :
    Except Err (Mem × BFoot) := do
  let (m1, f1) ← r1 m
  let (m2, f2) ← R m1
  if f1.clash f2 then throw .unseq
  pure (m2, f1.union f2)

/-- A call whose value is used: its arguments by `R`, then, after the
sequence point before the call (§6.5.2.2p10), the function as `call`
says. Using the value of a call of a function that reached the `}` that
ends it, which has none, is undefined (§6.9.1p12). -/
def qcall (R : Mem → Except Err (List SV × Mem × BFoot))
    (call : List SV → Mem → Except Err (Option SV × Mem)) (m : Mem) : Except Err (SV × Mem × BFoot) := do
  let (vs, m1, fp) ← R m
  let (v, m2) ← call vs m1
  match v with
  | some v => pure (v, m2, fp.settle)
  | none => throw (.ub .missingReturn)

/-- A call evaluated as a void expression (§6.8.3p2, §6.3.2.2p1,
§6.5.17p2): its arguments by `R`, then, after the sequence point before
the call (§6.5.2.2p10), the function as `call` says. The value is
discarded, so a call without one is defined: of a function that returns
`void` (§6.5.2.2p5) or that reaches the `}` that ends it, whose value is
not used (§6.9.1p12). The value here stands for nothing. -/
def qcallD (R : Mem → Except Err (List SV × Mem × BFoot))
    (call : List SV → Mem → Except Err (Option SV × Mem)) (m : Mem) : Except Err (SV × Mem × BFoot) := do
  let (vs, m1, fp) ← R m
  let (v, m2) ← call vs m1
  pure (v.getD (.int 0), m2, fp.settle)

/-- The function a pointer `p` points to in the memory `m` (§6.5.2.2p1,
§6.3.2.1p4): the function `g` whose allocation `p` designates, at its
base (`AllocKind.function`; §6.2.4p2: a function exists throughout the
execution), or `none` where `p` points to no function. -/
def fnOfPtr (m : Mem) (p : Pointer) : Option String :=
  match p.prov with
  | .alloc id =>
    match m.allocs[id]? with
    | some a =>
      match a.kind with
      | .function g => if a.base = p.addr then some g else none
      | .object => none
    | none => none
  | .empty => none

/-- Whether the function `g` may be called through an expression of the type
of a function that returns `r` and has parameters of the types `ps`: the type
of its definition (`PEnv.sigs`, §6.9.1p2) is compatible with that type
(§6.5.2.2p9, `callable`). -/
def sigFits (σ : PEnv) (g : String) (r : CType) (ps : List CType) : Bool :=
  (σ.sigs g).any fun s => callable (.function s.1 s.2 false) (.function r ps false)

/-- A call through a pointer to a function of the return type `r` and
the parameter types `ps`: the first value is the pointer, the others the
arguments. The function it points to (`fnOfPtr`) is called as `call`
says (§6.5.2.2p1, p5) where its type, that of its definition (`sigs`,
§6.9.1p2), is compatible with the type the pointer points to (`callable`);
where it is not, the behaviour is undefined (§6.5.2.2p9), and so where the
pointer points to no function (§6.5.2.2p1, §6.3.2.3p8). -/
def callVia (r : CType) (ps : List CType) : List SV → Mem → Except Err (Option SV × Mem)
  | fv :: vs, m =>
    match fnOfPtr m fv.toPtr with
    | some g => if sigFits σ g r ps then σ.call g vs m else throw (.ub .callMismatch)
    | none => throw (.ub .notAFunction)
  | [], _ => throw (.ub .notAFunction)

/-- The function designator that `*` gives of the pointer `v` to a
function (§6.5.3.2p4), converted to the pointer to the function
(§6.3.2.1p4), in the memory `m`: `v` itself. Where `v` points to no
function, as a null pointer, the behaviour is undefined (§6.5.3.2p4). -/
def derefFn (m : Mem) (v : SV) : Except UB SV :=
  if (fnOfPtr m v.toPtr).isSome then pure v else throw .notAFunction

/-- Whether an expression of the classification `c` has a
pointer-to-function type (§6.2.5p20), so that `*` of it is a function
designator (§6.5.3.2p4). -/
def fnPtrCl (c : Option Cl) : Bool :=
  match c.map Cl.vt with
  | some (.pointer _ t) => funTy t
  | _ => false

/-- A call of the function an identifier `f` denotes (`fnId`), whose
arguments for the parameters of the types `ps` are evaluated by `R ps`, as
`qcall` says, or, as a void expression (`d`), as `qcallD` says. A call
through an expression `f` of the classification `c`, of a
pointer-to-function type, whose value `F` gives (§6.3.2.1p2, p4): that
value and the arguments, unsequenced (§6.5.2.2p10, `qargsCons`), then the
function the pointer points to (`callVia`). -/
def callRun (f : Ast.Expr) (c : Option Cl) (F : Mem → Except Err (SV × Mem × BFoot))
    (R : List CType → Mem → Except Err (List SV × Mem × BFoot)) (d : Bool)
    (m : Mem) : Except Err (SV × Mem × BFoot) :=
  match fnId σ f with
  | some (g, _, ps) => if d then qcallD (R ps) (σ.call g) m else qcall (R ps) (σ.call g) m
  | none =>
    match c.map Cl.vt with
    | some (.pointer _ (.function r ps _)) =>
      if d then qcallD (qargsCons F (R ps)) (callVia σ r ps) m
      else qcall (qargsCons F (R ps)) (callVia σ r ps) m
    | _ => pure (.int 0, m, {})

/-- An operand by `r`, of the classification `c`, converted as if by
assignment to the type `t` (§6.5.16.1p2), where it is a pointer of
another type than the pointer type `t`: as a cast converts it (`pconv`,
§6.3.2.3p1, p7). A pointer to an object type converted to a pointer to
`void` and back is the same pointer (§6.3.2.3p1); a pointer to `void`
converted to a pointer to an object type for which it is not correctly
aligned is undefined (§6.3.2.3p7). An operand of an arithmetic type, where
it or `t` is a floating type, is converted as `fpConv` says (§6.3.1.4,
§6.3.1.5). A pointer converted to `_Bool`, the only integer type that one is converted to so (`toBool`), is 0 if it is a null pointer, else 1
(`pToInt`, §6.3.1.2p1). An integer converted to a type that is no character type is a
number (`qnumFor`). -/
def ptrConvRun (t : CType) (c : Option Cl) (r : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) :=
  match t, c.map Cl.vt with
  | .pointer q a, some (.pointer r' b) =>
    if CType.pointer r' b = .pointer q a then r else qmap r fun m v => pconv dm σ.tags a m v
  | .float k, some vt => if fltConv (.float k) vt then fpConv dm σ.fst (.float k) vt (qnum r) else r
  | .int k, some (.float k') => fpConv dm σ.fst (.int k) (.float k') (qnum r)
  | .int k, some (.pointer ..) => qmapM r fun m1 v => pToInt dm k m1 v.toPtr
  | .int k, _ => qnumFor k r
  | _, _ => r

/-- An operand by `r`, of the classification `c`, that `!`, `&&`, `||`
or the first operand of `?:` compares with 0 (§6.5.3.3p5, §6.5.13p3,
§6.5.14p3, §6.5.15p4): an integer itself, and a pointer the integer 1
if it compares unequal to a null pointer, 0 if it compares equal
(§6.5.9p6, §6.3.2.3p3), which `Mem.ptrEq` says, with the undefined
cases it has; a value of a floating type the integer 1 if it compares
unequal to 0, as a NaN does, and 0 if it is a zero (§6.5.9p3, §F.9.3). -/
def qtest (dm : DataModel) (st : FpStore) (c : Option Cl) (r : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) :=
  match c.map Cl.vt with
  | some (.pointer ..) => qmap r fun m v => do
    let b ← m.ptrEq v.toPtr .null
    pure (.int (bit !b))
  | some (.float k) => fpUn dm st (.test k) r
  | _ => r

/-- An operand of a conditional operator by `r`, of the classification
`c`, converted to the pointer or floating type `t` of the result (§6.5.15p5, p6): a
null pointer constant the null pointer (§6.3.2.3p3), and a pointer as
assignment converts it (`ptrConvRun`; §6.5.15p6 gives the result the
type `t`). -/
def condArm (t : CType) (c : Option Cl) (r : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) :=
  match t, c.map Cl.vt with
  | .pointer .., some (.int _) => qmap r fun _ v => .ok (.ptr v.toPtr)
  | _, _ => ptrConvRun dm σ t c r

/-- The structure or union type `T` of the expression `((T *)0)`, in which
the expansion of `offsetof` designates a member (`offLv`, §7.19p3): of an
integer constant 0 cast to a pointer to it, in parentheses or not. -/
def offBase : Ast.Expr → Option (CompositeKind × String)
  | .paren e => offBase e
  | .cast tn (.const (.int v _)) =>
    match ltyName σ.stags σ.tds tn with
    | some (.pointer _ (.composite k tag)) => if v = 0 then some (k, tag) else none
    | _ => none
  | _ => none

/-- The type of the member `f` of the structure or union type of the kind `k` and the
core tag `tag`, and its offset (§6.5.2.3p3, §6.7.2.1p15, p16): of an ordinary member
(`PEnv.member?`), or of the flexible array member (`PEnv.flexOf?`, §6.7.2.1p18), an
array of unknown size. -/
def offMem (k : CompositeKind) (tag f : String) : Option (CType × Nat) :=
  match σ.member? k tag f with
  | some (o, t, _) => some (t, o)
  | none =>
    match σ.flexOf? k tag f with
    | some (o, t, _) => if dm.inRange (pdKind dm) (o : Int) then some (.array t 0, o) else none
    | none => none

/-- The type of the subobject that the member designator of an `offsetof`
designates (§7.19p3), and its offset in bytes from the beginning of the
structure or union: the operand of `&` in its expansion, a member of
`((T *)0)` (`offBase`), a member of such a subobject, at its offset in it
(`offMem`, §6.5.2.3p3), or an element of such an
array, designated by an integer constant expression (§6.5.2.1p2). A
bit-field has no offset (§7.19p3), nor has an element the array does not
have: `&(t.member-designator)` is to be an address constant (§7.19p3,
§6.6p9). No object is accessed: only the types matter. -/
def offLv : Ast.Expr → Option (CType × Nat)
  | .paren e => offLv e
  | .member e true f =>
    match offBase σ e with
    | some (k, tag) => offMem dm σ k tag f
    | none => none
  | .member e false f =>
    match offLv e with
    | some (.composite k tag, o) => (offMem dm σ k tag f).map fun r => (r.1, o + r.2)
    | _ => none
  | .index a i =>
    match offLv a, iceVal dm σ i with
    | some (.array t n, o), some (_, x) =>
      match sizeAlign dm σ.tags t with
      | some (s, _) => if 0 ≤ x ∧ x < n then some (t, o + x.toNat * s) else none
      | none => none
    | _, _ => none
  | _ => none

/-- The offset that the address `&((T *)0)->m` is, in an address space of
pointers of `dm` (`offLv`, §7.19p3), where `size_t` represents it. -/
def offAddr : Ast.Expr → Option Nat
  | .paren e => offAddr e
  | .unary "&" e =>
    match offLv dm σ e with
    | some (_, o) =>
      if o < 2 ^ (8 * dm.sizeofPointer) ∧ dm.inRange (szKind dm) (o : Int) then some o else none
    | none => none
  | _ => none

/-- The value of the cast `(tn)e` where it is an `offsetof` as `<stddef.h>`
expands it (§7.19p3): the offset, of the type `size_t`, that the member
designator gives (`offAddr`). The operand of `&` designates no object, so the
rules for the pointers to one (§6.5.6p8) do not give this value: §7.19p3 does. -/
def offCast (tn : Ast.TypeName) (e : Ast.Expr) : Option Nat :=
  if ltyName σ.stags σ.tds tn = some (.int (szKind dm)) then offAddr dm σ e else none

theorem offCast_some {tn : Ast.TypeName} {e : Ast.Expr} {o : Nat} (h : offCast dm σ tn e = some o) :
    ltyName σ.stags σ.tds tn = some (.int (szKind dm)) ∧ offAddr dm σ e = some o := by
  unfold offCast at h
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

/-- A cast to the type name `tn` of an operand of the classification `c`,
which `r` evaluates (§6.5.4p5): an integer converted as §6.3.1.3 says,
with the result the implementation defines where §6.3.1.3p3 leaves it to
it (`convert`), a pointer to an integer as `pToInt` says, to a
pointer as `pconv` says, and between arithmetic types, one of them a
floating type, as `fpConv` says (§6.3.1.4, §6.3.1.5). The pointer that
`offsetof` converts to `size_t` is not evaluated: the result is `off`
(`offCast`, §7.19p3). -/
def castRun (tn : Ast.TypeName) (off : Option Nat) (c : Option Cl) (r : Mem → Except Err (SV × Mem × BFoot))
    (m : Mem) : Except Err (SV × Mem × BFoot) :=
  match ltyName σ.stags σ.tds tn, c.map Cl.vt with
  | some (.int k), some (.pointer ..) =>
    match off with
    | some o => pure (.int (o : Int), m, {})
    | none => qmapM r (fun m1 v => pToInt dm k m1 v.toPtr) m
  | some (.float k), some vt => if fltConv (.float k) vt then fpConv dm σ.fst (.float k) vt (qnum r) m else r m
  | some (.int k), some (.float k') => fpConv dm σ.fst (.int k) (.float k') (qnum r) m
  | _, _ =>
    qmap (match ltyName σ.stags σ.tds tn with
      | some (.int k) => qnumFor k r
      | _ => qnum r) (fun m1 v =>
      match ltyName σ.stags σ.tds tn with
      | some (.int k) => pure (v.conv dm k)
      | some (.pointer _ t) => pconv dm σ.tags t m1 v
      | _ => pure v) m

/-- The bytes that hold the `w` bits from bit `bit` of the bytes from `q`,
the first `n` of them, once the bits `U` (at their place, shifted to the
left by `bit % 8`) are stored there (§6.7.2.1p11), one after the other,
each as an `unsigned char` (§6.2.6.1p4): a byte that holds bits of the
bit-field and other bits keeps the others (`bfByte`, §3.14p2). Each byte
is read after it is stored, as the value of the store (§6.5.16p3). -/
def bfStoreBytes (q : Pointer) (bit w U : Nat) (m : Mem) : Nat → Except UB Mem
  | 0 => pure m
  | n + 1 => do
    let m' ← bfStoreBytes q bit w U m n
    let p ← m'.ptrAdd q ((bit / 8 + n : Nat) : Int) 1
    let old ← if bfMask bit w n = 255 then pure 0 else readInt dm m' .uchar p
    let m'' ← writeInt dm m' .uchar p (bfByte bit w n U old.toNat)
    -- the value of the store, which the implementation reads
    let _ ← readInt dm m'' .uchar p
    pure m''

/-- The value a compound assignment `E op= y` to a bit-field stores
(§6.5.16.2p3: `E = E op (y)` with `E` evaluated once): the value of the
bit-field by `R1`, promoted to `ck` (§6.3.1.1p2), and the value of `y`,
which has been evaluated (`qbfUpdR`), by `R2`, of kind `kr`, unsequenced
(§6.5p2), converted by the usual
arithmetic conversions (§6.3.1.8), or each promoted for a shift
(§6.5.7p3), and the operation (`DataModel.arith`, undefined where
§6.5.5p5, §6.5.5p6 and §6.5.7p3, p4 say). The bit-field is converted
from it as by simple assignment (`qbfStore`). -/
def qbfUpd (aop : DataModel.ArithOp) (ck kr : IntKind)
    (R1 R2 : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  qbin (qmap R1 fun _ w => .ok (.int (dm.convert
      (if aop.isShift then dm.promote ck else dm.commonKind ck kr) w.toInt)))
    (qmap R2 fun _ w => .ok (.int (dm.convert
      (if aop.isShift then dm.promote kr else dm.commonKind ck kr) w.toInt)))
    fun _ v1 v2 => (dm.arith aop (if aop.isShift then dm.promote ck else dm.commonKind ck kr)
      v1.toInt v2.toInt).map .int

/-- A simple assignment to the bit-field `b` of the structure that the
lvalue `r1` evaluates to, of the value of the right operand `r2`
(§6.5.16.1p2): the operands are unsequenced, and their accesses must not
clash, nor the store overlap a modification they leave pending, as for
`qstore` (§6.5p2, §6.5.16p3). The value is converted to the declared
type of the bit-field (§6.3.1.3), and its bits (`bfBits`, §6.7.2.1p10)
are stored in the bytes that hold it, whose other bits keep their values
(`bfStoreBytes`); the value of the expression is that of the bit-field
after the assignment (§6.5.16p3), promoted (`bfKind`, §6.3.1.1p2). The
access touches the bits of the bit-field: another one in the same bytes, which
the elaborator reads and writes too, is another object (§6.5p2). The implementation keeps the converted value in its own object
at `ps` (`Elab.scratchVar`), an `unsigned long long`, while it stores the
bits, and reads it from there, as it reads each object it stores (the
value of an assignment): the object holds it after the assignment, and
the program cannot designate it, so no access to it is through the lvalue
or one that `r1` makes to find the structure (`Err.clobbered`). The
implementation evaluates `r1` once for each byte it stores, so the bit-field
may not be in the bytes that `r1` reads; an lvalue that reads objects is
evaluated once, and the object that keeps its address is all that `r1` reads
(`qbfPlaced`). -/
def qbfStore (b : BitF) (ps : Pointer) (r1 r2 : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (p, m1, fl) ← r1 m
  let (v, m2, fr) ← r2 m1
  let q : Pointer := { p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }
  let sp : Span := ⟨⟨q.prov, q.addr + b.bit / 8⟩, bfCount b.bit b.width, some (b.bit % 8, b.width)⟩
  if fl.clash fr || meets [sp] (fl.pend ++ fr.pend) then throw .unseq
  if q.prov = ps.prov then throw .clobbered
  if hits [sp] fl.rd || fl.rd.any (fun s => s.1.prov == ps.prov) then throw .clobbered
  let m3 ← lift (writeInt dm m2 .ullong ps (dm.convert .ullong (dm.convert b.kind v.toInt)))
  let x := dm.convert b.kind (← lift (readInt dm m3 .ullong ps))
  let U := bfBits b.width x * 2 ^ (b.bit % 8)
  let m4 ← lift (bfStoreBytes dm q b.bit b.width U.toNat m3 (bfCount b.bit b.width))
  pure (.int (bfValue dm b.kind b.width (bfBits b.width x)), m4,
    ⟨fl.rd ++ fr.rd, sp :: (fl.wr ++ fr.wr), sp :: (fl.pend ++ fr.pend)⟩)

/-- A simple assignment to the bit-field `b` of the structure that `r1`
gives, an object that the program names or a member of one (`bfBase`), of the
value of `r2`, with `r2` evaluated first (the operands are unsequenced,
§6.5.16p3): as `qbfStore`. -/
def qbfStoreR (b : BitF) (ps : Pointer) (r1 r2 : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (v, m1, fr) ← r2 m
  qbfStore dm b ps r1 (fun m => pure (v, m, fr)) m1

/-- The value of the right operand of an assignment, of kind `kr`, that
the implementation keeps in its object at `ps` (`Elab.assignOpEV`), with
the accesses `fr` of its evaluation: `y`, converted to `unsigned long long`
and back (§6.3.1.3). The implementation reads it from the object. The check that
the object still holds it never fails, as no program designates the object. -/
def qstashed (ps : Pointer) (kr : IntKind) (y : SV) (fr : BFoot) (m : Mem) :
    Except Err (SV × Mem × BFoot) := do
  let z ← lift (readInt dm m .ullong ps)
  if z = dm.convert .ullong y.toInt then pure (.int (dm.convert kr (dm.convert .ullong y.toInt)), m, fr)
  else throw .clobbered

/-- A compound assignment `E op= y` to the bit-field `b` of the structure
that `r1` gives (§6.5.16.2p3), with `y` evaluated first by `R2`, of kind
`kr`, and kept in the implementation's object at `ps` while `r1` gives
the structure and `R1` reads the bit-field (the operands are
unsequenced, §6.5.16p3, but a function that `y` calls must not run between
the read and the store, §6.5.16.2p3); then as `qbfStore` stores what
`qbfUpd` computes. -/
def qbfUpdR (b : BitF) (ps : Pointer) (aop : DataModel.ArithOp) (kr : IntKind)
    (r1 R1 R2 : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  fun m => do
  let (y, m1, fr) ← R2 m
  let m2 ← lift (writeInt dm m1 .ullong ps (dm.convert .ullong y.toInt))
  qbfStore dm b ps r1 (qbfUpd dm aop (bfKind dm b.kind b.width) kr R1 (qstashed dm ps kr y fr)) m2

/-- `E++` (`aop` the addition) or `E--` (the subtraction) on the
bit-field `b` of the structure that `r1` gives, whose value `R` reads
(§6.5.2.4p2): the value of the expression is the value of the bit-field,
promoted (§6.3.1.1p2); 1 is added to it or subtracted from it after the
usual arithmetic conversions (§6.3.1.8, §6.5.6p4; undefined where it
overflows, §6.5p5), and the result is converted to the declared type
and stored as by simple assignment (§6.3.1.3, §6.5.16.1p2, `qbfStore`),
a side effect of the expression. The implementation keeps the value read
in its own object at `ps`, an `unsigned long long`, computes the new
value from it for each byte it stores, and reads the value of the
expression from it (`Elab.bitAssign`): no access to that object is through
the lvalue, and none to it or the bit-field by `r1`, as for `qbfStore`. -/
def qbfPost (b : BitF) (ps : Pointer) (aop : DataModel.ArithOp)
    (r1 R : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  fun m => do
  let (p, m1, fl) ← r1 m
  let (x, m2, fx) ← R m1
  let q : Pointer := { p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }
  let sp : Span := ⟨⟨q.prov, q.addr + b.bit / 8⟩, bfCount b.bit b.width, some (b.bit % 8, b.width)⟩
  if q.prov = ps.prov || hits [sp] fl.rd || fl.rd.any (fun s => s.1.prov == ps.prov) then
    throw .clobbered
  let rk := bfKind dm b.kind b.width
  let ck := dm.commonKind rk .int
  let m3 ← lift (writeInt dm m2 .ullong ps (dm.convert .ullong x.toInt))
  let y ← lift (readInt dm m3 .ullong ps)
  let nv ← lift (dm.arith aop ck (dm.convert ck (dm.convert rk y)) (dm.convert ck 1))
  let U := bfBits b.width (dm.convert b.kind nv) * 2 ^ (b.bit % 8)
  let m4 ← lift (bfStoreBytes dm q b.bit b.width U.toNat m3 (bfCount b.bit b.width))
  pure (.int (dm.convert rk y), m4,
    ⟨fl.rd ++ fx.rd, sp :: (fl.wr ++ fx.wr), sp :: (fl.pend ++ fx.pend)⟩)

/-- What a read of the bit-field `b` of the structure at `p` touches: the
bytes that hold it (§3.14), and its bits there. -/
def bfSpan (b : BitF) (p : Pointer) : Span :=
  ⟨⟨p.prov, (p.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) + b.bit / 8⟩, bfCount b.bit b.width, some (b.bit % 8, b.width)⟩

/-- The value of the bit-field `b` of the structure that `r` gives
(§6.3.2.1p2, §6.3.1.1p2), with the accesses of `r` and that to the bytes that
hold the bit-field (`bfSpan`). -/
def qbfGet (b : BitF) (r : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  fun m => do
  let (p, m1, f) ← r m
  let x ← lift (bfRead dm m1 p.toPtr b)
  pure (.int x, m1, { f with rd := bfSpan dm b p.toPtr :: f.rd })

/-- The address `q` that the implementation keeps in its object at `pp`, read
there. The check that the object holds `q` never fails, as no program
designates the object. -/
def placed (pp q : Pointer) (m : Mem) : Except Err (SV × Mem × BFoot) := do
  let p ← lift (readPtr dm m pp)
  if p = q then pure (.ptr q, m, ⟨[⟨pp, dm.sizeofPointer, none⟩], [], []⟩) else throw .clobbered

/-- An assignment to the bit-field `b` of the structure that `r1` gives, once
its right operand is evaluated, with the accesses `fr`. The structure is
determined once (§6.5.16p3, §6.5.16.2p3): the implementation keeps the address
of the first byte that holds bit-fields there in its own object at `pp`
(`Elab.bitPlace`), and `K` reads and stores the bit-field through that. So
`r1` may read an object that the assignment changes, as `v[0].f` in
`v[v[0].f].f = 257`. The accesses of `r1` and those of the right operand must
not clash (§6.5p2), nor the store touch a modification that is pending, as for
`qstore`. -/
def qbfPlaced (b : BitF) (pp : Pointer) (r1 : Mem → Except Err (SV × Mem × BFoot)) (fr : BFoot)
    (K : (Mem → Except Err (SV × Mem × BFoot)) → Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (p, m1, fl) ← r1 m
  let q : Pointer := { p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }
  let sp : Span := ⟨⟨q.prov, q.addr + b.bit / 8⟩, bfCount b.bit b.width, some (b.bit % 8, b.width)⟩
  if fl.clash fr || meets [sp] (fl.pend ++ fr.pend) then throw .unseq
  let m2 ← lift (m1.storeBytes pp (Mem.encodePtr dm.sizeofPointer q) dm.sizeofPointer)
  -- the value of the store, which the implementation reads
  let _ ← placed dm pp q m2
  let (v, m3, _) ← K (placed dm pp q) m2
  pure (v, m3, ⟨fl.rd ++ fr.rd, sp :: (fl.wr ++ fr.wr), sp :: (fl.pend ++ fr.pend)⟩)

/-- A simple assignment to the bit-field `b` of the structure that `r1` gives
(§6.5.16.1p2) through the implementation's object at `pp` (`qbfPlaced`): the
value of `r2` is computed first and converted to the declared type of the
bit-field (§6.3.1.3), and kept in the object at `ps`; then as `qbfStore`. -/
def qbfStoreP (b : BitF) (ps pp : Pointer) (r1 r2 : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (v, m1, fr) ← r2 m
  let m2 ← lift (writeInt dm m1 .ullong ps (dm.convert .ullong (dm.convert b.kind v.toInt)))
  qbfPlaced dm b pp r1 fr (fun r => qbfStore dm { b with off := 0 } ps r (qstashed dm ps b.kind (.int (dm.convert b.kind v.toInt)) {})) m2

/-- A compound assignment `E op= y` to the bit-field `b` of the structure that
`r1` gives (§6.5.16.2p3) through the implementation's object at `pp`
(`qbfPlaced`): `y`, of kind `kr`, is evaluated first by `R2` and kept in the
object at `ps`; then as `qbfUpdR`. -/
def qbfUpdP (b : BitF) (ps pp : Pointer) (aop : DataModel.ArithOp) (kr : IntKind)
    (r1 R2 : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (y, m1, fr) ← R2 m
  let m2 ← lift (writeInt dm m1 .ullong ps (dm.convert .ullong y.toInt))
  qbfPlaced dm b pp r1 fr (fun r => qbfStore dm { b with off := 0 } ps r
    (qbfUpd dm aop (bfKind dm b.kind b.width) kr (qbfGet dm { b with off := 0 } r) (qstashed dm ps kr y fr))) m2

/-- As `qbfPlaced`, where the structure is determined before the right operand is
evaluated, by `R2` (`LvWay.before`): so what `r1` calls runs before its value is
kept in the implementation's object for it, as `keep` does, and `R2` leaves the
object at `pp` as it is (`calmE`), as `K` checks, which then stores the
bit-field. -/
def qbfPlacedL (b : BitF) (pp : Pointer) (keep : Mem → SV → Except UB Mem)
    (r1 R2 : Mem → Except Err (SV × Mem × BFoot))
    (K : SV → BFoot → (Mem → Except Err (SV × Mem × BFoot)) → Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (p, m1, fl) ← r1 m
  let q : Pointer := { p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }
  let sp : Span := ⟨⟨q.prov, q.addr + b.bit / 8⟩, bfCount b.bit b.width, some (b.bit % 8, b.width)⟩
  let m2 ← lift (m1.storeBytes pp (Mem.encodePtr dm.sizeofPointer q) dm.sizeofPointer)
  let _ ← placed dm pp q m2
  let (y, m3, fr) ← R2 m2
  if fl.clash fr || meets [sp] (fl.pend ++ fr.pend) then throw .unseq
  let m4 ← lift (keep m3 y)
  let (v, m5, _) ← K y fr (placed dm pp q) m4
  pure (v, m5, ⟨fl.rd ++ fr.rd, sp :: (fl.wr ++ fr.wr), sp :: (fl.pend ++ fr.pend)⟩)

/-- `qbfStoreP` with the structure determined first (`qbfPlacedL`). -/
def qbfStoreL (b : BitF) (ps pp : Pointer) (r1 r2 : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) :=
  qbfPlacedL dm b pp (fun m v => writeInt dm m .ullong ps (dm.convert .ullong (dm.convert b.kind v.toInt))) r1 r2 fun v _ r =>
    qbfStore dm { b with off := 0 } ps r (qstashed dm ps b.kind (.int (dm.convert b.kind v.toInt)) {})

/-- `qbfUpdP` with the structure determined first (`qbfPlacedL`). -/
def qbfUpdL (b : BitF) (ps pp : Pointer) (aop : DataModel.ArithOp) (kr : IntKind)
    (r1 R2 : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  qbfPlacedL dm b pp (fun m v => writeInt dm m .ullong ps (dm.convert .ullong v.toInt)) r1 R2 fun y fr r => qbfStore dm { b with off := 0 } ps r
    (qbfUpd dm aop (bfKind dm b.kind b.width) kr (qbfGet dm { b with off := 0 } r) (qstashed dm ps kr y fr))

/-- The value of the bit-field `b` of the structure that `r1` gives, an expression
with side effects (§6.3.2.1p2): it is evaluated once, and the implementation keeps
the address in its object at `pp` while it reads the bytes one after the other, as
`qbfPlaced`. The read may not touch a modification that `r1` leaves pending
(§6.5p2). -/
def qbfGetP (b : BitF) (pp : Pointer) (r1 : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (p, m1, fl) ← r1 m
  let q : Pointer := { p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }
  if meets [bfSpan dm b p.toPtr] fl.pend then throw .unseq
  let m2 ← lift (m1.storeBytes pp (Mem.encodePtr dm.sizeofPointer q) dm.sizeofPointer)
  let _ ← placed dm pp q m2
  let (v, m3, _) ← qbfGet dm { b with off := 0 } (placed dm pp q) m2
  pure (v, m3, { fl with rd := bfSpan dm b p.toPtr :: fl.rd })

/-- `E++` (`aop` the addition) or `E--` (the subtraction) on the bit-field `b`
of the structure that `r1` gives (§6.5.2.4p2) through the implementation's
object at `pp` (`qbfPlaced`), as `qbfPost`. -/
def qbfPostP (b : BitF) (ps pp : Pointer) (aop : DataModel.ArithOp)
    (r1 : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  qbfPlaced dm b pp r1 {} fun r => qbfPost dm { b with off := 0 } ps aop r (qbfGet dm { b with off := 0 } r)

end safecc.Front.Sem
