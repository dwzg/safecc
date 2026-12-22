-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.PAssign
import safecc.Front.Sem.Effect
import safecc.Front.Sem.BitField
import safecc.Front.Elab.Lit

/-!
# The surface semantics of pointers and arrays with side effects

The seventh fragment of the surface semantics, which contains the fifth
and the sixth (`safecc.Front.Sem.Ptr`, `safecc.Front.Sem.PAssign`): the
expressions of the fifth whose operands may be assignments, compound
assignments, increments and decrements of objects the lvalues of the
fragment designate, the operands of those themselves expressions of the
fragment.

The operands are evaluated from left to right, as in the fourth
fragment (`safecc.Front.Sem.Effect`), and the accesses that the standard
leaves unsequenced are undefined (§6.5p2). An object here is not named
by an identifier: it is the bytes an lvalue designates, and two lvalues
may designate overlapping bytes (a member of a union and another, an
element and the array). The evaluation records the bytes it reads and
modifies (`BFoot`), and two accesses conflict where their bytes overlap.
- The operands of the arithmetic operators, of the comparisons, of `[]`
  and of an assignment are unsequenced (§6.5p3, §6.5.2.1, §6.5.16p3):
  their evaluations must not clash (§6.5p2).
- The store of an assignment is sequenced after the value computations
  of its operands (§6.5.16p3), not after their side effects: it must not
  overlap a modification they leave pending. The value computation of
  the left operand of a compound assignment, which reads the object,
  must not overlap a modification of the right operand (§6.5.16.2p3).
- Unsequenced operands are evaluated one after the other, in an order
  the standard leaves unspecified (§6.5p3): from left to right, but for
  `n + p` and `n[p]`, with `p` the pointer, which start from the
  pointer, as the elaborator orders them.
- `&&`, `||`, `?:` and `,` have a sequence point after their first
  operand (§6.5.13p4, §6.5.14p4, §6.5.15p4, §6.5.17p2).
-/

namespace safecc.Front.Sem

open safecc.C

/-- The bytes an access touches: those of `n` bytes at a pointer. -/
abbrev Span := Pointer × Nat

/-- Whether two accesses touch a byte in common: in the same object, at
overlapping addresses. -/
def Span.overlaps (a b : Span) : Bool :=
  a.1.prov == b.1.prov && a.1.addr < b.1.addr + b.2 && b.1.addr < a.1.addr + a.2

/-- Whether an access of `xs` touches a byte an access of `ys` does. -/
def hits (xs ys : List Span) : Bool := xs.any fun a => ys.any a.overlaps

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
bytes the other reads or modifies. -/
def BFoot.clash (a b : BFoot) : Bool := hits a.wr b.rd || hits a.wr b.wr || hits b.wr a.rd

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

/-- The type specifiers of declaration specifiers of the fragment, type
specifiers and `const`, and whether `const` is among them (§6.7.3p5); or
`none` for another specifier. -/
def primSpecs : List Ast.Spec → Option (List String × Bool)
  | [] => some ([], false)
  | .prim k :: ss => (primSpecs ss).map fun r => (k :: r.1, r.2)
  | .qual "const" :: ss => (primSpecs ss).map fun r => (r.1, true)
  | _ => none

/-- Specifiers that are all `const` qualifiers (§6.7.3). -/
def constSpecs : List Ast.Spec → Bool
  | [] => true
  | .qual "const" :: ss => constSpecs ss
  | _ => false

/-- Declaration specifiers that name a structure or union type by its
tag (§6.7.2.1, §6.7.2.3p7): one `struct tag` or `union tag`, with
`const` qualifiers before or after it (§6.7.2p2, §6.7.3). Whether it is
a union, the tag, and whether the type is `const`-qualified. -/
def suSpecs : List Ast.Spec → Option (Bool × String × Bool)
  | [] => none
  | .suRef u tag :: ss => if constSpecs ss then some (u, tag, !ss.isEmpty) else none
  | .qual "const" :: ss => (suSpecs ss).map fun r => (r.1, r.2.1, true)
  | _ => none

/-- Declaration specifiers that name an enumerated type by its tag
(§6.7.2.2, §6.7.2.3p7): one `enum tag`, with `const` qualifiers before
or after it (§6.7.2p2, §6.7.3). The tag, and whether the type is
`const`-qualified. -/
def enumSpecs : List Ast.Spec → Option (String × Bool)
  | [] => none
  | .enumRef tag :: ss => if constSpecs ss then some (tag, !ss.isEmpty) else none
  | .qual "const" :: ss => (enumSpecs ss).map fun r => (r.1, true)
  | _ => none

/-- The type of the identifier that declaration specifiers of the
fragment and the pointer declarators `ptrs` declare, and whether it is
`const`-qualified (§6.7.2p2, §6.7.3, §6.7.6.1p1): the specifiers give
a type (`lbase`), `const` or not; each pointer declarator, from the
specifiers on, makes the type a pointer to it, qualified with its
qualifiers. -/
def ptrDecl : CType × Bool → List (List String) → CType × Bool
  | tc, [] => tc
  | (t, c), q :: qs => ptrDecl (.pointer { const := c } t, q.contains "const") qs

/-- Declaration specifiers that name a type by a typedef name (§6.7.8p3):
one typedef name, with `const` qualifiers before or after it (§6.7.2p2,
§6.7.3). The name, and whether `const` is among the specifiers. -/
def tdSpecs : List Ast.Spec → Option (String × Bool)
  | [] => none
  | .typedefName x :: ss => if constSpecs ss then some (x, !ss.isEmpty) else none
  | .qual "const" :: ss => (tdSpecs ss).map fun r => (r.1, true)
  | _ => none

/-- The type that declaration specifiers of the fragment give, and
whether it is `const`-qualified: an integer type (`primSpecs`,
§6.7.2p2), the structure or union type that a tag in scope declares
(`suSpecs`, `st`, §6.7.2.3p4, p7), or the type a typedef name in scope
names (`tdSpecs`, `td`, §6.7.8p3), `const`-qualified if it is or if the
specifiers have `const` (§6.7.3p5; for an array type, its elements are,
§6.7.3p9; a function type has no qualifiers, §6.7.3p9); or an enumerated type named by its tag (`enumSpecs`), which
is `int`, the type the implementation makes compatible with each
enumerated type (§6.7.2.2p4). That the tag is that of an enumeration in
scope (§6.7.2.3p2, p3) is the elaborator's to check: these semantics are
those of the programs it accepts. -/
def lbase (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Bool))
    (specs : List Ast.Spec) : Option (CType × Bool) :=
  match primSpecs specs with
  | some (ks, c) => (primKind ks).map fun k => (.int k, c)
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
        | some (t, c') => if c && funTy t then none else some (t, c' || c)
        | none => none
      | none =>
        match enumSpecs specs with
        | some (_, c) => some (.int .int, c)
        | none => none

/-- The spellings of the real floating types (§6.7.2p2, §6.2.5p10). -/
def floatSpellings : List (List String × FloatKind) :=
  [(["float"], .float), (["double"], .double), (["long", "double"], .longDouble)]

/-- The real floating type the type specifiers `ks` name, in any order
(§6.7.2p2). -/
def primFloat (ks : List String) : Option FloatKind :=
  (floatSpellings.find? fun w => ks.isPerm w.1).map (·.2)

/-- The type that the declaration specifiers of a member declaration of
the fragment give, and whether it is `const`-qualified: that of `lbase`,
or a real floating type (§6.7.2p2, §6.2.5p10), `const` or not (§6.7.3).
The fragment has no value of a floating type: such a member only gives
its structure or union its layout (§6.7.2.1p15–p17), and no expression
of the fragment designates it (`pty`, `objTy`). -/
def lmbase (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Bool))
    (specs : List Ast.Spec) : Option (CType × Bool) :=
  match lbase st td specs with
  | some tc => some tc
  | none =>
    match primSpecs specs with
    | some (ks, c) => (primFloat ks).map fun k => (.float k, c)
    | none => none

/-- The type that declaration specifiers of the fragment give, followed
by the pointer declarators `ptrs`, and whether it is `const`-qualified:
that of `lbase`; or `void`, `const` or not (§6.7.2p2, §6.7.3), where
there is a pointer declarator, which makes of it a pointer to `void`,
an object type (§6.2.5p19, p28, §6.7.6.1p1). `void` alone is not the
type of an object (§6.2.5p19). -/
def lbaseP (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Bool))
    (specs : List Ast.Spec) (ptrs : List (List String)) : Option (CType × Bool) :=
  match lbase st td specs with
  | some tc => some tc
  | none =>
    match primSpecs specs with
    | some (ks, c) => if ks = ["void"] ∧ ptrs ≠ [] then some (.void, c) else none
    | none => none

/-- The type a type name of the fragment names (§6.7.7p2): specifiers
that name a type (`lbaseP`) and an abstract declarator of pointer
declarators whose qualifiers are `const` (`ptrDecl`, §6.7.6.1p1). The
qualifiers of the type do not matter to a cast, which converts to the
unqualified version of the type (§6.5.4p5), so only the type is kept. -/
def ltyName (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Bool)) :
    Ast.TypeName → Option CType
  | .mk specs (.mk ptrs .none) =>
    match lbaseP st td specs ptrs with
    | some tc0 => if ptrs.all (·.all (· == "const")) then some (ptrDecl tc0 ptrs).1 else none
    | none => none
  | _ => none

/-- The type a type name of the fragment names, as `ltyName`, and
whether it is `const`-qualified (§6.7.3): the type of a compound literal
(§6.5.2.5p4). -/
def ltyNameQ (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Bool)) :
    Ast.TypeName → Option (CType × Bool)
  | .mk specs (.mk ptrs .none) =>
    match lbaseP st td specs ptrs with
    | some tc0 => if ptrs.all (·.all (· == "const")) then some (ptrDecl tc0 ptrs) else none
    | none => none
  | _ => none

theorem ltyNameQ_fst {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} (tn : Ast.TypeName) :
    (ltyNameQ st td tn).map (·.1) = ltyName st td tn := by
  unfold ltyNameQ ltyName
  split
  · split <;> (try split) <;> simp_all
  · rfl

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
assignment, an increment or a call), with casts of them to integer types;
`sizeof` of such an expression, whose type is an integer type, and
`sizeof` and `_Alignof` of a type name of the fragment without tags and
typedef names, values of type `size_t` (§6.5.3.4p2, p3, p5, §6.6p6: the
operand of `sizeof` is not evaluated); or `none`. The value is that of
the evaluation of the expression (§6.6p11), with the type the operators
give it (§6.3.1.1, §6.3.1.8). An expression whose evaluation is
undefined, as a division by zero or an overflow, has no value: it is
not a constant expression (§6.6p4). The two operands of `&&`, `||` and
the three of `?:` must have values. -/
def iceVal : Ast.Expr → Option (IntKind × Int)
  | .const (.int v k) | .const (.char v k) => if dm.inRange k v then some (k, v) else none
  | .ident x =>
    if reserved x then none
    else match enumOf (σ.ids x) with
      | some v => if dm.inRange .int v then some (.int, v) else none
      | none => none
  | .paren e => iceVal e
  | .unary op e =>
    match iceVal e with
    | some (k, x) =>
      let k' := dm.promote k
      if op = "+" then some (k', dm.convert k' x)
      else if op = "-" then (dm.neg k' (dm.convert k' x)).toOption.map ((k', ·))
      else if op = "~" then some (k', dm.bnot k' (dm.convert k' x))
      else if op = "!" then some (.int, bit (x == 0))
      else none
    | none => none
  | .cast tn e =>
    match ltyName σ.stags (fun _ => none) tn, iceVal e with
    | some (.int k), some (_, x) => some (k, dm.convert k x)
    | _, _ => none
  | .binary op a b =>
    match iceVal a, iceVal b with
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
    match iceVal c, iceVal a, iceVal b with
    | some (_, x), some (ka, y), some (kb, z) =>
      let k := dm.commonKind ka kb
      some (k, dm.convert k (if x != 0 then y else z))
    | _, _, _ => none
  | .sizeofE e =>
    match iceVal e with
    | some (k, _) => (szVal dm [] false (.int k)).map fun n : Nat => (szKind dm, (n : Int))
    | none => none
  | .sizeofT tn =>
    match ltyName (fun _ => none) (fun _ => none) tn with
    | some t => (szVal dm [] false t).map fun n : Nat => (szKind dm, (n : Int))
    | none => none
  | .alignofT tn =>
    match ltyName (fun _ => none) (fun _ => none) tn with
    | some t => (szVal dm [] true t).map fun n : Nat => (szKind dm, (n : Int))
    | none => none
  | _ => none

/-- The integer constant expressions do not depend on the objects in
scope, only on the enumeration constants and the tags. -/
theorem iceVal_congr {σ' : PEnv} (hid : ∀ x, enumOf (σ'.ids x) = enumOf (σ.ids x))
    (hst : σ'.stags = σ.stags) (e : Ast.Expr) : iceVal dm σ' e = iceVal dm σ e := by
  induction e using iceVal.induct (dm := dm) (σ := σ) <;> rw [iceVal, iceVal] <;> simp_all

/-- Specifiers that give an integer type give it whatever the tags in
scope (§6.7.2p2): only a structure or union specifier needs them. -/
theorem lbase_int {st st' : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {specs : List Ast.Spec}
    {k : IntKind} {c : Bool} (h : lbase st td specs = some (.int k, c)) :
    lbase st' td specs = some (.int k, c) := by
  unfold lbase at h ⊢
  rcases hp : primSpecs specs with _ | ⟨ks, c'⟩ <;> simp only [hp] at h ⊢
  · rcases hs : suSpecs specs with _ | ⟨u, tag, c'⟩ <;> simp only [hs] at h ⊢
    · exact h
    rcases e : st tag with _ | ⟨k', core⟩ <;> rw [e] at h
    · cases h
    · simp only at h; split at h <;> simp at h
  · exact h

theorem ptrDecl_ne_int : ∀ (tc : CType × Bool) (q : List String) (qs : List (List String))
    (k : IntKind), (ptrDecl tc (q :: qs)).1 ≠ .int k
  | (t, c), q, [], k => by simp [ptrDecl]
  | (t, c), q, q' :: qs, k => by
    rw [ptrDecl]
    exact ptrDecl_ne_int _ q' qs k

/-- A type name that names an integer type names it whatever the tags in
scope (§6.7.7p2). -/
theorem ltyName_int {st st' : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {tn : Ast.TypeName}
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
            simp [ptrDecl]
          · split at hb
            · split at hb <;> simp_all
            · cases hb
      · cases h
    · cases h
  · cases h

/-- Specifiers that give a type without typedef names give it whatever
the typedef names in scope (§6.7.8p3). -/
theorem lbase_noTd {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {specs : List Ast.Spec} {r : CType × Bool}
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
    {td : String → Option (CType × Bool)} {specs : List Ast.Spec} {ptrs : List (List String)}
    {r : CType × Bool} (h : lbaseP st (fun _ => none) specs ptrs = some r) :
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
    {td : String → Option (CType × Bool)} {tn : Ast.TypeName} {t : CType}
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
    {td : String → Option (CType × Bool)} {specs : List Ast.Spec} {r : CType × Bool}
    (h : lbase (fun _ => none) td specs = some r) : lbase st td specs = some r := by
  unfold lbase at h ⊢
  rcases hp : primSpecs specs with _ | ⟨ks, c⟩ <;> simp only [hp] at h ⊢
  · rcases hs : suSpecs specs with _ | ⟨u, tag, c⟩ <;> simp only [hs] at h ⊢
    · exact h
    · simp at h
  · exact h

theorem lbaseP_noSt {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {specs : List Ast.Spec} {ptrs : List (List String)}
    {r : CType × Bool} (h : lbaseP (fun _ => none) td specs ptrs = some r) :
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
    {td : String → Option (CType × Bool)} {tn : Ast.TypeName} {t : CType}
    (h : ltyName (fun _ => none) td tn = some t) : ltyName st td tn = some t := by
  unfold ltyName at h ⊢
  split at h
  · split at h
    · rename_i hb; rw [lbaseP_noSt hb]; exact h
    · cases h
  · cases h

theorem ltyName_int_iff (st st' : String → Option (CompositeKind × String))
    (td : String → Option (CType × Bool)) (tn : Ast.TypeName)
    (k : IntKind) : ltyName st td tn = some (.int k) ↔ ltyName st' td tn = some (.int k) :=
  ⟨ltyName_int, ltyName_int⟩

/-- The integer constant expressions do not depend on the objects in
scope, nor on the tags, only on the enumeration constants (§6.6p6): a
cast in one is to an integer type (`ltyName_int`). -/
theorem iceVal_congrE {σ' : PEnv} (hid : ∀ x, enumOf (σ'.ids x) = enumOf (σ.ids x)) :
    ∀ (e : Ast.Expr), iceVal dm σ' e = iceVal dm σ e
  | .cast tn e => by
    rw [iceVal, iceVal, iceVal_congrE hid e]
    rcases h : ltyName σ.stags (fun _ => none) tn with _ | t
    · rcases h' : ltyName σ'.stags (fun _ => none) tn with _ | t'
      · rfl
      · cases t' <;> try rfl
        rw [ltyName_int h'] at h; cases h
    · cases t
      case int k => rw [ltyName_int h]
      all_goals
        rcases h' : ltyName σ'.stags (fun _ => none) tn with _ | t'
        · rfl
        · cases t' <;> try rfl
          rw [ltyName_int h'] at h; cases h
  | .const t => by cases t <;> simp only [iceVal]
  | .ident x => by rw [iceVal, iceVal, hid]
  | .paren e => by rw [iceVal, iceVal, iceVal_congrE hid e]
  | .unary op e => by rw [iceVal, iceVal, iceVal_congrE hid e]
  | .binary op a b => by rw [iceVal, iceVal, iceVal_congrE hid a, iceVal_congrE hid b]
  | .cond c a b => by
    rw [iceVal, iceVal, iceVal_congrE hid c, iceVal_congrE hid a, iceVal_congrE hid b]
  | .sizeofE e => by rw [iceVal, iceVal, iceVal_congrE hid e]
  | .sizeofT _ | .alignofT _ => by simp only [iceVal]
  | .string _ | .generic .. | .index .. | .call .. | .member .. | .postfix ..
  | .compound .. | .prefix .. | .assign .. | .comma .. => by
    simp only [iceVal]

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
null pointer constant: a pointer of type `t`; a pointer to a type and
`t` a pointer to a qualified version of it (§6.5.16.1p1, second bullet,
as `int *` to `const int *`); a pointer to an object type and `t` a
pointer to `void`, or a pointer to `void` and `t` a pointer to an object
type (§6.5.16.1p1, third bullet); in both cases `t` points to a type
with all the qualifiers of the type `vt` points to (the fragment has
only `const`); or a null pointer constant (§6.3.2.3p3). -/
def ptrAsg (t vt : CType) (nz : Bool) : Bool :=
  vt == t || match vt with
    | .int _ => nz
    | .pointer r b =>
      match t with
      | .pointer q a =>
        (a == b || (a == .void && !funTy b) || (b == .void && !funTy a)) &&
          (q.const || !r.const)
      | _ => false
    | _ => false

/-- Whether an argument of the classification `c` may be passed to a
parameter of the type `t`, as by assignment (§6.5.2.2p7, §6.5.16.1p1),
`nz` saying whether it is a null pointer constant: an integer to an
integer, a pointer to a pointer of its type or a null pointer constant
(`ptrAsg`), a structure or union to one of its type, whose value is a
copy (§6.5.2.2p4). -/
def argOk : Option Cl → Bool → CType → Bool
  | some c, _, .int _ => match c.vt with
    | .int _ => true
    | _ => false
  | some c, nz, t@(.pointer ..) => ptrAsg t c.vt nz
  | some c, _, t@(.composite ..) => c.vt == t
  | _, _, _ => false

/-- Whether an expression is a cast (§6.5.4). Of the expressions of the
fragment only a cast, in parentheses or not, may be a null pointer
constant of a pointer type, `(void *)0` (§6.3.2.3p3, §6.5.1p5). -/
def castE : Ast.Expr → Bool
  | .cast .. => true
  | .paren e => castE e
  | _ => false

/-- Whether a type is a scalar type of the fragment, an integer or a
pointer type (§6.2.5p21): the type an operand of `!`, `&&` or `||` and
the first operand of `?:` must have (§6.5.3.3p1, §6.5.13p2, §6.5.14p2,
§6.5.15p2). -/
def testTy : CType → Bool
  | .int _ | .pointer .. => true
  | _ => false

/-- The type of an operand that the first operand of `?:` compares with
0 (§6.5.15p4) is taken to have: an integer type itself, and a pointer
type `int`, the type of its comparison with 0 (§6.5.9p3, `qtest`). -/
def condTy : CType → CType
  | .pointer .. => .int .int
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
integer to a pointer to an object type, a value of that type. -/
def castCl (tn : Ast.TypeName) (c : Option Cl) : Option Cl :=
  match ltyName σ.stags σ.tds tn, c with
  | some (.int k), some c =>
    match c.vt with
    | .int _ | .pointer .. => some (.rv (.int k))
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
def fnId : Ast.Expr → Option (String × CType × List CType)
  | .ident x =>
    if reserved x then none
    else match σ.ids x with
      | some (.fn g r ps) => some (g, r, ps)
      | _ => none
  | _ => none

/-- The classification of a call of the function an identifier `f`
denotes (`fnId`), or of the function that the expression `f` of the
classification `c`, of a pointer-to-function type of the fragment, points
to (`objTy`; §6.5.2.2p1: the expression that denotes the called function
has the type pointer to function, a function designator converted so by
§6.3.2.1p4, an lvalue of that type converted to its value by
§6.3.2.1p2), whose arguments may be passed to the parameters of the
types `ps` when `q ps`: a value of its return type, for a function with a
prototype that returns a scalar or a structure or union (`valTy`)
(§6.5.2.2p1, p2, p5). -/
def callCl (f : Ast.Expr) (c : Option Cl) (q : List CType → Bool) : Option Cl :=
  match fnId σ f with
  | some (_, r, ps) => if valTy r && objTy σ.tags r && q ps then some (.rv r) else none
  | none =>
    match c.map Cl.vt with
    | some (.pointer pq (.function r ps false)) =>
      if objTy σ.tags (.pointer pq (.function r ps false)) && valTy r && objTy σ.tags r && q ps
      then some (.rv r) else none
    | _ => none

/-- The parameter types of the function that returns `void` an
identifier `f` denotes, with a prototype (§6.7.6.3p1, §6.5.2.2p5), or
that the expression `f` of the classification `c`, of a
pointer-to-function type of the fragment, points to (`objTy`,
§6.5.2.2p1), or `none`. -/
def vret (f : Ast.Expr) (c : Option Cl) : Option (List CType) :=
  match fnId σ f with
  | some (_, .void, ps) => some ps
  | some _ => none
  | none =>
    match c.map Cl.vt with
    | some (.pointer pq (.function .void ps false)) =>
      if objTy σ.tags (.pointer pq (.function .void ps false)) then some ps else none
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
the core type, or no one bit-field of the fragment (`bfType`) has that
name, held by a member of the elaborator's (`Elab.isRunMember`). A bit-field of the layout lies inside a unit of its declared type,
whose width it does not exceed (§6.7.2.1p4), and at an offset that
`ptrdiff_t` represents (`PEnv.defCore` keeps the size of a structure so). -/
def bfOf (k : CompositeKind) (tag f : String) : Option BitF :=
  match memberOffset? σ.tags k tag f with
  | some _ => none
  | none =>
    match ((σ.bits.lookup (k, tag)).getD []).filter (·.name == f) with
    | [b] =>
      match memberOffset? σ.tags k tag b.run with
      | some (o, _) =>
        if Elab.isRunMember b.run && bfType b.kind && decide (0 < b.width) &&
            decide (b.width ≤ dm.width b.kind) &&
            decide (b.bit % 8 + b.width ≤ dm.width .uint) &&
            decide (((b.bit / 8 + bfCount b.bit b.width : Nat) : Int) ≤ dm.maxValue (pdKind dm))
        then some ⟨o, b.bit, b.width, b.kind⟩ else none
      | none => none
    | _ => none

/-- An expression that designates the same object however often it is
evaluated, whatever the memory, with no effect: an identifier, or a
member (`.`) of such an expression, in parentheses or not. The
elaborator evaluates the lvalue of a bit-field of more than one byte
once for each byte, so the fragment has a bit-field `E.f` or `E->f`
where `E` is such an expression. -/
def bfBase : Ast.Expr → Bool
  | .ident _ => true
  | .paren e => bfBase e
  | .member e false _ => bfBase e
  | _ => false

/-- The type of the object that an expression of the shape `bfBase`
designates, an lvalue of the fragment (as `qty` says), and whether it is
`const`. -/
def bfTy : Ast.Expr → Option (CType × Bool)
  | .ident x =>
    if reserved x then none
    else match σ.ids x with
      | some (.obj t c _) => if objTy σ.tags t then some (t, c) else none
      | _ => none
  | .paren e => bfTy e
  | .member e false f =>
    match bfTy e with
    | some (.composite k tag, q) =>
      match σ.member? k tag f with
      | some (_, t, c) => if objTy σ.tags t then some (t, q || c) else none
      | none => none
    | _ => none
  | _ => none

/-- Where the object is that an expression of the shape `bfBase`
designates (§6.5.1p2, §6.5.2.3p3): it does not depend on the memory. -/
def bfAddr : Ast.Expr → SV
  | .ident x =>
    match σ.ids x with
    | some (.obj _ _ p) => .ptr p
    | _ => .int 0
  | .paren e => bfAddr e
  | .member e false f =>
    match bfTy σ e with
    | some (.composite k tag, _) =>
      match σ.member? k tag f with
      | some (o, _) =>
        .ptr { (bfAddr e).toPtr with addr := ((bfAddr e).toPtr.addr + o) % 2 ^ (8 * dm.sizeofPointer) }
      | none => .int 0
    | _ => .int 0
  | _ => .int 0

/-- The bit-field that the left operand of a simple assignment of the
fragment designates (§6.5.16.1p1): a member (`.`) of a structure or
union (`bfBase`) that is not `const`, nor the bit-field (§6.5.16p2). -/
def qbf : Ast.Expr → Option BitF
  | .member e false f =>
    if bfBase e then
      match bfTy σ e with
      | some (.composite k tag, q) => if !(q || σ.cq k tag f) then bfOf dm σ k tag f else none
      | _ => none
    else none
  | _ => none

/-- The bit-field that the left operand `E->f` of an assignment of the
fragment designates (§6.5.2.3p4): a member of the structure that `E`, a
pointer object of the shape `bfBase`, points to, which is not `const`,
nor the bit-field (§6.5.16p2). -/
def qbfA : Ast.Expr → Option BitF
  | .member e true f =>
    if bfBase e then
      match bfTy σ e with
      | some (.pointer q (.composite k tag), _) =>
        if !(q.const || σ.cq k tag f) then bfOf dm σ k tag f else none
      | _ => none
    else none
  | _ => none

/-- The identifier of the implementation's own object (`Elab.scratchVar`),
which no program can write (§6.4.2.1): an `unsigned long long` with
static storage duration where it is in scope. -/
def scratchId : String := ".scratch"

/-- The implementation's own object, if it is in scope: where the
elaborator keeps the value that an assignment stores in a bit-field. -/
def scratchPtr : Option Pointer :=
  match σ.ids scratchId with
  | some (.obj (.int .ullong) false p) => some p
  | _ => none

/-- The type of a simple assignment of the fragment to a bit-field `E.f`
or `E->f` (§6.5.16p3, §6.3.1.1p2), whose right operand is classified
`c`: an integer (§6.5.16.1p1), where the implementation's object is in
scope. -/
def qbfAsg (l : Ast.Expr) (c : Option Cl) : Option IntKind :=
  match qbf dm σ l <|> qbfA dm σ l, c.map Cl.vt with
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
      | some (.fn g r ps) => some (g, r, ps)
      | _ => none
  | .paren e => fnDes e
  | _ => none

/-- An expression `*E`, in parentheses or not (§6.5.1p5). Where `qty` gives
it a value, not an lvalue, `E` points to a function and `*E` is a function
designator (§6.5.3.2p4). -/
def derefE : Ast.Expr → Bool
  | .unary "*" _ => true
  | .paren e => derefE e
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

mutual
/-- The classification of an expression of the fragment, or `none` for
an expression outside it: as `pty`, with operands of the fragment, and
an assignment, compound assignment, increment or decrement a value of
the type of its left operand, under the constraints of `asgTy`
(§6.5.16p2, p3, §6.5.16.1p1, §6.5.16.2p1, §6.5.2.4p1, §6.5.3.1p1); a
call of a function an identifier denotes, or an expression of a
pointer-to-function type points to, which has a prototype and returns a
scalar, with arguments that may be passed to its parameters
(`qtyArgs`, `callCl`), a value of its return type (§6.5.2.2p1, p2, p5); a cast
to a type name of the fragment (`ltyName`) of an integer or a pointer to
an object type to an integer type, or of a pointer to an object type or
an integer to a pointer to an object type, a value of that type
(§6.5.4p2, p3, p5, §6.3.1.3, §6.3.2.3p3, p5–p7, `castCl`). A null
pointer constant (`nullConst`, §6.3.2.3p3) may be assigned to a pointer
object (§6.5.16.1p1, `ptrAsg`), passed to a pointer parameter
(§6.5.2.2p7, `argOk`) and compared with a pointer by `==` and `!=`
(§6.5.9p2). The left operand of a comma operator, a void expression
(§6.5.17p2), may be a cast to `void` (`voidArg`), and, cast or not, a
call of a function that returns `void` with arguments that may be passed
to its parameters (`vcallB`, §6.5.2.2p5, §6.3.2.2p1). A pointer to `void` is a value of the
fragment, but it is not dereferenced (§6.5.3.2p4) nor moved, by `+`,
`-`, `+=`, `-=`, `++` or `--`, nor subtracted (§6.5.6p2, p3,
§6.5.16.2p1, §6.5.2.4p1, §6.5.3.1p1): those take a pointer to a complete
object type. A pointer to `void` and a pointer to an object type are
converted to each other by assignment and by passing an argument
(§6.5.16.1p1, `ptrAsg`), and compared by `==` and `!=` (§6.5.9p2). The
second and third operands of a conditional operator with a first
operand of scalar type (§6.5.15p2, `condTy`) are two integers, a value
of their common type (§6.5.15p5), two pointers, a value of the pointer
type `condPtr` gives (§6.5.15p3, p6; two pointers to functions point to
the same type), a pointer and a null pointer
constant, a value of the type of the pointer (§6.5.15p3, p6), or two
structures or two unions of the same type, a value of that type (§6.5.15p3,
p5). The
operand of `!` and the operands of `&&` and `||` are of scalar types,
integer or pointer (`testTy`), and the result an `int` (§6.5.3.3p1, p5,
§6.5.13p2, p3, §6.5.14p2, p3). `sizeof` of an expression of the
fragment that is not a bit-field, of the type of the expression, and
`sizeof` and `_Alignof` of a type name of the fragment, of a complete
type, are values of type `size_t` (§6.5.3.4p1, p2, p5, `szCl`). A
character string literal designates the array of its characters
(§6.4.5p6) that the translation unit declares for it (`Ast.strDecls`,
named `Elab.strName`), an lvalue of the type `char [N]`, not
`const`-qualified (§6.4.5p6), though the array is: modifying it is
undefined (§6.4.5p7), and the store fails. An identifier that denotes a
function, a function designator, is converted to a value, the pointer
to the function (§6.3.2.1p4), of a pointer type of the fragment
(`objTy`); `&` of a function designator is that pointer (§6.5.3.2p3);
`sizeof` does not take a function designator (§6.5.3.4p1). `*` of a
pointer to a function is a function designator too (§6.5.3.2p4),
converted to the pointer to the function (§6.3.2.1p4, `derefE`): `(*f)(x)`
and `(**f)(x)` are the call `f(x)`. The fragment does not have `&*E` of
such a designator. -/
def qty : Ast.Expr → Option Cl
  | .const (.int v k) => if dm.inRange k v then some (.rv (.int k)) else none
  | .const (.char v k) => if dm.inRange k v then some (.rv (.int k)) else none
  | .ident x =>
    if reserved x then none
    else match σ.ids x with
      | some (.obj t c _) => if objTy σ.tags t then some (.lv t c) else none
      | some (.enumC v) => if dm.inRange .int v then some (.rv (.int .int)) else none
      -- a function designator, converted to a pointer to the function
      -- (§6.3.2.1p4)
      | some (.fn _ r ps) =>
        if objTy σ.tags (.pointer {} (.function r ps false)) then
          some (.rv (.pointer {} (.function r ps false)))
        else none
      | _ => none
  | .string (.str .char vs) =>
    match σ.ids (Elab.strName vs) with
    | some (.obj t _ _) => if objTy σ.tags t then some (.lv t false) else none
    | _ => none
  | .paren e => qty e
  | .unary op e =>
    match qty e with
    | some c =>
      if op = "&" then
        match c with
        | .lv t q => some (.rv (.pointer { const := q } t))
        -- `&` of a function designator: a pointer to the function
        -- (§6.5.3.2p1, p3)
        | .rv t => if (fnDes σ e).isSome then some (.rv t) else none
      else if op = "*" then
        match c.vt with
        | .pointer q t =>
          if objTy σ.tags t then some (.lv t q.const)
          -- a function designator (§6.5.3.2p4), converted to a pointer to
          -- the function (§6.3.2.1p4)
          else if fnTy σ.tags t then some (.rv (.pointer {} t))
          else none
        | _ => none
      else match c.vt with
        | .int k =>
          if op = "+" ∨ op = "-" ∨ op = "~" then some (.rv (.int (dm.promote k)))
          else if op = "!" then some (.rv (.int .int))
          else none
        | .pointer .. => if op = "!" then some (.rv (.int .int)) else none
        | _ => none
    | none => none
  | .cast tn e => castCl σ tn (qty e)
  | .index a i =>
    match qty a, qty i with
    | some ca, some ci =>
      match ca.vt, ci.vt with
      | .pointer q t, .int _ | .int _, .pointer q t => if objTy σ.tags t then some (.lv t q.const) else none
      | _, _ => none
    | _, _ => none
  | .binary op a b =>
    match qty a, qty b with
    | some ca, some cb =>
      if (op = .land ∨ op = .lor) ∧ testTy ca.vt ∧ testTy cb.vt then some (.rv (.int .int)) else
      match ca.vt, cb.vt with
      | .int ka, .int kb =>
        match op with
        | .shl | .shr => some (.rv (.int (dm.promote ka)))
        | .mul | .div | .rem | .add | .sub | .band | .bxor | .bor =>
          some (.rv (.int (dm.commonKind ka kb)))
        | .lt | .gt | .le | .ge | .eq | .ne | .land | .lor => some (.rv (.int .int))
      | .pointer q t, .int _ =>
        if op = .add ∨ op = .sub then
          if objTy σ.tags t then some (.rv (.pointer q t)) else none
        else if (op = .eq ∨ op = .ne) ∧ nullConst dm σ b then some (.rv (.int .int))
        else none
      | .int _, .pointer q t =>
        if op = .add then
          if objTy σ.tags t then some (.rv (.pointer q t)) else none
        else if (op = .eq ∨ op = .ne) ∧ nullConst dm σ a then some (.rv (.int .int))
        else none
      | .pointer _ ta, .pointer _ tb =>
        if ta ≠ tb then
          if (op = .eq ∨ op = .ne) ∧ (ta = .void ∨ tb = .void) ∧ funTy ta = false ∧
              funTy tb = false then some (.rv (.int .int))
          else none
        else if op = .sub then
          if objTy σ.tags ta then some (.rv (.int (pdKind dm))) else none
        else if (cmpOf op).isSome && !funTy ta then some (.rv (.int .int))
        else none
      | _, _ => none
    | _, _ => none
  | .cond c a b =>
    match qty c, qty a, qty b with
    | some cc, some ca, some cb =>
      match condTy cc.vt, ca.vt, cb.vt with
      | .int _, .int ka, .int kb => some (.rv (.int (dm.commonKind ka kb)))
      | .int _, .pointer qa ta, .pointer qb tb =>
        if !funTy ta && !funTy tb || ta == tb then
          (condPtr qa ta qb tb (voidNull dm σ a) (voidNull dm σ b)).map Cl.rv
        else none
      | .int _, .pointer qa ta, .int _ =>
        if nullConst dm σ b then some (.rv (.pointer qa ta)) else none
      | .int _, .int _, .pointer qb tb =>
        if nullConst dm σ a then some (.rv (.pointer qb tb)) else none
      -- two structures or two unions of the same type (§6.5.15p3, p5)
      | .int _, .composite ka ta, .composite kb tb =>
        if ka = kb ∧ ta = tb then some (.rv (.composite ka ta)) else none
      | _, _, _ => none
    | _, _, _ => none
  | .comma (.cast tn (.call f args)) b =>
    -- the left operand is `voidArg a`, a void expression (`qty_comma`)
    match (if voidName tn then
        (callCl σ f (qty f) fun ps => qtyArgs args ps).isSome ||
          vcallB σ f (qty f) fun ps => qtyArgs args ps
      else (castCl σ tn (callCl σ f (qty f) fun ps => qtyArgs args ps)).isSome), qty b with
    | true, some cb => some (.rv cb.vt)
    | _, _ => none
  | .comma (.cast tn e) b =>
    match (if voidName tn then qty e else castCl σ tn (qty e)), qty b with
    | some _, some cb => some (.rv cb.vt)
    | _, _ => none
  | .comma (.call f args) b =>
    match (callCl σ f (qty f) fun ps => qtyArgs args ps).isSome ||
        (vcallB σ f (qty f) fun ps => qtyArgs args ps), qty b with
    | true, some cb => some (.rv cb.vt)
    | _, _ => none
  | .comma a b =>
    match qty a, qty b with
    | some _, some cb => some (.rv cb.vt)
    | _, _ => none
  | .member e arrow f =>
    match qty e with
    | some c =>
      match c.base arrow with
      | some (.composite k tag, q) =>
        match σ.member? k tag f with
        | some (_, t, c) => if objTy σ.tags t then some (.lv t (q || c)) else none
        | none =>
          -- a bit-field, read (§6.3.2.1p2) and promoted (§6.3.1.1p2)
          match bfOf dm σ k tag f with
          | some b =>
            if bfBase e then some (.rv (.int (bfKind dm b.kind b.width))) else none
          | none => none
      | _ => none
    | none => none
  | .assign op l r =>
    if op = "=" then
      -- a bit-field that is not `const` (§6.5.16p2), assigned an integer
      -- (§6.5.16.1p1), where the implementation's object is in scope
      match qbfAsg dm σ l (qty r) with
      | some k => some (.rv (.int k))
      | none =>
      match qty l, qty r with
      | some (.lv (.int k) false), some cr =>
        match cr.vt with
        | .int _ => some (.rv (.int k))
        | _ => none
      | some (.lv (.pointer q t) false), some cr =>
        if ptrAsg (.pointer q t) cr.vt (nullConst dm σ r) then some (.rv (.pointer q t)) else none
      | some (.lv (.composite k tag) false), some cr =>
        if cr.vt = .composite k tag ∧ constFree σ (σ.tags.length + 1) (.composite k tag) = true
        then some (.rv (.composite k tag)) else none
      | _, _ => none
    else
      -- a compound assignment to a bit-field that is not `const`, of an
      -- integer (§6.5.16.2p1, p3)
      match compoundOf op, qbfAsg dm σ l (qty r) with
      | some _, some k => some (.rv (.int k))
      | _, _ =>
      match compoundOf op, qty l, qty r with
      | some _, some (.lv (.int k) false), some cr =>
        match cr.vt with
        | .int _ => some (.rv (.int k))
        | _ => none
      | some aop, some (.lv (.pointer q t) false), some cr =>
        if aop = .add ∨ aop = .sub then
          if objTy σ.tags t then
            match cr.vt with
            | .int _ => some (.rv (.pointer q t))
            | _ => none
          else none
        else none
      | _, _, _ => none
  | .prefix _ l =>
    match qty l with
    | some (.lv (.int k) false) => some (.rv (.int k))
    | some (.lv (.pointer q t) false) => if objTy σ.tags t then some (.rv (.pointer q t)) else none
    | _ =>
      -- `++E` and `--E` on a bit-field that is not `const`: `E += 1` and
      -- `E -= 1` (§6.5.3.1p2)
      match qbfAsg dm σ l (some (.rv (.int .int))) with
      | some k => some (.rv (.int k))
      | none => none
  | .postfix _ l =>
    match qty l with
    | some (.lv (.int k) false) => some (.rv (.int k))
    | some (.lv (.pointer q t) false) => if objTy σ.tags t then some (.rv (.pointer q t)) else none
    | _ =>
      -- `E++` and `E--` on a bit-field that is not `const` (§6.5.2.4p1)
      match qbfAsg dm σ l (some (.rv (.int .int))) with
      | some k => some (.rv (.int k))
      | none => none
  | .call f args => callCl σ f (qty f) fun ps => qtyArgs args ps
  | .sizeofE e =>
    -- the type of the operand, not converted (§6.5.3.4p2), which is not
    -- a bit-field (§6.5.3.4p1)
    match qty e with
    | some (.lv t _) => szCl dm σ.tags false t
    | some (.rv t) => if bfExpr e || (fnDes σ e).isSome || derefE e then none else szCl dm σ.tags false t
    | none => none
  | .sizeofT tn =>
    match ltyName σ.stags σ.tds tn with
    | some t => szCl dm σ.tags false t
    | none => none
  -- a compound literal of a block item (`Elab.itemLit`), of an integer or
  -- pointer type, with one expression in braces (§6.5.2.5p1, p3, p4,
  -- §6.7.9p11): an lvalue that designates its object, whose type is the
  -- type name's, which the expression may initialize as by assignment
  -- (§6.5.16.1p1)
  | .compound tn [.mk [] (.expr x)] _ =>
    match σ.ids Elab.litName, ltyNameQ σ.stags σ.tds tn, qty x with
    | some (.obj _ _ _), some (.int k, c), some cx =>
      match cx.vt with
      | .int _ => some (.lv (.int k) c)
      | _ => none
    | some (.obj _ _ _), some (.pointer q t, c), some cx =>
      if objTy σ.tags (.pointer q t) && ptrAsg (.pointer q t) cx.vt (nullConst dm σ x) then
        some (.lv (.pointer q t) c)
      else none
    | _, _, _ => none
  | .alignofT tn =>
    match ltyName σ.stags σ.tds tn with
    | some t => szCl dm σ.tags true t
    | none => none
  | _ => none

/-- Whether the arguments `args` of a call of the fragment may be passed
to the parameters of the types `ps`: as many, each of which may be
assigned to an object of the type of its parameter (§6.5.2.2p2, p7,
§6.5.16.1p1): an integer to an integer, a pointer to a pointer of its
type. -/
def qtyArgs : List Ast.Expr → List CType → Bool
  | [], [] => true
  | a :: as, t :: ts =>
    argOk (qty a) (nullConst dm σ a) t && qtyArgs as ts
  | _, _ => false
end

/-- A string literal of the fragment is a character string literal
(§6.4.5p3, p6). -/
theorem qty_string {tk : Token} {c : Cl} (h : qty dm σ (.string tk) = some c) :
    ∃ vs, tk = .str .char vs := by
  cases tk with
  | str k vs => cases k <;> first | exact ⟨vs, rfl⟩ | simp [qty] at h
  | _ => simp [qty] at h

/-- The bytes the lvalue conversion of `v`, of classification `c`, reads
(§6.3.2.1p2): those of the object, but for an array (§6.3.2.1p3). -/
def rdOf (c : Option Cl) (v : SV) : List Span :=
  match c with
  | some (.lv (.array ..) _) => []
  | some (.lv t _) => [(v.toPtr, szOf dm σ.tags t)]
  | _ => []

/-- Lvalue conversion of a result of the classification `c`, with the
read it makes. -/
def qconv (c : Option Cl) (r : SV × Mem × BFoot) : Except Err (SV × Mem × BFoot) := do
  let (v, m, f) := r
  let w ← lift (lconv dm σ m c v)
  pure (w, m, { f with rd := rdOf dm σ c v ++ f.rd })

/-- The pointer `E` of a bit-field `E->f` of the fragment (`qbfA`), read
(§6.3.2.1p2): `E` has the shape `bfBase`, so it designates the object at
`bfAddr` whatever the memory, whose bytes the read touches. -/
def bfPtr (e : Ast.Expr) (m : Mem) : Except Err (SV × Mem × BFoot) :=
  qconv dm σ (qty dm σ e) (bfAddr dm σ e, m, {})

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

/-- An update of the object of type `t` an lvalue designates: the lvalue
by `r1` and the right operand by `r2`, unsequenced (§6.5.16p3), then the
update `g`, given the memory after the lvalue, where a compound
assignment (`cmp`) reads the object, and the memory after the operand,
which it changes.
- The value computations of the operands must not clash (§6.5p2).
- The store is sequenced after their value computations (§6.5.16p3),
  not after their side effects: it must not touch the bytes of a
  modification they leave pending.
- The read of a compound assignment is the value computation of its
  left operand (§6.5.16.2p3), unsequenced with the right operand: that
  must not modify the object. -/
def qstore (t : CType) (cmp : Bool) (r1 r2 : Mem → Except Err (SV × Mem × BFoot))
    (g : Mem → Mem → Pointer → SV → Except UB (SV × Mem)) :
    Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (p, m1, fl) ← r1 m
  let (v, m2, fr) ← r2 m1
  let sp : Span := (p.toPtr, szOf dm σ.tags t)
  if fl.clash fr || hits [sp] (fl.pend ++ fr.pend) || (cmp && hits [sp] fr.wr) then throw .unseq
  let (w, m3) ← lift (g m1 m2 p.toPtr v)
  pure (w, m3, ⟨(if cmp then [sp] else []) ++ fl.rd ++ fr.rd, sp :: (fl.wr ++ fr.wr),
    sp :: (fl.pend ++ fr.pend)⟩)

/-- A compound assignment `E op= y` (`post` false), or `E++` (`post`
true, `y` 1), on the object of type `t` at `p`, which holds `old` in the
memory `m1` before the right operand, the store in the memory `m2`
after it (§6.5.16.2p3, §6.5.2.4p2, §6.5.3.1p2): the integer update of
`update`, or the pointer one of `pupdate`. -/
def qupd (t : CType) (aop : DataModel.ArithOp) (kr : IntKind) (post : Bool)
    (m1 m2 : Mem) (p : Pointer) (y : SV) : Except UB (SV × Mem) :=
  match t with
  | .int k => do
    let old ← readInt dm m1 k p
    let res ← arithE dm aop k kr old y.toInt
    let new := dm.convert k res
    let m' ← writeInt dm m2 k p new
    pure (.int (if post then old else new), m')
  | .pointer q t' => do
    let old ← readPtr dm m1 p
    let new ← m2.ptrAdd old (if aop = .sub then -y.toInt else y.toInt) (szOf dm σ.tags t')
    let m' ← pstore dm σ m2 (.pointer q t') p (.ptr new)
    pure (.ptr (if post then old else new), m')
  | _ => pure (.int 0, m2)

/-- The value `v` of an argument, converted as if by assignment to the
type `t` of its parameter (§6.5.2.2p7, §6.5.16.1p2, §6.3.1.3): an integer
to the kind of an integer parameter; a pointer stays as it is, and a
null pointer constant becomes the null pointer (§6.3.2.3p3). -/
def argConv (t : CType) (v : SV) : SV :=
  match t with
  | .int k => .int (dm.convert k v.toInt)
  | .pointer .. => .ptr v.toPtr
  | _ => v

/-- An argument by `r1`, then the others by `R`: they are unsequenced
(§6.5.2.2p10), so their accesses must not clash (§6.5p2). -/
def qargsCons (r1 : Mem → Except Err (SV × Mem × BFoot))
    (R : Mem → Except Err (List SV × Mem × BFoot)) (m : Mem) :
    Except Err (List SV × Mem × BFoot) := do
  let (v, m1, f1) ← r1 m
  let (vs, m2, f2) ← R m1
  if f1.clash f2 then throw .unseq
  pure (v :: vs, m2, f1.union f2)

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

/-- A call through a pointer to a function of the return type `r` and
the parameter types `ps`: the first value is the pointer, the others the
arguments. The function it points to (`fnOfPtr`) is called as `call`
says (§6.5.2.2p1, p5) where its type, that of its definition (`sigs`,
§6.9.1p2), is the type the pointer points to; where it is another type,
the behaviour is undefined (§6.5.2.2p9), and so where the pointer points
to no function (§6.5.2.2p1, §6.3.2.3p8). -/
def callVia (r : CType) (ps : List CType) : List SV → Mem → Except Err (Option SV × Mem)
  | fv :: vs, m =>
    match fnOfPtr m fv.toPtr with
    | some g => if σ.sigs g = some (r, ps) then σ.call g vs m else throw (.ub .callMismatch)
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
    | some (.pointer _ (.function r ps false)) =>
      if d then qcallD (qargsCons F (R ps)) (callVia σ r ps) m
      else qcall (qargsCons F (R ps)) (callVia σ r ps) m
    | _ => pure (.int 0, m, {})

/-- An operand by `r`, of the classification `c`, converted as if by
assignment to the type `t` (§6.5.16.1p2), where it is a pointer of
another type than the pointer type `t`: as a cast converts it (`pconv`,
§6.3.2.3p1, p7). A pointer to an object type converted to a pointer to
`void` and back is the same pointer (§6.3.2.3p1); a pointer to `void`
converted to a pointer to an object type for which it is not correctly
aligned is undefined (§6.3.2.3p7). -/
def ptrConvRun (t : CType) (c : Option Cl) (r : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) :=
  match t, c.map Cl.vt with
  | .pointer q a, some (.pointer r' b) =>
    if CType.pointer r' b = .pointer q a then r else qmap r fun m v => pconv dm σ.tags a m v
  | _, _ => r

/-- An operand by `r`, of the classification `c`, that `!`, `&&`, `||`
or the first operand of `?:` compares with 0 (§6.5.3.3p5, §6.5.13p3,
§6.5.14p3, §6.5.15p4): an integer itself, and a pointer the integer 1
if it compares unequal to a null pointer, 0 if it compares equal
(§6.5.9p6, §6.3.2.3p3), which `Mem.ptrEq` says, with the undefined
cases it has. -/
def qtest (c : Option Cl) (r : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) :=
  match c.map Cl.vt with
  | some (.pointer ..) => qmap r fun m v => do
    let b ← m.ptrEq v.toPtr .null
    pure (.int (bit !b))
  | _ => r

/-- An operand of a conditional operator by `r`, of the classification
`c`, converted to the pointer type `t` of the result (§6.5.15p5, p6): a
null pointer constant the null pointer (§6.3.2.3p3), and a pointer as
assignment converts it (`ptrConvRun`; §6.5.15p6 gives the result the
type `t`). -/
def condArm (t : CType) (c : Option Cl) (r : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) :=
  match c.map Cl.vt with
  | some (.int _) => qmap r fun _ v => .ok (.ptr v.toPtr)
  | _ => ptrConvRun dm σ t c r

/-- A cast to the type name `tn` of an operand of the classification `c`,
which `r` evaluates (§6.5.4p5): an integer converted as §6.3.1.3 says,
with the result the implementation defines where §6.3.1.3p3 leaves it to
it (`convert`), a pointer to an integer as `pToInt` says, and to a
pointer as `pconv` says. -/
def castRun (tn : Ast.TypeName) (c : Option Cl) (r : Mem → Except Err (SV × Mem × BFoot))
    (m : Mem) : Except Err (SV × Mem × BFoot) :=
  match ltyName σ.stags σ.tds tn, c.map Cl.vt with
  | some (.int k), some (.pointer ..) => qmapM r (fun m1 v => pToInt dm k m1 v.toPtr) m
  | _, _ =>
    qmap r (fun m1 v =>
      match ltyName σ.stags σ.tds tn with
      | some (.int k) => pure (.int (dm.convert k v.toInt))
      | some (.pointer _ t) => pconv dm σ.tags t m1 v
      | _ => pure v) m

/-- The bit-field that the left operand `E.f` of a simple assignment of
the fragment designates (`qbf`), with `E`. -/
def qbfE (l : Ast.Expr) : Option (Ast.Expr × BitF) :=
  match l with
  | .member e _ _ => (qbf dm σ l).map (e, ·)
  | _ => none

/-- The bit-field that the left operand `E->f` of an assignment of the
fragment designates (`qbfA`, §6.5.2.3p4), with `E`. -/
def qbfAE (l : Ast.Expr) : Option (Ast.Expr × BitF) :=
  match l with
  | .member e _ _ => (qbfA dm σ l).map (e, ·)
  | _ => none

/-- The bit-field that `E.f` (`arrow` false) or `E->f` (`arrow` true)
designates (§6.5.2.3p3, p4), if `f` names one of the fragment (`bfOf`). -/
def bfMem (e : Ast.Expr) (arrow : Bool) (f : String) : Option BitF :=
  match (qty dm σ e).bind (Cl.base arrow) with
  | some (.composite k tag, _) => bfOf dm σ k tag f
  | _ => none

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
bit-field by `R1`, promoted to `ck` (§6.3.1.1p2), and the value of `y` by
`R2`, of kind `kr`, unsequenced (§6.5p2), converted by the usual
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
access touches the bytes of the bit-field (§3.14: the bit-fields that
share them are one memory location, which the elaborator reads and
writes). The implementation keeps the converted value in its own object
at `ps` (`Elab.scratchVar`), an `unsigned long long`, while it stores the
bits, and reads it from there, as it reads each object it stores (the
value of an assignment): the object holds it after the assignment, and
the program cannot designate it, so an access to it through the lvalue
is undefined, and so is one that `r1` makes to find the structure. Nor
may the bit-field be in the bytes `r1` reads (§6.5p7: they are those of
an object of pointer type, which an lvalue of the type of the bit-field
may not access). -/
def qbfStore (b : BitF) (ps : Pointer) (r1 r2 : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (p, m1, fl) ← r1 m
  let (v, m2, fr) ← r2 m1
  let q : Pointer := { p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }
  let sp : Span := (⟨q.prov, q.addr + b.bit / 8⟩, bfCount b.bit b.width)
  if fl.clash fr || hits [sp] (fl.pend ++ fr.pend) then throw .unseq
  if q.prov = ps.prov then throw (.ub .invalidDeref)
  if hits [sp] fl.rd || fl.rd.any (fun s => s.1.prov == ps.prov) then throw (.ub .invalidDeref)
  let m3 ← lift (writeInt dm m2 .ullong ps (dm.convert .ullong (dm.convert b.kind v.toInt)))
  let x := dm.convert b.kind (← lift (readInt dm m3 .ullong ps))
  let U := bfBits b.width x * 2 ^ (b.bit % 8)
  let m4 ← lift (bfStoreBytes dm q b.bit b.width U.toNat m3 (bfCount b.bit b.width))
  pure (.int (bfValue dm b.kind b.width (bfBits b.width x)), m4,
    ⟨fl.rd ++ fr.rd, sp :: (fl.wr ++ fr.wr), sp :: (fl.pend ++ fr.pend)⟩)

/-- A simple assignment to the bit-field `b` of the structure that `r1`
gives, of the value of `r2`, with `r2` evaluated first (the operands are
unsequenced, §6.5.16p3): as `qbfStore`. -/
def qbfStoreR (b : BitF) (ps : Pointer) (r1 r2 : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) := fun m => do
  let (v, m1, fr) ← r2 m
  qbfStore dm b ps r1 (fun m => pure (v, m, fr)) m1

/-- The value of the right operand of an assignment, of kind `kr`, that
the implementation keeps in its object at `ps` (`Elab.assignOpEV`), with
the accesses `fr` of its evaluation: converted to `unsigned long long`
and back (§6.3.1.3). -/
def qstashed (ps : Pointer) (kr : IntKind) (fr : BFoot) (m : Mem) :
    Except Err (SV × Mem × BFoot) := do
  let z ← lift (readInt dm m .ullong ps)
  pure (.int (dm.convert kr z), m, fr)

/-- A compound assignment `E op= y` to the bit-field `b` of the structure
that `r1` gives (§6.5.16.2p3), with `y` evaluated first by `R2`, of kind
`kr`, and kept in the implementation's object at `ps` while `r1` gives
the structure and `R1` reads the bit-field (the operands are
unsequenced, §6.5.16p3); then as `qbfStore` stores what `qbfUpd`
computes. -/
def qbfUpdR (b : BitF) (ps : Pointer) (aop : DataModel.ArithOp) (kr : IntKind)
    (r1 R1 R2 : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  fun m => do
  let (y, m1, fr) ← R2 m
  let m2 ← lift (writeInt dm m1 .ullong ps (dm.convert .ullong y.toInt))
  qbfStore dm b ps r1 (qbfUpd dm aop (bfKind dm b.kind b.width) kr R1 (qstashed dm ps kr fr)) m2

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
expression from it (`Elab.bitAssign`): an access to that object through
the lvalue, or to it or the bit-field by `r1`, is undefined, as for
`qbfStore`. -/
def qbfPost (b : BitF) (ps : Pointer) (aop : DataModel.ArithOp)
    (r1 R : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  fun m => do
  let (p, m1, fl) ← r1 m
  let (x, m2, fx) ← R m1
  let q : Pointer := { p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }
  let sp : Span := (⟨q.prov, q.addr + b.bit / 8⟩, bfCount b.bit b.width)
  if q.prov = ps.prov || hits [sp] fl.rd || fl.rd.any (fun s => s.1.prov == ps.prov) then
    throw (.ub .invalidDeref)
  let rk := bfKind dm b.kind b.width
  let ck := dm.commonKind rk .int
  let m3 ← lift (writeInt dm m2 .ullong ps (dm.convert .ullong x.toInt))
  let y ← lift (readInt dm m3 .ullong ps)
  let nv ← lift (dm.arith aop ck (dm.convert ck (dm.convert rk y)) (dm.convert ck 1))
  let U := bfBits b.width (dm.convert b.kind nv) * 2 ^ (b.bit % 8)
  let m4 ← lift (bfStoreBytes dm q b.bit b.width U.toNat m3 (bfCount b.bit b.width))
  pure (.int (dm.convert rk y), m4,
    ⟨fl.rd ++ fx.rd, sp :: (fl.wr ++ fx.wr), sp :: (fl.pend ++ fx.pend)⟩)

/-- The bytes a read of the bit-field `b` of the structure at `p` touches:
those that hold it (§3.14). -/
def bfSpan (b : BitF) (p : Pointer) : Span :=
  (⟨p.prov, (p.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) + b.bit / 8⟩, bfCount b.bit b.width)

mutual
/-- What an expression of the fragment evaluates to in memory `m` (the
pointer to the object an lvalue designates, or a value), the memory
after its side effects, and its accesses; or how its evaluation fails.
The value computations are those of `ev` and the side effects those of
`asg`, each on the memory the evaluations before it have left. A call
evaluates its arguments (`qrunArgs`), then, after a sequence point,
calls the function as `σ.call` says (§6.5.2.2p10): the execution of its
body is indeterminately sequenced with the other evaluations of the
caller (§6.5.2.2p10), so its accesses are not among those the checks
of §6.5p2 compare. A call through an expression of a pointer-to-function
type evaluates its value (§6.3.2.1p2, p4) unsequenced with the
arguments (§6.5.2.2p10), then calls the function it points to where that
function has the type of the call, and is undefined where it has not
(§6.5.2.2p9, `callVia`). A cast converts the value of its operand to the type
it names (§6.5.4p5): an integer as §6.3.1.3 says, with the result the
implementation defines where §6.3.1.3p3 leaves it to it (`convert`), a
pointer to an integer as `pToInt` says, and to a pointer as `pconv`
says. A conditional operator evaluates its first operand, then, after a
sequence point, only the second operand if the first is not 0 and only
the third if it is (§6.5.15p4), converted to the type of the result
(§6.5.15p5, p6; `condArm` for a pointer; a structure or union as it is).
The first operand of `?:`, the
operand of `!` and the operands of `&&` and `||` are compared with 0 as
`qtest` says: a pointer with a null pointer (§6.5.3.3p5, §6.5.13p3,
§6.5.14p3, §6.5.15p4). An operand converted as if by
assignment from a pointer to another pointer type is converted as
`ptrConvRun` says (§6.5.16.1p2). `sizeof` and `_Alignof` give the size
and the alignment of the type (`szNum`), and the operand of `sizeof` is
not evaluated (§6.5.3.4p2, p3). A string literal designates the array of
its characters (§6.4.5p6, `Ast.strDecls`): its value is the pointer to
it. A function designator is converted to the pointer to the function
(§6.3.2.1p4): to the allocation of the function in the memory (`fnAt`,
§6.2.4p2). -/
def qrun (m : Mem) : Ast.Expr → Except Err (SV × Mem × BFoot)
  | .const (.int v _) => pure (.int v, m, {})
  | .const (.char v _) => pure (.int v, m, {})
  | .ident x =>
    match σ.ids x with
    | some (.obj _ _ p) => pure (.ptr p, m, {})
    | some (.enumC v) => pure (.int v, m, {})
    -- a function designator: the pointer to the function (§6.3.2.1p4)
    | some (.fn g _ _) =>
      match fnAt m g with
      | some p => pure (.ptr p, m, {})
      | none => throw (.ub .notAFunction)
    | _ => pure (.int 0, m, {})
  | .string (.str .char vs) =>
    match σ.ids (Elab.strName vs) with
    | some (.obj _ _ p) => pure (.ptr p, m, {})
    | _ => pure (.int 0, m, {})
  | .paren e => qrun m e
  | .unary op e =>
    if op = "&" then qrun m e
    else qmap (if op = "!" then qtest (qty dm σ e) (fun m => qrun m e >>= qconv dm σ (qty dm σ e))
      else fun m => qrun m e >>= qconv dm σ (qty dm σ e)) (fun m1 v =>
      if op = "*" then if fnPtrCl (qty dm σ e) then derefFn m1 v else pure v
      else
        let x := v.toInt
        let k := dm.promote (kindOfCl (qty dm σ e))
        if op = "-" then .int <$> dm.neg k (dm.convert k x)
        else if op = "~" then pure (.int (dm.bnot k (dm.convert k x)))
        else if op = "!" then pure (.int (bit (x == 0)))
        else pure (.int (dm.convert k x))) m
  | .cast tn e => castRun dm σ tn (qty dm σ e) (fun m => qrun m e >>= qconv dm σ (qty dm σ e)) m
  | .index a i =>
    match (qty dm σ a).map Cl.vt, (qty dm σ i).map Cl.vt with
    | some (.pointer _ t), _ =>
      qbin (fun m => qrun m a >>= qconv dm σ (qty dm σ a))
        (fun m => qrun m i >>= qconv dm σ (qty dm σ i))
        (fun m2 va vi => padd dm σ m2 t va.toPtr vi.toInt) m
    | _, some (.pointer _ t) =>
      qbin (fun m => qrun m i >>= qconv dm σ (qty dm σ i))
        (fun m => qrun m a >>= qconv dm σ (qty dm σ a))
        (fun m2 vi va => padd dm σ m2 t vi.toPtr va.toInt) m
    | _, _ => pure (.int 0, m, {})
  | .binary op a b =>
    let ta := ((qty dm σ a).map Cl.vt).getD (.int .int)
    let tb := ((qty dm σ b).map Cl.vt).getD (.int .int)
    match op with
    | .land => do
      let (va, m1, fa) ← qtest (qty dm σ a) (fun m => qrun m a >>= qconv dm σ (qty dm σ a)) m
      if va.toInt == 0 then pure (.int 0, m1, fa.settle)
      else qseq fa (qmap (qtest (qty dm σ b) fun m => qrun m b >>= qconv dm σ (qty dm σ b))
        fun _ vb => pure (.int (bit (vb.toInt != 0)))) m1
    | .lor => do
      let (va, m1, fa) ← qtest (qty dm σ a) (fun m => qrun m a >>= qconv dm σ (qty dm σ a)) m
      if va.toInt == 0 then
        qseq fa (qmap (qtest (qty dm σ b) fun m => qrun m b >>= qconv dm σ (qty dm σ b))
          fun _ vb => pure (.int (bit (vb.toInt != 0)))) m1
      else pure (.int 1, m1, fa.settle)
    | op =>
      match ta, tb, cmpOf op with
      | .int _, .pointer _ t, none =>
        qbin (fun m => qrun m b >>= qconv dm σ (qty dm σ b))
          (fun m => qrun m a >>= qconv dm σ (qty dm σ a))
          (fun m2 vb va => padd dm σ m2 t vb.toPtr va.toInt) m
      | _, _, _ =>
      qbin (fun m => qrun m a >>= qconv dm σ (qty dm σ a))
        (fun m => qrun m b >>= qconv dm σ (qty dm σ b)) (fun m2 va vb =>
          match ta, tb with
          | .pointer _ t, .int _ =>
            match cmpOf op with
            | some cop => pcmp m2 cop va.toPtr vb.toPtr
            | none =>
              if op = .add then padd dm σ m2 t va.toPtr vb.toInt
              else padd dm σ m2 t va.toPtr (-vb.toInt)
          | .int _, .pointer _ _ => pcmp m2 ((cmpOf op).getD .eq) va.toPtr vb.toPtr
          | .pointer _ t, .pointer _ _ =>
            match cmpOf op with
            | some cop => pcmp m2 cop va.toPtr vb.toPtr
            | none => pdiff dm σ m2 t va.toPtr vb.toPtr
          | _, _ =>
            let ka := kindOfCl (qty dm σ a)
            let kb := kindOfCl (qty dm σ b)
            let k := dm.commonKind ka kb
            let x := va.toInt
            let y := vb.toInt
            match arithOf op, cmpOf op with
            | some aop, _ =>
              if aop.isShift then
                .int <$> dm.arith aop (dm.promote ka) (dm.convert (dm.promote ka) x)
                  (dm.convert (dm.promote kb) y)
              else .int <$> dm.arith aop k (dm.convert k x) (dm.convert k y)
            | none, some cop => pure (.int (DataModel.cmp cop (dm.convert k x) (dm.convert k y)))
            | none, none => pure (.int 0)) m
  | .cond c a b => do
    let k := dm.commonKind (kindOfCl (qty dm σ a)) (kindOfCl (qty dm σ b))
    let (vc, m1, fc) ← qtest (qty dm σ c) (fun m => qrun m c >>= qconv dm σ (qty dm σ c)) m
    match (qty dm σ (.cond c a b)).map Cl.vt with
    | some (.pointer q t) =>
      if vc.toInt != 0 then
        qseq fc (condArm dm σ (.pointer q t) (qty dm σ a)
          fun m => qrun m a >>= qconv dm σ (qty dm σ a)) m1
      else
        qseq fc (condArm dm σ (.pointer q t) (qty dm σ b)
          fun m => qrun m b >>= qconv dm σ (qty dm σ b)) m1
    | some (.composite ..) =>
      -- the value of the structure or union, as it is (§6.5.15p5)
      if vc.toInt != 0 then qseq fc (fun m => qrun m a >>= qconv dm σ (qty dm σ a)) m1
      else qseq fc (fun m => qrun m b >>= qconv dm σ (qty dm σ b)) m1
    | _ =>
    if vc.toInt != 0 then
      qseq fc (qmap (fun m => qrun m a >>= qconv dm σ (qty dm σ a))
        fun _ va => pure (.int (dm.convert k va.toInt))) m1
    else
      qseq fc (qmap (fun m => qrun m b >>= qconv dm σ (qty dm σ b))
        fun _ vb => pure (.int (dm.convert k vb.toInt))) m1
  | .comma (.cast tn (.call f args)) b => do
    -- the left operand is `qdisc m (voidArg a)` (`qrun_comma`)
    let (_, m1, fa) ← if voidName tn then
        callRun σ f (qty dm σ f) (fun m => qrun m f >>= qconv dm σ (qty dm σ f))
          (fun ps m => qrunArgs m args ps) true m
      else castRun dm σ tn (qty dm σ (.call f args)) (fun m =>
          callRun σ f (qty dm σ f) (fun m => qrun m f >>= qconv dm σ (qty dm σ f))
            (fun ps m => qrunArgs m args ps) false m >>=
            qconv dm σ (qty dm σ (.call f args))) m >>=
        qconv dm σ (qty dm σ (.cast tn (.call f args)))
    qseq fa (fun m => qrun m b >>= qconv dm σ (qty dm σ b)) m1
  | .comma (.cast tn e) b => do
    let (_, m1, fa) ← if voidName tn then qrun m e >>= qconv dm σ (qty dm σ e)
      else castRun dm σ tn (qty dm σ e) (fun m => qrun m e >>= qconv dm σ (qty dm σ e)) m >>=
        qconv dm σ (qty dm σ (.cast tn e))
    qseq fa (fun m => qrun m b >>= qconv dm σ (qty dm σ b)) m1
  | .comma (.call f args) b => do
    let (_, m1, fa) ← callRun σ f (qty dm σ f) (fun m => qrun m f >>= qconv dm σ (qty dm σ f))
            (fun ps m => qrunArgs m args ps) true m
    qseq fa (fun m => qrun m b >>= qconv dm σ (qty dm σ b)) m1
  | .comma a b => do
    let (_, m1, fa) ← qrun m a >>= qconv dm σ (qty dm σ a)
    qseq fa (fun m => qrun m b >>= qconv dm σ (qty dm σ b)) m1
  | .member e arrow f =>
    match bfMem dm σ e arrow f with
    | some b => do
      -- a bit-field: its value (§6.3.2.1p2), from the bytes that hold it
      let (r, m1, fp) ← (if arrow then fun m => qrun m e >>= qconv dm σ (qty dm σ e)
        else fun m => qrun m e) m
      let x ← lift (bfRead dm m1 r.toPtr b)
      pure (.int x, m1, { fp with rd := bfSpan dm b r.toPtr :: fp.rd })
    | none =>
    qmap (if arrow then fun m => qrun m e >>= qconv dm σ (qty dm σ e) else fun m => qrun m e)
      (fun _ r =>
        match (qty dm σ e).bind (Cl.base arrow) with
        | some (.composite k tag, _) =>
          match σ.member? k tag f with
          | some (o, _) =>
            pure (.ptr { r.toPtr with addr := (r.toPtr.addr + o) % 2 ^ (8 * dm.sizeofPointer) })
          | none => pure (.int 0)
        | _ => pure (.int 0)) m
  | .assign op l r =>
    match qty dm σ l with
    | some (.lv t _) =>
      if op = "=" then
        qstore dm σ t false (fun m => qrun m l)
          (ptrConvRun dm σ t (qty dm σ r) fun m => qrun m r >>= qconv dm σ (qty dm σ r))
          (fun _ m2 p v => do
            let m' ← pstore dm σ m2 t p (match t with
              | .int k => .int (dm.convert k v.toInt)
              | _ => v)
            let w ← lconv dm σ m' (some (.lv t false)) (.ptr p)
            pure (w, m')) m
      else
        qstore dm σ t true (fun m => qrun m l) (fun m => qrun m r >>= qconv dm σ (qty dm σ r))
          (fun m1 m2 p y => qupd dm σ t ((compoundOf op).getD .add) (kindOfCl (qty dm σ r)) false
            m1 m2 p y) m
    | _ =>
      -- a simple or compound assignment to a bit-field
      match qbfE dm σ l, scratchPtr σ with
      | some (e, b), some ps =>
        if op = "=" then
          qbfStore dm b ps (fun m => pure (bfAddr dm σ e, m, {}))
            (fun m => qrun m r >>= qconv dm σ (qty dm σ r)) m
        else
          match compoundOf op with
          | some aop =>
            qbfStore dm b ps (fun m => pure (bfAddr dm σ e, m, {}))
              (qbfUpd dm aop (bfKind dm b.kind b.width) (kindOfCl (qty dm σ r)) (fun m => qrun m l)
                (fun m => qrun m r >>= qconv dm σ (qty dm σ r))) m
          | none => pure (.int 0, m, {})
      | _, _ =>
      -- through a pointer: the right operand first (§6.5.16p3)
      match qbfAE dm σ l, scratchPtr σ with
      | some (e, b), some ps =>
        if op = "=" then
          qbfStoreR dm b ps (bfPtr dm σ e) (fun m => qrun m r >>= qconv dm σ (qty dm σ r)) m
        else
          match compoundOf op with
          | some aop =>
            qbfUpdR dm b ps aop (kindOfCl (qty dm σ r)) (bfPtr dm σ e) (fun m => qrun m l)
              (fun m => qrun m r >>= qconv dm σ (qty dm σ r)) m
          | none => pure (.int 0, m, {})
      | _, _ => pure (.int 0, m, {})
  | .prefix dec l =>
    match qty dm σ l with
    | some (.lv t _) =>
      qstore dm σ t true (fun m => qrun m l) (fun m => pure (.int 1, m, {}))
        (fun m1 m2 p y => qupd dm σ t (if dec then .sub else .add) .int false m1 m2 p y) m
    | _ =>
      -- `++E` or `--E` on a bit-field: `E += 1` or `E -= 1` (§6.5.3.1p2)
      match qbfE dm σ l, scratchPtr σ with
      | some (e, b), some ps =>
        qbfStore dm b ps (fun m => pure (bfAddr dm σ e, m, {}))
          (qbfUpd dm (if dec then .sub else .add) (bfKind dm b.kind b.width) .int
            (fun m => qrun m l) (fun m => pure (.int 1, m, {}))) m
      | _, _ =>
      match qbfAE dm σ l, scratchPtr σ with
      | some (e, b), some ps =>
        qbfUpdR dm b ps (if dec then .sub else .add) .int (bfPtr dm σ e) (fun m => qrun m l)
          (fun m => pure (.int 1, m, {})) m
      | _, _ => pure (.int 0, m, {})
  | .postfix dec l =>
    match qty dm σ l with
    | some (.lv t _) =>
      qstore dm σ t true (fun m => qrun m l) (fun m => pure (.int 1, m, {}))
        (fun m1 m2 p y => qupd dm σ t (if dec then .sub else .add) .int true m1 m2 p y) m
    | _ =>
      -- `E++` or `E--` on a bit-field (§6.5.2.4p2)
      match qbfE dm σ l, scratchPtr σ with
      | some (e, b), some ps =>
        qbfPost dm b ps (if dec then .sub else .add) (fun m => pure (bfAddr dm σ e, m, {}))
          (fun m => qrun m l) m
      | _, _ =>
      match qbfAE dm σ l, scratchPtr σ with
      | some (e, b), some ps =>
        qbfPost dm b ps (if dec then .sub else .add) (bfPtr dm σ e) (fun m => qrun m l) m
      | _, _ => pure (.int 0, m, {})
  | .call f args => callRun σ f (qty dm σ f) (fun m => qrun m f >>= qconv dm σ (qty dm σ f))
            (fun ps m => qrunArgs m args ps) false m
  -- the operand of `sizeof` is not evaluated (§6.5.3.4p2)
  | .sizeofE e =>
    pure (.int (((qty dm σ e).map fun c => szNum dm σ.tags false c.ty).getD 0), m, {})
  | .sizeofT tn =>
    pure (.int (((ltyName σ.stags σ.tds tn).map (szNum dm σ.tags false)).getD 0), m, {})
  -- a compound literal of a block item: its object, which the block
  -- allocated (`Elab.litName`, §6.5.2.5p5), is initialized as by
  -- assignment with the value of the expression (§6.7.9p11, §6.5.16.1p2);
  -- the literal designates it, initialized (§6.5.2.5p4)
  | .compound tn [.mk [] (.expr x)] _ =>
    match σ.ids Elab.litName, ltyNameQ σ.stags σ.tds tn with
    | some (.obj _ _ p), some (t, _) => do
      let (_, m1, f) ← qstore dm σ t false (fun m => pure (.ptr p, m, {}))
        (ptrConvRun dm σ t (qty dm σ x) fun m => qrun m x >>= qconv dm σ (qty dm σ x))
        (fun _ m2 p v => do
          let m' ← pstore dm σ m2 t p (match t with
            | .int k => .int (dm.convert k v.toInt)
            | _ => v)
          let w ← lconv dm σ m' (some (.lv t false)) (.ptr p)
          pure (w, m')) m
      pure (.ptr p, m1, { f with pend := f.pend.drop 1 })
    | _, _ => pure (.int 0, m, {})
  | .alignofT tn =>
    pure (.int (((ltyName σ.stags σ.tds tn).map (szNum dm σ.tags true)).getD 0), m, {})
  | _ => pure (.int 0, m, {})

/-- The values of the arguments `args` of a call, for parameters of the
types `ps`: evaluated from left to right, unsequenced (§6.5p2,
§6.5.2.2p10), each converted as by assignment to the type of its
parameter (§6.5.2.2p7, §6.5.16.1p2); the memory after them, and their
accesses. -/
def qrunArgs (m : Mem) : List Ast.Expr → List CType → Except Err (List SV × Mem × BFoot)
  | a :: as, t :: ts =>
    qargsCons (qmap (ptrConvRun dm σ t (qty dm σ a) fun m => qrun m a >>= qconv dm σ (qty dm σ a))
      fun _ w => .ok (argConv dm t w))
      (fun m => qrunArgs m as ts) m
  | _, _ => pure ([], m, {})
end

/-- The value of an expression of the fragment, the memory after its
side effects and its accesses: what it evaluates to, converted as an
lvalue. -/
def qval (m : Mem) (e : Ast.Expr) : Except Err (SV × Mem × BFoot) :=
  qrun dm σ m e >>= qconv dm σ (qty dm σ e)

/-- Whether an expression is a call of a function that returns `void`,
with a prototype and arguments that may be
passed to its parameters (`vcallB`, `qtyArgs`, §6.5.2.2p1, p2): an
expression of type `void` (§6.5.2.2p5), which may only be evaluated as
a void expression (§6.3.2.2p1). -/
def vcallOk : Ast.Expr → Bool
  | .call f args => vcallB σ f (qty dm σ f) fun ps => qtyArgs dm σ args ps
  | _ => false

/-- Whether an expression of the fragment may be evaluated as a void
expression (§6.3.2.2p1): an expression of the fragment, or a call of a
function that returns `void` (`vcallOk`). -/
def discOk (e : Ast.Expr) : Bool := (qty dm σ e).isSome || vcallOk dm σ e

/-- An expression evaluated as a void expression, for its side effects
(§6.8.3p2, §6.5.17p2): a call discards its value, if any (`qcallD`, §6.5.2.2p5, §6.9.1p12); another
expression is evaluated as `qval` says. -/
def qdisc (m : Mem) : Ast.Expr → Except Err (SV × Mem × BFoot)
  | .call f args => callRun σ f (qty dm σ f) (fun m => qrun dm σ m f >>= qconv dm σ (qty dm σ f))
        (fun ps m => qrunArgs dm σ m args ps) true m
  | e => qval dm σ m e

/-- Only a call is a call of a function that returns `void`. -/
theorem vcallOk_not {e : Ast.Expr} (h : ∀ f args, e ≠ .call f args) :
    vcallOk dm σ e = false := by
  cases e with
  | call f args => exact absurd rfl (h f args)
  | _ => rfl

/-- An expression that is not a call is evaluated as a void expression as its value is (`qdisc`). -/
theorem qdisc_qval {e : Ast.Expr} (hn : ∀ f args, e ≠ .call f args) (m : Mem) :
    qdisc dm σ m e = qval dm σ m e := by
  cases e with
  | call f args => exact absurd rfl (hn f args)
  | _ => rfl

theorem voidArg_not {a : Ast.Expr} (h : ∀ tn e, a ≠ .cast tn e) : voidArg a = a := by
  cases a with
  | cast tn e => exact absurd rfl (h tn e)
  | _ => rfl

theorem qty_cast (tn : Ast.TypeName) (x : Ast.Expr) :
    qty dm σ (.cast tn x) = castCl σ tn (qty dm σ x) := by
  rw [qty]

theorem qty_callId (f : Ast.Expr) (args : List Ast.Expr) :
    qty dm σ (.call f args) = callCl σ f (qty dm σ f) fun ps => qtyArgs dm σ args ps := by
  rw [qty]

theorem qrun_cast (m : Mem) (tn : Ast.TypeName) (x : Ast.Expr) :
    qrun dm σ m (.cast tn x) =
      castRun dm σ tn (qty dm σ x) (fun m => qrun dm σ m x >>= qconv dm σ (qty dm σ x)) m := by
  rw [qrun]

theorem qrun_callId (m : Mem) (f : Ast.Expr) (args : List Ast.Expr) :
    qrun dm σ m (.call f args) =
      callRun σ f (qty dm σ f) (fun m => qrun dm σ m f >>= qconv dm σ (qty dm σ f))
        (fun ps m => qrunArgs dm σ m args ps) false m := by
  rw [qrun]

theorem vcallOk_callId (f : Ast.Expr) (args : List Ast.Expr) :
    vcallOk dm σ (.call f args) = vcallB σ f (qty dm σ f) fun ps => qtyArgs dm σ args ps := rfl

/-- A cast as the left operand of a comma operator: to `void`, its
operand is the void expression (§6.5.4p2, §6.3.2.2p1); to another type,
the cast is. -/
theorem discOk_voidArg_cast (tn : Ast.TypeName) (e : Ast.Expr) :
    discOk dm σ (voidArg (.cast tn e)) =
      if voidName tn then discOk dm σ e else (castCl σ tn (qty dm σ e)).isSome := by
  by_cases h : voidName tn = true
  · simp only [voidArg, h, ↓reduceIte]
  · simp only [voidArg, h, Bool.false_eq_true, ↓reduceIte, discOk, qty_cast, Bool.or_eq_left_iff_imp]
    intro hv; cases hv

theorem match_isSome (o o2 : Option Cl) :
    (match o, o2 with
      | some _, some cb => some (Cl.rv cb.vt)
      | _, _ => none) =
    (match o.isSome, o2 with
      | true, some cb => some (Cl.rv cb.vt)
      | _, _ => none) := by
  cases o <;> cases o2 <;> rfl

/-- The comma operator classifies its left operand as `voidArg` says,
as a void expression (`discOk`, §6.5.17p2). -/
theorem qty_comma (a b : Ast.Expr) : qty dm σ (.comma a b) =
    match discOk dm σ (voidArg a), qty dm σ b with
    | true, some cb => some (.rv cb.vt)
    | _, _ => none := by
  by_cases hx : ∃ tn f args, a = .cast tn (.call f args)
  · obtain ⟨tn, f, args, rfl⟩ := hx
    rw [qty.eq_11]
    by_cases hv : voidName tn = true
    · simp only [hv, ↓reduceIte, voidArg, discOk, vcallOk, qty_callId]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, voidArg, discOk, vcallOk, qty_cast,
        qty_callId, Bool.or_false]
  by_cases hc : ∃ tn e, a = .cast tn e
  · obtain ⟨tn, e, rfl⟩ := hc
    have hn : ∀ f args, e ≠ .call f args := fun f args h => hx ⟨tn, f, args, by rw [h]⟩
    rw [qty.eq_12 _ _ _ _ _ hn]
    by_cases hv : voidName tn = true
    · simp only [hv, ↓reduceIte, voidArg, discOk, vcallOk_not dm σ hn, Bool.or_false]
      exact match_isSome _ _
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, voidArg, discOk, vcallOk, qty_cast,
        Bool.or_false]
      exact match_isSome _ _
  by_cases hk : ∃ f args, a = .call f args
  · obtain ⟨f, args, rfl⟩ := hk
    rw [qty.eq_13]
    simp only [voidArg, discOk, vcallOk, qty_callId]
  have hn : ∀ f args, a ≠ .call f args := fun f args h => hk ⟨f, args, h⟩
  have hc' : ∀ tn e, a ≠ .cast tn e := fun tn e h => hc ⟨tn, e, h⟩
  rw [qty.eq_14 _ _ _ _ (fun tn f args h => hx ⟨tn, f, args, h⟩) (fun tn e h => hc ⟨tn, e, h⟩)
    (fun f args h => hk ⟨f, args, h⟩)]
  simp only [voidArg_not hc', discOk, vcallOk_not dm σ hn, Bool.or_false]
  exact match_isSome _ _

/-- The comma operator evaluates its left operand as `voidArg` says, as
a void expression (`qdisc`, §6.5.17p2). -/
theorem qrun_comma (m : Mem) (a b : Ast.Expr) : qrun dm σ m (.comma a b) = (do
    let (_, m1, fa) ← qdisc dm σ m (voidArg a)
    qseq fa (fun m => qrun dm σ m b >>= qconv dm σ (qty dm σ b)) m1) := by
  by_cases hx : ∃ tn f args, a = .cast tn (.call f args)
  · obtain ⟨tn, f, args, rfl⟩ := hx
    rw [qrun.eq_13]
    by_cases hv : voidName tn = true
    · simp only [hv, ↓reduceIte, voidArg, qdisc]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, voidArg, qdisc, qval, qrun_cast, qrun_callId]
  by_cases hc : ∃ tn e, a = .cast tn e
  · obtain ⟨tn, e, rfl⟩ := hc
    have hn : ∀ f args, e ≠ .call f args := fun f args h => hx ⟨tn, f, args, by rw [h]⟩
    rw [qrun.eq_14 _ _ _ _ _ _ hn]
    by_cases hv : voidName tn = true
    · simp only [hv, ↓reduceIte, voidArg, qdisc_qval dm σ hn, qval]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, voidArg, qdisc, qval, qrun_cast]
  by_cases hk : ∃ f args, a = .call f args
  · obtain ⟨f, args, rfl⟩ := hk
    rw [qrun.eq_15]
    simp only [voidArg, qdisc]
  have hn : ∀ f args, a ≠ .call f args := fun f args h => hk ⟨f, args, h⟩
  have hc' : ∀ tn e, a ≠ .cast tn e := fun tn e h => hc ⟨tn, e, h⟩
  rw [qrun.eq_16 _ _ _ _ _ (fun tn f args h => hx ⟨tn, f, args, h⟩) (fun tn e h => hc ⟨tn, e, h⟩)
    (fun f args h => hk ⟨f, args, h⟩)]
  simp only [voidArg_not hc', qdisc_qval dm σ hn, qval]

end safecc.Front.Sem
