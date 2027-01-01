-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Interp
import safecc.Front.Sem.Int
import safecc.Front.Sem.Effect
import safecc.Front.Sem.Cst
import safecc.Front.Sem.Qual
import safecc.Front.Headers
import safecc.Front.Elab.Basic

/-!
# The surface semantics of pointers, arrays, structures and unions

The fifth fragment of the surface semantics, which contains the first
(`safecc.Front.Sem.Int`): expressions without side effects whose
objects have integer, pointer, array, structure or union types, and
whose values are integers, pointers or the bytes of a structure or
union.
- An identifier designates an object (§6.5.1p2). An lvalue of array
  type is converted to a pointer to its first element (§6.3.2.1p3), one
  of integer or pointer type to the value it holds (§6.3.2.1p2).
- `&E` is a pointer to the object `E` designates (§6.5.3.2p3), `*E` the
  object a pointer points to (§6.5.3.2p4), and `E1[E2]` is `*(E1+E2)`
  (§6.5.2.1p2).
- A pointer plus or minus an integer points that many elements further
  in the same array object, or one past its last element (§6.5.6p8); an
  object that is not an array is an array of one element (§6.5.6p7). The
  difference of two pointers into the same array object is the
  difference of their subscripts (§6.5.6p9).
- `E.f` designates the member `f` of the structure or union `E`
  designates, and `E->f` the member of the one `E` points to
  (§6.5.2.3p3, p4): the object at the member's offset, which the
  implementation defines (§6.7.2.1p15–p17; the psABI's layout). It is
  `const`-qualified where `E` is or the member is declared so. The
  members of an anonymous structure or union are members of the
  structure or union that contains it (§6.7.2.1p13, `PEnv.member?`).
- Pointers into the same object compare by the order of their
  addresses (§6.5.8p5); pointers are equal where they point to the same
  place (§6.5.9p6).

The objects, the bytes of their values and the pointers into them are
those of the memory model of the core semantics (`safecc.C.Memory`): an
allocation is an object, and an array object is the allocation the
pointer's provenance names (TS 6010).
-/

namespace safecc.Front.Sem

open safecc.C

/-- A value of the fragment: an integer, a pointer, the bytes of a
structure or union (§6.2.6.1p4), or a value of a floating type, by its
encoding (§F.2, `safecc.Front.Sem.Float`). An lvalue evaluates to the
pointer to its object. -/
inductive SV where
  | int (x : Int)
  | ptr (p : Pointer)
  | agg (bs : List MemByte)
  | flt (k : FloatKind) (bits : Nat)
  /-- A value of character type that carries the byte it was read from, one of
  a pointer or an indeterminate one (`ByteTag`), with its number `x`, or 0 if
  it has none (§6.2.6.1p4, p5). Storing it in an object of character type
  copies the byte; any other use takes the number (`SV.num`). -/
  | byte (x : Int) (t : ByteTag)

/-- What an identifier denotes in the fifth fragment: an object of type
`t`, `const`-qualified or not, at `p`, an enumeration constant, a
function, or a typedef name. -/
inductive PDen where
  | obj (t : CType) (c : Qual) (p : Pointer)
  | enumC (v : Int)
  /-- A function `f` that returns `r` and has a prototype with the
  parameter types `ps` (§6.7.6.3p1, p5); or with `v` one that no declaration in scope gives a prototype, `T f()`
  (§6.7.6.3p14): `ps` is then empty. -/
  | fn (f : String) (r : CType) (ps : List CType) (v : Bool)
  /-- A typedef name for the type `t` with the qualifiers `c`
  (§6.7.8p3): an ordinary identifier (§6.2.3p1), which no expression
  designates. -/
  | tdef (t : CType) (c : Qual)

/-- The identifiers in scope (§6.2.1p4), and the structure and union
types. -/
structure PEnv where
  ids : String → Option PDen
  /-- The complete structure and union types, with their layout: the
  offsets of the members, the size and the alignment, which the
  implementation defines (§6.7.2.1p15–p17, §6.2.5p25; the psABI's). It
  is the layout the core semantics has. -/
  tags : TypeEnv := []
  /-- The qualifiers the member `f` of a structure or union type is
  declared with (§6.7.3). -/
  cq : CompositeKind → String → String → Qual := fun _ _ _ => {}
  /-- The return type of the function whose body is executed, to which
  a `return` statement converts its value (§6.8.6.4p3). -/
  ret : CType := .void
  /-- The structure and union tags in scope: the kind and the core tag of
  the type each declares (§6.2.3p1, §6.7.2.3p4, p7). -/
  stags : String → Option (CompositeKind × String) := fun _ => none
  /-- How many structure and union types the translation unit has
  declared before, in block scope or without a tag, and how many objects
  with static storage duration in block scope: each such declaration
  declares a new type (§6.7.2.3p5–p7), whose core tag its number makes
  unique (`Elab.blockTag`), or a new object (§6.2.4p3, §6.2.2p6), whose
  name its number makes unique (`Elab.statName`). -/
  ntag : Nat := 0
  /-- The tags declared in the innermost block (§6.2.1p4): a declaration
  of one of them there declares no new type (§6.7.2.3p4, p7). -/
  here : List String := []
  /-- What a call of each function does: from the values of the
  arguments and the memory, the value of the call and the memory when
  the function returns (§6.5.2.2p5, p10), or how the call fails. A call
  has no value (`none`) when the function returns `void` (§6.5.2.2p5,
  §6.8.6.4p1) or reaches the `}` that ends it, where using the value is
  undefined (§6.9.1p12). -/
  call : String → List SV → Mem → Except Err (Option SV × Mem) := fun _ _ _ => .error .unseq
  /-- The devices of the environment and what they answer (§5.1.2.1, §5.1.2.3p6): a volatile
  access at the address of a register goes to its device (`devAt`). By default there are
  none. Of the platform nothing but the devices, the accesses that they accept and the input has a meaning here. -/
  pf : Platform := {}
  /-- The bit-fields of the structure and union types (§6.7.2.1p9, p11, p16): for a
  type, its named bit-fields, each in the member of the core type that
  holds the run of bit-fields it belongs to, from a bit of that member,
  with its width and declared type (the psABI's layout, as
  `PEnv.defCore` lays it out). -/
  bits : List ((CompositeKind × String) × List Elab.BitField) := []
  /-- The flexible array members of the structure types (§6.7.2.1p18):
  for a type that has one, its name, its element type, whether it is
  declared `const` or `volatile` (§6.7.3), and its offset from the start of the structure, as `PEnv.defCore` lays it
  out. The core type has no member for it. -/
  flex : List ((CompositeKind × String) × (String × CType × Bool × Bool × Nat)) := []
  /-- The types of the functions of the program, by their names: the
  return type and the parameter types of each definition (§6.7.6.3p1,
  §6.9.1p2), which a call through a pointer to the function must have
  (§6.5.2.2p9). -/
  sigs : String → Option (CType × List CType) := fun _ => none
  /-- The objects with static storage duration that the blocks of the
  function whose body is executed declare (§6.2.4p3, §6.7.1p3), by their
  names (`Elab.statName`): the pointer to each, which is the same in
  every execution of its declaration, as the object lives during the
  whole execution of the program. -/
  stats : String → Option Pointer := fun _ => none
  /-- The objects of file scope that are in scope at the function whose body is
  executed (`PEnv.fileObjs`), each with its type, the qualifiers of that and its
  pointer: a declaration of the identifier with `extern` in a block denotes the
  object (§6.2.2p2, p4), also where an inner declaration hides it (§6.2.1p4). -/
  file : String → Option (CType × Qual × Pointer) := fun _ => none
  /-- The storage the implementation uses for each operation on floating
  types (`FpStore`): the dead objects it leaves behind. No value depends on
  it, nor whether the behaviour is defined (`fpRun_indep`, `fpRun_undef`). -/
  fst : FpStore := fun _ _ => none

/-- The objects among the identifiers in scope, each with its type, qualifiers
and pointer: at a function definition, those of file scope (`PEnv.file`). -/
def PEnv.fileObjs (σ : PEnv) (x : String) : Option (CType × Qual × Pointer) :=
  match σ.ids x with
  | some (.obj t c p) => some (t, c, p)
  | _ => none

/-- The typedef names in scope (§6.7.8p3): for each, the type it names
and the qualifiers of that type (§6.7.3). An identifier that an inner
declaration declares as something else is not one there (§6.2.1p4). -/
def PEnv.tds (σ : PEnv) (x : String) : Option (CType × Qual) :=
  match σ.ids x with
  | some (.tdef t c) => some (t, c)
  | _ => none

/-- The members of the structure or union type of the kind `k` and the
core tag `tag` as the source names them (§6.7.2.1p1, p9), in the order of
the members of the core type, which has the layout (`PEnv.tags`): for an
ordinary member, its name with its offset and its type; for a member of
the core type that holds a run of bit-fields (`Elab.isRunMember`), the
names of those bit-fields (`PEnv.bits`), with `none`. The members of an
anonymous structure or union (`Elab.isAnonMember`) are not among them
(§6.7.2.1p13, `PEnv.memberOf?`). `none` if the type is not complete. -/
def PEnv.srcFields (σ : PEnv) (k : CompositeKind) (tag : String) :
    Option (List (String × Option (Nat × CType))) :=
  (σ.tags.find? k tag).map fun ci => (ci.decl.members.zip ci.offsets).flatMap fun x =>
    if Elab.isRunMember x.1.name then
      (((σ.bits.lookup (k, tag)).getD []).filter (·.run == x.1.name)).map fun b => (b.name, none)
    else [(x.1.name, some (x.2, x.1.ty))]

/-- The names of the members of the structure or union type `t`, with at
most `n` types nested, as `PEnv.srcFields` has them: those of its
anonymous structures and unions among them (§6.7.2.1p13). -/
def PEnv.srcNames (σ : PEnv) : Nat → CType → List String
  | n + 1, .composite k tag =>
    match σ.srcFields k tag with
    | none => []
    | some fs => fs.flatMap fun x =>
      match x.2 with
      | some (_, t) => if Elab.isAnonMember x.1 then σ.srcNames n t else [x.1]
      | none => [x.1]
  | _, _ => []

/-- **The member `f` of the structure or union type of the kind `k` and
the core tag `tag`** (§6.5.2.3p3), with at most `n` types nested: `some
(some (o, t, c))` for an ordinary member of the type `t` at the offset
`o` from the start of the structure or union, with the qualifiers `c`
(§6.7.3); `some none` for a bit-field (§6.7.2.1p9) or a flexible array
member (§6.7.2.1p18, `PEnv.flex`), which are not ordinary members;
`none` if the type has no member `f`. The members of the type
(`PEnv.srcFields`) come first, the first of the name, then its
flexible array member; then those of its anonymous structures
and unions (§6.7.2.1p13: they are members of the type that contains
them), in the order of their declarations, at their offsets plus that
of the anonymous member, with the qualifiers of the anonymous member
too (§6.5.2.3p3). -/
def PEnv.memberOf? (σ : PEnv) : Nat → CompositeKind → String → String →
    Option (Option (Nat × CType × Qual))
  | 0, _, _, _ => none
  | n + 1, k, tag, f =>
    match σ.srcFields k tag with
    | none => none
    | some fs =>
      match fs.find? (·.1 == f) with
      | some (_, some (o, t)) => some (some (o, t, σ.cq k tag f))
      | some (_, none) => some none
      | none =>
        if ((σ.flex.lookup (k, tag)).map (·.1)) = some f then some none else
        fs.findSome? fun
        | (g, some (o, .composite k' tag')) =>
          if Elab.isAnonMember g then
            (σ.memberOf? n k' tag' f).map (·.map fun r => (o + r.1, r.2.1, (σ.cq k tag g).or r.2.2))
          else none
        | _ => none

/-- The ordinary member `f` of the structure or union type of the kind
`k` and the core tag `tag` (`PEnv.memberOf?`, §6.5.2.3p3, §6.7.2.1p13):
its offset, its type and its qualifiers (§6.7.3). -/
def PEnv.member? (σ : PEnv) (k : CompositeKind) (tag f : String) : Option (Nat × CType × Qual) :=
  match σ.memberOf? Elab.fuel k tag f with
  | some (some r) => some r
  | _ => none

/-- The flexible array member `f` of the structure type of the kind `k` and the core
tag `tag` (§6.7.2.1p18, `PEnv.flex`): its offset, the type of its elements and its
qualifiers (§6.7.3). -/
def PEnv.flexOf? (σ : PEnv) (k : CompositeKind) (tag f : String) : Option (Nat × CType × Qual) :=
  match σ.flex.lookup (k, tag) with
  | some (x, t, c, v, off) => if x = f then some (off, t, ⟨c, v⟩) else none
  | none => none

/-- The members depend on the types in scope only. -/
theorem memberOf_congr {σ σ' : PEnv} (ht : σ'.tags = σ.tags) (hq : σ'.cq = σ.cq)
    (hb : σ'.bits = σ.bits) (hf : σ'.flex = σ.flex) :
    ∀ n k tag f, σ'.memberOf? n k tag f = σ.memberOf? n k tag f
  | 0, _, _, _ => rfl
  | n + 1, k, tag, f => by
    simp only [PEnv.memberOf?, PEnv.srcFields, ht, hb, hq, hf, memberOf_congr ht hq hb hf n]

theorem member_congr {σ σ' : PEnv} (ht : σ'.tags = σ.tags) (hq : σ'.cq = σ.cq)
    (hb : σ'.bits = σ.bits) (hf : σ'.flex = σ.flex) : σ'.member? = σ.member? := by
  funext k tag f
  simp only [PEnv.member?, memberOf_congr ht hq hb hf]

/-- The layout of a structure type as the fragment has it: an offset for
each member; the members have distinct names (§6.2.3p1, §6.7p3); and
each member lies before the next, so that no two overlap (§6.7.2.1p15).
-/
def StructLayout (dm : DataModel) (E : TypeEnv) (ci : CompositeInfo) : Prop :=
  ci.offsets.length = ci.decl.members.length ∧ (ci.decl.members.map (·.name)).Nodup ∧
  ∀ (i j : Nat) (a b : Member × Nat), (ci.decl.members.zip ci.offsets)[i]? = some a →
    (ci.decl.members.zip ci.offsets)[j]? = some b → i < j →
    a.2 + (sizeAlign dm E a.1.ty).elim 0 (·.1) ≤ b.2

/-- The types of the values the functions of the fragment take and
return (§6.5.2.2p4, §6.8.6.4p3): the scalar types of the fragment, and
structure and union types, whose values are the bytes of their objects
(§6.2.6.1p4). -/
def valTy : CType → Bool
  | .int _ | .pointer .. | .composite .. => true
  | .float k => fragFlt k
  | _ => false

/-- Whether a type is a function type (§6.2.5p20). -/
def funTy : CType → Bool
  | .function .. => true
  | _ => false

mutual
/-- The object types of the fragment, for the structure and union types
`E`: integer types, the floating types `fragFlt`, pointers to them or to `void`, qualified or
not, or to an array of unknown size of them (`flexTy`), and unqualified pointers to a function type of the fragment
(`fnTy`; a function type has no qualifiers, §6.7.3p9) (§6.2.5p19, p20,
p28),
arrays of a known positive length of them, and complete structure and
union types (§6.2.5p20). `void` itself is not one: it is an incomplete
type that cannot be completed (§6.2.5p19), so that no object has it, and
a pointer to it can be neither dereferenced to an lvalue (§6.5.3.2p4)
nor added to (§6.5.6p2). A function type is no object type (§6.2.5p1):
a pointer to a function is not dereferenced to an lvalue (§6.5.3.2p4)
nor moved (§6.5.6p2). -/
def objTy (E : TypeEnv) : CType → Bool
  | .int _ => true
  | .pointer q t => t == .void || objTy E t || flexTy E t || q == {} && fnTy E t
  | .array t n => n != 0 && objTy E t
  | .composite k tag => (E.find? k tag).isSome
  | .float k => fragFlt k
  | _ => false

/-- Whether `t` is an array type of unknown size (§6.2.5p22, §6.7.6.2p4), as that of a
flexible array member (§6.7.2.1p18), with elements of an object type of the fragment
(`objTy`). An lvalue of such a type is converted to a pointer to the first element
(§6.3.2.1p3); its size is not known (§6.5.3.4p1). A parameter declared with such a type,
which a typedef name may name, is a pointer to the elements (§6.7.6.3p7), and an initializer
completes the type of an object (§6.7.9p22). -/
def flexTy (E : TypeEnv) : CType → Bool
  | .array t 0 => objTy E t
  | _ => false

/-- The function types of the fragment, for the structure and union
types `E`, to which a pointer to a function may point (§6.2.5p20): without
a prototype, `T ()`, whose parameters are not known (§6.7.6.3p14), or with
one (§6.7.6.3p1), without `, ...` or with a last parameter in
its place (`argsTy`, §6.7.6.3p9), of at most eight
parameters, of object types of the fragment of which the values are
passed (`valTy`, §6.5.2.2p4), returning `void` or such a type
(§6.9.1p3). -/
def fnTy (E : TypeEnv) : CType → Bool
  | .function r ps v => (!v || ps.isEmpty) && decide (ps.length ≤ 8) &&
      (r == .void || valTy r && objTy E r) && parTys E ps
  | _ => false

/-- The parameter types of a function type of the fragment (`fnTy`):
object types of the fragment whose values are passed (§6.5.2.2p4,
§6.7.6.3p4). -/
def parTys (E : TypeEnv) : List CType → Bool
  | [] => true
  | t :: ts => valTy t && objTy E t && parTys E ts
end

/-- Only a function type is a function type of the fragment. -/
theorem fnTy_fun {E : TypeEnv} {t : CType} (h : fnTy E t = true) :
    ∃ r ps v, t = .function r ps v ∧ ps.length ≤ 8 ∧ (r = .void ∨ valTy r = true ∧ objTy E r = true) ∧
      parTys E ps = true ∧ (v = true → ps = []) := by
  cases t with
  | function r ps v =>
    simp only [fnTy, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.or_eq_true,
      beq_iff_eq, List.isEmpty_iff] at h
    obtain ⟨⟨⟨hv, h8⟩, hr⟩, hp⟩ := h
    exact ⟨r, ps, v, rfl, h8, hr, hp, fun h => hv.resolve_left (by simp [h])⟩
  | _ => simp [fnTy] at h

/-- The types a typedef name may name that need not be of the fragment
where it is declared, as a structure or union type in them is not complete
there (§6.2.5p22, §6.7.2.3p3): a structure or union type, a pointer to
such a type or to a function (§6.2.5p20), and a function
type without `, ...`, not qualified (§6.7.3p9), whose parameters
and result may be of such pointer types (§6.7.6.3p4, p12). Where the
typedef name is used, the type is of the fragment, or the use is not. -/
def incTd : CType → Qual → Bool
  | .composite .., _ => true
  | .pointer _ (.composite ..), _ | .pointer _ (.function ..), _ => true
  | .function _ _ false, c => c == {}
  | _, _ => false

/-- Whether `t` is an object type of the fragment (`objTy`) or an array type of
unknown size (`flexTy`), to which a pointer may point (§6.2.5p20). A pointer to an array of
unknown size may be dereferenced (§6.5.3.2p4), but not moved, as its elements have no size
(§6.5.6p2). -/
def opTy (E : TypeEnv) (t : CType) : Bool := objTy E t || flexTy E t

/-- The types a typedef name of the fragment may name (§6.7.8p3), for the
structure and union types `E`: object types of the fragment, and function
types of the fragment (`fnTy`), which are not qualified
(§6.7.3p9); those which may become such types when a structure or union
type is completed (`incTd`); and array types of unknown size (`flexTy`). -/
def tdTy (E : TypeEnv) (t : CType) (c : Qual) : Bool :=
  objTy E t || fnTy E t && c == {} || incTd t c || flexTy E t

/-- A function type is no object type (§6.2.5p1). -/
theorem fnTy_objTy {E : TypeEnv} {t : CType} (h : fnTy E t = true) : objTy E t = false := by
  obtain ⟨r, ps, v, rfl, -⟩ := fnTy_fun h
  rfl

/-- The pointer types of the fragment (`objTy`): a pointer
to `void`, an object type of the fragment or an array of unknown size (`opTy`), or an
unqualified pointer to a function type of the fragment (§6.2.5p20). -/
theorem objTy_ptr {E : TypeEnv} {q : Quals} {t : CType} :
    objTy E (.pointer q t) = true ↔
      (t = .void ∨ opTy E t = true) ∨ (q = {} ∧ fnTy E t = true) := by
  simp only [objTy, opTy, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]

theorem opTy_of {E : TypeEnv} {t : CType} (h : objTy E t = true) : opTy E t = true := by
  simp [opTy, h]

/-- An array type of unknown size is no function type (§6.2.5p1, p20). -/
theorem flexTy_funTy {E : TypeEnv} {t : CType} (h : flexTy E t = true) : funTy t = false := by
  cases t <;> simp_all [flexTy, funTy]

/-- An object type is not a function type (§6.2.5p1). -/
theorem objTy_funTy {E : TypeEnv} {t : CType} (h : objTy E t = true) : funTy t = false := by
  cases t <;> simp_all [objTy, funTy]

theorem opTy_funTy {E : TypeEnv} {t : CType} (h : opTy E t = true) : funTy t = false := by
  simp only [opTy, Bool.or_eq_true] at h
  exact h.elim objTy_funTy flexTy_funTy

/-- A pointer type of the fragment to a type that is not a function
type points to `void`, an object type of the fragment or an array of unknown size. -/
theorem objTy_ptr_nfun {E : TypeEnv} {q : Quals} {t : CType} (h : objTy E (.pointer q t) = true)
    (hf : funTy t = false) : t = .void ∨ opTy E t = true := by
  rcases objTy_ptr.1 h with h | ⟨-, h⟩
  · exact h
  · cases t <;> simp_all [fnTy, funTy]

/-- `objTy_ptr_nfun` as a test. -/
theorem objTy_ptr_old {E : TypeEnv} {q : Quals} {t : CType} (h : objTy E (.pointer q t) = true)
    (hf : funTy t = false) : (t == .void || opTy E t) = true := by
  rcases objTy_ptr_nfun h hf with rfl | h2 <;> simp [*]

/-- A structure or union type that a pointer of the fragment points to is complete, an
object type of the fragment. -/
theorem objTy_ptr_comp {E : TypeEnv} {q : Quals} {k : CompositeKind} {tag : String}
    (h : objTy E (.pointer q (.composite k tag)) = true) :
    (CType.composite k tag == .void || objTy E (.composite k tag)) = true := by
  simpa [opTy, flexTy] using objTy_ptr_old h rfl

/-- How an expression of the fragment is classified: an lvalue that
designates an object of type `t` with the qualifiers `c` (§6.3.2.1p1,
§6.7.3), or a value of type `t`. -/
inductive Cl where
  | lv (t : CType) (c : Qual)
  | rv (t : CType)

/-- Whether an object of type `t` with the qualifiers `c` may be
designated by an lvalue of the fragment: a volatile one only where the
accesses to it (§6.7.3p7) are to an object of integer, pointer or floating type (`vty`), or
it is an array or a structure or union, whose elements and members are
accessed (§6.7.3p9, §6.5.2.3p3). For a volatile `long double` see `ldFree`. -/
def volTy : CType → Qual → Bool
  | .int _, _ | .pointer .., _ | .composite .., _ | .float _, _ => true
  | .array t _, c => volTy t c
  | _, c => !c.volatile

theorem volTy_none {t : CType} {c : Qual} (h : c.volatile = false) : volTy t c = true := by
  fun_induction volTy t c <;> simp_all

/-- Whether an object of type `t`, volatile if `vq`, is a volatile `long double`, which the
implementation accesses in two halves (§6.7.3p7, implementation-defined). -/
def ldVol : CType → Bool → Bool
  | .float .longDouble, vq => vq
  | _, _ => false

@[simp] theorem ldVol_nv {t : CType} : ldVol t false = false := by unfold ldVol; split <;> rfl

@[simp] theorem ldVol_int {k : IntKind} {vq : Bool} : ldVol (.int k) vq = false := rfl
@[simp] theorem ldVol_ptr {q : Quals} {t : CType} {vq : Bool} : ldVol (.pointer q t) vq = false := rfl
@[simp] theorem ldVol_arr {t : CType} {n : Nat} {vq : Bool} : ldVol (.array t n) vq = false := rfl
@[simp] theorem ldVol_agg {k : CompositeKind} {tag : String} {vq : Bool} : ldVol (.composite k tag) vq = false := rfl

theorem ldVol_some {t : CType} {vq : Bool} (h : ldVol t vq = true) : t = .float .longDouble ∧ vq = true := by
  unfold ldVol at h
  split at h
  · exact ⟨rfl, h⟩
  · cases h

/-- Whether an lvalue that designates an object of type `t`, volatile if `vq`, is of the
fragment: the implementation evaluates the lvalue of a volatile `long double` once for each half that it
reads, so its evaluation must have no side effect (§5.1.2.3p2), as `free` says. -/
def ldFree (t : CType) (vq free : Bool) : Bool := !ldVol t vq || free

/-- The type of the value of an expression: an lvalue of array type is
converted to a pointer to the first element (§6.3.2.1p3), another to the
value of its object (§6.3.2.1p2). -/
def Cl.vt : Cl → CType
  | .lv (.array t _) c => .pointer c.quals t
  | .lv t _ => t
  | .rv t => t

/-- The structure or union whose member `E.f` (`arrow` false) or `E->f`
(`arrow` true) designates, for an `E` of the classification `c`, and
its qualifiers (§6.5.2.3p1–p4). -/
def Cl.base (arrow : Bool) (c : Cl) : Option (CType × Qual) :=
  if arrow then
    match c.vt with
    | .pointer q t => some (t, .of q)
    | _ => none
  else
    match c with
    | .lv t q => some (t, q)
    | .rv _ => none

variable (dm : DataModel) (σ : PEnv)

/-- `sizeof` of an object type of the fragment (§6.5.3.4p2). -/
def szOf (E : TypeEnv) (t : CType) : Nat := ((sizeAlign dm E t).map (·.1)).getD 0

/-- `ptrdiff_t` (§7.19p2). -/
def pdKind : IntKind := Front.ptrKind dm

/-- `size_t` (§7.19p2), the type of the result of `sizeof` and `_Alignof`
(§6.5.3.4p5): the unsigned integer type of the size of a pointer, as
`<stddef.h>` defines it. -/
def szKind : IntKind := (Front.ptrKind dm).toUnsigned

/-- The classification of an expression of the fragment, or `none` for
an expression outside it. The integer operators are those of the first
fragment (`ty`), on operands whose values are integers. A pointer is
moved by an integer, and two pointers are subtracted, only where they
point to an object type of the fragment, not to `void` (§6.5.6p2, p3).
Two pointers to functions are not compared here (§6.5.8p2: only
pointers to object types are ordered). An lvalue of a volatile type is
not of this fragment: reading it is a side effect (§5.1.2.3p2). -/
def pty : Ast.Expr → Option Cl
  | .const (.int v k) => if dm.inRange k v then some (.rv (.int k)) else none
  | .const (.char v k) => if dm.inRange k v then some (.rv (.int k)) else none
  | .ident x =>
    if reserved x then none
    else match σ.ids x with
      | some (.obj t c _) => if objTy σ.tags t && !c.volatile then some (.lv t c) else none
      | some (.enumC v) => if dm.inRange .int v then some (.rv (.int .int)) else none
      | _ => none
  | .paren e => pty e
  | .unary op e =>
    match pty e with
    | some c =>
      if op = "&" then
        match c with
        | .lv t q => some (.rv (.pointer q.quals t))
        | .rv _ => none
      else if op = "*" then
        match c.vt with
        | .pointer q t => if objTy σ.tags t && !q.volatile then some (.lv t (.of q)) else none
        | _ => none
      else match c.vt with
        | .int k =>
          if op = "+" ∨ op = "-" ∨ op = "~" then some (.rv (.int (dm.promote k)))
          else if op = "!" then some (.rv (.int .int))
          else none
        | _ => none
    | none => none
  | .index a i =>
    match pty a, pty i with
    | some ca, some ci =>
      match ca.vt, ci.vt with
      | .pointer q t, .int _ | .int _, .pointer q t =>
        if objTy σ.tags t && !q.volatile then some (.lv t (.of q)) else none
      | _, _ => none
    | _, _ => none
  | .binary op a b =>
    match pty a, pty b with
    | some ca, some cb =>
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
        else none
      | .int _, .pointer q t =>
        if op = .add then
          if objTy σ.tags t then some (.rv (.pointer q t)) else none
        else none
      | .pointer _ ta, .pointer _ tb =>
        if ta ≠ tb then none
        else if op = .sub then
          if objTy σ.tags ta then some (.rv (.int (pdKind dm))) else none
        else if (cmpOf op).isSome && !funTy ta then some (.rv (.int .int))
        else none
      | _, _ => none
    | _, _ => none
  | .cond c a b =>
    match pty c, pty a, pty b with
    | some cc, some ca, some cb =>
      match cc.vt, ca.vt, cb.vt with
      | .int _, .int ka, .int kb => some (.rv (.int (dm.commonKind ka kb)))
      | _, _, _ => none
    | _, _, _ => none
  | .comma a b =>
    match pty a, pty b with
    | some _, some cb => some (.rv cb.vt)
    | _, _ => none
  | .member e arrow f =>
    match pty e with
    | some c =>
      match c.base arrow with
      | some (.composite k tag, q) =>
        match σ.member? k tag f with
        | some (_, t, c) => if objTy σ.tags t && !(q.or c).volatile then some (.lv t (q.or c)) else none
        | none => none
      | _ => none
    | none => none
  | _ => none

/-- The integer of a value, or `0`. -/
def SV.toInt : SV → Int
  | .int x => x
  | .byte x _ => x
  | _ => 0

/-- A value used as a number, by an operator or by a conversion to a type
that is no character type (§6.3.1.1p2, §6.3.1.3): what it carries is gone.
The number of an indeterminate byte is unspecified (§6.2.6.1p5, §3.19.3);
here using it is undefined. -/
def SV.num : SV → Except UB SV
  | .byte x (.prov _) => pure (.int x)
  | .byte _ .indet => throw .uninitialized
  | v => pure v

/-- The value `v` converted to the integer type `k` (§6.3.1.3), where `v`
carries a byte only if `k` is a character type: that keeps it. -/
def SV.conv (dm : DataModel) (k : IntKind) : SV → SV
  | .byte x t => .byte (dm.convert k x) t
  | v => .int (dm.convert k v.toInt)

/-- The conversion of a value to the integer type `k` (§6.3.1.3), where a
character type keeps the byte it may carry. -/
def SV.convTo (dm : DataModel) (k : IntKind) (v : SV) : Except UB SV :=
  (if k.isChar then .ok v else v.num).bind fun w => .ok (w.conv dm k)

/-- The value of the integer type `k` that the bytes `bs` represent
(§6.2.6.1p4, §6.2.6.2): of a character type, it carries the byte, if that is
one of a pointer or indeterminate (§6.2.6.1p5, §6.5p7). -/
def decodeSV (dm : DataModel) (k : IntKind) (bs : List MemByte) : Except UB SV :=
  match (if k.isChar then Mem.byteTag dm k bs else none) with
  | some (x, t) => pure (.byte x t)
  | none => .int <$> Mem.decodeInt dm k bs

/-- The value of the object of integer type `k` at `p` (§6.3.2.1p2). -/
def readSV (m : Mem) (k : IntKind) (p : Pointer) : Except UB SV := do
  let bs ← m.loadBytes p (dm.sizeOf k) (dm.sizeOf k)
  decodeSV dm k bs

/-- The pointer of a value, or the null pointer. -/
def SV.toPtr : SV → Pointer
  | .ptr p => p
  | _ => .null

theorem sizeAlign_flt (dm : DataModel) (E : TypeEnv) (k : FloatKind) :
    sizeAlign dm E (.float k) = some (fltSize k, fltSize k) := by cases k <;> rfl

/-- The encoding of a floating value, or `0`. -/
def SV.toBits : SV → Nat
  | .flt _ b => b
  | _ => 0

/-- The encoding that the bytes `bs` of an object of the floating type `k` are,
the lowest first (§6.2.6.1p4, §F.2). Reading a byte that is indeterminate is
undefined, as for an integer. A `long double` is copied by its bytes, which
keep what they are of (`docs/planning/03-semantics.md`, "Values that carry a
byte"), so reading one that has a byte of a pointer is undefined here: C17
makes it so only where the bytes are a trap representation (§6.2.6.1p5). -/
def decodeFlt (k : FloatKind) (bs : List MemByte) : Except UB Nat := do
  let vs ← Mem.byteValues bs
  if k = .longDouble ∧ bs ≠ Mem.encodeInt 16 (Mem.leValue vs) then throw .uninitialized
  return Mem.leValue vs

/-- An encoding is read back from its bytes. -/
theorem decodeFlt_enc {k : FloatKind} {b : Nat} (hb : b < 2 ^ (8 * fltSize k)) :
    decodeFlt k (Mem.encodeInt (fltSize k) b) = .ok b := by
  have h256 : (256 : Nat) ^ fltSize k = 2 ^ (8 * fltSize k) := by rw [Nat.pow_mul]
  have hn : ((b : Int) % (2 : Int) ^ (8 * fltSize k)).toNat = b := by
    rw [show (2 : Int) ^ (8 * fltSize k) = ((2 ^ (8 * fltSize k) : Nat) : Int) by push_cast; rfl,
      ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt hb]
  have hv : Mem.byteValues (Mem.encodeInt (fltSize k) b) = .ok (Mem.leBytes (fltSize k) b) := by
    unfold Mem.encodeInt; rw [hn]; exact Mem.byteValues_map _ _
  have hl : Mem.leValue (Mem.leBytes (fltSize k) b) = b := by
    rw [Mem.leValue_leBytes, h256, Nat.mod_eq_of_lt hb]
  unfold decodeFlt
  simp only [hv, bind, Except.bind, hl]
  split
  · rename_i h; obtain ⟨rfl, h⟩ := h; exact absurd rfl h
  · rfl

/-- The value of the floating object at `p` (§6.3.2.1p2, `decodeFlt`). -/
def readFlt (m : Mem) (k : FloatKind) (p : Pointer) : Except UB Nat := do
  let bs ← m.loadBytes p (fltSize k) (fltSize k)
  decodeFlt k bs

/-- The value of the pointer object at `p` (§6.3.2.1p2): its bytes, read
as a pointer (§6.2.6.1p5). -/
def readPtr (m : Mem) (p : Pointer) : Except UB Pointer := do
  let bs ← m.loadBytes p dm.sizeofPointer dm.sizeofPointer
  m.decodePtr bs

/-- Whether a volatile access of `n` bytes at `p` goes to a register of a device (§6.7.3p7): `p`
points to no object, but was made from an integer, which is implementation-defined (§6.3.2.3p5),
and the devices accept such an access at its address (`Interp.inDevice`). It is an access of the
processor, of at most the size of a register (`Interp.isDeviceAccess`): the two of a 64-bit
integer on a target of 32 bits (`Interp.accessEvents`) reach no device. -/
def devAt (p : Pointer) (n : Nat) : Bool :=
  p.prov == .empty && decide (n ≤ dm.sizeofPointer) && Interp.inDevice σ.pf p.addr n

/-- What a volatile read of the integer type `k` at `p` finds in the register of a device
(§6.7.3p7): the bits that the device answers after the accesses so far, as a value of
the type. An address that is not aligned for the type is undefined (§6.3.2.3p7), and so
are bits that are no value of `_Bool` (§6.2.6.1p5). -/
def readDev (m : Mem) (k : IntKind) (p : Pointer) : Except UB SV :=
  if p.addr % dm.sizeOf k ≠ 0 then throw .misaligned
  else
    let n := Interp.deviceBits σ.pf m.events.reverse p.addr (dm.sizeOf k)
    if k = .bool then (if n ≤ 1 then pure (.int n) else throw .uninitialized) else pure (.int (dm.convert k n))

/-- The value of the volatile object of the integer type `k` at `p` (§6.3.2.1p2), which is a
register of a device or lies in memory. -/
def readVol (m : Mem) (k : IntKind) (p : Pointer) : Except UB SV :=
  if devAt dm σ p (dm.sizeOf k) then readDev dm σ m k p else readSV dm m k p

/-- Lvalue conversion (§6.3.2.1p2, p3) of what an expression of the
classification `c` evaluates to. -/
def lconv (m : Mem) : Option Cl → SV → Except UB SV
  | some (.lv (.int k) q), v => do
    -- the access to a volatile object is observed with its number (`vrdMem`)
    if q.volatile then (do let w ← readVol dm σ m k v.toPtr; let _ ← w.num; pure w) else readSV dm m k v.toPtr
  | some (.lv (.pointer ..) _), v => .ptr <$> readPtr dm m v.toPtr
  | some (.lv (.float k) _), v => .flt k <$> readFlt m k v.toPtr
  | some (.lv (.composite k tag) _), v =>
    match sizeAlign dm σ.tags (.composite k tag) with
    | some (n, a) => .agg <$> m.loadBytes v.toPtr n a
    | none => pure v
  | _, v => pure v

/-- Lvalue conversion of an operand that is used as a number, or that is a
pointer (`SV.num`). -/
def lconvN (m : Mem) (c : Option Cl) (v : SV) : Except UB SV := lconv dm σ m c v >>= SV.num

/-- `p + n` for a pointer `p` to objects of type `t` (§6.5.6p8). A pointer that was made from an integer and points to
no object, as to a register of a device, moves like the integer (`Mem.move`). -/
def padd (m : Mem) (t : CType) (p : Pointer) (n : Int) : Except UB SV :=
  .ptr <$> m.move (8 * dm.sizeofPointer) p n (szOf dm σ.tags t)

/-- `p - q` for pointers to objects of type `t` (§6.5.6p9): the
difference of the subscripts, which has to be a value of `ptrdiff_t`.
As GCC and Clang, the implementation also takes the distance in bytes
and the size of an element to be values of `ptrdiff_t`: a limit of the
implementation (§5.2.4.1, §4p6), past which the difference is undefined. -/
def pdiff (m : Mem) (t : CType) (p q : Pointer) : Except UB SV := do
  if ¬(dm.inRange (pdKind dm) ((p.addr : Int) - q.addr) ∧ dm.inRange (pdKind dm) (szOf dm σ.tags t)) then
    throw .ptrDiffOverflow
  let d ← m.dist p q (szOf dm σ.tags t)
  if dm.inRange (pdKind dm) d then pure (.int d) else throw .ptrDiffOverflow

/-- The comparison `op` of two pointers (§6.5.8p5, §6.5.9p6). -/
def pcmp (m : Mem) (op : DataModel.CmpOp) (p q : Pointer) : Except UB SV :=
  match op with
  | .eq => (fun b => .int (bit b)) <$> m.ptrEq p q
  | .ne => (fun b => .int (bit !b)) <$> m.ptrEq p q
  | op => (fun (a, b) => .int (DataModel.cmp op a b)) <$> m.order p q

/-- What an expression of the fragment evaluates to in memory `m`: the
pointer to the object an lvalue designates, or a value; or the undefined
behaviour of its evaluation. The operands of an operator are evaluated
from left to right, each converted as an lvalue (`lconvN`; the last operand
of a comma keeps the byte it may carry, `lconv`); the integer
operators are those of `val` (§6.5.3.3, §6.5.5 to §6.5.15, §6.5.17). -/
def ev (m : Mem) : Ast.Expr → Except UB SV
  | .const (.int v _) => pure (.int v)
  | .const (.char v _) => pure (.int v)
  | .ident x =>
    match σ.ids x with
    | some (.obj _ _ p) => pure (.ptr p)
    | some (.enumC v) => pure (.int v)
    | _ => pure (.int 0)
  | .paren e => ev m e
  | .unary op e =>
    if op = "&" then ev m e
    else do
      let v ← (ev m e >>= lconvN dm σ m (pty dm σ e))
      if op = "*" then pure v
      else
        let x := v.toInt
        let k := dm.promote (match (pty dm σ e).map Cl.vt with
          | some (.int k) => k
          | _ => .int)
        if op = "-" then .int <$> dm.neg k (dm.convert k x)
        else if op = "~" then pure (.int (dm.bnot k (dm.convert k x)))
        else if op = "!" then pure (.int (bit (x == 0)))
        else pure (.int (dm.convert k x))
  | .index a i => do
    let va ← (ev m a >>= lconvN dm σ m (pty dm σ a))
    let vi ← (ev m i >>= lconvN dm σ m (pty dm σ i))
    match (pty dm σ a).map Cl.vt with
    | some (.pointer _ t) => padd dm σ m t va.toPtr vi.toInt
    | _ =>
      match (pty dm σ i).map Cl.vt with
      | some (.pointer _ t) => padd dm σ m t vi.toPtr va.toInt
      | _ => pure (.int 0)
  | .binary op a b => do
    let ta := ((pty dm σ a).map Cl.vt).getD (.int .int)
    let tb := ((pty dm σ b).map Cl.vt).getD (.int .int)
    let va ← (ev m a >>= lconvN dm σ m (pty dm σ a))
    match ta, tb with
    | .pointer _ t, .int _ =>
      let vb ← (ev m b >>= lconvN dm σ m (pty dm σ b))
      if op = .add then padd dm σ m t va.toPtr vb.toInt else padd dm σ m t va.toPtr (-vb.toInt)
    | .int _, .pointer _ t =>
      let vb ← (ev m b >>= lconvN dm σ m (pty dm σ b))
      padd dm σ m t vb.toPtr va.toInt
    | .pointer _ t, .pointer _ _ =>
      let vb ← (ev m b >>= lconvN dm σ m (pty dm σ b))
      match cmpOf op with
      | some cop => pcmp m cop va.toPtr vb.toPtr
      | none => pdiff dm σ m t va.toPtr vb.toPtr
    | _, _ =>
      let ka := match ta with | .int k => k | _ => .int
      let kb := match tb with | .int k => k | _ => .int
      let k := dm.commonKind ka kb
      let x := va.toInt
      match op with
      | .land =>
        if x == 0 then pure (.int 0) else do
          let vb ← (ev m b >>= lconvN dm σ m (pty dm σ b))
          pure (.int (bit (vb.toInt != 0)))
      | .lor =>
        if x == 0 then do
          let vb ← (ev m b >>= lconvN dm σ m (pty dm σ b))
          pure (.int (bit (vb.toInt != 0)))
        else pure (.int 1)
      | op => do
        let vb ← (ev m b >>= lconvN dm σ m (pty dm σ b))
        let y := vb.toInt
        match arithOf op, cmpOf op with
        | some aop, _ =>
          if aop.isShift then
            .int <$> dm.arith aop (dm.promote ka) (dm.convert (dm.promote ka) x)
              (dm.convert (dm.promote kb) y)
          else .int <$> dm.arith aop k (dm.convert k x) (dm.convert k y)
        | none, some cop => pure (.int (DataModel.cmp cop (dm.convert k x) (dm.convert k y)))
        | none, none => pure (.int 0)
  | .cond c a b => do
    let ka := match (pty dm σ a).map Cl.vt with | some (.int k) => k | _ => .int
    let kb := match (pty dm σ b).map Cl.vt with | some (.int k) => k | _ => .int
    let k := dm.commonKind ka kb
    let vc ← (ev m c >>= lconvN dm σ m (pty dm σ c))
    if vc.toInt != 0 then do
      let va ← (ev m a >>= lconvN dm σ m (pty dm σ a))
      return .int (dm.convert k va.toInt)
    else do
      let vb ← (ev m b >>= lconvN dm σ m (pty dm σ b))
      return .int (dm.convert k vb.toInt)
  | .comma a b => do
    let _ ← (ev m a >>= lconv dm σ m (pty dm σ a))
    ev m b >>= lconv dm σ m (pty dm σ b)
  | .member e arrow f => do
    let r ← (if arrow then ev m e >>= lconv dm σ m (pty dm σ e) else ev m e)
    match (pty dm σ e).bind (Cl.base arrow) with
    | some (.composite k tag, _) =>
      match σ.member? k tag f with
      | some (o, _) =>
        pure (.ptr { r.toPtr with addr := (r.toPtr.addr + o) % 2 ^ (8 * dm.sizeofPointer) })
      | none => pure (.int 0)
    | _ => pure (.int 0)
  | _ => pure (.int 0)

/-- The value of an expression of the fragment in memory `m`: what it
evaluates to, converted as an lvalue. -/
def pval (m : Mem) (e : Ast.Expr) : Except UB SV := ev dm σ m e >>= lconv dm σ m (pty dm σ e)

theorem pval_def (m : Mem) (e : Ast.Expr) :
    (ev dm σ m e >>= lconv dm σ m (pty dm σ e)) = pval dm σ m e := rfl

/-- An evaluation by `r` whose value is used as a number, or is a pointer
(`SV.num`). -/
def numR (r : Mem → Except UB SV) (m : Mem) : Except UB SV := (r m).bind SV.num

theorem pvalN_def (m : Mem) (e : Ast.Expr) :
    (ev dm σ m e >>= lconvN dm σ m (pty dm σ e)) = numR (fun m => pval dm σ m e) m := by
  unfold lconvN
  cases h : ev dm σ m e <;> simp only [numR, pval, h] <;> rfl

/-- The identifiers, the return type and the calls of `σ`, with the
structure and union tags and types of `τ`. -/
def PEnv.withTy (σ τ : PEnv) : PEnv :=
  { σ with tags := τ.tags, cq := τ.cq, stags := τ.stags, ntag := τ.ntag, here := τ.here,
           bits := τ.bits, flex := τ.flex }

@[simp] theorem PEnv.withTy_self (σ : PEnv) : σ.withTy σ = σ := rfl

@[simp] theorem PEnv.withTy_ids (σ τ : PEnv) : (σ.withTy τ).ids = σ.ids := rfl
@[simp] theorem PEnv.withTy_ret (σ τ : PEnv) : (σ.withTy τ).ret = σ.ret := rfl
@[simp] theorem PEnv.withTy_call (σ τ : PEnv) : (σ.withTy τ).call = σ.call := rfl
@[simp] theorem PEnv.withTy_tags (σ τ : PEnv) : (σ.withTy τ).tags = τ.tags := rfl
@[simp] theorem PEnv.withTy_cq (σ τ : PEnv) : (σ.withTy τ).cq = τ.cq := rfl
@[simp] theorem PEnv.withTy_stags (σ τ : PEnv) : (σ.withTy τ).stags = τ.stags := rfl
@[simp] theorem PEnv.withTy_ntag (σ τ : PEnv) : (σ.withTy τ).ntag = τ.ntag := rfl
@[simp] theorem PEnv.withTy_here (σ τ : PEnv) : (σ.withTy τ).here = τ.here := rfl
@[simp] theorem PEnv.withTy_bits (σ τ : PEnv) : (σ.withTy τ).bits = τ.bits := rfl
@[simp] theorem PEnv.withTy_flex (σ τ : PEnv) : (σ.withTy τ).flex = τ.flex := rfl

end safecc.Front.Sem
