-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.ImplDefined

/-!
# C types and object layout

This module defines the types of the elaborated core language (C17 §6.2.5),
composite (struct and union) definitions, and their layout: `sizeof` and
`_Alignof` (§6.5.3.4) and member offsets (§6.7.2.1).

Layout follows the RISC-V psABI. Scalars are naturally aligned (alignment ==
size). A struct places its members in order, padding each to its alignment
(§6.7.2.1p15). A union places all members at offset 0 (§6.7.2.1p16). The
size of a composite is rounded up to its alignment, which is the maximum
alignment of its members.

Not yet supported: bit-fields, flexible array members, `_Alignas`.
-/

namespace safecc.C

/-- Real floating types (§6.2.5p10). Their semantics is deferred. -/
inductive FloatKind where
  | float
  | double
  | longDouble
  deriving DecidableEq, Repr, Inhabited

/-- Type qualifiers (§6.7.3). In the core they appear only on the pointee of
a pointer type; qualifiers of objects are recorded in their declarations. -/
structure Quals where
  const : Bool := false
  volatile : Bool := false
  restrict : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Whether a composite type is a structure or a union. -/
inductive CompositeKind where
  | struct
  | union
  deriving DecidableEq, Repr, Inhabited

/-- Types of the core language. Enumerated types are elaborated to their
compatible integer type (§6.7.2.2p4). Composite types are referenced by tag;
their definitions live in a `TypeEnv`. -/
inductive CType where
  | void
  | int (k : IntKind)
  | float (k : FloatKind)
  | pointer (q : Quals) (pointee : CType)
  /-- Array of `n` elements. Arrays of unknown size are not object types in
  the core. -/
  | array (elem : CType) (n : Nat)
  | function (ret : CType) (params : List CType) (variadic : Bool)
  | composite (kind : CompositeKind) (tag : String)
  deriving Inhabited

/-- The tag of a structure or union type as the source names it: the core
tag without the suffix `.b<n>` the front end adds to the tags of types
declared in block scope or without a tag. -/
def sourceTag (tag : String) : String :=
  match tag.splitOn ".b" with
  | [] | [_] => tag
  | parts =>
    let last := parts.getLast!
    if !last.isEmpty && last.all Char.isDigit then ".b".intercalate parts.dropLast else tag

mutual
/-- Render a type in a C-like notation, for diagnostics. (Structurally
recursive; the derived `Repr` for nested inductives would be a `partial
def`, which the trust linter rejects.) -/
def CType.render : CType → String
  | .void => "void"
  | .int k => k.cName
  | .float .float => "float"
  | .float .double => "double"
  | .float .longDouble => "long double"
  -- the last parameter of a function that takes a variable number of
  -- arguments, as the front end gives it a type (§6.7.6.3p9)
  | .pointer ⟨false, false, true⟩ .void => "..."
  | .pointer q t =>
    t.render ++ (if q.const then " const" else "") ++ (if q.volatile then " volatile" else "") ++
      " *" ++ (if q.restrict then " restrict" else "")
  | .array t n => t.render ++ "[" ++ (if n == 0 then "" else toString n) ++ "]"
  | .function r ps v =>
    -- a variable number of arguments and no parameter: the front end's
    -- type of a function without a prototype (§6.7.6.3p14)
    r.render ++ "(" ++ CType.renderList ps ++
      (if v then (if ps.isEmpty then "" else ", ...") else "") ++ ")"
  | .composite .struct tag => "struct " ++ sourceTag tag
  | .composite .union tag => "union " ++ sourceTag tag

/-- Render a comma-separated list of types. -/
def CType.renderList : List CType → String
  | [] => ""
  | [t] => t.render
  | t :: ts => t.render ++ ", " ++ CType.renderList ts
end

instance : Repr CType := ⟨fun t _ => Std.Format.text t.render⟩
instance : ToString CType := ⟨CType.render⟩

mutual
/-- Decidable equality of types (written by hand: Lean does not derive it for
nested inductive types). -/
def CType.decEq : (a b : CType) → Decidable (a = b)
  | .void, .void => isTrue rfl
  | .int k, .int k' =>
    if h : k = k' then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
  | .float k, .float k' =>
    if h : k = k' then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
  | .pointer q t, .pointer q' t' =>
    if hq : q = q' then
      match CType.decEq t t' with
      | isTrue ht => isTrue (hq ▸ ht ▸ rfl)
      | isFalse ht => isFalse (fun e => by cases e; exact ht rfl)
    else isFalse (fun e => by cases e; exact hq rfl)
  | .array t n, .array t' n' =>
    if hn : n = n' then
      match CType.decEq t t' with
      | isTrue ht => isTrue (hn ▸ ht ▸ rfl)
      | isFalse ht => isFalse (fun e => by cases e; exact ht rfl)
    else isFalse (fun e => by cases e; exact hn rfl)
  | .function r ps v, .function r' ps' v' =>
    if hv : v = v' then
      match CType.decEq r r', CType.decEqList ps ps' with
      | isTrue hr, isTrue hps => isTrue (hv ▸ hr ▸ hps ▸ rfl)
      | isFalse hr, _ => isFalse (fun e => by cases e; exact hr rfl)
      | _, isFalse hps => isFalse (fun e => by cases e; exact hps rfl)
    else isFalse (fun e => by cases e; exact hv rfl)
  | .composite k t, .composite k' t' =>
    if h : k = k' ∧ t = t' then isTrue (h.1 ▸ h.2 ▸ rfl)
    else isFalse (fun e => by cases e; exact h ⟨rfl, rfl⟩)
  | .void, .int _ | .void, .float _ | .void, .pointer .. | .void, .array .. | .void, .function ..
  | .void, .composite .. | .int _, .void | .int _, .float _ | .int _, .pointer ..
  | .int _, .array .. | .int _, .function .. | .int _, .composite .. | .float _, .void
  | .float _, .int _ | .float _, .pointer .. | .float _, .array .. | .float _, .function ..
  | .float _, .composite .. | .pointer .., .void | .pointer .., .int _ | .pointer .., .float _
  | .pointer .., .array .. | .pointer .., .function .. | .pointer .., .composite ..
  | .array .., .void | .array .., .int _ | .array .., .float _ | .array .., .pointer ..
  | .array .., .function .. | .array .., .composite .. | .function .., .void
  | .function .., .int _ | .function .., .float _ | .function .., .pointer ..
  | .function .., .array .. | .function .., .composite .. | .composite .., .void
  | .composite .., .int _ | .composite .., .float _ | .composite .., .pointer ..
  | .composite .., .array .. | .composite .., .function .. => isFalse (fun e => by cases e)

/-- Decidable equality of type lists. -/
def CType.decEqList : (a b : List CType) → Decidable (a = b)
  | [], [] => isTrue rfl
  | t :: ts, t' :: ts' =>
    match CType.decEq t t', CType.decEqList ts ts' with
    | isTrue h, isTrue hs => isTrue (h ▸ hs ▸ rfl)
    | isFalse h, _ => isFalse (fun e => by cases e; exact h rfl)
    | _, isFalse hs => isFalse (fun e => by cases e; exact hs rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (fun e => by cases e)
end

instance : DecidableEq CType := CType.decEq

/-- A member of a structure or union. -/
structure Member where
  name : String
  ty : CType
  deriving Repr, Inhabited, DecidableEq

/-- A structure or union definition. -/
structure CompositeDef where
  kind : CompositeKind
  tag : String
  members : List Member
  /-- The least alignment of the type: 1, or more than its members ask
  for. The front end sets it for a structure whose bit-fields (§6.7.2.1)
  it keeps in members of character type: the type is aligned as the
  declared types of the bit-fields are. -/
  align : Nat := 1
  deriving Repr, Inhabited, DecidableEq

/-- A composite definition together with its computed layout. -/
structure CompositeInfo where
  decl : CompositeDef
  size : Nat
  align : Nat
  /-- Byte offset of each member, in declaration order. -/
  offsets : List Nat
  deriving Repr, Inhabited

/-- The composite types defined so far, newest first. A composite can only
use composites defined before it (a member must have complete type,
§6.7.2.1p3), so layouts are computed once, in definition order. -/
abbrev TypeEnv := List CompositeInfo

/-- Round `n` up to a multiple of `a`. -/
def alignUp (n a : Nat) : Nat :=
  if a = 0 then n else (n + a - 1) / a * a

theorem le_alignUp (n a : Nat) : n ≤ alignUp n a := by
  unfold alignUp
  split
  · exact Nat.le_refl n
  · rename_i h
    have ha : 0 < a := Nat.pos_of_ne_zero h
    have := Nat.lt_div_mul_add (a := n + a - 1) ha
    omega

theorem dvd_alignUp (n a : Nat) (h : 0 < a) : a ∣ alignUp n a := by
  unfold alignUp
  split
  · omega
  · exact Nat.dvd_mul_left a _

namespace TypeEnv

/-- Look up a composite definition by kind and tag. -/
def find? (env : TypeEnv) (k : CompositeKind) (tag : String) : Option CompositeInfo :=
  List.find? (fun ci => ci.decl.kind == k && ci.decl.tag == tag) env

end TypeEnv

/-- Whether a type is a floating type (§6.2.5p10). -/
def CType.isFloat : CType → Bool
  | .float _ => true
  | _ => false

/-- Size and alignment of a complete object type, or `none` if the type is
not a complete object type (`void`, functions, zero-length arrays, undefined
composites). -/
def sizeAlign (dm : DataModel) (env : TypeEnv) : CType → Option (Nat × Nat)
  | .void => none
  | .int k => some (dm.sizeOf k, dm.sizeOf k)
  | .float .float => some (4, 4)
  | .float .double => some (8, 8)
  | .float .longDouble => some (16, 16)
  | .pointer _ _ => some (dm.sizeofPointer, dm.sizeofPointer)
  | .array t n =>
    if n = 0 then none else
      match sizeAlign dm env t with
      | some (s, a) => some (n * s, a)
      | none => none
  | .function .. => none
  | .composite k tag => (env.find? k tag).map fun ci => (ci.size, ci.align)

/-- `sizeof` of a complete object type (§6.5.3.4). -/
def sizeOf? (dm : DataModel) (env : TypeEnv) (t : CType) : Option Nat :=
  (sizeAlign dm env t).map (·.1)

/-- `_Alignof` of a complete object type (§6.5.3.4). -/
def alignOf? (dm : DataModel) (env : TypeEnv) (t : CType) : Option Nat :=
  (sizeAlign dm env t).map (·.2)

/-- Lay out the members of a struct: returns the offsets (in order), the
offset just past the last member, and the maximum alignment. -/
def structOffsets (dm : DataModel) (env : TypeEnv) :
    List Member → (cur : Nat) → (maxAlign : Nat) → Option (List Nat × Nat × Nat)
  | [], cur, al => some ([], cur, al)
  | m :: ms, cur, al =>
    match sizeAlign dm env m.ty with
    | none => none
    | some (s, a) =>
      let off := alignUp cur a
      match structOffsets dm env ms (off + s) (max al a) with
      | none => none
      | some (offs, endOff, al') => some (off :: offs, endOff, al')

/-- Size and alignment of a union's members. -/
def unionSizeAlign (dm : DataModel) (env : TypeEnv) :
    List Member → Option (Nat × Nat)
  | [] => some (0, 1)
  | m :: ms =>
    match sizeAlign dm env m.ty, unionSizeAlign dm env ms with
    | some (s, a), some (s', a') => some (max s s', max a a')
    | _, _ => none

/-- Add a composite definition to the environment, computing its layout.
This fails if the tag is already defined, there are no members (§6.7.2.1p8
makes an empty member list a constraint violation), member names repeat,
a member does not have complete object type, or the least alignment is not
1, 2, 4, 8 or 16. The alignment of the type is the greatest of its
members' alignments (§6.2.8p1) and its least alignment. -/
def TypeEnv.define (dm : DataModel) (env : TypeEnv) (d : CompositeDef) : Option TypeEnv :=
  if (env.find? d.kind d.tag).isSome then none
  else if d.members.isEmpty then none
  else if !(d.align ∈ [1, 2, 4, 8, 16]) then none
  else if (d.members.map (·.name)).eraseDups.length != d.members.length then none
  else
    match d.kind with
    | .struct =>
      match structOffsets dm env d.members 0 d.align with
      | none => none
      | some (offs, endOff, al) =>
        some ({ decl := d, size := alignUp endOff al, align := al, offsets := offs } :: env)
    | .union =>
      match unionSizeAlign dm env d.members with
      | none => none
      | some (s, al) =>
        let al := max al d.align
        some ({ decl := d, size := alignUp s al, align := al,
                offsets := d.members.map fun _ => 0 } :: env)

/-- Offset and type of member `f` of the composite `(k, tag)`. -/
def memberOffset? (env : TypeEnv) (k : CompositeKind) (tag f : String) :
    Option (Nat × CType) := do
  let ci ← env.find? k tag
  let rec go : List Member → List Nat → Option (Nat × CType)
    | m :: ms, o :: os => if m.name == f then some (o, m.ty) else go ms os
    | _, _ => none
  go ci.decl.members ci.offsets

/-- Scalar types (§6.2.5p21): arithmetic and pointer types. -/
def CType.isScalar : CType → Bool
  | .int _ | .float _ | .pointer _ _ => true
  | _ => false

/-- Alignments in our layouts are always positive, so `alignUp` is
well-behaved. -/
theorem sizeAlign_int (dm : DataModel) (env : TypeEnv) (k : IntKind) :
    sizeAlign dm env (.int k) = some (dm.sizeOf k, dm.sizeOf k) := rfl

end safecc.C
