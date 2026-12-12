-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Elab.Conv

/-!
# Elaboration of initializers: leaves

An initializer (C17 §6.7.9) is read as a list of leaves: a subobject, by
its offset and its lvalue, with the value it gets
(`safecc.Front.Elab.initObject`, with designators, §6.7.9p17, and elided
braces, §6.7.9p20). This file has the leaves and what is done with them.

* For an object with static storage duration the values are constants
  (§6.7.9p4) and become `InitItem`s (`staticItems`).
* For an automatic object they become assignments, after assignments of
  zero to the scalars the initializer does not name (§6.7.9p19, p21)
  (`autoStores`).
* A later leaf for the same subobject overrides an earlier one
  (§6.7.9p19), and an initializer for another member of a union all that
  was listed for the union (`resolveUnions`).
-/

namespace safecc.Front.Elab

open safecc.C

/-- A leaf of an initializer: the subobject at byte offset `off` of the
object, designated by the core lvalue `lv`, of type `ty`, gets the value
of `val` (already converted to `ty`). A leaf with `pick` is a mark, not a
value: the union at `off` of type `ty` is initialized through its member
number `pick` from here on (§6.7.9p17). -/
structure Leaf where
  off : Nat
  ty : CType
  lv : Expr
  val : Expr
  pick : Option Nat := none

/-- The string literal an initializer expression is, if it is one,
perhaps in parentheses (§6.7.9p14). -/
def asString : Ast.Expr → Option (IntKind × List Nat)
  | .string (.str k vs) => some (k, vs)
  | .paren e => asString e
  | _ => none

/-- Whether a string literal with elements of kind `k` may initialize an
array with elements of kind `e` (§6.7.9p14–p15). -/
def stringFits (dm : DataModel) (k e : IntKind) : Bool :=
  if k == .char then e == .char || e == .schar || e == .uchar
  else dm.sizeOf k == dm.sizeOf e && dm.isSigned k == dm.isSigned e && e != .bool

/-- Element `i` of the array `lv` with elements of type `elem`. -/
def elemLv (dm : DataModel) (elem : CType) (lv : Expr) (i : Nat) : Expr :=
  .deref (.ptrAdd elem (.decay lv) (.intConst (ptrdiffKind dm) i))

/-- The number of subobjects an aggregate or union type has for an
initializer list: the elements, the members, or the first member of a
union (§6.7.9p17). -/
def subCount (t : CType) : E Nat := do
  match t with
  | .array _ n => return n
  | .composite k tag =>
    match (← get).tenv.find? k tag with
    | some ci => return if k == .union then 1 else ci.decl.members.length
    | none => err s!"an initializer for the incomplete type {t}"
  | _ => return 0

/-- Subobject `i` of the aggregate at `off`: its offset, type and lvalue. -/
def subObject (t : CType) (off : Nat) (lv : Expr) (i : Nat) : E (Nat × CType × Expr) := do
  let s ← get
  match t with
  | .array elem _ => return (off + i * (← sizeOf elem), elem, elemLv s.dm elem lv i)
  | .composite k tag =>
    match s.tenv.find? k tag with
    | some ci =>
      match ci.decl.members[i]?, ci.offsets[i]? with
      | some m, some o => return (off + o, m.ty, .member lv k tag m.name)
      | _, _ => err "elaboration: no such member"
    | none => err s!"an initializer for the incomplete type {t}"
  | _ => err "elaboration: not an aggregate"

/-- The leaves of a string literal that initializes an array of `n`
elements of kind `e` (`n` is 0 for an array of unknown size): one for each
character, and the terminating zero if there is room (§6.7.9p14). Returns
the number of elements with them. -/
def stringLeaves (e : IntKind) (n : Nat) (off : Nat) (lv : Expr) (vs : List Nat) :
    E (List Leaf × Nat) := do
  let dm := (← get).dm
  if n != 0 && vs.length > n then err "a string literal longer than the array it initializes (C17 6.7.9p2)"
  let size := dm.sizeOf e
  let all := if n == 0 || vs.length < n then vs ++ [0] else vs
  let leaves := (List.range all.length).zip all |>.map fun (i, v) =>
    { off := off + i * size, ty := .int e, lv := elemLv dm (.int e) lv i,
      val := .intConst e (dm.convert e v) : Leaf }
  return (leaves, all.length)


/-- The members through which the unions of an object are initialized: by
offset and type, the number of the member. -/
abbrev Picks := List ((Nat × CType) × Nat)

/-- Read the marks of the leaves (`Leaf.pick`): the leaves that give
values, and the member each union is initialized through at the end. An
initializer for another member of a union than the one before overrides
what was listed for the union (§6.7.9p19): the leaves inside it are
dropped, so that the rest of the new member is initialized implicitly
(§6.7.9p21) and nothing of the old one stays. -/
def resolveUnions (leaves : List Leaf) : E (List Leaf × Picks) := do
  let mut out : Array Leaf := #[]
  let mut picks : Picks := []
  for l in leaves do
    match l.pick with
    | none => out := out.push l
    | some j =>
      match picks.lookup (l.off, l.ty) with
      | some j' =>
        if j' != j then
          let size ← sizeOf l.ty
          let mut kept : Array Leaf := #[]
          for x in out do
            if !(l.off ≤ x.off && x.off + (← sizeOf x.ty) ≤ l.off + size) then kept := kept.push x
          out := kept
          picks := picks.filter fun ((o, t), _) => !(l.off ≤ o && o < l.off + size) || (o, t) == (l.off, l.ty)
      | none => pure ()
      picks := ((l.off, l.ty), j) :: picks.filter (·.1 != (l.off, l.ty))
  return (out.toList, picks)

/-- The scalar subobjects of an object of type `t` at `off`, for implicit
initialization (§6.7.9p10, p21): of a union, those of the member it is
initialized through (`picks`), or of its first member. -/
def scalarLeaves (picks : Picks) : Nat → CType → Nat → Expr → E (List (Nat × CType × Expr))
  | 0, _, _, _ => err "elaboration: out of fuel"
  | n + 1, t, off, lv => do
    match t with
    | .composite .union _ =>
      let (soff, sty, slv) ← subObject t off lv ((picks.lookup (off, t)).getD 0)
      scalarLeaves picks n sty soff slv
    | .array _ _ | .composite .. =>
      let count ← subCount t
      let mut acc := []
      for i in List.range count do
        let (soff, sty, slv) ← subObject t off lv i
        acc := acc ++ (← scalarLeaves picks n sty soff slv)
      return acc
    | _ => return [(off, t, lv)]

/-- The type of an object once its initializer is known: an array of
unknown size gets its size (§6.7.9p22). -/
def completeArray (t : CType) (used : Nat) : CType :=
  match t with
  | .array elem 0 => .array elem used
  | t => t

/-- The zero of a scalar type (§6.7.9p10). -/
def zeroOf (t : CType) : E Expr :=
  match t with
  | .int k => pure (.intConst k 0)
  | .pointer .. => pure (.nullPtr t)
  | _ => err "floating-point values are not supported"

/-- The assignments that initialize the automatic object `lv` of type `t`
from the leaves of its initializer, in order, and the completed type
(`used` is the number of elements of an array of unknown size). -/
def autoStores (t : QType) (lv : Expr) (leaves : List Leaf) (used : Nat) :
    E (List Expr × CType) := do
  let (leaves, picks) ← resolveUnions leaves
  let ty := completeArray t.ty used
  if ← hasVolatileMember ty then
    err s!"an initializer for an automatic object of type {ty}, which has a volatile member, \
      is not supported"
  let store (ty : CType) (lv val : Expr) : E Expr := do
    return (← assignEV { e := lv, t := ty, lv := true, volatile := t.volatile } val).e
  let mut out : List Expr := []
  -- zero what the initializer leaves out, if it is a list for an aggregate
  let aggregate := match ty with
    | .array .. | .composite .. => true
    | _ => false
  let whole := leaves.any fun l => l.off == 0 && l.ty == ty
  if aggregate && !whole then
    let mut covered : List (Nat × Nat) := []
    for l in leaves do covered := (l.off, ← sizeOf l.ty) :: covered
    for (off, sty, slv) in ← scalarLeaves picks fuel ty 0 lv do
      let size ← sizeOf sty
      if !covered.any (fun (o, s) => o < off + size && off < o + s) then
        out := out ++ [← store sty slv (← zeroOf sty)]
  for l in leaves do out := out ++ [← store l.ty l.lv l.val]
  return (out, ty)

/-- The constant initializer of an object with static storage duration
(§6.7.9p4) from the leaves of its initializer, and the completed type. -/
def staticItems (t : QType) (leaves : List Leaf) (used : Nat) : E (List InitItem × CType) := do
  let (leaves, _) ← resolveUnions leaves
  let dm := (← get).dm
  let mut items : List InitItem := []
  for l in leaves do
    match l.ty, ← cval l.val with
    | .int k, some (.int _ v) => items := items ++ [.int l.off k v]
    | .pointer .., some (.addr (some x) d) =>
      if d < 0 then err "an address constant before the start of its object is not supported"
      noteRef x
      items := items ++ [.addr l.off x d.toNat]
    | .pointer .., some (.addr none v) => items := items ++ [.int l.off (sizeKind dm) v]
    | _, _ => err "the initializer of an object with static storage duration is not a constant \
        expression (C17 6.7.9p4)"
  return (items, completeArray t.ty used)

end safecc.Front.Elab
