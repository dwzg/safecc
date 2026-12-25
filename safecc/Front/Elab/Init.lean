-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Elab.Conv
import safecc.Fast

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
number `pick` (of the core type) from here on (§6.7.9p17). A leaf with
`bits` is for a bit-field: `lv` is the array that holds it, at `off`, and
`bits` its first bit there and its width (`BitField`). -/
structure Leaf where
  off : Nat
  ty : CType
  lv : Expr
  val : Expr
  pick : Option Nat := none
  bits : Option (Nat × Nat) := none
  /-- The expression of the source that gives the value, if one does. -/
  src : Option Ast.Expr := none

/-- The constant that the leaf gives its scalar in an object with static
storage duration, if its expression is built from constants (`Sem.trCst`,
§6.6p2, §6.7.9p4). -/
def Leaf.cst (dm : DataModel) (ec : String → Option Int) (l : Leaf) : Option Sem.CstV :=
  l.src.bind (Sem.trCst dm ec l.ty)

/-- The items of a constant at the offset `off` (§6.7.9p4): of a floating
value, the integer of its encoding (`Fp`), and of a `long double` its two
halves, the low one first (`Fp.ldDef`). -/
def cstItems (off : Nat) : Sem.CstV → List InitItem
  | .int k x => [.int off k x]
  | .flt .float b => [.int off .uint b]
  | .flt .double b => [.int off .ullong b]
  | .flt .longDouble b =>
    [.int off .ullong (b % 2 ^ 64 : Nat), .int (off + 8) .ullong (b / 2 ^ 64 : Nat)]

/-- The bytes of the object that a leaf is for: the offset of the first
and their number. -/
def Leaf.extent (l : Leaf) : E (Nat × Nat) := do
  match l.bits with
  | some (bit, w) => return (l.off + bit / 8, (bit % 8 + w + 7) / 8)
  | none => return (l.off, ← sizeOf l.ty)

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

/-- The number of subobjects an aggregate or union type has for an
initializer list, as the source has them: the elements, the members
without unnamed bit-fields (§6.7.9p9), or the first member of a union
(§6.7.9p17). -/
def fieldCount (t : CType) : E Nat := do
  match t with
  | .array _ n => return n
  | .composite k tag =>
    match (← get).fields k tag with
    | some fs => return if k == .union then min 1 fs.length else fs.length
    | none => err s!"an initializer for the incomplete type {t}"
  | _ => return 0

/-- Subobject `i` of the aggregate at `off`, as the source has them: its
offset, type and lvalue, for a bit-field its bits in it (`Leaf.bits`), and
for a member the number of the member of the core type. -/
def fieldObject (t : CType) (off : Nat) (lv : Expr) (i : Nat) :
    E (Nat × CType × Expr × Option (Nat × Nat) × Nat) := do
  let s ← get
  match t with
  | .array elem _ => return (off + i * (← sizeOf elem), elem, elemLv s.dm elem lv i, none, i)
  | .composite k tag =>
    match s.fields k tag with
    | some fs =>
      match fs[i]? with
      | some (.plain j o m) => return (off + o, m.ty, .member lv k tag m.name, none, j)
      | some (.bits j o b) =>
        return (off + o, .int b.kind, .member lv k tag b.run, some (b.bit, b.width), j)
      | none => err "elaboration: no such member"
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
            let (xo, xs) ← x.extent
            if !(l.off ≤ xo && xo + xs ≤ l.off + size) then kept := kept.push x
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
  -- positive zero: the encoding 0
  | .float .float => pure (.intConst .uint 0)
  | .float .double => pure (.intConst .ullong 0)
  | .float .longDouble => pure (ldConst 0)
  | _ => err s!"elaboration: the zero of the type {t}"

/-- Whether an object of type `t` has bit-fields, at any depth. -/
def hasBitFields (s : St) : Nat → CType → Bool
  | n + 1, .array t _ => hasBitFields s n t
  | n + 1, .composite k tag =>
    match s.tenv.find? k tag with
    | some ci => ci.decl.members.any fun m => isRunMember m.name || hasBitFields s n m.ty
    | none => false
  | _, _ => false

/-- Assignments of zero to the bytes that hold the bit-fields of the
object `lv` of type `t`. An automatic object without an initializer gets
them where it is declared: its bit-fields are as indeterminate as before
(§6.7.9p10), but a store to one of them loads the bytes it shares with
others, which the core language allows for bytes with a value only. -/
def bitZero : Nat → CType → Expr → E (List Expr)
  | 0, _, _ => err "elaboration: out of fuel"
  | n + 1, t, lv => do
    let s ← get
    if !hasBitFields s fuel t then return []
    let uc : CType := .int .uchar
    match t with
    | .array elem len =>
      let per ← bitZero n elem (elemLv s.dm elem lv 0)
      if per.length * len > 4096 then
        err "an automatic array without an initializer whose elements have bit-fields, of more \
          than 4096 bytes of them, is not supported"
      let mut out := []
      for i in List.range len do out := out ++ (← bitZero n elem (elemLv s.dm elem lv i))
      return out
    | .composite k tag =>
      match s.tenv.find? k tag with
      | some ci =>
        let mut out := []
        for m in ci.decl.members do
          let mlv : Expr := .member lv k tag m.name
          match isRunMember m.name, m.ty with
          | true, .array _ len =>
            out := out ++ (List.range len).map fun i =>
              Expr.assign uc (elemLv s.dm uc mlv i) (.intConst .uchar 0)
          | _, _ => out := out ++ (← bitZero n m.ty mlv)
        return out
      | none => return []
    | _ => return []

/-- The assignments that initialize the automatic object `lv` of type `t`
from the leaves of its initializer, in order, and the completed type
(`used` is the number of elements of an array of unknown size). -/
def autoStores (t : QType) (lv : Expr) (leaves : List Leaf) (used : Nat) :
    E (List Expr × CType) := do
  let (leaves, picks) ← resolveUnions leaves
  let ty := completeArray t.ty used
  let store (ty : CType) (lv val : Expr) (bits : Option (Nat × Nat) := none) : E Expr := do
    return (← assignEV { e := lv, t := ty, lv := true, volatile := t.volatile, bits := bits } val).e
  let mut out : List Expr := []
  -- zero what the initializer leaves out, if it is a list for an aggregate
  let aggregate := match ty with
    | .array .. | .composite .. => true
    | _ => false
  let whole := leaves.any fun l => l.off == 0 && l.ty == ty
  if aggregate && !whole then
    -- the bytes of bit-fields are zeroed in any case, those of every
    -- member of a union: storing a bit-field loads the bytes it shares
    out := ← bitZero fuel ty lv
    let mut covered : List (Nat × Nat) := []
    for l in leaves do
      if l.bits.isNone then covered := (l.off, ← sizeOf l.ty) :: covered
    for (off, sty, slv) in ← scalarLeaves picks fuel ty 0 lv do
      let size ← sizeOf sty
      if !covered.any (fun (o, s) => o < off + size && off < o + s) then
        out := out ++ [← store sty slv (← zeroOf sty)]
  for l in leaves do out := out ++ [← store l.ty l.lv l.val l.bits]
  return (out, ty)

/-- The size of the object with static storage duration `x` of the
program, and the alignment the implementation gives it: that of its type
(§6.2.8p1), or the stricter one its declarations ask for (`_Alignas`,
§6.7.5p6); `none` for a function, or for an object of an incomplete type. -/
def objLayout (s : St) (x : Ident) : Option (Nat × Nat) :=
  match s.objs.toList.find? (·.name == x) with
  | some g => (sizeAlign s.dm s.tenv g.ty.ty).map fun (sz, al) => (sz, max al g.align)
  | none => none

/-- Why the address constant in the core expression `e` of a constant
initializer has no defined value, if it has none (§6.6p9, p11): pointer
arithmetic on a null pointer or a pointer converted from an integer,
which points to no array object, or whose result is outside the array
object of its operand, but one past its last element (§6.5.6p8; an object
that is not an array is one of one element, §6.5.6p7); or the conversion of
a pointer to a pointer to a type for which it is not correctly aligned
(§6.3.2.3p7), where the object it points into is aligned for that type,
so that the offset decides. Only the operand of a conditional operator
that is evaluated counts (§6.5.15p4). Or why it is no address constant: it is
the address of an object of thread storage duration or of a part of one, and
those are of objects of static storage duration (§6.6p9, §6.7.9p4). -/
def addrUB (s : St) : Expr → Option String
  | .var x =>
    if s.threads.lookup x == some true then
      some s!"the address of '{x}', an object with thread storage duration, is no constant \
        expression (C17 6.6p9, 6.7.9p4)"
    else none
  | .ptrAdd elem p n =>
    match addrUB s p, addrUB s n with
    | some m, _ | none, some m => some m
    | none, none =>
      let cv := constVal s.dm s.tenv (fun x => s.isGlobalName x)
      match cv p, cv n, sizeAlign s.dm s.tenv elem with
      | some (.addr none _), _, _ =>
        some "pointer arithmetic on a null pointer or on a pointer converted from an integer, \
          which points to no object, is undefined (C17 6.5.6p8)"
      | some (.addr (some x) off), some (.int _ i), some (sz, _) =>
        match objLayout s x with
        | some (n, _) =>
          if 0 ≤ off + i * sz ∧ off + i * sz ≤ n then none
          else some s!"pointer arithmetic outside the object {x}, which is undefined (C17 6.5.6p8)"
        | none => none
      | _, _, _ => none
  | .cast src dst e =>
    match addrUB s e with
    | some m => some m
    | none =>
      match src, dst, constVal s.dm s.tenv (fun x => s.isGlobalName x) e with
      | .pointer .., .pointer _ t, some (.addr b off) =>
        match sizeAlign s.dm s.tenv t with
        | some (_, al) =>
          let mis := some "the conversion of a pointer to a pointer to a type for which it is \
            not correctly aligned is undefined (C17 6.3.2.3p7)"
          match b with
          | none => if al ≠ 0 ∧ off % al ≠ 0 then mis else none
          | some x =>
            match objLayout s x with
            | some (_, oal) => if al ≠ 0 ∧ oal % al = 0 ∧ off % al ≠ 0 then mis else none
            | none => none
        | none => none
      | _, _, _ => none
  | .cond c a b =>
    match addrUB s c with
    | some m => some m
    | none =>
      match (constVal s.dm s.tenv (fun x => s.isGlobalName x) c).bind CVal.truth with
      | some true => addrUB s a
      | some false => addrUB s b
      | none => (addrUB s a).or (addrUB s b)
  | .addrOf e | .decay e | .deref e | .member e .. | .unop _ _ e | .lnot e => addrUB s e
  | .binop _ _ a b | .cmp _ _ a b | .ptrCmp _ a b | .ptrDiff _ a b | .logAnd a b | .logOr a b =>
    (addrUB s a).or (addrUB s b)
  | _ => none

/-- The value of the byte at the offset `o` of an object whose bytes are zero
after the items `its`, the last first, are stored in it; `none` for a byte of an
address. -/
def itemByte (dm : DataModel) (o : Nat) : List InitItem → Option Nat
  | [] => some 0
  | .int off k v :: its =>
    if off ≤ o ∧ o < off + dm.sizeOf k then
      some ((dm.convert k v % (2 : Int) ^ (8 * dm.sizeOf k)).toNat / 2 ^ (8 * (o - off)) % 256)
    else itemByte dm o its
  | .addr off _ _ :: its => if off ≤ o ∧ o < off + dm.sizeofPointer then none else itemByte dm o its

/-- The bits of byte `i` (counted from byte `bit / 8`) of the bytes that hold the
`w` bits from bit `bit` (§6.7.2.1p11). -/
def bitMask (bit w i : Nat) : Nat :=
  2 ^ (min (bit % 8 + w) (8 * i + 8) - 8 * i) - 2 ^ (max (bit % 8) (8 * i) - 8 * i)

/-- The items `its`, the last first, and those of the first `n` bytes that hold
the bit-field of `w` bits from bit `bit` of the member at the offset `off`: each
byte with the bits `u` of the value, at their place, and the other bits as the
items before leave them (§3.14p2). -/
def bitItems (dm : DataModel) (off bit w u : Nat) : Nat → List InitItem → Option (List InitItem)
  | 0, its => some its
  | n + 1, its => do
    let its ← bitItems dm off bit w u n its
    let old ← itemByte dm (off + (bit / 8 + n)) its
    some (.int (off + (bit / 8 + n)) .uchar
      (((old &&& (255 - bitMask bit w n)) ||| (u / 2 ^ (8 * n) &&& bitMask bit w n) : Nat) : Int) :: its)

/-- The items of the leaf of a bit-field (`bitItems`): the value `v` of its type
modulo two to the power of its width (§6.7.2.1p10, §6.3.1.3). -/
def bitLeaf (dm : DataModel) (l : Leaf) (bit w : Nat) (v : Int) (its : List InitItem) : Option (List InitItem) :=
  bitItems dm l.off bit w ((v % 2 ^ w * 2 ^ (bit % 8) : Int).toNat) (bitCount bit w) its

/-- The number that the leaf `l` gives its bit-field: that of its constant, if its
expression is built from constants (`Leaf.cst`), else the integer constant `c`
that it folds to. -/
def bitCst (dm : DataModel) (ec : String → Option Int) (l : Leaf) (c : Option CVal) : Option Int :=
  match l.cst dm ec, c with
  | some (.int _ x), _ => some x
  | some _, _ => none
  | none, some (.int _ x) => some x
  | none, _ => none

/-- The constant initializer of an object with static storage duration
(§6.7.9p4) from the leaves of its initializer, whose address constants
have values (`staticItems`), and the completed type. -/
def staticItemsC (t : QType) (leaves : List Leaf) (used : Nat) : E (List InitItem × CType) := do
  let (leaves, _) ← resolveUnions leaves
  let dm := (← get).dm
  let s ← get
  let ec := s.ecs
  let mut items : List InitItem := []
  for l in leaves do
    match l.bits, l.ty, bitCst dm ec l (← cval l.val) with
    | some (bit, w), .int _, some v =>
      match bitLeaf dm l bit w v items.reverse with
      | some its => items := its.reverse
      | none => err "the initializer of a bit-field in the bytes of an address is not supported"
      continue
    | some _, _, _ =>
      err "the initializer of an object with static storage duration is not a constant \
        expression (C17 6.7.9p4)"
    | none, _, _ => pure ()
    if let some c := l.cst dm ec then
      items := items ++ cstItems l.off c
      continue
    match l.ty, ← cval l.val with
    | .int k, some (.int _ v) => items := items ++ [.int l.off k v]
    -- a floating value is the integer of its encoding (`Fp`)
    | .float _, some (.int k v) => items := items ++ [.int l.off k v]
    | .float .longDouble, some (.quad b) =>
      items := items ++ [.int l.off .ullong (b % 2 ^ 64 : Nat), .int (l.off + 8) .ullong (b / 2 ^ 64 : Nat)]
    | .pointer .., some (.addr (some x) d) =>
      if d < 0 then err "an address constant before the start of its object is not supported"
      noteRef x
      items := items ++ [.addr l.off x d.toNat]
    | .pointer .., some (.addr none v) => items := items ++ [.int l.off (sizeKind dm) v]
    | _, _ => err "the initializer of an object with static storage duration is not a constant \
        expression (C17 6.7.9p4)"
  return (items, completeArray t.ty used)

/-! For the compiled compiler: `staticItemsC` puts each item at the end of
the list, which takes time quadratic in the number of items.
`staticItemsFast` puts it at the front and reverses the list at the end. -/

/-- What a leaf adds in `staticItemsC`, with the items in reverse order. -/
def staticItem (dm : DataModel) (ec : String → Option Int) (l : Leaf) (s : List InitItem) :
    E (List InitItem) := do
  let c ← cval l.val
  -- what a leaf that is no bit-field adds
  let whole : E (List InitItem) := do
    if let some c := l.cst dm ec then return (cstItems l.off c).reverse ++ s
    match l.ty, ← cval l.val with
    | .int k, some (.int _ v) => return .int l.off k v :: s
    | .float _, some (.int k v) => return .int l.off k v :: s
    | .float .longDouble, some (.quad b) =>
      return .int (l.off + 8) .ullong (b / 2 ^ 64 : Nat) :: .int l.off .ullong (b % 2 ^ 64 : Nat) :: s
    | .pointer .., some (.addr (some x) d) =>
      if d < 0 then err "an address constant before the start of its object is not supported"
      noteRef x
      return .addr l.off x d.toNat :: s
    | .pointer .., some (.addr none v) => return .int l.off (sizeKind dm) v :: s
    | _, _ =>
      err "the initializer of an object with static storage duration is not a constant \
        expression (C17 6.7.9p4)"
      return s
  match l.bits, l.ty, bitCst dm ec l c with
  | some (bit, w), .int _, some v =>
    match bitLeaf dm l bit w v s with
    | some its => return its
    | none =>
      err "the initializer of a bit-field in the bytes of an address is not supported"
      return s
  | some _, _, _ =>
    err "the initializer of an object with static storage duration is not a constant \
      expression (C17 6.7.9p4)"
    whole
  | none, _, _ => whole

/-- `staticItemsC` with the items in reverse order. -/
def staticItemsFast (t : QType) (leaves : List Leaf) (used : Nat) : E (List InitItem × CType) := do
  let (leaves, _) ← resolveUnions leaves
  let dm := (← get).dm
  let ec := (← get).ecs
  let s ← forIn leaves [] fun l s => return .yield (← staticItem dm ec l s)
  return (s.reverse, completeArray t.ty used)

@[csimp] theorem staticItemsC_eq_fast : @staticItemsC = @staticItemsFast := by
  funext t leaves used
  unfold staticItemsC staticItemsFast
  refine bind_congr fun r => ?_
  obtain ⟨leaves, picks⟩ := r
  dsimp only
  refine bind_congr fun s => bind_congr fun st => ?_
  refine (congrArg (fun x : E (List InitItem) => x >>= _) (forIn_image
    (g := fun l s' => (do return .yield (← staticItem s.dm st.ecs l s') :
      E (ForInStep (List InitItem))))
    (fun s : List InitItem => s.reverse) ?_ leaves [])).trans ?_
  · intro l s'
    simp only [staticItem, bind_assoc]
    refine bind_congr fun c => ?_
    split
    · simp only [List.reverse_reverse]
      split <;> simp
    · simp only [bind_assoc]
      refine bind_congr fun _ => ?_
      rcases l.cst s.dm st.ecs with _ | cst
      rotate_left
      · simp
      · simp only [bind_assoc]
        refine bind_congr fun c' => ?_
        split <;> (try split) <;> simp
    · rcases l.cst s.dm st.ecs with _ | cst
      rotate_left
      · simp
      · simp only [bind_assoc]
        refine bind_congr fun c' => ?_
        split <;> (try split) <;> simp
  · simp

/-- The constant initializer of an object with static storage duration
(§6.7.9p4) from the leaves of its initializer, and the completed type:
the address constants of its leaves must have values (`addrUB`, §6.6p9,
p11). -/
def staticItems (t : QType) (leaves : List Leaf) (used : Nat) : E (List InitItem × CType) := do
  let s ← get
  match leaves.findSome? fun l => addrUB s l.val with
  | some m => err m
  | none => staticItemsC t leaves used

end safecc.Front.Elab
