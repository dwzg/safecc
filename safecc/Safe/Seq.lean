-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Syntax

/-!
# The safe profile: no unsequenced side effects

"If a side effect on a scalar object is unsequenced relative to either a
different side effect on the same scalar object or a value computation
using the value of the same scalar object, the behavior is undefined"
(C17 §6.5p2): `i = i++ + 1`, `i++ + i`, `a[i] = i++`, `(x = 1) + (x = 2)`.

The semantics evaluates the operands of an operator from left to right
(`03-semantics.md`, decision 3), and the compiler is proved to keep that
order, so such a program has a meaning there; in C it has none. The check
of the profile rules them out (`seqProg`), as MISRA C rules 13.2 and 13.3
do, so a program in the profile means in the semantics what it means in
C. The check only rejects programs: nothing of the proof of the profile
depends on it.

The rule is conservative. Each expression has the objects it modifies and
the objects it reads (`Eff`). Where two operands are unsequenced (§6.5p3),
neither modifies an object that the other reads or modifies (`Eff.unseq`);
where one is sequenced before the other (§6.5.13p4, §6.5.14p4, §6.5.15p4,
§6.5.17p2), nothing is asked. An assignment modifies its left operand after
the value computations of its operands, not after their side effects
(§6.5.16p3), so neither operand may modify that object. The arguments of a
call are unsequenced with each other and with the function designator; the
body of the function is indeterminately sequenced with the evaluations of
the caller (§6.5.2.2p10), so what it does is not counted.

The objects (`Loc`) are those named, with the path of members and indices
that leads to a subobject: `a[0]` and `a[1]` are two, `a[i]` may be any
element of `a` but `a[i].x` is no part of `a[j].y`, a member of a union may
be any other (§6.7.2.1p16); an object of static storage duration is one a
pointer may point to (stage 23), so it may be the object of any access
through a pointer (`Root.ptr`, `Root.any`). So is an object of the
function whose address an object of pointer type of the function is
assigned (`heldStmt`, stage 29); another object of the function is not
(the profile lets no pointer point to it). An access to a device
register is a side effect (§5.1.2.3p2): on the register at its constant
address and the path of members to it (`Root.dev`), which may overlap a
register reached from another address.

Some assignments of the source are several in the core program: that to a
bit-field stores its bytes, and `E1 op= E2` with a floating operand is
`E1 = E1 op E2`. The elaborator first keeps the values of the operands in
objects of its own (`ownName`), `(__safecc_value = E2, E1 = E1 op __safecc_value)`.
The sequence point of that comma is not one of the source: what such a
comma evaluates first is taken as unsequenced with the rest (`keepEff`).
The elaborator's own objects are none of the program, and §6.5p2 does not
apply to them (`Root.clash`). Where one keeps the address of an lvalue
that is read and stored in several steps, the steps are taken as on the
lvalue itself, whose side effects are those of one operand (`unplace`). An operator on floating types is a call in the
core program, `add64(x++, y)`, and so is one on 64-bit integers on RV32; the
source has no call there, and no sequence point (`ownFun`).
-/

namespace safecc.Safe

open safecc.C

/-- A step from an object to a subobject: an element at a constant index
(§6.5.2.1p2), some element of an array, a member of a structure
(§6.5.2.3p3), or the bits `m` of a byte that hold a part of a bit-field: two
bit-fields are two objects, also in one byte (§3.5p1). -/
inductive Key where
  | idx (i : Int)
  | elem
  | fld (f : String)
  | bits (m : Nat)
  deriving DecidableEq, Repr

/-- Where an object of `Loc` starts: an object of the function by its name,
one of static storage duration by its name, the object the pointer of the
function named `x` points to, an object some other pointer points to, the
device registers at a constant address (§6.3.2.3p5), or device registers
at an address the check does not know. -/
inductive Root where
  | auto (x : Ident)
  | stat (x : Ident)
  | ptr (x : Ident)
  | any
  | dev (a : Int)
  | devAny
  deriving DecidableEq, Repr

/-- An object an expression may read or modify, as the check of sequencing
sees it: a subobject of a root, at the path `p` of steps from it, and any
subobject of that one if the path is cut (`cut`: a member of a union). -/
inductive Loc where
  | obj (r : Root) (p : List Key) (cut : Bool)
  deriving DecidableEq, Repr

/-- The names of the objects that the elaborator keeps a value in while it
evaluates an expression (`Elab.valueNames`, `Elab.tempVar`, and
`Front.Wide.Checked.temp` for 64-bit integers on RV32). An identifier that
begins with two underscores is reserved for the implementation (§7.1.3p1), and the
elaborator rejects a program that declares one of these (`Ast.reservedDecl`). -/
def ownName (x : Ident) : Bool :=
  x.startsWith "__safecc_" || x.startsWith ".wide."

/-- The name of the elaborator's object for an address (`Elab.placeName`) in the core program
(`Elab.valueNames`). -/
def adrName : Ident := "__safecc_place"

/-- Whether `e` reads an object of the elaborator (`ownName`), and no more. -/
def ownRead : Expr → Bool
  | .load _ (.var x) => ownName x
  | .cast _ _ e => ownRead e
  | _ => false

/-- The names of the functions that compute an operator of the source: on
floating types (`Front.Fp.Core`), and on 64-bit integers on RV32
(`Front.Wide`). -/
def ownFun (f : Ident) : Bool := f.startsWith "__safecc_"

/-- Whether two roots may be one. Two pointers may point to one object,
or into one, and to one of static storage duration; not to an object of
the function (`Pointee`) or to a device register. A register block at
another address may overlap one (the check does not know their sizes).
No pointer points to an object of the elaborator (`ownName`), and what is
kept there is no object of the program. -/
def Root.clash : Root → Root → Bool
  | .auto x, .auto y | .stat x, .stat y => decide (x = y) && !ownName x
  | .ptr _, .stat x | .stat x, .ptr _ | .any, .stat x | .stat x, .any => !ownName x
  | .ptr _, .ptr _ | .ptr _, .any | .any, .ptr _ | .any, .any => true
  | .dev _, .devAny | .devAny, .dev _ | .devAny, .devAny | .dev _, .dev _ => true
  | _, _ => false

/-- An object no pointer tracked by name points to. -/
def Loc.mem : Loc := .obj .any [] true

/-- Whether two paths from one object may lead to subobjects that overlap:
one leads to a part of what the other designates, or they lead to bits of
one byte that have a bit in common. An element at an unknown index may be
any other; two members of elements are two objects whatever the indices. -/
def overlap : List Key → List Key → Bool
  | [], _ | _, [] => true
  | .bits m :: _, .bits n :: _ => m &&& n != 0
  | .elem :: p, .idx _ :: q | .idx _ :: p, .elem :: q => overlap p q
  | a :: p, b :: q => decide (a = b) && overlap p q

/-- Whether an access to `a` and one to `b` may be accesses to one
object (§6.5p2), or to one that overlaps it: one path leads to a part of
what the other designates. An object of static storage duration may be
reached through a pointer; an object of the function and a device
register may not (`Pointee`). -/
def Loc.clash : Loc → Loc → Bool
  -- two registers reached directly, each of a scalar type (no wider than
  -- 16 bytes), 16 bytes apart or more, do not overlap
  | .obj (.dev a) [] false, .obj (.dev b) [] false => decide ((a - b).natAbs < 16)
  | .obj r p _, .obj r' p' _ =>
    Root.clash r r' && (decide (r ≠ r') || overlap p p')

/-- The subobject one step on: none further where the path is cut. -/
def Loc.step (l : Loc) (k : Key) (cut : Bool) : Loc :=
  match l with
  | .obj r p false => .obj r (p ++ [k]) cut
  | l => l

/-- The path cut: any subobject of the object it has led to. -/
def Loc.cutHere : Loc → Loc
  | .obj r p _ => .obj r p true

/-- The object, for a message. -/
def Loc.show : Loc → String
  | .obj (.auto x) .. | .obj (.stat x) .. => x
  | .obj (.ptr x) .. => s!"the object {x} points to"
  | .obj .any .. => "an object a pointer points to"
  | .obj (.dev _) .. | .obj .devAny .. => "a device register"

/-- The objects an expression modifies and those it reads. Of those it
modifies, `d` has those whose modification is done before the value of the
expression is (§5.1.2.3p3): before a sequence point inside the expression,
or an access of a volatile object in the value computation itself; `w` has
the others, still pending (`x++`, `x = 1`). -/
structure Eff where
  w : List Loc := []
  d : List Loc := []
  r : List Loc := []

/-- All it modifies. -/
def Eff.all (a : Eff) : List Loc := a.w ++ a.d

/-- Both, never both evaluated (§6.5.15p4). -/
def Eff.join (a b : Eff) : Eff := ⟨a.w ++ b.w, a.d ++ b.d, a.r ++ b.r⟩

/-- Both, the first sequenced before the second (§6.5.13p4, §6.5.14p4,
§6.5.15p4, §6.5.17p2): what the first modifies is done. -/
def Eff.seq (a b : Eff) : Eff := ⟨b.w, a.all ++ b.d, a.r ++ b.r⟩

/-- Every modification done: there is a sequence point after it, before
what follows (§6.5.2.2p10, the call). -/
def Eff.done (a : Eff) : Eff := ⟨[], a.all, a.r⟩

/-- A location of `as` that may be one of `bs`. -/
def clashIn (as bs : List Loc) : Option Loc :=
  as.find? fun a => bs.any (Loc.clash a)

/-- The message for an object modified where it is also accessed without a
sequence point. -/
def seqMsg (l : Loc) : String :=
  match l with
  | .obj (.dev _) .. | .obj .devAny .. =>
    "a device register is accessed twice in the expression, unsequenced (C17 5.1.2.3p2, 6.5p2)"
  | _ => s!"{l.show} is modified and also read or modified elsewhere in the expression, \
    unsequenced (C17 6.5p2)"

/-- Two unsequenced evaluations (§6.5p2, p3): neither modifies an object
the other reads or modifies. -/
def Eff.unseq (a b : Eff) : Except String Eff :=
  match clashIn a.all (b.all ++ b.r), clashIn b.all a.r with
  | some l, _ | none, some l => .error (seqMsg l)
  | none, none => .ok (a.join b)

/-- What modifying the object `t` adds after the value computations of the
operands `a` (§6.5.16p3, §6.5.2.4p2): the operands do not modify it, but
where that is done before their values are. -/
def Eff.store (a : Eff) (t : Loc) : Except String Eff :=
  if a.w.any (Loc.clash t) then .error (seqMsg t) else .ok { a with w := t :: a.w }

/-- The effects of an assignment that the elaborator makes in several steps
(§6.5.16p3): `p` are those of the values it keeps first, the operands, and
`t` those of the steps that then read the object, where the operator is a
compound one, and store it. The side effects of the operands are
unsequenced with that read; the store comes after the value computations of
the operands, not after their side effects, as in `Eff.store`. What the
operands read may be the object that is stored. -/
def Eff.steps (p t : Eff) : Except String Eff :=
  match clashIn p.all t.r, clashIn t.all p.w with
  | some l, _ | none, some l => .error (seqMsg l)
  | none, none => .ok (p.join t)

/-- `Eff.steps` for one operand more, `a`, unsequenced with the others. -/
def Eff.steps' (p a t : Eff) : Except String Eff := do (← Eff.unseq a p).steps t

section

variable (locals : List Ident)

/-- The object a name denotes: one of the function's, or one of static
storage duration (§6.2.1p4). -/
def locOf (x : Ident) : Loc :=
  .obj (if locals.contains x then .auto x else .stat x) [] false

/-- The value of a constant index. -/
def constIdx : Expr → Option Int
  | .intConst _ c => some c
  | .cast _ _ e => constIdx e
  | _ => none

/-- The object an lvalue designates (§6.3.2.1p1): an object by its name,
a member or an element of one (the elaborator writes `a[i]` as `*(a + i)`
with the index checked), the object the elaborator stored a value in to
take its member (`*(e, &lv)`), or one a pointer points to. -/
def objOf : Expr → Loc
  | .var x => locOf locals x
  | .member e .struct _ f => (objOf e).step (.fld f) false
  | .member e .union _ _ => (objOf e).cutHere
  | .deref (.ptrAdd _ (.decay lv) g) =>
    match constIdx g with
    | some c => (objOf lv).step (.idx c) false
    | none => (objOf lv).step .elem false
  | .deref (.comma _ (.addrOf lv)) => objOf lv
  -- what a pointer of the function points to, `*p` checked not to be null
  -- (`*(1 / (p != 0), p)`), or an element of what a counted pointer points
  -- to
  | .deref (.comma _ (.load (.pointer _ _) (.var x))) | .deref (.load (.pointer _ _) (.var x)) =>
    .obj (.ptr x) [] false
  | .deref (.ptrAdd _ (.load (.pointer _ _) (.var x)) g) =>
    match constIdx g with
    | some c => .obj (.ptr x) [.idx c] false
    | none => .obj (.ptr x) [.elem] false
  -- a register of a device, `*(volatile T *)ADDRESS` (§6.3.2.3p5)
  | .deref (.cast _ _ e) =>
    match constIdx e with
    | some a => .obj (.dev a) [] false
    | none => .mem
  | _ => .mem

/-- The object of a volatile access: a device register (the profile has
no other volatile object), at an address the check may not know. -/
def volOf (lv : Expr) : Loc :=
  match objOf locals lv with
  | .obj (.dev a) p c => .obj (.dev a) p c
  | _ => .obj .devAny [] true

/-- Whether a call is an operator of the source (`ownFun`). -/
def ownCall : Expr → Bool
  | .funcAddr f => ownFun f
  | _ => false

/-- The bytes that `e` loads and puts together with shifts and `|`, each with
the bits of it that the bits `m` of the value of `e` come from; `none` if `e`
is anything else. A bit-field is read so (`Elab.bitLoad`), and only its own
bits count as read: the others are other objects. -/
def bitReads (m : Nat) : Expr → Option (List (Loc × Loc))
  | .cast _ _ (.load (.int .uchar) lv) =>
    let l := objOf locals lv
    some [(l, l.step (.bits (m % 256)) false)]
  | .binop .shl _ e (.intConst _ s) => bitReads (m / 2 ^ s.toNat) e
  | .binop .shr _ e (.intConst _ s) => bitReads (m * 2 ^ s.toNat) e
  | .binop .bor _ a b => do return (← bitReads m a) ++ (← bitReads m b)
  | _ => none

/-- The effects `a` of the operator `op` on `e1` and `e2`, where the bits that
`e2` masks out of the bytes in `e1` do not count as read. -/
def maskEff (op : DataModel.ArithOp) (e1 e2 : Expr) (a : Eff) : Eff :=
  match op, e2 with
  | .band, .intConst _ m =>
    match bitReads locals m.toNat e1 with
    | some ls => { a with r := ls.foldl (fun r l => l.2 :: r.erase l.1) a.r }
    | none => a
  | _, _ => a

/-- The bits of the byte `lhs` that the assignment to a bit-field stores
there, if `rhs` is what `Elab.bitStores` gives: the other bits are those
the byte has, `(lhs & keep) | (new & mask)`; and the bits it keeps, as they
count as read (`bitReads`). -/
def bitsOf (lhs rhs : Expr) : Option (Nat × Loc) :=
  match rhs with
  | .cast _ _ (.binop .bor _ (.binop .band _ (.cast _ _ (.load _ lv)) (.intConst _ keep))
      (.binop .band _ _ (.intConst _ mask))) =>
    if decide (objOf locals lv = objOf locals lhs) && decide (0 ≤ mask) then
      some (mask.toNat, (objOf locals lv).step (.bits (keep.toNat % 256)) false)
    else none
  | _ => none

/-- The assignment of a value with the effects `b` to the object `lhs`, whose
designation has the effects `a` (§6.5.16p3). A step that stores a bit-field
from the elaborator's object reads the other bits of the byte only to keep
them. -/
def assignEff (a b : Eff) (lhs rhs : Expr) : Except String Eff := do
  let t := objOf locals lhs
  let own (l : Loc) : Bool :=
    match l with
    | .obj (.stat x) .. | .obj (.auto x) .. => ownName x
    | _ => false
  match bitsOf locals lhs rhs with
  | some (m, kept) =>
    if b.all.isEmpty && b.r.any own then
      let a ← Eff.unseq a { b with r := b.r.erase kept }
      a.store (t.step (.bits m) false)
    else (← Eff.unseq a b).store t
  | none => (← Eff.unseq a b).store t

mutual

/-- The objects the evaluation of the rvalue `e` reads and modifies, or why
two of its evaluations are unsequenced and conflict (§6.5p2). -/
def rvEff : Expr → Except String Eff
  | .intConst .. | .nullPtr _ | .funcAddr _ | .var _ => .ok {}
  -- an lvalue in place of an rvalue, which the semantics does not take
  | .deref e => rvEff e
  | .member e .. => lvEff e
  | .load _ lv => do
    let a ← lvEff lv
    .ok { a with r := objOf locals lv :: a.r }
  -- an access to a volatile object is a side effect (§5.1.2.3p2)
  | .vload _ lv => do
    let a ← lvEff lv
    .ok { a with d := volOf locals lv :: a.d }
  | .addrOf lv | .decay lv => lvEff lv
  | .unop _ _ e | .lnot e | .cast _ _ e => rvEff e
  | .binop op _ e1 e2 => do .ok (maskEff locals op e1 e2 (← Eff.unseq (← rvEff e1) (← rvEff e2)))
  | .cmp _ _ e1 e2 | .ptrCmp _ e1 e2 | .ptrAdd _ e1 e2 | .ptrDiff _ e1 e2 => do
    Eff.unseq (← rvEff e1) (← rvEff e2)
  | .logAnd e1 e2 | .logOr e1 e2 => do
    .ok (Eff.seq (← rvEff e1) (← rvEff e2))
  -- the elaborator keeps the value of an operand (`keepEff`)
  | .comma (.assign _ (.var x) rhs) e2 => do
    let a ← rvEff rhs
    if ownName x then
      let s ← keepEff e2
      s.1.steps' a s.2
    -- `x++` of a floating object: the value is the one the elaborator kept
    -- before (§6.5.2.4p2), and the store is not done before it
    else if ownRead e2 then a.store (locOf locals x)
    else .ok (Eff.seq (← a.store (locOf locals x)) (← rvEff e2))
  | .comma (.assign _ lhs rhs) e2 => do
    let a ← assignEff locals (← lvEff lhs) (← rvEff rhs) lhs rhs
    if ownRead e2 then .ok a else .ok (Eff.seq a (← rvEff e2))
  | .comma e1 e2 => do .ok (Eff.seq (← rvEff e1) (← rvEff e2))
  | .cond c e1 e2 => do
    .ok (Eff.seq (← rvEff c) (Eff.join (← rvEff e1) (← rvEff e2)))
  | .assign _ lhs rhs => do assignEff locals (← lvEff lhs) (← rvEff rhs) lhs rhs
  -- the value of the left operand is read, unsequenced with the right one
  -- (§6.5.16p3, §6.5.16.2p3)
  | .assignOp _ _ _ _ lhs rhs | .ptrAssignAdd _ _ lhs rhs => do
    let l ← lvEff lhs
    let a ← Eff.unseq { l with r := objOf locals lhs :: l.r } (← rvEff rhs)
    a.store (objOf locals lhs)
  | .vstore _ lhs rhs => do
    let a ← Eff.unseq (← lvEff lhs) (← rvEff rhs)
    a.store (volOf locals lhs)
  | .call _ f args => do
    let a ← argsEff (← rvEff f) args
    .ok (if ownCall f then a else a.done)

/-- The effects of the steps that follow a value the elaborator has kept in
an object of its own: those of the other values it keeps, operands of the
same operator of the source, and those of the assignments that store the
result, which are one side effect of the source, not done before the value
of the expression is (§6.5.16p3, §6.5.2.4p2). -/
def keepEff : Expr → Except String (Eff × Eff)
  | .comma (.assign _ (.var x) rhs) e2 => do
    let a ← rvEff rhs
    let s ← keepEff e2
    if ownName x then .ok (← Eff.unseq a s.1, s.2)
    else .ok (s.1, (← a.store (locOf locals x)).join s.2)
  | .comma e1 e2 => do
    let a ← rvEff e1
    let s ← keepEff e2
    .ok (s.1, a.join s.2)
  | .cast _ _ e | .unop _ _ e | .lnot e | .deref e => do .ok ({}, ← rvEff e)
  | .load _ lv => do
    let a ← lvEff lv
    .ok ({}, { a with r := objOf locals lv :: a.r })
  | .assign _ lhs rhs => do .ok ({}, ← assignEff locals (← lvEff lhs) (← rvEff rhs) lhs rhs)
  | .vstore _ lhs rhs => do
    let a ← Eff.unseq (← lvEff lhs) (← rvEff rhs)
    .ok ({}, ← a.store (volOf locals lhs))
  | .member e .. | .addrOf e | .decay e => do .ok ({}, ← lvEff e)
  | .call _ f args => do
    let a ← argsEff (← rvEff f) args
    .ok ({}, if ownCall f then a else a.done)
  | .binop op _ e1 e2 => do .ok ({}, maskEff locals op e1 e2 (← Eff.unseq (← rvEff e1) (← rvEff e2)))
  | .intConst .. => .ok ({}, {})
  | _ => .error "steps the check of sequencing does not know"

/-- The objects the evaluation of the lvalue `e` reads and modifies to
designate its object, not counting that object (§6.3.2.1p1): the pointer
of `*p`, the index of `a[i]`. -/
def lvEff : Expr → Except String Eff
  | .var _ => .ok {}
  | .member e .. => lvEff e
  | .deref e => rvEff e
  | _ => .error "an lvalue the check of sequencing does not know"

/-- The arguments of a call, unsequenced with each other and with what
comes before them (§6.5.2.2p10). -/
def argsEff (acc : Eff) : List Expr → Except String Eff
  | [] => .ok acc
  | e :: es => do
    let a ← Eff.unseq acc (← rvEff e)
    argsEff a es

end

end

/-- The lvalue `lv` without its value computations and side effects: the path
from its object is as before (`objOf`), but an index that is not a constant is
some value. -/
def skel : Expr → Expr
  | .member e k t f => .member (skel e) k t f
  | .deref (.ptrAdd t (.decay lv) g) => .deref (.ptrAdd t (.decay (skel lv)) (some g))
  | .deref (.ptrAdd t p g) => .deref (.ptrAdd t p (some g))
  | .deref (.comma _ (.load t (.var x))) => .deref (.load t (.var x))
  | .deref (.comma _ (.addrOf lv)) => skel lv
  | e => e
where
  /-- The index `g` if it is a constant, and another expression if not. -/
  some (g : Expr) : Expr := if (constIdx g).isSome then g else .unop .neg .int (.intConst .int 1)

mutual

/-- The expression `e` with the lvalue `cur` for `*P`, where `P` is the
elaborator's object for an address (`Elab.placeName`) and `cur` the lvalue
whose address it holds (§6.5.16p3: the source designates the object once). The
value computations and side effects of that lvalue are in the assignment of `P`
only (`skel`). -/
def unplace (cur : Option Expr) : Expr → Expr
  | .comma (.assign t (.var x) a) e2 =>
    let next := match a with
      | .decay lv | .addrOf lv => if x == adrName then some (skel lv) else cur
      | _ => cur
    .comma (.assign t (.var x) (unplace cur a)) (unplace next e2)
  | .deref (.load t (.var x)) =>
    if x == adrName then cur.getD (.deref (.load t (.var x))) else .deref (.load t (.var x))
  | .deref e => .deref (unplace cur e)
  | .member e k t f => .member (unplace cur e) k t f
  | .load t e => .load t (unplace cur e)
  | .vload k e => .vload k (unplace cur e)
  | .addrOf e => .addrOf (unplace cur e)
  | .decay e => .decay (unplace cur e)
  | .unop o k e => .unop o k (unplace cur e)
  | .lnot e => .lnot (unplace cur e)
  | .cast a b e => .cast a b (unplace cur e)
  | .binop o k a b => .binop o k (unplace cur a) (unplace cur b)
  | .cmp o k a b => .cmp o k (unplace cur a) (unplace cur b)
  | .ptrCmp o a b => .ptrCmp o (unplace cur a) (unplace cur b)
  | .ptrAdd t a b => .ptrAdd t (unplace cur a) (unplace cur b)
  | .ptrDiff t a b => .ptrDiff t (unplace cur a) (unplace cur b)
  | .logAnd a b => .logAnd (unplace cur a) (unplace cur b)
  | .logOr a b => .logOr (unplace cur a) (unplace cur b)
  | .comma a b => .comma (unplace cur a) (unplace cur b)
  | .cond c a b => .cond (unplace cur c) (unplace cur a) (unplace cur b)
  | .assign t a b => .assign t (unplace cur a) (unplace cur b)
  | .assignOp k o c p a b => .assignOp k o c p (unplace cur a) (unplace cur b)
  | .ptrAssignAdd t p a b => .ptrAssignAdd t p (unplace cur a) (unplace cur b)
  | .vstore k a b => .vstore k (unplace cur a) (unplace cur b)
  | .call t f args => .call t (unplace cur f) (unplaceArgs cur args)
  | e => e

/-- `unplace` of the arguments of a call. -/
def unplaceArgs (cur : Option Expr) : List Expr → List Expr
  | [] => []
  | e :: es => unplace cur e :: unplaceArgs cur es

end

/-- A full expression (§6.8p4): its evaluations checked. -/
def seqExpr (locals : List Ident) (e : Expr) : Except String Unit := do
  let _ ← rvEff locals (unplace none e)
  .ok ()

/-- The objects of the function whose addresses the statement `s` assigns
to an object of pointer type (`ownAt`), maybe converted to add a `const`:
a pointer of the function may point to them. -/
def heldStmt : Stmt → List Ident
  | .expr (.assign (.pointer _ _) _ (.addrOf (.var x)))
  | .expr (.assign (.pointer _ _) _ (.cast _ _ (.addrOf (.var x)))) => [x]
  | .seq s1 s2 | .ite _ s1 s2 => heldStmt s1 ++ heldStmt s2
  | .while _ b | .doWhile b _ | .switch _ _ b | .for _ _ b | .block _ b | .labeled _ b =>
    heldStmt b
  | _ => []

/-- Every full expression of the statement `s`, the objects of the
function being `locals` and the objects its blocks declare. -/
def seqStmt (held locals : List Ident) : Stmt → Except String Unit
  | .skip | .break | .continue | .goto _ | .uninit .. | .return none => .ok ()
  | .expr e | .return (some e) => seqExpr locals e
  | .seq s1 s2 => do seqStmt held locals s1; seqStmt held locals s2
  | .ite c s1 s2 => do seqExpr locals c; seqStmt held locals s1; seqStmt held locals s2
  | .while c b | .doWhile b c | .switch _ c b => do seqExpr locals c; seqStmt held locals b
  | .for c st b => do
    if let some c := c then seqExpr locals c
    if let some st := st then seqExpr locals st
    seqStmt held locals b
  | .block decls b => seqStmt held ((decls.map (·.1)).filter (!held.contains ·) ++ locals) b
  | .labeled _ s => seqStmt held locals s

/-- The check of sequencing of a program: every function's body, with its
parameters as its objects. -/
def seqProg (prog : Program) : Except String Unit :=
  prog.funs.forM fun fd =>
    -- an object a pointer of the function may point to is taken as one of
    -- static storage duration, which a pointer may reach (`Root.clash`)
    let held := heldStmt fd.body
    (seqStmt held ((fd.params.map (·.1)).filter (!held.contains ·)) fd.body).mapError fun e => s!"{fd.name}: {e}"

end safecc.Safe
