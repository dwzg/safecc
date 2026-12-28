-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Interp

/-!
# Verification conditions for the functions for floating arithmetic

The functions of `safecc.Front.Fp.Helpers` are core programs on integers:
their objects are integers and pointers to integers of the caller; they
have no loops but one, and no jumps. For such a function `wp` computes
from the text a proposition about natural numbers and integers that says
what the function does, without the memory and the fuel of the
interpreter. `safecc.Front.Fp.Sound` proves that the interpreter does it.

* A value (`V`) has the kind of its type (§6.2.5), with a natural number
  for an unsigned one. A pointer is the index of the object it designates.
* The objects are a list of cells (`Cell`), each with its type and its
  value, or none while it is indeterminate (§6.2.4p6, §6.7.9p10). First
  come those that existed when the function was called (`St.O`), of which
  it can reach those it has pointers to; then its own, parameters and
  then the objects of its blocks (`St.L`).
* An expression without side effects has a value (`ev`), and a condition
  under which it is defined and has it (`ok`): no signed overflow
  (§6.5p5), shift distances less than the width (§6.5.7p3), objects that
  are not indeterminate (§6.3.2.1p2), and the conditions of the functions
  it calls (`Fns`).

A condition may ask for more than the standard does, never for less: an
operation that no function needs has the condition `False`.
-/

namespace safecc.Front.Fp

open safecc.C

/-- A value (§6.2.5). -/
inductive V where
  | i32 (z : Int)
  | u32 (n : Nat)
  | i64 (z : Int)
  | u64 (n : Nat)
  /-- A pointer to the object with this index. -/
  | ptr (i : Nat)
  /-- A `long double`: the low and the high half of its encoding. -/
  | agg (lo hi : Nat)
  /-- What a call of a function that returns `void` gives (§6.3.2.2). -/
  | void
  deriving DecidableEq, Repr, Inhabited

/-- The structure that holds a `long double` in the core program
(`Elab.Fp.ldDef`). -/
def ldTy : CType := .composite .struct ".ld"

/-- Whether a value compares unequal to 0 (§6.3.1.2, §6.8.4.1p2). -/
def V.truth : V → Prop
  | .i32 z | .i64 z => z ≠ 0
  | .u32 n | .u64 n => n ≠ 0
  | _ => False

instance : DecidablePred V.truth := fun v => by
  cases v <;> unfold V.truth <;> infer_instance

/-- Whether the value is a number. -/
def V.num : V → Prop
  | .i32 _ | .u32 _ | .i64 _ | .u64 _ => True
  | _ => False

/-- Whether the value is not a pointer: it means the same wherever the
objects are. -/
def V.flat : V → Prop
  | .ptr _ => False
  | _ => True

/-- The value is one of the type (§6.2.5). -/
def V.hasTy : V → CType → Prop
  | .i32 _, .int .int | .u32 _, .int .uint | .i64 _, .int .llong | .u64 _, .int .ullong => True
  | .ptr _, .pointer .. => True
  | .agg _ _, .composite .struct ".ld" => True
  | .void, .void => True
  | _, _ => False

/-- The value of the type of an integer that a number has: 1 or 0
(§6.5.8p6). -/
def ofProp (p : Prop) [Decidable p] : V := .i32 (if p then 1 else 0)

/-- `c ? a : b` (§6.5.15p4). -/
def V.sel (p : Prop) [Decidable p] : V → V → V
  | .i32 a, .i32 b => .i32 (if p then a else b)
  | .u32 a, .u32 b => .u32 (if p then a else b)
  | .i64 a, .i64 b => .i64 (if p then a else b)
  | .u64 a, .u64 b => .u64 (if p then a else b)
  | a, b => if p then a else b

/-- The values of `int` and `long long` (§5.2.4.2.1, with the widths of
RISC-V). -/
def inI32 (z : Int) : Prop := -2147483648 ≤ z ∧ z < 2147483648
def inI64 (z : Int) : Prop := -9223372036854775808 ≤ z ∧ z < 9223372036854775808

/-! ## Operators -/

/-- `a - b` modulo `M`, for `a, b < M` (§6.2.5p9). -/
def wsub (M a b : Nat) : Nat := (a + M - b) % M

/-- Operators on `unsigned long long` and `unsigned int`, reduced modulo
`M` (§6.2.5p9, §6.5.5p5). -/
def opU (M : Nat) (op : DataModel.ArithOp) (a b : Nat) : Prop × Nat :=
  match op with
  | .add => (True, (a + b) % M)
  | .sub => (True, wsub M a b)
  | .mul => (True, a * b % M)
  | .div => (b ≠ 0, a / b)
  | .band => (True, a &&& b)
  | .bor => (True, a ||| b)
  | .bxor => (True, a ^^^ b)
  | _ => (False, 0)

/-- Shifts of an unsigned value of `w` bits (§6.5.7). -/
def shU (w : Nat) (op : DataModel.ArithOp) (a : Nat) (s : Int) : Prop × Nat :=
  match op with
  | .shl => (0 ≤ s ∧ s < w, a * 2 ^ s.toNat % 2 ^ w)
  | .shr => (0 ≤ s ∧ s < w, a / 2 ^ s.toNat)
  | _ => (False, 0)

/-- Operators on `int` (§6.5p5, §6.5.5p5, p6, §6.5.7p3 to p5). -/
def opI (op : DataModel.ArithOp) (a b : Int) : Prop × Int :=
  match op with
  | .add => (inI32 (a + b), a + b)
  | .sub => (inI32 (a - b), a - b)
  | .div => (b ≠ 0 ∧ inI32 (a.tdiv b), a.tdiv b)
  | .shl => (0 ≤ b ∧ b < 32 ∧ 0 ≤ a ∧ inI32 (a * 2 ^ b.toNat), a * 2 ^ b.toNat)
  | .shr => (0 ≤ b ∧ b < 32, a / 2 ^ b.toNat)
  | .band => (0 ≤ a ∧ 0 ≤ b, (a.toNat &&& b.toNat : Nat))
  | .bor => (0 ≤ a ∧ 0 ≤ b, (a.toNat ||| b.toNat : Nat))
  | _ => (False, 0)

def V.bin (op : DataModel.ArithOp) (k : IntKind) : V → V → Prop × V
  | .u64 a, .u64 b => (k = .ullong ∧ (opU 18446744073709551616 op a b).1,
      .u64 (opU 18446744073709551616 op a b).2)
  | .u64 a, .i32 s => (k = .ullong ∧ (shU 64 op a s).1, .u64 (shU 64 op a s).2)
  | .u32 a, .u32 b => (k = .uint ∧ (opU 4294967296 op a b).1, .u32 (opU 4294967296 op a b).2)
  | .i32 a, .i32 b => (k = .int ∧ (opI op a b).1, .i32 (opI op a b).2)
  | _, _ => (False, .i32 0)

/-- Unary minus on `int` (§6.5.3.3p3). -/
def V.neg (op : UnOp) (k : IntKind) : V → Prop × V
  | .i32 a => (op = .neg ∧ k = .int ∧ inI32 (-a), .i32 (-a))
  | _ => (False, .i32 0)

/-- Comparisons (§6.5.8p6, §6.5.9p3). -/
def cmpN (op : DataModel.CmpOp) (a b : Nat) : V :=
  match op with
  | .lt => ofProp (a < b) | .le => ofProp (a ≤ b) | .gt => ofProp (a > b)
  | .ge => ofProp (a ≥ b) | .eq => ofProp (a = b) | .ne => ofProp (a ≠ b)

def cmpI (op : DataModel.CmpOp) (a b : Int) : V :=
  match op with
  | .lt => ofProp (a < b) | .le => ofProp (a ≤ b) | .gt => ofProp (a > b)
  | .ge => ofProp (a ≥ b) | .eq => ofProp (a = b) | .ne => ofProp (a ≠ b)

def V.cmp (op : DataModel.CmpOp) (k : IntKind) : V → V → Prop × V
  | .u64 a, .u64 b => (k = .ullong, cmpN op a b)
  | .u32 a, .u32 b => (k = .uint, cmpN op a b)
  | .i32 a, .i32 b => (k = .int, cmpI op a b)
  | .i64 a, .i64 b => (k = .llong, cmpI op a b)
  | _, _ => (False, .i32 0)

/-- Conversions between the integer types (§6.3.1.3). To `int`, only of
values it has. -/
def V.cast (t : CType) (v : V) : Prop × V :=
  match t with
  | .int .ullong =>
    match v with
    | .i32 z | .i64 z => (True, .u64 (z % 18446744073709551616).toNat)
    | .u32 n | .u64 n => (True, .u64 n)
    | _ => (False, .i32 0)
  | .int .uint =>
    match v with
    | .i32 z => (True, .u32 (z % 4294967296).toNat)
    | .u64 n => (True, .u32 (n % 4294967296))
    | .u32 n => (True, .u32 n)
    | _ => (False, .i32 0)
  | .int .int =>
    match v with
    | .i32 z => (True, .i32 z)
    | .u32 n | .u64 n => (n < 2147483648, .i32 n)
    | _ => (False, .i32 0)
  | .int .llong =>
    match v with
    | .i32 z | .i64 z => (True, .i64 z)
    | .u32 n => (True, .i64 n)
    | .u64 n => (True, .i64 (Int.bmod n 18446744073709551616))
    | _ => (False, .i32 0)
  | _ => (False, .i32 0)

/-- A constant (§6.4.4.1). -/
def constV (k : IntKind) (v : Int) : Prop × V :=
  match k with
  | .int => (inI32 v, .i32 v)
  | .uint => (0 ≤ v ∧ v < 4294967296, .u32 v.toNat)
  | .ullong => (0 ≤ v ∧ v < 18446744073709551616, .u64 v.toNat)
  | .llong => (inI64 v, .i64 v)
  | _ => (False, .i32 0)

/-! ## Objects -/

/-- An object: its type, and its value unless it is indeterminate. -/
structure Cell where
  ty : CType
  val : Option V := none
  deriving Inhabited

/-- The objects: those of the callers, and those of the function. -/
structure St where
  O : List Cell
  L : List Cell

/-- All of them, in the order in which they were allocated. -/
def St.H (S : St) : List Cell := S.O ++ S.L

/-- The object with the index `i`. -/
def St.get? (S : St) (i : Nat) : Option Cell :=
  if i < S.O.length then S.O[i]? else S.L[i - S.O.length]?

/-- The objects after the one with the index `i` is replaced. -/
def St.set (S : St) (i : Nat) (c : Cell) : St :=
  if i < S.O.length then { S with O := S.O.set i c } else { S with L := S.L.set (i - S.O.length) c }

/-- The identifiers in scope, each with the position of its object among
those of the function. -/
abbrev Names := List (Ident × Nat)

/-- A function without side effects that others call: its type, the
condition of a call, and the value. -/
structure PFn where
  ty : CType
  pre : List V → Prop
  val : List V → V

/-- A function that also changes objects of its caller, through pointers:
the value and the objects after the call. -/
structure EFn where
  ty : CType
  pre : List V → List Cell → Prop
  out : List V → List Cell → V × List Cell

/-- The functions that may be called. -/
structure Fns where
  p : Ident → Option PFn := fun _ => none
  e : Ident → Option EFn := fun _ => none

/-! ## Expressions without side effects -/

/-- The object an lvalue designates (§6.3.2.1p1): one with a name, or one
that a pointer with a name points to (§6.5.3.2p4). The pointer may be
checked first not to be a null pointer, `*(1 / (p != 0), p)`: the form
that the safe profile asks for (`Elab.nullGuard`). A pointer of these
functions points to an object, so the check changes nothing. -/
def lvI (E : Names) (S : St) : Expr → Option Nat
  | .var x => (E.lookup x).map (S.O.length + ·)
  | .deref (.load t (.var x)) =>
    match E.lookup x with
    | some i =>
      match S.L[i]? with
      | some ⟨t', some (.ptr j)⟩ => if t' = t then some j else none
      | _ => none
    | none => none
  | .deref (.comma (.binop .div .int (.intConst .int 1) (.ptrCmp .ne (.load u (.var y)) (.nullPtr _)))
      (.load t (.var x))) =>
    match E.lookup x with
    | some i =>
      match S.L[i]? with
      | some ⟨t', some (.ptr j)⟩ => if t' = t ∧ u = t ∧ y = x then some j else none
      | _ => none
    | none => none
  | _ => none

/-- The value of an object of the type `t` (§6.3.2.1p2). -/
def readV (S : St) (t : CType) : Option Nat → Prop × V
  | some i =>
    match S.get? i with
    | some ⟨t', some v⟩ => (t' = t, v)
    | _ => (False, .i32 0)
  | none => (False, .i32 0)

mutual
/-- The value of an expression without side effects. -/
def ev (F : Fns) (E : Names) (S : St) : Expr → V
  | .intConst k v => (constV k v).2
  | .load t e => (readV S t (lvI E S e)).2
  | .addrOf e => .ptr ((lvI E S e).getD 0)
  | .unop op k a => (V.neg op k (ev F E S a)).2
  | .binop op k a b => (V.bin op k (ev F E S a) (ev F E S b)).2
  | .cmp op k a b => (V.cmp op k (ev F E S a) (ev F E S b)).2
  | .cast _ t a => (V.cast t (ev F E S a)).2
  | .logAnd a b => ofProp ((ev F E S a).truth ∧ (ev F E S b).truth)
  | .logOr a b => ofProp ((ev F E S a).truth ∨ (ev F E S b).truth)
  | .cond c a b => V.sel (ev F E S c).truth (ev F E S a) (ev F E S b)
  | .call _ (.funcAddr g) args =>
    match F.p g with
    | some s => s.val (evs F E S args)
    | none => .i32 0
  | _ => .i32 0
def evs (F : Fns) (E : Names) (S : St) : List Expr → List V
  | [] => []
  | e :: es => ev F E S e :: evs F E S es
end

mutual
/-- An expression without side effects is defined and has the value `ev`. -/
def ok (F : Fns) (E : Names) (S : St) : Expr → Prop
  | .intConst k v => (constV k v).1
  | .load t e => (readV S t (lvI E S e)).1
  | .addrOf e => ∃ i, lvI E S e = some i ∧ i < S.O.length + S.L.length
  | .unop op k a => ok F E S a ∧ (V.neg op k (ev F E S a)).1
  | .binop op k a b => ok F E S a ∧ ok F E S b ∧ (V.bin op k (ev F E S a) (ev F E S b)).1
  | .cmp op k a b => ok F E S a ∧ ok F E S b ∧ (V.cmp op k (ev F E S a) (ev F E S b)).1
  | .cast _ t a => ok F E S a ∧ (V.cast t (ev F E S a)).1
  | .logAnd a b => ok F E S a ∧ (ev F E S a).num ∧
      ((ev F E S a).truth → ok F E S b ∧ (ev F E S b).num)
  | .logOr a b => ok F E S a ∧ (ev F E S a).num ∧
      (¬ (ev F E S a).truth → ok F E S b ∧ (ev F E S b).num)
  | .cond c a b => ok F E S c ∧ (ev F E S c).num ∧
      ((ev F E S c).truth → ok F E S a) ∧ (¬ (ev F E S c).truth → ok F E S b)
  | .call t (.funcAddr g) args =>
    match F.p g with
    | some s => s.ty = t ∧ oks F E S args ∧ s.pre (evs F E S args)
    | none => False
  | _ => False
def oks (F : Fns) (E : Names) (S : St) : List Expr → Prop
  | [] => True
  | e :: es => ok F E S e ∧ oks F E S es
end

/-! ## Expressions with side effects, and statements -/

/-- The object with the index `i` may be given the value `v` of the type
`t` (§6.5.16.1p2). A pointer is stored only in an object allocated after
the one it points to. -/
def okSet (S : St) (i : Nat) (t : CType) (v : V) : Prop :=
  (S.get? i).map (·.ty) = some t ∧ v.hasTy t ∧ (match v with | .ptr j => j < i | _ => True)

/-- `Q` holds for the value and the objects after an expression that is
evaluated as a statement, a condition or the right operand of an
assignment: a call, an assignment (§6.5.16.1), a compound assignment
(§6.5.16.2), or one without side effects. -/
def wpX (F : Fns) (E : Names) (S : St) (Q : V → St → Prop) : Expr → Prop
  | .assign t l r =>
    match lvI E S l with
    | some i => wpX F E S (fun v S' => okSet S' i t v ∧ Q v (S'.set i ⟨t, some v⟩)) r
    | none => False
  | .assignOp lk op ck post l r =>
    match lvI E S l with
    | some i => lk = ck ∧ (readV S (.int lk) (some i)).1 ∧ ok F E S r ∧
        let old := (readV S (.int lk) (some i)).2
        (V.bin op ck old (ev F E S r)).1 ∧ (V.bin op ck old (ev F E S r)).2.hasTy (.int lk) ∧
        Q (if post then old else (V.bin op ck old (ev F E S r)).2)
          (S.set i ⟨.int lk, some (V.bin op ck old (ev F E S r)).2⟩)
    | none => False
  | .call t (.funcAddr g) args =>
    match F.e g with
    | some s => s.ty = t ∧ oks F E S args ∧ s.pre (evs F E S args) S.H ∧
        Q (s.out (evs F E S args) S.H).1
          ⟨(s.out (evs F E S args) S.H).2.take S.O.length,
           (s.out (evs F E S args) S.H).2.drop S.O.length⟩
    | none => ok F E S (.call t (.funcAddr g) args) ∧ Q (ev F E S (.call t (.funcAddr g) args)) S
  | .logAnd a b => (ok F E S (.logAnd a b) ∧ Q (ev F E S (.logAnd a b)) S) ∨
      (ok F E S a ∧ (ev F E S a).num ∧
        ((ev F E S a).truth → wpX F E S (fun v S' => v.num ∧ Q (ofProp v.truth) S') b) ∧
        (¬ (ev F E S a).truth → Q (.i32 0) S))
  | e => ok F E S e ∧ Q (ev F E S e) S

/-- How a statement of a function ends (§6.8). -/
inductive End where
  | norm
  /-- `return` with a value (§6.8.6.4p3). -/
  | ret (v : V)
  deriving Inhabited

/-- The names of the objects of a block, the first at the position `n`. -/
def binds (n : Nat) : List (Ident × CType) → Names → Names
  | [], E => E
  | (x, _) :: ds, E => binds (n + 1) ds ((x, n) :: E)

/-- The types of the objects of the functions. -/
def okTy : CType → Bool
  | .int .int | .int .uint | .int .llong | .int .ullong => true
  | .pointer .. => true
  | _ => false

/-- `Q` holds for how the statement ends and the objects then. A loop has
an invariant with the number of steps that are left (§6.8.5.3p1). -/
def wp (F : Fns) : Stmt → Names → St → (End → St → Prop) → Prop
  | .skip, _, S, Q => Q .norm S
  | .expr e, E, S, Q => wpX F E S (fun _ S' => Q .norm S') e
  | .seq a b, E, S, Q => wp F a E S fun o S' =>
      match o with
      | .norm => wp F b E S' Q
      | .ret v => Q (.ret v) S'
  | .ite c a b, E, S, Q => wpX F E S (fun v S' =>
      v.num ∧ (v.truth → wp F a E S' Q) ∧ (¬ v.truth → wp F b E S' Q)) c
  | .return (some e), E, S, Q => wpX F E S (fun v S' => v.flat ∧ Q (.ret v) S') e
  | .block ds b, E, S, Q => (ds.all fun d => okTy d.2) = true ∧
      wp F b (binds S.L.length ds E) { S with L := S.L ++ ds.map fun d => ⟨d.2, none⟩ }
        fun o S' => Q o { S' with L := S'.L.take S.L.length }
  | .uninit x t, E, S, Q =>
    match E.lookup x with
    | some i => (S.L[i]?).map (·.ty) = some t ∧ Q .norm { S with L := S.L.set i ⟨t, none⟩ }
    | none => False
  | .for (some c) (some st) b, E, S, Q => ∃ (I : Nat → St → Prop) (n : Nat), I n S ∧
      ∀ n S, I n S → ok F E S c ∧ (ev F E S c).num ∧
        ((ev F E S c).truth → ∃ k, n = k + 1 ∧ wp F b E S fun o S' =>
          o = .norm ∧ wpX F E S' (fun _ S'' => I k S'') st) ∧
        (¬ (ev F E S c).truth → Q .norm S)
  | _, _, _, _ => False

/-- The arguments of a call are values of the types of the parameters
(§6.5.2.2p7). -/
def argsOk : List V → List CType → Prop
  | [], [] => True
  | v :: vs, t :: ts => v.hasTy t ∧ argsOk vs ts
  | _, _ => False

/-- The objects of the parameters of a call: they have the values of the
arguments (§6.9.1p10). -/
def cells : List (Ident × CType) → List V → List Cell
  | d :: ds, v :: vs => ⟨d.2, some v⟩ :: cells ds vs
  | _, _ => []

/-- The body of `fd`, called with the arguments `args` while the objects
of the callers are `O`, returns `r` and leaves the objects `O'`. -/
def bodyOk (F : Fns) (fd : FunDef) (args : List V) (O : List Cell) (r : V) (O' : List Cell) : Prop :=
  argsOk args (fd.params.map (·.2)) ∧ r.hasTy fd.ret ∧ r.flat ∧
    wp F fd.body (binds 0 fd.params []) ⟨O, cells fd.params args⟩ fun o S => o = .ret r ∧ S.O = O'

/-- The types of the parameters: those of the functions' objects, and the
structure that holds a `long double`. -/
def okPar (t : CType) : Bool := okTy t || t == ldTy

/-- The parameters of a function: distinct identifiers (§6.9.1p6) of the
types of the functions. -/
def parsOk (fd : FunDef) : Bool :=
  decide (fd.params.map (·.1)).Nodup && fd.params.all fun d => okPar d.2

/-- A function without side effects on its caller's objects does what `s`
says: its body returns the value, on all arguments that meet the
condition. -/
def POk (F : Fns) (fd : FunDef) (s : PFn) : Prop :=
  s.ty = fd.type ∧ parsOk fd = true ∧ ∀ args, s.pre args →
    (∀ v ∈ args, v.flat) ∧ bodyOk F fd args [] (s.val args) []

/-- The same for a function that changes objects of its caller. -/
def EOk (F : Fns) (fd : FunDef) (s : EFn) : Prop :=
  s.ty = fd.type ∧ parsOk fd = true ∧ ∀ args O, s.pre args O →
    bodyOk F fd args O (s.out args O).1 (s.out args O).2

/-- The same for such a function that returns `void`: its body reaches the
`}` (§6.9.1p12). -/
def VOk (F : Fns) (fd : FunDef) (s : EFn) : Prop :=
  s.ty = fd.type ∧ parsOk fd = true ∧ fd.ret = .void ∧ ∀ args O, s.pre args O →
    argsOk args (fd.params.map (·.2)) ∧ (s.out args O).1 = .void ∧
    wp F fd.body (binds 0 fd.params []) ⟨O, cells fd.params args⟩ fun o S =>
      o = .norm ∧ S.O = (s.out args O).2

end safecc.Front.Fp
