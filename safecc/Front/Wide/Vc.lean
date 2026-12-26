-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Run

/-!
# Verification conditions for the functions on 64-bit integers

The functions of `safecc.Front.Wide.Core` compute on words, `int`s and
pairs of words in objects of their own; they have no pointers, and call
functions like themselves. For such a function `wp` computes from its text
a proposition on numbers that says what it does.
`safecc.Front.Wide.Sound` proves that the interpreter does it.

A condition may ask for more than the standard does, never for less: an
operation that no function needs has the condition `False`.
-/

namespace safecc.Front.Wide

open safecc.C

/-- A value: an `unsigned`, an `int`, or a pair of words, the low one
first. -/
inductive HV where
  | u (n : Nat)
  | i (z : Int)
  | l (lo hi : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- An object: of type `unsigned`, `int`, or the structure of two words,
with the parts of its value that are not indeterminate (§6.2.4p6). -/
inductive Cell where
  | u (n : Option Nat)
  | i (z : Option Int)
  | l (lo hi : Option Nat)
  deriving DecidableEq, Repr, Inhabited

def Cell.ty : Cell → CType
  | .u _ => U
  | .i _ => I
  | .l _ _ => S

/-- An object of the type before anything is stored in it. -/
def Cell.new (t : CType) : Cell :=
  if t = U then .u none else if t = I then .i none else .l none none

/-- The object that holds a value. -/
def HV.cell : HV → Cell
  | .u n => .u (some n)
  | .i z => .i (some z)
  | .l a b => .l (some a) (some b)

def HV.ty : HV → CType
  | .u _ => U
  | .i _ => I
  | .l _ _ => S

/-- The types of the functions. -/
def okTy (t : CType) : Bool := t = U || t = I || t = S

def inI32 (z : Int) : Prop := -2147483648 ≤ z ∧ z < 2147483648

instance (z : Int) : Decidable (inI32 z) := by unfold inI32; infer_instance

/-- Whether a value compares unequal to 0 (§6.8.4.1p2). -/
def HV.truth : HV → Prop
  | .u n => n ≠ 0
  | .i z => z ≠ 0
  | .l .. => False

instance (v : HV) : Decidable v.truth := by
  cases v <;> unfold HV.truth <;> infer_instance

/-- Whether the value is a number. -/
def HV.num : HV → Prop
  | .l .. => False
  | _ => True

/-- 1 or 0 of type `int` (§6.5.8p6). -/
def ofProp (p : Prop) [Decidable p] : HV := .i (if p then 1 else 0)

theorem truth_ofProp {p : Prop} [Decidable p] : (ofProp p).truth ↔ p := by
  show (if p then (1 : Int) else 0) ≠ 0 ↔ p
  split <;> simp_all

/-! ## Operators -/

/-- Operators on `unsigned` (§6.2.5p9, §6.5.5p5). -/
def opU (op : DataModel.ArithOp) (a b : Nat) : Prop × Nat :=
  match op with
  | .add => (True, (a + b) % 4294967296)
  | .sub => (True, (a + 4294967296 - b) % 4294967296)
  | .mul => (True, a * b % 4294967296)
  | .div => (b ≠ 0, a / b)
  | .rem => (b ≠ 0, a % b)
  | .band => (True, a &&& b)
  | .bor => (True, a ||| b)
  | .bxor => (True, a ^^^ b)
  | _ => (False, 0)

/-- Shifts of an `unsigned` by `s` (§6.5.7p3 to p5). -/
def shU (op : DataModel.ArithOp) (a s : Nat) : Prop × Nat :=
  match op with
  | .shl => (s < 32, a * 2 ^ s % 4294967296)
  | .shr => (s < 32, a / 2 ^ s)
  | _ => (False, 0)

def HV.bin (op : DataModel.ArithOp) (k : IntKind) : HV → HV → Prop × HV
  | .u a, .u b =>
    if op.isShift then (k = .uint ∧ (shU op a b).1, .u (shU op a b).2)
    else (k = .uint ∧ (opU op a b).1, .u (opU op a b).2)
  | .u a, .i s => (k = .uint ∧ 0 ≤ s ∧ (shU op a s.toNat).1, .u (shU op a s.toNat).2)
  | .i a, .i b => (k = .int ∧ (op = .sub ∧ inI32 (a - b) ∨ op = .div ∧ b = 1), .i (if op = .div then a else a - b))
  | _, _ => (False, .i 0)

/-- Comparisons (§6.5.8p6, §6.5.9p3). -/
def cmpP (op : DataModel.CmpOp) (a b : Int) : HV :=
  match op with
  | .lt => ofProp (a < b) | .le => ofProp (a ≤ b) | .gt => ofProp (a > b)
  | .ge => ofProp (a ≥ b) | .eq => ofProp (a = b) | .ne => ofProp (a ≠ b)

def cmpU (op : DataModel.CmpOp) (a b : Nat) : HV :=
  match op with
  | .lt => ofProp (a < b) | .le => ofProp (a ≤ b) | .gt => ofProp (a > b)
  | .ge => ofProp (a ≥ b) | .eq => ofProp (a = b) | .ne => ofProp (a ≠ b)

def HV.cmp (op : DataModel.CmpOp) (k : IntKind) : HV → HV → Prop × HV
  | .u a, .u b => (k = .uint, cmpU op a b)
  | .i a, .i b => (k = .int, cmpP op a b)
  | _, _ => (False, .i 0)

/-- Conversions to `unsigned` (§6.3.1.3p2). -/
def HV.cast (t : CType) : HV → Prop × HV
  | .i z => (t = U, .u (z % 4294967296).toNat)
  | .u n => (t = U, .u n)
  | _ => (False, .i 0)

/-- Unary operators (§6.5.3.3p4): the complement of an `unsigned`. -/
def HV.un (op : UnOp) (k : IntKind) : HV → Prop × HV
  | .u n => (op = .bnot ∧ k = .uint, .u (4294967295 - n))
  | _ => (False, .i 0)

/-- `c ? a : b` (§6.5.15p4). -/
def HV.sel (p : Prop) [Decidable p] : HV → HV → HV
  | .u a, .u b => .u (if p then a else b)
  | .i a, .i b => .i (if p then a else b)
  | .l a a', .l b b' => .l (if p then a else b) (if p then a' else b')
  | a, b => if p then a else b

theorem sel_eq (p : Prop) [Decidable p] (a b : HV) : HV.sel p a b = if p then a else b := by
  unfold HV.sel; split <;> split <;> rfl

/-! ## Objects -/

abbrev Store := List (Ident × Cell)

def Store.set (σ : Store) (x : Ident) (c : Cell) : Store :=
  match σ with
  | [] => []
  | (y, d) :: σ => if x == y then (y, c) :: σ else (y, d) :: Store.set σ x c

/-- A function: its type, and the value of a call. -/
structure HFn where
  ty : CType
  pre : List HV → Prop
  val : List HV → HV

/-- The functions that may be called. -/
abbrev Fns := Ident → Option HFn

/-- The value of an lvalue of type `t` (§6.3.2.1p2): a named object, or a
member of one. -/
def readV (σ : Store) (t : CType) : Expr → Prop × HV
  | .var x =>
    match σ.lookup x with
    | some (.u (some n)) => (t = U, .u n)
    | some (.i (some z)) => (t = I, .i z)
    | some (.l (some a) (some b)) => (t = S, .l a b)
    | _ => (False, .i 0)
  | .member (.var x) .struct tg m =>
    match σ.lookup x with
    | some (.l a b) =>
      if m = "lo" then (t = U ∧ tg = tag ∧ a.isSome, .u (a.getD 0))
      else (t = U ∧ tg = tag ∧ m = "hi" ∧ b.isSome, .u (b.getD 0))
    | _ => (False, .i 0)
  | _ => (False, .i 0)

/-- The objects after the value `v` of type `t` is stored (§6.5.16.1p2). -/
def writeV (σ : Store) (t : CType) (l : Expr) (v : HV) : Prop × Store :=
  match l, v with
  | .var x, v => ((σ.lookup x).map Cell.ty = some t ∧ v.ty = t, σ.set x v.cell)
  | .member (.var x) .struct tg m, .u n =>
    match σ.lookup x with
    | some (.l a b) =>
      if m = "lo" then (t = U ∧ tg = tag, σ.set x (.l (some n) b))
      else (t = U ∧ tg = tag ∧ m = "hi", σ.set x (.l a (some n)))
    | _ => (False, σ)
  | _, _ => (False, σ)

mutual
/-- The value of an expression. -/
def ev (F : Fns) (σ : Store) : Expr → HV
  | .intConst .uint v => .u v.toNat
  | .intConst _ v => .i v
  | .load t e => (readV σ t e).2
  | .unop op k a => (HV.un op k (ev F σ a)).2
  | .lnot a => ofProp (¬ (ev F σ a).truth)
  | .binop op k a b => (HV.bin op k (ev F σ a) (ev F σ b)).2
  | .cmp op k a b => (HV.cmp op k (ev F σ a) (ev F σ b)).2
  | .cast _ t a => (HV.cast t (ev F σ a)).2
  | .logAnd a b => ofProp ((ev F σ a).truth ∧ (ev F σ b).truth)
  | .logOr a b => ofProp ((ev F σ a).truth ∨ (ev F σ b).truth)
  | .cond c a b => HV.sel (ev F σ c).truth (ev F σ a) (ev F σ b)
  | .call _ (.funcAddr g) args =>
    match F g with
    | some s => s.val (evs F σ args)
    | none => .i 0
  | _ => .i 0
def evs (F : Fns) (σ : Store) : List Expr → List HV
  | [] => []
  | e :: es => ev F σ e :: evs F σ es
end

mutual
/-- An expression is defined and has the value `ev`. -/
def ok (F : Fns) (σ : Store) : Expr → Prop
  | .intConst k v => (k = .uint ∧ 0 ≤ v ∧ v < 4294967296) ∨ (k = .int ∧ inI32 v)
  | .load t e => (readV σ t e).1
  | .unop op k a => ok F σ a ∧ (HV.un op k (ev F σ a)).1
  | .lnot a => ok F σ a ∧ (ev F σ a).num
  | .binop op k a b => ok F σ a ∧ ok F σ b ∧ (HV.bin op k (ev F σ a) (ev F σ b)).1
  | .cmp op k a b => ok F σ a ∧ ok F σ b ∧ (HV.cmp op k (ev F σ a) (ev F σ b)).1
  | .cast _ t a => ok F σ a ∧ (HV.cast t (ev F σ a)).1
  | .logAnd a b => ok F σ a ∧ (ev F σ a).num ∧
      ((ev F σ a).truth → ok F σ b ∧ (ev F σ b).num)
  | .logOr a b => ok F σ a ∧ (ev F σ a).num ∧
      (¬ (ev F σ a).truth → ok F σ b ∧ (ev F σ b).num)
  | .cond c a b => ok F σ c ∧ (ev F σ c).num ∧
      ((ev F σ c).truth → ok F σ a) ∧ (¬ (ev F σ c).truth → ok F σ b)
  | .call t (.funcAddr g) args =>
    match F g with
    | some s => s.ty = t ∧ oks F σ args ∧ s.pre (evs F σ args)
    | none => False
  | _ => False
def oks (F : Fns) (σ : Store) : List Expr → Prop
  | [] => True
  | e :: es => ok F σ e ∧ oks F σ es
end

/-! ## Statements -/

/-- What an expression evaluated for its side effect does: an assignment
(§6.5.16.1) or a compound one (§6.5.16.2). -/
def wpX (F : Fns) (σ : Store) (Q : Store → Prop) : Expr → Prop
  | .assign t l r => ok F σ r ∧ (writeV σ t l (ev F σ r)).1 ∧ Q (writeV σ t l (ev F σ r)).2
  | .assignOp lk op ck _ l r => lk = ck ∧ ok F σ r ∧ (readV σ (.int lk) l).1 ∧
      (HV.bin op ck (readV σ (.int lk) l).2 (ev F σ r)).1 ∧
      (writeV σ (.int lk) l (HV.bin op ck (readV σ (.int lk) l).2 (ev F σ r)).2).1 ∧
      Q (writeV σ (.int lk) l (HV.bin op ck (readV σ (.int lk) l).2 (ev F σ r)).2).2
  | _ => False

/-- How a statement of a function ends (§6.8). -/
inductive End where
  | norm
  /-- `return` with a value (§6.8.6.4p3). -/
  | ret (v : HV)
  deriving Inhabited

/-- `Q` holds for how the statement ends and the objects then. A loop has
an invariant with the number of steps that are left (§6.8.5.3p1). -/
def wp (F : Fns) : Stmt → Store → (End → Store → Prop) → Prop
  | .skip, σ, Q => Q .norm σ
  | .expr e, σ, Q => wpX F σ (Q .norm) e
  | .seq a b, σ, Q => wp F a σ fun o σ' =>
      match o with
      | .norm => wp F b σ' Q
      | .ret v => Q (.ret v) σ'
  | .ite c a b, σ, Q => ok F σ c ∧ (ev F σ c).num ∧
      ((ev F σ c).truth → wp F a σ Q) ∧ (¬ (ev F σ c).truth → wp F b σ Q)
  | .return (some e), σ, Q => ok F σ e ∧ Q (.ret (ev F σ e)) σ
  | .block ds b, σ, Q => (ds.all fun d => okTy d.2) = true ∧
      wp F b (ds.foldl (fun σ d => (d.1, Cell.new d.2) :: σ) σ) fun o σ' => Q o (σ'.drop ds.length)
  | .uninit x t, σ, Q => (σ.lookup x).map Cell.ty = some t ∧ Q .norm (σ.set x (Cell.new t))
  | .for (some c) (some st) b, σ, Q => ∃ (I : Nat → Store → Prop) (n : Nat), I n σ ∧
      ∀ n σ, I n σ → ok F σ c ∧ (ev F σ c).num ∧
        ((ev F σ c).truth → ∃ k, n = k + 1 ∧ wp F b σ fun o σ' => o = .norm ∧ wpX F σ' (I k) st) ∧
        (¬ (ev F σ c).truth → Q .norm σ)
  | _, _, _ => False

/-- The objects of the parameters, the last first, as the interpreter has
them, with the values of the arguments (§6.9.1p10). -/
def params : List (Ident × CType) → List HV → Store → Store
  | d :: ds, v :: vs, σ => params ds vs ((d.1, v.cell) :: σ)
  | _, _, σ => σ

/-- A function does what `s` says: its body returns the value, on all
arguments that meet the condition. -/
def FnOk (F : Fns) (fd : FunDef) (s : HFn) : Prop :=
  s.ty = fd.type ∧ (fd.params.map (·.1)).Nodup ∧ fd.ret ≠ .void ∧ ∀ args, s.pre args →
    args.map HV.ty = fd.params.map (·.2) ∧ (∀ d ∈ fd.params, okTy d.2 = true) ∧
      (s.val args).ty = fd.ret ∧
      wp F fd.body (params fd.params args []) fun o _ => o = .ret (s.val args)

end safecc.Front.Wide
