-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Interp
import safecc.Front.Zero
import safecc.Safe.Check

/-!
# A program with checks compared with the program without them

With `--safe`, the elaborator puts checks of indices, counts, pointers and
conversions into the core program (`docs/planning/07-safe-profile.md`,
stage 32). `relProgram` compares that program with the one the elaborator
gives without them. `Rel` says which expressions it takes as related, each
in a mode (`Mode`) that says what the place where they stand needs; `relE`
decides it (`relE_sound`), and `safecc.Front.Guard.Sim` proves what it means for the
runs of the two programs.

With `loose = true`, a check may end the program in a run in which `main` returns
without the check. With `loose = false`, every check is one that can only fire where the
program without it does not return: it has no meaning, or it runs forever before it
comes to the access or the call that has none, as `*p = f()` for a null `p` and an `f` that does
not return, since the check stands before the other operand. (§6.5.3.2p4 and §6.5.16p3 allow that for
`*p`; for a call through a null pointer the arguments come first, §6.5.2.2p10.)
-/

namespace safecc.Front.Guard

open safecc.C

/-- What the place of two related expressions, one with checks and one
without, asks of them. -/
inductive Mode where
  /-- They designate the same object (§6.3.2.1p1). -/
  | lv
  /-- They do so, or the check fires and nothing can be read or written
  through the lvalue without checks: it lies `j` bytes at most after a null
  pointer or after the end of its object. The first page has no object
  (`C.Mem.fits`), so `j < 4096` is asked for. -/
  | dl (j : Nat)
  /-- They have the same value. -/
  | rv
  /-- They are the same pointer, or the check fires and nothing can be read
  or written through the pointer without checks: as `dl`, the pointer lies `j`
  bytes at most after such an address. -/
  | dp (j : Nat)
  /-- They have the same number, of kinds that may differ: an index
  (§6.5.6p8). -/
  | ix
  /-- The one with checks has the kind `k` and the number of the other, or
  a negative one if `k` cannot represent that (§6.3.1.3p3). -/
  | cv (k : IntKind)
  /-- Both compare equal to 0 or both do not (§6.8.4.1p2). -/
  | tr
  /-- They have the same value, or the check fires and after the other one the
  elaborator's object for an address (`placeVar`) holds a pointer through which
  nothing can be read or written. -/
  | pl

/-- The integer kind of the values of `e`, as its form says. (A call may
also end without a value, §6.9.1p12.) -/
def kindOf : Expr → Option IntKind
  | .intConst k _ | .load (.int k) _ | .unop _ k _ | .cast _ (.int k) _ | .binop _ k _ _
  | .assign (.int k) _ _ | .assignOp k _ _ _ _ _ | .vload (.int k) _
  | .call (.function (.int k) _ _) _ _ => some k
  | .lnot _ | .cmp .. | .ptrCmp .. | .logAnd .. | .logOr .. => some .int
  | .cond _ a b =>
    match kindOf a, kindOf b with
    | some k, some k' => if k = k' then some k else none
    | _, _ => none
  | .comma _ a => kindOf a
  | _ => none

/-- Whether the form of `e` says that its value is a number, and carries no
byte of an object (`C.Value.byte`), whatever its kind. -/
def isNum : Expr → Bool
  | .intConst .. => true
  | .cast _ (.int _) a => (kindOf a).any fun k => !k.isChar
  | _ => false

/-- The value of an integer constant expression (§6.6p6), if `e` has the form
of one: constants, their conversions (§6.3.1.3) and operators on them, as
`sizeof a / sizeof *a - 1` or `N > 2 ? 1 : 0`. Of `&&`, `||` and `?:` only the operands
that are evaluated (§6.5.13p4, §6.5.14p4, §6.5.15p4) have to have the form. -/
def constVal? (dm : DataModel) : Expr → Option (IntKind × Int)
  | .intConst k v => if dm.inRange k v then some (k, v) else none
  | .cast _ (.int k) a => (constVal? dm a).map fun r => (k, dm.convert k r.2)
  | .binop op k a b =>
    match constVal? dm a, constVal? dm b with
    | some x, some y =>
      if x.1 = k ∧ (y.1 = k ∨ op.isShift = true) then
        match dm.arith op k x.2 y.2 with
        | .ok r => some (k, r)
        | .error _ => none
      else none
    | _, _ => none
  | .unop .neg k a =>
    match constVal? dm a with
    | some x =>
      if x.1 = k then
        match dm.neg k x.2 with
        | .ok r => some (k, r)
        | .error _ => none
      else none
    | none => none
  | .unop .bnot k a =>
    match constVal? dm a with
    | some x => if x.1 = k then some (k, dm.bnot k x.2) else none
    | none => none
  | .lnot a =>
    match constVal? dm a with
    | some x => some (.int, if x.2 = 0 then 1 else 0)
    | none => none
  | .cmp op k a b =>
    match constVal? dm a, constVal? dm b with
    | some x, some y => if x.1 = k ∧ y.1 = k then some (.int, DataModel.cmp op x.2 y.2) else none
    | _, _ => none
  | .logAnd a b =>
    match constVal? dm a with
    | some x =>
      if x.2 = 0 then some (.int, 0) else
        match constVal? dm b with
        | some y => some (.int, if y.2 = 0 then 0 else 1)
        | none => none
    | none => none
  | .logOr a b =>
    match constVal? dm a with
    | some x =>
      if x.2 = 0 then
        match constVal? dm b with
        | some y => some (.int, if y.2 = 0 then 0 else 1)
        | none => none
      else some (.int, 1)
    | none => none
  | .cond c a b =>
    match constVal? dm c with
    | some x => if x.2 = 0 then constVal? dm b else constVal? dm a
    | none => none
  | _ => none

/-- An expression on objects and constants of integer type that does not
change the memory: what the check of an index adds and takes away. -/
def pureT : Expr → Bool
  | .intConst .. | .load (.int _) (.var _) => true
  | .cast _ (.int _) a => pureT a
  | .binop _ _ a b => pureT a && pureT b
  | _ => false

/-- Whether two expressions as `pureT` describes them are the same. -/
def sameT : Expr → Expr → Bool
  | .intConst k v, .intConst k' v' => decide (k = k' ∧ v = v')
  | .load (.int k) (.var x), .load (.int k') (.var x') => decide (k = k' ∧ x = x')
  | .cast s (.int d) a, .cast s' (.int d') a' => decide (s = s' ∧ d = d') && sameT a a'
  | .binop o k a b, .binop o' k' a' b' => decide (o = o' ∧ k = k') && sameT a a' && sameT b b'
  | _, _ => false

theorem sameT_eq (a b : Expr) (h : sameT a b = true) : a = b ∧ pureT a = true := by
  fun_induction sameT a b <;> simp_all [pureT]

/-- The index `i` checked (`Elab.guardIndex`, `Elab.guardCount`):
`((i << 0) + c) - c`, undefined for a negative `i` (§6.5.7p4) and where
`i + c` is not a value of the kind `k` (§6.5p5). -/
def checkedIx (k : IntKind) (i c : Expr) : Expr :=
  .binop .sub k (.binop .add k (.binop .shl k i (.intConst .int 0)) c) c

/-- The pointer `p` checked not to be null (`Elab.nullGuard`):
`1 / (p != 0), p`, undefined for a null pointer (§6.5.5p5). -/
def checkedPtr (t : CType) (p : Expr) : Expr :=
  .comma (.binop .div .int (.intConst .int 1) (.ptrCmp .ne p (.nullPtr t))) p

/-- An object that a name designates, or a member or an element with a constant index
of one. -/
def pureO : Expr → Bool
  | .var _ => true
  | .member e _ _ _ => pureO e
  | .deref (.ptrAdd _ (.decay e) (.intConst _ _)) => pureO e
  | _ => false

/-- An expression that reads objects by their names and changes nothing: a check of a
pointer that moves (`Front.Moves`). -/
def pureB : Expr → Bool
  | .load (.pointer _ _) (.var _) | .nullPtr _ => true
  | .cmp _ _ a b | .ptrCmp _ a b | .ptrAdd _ a b | .comma a b => pureB a && pureB b
  | .binop o k a b => pureB a && pureB b || pureT (.binop o k a b)
  | .decay e | .addrOf e => pureO e
  | e => pureT e

/-- `1 / (c), e`: the check `c` before `e` (`Front.Moves.assert`), undefined where `c` is
zero (§6.5.5p5). -/
def checked (c e : Expr) : Expr := .comma (.binop .div .int (.intConst .int 1) c) e

/-- `p + j` for a pointer object `p`: the object, the type of the elements, and `j`, if it
is not negative. -/
def ptrOff : Expr → Option (Ident × CType × Int)
  | .load (.pointer _ t) (.var y) => some (y, t, 0)
  | .ptrAdd t (.load (.pointer _ t') (.var y)) (.intConst _ j) => if t' = t ∧ 0 ≤ j then some (y, t, j) else none
  | _ => none

/-- How `e` uses the pointer object that it reads: the object, the type of the elements,
the number it moves the pointer on by, whether it is an assignment, and whether its value is
the pointer before that. -/
def stepOf (dm : DataModel) : Expr → Option (Ident × CType × Int × Bool × Bool)
  | .load (.pointer _ t) (.var y) => some (y, t, 0, false, true)
  | .ptrAdd t (.load (.pointer _ t') (.var y)) g =>
    match constVal? dm g with
    | some (_, v) => if t' = t then some (y, t, v, false, false) else none
    | none => none
  | .ptrAssignAdd t post (.var y) g =>
    match constVal? dm g with
    | some (_, v) => some (y, t, v, true, post)
    | none => none
  | _ => none

/-- The elaborator's objects for an address and for a value (`Elab.placeName`,
`Elab.scratchName`), by their names in the core program (`Elab.autoName`). -/
def placeVar : Ident := "__safecc_place"
@[inherit_doc placeVar] def valueVar : Ident := "__safecc_value"

/-- Whether the lvalue designates what the elaborator's object for an address
points to, or an element of it at a constant index that is not negative. -/
def deadLv : Expr → Bool
  | .deref (.load (.pointer _ _) (.var x)) => x == placeVar
  | .deref (.ptrAdd _ (.decay lv) (.intConst _ i)) => decide (0 ≤ i) && deadLv lv
  | _ => false

/-- Whether `e` only keeps a value in the elaborator's object for one. -/
def quietSet : Expr → Bool
  | .assign (.int _) (.var x) a => x == valueVar && pureT a
  | _ => false

/-- Whether `e` cannot be evaluated without a read or a write through the
pointer that the elaborator's object for an address holds before it. -/
def usesPl : Expr → Bool
  | .comma a b => usesPl a || quietSet a && usesPl b
  | .assign _ (.var _) a => usesPl a
  | .assign _ lv _ => deadLv lv
  | .load _ lv => deadLv lv
  | .cast _ _ a | .unop _ _ a | .lnot a | .binop _ _ a _ | .cmp _ _ a _ => usesPl a
  | .call _ (.funcAddr _) (a :: _) => usesPl a
  | _ => false

/-- The types of the objects in scope, the innermost first (§6.2.1p4). -/
abbrev Scope := List (Ident × CType)

section

variable (loose : Bool) (dm : DataModel) (T : TypeEnv) (Γ : Scope)

/-- The object and the number of elements of `a + n`, one past the last element of the array
`a` of `n` elements of the type `t`, a whole object. -/
def endOf (t : CType) : Expr → Option (Ident × Nat)
  | .ptrAdd t' (.decay (.var x)) (.intConst _ n) =>
    match Γ.lookup x with
    | some (.array u N) =>
      match sizeAlign dm T (.array t N) with
      | some (z, _) =>
        if t' = t ∧ u = t ∧ n = N ∧ 0 < N ∧ 2 * z < 2 ^ (8 * dm.sizeofPointer) then some (x, N) else none
      | none => none
    | _ => none
  | _ => none

/-- Whether the check `c` of `e` can only fire where `e` has no meaning, or, if `use`, where nothing
can be read or written through the pointer it gives. The check `p + j < a + n` fires where there are
less than `j + 1` elements of `a` from `p` on, and then `p` cannot be moved on by more
than `j`; the check `a < p` fires where `p` points to the first element or before it (§6.5.6p8). -/
def sureOk (use : Bool) (c e : Expr) : Bool :=
  match c, stepOf dm e with
  | .ptrCmp .lt l r, some (y, t, v, set, post) =>
    (match ptrOff l, endOf dm T Γ t r with
      | some (y', t', j), some _ =>
        decide (y' = y ∧ t' = t) && (set && decide (j < v) || use && !(set && post) && decide (j ≤ v))
      | _, _ => false) ||
    (match l, r with
      | .decay (.var x), .load (.pointer _ t') (.var y') =>
        match Γ.lookup x with
        | some (.array u n) => decide (y' = y ∧ t' = t ∧ u = t ∧ 0 < n ∧ v < 0) && set
        | _ => false
      | _, _ => false)
  | _, _ => false

/-- `Rel m a b`: the expression `a` is `b` with checks put in, for a place
that needs what `m` says. -/
inductive Rel : Mode → Expr → Expr → Prop where
  -- places that need less
  | dl_lv {a b : Expr} {j : Nat} : Rel .lv a b → Rel (.dl j) a b
  | lv_dl {a b : Expr} {j : Nat} : loose = true → Rel (.dl j) a b → Rel .lv a b
  | ix_rv {a b : Expr} : Rel .rv a b → Rel .ix a b
  | cv_rv {a b : Expr} {k : IntKind} : Rel .rv a b → kindOf b = some k → k.isChar = false →
      Rel (.cv k) a b
  | tr_rv {a b : Expr} : Rel .rv a b → Rel .tr a b
  | dp_rv {a b : Expr} {j : Nat} : Rel .rv a b → Rel (.dp j) a b
  -- checks
  | checkPtr {t : CType} {a b : Expr} : Safe.still a = true → Rel .rv a b → Rel (.dp 0) (checkedPtr t a) b
  | checkIx {k : IntKind} {a b c : Expr} : loose = true → dm.isSigned k = true → pureT c = true →
      Rel (.cv k) a b → Rel .ix (checkedIx k a c) b
  | checkRv {k : IntKind} {a b c : Expr} : loose = true → dm.isSigned k = true → pureT c = true →
      kindOf b = some k → k.isChar = false → Rel (.cv k) a b → Rel .rv (checkedIx k a c) b
  | checkSub {t : CType} {x : Ident} {n : Nat} {k : IntKind} {a b : Expr} {c : Int} {z al : Nat} :
      Γ.lookup x = some (.array t n) → sizeAlign dm T (.array t n) = some (z, al) →
      2 * z < 2 ^ (8 * dm.sizeofPointer) → dm.isSigned k = true → 0 ≤ c → 0 < n → c + n = dm.maxValue k + 1 →
      Rel (.cv k) a b →
      Rel (.dp 0) (.ptrAdd t (.decay (.var x)) (checkedIx k a (.intConst k c))) (.ptrAdd t (.decay (.var x)) b)
  | checkForm {t : CType} {x : Ident} {n : Nat} {k : IntKind} {a b : Expr} {c : Int} :
      Γ.lookup x = some (.array t n) → dm.isSigned k = true → 0 ≤ c → 0 < n → c + n = dm.maxValue k →
      Rel (.cv k) a b →
      Rel .rv (.ptrAdd t (.decay (.var x)) (checkedIx k a (.intConst k c))) (.ptrAdd t (.decay (.var x)) b)
  | checkAny {a b c : Expr} : loose = true → pureB c = true → Rel .rv a b → Rel .rv (checked c a) b
  | checkSure {a b c : Expr} : sureOk dm T Γ false c b = true → Rel .rv a b → Rel .rv (checked c a) b
  | checkUse {a b c : Expr} {j : Nat} : sureOk dm T Γ true c b = true → Rel (.dp j) a b → Rel (.dp j) (checked c a) b
  -- numbers
  | constIx {k k' : IntKind} {v : Int} : dm.inRange k v → Rel .ix (.intConst k v) (.intConst k' v)
  | constNum {k k' : IntKind} {v : Int} {b : Expr} : dm.inRange k v → constVal? dm b = some (k', v) →
      Rel .ix (.intConst k v) b
  | constCv {k k' : IntKind} {v : Int} : dm.inRange k v → Rel (.cv k) (.intConst k v) (.intConst k' v)
  | constant {k : IntKind} {v : Int} {b : Expr} : dm.inRange k v → constVal? dm b = some (k, v) →
      Rel .rv (.intConst k v) b
  | castIx {s s' : CType} {k : IntKind} {a b : Expr} : k.isChar = false → Rel .ix a b →
      Rel .rv (.cast s (.int k) a) (.cast s' (.int k) b)
  | castNum {s : CType} {k : IntKind} {a b : Expr} : k.isChar = false ∨ isNum b = true →
      kindOf b = some k →
      Rel .ix a b → Rel .rv (.cast s (.int k) a) b
  | castCv {s : CType} {k k' : IntKind} {a b : Expr} : k.isChar = false → dm.isSigned k = true →
      kindOf b = some k' → dm.width k' ≤ dm.width k → Rel .ix a b →
      Rel (.cv k) (.cast s (.int k) a) b
  -- pointers as conditions
  | nonnull {a b : Expr} {t : CType} : Rel .rv a b → Rel .tr (.ptrCmp .ne a (.nullPtr t)) b
  -- the same operator
  | var {x : Ident} : Rel .lv (.var x) (.var x)
  | deref {a b : Expr} : Rel .rv a b → Rel .lv (.deref a) (.deref b)
  | derefDp {a b : Expr} {j : Nat} : Rel (.dp j) a b → Rel (.dl j) (.deref a) (.deref b)
  | member {a b : Expr} {k : CompositeKind} {t f : String} : Rel .lv a b →
      Rel .lv (.member a k t f) (.member b k t f)
  | memberDl {a b : Expr} {k : CompositeKind} {t f : String} {j o : Nat} {ty : CType} :
      memberOffset? T k t f = some (o, ty) → j + o < 4096 → Rel (.dl j) a b →
      Rel (.dl (j + o)) (.member a k t f) (.member b k t f)
  | nullPtr {t : CType} : Rel .rv (.nullPtr t) (.nullPtr t)
  | funcAddr {f : Ident} : Rel .rv (.funcAddr f) (.funcAddr f)
  | load {t : CType} {a b : Expr} {j : Nat} : Rel (.dl j) a b → Rel .rv (.load t a) (.load t b)
  | addrOf {a b : Expr} : Rel .lv a b → Rel .rv (.addrOf a) (.addrOf b)
  | decay {a b : Expr} : Rel .lv a b → Rel .rv (.decay a) (.decay b)
  | addrOfDl {a b : Expr} {j : Nat} : Rel (.dl j) a b → Rel (.dp j) (.addrOf a) (.addrOf b)
  | decayDl {a b : Expr} {j : Nat} : Rel (.dl j) a b → Rel (.dp j) (.decay a) (.decay b)
  | ptrAddDp {t : CType} {a b : Expr} {j : Nat} {k : IntKind} {i : Int} : 0 ≤ i → Rel (.dp j) a b →
      Rel (.dp j) (.ptrAdd t a (.intConst k i)) (.ptrAdd t b (.intConst k i))
  | unop {o : UnOp} {k : IntKind} {a b : Expr} : Rel .rv a b → Rel .rv (.unop o k a) (.unop o k b)
  | lnot {a b : Expr} : Rel .tr a b → Rel .rv (.lnot a) (.lnot b)
  | binop {o : DataModel.ArithOp} {k : IntKind} {a b c d : Expr} : Rel .rv a b → Rel .rv c d →
      Rel .rv (.binop o k a c) (.binop o k b d)
  | cmp {o : DataModel.CmpOp} {k : IntKind} {a b c d : Expr} : Rel .rv a b → Rel .rv c d →
      Rel .rv (.cmp o k a c) (.cmp o k b d)
  | ptrCmp {o : DataModel.CmpOp} {a b c d : Expr} : Rel .rv a b → Rel .rv c d →
      Rel .rv (.ptrCmp o a c) (.ptrCmp o b d)
  | ptrAdd {t : CType} {a b c d : Expr} : Rel .rv a b → Rel .ix c d →
      Rel .rv (.ptrAdd t a c) (.ptrAdd t b d)
  | ptrDiff {t : CType} {a b c d : Expr} : Rel .rv a b → Rel .rv c d →
      Rel .rv (.ptrDiff t a c) (.ptrDiff t b d)
  | cast {s t : CType} {a b : Expr} : Rel .rv a b → Rel .rv (.cast s t a) (.cast s t b)
  | logAnd {a b c d : Expr} : Rel .tr a b → Rel .tr c d → Rel .rv (.logAnd a c) (.logAnd b d)
  | logOr {a b c d : Expr} : Rel .tr a b → Rel .tr c d → Rel .rv (.logOr a c) (.logOr b d)
  | cond {m : Mode} {a b a1 b1 a2 b2 : Expr} : m = .rv ∨ m = .ix ∨ m = .tr → Rel .tr a b → Rel m a1 b1 →
      Rel m a2 b2 → Rel m (.cond a a1 a2) (.cond b b1 b2)
  | comma {m : Mode} {a b a1 b1 : Expr} : m = .rv ∨ m = .ix ∨ m = .tr → Rel .rv a b → Rel m a1 b1 →
      Rel m (.comma a a1) (.comma b b1)
  | assign {t : CType} {a b c d : Expr} {j : Nat} : Rel (.dl j) a b → Rel .rv c d →
      Rel .rv (.assign t a c) (.assign t b d)
  | placeSet {q q' : Quals} {t t' : CType} {a b : Expr} {j : Nat} : Γ.lookup placeVar = some (.pointer q' t') →
      Rel (.dp j) a b →
      Rel .pl (.assign (.pointer q t) (.var placeVar) a) (.assign (.pointer q t) (.var placeVar) b)
  | commaPl {m : Mode} {a b a1 b1 : Expr} : m = .rv ∨ m = .ix ∨ m = .tr → Rel .pl a b → usesPl b1 = true →
      Rel m a1 b1 → Rel m (.comma a a1) (.comma b b1)
  | assignOp {lk ck : IntKind} {o : DataModel.ArithOp} {p : Bool} {a b c d : Expr} {j : Nat} :
      Rel (.dl j) a b → Rel .rv c d → Rel .rv (.assignOp lk o ck p a c) (.assignOp lk o ck p b d)
  | ptrAssignAdd {t : CType} {p : Bool} {a b c d : Expr} {j : Nat} : Rel (.dl j) a b → Rel .ix c d →
      Rel .rv (.ptrAssignAdd t p a c) (.ptrAssignAdd t p b d)
  | vload {k : CType} {a b : Expr} : Rel .lv a b → Rel .rv (.vload k a) (.vload k b)
  | vstore {k : CType} {a b c d : Expr} : Rel .lv a b → Rel .rv c d →
      Rel .rv (.vstore k a c) (.vstore k b d)
  | call {t : CType} {f g : Expr} {as bs : List Expr} : Rel .rv f g → as.length = bs.length →
      (∀ p ∈ as.zip bs, Rel .rv p.1 p.2) → Rel .rv (.call t f as) (.call t g bs)
  -- a call through a pointer that is checked not to be null: a call through a null pointer is undefined
  -- (§6.5.2.2p1), whatever its arguments are
  | callPtr {t t' : CType} {f g : Expr} {as bs : List Expr} : Safe.still f = true → Rel .rv f g → as.length = bs.length →
      (∀ p ∈ as.zip bs, Rel .rv p.1 p.2) → Rel .rv (.call t (checkedPtr t' f) as) (.call t g bs)

/-- The modes in which two expressions are related, as `relE` finds them. -/
structure Modes where
  lv : Bool := false
  dl : Option Nat := none
  rv : Bool := false
  dp : Option Nat := none
  ix : Bool := false
  cv : Option IntKind := none
  tr : Bool := false
  /-- The one with checks is an index of the other checked with a constant
  (`checkedIx`). -/
  ck : Option (IntKind × Int) := none
  pl : Bool := false

/-- An rvalue `b` with the same value, or, if not `ok`, nothing. -/
def Modes.val (b : Expr) (ok : Bool) : Modes :=
  { rv := ok, dp := if ok then some 0 else none, ix := ok, tr := ok,
    cv := if ok then (kindOf b).bind fun k => if k.isChar then none else some k else none }

/-- An lvalue that designates the same object, if `ok`. -/
def Modes.obj (ok : Bool) : Modes := { lv := ok, dl := if ok then some 0 else none }

/-- An lvalue as `Mode.dl` describes it. -/
def Modes.dead (j : Option Nat) : Modes := { lv := loose && j.isSome, dl := j }

/-- Whether `a + i` and `b + i`, pointers to `t` and `t'`, are an array of `n`
elements with a subscript that is checked as `Rel.checkSub` asks. -/
def subOk (a b : Expr) (t t' : CType) (ck : Option (IntKind × Int)) : Bool :=
  match a, b, ck with
  | .decay (.var x), .decay (.var x'), some (k, c) =>
    match Γ.lookup x with
    | some (.array u n) =>
      decide (x = x' ∧ t = t' ∧ u = t ∧ dm.isSigned k = true ∧ 0 ≤ c ∧ 0 < n ∧ c + n = dm.maxValue k + 1) &&
        (match sizeAlign dm T (.array t n) with
          | some (z, _) => decide (2 * z < 2 ^ (8 * dm.sizeofPointer))
          | none => false)
    | _ => false
  | _, _, _ => false

/-- As `subOk`, for a pointer that may be one past the last element (`Rel.checkForm`). -/
def formOk (a b : Expr) (t t' : CType) (ck : Option (IntKind × Int)) : Bool :=
  match a, b, ck with
  | .decay (.var x), .decay (.var x'), some (k, c) =>
    match Γ.lookup x with
    | some (.array u n) =>
      decide (x = x' ∧ t = t' ∧ u = t ∧ dm.isSigned k = true ∧ 0 ≤ c ∧ 0 < n ∧ c + n = dm.maxValue k)
    | _ => false
  | _, _, _ => false

/-- The condition `c` of `1 / (c)`. -/
def checkOf : Expr → Option Expr
  | .binop .div .int (.intConst .int 1) c => some c
  | _ => none

/-- The modes of `a, c` as `e`, where `a` is a check (`checkOf`) and `r` the ones of `c`. -/
def Modes.checked (a e : Expr) (r : Modes) : Modes :=
  match checkOf a with
  | some c =>
    let same := r.rv && (loose && pureB c || sureOk dm T Γ false c e)
    { Modes.val e same with dp := if same then some 0 else if sureOk dm T Γ true c e then r.dp else none }
  | none => {}

/-- Whether `a, c` is the pointer `c` checked not to be null
(`checkedPtr`), whose evaluation changes nothing (`Safe.still`). -/
def ptrOk (a c : Expr) : Bool :=
  match a with
  | .binop .div .int (.intConst .int 1) (.ptrCmp .ne c' (.nullPtr _)) => Safe.sameE c' c && Safe.still c
  | _ => false

/-- `Modes.dp` for a pointer as `Mode.dp` describes it moved on by the
constants `c` and `d`: one constant that is not negative. -/
def constStep (dp : Option Nat) : Expr → Expr → Option Nat
  | .intConst k i, .intConst k' i' => if k = k' ∧ i = i' ∧ 0 ≤ i then dp else none
  | _, _ => none

/-- Whether `a` and `b` are the elaborator's object for an address, assigned a
pointer of type `t`. -/
def isPlace (t : CType) : Expr → Expr → Bool
  | .var x, .var y =>
    match t, Γ.lookup placeVar with
    | .pointer _ _, some (.pointer _ _) => decide (x = placeVar ∧ y = placeVar)
    | _, _ => false
  | _, _ => false

/-- `Modes.ck` for an index of kind `k` checked with `c`, if `check`. -/
def constOf (check : Bool) (k : IntKind) : Expr → Option (IntKind × Int)
  | .intConst k' c => if check = true ∧ k' = k then some (k, c) else none
  | _ => none

mutual

/-- The modes in which `a` is `b` with checks put in. -/
def relE : Expr → Expr → Modes
  | .var x, .var x' => .obj (decide (x = x'))
  | .deref a, .deref b =>
    let r := relE a b
    { lv := r.rv || loose && r.dp.isSome, dl := r.dp }
  | .member a k t f, .member b k' t' f' =>
    let r := relE a b
    if k = k' ∧ t = t' ∧ f = f' then
      if r.lv then .obj true else
      .dead loose (r.dl.bind fun j => (memberOffset? T k t f).bind fun o =>
        if j + o.1 < 4096 then some (j + o.1) else none)
    else {}
  | .intConst k v, e =>
    let ok := decide (dm.inRange k v)
    let r := Modes.val e (ok && decide (constVal? dm e = some (k, v)))
    match e with
    | .intConst _ v' =>
      { r with ix := ok && decide (v = v'), cv := if v = v' ∧ dm.inRange k v then some k else none }
    | _ => { r with ix := ok && (constVal? dm e).any fun x => decide (x.2 = v) }
  | .nullPtr t, e =>
    match e with
    | .nullPtr t' => .val e (decide (t = t'))
    | _ => {}
  | .funcAddr x, e =>
    match e with
    | .funcAddr x' => .val e (decide (x = x'))
    | _ => {}
  | .load t a, e =>
    match e with
    | .load t' b => .val e ((relE a b).dl.isSome && decide (t = t'))
    | _ => {}
  | .addrOf a, e =>
    match e with
    | .addrOf b =>
      let r := relE a b
      { Modes.val e r.lv with dp := if r.lv then some 0 else r.dl }
    | _ => {}
  | .decay a, e =>
    match e with
    | .decay b =>
      let r := relE a b
      { Modes.val e r.lv with dp := if r.lv then some 0 else r.dl }
    | _ => {}
  | .unop o k a, e =>
    match e with
    | .unop o' k' b => .val e ((relE a b).rv && decide (o = o' ∧ k = k'))
    | _ => {}
  | .lnot a, e =>
    match e with
    | .lnot b => .val e (relE a b).tr
    | _ => {}
  | .cmp o k a c, e =>
    match e with
    | .cmp o' k' b d => .val e ((relE a b).rv && (relE c d).rv && decide (o = o' ∧ k = k'))
    | _ => {}
  | .ptrDiff t a c, e =>
    match e with
    | .ptrDiff t' b d => .val e ((relE a b).rv && (relE c d).rv && decide (t = t'))
    | _ => {}
  | .ptrAdd t a c, e =>
    match e with
    | .ptrAdd t' b d =>
      let same := (relE a b).rv && (relE c d).ix && decide (t = t') || formOk dm Γ a b t t' (relE c d).ck
      { Modes.val e same with
        dp := if same || subOk dm T Γ a b t t' (relE c d).ck then some 0
          else if t = t' then constStep (relE a b).dp c d else none }
    | _ => {}
  | .logAnd a c, e =>
    match e with
    | .logAnd b d => .val e ((relE a b).tr && (relE c d).tr)
    | _ => {}
  | .logOr a c, e =>
    match e with
    | .logOr b d => .val e ((relE a b).tr && (relE c d).tr)
    | _ => {}
  | .cond c a1 a2, e =>
    match e with
    | .cond d b1 b2 =>
      let r1 := relE a1 b1
      let r2 := relE a2 b2
      if (relE c d).tr then
        { Modes.val e (r1.rv && r2.rv) with ix := r1.ix && r2.ix, tr := r1.tr && r2.tr }
      else {}
    | _ => {}
  | .comma a c, e =>
    match e with
    | .comma b d =>
      let r := relE c d
      if (relE a b).rv || (relE a b).pl && usesPl d then { Modes.val e r.rv with ix := r.ix, tr := r.tr } else {}
    | e =>
      let r0 := relE c e
      let r := Modes.checked loose dm T Γ a e r0
      { r with dp := if ptrOk a c && r0.rv then some 0 else r.dp }
  | .assign t a c, e =>
    match e with
    | .assign t' b d =>
      { Modes.val e ((relE a b).dl.isSome && (relE c d).rv && decide (t = t')) with
        pl := isPlace Γ t a b && (relE c d).dp.isSome && decide (t = t') }
    | _ => {}
  | .assignOp l o k p a c, e =>
    match e with
    | .assignOp l' o' k' p' b d =>
      .val e ((relE a b).dl.isSome && (relE c d).rv && decide (l = l' ∧ o = o' ∧ k = k' ∧ p = p'))
    | _ => {}
  | .ptrAssignAdd t p a c, e =>
    match e with
    | .ptrAssignAdd t' p' b d =>
      .val e ((relE a b).dl.isSome && (relE c d).ix && decide (t = t' ∧ p = p'))
    | _ => {}
  | .vload k a, e =>
    match e with
    | .vload k' b => .val e ((relE a b).lv && decide (k = k'))
    | _ => {}
  | .vstore k a c, e =>
    match e with
    | .vstore k' b d => .val e ((relE a b).lv && (relE c d).rv && decide (k = k'))
    | _ => {}
  | .call t f as, e =>
    match e with
    | .call t' g bs =>
      let checked := match f with
        | .comma a c => ptrOk a c && (relE c g).rv
        | _ => false
      .val e (((relE f g).rv || checked) && relEs as bs && decide (t = t'))
    | _ => {}
  | .cast s d a, e =>
    let same := match e with
      | .cast s' d' b => (relE a b).rv && decide (s = s' ∧ d = d')
      | _ => false
    match d with
    | .int k =>
      if k.isChar then
        .val e (same || (isNum e && (relE a e).ix && decide (kindOf e = some k)))
      else
      let num := (match e with
        | .cast _ d' b => (relE a b).ix && decide (d' = .int k)
        | _ => false)
      let ix := (relE a e).ix
      let r := Modes.val e (same || num || (ix && decide (kindOf e = some k)))
      if r.cv.isSome then r else
      { r with cv := match kindOf e with
          | some k' => if ix && dm.isSigned k && decide (dm.width k' ≤ dm.width k) then some k else none
          | none => none }
    | _ => .val e same
  | .ptrCmp o a c, e =>
    let same := match e with
      | .ptrCmp o' b d => (relE a b).rv && (relE c d).rv && decide (o = o')
      | _ => false
    let test := match o, c with
      | .ne, .nullPtr _ => (relE a e).rv
      | _, _ => false
    { Modes.val e same with tr := same || test }
  | .binop o k a c, e =>
    let same := match e with
      | .binop o' k' b d => (relE a b).rv && (relE c d).rv && decide (o = o' ∧ k = k')
      | _ => false
    let check := match o, a with
      | .sub, .binop .add k1 (.binop .shl k2 x (.intConst .int 0)) c1 =>
        decide (k1 = k ∧ k2 = k ∧ dm.isSigned k = true) && sameT c1 c &&
          decide ((relE x e).cv = some k)
      | _, _ => false
    { Modes.val e (same || loose && check && decide (kindOf e = some k ∧ k.isChar = false)) with
      ix := same || loose && check
      ck := constOf check k c }
  | _, _ => {}
termination_by structural a => a

def relEs : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => (relE a b).rv && relEs as bs
  | _, _ => false
termination_by structural as => as

end

/-- What `relE` finds is so. -/
structure Sound (a b : Expr) (r : Modes) : Prop where
  lv : r.lv = true → Rel loose dm T Γ .lv a b
  dl : ∀ j, r.dl = some j → Rel loose dm T Γ (.dl j) a b
  rv : r.rv = true → Rel loose dm T Γ .rv a b
  dp : ∀ j, r.dp = some j → Rel loose dm T Γ (.dp j) a b
  ix : r.ix = true → Rel loose dm T Γ .ix a b
  cv : ∀ k, r.cv = some k → Rel loose dm T Γ (.cv k) a b
  tr : r.tr = true → Rel loose dm T Γ .tr a b
  ck : ∀ k c, r.ck = some (k, c) → ∃ i, a = checkedIx k i (.intConst k c) ∧ dm.isSigned k = true ∧
    Rel loose dm T Γ (.cv k) i b
  pl : r.pl = true → Rel loose dm T Γ .pl a b

variable {loose dm T Γ}

theorem Sound.nil (a b : Expr) : Sound loose dm T Γ a b {} := by
  constructor <;> intros <;> contradiction

theorem Sound.val {a b : Expr} {ok : Bool} (h : ok = true → Rel loose dm T Γ .rv a b) :
    Sound loose dm T Γ a b (.val b ok) := by
  refine ⟨by simp [Modes.val], by simp [Modes.val], h, fun j e => ?_, fun e => .ix_rv (h e),
    fun k e => ?_, fun e => .tr_rv (h e), by simp [Modes.val], by simp [Modes.val]⟩
  · simp only [Modes.val] at e
    split at e
    · rename_i ho; exact .dp_rv (h ho)
    · cases e
  simp only [Modes.val] at e
  split at e
  · rename_i ho
    cases hk : kindOf b with
    | none => simp [hk] at e
    | some k' =>
      cases hc : k'.isChar <;> simp [hk, hc] at e
      subst e
      exact .cv_rv (h ho) hk hc
  · cases e

theorem Sound.obj {a b : Expr} {ok : Bool} (h : ok = true → Rel loose dm T Γ .lv a b) :
    Sound loose dm T Γ a b (.obj ok) := by
  refine ⟨h, fun j e => ?_, by simp [Modes.obj], by simp [Modes.obj], by simp [Modes.obj],
    by simp [Modes.obj], by simp [Modes.obj], by simp [Modes.obj], by simp [Modes.obj]⟩
  simp only [Modes.obj] at e
  split at e
  · rename_i ho; exact .dl_lv (h ho)
  · cases e

theorem Sound.dead {a b : Expr} {o : Option Nat} (h : ∀ j, o = some j → Rel loose dm T Γ (.dl j) a b) :
    Sound loose dm T Γ a b (.dead loose o) := by
  refine ⟨fun e => ?_, h, by simp [Modes.dead], by simp [Modes.dead], by simp [Modes.dead],
    by simp [Modes.dead], by simp [Modes.dead], by simp [Modes.dead], by simp [Modes.dead]⟩
  simp only [Modes.dead, Bool.and_eq_true, Option.isSome_iff_exists] at e
  obtain ⟨h1, j, h2⟩ := e
  exact .lv_dl h1 (h j h2)

theorem subOk_rel {a b c d : Expr} {t t' : CType} {ck : Option (IntKind × Int)}
    (h : subOk dm T Γ a b t t' ck = true)
    (hc : ∀ k v, ck = some (k, v) → ∃ i, c = checkedIx k i (.intConst k v) ∧ dm.isSigned k = true ∧
      Rel loose dm T Γ (.cv k) i d) :
    Rel loose dm T Γ (.dp 0) (.ptrAdd t a c) (.ptrAdd t' b d) := by
  unfold subOk at h
  split at h
  · split at h
    · rename_i x x' k v u n hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl, rfl, hs, h0, hn, hv⟩, h2⟩ := h
      split at h2
      · rename_i z al hz
        obtain ⟨i, rfl, -, hi⟩ := hc _ _ rfl
        exact .checkSub hx hz (by simpa using h2) hs h0 hn hv hi
      · cases h2
    · cases h
  · cases h

theorem formOk_rel {a b c d : Expr} {t t' : CType} {ck : Option (IntKind × Int)}
    (h : formOk dm Γ a b t t' ck = true)
    (hc : ∀ k v, ck = some (k, v) → ∃ i, c = checkedIx k i (.intConst k v) ∧ dm.isSigned k = true ∧
      Rel loose dm T Γ (.cv k) i d) :
    Rel loose dm T Γ .rv (.ptrAdd t a c) (.ptrAdd t' b d) := by
  unfold formOk at h
  split at h
  · split at h
    · rename_i x x' k v u n hx
      simp only [decide_eq_true_eq] at h
      obtain ⟨rfl, rfl, rfl, hs, h0, hn, hv⟩ := h
      obtain ⟨i, rfl, -, hi⟩ := hc _ _ rfl
      exact .checkForm hx hs h0 hn hv hi
    · cases h
  · cases h

theorem Sound.checked {a c e : Expr} {r : Modes} (h : Sound loose dm T Γ c e r) :
    Sound loose dm T Γ (.comma a c) e (.checked loose dm T Γ a e r) := by
  unfold Modes.checked
  split
  · rename_i cnd hc
    have hc : a = .binop .div .int (.intConst .int 1) cnd := by
      unfold checkOf at hc
      split at hc <;> cases hc
      rfl
    subst hc
    dsimp only
    have h1 : (r.rv && (loose && pureB cnd || sureOk dm T Γ false cnd e)) = true →
        Rel loose dm T Γ .rv (.comma (.binop .div .int (.intConst .int 1) cnd) c) e := fun h1 => by
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h1
      rcases h1 with ⟨h1, h2 | h2⟩
      · exact .checkAny h2.1 h2.2 (h.rv h1)
      · exact .checkSure h2 (h.rv h1)
    have h2 := Sound.val h1
    refine ⟨h2.lv, h2.dl, h2.rv, fun j e => ?_, h2.ix, h2.cv, h2.tr, h2.ck, h2.pl⟩
    dsimp only at e
    split at e
    · rename_i h3; exact .dp_rv (h1 h3)
    · split at e
      · rename_i h3; exact .checkUse h3 (h.dp j e)
      · cases e
  · exact .nil _ _

theorem ptrOk_form {a c : Expr} (h : ptrOk a c = true) :
    ∃ t, .comma a c = checkedPtr t c ∧ Safe.still c = true := by
  unfold ptrOk at h
  split at h
  · simp only [Bool.and_eq_true] at h
    obtain rfl := Safe.sameE_eq _ _ h.1
    exact ⟨_, rfl, h.2⟩
  · cases h

theorem ptrOk_rel {a c e : Expr} (h : ptrOk a c = true) (hr : Rel loose dm T Γ .rv c e) :
    Rel loose dm T Γ (.dp 0) (.comma a c) e := by
  obtain ⟨t, e, hs⟩ := ptrOk_form h
  rw [e]
  exact .checkPtr hs hr

/-- The callee of a call that is checked not to be null (`checkedPtr`). -/
theorem callPtr_rel {t : CType} {a c g : Expr} {as bs : List Expr} (h : ptrOk a c = true)
    (hr : Rel loose dm T Γ .rv c g) (hl : as.length = bs.length)
    (hp : ∀ p ∈ as.zip bs, Rel loose dm T Γ .rv p.1 p.2) :
    Rel loose dm T Γ .rv (.call t (.comma a c) as) (.call t g bs) := by
  obtain ⟨t2, e2, hs⟩ := ptrOk_form h
  rw [e2]
  exact .callPtr hs hr hl hp

theorem Sound.castInt {a e : Expr} {s : CType} {k : IntKind} {m : Modes} {same num : Bool}
    (hk : k.isChar = false) (hs : same = true → Rel loose dm T Γ .rv (.cast s (.int k) a) e)
    (hn : num = true → Rel loose dm T Γ .rv (.cast s (.int k) a) e) (h : Sound loose dm T Γ a e m) :
    Sound loose dm T Γ (.cast s (.int k) a) e
      (let r := Modes.val e (same || num || (m.ix && decide (kindOf e = some k)))
      if r.cv.isSome then r else
      { r with cv := match kindOf e with
          | some k' => if m.ix && dm.isSigned k && decide (dm.width k' ≤ dm.width k) then some k else none
          | none => none }) := by
  have h1 : Sound loose dm T Γ (.cast s (.int k) a) e (.val e (same || num ||
      (m.ix && decide (kindOf e = some k)))) := by
    refine .val fun h1 => ?_
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases h1 with (h1 | h1) | h1
    · exact hs h1
    · exact hn h1
    · exact .castNum (.inl hk) h1.2 (h.ix h1.1)
  dsimp only
  split
  · exact h1
  · refine ⟨h1.lv, h1.dl, h1.rv, h1.dp, h1.ix, fun k1 e1 => ?_, h1.tr, h1.ck, h1.pl⟩
    dsimp only at e1
    split at e1
    · rename_i k' hk'
      split at e1
      · rename_i h2
        cases e1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        exact .castCv hk h2.1.2 hk' h2.2 (h.ix h2.1.1)
      · cases e1
    · cases e1

theorem Sound.sub {a c e : Expr} {o : DataModel.ArithOp} {k : IntKind} {same check : Bool}
    (hs : same = true → Rel loose dm T Γ .rv (.binop o k a c) e)
    (hc : check = true → dm.isSigned k = true ∧ pureT c = true ∧
      ∃ i, .binop o k a c = checkedIx k i c ∧ Rel loose dm T Γ (.cv k) i e) :
    Sound loose dm T Γ (.binop o k a c) e
      { Modes.val e (same || loose && check && decide (kindOf e = some k ∧ k.isChar = false)) with
      ix := same || loose && check
      ck := constOf check k c } := by
  have h : Sound loose dm T Γ (.binop o k a c) e
      (.val e (same || loose && check && decide (kindOf e = some k ∧ k.isChar = false))) := by
    refine .val fun e1 => ?_
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at e1
    rcases e1 with e1 | ⟨⟨h1, h2⟩, h7, h8⟩
    · exact hs e1
    · obtain ⟨h3, h4, i, h5, h6⟩ := hc h2
      rw [h5]
      exact .checkRv h1 h3 h4 h7 h8 h6
  refine ⟨h.lv, h.dl, h.rv, h.dp, fun e1 => ?_, h.cv, h.tr, fun k1 c1 e1 => ?_, h.pl⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at e1
    rcases e1 with e1 | ⟨h1, h2⟩
    · exact .ix_rv (hs e1)
    · obtain ⟨h3, h4, i, h5, h6⟩ := hc h2
      rw [h5]
      exact .checkIx h1 h3 h4 h6
  · dsimp only at e1
    unfold constOf at e1
    split at e1
    · split at e1
      · rename_i h1
        cases e1
        obtain ⟨h3, h4, i, h5, h6⟩ := hc h1.1
        exact ⟨i, by rw [h5, h1.2], h3, h6⟩
      · cases e1
    · cases e1

mutual

theorem relE_sound (a b : Expr) : Sound loose dm T Γ a b (relE loose dm T Γ a b) := by
  match a, b with
  | .var x, e =>
    cases e with
    | var x' =>
      refine .obj fun h => ?_
      simp only [decide_eq_true_eq] at h; subst h; exact .var
    | _ => exact .nil _ _
  | .intConst k v, e =>
    have h : Sound loose dm T Γ (.intConst k v) e
        (.val e (decide (dm.inRange k v) && decide (constVal? dm e = some (k, v)))) := by
      refine .val fun h => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact .constant h.1 h.2
    unfold relE
    dsimp only
    split
    · refine ⟨h.lv, h.dl, h.rv, h.dp, fun e => ?_, fun k1 e => ?_, h.tr, h.ck, h.pl⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at e
        obtain ⟨h1, rfl⟩ := e
        exact .constIx h1
      · dsimp only at e
        split at e
        · rename_i h1; cases e; obtain ⟨rfl, h1⟩ := h1; exact .constCv h1
        · cases e
    · refine ⟨h.lv, h.dl, h.rv, h.dp, fun e => ?_, h.cv, h.tr, h.ck, h.pl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at e
      obtain ⟨h1, ⟨k', x⟩, h2, h3⟩ := e
      dsimp only at h3
      subst h3
      exact .constNum h1 h2
  | .deref a, e =>
    cases e with
    | deref b =>
      have h := relE_sound a b
      unfold relE
      refine ⟨fun e => ?_, fun j e => .derefDp (h.dp j e), by simp, by simp, by simp, by simp, by simp, by simp,
        by simp⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isSome_iff_exists] at e
      rcases e with e | ⟨e1, j, e⟩
      · exact .deref (h.rv e)
      · exact .lv_dl e1 (.derefDp (h.dp j e))
    | _ => exact .nil _ _
  | .member a k t f, e =>
    cases e with
    | member b k' t' f' =>
      have h := relE_sound a b
      unfold relE
      split
      · rename_i e
        obtain ⟨rfl, rfl, rfl⟩ := e
        dsimp only
        split
        · rename_i h1; exact .obj fun _ => .member (h.lv h1)
        · refine .dead fun j e => ?_
          simp only [Option.bind_eq_some_iff] at e
          obtain ⟨j0, h1, ⟨o, ty⟩, h2, e⟩ := e
          split at e
          · rename_i h3; cases e; exact .memberDl h2 h3 (h.dl _ h1)
          · cases e
      · exact .nil _ _
    | _ => exact .nil _ _
  | .nullPtr t, e =>
    unfold relE
    split
    · refine .val fun h => ?_
      simp only [decide_eq_true_eq] at h; subst h; exact .nullPtr
    · exact .nil _ _
  | .funcAddr t, e =>
    unfold relE
    split
    · refine .val fun h => ?_
      simp only [decide_eq_true_eq] at h; subst h; exact .funcAddr
    · exact .nil _ _
  | .load t a, e =>
    unfold relE
    split
    · rename_i t' b
      refine .val fun h => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at h
      obtain ⟨⟨j, h⟩, rfl⟩ := h
      exact .load ((relE_sound a b).dl j h)
    · exact .nil _ _
  | .addrOf a, e =>
    unfold relE
    split
    · rename_i b
      have h1 := relE_sound a b
      have h : Sound loose dm T Γ (.addrOf a) (.addrOf b) (.val (.addrOf b) (relE loose dm T Γ a b).lv) :=
        .val fun h => .addrOf (h1.lv h)
      refine ⟨h.lv, h.dl, h.rv, fun j e => ?_, h.ix, h.cv, h.tr, h.ck, h.pl⟩
      dsimp only at e
      split at e
      · rename_i h2; exact .dp_rv (.addrOf (h1.lv h2))
      · exact .addrOfDl (h1.dl j e)
    · exact .nil _ _
  | .decay a, e =>
    unfold relE
    split
    · rename_i b
      have h1 := relE_sound a b
      have h : Sound loose dm T Γ (.decay a) (.decay b) (.val (.decay b) (relE loose dm T Γ a b).lv) :=
        .val fun h => .decay (h1.lv h)
      refine ⟨h.lv, h.dl, h.rv, fun j e => ?_, h.ix, h.cv, h.tr, h.ck, h.pl⟩
      dsimp only at e
      split at e
      · rename_i h2; exact .dp_rv (.decay (h1.lv h2))
      · exact .decayDl (h1.dl j e)
    · exact .nil _ _
  | .lnot a, e =>
    unfold relE
    split
    · rename_i b; exact .val fun h => .lnot ((relE_sound a b).tr h)
    · exact .nil _ _
  | .unop o k a, e =>
    unfold relE
    split
    · rename_i o' k' b
      refine .val fun h => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h, rfl, rfl⟩ := h
      exact .unop ((relE_sound a b).rv h)
    · exact .nil _ _
  | .vload k a, e =>
    unfold relE
    split
    · rename_i k' b
      refine .val fun h => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h, rfl⟩ := h
      exact .vload ((relE_sound a b).lv h)
    · exact .nil _ _
  | .logAnd a c, e =>
    unfold relE
    split
    · rename_i b d
      refine .val fun h => ?_
      simp only [Bool.and_eq_true] at h
      exact .logAnd ((relE_sound a b).tr h.1) ((relE_sound c d).tr h.2)
    · exact .nil _ _
  | .logOr a c, e =>
    unfold relE
    split
    · rename_i b d
      refine .val fun h => ?_
      simp only [Bool.and_eq_true] at h
      exact .logOr ((relE_sound a b).tr h.1) ((relE_sound c d).tr h.2)
    · exact .nil _ _
  | .cmp o k a c, e =>
    unfold relE
    split
    · rename_i o' k' b d
      refine .val fun h => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, ⟨rfl, rfl⟩⟩ := h
      exact .cmp ((relE_sound a b).rv h1) ((relE_sound c d).rv h2)
    · exact .nil _ _
  | .ptrDiff t a c, e =>
    unfold relE
    split
    · rename_i t' b d
      refine .val fun h => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, rfl⟩ := h
      exact .ptrDiff ((relE_sound a b).rv h1) ((relE_sound c d).rv h2)
    · exact .nil _ _
  | .assign t a c, e =>
    unfold relE
    split
    · rename_i t' b d
      have hv : Sound loose dm T Γ (.assign t a c) (.assign t' b d) (.val (.assign t' b d)
          ((relE loose dm T Γ a b).dl.isSome && (relE loose dm T Γ c d).rv && decide (t = t'))) := by
        refine .val fun h => ?_
        simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at h
        obtain ⟨⟨⟨j, h1⟩, h2⟩, rfl⟩ := h
        exact .assign ((relE_sound a b).dl j h1) ((relE_sound c d).rv h2)
      refine ⟨hv.lv, hv.dl, hv.rv, hv.dp, hv.ix, hv.cv, hv.tr, hv.ck, fun h => ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at h
      obtain ⟨⟨h1, j, h2⟩, rfl⟩ := h
      unfold isPlace at h1
      split at h1
      · split at h1
        · rename_i hp
          simp only [decide_eq_true_eq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          exact .placeSet hp ((relE_sound c d).dp j h2)
        · cases h1
      · cases h1
    · exact .nil _ _
  | .assignOp l o k p a c, e =>
    unfold relE
    split
    · rename_i l' o' k' p' b d
      refine .val fun h => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨j, h1⟩, h2⟩, ⟨rfl, rfl, rfl, rfl⟩⟩ := h
      exact .assignOp ((relE_sound a b).dl j h1) ((relE_sound c d).rv h2)
    · exact .nil _ _
  | .ptrAssignAdd t p a c, e =>
    unfold relE
    split
    · rename_i t' p' b d
      refine .val fun h => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨j, h1⟩, h2⟩, ⟨rfl, rfl⟩⟩ := h
      exact .ptrAssignAdd ((relE_sound a b).dl j h1) ((relE_sound c d).ix h2)
    · exact .nil _ _
  | .vstore k a c, e =>
    unfold relE
    split
    · rename_i k' b d
      refine .val fun h => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, rfl⟩ := h
      exact .vstore ((relE_sound a b).lv h1) ((relE_sound c d).rv h2)
    · exact .nil _ _
  | .ptrAdd t a c, e =>
    unfold relE
    split
    · rename_i t' b d
      have ha := relE_sound a b
      have hc := relE_sound c d
      have h : Sound loose dm T Γ (.ptrAdd t a c) (.ptrAdd t' b d) (.val (.ptrAdd t' b d)
          ((relE loose dm T Γ a b).rv && (relE loose dm T Γ c d).ix && decide (t = t') ||
            formOk dm Γ a b t t' (relE loose dm T Γ c d).ck)) := by
        refine .val fun h => ?_
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨h1, h2⟩, rfl⟩ | h
        · exact .ptrAdd (ha.rv h1) (hc.ix h2)
        · exact formOk_rel h hc.ck
      refine ⟨h.lv, h.dl, h.rv, fun j e => ?_, h.ix, h.cv, h.tr, h.ck, h.pl⟩
      dsimp only at e
      split at e
      · rename_i h1
        cases e
        simp only [Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · exact .dp_rv (h.rv (by simp only [Modes.val, Bool.or_eq_true]; exact h1))
        · exact subOk_rel h1 hc.ck
      · split at e
        · rename_i ht
          subst ht
          unfold constStep at e
          split at e
          · split at e
            · rename_i h2
              obtain ⟨rfl, rfl, h2⟩ := h2
              exact .ptrAddDp h2 (ha.dp j e)
            · cases e
          · cases e
        · cases e
    · exact .nil _ _
  | .cond c a1 a2, e =>
    unfold relE
    split
    · rename_i d b1 b2
      have hc := relE_sound c d
      have h1 := relE_sound a1 b1
      have h2 := relE_sound a2 b2
      dsimp only
      split
      · rename_i ht
        have h : Sound loose dm T Γ (.cond c a1 a2) (.cond d b1 b2) (.val (.cond d b1 b2)
            ((relE loose dm T Γ a1 b1).rv && (relE loose dm T Γ a2 b2).rv)) := by
          refine .val fun h => ?_
          simp only [Bool.and_eq_true] at h
          exact .cond (.inl rfl) (hc.tr ht) (h1.rv h.1) (h2.rv h.2)
        refine ⟨h.lv, h.dl, h.rv, h.dp, fun e => ?_, h.cv, fun e => ?_, h.ck, h.pl⟩ <;>
          simp only [Bool.and_eq_true] at e
        · exact .cond (.inr (.inl rfl)) (hc.tr ht) (h1.ix e.1) (h2.ix e.2)
        · exact .cond (.inr (.inr rfl)) (hc.tr ht) (h1.tr e.1) (h2.tr e.2)
      · exact .nil _ _
    · exact .nil _ _
  | .comma a c, e =>
    unfold relE
    split
    · rename_i b d
      have h1 := relE_sound a b
      have h2 := relE_sound c d
      dsimp only
      split
      · rename_i ht
        have key : ∀ {m : Mode}, m = .rv ∨ m = .ix ∨ m = .tr → Rel loose dm T Γ m c d →
            Rel loose dm T Γ m (.comma a c) (.comma b d) := fun hm hr => by
          simp only [Bool.or_eq_true, Bool.and_eq_true] at ht
          rcases ht with ht | ⟨ht, hu⟩
          · exact .comma hm (h1.rv ht) hr
          · exact .commaPl hm (h1.pl ht) hu hr
        have h : Sound loose dm T Γ (.comma a c) (.comma b d) (.val (.comma b d)
            (relE loose dm T Γ c d).rv) := .val fun h => key (.inl rfl) (h2.rv h)
        exact ⟨h.lv, h.dl, h.rv, h.dp, fun e => key (.inr (.inl rfl)) (h2.ix e), h.cv,
          fun e => key (.inr (.inr rfl)) (h2.tr e), h.ck, h.pl⟩
      · exact .nil _ _
    · have h0 := relE_sound c e
      have h := Sound.checked (a := a) h0
      refine ⟨h.lv, h.dl, h.rv, fun j e1 => ?_, h.ix, h.cv, h.tr, h.ck, h.pl⟩
      dsimp only at e1
      split at e1
      · rename_i h
        cases e1
        rw [Bool.and_eq_true] at h
        exact ptrOk_rel h.1 (h0.rv h.2)
      · exact h.dp j e1
  | .call t f as, e =>
    unfold relE
    split
    · rename_i t' g bs
      refine .val fun h => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
      obtain ⟨⟨h1, h2⟩, rfl⟩ := h
      obtain ⟨h3, h4⟩ := relEs_sound as bs h2
      rcases h1 with h1 | h1
      · exact .call ((relE_sound f g).rv h1) h3 h4
      · split at h1
        · rename_i a c
          rw [Bool.and_eq_true] at h1
          exact callPtr_rel h1.1 ((relE_sound c g).rv h1.2) h3 h4
        · cases h1
    · exact .nil _ _
  | .ptrCmp o a c, e =>
    unfold relE
    dsimp only
    have h : Sound loose dm T Γ (.ptrCmp o a c) e (.val e (match e with
      | .ptrCmp o' b d => (relE loose dm T Γ a b).rv && (relE loose dm T Γ c d).rv && decide (o = o')
      | _ => false)) := by
      refine .val fun h => ?_
      split at h
      · rename_i o' b d
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨h1, h2⟩, rfl⟩ := h
        exact .ptrCmp ((relE_sound a b).rv h1) ((relE_sound c d).rv h2)
      · cases h
    refine ⟨h.lv, h.dl, h.rv, h.dp, h.ix, h.cv, fun e => ?_, h.ck, h.pl⟩
    simp only [Bool.or_eq_true] at e
    rcases e with e | e
    · exact .tr_rv (h.rv e)
    · split at e
      · exact .nonnull ((relE_sound a _).rv e)
      · cases e
  | .cast s d a, e =>
    have hb : ∀ b, Sound loose dm T Γ a b (relE loose dm T Γ a b) := fun b => relE_sound a b
    have hs : ∀ b s' d', e = .cast s' d' b → ((relE loose dm T Γ a b).rv && decide (s = s' ∧ d = d')) = true →
        Rel loose dm T Γ .rv (.cast s d a) e := by
      intro b s' d' he h
      subst he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h, rfl, rfl⟩ := h
      exact .cast ((hb b).rv h)
    unfold relE
    dsimp only
    split
    · rename_i k
      split
      · refine .val fun h => ?_
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with h | h
        · split at h
          · exact hs _ _ _ rfl (by simpa using h)
          · cases h
        · exact .castNum (.inr h.1.1) h.2 ((hb _).ix h.1.2)
      · rename_i hk
        have hk : k.isChar = false := by simpa using hk
        refine Sound.castInt hk (fun h => ?_) (fun h => ?_) (hb e)
        · split at h
          · exact hs _ _ _ rfl h
          · cases h
        · split at h
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨h, rfl⟩ := h
            exact .castIx hk ((hb _).ix h)
          · cases h
    · refine .val fun h => ?_
      split at h
      · exact hs _ _ _ rfl h
      · cases h
  | .binop o k a c, e =>
    unfold relE
    dsimp only
    refine Sound.sub (fun h => ?_) (fun h => ?_)
    · split at h
      · rename_i o' k' b d
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨h1, h2⟩, rfl, rfl⟩ := h
        exact .binop ((relE_sound a b).rv h1) ((relE_sound c d).rv h2)
      · cases h
    · split at h
      · rename_i k1 k2 x c1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨rfl, rfl, h1⟩, h2⟩, h3⟩ := h
        obtain ⟨rfl, h4⟩ := sameT_eq _ _ h2
        exact ⟨h1, h4, x, rfl, (relE_sound x e).cv _ h3⟩
      · cases h

theorem relEs_sound (as bs : List Expr) (h : relEs loose dm T Γ as bs = true) :
    as.length = bs.length ∧ ∀ p ∈ as.zip bs, Rel loose dm T Γ .rv p.1 p.2 := by
  match as, bs with
  | [], [] => simp
  | a :: as, b :: bs =>
    simp only [relEs, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := relEs_sound as bs h.2
    refine ⟨by simp [h1], fun p hp => ?_⟩
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact (relE_sound a b).rv h.1
    · exact h2 p hp
  | [], _ :: _ | _ :: _, [] => simp [relEs] at h

end

end

/-! ## Statements and programs -/

section

variable (loose : Bool) (dm : DataModel) (T : TypeEnv)

/-- Two optional expressions: both missing, or related. -/
def RelO (Γ : Scope) (m : Mode) : Option Expr → Option Expr → Prop
  | none, none => True
  | some a, some b => Rel loose dm T Γ m a b
  | _, _ => False

/-- The scope of a block that declares `ds` (§6.2.1p4). -/
def Scope.push (Γ : Scope) (ds : List (Ident × CType)) : Scope := ds.reverse ++ Γ

/-- `RelS Γ s s'`: the statement `s` is `s'` with checks put in. -/
inductive RelS : Scope → Stmt → Stmt → Prop where
  | skip {Γ : Scope} : RelS Γ .skip .skip
  | brk {Γ : Scope} : RelS Γ .break .break
  | cont {Γ : Scope} : RelS Γ .continue .continue
  | expr {Γ : Scope} {a b : Expr} : Rel loose dm T Γ .rv a b → RelS Γ (.expr a) (.expr b)
  | seq {Γ : Scope} {a b c d : Stmt} : RelS Γ a b → RelS Γ c d → RelS Γ (.seq a c) (.seq b d)
  | ite {Γ : Scope} {e f : Expr} {a b c d : Stmt} : Rel loose dm T Γ .tr e f → RelS Γ a b → RelS Γ c d →
      RelS Γ (.ite e a c) (.ite f b d)
  | while {Γ : Scope} {e f : Expr} {a b : Stmt} : Rel loose dm T Γ .tr e f → RelS Γ a b →
      RelS Γ (.while e a) (.while f b)
  | doWhile {Γ : Scope} {e f : Expr} {a b : Stmt} : Rel loose dm T Γ .tr e f → RelS Γ a b →
      RelS Γ (.doWhile a e) (.doWhile b f)
  | for {Γ : Scope} {e f g h : Option Expr} {a b : Stmt} : RelO loose dm T Γ .tr e f → RelO loose dm T Γ .rv g h →
      RelS Γ a b → RelS Γ (.for e g a) (.for f h b)
  | return {Γ : Scope} {e f : Option Expr} : RelO loose dm T Γ .rv e f → RelS Γ (.return e) (.return f)
  | block {Γ : Scope} {ds : List (Ident × CType)} {a b : Stmt} : RelS (Γ.push ds) a b →
      RelS Γ (.block ds a) (.block ds b)
  | labeled {Γ : Scope} {l : Label} {a b : Stmt} : RelS Γ a b → RelS Γ (.labeled l a) (.labeled l b)
  | switch {Γ : Scope} {k : IntKind} {e f : Expr} {a b : Stmt} : Rel loose dm T Γ .rv e f → RelS Γ a b →
      RelS Γ (.switch k e a) (.switch k f b)
  | goto {Γ : Scope} {l : Ident} : RelS Γ (.goto l) (.goto l)
  | uninit {Γ : Scope} {x : Ident} {t : CType} : RelS Γ (.uninit x t) (.uninit x t)

/-- Decides `RelO`, with `f` the mode. -/
def relO (Γ : Scope) (f : Modes → Bool) : Option Expr → Option Expr → Bool
  | none, none => true
  | some a, some b => f (relE loose dm T Γ a b)
  | _, _ => false

/-- Decides `RelS` (`relS_sound`). -/
def relS (Γ : Scope) : Stmt → Stmt → Bool
  | .skip, .skip | .break, .break | .continue, .continue => true
  | .expr a, .expr b => (relE loose dm T Γ a b).rv
  | .seq a c, .seq b d => relS Γ a b && relS Γ c d
  | .ite e a c, .ite f b d => (relE loose dm T Γ e f).tr && relS Γ a b && relS Γ c d
  | .while e a, .while f b => (relE loose dm T Γ e f).tr && relS Γ a b
  | .doWhile a e, .doWhile b f => (relE loose dm T Γ e f).tr && relS Γ a b
  | .for e g a, .for f h b => relO loose dm T Γ (·.tr) e f && relO loose dm T Γ (·.rv) g h && relS Γ a b
  | .return e, .return f => relO loose dm T Γ (·.rv) e f
  | .block ds a, .block ds' b => decide (ds = ds') && relS (Γ.push ds) a b
  | .labeled l a, .labeled l' b => decide (l = l') && relS Γ a b
  | .switch k e a, .switch k' f b => decide (k = k') && (relE loose dm T Γ e f).rv && relS Γ a b
  | .goto l, .goto l' => decide (l = l')
  | .uninit x t, .uninit x' t' => decide (x = x' ∧ t = t')
  | _, _ => false

variable {loose dm T}

theorem relO_tr {Γ : Scope} : ∀ {a b : Option Expr}, relO loose dm T Γ (·.tr) a b = true →
    RelO loose dm T Γ .tr a b
  | none, none, _ => trivial
  | some a, some b, h => (relE_sound a b).tr h
  | none, some _, h | some _, none, h => by cases h

theorem relO_rv {Γ : Scope} : ∀ {a b : Option Expr}, relO loose dm T Γ (·.rv) a b = true →
    RelO loose dm T Γ .rv a b
  | none, none, _ => trivial
  | some a, some b, h => (relE_sound a b).rv h
  | none, some _, h | some _, none, h => by cases h

theorem relS_sound (Γ : Scope) (a b : Stmt) (h : relS loose dm T Γ a b = true) : RelS loose dm T Γ a b := by
  fun_induction relS loose dm T Γ a b <;> try
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
  · exact .skip
  · exact .brk
  · exact .cont
  · exact .expr ((relE_sound _ _).rv h)
  · rename_i ih1 ih2; exact .seq (ih1 h.1) (ih2 h.2)
  · rename_i ih1 ih2; exact .ite ((relE_sound _ _).tr h.1.1) (ih1 h.1.2) (ih2 h.2)
  · rename_i ih; exact .while ((relE_sound _ _).tr h.1) (ih h.2)
  · rename_i ih; exact .doWhile ((relE_sound _ _).tr h.1) (ih h.2)
  · rename_i ih; exact .for (relO_tr h.1.1) (relO_rv h.1.2) (ih h.2)
  · exact .return (relO_rv h)
  · rename_i ih; obtain ⟨rfl, h⟩ := h; exact .block (ih h)
  · rename_i ih; obtain ⟨rfl, h⟩ := h; exact .labeled (ih h)
  · rename_i ih; obtain ⟨⟨rfl, h1⟩, h⟩ := h; exact .switch ((relE_sound _ _).rv h1) (ih h)
  · subst h; exact .goto
  · obtain ⟨rfl, rfl⟩ := h; exact .uninit

variable (loose dm T)

/-- `f` is the function `g` with checks put in: with the same name and
type, and the same names of the parameters. A function called `main`
returns an `int` (§5.1.2.2.1). -/
def RelF (main : Ident) (Γ : Scope) (f g : FunDef) : Prop :=
  f.name = g.name ∧ f.ret = g.ret ∧ f.params = g.params ∧ (g.name = main → g.ret = .int .int) ∧
    RelS loose dm T (Γ.push g.params) f.body g.body

/-- Decides `RelF`. -/
def relF (main : Ident) (Γ : Scope) (f g : FunDef) : Bool :=
  decide (f.name = g.name ∧ f.ret = g.ret ∧ f.params = g.params ∧ (g.name = main → g.ret = .int .int)) &&
    relS loose dm T (Γ.push g.params) f.body g.body

end

/-- Whether two initialisers are the same (§6.7.9). -/
def sameItem : InitItem → InitItem → Bool
  | .int o k v, .int o' k' v' => decide (o = o' ∧ k = k' ∧ v = v')
  | .addr o x d, .addr o' x' d' => decide (o = o' ∧ x = x' ∧ d = d')
  | _, _ => false

/-- Whether two lists are equal, by `f` for their elements. -/
def sameList {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && sameList f as bs
  | _, _ => false

theorem sameList_eq {α : Type} {f : α → α → Bool} (hf : ∀ a b, f a b = true → a = b) :
    ∀ {as bs : List α}, sameList f as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [sameList, Bool.and_eq_true] at h
    rw [hf _ _ h.1, sameList_eq hf h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

/-- Whether two objects of static storage duration are the same
(§6.2.4p3). -/
def sameGlobal (g h : GlobalVar) : Bool :=
  decide (g.name = h.name ∧ g.ty = h.ty ∧ g.readOnly = h.readOnly ∧ g.align = h.align) &&
    sameList sameItem g.init h.init

theorem sameGlobal_eq (g h : GlobalVar) (e : sameGlobal g h = true) : g = h := by
  simp only [sameGlobal, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := e
  have h5 := sameList_eq (f := sameItem) (fun a b e => by
    cases a <;> cases b <;> simp_all [sameItem]) h5
  cases g; cases h; simp_all

/-- The types of the objects of static storage duration, the last one
first, as start-up has them (`C.startup`). -/
def globalScope (p : Program) : Scope := (p.globals.map fun g => (g.name, g.ty)).reverse

/-- The layouts of the structures and unions of a program (§6.7.2.1), as
start-up computes them. -/
def layouts (dm : DataModel) (p : Program) : Option TypeEnv :=
  p.composites.foldlM (init := []) (TypeEnv.define dm)

/-- Whether the program `p` is the program `q` with checks put in
(§5.1.2.3): the same types, objects of static storage duration and
functions, with related bodies. With `loose = false`, only with checks that cannot fire in a
run of `q` that has a meaning. -/
def relChecks (loose : Bool) (dm : DataModel) (p q : Program) : Bool :=
  decide (p.composites = q.composites ∧ p.main = q.main ∧ p.funs.length = q.funs.length) &&
    sameList sameGlobal p.globals q.globals &&
    match layouts dm q with
    | some T => (T.all fun c => decide (0 < c.size)) &&
      (p.funs.zip q.funs).all fun x => relF loose dm T q.main (globalScope q) x.1 x.2
    | none => false

/-- The objects that are set to 0 in the first statement and not in the second (`Zero.put`). -/
def zeroed : Stmt → Stmt → List Ident
  | .seq (.uninit x _) _, .uninit _ _ => [x]
  | .seq a b, .seq a' b' | .ite _ a b, .ite _ a' b' => zeroed a a' ++ zeroed b b'
  | .while _ b, .while _ b' | .doWhile b _, .doWhile b' _ | .for _ _ b, .for _ _ b' | .block _ b, .block _ b'
  | .labeled _ b, .labeled _ b' | .switch _ _ b, .switch _ _ b' => zeroed b b'
  | _, _ => []

/-- The objects that are set to 0 in the program `p` and not in `q`, with their functions. -/
def zeroedIn (p q : Program) : List (Ident × Ident) :=
  (p.funs.zip q.funs).flatMap fun r => (zeroed r.1.body r.2.body).map fun x => (r.2.name, x)

/-- **Whether the program `p` is the program `q` with checks put in** (`relChecks`, §5.1.2.3), and with some
automatic objects set to 0 where their declarations are reached: what they hold there is unspecified or
indeterminate (§6.2.4p6, §3.19.2), and the semantics gives a program that uses it no result (`Zero.put`). -/
def relProgram (loose : Bool) (dm : DataModel) (p q : Program) : Bool :=
  relChecks loose dm p q ||
    match layouts dm q with
    | some T => relChecks loose dm p (Zero.putProg dm T (zeroedIn p q) q)
    | none => false

end safecc.Front.Guard
