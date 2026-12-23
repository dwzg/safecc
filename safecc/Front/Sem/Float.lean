-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Ieee
import safecc.C.Integers
import safecc.C.Types
import safecc.C.Memory

/-!
# The meaning of the operations on floating types

What an operation of C on values of `float`, `double` and `long double`
gives, by the model of IEC 60559 (`safecc.C.Ieee`, Annex F): the
operators (§6.5.3.3, §6.5.5, §6.5.6, §6.5.8, §6.5.9), the conversions
(§6.3.1.2, §6.3.1.4, §6.3.1.5) and the test against zero that a condition
is (§6.5.13–§6.5.15, §6.8.4.1p2). The operands of an operator have been
converted to a common type (§6.3.1.8), in which the result is computed.

What the standard leaves to the implementation is fixed here:
- the formats are binary32, binary64 and binary128 (§5.2.4.2.2, §F.2);
- an operation is evaluated to the range and precision of its type
  (`FLT_EVAL_METHOD` 0, §5.2.4.2.2p9) and rounded to nearest, ties to
  even (`FLT_ROUNDS` 1, §5.2.4.2.2p8);
- a NaN that an operation gives is the canonical quiet one, and negation
  changes only the sign (§F.3).

**Storage.** The implementation may use objects of its own while it
computes an operation (`FpStore`). They are gone when it is done, but in
the memory model an object that is gone leaves its allocation behind, as
its address is not a null pointer or that of another live object
(§6.2.4p2). What the implementation says is only which allocations; that
they are dead, and that nothing else changes, is the semantics' doing
(`leave`). So no choice of the storage changes a value, a live object, or
whether the behaviour is undefined (`fpRun_indep`, `fpRun_undef`,
`fpRun_live`, `fpRun_check`). It can change where later objects lie, as
any allocation can: addresses are the implementation's (§6.2.4p2).
-/

namespace safecc.Front.Sem

open safecc.C

/-- The format of a floating type (§5.2.4.2.2, §F.2). -/
def fmtOf : FloatKind → Ieee.Format
  | .float => Ieee.binary32
  | .double => Ieee.binary64
  | .longDouble => Ieee.binary128

/-- A value of an arithmetic type: an integer, or a value of a floating
type, by its encoding (§6.2.6.1p4, §F.2). -/
inductive FVal where
  | int (x : Int)
  | flt (k : FloatKind) (bits : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The arithmetic operators on floating types (§6.5.5p2, §6.5.6p2; `%`
takes integers only). -/
inductive FArith where
  | add | sub | mul | div
  deriving DecidableEq, Repr, Inhabited

/-- An operation with its operands: for an operator, two values of the
type `k`. -/
inductive FOp where
  /-- `a + b`, `a - b`, `a * b`, `a / b` (§6.5.5, §6.5.6). -/
  | arith (op : FArith) (k : FloatKind) (a b : Nat)
  /-- The operation `a op b` of a compound assignment `E1 op= E2`
  (§6.5.16.2p3), where `b`, the value of `E2`, is evaluated before `a`.
  The value is that of `arith`; only the storage may differ (`FpStore`). -/
  | arithR (op : FArith) (k : FloatKind) (b a : Nat)
  /-- `a < b` and the others (§6.5.8, §6.5.9). -/
  | cmp (op : DataModel.CmpOp) (k : FloatKind) (a b : Nat)
  /-- `-a` (§6.5.3.3p3). -/
  | neg (k : FloatKind) (a : Nat)
  /-- Whether `a` compares unequal to 0: a condition, or the operand of
  `!`, `&&`, `||` (§6.5.3.3p5, §6.5.13p3, §6.5.14p3, §6.8.4.1p2). -/
  | test (k : FloatKind) (a : Nat)
  /-- The conversion of `a` from the type `k` to the type `k'`
  (§6.3.1.5). -/
  | conv (k k' : FloatKind) (a : Nat)
  /-- The conversion of the integer `x` of the type `i` to the type `k`
  (§6.3.1.4p2). -/
  | ofInt (i : IntKind) (k : FloatKind) (x : Int)
  /-- The conversion of `a` to the integer type `i` (§6.3.1.4p1; to
  `_Bool`, §6.3.1.2). -/
  | toInt (k : FloatKind) (i : IntKind) (a : Nat)
  deriving Repr, Inhabited

/-- The result of an arithmetic operator (§6.5.5p4, p5, §6.5.6p5, p6). -/
def FArith.eval (op : FArith) (f : Ieee.Format) (a b : Nat) : Nat :=
  match op with
  | .add => Ieee.add f a b
  | .sub => Ieee.sub f a b
  | .mul => Ieee.mul f a b
  | .div => Ieee.div f a b

/-- The result of a comparison (§6.5.8p6, §6.5.9p3): of a NaN with
anything, only `!=` is true (§F.9.3). -/
def fcmp (op : DataModel.CmpOp) (f : Ieee.Format) (a b : Nat) : Bool :=
  match op with
  | .lt => Ieee.cmp f a b == some .lt
  | .gt => Ieee.cmp f a b == some .gt
  | .le => Ieee.cmp f a b == some .lt || Ieee.cmp f a b == some .eq
  | .ge => Ieee.cmp f a b == some .gt || Ieee.cmp f a b == some .eq
  | .eq => Ieee.cmp f a b == some .eq
  | .ne => Ieee.cmp f a b != some .eq

/-- The value of a truth value: 1 or 0, of type `int` (§6.5.8p6). -/
def fbit (b : Bool) : FVal := .int (if b then 1 else 0)

/-- **The value of an operation**, or `none` where the behaviour is
undefined: the conversion to an integer type of a value whose integral
part the type cannot represent, an infinity and a NaN among them
(§6.3.1.4p1). -/
def FOp.val (dm : DataModel) : FOp → Option FVal
  | .arith op k a b | .arithR op k b a => some (.flt k (op.eval (fmtOf k) a b))
  | .cmp op k a b => some (fbit (fcmp op (fmtOf k) a b))
  | .neg k a => some (.flt k (Ieee.neg (fmtOf k) a))
  | .test k a => some (fbit (Ieee.nonzero (fmtOf k) a))
  | .conv k k' a => some (.flt k' (Ieee.convert (fmtOf k) (fmtOf k') a))
  | .ofInt _ k x => some (.flt k (Ieee.ofInt (fmtOf k) x))
  | .toInt k .bool a => some (fbit (Ieee.nonzero (fmtOf k) a))
  | .toInt k i a =>
    match Ieee.toInt (fmtOf k) a with
    | some x => if dm.inRange i x then some (.int x) else none
    | none => none

/-! ## Storage -/

/-- The storage the implementation uses for each operation, in a memory:
the allocations it leaves behind, or `none` where the memory has no room
(§5.2.4.1). -/
def FpStore := FOp → Mem → Option (List Allocation)

/-- The memory `m` with the allocations `as` of objects whose lifetimes
have ended (§6.2.4p2): that they are objects, and dead, does not depend
on what `as` says. -/
def leave (m : Mem) (as : List Allocation) : Mem :=
  { m with allocs := m.allocs ++ as.map fun a => { a with live := false, kind := .object } }

/-- Why an operation gives nothing. -/
inductive FpFail where
  /-- The behaviour is undefined (§6.3.1.4p1). -/
  | undef
  /-- The implementation has no room for its storage (§5.2.4.1). -/
  | noRoom
  deriving DecidableEq, Repr

/-- **An operation evaluated in the memory `m`** by an implementation
with the storage `st`: its value, and the memory after it. -/
def fpRun (dm : DataModel) (st : FpStore) (o : FOp) (m : Mem) : Except FpFail (FVal × Mem) :=
  match o.val dm with
  | none => .error .undef
  | some v =>
    match st o m with
    | none => .error .noRoom
    | some as => .ok (v, leave m as)

variable {dm : DataModel}

/-- The value of an operation is that of the model, whatever the storage
and the memory. -/
theorem fpRun_val {st : FpStore} {o : FOp} {m m' : Mem} {v : FVal}
    (h : fpRun dm st o m = .ok (v, m')) : o.val dm = some v := by
  unfold fpRun at h
  split at h
  · cases h
  · rename_i hv
    split at h
    · cases h
    · cases h; exact hv

/-- **The value does not depend on the storage.** -/
theorem fpRun_indep {st st' : FpStore} {o : FOp} {m m1 m2 m1' m2' : Mem} {v v' : FVal}
    (h : fpRun dm st o m1 = .ok (v, m1')) (h' : fpRun dm st' o m2 = .ok (v', m2')) : v = v' :=
  Option.some.inj ((fpRun_val h).symm.trans (fpRun_val h'))

/-- **Whether the behaviour is undefined does not depend on the storage
or the memory**: it is where the operation has no value. -/
theorem fpRun_undef (st : FpStore) (o : FOp) (m : Mem) :
    fpRun dm st o m = .error .undef ↔ o.val dm = none := by
  unfold fpRun
  cases o.val dm with
  | none => simp
  | some v => cases st o m <;> simp

/-- **Nothing but dead allocations is new**: every allocation of the
memory before an operation is there after it as it was, with the same
identity, and any other is dead. The rest of the memory is the same: the
observable events, the frames in use, the room for allocations. -/
theorem fpRun_mem {st : FpStore} {o : FOp} {m m' : Mem} {v : FVal}
    (h : fpRun dm st o m = .ok (v, m')) :
    (∀ (i : Nat) a, m.allocs[i]? = some a → m'.allocs[i]? = some a) ∧
    (∀ (i : Nat) a, m'.allocs[i]? = some a → m.allocs[i]? = none → a.live = false) ∧
    m' = { m with allocs := m'.allocs } := by
  unfold fpRun at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i as _
  cases h
  refine ⟨fun i a ha => ?_, fun i a ha hn => ?_, rfl⟩
  · show (m.allocs ++ _)[i]? = _
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1]; exact ha
  · have hi : m.allocs.length ≤ i := List.getElem?_eq_none_iff.1 hn
    have ha : (m.allocs ++ as.map fun a => { a with live := false, kind := .object })[i]? = some a := ha
    rw [List.getElem?_append_right hi, List.getElem?_map] at ha
    obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 ha
    rfl

/-- **The live objects are the same**, whatever the storage. -/
theorem fpRun_live {st : FpStore} {o : FOp} {m m' : Mem} {v : FVal}
    (h : fpRun dm st o m = .ok (v, m')) : m'.allocs.filter (·.live) = m.allocs.filter (·.live) := by
  unfold fpRun at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i as _
  cases h
  show (m.allocs ++ _).filter _ = _
  have : ((as.map fun a => ({ a with live := false, kind := .object } : Allocation)).filter (·.live)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    simp
  rw [List.filter_append, this, List.append_nil]

/-- What an access through a pointer to an object of the memory before an
operation does, or why it is undefined, is what it was before: the check
of an access (`Mem.check`) sees only the allocation the pointer names. -/
theorem fpRun_check {st : FpStore} {o : FOp} {m m' : Mem} {v : FVal}
    (h : fpRun dm st o m = .ok (v, m')) {p : Pointer}
    (hp : ∀ id, p.prov = .alloc id → id < m.allocs.length) (n al : Nat) :
    m'.check p n al = m.check p n al ∧ m'.loadBytes p n al = m.loadBytes p n al := by
  obtain ⟨h1, -, -⟩ := fpRun_mem h
  have key : ∀ id, p.prov = .alloc id → m'.allocs[id]? = m.allocs[id]? := fun id hid => by
    have := List.getElem?_eq_getElem (hp id hid)
    rw [this]; exact h1 id _ this
  have hc : m'.check p n al = m.check p n al := by
    unfold Mem.check
    cases hv : p.prov with
    | empty => rfl
    | alloc id => simp only [key id hv]
  refine ⟨hc, ?_⟩
  unfold Mem.loadBytes
  rw [hc]
  cases hm : m.check p n al with
  | error e => rfl
  | ok r =>
    obtain ⟨id, off⟩ := r
    have hid : p.prov = .alloc id := by
      unfold Mem.check at hm
      cases hv : p.prov with
      | empty => rw [hv] at hm; cases hm
      | alloc id' =>
        simp only [hv] at hm
        repeat' split at hm
        all_goals first | cases hm; done | (cases hm; rfl)
    simp only [bind, Except.bind, key id hid]

end safecc.Front.Sem
