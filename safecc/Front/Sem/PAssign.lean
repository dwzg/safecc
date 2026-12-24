-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Ptr
import safecc.Front.Sem.Assign

/-!
# The surface semantics of assignment through an lvalue

The sixth fragment of the surface semantics: a simple assignment
`E1 = E2` (§6.5.16.1) whose operands are expressions of the fifth
fragment (`safecc.Front.Sem.Ptr`), and whose left operand designates an
object of integer or pointer type that is not `const`-qualified: a
modifiable lvalue (§6.3.2.1p1, §6.5.16p2). The object may be named, an
element of an array, a member of a structure or union, or one a pointer
points to.
- The value of the right operand is converted to the type of the left
  (§6.5.16.1p2, §6.3.1.3); a pointer is assigned a pointer of the same
  type, and a structure or union one of its type (§6.5.16.1p1), whose
  bytes are copied; a structure or union with a `const` member is not
  modifiable (§6.3.2.1p1, §6.5.16p2).
- The value is stored in the object (§6.5.16.1p2), in the bytes of its
  representation (§6.2.6.1p2, §6.2.6.2).
- The value of the assignment expression is the value of the left
  operand after the assignment (§6.5.16p3): what the object then holds.

- A compound assignment `E1 op= E2` to an object of integer type is
  `E1 = E1 op (E2)` with `E1` evaluated once (§6.5.16.2p3); `++E` and
  `--E` are `E += 1` and `E -= 1` (§6.5.3.1p2), and `E++` and `E--` have
  the value the object had (§6.5.2.4p2). These are `update` of the
  second fragment, on the object the lvalue designates.
- On an object of pointer type, `E1 += E2` and `E1 -= E2` move the
  pointer `E2` elements forward or back (§6.5.16.2p1, p3; §6.5.6p8), and
  so do `++` and `--` by one element (§6.5.3.1p2, §6.5.2.4p2):
  `pupdate`.

The operands have no side effects, so the order in which they are
evaluated (§6.5.16p3, §6.5p3) does not matter.
-/

namespace safecc.Front.Sem

open safecc.C

variable (dm : DataModel) (σ : PEnv)

/-- The type of the elements of an array type that are no arrays
themselves (§6.2.5p20), and another type itself: an array of arrays
contains, "recursively", the objects of that type (§6.3.2.1p1). -/
def arrElem : CType → CType
  | .array t _ => arrElem t
  | t => t

/-- Whether an object of type `t` has no member, at any depth, declared
`const`: an lvalue of structure or union type is modifiable only then
(§6.3.2.1p1). `n` bounds how deep the structures and unions are nested, in
arrays or not (`arrElem`): a structure or union contains only types
defined before it (§6.7.2.1p3). -/
def constFree : Nat → CType → Bool
  | 0, _ => false
  | n + 1, t =>
    match arrElem t with
    | .composite k tag =>
      match σ.tags.find? k tag with
      | some ci => ci.decl.members.all fun m => !(σ.cq k tag m.name).const && constFree n m.ty
      | none => false
    | _ => true

/-- Whether an object of type `t` has no member, at any depth, declared
`volatile` (§6.7.3p7), as `constFree`. -/
def volFree : Nat → CType → Bool
  | 0, _ => false
  | n + 1, t =>
    match arrElem t with
    | .composite k tag =>
      match σ.tags.find? k tag with
      | some ci => ci.decl.members.all fun m => !(σ.cq k tag m.name).volatile && volFree n m.ty
      | none => false
    | _ => true

/-- Whether an expression of the classification `c` may be converted to its
value: not a structure or union as a whole that is volatile or has a
volatile member. Whether that would access the volatile objects in it is
implementation-defined (§6.7.3p7), and the fragment leaves it out; their
members are accessed one by one. -/
def aggFree (c : Option Cl) : Bool :=
  match c with
  | some c =>
    match c.vt with
    | .composite k tag =>
      volFree σ (σ.tags.length + 1) (.composite k tag) &&
        match c with
        | .lv _ q => !q.volatile
        | .rv _ => true
    | _ => true
  | none => true

/-- `aggFree` depends on the types in scope and the qualifiers of their
members. -/
theorem volFree_congr {σ σ' : PEnv} (ht : σ'.tags = σ.tags) (hq : σ'.cq = σ.cq) :
    volFree σ' = volFree σ := by
  funext n
  induction n with
  | zero => funext t; rfl
  | succ n ih => funext t; simp only [volFree, ht, hq, ih]

theorem aggFree_congr {σ σ' : PEnv} (ht : σ'.tags = σ.tags) (hq : σ'.cq = σ.cq) :
    aggFree σ' = aggFree σ := by
  funext c
  simp only [aggFree, volFree_congr ht hq, ht]

/-- The type of an assignment of the fragment, or `none` for an
expression outside it (§6.5.16p3, §6.5.2.4p2, §6.5.3.1p2: the type of
the left operand). A pointer is moved by a compound assignment, an
increment or a decrement only where it points to a complete object
type (§6.5.16.2p1, §6.5.2.4p1, §6.5.3.1p1), not to `void`. -/
def asgTy : Ast.Expr → Option CType
  | .assign op l r =>
    if op = "=" then
      match pty dm σ l, pty dm σ r with
      | some (.lv (.int k) ⟨false, false⟩), some cr =>
        match cr.vt with
        | .int _ => some (.int k)
        | _ => none
      | some (.lv (.pointer q t) ⟨false, false⟩), some cr =>
        if cr.vt = .pointer q t then some (.pointer q t) else none
      | some (.lv (.composite k tag) ⟨false, false⟩), some cr =>
        if cr.vt = .composite k tag ∧ constFree σ (σ.tags.length + 1) (.composite k tag) = true
        then some (.composite k tag) else none
      | _, _ => none
    else
      match compoundOf op, pty dm σ l, pty dm σ r with
      | some _, some (.lv (.int k) ⟨false, false⟩), some cr =>
        match cr.vt with
        | .int _ => some (.int k)
        | _ => none
      | some aop, some (.lv (.pointer q t) ⟨false, false⟩), some cr =>
        if (aop = .add ∨ aop = .sub) ∧ objTy σ.tags t then
          match cr.vt with
          | .int _ => some (.pointer q t)
          | _ => none
        else none
      | _, _, _ => none
  | .prefix _ l | .postfix _ l =>
    match pty dm σ l with
    | some (.lv (.int k) ⟨false, false⟩) => some (.int k)
    | some (.lv (.pointer q t) ⟨false, false⟩) => if objTy σ.tags t then some (.pointer q t) else none
    | _ => none
  | _ => none

/-- Store the value `v` in the object of integer type `k` at `p`: the bytes of
its representation (§6.2.6.1p2), converted to `k` first (§6.3.1.3), or the
byte that a value of character type carries (§6.2.6.1p4). -/
def writeSV (m : Mem) (k : IntKind) (p : Pointer) (v : SV) : Except UB Mem :=
  match v with
  | .byte x t => m.storeBytes p [Mem.tagByte x t] (dm.sizeOf k)
  | v => writeInt dm m k p (dm.convert k v.toInt)

/-- Store the value `v` of type `t` into the object at `p`: the bytes of
its representation (§6.2.6.1p2), an integer converted to `t` first
(`writeSV`, §6.3.1.3), a floating value its encoding (§F.2); a structure or union is
its bytes (§6.2.6.1p4). -/
def pstore (m : Mem) (t : CType) (p : Pointer) (v : SV) : Except UB Mem :=
  match t, v with
  | .int k, v => writeSV dm m k p v
  | .pointer .., v => m.storeBytes p (Mem.encodePtr dm.sizeofPointer v.toPtr) dm.sizeofPointer
  | .float k, v => m.storeBytes p (Mem.encodeInt (fltSize k) v.toBits) (fltSize k)
  | .composite k tag, .agg bs =>
    match sizeAlign dm σ.tags (.composite k tag) with
    | some (n, a) => if bs.length = n then m.storeBytes p bs a else .error .uninitialized
    | none => .ok m
  | _, _ => .ok m

/-- The encoding `b` of a value of the floating type `k`, kept in the
implementation's own object at `p` (`stashPtr`). -/
def stash (k : FloatKind) (m : Mem) (p : Pointer) (b : Nat) : Except UB Mem :=
  if k = .longDouble then m.storeBytes p (Mem.encodeInt 16 b) 16 else writeInt dm m .ullong p b

/-- What `stash` kept, read again. -/
def unstash (k : FloatKind) (m : Mem) (p : Pointer) : Except UB Int :=
  if k = .longDouble then Int.ofNat <$> readFlt m k p else readInt dm m .ullong p

/-- `E1 += n` on the object of type `q t *` at `p`, `n` given by `y`
(§6.5.16.2p3): the pointer `E1` holds is moved by `n` elements
(§6.5.6p8) and stored. The value is the new pointer, or for a postfix
operator the old one (§6.5.2.4p2). The order is that of `update`. -/
def pupdate (m : Mem) (q : Quals) (t : CType) (p : Pointer) (post : Bool)
    (y : Mem → Except UB Int) : Except UB (SV × Mem) := do
  let n ← y m
  let old ← readPtr dm m p
  let new ← m.ptrAdd old n (szOf dm σ.tags t)
  let m' ← pstore dm σ m (.pointer q t) p (.ptr new)
  pure (.ptr (if post then old else new), m')

/-- The value an assignment of the fragment gives, and the memory after
it; or the undefined behaviour of its evaluation (§6.5.16, §6.5.2.4,
§6.5.3.1). An expression outside the fragment has no meaning here: it
gives an error that nothing depends on. -/
def asg (m : Mem) (e : Ast.Expr) : Except UB (SV × Mem) :=
  match e, asgTy dm σ e with
  | .assign op l r, some t =>
    if op = "=" then do
      let p ← ev dm σ m l
      let v ← pval dm σ m r
      let v ← match t with
        | .int k => v.convTo dm k
        | _ => pure v
      let m' ← pstore dm σ m t p.toPtr v
      let w ← lconv dm σ m' (some (.lv t {})) p
      pure (w, m')
    else
      match t, compoundOf op, (pty dm σ r).map Cl.vt with
      | .int k, some aop, some (.int kr) => do
        let p ← ev dm σ m l
        let (x, m') ← update dm m k p.toPtr aop false kr (fun m => SV.toInt <$> numR (fun m => pval dm σ m r) m)
        pure (.int x, m')
      | .pointer q t', some aop, some (.int _) => do
        let p ← ev dm σ m l
        pupdate dm σ m q t' p.toPtr false fun m =>
          (fun x => if aop = .sub then -x else x) <$> SV.toInt <$> numR (fun m => pval dm σ m r) m
      | _, _, _ => .error .outOfBounds
  | .prefix dec l, some (.int k) => do
    let p ← ev dm σ m l
    let (x, m') ← update dm m k p.toPtr (if dec then .sub else .add) false .int (fun _ => pure 1)
    pure (.int x, m')
  | .postfix dec l, some (.int k) => do
    let p ← ev dm σ m l
    let (_, m') ← update dm m k p.toPtr (if dec then .sub else .add) true .int (fun _ => pure 1)
    -- the old value (§6.5.2.4p2), with the byte it may carry
    let old ← readSV dm m k p.toPtr
    pure (old, m')
  | .prefix dec l, some (.pointer q t) => do
    let p ← ev dm σ m l
    pupdate dm σ m q t p.toPtr false fun _ => pure (if dec then -1 else 1)
  | .postfix dec l, some (.pointer q t) => do
    let p ← ev dm σ m l
    pupdate dm σ m q t p.toPtr true fun _ => pure (if dec then -1 else 1)
  | _, _ => .error .outOfBounds

end safecc.Front.Sem
