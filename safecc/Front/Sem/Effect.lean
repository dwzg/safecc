-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Assign

/-!
# The surface semantics of integer expressions with side effects

The fourth fragment of the surface semantics, which contains the first
two (`safecc.Front.Sem.Int`, `safecc.Front.Sem.Assign`): the integer
expressions of the first, whose operands may now be assignments,
compound assignments and increments and decrements of objects of integer
type named by identifiers (§6.5.16, §6.5.2.4, §6.5.3.1), the right
operand of an assignment one of them too.

With side effects in operands, the order of evaluation and its
sequencing matter.
- The operands of an operator are evaluated from left to right. The
  standard leaves the order unspecified (§6.5p3); this is the order the
  core semantics and the compiler use (`03-semantics.md`, decision 3).
- What the standard leaves undefined, it is here: "if a side effect on a
  scalar object is unsequenced relative to either a different side
  effect on the same scalar object or a value computation using the
  value of the same scalar object, the behavior is undefined" (§6.5p2).
  The evaluation records the objects it reads and modifies (`Foot`); two
  operands whose evaluations are unsequenced (§6.5p3) must not modify an
  object that the other reads or modifies (`Foot.clash`).
- The sequence points of `&&`, `||`, `?:` and `,` (§6.5.13p4,
  §6.5.14p4, §6.5.15p4, §6.5.17p2) order the side effects of their first
  operand before what follows. An assignment's update of its object is
  sequenced after the value computations of its operands (§6.5.16p3),
  so it conflicts only with a modification in its right operand that no
  sequence point orders before that operand's value (`Foot.pend`):
  `x = x++` is undefined, `x = (x = 1, 2)` is not.

The approach of recording, during evaluation, the objects modified since
the last sequence point follows Norrish's semantics of C in HOL and
Krebbers' semantics of sequence points (see `docs/provenance.md`).
-/

namespace safecc.Front.Sem

open safecc.C

/-- How the evaluation of an expression of the fragment fails: with an
undefined behaviour of the core semantics, or with unsequenced accesses
to an object (§6.5p2); as the objects of a function do not fit in the memory
(`room`, a limit of the implementation, §5.2.4.1); or because an object of the
implementation, where it keeps a value or an address during the evaluation, no
longer holds it (`clobbered`). The last is no undefined behaviour of the program,
which cannot designate such an object, but would be a mistake in the semantics
or in the implementation. That it never occurs is not proved. It needs an invariant of the whole
semantics: no pointer in the memory, in an environment or in the value of an expression has the provenance of
an object of the implementation (`Ast.keepUnit`), as no expression of the source takes the address of one, and the
address space may give it an address that the program computes only from an integer, which has no provenance. -/
inductive Err where
  | ub (u : UB)
  | unseq
  | room
  | clobbered

/-- The objects an evaluation reads, the objects it modifies, and those
of its modifications that no sequence point inside it orders before its
value computation. An object of the fragment is a whole object of
integer type; distinct identifiers of the environment denote distinct
objects or the same one at the same address. -/
structure Foot where
  rd : List Pointer := []
  wr : List Pointer := []
  pend : List Pointer := []

/-- The accesses of two unsequenced evaluations together. -/
def Foot.union (a b : Foot) : Foot := ⟨a.rd ++ b.rd, a.wr ++ b.wr, a.pend ++ b.pend⟩

/-- The accesses of an evaluation, a sequence point, then another: the
modifications of the first are no longer pending. -/
def Foot.seq (a b : Foot) : Foot := ⟨a.rd ++ b.rd, a.wr ++ b.wr, b.pend⟩

/-- The accesses of an evaluation followed by a sequence point. -/
def Foot.settle (a : Foot) : Foot := ⟨a.rd, a.wr, []⟩

/-- Whether two unsequenced evaluations conflict (§6.5p2): one modifies
an object the other reads or modifies. -/
def Foot.clash (a b : Foot) : Bool :=
  a.wr.any (fun p => b.rd.contains p || b.wr.contains p) || b.wr.any (fun p => a.rd.contains p)

variable (dm : DataModel) (σ : Denv)

/-- An undefined behaviour of the core semantics, as a failure here. -/
def lift {α : Type} (x : Except UB α) : Except Err α := x.mapError .ub

/-- The type of an expression of the fragment, as `ty` and `tyA` give
it, with operands of the fragment. -/
def tyE : Ast.Expr → Option IntKind
  | .const (.int v k) => if dm.inRange k v then some k else none
  | .const (.char v k) => if dm.inRange k v then some k else none
  | .ident x =>
    if reserved x then none
    else match σ x with
      | some (.obj k _) => some k
      | some (.enumC v) => if dm.inRange .int v then some .int else none
      | none => none
  | .paren e => tyE e
  | .unary op e =>
    match tyE e with
    | some k =>
      if op = "+" ∨ op = "-" ∨ op = "~" then some (dm.promote k)
      else if op = "!" then some .int
      else none
    | none => none
  | .binary op a b =>
    match tyE a, tyE b with
    | some ka, some kb =>
      match op with
      | .shl | .shr => some (dm.promote ka)
      | .mul | .div | .rem | .add | .sub | .band | .bxor | .bor => some (dm.commonKind ka kb)
      | .lt | .gt | .le | .ge | .eq | .ne | .land | .lor => some .int
    | _, _ => none
  | .cond c a b =>
    match tyE c, tyE a, tyE b with
    | some _, some ka, some kb => some (dm.commonKind ka kb)
    | _, _, _ => none
  | .comma a b =>
    match tyE a, tyE b with
    | some _, some kb => some kb
    | _, _ => none
  | .assign op l r =>
    match target σ l, tyE r with
    | some (k, _), some _ => if op = "=" ∨ (compoundOf op).isSome then some k else none
    | _, _ => none
  | .prefix _ l | .postfix _ l =>
    match target σ l with
    | some (k, _) => some k
    | none => none
  | _ => none

/-- `E1 op E2` on values `x` and `y` of the types `ka` and `kb` of the
operands, converted as the operator says (§6.3.1.8, or for a shift the
promotions, §6.5.7p3). -/
def arithE (aop : DataModel.ArithOp) (ka kb : IntKind) (x y : Int) : Except UB Int :=
  if aop.isShift then
    dm.arith aop (dm.promote ka) (dm.convert (dm.promote ka) x) (dm.convert (dm.promote kb) y)
  else
    let k := dm.commonKind ka kb
    dm.arith aop k (dm.convert k x) (dm.convert k y)

/-- The value of an expression of the fragment in memory `m`, the
memory after its side effects, and its accesses (`Foot`); or how its
evaluation fails.
- The value computations are those of `val` (§6.5.3.3, §6.5.5 to
  §6.5.15, §6.5.17) and the side effects those of `exec` (§6.5.16.1p2,
  §6.5.16.2p3, §6.5.2.4p2, §6.5.3.1p2), on the memory the evaluation
  of the operands before has left.
- The operands of `* / % + - << >> < > <= >= == != & ^ |` are
  unsequenced (§6.5p3): their evaluations must not clash (§6.5p2).
- The evaluation of the right operand of an assignment must not leave a
  modification of the object pending (§6.5.16p3); that of a compound
  assignment must not modify it at all, which the value computation of
  the left operand reads (§6.5.16.2p3). The object is read after the
  right operand, as in the fragments with calls (`qupd`).
- `&&`, `||`, `?:` and `,` have a sequence point after their first
  operand (§6.5.13p4, §6.5.14p4, §6.5.15p4, §6.5.17p2). -/
def run (m : Mem) : Ast.Expr → Except Err (Int × Mem × Foot)
  | .const (.int v _) => pure (v, m, {})
  | .const (.char v _) => pure (v, m, {})
  | .ident x =>
    match σ x with
    | some (.obj k p) => do
      let v ← lift (readInt dm m k p)
      pure (v, m, { rd := [p] })
    | some (.enumC v) => pure (v, m, {})
    | none => pure (0, m, {})
  | .paren e => run m e
  | .unary op e => do
    let (x, m1, fe) ← run m e
    let k := dm.promote ((tyE dm σ e).getD .int)
    let v ← lift (if op = "-" then dm.neg k (dm.convert k x)
      else if op = "~" then pure (dm.bnot k (dm.convert k x))
      else if op = "!" then pure (bit (x == 0))
      else pure (dm.convert k x))
    pure (v, m1, fe)
  | .binary op a b => do
    let ka := (tyE dm σ a).getD .int
    let kb := (tyE dm σ b).getD .int
    let k := dm.commonKind ka kb
    let (x, m1, fa) ← run m a
    match op with
    | .land =>
      if x == 0 then pure (0, m1, fa.settle) else do
        let (y, m2, fb) ← run m1 b
        pure (bit (y != 0), m2, fa.seq fb)
    | .lor =>
      if x == 0 then do
        let (y, m2, fb) ← run m1 b
        pure (bit (y != 0), m2, fa.seq fb)
      else pure (1, m1, fa.settle)
    | op => do
      let (y, m2, fb) ← run m1 b
      if fa.clash fb then throw .unseq
      let v ← lift (match arithOf op, cmpOf op with
        | some aop, _ => arithE dm aop ka kb x y
        | none, some cop => pure (DataModel.cmp cop (dm.convert k x) (dm.convert k y))
        | none, none => pure 0)
      pure (v, m2, fa.union fb)
  | .cond c a b => do
    let k := dm.commonKind ((tyE dm σ a).getD .int) ((tyE dm σ b).getD .int)
    let (x, m1, fc) ← run m c
    if x != 0 then do
      let (y, m2, fa) ← run m1 a
      pure (dm.convert k y, m2, fc.seq fa)
    else do
      let (y, m2, fb) ← run m1 b
      pure (dm.convert k y, m2, fc.seq fb)
  | .comma a b => do
    let (_, m1, fa) ← run m a
    let (y, m2, fb) ← run m1 b
    pure (y, m2, fa.seq fb)
  | .assign op l r =>
    match target σ l with
    | some (k, p) =>
      if op = "=" then do
        let (y, m1, fr) ← run m r
        if fr.pend.contains p then throw .unseq
        let m' ← lift (writeInt dm m1 k p (dm.convert k y))
        let z ← lift (readInt dm m' k p)
        pure (z, m', ⟨fr.rd, p :: fr.wr, p :: fr.pend⟩)
      else
        match compoundOf op with
        | some aop => do
          let (y, m1, fr) ← run m r
          if fr.wr.contains p then throw .unseq
          let old ← lift (readInt dm m1 k p)
          let res ← lift (arithE dm aop k ((tyE dm σ r).getD .int) old y)
          let new := dm.convert k res
          let m' ← lift (writeInt dm m1 k p new)
          pure (new, m', ⟨p :: fr.rd, p :: fr.wr, p :: fr.pend⟩)
        | none => pure (0, m, {})
    | none => pure (0, m, {})
  | .prefix dec l =>
    match target σ l with
    | some (k, p) => do
      let old ← lift (readInt dm m k p)
      let res ← lift (arithE dm (if dec then .sub else .add) k .int old 1)
      let new := dm.convert k res
      let m' ← lift (writeInt dm m k p new)
      pure (new, m', ⟨[p], [p], [p]⟩)
    | none => pure (0, m, {})
  | .postfix dec l =>
    match target σ l with
    | some (k, p) => do
      let old ← lift (readInt dm m k p)
      let res ← lift (arithE dm (if dec then .sub else .add) k .int old 1)
      let new := dm.convert k res
      let m' ← lift (writeInt dm m k p new)
      pure (old, m', ⟨[p], [p], [p]⟩)
    | none => pure (0, m, {})
  | _ => pure (0, m, {})

end safecc.Front.Sem
