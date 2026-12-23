-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Int

/-!
# The surface semantics of assignments

The second fragment of the surface semantics: an assignment to an object
of integer type (§6.5.16), whose right operand is an expression of the
first fragment (`safecc.Front.Sem.Int`), and the increment and decrement
operators on such an object (§6.5.2.4, §6.5.3.1). These are the
expressions whose one side effect is the update of the object they
name, and whose value is computed from it: the side effect and the
value computations of the operands are ordered (§6.5.16p3), so there is
nothing unsequenced (§6.5p2).
-/

namespace safecc.Front.Sem

open safecc.C

variable (dm : DataModel) (σ : Denv)

/-- The arithmetic operator of a compound assignment (§6.5.16.2). -/
def compoundOf : String → Option DataModel.ArithOp
  | "*=" => some .mul | "/=" => some .div | "%=" => some .rem | "+=" => some .add
  | "-=" => some .sub | "<<=" => some .shl | ">>=" => some .shr | "&=" => some .band
  | "^=" => some .bxor | "|=" => some .bor
  | _ => none

/-- The object an expression of the fragment updates, with its type: an
identifier of an object of integer type (§6.5.1p2), which is a
modifiable lvalue where the elaborator accepts it (§6.3.2.1p1). -/
def target (e : Ast.Expr) : Option (IntKind × Pointer) :=
  match e with
  | .ident x => if reserved x then none else
    match σ x with
    | some (.obj k p) => some (k, p)
    | _ => none
  | _ => none

/-- The type of an expression of the fragment: the type of the object it
updates (§6.5.16p3, §6.5.2.4p2, §6.5.3.1p2), or `none` for an expression
outside it. -/
def tyA : Ast.Expr → Option IntKind
  | .assign op l r =>
    match target σ l, ty dm σ r with
    | some (k, _), some _ => if op = "=" ∨ (compoundOf op).isSome then some k else none
    | _, _ => none
  | .prefix _ l | .postfix _ l =>
    match target σ l with
    | some (k, _) => some k
    | none => none
  | _ => none

/-- Write the value `x` of the integer type `k` into the object at `p`:
its bytes (§6.2.6.2), as the core semantics stores them. -/
def writeInt (m : Mem) (k : IntKind) (p : Pointer) (x : Int) : Except UB Mem :=
  m.storeBytes p (Mem.encodeInt (dm.sizeOf k) x) (dm.sizeOf k)

/-- `E1 op= E2` on the object of type `k` at `p`, where `E2` has type
`kr` and the value `y` (§6.5.16.2p3): the old value and `E2` converted
as for `E1 op E2` (§6.3.1.8, or for a shift the promotions, §6.5.7p3),
the result converted to `k` (§6.5.16.1p2) and stored. The value is the
new one, or for a postfix operator the old one (§6.5.2.4p2). The object
is read after `E2` is evaluated, as in the fragments with calls (`qupd`). -/
def update (m : Mem) (k : IntKind) (p : Pointer) (aop : DataModel.ArithOp) (post : Bool)
    (kr : IntKind) (y : Mem → Except UB Int) : Except UB (Int × Mem) := do
  let v ← y m
  let old ← readInt dm m k p
  let res ← if aop.isShift then
      dm.arith aop (dm.promote k) (dm.convert (dm.promote k) old) (dm.convert (dm.promote kr) v)
    else
      let ck := dm.commonKind k kr
      dm.arith aop ck (dm.convert ck old) (dm.convert ck v)
  let new := dm.convert k res
  let m' ← writeInt dm m k p new
  return (if post then old else new, m')

/-- The value of an expression of the fragment in memory `m`, and the
memory after its side effect, or the undefined behaviour of its
evaluation.
- `E1 = E2`: the value of `E2` converted to the type of `E1` is stored
  in the object (§6.5.16.1p2); the value of the expression is that of
  `E1` after the assignment (§6.5.16p3).
- `E1 op= E2`: as `update` (§6.5.16.2p3).
- `++E` and `--E` are `E += 1` and `E -= 1` (§6.5.3.1p2); `E++` and
  `E--` have the old value (§6.5.2.4p2). -/
def exec (m : Mem) : Ast.Expr → Except UB (Int × Mem)
  | .assign op l r =>
    match target σ l with
    | some (k, p) =>
      if op = "=" then do
        let y ← val dm σ m r
        let m' ← writeInt dm m k p (dm.convert k y)
        let z ← readInt dm m' k p
        return (z, m')
      else
        match compoundOf op with
        | some aop => update dm m k p aop false ((ty dm σ r).getD .int) (fun m => val dm σ m r)
        | none => .ok (0, m)
    | none => .ok (0, m)
  | .prefix dec l =>
    match target σ l with
    | some (k, p) => update dm m k p (if dec then .sub else .add) false .int (fun _ => pure 1)
    | none => .ok (0, m)
  | .postfix dec l =>
    match target σ l with
    | some (k, p) => update dm m k p (if dec then .sub else .add) true .int (fun _ => pure 1)
    | none => .ok (0, m)
  | _ => .ok (0, m)


end safecc.Front.Sem
