-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Ptr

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
  type (§6.5.16.1p1).
- The value is stored in the object (§6.5.16.1p2), in the bytes of its
  representation (§6.2.6.1p2, §6.2.6.2).
- The value of the assignment expression is the value of the left
  operand after the assignment (§6.5.16p3): what the object then holds.

The operands have no side effects, so the order in which they are
evaluated (§6.5.16p3, §6.5p3) does not matter.
-/

namespace safecc.Front.Sem

open safecc.C

variable (dm : DataModel) (σ : PEnv)

/-- The type of an assignment of the fragment, or `none` for an
expression outside it (§6.5.16p3: the type of the left operand). -/
def asgTy : Ast.Expr → Option CType
  | .assign op l r =>
    if op ≠ "=" then none
    else match pty dm σ l, pty dm σ r with
      | some (.lv (.int k) false), some cr =>
        match cr.vt with
        | .int _ => some (.int k)
        | _ => none
      | some (.lv (.pointer q t) false), some cr =>
        if cr.vt = .pointer q t then some (.pointer q t) else none
      | _, _ => none
  | _ => none

/-- Store the value `v` of type `t` into the object at `p`: the bytes of
its representation (§6.2.6.1p2), an integer converted to `t` first
(§6.3.1.3). -/
def pstore (m : Mem) (t : CType) (p : Pointer) (v : SV) : Except UB Mem :=
  match t with
  | .int k => m.storeBytes p (Mem.encodeInt (dm.sizeOf k) (dm.convert k v.toInt)) (dm.sizeOf k)
  | .pointer .. => m.storeBytes p (Mem.encodePtr dm.sizeofPointer v.toPtr) dm.sizeofPointer
  | _ => .ok m

/-- The value an assignment of the fragment gives, and the memory after
it; or the undefined behaviour of its evaluation (§6.5.16). An
expression outside the fragment has no meaning here: it gives an error
that nothing depends on. -/
def asg (m : Mem) (e : Ast.Expr) : Except UB (SV × Mem) :=
  match e, asgTy dm σ e with
  | .assign _ l r, some t => do
    let p ← ev dm σ m l
    let v ← pval dm σ m r
    let v : SV := match t with
      | .int k => .int (dm.convert k v.toInt)
      | _ => v
    let m' ← pstore dm m t p.toPtr v
    let w ← lconv dm σ m' (some (.lv t false)) p
    pure (w, m')
  | _, _ => .error .outOfBounds

end safecc.Front.Sem
