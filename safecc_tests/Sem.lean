-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabInt

/-!
# The surface semantics of integer expressions

`safecc.Front.Sem.val` and `ty` on expressions whose values C17 fixes,
on the LP64 data model. `elab_int` proves that the elaborator gives, for
each of them, a core expression with the same value or the same
undefined behaviour.
-/

namespace SemTests

open safecc safecc.C safecc.Front safecc.Front.Sem

def dm : DataModel := DataModel.lp64

/-- One enumeration constant, `RED = 2`, and nothing else in scope. -/
def σ0 : Denv := fun x => if x == "RED" then some (.enumC 2) else none

def c (v : Nat) (k : IntKind := .int) : Ast.Expr := .const (.int v k)
def neg (e : Ast.Expr) : Ast.Expr := .unary "-" e
def bin (op : Ast.BinOp) (a b : Ast.Expr) : Ast.Expr := .binary op a b

def tyOf (e : Ast.Expr) : Option IntKind := ty dm σ0 e
def valOf (e : Ast.Expr) : Except UB Int := val dm σ0 (Mem.empty 64) e

-- §6.3.1.8p1: `-1` converted to `unsigned int` is `UINT_MAX`
#guard tyOf (bin .lt (neg (c 1)) (c 0 .uint)) == some .int
#guard valOf (bin .lt (neg (c 1)) (c 0 .uint)) matches .ok 0
-- and to `long` it stays `-1`
#guard valOf (bin .lt (neg (c 1)) (c 0 .long)) matches .ok 1
-- §6.5.3.3p4
#guard tyOf (.unary "~" (c 0 .uint)) == some .uint
#guard valOf (.unary "~" (c 0 .uint)) matches .ok 4294967295
-- §6.5.3.3p5
#guard valOf (.unary "!" (c 5)) matches .ok 0
-- §6.5.5p5, p6: division by zero; the quotient truncated toward zero
#guard valOf (bin .div (c 1) (c 0)) matches .error .divByZero
#guard valOf (bin .rem (neg (c 7)) (c 2)) matches .ok (-1)
-- §6.5p5: a signed result that is not representable
#guard valOf (bin .add (c 2147483647) (c 1)) matches .error .signedOverflow
-- §6.5.7p3, p4: the shift count, and a result that is not representable
#guard valOf (bin .shl (c 1) (c 32)) matches .error .shiftCount
#guard valOf (bin .shl (c 1) (c 31)) matches .error .shiftOverflow
-- §6.5.13p4, §6.5.14p4: the second operand is not evaluated
#guard valOf (bin .land (c 0) (bin .div (c 1) (c 0))) matches .ok 0
#guard valOf (bin .lor (c 1) (bin .div (c 1) (c 0))) matches .ok 1
-- §6.5.15p5: the usual arithmetic conversions on the second and third operands
#guard tyOf (.cond (c 1) (c 2) (c 3 .uint)) == some .uint
#guard valOf (.cond (c 1) (c 2) (c 3 .uint)) matches .ok 2
-- §6.5.17p2: the type and value of the right operand
#guard tyOf (.comma (c 1) (c 2 .uint)) == some .uint
-- §6.4.4.3p2: an enumeration constant has type `int`; §6.3.1.1p2
#guard tyOf (bin .add (.ident "RED") (c 1 .uchar)) == some .int
#guard valOf (bin .add (.ident "RED") (c 1 .uchar)) matches .ok 3
-- outside the fragment: a constant without its type, an undeclared name
#guard tyOf (c 2147483648) == none
#guard tyOf (.ident "nope") == none

/-- The theorem applies to the expressions above: on LP64, an expression
without identifiers needs no more than the data model. -/
example (n : Nat) (e : Ast.Expr) (k : IntKind) (s : Elab.St) (ctx : Ctx Stmt) (env : C.Env)
    (hd : s.dm = dm) (hc : ctx.dm = dm) (ht : ty dm (fun _ => none) e = some k)
    {v0 v : Elab.EV} {s1 s' : Elab.St}
    (he : Elab.elabExpr n e s = .ok (v0, s1)) (hr : Elab.rval v0 s1 = .ok (v, s')) :
    v.t = .int k ∧ ∃ N, ∀ f, N ≤ f → ∀ m,
      Interp.evalRv ctx env f v.e m = coreRes k m (val dm (fun _ => none) m e) := by
  obtain ⟨h1, -, -, -, -, h6⟩ := elab_int sane_lp64 hc e n (Agrees.closed hd) ht he hr
  exact ⟨h1, h6⟩

end SemTests
