-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Interp

/-!
# Reading a state after writes

Symbolic evaluation leaves states such as `(σ.write .mip v).setX 5 w`,
and later reads of them. The simplification procedures here reduce a read
of such a state to a read of `σ`:
- `reduceReadWrite`: `(σ.write r v).read r'` is `v` or `σ.read r'`;
- `reduceReadSetX`: writing an integer register does not change another
  register;
- `reduceReadMemWrite`, `reduceGetXWrite`, `reduceMemWrite`: writing a
  register other than an integer register changes neither the memory nor
  the integer registers.

All but `reduceReadSetX` are definitional steps; `reduceReadSetX` proves
its step with `read_setX`. The lemmas `readMem_setX`, `getX_setX` and
`mem_setX` cover the integer register writes.
-/

namespace SailBridge

open LeanRV64D

/-- Whether a constructor name of `Register` is one of the integer
registers `x1` to `x31`. -/
def isXName (n : Lean.Name) : Bool :=
  let s := n.getString!
  s.length > 1 && s.startsWith "x" && (s.drop 1).all Char.isDigit

open Lean Meta in
/-- `(σ.write r v).read r'` for constructors `r` and `r'`: `v` if they are the
same register, `σ.read r'` if not, by definition. -/
dsimproc_decl reduceReadWrite (SState.read (SState.write _ _ _) _) := fun e => do
  unless e.isAppOfArity ``SState.read 2 do return .continue
  let w := e.appFn!.appArg!
  let r' := e.appArg!
  unless w.isAppOfArity ``SState.write 3 do return .continue
  let σ := w.appFn!.appFn!.appArg!
  let r := w.appFn!.appArg!
  let v := w.appArg!
  let some n ← (pure r.constName?) | return .continue
  let some n' ← (pure r'.constName?) | return .continue
  unless n.getPrefix == ``Register && n'.getPrefix == ``Register do return .continue
  if n == n' then return .done v
  return .done (mkApp2 (mkConst ``SState.read) σ r')

/-- Writing an integer register does not change a register `r` that is
read from `SState.regs`. -/
theorem read_setX (σ : SState) (i : Nat) (v : BitVec 64) (r : Register)
    (hr : ∀ σ' : SState, σ'.read r = σ'.regs r) : (σ.setX i v).read r = σ.read r := by
  rw [hr, hr]; unfold SState.setX; split <;> rfl

open Lean Meta Simp in
/-- `(σ.setX i v).read r` is `σ.read r` when `r` is a constructor other
than an integer register. -/
simproc_decl reduceReadSetX (SState.read (SState.setX _ _ _) _) := fun e => do
  unless e.isAppOfArity ``SState.read 2 do return .continue
  let w := e.appFn!.appArg!
  let r := e.appArg!
  unless w.isAppOfArity ``SState.setX 3 do return .continue
  let some n ← (pure r.constName?) | return .continue
  unless n.getPrefix == ``Register do return .continue
  if isXName n then return .continue
  let σ := w.appFn!.appFn!.appArg!
  let i := w.appFn!.appArg!
  let v := w.appArg!
  let some hr ← withLocalDeclD `σ' (mkConst ``SState) fun s => do
      let lhs := mkApp2 (mkConst ``SState.read) s r
      let ty ← mkEq lhs (mkApp2 (mkConst ``SState.regs) s r)
      let pf ← mkEqRefl lhs
      unless ← withDefault (isDefEq (← inferType pf) ty) do return none
      return some (← mkLambdaFVars #[s] (← mkExpectedTypeHint pf ty))
    | return .continue
  return .done { expr := mkApp2 (mkConst ``SState.read) σ r,
                 proof? := mkApp5 (mkConst ``read_setX) σ i v r hr }

open Lean Meta in
/-- If `w` is `SState.write σ r v` for a constructor `r` other than an
integer register, return `σ`. -/
def nonXWrite? (w : Expr) : MetaM (Option Expr) := do
  unless w.isAppOfArity ``SState.write 3 do return none
  let some n ← (pure w.appFn!.appArg!.constName?) | return none
  unless n.getPrefix == ``Register do return none
  if isXName n then return none
  return some w.appFn!.appFn!.appArg!

open Lean Meta Simp in
/-- Writing a register other than an integer register leaves the memory
alone, by definition. -/
dsimproc_decl reduceReadMemWrite (SState.readMem (SState.write _ _ _) _ _) := fun e => do
  unless e.isAppOfArity ``SState.readMem 3 do return .continue
  let some σ ← nonXWrite? e.appFn!.appFn!.appArg! | return .continue
  return .done (mkApp3 (mkConst ``SState.readMem) σ e.appFn!.appArg! e.appArg!)

open Lean Meta Simp in
/-- Writing a register other than an integer register leaves the integer
registers alone, by definition. -/
dsimproc_decl reduceGetXWrite (SState.getX (SState.write _ _ _) _) := fun e => do
  unless e.isAppOfArity ``SState.getX 2 do return .continue
  let some σ ← nonXWrite? e.appFn!.appArg! | return .continue
  return .done (mkApp2 (mkConst ``SState.getX) σ e.appArg!)

open Lean Meta Simp in
/-- `reduceReadMemWrite` for the memory itself. -/
dsimproc_decl reduceMemWrite (SState.mem (SState.write _ _ _)) := fun e => do
  unless e.isAppOfArity ``SState.mem 1 do return .continue
  let some σ ← nonXWrite? e.appArg! | return .continue
  return .done (mkApp (mkConst ``SState.mem) σ)

theorem readMem_setX (σ : SState) (i : Nat) (v : BitVec 64) (a n : Nat) :
    (σ.setX i v).readMem a n = σ.readMem a n := by
  unfold SState.setX; split <;> rfl

theorem getX_setX (σ : SState) (j : Nat) (v : BitVec 64) (i : Nat) :
    (σ.setX j v).getX i = if i = 0 then 0 else if i = j then v else σ.getX i := by
  unfold SState.setX SState.getX
  by_cases hj : j = 0 <;> by_cases hi : i = 0 <;> by_cases hij : i = j <;> simp_all

theorem mem_setX (σ : SState) (j : Nat) (v : BitVec 64) : (σ.setX j v).mem = σ.mem := by
  unfold SState.setX; split <;> rfl

/-- The value of `n` bytes is below `256 ^ n`. -/
theorem memValue_lt (m : Nat → BitVec 8) (a n : Nat) : SState.memValue m a n < 256 ^ n := by
  induction n generalizing a with
  | zero => simp [SState.memValue]
  | succ n ih =>
    simp only [SState.memValue, Nat.pow_succ]
    have := (m a).isLt; have := ih (a + 1)
    omega

end SailBridge
