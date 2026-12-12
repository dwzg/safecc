-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Interp
import safecc.Rv.Exec

/-!
# The integer registers of the Sail model

`rX_bits` and `wX_bits` are how the model's instructions read and write
the integer registers `x0`–`x31`. On a bridge state they read and write
`SState.getX` and `SState.setX`, so `x0` reads as zero and ignores writes,
as in `safecc.Rv.State`. `RegsAgree` relates the integer registers of a
safecc state to those of a Sail state.
-/

namespace SailBridge

open Sail Sail.ArchSem LeanRV64D LeanRV64D.Functions

theorem run_rX_bits (i : BitVec 5) (σ : SState) :
    run (rX_bits (.Regidx i)) σ = .ok (σ.getX i.toNat, σ) := by
  obtain ⟨⟨n, hn⟩⟩ := i
  match n, hn with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | 16, _ => rfl
  | 17, _ => rfl
  | 18, _ => rfl
  | 19, _ => rfl
  | 20, _ => rfl
  | 21, _ => rfl
  | 22, _ => rfl
  | 23, _ => rfl
  | 24, _ => rfl
  | 25, _ => rfl
  | 26, _ => rfl
  | 27, _ => rfl
  | 28, _ => rfl
  | 29, _ => rfl
  | 30, _ => rfl
  | 31, _ => rfl
  | n + 32, h => exact absurd h (by omega)

theorem run_wX_bits (i : BitVec 5) (v : BitVec 64) (σ : SState) :
    run (wX_bits (.Regidx i) v) σ = .ok ((), σ.setX i.toNat v) := by
  obtain ⟨⟨n, hn⟩⟩ := i
  match n, hn with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | 16, _ => rfl
  | 17, _ => rfl
  | 18, _ => rfl
  | 19, _ => rfl
  | 20, _ => rfl
  | 21, _ => rfl
  | 22, _ => rfl
  | 23, _ => rfl
  | 24, _ => rfl
  | 25, _ => rfl
  | 26, _ => rfl
  | 27, _ => rfl
  | 28, _ => rfl
  | 29, _ => rfl
  | 30, _ => rfl
  | 31, _ => rfl
  | n + 32, h => exact absurd h (by omega)

/-- The integer registers of a safecc state (at `XLEN` 64) are those of a
Sail state. -/
def RegsAgree (s : safecc.Rv.State) (σ : SState) : Prop :=
  ∀ i : safecc.Rv.Reg, (σ.getX i.val).toNat = s.get i

/-- Writing the same value to the same register keeps the registers in
agreement. -/
theorem RegsAgree.set {s : safecc.Rv.State} {σ : SState} (h : RegsAgree s σ)
    (rd : safecc.Rv.Reg) (v : BitVec 64) :
    RegsAgree (s.set rd v.toNat) (σ.setX rd.val v) := by
  intro i
  have hi := h i
  simp only [safecc.Rv.State.set, safecc.Rv.State.get, SState.setX, SState.getX] at hi ⊢
  by_cases h0 : rd = 0
  · simp only [h0, ite_true]
    exact hi
  · have : rd.val ≠ 0 := fun e => h0 (Fin.ext e)
    simp only [h0, this, ite_false]
    by_cases hi0 : i = 0
    · simp [hi0]
    · have : i.val ≠ 0 := fun e => hi0 (Fin.ext e)
      simp only [hi0, this, ite_false] at hi ⊢
      by_cases he : i = rd
      · simp [he]
      · have : i.val ≠ rd.val := fun e => he (Fin.ext e)
        simp only [he, this, ite_false]
        exact hi

end SailBridge
