-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/-! Shared helpers for the unit tests. -/

/-- Structural equality on `Except`, for `#guard`. -/
instance safeccTestsBEqExcept {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error e, .error e' => e == e'
    | _, _ => false
