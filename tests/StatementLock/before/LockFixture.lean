-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/-! Self-test of the lock of the definitions under the statements
(`scripts/check-statements-fixtures.sh`): `after/LockFixture.lean` is this
module with the changes that its comments name. `thm`, the only entry of the list,
has the same statement in both. -/
namespace LockFixture

inductive Rule : Nat → Prop where
  | zero : Rule 0
  | step (n : Nat) : Rule n → Rule (n + 2)

def helper (n : Nat) : Nat := n + 1

def rec' : Nat → Nat
  | 0 => 1
  | n + 1 => rec' n + 1

def same (n : Nat) : Nat := n + 3

theorem used (n : Nat) : n ≤ n := Nat.le_refl n

def subject (n : Nat) : Nat := n

def unrelated : Nat := 1

def Claim (n : Nat) : Prop := Rule n → helper n = helper n ∧ rec' n = rec' n ∧ same n = same n

theorem thm (n : Nat) : Claim (subject n) := fun _ => ⟨rfl, rfl, rfl⟩

end LockFixture
