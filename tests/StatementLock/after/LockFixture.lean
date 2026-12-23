-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/-! `before/LockFixture.lean` with changes. Of the declarations under the
statement of `thm`, those marked "reported" must be, and no others. -/
namespace LockFixture

inductive Rule : Nat → Prop where
  | zero : Rule 0
  -- reported: a rule of an inductive predicate
  | step (n : Nat) : Rule n → Rule (n + 1)

-- reported: the body of a definition that is not listed
def helper (n : Nat) : Nat := n + 2

def rec' : Nat → Nat
  | 0 => 1
  -- reported: a case of a structural recursion
  | n + 1 => rec' n + 2

def same (n : Nat) : Nat := n + 3

theorem used (n : Nat) : n ≤ n := Nat.le_refl n

-- not reported: the body of a subject
def subject (n : Nat) : Nat := n + 0

-- not reported: nothing refers to it
def unrelated : Nat := 2

def Claim (n : Nat) : Prop := Rule n → helper n = helper n ∧ rec' n = rec' n ∧ same n = same n

theorem thm (n : Nat) : Claim (subject n) := by
  -- not reported: a proof
  intro _; exact ⟨rfl, rfl, rfl⟩

end LockFixture
