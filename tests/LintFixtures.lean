-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/-!
# Fixtures for the trust linter

Every declaration named `bad*` here **must** be reported by `trustlint`,
and `good*` must not. `scripts/check-lint-fixtures.sh` verifies this. This
module is never imported by the verified library.
-/

namespace LintFixtures

def goodDef (n : Nat) : Nat := n + 1

theorem goodTheorem : goodDef 1 = 2 := rfl

theorem goodClassical (p : Prop) : p ∨ ¬p := Classical.em p

unsafe def badUnsafe : Nat := 0

partial def badPartial (n : Nat) : Nat := if n = 0 then 0 else badPartial (n - 1)

opaque badOpaque : Nat

axiom badAxiom : 1 = 2

theorem badUsesAxiom : 1 = 2 := badAxiom

set_option linter.unusedVariables false in
theorem badSorry : 2 + 2 = 5 := by sorry

theorem badNativeDecide : 10 * 10 = 100 := by native_decide

def badImplImpl (n : Nat) : Nat := n

@[implemented_by badImplImpl]
def badImplementedBy (n : Nat) : Nat := n

@[extern "safecc_fixture_extern"]
def badExtern (n : Nat) : Nat := n

/-- The compiler-generated `GoodEnum.ctorIdx` must be exempt. -/
inductive GoodEnum where
  | a
  | b
  deriving DecidableEq, Repr

/-- A hand-written `ctorIdx` on something that is not an inductive type must
still be reported. -/
@[implemented_by badImplImpl]
def badFakeCtor.ctorIdx (n : Nat) : Nat := n

end LintFixtures
