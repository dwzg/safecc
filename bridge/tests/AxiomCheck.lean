-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge

/-!
Self-test of `#assert_std_axioms` (run by `scripts/bridge.sh`, which
expects both checks below to fail): a theorem proved with `sorry` or with
`native_decide` must be rejected.
-/

theorem uses_sorry : (1 : Nat) = 1 := by sorry
#assert_std_axioms uses_sorry

theorem uses_native_decide : (2 : Nat) = 2 := by native_decide
#assert_std_axioms uses_native_decide
