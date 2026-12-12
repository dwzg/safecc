-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean

/-!
# The bridge's trust check

`#assert_std_axioms c` fails unless the constant `c` depends on no axiom
but Lean's standard three: `propext`, `Classical.choice` and `Quot.sound`.
The bridge runs it on every theorem it states, so no `sorry`, no
`native_decide` (`Lean.ofReduceBool`) and no axiom of the generated model
can stand under a bridge theorem.
-/

namespace SailBridge

open Lean Elab Command

/-- The axioms a bridge theorem may use. -/
def stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Fail unless the constant depends only on the standard axioms. -/
elab "#assert_std_axioms " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axs ← liftCoreM <| collectAxioms n
  let bad := axs.filter (fun a => !stdAxioms.contains a)
  unless bad.isEmpty do
    throwError "{n} depends on axioms outside the standard three: {bad.toList}"

end SailBridge
