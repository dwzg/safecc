-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide
import safecc.Front.Wide.Text
import safecc.Front.Elab.Link

/-!
# The functions on 64-bit integers that are added

`safecc/Front/Wide/Core.lean` has the functions that `Wide.lower` adds to a
program as terms of the core language. These tests check that they are
what the elaborator gives for the C text of `Wide.helpers`, on both
targets, also as the safe profile takes them. After a change of the text, run `scripts/fp-helpers.lean` with the
argument `wide`.
-/

namespace WideHelpersTests

open safecc safecc.C safecc.Front safecc.Front.Elab

deriving instance BEq for Expr
deriving instance BEq for Stmt
deriving instance BEq for Fun

/-- The functions of a C text, elaborated for the target `t`. -/
def ofText (t : Target) (src : String) (guard : Bool := false) : List FunDef :=
  match Id.run (elabFile t (fun _ => (none : Option String)) "<64-bit integers>" src guard (own := true)) with
  | .ok p => p.funs.filter (·.name != "main")
  | .error _ => []

-- the comparison is not trivial
#guard ofText .rv32 (Wide.source [("add", "")]) != Wide.Core.funs
#guard ofText .rv32 (Wide.source Wide.helpers) == Wide.Core.funs
#guard ofText .rv64 (Wide.source Wide.helpers) == Wide.Core.funs
#guard ofText .rv32 (Wide.source Wide.helpers) true == Wide.Core.funs
#guard Wide.helpers.map ("__safecc_ll_" ++ ·.1) == Wide.Core.funs.map (·.name)

-- the functions made for a program have the names that their calls have,
-- and different ones have different names
#guard (Wide.Gen.upd .llong .add .llong true .int).name = "__safecc_ll_upd_llong_add_llong_int_old"
#guard (Wide.Gen.sel [0, -1, 12]).name = "__safecc_ll_sel_0_-1_12"

end WideHelpersTests
