-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc
import Lean.Compiler.CSimpAttr
import Lean.Elab.Command

/-!
Prints the names of the `@[csimp]` theorems of safecc, one a line: each says
that a definition is equal to another, which Lean's code generator uses in its
place. The executable rests on them, but no locked theorem does, so
`scripts/check-independent.sh` has to ask for them by name.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let names := (Compiler.CSimp.ext.getState env).thmNames
  let mut out : Array String := #[]
  for (n, _) in env.constants.map₁.toList do
    if names.contains n then
      if let some i := env.getModuleIdxFor? n then
        if (env.header.moduleNames[i.toNat]!).getRoot == `safecc then out := out.push n.toString
  for s in out.qsort (· < ·) do IO.println s
