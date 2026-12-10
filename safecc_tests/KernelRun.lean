-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Difftest.Programs

/-!
# Kernel-checked executions

The interpreter is structurally recursive, so the Lean kernel can run it.
These are theorems about the behaviour of concrete C programs under the
safecc semantics, checked by the kernel alone (`decide +kernel`, no compiled
code involved) and depending only on the standard axioms.
-/

open safecc safecc.C

def exitsWith (r : Except Stop Int) (c : Int) : Bool :=
  match r with
  | .ok v => v == c
  | _ => false

def hasUB (r : Except Stop Int) (u : UB) : Bool :=
  match r with
  | .error (.ub u') => u' == u
  | _ => false

theorem gcd_exits_21 :
    exitsWith (runProgram Target.rv64 Difftest.gcd.prog 2000) 21 = true := by
  decide +kernel

theorem primes_exits_155 :
    exitsWith (runProgram Target.rv64 Difftest.primes.prog 100000) 155 = true := by
  decide +kernel

theorem signed_overflow_is_ub :
    hasUB (runProgram Target.rv64 Difftest.ubOverflow.prog 1000) .signedOverflow = true := by
  decide +kernel

theorem dangling_pointer_is_ub :
    hasUB (runProgram Target.rv64 Difftest.ubDangling.prog 1000) .deadObject = true := by
  decide +kernel

theorem duff_exits_247 :
    exitsWith (runProgram Target.rv64 Difftest.duff.prog 10000) 247 = true := by
  decide +kernel

theorem goto_loops_exits_112 :
    exitsWith (runProgram Target.rv64 Difftest.gotoLoops.prog 10000) 112 = true := by
  decide +kernel

theorem goto_back_over_declaration_is_ub :
    hasUB (runProgram Target.rv64 Difftest.ubGotoUninit.prog 1000) .uninitialized = true := by
  decide +kernel

/-- The abstract machine, too, runs in the kernel. -/
theorem machine_gcd_exits_21 :
    exitsWith (Machine.runProgram Target.rv64 Difftest.gcd.prog 5000) 21 = true := by
  decide +kernel

/-- So does the flattened program (compiler pass 1) on the flat machine. -/
theorem flat_gcd_exits_21 :
    exitsWith (Compiler.Flat.runProgram Target.rv64
      (Compiler.Flatten.trProg Difftest.gcd.prog) 5000) 21 = true := by
  decide +kernel
