-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Behaviour

/-!
# The source language as a transition system

The abstract machine of `safecc.C.Machine`, packaged as an `LTS`: the first
compiler pass is proved against this. A state is a machine state with its
memory; it is final when `main` has returned an integer, which is the exit
status; the trace is the memory's event list, oldest first.
-/

namespace safecc.Compiler

open safecc.C

/-- The C abstract machine for one program context. -/
def cLTS (ctx : Ctx Stmt) : LTS where
  S := Machine.State × Mem
  step := fun (s, m) => Machine.step ctx s m
  final := fun (s, _) =>
    match s with
    | .retRv v [] =>
      match v with
      | .int _ x => some x
      | _ => none
    | _ => none
  events := fun (_, m) => m.events.reverse

/-- A program's initial state: start-up, then the call of `main`. -/
def cStart (t : safecc.Target) (prog : Program) (pf : Platform) :
    Except Stop ((ctx : Ctx Stmt) × (cLTS ctx).S) := do
  let (ctx, m, mainPtr) ← startProgram t prog pf
  return ⟨ctx, (.call mainType (.ptr mainPtr) [] [], m)⟩

end safecc.Compiler
