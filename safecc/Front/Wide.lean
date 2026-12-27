-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Checked

/-!
# 64-bit integers on a target with 32-bit registers

The compiler keeps an integer in one register, so on RV32 it refuses a
program that computes with `long long` (`Select.supported`). `lower`
rewrites a core program into one without such integers, which the
compiler takes:

* **The type.** An integer type wider than a register becomes the
  structure `struct __safecc_ll { unsigned lo, hi; }` with the alignment
  of the integer type. On a little-endian target the structure has the
  representation of the integer (§6.2.6.1), so objects in memory,
  initializers, unions and accesses through pointers to character types
  are unchanged.
* **The operations** become calls of functions on that structure
  (`safecc.Front.Wide.Core`), written in C (`helpers`): arithmetic
  (§6.5.5, §6.5.6), shifts (§6.5.7), comparisons (§6.5.8, §6.5.9), bitwise
  operators (§6.5.10–§6.5.12), the unary operators (§6.5.3.3) and the
  conversions from and to other scalar types (§6.3.1.2, §6.3.1.3,
  §6.3.2.3). Only the functions a program uses are added to it.
* **Compound assignment** to or with such an integer (§6.5.16.2) is a
  simple assignment where the left operand is a variable or a member of
  one and the operator has a function that takes its operands the other
  way round, and otherwise the call of a function that gets the address of
  the object and the right operand: in the order of the core semantics.
* **`switch`** on such an integer (§6.8.4.2) becomes a `switch` on the
  number of the `case` label whose constant the value equals.

The order of evaluation is that of the core program: a call evaluates its
arguments from left to right, as an operator does its operands.

Where the core program has undefined behaviour (signed overflow, division
by zero, a shift by too much), the lowered program has some behaviour,
not necessarily undefined: the interpreter reports such behaviour on the
core program, not on the lowered one. The compiler with run-time checks
has a lowering of its own (`safecc.Front.Wide.Checked`), until the check of
the safe profile runs before the lowering; `lowered` with checks is proved
to end the program where the core program ends (`lowered_behaves`).

An access to a volatile object of such a type is two accesses of words,
the low one first (§6.7.3p7, implementation-defined).
-/

namespace safecc.Front.Wide

open safecc.C

/-- The program without integers wider than a register, for the target
`t` with registers of 32 bits (`lowered`). With `checked`, an arithmetic
operator on wide integers that the standard leaves undefined on its
operands has undefined behaviour of a kind the checked semantics ends the
program for (`Checked.lower`). -/
def lower (t : Target) (prog : Program) (checked : Bool := false) : Except String Program := do
  if prog.funs.any (reserved ·.name) || prog.globals.any (reserved ·.name) ||
      prog.composites.any (reserved ·.tag) then
    throw s!"an identifier that starts with {tag} is reserved for 64-bit integers on this target"
  if narrowProg t.dataModel prog then return prog
  if checked then return ← Checked.lower t prog
  let low := lowered t.dataModel false prog
  -- the names of the functions made for the program are made from what
  -- they do (`Gen.name`), and no other function or object has such a name
  let names := (inFront t.dataModel false prog).map (·.name)
  if !decide (low.funs.map (·.name)).Nodup || prog.globals.any (fun g => names.contains g.name) then
    throw "internal error: two functions or objects have one name"
  return low

end safecc.Front.Wide

namespace safecc.Front

/-- The core program as the compiler takes it for the target `t`: on a
target with registers of 32 bits, without wider integers (`Wide.lower`).
`checked` is for the compiler with run-time checks
(`safecc.Compiler.compileChecked`). -/
def forTarget (t : Target) (prog : safecc.C.Program) (checked : Bool := false) :
    Except String safecc.C.Program :=
  if t.xlen < 64 then Wide.lower t prog checked else .ok prog

/-- **What the compiler takes is the core program** on a target with
registers of 64 bits, and on one with registers of 32 bits for a program
without wider integers (`Wide.narrowProg`). -/
theorem forTarget_eq {t : Target} {p p' : safecc.C.Program} {checked : Bool}
    (hw : t.xlen < 64 → Wide.narrowProg t.dataModel p = true) (h : forTarget t p checked = .ok p') :
    p' = p := by
  unfold forTarget at h
  split at h
  · rename_i hx
    unfold Wide.lower at h
    simp only [hw hx, ite_true, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · cases h; rfl
  · cases h; rfl

end safecc.Front
