-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Allocate

/-!
# Pass 4c: results written where they go

From the selection language to itself, between passes 4b and 5. The passes
before compute the value of an assignment in a temporary `t` and copy it to
the temporary `x` of the variable. Pass 5 could give both the same location,
but `t` serves many expressions of the function, and so it is live at the
same time as many variables.

Where every path to a copy `x := t` comes from an operation that writes `t`,
by jumps only (pass 4b leaves some), and `t` is not needed after the copy, this pass lets those operations write
`x`, and leaves the copy out (`jump 0`). The graph keeps its shape, and the
target takes one step for each step of the source.

The copies are chosen by a walk over the nodes (`choose`), whose result is
checked (`check`) with sets of live temporaries that are checked too, as in
pass 5. A function that fails the check stays as it is.
-/

namespace safecc.Compiler.Coalesce

open Flat (Temp)
open Sel (Op Instr Graph)
open Allocate (TSet)

/-- The operation with its result in `x`, if it has one. -/
def into (x : Temp) : Op → Op
  | .li _ n => .li x n
  | .mv _ a => .mv x a
  | .alu o _ a b => .alu o x a b
  | .alui o _ a imm => .alui o x a imm
  | .ext _ a s w => .ext x a s w
  | .la _ y => .la x y
  | .lfun _ f => .lfun x f
  | .toInt _ a b => .toInt x a b
  | .toPtr _ a => .toPtr x a
  | .load _ t a off => .load x t a off
  | .vload _ t a => .vload x t a
  | .call _ fty f args => .call x fty f args
  | o => o

/-- The copies left out: at the node of a copy `x := t`, and at the jumps that
lead only to it, the pair `(t, x)`. -/
abbrev Copies := Array (Option (Temp × Temp))

/-- The pair at a node. -/
def at_ (C : Copies) (n : Nat) : Option (Temp × Temp) := (C[n]?).join

/-- Whether node `n` may have the pair `(t, x)`: it is a jump or that copy,
`x` is not needed before it, nor `t` after the copy. -/
def copyOk (code : Array Instr) (live : Array TSet) (n : Nat) (t x : Temp) : Bool :=
  match code[n]? with
  | some (.op (.mv x' t') s) =>
    x' == x && t' == t && t != x && !(live.getD n 0).mem x && !(live.getD s 0).mem t
  | some (.jump ..) => !(live.getD n 0).mem x
  | _ => false

/-- Whether an instruction writes `t`. -/
def writes (t : Temp) : Instr → Bool
  | .op o _ => o.dest == some t
  | _ => false

/-- The jumps that lead to the nodes `work`, and with them to a copy
`x := t`, before the ones in `acc`; `none` if some path to the copy does not
come from an operation that writes `t`, or passes one with a pair already. At
most `fuel` nodes are taken. -/
def region (g : Graph) (live : Array TSet) (ps : Array (List Nat)) (C : Copies) (t x : Temp) :
    Nat → List Nat → List Nat → Option (List Nat)
  | _, [], acc => some acc
  | 0, _, _ => none
  | fuel + 1, p :: work, acc =>
    if (at_ C p).isSome then none
    else
      match g.code[p]? with
      | some (.jump k s) =>
        if acc.contains p then region g live ps C t x fuel work acc
        else if p != g.entry && copyOk g.code live p t x then
          region g live ps C t x fuel (ps.getD p [] ++ work) (p :: acc)
        else none
      | some i => if writes t i then region g live ps C t x fuel work acc else none
      | none => none

/-- The copies to leave out: each that is possible, unless it comes next to
one chosen already. -/
def choose (g : Graph) (live : Array TSet) (ps : Array (List Nat)) : Copies :=
  (List.range g.code.size).foldl (init := Array.replicate g.code.size none) fun (C : Copies) (n : Nat) =>
    match g.code[n]? with
    | some (.op (.mv x t) s) =>
      if n != g.entry && copyOk g.code live n t x && (at_ C s).isNone then
        match region g live ps C t x 32 (ps.getD n []) [n] with
        | some ns => ns.foldl (fun C n => C.setIfInBounds n (some (t, x))) C
        | none => C
      else C
    | _ => C

/-- The check of the pairs: the entry has none, each node may have the one it
has, a jump goes to a node with the same, and what else comes before a node
with one writes its source and has none. -/
def check (g : Graph) (live : Array TSet) (C : Copies) : Bool :=
  Allocate.liveOk g.code live && (at_ C g.entry).isNone &&
    (List.range g.code.size).all fun n =>
      match g.code[n]? with
      | none => true
      | some i =>
        match at_ C n, i with
        | some c, .jump _ s => at_ C s == some c && copyOk g.code live n c.1 c.2
        | some c, _ => copyOk g.code live n c.1 c.2 && (Allocate.Instr.succs i).all fun s => (at_ C s).isNone
        | none, i => (Allocate.Instr.succs i).all fun s =>
            match at_ C s with
            | none => true
            | some c => writes c.1 i && copyOk g.code live s c.1 c.2

/-- The instruction at node `n`. -/
def trInstr (C : Copies) (n : Nat) (i : Instr) : Instr :=
  match i with
  | .op o s =>
    if (at_ C n).isSome then .jump 0 s
    else
      match at_ C s with
      | some (_, x) => .op (into x o) s
      | none => i
  | i => i

/-- Translate a function body. -/
def trBody (g : Graph) : Graph :=
  let live := Allocate.liveness g
  let C := choose g live (Allocate.preds g.code)
  if check g live C then { g with code := g.code.mapIdx (trInstr C) } else g

/-- Translate a program. -/
def trProg (prog : Sel.Program) : Sel.Program := Kit.mapProg trBody prog

end safecc.Compiler.Coalesce
