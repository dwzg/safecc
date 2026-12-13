-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Checked
import safecc.Compiler.Select

/-!
# Pass 3b: run-time checks

Put a test before every arithmetic operator whose behaviour can be
undefined (§6.5p5, §6.5.5p5, §6.5.5p6, §6.5.7p3, §6.5.7p4): if the
operator is not defined on its operands, the program ends with
`trapStatus`. The pass maps the graph language to itself; the plain
semantics of its result is the checked semantics of its argument
(`safecc.Compiler.Checked`, `HardenProof`). See
`docs/planning/04-compiler.md`, "Run-time checks".

An instruction that applies such an operator becomes

    tests; cond c → instruction | → trap

where the tests leave 1 in the temporary `c` if the operator is defined
(`Flat.Instr.arithOk`). The first test stays at the instruction's node,
the rest goes to new nodes at the end of the code array, as in pass 4.
The two trap nodes are shared by the function: they put `trapStatus` in
`c` and end the program. `c` and `c + 1` are temporaries above every
temporary the function uses.
-/

namespace safecc.Compiler.Harden

open safecc.C (IntKind CType DataModel)
open Flat (Temp)
open Cfg (Node)

variable (dm : DataModel)

/-- Whether an operator of kind `k` can be undefined: `/`, `%` and the
shifts (§6.5.5p5, §6.5.5p6, §6.5.7p3, §6.5.7p4), and `+`, `-`, `*` of a
signed kind (§6.5p5). Unsigned `+`, `-`, `*` wrap (§6.2.5p9), and the
bitwise operators are defined on all operands. -/
def canTrap (op : DataModel.ArithOp) (k : IntKind) : Bool :=
  match op with
  | .band | .bor | .bxor => false
  | .add | .sub | .mul => dm.isSigned k
  | _ => true

/-- The tests before an instruction; the last one leaves 1 in `c` if the
instruction's operator is defined on its operands, and 0 if not. None for
an instruction that needs no check.

* Unary minus of a signed kind is the subtraction from 0 (§6.5.3.3p3).
* The operator of a compound assignment is applied to the old value
  converted to the kind of the operation (§6.5.16.2p3). -/
def tests (c : Temp) : Flat.Instr → List Flat.Instr
  | .unop _ .neg k a =>
    if dm.isSigned k then [.const (c + 1) k 0, .arithOk c .sub k (c + 1) a] else []
  | .binop _ op k a b => if canTrap dm op k then [.arithOk c op k a b] else []
  | .assignOp _ _ op ck _ _ old b =>
    if canTrap dm op ck then [.cast (c + 1) (.int ck) old, .arithOk c op ck (c + 1) b] else []
  | _ => []

/-- The nodes from `next` on for the rest of a check: the remaining tests,
the branch on `c` to the instruction or to the trap node `T`, and the
instruction `i`, which continues at `s`. -/
def guard (c : Temp) (T : Node) (i : Flat.Instr) (s : Node) : List Flat.Instr → Nat → List Cfg.Instr
  | [], next => [.cond c (next + 1) T, .op i s]
  | t :: ts, next => .op t (next + 1) :: guard c T i s ts (next + 1)

/-- Translate one graph instruction; extra nodes go from `next` on. -/
def hardenNode (c : Temp) (T next : Nat) : Cfg.Instr → Cfg.Instr × List Cfg.Instr
  | .op i s =>
    match tests dm c i with
    | [] => (.op i s, [])
    | t :: ts => (.op t next, guard c T i s ts next)
  | i => (i, [])

/-- The instructions for the graph instructions `is`: those at their own
nodes, and the extra ones, which go from node `n + off` on. -/
def build (c : Temp) (T n : Nat) : List Cfg.Instr → Nat → List Cfg.Instr × List Cfg.Instr
  | [], _ => ([], [])
  | i :: is, off =>
    let r := hardenNode dm c T (n + off) i
    let rest := build c T n is (off + r.2.length)
    (r.1 :: rest.1, r.2 ++ rest.2)

/-- The trap nodes: `main` returns `trapStatus` (§5.1.2.2.3). -/
def trapNodes (c : Temp) (T : Nat) : List Cfg.Instr :=
  [.op (.const c .int trapStatus) (T + 1), .exit c]

/-- Translate a function body. The trap nodes follow the function's own
nodes; the extra nodes of the checks follow them. -/
def trBody (g : Cfg.Graph) : Cfg.Graph :=
  let c := Select.scratch g
  let T := g.code.size
  let r := build dm c T (T + 2) g.code.toList 0
  { code := (r.1 ++ trapNodes c T ++ r.2).toArray, entry := g.entry }

/-- Translate a program for target `t`. -/
def trProg (t : safecc.Target) (prog : Cfg.Program) : Cfg.Program :=
  Kit.mapProg (trBody t.dataModel) prog

end safecc.Compiler.Harden
