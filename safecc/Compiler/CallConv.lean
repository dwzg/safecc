-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Abi
import safecc.Compiler.Allocate
import safecc.Compiler.Select

/-!
# Pass 6: the calling convention

Translate the location language (`safecc.Compiler.Loc`) into the
calling-convention language (`safecc.Compiler.Abi`); see
`docs/planning/04-compiler.md`, pass 6. Each node keeps its index; the
extra instructions go after the last node, as in pass 4.

* **Calls.** `call d fty f args` becomes: copy the arguments to `a0`,
  `a1`, …, call `f`, and copy `a0` to `d`. If an argument, or the pointer
  `f`, is in one of the registers this writes, every argument and `f` are
  first copied to a *staging* slot, and from there. Then no argument
  register is written before every argument has been read, so the order of
  the copies does not matter (`direct`). A function that is called by its
  name needs no copy. At most eight arguments are
  supported (the psABI passes further ones on the stack).
* **Callee-saved registers** (RISC-V ELF psABI, "Integer Register
  Convention"): the registers `s0`–`s11` that a function mentions are
  copied to *save* slots at its entry, and copied back before each return.
* **Registers read before they are written.** A variable that only some
  paths assign may be in a caller-saved register that the function's entry
  finds with whatever the caller left there, a struct value perhaps. The
  entry gives such a register the word 0 (`unset`), so that every later
  pass sees a word on every path (`safecc.Compiler.Agg`). No program
  without undefined behaviour uses the value (§6.3.2.1p2).
* **Returns.** `ret t` copies `t` to `a0` first.

Save and staging slots come after every location the function mentions, so
the function's own code never touches them.
-/

namespace safecc.Compiler.CallConv

open Sel (Op Instr Graph)
open Loc (Loc)

/-- Whether a graph mentions the location `l`. -/
def mentions (g : Graph) (l : Loc) : Bool :=
  g.code.any fun i => (Allocate.Instr.temps i).contains l

/-- The first location after every location the graph mentions, and after
the registers: where the save slots start. -/
def slotBase (g : Graph) : Nat := max (Allocate.tempBound g) 32

/-- The save slot of the `j`-th saved register. -/
def saveSlot (g : Graph) (j : Nat) : Nat := slotBase g + j

/-- The staging slot of the `i`-th argument; the function pointer is staged
after the arguments. -/
def stageSlot (g : Graph) (i : Nat) : Nat := slotBase g + Loc.calleeRegs.length + i

/-- The callee-saved registers the function mentions, which it saves. -/
def saved (g : Graph) : List Loc := Loc.calleeRegs.filter (mentions g)

/-- Copy the saved registers to their slots. -/
def saveOps (g : Graph) : List Op :=
  (saved g).zipIdx.map fun (r, j) => .mv (saveSlot g j) r

/-- Copy the saved registers back from their slots. -/
def restoreOps (g : Graph) : List Op :=
  (saved g).zipIdx.map fun (r, j) => .mv r (saveSlot g j)

/-- The caller-saved registers that some path reads before it writes them:
those live at the entry. Any set of such registers will do for the
correctness of this pass; pass 8 needs this one. -/
def unset (g : Graph) : List Loc :=
  let live := (Allocate.liveness g).getD g.entry 0
  Loc.callerRegs.filter fun l => live.testBit l && mentions g l

/-- The operations at the entry: the callee-saved registers go to their
slots, and the registers of `unset` get a word. -/
def entryOps (g : Graph) : List Op := saveOps g ++ (unset g).map fun l => .li l 0

/-- Whether the arguments `args` of a call of `f` can be copied to the
argument registers in any order: none of them, nor the pointer to the
called function, is in a register the copies write. -/
def direct (f : Flat.Callee) (args : List Loc) : Bool :=
  (f.temps ++ args).all fun l => !(10 ≤ l && l < 10 + args.length)

/-- The operations of a call. -/
def callOps (g : Graph) (d : Loc) (fty : safecc.C.CType) (f : Flat.Callee) (args : List Loc) :
    List Op :=
  if direct f args then
    args.zipIdx.map (fun (a, i) => .mv (Abi.argReg i) a) ++
      [.call (Abi.argReg 0) fty f [], .mv d (Abi.argReg 0)]
  else
    args.zipIdx.map (fun (a, i) => .mv (stageSlot g i) a) ++
      f.temps.map (fun l => .mv (stageSlot g args.length) l) ++
      (List.range args.length).map (fun i => .mv (Abi.argReg i) (stageSlot g i)) ++
      [.call (Abi.argReg 0) fty (f.map fun _ => stageSlot g args.length) [], .mv d (Abi.argReg 0)]

/-- Operations followed by a final instruction: the first instruction, and
the rest, which go from node `next` on. -/
def layout : List Op → Instr → Nat → Instr × List Instr
  | [], fin, _ => (fin, [])
  | o :: os, fin, next =>
    let r := layout os fin (next + 1)
    (.op o next, r.1 :: r.2)

/-- Translate one node; extra nodes go from `next` on. -/
def trNode (g : Graph) (next : Nat) : Instr → Instr × List Instr
  | .op (.call d fty f args) s => Select.expand (callOps g d fty f args) s next
  | .ret (some t) => layout (.mv (Abi.argReg 0) t :: restoreOps g) (.ret (some (Abi.argReg 0))) next
  | .ret none => layout (restoreOps g) (.ret none) next
  -- the status goes to `a0`; nothing is restored, since nothing returns
  | .exit t => layout [.mv (Abi.argReg 0) t] (.exit (Abi.argReg 0)) next
  | i => (i, [])

/-- The instructions for the nodes `is`: those at their own nodes, and the
extra ones, which go from node `n + off` on. -/
def build (g : Graph) (n : Nat) : List Instr → Nat → List Instr × List Instr
  | [], _ => ([], [])
  | i :: is, off =>
    let r := trNode g (n + off) i
    let rest := build g n is (off + r.2.length)
    (r.1 :: rest.1, r.2 ++ rest.2)

/-- Translate a function body. The entry saves the callee-saved registers
the function uses and gives the registers of `unset` a word, then
continues at the original entry. -/
def trBody (g : Graph) : Graph :=
  let r := build g g.code.size g.code.toList 0
  let p := g.code.size + r.2.length
  match entryOps g with
  | [] => { code := (r.1 ++ r.2).toArray, entry := g.entry }
  | ops =>
    let pro := Select.expand ops g.entry (p + 1)
    { code := (r.1 ++ r.2 ++ pro.1 :: pro.2).toArray, entry := p }

/-! ## The same, for the compiled compiler

`trBody` computes the first free location (`slotBase`) at every call and
the operations that restore the saved registers at every return, each in
time linear in the function. `trBodyFast` computes them once. -/

/-- `callOps` with the first free location `b`. -/
def callOpsAt (b : Nat) (d : Loc) (fty : safecc.C.CType) (f : Flat.Callee) (args : List Loc) :
    List Op :=
  let stage (i : Nat) : Nat := b + Loc.calleeRegs.length + i
  if direct f args then
    args.zipIdx.map (fun (a, i) => .mv (Abi.argReg i) a) ++
      [.call (Abi.argReg 0) fty f [], .mv d (Abi.argReg 0)]
  else
    args.zipIdx.map (fun (a, i) => .mv (stage i) a) ++
      f.temps.map (fun l => .mv (stage args.length) l) ++
      (List.range args.length).map (fun i => .mv (Abi.argReg i) (stage i)) ++
      [.call (Abi.argReg 0) fty (f.map fun _ => stage args.length) [], .mv d (Abi.argReg 0)]

/-- `trNode` with the first free location `b` and the operations
`restore` that restore the saved registers. -/
def trNodeAt (b : Nat) (restore : List Op) (next : Nat) : Instr → Instr × List Instr
  | .op (.call d fty f args) s => Select.expand (callOpsAt b d fty f args) s next
  | .ret (some t) => layout (.mv (Abi.argReg 0) t :: restore) (.ret (some (Abi.argReg 0))) next
  | .ret none => layout restore (.ret none) next
  | .exit t => layout [.mv (Abi.argReg 0) t] (.exit (Abi.argReg 0)) next
  | i => (i, [])

/-- `build` with `trNodeAt`. -/
def buildAt (b : Nat) (restore : List Op) (n : Nat) : List Instr → Nat → List Instr × List Instr
  | [], _ => ([], [])
  | i :: is, off =>
    let r := trNodeAt b restore (n + off) i
    let rest := buildAt b restore n is (off + r.2.length)
    (r.1 :: rest.1, r.2 ++ rest.2)

/-- `trBody` with the first free location and the restoring operations
computed once. -/
def trBodyFast (g : Graph) : Graph :=
  let r := buildAt (slotBase g) (restoreOps g) g.code.size g.code.toList 0
  let p := g.code.size + r.2.length
  match entryOps g with
  | [] => { code := (r.1 ++ r.2).toArray, entry := g.entry }
  | ops =>
    let pro := Select.expand ops g.entry (p + 1)
    { code := (r.1 ++ r.2 ++ pro.1 :: pro.2).toArray, entry := p }

theorem trNodeAt_eq (g : Graph) (next : Nat) (i : Instr) :
    trNodeAt (slotBase g) (restoreOps g) next i = trNode g next i := by
  cases i with
  | op o s => cases o <;> rfl
  | ret t => cases t <;> rfl
  | _ => rfl

theorem buildAt_eq (g : Graph) (n : Nat) (is : List Instr) (off : Nat) :
    buildAt (slotBase g) (restoreOps g) n is off = build g n is off := by
  induction is generalizing off with
  | nil => rfl
  | cons i is ih => simp only [buildAt, build, trNodeAt_eq, ih]

@[csimp] theorem trBody_eq_trBodyFast : @trBody = @trBodyFast := by
  funext g
  simp only [trBody, trBodyFast, buildAt_eq]

/-! ## Supported functions -/

/-- Whether a function body can be translated: every location it mentions
is one the allocator may use, and no call has more than eight arguments. -/
def bodyOk (g : Graph) : Bool :=
  g.code.all fun i =>
    (Allocate.Instr.temps i).all Loc.allocatable &&
      match i with
      | .op (.call _ _ _ args) _ => args.length ≤ Abi.nArgRegs
      | _ => true

/-- Translate a program, or say which function cannot be. -/
def trProg (prog : Sel.Program) : Except String Sel.Program :=
  match prog.funs.find? fun f => !bodyOk f.body with
  | some f =>
    .error s!"calling convention: {f.name} has a call with more than eight arguments \
      or a location the allocator does not use"
  | none => .ok (Kit.mapProg trBody prog)

end safecc.Compiler.CallConv
