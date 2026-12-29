-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.FlattenProof
import safecc.Compiler.CfgProof
import safecc.Compiler.RegStart
import safecc.Compiler.SelStart
import safecc.Compiler.AllocProof
import safecc.Compiler.CallConvProof
import safecc.Compiler.EraseProof
import safecc.Compiler.StackProof
import safecc.Compiler.AggProof
import safecc.Compiler.FrameStart
import safecc.Compiler.EmitThm
import safecc.Compiler.EmitStart
import safecc.Compiler.EmitElfProof
import safecc.Compiler.EmitExit
import safecc.Compiler.Back
import safecc.Compiler.CheckedProof

/-!
# The passes so far, composed

Passes 1 (`Flatten`) and 2 (`CfgGen`) take a C program to a program of
control-flow graphs. Their correctness theorems compose: for a C program
that does not fail, the graphs behave exactly as the C program. Pass 3
(`Registerise`) runs between them and keeps variables in temporaries; the
three theorems compose the same way. Pass 4 (`Select`) selects RISC-V
operations; its theorem holds for programs it supports (`Select.supported`)
and composes too. Pass 4b (`Simplify`) uses what is known of temporaries
and leaves out what is not needed; its theorem has no condition, as it goes
on without an analysis whose result fails its check. Pass 4c (`Coalesce`)
lets operations write their results where a copy after them puts them; its
theorem has no condition either. Pass 5 (`Allocate`) gives temporaries
locations; its theorem holds when its validator accepts every function, which the
compiler checks. Pass 6 (`CallConv`) applies the calling convention; its
theorem holds when it accepts every function (no call with more than eight
arguments, only allocatable locations), which it checks too. Pass 7
(`Raw`) runs the same program on raw memory, without provenance; its
theorem holds on the supported targets. Pass 8 (`Stack`) puts automatic
objects at offsets from a stack pointer; its theorem holds for the stack
allocation oracle (`Placement.stack`), when the scopes of every function
nest, which it checks. Its second part (`Agg`) moves struct values out of
registers into buffers from `gp`; its theorem holds when its check accepts
every function. Pass 9 (`Frame`) puts the slots of every activation in its
frame, on a stack from `tp`; its theorem holds when the platform charges
every call its function's frame size (`Frame.sizes`), and the frames fit
the address space. Its second part (`Fold`) puts the addresses of variables
in the loads and stores that use them; it has no condition. Pass 10 (`Emit`) emits RISC-V code and links it; its
theorem holds when its check accepts every function, the code links, and
the frames and the return addresses lie above the buffers in the address
space, and every device above them or below the memory. The machine sees only the accesses that reach a device
(`deviceEvents`), so the theorem of passes 1 to 10 relates its trace to the
device events of the C program's. The last theorems are about the
executable: the machine starts in any state a loader makes from the ELF
file (`toRv_elf_correct`), and it ends by calling the execution
environment's `exit` (`toRv_elf_exit_correct`).

Passes 4 to 10 are composed in `safecc.Compiler.Back`, behind any front
that produces the graphs; the theorems here put passes 1, 3 and 2 before
them. The second front, with the run-time checks of pass 3b (`Harden`),
is `toCfgChecked`: its theorem `toCfgChecked_correct` starts from the C
machine with the checked semantics (`cChecked`), where an arithmetic
operator applied to operands on which it is undefined ends the program
with `trapStatus`.
-/

namespace safecc.Compiler.Pipeline

open safecc.C
open safecc.C.Interp

/-- Passes 1 and 2. -/
def toCfg (prog : Program) : Cfg.Program := CfgGen.trProg (Flatten.trProg prog)

/-- The context the translated program runs in. -/
def cfgCtx (ctx : Ctx safecc.C.Stmt) : Ctx Cfg.Graph := CfgProof.cctx (FlattenProof.mapCtx ctx)

/-- **Passes 1 and 2 are correct.** If the C program starts up, so does
its translation to control-flow graphs, with the same memory; and if the C
program does not fail (no undefined behaviour, no resource exhaustion),
then neither does the translation, which terminates exactly when the C
program does, with the same exit status and trace, and otherwise produces
the same trace prefixes. -/
theorem toCfg_correct {t : safecc.Target} {prog : Program} {pf : Platform}
    {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer}
    (h : startProgram t prog pf = .ok (ctx, m, p))
    (hsafe : (cLTS ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    startProgram t (toCfg prog) pf = .ok (cfgCtx ctx, m, p) ∧
    (Cfg.lts (cfgCtx ctx)).Safe (.call mainType (.ptr p) [] [], m) ∧
    (∀ v tr, (cLTS ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Cfg.lts (cfgCtx ctx)).Terminates (.call mainType (.ptr p) [] [], m) v tr) ∧
    ((cLTS ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔
      (Cfg.lts (cfgCtx ctx)).Diverges (.call mainType (.ptr p) [] [], m)) ∧
    (∀ tr, (cLTS ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Cfg.lts (cfgCtx ctx)).Observes (.call mainType (.ptr p) [] [], m) tr) := by
  obtain ⟨h1, s1, t1, d1, o1⟩ := FlattenProof.flatten_correct h hsafe
  obtain ⟨h2, s2, t2, d2, o2⟩ := CfgProof.cfg_correct h1 s1
  exact ⟨h2, s2, fun v tr => (t1 v tr).trans (t2 v tr), d1.trans d2,
    fun tr => (o1 tr).trans (o2 tr)⟩

/-- Passes 1, 3 and 2: variables whose address does not escape are kept in
temporaries before the graphs are built. -/
def toCfgReg (prog : Program) : Cfg.Program :=
  CfgGen.trProg (Registerise.trProg (Flatten.trProg prog))

/-- The context the program of `toCfgReg` runs in. -/
def cfgRegCtx (ctx : Ctx safecc.C.Stmt) : Ctx Cfg.Graph :=
  CfgProof.cctx (RegStep.tctx (FlattenProof.mapCtx ctx))

/-- **Passes 1, 3 and 2 are correct** on the supported targets: if the C
program starts up, so does its translation, with the same memory; and if
the C program does not fail, then neither does the translation, which
terminates exactly when the C program does, with the same exit status and
trace, and otherwise produces the same trace prefixes. -/
theorem toCfgReg_correct {t : safecc.Target} {prog : Program} {pf : Platform}
    {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer} (ht : t ∈ safecc.Target.all)
    (h : startProgram t prog pf = .ok (ctx, m, p))
    (hsafe : (cLTS ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    startProgram t (toCfgReg prog) pf = .ok (cfgRegCtx ctx, m, p) ∧
    (Cfg.lts (cfgRegCtx ctx)).Safe (.call mainType (.ptr p) [] [], m) ∧
    (∀ v tr, (cLTS ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Cfg.lts (cfgRegCtx ctx)).Terminates (.call mainType (.ptr p) [] [], m) v tr) ∧
    ((cLTS ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔
      (Cfg.lts (cfgRegCtx ctx)).Diverges (.call mainType (.ptr p) [] [], m)) ∧
    (∀ tr, (cLTS ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Cfg.lts (cfgRegCtx ctx)).Observes (.call mainType (.ptr p) [] [], m) tr) := by
  obtain ⟨h1, s1, t1, d1, o1⟩ := FlattenProof.flatten_correct h hsafe
  obtain ⟨h2, s2, t2, d2, o2⟩ := RegStart.reg_correct (RegStart.dmPos_all t ht) h1 s1
  obtain ⟨h3, s3, t3, d3, o3⟩ := CfgProof.cfg_correct h2 s2
  exact ⟨h3, s3, fun v tr => ((t1 v tr).trans (t2 v tr)).trans (t3 v tr), (d1.trans d2).trans d3,
    fun tr => ((o1 tr).trans (o2 tr)).trans (o3 tr)⟩


/-- Passes 1, 3, 2 and 3b: the graphs of `toCfgReg` with a run-time check
before every arithmetic operator that can be undefined. -/
def toCfgChecked (t : safecc.Target) (prog : Program) : Cfg.Program :=
  Harden.trProg t (toCfgReg prog)

/-- The context the program of `toCfgChecked` runs in. -/
def cfgCheckedCtx (ctx : Ctx safecc.C.Stmt) : Ctx Cfg.Graph :=
  HardenProof.hctx (cfgRegCtx ctx)

/-- **Passes 1, 3, 2 and 3b are correct** on the supported targets, for
the checked semantics: if the C program starts up, so does its
translation, with the same memory; and if the C program does not fail in
the checked semantics (`cChecked`: an arithmetic operator applied to
operands on which it is undefined, §6.5p5, §6.5.5p5, §6.5.5p6, §6.5.7p3,
§6.5.7p4, ends the program with `trapStatus`; every other undefined
behaviour is still a failure), then the translation does not fail in the
plain semantics of the graphs, where it terminates exactly when the C
program does in the checked semantics, with the same exit status and
trace, and otherwise produces the same trace prefixes. -/
theorem toCfgChecked_correct {t : safecc.Target} {prog : Program} {pf : Platform}
    {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer} (ht : t ∈ safecc.Target.all)
    (h : startProgram t prog pf = .ok (ctx, m, p))
    (hsafe : (cChecked ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    startProgram t (toCfgChecked t prog) pf = .ok (cfgCheckedCtx ctx, m, p) ∧
    (Cfg.lts (cfgCheckedCtx ctx)).Safe (.call mainType (.ptr p) [] [], m) ∧
    (∀ v tr, (cChecked ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Cfg.lts (cfgCheckedCtx ctx)).Terminates (.call mainType (.ptr p) [] [], m) v tr) ∧
    ((cChecked ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔
      (Cfg.lts (cfgCheckedCtx ctx)).Diverges (.call mainType (.ptr p) [] [], m)) ∧
    (∀ tr, (cChecked ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Cfg.lts (cfgCheckedCtx ctx)).Observes (.call mainType (.ptr p) [] [], m) tr) := by
  have h1 : startProgram t (Flatten.trProg prog) pf = .ok (FlattenProof.mapCtx ctx, m, p) := by
    rw [FlattenProof.startProgram_trProg, h]; rfl
  have h2 : startProgram t (Registerise.trProg (Flatten.trProg prog)) pf =
      .ok (RegStep.tctx (FlattenProof.mapCtx ctx), m, p) := by
    rw [RegStart.trProg_eq, Kit.startProgram_map, h1]; rfl
  have h3 : startProgram t (toCfgReg prog) pf = .ok (cfgRegCtx ctx, m, p) :=
    (CfgProof.cfg_start h2)
  obtain ⟨hd, -, -⟩ := RegStart.start_good h1
  obtain ⟨s1, t1, d1, o1⟩ := (CheckedProof.flattenSim ctx).preserves
    (CheckedProof.flat_checked_eventsGrow _) (FlattenProof.match_start ctx p m) hsafe
  obtain ⟨s2, t2, d2, o2⟩ := (CheckedProof.regSim (hd ▸ RegStart.dmPos_all t ht)).preserves
    (CheckedProof.flat_checked_eventsGrow _) (RegStart.match_start h1) s1
  obtain ⟨s3, t3, d3, o3⟩ :=
    (CheckedProof.cfgSim (RegStep.tctx (FlattenProof.mapCtx ctx))).preserves
      (b := (.call mainType (.ptr p) [] [], m)) (CheckedProof.cfg_checked_eventsGrow _)
      ⟨rfl, .call .nil⟩ s2
  obtain ⟨h4, s4, t4, d4, o4⟩ := CheckedProof.harden_correct ht h3 s3
  exact ⟨h4, s4, fun v tr => (((t1 v tr).trans (t2 v tr)).trans (t3 v tr)).trans (t4 v tr),
    ((d1.trans d2).trans d3).trans d4,
    fun tr => (((o1 tr).trans (o2 tr)).trans (o3 tr)).trans (o4 tr)⟩

/-- Passes 1, 3, 2 and 4: from C to the selection language. -/
def toSel (t : safecc.Target) (prog : Program) : Sel.Program :=
  Back.toSel t (toCfgReg prog)

/-- The context the program of `toSel` runs in. -/
def selCtx (t : safecc.Target) (ctx : Ctx safecc.C.Stmt) : Ctx Sel.Graph :=
  Back.selCtx t (cfgRegCtx ctx)

/-- **Passes 1, 3, 2 and 4 are correct** on the supported targets, for
programs pass 4 supports: if the C program starts up, so does its
translation, with the same memory; and if the C program does not fail,
then neither does the translation, which terminates exactly when the C
program does, with the same exit status and trace, and otherwise produces
the same trace prefixes. -/
theorem toSel_correct {t : safecc.Target} {prog : Program} {pf : Platform}
    {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer} (ht : t ∈ safecc.Target.all)
    (hsup : Select.supported t (toCfgReg prog) = true)
    (h : startProgram t prog pf = .ok (ctx, m, p))
    (hsafe : (cLTS ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    startProgram t (toSel t prog) pf = .ok (selCtx t ctx, m, p) ∧
    (Sel.lts (selCtx t ctx)).Safe (.call mainType (.ptr p) [] [], m) ∧
    (∀ v tr, (cLTS ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Sel.lts (selCtx t ctx)).Terminates (.call mainType (.ptr p) [] [], m) v tr) ∧
    ((cLTS ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔
      (Sel.lts (selCtx t ctx)).Diverges (.call mainType (.ptr p) [] [], m)) ∧
    (∀ tr, (cLTS ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Sel.lts (selCtx t ctx)).Observes (.call mainType (.ptr p) [] [], m) tr) := by
  obtain ⟨h1, hF⟩ := toCfgReg_correct ht h hsafe
  exact Back.toSel_correct ht hsup h1 hF

/-- Passes 1, 3, 2, 4 and 5: from C to the location language. Fails if the
allocation of some function does not pass its check. -/
def toLoc (t : safecc.Target) (prog : Program) : Except String Sel.Program :=
  Back.toLoc t (toCfgReg prog)

/-- The context the program of `toLoc` runs in. -/
def locCtx (t : safecc.Target) (ctx : Ctx safecc.C.Stmt) : Ctx Sel.Graph :=
  Back.locCtx t (cfgRegCtx ctx)

/-- **Passes 1, 3, 2, 4 and 5 are correct** on the supported targets, for
programs pass 4 supports, when register allocation succeeds: if the C
program starts up, so does its translation, with the same memory; and if
the C program does not fail, then neither does the translation, which
terminates exactly when the C program does, with the same exit status and
trace, and otherwise produces the same trace prefixes. -/
theorem toLoc_correct {t : safecc.Target} {prog : Program} {prog' : Sel.Program}
    {pf : Platform} {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer}
    (ht : t ∈ safecc.Target.all) (hsup : Select.supported t (toCfgReg prog) = true)
    (hloc : toLoc t prog = .ok prog')
    (h : startProgram t prog pf = .ok (ctx, m, p))
    (hsafe : (cLTS ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    startProgram t prog' pf = .ok (locCtx t ctx, m, p) ∧
    (Loc.lts (locCtx t ctx)).Safe (.call mainType (.ptr p) [] [], m) ∧
    (∀ v tr, (cLTS ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Loc.lts (locCtx t ctx)).Terminates (.call mainType (.ptr p) [] [], m) v tr) ∧
    ((cLTS ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔
      (Loc.lts (locCtx t ctx)).Diverges (.call mainType (.ptr p) [] [], m)) ∧
    (∀ tr, (cLTS ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Loc.lts (locCtx t ctx)).Observes (.call mainType (.ptr p) [] [], m) tr) := by
  obtain ⟨h1, hF⟩ := toCfgReg_correct ht h hsafe
  exact Back.toLoc_correct ht hsup hloc h1 hF

/-- Passes 1, 3, 2, 4, 5 and 6: from C to the calling-convention language.
Fails if the allocation or the calling convention of some function fails
its check. -/
def toAbi (t : safecc.Target) (prog : Program) : Except String Sel.Program :=
  Back.toAbi t (toCfgReg prog)

/-- The context the program of `toAbi` runs in. -/
def abiCtx (t : safecc.Target) (ctx : Ctx safecc.C.Stmt) : Ctx Sel.Graph :=
  Back.abiCtx t (cfgRegCtx ctx)

/-- **Passes 1, 3, 2, 4, 5 and 6 are correct** on the supported targets,
for programs pass 4 supports, when register allocation and the calling
convention succeed: if the C program starts up, so does its translation,
with the same memory; and if the C program does not fail, then neither
does the translation, which terminates exactly when the C program does,
with the same exit status and trace, and otherwise produces the same trace
prefixes. The registers start with no value. -/
theorem toAbi_correct {t : safecc.Target} {prog : Program} {prog' : Sel.Program}
    {pf : Platform} {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer}
    (ht : t ∈ safecc.Target.all) (hsup : Select.supported t (toCfgReg prog) = true)
    (habi : toAbi t prog = .ok prog')
    (h : startProgram t prog pf = .ok (ctx, m, p))
    (hsafe : (cLTS ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    startProgram t prog' pf = .ok (abiCtx t ctx, m, p) ∧
    (Abi.lts (abiCtx t ctx)).Safe (.call mainType (.ptr p) Sel.Regs.init [], m) ∧
    (∀ v tr, (cLTS ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Abi.lts (abiCtx t ctx)).Terminates (.call mainType (.ptr p) Sel.Regs.init [], m) v tr) ∧
    ((cLTS ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔
      (Abi.lts (abiCtx t ctx)).Diverges (.call mainType (.ptr p) Sel.Regs.init [], m)) ∧
    (∀ tr, (cLTS ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Abi.lts (abiCtx t ctx)).Observes (.call mainType (.ptr p) Sel.Regs.init [], m) tr) := by
  obtain ⟨h1, hF⟩ := toCfgReg_correct ht h hsafe
  exact Back.toAbi_correct ht hsup habi h1 hF

/-- **Passes 1 to 7 are correct** on the supported targets, for programs
pass 4 supports, when register allocation and the calling convention
succeed: the program of `toAbi` runs on the raw machine, from the memory
of start-up without provenance and the address of `main`. If the C program
does not fail, then neither does the raw machine, which terminates exactly
when the C program does, with the same exit status and trace, and
otherwise produces the same trace prefixes. -/
theorem toRaw_correct {t : safecc.Target} {prog : Program} {prog' : Sel.Program}
    {pf : Platform} {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer}
    (ht : t ∈ safecc.Target.all) (hsup : Select.supported t (toCfgReg prog) = true)
    (habi : toAbi t prog = .ok prog')
    (h : startProgram t prog pf = .ok (ctx, m, p))
    (hsafe : (cLTS ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    startProgram t prog' pf = .ok (abiCtx t ctx, m, p) ∧
    (Raw.lts (abiCtx t ctx)).Safe (.call mainType (.int p.addr) Raw.Regs.init [], Raw.ofMem m) ∧
    (∀ v tr, (cLTS ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Raw.lts (abiCtx t ctx)).Terminates (.call mainType (.int p.addr) Raw.Regs.init [], Raw.ofMem m)
        v tr) ∧
    ((cLTS ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔
      (Raw.lts (abiCtx t ctx)).Diverges (.call mainType (.int p.addr) Raw.Regs.init [], Raw.ofMem m)) ∧
    (∀ tr, (cLTS ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Raw.lts (abiCtx t ctx)).Observes (.call mainType (.int p.addr) Raw.Regs.init [], Raw.ofMem m)
        tr) := by
  obtain ⟨h1, hF⟩ := toCfgReg_correct ht h hsafe
  exact Back.toRaw_correct ht hsup habi h1 hF

/-- Passes 1 to 8: from C to the stack-pointer language. Fails if the
allocation, the calling convention or the layout of some function fails its
check. -/
def toStk (t : safecc.Target) (prog : Program) : Except String Stk.Program :=
  Back.toStk t (toCfgReg prog)

/-- **Passes 1 to 8 are correct** on the supported targets, for programs
pass 4 supports, when the checks of passes 5, 6 and 8 succeed, with the
stack allocation oracle below `top` (`Stk.stackPlatform`): the program of
`toStk` runs on the stack-pointer machine, from the memory of start-up
without provenance (`Stk.initMem`), the address of `main` and the stack
pointer below start-up's allocations. If the C program does not fail, then neither does
the stack-pointer machine, which terminates exactly when the C program
does, with the same exit status and trace, and otherwise produces the same
trace prefixes. -/
theorem toStk_correct {t : safecc.Target} {prog : Program} {prog' : Sel.Program}
    {prog'' : Stk.Program} {pf : Platform} {top : Nat} {ctx : Ctx safecc.C.Stmt} {m : Mem}
    {p : Pointer} (ht : t ∈ safecc.Target.all) (hsup : Select.supported t (toCfgReg prog) = true)
    (habi : toAbi t prog = .ok prog') (hstk : Stack.trProg t prog' = .ok prog'')
    (h : startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hsafe : (cLTS ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    startProgram t prog'' (Stk.stackPlatform pf top) =
      .ok (StackProof.tctx (Stack.sizeOf t prog'.composites) (abiCtx t ctx), m, p) ∧
    (Stk.lts (StackProof.tctx (Stack.sizeOf t prog'.composites) (abiCtx t ctx))).Safe
      (.call mainType (.int p.addr) (Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))) [],
        Stk.initMem m (Placement.sp top m.slots)) ∧
    (∀ v tr, (cLTS ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Stk.lts (StackProof.tctx (Stack.sizeOf t prog'.composites) (abiCtx t ctx))).Terminates
        (.call mainType (.int p.addr) (Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))) [],
          Stk.initMem m (Placement.sp top m.slots)) v tr) ∧
    ((cLTS ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔
      (Stk.lts (StackProof.tctx (Stack.sizeOf t prog'.composites) (abiCtx t ctx))).Diverges
        (.call mainType (.int p.addr) (Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))) [],
          Stk.initMem m (Placement.sp top m.slots))) ∧
    (∀ tr, (cLTS ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Stk.lts (StackProof.tctx (Stack.sizeOf t prog'.composites) (abiCtx t ctx))).Observes
        (.call mainType (.int p.addr) (Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))) [],
          Stk.initMem m (Placement.sp top m.slots)) tr) := by
  obtain ⟨h1, hF⟩ := toCfgReg_correct ht h hsafe
  exact Back.toStk_correct ht hsup habi hstk h1 hF

/-- Passes 1 to 8 with its second part: struct values out of registers.
Fails if a check of passes 5, 6 or 8 fails. -/
def toAgg (t : safecc.Target) (prog : Program) : Except String Stk.Program :=
  Back.toAgg t (toCfgReg prog)

/-- **Passes 1 to 8 are correct, struct values included,** on the
supported targets, for programs pass 4 supports, when the checks of passes
5, 6 and 8 (both parts) succeed, with the
stack allocation oracle below `top`: the program of `toAgg` runs on the
stack-pointer machine as that of `toStk` does, with `gp` holding `top`,
above which lie the buffers of struct values (`Stk.runProgram`). If the C
program does not fail, then neither does the machine, even run strictly
(`Stk.strictLts`: no register receives a struct value); it terminates
exactly when the C program does, with the same exit status and trace, and
otherwise produces the same trace prefixes. -/
theorem toAgg_correct {t : safecc.Target} {prog : Program} {prog' : Sel.Program}
    {prog'' progA : Stk.Program} {pf : Platform} {top : Nat} {ctx : Ctx safecc.C.Stmt}
    {m : Mem} {p : Pointer} (ht : t ∈ safecc.Target.all)
    (hsup : Select.supported t (toCfgReg prog) = true)
    (habi : toAbi t prog = .ok prog') (hstk : Stack.trProg t prog' = .ok prog'')
    (hagg : Agg.trProg t prog'' = .ok progA)
    (h : startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hsafe : (cLTS ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    let sz := Stack.sizeOf t prog''.composites
    let actx := AggProof.tctx sz (Agg.dkOf prog'') (Agg.alignOf t prog''.composites) (Agg.maxSize sz prog''.composites)
      (StackProof.tctx (Stack.sizeOf t prog'.composites) (abiCtx t ctx))
    let s0 : Stk.State × Raw.Mem := (.call mainType (.int p.addr)
      ((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp (.int top)) [],
      Stk.initMem m (Placement.sp top m.slots))
    startProgram t progA (Stk.stackPlatform pf top) = .ok (actx, m, p) ∧
    (Stk.strictLts actx).Safe s0 ∧
    (∀ v tr, (cLTS ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Stk.strictLts actx).Terminates s0 v tr) ∧
    ((cLTS ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔ (Stk.strictLts actx).Diverges s0) ∧
    (∀ tr, (cLTS ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Stk.strictLts actx).Observes s0 tr) := by
  obtain ⟨h1, hF⟩ := toCfgReg_correct ht h hsafe
  exact Back.toAgg_correct ht hsup habi hstk hagg h1 hF

/-- Passes 1 to 9: the slots of every activation in its frame. Fails if a
check of passes 5, 6, 8 or 9 fails. -/
def toFrame (t : safecc.Target) (prog : Program) : Except String Stk.Program :=
  Back.toFrame t (toCfgReg prog)

/-- **Passes 1 to 9 are correct** on the supported targets, for programs
pass 4 supports, when the checks of passes 5, 6, 8 and 9 succeed, with the
stack allocation oracle below `top` and the platform charging every call
its function's frame size: the program of `toFrame` runs on the stack-pointer
machine as that of `toAgg` does, with `tp` holding `FB`, at or above the
end of the buffers, where the frames start (`Stk.runProgram`). If the C
program does not fail, then neither does the machine run strictly; it
terminates exactly when the C program does, with the same exit status and
trace, and otherwise produces the same trace prefixes. -/
theorem toFrame_correct {t : safecc.Target} {prog : Program} {prog' : Sel.Program}
    {prog'' progA progF : Stk.Program} {pf : Platform} {top FB : Nat} {ctx : Ctx safecc.C.Stmt}
    {m : Mem} {p : Pointer} (ht : t ∈ safecc.Target.all)
    (hsup : Select.supported t (toCfgReg prog) = true)
    (habi : toAbi t prog = .ok prog') (hstk : Stack.trProg t prog' = .ok prog'')
    (hagg : Agg.trProg t prog'' = .ok progA) (hfr : Frame.trProg t progA = .ok progF)
    (hpf : pf.frame = Frame.sizes t progA) (hfb : top + Frame.bufEnd progA ≤ FB)
    (hX : FB + pf.frameRoom < 2 ^ t.xlen)
    (h : startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hsafe : (cLTS ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    let sz := Stack.sizeOf t prog''.composites
    let actx := AggProof.tctx sz (Agg.dkOf prog'') (Agg.alignOf t prog''.composites) (Agg.maxSize sz prog''.composites)
      (StackProof.tctx (Stack.sizeOf t prog'.composites) (abiCtx t ctx))
    let fctx := FoldProof.fctx t progA actx
    let s0 : Stk.State × Raw.Mem := (.call mainType (.int p.addr)
      (((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp (.int top)).set
        Stk.tp (.int FB)) [],
      Stk.initMem m (Placement.sp top m.slots))
    startProgram t progF (Stk.stackPlatform pf top) = .ok (fctx, m, p) ∧
    (Stk.strictLts fctx).Safe s0 ∧
    (∀ v tr, (cLTS ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Stk.strictLts fctx).Terminates s0 v tr) ∧
    ((cLTS ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔ (Stk.strictLts fctx).Diverges s0) ∧
    (∀ tr, (cLTS ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Stk.strictLts fctx).Observes s0 tr) := by
  obtain ⟨h1, hF⟩ := toCfgReg_correct ht h hsafe
  exact Back.toFrame_correct ht hsup habi hstk hagg hfr hpf hfb hX h1 hF

/-- Passes 1 to 9 put before a machine `L` that behaves as the output of
pass 9 (as `EmitProof.emit_correct_fetch` and `EmitProof.start_correct`
show of the RISC-V machines): `L` then behaves as the C program, seen
through its device events. -/
theorem toRv_of {t : safecc.Target} {prog : Program} {prog' : Sel.Program}
    {prog'' progA progF : Stk.Program} {pf : Platform} {top B FB CB : Nat}
    {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer} {ctx' : Ctx Stk.Graph} {m' : Mem}
    {p' : Pointer} {c : Emit.Linked} {H : Nat} (ht : t ∈ safecc.Target.all)
    (hsup : Select.supported t (toCfgReg prog) = true)
    (habi : toAbi t prog = .ok prog') (hstk : Stack.trProg t prog' = .ok prog'')
    (hagg : Agg.trProg t prog'' = .ok progA) (hfr : Frame.trProg t progA = .ok progF)
    (hl : Emit.linkProgram t progF top B CB pf H = .ok (ctx', m', p', c))
    (hpf : pf.frame = Frame.sizes t progA) (hfb : top + Frame.bufEnd progA ≤ FB)
    (hfit : FB + 2 * pf.frameRoom < 2 ^ t.xlen)
    (h : startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hsafe : (cLTS ctx).Safe (.call mainType (.ptr p) [] [], m))
    (L : LTS) (r0 : L.S)
    (hE : ∀ s0 : Stk.State × Raw.Mem, s0 = (.call mainType (.int p'.addr)
        (((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m'.slots))).set Stk.gp
          (.int top)).set Stk.tp (.int FB)) [],
        Stk.initMem m' (Placement.sp top m'.slots)) →
      (EmitProof.srcLts ctx').Safe s0 →
      L.Safe r0 ∧
      (∀ v tr, (EmitProof.srcLts ctx').Terminates s0 v tr ↔ L.Terminates r0 v tr) ∧
      ((EmitProof.srcLts ctx').Diverges s0 ↔ L.Diverges r0) ∧
      (∀ tr, (EmitProof.srcLts ctx').Observes s0 tr ↔ L.Observes r0 tr)) :
    L.Safe r0 ∧
    (∀ v tr, L.Terminates r0 v tr ↔
      ∃ tr0, (cLTS ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr0 ∧
        deviceEvents pf tr0 = tr) ∧
    ((cLTS ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔ L.Diverges r0) ∧
    (∀ tr, L.Observes r0 tr ↔
      ∃ tr0, (cLTS ctx).Observes (.call mainType (.ptr p) [] [], m) tr0 ∧
        tr <+: deviceEvents pf tr0) := by
  obtain ⟨h1, hF⟩ := toCfgReg_correct ht h hsafe
  exact Back.toRv_of ht hsup habi hstk hagg hfr hl hpf hfb hfit h1 hF L r0 hE

/-- **Passes 1 to 10 are correct** on the supported targets, for programs
pass 4 supports, when the checks of passes 5, 6, 8, 9 and 10 succeed and
the code links (`Emit.linkProgram`), with the stack allocation oracle
below `top`, the platform charging every call its function's frame size,
the buffers below `FB`, the frames and return addresses above it in the
address space, the text above them, and every device above them or below
the memory. The RISC-V
machine fetches its instructions from memory (`Rv.flts`), where the code
is loaded and read-only; it starts at `main`'s address (`Emit.initState`)
and halts where `main` returns to (`H`, by default 0, a multiple of 4
below the platform's memory). It has memory from the end of the first page, or
from the platform's floor (`Platform.floor`) if that is higher, to
the end of the return addresses: no address there is vacant (`V`), and a
load or store that reaches a vacant address outside the devices is a
fault. If the C
program does not fail, then neither does the machine; it halts exactly
when the C program terminates, with the same exit status (§5.1.2.2.3) and,
as its trace, the C program's accesses to devices (§5.1.2.3p6); it runs
forever exactly when the C program does; and its traces are the prefixes
of the C program's device events. -/
theorem toRv_correct {t : safecc.Target} {prog : Program} {prog' : Sel.Program}
    {prog'' progA progF : Stk.Program} {pf : Platform} {top B FB CB : Nat}
    {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer} {ctx' : Ctx Stk.Graph} {m' : Mem}
    {p' : Pointer} {c : Emit.Linked} {V : Nat → Bool} {H : Nat} (ht : t ∈ safecc.Target.all)
    (hsup : Select.supported t (toCfgReg prog) = true)
    (habi : toAbi t prog = .ok prog') (hstk : Stack.trProg t prog' = .ok prog'')
    (hagg : Agg.trProg t prog'' = .ok progA) (hfr : Frame.trProg t progA = .ok progF)
    (hl : Emit.linkProgram t progF top B CB pf H = .ok (ctx', m', p', c))
    (hpf : pf.frame = Frame.sizes t progA) (hfb : top + Frame.bufEnd progA ≤ FB)
    (hbuf : top + B ≤ FB) (hfit : FB + 2 * pf.frameRoom < 2 ^ t.xlen)
    (hdev : ∀ d ∈ pf.devices, FB + 2 * pf.frameRoom ≤ d.1 ∨ d.1 + d.2 ≤ max 4096 pf.floor)
    (htb : FB + 2 * pf.frameRoom ≤ CB)
    (hram : ∀ a, max 4096 pf.floor ≤ a → a < FB + 2 * pf.frameRoom → V a = false)
    (h : startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hsafe : (cLTS ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    let r0 := Emit.initState m' c top FB p'.addr
    let L := Rv.flts (c.cfg t ctx' V)
    L.Safe r0 ∧
    (∀ v tr, L.Terminates r0 v tr ↔
      ∃ tr0, (cLTS ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr0 ∧
        deviceEvents pf tr0 = tr) ∧
    ((cLTS ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔ L.Diverges r0) ∧
    (∀ tr, L.Observes r0 tr ↔
      ∃ tr0, (cLTS ctx).Observes (.call mainType (.ptr p) [] [], m) tr0 ∧
        tr <+: deviceEvents pf tr0) := by
  obtain ⟨h1, hF⟩ := toCfgReg_correct ht h hsafe
  exact Back.toRv_correct ht hsup habi hstk hagg hfr hl hpf hfb hbuf hfit hdev htb hram h1 hF

/-- **Passes 1 to 10 with the start-up code**: `toRv_correct` for the
machine that starts where a platform starts it, at the start-up code
(`Emit.startOf`), with any registers. The start-up code `is` ends at `H`,
the address `main` returns to; its instructions are valid, and its
addresses are vacant for loads and stores, as the machine fetches it and
the program never accesses it. The machine starts at the start-up code
without events, with a memory that holds the code and, wherever the
machine has data memory, the bytes of `Emit.initState`. Then the
conclusions of `toRv_correct` hold from that state: the machine reaches
`H`, where it halts, exactly when the C program terminates, with its exit
status in `a0` (§5.1.2.2.3) and its accesses to devices as the trace
(§5.1.2.3p6). With `τ` it is the machine that faults on misaligned loads and
stores (`Rv.Config.aligned`), for a layout at multiples of 16. -/
theorem toRv_start_correct {t : safecc.Target} {prog : Program} {prog' : Sel.Program}
    {prog'' progA progF : Stk.Program} {pf : Platform} {top B FB CB : Nat}
    {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer} {ctx' : Ctx Stk.Graph} {m' : Mem}
    {p' : Pointer} {c : Emit.Linked} {V : Nat → Bool} {τ : Bool} {H : Nat} {is : List Rv.Instr}
    (ht : t ∈ safecc.Target.all)
    (hsup : Select.supported t (toCfgReg prog) = true)
    (habi : toAbi t prog = .ok prog') (hstk : Stack.trProg t prog' = .ok prog'')
    (hagg : Agg.trProg t prog'' = .ok progA) (hfr : Frame.trProg t progA = .ok progF)
    (hl : Emit.linkProgram t progF top B CB pf H = .ok (ctx', m', p', c))
    (hpf : pf.frame = Frame.sizes t progA) (hfb : top + Frame.bufEnd progA ≤ FB)
    (hbuf : top + B ≤ FB) (hfit : FB + 2 * pf.frameRoom < 2 ^ t.xlen)
    (hdev : ∀ d ∈ pf.devices, FB + 2 * pf.frameRoom ≤ d.1 ∨ d.1 + d.2 ≤ max 4096 pf.floor)
    (htb : FB + 2 * pf.frameRoom ≤ CB)
    (hram : ∀ a, max 4096 pf.floor ≤ a → a < FB + 2 * pf.frameRoom → V a = false)
    (hal : τ = true → top % 16 = 0 ∧ FB % 16 = 0 ∧ pf.frameRoom % 16 = 0)
    (his : is = Emit.startOf t m' top FB p'.addr) (hlen : 4 * is.length ≤ H)
    (hval : ∀ i ∈ is, i.valid t.xlen = true)
    (hvac : ∀ a, H - 4 * is.length ≤ a → a < H → V a = true)
    (h : startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hsafe : (cLTS ctx).Safe (.call mainType (.ptr p) [] [], m))
    {s : Rv.State} (hpc : s.pc = H - 4 * is.length) (hev : s.events = [])
    (hmem : ∀ a, V a = false → s.mem a = (Emit.initState m' c top FB p'.addr).mem a)
    (hcode : Rv.Loaded (c.startCfg t ctx' is V) s) :
    let L := Rv.flts ((c.startCfg t ctx' is V).withAligned τ)
    L.Safe s ∧
    (∀ v tr, L.Terminates s v tr ↔
      ∃ tr0, (cLTS ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr0 ∧
        deviceEvents pf tr0 = tr) ∧
    ((cLTS ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔ L.Diverges s) ∧
    (∀ tr, L.Observes s tr ↔
      ∃ tr0, (cLTS ctx).Observes (.call mainType (.ptr p) [] [], m) tr0 ∧
        tr <+: deviceEvents pf tr0) := by
  obtain ⟨h1, hF⟩ := toCfgReg_correct ht h hsafe
  exact Back.toRv_start_correct ht hsup habi hstk hagg hfr hl hpf hfb hbuf hfit hdev htb hram hal his hlen hval hvac
    h1 hF hpc hev hmem hcode

/-- **Passes 1 to 10 and the executable**: the C program against the
machine a loader makes from the ELF file. Under the hypotheses of
`toRv_correct`, let `f` be the executable of the linked program
(`Emit.elfFile`), with its stack from `lo`, at or below the platform's
memory, and let the machine have data memory only inside the image. Let
`f` read as the image `img` (`Elf.parse`), and let the machine start
where a loader leaves it (`EmitProof.Loads`): at the entry point, without
events, with the image's bytes in memory and any registers. Then the
conclusions of `toRv_correct` hold from that state: the machine reaches
the exit code, where it halts, exactly when the C program terminates,
with its exit status in `a0` (§5.1.2.2.3) and its accesses to devices as
the trace (§5.1.2.3p6). -/
theorem toRv_elf_correct {t : safecc.Target} {prog : Program} {prog' : Sel.Program}
    {prog'' progA progF : Stk.Program} {pf : Platform} {top B FB CB : Nat}
    {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer} {ctx' : Ctx Stk.Graph} {m' : Mem}
    {p' : Pointer} {c : Emit.Linked} {V : Nat → Bool} {H lo : Nat} {f : List UInt8}
    {img : Rv.Elf.Image} {s : Rv.State} (ht : t ∈ safecc.Target.all)
    (hsup : Select.supported t (toCfgReg prog) = true)
    (habi : toAbi t prog = .ok prog') (hstk : Stack.trProg t prog' = .ok prog'')
    (hagg : Agg.trProg t prog'' = .ok progA) (hfr : Frame.trProg t progA = .ok progF)
    (hl : Emit.linkProgram t progF top B CB pf H = .ok (ctx', m', p', c))
    (hpf : pf.frame = Frame.sizes t progA) (hfb : top + Frame.bufEnd progA ≤ FB)
    (hbuf : top + B ≤ FB) (hfit : FB + 2 * pf.frameRoom < 2 ^ t.xlen)
    (hdev : ∀ d ∈ pf.devices, FB + 2 * pf.frameRoom ≤ d.1 ∨ d.1 + d.2 ≤ max 4096 pf.floor)
    (htb : FB + 2 * pf.frameRoom ≤ CB)
    (hram : ∀ a, max 4096 pf.floor ≤ a → a < FB + 2 * pf.frameRoom → V a = false)
    (hf : Emit.elfFile t m' c top FB p'.addr lo = .ok f) (hlo : lo ≤ max 4096 pf.floor)
    (hV : ∀ a, V a = false → lo ≤ a ∧ a < c.TB + 4 * c.text.length)
    (h : startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hsafe : (cLTS ctx).Safe (.call mainType (.ptr p) [] [], m))
    (hp : Rv.Elf.parse f = some img) (hs : EmitProof.Loads img s) :
    let L := Rv.flts (c.startCfg t ctx' (Emit.startOf t m' top FB p'.addr) V)
    L.Safe s ∧
    (∀ v tr, L.Terminates s v tr ↔
      ∃ tr0, (cLTS ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr0 ∧
        deviceEvents pf tr0 = tr) ∧
    ((cLTS ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔ L.Diverges s) ∧
    (∀ tr, L.Observes s tr ↔
      ∃ tr0, (cLTS ctx).Observes (.call mainType (.ptr p) [] [], m) tr0 ∧
        tr <+: deviceEvents pf tr0) := by
  obtain ⟨h1, hF⟩ := toCfgReg_correct ht h hsafe
  exact Back.toRv_elf_correct ht hsup habi hstk hagg hfr hl hpf hfb hbuf hfit hdev htb hram hf hlo hV
    h1 hF hp hs

/-- **Passes 1 to 10, from the executable to its exit**: the C program
against the process a loader makes from the ELF file. Under the
hypotheses of `toRv_elf_correct`, the machine with the exit code
(`Linked.exitCfg`), in an execution environment that provides the system
call `exit` (`Rv.eflts`), starts where a loader leaves it. Then, if the C
program does not fail, neither does the machine; it calls `exit` (it is at
an `ecall` with 93 in `a7`) exactly when the C program terminates, with
the C program's exit status as the argument in `a0` (§5.1.2.2.3) and its
accesses to devices as the trace (§5.1.2.3p6); it runs forever exactly
when the C program does; and its traces are the prefixes of the C
program's device events. -/
theorem toRv_elf_exit_correct {t : safecc.Target} {prog : Program} {prog' : Sel.Program}
    {prog'' progA progF : Stk.Program} {pf : Platform} {top B FB CB : Nat}
    {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer} {ctx' : Ctx Stk.Graph} {m' : Mem}
    {p' : Pointer} {c : Emit.Linked} {V : Nat → Bool} {H lo : Nat} {f : List UInt8}
    {img : Rv.Elf.Image} {s : Rv.State} (ht : t ∈ safecc.Target.all)
    (hsup : Select.supported t (toCfgReg prog) = true)
    (habi : toAbi t prog = .ok prog') (hstk : Stack.trProg t prog' = .ok prog'')
    (hagg : Agg.trProg t prog'' = .ok progA) (hfr : Frame.trProg t progA = .ok progF)
    (hl : Emit.linkProgram t progF top B CB pf H = .ok (ctx', m', p', c))
    (hpf : pf.frame = Frame.sizes t progA) (hfb : top + Frame.bufEnd progA ≤ FB)
    (hbuf : top + B ≤ FB) (hfit : FB + 2 * pf.frameRoom < 2 ^ t.xlen)
    (hdev : ∀ d ∈ pf.devices, FB + 2 * pf.frameRoom ≤ d.1 ∨ d.1 + d.2 ≤ max 4096 pf.floor)
    (htb : FB + 2 * pf.frameRoom ≤ CB)
    (hram : ∀ a, max 4096 pf.floor ≤ a → a < FB + 2 * pf.frameRoom → V a = false)
    (hf : Emit.elfFile t m' c top FB p'.addr lo = .ok f) (hlo : lo ≤ max 4096 pf.floor)
    (hV : ∀ a, V a = false → lo ≤ a ∧ a < c.TB + 4 * c.text.length)
    (h : startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hsafe : (cLTS ctx).Safe (.call mainType (.ptr p) [] [], m))
    (hp : Rv.Elf.parse f = some img) (hs : EmitProof.Loads img s) :
    let L := Rv.eflts (c.exitCfg t ctx' (Emit.startOf t m' top FB p'.addr) V)
    L.Safe s ∧
    (∀ v tr, L.Terminates s v tr ↔
      ∃ tr0, (cLTS ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr0 ∧
        deviceEvents pf tr0 = tr) ∧
    ((cLTS ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔ L.Diverges s) ∧
    (∀ tr, L.Observes s tr ↔
      ∃ tr0, (cLTS ctx).Observes (.call mainType (.ptr p) [] [], m) tr0 ∧
        tr <+: deviceEvents pf tr0) := by
  obtain ⟨h1, hF⟩ := toCfgReg_correct ht h hsafe
  have := Back.toRv_elf_exit_correct (τ := false) ht hsup habi hstk hagg hfr hl hpf hfb hbuf hfit
    hdev htb hram (fun h => by cases h) hf hlo hV h1 hF hp hs
  rwa [EmitProof.exitCfg_lax] at this

end safecc.Compiler.Pipeline
