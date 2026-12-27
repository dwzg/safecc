-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Input
import safecc.Rv.Strict

/-!
# The compiler as one function

`compile` takes a program of the core language through passes 1 to 10 and
gives the ELF executable (`Emit.elfFile`), with what its correctness
theorem speaks about: the platform the C program is compared on, and the
linked code. `compile_correct` is `Pipeline.toRv_elf_exit_correct` for it:
every side condition of that theorem about the layout is checked by
`compile` or holds by its choice of addresses.

`compileChecked` is the compiler with run-time checks: it adds pass 3b
(`Harden`), and `compileChecked_correct` is its theorem, against the
checked semantics of the C program (`cChecked`). Both compilers share
passes 4 to 10 (`compileCfg`, `compileCfg_correct`).

The layout (`Layout`), from low to high addresses: the start-up and exit
code in the page below `lo`; the stack of the objects whose address is
taken, down from the globals to `lo`; the globals below `top`; the buffers
of struct values from `top`; the frames and the return addresses from
`FB`; the code from `CB`, the functions' trampolines and above them the
text. The process has data memory from `lo` to the code, and nowhere else
(`Compiled.vacant`): a C program that does not fail never touches another
address, and the theorem says that its code does not either. The code can
be read as instructions only, and no page of the executable is both
writable and executable (`compile_wx`). The devices
of the platform (`Layout.devices`) lie outside that memory: a volatile
access of the C program that reaches one (§6.7.3p7) is an access of the
machine to it, and these accesses are the trace (§5.1.2.3p6).
-/

namespace safecc.Compiler

open safecc.C safecc.C.Interp

/-- The sizes a program's executable is laid out with. -/
structure Layout where
  /-- The top of the objects: the globals lie below it, and below them
  the stack of the automatic objects whose address is taken. -/
  top : Nat := 2 ^ 31
  /-- The bytes for frames, and as many for return addresses. A call that
  needs more is a failure of the C program on the platform
  (`Compiled.pf`): the theorem is about programs that do not fail. -/
  frameRoom : Nat := 2 ^ 24
  /-- The bytes for the stack of automatic objects, below the page the
  stack pointer starts in. -/
  stackRoom : Nat := 2 ^ 24
  /-- The device regions of the platform, each with its base and its
  size (`Platform.devices`): a volatile access through a pointer made
  from an integer reaches a register there (§6.3.2.3p5, §6.7.3p7), and
  the accesses are the trace of the program (§5.1.2.3p6). They lie
  outside the memory of the executable, which `compileCfg` checks. -/
  devices : List (Nat × Nat) := []
  /-- The accesses the devices accept (`Platform.accepts`). -/
  accepts : Nat → Nat → Bool := fun _ _ => true
  /-- What the devices answer reads with (`Platform.input`). The
  executable does not depend on it (`compile_withInput`), and the
  theorems for every answer, and for devices whose answers change with
  time, are `compile_correct_input` and `compile_timed`;
  `compile_correct` is the one for this answer. -/
  input : List Event → Nat → Nat → Int := fun _ _ _ => 0

/-- The platform of a layout, with the frames `frame` of the compiled
functions: its devices and its room for frames. -/
def Layout.platform (ly : Layout) (frame : Ident → Nat) : Platform :=
  { devices := ly.devices, accepts := ly.accepts, input := ly.input, frame := frame,
    frameRoom := ly.frameRoom }

/-- Whether the objects end, and the frames and the return addresses take, a
multiple of 16 bytes. The stack pointer is aligned to 128 bits (RISC-V ELF
psABI, "Integer Calling Convention"), and the compiled code relies on it for
the alignment of what it puts on the stack: from a top or a room that is no
multiple of 16 it would load and store words at addresses that are no
multiple of their width. -/
def Layout.Aligned (ly : Layout) : Prop := ly.top % 16 = 0 ∧ ly.frameRoom % 16 = 0

instance (ly : Layout) : Decidable ly.Aligned := inferInstanceAs (Decidable (_ ∧ _))

/-- What `compileCfg` says of a layout that is not aligned. -/
def Layout.alignError (ly : Layout) : String :=
  if ly.top % 16 = 0 then s!"the room for frames, {ly.frameRoom} bytes, is not a multiple of 16"
  else s!"the top of the objects, address {ly.top}, is not a multiple of 16"

/-- What `compile` gives: the executable, and what `compile_correct` says
about it. -/
structure Compiled where
  /-- The ELF executable. -/
  file : List UInt8
  /-- The platform the C program runs on for the comparison: the devices
  of the layout, the frame sizes of the compiled functions, and the room
  of the layout. -/
  pf : Platform
  /-- The top of the objects (`Layout.top`). -/
  top : Nat
  /-- Where the frames start, the code starts and the stack ends. -/
  FB : Nat
  CB : Nat
  lo : Nat
  /-- The program of pass 9 at start-up, its memory and `main`. -/
  ctx : Ctx Stk.Graph
  mem : Mem
  main : Pointer
  /-- The linked code. -/
  code : Emit.Linked

/-- The addresses where the process has no data memory: those below the
stack, and from the code up. A load or store there faults, so the program
neither changes nor reads its code. -/
def Compiled.vacant (o : Compiled) (a : Nat) : Bool :=
  !(decide (o.lo ≤ a) && decide (a < o.CB))

/-- The machine the executable runs on: the linked code with the start-up
and exit code, and data memory only where the executable has the stack,
the objects and the frames. It is the strict machine (`Rv.Config.aligned`):
a load or store at an address that is no multiple of its width faults. So
the theorems below also say that the program makes no such access, and they
hold for a machine that performs them (`Rv.strict_run`). -/
def Compiled.cfg (t : safecc.Target) (o : Compiled) : Rv.Config :=
  (o.code.exitCfg t o.ctx (Emit.startOf t o.mem o.top o.FB o.main.addr) o.vacant).strict

theorem Compiled.cfg_strict (t : safecc.Target) (o : Compiled) : (o.cfg t).strict = o.cfg t := by
  unfold Compiled.cfg
  exact Rv.Config.strict_strict _

/-- Passes 4 to 10 and the executable, from a program of control-flow
graphs. Fails if the program is not supported on the target (64-bit
integers in registers on RV32), if a check of a pass fails, if the top of
the objects or the room for frames is no multiple of 16
(`Layout.Aligned`), if the layout has no room, or if a device region of the layout is not outside
the memory of the executable: above its code, or below the page under
its stack, and above the first page. -/
def compileCfg (t : safecc.Target) (cp : Cfg.Program) (ly : Layout := {}) :
    Except String Compiled :=
  if ¬ ly.Aligned then .error ly.alignError else
  if Select.supported t cp = true then
    match Back.toAbi t cp with
    | .error e => .error e
    | .ok ap =>
    match Stack.trProg t ap with
    | .error e => .error e
    | .ok kp =>
    match Agg.trProg t kp with
    | .error e => .error e
    | .ok gp =>
    match Frame.trProg t gp with
    | .error e => .error e
    | .ok fp =>
      let B := Frame.bufEnd fp
      let FB := Frame.roundUp 16 (ly.top + max (Frame.bufEnd gp) B)
      -- the code starts on a page of its own
      let CB := Frame.roundUp 4096 (FB + 2 * ly.frameRoom)
      let pf : Platform := { ly.platform (Frame.sizes t gp) with code := CB }
      -- the stack pointer starts below the globals: the stack ends
      -- `stackRoom` below its page
      -- (the devices do not matter for where it starts: they are checked
      -- below to lie outside the memory)
      match startProgram t fp (Stk.stackPlatform { pf with devices := [] } ly.top) with
      | .error e => .error s!"start-up: {repr e}"
      | .ok (_, m0, _) =>
        let lo := Placement.sp ly.top m0.slots / 4096 * 4096 - ly.stackRoom
        -- a device inside the memory would leave start-up no room: say so
        -- here (the check below is the one the theorem needs)
        if ly.devices.any fun d => lo < d.1 + d.2 + 4096 && d.1 < CB then
          .error "a device region overlaps the memory of the executable"
        else
        -- `main` returns to the exit code, in the page below the stack
        match Emit.linkProgram t fp ly.top B CB { pf with floor := lo, halt := lo - 2048 }
            (lo - 2048) with
        | .error e => .error e
        | .ok (ctx, m, mainPtr, c) =>
          if ly.top + Frame.bufEnd gp ≤ FB ∧ ly.top + B ≤ FB ∧
              FB + 2 * ly.frameRoom < 2 ^ t.xlen ∧ FB + 2 * ly.frameRoom ≤ CB then
            if ∀ d ∈ ly.devices, 4096 ≤ d.1 ∧ d.1 + d.2 ≤ 2 ^ t.xlen ∧
                (c.TB + 4 * c.text.length ≤ d.1 ∨ d.1 + d.2 + 4096 ≤ lo) then
              match Emit.elfFile t m c ly.top FB mainPtr.addr lo with
              | .error e => .error e
              | .ok f =>
                .ok { file := f, pf := { pf with floor := lo, halt := lo - 2048 }, top := ly.top, FB := FB, CB := CB,
                      lo := lo, ctx := ctx, mem := m, main := mainPtr, code := c }
            else .error "a device region overlaps the memory of the executable, or is outside \
              the address space"
          else .error "the layout does not fit the address space"
  else .error "the program uses 64-bit integers in registers, which is not supported on this target"

/-- `compileCfg` for the compiled compiler: with the frame sizes in a hash
table, and start-up as `startupStack` does it. -/
def compileCfgFast (t : safecc.Target) (cp : Cfg.Program) (ly : Layout := {}) :
    Except String Compiled :=
  if ¬ ly.Aligned then .error ly.alignError else
  if Select.supported t cp = true then
    match Back.toAbi t cp with
    | .error e => .error e
    | .ok ap =>
    match Stack.trProg t ap with
    | .error e => .error e
    | .ok kp =>
    match Agg.trProg t kp with
    | .error e => .error e
    | .ok gp =>
    match Frame.trProg t gp with
    | .error e => .error e
    | .ok fp =>
      let B := Frame.bufEnd fp
      let FB := Frame.roundUp 16 (ly.top + max (Frame.bufEnd gp) B)
      -- the code starts on a page of its own
      let CB := Frame.roundUp 4096 (FB + 2 * ly.frameRoom)
      -- made once, and not for every name
      let frames := Frame.sizeTable t gp
      let pf : Platform := { ly.platform (Frame.sizeIn frames) with code := CB }
      -- the stack pointer starts below the globals: the stack ends
      -- `stackRoom` below its page
      -- (the devices do not matter for where it starts: they are checked
      -- below to lie outside the memory)
      match startProgramStack t fp { pf with devices := [] } ly.top with
      | .error e => .error s!"start-up: {repr e}"
      | .ok (_, m0, _) =>
        let lo := Placement.sp ly.top m0.slots / 4096 * 4096 - ly.stackRoom
        -- a device inside the memory would leave start-up no room: say so
        -- here (the check below is the one the theorem needs)
        if ly.devices.any fun d => lo < d.1 + d.2 + 4096 && d.1 < CB then
          .error "a device region overlaps the memory of the executable"
        else
        -- `main` returns to the exit code, in the page below the stack
        match Emit.linkProgram t fp ly.top B CB { pf with floor := lo, halt := lo - 2048 }
            (lo - 2048) with
        | .error e => .error e
        | .ok (ctx, m, mainPtr, c) =>
          if ly.top + Frame.bufEnd gp ≤ FB ∧ ly.top + B ≤ FB ∧
              FB + 2 * ly.frameRoom < 2 ^ t.xlen ∧ FB + 2 * ly.frameRoom ≤ CB then
            if ∀ d ∈ ly.devices, 4096 ≤ d.1 ∧ d.1 + d.2 ≤ 2 ^ t.xlen ∧
                (c.TB + 4 * c.text.length ≤ d.1 ∨ d.1 + d.2 + 4096 ≤ lo) then
              match Emit.elfFile t m c ly.top FB mainPtr.addr lo with
              | .error e => .error e
              | .ok f =>
                .ok { file := f, pf := { pf with floor := lo, halt := lo - 2048 }, top := ly.top, FB := FB, CB := CB,
                      lo := lo, ctx := ctx, mem := m, main := mainPtr, code := c }
            else .error "a device region overlaps the memory of the executable, or is outside \
              the address space"
          else .error "the layout does not fit the address space"
  else .error "the program uses 64-bit integers in registers, which is not supported on this target"

@[csimp] theorem compileCfg_eq_fast : @compileCfg = @compileCfgFast := by
  funext t cp ly
  simp only [compileCfg, compileCfgFast, Frame.sizes_eq_table,
    Stk.startProgram_eq_stack]

/-- Compile a program to an executable for the target `t`: passes 1, 3
and 2, then `compileCfg`. -/
def compile (t : safecc.Target) (prog : Program) (ly : Layout := {}) : Except String Compiled :=
  compileCfg t (Pipeline.toCfgReg prog) ly

/-- Compile a program with run-time checks: an arithmetic operator applied
to operands on which its behaviour is undefined (§6.5p5, §6.5.5p5,
§6.5.5p6, §6.5.7p3, §6.5.7p4) ends the program with `trapStatus`. Passes
1, 3, 2 and 3b, then `compileCfg`. -/
def compileChecked (t : safecc.Target) (prog : Program) (ly : Layout := {}) :
    Except String Compiled :=
  compileCfg t (Pipeline.toCfgChecked t prog) ly

/-- The platform of a compiled program has the devices of the layout, its
room for frames, and memory from the end of the stack. -/
theorem compileCfg_platform {t : safecc.Target} {cp : Cfg.Program} {ly : Layout} {o : Compiled}
    (hc : compileCfg t cp ly = .ok o) :
    o.pf.devices = ly.devices ∧ o.pf.accepts = ly.accepts ∧ o.pf.input = ly.input ∧
      o.pf.frameRoom = ly.frameRoom ∧ o.pf.floor = o.lo ∧ o.top = ly.top := by
  unfold compileCfg at hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  simp only at hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **What `compile` checks and chooses**: when it gives `o`, the passes
succeed one after the other, the linked code and the file are those of `o`,
and the layout has the room that the theorems about the passes ask for
(`Pipeline.toRv_start_correct`, and the bridge to the Sail model). -/
theorem compile_passes {t : safecc.Target} {prog : Program} {ly : Layout} {o : Compiled}
    (hc : compile t prog ly = .ok o) :
    ∃ (prog' : Sel.Program) (prog'' progA progF : Stk.Program),
      Select.supported t (Pipeline.toCfgReg prog) = true ∧
      Pipeline.toAbi t prog = .ok prog' ∧ Stack.trProg t prog' = .ok prog'' ∧
      Agg.trProg t prog'' = .ok progA ∧ Frame.trProg t progA = .ok progF ∧
      Emit.linkProgram t progF o.top (Frame.bufEnd progF) o.CB o.pf o.pf.halt =
        .ok (o.ctx, o.mem, o.main, o.code) ∧
      Emit.elfFile t o.mem o.code o.top o.FB o.main.addr o.lo = .ok o.file ∧
      o.pf.frame = Frame.sizes t progA ∧
      o.top + Frame.bufEnd progA ≤ o.FB ∧ o.top + Frame.bufEnd progF ≤ o.FB ∧
      o.FB + 2 * o.pf.frameRoom < 2 ^ t.xlen ∧ o.FB + 2 * o.pf.frameRoom ≤ o.CB ∧
      o.pf.floor = o.lo := by
  unfold compile compileCfg at hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  rename_i hsup
  split at hc <;> try cases hc
  rename_i ap habi
  split at hc <;> try cases hc
  rename_i kp hstk
  split at hc <;> try cases hc
  rename_i gp hagg
  split at hc <;> try cases hc
  rename_i fp hfr
  simp only at hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  rename_i hl
  split at hc <;> try cases hc
  rename_i hlay
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  rename_i hf
  obtain ⟨hfb, hbuf, hfit, htb⟩ := hlay
  exact ⟨ap, kp, gp, fp, hsup, habi, hstk, hagg, hfr, hl, hf, rfl, hfb, hbuf, hfit, htb, rfl⟩

/-- The layout of a compiled program is at multiples of 16
(`Layout.Aligned`). -/
theorem compile_aligned {t : safecc.Target} {prog : Program} {ly : Layout} {o : Compiled}
    (hc : compile t prog ly = .ok o) :
    o.top % 16 = 0 ∧ o.FB % 16 = 0 ∧ o.pf.frameRoom % 16 = 0 := by
  unfold compile compileCfg at hc
  split at hc <;> try cases hc
  rename_i hly
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  simp only at hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  exact ⟨(Decidable.not_not.1 hly).1, Nat.mul_mod_left _ _, (Decidable.not_not.1 hly).2⟩

/-- As `compileCfg_platform`, for `compile`. -/
theorem compile_platform {t : safecc.Target} {prog : Program} {ly : Layout} {o : Compiled}
    (hc : compile t prog ly = .ok o) :
    o.pf.devices = ly.devices ∧ o.pf.accepts = ly.accepts ∧ o.pf.input = ly.input ∧
      o.pf.frameRoom = ly.frameRoom ∧ o.pf.floor = o.lo ∧ o.top = ly.top :=
  compileCfg_platform hc

/-- **The program and its code are apart.** Let `compileCfg` give `o`, and
let the file `o.file` read as the image `img`. Then

* no page of the image is both writable and executable (`Elf.Image.WX`);
* every instruction the machine `o.cfg` fetches, in any state, is one of
  an executable segment, and no byte of it is in a writable one;
* a step of the machine, from any state, changes the memory in writable
  segments only, so it never changes the code.

`compileCfg_correct` adds that the machine of a program that does not fail
never faults, so it never tries to do otherwise. All this holds for the
strict machine (`τ = true`, which is `o.cfg`), where a misaligned load or
store is no step, and for the one that performs it. -/
theorem compileCfg_wx {t : safecc.Target} {cp : Cfg.Program} {ly : Layout} {o : Compiled}
    {τ : Bool} {img : Rv.Elf.Image} (hc : compileCfg t cp ly = .ok o)
    (hp : Rv.Elf.parse o.file = some img) :
    let L := Rv.eflts ((o.cfg t).withAligned τ)
    img.WX ∧
    (∀ s : Rv.State, ((∃ s', L.step s = .ok s') ∨ (∃ v, L.final s = some v)) →
      (∃ g ∈ img.segs, g.executable ∧ ∀ k < 4, g.has (s.pc + k)) ∧
      ∀ g ∈ img.segs, g.writable → ∀ k < 4, ¬ g.has (s.pc + k)) ∧
    ∀ (s s' : Rv.State) (a : Nat), L.step s = .ok s' → s'.mem a ≠ s.mem a →
      ∃ g ∈ img.segs, g.writable ∧ g.has a := by
  rw [show (o.cfg t).withAligned τ = (o.code.exitCfg t o.ctx
    (Emit.startOf t o.mem o.top o.FB o.main.addr) o.vacant).withAligned τ
    from Rv.Config.strict_withAligned _ τ]
  intro L
  unfold compileCfg at hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  simp only at hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  rename_i ctx' m' p' c hl
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  rename_i f hf
  obtain ⟨img', hp', hi⟩ := Emit.elfFile_spec hf
  dsimp only at hp
  rw [hp] at hp'
  cases hp'
  exact EmitProof.elf_wx (τ := τ) hl hi fun a ha => by
    simpa only [Compiled.vacant, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] using ha

/-- As `compileCfg_wx`, for `compile`: **no page of the executable is both
writable and executable**, the machine fetches its instructions from the
executable segments only, and changes the writable ones only. -/
theorem compile_wx {t : safecc.Target} {prog : Program} {ly : Layout} {o : Compiled}
    {img : Rv.Elf.Image} (hc : compile t prog ly = .ok o) (hp : Rv.Elf.parse o.file = some img) :
    let L := Rv.eflts (o.cfg t)
    img.WX ∧
    (∀ s : Rv.State, ((∃ s', L.step s = .ok s') ∨ (∃ v, L.final s = some v)) →
      (∃ g ∈ img.segs, g.executable ∧ ∀ k < 4, g.has (s.pc + k)) ∧
      ∀ g ∈ img.segs, g.writable → ∀ k < 4, ¬ g.has (s.pc + k)) ∧
    ∀ (s s' : Rv.State) (a : Nat), L.step s = .ok s' → s'.mem a ≠ s.mem a →
      ∃ g ∈ img.segs, g.writable ∧ g.has a :=
  by
    have := compileCfg_wx (τ := true) hc hp
    rwa [Rv.Config.withAligned_true, Compiled.cfg_strict] at this

/-- As `compile_wx`, for the machine that performs misaligned loads and
stores. From a state that no run of the program reaches, that machine has
steps that `o.cfg` does not have; they too fetch from the executable
segments only and change the writable ones only. -/
theorem compile_wx_lax {t : safecc.Target} {prog : Program} {ly : Layout} {o : Compiled}
    {img : Rv.Elf.Image} (hc : compile t prog ly = .ok o) (hp : Rv.Elf.parse o.file = some img) :
    let L := Rv.eflts (o.cfg t).lax
    img.WX ∧
    (∀ s : Rv.State, ((∃ s', L.step s = .ok s') ∨ (∃ v, L.final s = some v)) →
      (∃ g ∈ img.segs, g.executable ∧ ∀ k < 4, g.has (s.pc + k)) ∧
      ∀ g ∈ img.segs, g.writable → ∀ k < 4, ¬ g.has (s.pc + k)) ∧
    ∀ (s s' : Rv.State) (a : Nat), L.step s = .ok s' → s'.mem a ≠ s.mem a →
      ∃ g ∈ img.segs, g.writable ∧ g.has a :=
  compileCfg_wx (τ := false) hc hp

/-- As `compile_wx`, for `compileChecked`. -/
theorem compileChecked_wx {t : safecc.Target} {prog : Program} {ly : Layout} {o : Compiled}
    {img : Rv.Elf.Image} (hc : compileChecked t prog ly = .ok o)
    (hp : Rv.Elf.parse o.file = some img) :
    let L := Rv.eflts (o.cfg t)
    img.WX ∧
    (∀ s : Rv.State, ((∃ s', L.step s = .ok s') ∨ (∃ v, L.final s = some v)) →
      (∃ g ∈ img.segs, g.executable ∧ ∀ k < 4, g.has (s.pc + k)) ∧
      ∀ g ∈ img.segs, g.writable → ∀ k < 4, ¬ g.has (s.pc + k)) ∧
    ∀ (s s' : Rv.State) (a : Nat), L.step s = .ok s' → s'.mem a ≠ s.mem a →
      ∃ g ∈ img.segs, g.writable ∧ g.has a :=
  by
    have := compileCfg_wx (τ := true) hc hp
    rwa [Rv.Config.withAligned_true, Compiled.cfg_strict] at this

/-- As `compile_wx_lax`, for `compileChecked`. -/
theorem compileChecked_wx_lax {t : safecc.Target} {prog : Program} {ly : Layout} {o : Compiled}
    {img : Rv.Elf.Image} (hc : compileChecked t prog ly = .ok o)
    (hp : Rv.Elf.parse o.file = some img) :
    let L := Rv.eflts (o.cfg t).lax
    img.WX ∧
    (∀ s : Rv.State, ((∃ s', L.step s = .ok s') ∨ (∃ v, L.final s = some v)) →
      (∃ g ∈ img.segs, g.executable ∧ ∀ k < 4, g.has (s.pc + k)) ∧
      ∀ g ∈ img.segs, g.writable → ∀ k < 4, ¬ g.has (s.pc + k)) ∧
    ∀ (s s' : Rv.State) (a : Nat), L.step s = .ok s' → s'.mem a ≠ s.mem a →
      ∃ g ∈ img.segs, g.writable ∧ g.has a :=
  compileCfg_wx (τ := false) hc hp

/-- **Passes 4 to 10 and the executable are correct** behind any front
(`Back.Front`): let `compileCfg` give `o` for a graph program that
starts on the platform `o.pf`, with the stack allocation oracle below
`o.top`, and that refines `A` from `a`. Let the file `o.file` read as the
image `img`, and let the machine `o.cfg` start in a state a loader makes
from it. Then the machine does not fail; it calls `exit` exactly when `A`
terminates from `a`, with the same exit status (§5.1.2.2.3) and the
accesses to devices as the trace (§5.1.2.3p6); it runs forever exactly
when `A` does; and its traces are the prefixes of the device events of
`A`. -/
theorem compileCfg_correct {A : LTS} {a : A.S} {t : safecc.Target} {cp : Cfg.Program}
    {ly : Layout} {o : Compiled} {ctx : Ctx Cfg.Graph} {m : Mem} {p : Pointer}
    {img : Rv.Elf.Image} {s : Rv.State}
    (ht : t ∈ safecc.Target.all) (hc : compileCfg t cp ly = .ok o)
    (h : startProgram t cp (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hfront : Back.Front A a (Cfg.lts ctx) (.call mainType (.ptr p) [] [], m))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s) :
    let L := Rv.eflts (o.cfg t)
    L.Safe s ∧
    (∀ v tr, L.Terminates s v tr ↔ ∃ tr0, A.Terminates a v tr0 ∧ deviceEvents o.pf tr0 = tr) ∧
    (A.Diverges a ↔ L.Diverges s) ∧
    (∀ tr, L.Observes s tr ↔ ∃ tr0, A.Observes a tr0 ∧ tr <+: deviceEvents o.pf tr0) := by
  unfold compileCfg at hc
  split at hc <;> try cases hc
  rename_i hly
  split at hc <;> try cases hc
  rename_i hsup
  split at hc <;> try cases hc
  rename_i ap habi
  split at hc <;> try cases hc
  rename_i kp hstk
  split at hc <;> try cases hc
  rename_i gp hagg
  split at hc <;> try cases hc
  rename_i fp hfr
  simp only at hc
  split at hc <;> try cases hc
  rename_i c0 m0 p0 hst
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  rename_i ctx' m' p' c hl
  split at hc <;> try cases hc
  rename_i hlay
  split at hc <;> try cases hc
  rename_i hdev
  split at hc <;> try cases hc
  rename_i f hf
  obtain ⟨hfb, hbuf, hfit, htb⟩ := hlay
  exact Back.toRv_elf_exit_correct (V := Compiled.vacant _) (τ := true) ht hsup habi hstk hagg hfr hl rfl
    hfb hbuf hfit (fun d hd => by
      rcases (hdev d hd).2.2 with h1 | h1
      · exact .inl (Nat.le_trans htb (Nat.le_trans (EmitProof.linkProgram_bases hl).2.2
          (Nat.le_trans (Nat.le_add_right _ _) h1)))
      · exact .inr (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) h1) (Nat.le_max_right _ _))) htb
    (fun a ha hb => by
      simp only [Compiled.vacant, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq]
      dsimp only [Layout.platform] at ha hb ⊢
      exact ⟨by omega, by omega⟩)
    (fun _ => ⟨(Decidable.not_not.1 hly).1, Nat.mul_mod_left _ _, (Decidable.not_not.1 hly).2⟩)
    hf (Nat.le_max_right _ _)
    (fun a ha => by
      have hb := (EmitProof.linkProgram_bases hl).2.2
      simp only [Compiled.vacant, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at ha
      exact ⟨ha.1, Nat.lt_of_lt_of_le ha.2 (Nat.le_trans hb (Nat.le_add_right _ _))⟩)
    h hfront hp hs

/-- **The compiler is correct**, from the core language to the executable.
Let `compile` give `o` for a program on a supported target, let the C
program start (`startProgram`) on the platform `o.pf`, with the stack
allocation oracle below `o.top`, and let it not fail from there. Let the
file `o.file` read as the image `img` (`Elf.parse`), and let the machine
`o.cfg` start in a state a loader makes from it (`EmitProof.Loads`): at
the entry point, with the image's bytes in memory, and any registers.
Then the machine does not fail; it calls `exit` exactly when the C program
terminates, with the C program's exit status (§5.1.2.2.3) and its accesses
to devices as the trace (§5.1.2.3p6); it runs forever exactly when the C
program does; and its traces are the prefixes of the C program's device
events. The devices answer reads as the layout says (`Layout.input`,
through `o.pf` and `o.cfg`); `compile_correct_input` and `compile_timed`
are the theorem for every answer. -/
theorem compile_correct {t : safecc.Target} {prog : Program} {ly : Layout} {o : Compiled}
    {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image} {s : Rv.State}
    (ht : t ∈ safecc.Target.all) (hc : compile t prog ly = .ok o)
    (h : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hsafe : (cLTS ctx).Safe (.call mainType (.ptr p) [] [], m))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s) :
    let L := Rv.eflts (o.cfg t)
    L.Safe s ∧
    (∀ v tr, L.Terminates s v tr ↔
      ∃ tr0, (cLTS ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr0 ∧
        deviceEvents o.pf tr0 = tr) ∧
    ((cLTS ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔ L.Diverges s) ∧
    (∀ tr, L.Observes s tr ↔
      ∃ tr0, (cLTS ctx).Observes (.call mainType (.ptr p) [] [], m) tr0 ∧
        tr <+: deviceEvents o.pf tr0) := by
  obtain ⟨h1, hF⟩ := Pipeline.toCfgReg_correct ht h hsafe
  exact compileCfg_correct ht hc h1 hF hp hs

/-- **The compiler with run-time checks is correct**, from the core
language to the executable. As `compile_correct`, for `compileChecked`
and the checked semantics of the C program (`cChecked`): there an
arithmetic operator applied to operands on which its behaviour is
undefined (§6.5p5, §6.5.5p5, §6.5.5p6, §6.5.7p3, §6.5.7p4) is not a
failure; the program ends with the exit status `trapStatus` and the trace
it has produced. So let the C program not fail in the checked semantics:
every other undefined behaviour is still excluded. Then the machine does
not fail; it calls `exit` exactly when the C program terminates in the
checked semantics, with its exit status, which is `trapStatus` after a
trap, and its accesses to devices as the trace; it runs forever exactly
when the C program does; and its traces are the prefixes of the C
program's device events. -/
theorem compileChecked_correct {t : safecc.Target} {prog : Program} {ly : Layout} {o : Compiled}
    {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image} {s : Rv.State}
    (ht : t ∈ safecc.Target.all) (hc : compileChecked t prog ly = .ok o)
    (h : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hsafe : (cChecked ctx).Safe (.call mainType (.ptr p) [] [], m))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s) :
    let L := Rv.eflts (o.cfg t)
    L.Safe s ∧
    (∀ v tr, L.Terminates s v tr ↔
      ∃ tr0, (cChecked ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr0 ∧
        deviceEvents o.pf tr0 = tr) ∧
    ((cChecked ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔ L.Diverges s) ∧
    (∀ tr, L.Observes s tr ↔
      ∃ tr0, (cChecked ctx).Observes (.call mainType (.ptr p) [] [], m) tr0 ∧
        tr <+: deviceEvents o.pf tr0) := by
  obtain ⟨h1, hF⟩ := Pipeline.toCfgChecked_correct ht h hsafe
  exact compileCfg_correct ht hc h1 hF hp hs

/-! ## Every answer of the devices -/

/-- What `compile` gives, for devices that answer reads with `I`: the same
executable and code, with the platform and the context of that input. -/
def Compiled.withInput (o : Compiled) (I : Rv.Input) : Compiled :=
  { o with pf := o.pf.withInput I, ctx := o.ctx.withInput I }

/-- The machine of the executable for devices that answer with `I`. -/
theorem Compiled.cfg_withInput (t : safecc.Target) (o : Compiled) (I : Rv.Input) :
    (o.withInput I).cfg t = (o.cfg t).withInput I := by
  unfold Compiled.cfg
  exact congrArg Rv.Config.strict <| Pipeline.exitCfg_withInput (c := o.code) (is := Emit.startOf t o.mem o.top o.FB o.main.addr)
    (V := o.vacant) I

/-- **The executable does not depend on what the devices answer.**
`compileCfg` for the layout with another input (`Layout.input`) gives the
same file, code and addresses, with the platform and the context of that
input. -/
theorem compileCfg_withInput {t : safecc.Target} {cp : Cfg.Program} {ly : Layout} {o : Compiled}
    (I : Rv.Input) (hc : compileCfg t cp ly = .ok o) :
    compileCfg t cp { ly with input := I } = .ok (o.withInput I) := by
  unfold compileCfg at hc ⊢
  split at hc <;> try cases hc
  rename_i hly
  have hly' : ¬¬ ({ ly with input := I } : Layout).Aligned := hly
  rw [if_neg hly']
  split at hc <;> try cases hc
  rename_i hsup
  simp only [hsup, ↓reduceIte]
  split at hc <;> try cases hc
  rename_i ap habi
  split at hc <;> try cases hc
  rename_i kp hstk
  split at hc <;> try cases hc
  rename_i gp hagg
  split at hc <;> try cases hc
  rename_i fp hfr
  simp only at hc ⊢
  split at hc <;> try cases hc
  rename_i c0 m0 p0 hst
  generalize hCB : Frame.roundUp 4096 (Frame.roundUp 16 (ly.top + max (Frame.bufEnd gp)
    (Frame.bufEnd fp)) + 2 * ly.frameRoom) = CB at hst hc ⊢
  have hst' := Pipeline.startProgram_withInput (pf := Stk.stackPlatform
    { ly.platform (Frame.sizes t gp) with code := CB, devices := [] } ly.top) I hst
  have e1 : Stk.stackPlatform { ({ ly with input := I } : Layout).platform (Frame.sizes t gp) with
      code := CB, devices := [] } ly.top = (Stk.stackPlatform
        { ly.platform (Frame.sizes t gp) with code := CB, devices := [] } ly.top).withInput I := rfl
  rw [e1, hst']
  simp only
  split at hc <;> try cases hc
  rename_i hov
  simp only [hov]
  split at hc <;> try cases hc
  rename_i ctx' m' p' c hl
  have hl' := Pipeline.linkProgram_withInput I hl
  have e2 : ({ ({ ly with input := I } : Layout).platform (Frame.sizes t gp) with
      code := CB,
      floor := Placement.sp ly.top m0.slots / 4096 * 4096 - ly.stackRoom,
      halt := Placement.sp ly.top m0.slots / 4096 * 4096 - ly.stackRoom - 2048 } : Platform) =
      ({ ly.platform (Frame.sizes t gp) with
        code := CB,
        floor := Placement.sp ly.top m0.slots / 4096 * 4096 - ly.stackRoom,
        halt := Placement.sp ly.top m0.slots / 4096 * 4096 - ly.stackRoom - 2048 } :
          Platform).withInput I := rfl
  rw [e2, hl']
  simp only
  split at hc <;> try cases hc
  rename_i hlay
  simp only [hlay]
  split at hc <;> try cases hc
  rename_i hdev
  simp only [eq_true hdev, ↓reduceIte]
  split at hc <;> try cases hc
  simp only [Bool.false_eq_true, ↓reduceIte, and_self]
  rfl

/-- As `compileCfg_withInput`, for `compile`: the executable of a program
is the same whatever the devices answer. -/
theorem compile_withInput {t : safecc.Target} {prog : Program} {ly : Layout} {o : Compiled}
    (I : Rv.Input) (hc : compile t prog ly = .ok o) :
    compile t prog { ly with input := I } = .ok (o.withInput I) :=
  compileCfg_withInput I hc

/-- The devices of the executable answer as the layout says. -/
theorem compile_input {t : safecc.Target} {prog : Program} {ly : Layout} {o : Compiled}
    (hc : compile t prog ly = .ok o) : o.pf.input = ly.input := by
  have h : compile t prog ly = .ok (o.withInput ly.input) := compile_withInput ly.input hc
  rw [hc] at h
  exact congrArg (fun o : Compiled => o.pf.input) (Except.ok.inj h)

/-- As `compileCfg_withInput`, for `compileChecked`. -/
theorem compileChecked_withInput {t : safecc.Target} {prog : Program} {ly : Layout} {o : Compiled}
    (I : Rv.Input) (hc : compileChecked t prog ly = .ok o) :
    compileChecked t prog { ly with input := I } = .ok (o.withInput I) :=
  compileCfg_withInput I hc

/-- **The compiler is correct, for every answer of the devices**, from
the core language to the executable. Let `compile` give `o` for a program
on a supported target, and let the C program start (`startProgram`) on
the platform `o.pf`, with the stack allocation oracle below `o.top`. The
one file `o.file` serves every input of the devices
(`compile_withInput`). For every input `I` with which the devices may
answer reads of their registers (§6.7.3p7: what a volatile read returns
is unknown to the implementation), let the C program, its device reads
answered by `I`, not fail. Let the file read as the image `img`, and let
the machine `o.cfg` whose devices answer by `I` start in a state a loader
makes from it (`EmitProof.Loads`). Then that machine does not fail; it
calls `exit` exactly when the C program terminates, with the C program's
exit status (§5.1.2.2.3) and its accesses to devices as the trace
(§5.1.2.3p6); it runs forever exactly when the C program does; and its
traces are the prefixes of the C program's device events. -/
theorem compile_correct_input {t : safecc.Target} {prog : Program} {ly : Layout} {o : Compiled}
    {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image} {s : Rv.State}
    (ht : t ∈ safecc.Target.all) (hc : compile t prog ly = .ok o)
    (h : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s) (I : Rv.Input)
    (hsafe : (cLTS (ctx.withInput I)).Safe (.call mainType (.ptr p) [] [], m)) :
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧
    (∀ v tr, L.Terminates s v tr ↔
      ∃ tr0, (cLTS (ctx.withInput I)).Terminates (.call mainType (.ptr p) [] [], m) v tr0 ∧
        deviceEvents o.pf tr0 = tr) ∧
    ((cLTS (ctx.withInput I)).Diverges (.call mainType (.ptr p) [] [], m) ↔ L.Diverges s) ∧
    (∀ tr, L.Observes s tr ↔
      ∃ tr0, (cLTS (ctx.withInput I)).Observes (.call mainType (.ptr p) [] [], m) tr0 ∧
        tr <+: deviceEvents o.pf tr0) := by
  intro L
  have h' := Pipeline.startProgram_withInput (pf := Stk.stackPlatform o.pf o.top) I h
  have := compile_correct (o := o.withInput I) ht (compile_withInput I hc) h' hsafe hp hs
  rw [Compiled.cfg_withInput] at this
  exact this

/-- **The compiler is correct, for a device that changes with time.** As
`compile_correct_input`, with the C program safe for every input of the
devices: let step `k` of the machine of the executable take its device
reads from `J k` (a clock, say). Then there is an input `I` such that,
for every `n`, the `n` steps of that run are those of the machine whose
devices answer by `I` (`Rv.frun_limit`), and the conclusions of
`compile_correct_input` hold for `I`. -/
theorem compile_timed {t : safecc.Target} {prog : Program} {ly : Layout} {o : Compiled}
    {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image} {s : Rv.State}
    (ht : t ∈ safecc.Target.all) (hc : compile t prog ly = .ok o)
    (h : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    (hsafe : ∀ I, (cLTS (ctx.withInput I)).Safe (.call mainType (.ptr p) [] [], m))
    (J : Nat → Rv.Input) :
    ∃ I : Rv.Input,
      let L := Rv.eflts ((o.cfg t).withInput I)
      (∀ n, Rv.trun (o.cfg t) J 0 n s = Rv.frun ((o.cfg t).withInput I) n s) ∧
      L.Safe s ∧
      (∀ v tr, L.Terminates s v tr ↔
        ∃ tr0, (cLTS (ctx.withInput I)).Terminates (.call mainType (.ptr p) [] [], m) v tr0 ∧
          deviceEvents o.pf tr0 = tr) ∧
      ((cLTS (ctx.withInput I)).Diverges (.call mainType (.ptr p) [] [], m) ↔ L.Diverges s) ∧
      (∀ tr, L.Observes s tr ↔
        ∃ tr0, (cLTS (ctx.withInput I)).Observes (.call mainType (.ptr p) [] [], m) tr0 ∧
          tr <+: deviceEvents o.pf tr0) := by
  generalize hI : Rv.limit (o.cfg t) J s = I
  refine ⟨I, fun n => ?_, compile_correct_input ht hc h hp hs I (hsafe I)⟩
  rw [← hI]
  exact (Rv.frun_limit J _ n).symm

end safecc.Compiler
