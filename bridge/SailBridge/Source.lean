-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Exit
import safecc.EndToEndEval

/-!
# From the C source to the Sail model

`compiled_elf_exit` starts from a program of the core language and asks for
every pass of the compiler. This file joins it with the front end and with
the compiler as one function:

* `Loaded`, `InMainMemory`, `BoardDevices`: what the theorems assume of the
  model's platform, in terms of the executable file and the layout alone;
* `compile_sail`: `compiled_elf_exit` for what `compile` gives;
* `runSource_sail`: if `runSource`, a computation on the source file, gives
  an executable and a value `v`, the Sail model with the executable loaded,
  run from its reset, reaches the executable's call of `exit` with `v`;
* `runSource_sail_run`: the whole run, step by step with safecc's machine.

On RV32 the lowering of 64-bit integers (`Front.Wide`) is inside
`runSource`, so nothing is left between the source and the model but the
parser, which gives the syntax tree `runSource` starts from.
-/

set_option autoImplicit false

namespace SailBridge

open_model
open safecc safecc.C safecc.C.Interp safecc.Compiler safecc.Compiler.Pipeline

/-! ## What is assumed of the board -/

/-- **The executable is loaded.** The model's memory holds every byte of the
image `img` of an executable file, and the model's reset address is the
file's entry point. Every other byte of the memory and every integer
register holds anything. -/
structure Loaded (img : safecc.Rv.Elf.Image) (σ : SState) : Prop where
  entry : (σ.read .pc_reset_address).toNat = img.entry
  bytes : ∀ a b, img.mem a = some b → σ.mem a = b.toBitVec

/-- **The executable lies in main memory.** Every byte of the image `img`
lies in a range `[lo, hi)` of the address space that the model's PMA regions
`R` make main memory (`MainAt`: readable, writable and executable), above the
model's devices. The memory may raise an exception for a misaligned access: the
program makes none. -/
def InMainMemory (img : safecc.Rv.Elf.Image) (R : List PMA_Region) : Prop :=
  ∃ lo hi, 201326624 ≤ lo ∧ hi ≤ 2 ^ XLEN ∧ MainAt R lo hi ∧
    ∀ a b, img.mem a = some b → lo ≤ a ∧ a < hi

/-- **The devices of the layout are devices of the model**: the layout has
none, or it has the model's CLINT, with the accesses the CLINT accepts, and
the model may read and write the CLINT (`ClintAt`). -/
inductive BoardDevices (ly : Layout) (R : List PMA_Region) : Prop
  | none : ly.devices = [] → BoardDevices ly R
  | clint : ly.devices = [(clintBase, clintSize)] → ly.accepts = Clint.accepts → ClintAt R →
      BoardDevices ly R

theorem BoardDevices.at_ {ly : Layout} {R : List PMA_Region} (h : BoardDevices ly R) {pf : Platform}
    (hd : pf.devices = ly.devices) (ha : pf.accepts = ly.accepts) : DevicesAt pf R := by
  cases h with
  | none h => exact .none (hd.trans h)
  | clint h1 h2 h3 => exact .clint ⟨hd.trans h1, ha.trans h2⟩ h3

/-! ## The compiler as one function -/

/-- **What `compile` gives runs on the Sail model from its reset.** Let
`compile` give `o` for a program `prog` of the core language, and let the
program start on the platform of `o` and not fail, whatever the devices
answer. Let the model be as `Loaded`, `InMainMemory`, `BoardDevices`,
`ReservationIdle` and `PreReset` say. Then there is an input `I` of the
devices (what the model's CLINT answers, its clock ticking) such that:

* the model resets, and for every `n` it is after `n` iterations of its loop
  (or fewer, where `main` returns to) in a state that agrees with that of
  safecc's machine after as many steps, whose accesses to devices are those
  the model's CLINT has seen (`ClintWrites`);
* that machine, which faults on a misaligned load or store
  (`Rv.Config.strict`), behaves as the C program with the input `I`: it is safe, and
  terminates, diverges and has the traces of the program;
* when the program terminates with the exit status `v`, the model takes the
  trap of the executable's call of `exit` with `v` (`ExitCall`). -/
theorem compile_sail {t : Target} {prog : Program} {ly : Layout} {o : Compiled}
    {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer} {img : safecc.Rv.Elf.Image} {σ : SState}
    (ht : t ∈ Target.all) (hxl : t.xlen = XLEN) (hc : compile t prog ly = .ok o)
    (h : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hsafe : ∀ I, (cLTS (ctx.withInput I)).Safe (.call mainType (.ptr p) [] [], m))
    (himg : safecc.Rv.Elf.parse o.file = some img) (hld : Loaded img σ)
    (hin : InMainMemory img (σ.read .pma_regions)) (hdevs : BoardDevices ly (σ.read .pma_regions))
    (hcr : ReservationIdle) (hp : PreReset σ) :
    ∃ (σ1 : SState) (I : safecc.Rv.Input),
      let is := Emit.startOf t o.mem o.top o.FB o.main.addr
      let V := outside (max 4096 o.pf.floor) (o.code.TB + 4 * o.code.text.length)
      let cfg := (o.code.startCfg t (o.ctx.withInput I) is V).strict
      let L := safecc.Rv.flts cfg
      run (reset ()) σ = .ok ((), σ1) ∧
      (∀ n, ∃ (s' : safecc.Rv.State) (σ' : SState),
        safecc.Rv.frun cfg n (ofSail σ) = .ok s' ∧
        sailLoop o.pf.halt n 0 0 σ1 = .ok σ' ∧ Agree s' σ' ∧ MConfig σ' ∧
        ClintWrites (clintOf σ) s'.events.reverse (clintOf σ')) ∧
      L.Safe (ofSail σ) ∧
      (∀ v tr, L.Terminates (ofSail σ) v tr ↔
        ∃ tr0, (cLTS (ctx.withInput I)).Terminates (.call mainType (.ptr p) [] [], m) v tr0 ∧
          deviceEvents o.pf tr0 = tr) ∧
      ((cLTS (ctx.withInput I)).Diverges (.call mainType (.ptr p) [] [], m) ↔ L.Diverges (ofSail σ)) ∧
      (∀ tr, L.Observes (ofSail σ) tr ↔
        ∃ tr0, (cLTS (ctx.withInput I)).Observes (.call mainType (.ptr p) [] [], m) tr0 ∧
          tr <+: deviceEvents o.pf tr0) ∧
      (∀ v tr0, (cLTS (ctx.withInput I)).Terminates (.call mainType (.ptr p) [] [], m) v tr0 →
        ∃ k i no σ', sailAt 0 0 σ1 k = some (i, no, σ') ∧ ExitCall σ' (o.pf.halt + 4) v ∧
          ClintWrites (clintOf σ) (deviceEvents o.pf tr0) (clintOf σ')) := by
  obtain ⟨prog', prog'', progA, progF, hsup, habi, hstk, hagg, hfr, hl, hf, hpf, hfb, hbuf, hfit, htb, hfl⟩ :=
    compile_passes hc
  obtain ⟨hd, ha, -⟩ := compile_platform hc
  obtain ⟨lo, hi, hlo, hhi, hmain, hin⟩ := hin
  obtain ⟨img', hp', hi'⟩ := Emit.elfFile_spec hf
  rw [himg] at hp'
  cases hp'
  have hH : o.code.halt = o.pf.halt := EmitProof.linkProgram_halt hl
  obtain ⟨-, hen, hle, hhl, -⟩ := Emit.elfImage_entry hi'
  have hma := EmitProof.main_addr hl
  -- the start-up code and the last byte of the text are in the image
  have hlen : 0 < (Emit.startOf t o.mem o.top o.FB o.main.addr).length := by
    simp only [Emit.startOf, Emit.startInstrs, List.length_append, List.length_cons]; omega
  have h1 := (hin _ _ (Emit.elfImage_start hi' hlen (k := 0) (by omega))).1
  have h2 := (hin _ _ (Emit.elfImage_mem hi' (a := o.code.TB + 4 * o.code.text.length - 1) (by omega)
    (by omega))).2
  obtain ⟨σ1, I, hr, hn, hrest⟩ := compiled_elf_exit (τ := true) ht hsup habi hstk hagg hfr hl hpf hfb hbuf hfit htb
    (fun _ => compile_aligned hc) h hsafe
    hxl (hdevs.at_ hd ha) hf (by omega) himg hlo (by omega) (by omega) hhi hmain
    (fun h => by cases h) hcr hp hld.entry hld.bytes
  exact ⟨σ1, I, hr, fun n => by
    obtain ⟨s', σ', h1, -, h3, h4, h5, -, h7⟩ := hn n
    exact ⟨s', σ', h1, h3, h4, h5, h7⟩, hrest⟩

/-! ## The source -/

/-- **From the C source to the Sail model** (C17 §5.1.2.2.3).

Let `runSource` give the executable `o`, the value `v` and the memory `m'`
for a source file: the front end and the compiler accept the file, and by
the semantics of C its `main` returns `v`. This is a computation, and all
that is assumed about the compiler.

Let the file `o.file` read as the image `img`, and take the Sail model of a
RISC-V hart before its reset:
* the image is loaded (`Loaded`), in main memory (`InMainMemory`);
* the devices of the layout are devices of the model (`BoardDevices`);
* the hart is hart 0, with no trigger enabled, no HTIF and no pointer
  masking (`PreReset`), and the function of the model's platform that cancels
  a load reservation does nothing else (`ReservationIdle`).

Then `v` is a value of `int`, the model resets, and after some number `k` of
iterations of its loop, its clock ticking, the hart has taken the trap of the
`ecall` with which the executable calls `exit` (`ExitCall`): `mcause` says
"environment call from M-mode", `mepc` is the address of that `ecall`, `a7`
holds 93, the number of `exit`, and `a0` holds `v`. The model is a function,
so this is the only thing the hart does. Of the CLINT, `msip` and `mtimecmp`
hold what the program's accesses to devices leave (`ClintWrites`).

The run may make no access to a device (`hd`): `runSource` reads the answers of the devices from the layout's input
(`Layout.input`), while the model's CLINT gives its own, and no theorem here ties the two together. A
program without such an access does the same for any answers. -/
theorem runSource_sail {t : Target} {path : String} {tu : Front.Ast.TransUnit} {ly : Layout}
    {fuel d fpFuel : Nat} {o : Compiled} {v : Front.Sem.SV} {m' : Mem} {img : safecc.Rv.Elf.Image}
    {σ : SState}
    (ht : t ∈ Target.all) (hxl : t.xlen = XLEN)
    (h : Front.Sem.runSource t path tu ly fuel d fpFuel = .ok (o, v, m'))
    (himg : safecc.Rv.Elf.parse o.file = some img) (hld : Loaded img σ)
    (hin : InMainMemory img (σ.read .pma_regions)) (hdevs : BoardDevices ly (σ.read .pma_regions))
    (hcr : ReservationIdle) (hp : PreReset σ) (hd : deviceEvents o.pf m'.events.reverse = []) :
    t.dataModel.inRange .int v.toInt ∧
    ∃ σ1, run (reset ()) σ = .ok ((), σ1) ∧
    ∃ k i no σ', sailAt 0 0 σ1 k = some (i, no, σ') ∧ ExitCall σ' (o.pf.halt + 4) v.toInt ∧
      ClintWrites (clintOf σ) (deviceEvents o.pf m'.events.reverse) (clintOf σ') := by
  obtain ⟨prog, ctx, m, p, hc, hst, hv, hrun⟩ := Front.Sem.runSource_core ht h
  obtain ⟨σ1, I, hr, -, -, -, -, -, hex⟩ := compile_sail ht hxl hc hst (fun I => (hrun I (.inr hd)).1) himg hld hin hdevs
    hcr hp
  exact ⟨hv, σ1, hr, hex _ _ (((hrun I (.inr hd)).2.1 _ _).2 ⟨rfl, rfl⟩)⟩

/-- **The run of the model, step by step.** As `runSource_sail`: from its
reset the model runs in step with safecc's machine of the executable, whose
device reads return what the model's CLINT holds. After every number of
steps the two agree on the program counter, the integer registers and the
memory, so the hart goes from instruction to instruction as that machine
does, and it is in the configuration `MConfig`. That machine never fails, terminates with the exit status `v` and the
program's accesses to devices as its trace, with no other, and does not run
forever. As there, the run may make no access to a device (`hd`), since the model's answers are not tied to the
layout's input. -/
theorem runSource_sail_run {t : Target} {path : String} {tu : Front.Ast.TransUnit} {ly : Layout}
    {fuel d fpFuel : Nat} {o : Compiled} {v : Front.Sem.SV} {m' : Mem} {img : safecc.Rv.Elf.Image}
    {σ : SState}
    (ht : t ∈ Target.all) (hxl : t.xlen = XLEN)
    (h : Front.Sem.runSource t path tu ly fuel d fpFuel = .ok (o, v, m'))
    (himg : safecc.Rv.Elf.parse o.file = some img) (hld : Loaded img σ)
    (hin : InMainMemory img (σ.read .pma_regions)) (hdevs : BoardDevices ly (σ.read .pma_regions))
    (hcr : ReservationIdle) (hp : PreReset σ) (hd : deviceEvents o.pf m'.events.reverse = []) :
    ∃ (σ1 : SState) (I : safecc.Rv.Input),
      let is := Emit.startOf t o.mem o.top o.FB o.main.addr
      let V := outside (max 4096 o.pf.floor) (o.code.TB + 4 * o.code.text.length)
      let cfg := (o.code.startCfg t (o.ctx.withInput I) is V).strict
      let L := safecc.Rv.flts cfg
      run (reset ()) σ = .ok ((), σ1) ∧
      (∀ n, ∃ (s' : safecc.Rv.State) (σ' : SState),
        safecc.Rv.frun cfg n (ofSail σ) = .ok s' ∧
        sailLoop o.pf.halt n 0 0 σ1 = .ok σ' ∧ Agree s' σ' ∧ MConfig σ' ∧
        ClintWrites (clintOf σ) s'.events.reverse (clintOf σ')) ∧
      L.Safe (ofSail σ) ∧
      (∀ x tr, L.Terminates (ofSail σ) x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges (ofSail σ) := by
  obtain ⟨prog, ctx, m, p, hc, hst, hv, hrun⟩ := Front.Sem.runSource_core ht h
  obtain ⟨σ1, I, hr, hn, hs, hT, hD, -, -⟩ := compile_sail ht hxl hc hst (fun I => (hrun I (.inr hd)).1) himg hld hin hdevs
    hcr hp
  obtain ⟨-, hterm, hdiv⟩ := hrun I (.inr hd)
  refine ⟨σ1, I, hr, hn, hs, fun x tr => ?_, fun h => hdiv (hD.mpr h)⟩
  rw [hT x tr]
  constructor
  · rintro ⟨tr0, h1, rfl⟩
    obtain ⟨rfl, rfl⟩ := (hterm x tr0).mp h1
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, (hterm _ _).mpr ⟨rfl, rfl⟩, rfl⟩

end SailBridge
