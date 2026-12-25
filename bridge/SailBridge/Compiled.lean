-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Map
import SailBridge.Reset
import safecc.Compiler.Pipeline

/-!
# Compiled programs on the Sail model

The compiler's theorem (`safecc.Compiler.Pipeline.toRv_correct`) is about safecc's
RISC-V machine: a compiled program runs on it without a fault and behaves
as the C program. The run theorem of the bridge (`frun_agree_main`) takes
a run of that machine to the Sail model. This file joins the two.

The machine is the one with memory in `[lo, hi)` only, a range of main
memory of the model above its devices. The platform's floor
(`Platform.floor`) puts the program's objects there, and the layout
(`top`, `FB`, the code from `CB`) the rest: the code is the trampolines,
at the functions' addresses, and the text (`EmitProof.linkProgram_rom`).
`compiled_agree` starts the model at `main`, in a state that agrees with
the machine's (`Emit.initState`) in the configuration `MConfig`.
`compiled_reset_agree` starts it where a platform does: before `reset ()`,
with the program and its start-up code in memory, the reset address at
the start-up code, and any integer registers. The compiler's theorem for
that start (`toRv_start_correct`) and the model's reset (`run_reset`) give
the rest.

The platform's devices are devices of the model (`DevicesOk`): it has no
device regions, or its device is the model's CLINT. In the second case
the program's volatile accesses to the CLINT's registers are loads and
stores of the model's CLINT, the values the machine reads are the
registers' values, and at the end the registers hold what the machine's
events leave (`AgreeDev.clint`). From reset, the CLINT's state at the start
is the one before the reset (`clintOf σ`).

The assumptions that remain are:
- the layout may be any, so safecc's machine here is the one that performs
  misaligned accesses, and the model's memory permits them
  (`MisalignedAt`). `SailBridge.Clock` also has the machine that faults on
  them, for a layout at multiples of 16, and `SailBridge.Source`, for the
  layouts the compiler chooses, needs nothing of the kind;
- the platform's devices are none or the CLINT (`DevicesOk`), below the
  program's memory; the model's clock does not tick between the steps
  (`sailRun` steps `try_step` alone), so `mtime` changes only when the
  program writes it (`SailBridge.Clock` has the theorems with the clock
  ticking);
- before the reset, the model's state satisfies `PreReset`, and the
  reservation extern leaves the state alone (`ReservationIdle`).
-/

set_option autoImplicit false

namespace SailBridge

open_model
open safecc safecc.C safecc.C.Interp safecc.Compiler safecc.Compiler.Pipeline

/-- The devices of the platform with the stack placement are the
platform's. -/
theorem DevicesOk.stack {c0 : Clint} {pf : Platform} {R : List PMA_Region} (h : DevicesOk c0 pf R)
    (top : Nat) : DevicesOk c0 (Stk.stackPlatform pf top) R := by
  cases h with
  | none h0 => exact .none h0
  | clint hcl hat => exact .clint ⟨hcl.devices, hcl.accepts, hcl.input⟩ hat

/-- The device regions of the platform with the stack placement are the
platform's. -/
theorem DevicesAt.stack {pf : Platform} {R : List PMA_Region} (h : DevicesAt pf R)
    (top : Nat) : DevicesAt (Stk.stackPlatform pf top) R := by
  cases h with
  | none h0 => exact .none h0
  | clint hcl hat => exact .clint ⟨hcl.devices, hcl.accepts⟩ hat

/-- The device regions the bridge covers end below any floor above the
model's devices: the compiler's theorem asks that they do not meet the
program's memory. -/
theorem DevicesAt.below {pf : Platform} {R : List PMA_Region} (h : DevicesAt pf R)
    (x : Nat) {fl : Nat} (hfl : 201326624 ≤ fl) : ∀ d ∈ pf.devices, x ≤ d.1 ∨ d.1 + d.2 ≤ fl := by
  cases h with
  | none h0 => simp [h0]
  | clint hcl hat =>
    intro d hd
    rw [hcl.devices, List.mem_singleton] at hd
    subst hd
    have e1 : clintBase = 33554432 := rfl
    have e2 : clintSize = 49152 := rfl
    right
    show clintBase + clintSize ≤ fl
    omega

theorem DevicesOk.below {c0 : Clint} {pf : Platform} {R : List PMA_Region} (h : DevicesOk c0 pf R)
    (x : Nat) {fl : Nat} (hfl : 201326624 ≤ fl) : ∀ d ∈ pf.devices, x ≤ d.1 ∨ d.1 + d.2 ≤ fl :=
  h.at_.below x hfl

/-- The vacant addresses of a machine whose memory is `[lo, hi)`. -/
def outside (lo hi : Nat) : Nat → Bool := fun a => decide (a < lo) || decide (hi ≤ a)

/-- **A compiled program runs on the Sail model as on safecc's machine.**
Under the assumptions of the compiler's theorem (`toRv_correct`), for the
target of the width `XLEN` and a platform whose devices are devices of the model
(`DevicesOk`: none, or the CLINT) and whose memory `[lo, hi)` is main
memory of the model: if the C program does not fail,
then for every `n` safecc's machine takes `n` steps (or halts earlier)
without a fault, and the Sail model, stepped the same way from a state
that agrees with the machine's initial state, reaches a state that agrees
with the machine's. -/
theorem compiled_agree {t : Target} {prog : Program} {prog' : Sel.Program}
    {prog'' progA progF : Stk.Program} {pf : Platform} {top B FB CB : Nat}
    {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer} {ctx' : Ctx Stk.Graph} {m' : Mem}
    {p' : Pointer} {c : Emit.Linked} {lo hi H : Nat} {σ : SState} {c0 : Clint} (ht : t ∈ Target.all)
    (hsup : Select.supported t (toCfgReg prog) = true)
    (habi : toAbi t prog = .ok prog') (hstk : Stack.trProg t prog' = .ok prog'')
    (hagg : Agg.trProg t prog'' = .ok progA) (hfr : Frame.trProg t progA = .ok progF)
    (hl : Emit.linkProgram t progF top B CB pf H = .ok (ctx', m', p', c))
    (hpf : pf.frame = Frame.sizes t progA) (hfb : top + Frame.bufEnd progA ≤ FB)
    (hbuf : top + B ≤ FB) (hfit : FB + 2 * pf.frameRoom < 2 ^ t.xlen)
    (htb : FB + 2 * pf.frameRoom ≤ CB)
    (h : startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hsafe : (cLTS ctx).Safe (.call mainType (.ptr p) [] [], m))
    -- the target of this width; no devices, or the CLINT
    (hxl : t.xlen = XLEN) (hdevs : DevicesOk c0 pf (σ.read .pma_regions))
    -- the program's memory is main memory of the model
    (hlo : 201326624 ≤ lo) (hfl : lo ≤ max 4096 pf.floor) (hhi : FB + 2 * pf.frameRoom ≤ hi)
    (htext : c.TB + 4 * c.text.length ≤ hi) (hhi' : hi ≤ 2 ^ XLEN)
    (hmain : MainAt (σ.read .pma_regions) lo hi) (hmis : MisalignedAt (σ.read .pma_regions) lo hi)
    -- the model starts as the machine
    (hag : AgreeDev c0 (Emit.initState m' c top FB p'.addr) σ) (hc : MConfig σ) (n : Nat) :
    ∃ s' σ', safecc.Rv.frun (c.cfg t ctx' (outside lo hi)) n (Emit.initState m' c top FB p'.addr) =
        .ok s' ∧ sailRun H n σ = .ok σ' ∧ AgreeDev c0 s' σ' ∧ MConfig σ' := by
  have hram : ∀ a, max 4096 pf.floor ≤ a → a < FB + 2 * pf.frameRoom → outside lo hi a = false := by
    intro a h1 h2
    simp only [outside, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  obtain ⟨hs, -⟩ := toRv_correct ht hsup habi hstk hagg hfr hl hpf hfb hbuf hfit
    (hdevs.below _ (by omega)) htb hram h hsafe
  obtain ⟨-, hst, -, -, -, -, -⟩ := EmitProof.linkProgram_ok hl
  have hH : c.halt = H := EmitProof.linkProgram_halt hl
  have hplat : ctx'.platform = Stk.stackPlatform pf top := (FrameProof.start_platform hst).1
  have hrun : ∃ s', safecc.Rv.frun (c.cfg t ctx' (outside lo hi)) n
      (Emit.initState m' c top FB p'.addr) = .ok s' := by
    rw [safecc.Rv.frun_flts]
    cases e : (safecc.Rv.flts (c.cfg t ctx' (outside lo hi))).run n
        (Emit.initState m' c top FB p'.addr) with
    | ok s' => exact ⟨s', rfl⟩
    | error f => exact absurd e (hs n f)
  obtain ⟨s', hs'⟩ := hrun
  obtain ⟨σ', hσ, hag', hc'⟩ := frun_agree_main (cfg := c.cfg t ctx' (outside lo hi)) hxl n hag hc
    hmain hlo hhi' (by show DevicesOk c0 ctx'.platform _; rw [hplat]; exact hdevs.stack top)
    (fun a ha => by
      show outside lo hi a = true
      simp only [outside, Bool.or_eq_true, decide_eq_true_eq]; exact ha)
    (fun a ha hr => by
      have hma := EmitProof.main_addr hl
      have := EmitProof.linkProgram_rom hl ha hr
      omega)
    (fun _ => hmis) hs'
  exact ⟨s', σ', hs', hH ▸ hσ, hag', hc'⟩

/-! ## From reset -/

/-- safecc's machine state for a model state before its reset: at the
reset address, with the model's integer registers and memory, and no
events. -/
def ofSail (σ : SState) : safecc.Rv.State :=
  { pc := (σ.read .pc_reset_address).toNat
    regs := fun r => (σ.getX r.val).toNat
    mem := fun a => UInt8.ofBitVec (σ.mem a)
    events := [] }

theorem ofSail_regs (σ : SState) : RegsAgree (ofSail σ) σ := by
  intro i
  show _ = if i = 0 then 0 else (σ.getX i.val).toNat
  split
  · rename_i h; subst h; rfl
  · rfl

/-- **A compiled program runs on the Sail model from reset.** Under the
assumptions of the compiler's theorem with the start-up code
(`toRv_start_correct`), for the target of the width `XLEN` and a platform whose
devices are devices of the model (`DevicesOk`: none, or the CLINT with
its registers as they are before the reset): let `[lo, hi)` be main
memory of the model that holds the
start-up code, which ends at `H` below the platform's memory, and, from
the lowest address of an object to `E`, the bytes of the program's start
state (`Emit.initState`: its objects and its code). safecc's machine has
data memory between these two addresses only. Let the model's reset
address be the start-up code, in a state that satisfies `PreReset`, with
any integer registers. If the C program does not fail, then for every `n`
safecc's machine, started at the start-up code with the model's registers
and memory, takes `n` steps (or halts earlier, at `H`) without a fault,
and the model, reset and then stepped the same way, reaches a state that
agrees with the machine's. What the machine does is what the C program
does (`toRv_start_correct`). -/
theorem compiled_reset_agree {t : Target} {prog : Program} {prog' : Sel.Program}
    {prog'' progA progF : Stk.Program} {pf : Platform} {top B FB CB : Nat}
    {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer} {ctx' : Ctx Stk.Graph} {m' : Mem}
    {p' : Pointer} {c : Emit.Linked} {lo hi E H : Nat} {is : List safecc.Rv.Instr} {σ : SState}
    (ht : t ∈ Target.all)
    (hsup : Select.supported t (toCfgReg prog) = true)
    (habi : toAbi t prog = .ok prog') (hstk : Stack.trProg t prog' = .ok prog'')
    (hagg : Agg.trProg t prog'' = .ok progA) (hfr : Frame.trProg t progA = .ok progF)
    (hl : Emit.linkProgram t progF top B CB pf H = .ok (ctx', m', p', c))
    (hpf : pf.frame = Frame.sizes t progA) (hfb : top + Frame.bufEnd progA ≤ FB)
    (hbuf : top + B ≤ FB) (hfit : FB + 2 * pf.frameRoom < 2 ^ t.xlen)
    (htb : FB + 2 * pf.frameRoom ≤ CB)
    (h : startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hsafe : (cLTS ctx).Safe (.call mainType (.ptr p) [] [], m))
    -- the target of this width; no devices, or the CLINT
    (hxl : t.xlen = XLEN) (hdevs : DevicesOk (clintOf σ) pf (σ.read .pma_regions))
    -- the start-up code, in main memory of the model
    (his : is = Emit.startOf t m' top FB p'.addr) (hlen : 4 * is.length ≤ H)
    (hval : ∀ i ∈ is, i.valid t.xlen = true)
    (hlo : 201326624 ≤ lo) (hsb : lo ≤ H - 4 * is.length)
    -- the program's memory is main memory of the model
    (hhi : FB + 2 * pf.frameRoom ≤ E) (htext : c.TB + 4 * c.text.length ≤ E) (hE : E ≤ hi)
    (hhi' : hi ≤ 2 ^ XLEN)
    (hmain : MainAt (σ.read .pma_regions) lo hi) (hmis : MisalignedAt (σ.read .pma_regions) lo hi)
    -- the model before its reset: the program is loaded
    (hcr : ReservationIdle) (hp : PreReset σ)
    (hentry : (σ.read .pc_reset_address).toNat = H - 4 * is.length)
    (hmem : ∀ a, max 4096 pf.floor ≤ a → a < E →
      σ.mem a = ((Emit.initState m' c top FB p'.addr).mem a).toBitVec)
    (hstart : ∀ j k (hj : j < is.length), k < 4 →
      σ.mem (H - 4 * is.length + 4 * j + k) = (is[j].bytes.getD k 0).toBitVec)
    (n : Nat) :
    ∃ s' σ1 σ', safecc.Rv.frun (c.startCfg t ctx' is (outside (max 4096 pf.floor) E)) n
        (ofSail σ) = .ok s' ∧
      run (reset ()) σ = .ok ((), σ1) ∧ sailRun H n σ1 = .ok σ' ∧ AgreeDev (clintOf σ) s' σ' ∧
        MConfig σ' := by
  obtain ⟨-, hst, -, -, -, hH4, hHlt⟩ := EmitProof.linkProgram_ok hl
  have hH : c.halt = H := EmitProof.linkProgram_halt hl
  have hplat : ctx'.platform = Stk.stackPlatform pf top := (FrameProof.start_platform hst).1
  have hram : ∀ a, max 4096 pf.floor ≤ a → a < FB + 2 * pf.frameRoom →
      outside (max 4096 pf.floor) E a = false := by
    intro a h1 h2
    simp only [outside, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hvac : ∀ a, H - 4 * is.length ≤ a → a < H → outside (max 4096 pf.floor) E a = true := by
    intro a _ h2
    simp only [outside, Bool.or_eq_true, decide_eq_true_eq]
    omega
  -- safecc's machine runs
  have hm : ∀ a, outside (max 4096 pf.floor) E a = false →
      (ofSail σ).mem a = (Emit.initState m' c top FB p'.addr).mem a := by
    intro a ha
    simp only [outside, Bool.or_eq_false_iff, decide_eq_false_iff_not] at ha
    show UInt8.ofBitVec (σ.mem a) = _
    rw [hmem a (by omega) (by omega)]
  have hcode : safecc.Rv.Loaded (c.startCfg t ctx' is (outside (max 4096 pf.floor) E))
      (ofSail σ) :=
    EmitProof.loaded_start hl (by omega)
      (fun a h1 h2 => by
        show UInt8.ofBitVec (σ.mem a) = _
        rw [hmem a h1 (by omega)])
      (fun j k hj hk => by
        show UInt8.ofBitVec (σ.mem _) = _
        rw [hstart j k hj hk])
  obtain ⟨hs, -⟩ := toRv_start_correct (τ := false) ht hsup habi hstk hagg hfr hl hpf hfb hbuf hfit
    (hdevs.below _ (by have := EmitProof.main_addr hl; omega)) htb hram (fun h => by cases h) his hlen
    hval hvac h hsafe hentry rfl hm hcode
  rw [EmitProof.startCfg_lax] at hs
  have hrun : ∃ s', safecc.Rv.frun (c.startCfg t ctx' is (outside (max 4096 pf.floor) E)) n
      (ofSail σ) = .ok s' := by
    rw [safecc.Rv.frun_flts]
    cases e : (safecc.Rv.flts (c.startCfg t ctx' is (outside (max 4096 pf.floor) E))).run n
        (ofSail σ) with
    | ok s' => exact ⟨s', rfl⟩
    | error f => exact absurd e (hs n f)
  obtain ⟨s', hs'⟩ := hrun
  -- the model resets, then runs alike
  obtain ⟨σ1, hr, hc, hag, hR⟩ := reset_agree (c0 := clintOf σ) hcr hp (ofSail_regs σ) rfl
    (fun a => rfl) rfl
  obtain ⟨σ', hσ, hag', hc'⟩ := frun_agree_main
    (cfg := c.startCfg t ctx' is (outside (max 4096 pf.floor) E)) hxl n hag hc
    (hR ▸ hmain) hlo hhi' (by show DevicesOk _ ctx'.platform _; rw [hplat, hR]; exact hdevs.stack top)
    (fun a ha => by
      show outside (max 4096 pf.floor) E a = true
      simp only [outside, Bool.or_eq_true, decide_eq_true_eq]
      omega)
    (fun a ha hr => by
      have hr' : (decide (c.halt - 4 * is.length ≤ a ∧ a < c.halt - 4 * is.length + 4 * is.length) ||
          c.rom a) = true := hr
      rw [hH] at hr'
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hr'
      rcases hr' with h1 | h1
      · have := EmitProof.main_addr hl
        omega
      · have hma := EmitProof.main_addr hl
        have := EmitProof.linkProgram_rom hl ha h1
        omega)
    (fun _ => hR ▸ hmis) hs'
  have hhalt : (c.startCfg t ctx' is (outside (max 4096 pf.floor) E)).halt = H := hH
  exact ⟨s', σ1, σ', hs', hr, hhalt ▸ hσ, hag', hc'⟩

/-- **A compiled executable runs on the Sail model from reset.** Under the
assumptions of the compiler's theorem (`toRv_correct`), for the
target of the width `XLEN` and a platform whose devices are devices of the model
(`DevicesOk`: none, or the CLINT with its registers as they are before
the reset): let `f` be the executable
of the linked program (`Emit.elfFile`), with its stack from `sb`, at or
below the platform's memory, and let `f` read as the image `img`
(`Elf.parse`). Let `[lo, hi)` be main memory of the model that holds the
image, let the model's memory hold the image's bytes and its reset
address be the image's entry point, in a state that satisfies `PreReset`,
with any integer registers. If the C program does not fail, then for
every `n` safecc's machine, started at the entry point with the model's
registers and memory, takes `n` steps (or halts earlier, at the exit
code) without a fault, and the model, reset and then stepped the same
way, reaches a state that agrees with the machine's. What the machine
does is what the C program does (`toRv_elf_correct`). -/
theorem compiled_elf_agree {t : Target} {prog : Program} {prog' : Sel.Program}
    {prog'' progA progF : Stk.Program} {pf : Platform} {top B FB CB : Nat}
    {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer} {ctx' : Ctx Stk.Graph} {m' : Mem}
    {p' : Pointer} {c : Emit.Linked} {lo hi H sb : Nat} {f : List UInt8}
    {img : safecc.Rv.Elf.Image} {σ : SState} (ht : t ∈ Target.all)
    (hsup : Select.supported t (toCfgReg prog) = true)
    (habi : toAbi t prog = .ok prog') (hstk : Stack.trProg t prog' = .ok prog'')
    (hagg : Agg.trProg t prog'' = .ok progA) (hfr : Frame.trProg t progA = .ok progF)
    (hl : Emit.linkProgram t progF top B CB pf H = .ok (ctx', m', p', c))
    (hpf : pf.frame = Frame.sizes t progA) (hfb : top + Frame.bufEnd progA ≤ FB)
    (hbuf : top + B ≤ FB) (hfit : FB + 2 * pf.frameRoom < 2 ^ t.xlen)
    (htb : FB + 2 * pf.frameRoom ≤ CB)
    (h : startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hsafe : (cLTS ctx).Safe (.call mainType (.ptr p) [] [], m))
    -- the target of this width; no devices, or the CLINT
    (hxl : t.xlen = XLEN) (hdevs : DevicesOk (clintOf σ) pf (σ.read .pma_regions))
    -- the executable
    (hf : Emit.elfFile t m' c top FB p'.addr sb = .ok f) (hsb : sb ≤ max 4096 pf.floor)
    (himg : safecc.Rv.Elf.parse f = some img)
    -- the image is in main memory of the model
    (hlo : 201326624 ≤ lo) (hent : lo ≤ img.entry)
    (htext : c.TB + 4 * c.text.length ≤ hi) (hhi' : hi ≤ 2 ^ XLEN)
    (hmain : MainAt (σ.read .pma_regions) lo hi) (hmis : MisalignedAt (σ.read .pma_regions) lo hi)
    -- the model before its reset: the image is loaded
    (hcr : ReservationIdle) (hp : PreReset σ)
    (hentry : (σ.read .pc_reset_address).toNat = img.entry)
    (hld : ∀ a b, img.mem a = some b → σ.mem a = b.toBitVec)
    (n : Nat) :
    ∃ s' σ1 σ', safecc.Rv.frun (c.startCfg t ctx' (Emit.startOf t m' top FB p'.addr)
        (outside (max 4096 pf.floor) (c.TB + 4 * c.text.length))) n (ofSail σ) = .ok s' ∧
      run (reset ()) σ = .ok ((), σ1) ∧ sailRun H n σ1 = .ok σ' ∧ AgreeDev (clintOf σ) s' σ' ∧
        MConfig σ' := by
  obtain ⟨img', hp', hi'⟩ := Emit.elfFile_spec hf
  rw [himg] at hp'
  cases hp'
  obtain ⟨-, -, -, hlink, -, -, -⟩ := EmitProof.linkProgram_ok hl
  have hH : c.halt = H := EmitProof.linkProgram_halt hl
  have hbs := (EmitProof.linkProgram_bases hl).2.2
  obtain ⟨-, hen, hle, hhl, hval⟩ := Emit.elfImage_entry hi'
  rw [hH] at hen hle hhl
  exact compiled_reset_agree ht hsup habi hstk hagg hfr hl hpf hfb hbuf hfit htb h hsafe hxl hdevs
    (E := c.TB + 4 * c.text.length) (hi := hi) rfl hle hval hlo (hen ▸ hent) (by omega)
    (Nat.le_refl _) htext hhi' hmain hmis hcr hp (hentry.trans hen)
    (fun a h1 h2 => hld _ _ (Emit.elfImage_mem hi' (by omega) h2))
    (fun j k hj hk => hld _ _ (by
      have := Emit.elfImage_start hi' hj hk
      rw [hH] at this
      exact this)) n

end SailBridge
