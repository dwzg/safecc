-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Map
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
(`top`, `FB`, the text from `TB`) the rest: the code is the trampolines,
at the functions' addresses, and the text (`EmitProof.linkProgram_rom`).
The assumptions that remain are:
- the platform has no device regions (safecc's devices do not correspond
  to the model's yet);
- the model starts in a state that agrees with the machine's initial
  state, in the configuration `MConfig` (the loader and `reset ()`).
-/

set_option autoImplicit false

namespace SailBridge

open Sail Sail.ArchSem LeanRV64D LeanRV64D.Functions
open safecc safecc.C safecc.C.Interp safecc.Compiler safecc.Compiler.Pipeline

/-- The vacant addresses of a machine whose memory is `[lo, hi)`. -/
def outside (lo hi : Nat) : Nat → Bool := fun a => decide (a < lo) || decide (hi ≤ a)

/-- **A compiled program runs on the Sail model as on safecc's machine.**
Under the assumptions of the compiler's theorem (`toRv_correct`), for the
64-bit target and a platform without device regions whose memory
`[lo, hi)` is main memory of the model: if the C program does not fail,
then for every `n` safecc's machine takes `n` steps (or halts earlier)
without a fault, and the Sail model, stepped the same way from a state
that agrees with the machine's initial state, reaches a state that agrees
with the machine's. -/
theorem compiled_agree {t : Target} {prog : Program} {prog' : Sel.Program}
    {prog'' progA progF : Stk.Program} {pf : Platform} {top B FB TB : Nat}
    {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer} {ctx' : Ctx Stk.Graph} {m' : Mem}
    {p' : Pointer} {c : Emit.Linked} {lo hi : Nat} {σ : SState} (ht : t ∈ Target.all)
    (hsup : Select.supported t (toCfgReg prog) = true)
    (habi : toAbi t prog = .ok prog') (hstk : Stack.trProg t prog' = .ok prog'')
    (hagg : Agg.trProg t prog'' = .ok progA) (hfr : Frame.trProg t progA = .ok progF)
    (hl : Emit.linkProgram t progF top B TB pf = .ok (ctx', m', p', c))
    (hpf : pf.frame = Frame.sizes t progA) (hfb : top + Frame.bufEnd progA ≤ FB)
    (hbuf : top + B ≤ FB) (hfit : FB + 2 * pf.frameRoom < 2 ^ t.xlen)
    (htb : FB + 2 * pf.frameRoom ≤ TB)
    (h : startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hsafe : (cLTS ctx).Safe (.call mainType (.ptr p) [] [], m))
    -- the 64-bit target, without devices
    (h64 : t.xlen = 64) (hnodev : pf.devices = [])
    -- the program's memory is main memory of the model
    (hlo : 201326624 ≤ lo) (hfl : lo ≤ max 4096 pf.floor) (hhi : FB + 2 * pf.frameRoom ≤ hi)
    (htext : TB + 4 * c.text.length ≤ hi) (hhi' : hi ≤ 2 ^ 64)
    (hmain : MainAt (σ.read .pma_regions) lo hi)
    -- the model starts as the machine
    (hag : Agree (Emit.initState m' c top FB p'.addr) σ) (hc : MConfig σ) (n : Nat) :
    ∃ s' σ', safecc.Rv.frun (c.cfg t ctx' (outside lo hi)) n (Emit.initState m' c top FB p'.addr) =
        .ok s' ∧ sailRun 0 n σ = .ok σ' ∧ Agree s' σ' ∧ MConfig σ' := by
  have hram : ∀ a, max 4096 pf.floor ≤ a → a < FB + 2 * pf.frameRoom → outside lo hi a = false := by
    intro a h1 h2
    simp only [outside, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  obtain ⟨hs, -⟩ := toRv_correct ht hsup habi hstk hagg hfr hl hpf hfb hbuf hfit
    (by simp [hnodev]) htb hram h hsafe
  obtain ⟨-, hst, -, -, -⟩ := EmitProof.linkProgram_ok hl
  have hplat : ctx'.platform = Stk.stackPlatform pf top := (FrameProof.start_platform hst).1
  have hrun : ∃ s', safecc.Rv.frun (c.cfg t ctx' (outside lo hi)) n
      (Emit.initState m' c top FB p'.addr) = .ok s' := by
    rw [safecc.Rv.frun_flts]
    cases e : (safecc.Rv.flts (c.cfg t ctx' (outside lo hi))).run n
        (Emit.initState m' c top FB p'.addr) with
    | ok s' => exact ⟨s', rfl⟩
    | error f => exact absurd e (hs n f)
  obtain ⟨s', hs'⟩ := hrun
  obtain ⟨σ', hσ, hag', hc'⟩ := frun_agree_main (cfg := c.cfg t ctx' (outside lo hi)) h64 n hag hc
    hmain hlo hhi' (by show ctx'.platform.devices = []; rw [hplat]; exact hnodev)
    (fun a ha => by
      show outside lo hi a = true
      simp only [outside, Bool.or_eq_true, decide_eq_true_eq]; exact ha)
    (fun a ha hr => by
      have := EmitProof.linkProgram_rom hl (by omega) ha hr
      omega)
    hs'
  exact ⟨s', σ', hs', hσ, hag', hc'⟩

end SailBridge
