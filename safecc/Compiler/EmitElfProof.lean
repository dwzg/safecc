-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.EmitStart
import safecc.Compiler.EmitElf

/-!
# The executable is correct

A loader reads an executable (`Elf.parse`), puts the bytes of its segments
in memory and starts the machine at its entry point (System V ABI,
"Program Loading"). For the executable of a linked program
(`Emit.elfImage`), such a state (`Loads`) is one that `start_correct`
covers: the entry point is the start-up code, and the memory holds the
code and the start state's bytes (`elf_state`). So the loaded executable
behaves as the source (`elf_correct`).

The registers at the entry point are arbitrary. The machine has data
memory only inside the loaded image, from `lo` to the end of the text: a
load or store elsewhere outside the devices is a fault, and the theorem
shows there is none.
-/

namespace safecc.Compiler.EmitProof

open safecc.C (Ctx Mem Pointer Platform Placement)
open Rv (Instr State)
open Emit (Linked)

/-- A machine state that a loader made from the image `img`: at the entry
point, without events, with the image's bytes in memory. The registers,
and the memory outside the image, are arbitrary. -/
structure Loads (img : Rv.Elf.Image) (s : State) : Prop where
  pc : s.pc = img.entry
  events : s.events = []
  mem : ∀ a b, img.mem a = some b → s.mem a = b

/-- **The loaded executable is a start state.** What `start_correct` asks
of the start-up code and of the machine's state holds for a state loaded
from the executable, when the machine has data memory only inside the
image (`V`) and the image's stack starts at or below the platform's
memory. -/
theorem elf_state {t : safecc.Target} {prog : Stk.Program} {pf : Platform}
    {top B FB CB : Nat} {ctx : Ctx Stk.Graph} {m : Mem} {p : Pointer} {c : Linked}
    {V : Nat → Bool} {H lo : Nat} {img : Rv.Elf.Image} {s : State}
    (hl : Emit.linkProgram t prog top B CB pf H = .ok (ctx, m, p, c))
    (hbuf : top + B ≤ FB) (htb : FB + 2 * pf.frameRoom ≤ CB)
    (hi : Emit.elfImage t m c top FB p.addr lo = .ok img) (hlo : lo ≤ max 4096 pf.floor)
    (hV : ∀ a, V a = false → lo ≤ a ∧ a < c.TB + 4 * c.text.length) (hs : Loads img s) :
    4 * (Emit.startOf t m top FB p.addr).length ≤ H ∧
    (∀ i ∈ Emit.startOf t m top FB p.addr, i.valid t.xlen = true) ∧
    (∀ a, H - 4 * (Emit.startOf t m top FB p.addr).length ≤ a → a < H → V a = true) ∧
    s.pc = H - 4 * (Emit.startOf t m top FB p.addr).length ∧
    (∀ a, V a = false → s.mem a = (Emit.initState m c top FB p.addr).mem a) ∧
    Rv.Loaded (c.startCfg t ctx (Emit.startOf t m top FB p.addr) V) s := by
  obtain ⟨-, -, -, hlink, -, -, -⟩ := linkProgram_ok hl
  have hH : c.halt = H := linkProgram_halt hl
  obtain ⟨-, hen, hle, hhl, hval⟩ := Emit.elfImage_entry hi
  rw [hH] at hen hle hhl
  have hmem : ∀ a, lo ≤ a → a < c.TB + 4 * c.text.length →
      s.mem a = (Emit.initState m c top FB p.addr).mem a := fun a h1 h2 =>
    hs.mem _ _ (Emit.elfImage_mem hi h1 h2)
  refine ⟨hle, hval, fun a _ h2 => ?_, by rw [hs.pc, hen], fun a ha => hmem a (hV a ha).1 (hV a ha).2,
    loaded_start hl (by omega) (fun a h1 h2 => hmem a (by omega) h2) fun j k hj hk => ?_⟩
  · cases hv : V a with
    | true => rfl
    | false => have := (hV a hv).1; omega
  · have := Emit.elfImage_start hi hj hk
    rw [hH] at this
    exact hs.mem _ _ this

/-- **The executable of pass 10 is correct.** Under the hypotheses of
`emit_correct`, let the executable of the linked program
(`Emit.elfImage`) have its stack from `lo`, at or below the platform's
memory, and let the machine have data memory only inside the image. From
any state a loader makes from the executable (`Loads`), the machine that
fetches its instructions from memory behaves as the source: if the source
does not fail, neither does the machine; it reaches the exit code exactly
when the source terminates, with the exit status (§5.1.2.2.3) in `a0` and
the same trace, and otherwise produces the same trace prefixes. -/
theorem elf_correct {t : safecc.Target} {prog : Stk.Program} {pf : Platform}
    {top B FB CB : Nat} {ctx : Ctx Stk.Graph} {m : Mem} {p : Pointer} {c : Linked}
    {V : Nat → Bool} {H lo : Nat} {img : Rv.Elf.Image} {s : State} (ht : t ∈ safecc.Target.all)
    (hl : Emit.linkProgram t prog top B CB pf H = .ok (ctx, m, p, c))
    (hbuf : top + B ≤ FB) (hfit : FB + 2 * pf.frameRoom < 2 ^ t.xlen)
    (hdev : ∀ d ∈ pf.devices, FB + 2 * pf.frameRoom ≤ d.1 ∨ d.1 + d.2 ≤ max 4096 pf.floor)
    (htb : FB + 2 * pf.frameRoom ≤ CB)
    (hram : ∀ a, max 4096 pf.floor ≤ a → a < FB + 2 * pf.frameRoom → V a = false)
    (hi : Emit.elfImage t m c top FB p.addr lo = .ok img) (hlo : lo ≤ max 4096 pf.floor)
    (hV : ∀ a, V a = false → lo ≤ a ∧ a < c.TB + 4 * c.text.length)
    (hsafe : (srcLts ctx).Safe (.call safecc.C.mainType (.int p.addr)
      (((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp
        (.int top)).set Stk.tp (.int FB)) [],
      Stk.initMem m (Placement.sp top m.slots)))
    (hs : Loads img s) :
    let s0 : Stk.State × Raw.Mem := (.call safecc.C.mainType (.int p.addr)
      (((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp
        (.int top)).set Stk.tp (.int FB)) [],
      Stk.initMem m (Placement.sp top m.slots))
    let L := Rv.flts (c.startCfg t ctx (Emit.startOf t m top FB p.addr) V)
    L.Safe s ∧
    (∀ v tr, (srcLts ctx).Terminates s0 v tr ↔ L.Terminates s v tr) ∧
    ((srcLts ctx).Diverges s0 ↔ L.Diverges s) ∧
    (∀ tr, (srcLts ctx).Observes s0 tr ↔ L.Observes s tr) := by
  obtain ⟨hlen, hval, hvac, hpc, hmem, hcode⟩ := elf_state hl hbuf htb hi hlo hV hs
  have := start_correct (τ := false) ht hl hbuf hfit hdev htb hram (fun h => by cases h) rfl hlen
    hval hvac hsafe hpc hs.events hmem (by rw [startCfg_lax]; exact hcode)
  rwa [startCfg_lax] at this

end safecc.Compiler.EmitProof
