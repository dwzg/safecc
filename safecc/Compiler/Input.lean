-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Pipeline
import safecc.Rv.Timed

/-!
# The compiler's theorem for devices that change with time

The compiler's theorem (`toRv_correct`) is stated for a platform, whose
input answers the reads of device registers as a function of the device
events so far. Two facts make it a statement about devices whose answers
depend on time as well, such as a clock:
- the compiled code does not depend on the platform's input
  (`linkProgram_withInput`): start-up and linking never consult it, so one
  executable serves every input. What a volatile read returns is unknown
  to the implementation (C17 §6.7.3p7);
- a run of the machine in which every step has its own input is the run
  of the machine with one input, for every number of steps
  (`Rv.frun_limit`).

`toRv_timed` and `toRv_start_timed` join them: if the C program is safe
for every input, then the machine with a device that changes with time
runs as the machine of some platform input does, and for that input the
conclusions of `toRv_correct` hold. So the run with the clock is free of
faults, and what the machine does is what the C program does when its
device reads return what the clock returned. `toRv_elf_exit_input` and
`toRv_elf_exit_timed` are the same for the process a loader makes from
the ELF file, which calls `exit`; `compile_correct_input` and
`compile_timed` (`safecc.Compiler.Compile`), for `compile`.
-/

namespace safecc.Compiler.Pipeline

open safecc.C safecc.C.Interp safecc.Compiler

/-- Start-up does not consult the platform's input. -/
theorem startup_withInput (dm : DataModel) (xlen : Nat) (cs : List CompositeDef) (gs : List GlobalVar)
    (fs : List Ident) (pf : Platform) (I : List Event → Nat → Nat → Int) :
    startup dm xlen cs gs fs (pf.withInput I) = startup dm xlen cs gs fs pf := rfl

/-- Start-up with another input: the same memory and pointer to `main`,
and the context with that input. -/
theorem startProgram_withInput {B : Type} {t : safecc.Target} {prog : Prog B} {pf : Platform}
    {ctx : Ctx B} {m : Mem} {p : Pointer} (I : List Event → Nat → Nat → Int)
    (h : startProgram t prog pf = .ok (ctx, m, p)) :
    startProgram t prog (pf.withInput I) = .ok (ctx.withInput I, m, p) := by
  have e : startProgram t prog (pf.withInput I) =
      (startProgram t prog pf).map fun r => (r.1.withInput I, r.2.1, r.2.2) := by
    simp only [startProgram, initProgram, startup_withInput, bind, Except.bind]
    cases startup t.dataModel t.xlen prog.composites prog.globals (prog.funs.map (·.name)) pf with
    | error e => rfl
    | ok r =>
      show (match List.lookup prog.main r.funPtrs with | some mp => _ | x => _) =
        Except.map _ (match List.lookup prog.main r.funPtrs with | some mp => _ | x => _)
      cases List.lookup prog.main r.funPtrs <;> rfl
  rw [e, h]
  rfl

/-- **The compiled code does not depend on the platform's input.**
Linking for the platform with another input succeeds with the same memory
and the same code. -/
theorem linkProgram_withInput {t : safecc.Target} {prog : Stk.Program} {top B CB H : Nat} {pf : Platform}
    {ctx : Ctx Stk.Graph} {m : Mem} {p : Pointer} {c : Emit.Linked} (I : List Event → Nat → Nat → Int)
    (h : Emit.linkProgram t prog top B CB pf H = .ok (ctx, m, p, c)) :
    Emit.linkProgram t prog top B CB (pf.withInput I) H = .ok (ctx.withInput I, m, p, c) := by
  obtain ⟨hc, hst, hf, hlk, hsp, hH4, hHlt⟩ := EmitProof.linkProgram_ok h
  have hst' : startProgram t prog (Stk.stackPlatform (pf.withInput I) top) = .ok (ctx.withInput I, m, p) :=
    startProgram_withInput (pf := Stk.stackPlatform pf top) I hst
  have hc' : Emit.check t prog B (pf.withInput I).frame = .ok () := hc
  have hf' : Emit.funsHigh (ctx.withInput I) CB = true := hf
  have hlk' : Emit.link t (ctx.withInput I) (fun id => m.slots[id]?.map (·.base)) CB H = .ok c := hlk
  have hfl : (pf.withInput I).floor = pf.floor := rfl
  unfold Emit.linkProgram
  simp only [bind, Except.bind, pure, Except.pure, hc', hst', hf', hlk', hfl, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  have h1 : ¬ Placement.sp top m.slots < max 4096 pf.floor := by omega
  have h2 : (H % 4 != 0 || decide (max 4096 pf.floor ≤ H)) = false := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]
    omega
  simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]

/-- **Passes 1 to 10, for a device that changes with time.** Under the
hypotheses of `toRv_correct`, with the C program safe for every input of
the platform: let step `k` of the machine take its device reads from
`J k`. Then there is an input `I` such that, for every `n`, the `n` steps
of that run are those of the machine whose platform has the input `I`, and
the conclusions of `toRv_correct` hold for that platform. -/
theorem toRv_timed {t : safecc.Target} {prog : Program} {prog' : Sel.Program}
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
    (hsafe : ∀ I, (cLTS (ctx.withInput I)).Safe (.call mainType (.ptr p) [] [], m))
    (J : Nat → Rv.Input) :
    ∃ I : Rv.Input,
      let r0 := Emit.initState m' c top FB p'.addr
      let L := Rv.flts (c.cfg t (ctx'.withInput I) V)
      (∀ n, Rv.trun (c.cfg t ctx' V) J 0 n r0 = Rv.frun (c.cfg t (ctx'.withInput I) V) n r0) ∧
      L.Safe r0 ∧
      (∀ v tr, L.Terminates r0 v tr ↔
        ∃ tr0, (cLTS (ctx.withInput I)).Terminates (.call mainType (.ptr p) [] [], m) v tr0 ∧
          deviceEvents pf tr0 = tr) ∧
      ((cLTS (ctx.withInput I)).Diverges (.call mainType (.ptr p) [] [], m) ↔ L.Diverges r0) ∧
      (∀ tr, L.Observes r0 tr ↔
        ∃ tr0, (cLTS (ctx.withInput I)).Observes (.call mainType (.ptr p) [] [], m) tr0 ∧
          tr <+: deviceEvents pf tr0) := by
  generalize hI : Rv.limit (c.cfg t ctx' V) J (Emit.initState m' c top FB p'.addr) = I
  refine ⟨I, fun n => ?_, ?_⟩
  · rw [← hI]
    exact (Rv.frun_limit (cfg := c.cfg t ctx' V) J _ n).symm
  · exact toRv_correct (pf := pf.withInput I) (ctx := ctx.withInput I) (ctx' := ctx'.withInput I) ht hsup
      habi hstk hagg hfr (linkProgram_withInput I hl) hpf hfb hbuf hfit hdev htb hram
      (startProgram_withInput (pf := Stk.stackPlatform pf top) I h) (hsafe I)

/-- **Passes 1 to 10 with the start-up code, for a device that changes
with time**: `toRv_timed` for the machine that starts at the start-up
code, under the hypotheses of `toRv_start_correct`. -/
theorem toRv_start_timed {t : safecc.Target} {prog : Program} {prog' : Sel.Program}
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
    (hsafe : ∀ I, (cLTS (ctx.withInput I)).Safe (.call mainType (.ptr p) [] [], m))
    {s : Rv.State} (hpc : s.pc = H - 4 * is.length) (hev : s.events = [])
    (hmem : ∀ a, V a = false → s.mem a = (Emit.initState m' c top FB p'.addr).mem a)
    (hcode : Rv.Loaded (c.startCfg t ctx' is V) s)
    (J : Nat → Rv.Input) :
    ∃ I : Rv.Input,
      let L := Rv.flts ((c.startCfg t (ctx'.withInput I) is V).withAligned τ)
      (∀ n, Rv.trun ((c.startCfg t ctx' is V).withAligned τ) J 0 n s =
        Rv.frun ((c.startCfg t (ctx'.withInput I) is V).withAligned τ) n s) ∧
      L.Safe s ∧
      (∀ v tr, L.Terminates s v tr ↔
        ∃ tr0, (cLTS (ctx.withInput I)).Terminates (.call mainType (.ptr p) [] [], m) v tr0 ∧
          deviceEvents pf tr0 = tr) ∧
      ((cLTS (ctx.withInput I)).Diverges (.call mainType (.ptr p) [] [], m) ↔ L.Diverges s) ∧
      (∀ tr, L.Observes s tr ↔
        ∃ tr0, (cLTS (ctx.withInput I)).Observes (.call mainType (.ptr p) [] [], m) tr0 ∧
          tr <+: deviceEvents pf tr0) := by
  generalize hI : Rv.limit ((c.startCfg t ctx' is V).withAligned τ) J s = I
  refine ⟨I, fun n => ?_, ?_⟩
  · rw [← hI]
    exact (Rv.frun_limit (cfg := (c.startCfg t ctx' is V).withAligned τ) J _ n).symm
  · exact toRv_start_correct (pf := pf.withInput I) (ctx := ctx.withInput I) (ctx' := ctx'.withInput I) ht
      hsup habi hstk hagg hfr (linkProgram_withInput I hl) hpf hfb hbuf hfit hdev htb hram hal his hlen hval
      hvac (startProgram_withInput (pf := Stk.stackPlatform pf top) I h) (hsafe I) hpc hev hmem hcode

/-- The machine of the linked code with the start-up and exit code, for
the context with another input: the machine with that input. -/
theorem exitCfg_withInput {t : safecc.Target} {ctx' : Ctx Stk.Graph} {c : Emit.Linked}
    {is : List Rv.Instr} {V : Nat → Bool} (I : Rv.Input) :
    c.exitCfg t (ctx'.withInput I) is V = (c.exitCfg t ctx' is V).withInput I := rfl

/-- **Passes 1 to 10, from the executable to its exit, for every input of
the devices.** Under the hypotheses of `toRv_elf_exit_correct` for the
platform `pf`, whatever its input: the ELF file `f` that `Emit.elfFile`
gives does not depend on the input (`linkProgram_withInput`), and for
every input `I` with which the devices may answer reads of their
registers (§6.7.3p7: what a volatile read returns is unknown to the
implementation), if the C program does not fail when its device reads
are answered by `I`, then the machine with the exit code whose devices
answer by `I` does not fail; it calls `exit` exactly when the C program
terminates, with the C program's exit status (§5.1.2.2.3) and its
accesses to devices as the trace (§5.1.2.3p6); it runs forever exactly
when the C program does; and its traces are the prefixes of the C
program's device events. -/
theorem toRv_elf_exit_input {t : safecc.Target} {prog : Program} {prog' : Sel.Program}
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
    (hp : Rv.Elf.parse f = some img) (hs : EmitProof.Loads img s) (I : Rv.Input)
    (hsafe : (cLTS (ctx.withInput I)).Safe (.call mainType (.ptr p) [] [], m)) :
    let L := Rv.eflts ((c.exitCfg t ctx' (Emit.startOf t m' top FB p'.addr) V).withInput I)
    L.Safe s ∧
    (∀ v tr, L.Terminates s v tr ↔
      ∃ tr0, (cLTS (ctx.withInput I)).Terminates (.call mainType (.ptr p) [] [], m) v tr0 ∧
        deviceEvents pf tr0 = tr) ∧
    ((cLTS (ctx.withInput I)).Diverges (.call mainType (.ptr p) [] [], m) ↔ L.Diverges s) ∧
    (∀ tr, L.Observes s tr ↔
      ∃ tr0, (cLTS (ctx.withInput I)).Observes (.call mainType (.ptr p) [] [], m) tr0 ∧
        tr <+: deviceEvents pf tr0) := by
  intro L
  have hl' := linkProgram_withInput I hl
  have h' := startProgram_withInput (pf := Stk.stackPlatform pf top) I h
  have := toRv_elf_exit_correct (pf := pf.withInput I) ht hsup habi hstk hagg hfr hl' hpf hfb
    hbuf hfit hdev htb hram hf hlo hV h' hsafe hp hs
  rw [exitCfg_withInput] at this
  exact this

/-- **Passes 1 to 10, from the executable to its exit, for a device that
changes with time.** Under the hypotheses of `toRv_elf_exit_correct`, with
the C program safe for every input of the platform: let step `k` of the
machine with the exit code take its device reads from `J k`. Then there
is an input `I` such that, for every `n`, the `n` steps of that run are
those of the machine whose devices answer by `I`, and the conclusions of
`toRv_elf_exit_input` hold for `I`. -/
theorem toRv_elf_exit_timed {t : safecc.Target} {prog : Program} {prog' : Sel.Program}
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
    (hp : Rv.Elf.parse f = some img) (hs : EmitProof.Loads img s)
    (hsafe : ∀ I, (cLTS (ctx.withInput I)).Safe (.call mainType (.ptr p) [] [], m))
    (J : Nat → Rv.Input) :
    ∃ I : Rv.Input,
      let L := Rv.eflts ((c.exitCfg t ctx' (Emit.startOf t m' top FB p'.addr) V).withInput I)
      (∀ n, Rv.trun (c.exitCfg t ctx' (Emit.startOf t m' top FB p'.addr) V) J 0 n s =
        Rv.frun ((c.exitCfg t ctx' (Emit.startOf t m' top FB p'.addr) V).withInput I) n s) ∧
      L.Safe s ∧
      (∀ v tr, L.Terminates s v tr ↔
        ∃ tr0, (cLTS (ctx.withInput I)).Terminates (.call mainType (.ptr p) [] [], m) v tr0 ∧
          deviceEvents pf tr0 = tr) ∧
      ((cLTS (ctx.withInput I)).Diverges (.call mainType (.ptr p) [] [], m) ↔ L.Diverges s) ∧
      (∀ tr, L.Observes s tr ↔
        ∃ tr0, (cLTS (ctx.withInput I)).Observes (.call mainType (.ptr p) [] [], m) tr0 ∧
          tr <+: deviceEvents pf tr0) := by
  generalize hI : Rv.limit (c.exitCfg t ctx' (Emit.startOf t m' top FB p'.addr) V) J s = I
  refine ⟨I, fun n => ?_, ?_⟩
  · rw [← hI]
    exact (Rv.frun_limit J _ n).symm
  · exact toRv_elf_exit_input ht hsup habi hstk hagg hfr hl hpf hfb hbuf hfit hdev htb hram hf hlo
      hV h hp hs I (hsafe I)

end safecc.Compiler.Pipeline
