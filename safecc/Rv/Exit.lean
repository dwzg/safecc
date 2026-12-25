-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Rv.Start

/-!
# Code after the program: the exit call

The machine of `Rv.Exec` ends at an address (`Config.halt`), where `main`
returns to. A program under an operating system ends otherwise: it asks
the execution environment to end it, with `ecall` (RISC-V Unprivileged
ISA, chapter "RV32I", "Environment Call and Breakpoints"). Linux's
convention for RISC-V passes the number of the system call in `a7` and
its first argument in `a0`; `exit` is number 93, and its argument is the
exit status.

* `elts`, `eflts`: the machine in such an environment. It is final where
  it is at an `ecall` with `a7` = 93, and its exit status is the one in
  `a0`. `Config.halt` plays no part. `eflts` fetches from memory, and the
  two behave alike from a state that holds the code (`efetch_safe` and
  the lemmas after it).
* `exit_preserves`: let the larger machine have, where the smaller one
  halts, an instruction that sets `a7` to 93 and after it an `ecall`. If
  the smaller machine is safe, the larger one in the environment is safe,
  and it terminates (by the call of `exit`), diverges and produces traces
  exactly as the smaller one, with the same exit status.

The environment's part is the system call itself: that Linux ends the
process with the status in `a0` (of which the parent sees the low 8
bits).
-/

namespace safecc.Rv

open safecc.C (Fault Event)
open safecc.Compiler (LTS FwdSim)

/-- `a7` (`x17`), the register of the system call number in Linux's
convention for RISC-V. -/
def sysReg : Reg := 17

/-- The number of Linux's system call `exit` on RISC-V. -/
def sysExit : Nat := 93

/-- The machine in an execution environment that provides the system call
`exit`: a state at an `ecall` with the number of `exit` in `a7` is final,
with the exit status in `a0`. The machine steps as before, so at any
other `ecall` it is stuck. -/
def elts (cfg : Config) : LTS where
  S := State
  step := step cfg
  final := fun s =>
    if cfg.code s.pc = some .ecall ∧ s.get sysReg = sysExit then some (exitStatus s) else none
  events := fun s => s.events.reverse

/-- `elts` for the machine that fetches from memory: a state is final
when the word at `pc`, in read-only memory, is an `ecall`, with the number
of `exit` in `a7`. -/
def eflts (cfg : Config) : LTS where
  S := State
  step := fstep cfg
  final := fun s =>
    if (s.pc % 4 = 0 ∧ cfg.rom s.pc = true) ∧
        decode cfg.xlen (safecc.C.Mem.leValue (s.read s.pc 4)) = some .ecall ∧
        s.get sysReg = sysExit then some (exitStatus s) else none
  events := fun s => s.events.reverse

variable {cfg cfg' : Config}

/-! ## Fetching from memory -/

/-- The `ecall` that ends the program is fetched from read-only memory
too. -/
theorem efinal_fetch {s : State} {v : Int} (h : (eflts cfg).final s = some v) :
    s.pc % 4 = 0 ∧ cfg.rom s.pc = true := by
  simp only [eflts] at h
  split at h
  · rename_i hc; exact hc.1
  · cases h

section Fetch

variable (hI : Image cfg)
include hI

/-- From a loaded state, the word at `pc` is an `ecall` exactly when the
code map has one there. -/
theorem efinal_eq {s : State} (hL : Loaded cfg s) : (eflts cfg).final s = (elts cfg).final s := by
  show (if (s.pc % 4 = 0 ∧ cfg.rom s.pc = true) ∧
      decode cfg.xlen (safecc.C.Mem.leValue (s.read s.pc 4)) = some .ecall ∧ _ then _ else _) =
    (if cfg.code s.pc = some .ecall ∧ _ then _ else _)
  cases hc : cfg.code s.pc with
  | none =>
    have : ¬ (s.pc % 4 = 0 ∧ cfg.rom s.pc = true) := by
      rintro ⟨h4, hr⟩
      rw [hI.rom, show s.pc / 4 * 4 = s.pc by omega, hc] at hr
      cases hr
    simp only [this, false_and, ↓reduceIte, reduceCtorEq]
  | some i =>
    have h4 := hI.aligned _ _ hc
    have hr : cfg.rom s.pc = true := by
      have := rom_code hI hc (k := 0) (by omega)
      simpa using this
    simp only [h4, hr, and_self, true_and, hL _ _ hc, decode_bytes hI (hI.valid _ _ hc)]

/-- Runs from a loaded state are the same. -/
theorem efrun_eq : ∀ (n : Nat) (s : State), Loaded cfg s → (eflts cfg).run n s = (elts cfg).run n s
  | 0, _, _ => rfl
  | n + 1, s, hL => by
    have hs : (eflts cfg).step s = step cfg s := fstep_eq hI hL
    have hfe := efinal_eq hI hL
    cases hf : (elts cfg).final s with
    | some v =>
      rw [LTS.run_final hf, LTS.run_final (L := eflts cfg) (hfe.trans hf)]
      rfl
    | none =>
      cases h : step cfg s with
      | ok s' =>
        rw [LTS.run_succ (L := elts cfg) hf h, LTS.run_succ (L := eflts cfg) (hfe.trans hf) (hs.trans h)]
        exact efrun_eq n s' (step_loaded hI hL h)
      | error f =>
        have h' : (elts cfg).step s = .error f := h
        have hf' : (eflts cfg).final s = none := hfe.trans hf
        simp only [LTS.run, hf, hf', h', hs.trans h]
        rfl

/-- A run keeps the code in memory. -/
theorem erun_loaded : ∀ (n : Nat) (s s' : State), Loaded cfg s → (elts cfg).run n s = .ok s' →
    Loaded cfg s'
  | 0, _, _, hL, h => by cases h; exact hL
  | n + 1, s, s', hL, h => by
    cases hf : (elts cfg).final s with
    | some v => rw [LTS.run_final hf] at h; cases h; exact hL
    | none =>
      cases hs : step cfg s with
      | ok s1 =>
        rw [LTS.run_succ (L := elts cfg) hf hs] at h
        exact erun_loaded n s1 s' (step_loaded hI hL hs) h
      | error f =>
        have hs' : (elts cfg).step s = .error f := hs
        simp only [LTS.run, hf, hs'] at h
        cases h

variable {s : State} (hL : Loaded cfg s)
include hL

theorem efetch_safe : (eflts cfg).Safe s ↔ (elts cfg).Safe s := by
  unfold LTS.Safe
  simp only [fun n => efrun_eq hI n s hL]
  exact Iff.rfl

theorem efetch_terminates {v : Int} {tr : List Event} :
    (eflts cfg).Terminates s v tr ↔ (elts cfg).Terminates s v tr := by
  unfold LTS.Terminates
  simp only [fun n => efrun_eq hI n s hL]
  exact ⟨fun ⟨n, s', hr, hf, he⟩ =>
      ⟨n, s', hr, (efinal_eq hI (erun_loaded hI n s s' hL hr)).symm.trans hf, he⟩,
    fun ⟨n, s', hr, hf, he⟩ => ⟨n, s', hr, (efinal_eq hI (erun_loaded hI n s s' hL hr)).trans hf, he⟩⟩

theorem efetch_diverges : (eflts cfg).Diverges s ↔ (elts cfg).Diverges s := by
  unfold LTS.Diverges
  simp only [fun n => efrun_eq hI n s hL]
  exact ⟨fun h n => by
      obtain ⟨s', hr, hf⟩ := h n
      exact ⟨s', hr, (efinal_eq hI (erun_loaded hI n s s' hL hr)).symm.trans hf⟩,
    fun h n => by
      obtain ⟨s', hr, hf⟩ := h n
      exact ⟨s', hr, (efinal_eq hI (erun_loaded hI n s s' hL hr)).trans hf⟩⟩

theorem efetch_observes {tr : List Event} :
    (eflts cfg).Observes s tr ↔ (elts cfg).Observes s tr := by
  unfold LTS.Observes
  simp only [fun n => efrun_eq hI n s hL]
  rfl

end Fetch

/-! ## The exit code -/

theorem trunc_ofNat {X n : Nat} (h : n < 2 ^ X) : trunc X (n : Int) = n := by
  unfold trunc
  have e : ((2 : Int) ^ X) = ((2 ^ X : Nat) : Int) := by push_cast; rfl
  rw [e, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr h)]
  rfl

/-- A step of the smaller machine is at an instruction that is not an
`ecall`, so the larger machine in the environment is not final there. -/
theorem elts_final_of_step (hx : Extends cfg cfg') {x y x' : State} (he : EqV cfg x y)
    (hst : step cfg x = .ok x') : (elts cfg').final y = none := by
  unfold step at hst
  cases hc : cfg.code x.pc with
  | none => rw [hc] at hst; cases hst
  | some i =>
    rw [hc] at hst
    have hne : i ≠ .ecall := by
      intro h
      rw [h] at hst
      simp [Instr.valid, exec] at hst
    show (if cfg'.code y.pc = some .ecall ∧ _ then _ else _) = none
    rw [he.pc, hx.code _ _ hc]
    simp only [Option.some.injEq, hne, false_and, ↓reduceIte]

/-- **The exit code on a larger machine.** Let the larger machine have,
where the smaller one halts, an instruction that sets `a7` to the number
of `exit`, and after it an `ecall`. If the smaller machine is safe from
`a`, where it is not final, then the larger machine in an environment with
`exit` (`elts`) is safe from `a`, and it terminates, with the same exit
status and trace, diverges and produces traces exactly as the smaller one
does. -/
theorem exit_preserves (hx : Extends cfg cfg') (hg : (elts cfg').EventsGrow)
    (hX : cfg.xlen = 32 ∨ cfg.xlen = 64)
    (hset : cfg'.code cfg.halt = some (.opimm .addi sysReg 0 sysExit))
    (hcall : cfg'.code (cfg.halt + 4) = some .ecall) (hlt : cfg.halt + 4 < 2 ^ cfg.xlen)
    {a : State} (hpa : a.pc ≠ cfg.halt) (hs : (lts cfg).Safe a) :
    (elts cfg').Safe a ∧
    (∀ v tr, (lts cfg).Terminates a v tr ↔ (elts cfg').Terminates a v tr) ∧
    ((lts cfg).Diverges a ↔ (elts cfg').Diverges a) ∧
    (∀ tr, (lts cfg).Observes a tr ↔ (elts cfg').Observes a tr) := by
  have h93 : trunc cfg.xlen ((0 : Nat) + (sysExit : Int)) = sysExit := by
    rcases hX with h | h <;> rw [h] <;> decide
  let sim : FwdSim (lts cfg) (elts cfg') :=
    { R := fun x y => (x.pc ≠ cfg.halt ∧ EqV cfg x y) ∨
        (x.pc = cfg.halt ∧ y.pc = cfg.halt + 4 ∧ y.get sysReg = sysExit ∧ y.get 10 = x.get 10 ∧
          y.events = x.events)
      measure := fun _ => 0
      final := by
        rintro x y (⟨hp, he⟩ | ⟨hp, hy, h7, h10, -⟩) hpre
        · have hfx : (lts cfg).final x = none := by
            show (if x.pc = cfg.halt then _ else none) = none
            simp only [hp, ↓reduceIte]
          rw [hfx] at hpre ⊢
          rcases hpre with h | ⟨x', hst⟩
          · cases h
          · exact elts_final_of_step hx he hst
        · show (if cfg'.code y.pc = some .ecall ∧ y.get sysReg = sysExit then some (exitStatus y) else none) =
            (if x.pc = cfg.halt then some (exitStatus x) else none)
          simp only [hy, hcall, h7, and_self, ↓reduceIte, hp, exitStatus, h10]
      events := by
        rintro x y (⟨-, he⟩ | ⟨-, -, -, -, he⟩)
        · show y.events.reverse = x.events.reverse
          rw [he.events]
        · show y.events.reverse = x.events.reverse
          rw [he]
      step := by
        rintro x y x' (⟨hp, he⟩ | ⟨hp, -⟩) hf hst
        · obtain ⟨y', hy, he'⟩ := step_ext hx he hst
          have hfy : (elts cfg').final y = none := elts_final_of_step hx he hst
          by_cases hp' : x'.pc = cfg.halt
          · -- the smaller machine halts: the larger one sets `a7` and is at the `ecall`
            have hy'pc : y'.pc = cfg.halt := he'.pc.trans hp'
            have hfy' : (elts cfg').final y' = none := by
              show (if cfg'.code y'.pc = some .ecall ∧ _ then _ else _) = none
              rw [hy'pc, hset]
              simp only [Option.some.injEq, reduceCtorEq, false_and, ↓reduceIte]
            have hst' : step cfg' y' = .ok
                { y'.set sysReg (trunc cfg'.xlen (y'.get 0 + (sysExit : Int))) with
                  pc := trunc cfg'.xlen (y'.pc + 4) } := by
              have hv : Instr.valid cfg'.xlen (.opimm .addi sysReg 0 sysExit) = true := by
                show fits 12 ((93 : Nat) : Int) = true
                decide
              have hc' : cfg'.code y'.pc = some (.opimm .addi sysReg 0 sysExit) := by
                rw [hy'pc]; exact hset
              unfold step
              rw [hc']
              simp only [hv, ↓reduceIte]
              rfl
            generalize hy2 : ({ y'.set sysReg (trunc cfg'.xlen (y'.get 0 + (sysExit : Int))) with
              pc := trunc cfg'.xlen (y'.pc + 4) } : State) = y2 at hst'
            refine .inl ⟨1, y2, ?_, .inr ⟨hp', ?_, ?_, ?_, ?_⟩⟩ <;> try subst hy2
            · rw [LTS.run_succ (L := elts cfg') hfy hy 1, LTS.run_succ (L := elts cfg') hfy' hst' 0]
              rfl
            · show trunc cfg'.xlen (y'.pc + 4) = cfg.halt + 4
              rw [hx.xlen, hy'pc, show ((cfg.halt : Int) + 4) = ((cfg.halt + 4 : Nat) : Int) by omega]
              exact trunc_ofNat hlt
            · show (y'.set sysReg (trunc cfg'.xlen (y'.get 0 + (sysExit : Int)))).get sysReg = sysExit
              rw [State.get_set, hx.xlen]
              exact h93
            · show (y'.set sysReg (trunc cfg'.xlen (y'.get 0 + (sysExit : Int)))).get 10 = x'.get 10
              rw [State.get_set]
              exact he'.get 10
            · show (y'.set sysReg (trunc cfg'.xlen (y'.get 0 + (sysExit : Int)))).events = x'.events
              rw [State.set_events']
              exact he'.events
          · exact .inl ⟨0, y', by rw [LTS.run_succ (L := elts cfg') hfy hy 0]; rfl, .inl ⟨hp', he'⟩⟩
        · have : (lts cfg).final x ≠ none := by
            show (if x.pc = cfg.halt then some (exitStatus x) else none) ≠ none
            simp only [hp, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true]
          exact absurd hf this }
  exact sim.preserves hg (.inl ⟨hpa, EqV.refl a⟩) hs

/-! ## The exit code in memory

What a machine does at the exit code when the code is only known as bytes
in memory, as it is for a machine that ran another configuration to its
halt (`Linked.startCfg`): vacant bytes are still what they were, and the
machine at the bytes of a valid instruction executes it. The Sail bridge
uses them to run the model through the exit code. -/

/-- A step leaves vacant bytes as they were: a store that reaches one
faults. -/
theorem exec_vacant {s s' : State} {i : Instr} (h : exec cfg s i = .ok s') {x : Nat}
    (hx : cfg.vacant x = true) : s'.mem x = s.mem x := by
  cases i with
  | lui | auipc | opimm | op =>
    simp only [exec] at h; cases h; exact congrFun (set_mem' _ _ _) x
  | jal => exact congrFun ((jumpTo_mem h).trans (set_mem' _ _ _)) x
  | jalr => exact congrFun ((jumpTo_mem h).trans (set_mem' _ _ _)) x
  | branch =>
    simp only [exec] at h
    split at h
    · exact congrFun (jumpTo_mem h) x
    · cases h; rfl
  | load =>
    simp only [exec] at h
    split at h
    · cases h
    split at h
    · cases h
    cases h
    exact congrFun ((set_mem' _ _ _).trans (loadBytes_mem _ _ _)) x
  | store op rs1 rs2 off =>
    simp only [exec] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    rename_i hr
    cases h
    show (storeBytes cfg s _ _ _).mem x = _
    unfold storeBytes
    split
    · rfl
    · rename_i hd
      simp only [State.write, safecc.C.Mem.leBytes_length]
      split
      · rename_i hin
        exfalso
        apply hr
        simp only [vacantAccess, hd, Bool.not_false, Bool.true_and, inVacant, List.any_eq_true,
          List.mem_range]
        exact ⟨x - trunc cfg.xlen (s.get rs1 + off), by omega, by
          rw [show trunc cfg.xlen (s.get rs1 + off) + (x - trunc cfg.xlen (s.get rs1 + off)) = x
            by omega]; exact hx⟩
      · rfl
  | ecall => cases h

/-- A step of the machine that fetches from memory leaves vacant bytes as
they were. -/
theorem fstep_vacant {s s' : State} (h : fstep cfg s = .ok s') {x : Nat}
    (hx : cfg.vacant x = true) : s'.mem x = s.mem x := by
  unfold fstep at h
  split at h
  · split at h
    · split at h
      · exact exec_vacant h hx
      · cases h
    · cases h
  · cases h

/-- A run leaves vacant bytes as they were. -/
theorem frun_vacant : ∀ (n : Nat) (s s' : State), frun cfg n s = .ok s' →
    ∀ {x : Nat}, cfg.vacant x = true → s'.mem x = s.mem x
  | 0, s, s', h, _, _ => by cases h; rfl
  | n + 1, s, s', h, x, hx => by
    unfold frun at h
    split at h
    · cases h; rfl
    · split at h
      · rename_i s1 hs
        exact (frun_vacant n s1 s' h hx).trans (fstep_vacant hs hx)
      · cases h

/-- Four bytes of memory that are an instruction's, read as a word. -/
theorem read_bytes {s : State} {a : Nat} {i : Instr}
    (h : ∀ k, k < 4 → s.mem (a + k) = i.bytes.getD k 0) : s.read a 4 = i.bytes := by
  have hl4 : i.bytes.length = 4 := safecc.C.Mem.leBytes_length _ _
  apply List.ext_getElem (by simp [State.read, hl4])
  intro k hk _
  simp only [State.read, List.length_map, List.length_range] at hk
  simp only [State.read, List.getElem_map, List.getElem_range, h k hk,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < i.bytes.length by omega),
    Option.getD_some]

/-- The bytes of a valid instruction decode to it. -/
theorem decode_instr_bytes {X : Nat} (hX : X = 32 ∨ X = 64) {i : Instr} (hv : i.valid X = true) :
    decode X (safecc.C.Mem.leValue i.bytes) = some i := by
  unfold Instr.bytes
  rw [safecc.C.Mem.leValue_leBytes,
    Nat.mod_eq_of_lt (by have := encode_lt hX hv; simpa using this)]
  exact decode_encode hX hv

/-- At the bytes of a valid instruction, in read-only memory at an
aligned address, the machine that fetches from memory executes it. -/
theorem fstep_bytes (hX : cfg.xlen = 32 ∨ cfg.xlen = 64) {s : State} {i : Instr}
    (hal : s.pc % 4 = 0) (hrom : cfg.rom s.pc = true) (hb : s.read s.pc 4 = i.bytes)
    (hv : i.valid cfg.xlen = true) : fstep cfg s = exec cfg s i := by
  unfold fstep
  simp only [hal, hrom, and_self, ↓reduceIte, hb, decode_instr_bytes hX hv, hv]

/-- The first instruction of the exit code puts the number of `exit` in
`a7` and goes on to the next instruction; the other registers, the memory
and the events are as before. -/
theorem exec_exit_set (hX : cfg.xlen = 32 ∨ cfg.xlen = 64) (s : State)
    (hlt : s.pc + 4 < 2 ^ cfg.xlen) :
    ∃ s', exec cfg s (.opimm .addi sysReg 0 sysExit) = .ok s' ∧ s'.pc = s.pc + 4 ∧
      s'.get sysReg = sysExit ∧ (∀ r, r ≠ sysReg → s'.get r = s.get r) ∧ s'.mem = s.mem ∧
      s'.events = s.events := by
  have h93 : trunc cfg.xlen ((0 : Nat) + (sysExit : Int)) = sysExit := by
    rcases hX with h | h <;> rw [h] <;> decide
  refine ⟨{ s.set sysReg (trunc cfg.xlen (s.get 0 + (sysExit : Int))) with
    pc := trunc cfg.xlen (s.pc + 4) }, rfl, ?_, ?_, fun r hr => ?_, ?_, ?_⟩
  · show trunc cfg.xlen (s.pc + 4) = s.pc + 4
    rw [show ((s.pc : Int) + 4) = ((s.pc + 4 : Nat) : Int) by omega]
    exact trunc_ofNat hlt
  · show (s.set sysReg (trunc cfg.xlen (s.get 0 + (sysExit : Int)))).get sysReg = sysExit
    rw [State.get_set]
    exact h93
  · show (s.set sysReg (trunc cfg.xlen (s.get 0 + (sysExit : Int)))).get r = s.get r
    rw [State.get_set]
    simp only [hr, ↓reduceIte]
    split
    · rename_i h0; rw [h0]; rfl
    · rfl
  · exact set_mem' _ _ _
  · exact State.set_events' _ _ _

end safecc.Rv
