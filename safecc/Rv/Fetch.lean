-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Rv.Exec
import safecc.Rv.Encode

/-!
# Fetching instructions from memory

The machine of `Rv.Exec` takes its instructions from a map of decoded
instructions (`Config.code`). A processor instead fetches 32-bit words
from memory and decodes them (RISC-V Unprivileged ISA, chapter "RV32I Base
Integer Instruction Set", "Base Instruction Formats"). This module defines
that machine (`flts`) and proves that it runs exactly as the machine of
`Rv.Exec` from a state whose memory holds the encoding of the code
(`Loaded`), when the read-only bytes are the code's (`Image`).

* **Fetch.** At `pc`, a multiple of 4 in read-only memory, the machine
  reads 4 bytes, little-endian, decodes them (`Rv.decode`) and executes
  the instruction. Elsewhere it faults: an instruction-address-misaligned
  exception, or an access fault, since only the read-only memory is
  executable. The map `Config.code` is not consulted.
* **Why the two agree.** A store to read-only memory faults, so the code's
  bytes never change (`step_loaded`), and decoding the bytes of an
  instruction gives it back (`decode_encode`).

On hardware whose code memory is writable, the program behaves the same
when it never stores into its code: a store into code faults in this
model, so a program proved free of faults never performs one.
-/

namespace safecc.Rv

open safecc.C (Fault)

variable (cfg : Config)

/-- One step of the machine that fetches from memory. -/
def fstep (s : State) : Except Fault State :=
  if s.pc % 4 = 0 ∧ cfg.rom s.pc = true then
    match decode cfg.xlen (safecc.C.Mem.leValue (s.read s.pc 4)) with
    | some i => if i.valid cfg.xlen then exec cfg s i else .error (.stuck "rv: illegal instruction")
    | none => .error (.stuck "rv: illegal instruction")
  else .error (.stuck "rv: no instruction")

/-- Run the machine that fetches from memory for at most `n` steps: the
state reached, or the fault. -/
def frun : Nat → State → Except Fault State
  | 0, s => .ok s
  | n + 1, s => if s.pc = cfg.halt then .ok s else
    match fstep cfg s with
    | .ok s' => frun n s'
    | .error f => .error f

/-- The memory `base` with the encoding of the code over it: the bytes of
the instruction at each address of `code` from it. -/
def loadCode (code : Nat → Option Instr) (base : Nat → UInt8) (y : Nat) : UInt8 :=
  match code (y / 4 * 4) with
  | some i => i.bytes.getD (y % 4) 0
  | none => base y

/-- The machine that fetches from memory, as a transition system: final
states and events as in `lts`. -/
def flts : Compiler.LTS where
  S := State
  step := fstep cfg
  final := (lts cfg).final
  events := (lts cfg).events

/-- `frun` is the run of the transition system. -/
theorem frun_flts : ∀ (n : Nat) (s : State), frun cfg n s = (flts cfg).run n s
  | 0, _ => rfl
  | n + 1, s => by
    by_cases hp : s.pc = cfg.halt
    · have hf : (flts cfg).final s = some (exitStatus s) := by simp [flts, lts, hp]
      rw [Compiler.LTS.run_final hf]
      simp only [frun, hp, ↓reduceIte]
      rfl
    · have hf : (flts cfg).final s = none := by simp [flts, lts, hp]
      cases h : fstep cfg s with
      | ok s' =>
        rw [Compiler.LTS.run_succ (L := flts cfg) hf h]
        simp only [frun, hp, ↓reduceIte, h]
        exact frun_flts n s'
      | error f =>
        have h' : (flts cfg).step s = .error f := h
        simp only [frun, hp, ↓reduceIte, h, Compiler.LTS.run, hf, h']
        rfl

/-- The read-only memory holds exactly the code, at multiples of 4, and
the code is valid. -/
structure Image : Prop where
  xlen : cfg.xlen = 32 ∨ cfg.xlen = 64
  aligned : ∀ a i, cfg.code a = some i → a % 4 = 0
  valid : ∀ a i, cfg.code a = some i → i.valid cfg.xlen = true
  rom : ∀ a, cfg.rom a = (cfg.code (a / 4 * 4)).isSome

/-- The memory holds the encoding of every instruction of the code. -/
def Loaded (s : State) : Prop := ∀ a i, cfg.code a = some i → s.read a 4 = i.bytes

variable {cfg}

/-! ## Read-only memory does not change -/

theorem jumpTo_mem {s s' : State} {t : Nat} (h : jumpTo s t = .ok s') : s'.mem = s.mem := by
  unfold jumpTo at h
  split at h
  · cases h; rfl
  · cases h

theorem set_mem' (s : State) (r : Reg) (v : Nat) : (s.set r v).mem = s.mem := by
  unfold State.set; split <;> rfl

theorem loadBytes_mem (s : State) (a n : Nat) : (loadBytes cfg s a n).2.mem = s.mem := by
  unfold loadBytes; split <;> rfl

/-- A step leaves read-only bytes as they were. -/
theorem exec_rom {s s' : State} {i : Instr} (h : exec cfg s i = .ok s') {x : Nat}
    (hx : cfg.rom x = true) : s'.mem x = s.mem x := by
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
    rename_i hr
    split at h
    · cases h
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
        simp only [romStore, hd, Bool.not_false, Bool.true_and, inRom, List.any_eq_true,
          List.mem_range]
        exact ⟨x - trunc cfg.xlen (s.get rs1 + off), by omega, by
          rw [show trunc cfg.xlen (s.get rs1 + off) + (x - trunc cfg.xlen (s.get rs1 + off)) = x
            by omega]; exact hx⟩
      · rfl
  | ecall => cases h

/-- The machine fetches from read-only memory, at multiples of 4. -/
theorem fstep_fetch {s s' : State} (h : fstep cfg s = .ok s') :
    s.pc % 4 = 0 ∧ cfg.rom s.pc = true := by
  unfold fstep at h
  split at h
  · assumption
  · cases h

/-- Memory with the code loaded over it holds the code's encoding, when
the code is at multiples of 4. -/
theorem loaded_loadCode (ha : ∀ a i, cfg.code a = some i → a % 4 = 0) {base : Nat → UInt8}
    {s : State} (hs : s.mem = loadCode cfg.code base) : Loaded cfg s := by
  intro a i hc
  have h4 := ha a i hc
  have hl : i.bytes.length = 4 := safecc.C.Mem.leBytes_length _ _
  apply List.ext_getElem (by simp [State.read, hl])
  intro k hk _
  simp only [State.read, List.length_map, List.length_range] at hk
  simp only [State.read, List.getElem_map, List.getElem_range, hs, loadCode]
  rw [show (a + k) / 4 * 4 = a by omega, hc, show (a + k) % 4 = k by omega]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < i.bytes.length by omega),
    Option.getD_some]

/-! ## The two machines agree -/

variable (hI : Image cfg)
include hI

theorem rom_code {a : Nat} {i : Instr} (hc : cfg.code a = some i) {k : Nat} (hk : k < 4) :
    cfg.rom (a + k) = true := by
  have ha := hI.aligned a i hc
  rw [hI.rom, show (a + k) / 4 * 4 = a by omega, hc]; rfl

/-- The code's bytes survive a step. -/
theorem step_loaded {s s' : State} (hL : Loaded cfg s) (h : step cfg s = .ok s') :
    Loaded cfg s' := by
  unfold step at h
  split at h
  · cases h
  rename_i i _
  split at h
  · intro a j hc
    rw [← hL a j hc]
    simp only [State.read]
    apply List.map_congr_left
    intro k hk
    exact exec_rom h (rom_code hI hc (List.mem_range.1 hk))
  · cases h

theorem decode_bytes {i : Instr} (hv : i.valid cfg.xlen = true) :
    decode cfg.xlen (safecc.C.Mem.leValue i.bytes) = some i := by
  unfold Instr.bytes
  rw [safecc.C.Mem.leValue_leBytes,
    Nat.mod_eq_of_lt (by have := encode_lt hI.xlen hv; simpa using this)]
  exact decode_encode hI.xlen hv

/-- From a loaded state, fetching from memory steps as the code map does. -/
theorem fstep_eq {s : State} (hL : Loaded cfg s) : fstep cfg s = step cfg s := by
  unfold fstep step
  cases hc : cfg.code s.pc with
  | none =>
    have : ¬ (s.pc % 4 = 0 ∧ cfg.rom s.pc = true) := by
      rintro ⟨h4, hr⟩
      rw [hI.rom, show s.pc / 4 * 4 = s.pc by omega, hc] at hr
      cases hr
    simp only [this, ↓reduceIte]
  | some i =>
    have h4 := hI.aligned _ _ hc
    have hr : cfg.rom s.pc = true := by
      have := rom_code hI hc (k := 0) (by omega)
      simpa using this
    have hv := hI.valid _ _ hc
    simp only [h4, hr, and_self, ↓reduceIte, hL _ _ hc, decode_bytes hI hv]

/-- Runs from a loaded state are the same. -/
theorem frun_eq : ∀ (n : Nat) (s : State), Loaded cfg s → (flts cfg).run n s = (lts cfg).run n s
  | 0, _, _ => rfl
  | n + 1, s, hL => by
    have hs : (flts cfg).step s = step cfg s := fstep_eq hI hL
    cases hf : (lts cfg).final s with
    | some v =>
      rw [Compiler.LTS.run_final hf, Compiler.LTS.run_final (L := flts cfg) hf]
      rfl
    | none =>
      cases h : step cfg s with
      | ok s' =>
        rw [Compiler.LTS.run_succ hf h, Compiler.LTS.run_succ (L := flts cfg) hf (hs.trans h)]
        exact frun_eq n s' (step_loaded hI hL h)
      | error f =>
        have h' : (lts cfg).step s = .error f := h
        have hf' : (flts cfg).final s = none := hf
        simp only [Compiler.LTS.run, hf, hf', h', hs.trans h]
        rfl

/-! ## Behaviours -/

variable {s : State} (hL : Loaded cfg s)
include hL

theorem fetch_safe : (flts cfg).Safe s ↔ (lts cfg).Safe s := by
  unfold Compiler.LTS.Safe
  simp only [fun n => frun_eq hI n s hL]
  exact Iff.rfl

theorem fetch_terminates {v : Int} {tr : List safecc.C.Event} :
    (flts cfg).Terminates s v tr ↔ (lts cfg).Terminates s v tr := by
  unfold Compiler.LTS.Terminates
  simp only [fun n => frun_eq hI n s hL]
  rfl

theorem fetch_diverges : (flts cfg).Diverges s ↔ (lts cfg).Diverges s := by
  unfold Compiler.LTS.Diverges
  simp only [fun n => frun_eq hI n s hL]
  rfl

theorem fetch_observes {tr : List safecc.C.Event} :
    (flts cfg).Observes s tr ↔ (lts cfg).Observes s tr := by
  unfold Compiler.LTS.Observes
  simp only [fun n => frun_eq hI n s hL]
  rfl

end safecc.Rv
