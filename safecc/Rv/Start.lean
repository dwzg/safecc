-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Rv.Fetch

/-!
# Code before the program

A program does not start a machine: something runs before it, sets the
registers it expects and jumps to it. This module gives the two facts
about the machine of `Rv.Exec` that let a proof about the program alone
extend to the machine that runs such a prefix first.

* **Memory without data access.** A load or store that reaches a vacant
  address faults (`Config.vacant`). So two states that differ only in
  the memory at vacant addresses (`EqV`) step alike, and a machine with
  more code and more read-only memory at vacant addresses (`Extends`)
  steps as the smaller one wherever that one steps (`step_ext`). The
  prefix's code can lie at such addresses: the machine fetches it, and
  no load or store of the program reaches it.
* **A prefix.** If the larger machine runs from `b` to a state that
  differs from `a` only in vacant memory, and the smaller machine is
  safe from `a`, then the larger machine from `b` terminates, diverges
  and produces traces exactly as the smaller one from `a`
  (`prefix_preserves`).

`withCode` is the larger machine for code that lies in one block.
-/

namespace safecc.Rv

open safecc.C (Fault Event)
open safecc.Compiler (LTS FwdSim)

/-- Two states that differ only in the memory at vacant addresses. The
registers are compared as they read: `x0` reads as zero whatever the state
holds for it. -/
structure EqV (cfg : Config) (s s' : State) : Prop where
  pc : s'.pc = s.pc
  get : ∀ r, s'.get r = s.get r
  events : s'.events = s.events
  mem : ∀ a, cfg.vacant a = false → s'.mem a = s.mem a

/-- `cfg'` is `cfg` with more code, and more read-only memory at vacant
addresses. -/
structure Extends (cfg cfg' : Config) : Prop where
  xlen : cfg'.xlen = cfg.xlen
  platform : cfg'.platform = cfg.platform
  halt : cfg'.halt = cfg.halt
  vacant : cfg'.vacant = cfg.vacant
  aligned : cfg'.aligned = cfg.aligned
  code : ∀ a i, cfg.code a = some i → cfg'.code a = some i
  rom : ∀ a, cfg'.rom a = true → cfg.rom a = true ∨ cfg.vacant a = true

variable {cfg cfg' : Config}

theorem EqV.refl (s : State) : EqV cfg s s := ⟨rfl, fun _ => rfl, rfl, fun _ _ => rfl⟩

theorem State.get_set (s : State) (r r' : Reg) (v : Nat) :
    (s.set r v).get r' = if r' = 0 then 0 else if r' = r then v else s.get r' := by
  unfold State.set State.get
  by_cases h0 : r' = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    by_cases hr : r = 0
    · simp only [hr, ↓reduceIte, h0]
    · simp only [hr, ↓reduceIte]

theorem State.set_pc' (s : State) (r : Reg) (v : Nat) : (s.set r v).pc = s.pc := by
  unfold State.set; split <;> rfl

theorem State.set_events' (s : State) (r : Reg) (v : Nat) : (s.set r v).events = s.events := by
  unfold State.set; split <;> rfl

theorem EqV.set {s s' : State} (h : EqV cfg s s') (r : Reg) (v : Nat) :
    EqV cfg (s.set r v) (s'.set r v) :=
  ⟨by rw [State.set_pc', State.set_pc', h.pc],
    fun r' => by rw [State.get_set, State.get_set, h.get],
    by rw [State.set_events', State.set_events', h.events],
    fun a ha => by rw [set_mem', set_mem']; exact h.mem a ha⟩

theorem EqV.withPc {s s' : State} (h : EqV cfg s s') (p : Nat) :
    EqV cfg { s with pc := p } { s' with pc := p } :=
  ⟨rfl, h.get, h.events, h.mem⟩

theorem EqV.jumpTo {s s' u : State} (h : EqV cfg s s') {t : Nat} (hj : jumpTo s t = .ok u) :
    ∃ u', jumpTo s' t = .ok u' ∧ EqV cfg u u' := by
  unfold Rv.jumpTo at hj ⊢
  split at hj
  · rename_i ht
    cases hj
    simp only [ht, ↓reduceIte]
    exact ⟨_, rfl, h.withPc t⟩
  · cases hj

/-- Bytes none of which is vacant are the same in both states. -/
theorem EqV.read {s s' : State} (h : EqV cfg s s') {a n : Nat} (hv : inVacant cfg a n = false) :
    s'.read a n = s.read a n := by
  unfold State.read
  refine List.map_congr_left fun k hk => h.mem _ ?_
  unfold inVacant at hv
  rw [List.any_eq_false] at hv
  have := hv k hk
  simpa using this

/-- An instruction that executes on the smaller machine executes alike on
the larger one, from a state that differs in vacant memory only. -/
theorem exec_ext (hx : Extends cfg cfg') {s s' u : State} (h : EqV cfg s s') {i : Instr}
    (he : exec cfg s i = .ok u) : ∃ u', exec cfg' s' i = .ok u' ∧ EqV cfg u u' := by
  have hX := hx.xlen
  have hP := hx.platform
  have hV := hx.vacant
  have hpc := h.pc
  cases i with
  | lui rd imm =>
    simp only [exec] at he ⊢; cases he
    rw [hX, hpc]
    exact ⟨_, rfl, (h.set _ _).withPc _⟩
  | auipc rd imm =>
    simp only [exec] at he ⊢; cases he
    rw [hX, hpc]
    exact ⟨_, rfl, (h.set _ _).withPc _⟩
  | jal rd off =>
    simp only [exec] at he ⊢
    rw [hX, hpc]
    exact (h.set _ _).jumpTo he
  | jalr rd rs1 off =>
    simp only [exec] at he ⊢
    rw [hX, hpc, h.get]
    exact (h.set _ _).jumpTo he
  | branch op rs1 rs2 off =>
    simp only [exec] at he ⊢
    rw [hX, hpc, h.get, h.get]
    split at he
    · rename_i hb
      simp only [hb, ↓reduceIte]
      exact h.jumpTo he
    · rename_i hb
      simp only [hb]
      cases he
      exact ⟨_, rfl, h.withPc _⟩
  | opimm op rd rs1 imm =>
    simp only [exec] at he ⊢; cases he
    rw [hX, hpc, h.get]
    exact ⟨_, rfl, (h.set _ _).withPc _⟩
  | op op rd rs1 rs2 =>
    simp only [exec] at he ⊢; cases he
    rw [hX, hpc, h.get, h.get]
    exact ⟨_, rfl, (h.set _ _).withPc _⟩
  | load op rd rs1 off =>
    simp only [exec] at he ⊢
    rw [hX, hpc, h.get]
    generalize trunc cfg.xlen (s.get rs1 + off) = a at he ⊢
    have hva : vacantAccess cfg' a op.bytes = vacantAccess cfg a op.bytes := by
      unfold vacantAccess inVacant; rw [hP, hV]
    have hma : misaligned cfg' a op.bytes = misaligned cfg a op.bytes := by
      unfold misaligned; rw [hx.aligned]
    rw [hva, hma]
    split at he
    · cases he
    rename_i hm
    split at he
    · cases he
    · rename_i hv
      simp only [hm, hv]
      cases he
      refine ⟨_, rfl, ?_⟩
      unfold loadBytes
      rw [hP, h.events]
      by_cases hd : safecc.C.Interp.inDevice cfg.platform a op.bytes = true
      · simp only [hd, ↓reduceIte]
        refine EqV.withPc (EqV.set ?_ _ _) _
        exact ⟨h.pc, h.get, rfl, h.mem⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        have hiv : inVacant cfg a op.bytes = false := by
          unfold vacantAccess at hv
          simpa [hd] using hv
        rw [h.read hiv]
        exact (h.set _ _).withPc _
  | store op rs1 rs2 off =>
    simp only [exec] at he ⊢
    rw [hX, hpc, h.get, h.get]
    generalize trunc cfg.xlen (s.get rs1 + off) = a at he ⊢
    have hva : vacantAccess cfg' a op.bytes = vacantAccess cfg a op.bytes := by
      unfold vacantAccess inVacant; rw [hP, hV]
    have hma : misaligned cfg' a op.bytes = misaligned cfg a op.bytes := by
      unfold misaligned; rw [hx.aligned]
    rw [hva, hma]
    split at he
    · cases he
    rename_i hm
    split at he
    · cases he
    rename_i hr
    split at he
    · cases he
    rename_i hv
    cases he
    have hr' : romStore cfg' a op.bytes = false := by
      unfold romStore at hr ⊢
      rw [hP]
      by_cases hd : safecc.C.Interp.inDevice cfg.platform a op.bytes = true
      · simp [hd]
      · have hir : inRom cfg a op.bytes = false := by simpa [hd] using hr
        have hiv : inVacant cfg a op.bytes = false := by
          unfold vacantAccess at hv
          simpa [hd] using hv
        unfold inRom at hir ⊢
        unfold inVacant at hiv
        rw [List.any_eq_false] at hir hiv
        have : (List.range op.bytes).any (fun k => cfg'.rom (a + k)) = false := by
          rw [List.any_eq_false]
          intro k hk hc
          rcases hx.rom _ hc with h1 | h1
          · exact hir k hk h1
          · exact hiv k hk h1
        simp [this]
    simp only [hm, hr', hv, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    unfold storeBytes
    rw [hP, h.events]
    by_cases hd : safecc.C.Interp.inDevice cfg.platform a op.bytes = true
    · simp only [hd, ↓reduceIte]
      exact ⟨rfl, h.get, rfl, h.mem⟩
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      refine EqV.withPc (s := s.write a _) (s' := s'.write a _) ?_ _
      refine ⟨h.pc, h.get, h.events, fun x hxv => ?_⟩
      show (if _ then _ else s'.mem x) = (if _ then _ else s.mem x)
      rw [h.mem x hxv]
  | ecall => cases he

/-- A step of the smaller machine is a step of the larger one. -/
theorem step_ext (hx : Extends cfg cfg') {s s' u : State} (h : EqV cfg s s')
    (hs : step cfg s = .ok u) : ∃ u', step cfg' s' = .ok u' ∧ EqV cfg u u' := by
  unfold step at hs ⊢
  cases hc : cfg.code s.pc with
  | none => rw [hc] at hs; cases hs
  | some i =>
    rw [hc] at hs
    rw [h.pc, hx.code _ _ hc, hx.xlen]
    simp only at hs ⊢
    split at hs
    · rename_i hv
      simp only [hv, ↓reduceIte]
      exact exec_ext hx h hs
    · cases hs

theorem EqV.final (hx : Extends cfg cfg') {s s' : State} (h : EqV cfg s s') :
    (lts cfg').final s' = (lts cfg).final s := by
  show (if s'.pc = cfg'.halt then some (exitStatus s') else none) =
    (if s.pc = cfg.halt then some (exitStatus s) else none)
  unfold exitStatus
  rw [h.pc, hx.halt, h.get]

/-- **A prefix on a larger machine.** The larger machine, from a state
`b` that is not final and has the trace of `a`, runs to a state that
differs from `a` only in vacant memory. If the smaller machine is safe
from `a`, where it is not final, then the larger machine from `b` is safe,
and terminates, diverges and produces traces exactly as the smaller one
does from `a`. -/
theorem prefix_preserves (hx : Extends cfg cfg') (hg : (lts cfg').EventsGrow) {a b b1 : State}
    {k : Nat} (hrun : (lts cfg').run k b = .ok b1) (heq : EqV cfg a b1)
    (hfa : (lts cfg).final a = none) (hfb : (lts cfg').final b = none)
    (hev : b.events = a.events) (hs : (lts cfg).Safe a) :
    (lts cfg').Safe b ∧
    (∀ v tr, (lts cfg).Terminates a v tr ↔ (lts cfg').Terminates b v tr) ∧
    ((lts cfg).Diverges a ↔ (lts cfg').Diverges b) ∧
    (∀ tr, (lts cfg).Observes a tr ↔ (lts cfg').Observes b tr) := by
  let sim : FwdSim (lts cfg) (lts cfg') :=
    { R := fun x y => EqV cfg x y ∨ (x = a ∧ y = b)
      measure := fun _ => 0
      final := by
        rintro x y (h | ⟨rfl, rfl⟩) _
        · exact h.final hx
        · rw [hfa, hfb]
      events := by
        rintro x y (h | ⟨rfl, rfl⟩)
        · show y.events.reverse = x.events.reverse
          rw [h.events]
        · show y.events.reverse = x.events.reverse
          rw [hev]
      step := by
        rintro x y x' (h | ⟨rfl, rfl⟩) hf hst
        · obtain ⟨y', hy, he⟩ := step_ext hx h hst
          have hfy : (lts cfg').final y = none := by rw [h.final hx]; exact hf
          exact .inl ⟨0, y', by rw [LTS.run_succ hfy hy 0]; rfl, .inl he⟩
        · obtain ⟨y', hy, he⟩ := step_ext hx heq hst
          have hfy : (lts cfg').final b1 = none := by rw [heq.final hx]; exact hf
          refine .inl ⟨k, y', ?_, .inl he⟩
          rw [LTS.run_add_ok hrun, LTS.run_succ hfy hy 0]; rfl }
  exact sim.preserves hg (.inr ⟨rfl, rfl⟩) hs

/-! ## A block of code -/

/-- The machine `cfg` with the instructions `is` from address `b`,
read-only, over what it had there. -/
def withCode (cfg : Config) (b : Nat) (is : List Instr) : Config :=
  { cfg with
    code := fun a =>
      if b ≤ a ∧ a < b + 4 * is.length then (if (a - b) % 4 = 0 then is[(a - b) / 4]? else none)
      else cfg.code a
    rom := fun a => decide (b ≤ a ∧ a < b + 4 * is.length) || cfg.rom a }

theorem withCode_code_eq (cfg : Config) (b : Nat) (is : List Instr) (a : Nat) :
    (withCode cfg b is).code a =
      if b ≤ a ∧ a < b + 4 * is.length then (if (a - b) % 4 = 0 then is[(a - b) / 4]? else none)
      else cfg.code a := rfl

/-- The block is in the code of `withCode`. -/
theorem withCode_code (cfg : Config) (b : Nat) (is : List Instr) (j : Nat) (hj : j < is.length) :
    (withCode cfg b is).code (b + 4 * j) = some is[j] := by
  show (if b ≤ b + 4 * j ∧ b + 4 * j < b + 4 * is.length then _ else _) = _
  simp only [show b ≤ b + 4 * j ∧ b + 4 * j < b + 4 * is.length from ⟨by omega, by omega⟩,
    show (b + 4 * j - b) % 4 = 0 by omega, show (b + 4 * j - b) / 4 = j by omega, and_self,
    ↓reduceIte]
  exact List.getElem?_eq_getElem hj

/-- A block at vacant addresses that hold no code extends the machine. -/
theorem withCode_extends {b : Nat} {is : List Instr}
    (h : ∀ a, b ≤ a → a < b + 4 * is.length → cfg.code a = none ∧ cfg.vacant a = true) :
    Extends cfg (withCode cfg b is) where
  xlen := rfl
  platform := rfl
  halt := rfl
  vacant := rfl
  aligned := rfl
  code := fun a i hc => by
    show (if b ≤ a ∧ a < b + 4 * is.length then _ else cfg.code a) = _
    have hn : ¬ (b ≤ a ∧ a < b + 4 * is.length) := by
      rintro ⟨h1, h2⟩
      rw [(h a h1 h2).1] at hc
      cases hc
    simp only [hn, ↓reduceIte, hc]
  rom := fun a hr => by
    have hr' : (decide (b ≤ a ∧ a < b + 4 * is.length) || cfg.rom a) = true := hr
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hr'
    rcases hr' with ⟨h1, h2⟩ | h1
    · exact .inr (h a h1 h2).2
    · exact .inl h1

/-- With a block of valid instructions at a multiple of 4, the read-only
memory is still exactly the code. -/
theorem withCode_image (hI : Image cfg) {b : Nat} {is : List Instr} (hb : b % 4 = 0)
    (hv : ∀ i ∈ is, i.valid cfg.xlen = true) : Image (withCode cfg b is) where
  xlen := hI.xlen
  aligned := fun a i hc => by
    have hc' : (if b ≤ a ∧ a < b + 4 * is.length then
        (if (a - b) % 4 = 0 then is[(a - b) / 4]? else none) else cfg.code a) = some i := hc
    split at hc'
    · split at hc'
      · omega
      · cases hc'
    · exact hI.aligned _ _ hc'
  valid := fun a i hc => by
    have hc' : (if b ≤ a ∧ a < b + 4 * is.length then
        (if (a - b) % 4 = 0 then is[(a - b) / 4]? else none) else cfg.code a) = some i := hc
    split at hc'
    · split at hc'
      · exact hv i (List.mem_of_getElem? hc')
      · cases hc'
    · exact hI.valid _ _ hc'
  rom := fun a => by
    show (decide (b ≤ a ∧ a < b + 4 * is.length) || cfg.rom a) =
      (if b ≤ a / 4 * 4 ∧ a / 4 * 4 < b + 4 * is.length then
        (if (a / 4 * 4 - b) % 4 = 0 then is[(a / 4 * 4 - b) / 4]? else none)
        else cfg.code (a / 4 * 4)).isSome
    by_cases hin : b ≤ a ∧ a < b + 4 * is.length
    · have hin' : b ≤ a / 4 * 4 ∧ a / 4 * 4 < b + 4 * is.length := by omega
      simp only [hin', show (a / 4 * 4 - b) % 4 = 0 by omega, hin, and_self, ↓reduceIte,
        decide_true, Bool.true_or]
      rw [List.getElem?_eq_getElem (by omega)]
      rfl
    · have hin' : ¬ (b ≤ a / 4 * 4 ∧ a / 4 * 4 < b + 4 * is.length) := by omega
      simp only [hin', hin, ↓reduceIte, decide_false, Bool.false_or]
      exact hI.rom a

end safecc.Rv
