-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Emit
import safecc.Compiler.SelArith

/-!
# Pass 10, emit: running straight-line code

The machine model runs a sequence of instructions that neither jump nor
read `pc` (`simple`) one after another: its effect is a fold of `sexec`,
the effect of one such instruction on registers, memory and events, and
`pc` moves past the sequence (`run_seq`). The expansions of pass 10 are
such sequences followed by a jump.
-/

namespace safecc.Compiler.EmitProof

open Rv (Instr Reg State Config trunc)
open Sel (ofInt)
open SelSim (ofInt_cast ofInt_lt ofInt_ofNat)

/-! ## Words -/

theorem trunc_eq (X : Nat) (z : Int) : trunc X z = ofInt X z := rfl

theorem trunc_lt (X : Nat) (z : Int) : trunc X z < 2 ^ X := ofInt_lt X z

theorem trunc_cast (X : Nat) (z : Int) : ((trunc X z : Nat) : Int) = z % (2 : Int) ^ X :=
  ofInt_cast X z

theorem trunc_nat {X n : Nat} (h : n < 2 ^ X) : trunc X n = n := ofInt_ofNat h

/-- Truncating an operand first changes nothing. -/
theorem trunc_add_trunc (X : Nat) (a b : Int) : trunc X ((trunc X a : Nat) + b) = trunc X (a + b) := by
  unfold trunc
  rw [show ((((a % (2 : Int) ^ X).toNat : Nat) : Int)) = a % 2 ^ X from ofInt_cast X a]
  rw [Int.emod_add_emod]

theorem trunc_mul_trunc (X : Nat) (a b : Int) : trunc X ((trunc X a : Nat) * b) = trunc X (a * b) := by
  unfold trunc
  rw [show ((((a % (2 : Int) ^ X).toNat : Nat) : Int)) = a % 2 ^ X from ofInt_cast X a]
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

/-! ## States -/

namespace St

variable {s : State} {r r' : Reg} {v : Nat}

theorem get_zero (s : State) : s.get 0 = 0 := rfl

theorem get_set_same (h : r ≠ 0) : (s.set r v).get r = v := by
  simp [State.set, State.get, h]

theorem get_set_ne (h : r' ≠ r) : (s.set r v).get r' = s.get r' := by
  unfold State.set State.get
  by_cases h0 : r = 0 <;> by_cases h1 : r' = 0 <;> simp [h0, h1, h]

theorem set_pc (s : State) (r : Reg) (v : Nat) : (s.set r v).pc = s.pc := by
  unfold State.set; split <;> rfl

theorem set_mem (s : State) (r : Reg) (v : Nat) : (s.set r v).mem = s.mem := by
  unfold State.set; split <;> rfl

theorem set_events (s : State) (r : Reg) (v : Nat) : (s.set r v).events = s.events := by
  unfold State.set; split <;> rfl

theorem set_with_pc (s : State) (r : Reg) (v p : Nat) :
    ({ s with pc := p } : State).set r v = { s.set r v with pc := p } := by
  unfold State.set; split <;> rfl

theorem set_set_same (s : State) (r : Reg) (v w : Nat) : (s.set r v).set r w = s.set r w := by
  unfold State.set
  by_cases h : r = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    congr 1
    funext r'
    by_cases h' : r' = r <;> simp [h']

end St

/-! ## Simple instructions -/

/-- An instruction that neither jumps nor reads `pc`. -/
def simple : Instr → Bool
  | .lui .. | .load .. | .store .. | .opimm .. | .op .. => true
  | _ => false

section Exec

variable (cfg : Config)

/-- The effect of a simple instruction, but for `pc`. -/
def sexec (s : State) (i : Instr) : State :=
  match i with
  | .lui rd imm => s.set rd (trunc cfg.xlen (imm * 4096))
  | .load op rd rs1 off =>
    let p := Rv.loadBytes cfg s (trunc cfg.xlen (s.get rs1 + off)) op.bytes
    p.2.set rd (op.extend cfg.xlen p.1)
  | .store op rs1 rs2 off => Rv.storeBytes cfg s (trunc cfg.xlen (s.get rs1 + off)) op.bytes (s.get rs2)
  | .opimm op rd rs1 imm => s.set rd (op.eval cfg.xlen (s.get rs1) imm)
  | .op op rd rs1 rs2 => s.set rd (op.eval cfg.xlen (s.get rs1) (s.get rs2))
  | _ => s

/-- A load or store of `n` bytes at `a` does not reach vacant memory, and
a store (`st`) does not reach read-only memory. -/
def accessOk (st : Bool) (a n : Nat) : Prop :=
  Rv.vacantAccess cfg a n = false ∧ (st = true → Rv.romStore cfg a n = false)

/-- Instruction `i` does not fault from `s`: a load does not reach vacant
memory, and a store neither vacant nor read-only memory. -/
def noFault (s : State) : Instr → Prop
  | .load op _ rs1 off => accessOk cfg false (trunc cfg.xlen (s.get rs1 + off)) op.bytes
  | .store op rs1 _ off => accessOk cfg true (trunc cfg.xlen (s.get rs1 + off)) op.bytes
  | _ => True

/-- No instruction of `is`, run from `s`, faults at a load or a store. (A
structure, so that elaboration does not unfold it.) -/
structure Clean (s : State) (is : List Instr) : Prop where
  at_ : ∀ k (h : k < is.length), noFault cfg ((is.take k).foldl (sexec cfg) s) is[k]

theorem clean_cons {s : State} {i : Instr} {is : List Instr} :
    Clean cfg s (i :: is) ↔ noFault cfg s i ∧ Clean cfg (sexec cfg s i) is := by
  constructor
  · intro ⟨h⟩
    refine ⟨h 0 (by simp), ⟨fun k hk => ?_⟩⟩
    have := h (k + 1) (by simp; omega)
    simpa only [List.take_succ_cons, List.foldl_cons, List.getElem_cons_succ] using this
  · rintro ⟨h0, ⟨h1⟩⟩
    refine ⟨fun k hk => ?_⟩
    cases k with
    | zero => simpa using h0
    | succ k => simpa using h1 k (by simp at hk; omega)

theorem exec_simple (s : State) {i : Instr} (hi : simple i = true) (hr : noFault cfg s i) :
    Rv.exec cfg s i = .ok { sexec cfg s i with pc := trunc cfg.xlen (s.pc + 4) } := by
  cases i <;> simp [simple] at hi
  case store =>
    obtain ⟨h1, h2⟩ := hr
    simp only [Rv.exec, h1, h2 rfl, Bool.false_eq_true, ↓reduceIte]; rfl
  case load =>
    obtain ⟨h1, -⟩ := hr
    simp only [Rv.exec, h1, Bool.false_eq_true, ↓reduceIte]; rfl
  all_goals rfl

theorem noFault_of (hr : ∀ a, cfg.rom a = false) (hv : ∀ a, cfg.vacant a = false) (s : State)
    (i : Instr) : noFault cfg s i := by
  cases i <;> simp [noFault, accessOk, Rv.romStore, Rv.inRom, Rv.vacantAccess, Rv.inVacant, hr, hv]

/-- Nothing is read-only or vacant. -/
theorem clean_of (hr : ∀ a, cfg.rom a = false) (hv : ∀ a, cfg.vacant a = false) (s : State)
    (is : List Instr) : Clean cfg s is :=
  ⟨fun _ _ => noFault_of cfg hr hv _ _⟩

theorem loadBytes_pc (s : State) (a n p : Nat) :
    Rv.loadBytes cfg { s with pc := p } a n =
      ((Rv.loadBytes cfg s a n).1, { (Rv.loadBytes cfg s a n).2 with pc := p }) := by
  unfold Rv.loadBytes; split <;> rfl

theorem storeBytes_pc (s : State) (a n v p : Nat) :
    Rv.storeBytes cfg { s with pc := p } a n v = { Rv.storeBytes cfg s a n v with pc := p } := by
  unfold Rv.storeBytes; split <;> rfl

theorem sexec_pc (s : State) (i : Instr) (p : Nat) :
    sexec cfg { s with pc := p } i = { sexec cfg s i with pc := p } := by
  cases i with
  | lui rd imm => exact St.set_with_pc s _ _ p
  | load op rd rs1 off =>
    simp only [sexec]
    rw [show ({ s with pc := p } : State).get rs1 = s.get rs1 from rfl, loadBytes_pc]
    exact St.set_with_pc _ _ _ p
  | store op rs1 rs2 off =>
    simp only [sexec]
    rw [show ({ s with pc := p } : State).get rs1 = s.get rs1 from rfl,
      show ({ s with pc := p } : State).get rs2 = s.get rs2 from rfl, storeBytes_pc]
  | opimm op rd rs1 imm => exact St.set_with_pc s _ _ p
  | op op rd rs1 rs2 => exact St.set_with_pc s _ _ p
  | auipc => rfl
  | jal => rfl
  | jalr => rfl
  | branch => rfl
  | ecall => rfl

theorem foldl_sexec_pc (is : List Instr) (s : State) (p : Nat) :
    is.foldl (sexec cfg) { s with pc := p } = { is.foldl (sexec cfg) s with pc := p } := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => simp only [List.foldl_cons, sexec_pc, ih]

theorem sexec_pc_eq (s : State) (i : Instr) : (sexec cfg s i).pc = s.pc := by
  have h := sexec_pc cfg s i s.pc
  rw [show ({ s with pc := s.pc } : State) = s from rfl] at h
  rw [h]

theorem clean_nil (s : State) : Clean cfg s [] := ⟨fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem clean_append : ∀ {s : State} {l1 l2 : List Instr},
    Clean cfg s (l1 ++ l2) ↔ Clean cfg s l1 ∧ Clean cfg (l1.foldl (sexec cfg) s) l2
  | s, [], l2 => by simp [clean_nil]
  | s, i :: l1, l2 => by
    rw [List.cons_append, clean_cons, clean_cons, clean_append, List.foldl_cons, and_assoc]

/-- Whether an instruction is a load or a store. -/
def isMem : Instr → Bool
  | .load .. | .store .. => true
  | _ => false

/-- A sequence without loads and stores does not fault at one. -/
theorem clean_noMem (s : State) {is : List Instr} (h : ∀ i ∈ is, isMem i = false) :
    Clean cfg s is := by
  refine ⟨fun k hk => ?_⟩
  have := h is[k] (List.getElem_mem hk)
  revert this
  cases is[k] <;> simp [isMem, noFault]

theorem noFault_pc (s : State) (i : Instr) (p : Nat) :
    noFault cfg { s with pc := p } i ↔ noFault cfg s i := by
  cases i <;> exact Iff.rfl

theorem clean_pc (s : State) (is : List Instr) (p : Nat) :
    Clean cfg { s with pc := p } is ↔ Clean cfg s is := by
  constructor
  · intro ⟨h⟩; exact ⟨fun k hk => by have := h k hk; rwa [foldl_sexec_pc, noFault_pc] at this⟩
  · intro ⟨h⟩; exact ⟨fun k hk => by rw [foldl_sexec_pc, noFault_pc]; exact h k hk⟩

/-! ## Code -/

/-- The valid instructions `is` lie from address `a`. -/
def At (a : Nat) (is : List Instr) : Prop :=
  ∀ j (h : j < is.length), cfg.code (a + 4 * j) = some is[j] ∧ is[j].valid cfg.xlen = true

theorem At.cons {a : Nat} {i : Instr} {is : List Instr} (h : At cfg a (i :: is)) :
    cfg.code a = some i ∧ i.valid cfg.xlen = true ∧ At cfg (a + 4) is := by
  refine ⟨(h 0 (by simp)).1, (h 0 (by simp)).2, fun j hj => ?_⟩
  have := h (j + 1) (by simp; omega)
  rw [show a + 4 + 4 * j = a + 4 * (j + 1) by omega]
  exact this

theorem At.append {a : Nat} {is js : List Instr} (h : At cfg a (is ++ js)) :
    At cfg a is ∧ At cfg (a + 4 * is.length) js := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h j (by simp; omega)
    rwa [List.getElem_append_left hj] at this
  · have := h (is.length + j) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at this
    simp only [Nat.add_sub_cancel_left] at this
    rw [show a + 4 * is.length + 4 * j = a + 4 * (is.length + j) by omega]
    exact this

/-- One step of the machine. -/
theorem run_one {s s' : State} {i : Instr} (hh : s.pc ≠ cfg.halt) (hc : cfg.code s.pc = some i)
    (hv : i.valid cfg.xlen = true) (he : Rv.exec cfg s i = .ok s') :
    (Rv.lts cfg).run 1 s = .ok s' := by
  have hf : (Rv.lts cfg).final s = none := by simp [Rv.lts, hh]
  have hs : (Rv.lts cfg).step s = .ok s' := by
    show Rv.step cfg s = _
    unfold Rv.step
    rw [hc]
    simp only [hv, ↓reduceIte]
    exact he
  rw [LTS.run_succ hf hs 0]; rfl

/-- A sequence of simple instructions, none at the address where the
machine stops, runs to its end: registers, memory and events as `sexec`
gives them, and `pc` past the sequence. -/
theorem run_seq' : ∀ (is : List Instr) (s : State), At cfg s.pc is → (∀ i ∈ is, simple i = true) →
    Clean cfg s is → s.pc + 4 * is.length < 2 ^ cfg.xlen →
    (∀ j, j < is.length → s.pc + 4 * j ≠ cfg.halt) →
    (Rv.lts cfg).run is.length s = .ok { is.foldl (sexec cfg) s with pc := s.pc + 4 * is.length }
  | [], s, _, _, _, _, _ => by simp; rfl
  | i :: is, s, hc, hs, hr, hx, hh => by
    obtain ⟨hc0, hv0, hc1⟩ := At.cons cfg hc
    have hi : simple i = true := hs i (by simp)
    have hn : trunc cfg.xlen (s.pc + 4) = s.pc + 4 := by
      rw [show ((s.pc : Int) + 4) = ((s.pc + 4 : Nat) : Int) by push_cast; rfl]
      exact trunc_nat (by simp at hx; omega)
    have h1 := run_one cfg (by simpa using hh 0 (by simp)) hc0 hv0
      (exec_simple cfg s hi (clean_cons cfg |>.1 hr).1)
    rw [hn] at h1
    have hpc : ({ sexec cfg s i with pc := s.pc + 4 } : State).pc = s.pc + 4 := rfl
    have ih := run_seq' is { sexec cfg s i with pc := s.pc + 4 } (by rw [hpc]; exact hc1)
      (fun j hj => hs j (by simp [hj])) (by rw [clean_pc]; exact (clean_cons cfg |>.1 hr).2) (by rw [hpc]; simp at hx; omega)
      (fun j hj => by
        rw [hpc, show s.pc + 4 + 4 * j = s.pc + 4 * (j + 1) by omega]
        exact hh (j + 1) (by simp; omega))
    rw [show (i :: is).length = 1 + is.length by simp; omega, LTS.run_add_ok h1, ih]
    simp only [List.foldl_cons, foldl_sexec_pc]
    rw [show s.pc + 4 + 4 * is.length = s.pc + 4 * (1 + is.length) by omega]

/-- `run_seq'` for a sequence above the address where the machine stops. -/
theorem run_seq (is : List Instr) (s : State) (hc : At cfg s.pc is)
    (hs : ∀ i ∈ is, simple i = true) (hr : Clean cfg s is)
    (hx : s.pc + 4 * is.length < 2 ^ cfg.xlen) (hh : cfg.halt < s.pc) :
    (Rv.lts cfg).run is.length s = .ok { is.foldl (sexec cfg) s with pc := s.pc + 4 * is.length } :=
  run_seq' cfg is s hc hs hr hx fun j _ => by omega

end Exec

end safecc.Compiler.EmitProof
