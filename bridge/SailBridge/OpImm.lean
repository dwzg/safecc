-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Clauses
import SailBridge.Step
import SailBridge.Prefetch

/-!
# Register-immediate instructions (`ITYPE`, `SHIFTIOP`)

`addi`, `slti`, `sltiu`, `xori`, `ori`, `andi`, `slli`, `srli` and `srai`
(RISC-V Unprivileged ISA, "Integer Register-Immediate Instructions"). The
first six are one clause of the Sail decoder (`ITYPE`); each shift is a
clause of its own (`SHIFTIOP`).
- `run_execute_itype`, `run_execute_shiftiop`: what the Sail model's
  `execute` does on a bridge state: it writes `iopValue`, `sopValue`.
  `itype_value`, `shift_value`: that is the value safecc's `IOp.eval`
  computes, so the integer registers stay in agreement.
- `run_decode_itype`, `run_decode_shiftiop`: Sail's decoder, on a word
  with the `OP-IMM` opcode and the operation's `funct3` (and `funct6`,
  for a shift), gives the instruction with the word's fields, and leaves
  the state alone. For `ITYPE` the word must not be a prefetch hint
  (`ZICBOP`, encoded as `ori` with `rd` zero and immediate bits 4–0 equal
  to 0, 1 or 3), which the decoder tries first.
- `decode_itype`, `decode_shift`: a word safecc's decoder reads as one of
  the operations is such a word, with the same fields.
- `try_step_itype`, `try_step_shift`: the whole step agrees. They
  instantiate `try_step_setX` (`SailBridge.Step`) with the lemmas above.
  On a prefetch hint, which safecc reads as `ori` to `x0`, neither model
  changes a register (`SailBridge.Prefetch`, `try_step_exec`).
-/

-- The hypotheses `on_rv32% ...` are `True`, and unused, on RV64.
set_option linter.unusedVariables false

namespace SailBridge

open_model


/-- The value the model's `ITYPE` instruction writes. -/
def iopValue (op : iop) (x immext : BitVec XLEN) : BitVec XLEN :=
  match op with
  | .ADDI => x + immext
  | .SLTI => zero_extend (m := XLEN) (bool_to_bit (zopz0zI_s x immext))
  | .SLTIU => zero_extend (m := XLEN) (bool_to_bit (zopz0zI_u x immext))
  | .ANDI => x &&& immext
  | .ORI => x ||| immext
  | .XORI => x ^^^ immext

/-- What Sail's `execute` does with an `ITYPE` instruction. -/
theorem run_execute_itype (imm : BitVec 12) (rs1 rd : BitVec 5) (op : iop) (σ : SState) :
    run (execute (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, op)))) σ =
      .ok (RETIRE_SUCCESS, σ.setX rd.toNat (iopValue op (σ.getX rs1.toNat) (imm.signExtend XLEN))) := by
  cases op <;>
    (simp only [execute, execute_Make_instruction_I, run_bind, run_rX_bits, run_wX_bits, Except.bind]; rfl)

/-- The model's operation for safecc's (the shifts are another clause). -/
def sailIOp : safecc.Rv.IOp → iop
  | .addi => .ADDI | .slti => .SLTI | .sltiu => .SLTIU | .xori => .XORI | .ori => .ORI | _ => .ANDI

/-- The sign-extended immediate, as safecc truncates it. -/
theorem signExtend_toNat (imm : BitVec 12) : (imm.signExtend XLEN).toNat = safecc.Rv.trunc XLEN imm.toInt := by
  simp only [BitVec.signExtend, BitVec.toNat_ofInt, safecc.Rv.trunc]
  rfl

theorem signExtend_toInt (imm : BitVec 12) : (imm.signExtend XLEN).toInt = imm.toInt := by
  rw [BitVec.toInt_signExtend_of_le (by decide)]

/-- A register's signed value is safecc's `asSigned`. -/
theorem toInt_asSigned (x : BitVec XLEN) : x.toInt = safecc.Rv.asSigned XLEN x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]; simp only [safecc.Rv.asSigned]
  split <;> split <;> omega

/-- Sail's value is safecc's `IOp.eval` on the immediate's value. -/
theorem itype_value (op : safecc.Rv.IOp) (hs : op ≠ .slli ∧ op ≠ .srli ∧ op ≠ .srai) (x : BitVec XLEN)
    (imm : BitVec 12) :
    (iopValue (sailIOp op) x (imm.signExtend XLEN)).toNat = safecc.Rv.IOp.eval XLEN op x.toNat imm.toInt := by
  cases op
  · simp only [sailIOp, iopValue, safecc.Rv.IOp.eval, safecc.Rv.trunc, BitVec.toNat_add, BitVec.signExtend,
      BitVec.toNat_ofInt]
    have hx := x.isLt
    generalize x.toNat = a at hx ⊢
    generalize imm.toInt = t
    omega
  · simp only [sailIOp, iopValue, safecc.Rv.IOp.eval, zopz0zI_s]
    rw [signExtend_toInt, toInt_asSigned]
    by_cases h : safecc.Rv.asSigned XLEN x.toNat < imm.toInt <;> simp only [h, decide_true, decide_false, ↓reduceIte] <;> rfl
  · simp only [sailIOp, iopValue, safecc.Rv.IOp.eval, zopz0zI_u, ← signExtend_toNat, BitVec.toNatInt,
      Int.ofNat_eq_natCast, Int.ofNat_lt]
    by_cases h : x.toNat < (BitVec.signExtend XLEN imm).toNat <;> simp only [h, decide_true, decide_false, ↓reduceIte] <;> rfl
  · simp only [sailIOp, iopValue, safecc.Rv.IOp.eval, ← signExtend_toNat, BitVec.toNat_xor]
  · simp only [sailIOp, iopValue, safecc.Rv.IOp.eval, ← signExtend_toNat, BitVec.toNat_or]
  · simp only [sailIOp, iopValue, safecc.Rv.IOp.eval, ← signExtend_toNat, BitVec.toNat_and]
  all_goals simp at hs

/-- An `ITYPE` instruction in the Sail model and in safecc write the same
register with the same value, so the integer registers stay in
agreement. -/
theorem itype_agrees {s : safecc.Rv.State} {σ : SState} (h : RegsAgree s σ)
    (op : safecc.Rv.IOp) (hs : op ≠ .slli ∧ op ≠ .srli ∧ op ≠ .srai)
    (rd rs1 : safecc.Rv.Reg) (imm : BitVec 12) :
    RegsAgree (s.set rd (safecc.Rv.IOp.eval XLEN op (s.get rs1) imm.toInt))
      (σ.setX rd.val (iopValue (sailIOp op) (σ.getX rs1.val) (imm.signExtend XLEN))) := by
  have := h.set rd (iopValue (sailIOp op) (σ.getX rs1.val) (imm.signExtend XLEN))
  rwa [itype_value op hs, h rs1] at this

/-- The model's operation for a `funct3` of the `ITYPE` clause. -/
def iopOf (f3 : Nat) : iop :=
  if f3 = 0 then .ADDI else if f3 = 2 then .SLTI else if f3 = 3 then .SLTIU
  else if f3 = 4 then .XORI else if f3 = 6 then .ORI else .ANDI

/-- The decoder of the `funct3` field of the `ITYPE` clause. -/
theorem iop_backwards (x : BitVec 3) (h1 : x.toNat ≠ 1) (h5 : x.toNat ≠ 5) (σ : SState) :
    encdec_iop_backwards_matches x = true ∧ run (encdec_iop_backwards x) σ = .ok (iopOf x.toNat, σ) := by
  obtain ⟨⟨n, hn⟩⟩ := x
  match n, hn with
  | 0, _ => exact ⟨rfl, rfl⟩
  | 1, _ => exact absurd rfl h1
  | 2, _ => exact ⟨rfl, rfl⟩
  | 3, _ => exact ⟨rfl, rfl⟩
  | 4, _ => exact ⟨rfl, rfl⟩
  | 5, _ => exact absurd rfl h5
  | 6, _ => exact ⟨rfl, rfl⟩
  | 7, _ => exact ⟨rfl, rfl⟩
  | n + 8, h => exact absurd h (by omega)

/-- Sail's decoder on a word with the `OP-IMM` opcode (`0010011`) and a
`funct3` other than 1 and 5 (the shifts), which is not a prefetch hint:
the `ITYPE` instruction with the word's fields. Clauses 0 to 5 fail on
the opcode or, for the hint, on `hz`. -/
theorem run_decode_itype (w : BitVec 32) (σ : SState) (hop : w.toNat % 128 = 19)
    (h1 : w.toNat / 4096 % 8 ≠ 1) (h5 : w.toNat / 4096 % 8 ≠ 5)
    (hz : w.toNat % 32768 ≠ 24595 ∨ (w.toNat / 1048576 % 32 ≠ 0 ∧ w.toNat / 1048576 % 32 ≠ 1 ∧
      w.toNat / 1048576 % 32 ≠ 3)) :
    run (ext_decode w) σ = .ok (.Make_instruction_I (.ITYPE (Sail.BitVec.extractLsb w 31 20,
      .Regidx (Sail.BitVec.extractLsb w 19 15), .Regidx (Sail.BitVec.extractLsb w 11 7),
      iopOf (w.toNat / 4096 % 8))), σ) := by
  rw [ext_decode_eq]
  iterate 6 dec_skip
  apply run_orElseTry_some
  have e : (Sail.BitVec.extractLsb w 14 12).toNat = w.toNat / 4096 % 8 := by
    rw [sail_extract_toNat]
  obtain ⟨hm, hr⟩ := iop_backwards (Sail.BitVec.extractLsb w 14 12) (by omega) (by omega) σ
  rw [e] at hr
  dec_clause [decTry6, hm, hr]
/-- A word safecc's decoder reads as one of the six `ITYPE` operations has
the `OP-IMM` opcode and a `funct3` other than the shifts', it is not a
prefetch hint unless it is `ori` with `rd` zero, and Sail's fields of it
are the operation, `rd`, `rs1` and `imm`. -/
theorem decode_itype {w : BitVec 32} {op : safecc.Rv.IOp} {rd rs1 : safecc.Rv.Reg} {imm : Int}
    (h : safecc.Rv.decode XLEN w.toNat = some (.opimm op rd rs1 imm))
    (hs : op ≠ .slli ∧ op ≠ .srli ∧ op ≠ .srai) :
    w.toNat % 128 = 19 ∧ w.toNat / 4096 % 8 ≠ 1 ∧ w.toNat / 4096 % 8 ≠ 5 ∧
      (w.toNat % 32768 = 24595 → op = .ori ∧ rd = 0) ∧
      iopOf (w.toNat / 4096 % 8) = sailIOp op ∧
      (Sail.BitVec.extractLsb w 11 7).toNat = rd.val ∧
      (Sail.BitVec.extractLsb w 19 15).toNat = rs1.val ∧
      (Sail.BitVec.extractLsb w 31 20).toInt = imm := by
  simp only [safecc.Rv.decode] at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · split at h <;> simp at h
  split at h
  · simp [Option.map_eq_some_iff] at h
  split at h
  · simp [Option.map_eq_some_iff] at h
  split at h
  · simp [Option.map_eq_some_iff] at h
  split at h
  · rename_i hop
    simp only [safecc.Rv.decodeOpImm] at h
    have hw := w.isLt
    have e : w.toNat / 4096 % 8 = w.toNat / 128 / 32 % 8 := by omega
    split at h
    iterate 6
      · rename_i hf3
        simp only [Option.some.injEq, safecc.Rv.Instr.opimm.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        rw [e, hf3]
        refine ⟨hop, by omega, by omega, ?_, rfl, ?_, ?_, ?_⟩
        · intro hz
          first
            | omega
            | (refine ⟨rfl, Fin.ext ?_⟩
               simp only [safecc.Rv.regOf, Fin.val_zero]
               omega)
        · rw [sail_extract_toNat]; simp [safecc.Rv.regOf]
        · rw [sail_extract_toNat]; simp [safecc.Rv.regOf]; omega
        · rw [BitVec.toInt_eq_toNat_cond, sail_extract_toNat]
          simp only [safecc.Rv.sext]
          split <;> split <;> omega
    all_goals (repeat' split at h)
    all_goals simp at h
    all_goals simp [h] at hs
  split at h
  · simp [Option.map_eq_some_iff] at h
  · simp at h

/-- **The step agrees.** On a word safecc decodes as a register-immediate
operation other than a shift, from states that agree, the model's
`try_step` and safecc's `fstep` reach states that agree, and the model's
configuration holds again. The code is in executable memory (`hpma`,
`hx`) above the model's devices (`hlo`; below are the CLINT and the
signature device). The model reads some encodings of `ori` to `x0` as
prefetch hints; those change nothing in either model. -/
theorem try_step_itype {cfg : safecc.Rv.Config} (hX : cfg.xlen = XLEN) (n : Nat)
    {s s' : safecc.Rv.State} {σ : SState} {op : safecc.Rv.IOp} {rd rs1 : safecc.Rv.Reg} {imm : Int}
    {reg : PMA_Region} (hag : Agree s σ) (hc : MConfig σ)
    (hd : safecc.Rv.decode XLEN (safecc.C.Mem.leValue (s.read s.pc 4)) = some (.opimm op rd rs1 imm))
    (hsh : op ≠ .slli ∧ op ≠ .srli ∧ op ≠ .srai)
    (hs : safecc.Rv.fstep cfg s = .ok s')
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% (σ.read .PC))) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hlo : 201326624 ≤ s.pc) :
    ∃ σ', run (try_step n false) σ = .ok (false, σ') ∧ Agree s' σ' ∧ MConfig σ' ∧
      σ'.read .pma_regions = σ.read .pma_regions ∧ ClintStep s s' (clintOf σ) (clintOf σ') := by
  have hd' := hd
  rw [← hag.word] at hd'
  obtain ⟨hop, h1, h5, hpf, hiop, hrd, hrs1, himm⟩ := decode_itype hd' hsh
  by_cases hp : (σ.readMem (σ.read .PC).toNat 4).toNat % 32768 = 24595 ∧
      ((σ.readMem (σ.read .PC).toNat 4).toNat / 1048576 % 32 = 0 ∨
        (σ.readMem (σ.read .PC).toNat 4).toNat / 1048576 % 32 = 1 ∨
        (σ.readMem (σ.read .PC).toNat 4).toNat / 1048576 % 32 = 3)
  · obtain ⟨rfl, rfl⟩ := hpf hp.1
    obtain ⟨p, hdecp⟩ := run_decode_zicbop _ hp.1 hp.2
    refine try_step_exec hX n hag hc hd hs hpma hx hlo _ (fun σ0 => σ0) (fun σ0 _ => hdecp σ0)
      (fun σ0 hin hex => ⟨run_execute_zicbop p _ _ σ0 hin.conf, ?_⟩)
    simp only [safecc.Rv.exec, hX, Except.ok.injEq] at hex
    subst hex
    exact ExecOut.fall hag hin
  · have hnz : (σ.readMem (σ.read .PC).toNat 4).toNat % 32768 ≠ 24595 ∨
        ((σ.readMem (σ.read .PC).toNat 4).toNat / 1048576 % 32 ≠ 0 ∧
          (σ.readMem (σ.read .PC).toNat 4).toNat / 1048576 % 32 ≠ 1 ∧
          (σ.readMem (σ.read .PC).toNat 4).toNat / 1048576 % 32 ≠ 3) := by omega
    refine try_step_setX hX n hag hc hd hs hpma hx hlo _ rd
      (safecc.Rv.IOp.eval XLEN op (s.get rs1) imm) rd.val
      (fun σ0 => iopValue (sailIOp op) (σ0.getX rs1.val)
        ((Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 20).signExtend XLEN))
      (fun t ht => ?_) (fun σ0 _ => run_decode_itype _ σ0 hop h1 h5 hnz) (fun σ0 => ?_) (fun σ0 hr _ => ?_)
    · simp only [safecc.Rv.exec, hX, Except.ok.injEq] at ht
      exact ht.symm
    · rw [run_execute_itype, hrd, hrs1, hiop]
    · have := itype_agrees hr op hsh rd rs1 (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 20)
      rwa [himm] at this

/-- Truncating a natural number. -/
theorem trunc_natCast (n : Nat) : safecc.Rv.trunc XLEN (n : Int) = n % 2 ^ XLEN := by
  simp only [safecc.Rv.trunc]; omega

/-! ## Shifts by an immediate -/

/-- The value the model's `SHIFTIOP` instruction writes. -/
def sopValue (op : sop) (a : BitVec XLEN) (shamt : BitVec 6) : BitVec XLEN :=
  match op with
  | .SLLI => shift_bits_left a (Sail.BitVec.extractLsb shamt (Functions.log2_xlen -i 1).toNat 0)
  | .SRLI => shift_bits_right a (Sail.BitVec.extractLsb shamt (Functions.log2_xlen -i 1).toNat 0)
  | .SRAI => shift_bits_right_arith a (Sail.BitVec.extractLsb shamt (Functions.log2_xlen -i 1).toNat 0)

/-- What Sail's `execute` does with a shift by an immediate. -/
theorem run_execute_shiftiop (shamt : BitVec 6) (rs1 rd : BitVec 5) (op : sop) (σ : SState) :
    run (execute (.Make_instruction_S (.SHIFTIOP (shamt, .Regidx rs1, .Regidx rd, op)))) σ =
      .ok (RETIRE_SUCCESS, σ.setX rd.toNat (sopValue op (σ.getX rs1.toNat) shamt)) := by
  cases op <;>
    (sail_eval [execute, execute_Make_instruction_S, run_rX_bits, run_wX_bits]; rfl)

/-- The model's operation for safecc's shift. -/
def sailSOp : safecc.Rv.IOp → sop
  | .srli => .SRLI | .srai => .SRAI | _ => .SLLI

/-- The six-bit shift amount is used whole; at `XLEN` 32 its high bit
is zero. -/
theorem shamt6_toNat (shamt : BitVec 6) (h32 : on_rv32% (shamt.toNat < 32)) :
    (Sail.BitVec.extractLsb shamt (Functions.log2_xlen -i 1).toNat 0).toNat = shamt.toNat := by
  rw [sail_extract_toNat]; have := shamt.isLt; simp
  exact Nat.mod_eq_of_lt (by first | exact h32 | exact this)

/-- Sail's value is safecc's `IOp.eval` on the shift amount. -/
theorem shift_value (op : safecc.Rv.IOp) (hs : op = .slli ∨ op = .srli ∨ op = .srai) (a : BitVec XLEN)
    (shamt : BitVec 6) (h32 : on_rv32% (shamt.toNat < 32)) :
    (sopValue (sailSOp op) a shamt).toNat = safecc.Rv.IOp.eval XLEN op a.toNat (shamt.toNat : Int) := by
  rcases hs with rfl | rfl | rfl
  · simp only [sailSOp, sopValue, safecc.Rv.IOp.eval, shift_bits_left, BitVec.shiftLeft_eq',
      BitVec.toNat_shiftLeft, shamt6_toNat _ h32, Nat.shiftLeft_eq, Int.toNat_natCast]
    rw [← trunc_natCast]; simp only [Int.natCast_mul, Int.natCast_pow]; rfl
  · simp only [sailSOp, sopValue, safecc.Rv.IOp.eval, shift_bits_right, BitVec.ushiftRight_eq',
      BitVec.toNat_ushiftRight, shamt6_toNat _ h32, Nat.shiftRight_eq_div_pow, Int.toNat_natCast]
  · simp only [sailSOp, sopValue, safecc.Rv.IOp.eval, shift_bits_right_arith, BitVec.toNatInt,
      Int.ofNat_eq_natCast, Int.toNat_natCast, shamt6_toNat _ h32, BitVec.sshiftRight, BitVec.toNat_ofInt,
      safecc.Rv.trunc, toInt_asSigned]
    rfl

/-- The `funct6` and `funct3` of the model's shifts. -/
def sopFields : sop → Nat × Nat
  | .SLLI => (0, 1) | .SRLI => (0, 5) | .SRAI => (16, 5)

/-- Sail's decoder on a word with the `OP-IMM` opcode and the `funct6`
and `funct3` of a shift: the `SHIFTIOP` instruction with the word's
fields (clauses 7 to 9). The shift amount has six bits; at
`XLEN` 32 the model asks that the high one is zero (`h32`). -/
theorem run_decode_shiftiop (w : BitVec 32) (σ : SState) (op : sop) (hop : w.toNat % 128 = 19)
    (hf6 : w.toNat / 67108864 % 64 = (sopFields op).1) (hf3 : w.toNat / 4096 % 8 = (sopFields op).2)
    (h32 : on_rv32% (w.toNat / 33554432 % 2 = 0)) :
    run (ext_decode w) σ = .ok (.Make_instruction_S (.SHIFTIOP (Sail.BitVec.extractLsb w 25 20,
      .Regidx (Sail.BitVec.extractLsb w 19 15), .Regidx (Sail.BitVec.extractLsb w 11 7), op)), σ) := by
  have h5 : on_rv32% ((BitVec.access (Sail.BitVec.extractLsb w 25 20) 5).toNat = 0) := by
    first
      | trivial
      | (rw [access_eq_zero _ 5 (by decide) (by rw [sail_extract_toNat]; simp; omega)]; rfl)
  rw [ext_decode_eq]
  cases op <;> simp only [sopFields] at hf6 hf3 <;> (repeat dec_skip) <;> apply run_orElseTry_some <;>
    dec_clause [decTry7, decTry8, decTry9, reduceGroundBEq, Bool.true_or, Bool.false_or, h5, decide_true]

/-- A word safecc's decoder reads as a shift by an immediate has the
`OP-IMM` opcode and the shift's `funct6` and `funct3`, and Sail's fields
of it are `rd`, `rs1` and the shift amount. -/
theorem decode_shift {w : BitVec 32} {op : safecc.Rv.IOp} {rd rs1 : safecc.Rv.Reg} {imm : Int}
    (h : safecc.Rv.decode XLEN w.toNat = some (.opimm op rd rs1 imm))
    (hs : op = .slli ∨ op = .srli ∨ op = .srai) :
    w.toNat % 128 = 19 ∧ w.toNat / 67108864 % 64 = (sopFields (sailSOp op)).1 ∧
      w.toNat / 4096 % 8 = (sopFields (sailSOp op)).2 ∧
      (Sail.BitVec.extractLsb w 11 7).toNat = rd.val ∧
      (Sail.BitVec.extractLsb w 19 15).toNat = rs1.val ∧
      ((Sail.BitVec.extractLsb w 25 20).toNat : Int) = imm := by
  simp only [safecc.Rv.decode] at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · split at h <;> simp at h
  split at h
  · simp [Option.map_eq_some_iff] at h
  split at h
  · simp [Option.map_eq_some_iff] at h
  split at h
  · simp [Option.map_eq_some_iff] at h
  split at h
  · rename_i hop
    simp only [safecc.Rv.decodeOpImm] at h
    have hw := w.isLt
    repeat' split at h
    all_goals first
      | (simp only [Option.some.injEq, safecc.Rv.Instr.opimm.injEq] at h
         obtain ⟨rfl, rfl, rfl, rfl⟩ := h
         first
          | (simp at hs; done)
          | (refine ⟨hop, by simp only [sailSOp, sopFields]; omega, by simp only [sailSOp, sopFields]; omega,
              ?_, ?_, ?_⟩
             · rw [sail_extract_toNat]; simp [safecc.Rv.regOf]
             · rw [sail_extract_toNat]; simp [safecc.Rv.regOf]; omega
             · rw [sail_extract_toNat]; simp; omega))
      | cases h
  split at h
  · simp [Option.map_eq_some_iff] at h
  · simp at h

/-- At `XLEN` 32, a word safecc's decoder reads as a shift by an immediate
has a shift amount below 32. -/
theorem decode_shift_amount {w : BitVec 32} {op : safecc.Rv.IOp} {rd rs1 : safecc.Rv.Reg} {imm : Int}
    (h : safecc.Rv.decode XLEN w.toNat = some (.opimm op rd rs1 imm))
    (hs : op = .slli ∨ op = .srli ∨ op = .srai) :
    on_rv32% (w.toNat / 33554432 % 2 = 0) := by
  first
    | trivial
    | (simp only [safecc.Rv.decode] at h
       (repeat' split at h) <;> first
         | (simp [Option.map_eq_some_iff] at h; done)
         | (have hw := w.isLt
            simp only [safecc.Rv.decodeOpImm] at h
            repeat' split at h
            all_goals first
              | (simp only [Option.some.injEq, safecc.Rv.Instr.opimm.injEq] at h
                 obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                 first | (simp at hs; done) | omega)
              | cases h))

/-- **The step agrees**, for the shifts by an immediate (`try_step_setX`). -/
theorem try_step_shift {cfg : safecc.Rv.Config} (hX : cfg.xlen = XLEN) (n : Nat)
    {s s' : safecc.Rv.State} {σ : SState} {op : safecc.Rv.IOp} {rd rs1 : safecc.Rv.Reg} {imm : Int}
    {reg : PMA_Region} (hag : Agree s σ) (hc : MConfig σ)
    (hd : safecc.Rv.decode XLEN (safecc.C.Mem.leValue (s.read s.pc 4)) = some (.opimm op rd rs1 imm))
    (hsh : op = .slli ∨ op = .srli ∨ op = .srai)
    (hs : safecc.Rv.fstep cfg s = .ok s')
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% (σ.read .PC))) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hlo : 201326624 ≤ s.pc) :
    ∃ σ', run (try_step n false) σ = .ok (false, σ') ∧ Agree s' σ' ∧ MConfig σ' ∧
      σ'.read .pma_regions = σ.read .pma_regions ∧ ClintStep s s' (clintOf σ) (clintOf σ') := by
  have hd' := hd
  rw [← hag.word] at hd'
  obtain ⟨hop, hf6, hf3, hrd, hrs1, himm⟩ := decode_shift hd' hsh
  have h32 := decode_shift_amount hd' hsh
  have hsa : on_rv32% ((Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 25 20).toNat < 32) := by
    first
      | trivial
      | (rw [sail_extract_toNat]; simp; omega)
  refine try_step_setX hX n hag hc hd hs hpma hx hlo _ rd
    (safecc.Rv.IOp.eval XLEN op (s.get rs1) imm) rd.val
    (fun σ0 => sopValue (sailSOp op) (σ0.getX rs1.val)
      (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 25 20))
    (fun t ht => ?_) (fun σ0 _ => run_decode_shiftiop _ σ0 _ hop hf6 hf3 h32) (fun σ0 => ?_) (fun σ0 hr _ => ?_)
  · simp only [safecc.Rv.exec, hX, Except.ok.injEq] at ht
    exact ht.symm
  · rw [run_execute_shiftiop, hrd, hrs1]
  · have := hr.set rd (sopValue (sailSOp op) (σ0.getX rs1.val)
      (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 25 20))
    rwa [shift_value op hsh _ _ hsa, hr rs1, himm] at this

end SailBridge
