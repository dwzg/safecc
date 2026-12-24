-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Clauses
import SailBridge.Step
import SailBridge.OpImm

/-!
# Register-register instructions (`RTYPE`)

`add`, `sub`, `sll`, `slt`, `sltu`, `xor`, `srl`, `sra`, `or` and `and`
(RISC-V Unprivileged ISA, "Integer Register-Register Operations"). The
`M` extension's operations are other clauses of the Sail decoder; see
`SailBridge.Mul`.
- `run_execute_rtype`: the Sail model's `execute` writes `ropValue`;
  `rtype_value`: that is the value safecc's `ROp.eval` computes.
- `run_decode_rtype`: Sail's decoder, on a word with the `OP` opcode and
  the `funct7` and `funct3` of an operation (`ropFields`), gives the
  `RTYPE` instruction with the word's fields. Each operation is a clause
  of its own (clauses 10 to 19). The word must not be a non-temporal
  locality hint (`NTL`: `add x0, x0, x2` to `add x0, x0, x5`), which the
  decoder tries first.
- `run_decode_ntl`, `run_execute_ntl`: the hints decode to `NTL`, which
  does nothing, as does safecc's `add` to `x0`.
- `decode_op`: a word safecc's decoder reads as a register-register
  operation has the `OP` opcode and the operation's `funct7` and `funct3`
  (`ofF_fields`), and the same register fields. `decode_rtype`: for one
  of the ten, these are the fields of `run_decode_rtype`.
- `try_step_op_of`: the whole step agrees for a register-register
  operation, given how the model decodes and executes it; it
  instantiates `try_step_setX` (`SailBridge.Step`).
- `try_step_rtype`: the whole step agrees for the ten.
-/

namespace SailBridge

open_model


/-- The value the model's `RTYPE` instruction writes. -/
def ropValue (op : rop) (a b : BitVec XLEN) : BitVec XLEN :=
  match op with
  | .ADD => a + b
  | .SLT => zero_extend (m := XLEN) (bool_to_bit (zopz0zI_s a b))
  | .SLTU => zero_extend (m := XLEN) (bool_to_bit (zopz0zI_u a b))
  | .AND => a &&& b
  | .OR => a ||| b
  | .XOR => a ^^^ b
  | .SLL => shift_bits_left a (Sail.BitVec.extractLsb b (Functions.log2_xlen -i 1).toNat 0)
  | .SRL => shift_bits_right a (Sail.BitVec.extractLsb b (Functions.log2_xlen -i 1).toNat 0)
  | .SUB => a - b
  | .SRA => shift_bits_right_arith a (Sail.BitVec.extractLsb b (Functions.log2_xlen -i 1).toNat 0)

/-- What Sail's `execute` does with an `RTYPE` instruction. -/
theorem run_execute_rtype (rs2 rs1 rd : BitVec 5) (op : rop) (σ : SState) :
    run (execute (.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))) σ =
      .ok (RETIRE_SUCCESS, σ.setX rd.toNat (ropValue op (σ.getX rs1.toNat) (σ.getX rs2.toNat))) := by
  cases op <;>
    (simp only [execute, execute_Make_instruction_R, run_bind, run_rX_bits, run_wX_bits, Except.bind]; rfl)

/-- The shift amount: the low six bits of the second operand. -/
theorem shamt_toNat (b : BitVec XLEN) :
    (Sail.BitVec.extractLsb b (Functions.log2_xlen -i 1).toNat 0).toNat = b.toNat % XLEN := by
  rw [sail_extract_toNat]; simp; rfl

/-- The model's operation for safecc's (the `M` operations are other
clauses). -/
def sailROp : safecc.Rv.ROp → rop
  | .add => .ADD | .sub => .SUB | .sll => .SLL | .slt => .SLT | .sltu => .SLTU | .xor => .XOR
  | .srl => .SRL | .sra => .SRA | .or => .OR | _ => .AND

/-- safecc's operation is one of the ten of the base instruction set. -/
def BaseROp (o : safecc.Rv.ROp) : Prop :=
  o ≠ .mul ∧ o ≠ .div ∧ o ≠ .divu ∧ o ≠ .rem ∧ o ≠ .remu

/-- Sail's value is safecc's `ROp.eval`. -/
theorem rtype_value (o : safecc.Rv.ROp) (hb : BaseROp o) (a b : BitVec XLEN) :
    (ropValue (sailROp o) a b).toNat = safecc.Rv.ROp.eval XLEN o a.toNat b.toNat := by
  have ha := a.isLt
  have hb' := b.isLt
  cases o
  case add =>
    simp only [sailROp, ropValue, safecc.Rv.ROp.eval, safecc.Rv.trunc, BitVec.toNat_add]; omega
  case sub =>
    simp only [sailROp, ropValue, safecc.Rv.ROp.eval, safecc.Rv.trunc, BitVec.toNat_sub]; omega
  case sll =>
    simp only [sailROp, ropValue, safecc.Rv.ROp.eval, shift_bits_left, BitVec.shiftLeft_eq',
      BitVec.toNat_shiftLeft, shamt_toNat, Nat.shiftLeft_eq]
    rw [← trunc_natCast]; simp only [Int.natCast_mul, Int.natCast_pow]; rfl
  case slt =>
    simp only [sailROp, ropValue, safecc.Rv.ROp.eval, zopz0zI_s]
    rw [toInt_asSigned, toInt_asSigned]
    by_cases h : safecc.Rv.asSigned XLEN a.toNat < safecc.Rv.asSigned XLEN b.toNat <;>
      simp only [h, decide_true, decide_false, ↓reduceIte] <;> rfl
  case sltu =>
    simp only [sailROp, ropValue, safecc.Rv.ROp.eval, zopz0zI_u, BitVec.toNatInt, Int.ofNat_eq_natCast,
      Int.ofNat_lt]
    by_cases h : a.toNat < b.toNat <;> simp only [h, decide_true, decide_false, ↓reduceIte] <;> rfl
  case xor => simp only [sailROp, ropValue, safecc.Rv.ROp.eval, BitVec.toNat_xor]
  case srl =>
    simp only [sailROp, ropValue, safecc.Rv.ROp.eval, shift_bits_right, BitVec.ushiftRight_eq',
      BitVec.toNat_ushiftRight, shamt_toNat, Nat.shiftRight_eq_div_pow]
  case sra =>
    simp only [sailROp, ropValue, safecc.Rv.ROp.eval, shift_bits_right_arith, BitVec.toNatInt,
      Int.ofNat_eq_natCast, Int.toNat_natCast, shamt_toNat, BitVec.sshiftRight, BitVec.toNat_ofInt,
      safecc.Rv.trunc, toInt_asSigned]
    rfl
  case or => simp only [sailROp, ropValue, safecc.Rv.ROp.eval, BitVec.toNat_or]
  case and => simp only [sailROp, ropValue, safecc.Rv.ROp.eval, BitVec.toNat_and]
  all_goals simp [BaseROp] at hb

/-- The `funct7` and `funct3` of the model's `RTYPE` operations. -/
def ropFields : rop → Nat × Nat
  | .ADD => (0, 0) | .SLT => (0, 2) | .SLTU => (0, 3) | .AND => (0, 7) | .OR => (0, 6)
  | .XOR => (0, 4) | .SLL => (0, 1) | .SRL => (0, 5) | .SUB => (32, 0) | .SRA => (32, 5)

/-- Sail's decoder on a word with the `OP` opcode (`0110011`) and the
`funct7` and `funct3` of an `RTYPE` operation, which is not an `NTL`
hint (`hntl`): the `RTYPE` instruction with the word's fields. The
clauses before the operation's own fail on the opcode, `funct7` or
`funct3`. -/
theorem run_decode_rtype (w : BitVec 32) (σ : SState) (op : rop) (hop : w.toNat % 128 = 51)
    (hf7 : w.toNat / 33554432 % 128 = (ropFields op).1) (hf3 : w.toNat / 4096 % 8 = (ropFields op).2)
    (hntl : w.toNat % 1048576 ≠ 51 ∨ w.toNat / 33554432 % 128 ≠ 0 ∨
      w.toNat / 1048576 % 32 < 2 ∨ 5 < w.toNat / 1048576 % 32) :
    run (ext_decode w) σ = .ok (.Make_instruction_R (.RTYPE (.Regidx (Sail.BitVec.extractLsb w 24 20),
      .Regidx (Sail.BitVec.extractLsb w 19 15), .Regidx (Sail.BitVec.extractLsb w 11 7), op)), σ) := by
  rw [ext_decode_eq]
  cases op <;> simp only [ropFields] at hf7 hf3 <;> (repeat dec_skip) <;> apply run_orElseTry_some <;>
    dec_clause [decTry10, decTry11, decTry12, decTry13, decTry14, decTry15, decTry16, decTry17, decTry18,
      decTry19]

/-- A word safecc's decoder reads as a register-register operation has
the `OP` opcode, its `funct7` and `funct3` name the operation, and Sail's
fields of it are `rd`, `rs1` and `rs2`. -/
theorem decode_op {w : BitVec 32} {o : safecc.Rv.ROp} {rd rs1 rs2 : safecc.Rv.Reg}
    (h : safecc.Rv.decode XLEN w.toNat = some (.op o rd rs1 rs2)) :
    w.toNat % 128 = 51 ∧
      safecc.Rv.ROp.ofF (w.toNat / 33554432 % 128) (w.toNat / 4096 % 8) = some o ∧
      (Sail.BitVec.extractLsb w 11 7).toNat = rd.val ∧
      (Sail.BitVec.extractLsb w 19 15).toNat = rs1.val ∧
      (Sail.BitVec.extractLsb w 24 20).toNat = rs2.val := by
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
  · simp only [safecc.Rv.decodeOpImm] at h
    repeat' split at h
    all_goals simp at h
  split at h
  · rename_i hop
    simp only [Option.map_eq_some_iff, safecc.Rv.Instr.op.injEq] at h
    obtain ⟨o', hof, rfl, rfl, rfl, rfl⟩ := h
    have hw := w.isLt
    refine ⟨hop, ?_, ?_, ?_, ?_⟩
    · rw [← hof]; congr 1 <;> omega
    · rw [sail_extract_toNat]; simp [safecc.Rv.regOf]
    · rw [sail_extract_toNat]; simp [safecc.Rv.regOf]; omega
    · rw [sail_extract_toNat]; simp [safecc.Rv.regOf]; omega
  · simp at h

/-- The `funct7` and `funct3` that name an operation are its own. -/
theorem ofF_fields {a b : Nat} {o : safecc.Rv.ROp} (h : safecc.Rv.ROp.ofF a b = some o) :
    a = o.f7 ∧ b = o.f3 := by
  unfold safecc.Rv.ROp.ofF at h
  split at h <;> first | (cases h; exact ⟨rfl, rfl⟩) | cases h

/-- A word safecc's decoder reads as one of the ten base register-register
operations has the `OP` opcode and the operation's `funct7` and `funct3`,
and Sail's fields of it are `rd`, `rs1` and `rs2`. -/
theorem decode_rtype {w : BitVec 32} {o : safecc.Rv.ROp} {rd rs1 rs2 : safecc.Rv.Reg}
    (h : safecc.Rv.decode XLEN w.toNat = some (.op o rd rs1 rs2)) (hb : BaseROp o) :
    w.toNat % 128 = 51 ∧ w.toNat / 33554432 % 128 = (ropFields (sailROp o)).1 ∧
      w.toNat / 4096 % 8 = (ropFields (sailROp o)).2 ∧
      (Sail.BitVec.extractLsb w 11 7).toNat = rd.val ∧
      (Sail.BitVec.extractLsb w 19 15).toNat = rs1.val ∧
      (Sail.BitVec.extractLsb w 24 20).toNat = rs2.val := by
  obtain ⟨hop, hof, hrd, hrs1, hrs2⟩ := decode_op h
  obtain ⟨h7, h3⟩ := ofF_fields hof
  refine ⟨hop, ?_, ?_, hrd, hrs1, hrs2⟩
  · rw [h7]; cases o <;> first | rfl | (simp [BaseROp] at hb; done)
  · rw [h3]; cases o <;> first | rfl | (simp [BaseROp] at hb; done)

/-- **The step of a register-register operation**, given how the model
decodes and executes it: if the model's decoder reads the word as `instr`,
`instr` writes `val` of the two source registers to `rd`, and `val` is
safecc's `ROp.eval`, the two steps agree (`try_step_setX`). -/
theorem try_step_op_of {cfg : safecc.Rv.Config} (hX : cfg.xlen = XLEN) (n : Nat)
    {s s' : safecc.Rv.State} {σ : SState} {o : safecc.Rv.ROp} {rd rs1 rs2 : safecc.Rv.Reg}
    {reg : PMA_Region} (hag : Agree s σ) (hc : MConfig σ)
    (hd : safecc.Rv.decode XLEN (safecc.C.Mem.leValue (s.read s.pc 4)) = some (.op o rd rs1 rs2))
    (hs : safecc.Rv.fstep cfg s = .ok s')
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% (σ.read .PC))) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hlo : 201326624 ≤ s.pc)
    (instr : instruction) (val : BitVec XLEN → BitVec XLEN → BitVec XLEN)
    (hdec : ∀ σ0, MConfig σ0 →
      run (ext_decode (σ.readMem (σ.read .PC).toNat 4)) σ0 = .ok (instr, σ0))
    (hexec : ∀ σ0, run (execute instr) σ0 =
      .ok (RETIRE_SUCCESS, σ0.setX rd.val (val (σ0.getX rs1.val) (σ0.getX rs2.val))))
    (hval : ∀ a b, (val a b).toNat = safecc.Rv.ROp.eval XLEN o a.toNat b.toNat) :
    ∃ σ', run (try_step n false) σ = .ok (false, σ') ∧ Agree s' σ' ∧ MConfig σ' ∧
      σ'.read .pma_regions = σ.read .pma_regions ∧ ClintStep s s' (clintOf σ) (clintOf σ') := by
  refine try_step_setX hX n hag hc hd hs hpma hx hlo instr rd
    (safecc.Rv.ROp.eval XLEN o (s.get rs1) (s.get rs2)) rd.val
    (fun σ0 => val (σ0.getX rs1.val) (σ0.getX rs2.val))
    (fun t ht => ?_) hdec hexec (fun σ0 hr _ => ?_)
  · simp only [safecc.Rv.exec, hX, Except.ok.injEq] at ht
    exact ht.symm
  · have := hr.set rd (val (σ0.getX rs1.val) (σ0.getX rs2.val))
    rwa [hval, hr rs1, hr rs2] at this

/-! ## The `NTL` hints

`add x0, x0, x2` to `add x0, x0, x5` are the non-temporal locality hints
of `Zihintntl`, which the model has enabled. It decodes them as `NTL`,
which does nothing; safecc decodes them as `add`, which writes `x0`, that
is, nothing. -/

/-- `Zihintntl` is enabled. -/
theorem run_zihintntl (σ : SState) : run (currentlyEnabled .Ext_Zihintntl) σ = .ok (true, σ) := by
  simp only [currentlyEnabled, hartSupports]; rfl

/-- The fields 2 to 5 are the four hints. -/
theorem ntl_backwards (x : BitVec 5) (h : 2 ≤ x.toNat ∧ x.toNat ≤ 5) :
    encdec_ntl_backwards_matches x = true ∧
      ∃ op, ∀ σ : SState, run (encdec_ntl_backwards x) σ = .ok (op, σ) := by
  obtain ⟨⟨n, hn⟩⟩ := x
  simp only [BitVec.toNat_ofFin] at h
  match n, hn, h with
  | 2, _, _ => exact ⟨rfl, _, fun _ => rfl⟩
  | 3, _, _ => exact ⟨rfl, _, fun _ => rfl⟩
  | 4, _, _ => exact ⟨rfl, _, fun _ => rfl⟩
  | 5, _, _ => exact ⟨rfl, _, fun _ => rfl⟩
  | 0, _, h | 1, _, h => exact absurd h (by omega)
  | n + 6, _, h => exact absurd h (by omega)

/-- Sail's decoder on `add x0, x0, rs2` with `rs2` from 2 to 5: an `NTL`
hint (clause 1). -/
theorem run_decode_ntl (w : BitVec 32) (h20 : w.toNat % 1048576 = 51)
    (hf7 : w.toNat / 33554432 % 128 = 0)
    (hr : 2 ≤ w.toNat / 1048576 % 32 ∧ w.toNat / 1048576 % 32 ≤ 5) :
    ∃ op, ∀ σ : SState, run (ext_decode w) σ = .ok (.Make_instruction_N (.NTL op), σ) := by
  obtain ⟨hm, op, hop⟩ := ntl_backwards (Sail.BitVec.extractLsb w 24 20)
    (by rw [sail_extract_toNat]; simpa using hr)
  refine ⟨op, fun σ => ?_⟩
  rw [ext_decode_eq]
  dec_skip
  apply run_orElseTry_some
  dec_clause [decTry1, hm, hop σ, run_zihintntl]

/-- The model's `NTL` does nothing. -/
theorem run_execute_ntl (op : ntl_type) (σ : SState) :
    run (execute (.Make_instruction_N (.NTL op))) σ = .ok (RETIRE_SUCCESS, σ) := by
  sail_eval [execute, execute_Make_instruction_N]

/-- **The step agrees.** On a word safecc decodes as one of the ten base
register-register operations, from states that agree, the model's
`try_step` and safecc's `fstep` reach states that agree, and the model's
configuration holds again (`try_step_op_of`; for an `NTL` hint,
`try_step_exec`). -/
theorem try_step_rtype {cfg : safecc.Rv.Config} (hX : cfg.xlen = XLEN) (n : Nat)
    {s s' : safecc.Rv.State} {σ : SState} {o : safecc.Rv.ROp} {rd rs1 rs2 : safecc.Rv.Reg}
    {reg : PMA_Region} (hag : Agree s σ) (hc : MConfig σ)
    (hd : safecc.Rv.decode XLEN (safecc.C.Mem.leValue (s.read s.pc 4)) = some (.op o rd rs1 rs2))
    (hb : BaseROp o)
    (hs : safecc.Rv.fstep cfg s = .ok s')
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% (σ.read .PC))) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hlo : 201326624 ≤ s.pc) :
    ∃ σ', run (try_step n false) σ = .ok (false, σ') ∧ Agree s' σ' ∧ MConfig σ' ∧
      σ'.read .pma_regions = σ.read .pma_regions ∧ ClintStep s s' (clintOf σ) (clintOf σ') := by
  have hd' := hd
  rw [← hag.word] at hd'
  obtain ⟨hop, hf7, hf3, hrd, hrs1, hrs2⟩ := decode_rtype hd' hb
  by_cases hn : (σ.readMem (σ.read .PC).toNat 4).toNat % 1048576 = 51 ∧
      (σ.readMem (σ.read .PC).toNat 4).toNat / 33554432 % 128 = 0 ∧
      2 ≤ (σ.readMem (σ.read .PC).toNat 4).toNat / 1048576 % 32 ∧
      (σ.readMem (σ.read .PC).toNat 4).toNat / 1048576 % 32 ≤ 5
  · obtain ⟨h20, h7, hr⟩ := hn
    have hrd0 : rd = 0 := by
      rw [sail_extract_toNat] at hrd
      simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd] at hrd
      apply Fin.ext
      simp only [Fin.val_zero]
      omega
    obtain ⟨op, hdecn⟩ := run_decode_ntl _ h20 h7 hr
    refine try_step_exec hX n hag hc hd hs hpma hx hlo _ (fun σ0 => σ0) (fun σ0 _ => hdecn σ0)
      (fun σ0 hin hex => ⟨run_execute_ntl op σ0, ?_⟩)
    simp only [safecc.Rv.exec, hX, Except.ok.injEq] at hex
    subst hex
    subst hrd0
    exact ExecOut.fall hag hin
  · have hntl : (σ.readMem (σ.read .PC).toNat 4).toNat % 1048576 ≠ 51 ∨
        (σ.readMem (σ.read .PC).toNat 4).toNat / 33554432 % 128 ≠ 0 ∨
        (σ.readMem (σ.read .PC).toNat 4).toNat / 1048576 % 32 < 2 ∨
        5 < (σ.readMem (σ.read .PC).toNat 4).toNat / 1048576 % 32 := by omega
    exact try_step_op_of hX n hag hc hd hs hpma hx hlo _ (ropValue (sailROp o))
      (fun σ0 _ => run_decode_rtype _ σ0 _ hop hf7 hf3 hntl)
      (fun σ0 => by rw [run_execute_rtype, hrd, hrs1, hrs2]) (rtype_value o hb)

end SailBridge
