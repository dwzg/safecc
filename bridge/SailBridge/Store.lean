-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Load

/-!
# Stores

`sb`, `sh`, `sw` and `sd` through the whole step.

The model's `STORE` writes the low `width` bytes of `rs2` at `rs1 + imm`
with `vmem_write` (`Vmem.lean`). safecc's `exec` writes the same bytes
(`storeBytes`, outside its device regions), unless one of them is
read-only (`romStore`): then `fstep` fails and the theorem says nothing.

The step theorem assumes what `run_vmem_write_store` needs: the bytes
lie in a writable PMA region above the model's devices that raises no
exception for a misaligned store, and the access does not wrap around the
address space. The address need not be aligned to the width.

## Main results
- `run_execute_store`, `run_decode_store`: the model's `execute` and
  decoder clause.
- `try_step_store`: the whole step agrees.
-/

set_option autoImplicit false

-- The hypotheses `on_rv32% ...` are `True`, and unused, on RV64.
set_option linter.unusedVariables false

namespace SailBridge

open_model


/-- The model's `STORE`, given the state `T w` that `vmem_write` of the
bytes `w` leaves (`hvm`): the low bytes of `rs2` are written. -/
theorem run_execute_store_of (imm : BitVec 12) (rs1 rs2 : BitVec 5) (n : Nat) (σ : SState)
    (T : BitVec (8 * n) → SState)
    (hn : access_width% n)
    (hvm : ∀ w, run (vmem_write (.Regidx rs1) (sign_extend (m := XLEN) imm) n w (.Store .Data) false false false) σ =
      .ok (.Ok true, T w)) :
    run (execute (.Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, (n : Int))))) σ =
      .ok (RETIRE_SUCCESS, T (BitVec.setWidth (8 * n) (σ.getX rs2.toNat))) := by
  have hle : (((n : Nat) : Int) ≤b ((Functions.xlen_bytes : Nat) : Int)) = true := by
    have : Functions.xlen_bytes = XBYTES := rfl
    simp only [this, decide_eq_true_eq]; omega
  sail_eval [execute, execute_Make_instruction_S, hle, PreSail.sail_assert, run_rX_bits]
  dsimp only [Int.toNat_natCast]
  sail_eval [hvm, RETIRE_SUCCESS]
  cases_width hn <;> rw [setWidth_extract_low _ _ _ (by decide)] <;> rfl

/-- The model's `STORE`, on an address in writable RAM above the
devices, aligned or not: the low bytes of `rs2` replace the memory's. -/
theorem run_execute_store (imm : BitVec 12) (rs1 rs2 : BitVec 5) (n : Nat) (σ : SState)
    (reg : PMA_Region) (hc : MConfig σ)
    (hn : access_width% n)
    (hpma : matching_pma_region (σ.read .pma_regions)
      (.Physaddr (pbits% (σ.getX rs1.toNat + sign_extend (m := XLEN) imm))) n = some reg)
    (hr : reg.attributes.writable = true)
    (hmis : is_aligned_paddr (.Physaddr (pbits% (σ.getX rs1.toNat + sign_extend (m := XLEN) imm))) n = true ∨
      reg.attributes.misaligned_exceptions.load_store = none)
    (hwrap : (σ.getX rs1.toNat + sign_extend (m := XLEN) imm).toNat + n ≤ 2 ^ XLEN)
    (hlo : 201326624 ≤ (σ.getX rs1.toNat + sign_extend (m := XLEN) imm).toNat) :
    run (execute (.Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, (n : Int))))) σ =
      .ok (RETIRE_SUCCESS, σ.writeMem (σ.getX rs1.toNat + sign_extend (m := XLEN) imm).toNat n
        (BitVec.setWidth (8 * n) (σ.getX rs2.toNat))) :=
  run_execute_store_of imm rs1 rs2 n σ
    (fun w => σ.writeMem (σ.getX rs1.toNat + sign_extend (m := XLEN) imm).toNat n w) hn
    (fun w => run_vmem_write_store rs1 (sign_extend (m := XLEN) imm) n w σ reg hn hc.priv hc.mprv hc.pmm
      hc.triggers hc.pmp hpma hr hmis hwrap hlo hc.htif)

/-- The `funct3` of safecc's store is the model's width. -/
theorem st_backwards (o : safecc.Rv.StOp) (h32 : on_rv32% (o ≠ .sd)) :
    width_enc_backwards_matches (BitVec.ofNat 2 o.f3) = true ∧
    width_enc_backwards (BitVec.ofNat 2 o.f3) = (o.bytes : Int) ∧
    ((o.bytes : Int) ≤b ((Functions.xlen_bytes : Nat) : Int)) = true := by
  cases o <;> first | exact ⟨rfl, rfl, rfl⟩ | (simp at h32; done)

/-- Sail's decoder on a word with the `STORE` opcode and the `funct3` of a
store (clause 21). -/
theorem run_decode_store (w : BitVec 32) (σ : SState) (o : safecc.Rv.StOp) (hop : w.toNat % 128 = 35)
    (hf3 : w.toNat / 4096 % 8 = o.f3) (h32 : on_rv32% (o ≠ .sd)) :
    run (ext_decode w) σ = .ok (.Make_instruction_S (.STORE (
      Sail.BitVec.extractLsb w 31 25 +++ Sail.BitVec.extractLsb w 11 7,
      .Regidx (Sail.BitVec.extractLsb w 24 20), .Regidx (Sail.BitVec.extractLsb w 19 15),
      (o.bytes : Int))), σ) := by
  have h14 : w.toNat / 16384 % 2 = 0 := by
    cases o <;> simp [safecc.Rv.StOp.f3] at hf3 <;> omega
  have h12 : Sail.BitVec.extractLsb w 13 12 = BitVec.ofNat 2 o.f3 := by
    apply BitVec.eq_of_toNat_eq; rw [sail_extract_toNat]
    cases o <;> simp [safecc.Rv.StOp.f3] at hf3 ⊢ <;> omega
  clear hf3
  rw [ext_decode_eq]
  repeat dec_skip
  apply run_orElseTry_some
  obtain ⟨h1, h2, h3⟩ := st_backwards o h32
  dec_clause [decTry21, h12, h1, h2, h3]

/-- The `funct3` that names a store is its own. -/
theorem st_ofF3_f3 {a : Nat} {o : safecc.Rv.StOp} (h : safecc.Rv.StOp.ofF3 XLEN a = some o) : a = o.f3 := by
  unfold safecc.Rv.StOp.ofF3 at h
  split at h <;> first | (cases h; rfl) | (simp at h; cases h; rfl) | cases h

/-- A word safecc's decoder reads as a store has the `STORE` opcode and the
operation's `funct3`, and Sail's fields of it are `rs1`, `rs2` and the
offset. -/
theorem decode_store {w : BitVec 32} {o : safecc.Rv.StOp} {rs1 rs2 : safecc.Rv.Reg} {off : Int}
    (h : safecc.Rv.decode XLEN w.toNat = some (.store o rs1 rs2 off)) :
    w.toNat % 128 = 35 ∧ w.toNat / 4096 % 8 = o.f3 ∧
      (Sail.BitVec.extractLsb w 19 15).toNat = rs1.val ∧
      (Sail.BitVec.extractLsb w 24 20).toNat = rs2.val ∧
      safecc.Rv.sext 12 (Sail.BitVec.extractLsb w 31 25 +++ Sail.BitVec.extractLsb w 11 7).toNat = off := by
  have hw := w.isLt
  simp only [safecc.Rv.decode] at h
  (repeat' split at h) <;> first
    | (simp only [Option.map_eq_some_iff, safecc.Rv.Instr.store.injEq] at h
       obtain ⟨o', hof, rfl, rfl, rfl, rfl⟩ := h
       have h3 := st_ofF3_f3 hof
       refine ⟨by assumption, by omega, ?_, ?_, ?_⟩
       · rw [sail_extract_toNat]; simp [safecc.Rv.regOf]; omega
       · rw [sail_extract_toNat]; simp [safecc.Rv.regOf]; omega
       · simp only [HAppend.hAppend, append_toNat, sail_extract_toNat]; congr 1; simp; omega)
    | (simp [Option.map_eq_some_iff] at h; done)
    | (simp only [safecc.Rv.decodeOpImm] at h
       repeat' split at h
       all_goals simp at h)

/-- RV32 has no `sd`: safecc's decoder does not read a word as one (RISC-V
Unprivileged ISA, chapter "RV64I"). -/
theorem decode_store_32 {w : Nat} {o : safecc.Rv.StOp} {rs1 rs2 : safecc.Rv.Reg} {off : Int}
    (h : safecc.Rv.decode XLEN w = some (.store o rs1 rs2 off)) : on_rv32% (o ≠ .sd) := by
  first
    | trivial
    | (simp only [safecc.Rv.decode] at h
       (repeat' split at h) <;> first
         | (simp only [Option.map_eq_some_iff, safecc.Rv.Instr.store.injEq] at h
            obtain ⟨o', hof, rfl, -⟩ := h
            unfold safecc.Rv.StOp.ofF3 at hof
            split at hof <;> first
              | (cases hof; done)
              | (simp at hof; done)
              | (cases hof; decide))
         | (simp [Option.map_eq_some_iff] at h; done)
         | (simp only [safecc.Rv.decodeOpImm] at h
            repeat' split at h
            all_goals simp at h))

/-- The bytes a store of this width writes. -/
theorem st_width (o : safecc.Rv.StOp) (h32 : on_rv32% (o ≠ .sd)) : access_width% o.bytes := by
  cases o <;> first | (simp [safecc.Rv.StOp.bytes]; done) | (simp at h32; done)

/-- **The step agrees** for the stores `sb`, `sh`, `sw` and `sd`
(`try_step_exec`), aligned or not, when the bytes are in writable RAM
above the model's devices that permits misaligned stores, outside
safecc's device regions. safecc's `fstep` succeeds only when no byte is
read-only. -/
theorem try_step_store {cfg : safecc.Rv.Config} (hX : cfg.xlen = XLEN) (n : Nat)
    {s s' : safecc.Rv.State} {σ : SState} {o : safecc.Rv.StOp} {rs1 rs2 : safecc.Rv.Reg} {off : Int}
    {reg dreg : PMA_Region} (hag : Agree s σ) (hc : MConfig σ)
    (hd : safecc.Rv.decode XLEN (safecc.C.Mem.leValue (s.read s.pc 4)) = some (.store o rs1 rs2 off))
    (hs : safecc.Rv.fstep cfg s = .ok s')
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% (σ.read .PC))) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hlo : 201326624 ≤ s.pc)
    (hdev : safecc.C.Interp.inDevice cfg.platform (safecc.Rv.trunc XLEN (s.get rs1 + off)) o.bytes = false)
    (hdpma : matching_pma_region (σ.read .pma_regions)
      (.Physaddr (pbits% (BitVec.ofNat XLEN (safecc.Rv.trunc XLEN (s.get rs1 + off))))) o.bytes = some dreg)
    (hr : dreg.attributes.writable = true)
    (hmis : is_aligned_paddr (.Physaddr (pbits% (BitVec.ofNat XLEN (safecc.Rv.trunc XLEN (s.get rs1 + off))))) o.bytes = true ∨
      dreg.attributes.misaligned_exceptions.load_store = none)
    (hdwrap : safecc.Rv.trunc XLEN (s.get rs1 + off) + o.bytes ≤ 2 ^ XLEN)
    (hdlo : 201326624 ≤ safecc.Rv.trunc XLEN (s.get rs1 + off)) :
    ∃ σ', run (try_step n false) σ = .ok (false, σ') ∧ Agree s' σ' ∧ MConfig σ' ∧
      σ'.read .pma_regions = σ.read .pma_regions ∧ ClintStep s s' (clintOf σ) (clintOf σ') := by
  have hd' := hd
  rw [← hag.word] at hd'
  obtain ⟨hop, hf3, hrs1, hrs2, himm⟩ := decode_store hd'
  have h32 := decode_store_32 hd'
  refine try_step_exec hX n hag hc hd hs hpma hx hlo _
    (fun σ0 => σ0.writeMem (σ0.getX rs1.val + sign_extend (m := XLEN)
      (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 25 +++
        Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 11 7)).toNat o.bytes
      (BitVec.setWidth (8 * o.bytes) (σ0.getX rs2.val)))
    (fun σ0 _ => run_decode_store _ σ0 o hop hf3 h32) (fun σ0 hin hex => ?_)
  have hlt : safecc.Rv.trunc XLEN (s.get rs1 + off) < 2 ^ XLEN := by
    simp only [safecc.Rv.trunc]; omega
  have ha : σ0.getX rs1.val + sign_extend (m := XLEN)
      (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 25 +++
        Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 11 7) =
      BitVec.ofNat XLEN (safecc.Rv.trunc XLEN (s.get rs1 + off)) := by
    apply BitVec.eq_of_toNat_eq
    rw [add_signExtend_toNat _ _ (by decide), toInt_sext, himm, hin.regs rs1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt]
  have hex' := run_execute_store (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 25 +++
      Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 11 7)
    (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 19 15)
    (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 24 20) o.bytes σ0 dreg hin.conf
    (st_width o h32)
    (by rw [hrs1, ha, hin.pma]; exact hdpma) hr (by rw [hrs1, ha]; exact hmis)
    (by rw [hrs1, ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hdwrap)
    (by rw [hrs1, ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hdlo)
  rw [hrs1, hrs2] at hex'
  refine ⟨hex', ?_⟩
  simp only [safecc.Rv.exec, hX, safecc.Rv.romStore, safecc.Rv.storeBytes, hdev, Bool.false_eq_true, ↓reduceIte] at hex
  split at hex
  · cases hex
  split at hex
  · cases hex
  split at hex
  · cases hex
  simp only [Except.ok.injEq] at hex
  subst hex
  have := ExecOut.store hag hin (safecc.Rv.trunc XLEN (s.get rs1 + off)) o.bytes
    (BitVec.setWidth (8 * o.bytes) (σ0.getX rs2.val))
  rw [BitVec.toNat_setWidth, hin.regs rs2] at this
  rw [ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact this

/-- Falling through to the next instruction after a write to the CLINT:
the machine records the event, the model changes the register. -/
theorem ExecOut.store_dev {s : safecc.Rv.State} {σ σ0 : SState} (hag : Agree s σ) (hin : ExecIn s σ σ0)
    (a n v : Nat) :
    ExecOut s { s with events := .vwrite a n ((v % 2 ^ (8 * n) : Nat) : Int) :: s.events,
                        pc := safecc.Rv.trunc XLEN (s.pc + 4) } σ
      (σ0.setClint ((clintOf σ0).write a n (v % 2 ^ (8 * n)))) := by
  refine ⟨hin.conf.setClint _, fun i => hin.regs i, ?_, ?_, hin.pma,
    ⟨[.vwrite a n ((v % 2 ^ (8 * n) : Nat) : Int)], rfl, ?_⟩⟩
  · show (σ0.read .nextPC).toNat = _
    rw [hin.next, addInt_4_toNat, hag.pc]
  · intro x
    show (σ0.mem x).toNat = _
    rw [hin.mem]; exact hag.mem x
  · rw [SState.clintOf_setClint, hin.clint]
    show _ = (clintOf σ).step (.vwrite a n ((v % 2 ^ (8 * n) : Nat) : Int))
    simp only [Clint.step]
    have e : ((2 : Int) ^ (8 * n)) = ((2 ^ (8 * n) : Nat) : Int) := by simp
    rw [e, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))),
      Int.toNat_natCast]

/-- **The step agrees** for a store to the CLINT: a device access of
safecc's platform that the CLINT accepts, in a writable PMA region. safecc's machine records a write event; the model changes the
register as `Clint.write` says, which is what `Clint.run` does with the
event. -/
theorem try_step_store_dev {cfg : safecc.Rv.Config} (hX : cfg.xlen = XLEN) (n : Nat)
    {s s' : safecc.Rv.State} {σ : SState} {o : safecc.Rv.StOp} {rs1 rs2 : safecc.Rv.Reg} {off : Int}
    {reg dreg : PMA_Region} (hag : Agree s σ) (hc : MConfig σ)
    (hd : safecc.Rv.decode XLEN (safecc.C.Mem.leValue (s.read s.pc 4)) = some (.store o rs1 rs2 off))
    (hs : safecc.Rv.fstep cfg s = .ok s')
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% (σ.read .PC))) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hlo : 201326624 ≤ s.pc)
    (hdev : safecc.C.Interp.inDevice cfg.platform (safecc.Rv.trunc XLEN (s.get rs1 + off)) o.bytes = true)
    (hacc : Clint.accepts (safecc.Rv.trunc XLEN (s.get rs1 + off)) o.bytes = true)
    (hdpma : matching_pma_region (σ.read .pma_regions)
      (.Physaddr (pbits% (BitVec.ofNat XLEN (safecc.Rv.trunc XLEN (s.get rs1 + off))))) o.bytes = some dreg)
    (hr : dreg.attributes.writable = true) :
    ∃ σ', run (try_step n false) σ = .ok (false, σ') ∧ Agree s' σ' ∧ MConfig σ' ∧
      σ'.read .pma_regions = σ.read .pma_regions ∧ ClintStep s s' (clintOf σ) (clintOf σ') := by
  have hd' := hd
  rw [← hag.word] at hd'
  obtain ⟨hop, hf3, hrs1, hrs2, himm⟩ := decode_store hd'
  have h32 := decode_store_32 hd'
  have hlt : safecc.Rv.trunc XLEN (s.get rs1 + off) < 2 ^ XLEN := by
    simp only [safecc.Rv.trunc]; omega
  refine try_step_exec hX n hag hc hd hs hpma hx hlo _
    (fun σ0 => σ0.setClint ((clintOf σ0).write (σ0.getX rs1.val + sign_extend (m := XLEN)
      (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 25 +++
        Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 11 7)).toNat o.bytes
      (BitVec.setWidth (8 * o.bytes) (σ0.getX rs2.val)).toNat))
    (fun σ0 _ => run_decode_store _ σ0 o hop hf3 h32) (fun σ0 hin hex => ?_)
  have ha : σ0.getX rs1.val + sign_extend (m := XLEN)
      (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 25 +++
        Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 11 7) =
      BitVec.ofNat XLEN (safecc.Rv.trunc XLEN (s.get rs1 + off)) := by
    apply BitVec.eq_of_toNat_eq
    rw [add_signExtend_toNat _ _ (by decide), toInt_sext, himm, hin.regs rs1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt]
  have hex' := run_execute_store_of (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 25 +++
      Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 11 7)
    (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 19 15)
    (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 24 20) o.bytes σ0 _
    (st_width o h32)
    (fun w => run_vmem_write_clint _ _ o.bytes w σ0 dreg hin.conf
      (by rw [hrs1, ha, hin.pma]; exact hdpma) hr
      (by rw [hrs1, ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hacc))
  rw [hrs1, hrs2] at hex'
  refine ⟨hex', ?_⟩
  simp only [safecc.Rv.exec, hX, safecc.Rv.romStore, safecc.Rv.vacantAccess, safecc.Rv.storeBytes, hdev,
    Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hex
  split at hex
  · cases hex
  simp only [Except.ok.injEq] at hex
  subst hex
  have := ExecOut.store_dev hag hin (safecc.Rv.trunc XLEN (s.get rs1 + off)) o.bytes (s.get rs2)
  rw [ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.toNat_setWidth, hin.regs rs2]
  exact this

end SailBridge
