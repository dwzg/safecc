-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Vmem
import SailBridge.Jump
import SailBridge.Dev

/-!
# Loads

`lb`, `lh`, `lw`, `ld`, `lbu`, `lhu` and `lwu` through the whole step.

The model's `LOAD` reads `width` bytes at `rs1 + imm` with `vmem_read`
(`Vmem.lean`) and writes them to `rd`, sign- or zero-extended. safecc's
`exec` reads the same bytes (`loadBytes`, outside its device regions) and
extends them with `LdOp.extend`.

The step theorem assumes what `run_vmem_read_load` needs: the bytes lie
in a readable PMA region above the model's devices that raises no
exception for a misaligned load, and the access does not wrap around the
address space. The address need not be aligned to the width.

## Main results
- `run_execute_load`, `run_decode_load`: the model's `execute` and decoder
  clause.
- `extend_value_toNat`: the extensions agree.
- `try_step_load`: the whole step agrees.
-/

set_option autoImplicit false

namespace SailBridge

open Sail Sail.ArchSem LeanRV64D LeanRV64D.Functions


/-- The model's `LOAD`, given what `vmem_read` returns (`hvm`): `rd`
becomes the extended bytes. -/
theorem run_execute_load_of (imm : BitVec 12) (rs1 rd : BitVec 5) (u : Bool) (wd : Int) (σ : SState)
    (d : BitVec (8 * wd.toNat))
    (hn : wd.toNat = 1 ∨ wd.toNat = 2 ∨ wd.toNat = 4 ∨ wd.toNat = 8)
    (hvm : run (vmem_read (.Regidx rs1) (sign_extend (m := 64) imm) wd.toNat (.Load .Data) false false false) σ =
      .ok (.Ok d, σ)) :
    run (execute (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, u, wd)))) σ =
      .ok (RETIRE_SUCCESS, σ.setX rd.toNat (extend_value u d)) := by
  have hle : (wd ≤b ((Functions.xlen_bytes : Nat) : Int)) = true := by
    have : Functions.xlen_bytes = 8 := rfl
    simp only [this, decide_eq_true_eq]; omega
  sail_eval [execute, execute_Make_instruction_L, hle, PreSail.sail_assert, hvm, run_wX_bits, RETIRE_SUCCESS]

/-- The model's `LOAD`, on an address in readable RAM above the
devices, aligned or not: `rd` becomes the extended bytes. -/
theorem run_execute_load (imm : BitVec 12) (rs1 rd : BitVec 5) (u : Bool) (wd : Int) (σ : SState)
    (reg : PMA_Region) (hc : MConfig σ)
    (hn : wd.toNat = 1 ∨ wd.toNat = 2 ∨ wd.toNat = 4 ∨ wd.toNat = 8)
    (hpma : matching_pma_region (σ.read .pma_regions)
      (.Physaddr (σ.getX rs1.toNat + sign_extend (m := 64) imm)) wd.toNat = some reg)
    (hr : reg.attributes.readable = true)
    (hmis : reg.attributes.misaligned_exceptions.load_store = none)
    (hwrap : (σ.getX rs1.toNat + sign_extend (m := 64) imm).toNat + wd.toNat ≤ 2 ^ 64)
    (hlo : 201326624 ≤ (σ.getX rs1.toNat + sign_extend (m := 64) imm).toNat) :
    run (execute (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, u, wd)))) σ =
      .ok (RETIRE_SUCCESS, σ.setX rd.toNat (extend_value u
        (σ.readMem (σ.getX rs1.toNat + sign_extend (m := 64) imm).toNat wd.toNat))) :=
  run_execute_load_of imm rs1 rd u wd σ _ hn
    (run_vmem_read_load rs1 _ _ σ reg hn hc.priv hc.mprv hc.pmm hc.triggers hc.pmp hpma hr hmis hwrap hlo hc.htif)

/-- The `funct3` of safecc's load splits into the model's `is_unsigned`
(bit 2) and width (bits 1–0), a valid combination. -/
theorem ld_backwards (o : safecc.Rv.LdOp) :
    bool_bit_backwards_matches (BitVec.ofNat 1 (o.f3 / 4)) = true ∧
    width_enc_backwards_matches (BitVec.ofNat 2 (o.f3 % 4)) = true ∧
    valid_load_encdec ((o.bytes : Int)).toNat (!o.signed) = true ∧
    bool_bit_backwards (BitVec.ofNat 1 (o.f3 / 4)) = !o.signed ∧
    width_enc_backwards (BitVec.ofNat 2 (o.f3 % 4)) = (o.bytes : Int) := by
  cases o <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Sail's decoder on a word with the `LOAD` opcode and the `funct3` of a
load (clause 20). -/
theorem run_decode_load (w : BitVec 32) (σ : SState) (o : safecc.Rv.LdOp) (hop : w.toNat % 128 = 3)
    (hf3 : w.toNat / 4096 % 8 = o.f3) :
    run (ext_decode w) σ = .ok (.Make_instruction_L (.LOAD (Sail.BitVec.extractLsb w 31 20,
      .Regidx (Sail.BitVec.extractLsb w 19 15), .Regidx (Sail.BitVec.extractLsb w 11 7),
      !o.signed, (o.bytes : Int))), σ) := by
  have h14 : Sail.BitVec.extractLsb w 14 14 = BitVec.ofNat 1 (o.f3 / 4) := by
    apply BitVec.eq_of_toNat_eq; rw [sail_extract_toNat]
    cases o <;> simp [safecc.Rv.LdOp.f3] at hf3 ⊢ <;> omega
  have h12 : Sail.BitVec.extractLsb w 13 12 = BitVec.ofNat 2 (o.f3 % 4) := by
    apply BitVec.eq_of_toNat_eq; rw [sail_extract_toNat]
    cases o <;> simp [safecc.Rv.LdOp.f3] at hf3 ⊢ <;> omega
  clear hf3
  rw [ext_decode_eq]
  repeat dec_skip
  apply run_orElseTry_some
  obtain ⟨h1, h2, h3, h4, h5⟩ := ld_backwards o
  dec_clause [decTry20, h14, h12, h1, h2, h3, h4, h5]


/-- The `funct3` that names a load is its own. -/
theorem ld_ofF3_f3 {a : Nat} {o : safecc.Rv.LdOp} (h : safecc.Rv.LdOp.ofF3 64 a = some o) : a = o.f3 := by
  unfold safecc.Rv.LdOp.ofF3 at h
  split at h <;> first | (cases h; rfl) | (simp at h; cases h; rfl) | cases h

/-- A word safecc's decoder reads as a load has the `LOAD` opcode and the
operation's `funct3`, and Sail's fields of it are `rd`, `rs1` and the
offset. -/
theorem decode_load {w : BitVec 32} {o : safecc.Rv.LdOp} {rd rs1 : safecc.Rv.Reg} {off : Int}
    (h : safecc.Rv.decode 64 w.toNat = some (.load o rd rs1 off)) :
    w.toNat % 128 = 3 ∧ w.toNat / 4096 % 8 = o.f3 ∧
      (Sail.BitVec.extractLsb w 11 7).toNat = rd.val ∧
      (Sail.BitVec.extractLsb w 19 15).toNat = rs1.val ∧
      safecc.Rv.sext 12 (Sail.BitVec.extractLsb w 31 20).toNat = off := by
  have hw := w.isLt
  simp only [safecc.Rv.decode] at h
  (repeat' split at h) <;> first
    | (simp only [Option.map_eq_some_iff, safecc.Rv.Instr.load.injEq] at h
       obtain ⟨o', hof, rfl, rfl, rfl, rfl⟩ := h
       have h3 := ld_ofF3_f3 hof
       refine ⟨by assumption, by omega, ?_, ?_, ?_⟩
       · rw [sail_extract_toNat]; simp [safecc.Rv.regOf]
       · rw [sail_extract_toNat]; simp [safecc.Rv.regOf]; omega
       · rw [sail_extract_toNat]; congr 1; simp; omega)
    | (simp [Option.map_eq_some_iff] at h; done)
    | (simp only [safecc.Rv.decodeOpImm] at h
       repeat' split at h
       all_goals simp at h)

/-- The model's extension of a loaded value is safecc's `LdOp.extend`. -/
theorem extend_value_toNat (o : safecc.Rv.LdOp) (n : Nat) (hn : n = o.bytes) (v : BitVec (8 * n)) :
    (extend_value (!o.signed) v).toNat = o.extend 64 v.toNat := by
  have hs : ∀ k (x : BitVec (k + 1)), k + 1 ≤ 64 →
      (Sail.BitVec.signExtend x 64).toNat = safecc.Rv.trunc 64 (safecc.Rv.asSigned (k + 1) x.toNat) := by
    intro k x hk
    rw [← trunc_toInt, Sail.BitVec.signExtend, BitVec.toInt_signExtend_of_le hk, toInt_sext]; rfl
  cases o <;> simp only [safecc.Rv.LdOp.bytes] at hn <;> subst hn
  case lbu | lhu | lwu =>
    have hv := v.isLt
    simp only [extend_value, safecc.Rv.LdOp.signed, safecc.Rv.LdOp.extend, zero_extend,
      Sail.BitVec.zeroExtend, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth]
    omega
  all_goals
    simp only [extend_value, safecc.Rv.LdOp.signed, safecc.Rv.LdOp.extend, safecc.Rv.LdOp.bytes, sign_extend,
      Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    exact hs _ v (by decide)

/-- **The step agrees** for the loads `lb`, `lh`, `lw`, `ld`, `lbu`, `lhu`
and `lwu` (`try_step_exec`), aligned or not, when the bytes are in
readable RAM above the model's devices that permits misaligned loads,
outside safecc's device regions. -/
theorem try_step_load {cfg : safecc.Rv.Config} (hX : cfg.xlen = 64) (n : Nat)
    {s s' : safecc.Rv.State} {σ : SState} {o : safecc.Rv.LdOp} {rd rs1 : safecc.Rv.Reg} {off : Int}
    {reg dreg : PMA_Region} (hag : Agree s σ) (hc : MConfig σ)
    (hd : safecc.Rv.decode 64 (safecc.C.Mem.leValue (s.read s.pc 4)) = some (.load o rd rs1 off))
    (hs : safecc.Rv.fstep cfg s = .ok s')
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (σ.read .PC)) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hlo : 201326624 ≤ s.pc)
    (hdev : safecc.C.Interp.inDevice cfg.platform (safecc.Rv.trunc 64 (s.get rs1 + off)) o.bytes = false)
    (hdpma : matching_pma_region (σ.read .pma_regions)
      (.Physaddr (BitVec.ofNat 64 (safecc.Rv.trunc 64 (s.get rs1 + off)))) o.bytes = some dreg)
    (hr : dreg.attributes.readable = true)
    (hmis : dreg.attributes.misaligned_exceptions.load_store = none)
    (hdwrap : safecc.Rv.trunc 64 (s.get rs1 + off) + o.bytes ≤ 2 ^ 64)
    (hdlo : 201326624 ≤ safecc.Rv.trunc 64 (s.get rs1 + off)) :
    ∃ σ', run (try_step n false) σ = .ok (false, σ') ∧ Agree s' σ' ∧ MConfig σ' ∧
      σ'.read .pma_regions = σ.read .pma_regions ∧ ClintStep s s' (clintOf σ) (clintOf σ') := by
  have hd' := hd
  rw [← hag.word] at hd'
  obtain ⟨hop, hf3, hrd, hrs1, himm⟩ := decode_load hd'
  refine try_step_exec hX n hag hc hd hs hpma hx hlo _
    (fun σ0 => σ0.setX rd.val (extend_value (!o.signed) (σ0.readMem (σ0.getX rs1.val + sign_extend (m := 64)
      (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 20)).toNat o.bytes)))
    (fun σ0 _ => run_decode_load _ σ0 o hop hf3) (fun σ0 hin hex => ?_)
  have hlt : safecc.Rv.trunc 64 (s.get rs1 + off) < 2 ^ 64 := by
    simp only [safecc.Rv.trunc]; omega
  have ha : σ0.getX rs1.val + sign_extend (m := 64)
      (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 20) =
      BitVec.ofNat 64 (safecc.Rv.trunc 64 (s.get rs1 + off)) := by
    apply BitVec.eq_of_toNat_eq
    rw [add_signExtend_toNat _ _ (by decide), toInt_sext, himm, hin.regs rs1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt]
  have hbytes : ((o.bytes : Int)).toNat = o.bytes := rfl
  have hex' := run_execute_load (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 20)
    (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 19 15)
    (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 11 7) (!o.signed) (o.bytes : Int) σ0 dreg hin.conf
    (by cases o <;> simp [safecc.Rv.LdOp.bytes])
    (by rw [hrs1, ha, hin.pma]; exact hdpma) hr hmis
    (by rw [hrs1, ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hdwrap)
    (by rw [hrs1, ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hdlo)
  rw [hrd, hrs1] at hex'
  refine ⟨hex', ?_⟩
  simp only [safecc.Rv.exec, hX, safecc.Rv.loadBytes, hdev, Bool.false_eq_true, ↓reduceIte] at hex
  split at hex
  · cases hex
  simp only [Except.ok.injEq] at hex
  subst hex
  have := ExecOut.fall_set hag hin rd (extend_value (!o.signed) (σ0.readMem (σ0.getX rs1.val +
    sign_extend (m := 64) (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 20)).toNat o.bytes))
  have hv : (extend_value (!o.signed) (σ0.readMem (σ0.getX rs1.val +
      sign_extend (m := 64) (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 20)).toNat o.bytes)).toNat =
      o.extend 64 (safecc.C.Mem.leValue (s.read (safecc.Rv.trunc 64 (s.get rs1 + off)) o.bytes)) := by
    rw [extend_value_toNat o _ rfl, readMem_toNat (s := s) (fun a => by rw [hin.mem]; exact hag.mem a), ha,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [hv] at this
  exact this

/-- Falling through to the next instruction after a device read whose
value `v` is written to `rd`: the event leaves the CLINT as it is. -/
theorem ExecOut.fall_set_read {s : safecc.Rv.State} {σ σ0 : SState} (hag : Agree s σ) (hin : ExecIn s σ σ0)
    (rd : safecc.Rv.Reg) (v : BitVec 64) (a n : Nat) (x : Int) :
    ExecOut s { ({ s with events := .vread a n x :: s.events } : safecc.Rv.State).set rd v.toNat with
        pc := safecc.Rv.trunc 64 (s.pc + 4) } σ (σ0.setX rd.val v) := by
  have h := ExecOut.fall_set (s := { s with events := .vread a n x :: s.events }) (σ := σ) (σ0 := σ0)
    ⟨hag.regs, hag.pc, hag.mem⟩ ⟨hin.conf, hin.regs, hin.pc, hin.al, hin.next, hin.mem, hin.pma, hin.clint⟩
    rd v
  refine ⟨h.conf, h.regs, h.next, h.mem, h.pma, ⟨[.vread a n x], ?_, ?_⟩⟩
  · show (safecc.Rv.State.set _ rd v.toNat).events = _
    rw [events_set]; rfl
  · rw [SState.setX_clint]; exact hin.clint

/-- **The step agrees** for a load from the CLINT: a device access of
safecc's platform that the CLINT accepts, in a readable PMA region, when
the platform's input answers this read with the value of the model's
register (`hbits`). safecc's machine takes that value and records a read
event; the model reads the register. -/
theorem try_step_load_dev {cfg : safecc.Rv.Config} (hX : cfg.xlen = 64) (n : Nat)
    {s s' : safecc.Rv.State} {σ : SState} {o : safecc.Rv.LdOp} {rd rs1 : safecc.Rv.Reg} {off : Int}
    {reg dreg : PMA_Region} (hag : Agree s σ) (hc : MConfig σ)
    (hd : safecc.Rv.decode 64 (safecc.C.Mem.leValue (s.read s.pc 4)) = some (.load o rd rs1 off))
    (hs : safecc.Rv.fstep cfg s = .ok s')
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (σ.read .PC)) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hlo : 201326624 ≤ s.pc)
    (hdev : safecc.C.Interp.inDevice cfg.platform (safecc.Rv.trunc 64 (s.get rs1 + off)) o.bytes = true)
    (hacc : Clint.accepts (safecc.Rv.trunc 64 (s.get rs1 + off)) o.bytes = true)
    (hbits : safecc.C.Interp.deviceBits cfg.platform s.events.reverse
      (safecc.Rv.trunc 64 (s.get rs1 + off)) o.bytes =
      (clintOf σ).read (safecc.Rv.trunc 64 (s.get rs1 + off)) o.bytes)
    (hdpma : matching_pma_region (σ.read .pma_regions)
      (.Physaddr (BitVec.ofNat 64 (safecc.Rv.trunc 64 (s.get rs1 + off)))) o.bytes = some dreg)
    (hr : dreg.attributes.readable = true) :
    ∃ σ', run (try_step n false) σ = .ok (false, σ') ∧ Agree s' σ' ∧ MConfig σ' ∧
      σ'.read .pma_regions = σ.read .pma_regions ∧ ClintStep s s' (clintOf σ) (clintOf σ') := by
  have hd' := hd
  rw [← hag.word] at hd'
  obtain ⟨hop, hf3, hrd, hrs1, himm⟩ := decode_load hd'
  have hlt : safecc.Rv.trunc 64 (s.get rs1 + off) < 2 ^ 64 := by
    simp only [safecc.Rv.trunc]; omega
  have hbytes : ((o.bytes : Int)).toNat = o.bytes := rfl
  -- what the model's `vmem_read` returns in a state the instruction executes in
  have hvm : ∀ σ0, ExecIn s σ σ0 → ∃ d : BitVec (8 * o.bytes),
      run (vmem_read (.Regidx (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 19 15))
        (sign_extend (m := 64) (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 20)) o.bytes
        (.Load .Data) false false false) σ0 = .ok (.Ok d, σ0) ∧
      d.toNat = (clintOf σ).read (safecc.Rv.trunc 64 (s.get rs1 + off)) o.bytes := by
    intro σ0 hin
    have ha : σ0.getX (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 19 15).toNat +
        sign_extend (m := 64) (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 20) =
        BitVec.ofNat 64 (safecc.Rv.trunc 64 (s.get rs1 + off)) := by
      apply BitVec.eq_of_toNat_eq
      rw [hrs1, add_signExtend_toNat _ _ (by decide), toInt_sext, himm, hin.regs rs1, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt]
    obtain ⟨d, hd, hv⟩ := run_vmem_read_clint (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 19 15)
      (sign_extend (m := 64) (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 20)) o.bytes σ0 dreg
      hin.conf (by rw [ha, hin.pma]; exact hdpma) hr
      (by rw [ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hacc)
    refine ⟨d, hd, ?_⟩
    rw [hv, ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hin.clint]
  refine try_step_exec hX n hag hc hd hs hpma hx hlo _
    (fun σ0 => σ0.setX rd.val (BitVec.ofNat 64 (o.extend 64
      ((clintOf σ).read (safecc.Rv.trunc 64 (s.get rs1 + off)) o.bytes))))
    (fun σ0 _ => run_decode_load _ σ0 o hop hf3) (fun σ0 hin hex => ?_)
  obtain ⟨d, hdr, hv⟩ := hvm σ0 hin
  have hex' := run_execute_load_of (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 20)
    (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 19 15)
    (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 11 7) (!o.signed) (o.bytes : Int) σ0 d
    (by cases o <;> simp [safecc.Rv.LdOp.bytes]) hdr
  have hlt' : o.extend 64 ((clintOf σ).read (safecc.Rv.trunc 64 (s.get rs1 + off)) o.bytes) <
      2 ^ 64 := by
    rw [← hv, ← extend_value_toNat o _ rfl d]
    exact (extend_value (!o.signed) d).isLt
  have hval : extend_value (!o.signed) d = BitVec.ofNat 64 (o.extend 64
      ((clintOf σ).read (safecc.Rv.trunc 64 (s.get rs1 + off)) o.bytes)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt', ← hv, extend_value_toNat o _ rfl d]
  rw [hrd, hval] at hex'
  refine ⟨hex', ?_⟩
  simp only [safecc.Rv.exec, hX, safecc.Rv.loadBytes, safecc.Rv.vacantAccess, hdev, Bool.not_true,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hex
  subst hex
  rw [hbits]
  have := ExecOut.fall_set_read hag hin rd (BitVec.ofNat 64 (o.extend 64
      ((clintOf σ).read (safecc.Rv.trunc 64 (s.get rs1 + off)) o.bytes)))
    (safecc.Rv.trunc 64 (s.get rs1 + off)) o.bytes
    ((clintOf σ).read (safecc.Rv.trunc 64 (s.get rs1 + off)) o.bytes)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at this
  exact this

end SailBridge
