-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.OpImm
import SailBridge.Mul
import SailBridge.Utype
import SailBridge.Jump
import SailBridge.Load
import SailBridge.Store

/-!
# One step, for every instruction

`try_step_agree` collects the step theorems of the instruction classes:
whatever instruction safecc decodes at `pc`, if its `fstep` succeeds,
the Sail model's `try_step` reaches a state that agrees, and the model's
configuration holds again.

A load or store adds assumptions about its address (`DataOk`), one of
two cases:
- memory (`AccessOk`): the bytes are outside safecc's device regions and
  in a readable (load) or writable (store) PMA region above the model's
  devices, the access does not wrap around the address space, and it is
  aligned to the width, or the region permits misaligned accesses;
- the CLINT (`DevOk`): the access is a device access of safecc's
  platform that the CLINT accepts, and the PMA region that holds it is
  readable (load) or writable (store). For a load, the platform's input
  answers the read with the value of the model's register.

The conclusion says what the step does to the CLINT's registers
(`ClintStep`): they are those before the step after the device events
the step added.

The other instructions need none.
-/

set_option autoImplicit false

namespace SailBridge

open_model


/-- An access of `n` bytes at `a` that the step theorems cover: outside
safecc's device regions, not wrapping around the address space, above the
model's devices and in a region of the PMA regions `R` that has the
attribute `attr`; and the address is a multiple of `n`, or the region
permits misaligned loads and stores. -/
def AccessOk (cfg : safecc.Rv.Config) (R : List PMA_Region) (attr : PMA → Bool) (a n : Nat) : Prop :=
  safecc.C.Interp.inDevice cfg.platform a n = false ∧
    (∃ reg, matching_pma_region R (.Physaddr (pbits% (BitVec.ofNat XLEN a))) n = some reg ∧
      attr reg.attributes = true ∧
      (a % n = 0 ∨ reg.attributes.misaligned_exceptions.load_store = none)) ∧
    a + n ≤ 2 ^ XLEN ∧ 201326624 ≤ a

/-- An access of `n` bytes at `a` to the CLINT that the step theorems
cover: it is a device access of safecc's platform, one the CLINT accepts,
and it lies in a region of the PMA regions `R` that has the attribute
`attr`. -/
def DevOk (cfg : safecc.Rv.Config) (R : List PMA_Region) (attr : PMA → Bool) (a n : Nat) : Prop :=
  safecc.C.Interp.inDevice cfg.platform a n = true ∧ Clint.accepts a n = true ∧
    ∃ reg, matching_pma_region R (.Physaddr (pbits% (BitVec.ofNat XLEN a))) n = some reg ∧ attr reg.attributes = true

/-- An address below `2 ^ XLEN` that is a multiple of `n` is aligned for the
model. -/
theorem aligned_paddr {a n : Nat} (h : a % n = 0) (ha : a < 2 ^ XLEN) :
    is_aligned_paddr (.Physaddr (pbits% (BitVec.ofNat XLEN a))) n = true := by
  show (Int.tmod (((pbits% (BitVec.ofNat XLEN a)).toNat : Nat) : Int) (n : Int) == 0) = true
  rw [pbits_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, ← Int.ofNat_tmod, h]
  rfl

/-- What the step theorems assume of the address of a load or a store:
memory (`AccessOk`) or the CLINT (`DevOk`); nothing for another
instruction. For a load from the CLINT, whose registers are `c`, the
platform's input answers the read with the register's value. -/
def DataOk (c : Clint) (cfg : safecc.Rv.Config) (R : List PMA_Region) (s : safecc.Rv.State) :
    safecc.Rv.Instr → Prop
  | .load o _ rs1 off =>
    AccessOk cfg R (·.readable) (safecc.Rv.trunc XLEN (s.get rs1 + off)) o.bytes ∨
      (DevOk cfg R (·.readable) (safecc.Rv.trunc XLEN (s.get rs1 + off)) o.bytes ∧
        safecc.C.Interp.deviceBits cfg.platform s.events.reverse (safecc.Rv.trunc XLEN (s.get rs1 + off)) o.bytes =
          c.read (safecc.Rv.trunc XLEN (s.get rs1 + off)) o.bytes)
  | .store o rs1 _ off =>
    AccessOk cfg R (·.writable) (safecc.Rv.trunc XLEN (s.get rs1 + off)) o.bytes ∨
      DevOk cfg R (·.writable) (safecc.Rv.trunc XLEN (s.get rs1 + off)) o.bytes
  | _ => True

/-- **The step agrees, for every instruction.** From states that agree
(`Agree`), in the configuration `MConfig`, with the code in executable
memory above the model's devices: if safecc decodes the word at `pc` as
`i`, its `fstep` succeeds with `s'`, and a load's or store's address is
one the theorems cover (`DataOk`: memory, or a register of the CLINT),
then the Sail model's `try_step`
returns `false` (the hart is not waiting) in a state that agrees with
`s'`, the configuration holds again, the PMA regions are unchanged, and
the CLINT's registers are those before the step after the device events
the step added (`ClintStep`). -/
theorem try_step_agree {cfg : safecc.Rv.Config} (hX : cfg.xlen = XLEN) (n : Nat)
    {s s' : safecc.Rv.State} {σ : SState} {i : safecc.Rv.Instr}
    {reg : PMA_Region} (hag : Agree s σ) (hc : MConfig σ)
    (hd : safecc.Rv.decode XLEN (safecc.C.Mem.leValue (s.read s.pc 4)) = some i)
    (hs : safecc.Rv.fstep cfg s = .ok s')
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% (σ.read .PC))) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hlo : 201326624 ≤ s.pc)
    (hdata : DataOk (clintOf σ) cfg (σ.read .pma_regions) s i) :
    ∃ σ', run (try_step n false) σ = .ok (false, σ') ∧ Agree s' σ' ∧ MConfig σ' ∧
      σ'.read .pma_regions = σ.read .pma_regions ∧ ClintStep s s' (clintOf σ) (clintOf σ') := by
  cases i with
  | lui rd imm => exact try_step_lui hX n hag hc hd hs hpma hx hlo
  | auipc rd imm => exact try_step_auipc hX n hag hc hd hs hpma hx hlo
  | jal rd off => exact try_step_jal hX n hag hc hd hs hpma hx hlo
  | jalr rd rs1 off => exact try_step_jalr hX n hag hc hd hs hpma hx hlo
  | branch o rs1 rs2 off => exact try_step_branch hX n hag hc hd hs hpma hx hlo
  | load o rd rs1 off =>
    rcases hdata with ⟨hdev, ⟨dreg, hdpma, hr, hmis⟩, hwrap, hdlo⟩ | ⟨⟨hdev, hacc, dreg, hdpma, hr⟩, hbits⟩
    · exact try_step_load hX n hag hc hd hs hpma hx hlo hdev hdpma hr
        (hmis.imp (fun h => aligned_paddr h (by simp only [safecc.Rv.trunc]; omega)) id) hwrap hdlo
    · exact try_step_load_dev hX n hag hc hd hs hpma hx hlo hdev hacc hbits hdpma hr
  | store o rs1 rs2 off =>
    rcases hdata with ⟨hdev, ⟨dreg, hdpma, hr, hmis⟩, hwrap, hdlo⟩ | ⟨hdev, hacc, dreg, hdpma, hr⟩
    · exact try_step_store hX n hag hc hd hs hpma hx hlo hdev hdpma hr
        (hmis.imp (fun h => aligned_paddr h (by simp only [safecc.Rv.trunc]; omega)) id) hwrap hdlo
    · exact try_step_store_dev hX n hag hc hd hs hpma hx hlo hdev hacc hdpma hr
  | opimm o rd rs1 imm =>
    by_cases hsh : o = .slli ∨ o = .srli ∨ o = .srai
    · exact try_step_shift hX n hag hc hd hsh hs hpma hx hlo
    · exact try_step_itype hX n hag hc hd ⟨fun h => hsh (.inl h), fun h => hsh (.inr (.inl h)),
        fun h => hsh (.inr (.inr h))⟩ hs hpma hx hlo
  | op o rd rs1 rs2 => exact try_step_op hX n hag hc hd hs hpma hx hlo
  | ecall => exact nomatch (fstep_decoded hX hd hs).2

end SailBridge
