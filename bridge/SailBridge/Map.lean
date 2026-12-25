-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Run

/-!
# The memory map

The run theorem (`frun_agree`) assumes that safecc's code is where the
model can fetch it (`CodeOk`) and that safecc's memory is memory of the
model (`MemOk`). This file derives both from the two memory maps:
- the model's: its PMA regions, of which a range `[lo, hi)` is main
  memory (`MainAt`: readable, writable and executable). `MainAt.head` and
  `MainAt.cons` find the range in a list of regions. Whether it permits
  misaligned loads and stores (`MisalignedAt`) matters only for a machine
  of safecc that performs them;
- safecc's: every address outside `[lo, hi)` is vacant, the code is inside
  it, and the platform has no device regions, or its device is the CLINT
  and the model may read and write the CLINT's registers (`DevicesOk`,
  `ClintAt`; `ClintAt.head` and `ClintAt.cons` find them in a list of
  regions).

`frun_agree_main` is the run theorem with these assumptions in place of
`CodeOk` and `RunOk`.
-/

set_option autoImplicit false

namespace SailBridge

open_model

variable {c0 : Clint}

/-- `[lo, hi)` is main memory of the model: an access of 1, 2, 4 or 8
bytes inside it matches a region of `R` that is readable, writable and
executable. -/
def MainAt (R : List PMA_Region) (lo hi : Nat) : Prop :=
  ∀ a n, (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) → lo ≤ a → a + n ≤ hi →
    ∃ reg, matching_pma_region R (.Physaddr (pbits% (BitVec.ofNat XLEN a))) n = some reg ∧
      reg.attributes.readable = true ∧ reg.attributes.writable = true ∧
      reg.attributes.executable = true

/-- The regions of `R` in `[lo, hi)` permit misaligned loads and stores: they
raise no exception for one. -/
def MisalignedAt (R : List PMA_Region) (lo hi : Nat) : Prop :=
  ∀ a n, (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) → lo ≤ a → a + n ≤ hi →
    ∀ reg, matching_pma_region R (.Physaddr (pbits% (BitVec.ofNat XLEN a))) n = some reg →
      reg.attributes.misaligned_exceptions.load_store = none

/-- The region an access matches: the first that contains it. -/
theorem matching_cons (r : PMA_Region) (R : List PMA_Region) (x : BitVec XLEN) (n : Nat) :
    matching_pma_region (r :: R) (.Physaddr (pbits% x)) n =
      if range_subset (pma_addr% (pbits% x)) (to_bits (l := 64) n) r.base r.size then some r
      else matching_pma_region R (.Physaddr (pbits% x)) n := rfl

/-- An address below `2 ^ XLEN`, as the PMA check has it. -/
theorem pma_addr_toNat {a : Nat} (h : a < 2 ^ XLEN) :
    (pma_addr% (pbits% (BitVec.ofNat XLEN a))).toNat = a := by
  first
    | (rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h)
    | (rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)

/-- The width of an access, as the model passes it. -/
theorem to_bits_width {n : Nat} (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) :
    (to_bits (l := 64) n).toNat = n := by
  rcases hn with rfl | rfl | rfl | rfl <;> rfl

/-- A range inside a region is a subset of it. -/
theorem range_subset_in {x w b sz : BitVec 64} (h1 : b.toNat ≤ x.toNat)
    (h2 : x.toNat + w.toNat ≤ b.toNat + sz.toNat) (h3 : b.toNat + sz.toNat ≤ 2 ^ 64) :
    range_subset x w b sz = true := by
  have := x.isLt; have := w.isLt; have := b.isLt; have := sz.isLt
  simp only [range_subset, zopz0zIzJ_u, BitVec.toNatInt, Int.ofNat_eq_natCast, Int.ofNat_le,
    BitVec.toNat_sub, BitVec.toNat_add, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- A range that starts at or after the end of a region is not a subset of
it. -/
theorem range_subset_out {x w b sz : BitVec 64} (h1 : b.toNat + sz.toNat ≤ x.toNat)
    (h2 : 0 < w.toNat) (h3 : x.toNat + w.toNat ≤ 2 ^ 64) :
    range_subset x w b sz = false := by
  have := x.isLt; have := w.isLt; have := b.isLt; have := sz.isLt
  rw [← Bool.not_eq_true]
  simp only [range_subset, zopz0zIzJ_u, BitVec.toNatInt, Int.ofNat_eq_natCast, Int.ofNat_le,
    BitVec.toNat_sub, BitVec.toNat_add, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- A region that is readable, writable and executable is main memory, when
it is the first. -/
theorem MainAt.head {r : PMA_Region} (R : List PMA_Region)
    (hend : r.base.toNat + r.size.toNat ≤ 2 ^ XLEN)
    (hr : r.attributes.readable = true) (hw : r.attributes.writable = true)
    (hx : r.attributes.executable = true) :
    MainAt (r :: R) r.base.toNat (r.base.toNat + r.size.toNat) := by
  intro a n hn hlo hhi
  have ha := pma_addr_toNat (a := a) (by omega)
  refine ⟨r, ?_, hr, hw, hx⟩
  rw [matching_cons, range_subset_in (by rw [ha]; exact hlo)
    (by rw [ha, to_bits_width hn]; exact hhi) (by omega)]
  rfl

/-- Main memory stays main memory behind a region that ends at or below
it. -/
theorem MainAt.cons {R : List PMA_Region} {lo hi : Nat} (r : PMA_Region) (h : MainAt R lo hi)
    (hend : r.base.toNat + r.size.toNat ≤ lo) (hhi : hi ≤ 2 ^ XLEN) : MainAt (r :: R) lo hi := by
  intro a n hn hlo hhi'
  have ha := pma_addr_toNat (a := a) (by omega)
  obtain ⟨reg, hreg, hattr⟩ := h a n hn hlo hhi'
  refine ⟨reg, ?_, hattr⟩
  rw [matching_cons, range_subset_out (by rw [ha]; omega)
    (by rw [to_bits_width hn]; omega) (by rw [ha, to_bits_width hn]; omega)]
  exact hreg

/-- The model may read and write the CLINT's registers: every access the
CLINT accepts matches a region of `R` that is readable and writable. -/
def ClintAt (R : List PMA_Region) : Prop :=
  ∀ a n, Clint.accepts a n = true →
    ∃ reg, matching_pma_region R (.Physaddr (pbits% (BitVec.ofNat XLEN a))) n = some reg ∧
      reg.attributes.readable = true ∧ reg.attributes.writable = true

/-- A readable and writable region that contains the CLINT's, when it is
the first. -/
theorem ClintAt.head {r : PMA_Region} (R : List PMA_Region)
    (hbase : r.base.toNat ≤ clintBase) (hsize : clintBase + clintSize ≤ r.base.toNat + r.size.toNat)
    (hend : r.base.toNat + r.size.toNat ≤ 2 ^ 64)
    (hr : r.attributes.readable = true) (hw : r.attributes.writable = true) : ClintAt (r :: R) := by
  intro a n hacc
  obtain ⟨h1, h2, h3⟩ := Clint.accepts_in hacc
  have e1 : clintBase = 33554432 := rfl
  have e2 : clintSize = 49152 := rfl
  have ha := pma_addr_toNat (a := a) (by omega)
  have hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by omega
  refine ⟨r, ?_, hr, hw⟩
  rw [matching_cons, range_subset_in (by rw [ha]; omega) (by rw [ha, to_bits_width hn]; omega) hend]
  rfl

/-- The CLINT's registers stay behind a region that ends at or below
them. -/
theorem ClintAt.cons {R : List PMA_Region} (r : PMA_Region) (h : ClintAt R)
    (hend : r.base.toNat + r.size.toNat ≤ clintBase) : ClintAt (r :: R) := by
  intro a n hacc
  obtain ⟨h1, h2, h3⟩ := Clint.accepts_in hacc
  have e1 : clintBase = 33554432 := rfl
  have e2 : clintSize = 49152 := rfl
  have ha := pma_addr_toNat (a := a) (by omega)
  have hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by omega
  obtain ⟨reg, hreg, hattr⟩ := h a n hacc
  refine ⟨reg, ?_, hattr⟩
  rw [matching_cons, range_subset_out (by rw [ha]; omega)
    (by rw [to_bits_width hn]; omega) (by rw [ha, to_bits_width hn]; omega)]
  exact hreg

/-- safecc's device regions are devices of the model: the platform has
none, or its device region is the CLINT's, with the accesses the CLINT
accepts (`ClintDev`), and the model may read and write the CLINT's
registers (`ClintAt`). What the platform's reads return is left open. -/
inductive DevicesAt (pf : safecc.C.Platform) (R : List PMA_Region) : Prop
  | none : pf.devices = [] → DevicesAt pf R
  | clint : ClintDev pf → ClintAt R → DevicesAt pf R

/-- safecc's devices are devices of the model: the platform has no device
regions, or its device is the CLINT, with the registers `c0` at the
start (`IsClint`), and the model may read and write the CLINT's registers
(`ClintAt`). -/
inductive DevicesOk (c0 : Clint) (pf : safecc.C.Platform) (R : List PMA_Region) : Prop
  | none : pf.devices = [] → DevicesOk c0 pf R
  | clint : IsClint c0 pf → ClintAt R → DevicesOk c0 pf R

theorem DevicesOk.at_ {pf : safecc.C.Platform} {R : List PMA_Region} (h : DevicesOk c0 pf R) :
    DevicesAt pf R := by
  cases h with
  | none h0 => exact .none h0
  | clint hcl hat => exact .clint hcl.dev hat

/-- With `DevicesOk`, the platform's input is the CLINT's. -/
theorem DevicesOk.input {pf : safecc.C.Platform} {R : List PMA_Region} (h : DevicesOk c0 pf R) :
    InputOk c0 pf := by
  intro evs a n hd hacc
  cases h with
  | none h0 => simp [safecc.C.Interp.inDevice, h0] at hd
  | clint hcl hat => exact hcl.deviceBits evs hacc

/-- safecc's memory is memory of the model, when every address outside the
model's main memory `[lo, hi)` is vacant and safecc's device regions are
devices of the model (`DevicesAt`). Where safecc's machine does not check
the alignment, that memory has to permit misaligned accesses. -/
theorem memOk_of_main {cfg : safecc.Rv.Config} {R : List PMA_Region} {lo hi : Nat}
    (hmain : MainAt R lo hi) (hlo : 201326624 ≤ lo) (hhi : hi ≤ 2 ^ XLEN)
    (hdev : DevicesAt cfg.platform R)
    (hvac : ∀ a, a < lo ∨ hi ≤ a → cfg.vacant a = true)
    (hmis : cfg.aligned = false → MisalignedAt R lo hi) : MemOk cfg R := by
  intro a n hn hma hv
  cases hd : safecc.C.Interp.inDevice cfg.platform a n with
  | true =>
    cases hdev with
    | none h0 => simp [safecc.C.Interp.inDevice, h0] at hd
    | clint hcl hat =>
      have hacc : Clint.accepts a n = true := by rw [← hcl.inDevice]; exact hd
      obtain ⟨reg, hreg, hr, hw⟩ := hat a n hacc
      exact ⟨.inr ⟨hd, hacc, reg, hreg, hr⟩, .inr ⟨hd, hacc, reg, hreg, hw⟩⟩
  | false =>
    simp only [safecc.Rv.vacantAccess, hd, Bool.not_false, Bool.true_and, safecc.Rv.inVacant,
      List.any_eq_false, List.mem_range] at hv
    have hin : ∀ k, k < n → lo ≤ a + k ∧ a + k < hi := fun k hk =>
      Decidable.byContradiction fun hc => by
        exact hv k hk (hvac (a + k) (by omega))
    have h0 := hin 0 (by omega)
    have h1 := hin (n - 1) (by omega)
    obtain ⟨reg, hreg, hr, hw, -⟩ := hmain a n hn (by omega) (by omega)
    have hm : a % n = 0 ∨ reg.attributes.misaligned_exceptions.load_store = none := by
      simp only [safecc.Rv.misaligned, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hma
      rcases hma with h | h
      · exact .inr (hmis h a n hn (by omega) (by omega) reg hreg)
      · exact .inl h
    exact ⟨.inl ⟨hd, ⟨reg, hreg, hr, hm⟩, by omega, by omega⟩, .inl ⟨hd, ⟨reg, hreg, hw, hm⟩, by omega, by omega⟩⟩

/-- safecc's code is where the model can fetch it, when it is inside the
model's main memory `[lo, hi)`. -/
theorem codeOk_of_main {cfg : safecc.Rv.Config} {R : List PMA_Region} {lo hi : Nat}
    (hmain : MainAt R lo hi) (hlo : 201326624 ≤ lo)
    (hrom : ∀ a, a % 4 = 0 → cfg.rom a = true → lo ≤ a ∧ a + 4 ≤ hi) : CodeOk cfg R := by
  intro a ha hr
  obtain ⟨h1, h2⟩ := hrom a ha hr
  obtain ⟨reg, hreg, -, -, hx⟩ := hmain a 4 (by omega) h1 h2
  exact ⟨by omega, reg, hreg, hx⟩

/-- **A run agrees, from the memory maps.** `frun_agree` with its
assumptions on the code and on the loads and stores of the run replaced by
assumptions on the two memory maps: `[lo, hi)` is main memory of the model,
above its devices; in safecc's machine every address outside it is vacant,
the code is inside it, and the devices are devices of the model
(`DevicesOk`: none, or the CLINT); and safecc's machine faults on misaligned
accesses, or that memory permits them. -/
theorem frun_agree_main {cfg : safecc.Rv.Config} (hX : cfg.xlen = XLEN) {lo hi : Nat} (n : Nat)
    {s s' : safecc.Rv.State} {σ : SState} (hag : AgreeDev c0 s σ) (hc : MConfig σ)
    (hmain : MainAt (σ.read .pma_regions) lo hi) (hlo : 201326624 ≤ lo) (hhi : hi ≤ 2 ^ XLEN)
    (hdev : DevicesOk c0 cfg.platform (σ.read .pma_regions))
    (hvac : ∀ a, a < lo ∨ hi ≤ a → cfg.vacant a = true)
    (hrom : ∀ a, a % 4 = 0 → cfg.rom a = true → lo ≤ a ∧ a + 4 ≤ hi)
    (hmis : cfg.aligned = false → MisalignedAt (σ.read .pma_regions) lo hi)
    (hrun : safecc.Rv.frun cfg n s = .ok s') :
    ∃ σ', sailRun cfg.halt n σ = .ok σ' ∧ AgreeDev c0 s' σ' ∧ MConfig σ' := by
  obtain ⟨σ', h, hag', hc', -⟩ := frun_agree hX _ (codeOk_of_main hmain hlo hrom) n hag hc rfl
    (RunOk.of_memOk hX (memOk_of_main hmain hlo hhi hdev.at_ hvac hmis) hdev.input n s) hrun
  exact ⟨σ', h, hag', hc'⟩

end SailBridge
