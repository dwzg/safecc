-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Step

/-!
# Data memory: a load's read and a store's write

The model's `vmem_read` and `vmem_write` on an access of 1, 2, 4 or, on
RV64, 8 bytes to RAM above the devices, aligned or not, in the configuration `MConfig`.
A load from a readable region returns the bridge memory's bytes and
changes no state; a store to a writable region replaces them
(`SState.writeMem`).

Both compute the access information (`default_access_info`), transform
the effective address (pointer masking, off), check the triggers (off)
and the alignment (the platform allows misaligned accesses), split at a
page boundary (only with address translation, which is off), and then
translate (machine mode: the identity), check PMP (off) and the PMA
region, and access RAM. A store first announces its address
(`mem_write_ea`), which the interpretation ignores.

A misaligned access that leaves the region's atomicity granule is split
into 2, 4 or 8 equal parts, which the model reads or writes in a loop
(`untilFuelM`) and assembles with `updateSubrange`. The theorems assume
that the access is aligned, or that the region raises no exception for a
misaligned load or store (`misaligned_exceptions.load_store = none`)
and that the access does not wrap around the address space. Whatever the
split, the bytes read or written are the same (`MemBits`, `MemWritten`).

## Main results
- `run_split_misaligned`: the shapes a split can have.
- `runE_untilFuelM`: the model's loop as an iterated function.
- `run_mem_read_data`, `run_vmem_read_load`: the physical read and the
  whole `vmem_read`.
- `to_bytes_le_1` … `to_bytes_le_8`: the model's conversion of a value to
  bytes and back is the identity.
- `run_mem_write_value`, `run_vmem_write_store`: the physical write and
  the whole `vmem_write`.
-/

set_option autoImplicit false

namespace SailBridge

open_model

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1000000 in
theorem from_bytes_le_1 (v : BitVec 8) : from_bytes_le (bitvec_to_vecbytes (n := 1) v) = v := by
  simp only [from_bytes_le, Id.run, forIn, ForIn'.forIn', IntRange.forIn']
  iterate 2 (rw [IntRange.forIn'.loop.eq_1]; simp (config := {decide := true}) only [↓reduceDIte, pure_bind, bind_pure])
  have hb : ∀ k : Int, k.toNat < 1 → (bitvec_to_vecbytes (n := 1) v)[k]! = Sail.BitVec.slice v (8 * k.toNat) 8 := by
    intro k hk
    show (bitvec_to_vecbytes (n := 1) v)[k.toNat]! = _
    simp [bitvec_to_vecbytes, hk]
    try (congr 1; omega)
  repeat rw [hb _ (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', Sail.BitVec.slice]
  rw [show ∀ x : BitVec 8, (pure x : Id (BitVec 8)) = x from fun _ => rfl]
  have hi' : i < 8 := by simpa using hi
  simp [BitVec.getLsbD_extractLsb', hi']
  all_goals clear hi hb
  all_goals iterate 8 (rcases i with _ | i; · simp)
  all_goals omega

set_option maxHeartbeats 1000000 in
theorem from_bytes_le_2 (v : BitVec 16) : from_bytes_le (bitvec_to_vecbytes (n := 2) v) = v := by
  simp only [from_bytes_le, Id.run, forIn, ForIn'.forIn', IntRange.forIn']
  iterate 3 (rw [IntRange.forIn'.loop.eq_1]; simp (config := {decide := true}) only [↓reduceDIte, pure_bind, bind_pure])
  have hb : ∀ k : Int, k.toNat < 2 → (bitvec_to_vecbytes (n := 2) v)[k]! = Sail.BitVec.slice v (8 * k.toNat) 8 := by
    intro k hk
    show (bitvec_to_vecbytes (n := 2) v)[k.toNat]! = _
    simp [bitvec_to_vecbytes, hk]
    try (congr 1; omega)
  repeat rw [hb _ (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', Sail.BitVec.slice]
  rw [show ∀ x : BitVec 16, (pure x : Id (BitVec 16)) = x from fun _ => rfl]
  have hi' : i < 16 := by simpa using hi
  simp [BitVec.getLsbD_extractLsb', hi']
  all_goals clear hi hb
  all_goals iterate 16 (rcases i with _ | i; · simp)
  all_goals omega

set_option maxHeartbeats 1000000 in
theorem from_bytes_le_8 (v : BitVec 64) : from_bytes_le (bitvec_to_vecbytes (n := 8) v) = v := by
  simp only [from_bytes_le, Id.run, forIn, ForIn'.forIn', IntRange.forIn']
  iterate 9 (rw [IntRange.forIn'.loop.eq_1]; simp (config := {decide := true}) only [↓reduceDIte, pure_bind, bind_pure])
  have hb : ∀ k : Int, k.toNat < 8 → (bitvec_to_vecbytes (n := 8) v)[k]! = Sail.BitVec.slice v (8 * k.toNat) 8 := by
    intro k hk
    show (bitvec_to_vecbytes (n := 8) v)[k.toNat]! = _
    simp [bitvec_to_vecbytes, hk]
    try (congr 1; omega)
  repeat rw [hb _ (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', Sail.BitVec.slice]
  rw [show ∀ x : BitVec 64, (pure x : Id (BitVec 64)) = x from fun _ => rfl]
  have hi' : i < 64 := by simpa using hi
  simp [BitVec.getLsbD_extractLsb', hi']
  all_goals clear hi hb
  all_goals iterate 64 (rcases i with _ | i; · simp)
  all_goals omega


/-- A RAM read is the bridge memory's bytes, for any plain access. -/
theorem run_read_ram_plain (acc : MemoryAccessType mem_payload) (a : BitVec PLEN) (n : Nat) (σ : SState) :
    run (read_ram .Read_plain acc (.Physaddr a) n false) σ =
      .ok ((from_bytes_le (bitvec_to_vecbytes (σ.readMem a.toNat n)), ()), σ) := by
  sail_eval [read_ram, ArchSem.sail_mem_read]
  rfl

open Lean Meta Simp in
/-- Reduce an `if` whose closed condition evaluates. -/
dsimproc reduceIteClosed (ite _ _ _) := fun e => do
  let_expr ite _ c inst a b := e | return .continue
  if c.hasFVar || c.hasMVar then return .continue
  let i ← withDefault (whnf (mkApp2 (mkConst ``Decidable.decide) c inst))
  if i.isConstOf ``true then return .visit a
  else if i.isConstOf ``false then return .visit b
  else return .continue

/-! ## Split accesses

The model may split a misaligned access into equal parts (`split_misaligned`)
and performs them in a loop (`untilFuelM`). A region's attributes decide
whether it does; the lemmas below hold either way, since the parts are
plain reads and writes of the same bytes. -/

/-- How the model splits an access of 1, 2, 4 or 8 bytes: not at all, or
into equal parts. -/
theorem run_split_misaligned (a : BitVec PLEN) (n g : Nat) (sp : Splittability) (σ : SState)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) :
    run (split_misaligned (.Physaddr a) n g sp) σ = .ok ((1, (n : Int)), σ) ∨
    (n = 2 ∧ run (split_misaligned (.Physaddr a) n g sp) σ = .ok ((2, 1), σ)) ∨
    (n = 4 ∧ run (split_misaligned (.Physaddr a) n g sp) σ = .ok ((4, 1), σ)) ∨
    (n = 4 ∧ run (split_misaligned (.Physaddr a) n g sp) σ = .ok ((2, 2), σ)) ∨
    (n = 8 ∧ run (split_misaligned (.Physaddr a) n g sp) σ = .ok ((8, 1), σ)) ∨
    (n = 8 ∧ run (split_misaligned (.Physaddr a) n g sp) σ = .ok ((4, 2), σ)) ∨
    (n = 8 ∧ run (split_misaligned (.Physaddr a) n g sp) σ = .ok ((2, 4), σ)) := by
  sail_eval [split_misaligned]
  split
  · exact .inl rfl
  · sail_eval [sys_misaligned_byte_by_byte, split_access]
    generalize BitVec.countTrailingZeros a = c
    have key : ∀ d : Nat, ∃ j : Nat, min (c : Int) (d : Int) = (j : Int) ∧ j ≤ d :=
      fun d => ⟨min c d, by omega, by omega⟩
    rcases hn with rfl | rfl | rfl | rfl
    · obtain ⟨j, hj, hle⟩ := key 0
      rw [show BitVec.countTrailingZeros (to_bits (l := 13) 1) = 0 from by decide, hj]
      obtain rfl : j = 0 := by omega
      exact .inl rfl
    · obtain ⟨j, hj, hle⟩ := key 1
      rw [show BitVec.countTrailingZeros (to_bits (l := 13) 2) = 1 from by decide, hj]
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inl rfl
    · obtain ⟨j, hj, hle⟩ := key 2
      rw [show BitVec.countTrailingZeros (to_bits (l := 13) 4) = 2 from by decide, hj]
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
      · exact .inl rfl
    · obtain ⟨j, hj, hle⟩ := key 3
      rw [show BitVec.countTrailingZeros (to_bits (l := 13) 8) = 3 from by decide, hj]
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
      · exact .inl rfl

/-- An access has 1, 2, 4 or 8 bytes. -/
theorem width_or {n : Nat} (hn : access_width% n) : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by omega

/-- `untilFuelM` with a pure condition, as a function: each iteration is
`step`, on the loop's variables and the state. -/
def untilIter {α : Type} (c : α → Bool) (step : α × SState → α × SState) : Nat → α × SState → α × SState
  | 0, p => p
  | n + 1, p => if c (step p).1 = true then step p else untilIter c step n (step p)

theorem runE_untilFuelM {ρ α : Type} (c : α → Bool) (f : α → SailME ρ α) (step : α × SState → α × SState)
    (P : α × SState → Prop)
    (hf : ∀ p, P p → runE (f p.1) p.2 = .ok (.ok (step p).1, (step p).2))
    (hP : ∀ p, P p → c (step p).1 = false → P (step p)) :
    ∀ (n : Nat) (x : α) (σ : SState), P (x, σ) →
      runE (untilFuelM n (fun x => pure (c x)) x f) σ =
        .ok (.ok (untilIter c step n (x, σ)).1, (untilIter c step n (x, σ)).2) := by
  intro n
  show ∀ (x : α) (σ : SState), P (x, σ) → runE (untilFuelM.go (fun x => pure (c x)) f x n) σ = _
  induction n with
  | zero => intro x σ _; rfl
  | succ n ih =>
    intro x σ hp
    rw [untilFuelM.go, runE_bind, hf (x, σ) hp]
    simp only [except_bind_ok, untilIter]
    rw [runE_bind, runE_pure]
    simp only [except_bind_ok]
    cases hc : c (step (x, σ)).1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih _ _ (hP _ hp hc)
    · simp only [↓reduceIte]
      rfl

theorem testBit_memValue (m : Nat → BitVec 8) : ∀ (n a i : Nat),
    (SState.memValue m a n).testBit i = (decide (i < 8 * n) && (m (a + i / 8)).getLsbD (i % 8))
  | 0, a, i => by simp [SState.memValue]
  | n + 1, a, i => by
    rw [SState.memValue, Nat.add_comm, show 256 = 2 ^ 8 from rfl, Nat.testBit_two_pow_mul_add _ (m a).isLt]
    by_cases h : i < 8
    · have h0 : i / 8 = 0 := by omega
      have h1 : i % 8 = i := by omega
      have h2 : i < 8 * (n + 1) := by omega
      simp [h, h0, h1, h2, BitVec.getLsbD]
    · rw [ite_eq_right h, testBit_memValue m n (a + 1) (i - 8)]
      have h0 : a + 1 + (i - 8) / 8 = a + i / 8 := by omega
      have h1 : (i - 8) % 8 = i % 8 := by omega
      rw [h0, h1]
      congr 1
      simp only [decide_eq_decide]
      omega

/-- A bit of the bytes read from memory. -/
theorem getLsbD_readMem (σ : SState) (a n i : Nat) :
    (σ.readMem a n).getLsbD i = (decide (i < 8 * n) && (σ.mem (a + i / 8)).getLsbD (i % 8)) := by
  rw [SState.readMem, BitVec.getLsbD_ofNat, testBit_memValue]
  by_cases h : i < 8 * n <;> simp [h]

/-- A bit of a vector after `updateSubrange'`. -/
theorem getLsbD_updateSubrange' {w : Nat} (x : BitVec w) (s l : Nat) (y : BitVec l) (j : Nat) (hj : j < w) :
    (Sail.BitVec.updateSubrange' x s l y).getLsbD j =
      if s ≤ j ∧ j < s + l then y.getLsbD (j - s) else x.getLsbD j := by
  simp only [Sail.BitVec.updateSubrange']
  by_cases h1 : s ≤ j
  · by_cases h2 : j < s + l
    · have h3 : j - s < l := by omega
      have h5 : ¬ j < s := by omega
      simp [h1, h2, h3, h5, hj]
    · have h3 : ¬ j - s < l := by omega
      have h4 : y.getLsbD (j - s) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [h1, h2, h3, hj, h4]
  · have h3 : j < s := by omega
    simp [h1, h3, hj]

/-- The low `m` bits of `x` are those of memory from address `a`. -/
def MemBits (σ : SState) (a m : Nat) {W : Nat} (x : BitVec W) : Prop :=
  ∀ j, j < m → x.getLsbD j = (σ.mem (a + j / 8)).getLsbD (j % 8)

theorem MemBits.zero (σ : SState) (a : Nat) {W : Nat} (x : BitVec W) : MemBits σ a 0 x :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem MemBits.setWidth {σ : SState} {a m W : Nat} {x : BitVec W} (h : MemBits σ a m x) (W' : Nat)
    (hm : m ≤ W') : MemBits σ a m (BitVec.setWidth W' x) := by
  intro j hj
  rw [BitVec.getLsbD_setWidth, h j hj]
  simp [show j < W' by omega]

/-- Putting the next bytes of memory above the ones already there. -/
theorem MemBits.update {σ : SState} {a lo W : Nat} {x : BitVec W} (h : MemBits σ a lo x) (hi b w m : Nat)
    (hlo : lo % 8 = 0) (hb : b = a + lo / 8) (hhi : hi + 1 = lo + 8 * w) (hW : hi < W) (hm : m = hi + 1) :
    MemBits σ a m (Sail.BitVec.updateSubrange x hi lo (BitVec.setWidth (hi - lo + 1) (σ.readMem b w))) := by
  subst hm hb
  intro j hj
  rw [Sail.BitVec.updateSubrange, getLsbD_updateSubrange' _ _ _ _ _ (by omega)]
  split
  · rename_i hc
    rw [BitVec.getLsbD_setWidth, getLsbD_readMem]
    have h1 : j - lo < hi - lo + 1 := by omega
    have h2 : j - lo < 8 * w := by omega
    have h3 : a + lo / 8 + (j - lo) / 8 = a + j / 8 := by omega
    have h4 : (j - lo) % 8 = j % 8 := by omega
    simp [h1, h2, h3, h4]
  · exact h j (by omega)

theorem MemBits.eq {σ : SState} {a n : Nat} {x : BitVec (8 * n)} (h : MemBits σ a (8 * n) x) :
    x = σ.readMem a n := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [h j hj, getLsbD_readMem]
  simp [hj]

/-- The address of a part of an access that does not wrap. -/
theorem addInt_toNat (a : BitVec PLEN) (k : Nat) (h : a.toNat + k < 2 ^ PLEN) :
    (BitVec.addInt a (k : Int)).toNat = a.toNat + k := by
  simp only [BitVec.addInt, BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

/-- The physical-memory-attribute check of a load from a readable region
passes when the access is aligned, or the region permits misaligned loads. Whether the access may be split
depends on its alignment and on the region. -/
theorem run_pmaCheck_load (a : BitVec PLEN) (n : Nat) (σ : SState) (reg : PMA_Region)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr a) n = some reg)
    (hr : reg.attributes.readable = true)
    (hmis : is_aligned_paddr (.Physaddr a) n = true ∨
      reg.attributes.misaligned_exceptions.load_store = none) :
    ∃ info, run (pmaCheck (.Physaddr a) n (.Load .Data) .PBMT_PMA false) σ = .ok (.Ok info, σ) := by
  simp only [pmaCheck, run_SailME_run]
  rcases hmis with hal | hmis
  · sail_eval [hpma, hr, override_PMA, mag_pma_check, is_mag_applicable_access,
      PreSail.sail_assert, hal]
    exact ⟨_, rfl⟩
  sail_eval [hpma, hr, override_PMA, mag_pma_check, is_mag_applicable_access,
    PreSail.sail_assert]
  split
  · exact ⟨_, rfl⟩
  · sail_eval [pma_misaligned_exception, hmis]
    split <;> exact ⟨_, rfl⟩

/-- In machine mode, a load's virtual address is its physical address. -/
theorem run_translate_load (va : BitVec XLEN) (σ : SState) (hp : σ.read .cur_privilege = .Machine) :
    run (translateAddr (.Virtaddr va) (.Load .Data) .Machine) σ =
      .ok (.Ok (.Physaddr (pbits% va), .PBMT_PMA, ()), σ) := by
  simp only [translateAddr, run_SailME_run]
  sail_eval [run_satp_mode_M, is_shadow_stack_access, is_svukte_qualified, translate_vs_stage, read_senvcfg, inVirtualPrivilege, privLevel_is_virtual, hp]
  simp [merge, zero_extend, bits_of_virtaddr, init_ext_ptw, Sail.BitVec.zeroExtend]

set_option hygiene false in
/-- A read the model splits into `N` parts of `w` bytes, `n` in all. -/
macro "split_read " N:num w:num n:num : tactic => `(tactic| (
    sail_eval [mem_read, mem_read_priv_meta,
      checked_mem_read, check_pma_with_pmp_priority, hinfo, hsplit, read_kind_of_flags, misaligned_order,
      sys_misaligned_order_decreasing]
    rw [runE_untilFuelM (fun x => x.2.1) _
      (fun p => ((BitVec.setWidth (8 * $N * $w : Int).toNat
        (BitVec.updateSubrange (BitVec.setWidth (8 * $N * $w) p.1.1) (8 * ((p.1.2.2 : Int) + 1) * $w - 1).toNat
          (8 * (p.1.2.2 : Int) * $w).toNat
          (BitVec.setWidth _ (p.2.readMem (a.toNat + p.1.2.2 * $w) $w))),
        (if (p.1.2.2 == ($N - 1 : Int).toNat) = true then (true, p.1.2.2)
          else (p.1.2.1, ((p.1.2.2 : Int) + 1).toNat)).fst,
        (if (p.1.2.2 == ($N - 1 : Int).toNat) = true then (true, p.1.2.2)
          else (p.1.2.1, ((p.1.2.2 : Int) + 1).toNat)).snd), p.2))
      (fun p => p.2 = σ ∧ p.1.2.2 < $N)]
    · simp (config := {decide := true}) only [untilIter, Int.reduceToNat, ↓reduceIte, Nat.reduceBEq,
        Bool.false_eq_true, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Nat.reduceMul, Nat.reduceAdd,
        Int.natCast_zero, Int.zero_add, except_bind_ok, MemoryOpResult_drop_meta, merge, runE_pure, except_map_ok,
        Int.natCast_one, Nat.reduceSub, Nat.add_zero, Int.cast_ofNat_Int, Nat.one_mul, Nat.mul_one]
      try dsimp only [reduceIteClosed, Int.cast_ofNat_Int, Int.reduceMul, Int.reduceAdd, Int.reduceSub,
        Int.reduceToNat, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Int.natCast_zero, Int.natCast_one]
      congr 1
      refine congrArg (·, σ) (congrArg Result.Ok ?_)
      refine MemBits.eq (n := $n) ?_
      repeat' first
        | exact MemBits.zero _ _ _
        | (refine MemBits.setWidth ?_ _ (by decide))
        | (refine MemBits.update ?_ _ _ _ _ (by decide) (by omega) (by decide) (by decide) (by decide))
    · rintro ⟨⟨d, fin, i⟩, σ'⟩ ⟨hσ, hi⟩
      simp only at hσ hi
      subst hσ
      have hadd : (BitVec.addInt a (↑i * $w)).toNat = a.toNat + i * $w := by
        have := addInt_toNat a (i * $w) (by omega)
        simpa using this
      dsimp only
      sail_eval [ha, bits_of_physaddr, PreSail.sail_assert, run_pmpCheck_M _ _ _ σ' hpmp, run_read_ram_plain,
        sail_assert, run_mmio_readable (BitVec.addInt a (↑i * $w)) $w σ' (by omega) (by decide) hhtif,
        Int.reduceToNat, hadd, from_bytes_le_1, from_bytes_le_2, from_bytes_le_4, from_bytes_le_8]
    · rintro ⟨⟨d, fin, i⟩, σ'⟩ ⟨hσ, hi⟩ hc
      refine ⟨hσ, ?_⟩
      try dsimp only at hi hc ⊢
      revert hc
      split
      · intro hc; cases hc
      · rename_i hne
        intro _
        simp only [beq_iff_eq, Int.reduceSub, Int.reduceToNat] at hne
        omega
    · exact ⟨rfl, by show (0 : Nat) < _; decide⟩))

set_option maxHeartbeats 4000000 in
/-- A read of 1, 2, 4 or 8 bytes of readable RAM above the devices, with
PMP off, aligned or not: the bridge memory's bytes. -/
theorem run_mem_read_data (a : BitVec PLEN) (n : Nat) (σ : SState) (reg : PMA_Region)
    (hn : access_width% n)
    (hpmp : PmpOff (σ.read .pmpcfg_n))
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr a) n = some reg)
    (hr : reg.attributes.readable = true)
    (hmis : is_aligned_paddr (.Physaddr a) n = true ∨
      reg.attributes.misaligned_exceptions.load_store = none)
    (hwrap : a.toNat + n ≤ 2 ^ PLEN)
    (hlo : 201326624 ≤ a.toNat)
    (hhtif : σ.read .htif_tohost_base = none) :
    run (mem_read (.Load .Data) .PBMT_PMA .Machine (.Physaddr a) n false false false) σ =
      .ok (.Ok (σ.readMem a.toNat n), σ) := by
  obtain ⟨info, hinfo⟩ := run_pmaCheck_load a n σ reg hpma hr hmis
  have ha : ∀ x : BitVec PLEN, BitVec.addInt x 0 = x := by simp [BitVec.addInt]
  rcases run_split_misaligned a n info.granule_size_exp info.splittable σ (width_or hn) with
    hsplit | ⟨rfl, hsplit⟩ | ⟨rfl, hsplit⟩ | ⟨rfl, hsplit⟩ | ⟨rfl, hsplit⟩ | ⟨rfl, hsplit⟩ | ⟨rfl, hsplit⟩
  · rcases width_or hn with rfl | rfl | rfl | rfl <;> simp only [Int.cast_ofNat_Int, Int.natCast_one] at hsplit
    · split_read 1 1 1
    · split_read 1 2 2
    · split_read 1 4 4
    · first | exact absurd hn (by decide) | split_read 1 8 8
  · split_read 2 1 2
  · split_read 4 1 4
  · split_read 2 2 4
  · first | exact absurd hn (by decide) | split_read 8 1 8
  · first | exact absurd hn (by decide) | split_read 4 2 8
  · first | exact absurd hn (by decide) | split_read 2 4 8
set_option linter.unusedVariables false in -- `hpm`: RV32 has no pointer masking
/-- A load's access information in machine mode: no `MPRV` redirection and
no pointer masking. -/
theorem run_default_access_info_load (σ : SState) (hp : σ.read .cur_privilege = .Machine)
    (hm : _get_Mstatus_MPRV (σ.read .mstatus) = 0#1)
    (hpm : _get_Seccfg_PMM (σ.read .mseccfg) = 0#2) :
    run (default_access_info (.Load .Data)) σ =
      .ok ({ eff_privilege := .Machine, pmlen := 0, as_guest := false }, σ) := by
  sail_eval [default_access_info, effectivePrivilege, is_implicit_access, hp, hm, get_pmlen, is_pmm_applicable,
    get_pmm, hpm, pmlen_of_mode]
  try rfl

/-- With pointer masking off in machine mode, an effective address is
used as it is. -/
theorem run_transform_ea (a : BitVec XLEN) (σ : SState) :
    run (transform_effective_address (.Virtaddr a)
      { eff_privilege := .Machine, pmlen := 0, as_guest := false }) σ = .ok (.Virtaddr a, σ) := by
  sail_eval [transform_effective_address, run_satp_mode_M, pm_transform_PA]
  refine congrArg (fun x => Except.ok (virtaddr.Virtaddr x, σ)) ?_
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb, hi]
  intro _
  have : Functions.xlen = XLEN := rfl
  omega

/-- Masking a word with the page mask clears its low 12 bits. -/
theorem and_page_mask (x : BitVec XLEN) :
    x &&& Sail.BitVec.updateSubrange (ones (n := XLEN)) 11 0 (zeros (n := 12)) = (x >>> 12) <<< 12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h12 : i < 12
  · simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', ones, zeros, hi, h12, -BitVec.reduceNot, -BitVec.reduceAllOnes]
  · have h1 : 12 + (i - 12) = i := by omega
    simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', ones, zeros, sail_ones, hi, h12, h1, -BitVec.reduceNot, -BitVec.reduceAllOnes]

theorem subInt_addInt_toNat (a : BitVec XLEN) (n : Nat) (h : 0 < n) (hlt : a.toNat + n ≤ 2 ^ XLEN) :
    (BitVec.subInt (BitVec.addInt a ↑n) 1).toNat = a.toNat + n - 1 := by
  simp only [BitVec.subInt, BitVec.addInt, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

/-- The model's page split of an access of 1, 2, 4 or 8 bytes that does
not wrap: some two lengths. (With address translation off they are not
used: the access is made in one piece.) -/
theorem run_split_page (a : BitVec XLEN) (n : Nat) (σ : SState) (hn : access_width% n)
    (hwrap : a.toNat + n ≤ 2 ^ XLEN) :
    ∃ p q : Int, run (split_on_page_boundary a n) σ = .ok ((p, q), σ) := by
  have ha := a.isLt
  have hs : (BitVec.subInt (BitVec.addInt a ↑n) 1).toNat = a.toNat + n - 1 :=
    subInt_addInt_toNat a n (by omega) hwrap
  sail_eval [split_on_page_boundary]
  split
  · exact ⟨_, _, rfl⟩
  · rename_i hc
    have hc' : ¬ (a &&& Sail.BitVec.updateSubrange (ones (n := XLEN)) 11 0 (zeros (n := 12)) ==
        BitVec.subInt (BitVec.addInt a ↑n) 1 &&&
          Sail.BitVec.updateSubrange (ones (n := XLEN)) 11 0 (zeros (n := 12))) = true := hc
    rw [and_page_mask, and_page_mask] at hc'
    have hne : a.toNat / 4096 ≠ (a.toNat + n - 1) / 4096 := by
      intro he
      apply hc'
      rw [beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, hs]
      rw [show (2 : Nat) ^ 12 = 4096 from rfl, he]
    have h3 : (Sail.BitVec.extractLsb a (3 - 1 : Int).toNat 0).toNat = a.toNat % 8 := by
      simp [Sail.BitVec.extractLsb]
    have hlt : ((2 : Int) ^ (3 : Int).toNat - BitVec.toNatInt (Sail.BitVec.extractLsb a (3 - 1 : Int).toNat 0) <
        (n : Int)) := by
      show (8 : Int) - ((Sail.BitVec.extractLsb a (3 - 1 : Int).toNat 0).toNat : Int) < n
      rw [h3]
      omega
    have hb : decide ((2 : Int) ^ 3 - BitVec.toNatInt (Sail.BitVec.extractLsb a (3 - 1 : Int).toNat 0) < (n : Int)) =
        true := decide_eq_true hlt
    sail_eval [PreSail.sail_assert, sail_assert]
    split
    · exact ⟨_, _, rfl⟩
    · rename_i hf
      exact (hf hb).elim

theorem run_vmem_off (σ : SState) : run (is_vmem_active .Machine) σ = .ok (false, σ) := by
  sail_eval [is_vmem_active, privLevel_is_virtual, run_satp_mode_M]

/-- A two-iteration loop (`foreach` from 0 to 1) whose second iteration
changes nothing. -/
theorem runE_forIn_01 {ρ β : Type} (b b1 : β) (f : Int → β → SailME ρ (ForInStep β)) (σ σ1 : SState)
    (h0 : runE (f 0 b) σ = .ok (.ok (.yield b1), σ1))
    (h1 : runE (f 1 b1) σ1 = .ok (.ok (.yield b1), σ1)) :
    runE (forIn ({ stop := 1 } : IntRange) b f) σ = .ok (.ok b1, σ1) := by
  show runE (IntRange.forIn'.loop _ (fun i _ b => f i b) b 0 _) σ = _
  rw [IntRange.forIn'.loop.eq_1, dite_eq_left_of_eq_true (eq_true (by decide)), runE_bind, h0]
  show runE (IntRange.forIn'.loop _ (fun i _ b => f i b) b1 1 _) σ1 = _
  rw [IntRange.forIn'.loop.eq_1, dite_eq_left_of_eq_true (eq_true (by decide)), runE_bind, h1]
  show runE (IntRange.forIn'.loop _ (fun i _ b => f i b) b1 2 _) σ1 = _
  rw [IntRange.forIn'.loop.eq_1, dite_eq_right_of_eq_false (eq_false (by decide))]
  rfl

/-- With every trigger disabled, no memory trigger matches after an
access either. -/
theorem run_match_mem_trigger_after (p : Privilege) (pl : MemoryTriggerPayload) (g : Bool) (σ : SState)
    (ht : TriggersOff (σ.read .triggers)) :
    run (match_memory_trigger_after p pl g) σ = .ok ((), σ) := by
  sail_eval [match_memory_trigger_after, run_sdtrig, match_memory_triggers, PreSail.sail_assert,
    Functions.num_triggers]
  obtain ⟨d0, h0⟩ := ht 0
  sail_eval [h0, trigger_is_in_chain]
  rw [run_forIn_yield]
  · rfl
  intro i _
  obtain ⟨d, hd⟩ := ht.int i
  sail_eval [hd]

/-- Translating and reading a load of RAM in machine mode. -/
theorem run_translate_and_read_load (a : BitVec XLEN) (n : Nat) (σ : SState) (reg : PMA_Region)
    (hn : access_width% n)
    (hp : σ.read .cur_privilege = .Machine)
    (hpmp : PmpOff (σ.read .pmpcfg_n))
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% a)) n = some reg)
    (hr : reg.attributes.readable = true)
    (hmis : is_aligned_paddr (.Physaddr (pbits% a)) n = true ∨
      reg.attributes.misaligned_exceptions.load_store = none)
    (hwrap : a.toNat + n ≤ 2 ^ XLEN)
    (hlo : 201326624 ≤ a.toNat)
    (hhtif : σ.read .htif_tohost_base = none) :
    run (translate_and_read_value (.Virtaddr a) n (.Load .Data)
      { eff_privilege := .Machine, pmlen := 0, as_guest := false } false false false) σ =
      .ok (.Ok (.Physaddr (pbits% a), σ.readMem a.toNat n), σ) := by
  have hw : (pbits% a).toNat + n ≤ 2 ^ PLEN := by rw [pbits_toNat]; omega
  rw [← pbits_toNat a] at hlo ⊢
  sail_eval [translate_and_read_value, run_translate_load a σ hp,
    run_mem_read_data (pbits% a) n σ reg hn hpmp hpma hr hmis hw hlo hhtif]

theorem updateSubrange_full (k : Nat) (v : BitVec (k+1)) :
    BitVec.updateSubrange (0#(k+1)) k 0 (BitVec.setWidth (k - 0 + 1) v) = v := by
  ext i hi
  simp [BitVec.updateSubrange, BitVec.updateSubrange']

theorem updateSubrange_full' (hi w : Nat) (h : hi + 1 = w) (v : BitVec w) :
    BitVec.updateSubrange (zeros : BitVec w) hi 0 (BitVec.setWidth (hi - 0 + 1) v) = v := by
  subst h
  exact updateSubrange_full hi v

/-- The model's `vmem_read` on a load in machine mode, given what the
translation and the read of its bytes return (`hrd`): RAM
(`run_translate_and_read_load`) or a device. -/
theorem run_vmem_read_of (rs1 : BitVec 5) (off : BitVec XLEN) (n : Nat) (σ : SState) (d : BitVec (8 * n))
    (hn : access_width% n)
    (hp : σ.read .cur_privilege = .Machine)
    (hm : _get_Mstatus_MPRV (σ.read .mstatus) = 0#1)
    (hpm : _get_Seccfg_PMM (σ.read .mseccfg) = 0#2)
    (ht : TriggersOff (σ.read .triggers))
    (hwrap : (σ.getX rs1.toNat + off).toNat + n ≤ 2 ^ XLEN)
    (hrd : run (translate_and_read_value (.Virtaddr (σ.getX rs1.toNat + off)) n (.Load .Data)
      { eff_privilege := .Machine, pmlen := 0, as_guest := false } false false false) σ =
      .ok (.Ok (.Physaddr (pbits% (σ.getX rs1.toNat + off)), d), σ)) :
    run (vmem_read (.Regidx rs1) off n (.Load .Data) false false false) σ = .ok (.Ok d, σ) := by
  have hmisp : plat_misaligned_exception (.Load .Data) false = none := rfl
  have ha : ∀ x : BitVec XLEN, BitVec.addInt x 0 = x := by simp [BitVec.addInt]
  obtain ⟨p, q, hsp⟩ := run_split_page (σ.getX rs1.toNat + off) n σ hn hwrap
  sail_eval [vmem_read, run_default_access_info_load σ hp hm hpm, vmem_read_explicit, get_transformed_data_addr,
    ext_data_get_addr, run_rX_bits, run_transform_ea, vmem_read_addr, PreSail.sail_assert, is_load_reserved,
    hp, run_match_mem_trigger_before _ _ _ σ ht, hmisp, ite_self, bits_of_virtaddr, hsp, run_vmem_off,
    Bool.false_and, Bool.false_eq_true]
  generalize hb : (false && decide (q > 0)) = b
  obtain rfl : b = false := hb.symm
  cases_width hn <;>
  · rw [runE_forIn_01 (σ1 := σ) (b1 := d)]
    · sail_eval [hp, run_match_mem_trigger_after _ _ _ σ ht]
      rfl
    · dsimp only [reduceIteClosed, Bool.false_and, Int.toNat_natCast]
      sail_eval [ha, run_transform_ea, hrd, Int.reduceBEq, Int.reduceGT]
      congr 4
      exact updateSubrange_full' _ _ (by decide) _
    · dsimp only [reduceIteClosed, Bool.false_and, Int.toNat_natCast]
      sail_eval [Int.reduceBEq, Int.reduceGT, Int.sub_self]

/-- The model's `vmem_read` on a load of readable RAM above the devices,
aligned or not: the bridge memory's bytes. -/
theorem run_vmem_read_load (rs1 : BitVec 5) (off : BitVec XLEN) (n : Nat) (σ : SState) (reg : PMA_Region)
    (hn : access_width% n)
    (hp : σ.read .cur_privilege = .Machine)
    (hm : _get_Mstatus_MPRV (σ.read .mstatus) = 0#1)
    (hpm : _get_Seccfg_PMM (σ.read .mseccfg) = 0#2)
    (ht : TriggersOff (σ.read .triggers))
    (hpmp : PmpOff (σ.read .pmpcfg_n))
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% (σ.getX rs1.toNat + off))) n = some reg)
    (hr : reg.attributes.readable = true)
    (hmis : is_aligned_paddr (.Physaddr (pbits% (σ.getX rs1.toNat + off))) n = true ∨
      reg.attributes.misaligned_exceptions.load_store = none)
    (hwrap : (σ.getX rs1.toNat + off).toNat + n ≤ 2 ^ XLEN)
    (hlo : 201326624 ≤ (σ.getX rs1.toNat + off).toNat)
    (hhtif : σ.read .htif_tohost_base = none) :
    run (vmem_read (.Regidx rs1) off n (.Load .Data) false false false) σ =
      .ok (.Ok (σ.readMem (σ.getX rs1.toNat + off).toNat n), σ) :=
  run_vmem_read_of rs1 off n σ _ hn hp hm hpm ht hwrap
    (run_translate_and_read_load _ n σ reg hn hp hpmp hpma hr hmis hwrap hlo hhtif)

/-! ## A store's write -/

set_option maxHeartbeats 1000000 in
/-- Sail's conversion to bytes and back is the identity on 1 byte. -/
theorem to_bytes_le_1 (v : BitVec 8) : vecbytes_to_bitvec (to_bytes_le (n := 1) v) = v := by
  simp only [to_bytes_le, Id.run, forIn, ForIn'.forIn', IntRange.forIn']
  iterate 2 (rw [IntRange.forIn'.loop.eq_1]; simp (config := {decide := true}) only [↓reduceDIte, pure_bind, bind_pure])
  rw [show ∀ x : Vector (BitVec 8) 1, (pure x : Id _) = x from fun _ => rfl]
  have hv : ∀ a : BitVec 8, vectorUpdate (vectorInit (n := 1) (BitVec.zero 8)) (Int.toNat 0) a = #v[a] :=
    fun _ => rfl
  rw [hv]
  have hf : ∀ a : BitVec 8, vecbytes_to_bitvec #v[a] =
      (BitVec.zero 8).or ((a.zeroExtend 8).shiftLeft 0) := fun _ => rfl
  rw [hf]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  iterate 8 (rcases i with _ | i; · simp [Sail.BitVec.extractLsb])
  omega

set_option maxHeartbeats 1000000 in
/-- Sail's conversion to bytes and back is the identity on 2 bytes. -/
theorem to_bytes_le_2 (v : BitVec 16) : vecbytes_to_bitvec (to_bytes_le (n := 2) v) = v := by
  simp only [to_bytes_le, Id.run, forIn, ForIn'.forIn', IntRange.forIn']
  iterate 3 (rw [IntRange.forIn'.loop.eq_1]; simp (config := {decide := true}) only [↓reduceDIte, pure_bind, bind_pure])
  rw [show ∀ x : Vector (BitVec 8) 2, (pure x : Id _) = x from fun _ => rfl]
  have hv : ∀ a b : BitVec 8, vectorUpdate (vectorUpdate (vectorInit (n := 2) (BitVec.zero 8)) (Int.toNat 0) a) (0 + 1 : Int).toNat b = #v[a, b] :=
    fun _ _ => rfl
  rw [hv]
  have hf : ∀ a b : BitVec 8, vecbytes_to_bitvec #v[a, b] =
      ((BitVec.zero 16).or ((a.zeroExtend 16).shiftLeft 0)).or ((b.zeroExtend 16).shiftLeft 8) := fun _ _ => rfl
  rw [hf]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  iterate 16 (rcases i with _ | i; · simp [Sail.BitVec.extractLsb])
  omega

set_option maxHeartbeats 1000000 in
/-- Sail's conversion to bytes and back is the identity on 4 bytes. -/
theorem to_bytes_le_4 (v : BitVec 32) : vecbytes_to_bitvec (to_bytes_le (n := 4) v) = v := by
  simp only [to_bytes_le, Id.run, forIn, ForIn'.forIn', IntRange.forIn']
  iterate 5 (rw [IntRange.forIn'.loop.eq_1]; simp (config := {decide := true}) only [↓reduceDIte, pure_bind, bind_pure])
  rw [show ∀ x : Vector (BitVec 8) 4, (pure x : Id _) = x from fun _ => rfl]
  have hv : ∀ a b c d : BitVec 8, vectorUpdate (vectorUpdate (vectorUpdate (vectorUpdate (vectorInit (n := 4) (BitVec.zero 8)) (Int.toNat 0) a) (0 + 1 : Int).toNat b) (0 + 1 + 1 : Int).toNat c) (0 + 1 + 1 + 1 : Int).toNat d = #v[a, b, c, d] :=
    fun _ _ _ _ => rfl
  rw [hv]
  have hf : ∀ a b c d : BitVec 8, vecbytes_to_bitvec #v[a, b, c, d] =
      ((((BitVec.zero 32).or ((a.zeroExtend 32).shiftLeft 0)).or ((b.zeroExtend 32).shiftLeft 8)).or ((c.zeroExtend 32).shiftLeft 16)).or ((d.zeroExtend 32).shiftLeft 24) := fun _ _ _ _ => rfl
  rw [hf]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  iterate 32 (rcases i with _ | i; · simp [Sail.BitVec.extractLsb])
  omega

set_option maxHeartbeats 1000000 in
/-- Sail's conversion to bytes and back is the identity on 8 bytes. -/
theorem to_bytes_le_8 (v : BitVec 64) : vecbytes_to_bitvec (to_bytes_le (n := 8) v) = v := by
  simp only [to_bytes_le, Id.run, forIn, ForIn'.forIn', IntRange.forIn']
  iterate 9 (rw [IntRange.forIn'.loop.eq_1]; simp (config := {decide := true}) only [↓reduceDIte, pure_bind, bind_pure])
  rw [show ∀ x : Vector (BitVec 8) 8, (pure x : Id _) = x from fun _ => rfl]
  have hv : ∀ a b c d e f g h : BitVec 8, vectorUpdate (vectorUpdate (vectorUpdate (vectorUpdate (vectorUpdate (vectorUpdate (vectorUpdate (vectorUpdate (vectorInit (n := 8) (BitVec.zero 8)) (Int.toNat 0) a) (0 + 1 : Int).toNat b) (0 + 1 + 1 : Int).toNat c) (0 + 1 + 1 + 1 : Int).toNat d) (0 + 1 + 1 + 1 + 1 : Int).toNat e) (0 + 1 + 1 + 1 + 1 + 1 : Int).toNat f) (0 + 1 + 1 + 1 + 1 + 1 + 1 : Int).toNat g) (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : Int).toNat h = #v[a, b, c, d, e, f, g, h] :=
    fun _ _ _ _ _ _ _ _ => rfl
  rw [hv]
  have hf : ∀ a b c d e f g h : BitVec 8, vecbytes_to_bitvec #v[a, b, c, d, e, f, g, h] =
      ((((((((BitVec.zero 64).or ((a.zeroExtend 64).shiftLeft 0)).or ((b.zeroExtend 64).shiftLeft 8)).or ((c.zeroExtend 64).shiftLeft 16)).or ((d.zeroExtend 64).shiftLeft 24)).or ((e.zeroExtend 64).shiftLeft 32)).or ((f.zeroExtend 64).shiftLeft 40)).or ((g.zeroExtend 64).shiftLeft 48)).or ((h.zeroExtend 64).shiftLeft 56) := fun _ _ _ _ _ _ _ _ => rfl
  rw [hf]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  iterate 64 (rcases i with _ | i; · simp [Sail.BitVec.extractLsb])
  omega


/-- The low bits of a word, up to its width, are the word. -/
theorem setWidth_extract_full (hi w : Nat) (h : hi + 1 = w) (v : BitVec w) :
    BitVec.setWidth w (Sail.BitVec.extractLsb v hi 0) = v := by
  subst h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp [Sail.BitVec.extractLsb, hi']

/-- Truncating the low bits of a word truncates the word. -/
theorem setWidth_extract_low {m : Nat} (x : BitVec m) (hi w : Nat) (h : w ≤ hi + 1) :
    BitVec.setWidth w (Sail.BitVec.extractLsb x hi 0) = BitVec.setWidth w x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp [Sail.BitVec.extractLsb, hi']
  intro _; omega

/-- A RAM write replaces the bridge memory's bytes. -/
theorem run_write_ram (a : BitVec PLEN) (n : Nat) (v : BitVec (8 * n)) (m : Unit) (σ : SState) :
    run (write_ram .Write_plain (.Store .Data) (.Physaddr a) n v m) σ =
      .ok (true, σ.writeMem a.toNat n (vecbytes_to_bitvec (to_bytes_le v))) := by
  sail_eval [write_ram, ArchSem.sail_mem_write]
  rfl

/-- Announcing a write's address changes nothing. -/
theorem run_write_ram_ea (a : BitVec PLEN) (n : Nat) (σ : SState) :
    run (write_ram_ea .Write_plain (.Store .Data) (.Physaddr a) n) σ = .ok ((), σ) := by
  sail_eval [write_ram_ea, ArchSem.sail_mem_address_announce]
  rfl

/-- The physical-memory-attribute check of a store to a writable region
passes when the access is aligned, or the region permits misaligned stores. -/
theorem run_pmaCheck_store (a : BitVec PLEN) (n : Nat) (σ : SState) (reg : PMA_Region)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr a) n = some reg)
    (hr : reg.attributes.writable = true)
    (hmis : is_aligned_paddr (.Physaddr a) n = true ∨
      reg.attributes.misaligned_exceptions.load_store = none) :
    ∃ info, run (pmaCheck (.Physaddr a) n (.Store .Data) .PBMT_PMA false) σ = .ok (.Ok info, σ) := by
  simp only [pmaCheck, run_SailME_run]
  rcases hmis with hal | hmis
  · sail_eval [hpma, hr, override_PMA, mag_pma_check, is_mag_applicable_access,
      PreSail.sail_assert, hal]
    exact ⟨_, rfl⟩
  sail_eval [hpma, hr, override_PMA, mag_pma_check, is_mag_applicable_access,
    PreSail.sail_assert]
  split
  · exact ⟨_, rfl⟩
  · sail_eval [pma_misaligned_exception, hmis]
    split <;> exact ⟨_, rfl⟩

/-- In machine mode, a store's virtual address is its physical address. -/
theorem run_translate_store (va : BitVec XLEN) (σ : SState) (hp : σ.read .cur_privilege = .Machine) :
    run (translateAddr (.Virtaddr va) (.Store .Data) .Machine) σ =
      .ok (.Ok (.Physaddr (pbits% va), .PBMT_PMA, ()), σ) := by
  simp only [translateAddr, run_SailME_run]
  sail_eval [run_satp_mode_M, is_shadow_stack_access, is_svukte_qualified, translate_vs_stage, read_senvcfg, inVirtualPrivilege, privLevel_is_virtual, hp]
  simp [merge, zero_extend, bits_of_virtaddr, init_ext_ptw, Sail.BitVec.zeroExtend]

/-- A write above the model's devices, with HTIF not configured, goes to
memory, not to a device. -/
theorem run_mmio_writable (a : BitVec PLEN) (w : Nat) (σ : SState)
    (hlo : 201326624 ≤ a.toNat) (hw : 0 < w) (hhtif : σ.read .htif_tohost_base = none) :
    run (within_mmio_writable (.Physaddr a) w) σ = .ok (false, σ) := by
  sail_eval [within_mmio_writable, get_config_rvfi, within_clint, within_sig,
    within_htif_writable, hhtif, plat_have_clint, plat_have_sig]
  have e : BitVec.toNatInt a = (a.toNat : Int) := rfl
  have c1 : ¬ (33554432 ≤ (a.toNat : Int) ∧ (a.toNat : Int) + w ≤ 33554432 + 49152) := by omega
  have c2 : ¬ (201326592 ≤ (a.toNat : Int) ∧ (a.toNat : Int) + w ≤ 201326592 + 32) := by omega
  split <;> simp only [run_pure, except_bind_ok, clint_base_int, clint_size_int,
    sig_base_int, sig_size_int, e, decide_eq_true_eq, Bool.and_eq_true, ↓reduceIte, Bool.false_eq_true,
    c1, c2, hhtif, Bool.false_and]

/-- A byte of a value, as `writeMem` takes it. -/
theorem ofNat_div_byte {W : Nat} (y : BitVec W) (j : Nat) :
    BitVec.ofNat 8 (y.toNat / 256 ^ j) = BitVec.extractLsb' (8 * j) 8 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_extractLsb',
    show (256 : Nat) ^ j = 2 ^ (8 * j) by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul],
    Nat.testBit_div_two_pow]
  simp [hi, BitVec.getLsbD, Nat.add_comm]

/-- `τ` is `σ` with the low `m` bits of `v` (whole bytes) written from
address `a`. -/
def MemWritten (σ : SState) (a m : Nat) {W : Nat} (v : BitVec W) (τ : SState) : Prop :=
  τ = { σ with mem := fun x => if a ≤ x ∧ 8 * (x - a) < m then BitVec.extractLsb' (8 * (x - a)) 8 v else σ.mem x }

theorem MemWritten.zero (σ : SState) (a : Nat) {W : Nat} (v : BitVec W) : MemWritten σ a 0 v σ := by
  obtain ⟨x, regs, mem⟩ := σ
  simp [MemWritten]

/-- Writing the next bytes of `v` above the ones already written. -/
theorem MemWritten.write {σ τ : SState} {a lo W : Nat} {v : BitVec W} (h : MemWritten σ a lo v τ)
    (hi b w m : Nat) (hlo : lo % 8 = 0) (hb : b = a + lo / 8) (hhi : hi + 1 = lo + 8 * w) (hm : m = hi + 1) :
    MemWritten σ a m v (τ.writeMem b w (BitVec.setWidth (8 * w) (Sail.BitVec.extractLsb v hi lo))) := by
  subst hm hb
  unfold MemWritten at h ⊢
  subst h
  simp only [SState.writeMem]
  congr 1
  funext x
  rw [ofNat_div_byte]
  by_cases hx : a + lo / 8 ≤ x ∧ x < a + lo / 8 + w
  · have h1 : a ≤ x ∧ 8 * (x - a) < hi + 1 := by omega
    rw [ite_eq_left hx, ite_eq_left h1]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi'
    have h2 : 8 * (x - (a + lo / 8)) + i < 8 * w := by omega
    have h3 : 8 * (x - (a + lo / 8)) + i < hi - lo + 1 := by omega
    have h4 : lo + (8 * (x - (a + lo / 8)) + i) = 8 * (x - a) + i := by omega
    simp [Sail.BitVec.extractLsb, hi', h2, h3, h4]
  · rw [ite_eq_right hx]
    by_cases h1 : a ≤ x ∧ 8 * (x - a) < lo
    · have h2 : a ≤ x ∧ 8 * (x - a) < hi + 1 := by omega
      rw [ite_eq_left h1, ite_eq_left h2]
    · have h2 : ¬ (a ≤ x ∧ 8 * (x - a) < hi + 1) := by omega
      rw [ite_eq_right h1, ite_eq_right h2]

theorem MemWritten.eq {σ τ : SState} {a n : Nat} {v : BitVec (8 * n)} (h : MemWritten σ a (8 * n) v τ) :
    τ = σ.writeMem a n v := by
  unfold MemWritten at h
  subst h
  simp only [SState.writeMem]
  congr 1
  funext x
  rw [ofNat_div_byte]
  by_cases hx : a ≤ x ∧ x < a + n
  · rw [ite_eq_left hx, ite_eq_left (by omega)]
  · rw [ite_eq_right hx, ite_eq_right (by omega)]

set_option hygiene false in
/-- The address announcement of a write the model splits into `N` parts of
`w` bytes. -/
macro "split_ea " N:num w:num : tactic => `(tactic| (
    simp only [mem_write_ea, run_SailME_run]
    sail_eval [check_pma_with_pmp_priority, hinfo, hsplit, write_kind_of_flags, misaligned_order,
      sys_misaligned_order_decreasing]
    rw [runE_untilFuelM (fun x => x.1) _
      (fun p => (((if (p.1.2 == ($N - 1 : Int).toNat) = true then (true, p.1.2)
          else (p.1.1, ((p.1.2 : Int) + 1).toNat)).fst,
        (if (p.1.2 == ($N - 1 : Int).toNat) = true then (true, p.1.2)
          else (p.1.1, ((p.1.2 : Int) + 1).toNat)).snd), p.2))
      (fun p => p.2 = σ ∧ p.1.2 < $N)]
    · simp (config := {decide := true}) only [untilIter, Int.reduceToNat, ↓reduceIte, Nat.reduceBEq,
        Bool.false_eq_true, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Nat.reduceMul, Nat.reduceAdd,
        Int.natCast_zero, Int.zero_add, except_bind_ok, merge, runE_pure, except_map_ok,
        Int.natCast_one, Nat.reduceSub, Nat.add_zero, Int.cast_ofNat_Int, Nat.one_mul, Nat.mul_one]
      try rfl
    · rintro ⟨⟨fin, i⟩, σ'⟩ ⟨hσ, hi⟩
      simp only at hσ hi
      subst hσ
      have hadd : (BitVec.addInt a (↑i * $w)).toNat = a.toNat + i * $w := by
        have := addInt_toNat a (i * $w) (by omega)
        simpa using this
      dsimp only
      sail_eval [ha, bits_of_physaddr, PreSail.sail_assert, run_pmpCheck_M _ _ _ σ' hpmp, run_write_ram_ea,
        sail_assert, run_mmio_writable (BitVec.addInt a (↑i * $w)) $w σ' (by omega) (by decide) hhtif,
        Int.reduceToNat, hadd]
    · rintro ⟨⟨fin, i⟩, σ'⟩ ⟨hσ, hi⟩ hc
      refine ⟨hσ, ?_⟩
      try dsimp only at hi hc ⊢
      revert hc
      split
      · intro hc; cases hc
      · rename_i hne
        intro _
        simp only [beq_iff_eq, Int.reduceSub, Int.reduceToNat] at hne
        omega
    · exact ⟨rfl, by show (0 : Nat) < _; decide⟩))

/-- The address announcement of a store to writable RAM. -/
theorem run_mem_write_ea (a : BitVec PLEN) (n : Nat) (σ : SState) (reg : PMA_Region)
    (hn : access_width% n)
    (hpmp : PmpOff (σ.read .pmpcfg_n))
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr a) n = some reg)
    (hr : reg.attributes.writable = true)
    (hmis : is_aligned_paddr (.Physaddr a) n = true ∨
      reg.attributes.misaligned_exceptions.load_store = none)
    (hwrap : a.toNat + n ≤ 2 ^ PLEN)
    (hlo : 201326624 ≤ a.toNat)
    (hhtif : σ.read .htif_tohost_base = none) :
    run (mem_write_ea (.Physaddr a) n .Machine (.Store .Data) .PBMT_PMA false false false) σ =
      .ok (.Ok (), σ) := by
  obtain ⟨info, hinfo⟩ := run_pmaCheck_store a n σ reg hpma hr hmis
  have ha : ∀ x : BitVec PLEN, BitVec.addInt x 0 = x := by simp [BitVec.addInt]
  rcases run_split_misaligned a n info.granule_size_exp info.splittable σ (width_or hn) with
    hsplit | ⟨rfl, hsplit⟩ | ⟨rfl, hsplit⟩ | ⟨rfl, hsplit⟩ | ⟨rfl, hsplit⟩ | ⟨rfl, hsplit⟩ | ⟨rfl, hsplit⟩
  · rcases width_or hn with rfl | rfl | rfl | rfl <;> simp only [Int.cast_ofNat_Int, Int.natCast_one] at hsplit
    · split_ea 1 1
    · split_ea 1 2
    · split_ea 1 4
    · first | exact absurd hn (by decide) | split_ea 1 8
  · split_ea 2 1
  · split_ea 4 1
  · split_ea 2 2
  · first | exact absurd hn (by decide) | split_ea 8 1
  · first | exact absurd hn (by decide) | split_ea 4 2
  · first | exact absurd hn (by decide) | split_ea 2 4

set_option hygiene false in
/-- A write the model splits into `N` parts of `w` bytes, `n` in all. -/
macro "split_write " N:num w:num n:num : tactic => `(tactic| (
    simp only [mem_write_value, mem_write_value_priv_meta, checked_mem_write, run_SailME_run]
    sail_eval [check_pma_with_pmp_priority, hinfo, hsplit, write_kind_of_flags, misaligned_order,
      sys_misaligned_order_decreasing]
    rw [runE_untilFuelM (fun x => x.1) _
      (fun p => (((if (p.1.2.1 == ($N - 1 : Int).toNat) = true then (true, p.1.2.1)
          else (p.1.1, ((p.1.2.1 : Int) + 1).toNat)).fst,
        (if (p.1.2.1 == ($N - 1 : Int).toNat) = true then (true, p.1.2.1)
          else (p.1.1, ((p.1.2.1 : Int) + 1).toNat)).snd, (p.1.2.2 && true)),
        p.2.writeMem (a.toNat + p.1.2.1 * $w) $w
          (BitVec.setWidth _ (Sail.BitVec.extractLsb v (8 * ((p.1.2.1 : Int) + 1) * $w - 1).toNat
            (8 * (p.1.2.1 : Int) * $w).toNat))))
      (fun p => (∃ m, p.2 = { σ with mem := m }) ∧ p.1.2.1 < $N)]
    · simp (config := {decide := true}) only [untilIter, Int.reduceToNat, ↓reduceIte, Nat.reduceBEq,
        Bool.false_eq_true, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Nat.reduceMul, Nat.reduceAdd,
        Int.natCast_zero, Int.zero_add, except_bind_ok, merge, runE_pure, except_map_ok,
        Int.natCast_one, Nat.reduceSub, Nat.add_zero, Int.cast_ofNat_Int, Nat.one_mul, Nat.mul_one,
        Bool.and_true]
      try dsimp only [reduceIteClosed, Int.cast_ofNat_Int, Int.reduceMul, Int.reduceAdd, Int.reduceSub,
        Int.reduceToNat, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Int.natCast_zero, Int.natCast_one]
      refine congrArg (fun τ => Except.ok (Result.Ok true, τ)) (MemWritten.eq (n := $n) ?_)
      repeat' first
        | exact MemWritten.zero _ _ _
        | (refine MemWritten.write ?_ _ _ _ _ (by decide) (by omega) (by decide) (by decide))
    · rintro ⟨⟨fin, i, ws⟩, σ'⟩ ⟨⟨m, hσ⟩, hi⟩
      simp only at hσ hi
      subst hσ
      have hadd : (BitVec.addInt a (↑i * $w)).toNat = a.toNat + i * $w := by
        have := addInt_toNat a (i * $w) (by omega)
        simpa using this
      dsimp only
      sail_eval [ha, bits_of_physaddr, PreSail.sail_assert, run_pmpCheck_M _ _ _ { σ with mem := m } hpmp,
        run_write_ram, sail_assert,
        run_mmio_writable (BitVec.addInt a (↑i * $w)) $w { σ with mem := m } (by omega) (by decide) hhtif,
        Int.reduceToNat, hadd, to_bytes_le_1, to_bytes_le_2, to_bytes_le_4, to_bytes_le_8]
    · rintro ⟨⟨fin, i, ws⟩, σ'⟩ ⟨⟨m, hσ⟩, hi⟩ hc
      refine ⟨⟨_, by rw [hσ]; rfl⟩, ?_⟩
      try dsimp only at hi hc ⊢
      revert hc
      split
      · intro hc; cases hc
      · rename_i hne
        intro _
        simp only [beq_iff_eq, Int.reduceSub, Int.reduceToNat] at hne
        omega
    · exact ⟨⟨_, rfl⟩, by show (0 : Nat) < _; decide⟩))

set_option maxHeartbeats 4000000 in
/-- A write of 1, 2, 4 or 8 bytes to writable RAM above the devices, with
PMP off, aligned or not: the bridge memory's bytes are replaced. -/
theorem run_mem_write_value (a : BitVec PLEN) (n : Nat) (v : BitVec (8 * n)) (σ : SState) (reg : PMA_Region)
    (hn : access_width% n)
    (hpmp : PmpOff (σ.read .pmpcfg_n))
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr a) n = some reg)
    (hr : reg.attributes.writable = true)
    (hmis : is_aligned_paddr (.Physaddr a) n = true ∨
      reg.attributes.misaligned_exceptions.load_store = none)
    (hwrap : a.toNat + n ≤ 2 ^ PLEN)
    (hlo : 201326624 ≤ a.toNat)
    (hhtif : σ.read .htif_tohost_base = none) :
    run (mem_write_value (.Physaddr a) n v .Machine (.Store .Data) .PBMT_PMA false false false) σ =
      .ok (.Ok true, σ.writeMem a.toNat n v) := by
  obtain ⟨info, hinfo⟩ := run_pmaCheck_store a n σ reg hpma hr hmis
  have ha : ∀ x : BitVec PLEN, BitVec.addInt x 0 = x := by simp [BitVec.addInt]
  rcases run_split_misaligned a n info.granule_size_exp info.splittable σ (width_or hn) with
    hsplit | ⟨rfl, hsplit⟩ | ⟨rfl, hsplit⟩ | ⟨rfl, hsplit⟩ | ⟨rfl, hsplit⟩ | ⟨rfl, hsplit⟩ | ⟨rfl, hsplit⟩
  · rcases width_or hn with rfl | rfl | rfl | rfl <;> simp only [Int.cast_ofNat_Int, Int.natCast_one] at hsplit
    · split_write 1 1 1
    · split_write 1 2 2
    · split_write 1 4 4
    · first | exact absurd hn (by decide) | split_write 1 8 8
  · split_write 2 1 2
  · split_write 4 1 4
  · split_write 2 2 4
  · first | exact absurd hn (by decide) | split_write 8 1 8
  · first | exact absurd hn (by decide) | split_write 4 2 8
  · first | exact absurd hn (by decide) | split_write 2 4 8

/-- Translating and writing a store to RAM in machine mode. -/
theorem run_translate_and_write_store (a : BitVec XLEN) (n : Nat) (v : BitVec (8 * n)) (σ : SState)
    (reg : PMA_Region)
    (hn : access_width% n)
    (hp : σ.read .cur_privilege = .Machine)
    (hpmp : PmpOff (σ.read .pmpcfg_n))
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% a)) n = some reg)
    (hr : reg.attributes.writable = true)
    (hmis : is_aligned_paddr (.Physaddr (pbits% a)) n = true ∨
      reg.attributes.misaligned_exceptions.load_store = none)
    (hwrap : a.toNat + n ≤ 2 ^ XLEN)
    (hlo : 201326624 ≤ a.toNat)
    (hhtif : σ.read .htif_tohost_base = none) :
    run (translate_and_write_value (.Virtaddr a) n v (.Store .Data)
      { eff_privilege := .Machine, pmlen := 0, as_guest := false } false false false) σ =
      .ok (.Ok true, σ.writeMem a.toNat n v) := by
  have hw : (pbits% a).toNat + n ≤ 2 ^ PLEN := by rw [pbits_toNat]; omega
  rw [← pbits_toNat a] at hlo ⊢
  sail_eval [translate_and_write_value, run_translate_store a σ hp,
    run_mem_write_ea (pbits% a) n σ reg hn hpmp hpma hr hmis hw hlo hhtif,
    run_mem_write_value (pbits% a) n v σ reg hn hpmp hpma hr hmis hw hlo hhtif]

set_option linter.unusedVariables false in -- `hpm`: RV32 has no pointer masking
/-- A store's access information in machine mode: no `MPRV` redirection
and no pointer masking. -/
theorem run_default_access_info_store (σ : SState) (hp : σ.read .cur_privilege = .Machine)
    (hm : _get_Mstatus_MPRV (σ.read .mstatus) = 0#1)
    (hpm : _get_Seccfg_PMM (σ.read .mseccfg) = 0#2) :
    run (default_access_info (.Store .Data)) σ =
      .ok ({ eff_privilege := .Machine, pmlen := 0, as_guest := false }, σ) := by
  sail_eval [default_access_info, effectivePrivilege, is_implicit_access, hp, hm, get_pmlen, is_pmm_applicable,
    get_pmm, hpm, pmlen_of_mode]
  try rfl

/-- The model's `vmem_write` on a store in machine mode, given the state
`T w` that translating and writing the bytes `w` leaves (`hwr`): RAM
(`run_translate_and_write_store`) or a device. -/
theorem run_vmem_write_of (rs1 : BitVec 5) (off : BitVec XLEN) (n : Nat) (v : BitVec (8 * n)) (σ : SState)
    (T : BitVec (8 * n) → SState)
    (hn : access_width% n)
    (hp : σ.read .cur_privilege = .Machine)
    (hm : _get_Mstatus_MPRV (σ.read .mstatus) = 0#1)
    (hpm : _get_Seccfg_PMM (σ.read .mseccfg) = 0#2)
    (ht : TriggersOff (σ.read .triggers))
    (hwrap : (σ.getX rs1.toNat + off).toNat + n ≤ 2 ^ XLEN)
    (hwr : ∀ w, run (translate_and_write_value (.Virtaddr (σ.getX rs1.toNat + off)) n w (.Store .Data)
      { eff_privilege := .Machine, pmlen := 0, as_guest := false } false false false) σ =
      .ok (.Ok true, T w)) :
    run (vmem_write (.Regidx rs1) off n v (.Store .Data) false false false) σ = .ok (.Ok true, T v) := by
  have hmisp : plat_misaligned_exception (.Store .Data) false = none := rfl
  have ha : ∀ x : BitVec XLEN, BitVec.addInt x 0 = x := by simp [BitVec.addInt]
  obtain ⟨p, q, hsp⟩ := run_split_page (σ.getX rs1.toNat + off) n σ hn hwrap
  sail_eval [vmem_write, run_default_access_info_store σ hp hm hpm, vmem_write_explicit, get_transformed_data_addr,
    ext_data_get_addr, run_rX_bits, run_transform_ea, vmem_write_addr, PreSail.sail_assert, is_store_conditional,
    hp, run_match_mem_trigger_before _ _ _ σ ht, hmisp, ite_self, bits_of_virtaddr, hsp, run_vmem_off,
    Bool.false_and, Bool.false_eq_true]
  generalize hb : (false && decide (q > 0)) = b
  obtain rfl : b = false := hb.symm
  cases_width hn <;>
  · rw [runE_forIn_01 (σ1 := T v) (b1 := true)]
    · rfl
    · dsimp only [reduceIteClosed, Bool.false_and, Int.toNat_natCast]
      sail_eval [ha, run_transform_ea, hwr, Int.reduceBEq, Int.reduceGT]
      congr 2
      exact congrArg T (setWidth_extract_full _ _ (by decide) _)
    · dsimp only [reduceIteClosed, Bool.false_and, Int.toNat_natCast]
      sail_eval [Int.reduceBEq, Int.reduceGT, Int.sub_self]

/-- The model's `vmem_write` on a store to writable RAM above the devices,
aligned or not: the bridge memory's bytes are replaced. -/
theorem run_vmem_write_store (rs1 : BitVec 5) (off : BitVec XLEN) (n : Nat) (v : BitVec (8 * n)) (σ : SState)
    (reg : PMA_Region)
    (hn : access_width% n)
    (hp : σ.read .cur_privilege = .Machine)
    (hm : _get_Mstatus_MPRV (σ.read .mstatus) = 0#1)
    (hpm : _get_Seccfg_PMM (σ.read .mseccfg) = 0#2)
    (ht : TriggersOff (σ.read .triggers))
    (hpmp : PmpOff (σ.read .pmpcfg_n))
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% (σ.getX rs1.toNat + off))) n = some reg)
    (hr : reg.attributes.writable = true)
    (hmis : is_aligned_paddr (.Physaddr (pbits% (σ.getX rs1.toNat + off))) n = true ∨
      reg.attributes.misaligned_exceptions.load_store = none)
    (hwrap : (σ.getX rs1.toNat + off).toNat + n ≤ 2 ^ XLEN)
    (hlo : 201326624 ≤ (σ.getX rs1.toNat + off).toNat)
    (hhtif : σ.read .htif_tohost_base = none) :
    run (vmem_write (.Regidx rs1) off n v (.Store .Data) false false false) σ =
      .ok (.Ok true, σ.writeMem (σ.getX rs1.toNat + off).toNat n v) :=
  run_vmem_write_of rs1 off n v σ (fun w => σ.writeMem (σ.getX rs1.toNat + off).toNat n w) hn hp hm hpm ht hwrap
    (fun w => run_translate_and_write_store _ n w σ reg hn hp hpmp hpma hr hmis hwrap hlo hhtif)

end SailBridge
