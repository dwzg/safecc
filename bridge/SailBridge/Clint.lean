-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Interp
import safecc.C.Interp
import safecc.Rv.Exec

/-!
# The CLINT as a device of safecc's platforms

The Sail model's platform has a core-local interruptor (CLINT): for the
hart, the registers `msip`, `mtimecmp` and `mtime`, at fixed offsets from
`plat_clint_base` (`clint_load` and `clint_store` in the model). safecc
describes a device by the accesses it accepts and by a function from the
device events so far to the value a read returns (`Platform.accepts`,
`Platform.input`). This file states the model's CLINT in those terms, for
hart 0:
- `Clint` is the state of the three registers, `Clint.accepts` the
  accesses the model implements (4 or, on RV64, 8 bytes at a register, 4
  bytes at the high half of a 64-bit one), `Clint.read` and `Clint.write` what they
  do;
- `Clint.run c0 evs` is the state after the events `evs` from the state
  `c0`, and `Clint.input c0` the read function of a platform whose device
  starts in `c0`;
- `ClintDev pf` says that the platform `pf` has this device's region and
  accesses and no other, `IsClint c0 pf` also that its reads return the
  registers' values, from the state `c0`;
- `ClintStep` relates the CLINT before and after a step of the machine:
  it changes as the step's device events say.

The model's clock (`tick_clock`) advances `mtime` between steps, outside
`try_step`. `SailBridge.Run` iterates `try_step` alone, so `mtime` changes
there only when the program writes it, and the platform's input is the
CLINT's (`IsClint`). `SailBridge.Clock` runs the model's loop with its
ticks; the input then differs from step to step.
-/

set_option autoImplicit false

namespace SailBridge

open safecc.C (Event Platform)
open safecc.C.Interp (inDevice deviceEvents deviceBits)

/-- The CLINT's registers for one hart. -/
structure Clint where
  msip : BitVec 32
  mtimecmp : BitVec 64
  mtime : BitVec 64

/-- The model's `plat_clint_base`. -/
def clintBase : Nat := 33554432

/-- The model's `plat_clint_size`. -/
def clintSize : Nat := 49152

/-- The CLINT's registers in a state of the model. -/
def clintOf (σ : SState) : Clint :=
  { msip := σ.read .msip, mtimecmp := σ.read .mtimecmp, mtime := σ.read .mtime }

namespace Clint

/-- Hart 0's `msip` (the model's `MSIP_BASE`). -/
def msipAt : Nat := clintBase

/-- Hart 0's `mtimecmp` (the model's `MTIMECMP_BASE`). -/
def mtimecmpAt : Nat := clintBase + 16384

/-- `mtime` (the model's `MTIME_BASE`). -/
def mtimeAt : Nat := clintBase + 49144

/-- The accesses the CLINT accepts: 4 bytes or, on RV64, 8 at a register,
and 4 bytes at the high half of `mtimecmp` or `mtime`. RV32 has no
8-byte loads and stores, so there no platform can promise them. The
model answers every other access to the CLINT's region with an access
fault. -/
def accepts (a n : Nat) : Bool :=
  ((a == msipAt || a == mtimecmpAt || a == mtimeAt) && (clint_width% n)) ||
    ((a == mtimecmpAt + 4 || a == mtimeAt + 4) && n == 4)

/-- What a read of `n` bytes at `a` returns: `msip`, or the low half, the
high half or all of `mtimecmp` or `mtime`. -/
def read (c : Clint) (a n : Nat) : Nat :=
  if a = msipAt then c.msip.toNat
  else if a = mtimecmpAt then c.mtimecmp.toNat % 2 ^ (8 * n)
  else if a = mtimecmpAt + 4 then c.mtimecmp.toNat / 2 ^ 32
  else if a = mtimeAt then c.mtime.toNat % 2 ^ (8 * n)
  else if a = mtimeAt + 4 then c.mtime.toNat / 2 ^ 32
  else 0

/-- A 64-bit register after a write of the `n`-byte value `v` at its byte
`k` (0 or 4): all of it, its low half or its high half is replaced. -/
def put (r : BitVec 64) (k n v : Nat) : BitVec 64 :=
  if n = 8 then BitVec.ofNat 64 v
  else if k = 0 then r.extractLsb' 32 32 ++ BitVec.ofNat 32 v
  else BitVec.ofNat 32 v ++ r.extractLsb' 0 32

/-- The registers after a write of the `n`-byte value `v` at `a`. A write
to `msip` sets its bit 0 and keeps the rest. A write the CLINT does not
accept changes nothing. -/
def write (c : Clint) (a n v : Nat) : Clint :=
  if !accepts a n then c
  else if a = msipAt then { c with msip := c.msip.extractLsb' 1 31 ++ BitVec.ofNat 1 v }
  else if a = mtimecmpAt then { c with mtimecmp := put c.mtimecmp 0 n v }
  else if a = mtimecmpAt + 4 then { c with mtimecmp := put c.mtimecmp 4 n v }
  else if a = mtimeAt then { c with mtime := put c.mtime 0 n v }
  else { c with mtime := put c.mtime 4 n v }

/-- The registers after a device event: a write changes them, a read does
not. -/
def step (c : Clint) : Event → Clint
  | .vread _ _ _ => c
  | .vwrite a n v => c.write a n (v % 2 ^ (8 * n)).toNat

/-- The registers after the events `evs`, oldest first. -/
def run (c : Clint) (evs : List Event) : Clint := evs.foldl step c

/-- The read function of a platform whose CLINT starts in `c0`
(`Platform.input`): the value of the register after the events so far. -/
def input (c0 : Clint) (evs : List Event) (a n : Nat) : Int := ((c0.run evs).read a n : Nat)

theorem read_msip (c : Clint) (n : Nat) : c.read 33554432 n = c.msip.toNat := rfl
theorem read_mtimecmp (c : Clint) (n : Nat) : c.read 33570816 n = c.mtimecmp.toNat % 2 ^ (8 * n) := rfl
theorem read_mtimecmp_hi (c : Clint) (n : Nat) : c.read 33570820 n = c.mtimecmp.toNat / 2 ^ 32 := rfl
theorem read_mtime (c : Clint) (n : Nat) : c.read 33603576 n = c.mtime.toNat % 2 ^ (8 * n) := rfl
theorem read_mtime_hi (c : Clint) (n : Nat) : c.read 33603580 n = c.mtime.toNat / 2 ^ 32 := rfl

theorem put_lo (r : BitVec 64) (v : Nat) : put r 0 4 v = r.extractLsb' 32 32 ++ BitVec.ofNat 32 v := rfl
theorem put_hi (r : BitVec 64) (v : Nat) : put r 4 4 v = BitVec.ofNat 32 v ++ r.extractLsb' 0 32 := rfl
theorem put_all (r : BitVec 64) (k v : Nat) : put r k 8 v = BitVec.ofNat 64 v := rfl

theorem write_msip (c : Clint) (n v : Nat) (h : clint_width_prop% n) :
    c.write 33554432 n v = { c with msip := c.msip.extractLsb' 1 31 ++ BitVec.ofNat 1 v } := by
  cases_clint_width h <;> rfl
theorem write_mtimecmp (c : Clint) (n v : Nat) (h : clint_width_prop% n) :
    c.write 33570816 n v = { c with mtimecmp := put c.mtimecmp 0 n v } := by
  cases_clint_width h <;> rfl
theorem write_mtimecmp_hi (c : Clint) (v : Nat) :
    c.write 33570820 4 v = { c with mtimecmp := put c.mtimecmp 4 4 v } := rfl
theorem write_mtime (c : Clint) (n v : Nat) (h : clint_width_prop% n) :
    c.write 33603576 n v = { c with mtime := put c.mtime 0 n v } := by
  cases_clint_width h <;> rfl
theorem write_mtime_hi (c : Clint) (v : Nat) :
    c.write 33603580 4 v = { c with mtime := put c.mtime 4 4 v } := rfl

theorem run_snoc (c : Clint) (evs : List Event) (e : Event) : c.run (evs ++ [e]) = (c.run evs).step e := by
  simp [run]

theorem run_append (c : Clint) (evs evs' : List Event) : c.run (evs ++ evs') = (c.run evs).run evs' := by
  simp [run]

/-- An accepted access lies in the CLINT's region and has 4 or 8 bytes. -/
theorem accepts_iff {a n : Nat} : accepts a n = true ↔
    (((a = msipAt ∨ a = mtimecmpAt) ∨ a = mtimeAt) ∧ (clint_width_prop% n)) ∨
      ((a = mtimecmpAt + 4 ∨ a = mtimeAt + 4) ∧ n = 4) := by
  simp only [accepts, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

theorem accepts_in {a n : Nat} (h : accepts a n = true) :
    clintBase ≤ a ∧ a + n ≤ clintBase + clintSize ∧ (clint_width_prop% n) := by
  have e1 : msipAt = clintBase := rfl
  have e2 : mtimecmpAt = clintBase + 16384 := rfl
  have e3 : mtimeAt = clintBase + 49144 := rfl
  have e4 : clintSize = 49152 := rfl
  rw [accepts_iff] at h
  omega

/-- A read returns no more than its bytes hold. -/
theorem read_lt (c : Clint) {a n : Nat} (h : accepts a n = true) : c.read a n < 2 ^ (8 * n) := by
  have h1 := c.msip.isLt
  have h2 := c.mtimecmp.isLt
  have h3 := c.mtime.isLt
  have hp : 0 < 2 ^ (8 * n) := Nat.two_pow_pos _
  have hn : (2 : Nat) ^ 32 ≤ 2 ^ (8 * n) := Nat.pow_le_pow_right (by decide) (by have := accepts_in h; omega)
  have e1 : msipAt = clintBase := rfl
  have e2 : mtimecmpAt = clintBase + 16384 := rfl
  have e3 : mtimeAt = clintBase + 49144 := rfl
  rw [accepts_iff] at h
  unfold read
  repeat' split
  all_goals first
    | exact Nat.mod_lt _ hp
    | omega

end Clint

/-- The platform's devices are the CLINT, starting in `c0`. -/
structure IsClint (c0 : Clint) (pf : Platform) : Prop where
  devices : pf.devices = [(clintBase, clintSize)]
  accepts : pf.accepts = Clint.accepts
  input : pf.input = Clint.input c0

/-- The platform has the model's CLINT as its only device region, and
accepts the accesses the CLINT does; what its reads return is left open. -/
structure ClintDev (pf : Platform) : Prop where
  devices : pf.devices = [(clintBase, clintSize)]
  accepts : pf.accepts = Clint.accepts

/-- A device access of such a platform is one the CLINT accepts. -/
theorem ClintDev.inDevice {pf : Platform} (h : ClintDev pf) (a n : Nat) :
    inDevice pf a n = Clint.accepts a n := by
  cases hacc : Clint.accepts a n with
  | false => simp [safecc.C.Interp.inDevice, h.accepts, hacc]
  | true =>
    obtain ⟨h1, h2, -⟩ := Clint.accepts_in hacc
    simp [safecc.C.Interp.inDevice, h.devices, h.accepts, hacc, h1, h2]

namespace IsClint

theorem dev {c0 : Clint} {pf : Platform} (h : IsClint c0 pf) : ClintDev pf := ⟨h.devices, h.accepts⟩

variable {c0 : Clint} {pf : Platform}

/-- The platform's device accesses are those the CLINT accepts. -/
theorem inDevice (h : IsClint c0 pf) (a n : Nat) : inDevice pf a n = Clint.accepts a n := by
  simp only [safecc.C.Interp.inDevice, h.devices, h.accepts, List.any_cons, List.any_nil, Bool.or_false]
  cases hacc : Clint.accepts a n
  · simp
  · obtain ⟨h1, h2, -⟩ := Clint.accepts_in hacc
    simp [h1, h2]

/-- The events the device sees leave the registers as all the events do:
an event that is dropped changes nothing, and a value is reduced as the
write reduces it. -/
theorem run_deviceEvents (h : IsClint c0 pf) (evs : List Event) :
    ∀ c : Clint, c.run (deviceEvents pf evs) = c.run evs := by
  induction evs with
  | nil => intro c; rfl
  | cons e evs ih =>
    intro c
    cases e with
    | vread a n v =>
      simp only [deviceEvents, List.filterMap_cons, h.inDevice] at ih ⊢
      cases hacc : Clint.accepts a n
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih c
      · simp only [↓reduceIte]
        show Clint.run (c.step (.vread a n (v % 2 ^ (8 * n)))) _ = Clint.run (c.step (.vread a n v)) evs
        exact ih c
    | vwrite a n v =>
      simp only [deviceEvents, List.filterMap_cons, h.inDevice] at ih ⊢
      cases hacc : Clint.accepts a n
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : c.step (.vwrite a n v) = c := by simp [Clint.step, Clint.write, hacc]
        show _ = Clint.run (c.step (.vwrite a n v)) evs
        rw [this]
        exact ih c
      · simp only [↓reduceIte]
        show Clint.run (c.step (.vwrite a n (v % 2 ^ (8 * n)))) _ = Clint.run (c.step (.vwrite a n v)) evs
        rw [ih]
        simp only [Clint.step]
        rw [Int.emod_emod_of_dvd _ (Int.dvd_refl _)]

/-- What a read of the device returns in safecc's machine. -/
theorem deviceBits (h : IsClint c0 pf) (evs : List Event) {a n : Nat} (hacc : Clint.accepts a n = true) :
    deviceBits pf evs a n = (c0.run evs).read a n := by
  have hlt := Clint.read_lt (c0.run evs) hacc
  simp only [safecc.C.Interp.deviceBits, h.input, Clint.input, h.run_deviceEvents]
  have e : ((2 : Int) ^ (8 * n)) = ((2 ^ (8 * n) : Nat) : Int) := by simp
  rw [e, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt), Int.toNat_natCast]

end IsClint

/-- What a step of safecc's machine from `s` to `s'` does to the CLINT:
`c'` is `c` after the device events the step added. -/
def ClintStep (s s' : safecc.Rv.State) (c c' : Clint) : Prop :=
  ∃ es, s'.events = es ++ s.events ∧ c' = c.run es.reverse

/-- A step that adds no event leaves the CLINT as it is. -/
theorem ClintStep.same {s s' : safecc.Rv.State} {c c' : Clint} (he : s'.events = s.events) (hc : c' = c) :
    ClintStep s s' c c' := ⟨[], he, hc⟩

/-- A step keeps the CLINT as the machine's events leave it from `c0`. -/
theorem ClintStep.run {s s' : safecc.Rv.State} {c c' c0 : Clint} (h : ClintStep s s' c c')
    (hc : c = c0.run s.events.reverse) : c' = c0.run s'.events.reverse := by
  obtain ⟨es, he, hc'⟩ := h
  rw [hc', hc, he, List.reverse_append, Clint.run_append]

/-- The CLINT's registers `c` are those that the device events `evs`,
oldest first, leave from `c0`, but for `mtime`: the model's clock advances
it whatever the program does. -/
structure ClintWrites (c0 : Clint) (evs : List Event) (c : Clint) : Prop where
  msip : c.msip = (c0.run evs).msip
  mtimecmp : c.mtimecmp = (c0.run evs).mtimecmp

/-- What events leave in `msip` and `mtimecmp` does not depend on `mtime`. -/
theorem Clint.run_congr (evs : List Event) : ∀ {c d : Clint}, c.msip = d.msip → c.mtimecmp = d.mtimecmp →
    (c.run evs).msip = (d.run evs).msip ∧ (c.run evs).mtimecmp = (d.run evs).mtimecmp := by
  induction evs with
  | nil => intro c d h1 h2; exact ⟨h1, h2⟩
  | cons e evs ih =>
    intro c d h1 h2
    refine ih ?_ ?_ <;> cases e <;> simp only [Clint.step, h1, h2] <;> unfold Clint.write <;>
      (repeat' split) <;> simp only [h1, h2]

theorem ClintWrites.refl (c : Clint) : ClintWrites c [] c := ⟨rfl, rfl⟩

theorem ClintWrites.trans {c0 c1 c2 : Clint} {es fs : List Event} (h1 : ClintWrites c0 es c1)
    (h2 : ClintWrites c1 fs c2) : ClintWrites c0 (es ++ fs) c2 := by
  obtain ⟨e1, e2⟩ := Clint.run_congr fs h1.msip h1.mtimecmp
  exact ⟨by rw [Clint.run_append, h2.msip, e1], by rw [Clint.run_append, h2.mtimecmp, e2]⟩

/-- The platform `pf` with the CLINT as its device, its registers `c0` at
the start. -/
def Clint.platform (c0 : Clint) (pf : Platform) : Platform :=
  { pf with devices := [(clintBase, clintSize)], accepts := Clint.accepts, input := Clint.input c0 }

theorem Clint.isClint_platform (c0 : Clint) (pf : Platform) : IsClint c0 (c0.platform pf) := ⟨rfl, rfl, rfl⟩

end SailBridge
