-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.AggStep

/-!
# Pass 8, struct values: related states

The states of the source and the target are related by `SS`: at a node
with kinds `K`, the registers by `RR` and the stack slots, which are the
same, by `SLs`. A suspended activation knows what its call expects of the
registers at the return (`FR`); the stack of activations relates them all
(`SK`). This file has the lemmas for updating registers, slots and
buffers.
-/

namespace safecc.Compiler.AggProof

open safecc.C (Ident CType Ctx Slot Placement)
open Sel (Op)
open Agg (Kind KMap)
open StackProof (rbind_def rbind_ok rbind_of rpure_ok)

/-! ## States -/

section States

variable (sz : CType → Nat) (Z top : Nat)

/-- A suspended activation `a` of the source and `A` of the target, whose
call returns a result of kind `rk`. -/
def FR (a A : Stk.Activation) (rk : Kind) : Prop :=
  A = { a with fd := trFun sz Z a.fd } ∧ Ok sz Z a.fd ∧
    ∃ K, (Agg.kinds sz a.fd)[a.pc]?.join = some K ∧
      (∀ l < 32, l ≠ Stk.gp → Kind.le ((retKinds rk).get l) (K.get l) = true) ∧
      SLs K a.slots

/-- The suspended activations; the first expects a result of kind `rk`. -/
inductive SK : Kind → List Stk.Activation → List Stk.Activation → Prop
  | nil : SK .word [] []
  | cons {a A : Stk.Activation} {rk : Kind} {stk STK : List Stk.Activation} :
      FR sz Z a A rk → SK (Agg.kindOf sz a.fd.ret) stk STK → SK rk (a :: stk) (A :: STK)

/-- The states, with the target memory `MT`. -/
inductive SS (MT : Raw.Mem) : Stk.State → Stk.State → Prop
  | run {a : Stk.Activation} {K : KMap} {R RT : Raw.Regs} {stk STK : List Stk.Activation} :
      Ok sz Z a.fd → (Agg.kinds sz a.fd)[a.pc]?.join = some K → RR Z top MT K R RT →
      SLs K a.slots → SK sz Z (Agg.kindOf sz a.fd.ret) stk STK →
      SS MT (.run a R stk) (.run { a with fd := trFun sz Z a.fd } RT STK)
  | call {fty r : CType} {ps : List CType} {va : Bool} {fv : Raw.Val} {R RT : Raw.Regs}
      {stk STK : List Stk.Activation} :
      fty = .function r ps va → RR Z top MT (Agg.entryKinds sz 32 ps) R RT →
      SK sz Z (Agg.kindOf sz r) stk STK → SS MT (.call fty fv R stk) (.call fty fv RT STK)
  | ret {rk : Kind} {R RT : Raw.Regs} {stk STK : List Stk.Activation} :
      RR Z top MT (retKinds rk) R RT → SK sz Z rk stk STK → SS MT (.ret R stk) (.ret RT STK)

/-- The states with their memories. -/
def SR (s : Stk.State × Raw.Mem) (t : Stk.State × Raw.Mem) : Prop :=
  Fits top s.2 ∧ (∃ B, t.2 = mixB top s.2 B) ∧ SS sz Z top t.2 s.1 t.1

end States

/-! ## Buffers -/

variable {sz : CType → Nat} {Z top : Nat}

/-- The registers' relation reads the target memory only from `top` up. -/
theorem RR.high {MT MT' : Raw.Mem} {K : KMap} {R RT : Raw.Regs} (h : RR Z top MT K R RT)
    (hb : ∀ a, top ≤ a → MT'.bytes a = MT.bytes a) : RR Z top MT' K R RT := by
  refine ⟨h.1, fun l hl hg => ?_⟩
  have := h.2 l hl hg
  cases e : K.get l with
  | agg n =>
    rw [e] at this
    obtain ⟨bs, h1, h2, h3, h4⟩ := this
    refine ⟨bs, h1, h2, ?_, h4⟩
    rw [← h3]
    unfold Raw.Mem.read
    refine List.map_congr_left fun i _ => ?_
    exact hb _ (by omega)
  | word => rw [e] at this; exact this
  | any => rw [e] at this; exact this

/-- A write from `top` up stays a mix of the source memory. -/
theorem write_high {M : Raw.Mem} {B : Nat → UInt8} {a : Nat} (bs : List UInt8) (ha : top ≤ a) :
    (mixB top M B).write a bs = mixB top M ((mixB top M B).write a bs).bytes := by
  simp only [mixB, Raw.Mem.write]
  congr 1
  funext x
  by_cases hx : x < top
  · have : ¬(a ≤ x ∧ x < a + bs.length) := by omega
    simp [hx, this]
  · simp [hx]

/-! ## Updates -/

theorem KMap.le_set (K : KMap) (d : Nat) (k : Kind) : Kind.le k ((K.set d k).get d) = true := by
  rw [KMap.get_set]
  split
  · exact Kind.le_refl _
  · rename_i h
    rw [KMap.get_of_ge K (by omega)]
    exact Kind.le_any _

theorem KMap.get_set_ne (K : KMap) {d l : Nat} (k : Kind) (h : l ≠ d) :
    (K.set d k).get l = K.get l := by
  simp only [KMap.get_set, show ¬(l = d ∧ d < K.length) from fun h' => h h'.1, ↓reduceIte]

/-- Writing location `d` in the source and the target. -/
theorem RR.write {MT : Raw.Mem} {K K' : KMap} {R RT slots slots' : Raw.Regs} {d : Nat}
    {v v' : Raw.Val} (h : RR Z top MT K R RT) (hd : d ≠ Stk.gp)
    (hK : ∀ l, l ≠ d → K'.get l = K.get l)
    (hl : d < 32 → LR Z top MT d (K'.get d) v v') :
    RR Z top MT K' (Raw.write R slots d v).1 (Raw.write RT slots' d v').1 := by
  unfold Raw.write
  by_cases hd32 : d < 32
  · simp only [hd32, ↓reduceIte]
    refine ⟨by simp [Raw.Regs.set, Ne.symm hd, h.1], fun l hl hg => ?_⟩
    by_cases e : l = d
    · subst e
      simp only [Raw.Regs.set, ↓reduceIte]
      exact hl hd32
    · simp only [Raw.Regs.set, e, ↓reduceIte, hK l e]
      exact h.2 l hl hg
  · simp only [hd32, ↓reduceIte]
    refine ⟨h.1, fun l hl hg => ?_⟩
    rw [hK l (by omega)]
    exact h.2 l hl hg

/-- Writing location `d` keeps the slots' kinds. -/
theorem SLs.write {K K' : KMap} {R slots : Raw.Regs} {d : Nat} {v : Raw.Val}
    (h : SLs K slots) (hK : ∀ l, l ≠ d → K'.get l = K.get l) (hl : 32 ≤ d → SL (K'.get d) v) :
    SLs K' (Raw.write R slots d v).2 := by
  intro l hl32
  unfold Raw.write
  by_cases hd32 : d < 32
  · simp only [hd32, ↓reduceIte]
    rw [hK l (by omega)]
    exact h l hl32
  · simp only [hd32, ↓reduceIte, Raw.Regs.set]
    by_cases e : l = d
    · subst e
      simp only [↓reduceIte]
      exact hl (by omega)
    · have : l - 32 ≠ d - 32 := by omega
      simp only [this, ↓reduceIte, hK l e]
      exact h l hl32

/-- The slots are those of the source when the values agree. -/
theorem write_slots (R RT slots : Raw.Regs) (d : Nat) {v v' : Raw.Val}
    (h : 32 ≤ d → v' = v) : (Raw.write RT slots d v').2 = (Raw.write R slots d v).2 := by
  unfold Raw.write
  by_cases hd32 : d < 32
  · simp [hd32]
  · simp only [hd32, ↓reduceIte, h (by omega)]

/-- A struct value written to the buffer of `d`. -/
theorem RR.buf {M : Raw.Mem} {B : Nat → UInt8} {K K' : KMap} {R RT : Raw.Regs} {d n : Nat}
    {bs : List UInt8} (h : RR Z top (mixB top M B) K R RT) (hd : d < 32) (hg : d ≠ Stk.gp)
    (hbs : bs.length = n) (hK : ∀ l, l ≠ d → K'.get l = K.get l)
    (hkd : Kind.le (.agg n) (K'.get d) = true) (hfit : K'.all (Agg.Kind.fits Z) = true)
    (hn : n ≤ Z) :
    RR Z top ((mixB top M B).write (top + d * Z) bs) K' (R.set d (.agg bs)) RT := by
  refine ⟨h.1, fun l hl hgl => ?_⟩
  by_cases e : l = d
  · subst e
    simp only [Raw.Regs.set, ↓reduceIte]
    refine LR.mono (k := .agg n) ⟨bs, rfl, hbs, ?_, (h.2 l hl hgl).tgt⟩ hkd
    rw [← hbs]
    exact read_write_same _ _ _
  · simp only [Raw.Regs.set, e, ↓reduceIte, hK l e]
    have := h.2 l hl hgl
    cases ek : K.get l with
    | agg n' =>
      rw [ek] at this
      obtain ⟨cs, h1, h2, h3, h4⟩ := this
      refine ⟨cs, h1, h2, ?_, h4⟩
      have hn' : n' ≤ Z := by
        by_cases hlt : l < K'.length
        · have hm : K'[l] ∈ K' := List.getElem_mem hlt
          have := List.all_eq_true.1 hfit _ hm
          rw [← KMap.get_of_lt K' hlt, hK l e, ek] at this
          simpa [Agg.Kind.fits] using this
        · have e2 := hK l e
          rw [KMap.get_of_ge K' (l := l) (by omega), ek] at e2
          cases e2
      rw [read_buf_other _ bs (by omega) hn' e]
      exact h3
    | word => rw [ek] at this; exact this
    | any => rw [ek] at this; exact this

end safecc.Compiler.AggProof
