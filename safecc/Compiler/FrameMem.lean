-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.FrameRel

/-!
# Pass 9, frames: memory and words

Reading and writing the frames: a slot's word is read back as it was
written (`SV`), a write to one slot keeps the others and the frames below
(`FS.write_slot`, `SK.agree`), and the frames lie in the target's bytes
from `FB` up, which the source never reaches.
-/

namespace safecc.Compiler.FrameProof

open safecc.C (Ident CType Ctx)
open Sel (Op)
open Stk (Instr Graph Place)
open Frame
open AggProof (mixB Fits isAgg read_write_same read_write_apart)

/-! ## Bytes -/

theorem read_length (M : Raw.Mem) (a n : Nat) : (M.read a n).length = n := by
  simp [Raw.Mem.read]

theorem read_take (M : Raw.Mem) (a : Nat) {m n : Nat} (h : m ≤ n) :
    (M.read a n).take m = M.read a m := by
  unfold Raw.Mem.read
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

/-- The bytes written, then those that were there. -/
theorem read_write_prefix (M : Raw.Mem) (a : Nat) (bs : List UInt8) {n : Nat}
    (h : bs.length ≤ n) : ((M.write a bs).read a n).take bs.length = bs := by
  rw [read_take _ _ h, read_write_same]

/-- Two memories that agree below `x`. -/
def Agree (x : Nat) (M M' : Raw.Mem) : Prop := ∀ y, y < x → M'.bytes y = M.bytes y

theorem Agree.read {x : Nat} {M M' : Raw.Mem} (h : Agree x M M') {a n : Nat} (ha : a + n ≤ x) :
    M'.read a n = M.read a n := by
  unfold Raw.Mem.read
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.1 hi
  exact h _ (by omega)

theorem Agree.mono {x y : Nat} {M M' : Raw.Mem} (h : Agree x M M') (hy : y ≤ x) : Agree y M M' :=
  fun z hz => h z (by omega)

theorem agree_write {x a : Nat} (M : Raw.Mem) (bs : List UInt8) (h : x ≤ a) :
    Agree x M (M.write a bs) := by
  intro y hy
  simp only [Raw.Mem.write, show ¬(a ≤ y ∧ y < a + bs.length) by omega, ↓reduceIte]

/-- A write from `FB` up keeps the target a mix of the source memory. -/
theorem mix_write {FB a : Nat} {M : Raw.Mem} {F : Nat → UInt8} (bs : List UInt8) (ha : FB ≤ a) :
    ∃ F', (mixB FB M F).write a bs = mixB FB M F' :=
  ⟨_, AggProof.write_high bs ha⟩

/-! ## Words -/

section Words

variable {ctx : Ctx Stk.Graph}

theorem xlen_eq : Raw.xlen ctx = 8 * Stk.wordBytes ctx := rfl

theorem two_pow_xlen : 2 ^ Raw.xlen ctx = 256 ^ Stk.wordBytes ctx := by
  rw [xlen_eq, Nat.pow_mul]

/-- A word stored in a slot reads back. -/
theorem leValue_of_SV {n : Nat} {bs : List UInt8} (h : SV ctx (.int n) bs)
    (hn : n < 2 ^ Raw.xlen ctx) :
    safecc.C.Mem.leValue (bs.take (Stk.wordBytes ctx)) = n := by
  have h' : bs.take (Stk.wordBytes ctx) = _ := h
  rw [h', safecc.C.Mem.leValue_leBytes, ← two_pow_xlen, Nat.mod_eq_of_lt hn]

/-- The bytes of a slot that holds a word. -/
theorem SV_word (M : Raw.Mem) (a r n : Nat) (hr : Stk.wordBytes ctx ≤ r) :
    SV ctx (.int n) ((M.write a (safecc.C.Mem.leBytes (Stk.wordBytes ctx) n)).read a r) := by
  show List.take _ _ = _
  have := read_write_prefix M a (safecc.C.Mem.leBytes (Stk.wordBytes ctx) n)
    (n := r) (by rw [safecc.C.Mem.leBytes_length]; exact hr)
  rwa [safecc.C.Mem.leBytes_length] at this

/-- The bytes of a slot that holds a struct value. -/
theorem SV_agg (M : Raw.Mem) (a r : Nat) (cs : List UInt8) (hr : cs.length ≤ r) :
    SV ctx (.agg cs) ((M.write a cs).read a r) :=
  ⟨by rw [read_length]; exact hr, read_write_prefix M a cs hr⟩

/-- A slot's value depends only on its bytes. -/
theorem SV_undef (bs : List UInt8) : SV ctx .undef bs := trivial

end Words

/-! ## Frames -/

section Frames

variable {ctx : Ctx Stk.Graph} {r BE FB : Nat}

/-- The bytes of the slots of a frame from `b`. -/
theorem slot_end {g : Graph} {l : Nat} (hl : l < 32 + nslots g) (h32 : 32 ≤ l) :
    (l - 32) * r + r ≤ nslots g * r := by
  have : (l - 32) + 1 ≤ nslots g := by omega
  have := Nat.mul_le_mul_right r this
  rw [Nat.add_mul, Nat.one_mul] at this
  exact this

theorem slots_le_frame {f : Stk.FunDef} : nslots f.body * r ≤ size ctx r f := by
  have := slots_le_size (Stk.wordBytes ctx) r f.body
  unfold size; omega

/-- The slots of an activation depend only on its frame's bytes. -/
theorem FS.agree {MT MT' : Raw.Mem} {b : Nat} {a : Stk.Activation} (h : FS ctx r MT b a)
    (hm : ∀ x, b ≤ x → x < b + nslots a.fd.body * r → MT'.bytes x = MT.bytes x) :
    FS ctx r MT' b a := by
  refine ⟨fun l h32 hl => ?_, h.bnd⟩
  have := h.slots l h32 hl
  have he := slot_end (r := r) hl h32
  have hrd : MT'.read (b + (l - 32) * r) r = MT.read (b + (l - 32) * r) r := by
    unfold Raw.Mem.read
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.1 hi
    exact hm _ (by omega) (by omega)
  rw [hrd]
  exact this

/-- The frames of suspended activations lie between `FB` and `b`. -/
theorem SK.agree {MT MT' : Raw.Mem} {b : Nat} {stk STK : List Stk.Activation}
    (h : SK ctx r BE FB MT b stk STK)
    (hm : ∀ y, FB ≤ y → y < b → MT'.bytes y = MT.bytes y) : SK ctx r BE FB MT' b stk STK := by
  induction h with
  | nil => exact .nil
  | @cons a b stk STK hg hfs hsk ih =>
    have hb : FB ≤ b := by
      clear ih hm hfs hg
      induction hsk with
      | nil => exact Nat.le_refl _
      | cons _ _ _ ih => omega
    refine .cons hg (hfs.agree fun x h1 hx => hm x (by omega) ?_)
      (ih fun y h1 h2 => hm y h1 (by omega))
    have := slots_le_frame (ctx := ctx) (r := r) (f := a.fd)
    omega

theorem SK.le {MT : Raw.Mem} {b : Nat} {stk STK : List Stk.Activation}
    (h : SK ctx r BE FB MT b stk STK) : FB ≤ b := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons _ _ _ ih => omega

/-- A write to slot `l` of a frame keeps the other slots. -/
theorem FS.write_slot {MT : Raw.Mem} {b : Nat} {a : Stk.Activation} (h : FS ctx r MT b a)
    {l : Nat} (h32 : 32 ≤ l) (hl : l < 32 + nslots a.fd.body) {bs : List UInt8}
    (hbs : bs.length ≤ r) {v : Raw.Val} (hv : SV ctx v ((MT.write (b + (l - 32) * r) bs).read
      (b + (l - 32) * r) r)) (hb : Bnd ctx v) :
    FS ctx r (MT.write (b + (l - 32) * r) bs) b
      { a with slots := a.slots.set (l - 32) v } := by
  refine ⟨fun l' h32' hl' => ?_, fun i => ?_⟩
  · dsimp only at hl' ⊢
    by_cases e : l' = l
    · subst e
      simp only [Raw.Regs.set, ↓reduceIte]
      exact hv
    · have hne : l' - 32 ≠ l - 32 := by omega
      simp only [Raw.Regs.set, hne, ↓reduceIte]
      have := h.slots l' h32' hl'
      rw [read_write_apart _ _ ?_]
      · exact this
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · right
        have : (l' - 32 + 1) * r ≤ (l - 32) * r := Nat.mul_le_mul_right r (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      · left
        have : (l - 32 + 1) * r ≤ (l' - 32) * r := Nat.mul_le_mul_right r (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
  · dsimp only
    simp only [Raw.Regs.set]
    split
    · exact hb
    · exact h.bnd i

end Frames

end safecc.Compiler.FrameProof
