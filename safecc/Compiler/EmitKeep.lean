-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.EmitNode

/-!
# Pass 10, emit: keeping the relation

What the machine changes in a node, and what keeps the relation: the
pass's own registers (`RG.set_t4`, `RG.set_ra`), the program's registers
set to the bits of the source's values (`RG.set`), memory below the
return addresses written as the source writes it (`MR.write`); and the
step to a successor whose frame stays open (`rel_next`).
-/

namespace safecc.Compiler.EmitProof

open safecc.C (Ctx Slot)
open Rv (Instr Reg State Config)
open Emit (reg owned Linked)
open Stk (Graph Activation)

/-! ## Registers -/

theorem reg_val {l : Nat} (h : l < 32) : (reg l : Nat) = l := by
  simp [reg, Nat.mod_eq_of_lt h]

theorem reg_ne {l l' : Nat} (h : l < 32) (h' : l' < 32) (hne : l ≠ l') : reg l ≠ reg l' := by
  intro e
  have := congrArg Fin.val e
  rw [reg_val h, reg_val h'] at this
  exact hne this

theorem reg_ne_zero {l : Nat} (h : l < 32) (ho : owned l = false) : reg l ≠ 0 := by
  intro e
  have := congrArg Fin.val e
  rw [reg_val h] at this
  subst this
  simp [owned] at ho

theorem reg_ne_t4 {l : Nat} (h : l < 32) (ho : owned l = false) : reg l ≠ Emit.t4 := by
  intro e
  have := congrArg Fin.val e
  rw [reg_val h] at this
  have h29 : l = 29 := by rw [this]; rfl
  subst h29
  simp [owned] at ho

theorem reg_ne_ra {l : Nat} (h : l < 32) (ho : owned l = false) : reg l ≠ Emit.ra := by
  intro e
  have := congrArg Fin.val e
  rw [reg_val h] at this
  have h1 : l = 1 := by rw [this]; rfl
  subst h1
  simp [owned] at ho

theorem t4_ne_ra : Emit.t4 ≠ Emit.ra := by decide

theorem bits_lt (X : Nat) (v : Raw.Val) : v.bits X < 2 ^ X := by
  cases v <;> simp [Raw.Val.bits, Nat.mod_lt, Nat.two_pow_pos]

section Keep

variable {t : safecc.Target} {ctx : Ctx Graph} {c : Linked} {V : Nat → Bool} {B FB top : Nat}

theorem RG.set_t4 {R : Raw.Regs} {s : State} (h : RG t ctx top R s) (v : Nat) :
    RG t ctx top R (s.set Emit.t4 v) :=
  ⟨fun l hl ho => by rw [St.get_set_ne (reg_ne_t4 hl ho)]; exact h.regs l hl ho, h.bnd, h.gp, h.sp⟩

theorem RG.set_ra {R : Raw.Regs} {s : State} (h : RG t ctx top R s) (v : Nat) :
    RG t ctx top R (s.set Emit.ra v) :=
  ⟨fun l hl ho => by rw [St.get_set_ne (reg_ne_ra hl ho)]; exact h.regs l hl ho, h.bnd, h.gp, h.sp⟩

/-- A word below `2 ^ XLEN`, or no word. -/
def Bnd (X : Nat) (v : Raw.Val) : Prop := ∀ n, v = .int n → n < 2 ^ X

theorem RG.set {R : Raw.Regs} {s : State} (h : RG t ctx top R s) {d : Nat} (hd : d < 32)
    (ho : owned d = false) (hg : d ≠ Stk.gp) {v : Raw.Val} (hb : Bnd t.xlen v)
    (hs : d = Stk.sp → ∀ n, v = .int n → max 4096 ctx.platform.floor ≤ n) :
    RG t ctx top (R.set d v) (s.set (reg d) (v.bits t.xlen)) := by
  refine ⟨fun l hl hol => ?_, fun l n e => ?_, ?_, fun p e => ?_⟩
  · by_cases hld : l = d
    · subst hld
      rw [St.get_set_same (reg_ne_zero hd ho)]
      simp [Raw.Regs.set]
    · rw [St.get_set_ne (reg_ne hl hd hld), h.regs l hl hol]
      simp [Raw.Regs.set, hld]
  · simp only [Raw.Regs.set] at e
    split at e
    · exact hb n e
    · exact h.bnd l n e
  · simp only [Raw.Regs.set, show Stk.gp ≠ d from fun e => hg e.symm, ↓reduceIte]
    exact h.gp
  · simp only [Raw.Regs.set] at e
    split at e
    · rename_i hd'
      exact hs hd'.symm p e
    · exact h.sp p e

theorem RG.with_pc {R : Raw.Regs} {s : State} (h : RG t ctx top R s) (p : Nat) :
    RG t ctx top R { s with pc := p } := ⟨h.regs, h.bnd, h.gp, h.sp⟩

theorem RG.bits_lt {R : Raw.Regs} {s : State} (h : RG t ctx top R s) {l : Nat} (hl : l < 32)
    (ho : owned l = false) : s.get (reg l) < 2 ^ t.xlen := by
  rw [h.regs l hl ho]
  exact EmitProof.bits_lt _ _

theorem RG.word {R : Raw.Regs} {s : State} (h : RG t ctx top R s) {l n : Nat} (hl : l < 32)
    (ho : owned l = false) (hv : R l = .int n) : s.get (reg l) = n := by
  rw [h.regs l hl ho, hv]
  exact Nat.mod_eq_of_lt (h.bnd l n hv)

/-! ## Memory -/

theorem MR.set {M : Raw.Mem} {s : State} (h : MR ctx FB M s) (r : Reg) (v : Nat) :
    MR ctx FB M (s.set r v) := by
  intro y hy; rw [St.set_mem]; exact h y hy

theorem MR.write {M : Raw.Mem} {s : State} (h : MR ctx FB M s) (a : Nat) (bs : List UInt8) :
    MR ctx FB (M.write a bs) (s.write a bs) := by
  intro y hy
  simp only [State.write, Raw.Mem.write]
  split
  · rfl
  · exact h y hy

theorem MR.read {M : Raw.Mem} {s : State} (h : MR ctx FB M s) {a n : Nat}
    (ha : a + n ≤ FB + room ctx) : s.read a n = M.read a n := by
  unfold State.read Raw.Mem.read
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.1 hi
  exact h _ (by omega)

theorem RaAt.set {s : State} {e r : Nat} (h : RaAt t ctx s e r) (x : Reg) (v : Nat) :
    RaAt t ctx (s.set x v) e r := by
  unfold RaAt State.read at h ⊢
  rw [St.set_mem]; exact h

theorem SK.set {s : State} {e r q : Nat} {stk : List Activation}
    (h : SK t ctx c B FB s e r q stk) (x : Reg) (v : Nat) : SK t ctx c B FB (s.set x v) e r q stk :=
  h.mem fun y _ _ => by rw [St.set_mem]

/-! ## The scratch register -/

/-- The relation does not see `t4`, which a jump may change
(`run_jump`). -/
theorem Rel.set_t4 {S0 : List Slot} {st : Stk.State} {M : Raw.Mem} {s : State}
    (h : Rel t ctx c B FB top S0 (st, M) s) (x : Nat) :
    Rel t ctx c B FB top S0 (st, M) (s.set Emit.t4 x) := by
  obtain ⟨hmi, hmr, hev, hss⟩ := h
  refine ⟨hmi, hmr.set _ _, by rw [St.set_events]; exact hev, ?_⟩
  have hra : (s.set Emit.t4 x).get Emit.ra = s.get Emit.ra := St.get_set_ne (Ne.symm t4_ne_ra)
  cases hss with
  | run hk hg hp hpc hfr hrg hspc hcl hop =>
    exact .run (hk.set _ _) hg hp hpc hfr (hrg.set_t4 x) (by rw [St.set_pc]; exact hspc)
      (fun h => ⟨(hcl h).1, by rw [hra]; exact (hcl h).2⟩) (fun h => ⟨(hop h).1, (hop h).2.set _ _⟩)
  | call hk hfr hrg htp hca =>
    refine .call (hk.set _ _) hfr (hrg.set_t4 x) htp ?_
    rcases hca with ⟨h1, h2, h3, h4⟩ | ⟨y, h1, h2, h3, h4, h5, h6⟩ | ⟨h2, h3⟩
    · exact Or.inl ⟨h1, h2, by rw [St.set_pc]; exact h3, by rw [hra]; exact h4⟩
    · exact Or.inr (Or.inl ⟨y, h1, h2, h3, by rw [St.set_pc]; exact h4, by rw [St.set_pc]; exact h5,
        by rw [St.set_pc]; exact h6⟩)
    · exact Or.inr (Or.inr ⟨by rw [St.set_pc]; exact h2, by rw [St.set_pc]; exact h3⟩)
  | ret hk hfr hrg htp hpc =>
    exact .ret (hk.set _ _) hfr (hrg.set_t4 x) htp (by rw [St.set_pc]; exact hpc)
  | halt hrg hpc => exact .halt (hrg.set_t4 x) (by rw [St.set_pc]; exact hpc)

/-! ## Going on to an open node -/

/-- The relation at a successor whose frame stays open, as at the node
before it: the machine at the successor, its registers, memory and
events related to the source's, `tp` unchanged, and the memory from the
return addresses up to the current one's unchanged. -/
theorem rel_next {S0 : List Slot} {a : Activation} {R : Raw.Regs} {stk : List Activation}
    {M : Raw.Mem} {s : State} {e r q bf : Nat}
    (hk : SK t ctx c B FB s e r q stk) (hg : Good t ctx B a.fd) (hp : Placed t ctx c a.fd bf)
    (hfr : M.frames = q + ctx.platform.frame a.fd.name) (htp : R Stk.tp = .int (e + fsz a.fd))
    (hra : RaAt t ctx s (e + fsz a.fd) r)
    {s' : State} {R' sl : Raw.Regs} {M' : Raw.Mem} {nx : Nat} (hnx : nx < a.fd.body.code.size)
    (hcl : closed a.fd nx = false) (hmi : MI ctx top S0 M') (hmr : MR ctx FB M' s')
    (hev : s'.events = safecc.C.Interp.deviceEvents ctx.platform M'.events) (hrg : RG t ctx top R' s')
    (htp' : R' Stk.tp = R Stk.tp) (hfr' : M'.frames = M.frames)
    (hpc : s'.pc = nodeAddr t ctx c a.fd bf nx)
    (hmem : ∀ y, FB + room ctx ≤ y → y < e + fsz a.fd + room ctx → s'.mem y = s.mem y) :
    Rel t ctx c B FB top S0 (.run { a with pc := nx, slots := sl } R' stk, M') s' := by
  refine ⟨hmi, hmr, hev, .run (hk.mem fun y h1 h2 => hmem y h1 (by omega)) hg hp hnx
    (by rw [hfr', hfr]) hrg hpc (fun h => by simp [hcl] at h) (fun _ => ⟨by rw [htp', htp], ?_⟩)⟩
  show RaAt t ctx s' (e + fsz a.fd) r
  have hb := hk.bounds.1
  have hw := hg.wb_le.1
  unfold RaAt State.read at hra ⊢
  rw [← hra]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.1 hi
  exact hmem _ (by omega) (by omega)

end Keep

end safecc.Compiler.EmitProof
