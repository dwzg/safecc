-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.FrameStep

/-!
# Pass 9, frames: running an expansion

What the proof assumes of the program and the platform (`Hyp`), the target
activation part of the way through the expansion of a source node (`TA`),
and the loads of slots into `t5` and `t6` an expansion starts with.
-/

namespace safecc.Compiler.FrameProof

open safecc.C (Ident CType Ctx)
open Sel (Op)
open Stk (Instr Graph Place)
open Cfg (Node)
open Frame
open AggProof (mixB Fits isAgg)
open StackProof (rbind_def rbind_ok rbind_of rpure_ok)

/-- What the proof assumes: words take at least a byte and fit a slot, the
frames fit the address space above the buffers, variables and functions
lie in the address space, and every function is one the proof covers. -/
structure Hyp (ctx : Ctx Stk.Graph) (r BE FB top : Nat) : Prop where
  word : 0 < Stk.wordBytes ctx
  room : Stk.wordBytes ctx ≤ r
  fb : FB + ctx.platform.frameRoom < 2 ^ Raw.xlen ctx
  buf : top + BE ≤ FB
  globals : ∀ x p, ctx.globals.lookup x = some p → p.addr < 2 ^ Raw.xlen ctx
  funs : ∀ f p, ctx.funPtrs.lookup f = some p → p.addr < 2 ^ Raw.xlen ctx
  good : ∀ e ∈ ctx.funcs, Good ctx r BE e.2

section Defs

variable (ctx : Ctx Stk.Graph) (r : Nat)

/-- The layout of a function. -/
abbrev lay (f : Stk.FunDef) : Lay := layOf (Stk.wordBytes ctx) r f

/-- The target activation `j` nodes into the expansion of source node
`a.pc`. -/
def TA (a : Stk.Activation) (j : Nat) : Stk.Activation :=
  ⟨trFun ctx r a.fd, 4 * a.pc + j, Raw.Regs.init⟩

end Defs

variable {ctx : Ctx Stk.Graph} {r BE FB top : Nat}

theorem TA_zero (a : Stk.Activation) : TA ctx r a 0 = tact ctx r a := rfl

theorem TA_next (a : Stk.Activation) (j : Nat) :
    { TA ctx r a j with pc := 4 * a.pc + j + 1 } = TA ctx r a (j + 1) := rfl

theorem TA_node (a : Stk.Activation) (j s : Nat) (sl : Raw.Regs) :
    { TA ctx r a j with pc := node s } = tact ctx r { a with pc := s, slots := sl } := rfl

theorem code_TA {a : Stk.Activation} {i : Instr} (h : a.fd.body.code[a.pc]? = some i) {j : Nat}
    (hj : j < (trInstr (lay ctx r a.fd) i).length) :
    (TA ctx r a j).fd.body.code[(TA ctx r a j).pc]? =
      some ((trInstr (lay ctx r a.fd) i)[j] (4 * a.pc + j + 1)) :=
  code_at _ h hj

theorem xlen_fctx : Raw.xlen (fctx ctx r) = Raw.xlen ctx := rfl
theorem wordBytes_fctx : Stk.wordBytes (fctx ctx r) = Stk.wordBytes ctx := rfl

theorem eval_fctx (env : Raw.Env) (R : Raw.Regs) (o : Op) :
    Raw.Op.eval (fctx ctx r) env R o = Raw.Op.eval ctx env R o := by
  cases o <;> rfl

/-! ## Addresses in the frame -/

theorem lay_size (f : Stk.FunDef) : (lay ctx r f).size = size ctx r f := rfl

/-- Slot `l` of a frame that starts at `b`, from `tp` at its end. -/
theorem slot_addr (b : Nat) (f : Stk.FunDef) (l : Nat) :
    ((b + size ctx r f : Nat) : Int) + (lay ctx r f).off l = ((b + (l - 32) * r : Nat) : Int) := by
  simp only [Lay.off, lay_size]
  have : (lay ctx r f).room = r := rfl
  rw [this]
  generalize (l - 32) * r = k
  omega

/-- A slot lies in its frame. -/
theorem slot_in {b l : Nat} {f : Stk.FunDef} (h32 : 32 ≤ l) (hl : l < 32 + nslots f.body) :
    b + (l - 32) * r + r ≤ b + size ctx r f := by
  have h1 := slot_end (r := r) hl h32
  have h2 := slots_le_frame (ctx := ctx) (r := r) (f := f)
  omega

/-! ## Registers -/

theorem reserved_tp : reserved Stk.tp = true := rfl
theorem reserved_gp : reserved Stk.gp = true := rfl
theorem reserved_t5 : reserved t5 = true := rfl
theorem reserved_t6 : reserved t6 = true := rfl

theorem ne_of_reserved {l x : Nat} (hl : reserved l = false) (hx : reserved x = true) : l ≠ x := by
  rintro rfl; rw [hl] at hx; cases hx

/-- A write of a scratch register. -/
theorem RG.scratch {R RT : Raw.Regs} (h : RG ctx top R RT) {x : Nat} (hx : reserved x = true)
    (hg : x ≠ Stk.gp) {v : Raw.Val} (hv : isAgg v = false) : RG ctx top R (RT.set x v) := by
  refine ⟨fun l hl hr => ?_, h.bnd, h.src, h.gp, ?_, isAgg_set h.tgt hv⟩
  · simp only [Raw.Regs.set, ne_of_reserved hr hx, ↓reduceIte]
    exact h.regs l hl hr
  · simp only [Raw.Regs.set, Ne.symm hg, ↓reduceIte]
    exact h.gpT

/-- A write of a register the program names. -/
theorem RG.set {R RT : Raw.Regs} (h : RG ctx top R RT) {d : Nat} (hd : reserved d = false)
    {v v' : Raw.Val} (hb : Bnd ctx v) (hs : isAgg v = false) (hl : LX v v')
    (hv : isAgg v' = false) : RG ctx top (R.set d v) (RT.set d v') := by
  have hg : Stk.gp ≠ d := Ne.symm (ne_of_reserved hd reserved_gp)
  refine ⟨fun l hl' hr => ?_, fun l => ?_, fun l hl' => ?_, ?_, ?_, isAgg_set h.tgt hv⟩
  · simp only [Raw.Regs.set]
    split
    · exact hl
    · exact h.regs l hl' hr
  · simp only [Raw.Regs.set]
    split
    · exact hb
    · exact h.bnd l
  · simp only [Raw.Regs.set]
    split
    · exact hs
    · exact h.src l hl'
  · simp only [Raw.Regs.set, hg, ↓reduceIte]; exact h.gp
  · simp only [Raw.Regs.set, hg, ↓reduceIte]; exact h.gpT

theorem RG.noAgg {R RT : Raw.Regs} (h : RG ctx top R RT) : Stk.noAgg RT = true := noAgg_of h.tgt

theorem RG.tp_ne {d : Nat} (hd : reserved d = false) : Stk.tp ≠ d :=
  Ne.symm (ne_of_reserved hd reserved_tp)

/-- The registers and slots the source reads are bounded. -/
theorem bounded_view (H : Hyp ctx r BE FB top) {R RT : Raw.Regs} (h : RG ctx top R RT)
    {a : Stk.Activation} {MT : Raw.Mem} {b : Nat} (hfs : FS ctx r MT b a) :
    Bounded ctx (Raw.view R a.slots) := by
  refine ⟨by unfold Raw.xlen; have := H.word; unfold Stk.wordBytes at this; omega,
    fun l n e => ?_, H.globals, H.funs⟩
  unfold Raw.view at e
  split at e
  · exact h.bnd l n e
  · exact hfs.bnd _ n e

/-! ## Loads of slots -/

/-- The word a slot holds is the word its bytes encode. -/
theorem load_slot (H : Hyp ctx r BE FB top) {MT : Raw.Mem} {b : Nat} {a : Stk.Activation}
    (hfs : FS ctx r MT b a) {l : Nat} (h32 : 32 ≤ l) (hl : l < 32 + nslots a.fd.body) :
    LX (a.slots (l - 32))
      (.int (safecc.C.Mem.leValue (MT.read (b + (l - 32) * r) (Stk.wordBytes ctx)))) := by
  intro hw
  cases e : a.slots (l - 32) with
  | int n =>
    have hsv := hfs.slots l h32 hl
    rw [e] at hsv
    rw [← read_take _ _ H.room, leValue_of_SV hsv (hfs.bnd _ n e)]
  | agg _ => rw [e] at hw; cases hw
  | undef => rw [e] at hw; cases hw

/-- A load of slot `l` into a scratch register. -/
theorem step_ldf_slot (H : Hyp ctx r BE FB top) {a : Stk.Activation} {RT : Raw.Regs}
    {STK : List Stk.Activation} {MT : Raw.Mem} {b j x l nx : Nat}
    (hc : (TA ctx r a j).fd.body.code[(TA ctx r a j).pc]? =
      some (.ldf x ((lay ctx r a.fd).off l) nx))
    (hx : x < 32) (hT : RT Stk.tp = .int (b + size ctx r a.fd))
    (hB : b + size ctx r a.fd < 2 ^ Raw.xlen ctx) (hfs : FS ctx r MT b a) (h32 : 32 ≤ l)
    (hl : l < 32 + nslots a.fd.body) :
    ∃ n, Stk.step (fctx ctx r) (.run (TA ctx r a j) RT STK) MT =
      .ok (.run { TA ctx r a j with pc := nx } (RT.set x (.int n)) STK, MT) ∧
      LX (a.slots (l - 32)) (.int n) := by
  have hin := slot_in (ctx := ctx) (r := r) (b := b) h32 hl
  have hr := H.room
  refine ⟨_, step_ldf (c := fctx ctx r) hc hx hT hB (slot_addr b a.fd l) (by
    show _ < 2 ^ Raw.xlen ctx; omega), load_slot H hfs h32 hl⟩

/-! ## The slots an operation reads -/

section Slots

variable {o : Op} {l : Nat}

theorem slot1_ge (h : slot1 o = some l) : 32 ≤ l := by
  have := List.find?_some h
  simpa using this

theorem slot1_mem (h : slot1 o = some l) : l ∈ Allocate.Op.uses o := List.mem_of_find?_eq_some h

theorem slot2_ge (h : slot2 o = some l) : 32 ≤ l ∧ some l ≠ slot1 o := by
  have := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
  exact this

theorem slot2_mem (h : slot2 o = some l) : l ∈ Allocate.Op.uses o := List.mem_of_find?_eq_some h

theorem slot1_none (h : slot1 o = none) (hl : l ∈ Allocate.Op.uses o) : l < 32 := by
  have := List.find?_eq_none.1 h l hl
  simp only [decide_eq_true_eq] at this
  omega

theorem slot2_none (h : slot1 o = none) : slot2 o = none := by
  unfold slot2
  refine List.find?_eq_none.2 fun x hx => ?_
  have := slot1_none h hx
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  omega

theorem ren_low (hl : l < 32) : ren o l = l := by
  unfold ren
  have h1 : ¬ some l = slot1 o := fun e => by have := slot1_ge e.symm; omega
  have h2 : ¬ some l = slot2 o := fun e => by have := (slot2_ge e.symm).1; omega
  simp only [h1, h2, ↓reduceIte]

theorem ren_slot1 (h : slot1 o = some l) : ren o l = t5 := by
  unfold ren; simp only [h, ↓reduceIte]

theorem ren_slot2 (h : slot2 o = some l) : ren o l = t6 := by
  unfold ren
  have := (slot2_ge h).2
  simp only [this, h, ↓reduceIte]

/-- An operation other than a call reads at most two locations. -/
theorem uses_length (ho : NotCall o) : (Allocate.Op.uses o).length ≤ 2 := by
  cases o with
  | call => exact absurd ho id
  | _ => simp [Allocate.Op.uses]

/-- Every slot an operation other than a call reads is its first or its
second. -/
theorem uses_slots (ho : NotCall o) (hl : l ∈ Allocate.Op.uses o) (h32 : 32 ≤ l) :
    slot1 o = some l ∨ slot2 o = some l := by
  have hlen := uses_length ho
  unfold slot2
  unfold slot1 at *
  generalize Allocate.Op.uses o = us at *
  match us, hlen, hl with
  | [x], _, hl =>
    simp only [List.mem_singleton] at hl; subst hl
    left; simp [List.find?, h32]
  | [x, y], _, hl =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    by_cases hx : 32 ≤ x
    · rcases hl with rfl | rfl
      · left; simp [List.find?, hx]
      · by_cases e : l = x
        · subst e; left; simp [List.find?, hx]
        · right
          have hne : (some l != some x) = true := by simp [e]
          simp [List.find?, hx, h32, hne]
    · rcases hl with rfl | rfl
      · exact absurd h32 hx
      · left; simp [List.find?, hx, h32]

end Slots

/-! ## The expansion of an operation -/

theorem trInstr_op (L : Lay) {o : Op} (ho : NotCall o) (hmv : ∀ d x, o ≠ .mv d x) (s : Nat) :
    trInstr L (.op o s) = trOp L o s := by
  cases o with
  | mv d x => exact absurd rfl (hmv d x)
  | call => exact absurd ho id
  | _ => rfl

theorem trOp_loads (L : Lay) (o : Op) (s : Nat) : ∃ tl, trOp L o s = loads L o ++ tl := by
  unfold trOp
  split
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem code_TA' {a : Stk.Activation} {i : Instr} (h : a.fd.body.code[a.pc]? = some i) {j : Nat}
    {f : Node → Instr} (hj : (trInstr (lay ctx r a.fd) i)[j]? = some f) :
    (TA ctx r a j).fd.body.code[(TA ctx r a j).pc]? = some (f (4 * a.pc + j + 1)) := by
  obtain ⟨hj', e⟩ := List.getElem?_eq_some_iff.1 hj
  rw [code_TA h hj', e]

theorem code_loads {a : Stk.Activation} {o : Op} {s : Nat}
    (h : a.fd.body.code[a.pc]? = some (.op o s)) (ho : NotCall o) (hmv : ∀ d x, o ≠ .mv d x)
    {j : Nat} {f : Node → Instr} (hj : (loads (lay ctx r a.fd) o)[j]? = some f) :
    (TA ctx r a j).fd.body.code[(TA ctx r a j).pc]? = some (f (4 * a.pc + j + 1)) := by
  refine code_TA' h ?_
  rw [trInstr_op _ ho hmv]
  obtain ⟨tl, e⟩ := trOp_loads (lay ctx r a.fd) o s
  rw [e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1]
  exact hj

theorem locs_op {o : Op} {s l : Nat} (hl : l ∈ Allocate.Op.uses o) : l ∈ Instr.locs (.op o s) := by
  simp only [Instr.locs, List.mem_append]
  exact .inl hl

/-- The facts about an instruction the check gives. -/
theorem Good.instr {f : Stk.FunDef} (hg : Good ctx r BE f) {n : Nat} {i : Instr}
    (h : f.body.code[n]? = some i) :
    instrOk i = true ∧ ∀ l ∈ Instr.locs i, reserved l = false := by
  have hok := hg.ok
  unfold funOk at hok
  simp only [Bool.and_eq_true, Array.all_eq_true'] at hok
  have := hok.2 i (Array.mem_of_getElem? h)
  simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
  exact this

/-- The loads that start the expansion of an operation: each slot the
operation reads is in `t5` or `t6`. -/
theorem exec_loads (H : Hyp ctx r BE FB top) {a : Stk.Activation} {o : Op} {s : Nat}
    (hc : a.fd.body.code[a.pc]? = some (.op o s)) (hg : Good ctx r BE a.fd)
    (ho : NotCall o) (hmv : ∀ d x, o ≠ .mv d x)
    {R RT : Raw.Regs} {STK : List Stk.Activation} {MT : Raw.Mem} {b : Nat}
    (hRG : RG ctx top R RT) (hT : RT Stk.tp = .int (b + size ctx r a.fd))
    (hB : b + size ctx r a.fd < 2 ^ Raw.xlen ctx) (hfs : FS ctx r MT b a) :
    ∃ RT', (Stk.strictLts (fctx ctx r)).run (loads (lay ctx r a.fd) o).length
        (.run (TA ctx r a 0) RT STK, MT) =
        .ok (.run (TA ctx r a (loads (lay ctx r a.fd) o).length) RT' STK, MT) ∧
      RG ctx top R RT' ∧ RT' Stk.tp = RT Stk.tp ∧
      ∀ l ∈ Allocate.Op.uses o, LX (Raw.view R a.slots l) (RT' (ren o l)) := by
  have hres := (hg.instr hc).2
  have low : ∀ RT' : Raw.Regs, RG ctx top R RT' → ∀ l ∈ Allocate.Op.uses o, l < 32 →
      LX (Raw.view R a.slots l) (RT' (ren o l)) := by
    intro RT' h l hl h32
    rw [ren_low h32]
    simp only [Raw.view, h32, ↓reduceIte]
    exact h.regs l h32 (hres l (locs_op hl))
  have hns : ∀ {l}, l ∈ Allocate.Op.uses o → 32 ≤ l → l < 32 + nslots a.fd.body :=
    fun hl h32 => lt_nslots hc (locs_op hl) h32
  cases h1 : slot1 o with
  | none =>
    have hL : loads (lay ctx r a.fd) o = [] := by simp [loads, h1, slot2_none h1]
    rw [hL]
    exact ⟨RT, rfl, hRG, rfl, fun l hl => low RT hRG l hl (slot1_none h1 hl)⟩
  | some l1 =>
    have g1 := slot1_ge h1
    have m1 := slot1_mem h1
    have hc1 := code_loads (ctx := ctx) (r := r) hc ho hmv (j := 0)
      (f := fun nx => .ldf t5 ((lay ctx r a.fd).off l1) nx) (by simp [loads, h1])
    obtain ⟨n1, e1, x1⟩ := step_ldf_slot (STK := STK) H hc1 (by decide) hT hB hfs g1 (hns m1 g1)
    have hRG1 := hRG.scratch reserved_t5 (by decide) (v := .int n1) rfl
    have hT1 : (RT.set t5 (.int n1)) Stk.tp = RT Stk.tp := rfl
    cases h2 : slot2 o with
    | none =>
      have hL : loads (lay ctx r a.fd) o = [fun nx => .ldf t5 ((lay ctx r a.fd).off l1) nx] := by
        simp [loads, h1, h2]
      rw [hL]
      refine ⟨_, strict_cons e1 hRG1.noAgg rfl, hRG1, hT1, fun l hl => ?_⟩
      rcases Nat.lt_or_ge l 32 with h32 | h32
      · exact low _ hRG1 l hl h32
      · simp only [Raw.view, Nat.not_lt.2 h32, ↓reduceIte]
        rcases uses_slots ho hl h32 with e | e
        · rw [h1] at e; cases e
          rw [ren_slot1 h1]
          exact x1
        · rw [h2] at e; cases e
    | some l2 =>
      have g2 := (slot2_ge h2).1
      have m2 := slot2_mem h2
      have hL : loads (lay ctx r a.fd) o = [fun nx => .ldf t5 ((lay ctx r a.fd).off l1) nx,
          fun nx => .ldf t6 ((lay ctx r a.fd).off l2) nx] := by
        simp [loads, h1, h2]
      have hc2 := code_loads (ctx := ctx) (r := r) hc ho hmv (j := 1)
        (f := fun nx => .ldf t6 ((lay ctx r a.fd).off l2) nx) (by rw [hL]; rfl)
      obtain ⟨n2, e2, x2⟩ := step_ldf_slot (STK := STK) H hc2 (by decide)
        (hT1.trans hT) hB hfs g2 (hns m2 g2)
      have hRG2 := hRG1.scratch reserved_t6 (by decide) (v := .int n2) rfl
      rw [hL]
      refine ⟨_, strict_cons e1 hRG1.noAgg (strict_cons e2 hRG2.noAgg rfl), hRG2, rfl,
        fun l hl => ?_⟩
      rcases Nat.lt_or_ge l 32 with h32 | h32
      · exact low _ hRG2 l hl h32
      · simp only [Raw.view, Nat.not_lt.2 h32, ↓reduceIte]
        rcases uses_slots ho hl h32 with e | e
        · rw [h1] at e; cases e
          rw [ren_slot1 h1]
          exact x1
        · rw [h2] at e; cases e
          rw [ren_slot2 h2]
          exact x2

end safecc.Compiler.FrameProof
