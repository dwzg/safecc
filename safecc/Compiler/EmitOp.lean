-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.EmitKeep
import safecc.Compiler.FrameOp

/-!
# Pass 10, emit: operations on registers

A node whose operation writes a register from registers or constants
(`li`, `mv`, `alu`, `alui`, `ext`, `la`, `lfun`, `toInt`, `toPtr`) runs
its expansion and its jump, and the relation holds at the successor
(`sim_reg`, then one lemma per operation).
-/

namespace safecc.Compiler.EmitProof

open safecc.C (Ctx Slot)
open Rv (Instr Reg State Config)
open Emit (reg owned Linked fixed jmp)
open Stk (Graph Activation)
open Sel (Op AluOp)
open StackProof (rbind_ok rpure_ok)

/-- What the proof of pass 10 assumes of the target, the context and the
linked code. -/
structure Hyp (t : safecc.Target) (ctx : Ctx Graph) (c : Linked) : Prop where
  valid : Valid t c
  xlen : Raw.xlen ctx = t.xlen
  x32 : 32 ≤ t.xlen
  wbx : 8 * wb t = t.xlen
  dm : ctx.dm = t.dataModel
  globals : ∀ x p, ctx.globals.lookup x = some p → p.addr < 2 ^ t.xlen
  funs : ∀ f p, ctx.funPtrs.lookup f = some p → p.addr < 2 ^ t.xlen
  tramps : ∀ y, y < c.TB → c.rom y = true → ∃ fp ∈ ctx.funPtrs, fp.2.addr ≤ y ∧ y < fp.2.addr + 8

/-! ## The check, node by node -/

theorem instrOk_regs {X : Nat} {dm : safecc.C.DataModel} {B : Nat} {S : Int} {en : Bool}
    {i : Stk.Instr} (h : Emit.instrOk X dm B S en i = true) {l : Nat} (hl : l ∈ Emit.regs i) :
    l < 32 ∧ owned l = false := by
  unfold Emit.instrOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have := h.1.1 l hl
  simp only [decide_eq_true_eq, Bool.not_eq_true'] at this
  exact this

/-- Only `alloc` and the releases write `sp`. -/
theorem instrOk_keepsSp {X : Nat} {dm : safecc.C.DataModel} {B : Nat} {S : Int} {en : Bool}
    {i : Stk.Instr} (h : Emit.instrOk X dm B S en i = true) : Emit.keepsSp i = true := by
  unfold Emit.instrOk at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2

/-- The destination of an operation is not `sp`. -/
theorem instrOk_dest_sp {X : Nat} {dm : safecc.C.DataModel} {B : Nat} {S : Int} {en : Bool}
    {o : Op} {nx : Nat} (h : Emit.instrOk X dm B S en (.op o nx) = true) {d : Nat}
    (hd : o.dest = some d) : d ≠ Stk.sp := by
  have := instrOk_keepsSp h
  simp only [Emit.keepsSp, hd, bne_iff_ne, ne_eq, Option.some.injEq] at this
  exact this

/-- The destination of an operation other than the moves of `tp`: a
register the program may write, not `gp`. -/
theorem instrOk_dest {X : Nat} {dm : safecc.C.DataModel} {B : Nat} {S : Int} {en : Bool}
    {o : Op} {nx : Nat} (h : Emit.instrOk X dm B S en (.op o nx) = true) {d : Nat}
    (hd : o.dest = some d) (htp : d ≠ Stk.tp) : d < 32 ∧ owned d = false ∧ d ≠ Stk.gp := by
  have hr := instrOk_regs h (l := d) (by simp [Emit.regs, hd])
  refine ⟨hr.1, hr.2, ?_⟩
  unfold Emit.instrOk at h
  simp only [Bool.and_eq_true] at h
  have h2 := h.2.1
  intro hg
  subst hg
  cases o with
  | alui op d' a k =>
    cases op <;> simp_all [Sel.Op.dest] <;> simp_all [Stk.tp, Stk.gp]
  | _ => simp_all [Sel.Op.dest]

theorem instrOk_uses {X : Nat} {dm : safecc.C.DataModel} {B : Nat} {S : Int} {en : Bool}
    {o : Op} {nx : Nat} (h : Emit.instrOk X dm B S en (.op o nx) = true) {u : Nat}
    (hu : u ∈ Allocate.Op.uses o) : u < 32 ∧ owned u = false :=
  instrOk_regs h (by simp [Emit.regs, hu])

/-- The destination of an operation other than `alui add` is not `tp`. -/
theorem instrOk_dest_tp {X : Nat} {dm : safecc.C.DataModel} {B : Nat} {S : Int} {en : Bool}
    {o : Op} {nx : Nat} (h : Emit.instrOk X dm B S en (.op o nx) = true) {d : Nat}
    (hd : o.dest = some d) (hna : ∀ a k, o ≠ .alui .add d a k) : d ≠ Stk.tp := by
  unfold Emit.instrOk at h
  simp only [Bool.and_eq_true] at h
  have h2 := h.2.1
  intro htp
  subst htp
  cases o with
  | alui op d' a k =>
    simp only [Sel.Op.dest, Option.some.injEq] at hd
    subst hd
    cases op <;> simp_all [Sel.Op.dest]
  | _ => simp_all [Sel.Op.dest]

/-! ## Open frames -/

section Open

variable {t : safecc.Target} {ctx : Ctx Graph} {B : Nat}

/-- An instruction other than the prologue and a `ret` is at a node whose
frame is open; so is every successor of one that is not a release. -/
theorem open_of {f : Stk.FunDef} (hg : Good t ctx B f) {n : Nat} {i : Stk.Instr}
    (hi : f.body.code[n]? = some i) (hpro : ∀ k s, i ≠ .op (.alui .add Stk.tp Stk.tp k) s)
    (hret : Emit.isRet i = false) (hrel : ∀ S, Emit.isRelease S i = false) :
    closed f n = false ∧ ∀ s ∈ Emit.succs i, s < f.body.code.size ∧ closed f s = false := by
  obtain ⟨S, hS, -, -, hsu⟩ := hg.node hi
  have hne : n ≠ f.body.entry := by
    rintro rfl
    unfold Emit.frameOf at hS
    rw [hi] at hS
    split at hS
    · next d a k s heq =>
      cases heq
      split at hS
      · next hc =>
        obtain ⟨rfl, rfl, -⟩ := hc
        exact hpro k s rfl
      · cases hS
    · cases hS
  refine ⟨by simp [closed, hne, hi, hret], fun s hs => ?_⟩
  obtain ⟨hs1, hs2, j, hj, hjr⟩ := hsu s hs
  rw [hrel S, Bool.and_false] at hjr
  exact ⟨hs2, by simp [closed, hs1, hj, hjr]⟩

end Open

/-! ## Operations on registers -/

section Reg

variable {t : safecc.Target} {ctx : Ctx Graph} {c : Linked} {V : Nat → Bool} {B FB top : Nat} {S0 : List Slot}

/-- An operation that writes `d` with `v`: the machine runs the node's
straight-line instructions `l`, which put the bits of `v` in `d` and may
change `t4`, then jumps to the successor, where the relation holds. -/
theorem sim_reg (H : Hyp t ctx c) {a : Activation} {R : Raw.Regs} {stk : List Activation}
    {M : Raw.Mem} {s : State} (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s) {o : Op}
    {nx : Nat} (hc : a.fd.body.code[a.pc]? = some (.op o nx)) {d : Nat} (hdest : o.dest = some d)
    (hd : d ≠ Stk.tp) {l : List Instr}
    (he : Emit.trInstr t.xlen (Emit.envOf t ctx) (wb t) a.fd.ret (.op o nx) = l.map fixed ++ [jmp nx])
    (hl : ∀ x ∈ l, simple x = true) (hns : ∀ x ∈ l, isMem x = false) {v : Raw.Val}
    (hb : Bnd t.xlen v)
    (hspec : ∃ x, l.foldl (sexec (cfgOf t ctx c V)) s = (s.set Emit.t4 x).set (reg d) (v.bits t.xlen))
    (sl : Raw.Regs) :
    ∃ n s', (Rv.lts (cfgOf t ctx c V)).run (n + 1) s = .ok s' ∧
      Rel t ctx c B FB top S0 (.run { a with pc := nx, slots := sl } (R.set d v) stk, M) s' := by
  obtain ⟨hmi, hmr, hev, hss⟩ := hrel
  cases hss with
  | run hk hg hp hpc hfr hrg hspc hcl hop =>
  obtain ⟨S, -, -, hok, -⟩ := hg.node hc
  obtain ⟨hd32, hdo, hdg⟩ := instrOk_dest hok hdest hd
  have hdsp := instrOk_dest_sp hok hdest
  have hpro : ∀ k s, Stk.Instr.op o nx ≠ .op (.alui .add Stk.tp Stk.tp k) s := by
    intro k s' e
    cases e
    exact hd (by simp [Sel.Op.dest] at hdest; exact hdest.symm)
  have hrl : ∀ S, Emit.isRelease S (Stk.Instr.op o nx) = false := by
    intro S
    cases o <;> simp [Emit.isRelease]
    rename_i op d' a' k
    cases op <;> simp
    intro h1 _ _
    simp [Sel.Op.dest] at hdest
    exact absurd (hdest ▸ h1) hd
  obtain ⟨hcl0, hsu⟩ := open_of hg hc hpro rfl hrl
  obtain ⟨hnx, hclx⟩ := hsu nx (by simp [Emit.succs])
  obtain ⟨htp, hra⟩ := hop hcl0
  obtain ⟨x, hx⟩ := hspec
  have hrun := run_node (V := V) H.valid hp hc he hnx hl (clean_noMem _ _ hns) hspc
  rw [hx] at hrun
  refine ⟨l.length, _, hrun, ?_⟩
  have hrg' := (hrg.set_t4 x).set hd32 hdo hdg hb (fun e => absurd e hdsp)
  refine rel_next hk hg hp hfr htp hra hnx hclx hmi (by exact (hmr.set _ _).set _ _) ?_
    (hrg'.with_pc _) ?_ rfl rfl ?_
  · show (((s.set Emit.t4 x).set (reg d) _)).events = _
    rw [St.set_events, St.set_events]; exact hev
  · simp only [Raw.Regs.set, show Stk.tp ≠ d from fun e => hd e.symm, ↓reduceIte]
  · intro y _ _
    show (((s.set Emit.t4 x).set (reg d) _)).mem y = _
    rw [St.set_mem, St.set_mem]

/-! ## The operations -/

theorem trInstr_op {X W : Nat} {E : Emit.Env} {ret : safecc.C.CType} {o : Op} {nx : Nat}
    (hnc : FrameProof.NotCall o) (htp : ∀ d a k, o = .alui .add d a k → d ≠ Stk.tp) :
    Emit.trInstr X E W ret (.op o nx) = (Emit.trOp X E o).map fixed ++ [jmp nx] := by
  cases o with
  | call => exact absurd hnc id
  | alui op d a k =>
    cases op <;> simp only [Emit.trInstr, Emit.trOp]
    simp [htp d a k rfl]
  | _ => rfl

theorem set_t4_self (s : State) : s.set Emit.t4 (s.get Emit.t4) = s :=
  set_get_self s t4_ne_zero

theorem view_low {R sl : Raw.Regs} {l : Nat} (h : l < 32) : Raw.view R sl l = R l := by
  simp [Raw.view, h]

theorem setDest_low {R sl : Raw.Regs} {d : Nat} (h : d < 32) (v : Raw.Val) :
    Raw.setDest R sl (some d) (some v) = (R.set d v, sl) := by
  simp [Raw.setDest, Raw.write, h]

theorem bits_int {X n : Nat} (h : n < 2 ^ X) : (Raw.Val.int n).bits X = n := Nat.mod_eq_of_lt h

/-- `sim_reg` for an expansion that leaves `t4` alone. -/
theorem sim_reg' (H : Hyp t ctx c) {a : Activation} {R : Raw.Regs} {stk : List Activation}
    {M : Raw.Mem} {s : State} (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s) {o : Op}
    {nx : Nat} (hc : a.fd.body.code[a.pc]? = some (.op o nx)) {d : Nat} (hdest : o.dest = some d)
    (hd : d ≠ Stk.tp) {l : List Instr}
    (he : Emit.trInstr t.xlen (Emit.envOf t ctx) (wb t) a.fd.ret (.op o nx) = l.map fixed ++ [jmp nx])
    (hl : ∀ x ∈ l, simple x = true) (hns : ∀ x ∈ l, isMem x = false) {v : Raw.Val}
    (hb : Bnd t.xlen v)
    (hspec : l.foldl (sexec (cfgOf t ctx c V)) s = s.set (reg d) (v.bits t.xlen))
    (sl : Raw.Regs) :
    ∃ n s', (Rv.lts (cfgOf t ctx c V)).run (n + 1) s = .ok s' ∧
      Rel t ctx c B FB top S0 (.run { a with pc := nx, slots := sl } (R.set d v) stk, M) s' :=
  sim_reg H hrel hc hdest hd he hl hns hb ⟨s.get Emit.t4, by rw [set_t4_self]; exact hspec⟩ sl

theorem sexec_mv (cfg : Config) (s : State) {d u : Reg} (hu : s.get u < 2 ^ cfg.xlen) :
    [Instr.opimm .addi d u 0].foldl (sexec cfg) s = s.set d (s.get u) := by
  simp only [List.foldl_cons, List.foldl_nil, sexec, Rv.IOp.eval, Int.add_zero]
  rw [trunc_natCast, Nat.mod_eq_of_lt hu]

/-- An operation on registers: the relation holds after the machine runs
its node. -/
theorem sim_regop (H : Hyp t ctx c) {a : Activation} {R : Raw.Regs} {stk : List Activation}
    {M : Raw.Mem} {s : State} (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s) {o : Op}
    {nx : Nat} (hc : a.fd.body.code[a.pc]? = some (.op o nx))
    (ho : ∀ d a' t' off, o ≠ .load d t' a' off) (ho2 : ∀ t' a' off b, o ≠ .store t' a' off b)
    (ho3 : ∀ d k a', o ≠ .vload d k a') (ho4 : ∀ k a' b, o ≠ .vstore k a' b)
    (hnc : FrameProof.NotCall o) (htp : ∀ d a k, o = .alui .add d a k → d ≠ Stk.tp)
    {st' : Stk.State} {M' : Raw.Mem} (h : Stk.step ctx (.run a R stk) M = .ok (st', M')) :
    ∃ n s', (Rv.lts (cfgOf t ctx c V)).run (n + 1) s = .ok s' ∧
      Rel t ctx c B FB top S0 (st', M') s' := by
  obtain ⟨v, hv, rfl⟩ := FrameProof.step_op_inv hc hnc h
  have hrel' := hrel
  obtain ⟨-, -, -, hss⟩ := hrel'
  cases hss with
  | run hk hg hp hpc hfr hrg hspc hcl hop =>
  obtain ⟨S, -, -, hok, -⟩ := hg.node hc
  have he := trInstr_op (X := t.xlen) (E := Emit.envOf t ctx) (W := wb t) (ret := a.fd.ret)
    (nx := nx) hnc htp
  have hX := H.xlen
  have hx0 : 0 < t.xlen := by have := H.x32; omega
  have hcx : (cfgOf t ctx c V).xlen = t.xlen := rfl
  have hx12 : 12 ≤ (cfgOf t ctx c V).xlen := by rw [hcx]; have := H.x32; omega
  have hu : ∀ u ∈ Allocate.Op.uses o, u < 32 ∧ owned u = false := fun u hu => instrOk_uses hok hu
  have hget : ∀ u ∈ Allocate.Op.uses o, s.get (reg u) = (R u).bits t.xlen := fun u hm =>
    hrg.regs u (hu u hm).1 (hu u hm).2
  have hdst : ∀ d, o.dest = some d → d < 32 ∧ owned d = false ∧ d ≠ Stk.gp ∧ d ≠ Stk.tp := by
    intro d hd
    have htp' : d ≠ Stk.tp := by
      by_cases hal : ∃ a k, o = .alui .add d a k
      · obtain ⟨a', k, rfl⟩ := hal; exact htp d a' k rfl
      · exact instrOk_dest_tp hok hd fun a' k e => hal ⟨a', k, e⟩
    exact ⟨(instrOk_dest hok hd htp').1, (instrOk_dest hok hd htp').2.1,
      (instrOk_dest hok hd htp').2.2, htp'⟩
  have hsimple : ∀ l : List Instr, (∀ x ∈ l, simple x = true) → True := fun _ _ => trivial
  clear hsimple
  cases o with
  | li d n =>
    simp only [Raw.Op.eval] at hv
    cases hv
    obtain ⟨hd32, hdo, -, hdt⟩ := hdst d rfl
    simp only [Sel.Op.dest, setDest_low hd32]
    refine sim_reg' H hrel hc rfl hdt he (li_simple _ _ _) (li_noMem _ _ _) (v := .int (n % 2 ^ Raw.xlen ctx))
      (fun m e => by cases e; rw [hX]; exact Nat.mod_lt _ (Nat.two_pow_pos _)) ?_ _
    rw [show Emit.trOp t.xlen (Emit.envOf t ctx) (.li d n) = Emit.li (cfgOf t ctx c V).xlen (reg d) n
      from rfl, li_spec _ (reg_ne_zero hd32 hdo), hX, Raw.Val.bits, Nat.mod_mod]
    rfl
  | mv d u =>
    simp only [Raw.Op.eval] at hv
    cases hv
    obtain ⟨hd32, hdo, -, hdt⟩ := hdst d rfl
    have hu32 := (hu u (by simp [Allocate.Op.uses])).1
    simp only [Sel.Op.dest, setDest_low hd32, view_low hu32]
    refine sim_reg' H hrel hc rfl hdt he (by simp [simple, Emit.trOp])
        (by simp [isMem, Emit.trOp]) (v := R u) (hrg.bnd u) ?_ _
    rw [show Emit.trOp t.xlen (Emit.envOf t ctx) (.mv d u) = [Instr.opimm .addi (reg d) (reg u) 0]
      from rfl, sexec_mv _ _ (by rw [hget u (by simp [Allocate.Op.uses])]; exact bits_lt _ _),
      hget u (by simp [Allocate.Op.uses])]
  | toInt d u =>
    simp only [Raw.Op.eval] at hv
    obtain ⟨hd32, hdo, -, hdt⟩ := hdst d rfl
    have hu32 := (hu u (by simp [Allocate.Op.uses])).1
    rw [view_low hu32] at hv
    cases hR : R u with
    | int m =>
      rw [hR] at hv
      cases hv
      simp only [Sel.Op.dest, setDest_low hd32]
      refine sim_reg' H hrel hc rfl hdt he (by simp [simple, Emit.trOp])
        (by simp [isMem, Emit.trOp]) (v := .int m) (by rw [← hR]; exact hrg.bnd u) ?_ _
      rw [show Emit.trOp t.xlen (Emit.envOf t ctx) (.toInt d u) = [Instr.opimm .addi (reg d) (reg u) 0]
        from rfl, sexec_mv _ _ (by rw [hget u (by simp [Allocate.Op.uses])]; exact bits_lt _ _),
        hget u (by simp [Allocate.Op.uses]), hR]
    | agg => rw [hR] at hv; cases hv
    | undef => rw [hR] at hv; cases hv
  | toPtr d u =>
    simp only [Raw.Op.eval] at hv
    obtain ⟨hd32, hdo, -, hdt⟩ := hdst d rfl
    have hu32 := (hu u (by simp [Allocate.Op.uses])).1
    rw [view_low hu32] at hv
    cases hR : R u with
    | int m =>
      rw [hR] at hv
      cases hv
      simp only [Sel.Op.dest, setDest_low hd32]
      refine sim_reg' H hrel hc rfl hdt he (by simp [simple, Emit.trOp])
        (by simp [isMem, Emit.trOp]) (v := .int (m % 2 ^ Raw.xlen ctx))
        (fun m' e => by cases e; rw [hX]; exact Nat.mod_lt _ (Nat.two_pow_pos _)) ?_ _
      rw [show Emit.trOp t.xlen (Emit.envOf t ctx) (.toPtr d u) = [Instr.opimm .addi (reg d) (reg u) 0]
        from rfl, sexec_mv _ _ (by rw [hget u (by simp [Allocate.Op.uses])]; exact bits_lt _ _),
        hget u (by simp [Allocate.Op.uses]), hR, hX]
      simp [Raw.Val.bits]
    | agg => rw [hR] at hv; cases hv
    | undef => rw [hR] at hv; cases hv
  | alu op d u w =>
    simp only [Raw.Op.eval] at hv
    obtain ⟨hd32, hdo, -, hdt⟩ := hdst d rfl
    have hu32 := (hu u (by simp [Allocate.Op.uses])).1
    have hw32 := (hu w (by simp [Allocate.Op.uses])).1
    rw [view_low hu32, view_low hw32] at hv
    split at hv
    · cases hv
      simp only [Sel.Op.dest, setDest_low hd32]
      rw [hX]
      have hlt := SelSim.AluOp.eval_lt op hx0 (bits_lt t.xlen (R u)) (bits_lt t.xlen (R w))
      refine sim_reg' H hrel hc rfl hdt he (by simp [simple, Emit.trOp])
        (by simp [isMem, Emit.trOp])
        (fun m e => by cases e; exact hlt) ?_ _
      rw [show Emit.trOp t.xlen (Emit.envOf t ctx) (.alu op d u w) =
        [Instr.op (Emit.rop op) (reg d) (reg u) (reg w)] from rfl]
      simp only [List.foldl_cons, List.foldl_nil, sexec]
      rw [hget u (by simp [Allocate.Op.uses]), hget w (by simp [Allocate.Op.uses]), hcx,
        rop_eval hx0 (bits_lt _ _) (bits_lt _ _), bits_int hlt]
    · cases hv
  | alui op d u imm =>
    simp only [Raw.Op.eval] at hv
    obtain ⟨hd32, hdo, -, hdt⟩ := hdst d rfl
    have hu32 := (hu u (by simp [Allocate.Op.uses])).1
    have huo := (hu u (by simp [Allocate.Op.uses])).2
    rw [view_low hu32] at hv
    split at hv
    · cases hv
      simp only [Sel.Op.dest, setDest_low hd32]
      rw [hX]
      have hlt := SelSim.AluOp.eval_lt op hx0 (bits_lt t.xlen (R u)) (SelSim.ofInt_lt t.xlen imm)
      obtain ⟨x, hx⟩ := aluImm_spec (cfg := cfgOf t ctx c V) hx12 op (d := reg d)
        (reg_ne_t4 hu32 huo) imm s (by rw [hget u (by simp [Allocate.Op.uses])]; exact bits_lt _ _)
      refine sim_reg H hrel hc rfl hdt he (aluImm_simple _ _ _ _ _)
        (aluImm_noMem _ _ _ _ _)
        (fun m e => by cases e; exact hlt) ⟨x, ?_⟩ _
      rw [show Emit.trOp t.xlen (Emit.envOf t ctx) (.alui op d u imm) =
        Emit.aluImm (cfgOf t ctx c V).xlen op (reg d) (reg u) imm from rfl, hx,
        hget u (by simp [Allocate.Op.uses]), hcx, bits_int hlt]
    · cases hv
  | ext d u sg w =>
    simp only [Raw.Op.eval] at hv
    obtain ⟨hd32, hdo, -, hdt⟩ := hdst d rfl
    have hu32 := (hu u (by simp [Allocate.Op.uses])).1
    rw [view_low hu32] at hv
    split at hv
    · cases hv
      simp only [Sel.Op.dest, setDest_low hd32]
      rw [hX]
      have hlt : (if sg then Sel.ofInt t.xlen (Int.bmod ((R u).bits t.xlen) (2 ^ w))
          else (R u).bits t.xlen % 2 ^ w) < 2 ^ t.xlen := by
        split
        · exact SelSim.ofInt_lt _ _
        · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (bits_lt _ _)
      refine sim_reg' H hrel hc rfl hdt he (extend_simple _ _ _ _ _)
        (extend_noMem _ _ _ _ _)
        (fun m e => by cases e; exact hlt) ?_ _
      rw [show Emit.trOp t.xlen (Emit.envOf t ctx) (.ext d u sg w) =
        Emit.extend (cfgOf t ctx c V).xlen (reg d) (reg u) sg w from rfl,
        extend_spec (cfg := cfgOf t ctx c V) (reg_ne_zero hd32 hdo) sg w s
          (by rw [hget u (by simp [Allocate.Op.uses])]; exact bits_lt _ _),
        hget u (by simp [Allocate.Op.uses]), hcx, bits_int hlt]
    · cases hv
  | la d x =>
    simp only [Raw.Op.eval] at hv
    obtain ⟨hd32, hdo, -, hdt⟩ := hdst d rfl
    obtain ⟨ad, M1, h1, h2⟩ := rbind_ok hv
    obtain ⟨rfl, rfl⟩ := rpure_ok h2
    cases hq : ctx.globals.lookup x with
    | none =>
      have e : Raw.lookupVar ctx [] x = Raw.stuck "raw: unknown object" := by
        simp only [Raw.lookupVar, hq]; rfl
      rw [e] at h1; cases h1
    | some q =>
      have e : Raw.lookupVar ctx [] x = pure q.addr := by simp only [Raw.lookupVar, hq]; rfl
      rw [e] at h1
      obtain ⟨rfl, rfl⟩ := rpure_ok h1
      simp only [Sel.Op.dest, setDest_low hd32]
      refine sim_reg' H hrel hc rfl hdt he (li_simple _ _ _) (li_noMem _ _ _)
        (fun m e => by cases e; exact H.globals x q hq) ?_ _
      rw [show Emit.trOp t.xlen (Emit.envOf t ctx) (.la d x) =
        Emit.li (cfgOf t ctx c V).xlen (reg d) q.addr by simp [Emit.trOp, Emit.envOf, hq]; rfl,
        li_spec _ (reg_ne_zero hd32 hdo), hcx, bits_int (H.globals x q hq), Nat.mod_eq_of_lt (H.globals x q hq)]
  | lfun d f =>
    simp only [Raw.Op.eval] at hv
    obtain ⟨hd32, hdo, -, hdt⟩ := hdst d rfl
    obtain ⟨ad, M1, h1, h2⟩ := rbind_ok hv
    obtain ⟨rfl, rfl⟩ := rpure_ok h2
    cases hq : ctx.funPtrs.lookup f with
    | none =>
      have e : Raw.funcVal ctx f = Raw.stuck "raw: unknown function" := by
        simp only [Raw.funcVal, hq]
      rw [e] at h1; cases h1
    | some q =>
      have e : Raw.funcVal ctx f = pure q.addr := by simp only [Raw.funcVal, hq]
      rw [e] at h1
      obtain ⟨rfl, rfl⟩ := rpure_ok h1
      simp only [Sel.Op.dest, setDest_low hd32]
      refine sim_reg' H hrel hc rfl hdt he (li_simple _ _ _) (li_noMem _ _ _)
        (fun m e => by cases e; exact H.funs f q hq) ?_ _
      rw [show Emit.trOp t.xlen (Emit.envOf t ctx) (.lfun d f) =
        Emit.li (cfgOf t ctx c V).xlen (reg d) q.addr by simp [Emit.trOp, Emit.envOf, hq]; rfl,
        li_spec _ (reg_ne_zero hd32 hdo), hcx, bits_int (H.funs f q hq), Nat.mod_eq_of_lt (H.funs f q hq)]
  | load => exact absurd rfl (ho _ _ _ _)
  | store => exact absurd rfl (ho2 _ _ _ _)
  | vload => exact absurd rfl (ho3 _ _ _)
  | vstore => exact absurd rfl (ho4 _ _ _)
  | call => exact absurd hnc id

end Reg

end safecc.Compiler.EmitProof