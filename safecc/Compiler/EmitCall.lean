-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.EmitCopy

/-!
# Pass 10, emit: calls and returns

A call (§6.5.2.2) of a function by its name jumps to the function's entry
(`Emit.callTo`); one through a pointer is `jalr ra` through the register
that holds the function's address, where a trampoline jumps to the entry.
The callee returns (§6.8.6.4p2) with `jalr x0, 0(ra)` to the caller's next
node, or to a jump to it.
-/

namespace safecc.Compiler.EmitProof

open safecc.C (Ctx Slot)
open Rv (Instr Reg State Config trunc)
open Sel (ofInt)
open SelSim (ofInt_lt ofInt_ofNat)
open Emit (reg owned Linked fixed jmp)
open Stk (Activation)
open StackProof (rbind_ok rpure_ok)

section Resume

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Nat → Bool} {B FB top : Nat} {S0 : List Slot}

/-- The caller resumes (§6.8.6.4p2): its callee returned to its node, or to
a jump there. -/
theorem sim_resume (H : Hyp t ctx c) {R : Raw.Regs} {a : Activation} {stk : List Activation}
    {M : Raw.Mem} {s : State} (hrel : Rel t ctx c B FB top S0 (.ret R (a :: stk), M) s)
    {st' : Stk.State} {M' : Raw.Mem} (h : Stk.step ctx (.ret R (a :: stk)) M = .ok (st', M')) :
    Follows t ctx c V B FB top S0 (.ret R (a :: stk), M) (st', M') s := by
  simp only [Stk.step] at h
  obtain ⟨e1, e2⟩ := rpure_ok h
  subst st' M'
  obtain ⟨hmi, hmr, hev, hss⟩ := hrel
  cases hss with
  | ret hk hfr hrg htp hpc =>
  cases hk with
  | @cons _ e r q _ bf r' hk hg hp hpc' hcl hra hrt =>
  subst hpc
  obtain ⟨hj, hpos, h4, hlt, htg, htg4⟩ := hrt
  have hrel : Rel t ctx c B FB top S0 (.run a R stk, M)
      { s with pc := nodeAddr t ctx c a.fd bf a.pc } :=
    ⟨hmi, hmr, hev, .run (hk.mem fun _ _ _ => rfl) hg hp hpc' hfr (hrg.with_pc _)
      rfl (fun h => by rw [hcl] at h; cases h) fun _ => ⟨htp, hra⟩⟩
  rcases hj with hj | hj
  · obtain ⟨k, x, hrun⟩ := run_jump (V := V) H.valid s hj hpos htg htg4
    exact .inl ⟨k, _, hrun, Rel.set_t4 hrel x⟩
  · -- the callee returned to the node itself
    rw [← hj] at hrel
    exact .inr ⟨by simp only [measure]; omega, hrel⟩

end Resume

/-! ## The call node -/

section CallNode

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Nat → Bool} {B FB top : Nat} {S0 : List Slot}

/-- The items of a call of the code at `e` are such a call. -/
theorem callsAt_items {f : Stk.FunDef} {bf p e : Nat} {fr : Bool}
    (h : ItemsAt t ctx c f bf p (Emit.callTo fr e)) :
    CallsAt c p e (p + 4 * (Emit.callTo fr e).length) := by
  cases fr with
  | false => exact .inl ⟨(h 0 (by simp [Emit.callTo])).1, rfl⟩
  | true => exact .inr ⟨(h 0 (by simp [Emit.callTo])).1, (h 1 (by simp [Emit.callTo])).1, rfl⟩

/-- A call node (§6.5.2.2p10: the call is a sequence point; the callee's
designator and arguments are evaluated): the source moves to its call
state, the machine stays at the call, and the caller is suspended with
its return address in its slot and the jump to its next node after the
call. -/
theorem sim_callNode (H : Hyp t ctx c) {a : Activation} {R : Raw.Regs} {stk : List Activation}
    {M : Raw.Mem} {s : State} (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s)
    {d : Nat} {fty : safecc.C.CType} {f : Flat.Callee} {args : List Nat} {nx : Nat}
    (hc : a.fd.body.code[a.pc]? = some (.op (.call d fty f args) nx))
    {st' : Stk.State} {M' : Raw.Mem} (h : Stk.step ctx (.run a R stk) M = .ok (st', M')) :
    Rel t ctx c B FB top S0 (st', M') s := by
  simp only [Stk.step, hc] at h
  obtain ⟨fv, M1, hfv, h⟩ := rbind_ok h
  obtain ⟨e1, e2⟩ := rpure_ok h
  subst st' M'
  obtain ⟨rfl, -⟩ := Raw.callee_ok ctx hfv
  obtain ⟨hmi, hmr, hev, hss⟩ := hrel
  cases hss with
  | @run _ _ _ e r q bf hk hg hp hpc hfr hrg hspc hcl hop =>
  obtain ⟨hcl0, hsu⟩ := open_of hg hc (fun _ _ e => by cases e) rfl (fun _ => rfl)
  obtain ⟨htp0, hra⟩ := hop hcl0
  obtain ⟨hnx, hclx⟩ := hsu nx (by simp [Emit.succs])
  have hpos := hp.pos a.pc
  have h4 := hp.mod a.pc
  -- the call's instructions `is`, and the jump after them
  have key : ∀ (is : List Emit.Item),
      trI t ctx c a.fd a.pc (.op (.call d fty f args) nx) =
        is ++ Emit.tail (far t ctx c a.fd) (Emit.fallsTo (Emit.orderOf a.fd.body) a.pc) nx →
      0 < is.length →
      (ItemsAt t ctx c a.fd bf s.pc is →
        CallAt t c fv R ({ a with pc := nx } :: stk) (s.pc + 4 * is.length) s) →
      Rel t ctx c B FB top S0 (.call fty fv R ({ a with pc := nx } :: stk), M1) s := by
    intro is his hlen hcall
    have hia := itemsAt_node H hp hc
    rw [his, ← hspc] at hia
    have hgo := hia.drop
    have hb1 := (hia (is.length - 1) (by rw [List.length_append]; omega)).2
    -- the callee returns to the next node, or to the jump to it
    have hret : JumpAt t c (s.pc + 4 * is.length) (nodeAddr t ctx c a.fd bf nx) ∨
        s.pc + 4 * is.length = nodeAddr t ctx c a.fd bf nx := by
      cases hft : Emit.fallsTo (Emit.orderOf a.fd.body) a.pc nx with
      | false =>
        have hg : Emit.tail (far t ctx c a.fd) (Emit.fallsTo (Emit.orderOf a.fd.body) a.pc) nx =
            Emit.goto (far t ctx c a.fd) nx := by simp [Emit.tail, hft]
        rw [hg] at hgo
        exact .inl (jumpAt_goto (fr := far t ctx c a.fd) hgo)
      | true =>
        obtain ⟨hnn, hits⟩ := its_get (t := t) (ctx := ctx) (c := c) hc
        have hl : ((its t ctx c a.fd).getD a.pc []).length = is.length := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hnn, hits, his]
          simp [Emit.tail, hft]
        have hfall := nodeAddr_fall (t := t) (ctx := ctx) (c := c) bf hft
        rw [hl] at hfall
        exact .inr (by rw [hspc, hfall])
    refine ⟨hmi, hmr, hev, .call (e := e + fsz a.fd) (r := s.pc + 4 * is.length)
      (q := q + ctx.platform.frame a.fd.name) ?_ hfr hrg htp0 (hcall fun j hj => by
        have := hia j (by rw [List.length_append]; omega)
        rwa [List.getElem_append_left hj] at this)⟩
    exact .cons (a := { a with pc := nx }) hk hg hp hnx hclx hra
      ⟨hret, by omega, by omega, by omega, hp.lt hnx, hp.mod nx⟩
  cases f with
  | tmp f =>
    obtain ⟨S, -, -, hok, -⟩ := hg.node hc
    obtain ⟨hf, hfo⟩ := instrOk_regs hok (l := f)
      (by simp [Emit.regs, Allocate.Op.uses, Flat.Callee.temps])
    cases hfv
    refine key [fixed (.jalr Emit.ra (reg f) 0)] rfl (by simp) fun hi =>
      .inr (.inl ⟨f, hf, hfo, (view_low hf).symm, (hi 0 (by simp)).1, rfl, by omega⟩)
  | fn g =>
    -- the function's address and its entry
    unfold Raw.callee Raw.funcVal at hfv
    cases hq : ctx.funPtrs.lookup g with
    | none => simp only [hq] at hfv; cases hfv
    | some p =>
    simp only [hq] at hfv
    cases hfv
    refine key (Emit.callTo c.farCall ((c.entries.lookup p.addr).getD 0)) ?_
      (by unfold Emit.callTo; split <;> simp) fun hi =>
      .inr (.inr ⟨?_, by omega⟩)
    · show Emit.callTo c.farCall ((c.entries.lookup (((ctx.funPtrs.lookup g).map (·.addr)).getD 0)).getD 0) ++ _ = _
      rw [hq]; rfl
    · rw [bits_int (H.funs g p hq)]; exact callsAt_items hi

end CallNode

/-! ## The value returned -/

section RetVal

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Nat → Bool}

/-- The bits `retVal` leaves in `a0`, from the bits `x` of the returned
register, for a function returning `ret` (§6.8.6.4p3: converted as if by
assignment). -/
def retBits (X : Nat) (dm : safecc.C.DataModel) (ret : safecc.C.CType) (x : Nat) : Nat :=
  match ret with
  | .int .bool => if 0 < x then 1 else 0
  | .int k => if dm.isSigned k then ofInt X (Int.bmod x (2 ^ dm.width k)) else x % 2 ^ dm.width k
  | _ => x

theorem retBits_zero (X : Nat) (dm : safecc.C.DataModel) (ret : safecc.C.CType) :
    retBits X dm ret 0 = 0 := by
  unfold retBits
  split
  · rfl
  · split
    · simp [ofInt]
    · simp
  · rfl

theorem retVal_some (ret : safecc.C.CType) {u : Nat} (s : State)
    (hx : s.get (reg u) < 2 ^ t.xlen) :
    (Emit.retVal t.xlen (Emit.envOf t ctx c) ret (some u)).foldl (sexec (cfgOf t ctx c V)) s =
      s.set Emit.a0 (retBits t.xlen t.dataModel ret (s.get (reg u))) := by
  have hcx : (cfgOf t ctx c V).xlen = t.xlen := rfl
  have ha0 : Emit.a0 ≠ 0 := by decide
  cases ret with
  | int k =>
    cases k
    all_goals first
      | (simp only [Emit.retVal, retBits, List.foldl_cons, List.foldl_nil, sexec, Rv.ROp.eval]
         rfl)
      | (simp only [Emit.retVal, retBits]
         rw [show t.xlen = (cfgOf t ctx c V).xlen from rfl,
           extend_spec _ ha0 _ _ _ (by rw [hcx]; exact hx)]
         rfl)
  | _ =>
    simp only [Emit.retVal, retBits]
    exact mvTo_spec _ s ha0 (by rw [hcx]; exact hx)

theorem retVal_none (ret : safecc.C.CType) (s : State) :
    (Emit.retVal t.xlen (Emit.envOf t ctx c) ret none).foldl (sexec (cfgOf t ctx c V)) s =
      s.set Emit.a0 0 := by
  simp only [Emit.retVal, List.foldl_cons, List.foldl_nil, sexec_addi_zero]
  rfl

theorem retBits_int {X : Nat} {dm : safecc.C.DataModel} {k : safecc.C.IntKind} (hk : k ≠ .bool)
    (x : Nat) : retBits X dm (.int k) x =
      if dm.isSigned k then ofInt X (Int.bmod x (2 ^ dm.width k)) else x % 2 ^ dm.width k := by
  cases k <;> first | exact absurd rfl hk | rfl

theorem retBits_other {X : Nat} {dm : safecc.C.DataModel} {ret : safecc.C.CType}
    (h : ∀ k, ret ≠ .int k) (x : Nat) : retBits X dm ret x = x := by
  cases ret <;> first | exact absurd rfl (h _) | rfl

theorem modify_ok' {f : Raw.Mem → Raw.Mem} {M M1 : Raw.Mem} {u : PUnit}
    (h : (modify f : Raw.Act PUnit) M = .ok (u, M1)) : M1 = f M := by
  cases h; rfl

/-- `leaveFun` (§6.8.6.4p3, §6.2.4p6): the frame goes back, and the value
is converted to the return type; without a value, `main` gives 0. -/
theorem leaveFun_ok (H : Hyp t ctx c) {fd : Stk.FunDef} {tv : Option Raw.Val} {M M' : Raw.Mem}
    {v : Raw.Val} (h : Raw.leaveFun ctx fd [] tv M = .ok (v, M'))
    (hb : ∀ n, tv = some (.int n) → n < 2 ^ t.xlen) :
    M' = { M with frames := M.frames - ctx.platform.frame fd.name } ∧
      v.bits t.xlen = (match tv with
        | some w => retBits t.xlen t.dataModel fd.ret (w.bits t.xlen)
        | none => 0) ∧ Bnd t.xlen v := by
  have hX := H.xlen
  unfold Raw.leaveFun at h
  obtain ⟨u1, M1, h1, h2⟩ := rbind_ok h
  unfold Raw.popFrame at h1
  have e1 := modify_ok' h1
  subst e1
  obtain ⟨u2, M2, h3, h4⟩ := rbind_ok h2
  unfold Raw.killAll at h3
  have e2 := modify_ok' h3
  simp only [List.foldl_nil] at e2
  subst e2
  have hpos : 0 < 2 ^ t.xlen := Nat.two_pow_pos _
  cases tv with
  | none =>
    simp only at h4
    split at h4
    · obtain ⟨rfl, rfl⟩ := rpure_ok h4
      exact ⟨rfl, rfl, fun _ e => by cases e⟩
    · split at h4
      · obtain ⟨rfl, rfl⟩ := rpure_ok h4
        exact ⟨rfl, Nat.zero_mod _, fun n e => by cases e; exact hpos⟩
      · obtain ⟨rfl, rfl⟩ := rpure_ok h4
        exact ⟨rfl, rfl, fun _ e => by cases e⟩
  | some w =>
    cases w with
    | int n =>
      have hn := hb n rfl
      simp only at h4 ⊢
      rw [bits_int hn]
      cases hr : fd.ret with
      | int k =>
        rw [hr] at h4
        obtain ⟨rfl, rfl⟩ := rpure_ok h4
        refine ⟨rfl, ?_, fun m e => by cases e; rw [hX]; exact ofInt_lt _ _⟩
        rw [hX, H.dm, bits_int (ofInt_lt _ _)]
        by_cases hk : k = .bool
        · subst hk
          simp only [retBits, safecc.C.DataModel.convert, ↓reduceIte]
          by_cases h0 : n = 0
          · subst h0; simp [ofInt]
          · simp only [show (n : Int) ≠ 0 by omega, ↓reduceIte, show 0 < n by omega]
            exact ofInt_ofNat (by have := H.x32; exact Nat.one_lt_two_pow (by omega))
        · rw [retBits_int hk]
          simp only [safecc.C.DataModel.convert, hk, ↓reduceIte]
          split
          · rfl
          · rw [show ((n : Int) % (2 : Int) ^ t.dataModel.width k) =
                ((n % 2 ^ t.dataModel.width k : Nat) : Int) by push_cast; rfl]
            exact ofInt_ofNat (by have := Nat.mod_le n (2 ^ t.dataModel.width k); omega)
      | _ =>
        rw [hr] at h4
        obtain ⟨rfl, rfl⟩ := rpure_ok h4
        refine ⟨rfl, ?_, fun m e => by cases e; rw [hX]; exact ofInt_lt _ _⟩
        rw [retBits_other (by intro k e; cases e), hX, bits_int (ofInt_lt _ _), ofInt_ofNat hn]
    | agg bs =>
      simp only at h4
      split at h4
      · cases h4
      obtain ⟨rfl, rfl⟩ := rpure_ok h4
      exact ⟨rfl, (retBits_zero _ _ _).symm, fun _ e => by cases e⟩
    | undef =>
      obtain ⟨rfl, rfl⟩ := rpure_ok h4
      exact ⟨rfl, (retBits_zero _ _ _).symm, fun _ e => by cases e⟩

end RetVal

/-! ## The `ret` node -/

section RetNode

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Nat → Bool} {B FB top : Nat} {S0 : List Slot}

theorem retVal_noMem (X : Nat) (E : Emit.Env) (ret : safecc.C.CType) (tr : Option Nat) :
    ∀ i ∈ Emit.retVal X E ret tr, isMem i = false := by
  unfold Emit.retVal
  split
  · split
    · simp [isMem]
    · exact extend_noMem _ _ _ _ _
    · exact mvTo_noMem _ _
  · simp [isMem]

theorem retVal_simple (X : Nat) (E : Emit.Env) (ret : safecc.C.CType) (tr : Option Nat) :
    ∀ i ∈ Emit.retVal X E ret tr, simple i = true := by
  unfold Emit.retVal
  split
  · split
    · simp [simple]
    · exact extend_simple _ _ _ _ _
    · exact mvTo_simple _ _
  · simp [simple]

theorem instrOk_ret {X : Nat} {dm : safecc.C.DataModel} {B : Nat} {S : Int} {en : Bool}
    {n : Nat} {tr : Option Nat} (h : Emit.instrOk X dm B S en (.ret n tr) = true) :
    ∀ u, tr = some u → u < 32 ∧ owned u = false ∧ u ≠ Stk.sp := by
  intro u hu
  subst hu
  have hr := instrOk_regs h (l := u) (by simp [Emit.regs])
  unfold Emit.instrOk at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Option.some.injEq] at h
  exact ⟨hr.1, hr.2, h.2⟩

theorem a0_reg : reg (Abi.argReg 0) = Emit.a0 := by decide

/-- A `ret` node (§6.8.6.4p2: control returns to the caller; §6.2.4p6: the
block's objects end): `sp` moves up, the value goes to `a0`, and the
machine jumps to the return address, which `ra` holds since the
release. -/
theorem sim_retNode (H : Hyp t ctx c) (Ly : Lay t ctx c V B FB top) {a : Activation} {R : Raw.Regs} {stk : List Activation}
    {M : Raw.Mem} {s : State} (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s)
    {n : Nat} {tr : Option Nat} (hc : a.fd.body.code[a.pc]? = some (.ret n tr))
    {st' : Stk.State} {M' : Raw.Mem} (h : Stk.step ctx (.run a R stk) M = .ok (st', M')) :
    ∃ m s', (Rv.lts (cfgOf t ctx c V)).run (m + 1) s = .ok s' ∧
      Rel t ctx c B FB top S0 (st', M') s' := by
  obtain ⟨hmi, hmr, hev, hss⟩ := hrel
  cases hss with
  | @run _ _ _ e r q bf hk hg hp hpc hfr hrg hspc hcl hop =>
  have hcl1 : closed a.fd a.pc = true := by simp [closed, hc, Emit.isRet]
  obtain ⟨htpe, hra⟩ := hcl hcl1
  obtain ⟨S, -, -, hok, -⟩ := hg.node hc
  have hreg := instrOk_ret hok
  have hX := H.xlen
  -- the source
  simp only [Stk.step, hc] at h
  obtain ⟨R1, M1, h1, h2⟩ := rbind_ok h
  obtain ⟨p, hsp, hlt, rfl, rfl⟩ := AggProof.free_ok h1
  rw [hX] at hlt
  obtain ⟨v, M2, h3, h4⟩ := rbind_ok h2
  obtain ⟨e5, e6⟩ := rpure_ok h4
  subst st' M'
  obtain ⟨hM2, hv, hbv⟩ := leaveFun_ok H h3 (by
    intro m hm
    cases tr with
    | none => cases hm
    | some u =>
      simp only [Option.map_some, Option.some.injEq] at hm
      rw [view_low (hreg u rfl).1] at hm
      exact hrg.bnd _ _ hm)
  subst M2
  -- the machine: `addSp`
  have hcx : (cfgOf t ctx c V).xlen = t.xlen := rfl
  have hx12 : 12 ≤ (cfgOf t ctx c V).xlen := by rw [hcx]; have := H.x32; omega
  have hplt : p < 2 ^ t.xlen := by omega
  have hspv : s.get (reg Stk.sp) = p := by
    rw [hrg.regs _ sp_lt sp_owned, hsp]; exact bits_int hplt
  obtain ⟨v1, hv1⟩ := aluImm_spec (cfgOf t ctx c V) hx12 .add (d := reg Stk.sp)
    (reg_ne_zero sp_lt sp_owned) (reg_ne_t4 sp_lt sp_owned) (n : Int) s (by rw [hspv, hcx]; omega)
  rw [hspv, hcx, add_val hlt] at hv1
  generalize hs1 : (s.set Emit.t4 v1).set (reg Stk.sp) (p + n) = s1 at hv1
  -- the value
  have hs2 : (Emit.retVal t.xlen (Emit.envOf t ctx c) a.fd.ret tr).foldl (sexec (cfgOf t ctx c V)) s1 =
      s1.set Emit.a0 (v.bits t.xlen) := by
    rw [hv]
    cases tr with
    | none => exact retVal_none _ _
    | some u =>
      obtain ⟨hu, huo, hus⟩ := hreg u rfl
      have hg1 : s1.get (reg u) = (R u).bits t.xlen := by
        rw [← hs1, St.get_set_ne (reg_ne hu sp_lt hus), St.get_set_ne (reg_ne_t4 hu huo),
          hrg.regs u hu huo]
      rw [retVal_some (c := c) _ s1 (by rw [hg1]; exact bits_lt _ _), hg1]
      simp only [Option.map_some, view_low hu]
  -- the run
  have he : trI t ctx c a.fd a.pc (.ret n tr) =
      (Emit.addSp t.xlen n ++ Emit.retVal t.xlen (Emit.envOf t ctx c) a.fd.ret tr).map fixed ++
        [fixed (.jalr Emit.zero Emit.ra 0)] := rfl
  obtain ⟨hat, hrest⟩ := placed_items H.valid hp hc he
  obtain ⟨hcj, hbj⟩ := hrest 0 (by simp)
  simp only [Nat.add_zero] at hcj hbj
  have hl : ∀ i ∈ Emit.addSp t.xlen n ++ Emit.retVal t.xlen (Emit.envOf t ctx c) a.fd.ret tr,
      simple i = true := by
    intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · exact aluImm_simple _ _ _ _ _ i hi
    · exact retVal_simple _ _ _ _ i hi
  have hpos := hp.pos a.pc
  have hns : ∀ i ∈ Emit.addSp t.xlen n ++ Emit.retVal t.xlen (Emit.envOf t ctx c) a.fd.ret tr,
      isMem i = false := by
    intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · exact addSp_noMem _ _ i hi
    · exact retVal_noMem _ _ _ _ i hi
  have h1 := run_seq (cfgOf t ctx c V) _ s (by rw [hspc]; exact hat) hl (clean_noMem _ s hns)
    (by show _ < 2 ^ t.xlen; rw [hspc]; omega) (by show c.halt < s.pc; omega)
  have hfin : (Emit.addSp t.xlen n ++ Emit.retVal t.xlen (Emit.envOf t ctx c) a.fd.ret tr).foldl
      (sexec (cfgOf t ctx c V)) s = s1.set Emit.a0 (v.bits t.xlen) := by
    rw [List.foldl_append, show Emit.addSp t.xlen (n : Int) =
      Emit.aluImm t.xlen .add (reg Stk.sp) (reg Stk.sp) (n : Int) from rfl, hv1, hs2]
  generalize hL : (Emit.addSp t.xlen n ++
    Emit.retVal t.xlen (Emit.envOf t ctx c) a.fd.ret tr).length = L at h1 hcj hbj
  rw [hfin] at h1
  -- where it returns
  have hr4 : r % 4 = 0 ∧ r < 2 ^ t.xlen := by
    rcases hk.bounds.2.2 with ⟨-, -, rfl, -⟩ | ⟨-, x, hrt⟩
    · exact ⟨Ly.halt.1, Ly.halt_lt hmi⟩
    · exact ⟨hrt.2.2.1, by have := hrt.2.2.2.1; omega⟩
  have hra1 : (s1.set Emit.a0 (v.bits t.xlen)).get Emit.ra = r := by
    rw [St.get_set_ne (by decide), ← hs1, St.get_set_ne (by decide), St.get_set_ne ra_ne_t4, hra]
  have h2 : (Rv.lts (cfgOf t ctx c V)).run 1
      { s1.set Emit.a0 (v.bits t.xlen) with
        pc := s.pc + 4 * L } =
      .ok { s1.set Emit.a0 (v.bits t.xlen) with pc := r } := by
    have hcj' : c.code (s.pc + 4 * L) = some (.jalr Emit.zero Emit.ra 0) := by
      rw [hspc]; exact hcj
    refine run_one (cfgOf t ctx c V) (by show s.pc + 4 * L ≠ c.halt; omega) hcj' (H.valid _ _ hcj') ?_
    have hra2 : ({ s1.set Emit.a0 (v.bits t.xlen) with pc := s.pc + 4 * L } : State).get Emit.ra =
        r := hra1
    simp only [Rv.exec, set_zero]
    rw [hra2, Int.add_zero, hcx, trunc_nat hr4.2, show r / 2 * 2 = r by omega]
    simp only [Rv.jumpTo, hr4.1, ↓reduceIte]
  refine ⟨_, _, by rw [LTS.run_add_ok h1]; exact h2, ?_, ?_, ?_, .ret (e := e) (r := r) (q := q)
    (hk.mem fun y _ _ => ?_) ?_ ?_ ?_ rfl⟩
  · exact ⟨hmi.slots, hmi.below, hmi.auto, by have := hmi.frames; simp only at this ⊢; omega,
      hmi.low, by show max 4096 ctx.platform.floor ≤ p + n; have := hrg.sp p hsp; omega, hmi.floor, hmi.fl⟩
  · intro y hy
    show (s1.set Emit.a0 (v.bits t.xlen)).mem y = _
    rw [St.set_mem, ← hs1, St.set_mem, St.set_mem]
    exact hmr y hy
  · show (s1.set Emit.a0 (v.bits t.xlen)).events = _
    rw [St.set_events, ← hs1, St.set_events, St.set_events]
    exact hev
  · show (s1.set Emit.a0 (v.bits t.xlen)).mem y = _
    rw [St.set_mem, ← hs1, St.set_mem, St.set_mem]
  · show M.frames - ctx.platform.frame a.fd.name = q
    rw [hfr]; omega
  · have hb : Bnd t.xlen (.int (p + n)) := fun m e => by cases e; omega
    have := (((hrg.set_t4 v1).set sp_lt sp_owned sp_ne_gp hb
      (fun _ m e => by cases e; have := hrg.sp p hsp; omega)).set (d := Abi.argReg 0)
      (by decide) (by decide) (by decide) hbv (fun e => absurd e (by decide))).with_pc r
    rw [bits_int hlt, a0_reg, hs1] at this
    exact this
  · simp only [Raw.Regs.set, show Stk.tp ≠ Abi.argReg 0 by decide,
      show Stk.tp ≠ Stk.sp by decide, ↓reduceIte]
    exact htpe

/-- An `exit` node: the machine goes to where it halts, with the status
in `a0` as the program left it. Only `t4` changes. -/
theorem sim_exit (H : Hyp t ctx c) (Ly : Lay t ctx c V B FB top)
    (hh : c.halt = ctx.platform.halt) {a : Activation} {R : Raw.Regs} {stk : List Activation}
    {M : Raw.Mem} {s : State} (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s)
    (hc : a.fd.body.code[a.pc]? = some .exit)
    {st' : Stk.State} {M' : Raw.Mem} (h : Stk.step ctx (.run a R stk) M = .ok (st', M')) :
    ∃ m s', (Rv.lts (cfgOf t ctx c V)).run (m + 1) s = .ok s' ∧
      Rel t ctx c B FB top S0 (st', M') s' := by
  obtain ⟨hmi, hmr, hev, hss⟩ := hrel
  cases hss with
  | @run _ _ _ e r q bf hk hg hp hpc hfr hrg hspc hcl hop =>
  simp only [Stk.step, hc] at h
  obtain ⟨e5, e6⟩ := rpure_ok h
  subst st' M'
  have hcx : (cfgOf t ctx c V).xlen = t.xlen := rfl
  have h4 : c.halt % 4 = 0 := Ly.halt.1
  have hlt : c.halt < 2 ^ t.xlen := Ly.halt_lt hmi
  have he : trI t ctx c a.fd a.pc .exit =
      (Emit.li t.xlen Emit.t4 c.halt).map fixed ++ [fixed (.jalr Emit.zero Emit.t4 0)] := by
    show (Emit.li t.xlen Emit.t4 (Emit.envOf t ctx c).halt).map fixed ++ _ = _
    rw [show (Emit.envOf t ctx c).halt = c.halt from hh.symm]
  obtain ⟨hat, hrest⟩ := placed_items H.valid hp hc he
  obtain ⟨hcj, hbj⟩ := hrest 0 (by simp)
  simp only [Nat.add_zero] at hcj hbj
  have hpos := hp.pos a.pc
  have h1 := run_seq (cfgOf t ctx c V) _ s (by rw [hspc]; exact hat) (li_simple _ _ _)
    (clean_noMem _ s (li_noMem _ _ _))
    (by show _ < 2 ^ t.xlen; rw [hspc]; omega) (by show c.halt < s.pc; omega)
  have hli : (Emit.li t.xlen Emit.t4 c.halt).foldl (sexec (cfgOf t ctx c V)) s =
      s.set Emit.t4 c.halt := by
    have := li_spec (cfgOf t ctx c V) (d := Emit.t4) (by decide) c.halt s
    rw [hcx, Nat.mod_eq_of_lt hlt] at this
    exact this
  generalize hL : (Emit.li t.xlen Emit.t4 c.halt).length = L at h1 hcj hbj
  rw [hli] at h1
  have h2 : (Rv.lts (cfgOf t ctx c V)).run 1
      { s.set Emit.t4 c.halt with pc := s.pc + 4 * L } =
      .ok { s.set Emit.t4 c.halt with pc := c.halt } := by
    have hcj' : c.code (s.pc + 4 * L) = some (.jalr Emit.zero Emit.t4 0) := by
      rw [hspc]; exact hcj
    refine run_one (cfgOf t ctx c V) (by show s.pc + 4 * L ≠ c.halt; omega) hcj'
      (H.valid _ _ hcj') ?_
    have hg : ({ s.set Emit.t4 c.halt with pc := s.pc + 4 * L } : State).get Emit.t4 =
        c.halt := St.get_set_same (s := s) (by decide)
    simp only [Rv.exec, set_zero]
    rw [hg, Int.add_zero, hcx, trunc_nat hlt, show c.halt / 2 * 2 = c.halt by omega]
    simp only [Rv.jumpTo, h4, ↓reduceIte]
  refine ⟨_, _, by rw [LTS.run_add_ok h1]; exact h2, hmi, ?_, ?_,
    .halt ((hrg.set_t4 c.halt).with_pc c.halt) rfl⟩
  · intro y hy
    show (s.set Emit.t4 c.halt).mem y = _
    rw [St.set_mem]
    exact hmr y hy
  · show (s.set Emit.t4 c.halt).events = _
    rw [St.set_events]
    exact hev

end RetNode

/-! ## The call state -/

section CallState

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Nat → Bool} {B FB top : Nat} {S0 : List Slot}

theorem Good.entry_lt {f : Stk.FunDef} (hg : Good t ctx B f) : f.body.entry < f.body.code.size := by
  obtain ⟨S, hS, -⟩ := hg.frame
  unfold Emit.frameOf at hS
  cases he : f.body.code[f.body.entry]? with
  | none => rw [he] at hS; cases hS
  | some i => exact (Array.getElem?_eq_some_iff.1 he).1

theorem pushFrame_ok {f : Stk.FunDef} {M M' : Raw.Mem} {u : Unit}
    (h : Raw.pushFrame ctx f M = .ok (u, M')) :
    M.frames + ctx.platform.frame f.name ≤ ctx.platform.frameRoom ∧
      M' = { M with frames := M.frames + ctx.platform.frame f.name } := by
  unfold Raw.pushFrame at h
  obtain ⟨m, M1, h1, h2⟩ := rbind_ok h
  obtain ⟨rfl, rfl⟩ := get_ok h1
  split at h2
  · cases h2
  · rename_i hle
    cases h2
    exact ⟨by omega, rfl⟩

/-- The call state (§6.5.2.2p1: the function the pointer designates is
called; §6.2.4p6: its automatic storage begins): the `jalr` puts the
return address in `ra` and reaches the function's trampoline, which jumps
to its entry. At start-up the machine is at `main`'s trampoline. -/
theorem sim_callState (H : Hyp t ctx c) (Ly : Lay t ctx c V B FB top) {base : Nat → Option Nat}
    {CB : Nat} (hlink : Emit.link t ctx base CB c.halt = .ok c) (hbase : ∀ id, base id = S0[id]?.map (·.base))
    (hgood : ∀ id f, (id, f) ∈ ctx.funcs → Good t ctx B f)
    {fty : safecc.C.CType} {fv : Raw.Val} {R : Raw.Regs} {stk : List Activation} {M : Raw.Mem}
    {s : State} (hrel : Rel t ctx c B FB top S0 (.call fty fv R stk, M) s)
    {st' : Stk.State} {M' : Raw.Mem} (h : Stk.step ctx (.call fty fv R stk) M = .ok (st', M')) :
    ∃ n s', (Rv.lts (cfgOf t ctx c V)).run (n + 1) s = .ok s' ∧
      Rel t ctx c B FB top S0 (st', M') s' := by
  obtain ⟨hmi, hmr, hev, hss⟩ := hrel
  cases hss with
  | @call _ _ _ _ e r q hk hfr hrg htp hca =>
  have hX := H.xlen
  -- the source
  simp only [Stk.step] at h
  split at h
  case isFalse => cases h
  obtain ⟨fd, M1, h1, h2⟩ := rbind_ok h
  unfold Raw.lookupFun at h1
  obtain ⟨m, M3, h3, h4⟩ := rbind_ok h1
  obtain ⟨e1, e2⟩ := get_ok h3
  subst m M3
  generalize hfind : List.find? _ ctx.funcs = F at h4
  cases F with
  | none => cases h4
  | some pr =>
  obtain ⟨id, f⟩ := pr
  obtain ⟨u, M4, h5, h6⟩ := rbind_ok h4
  obtain ⟨hroom, rfl⟩ := pushFrame_ok h5
  obtain ⟨rfl, rfl⟩ := rpure_ok h6
  split at h2
  · cases h2
  obtain ⟨e7, e8⟩ := rpure_ok h2
  subst st' M'
  have hmem := List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  simp only [beq_iff_eq] at hpred
  rw [hmi.slots, ← hbase, hX] at hpred
  have hg := hgood id fd hmem
  obtain ⟨bf, p, hbp, hp0, hp4, hp8, hTB, hcode, hlt, hbf4, htr, hen⟩ := link_fun hlink hmem
  rw [hpred] at hbp
  cases hbp
  -- `main`'s return address lies below the trampolines and the text
  have hhalt := Ly.halt.2
  have hfl := hmi.floor
  have hbuf := Ly.buf
  have htb := Ly.tb
  have hCB : c.CB = CB := (link_bases hlink).1
  have hp0' : c.halt < fv.bits t.xlen := by omega
  have hpl : Placed t ctx c fd bf := ⟨hbf4, by omega, hlt, hcode⟩
  have hel := hg.entry_lt
  have htg := hpl.lt hel
  have htg4 := hpl.mod fd.body.entry
  have hp8' : fv.bits t.xlen + 8 < 2 ^ t.xlen := by
    have := hpl.lt hel; unfold nodeAddr at this; omega
  -- the relation at the entry, from a machine state that only differs in `t4`, `ra` and `pc`
  have hfin : ∀ s' : State, s'.mem = s.mem → s'.events = s.events →
      (∀ l < 32, owned l = false → s'.get (reg l) = s.get (reg l)) → s'.get Emit.ra = r →
      s'.pc = nodeAddr t ctx c fd bf fd.body.entry →
      Rel t ctx c B FB top S0 (.run { fd, pc := fd.body.entry, slots := Raw.Regs.init } R stk,
        { M with frames := M.frames + ctx.platform.frame fd.name }) s' := by
    intro s' hm he hr hra hpc
    refine ⟨⟨hmi.slots, hmi.below, hmi.auto, by simp only; unfold room; omega, hmi.low,
        hmi.autoLow, hmi.floor, hmi.fl⟩,
      fun y hy => by rw [hm]; exact hmr y hy, by rw [he]; exact hev,
      .run (e := e) (r := r) (q := q) (hk.mem fun y _ _ => by rw [hm]) hg hpl hel
        (by simp only; rw [hfr]) ⟨fun l hl ho => by rw [hr l hl ho]; exact hrg.regs l hl ho,
          hrg.bnd, hrg.gp, hrg.sp⟩ hpc (fun _ => ⟨htp, hra⟩) (fun h => by simp [closed] at h)⟩
  rcases hca with ⟨rfl, rfl, hpc, hra⟩ | ⟨x, hx, hxo, hRx, hcj, rfl, hpos⟩ | ⟨hcs, hpos⟩
  · -- start-up: at `main`'s trampoline
    obtain ⟨y, hy⟩ := run_tramp H.valid s htr hpc hp0' hp8' htg htg4
    refine ⟨1, _, hy, hfin _ (St.set_mem _ _ _) (St.set_events _ _ _)
      (fun l hl ho => St.get_set_ne (reg_ne_t4 hl ho)) ?_ rfl⟩
    show (s.set Emit.t4 y).get Emit.ra = c.halt
    rw [St.get_set_ne ra_ne_t4, hra]
  · -- at the caller's `jalr`
    have hr8 : s.pc + 4 < 2 ^ t.xlen := by
      rcases hk.bounds.2.2 with ⟨-, -, h0, -⟩ | ⟨-, z, hrt⟩
      · omega
      · have := hrt.2.2.2.1; omega
    have hfx : s.get (reg x) = fv.bits t.xlen := by rw [hrg.regs x hx hxo, hRx]
    have hj : (Rv.lts (cfgOf t ctx c V)).run 1 s =
        .ok { s.set Emit.ra (s.pc + 4) with pc := fv.bits t.xlen } := by
      refine run_one (cfgOf t ctx c V) (by show s.pc ≠ c.halt; omega) hcj (H.valid _ _ hcj) ?_
      simp only [Rv.exec]
      rw [hfx, Int.add_zero, show (cfgOf t ctx c V).xlen = t.xlen from rfl,
        trunc_nat (bits_lt _ _), show fv.bits t.xlen / 2 * 2 = fv.bits t.xlen by omega,
        show ((s.pc : Int) + 4) = ((s.pc + 4 : Nat) : Int) by push_cast; rfl, trunc_nat (by omega)]
      simp only [Rv.jumpTo, hp4, ↓reduceIte]
    obtain ⟨y, hy⟩ := run_tramp H.valid { s.set Emit.ra (s.pc + 4) with pc := fv.bits t.xlen } htr rfl
      hp0' hp8' htg htg4
    refine ⟨2, _, by rw [show (2 : Nat) + 1 = 1 + 2 from rfl, LTS.run_add_ok hj]; exact hy,
      hfin _ ?_ ?_ (fun l hl ho => ?_) ?_ rfl⟩
    · show ((s.set Emit.ra (s.pc + 4)).set Emit.t4 y).mem = _
      rw [St.set_mem, St.set_mem]
    · show ((s.set Emit.ra (s.pc + 4)).set Emit.t4 y).events = _
      rw [St.set_events, St.set_events]
    · show ((s.set Emit.ra (s.pc + 4)).set Emit.t4 y).get (reg l) = _
      rw [St.get_set_ne (reg_ne_t4 hl ho), St.get_set_ne (reg_ne_ra hl ho)]
    · show ((s.set Emit.ra (s.pc + 4)).set Emit.t4 y).get Emit.ra = _
      rw [St.get_set_ne ra_ne_t4, St.get_set_same ra_ne_zero]
  · -- at a call of the function's entry
    rw [hen, Option.getD_some] at hcs
    have hcs : CallsAt c s.pc (nodeAddr t ctx c fd bf fd.body.entry) r := hcs
    have hr4 : r < 2 ^ t.xlen := by
      rcases hk.bounds.2.2 with ⟨-, -, h0, -⟩ | ⟨-, z, hrt⟩
      · rcases hcs with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ <;> omega
      · exact hrt.2.2.2.1
    obtain ⟨n, hrun⟩ := run_callsAt (V := V) H.valid s hcs hpos hr4 htg htg4
    exact ⟨n, _, hrun, hfin _ (St.set_mem _ _ _) (St.set_events _ _ _)
      (fun l hl ho => St.get_set_ne (reg_ne_ra hl ho)) (St.get_set_same (s := s) ra_ne_zero) rfl⟩

end CallState

end safecc.Compiler.EmitProof
