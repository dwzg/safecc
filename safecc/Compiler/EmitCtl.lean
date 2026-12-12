-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.EmitFrame

/-!
# Pass 10, emit: control and frame words

The nodes other than operations, calls and returns: a branch (`cond`)
runs a `beq` and one of the two jumps after it; `jump` and `alloc` move
`sp` (§6.2.4p2); `ldf` and `stf` move a word between a register and the
current frame, which lies below the return addresses.
-/

namespace safecc.Compiler.EmitProof

open safecc.C (Ctx Slot IntKind DataModel CType)
open Rv (Instr Reg State Config trunc asSigned LdOp StOp)
open Sel (ofInt Op)
open SelSim (ofInt_ofNat ofInt_lt)
open Emit (reg owned Linked fixed jmp)
open Stk (Activation)
open StackProof (rbind_ok rpure_ok)

section Line

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Nat → Bool} {B FB top : Nat} {S0 : List Slot}

/-- A node of straight-line instructions `l` and a jump to its successor,
at a node that is neither the prologue nor a release nor a `ret`: the
relation holds at the successor if the state `l` leaves is related to the
source's and leaves the return addresses alone. -/
theorem sim_line (H : Hyp t ctx c) {a : Activation} {R : Raw.Regs} {stk : List Activation}
    {M : Raw.Mem} {s : State} (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s)
    {i : Stk.Instr} {nx : Nat} (hc : a.fd.body.code[a.pc]? = some i)
    (hpro : ∀ k s, i ≠ .op (.alui .add Stk.tp Stk.tp k) s) (hret : Emit.isRet i = false)
    (hrl : ∀ S, Emit.isRelease S i = false) (hnx : nx ∈ Emit.succs i)
    {l : List Instr}
    (he : Emit.trInstr t.xlen (Emit.envOf t ctx) (wb t) a.fd.ret i = l.map fixed ++ [jmp nx])
    (hl : ∀ x ∈ l, simple x = true) (hcln : Clean (cfgOf t ctx c V) s l) {R' sl : Raw.Regs}
    {M' : Raw.Mem} (hmi : MI ctx top S0 M') (hmr : MR ctx FB M' (l.foldl (sexec (cfgOf t ctx c V)) s))
    (hev : (l.foldl (sexec (cfgOf t ctx c V)) s).events =
      safecc.C.Interp.deviceEvents ctx.platform M'.events)
    (hrg : RG t ctx top R' (l.foldl (sexec (cfgOf t ctx c V)) s)) (htp : R' Stk.tp = R Stk.tp)
    (hfr : M'.frames = M.frames)
    (hmem : ∀ y, FB + room ctx ≤ y → (l.foldl (sexec (cfgOf t ctx c V)) s).mem y = s.mem y) :
    ∃ n s', (Rv.lts (cfgOf t ctx c V)).run (n + 1) s = .ok s' ∧
      Rel t ctx c B FB top S0 (.run { a with pc := nx, slots := sl } R' stk, M') s' := by
  obtain ⟨-, -, -, hss⟩ := hrel
  cases hss with
  | run hk hg hp hpc hfr0 hrg0 hspc hcl hop =>
  obtain ⟨hcl0, hsu⟩ := open_of hg hc hpro hret hrl
  obtain ⟨hnx', hclx⟩ := hsu nx hnx
  obtain ⟨htp0, hra⟩ := hop hcl0
  have hrun := run_node (V := V) H.valid hp hc he hnx' hl hcln hspc
  exact ⟨l.length, _, hrun, rel_next hk hg hp hfr0 htp0 hra hnx' hclx hmi hmr hev (hrg.with_pc _)
    htp hfr rfl fun y h1 _ => hmem y h1⟩

theorem sp_lt : Stk.sp < 32 := by decide
theorem sp_owned : owned Stk.sp = false := by decide
theorem sp_ne_gp : Stk.sp ≠ Stk.gp := by decide
theorem sp_ne_tp : Stk.sp ≠ Stk.tp := by decide

end Line

/-! ## The stack pointer -/

section Sp

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Nat → Bool} {B FB top : Nat} {S0 : List Slot}

/-- `sp + n` in the source's words. -/
theorem add_val {X p n : Nat} (h : p + n < 2 ^ X) :
    Sel.AluOp.eval X .add p (ofInt X (n : Int)) = p + n := by
  simp only [Sel.AluOp.eval]
  rw [ofInt_ofNat (by omega), Nat.mod_eq_of_lt h]

/-- `jump` (§6.2.4p2: leaving a block frees its objects): `sp` moves up. -/
theorem sim_jump (H : Hyp t ctx c) {a : Activation} {R : Raw.Regs} {stk : List Activation}
    {M : Raw.Mem} {s : State} (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s) {n nx : Nat}
    (hc : a.fd.body.code[a.pc]? = some (.jump n nx))
    {st' : Stk.State} {M' : Raw.Mem} (h : Stk.step ctx (.run a R stk) M = .ok (st', M')) :
    ∃ n s', (Rv.lts (cfgOf t ctx c V)).run (n + 1) s = .ok s' ∧
      Rel t ctx c B FB top S0 (st', M') s' := by
  simp only [Stk.step, hc] at h
  obtain ⟨R1, M1, h1, h2⟩ := rbind_ok h
  obtain ⟨rfl, rfl⟩ := rpure_ok h2
  obtain ⟨p, hp, hlt, rfl, rfl⟩ := AggProof.free_ok h1
  have hrel' := hrel
  obtain ⟨hmi, hmr, hev, hss⟩ := hrel'
  cases hss with
  | run hk hg hp' hpc hfr hrg hspc hcl hop =>
  have hX := H.xlen
  rw [hX] at hlt
  have hcx : (cfgOf t ctx c V).xlen = t.xlen := rfl
  have hx12 : 12 ≤ (cfgOf t ctx c V).xlen := by rw [hcx]; have := H.x32; omega
  have hspv : s.get (reg Stk.sp) = p := by
    rw [hrg.regs _ sp_lt sp_owned, hp]; exact bits_int (by omega)
  obtain ⟨v1, hv1⟩ := aluImm_spec (cfgOf t ctx c V) hx12 .add (d := reg Stk.sp)
    (reg_ne_t4 sp_lt sp_owned) (n : Int) s (by rw [hspv, hcx]; omega)
  rw [hspv, hcx, add_val hlt] at hv1
  have he : Emit.trInstr t.xlen (Emit.envOf t ctx) (wb t) a.fd.ret (.jump n nx) =
      (Emit.addSp t.xlen (n : Int)).map fixed ++ [jmp nx] := rfl
  have hp4 := hrg.sp p hp
  have hrg' := (hrg.set_t4 v1).set sp_lt sp_owned sp_ne_gp (v := .int (p + n))
    (fun m e => by cases e; omega) (fun _ m e => by cases e; omega)
  rw [bits_int hlt] at hrg'
  refine sim_line H hrel (sl := a.slots) hc (fun _ _ e => by cases e) rfl (fun _ => rfl)
    (by simp [Emit.succs]) he (aluImm_simple _ _ _ _ _)
    (clean_noMem _ _ (addSp_noMem _ _)) ?_ ?_ ?_ ?_ ?_ rfl ?_ <;>
    (try rw [Emit.addSp, hv1])
  · exact ⟨hmi.slots, hmi.below, hmi.auto, hmi.frames, hmi.fns, hmi.low,
      by show max 4096 ctx.platform.floor ≤ p + n; omega, hmi.floor, hmi.fl⟩
  · exact (hmr.set _ _).set _ _
  · rw [St.set_events, St.set_events]; exact hev
  · exact hrg'
  · simp only [Raw.Regs.set, show Stk.tp ≠ Stk.sp by decide, ↓reduceIte]
  · intro y _; rw [St.set_mem, St.set_mem]

/-- `alloc` (§6.2.4p2: entering a block allocates its objects): `sp`
moves down. -/
theorem sim_alloc (H : Hyp t ctx c) {a : Activation} {R : Raw.Regs} {stk : List Activation}
    {M : Raw.Mem} {s : State} (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s) {n nx : Nat}
    (hc : a.fd.body.code[a.pc]? = some (.alloc n nx))
    {st' : Stk.State} {M' : Raw.Mem} (h : Stk.step ctx (.run a R stk) M = .ok (st', M')) :
    ∃ n s', (Rv.lts (cfgOf t ctx c V)).run (n + 1) s = .ok s' ∧
      Rel t ctx c B FB top S0 (st', M') s' := by
  simp only [Stk.step, hc] at h
  obtain ⟨R1, M1, h1, h2⟩ := rbind_ok h
  obtain ⟨rfl, rfl⟩ := rpure_ok h2
  obtain ⟨p, hp, hle, rfl, rfl⟩ := AggProof.alloc_ok h1
  have hrel' := hrel
  obtain ⟨hmi, hmr, hev, hss⟩ := hrel'
  rw [hmi.fl] at hle
  cases hss with
  | run hk hg hp' hpc hfr hrg hspc hcl hop =>
  have hcx : (cfgOf t ctx c V).xlen = t.xlen := rfl
  have hx12 : 12 ≤ (cfgOf t ctx c V).xlen := by rw [hcx]; have := H.x32; omega
  have hplt : p < 2 ^ t.xlen := hrg.bnd _ _ hp
  have hspv : s.get (reg Stk.sp) = p := by
    rw [hrg.regs _ sp_lt sp_owned, hp]; exact bits_int hplt
  obtain ⟨v1, hv1⟩ := aluImm_spec (cfgOf t ctx c V) hx12 .add (d := reg Stk.sp)
    (reg_ne_t4 sp_lt sp_owned) (-(n : Int)) s (by rw [hspv, hcx]; omega)
  have hvn : Sel.AluOp.eval t.xlen .add p (ofInt t.xlen (-(n : Int))) = p - n := by
    have := release_val (X := t.xlen) (e := p - n) (f := n) (by omega)
    rwa [show p - n + n = p by omega] at this
  rw [hspv, hcx, hvn] at hv1
  have he : Emit.trInstr t.xlen (Emit.envOf t ctx) (wb t) a.fd.ret (.alloc n nx) =
      (Emit.addSp t.xlen (-(n : Int))).map fixed ++ [jmp nx] := rfl
  have hrg' := (hrg.set_t4 v1).set sp_lt sp_owned sp_ne_gp (v := .int (p - n))
    (fun m e => by cases e; omega) (fun _ m e => by cases e; omega)
  rw [bits_int (by omega)] at hrg'
  refine sim_line H hrel (sl := a.slots) hc (fun _ _ e => by cases e) rfl (fun _ => rfl)
    (by simp [Emit.succs]) he (aluImm_simple _ _ _ _ _)
    (clean_noMem _ _ (addSp_noMem _ _)) ?_ ?_ ?_ ?_ ?_ rfl ?_ <;>
    (try rw [Emit.addSp, hv1])
  · exact ⟨hmi.slots, hmi.below, hmi.auto, hmi.frames, hmi.fns, hmi.low,
      by show max 4096 ctx.platform.floor ≤ p - n; omega, hmi.floor, hmi.fl⟩
  · exact (hmr.set _ _).set _ _
  · rw [St.set_events, St.set_events]; exact hev
  · exact hrg'
  · simp only [Raw.Regs.set, show Stk.tp ≠ Stk.sp by decide, ↓reduceIte]
  · intro y _; rw [St.set_mem, St.set_mem]

end Sp

/-! ## Frame words -/

section Fw

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Nat → Bool} {B FB top : Nat} {S0 : List Slot}

theorem instrOk_ldf {X : Nat} {dm : DataModel} {B : Nat} {S : Int} {en : Bool} {d : Nat}
    {off : Int} {nx : Nat} (h : Emit.instrOk X dm B S en (.ldf d off nx) = true) :
    d < 32 ∧ owned d = false ∧ d ≠ Stk.tp ∧ d ≠ Stk.gp ∧ -S ≤ off ∧
      off + dm.sizeofPointer ≤ 0 := by
  have hr := instrOk_regs h (l := d) (by simp [Emit.regs])
  unfold Emit.instrOk at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Emit.inFrame, decide_eq_true_eq] at h
  exact ⟨hr.1, hr.2, h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2⟩

theorem instrOk_stf {X : Nat} {dm : DataModel} {B : Nat} {S : Int} {en : Bool} {x : Nat}
    {off : Int} {nx : Nat} (h : Emit.instrOk X dm B S en (.stf off x nx) = true) :
    x < 32 ∧ owned x = false ∧ -S ≤ off ∧ off + dm.sizeofPointer ≤ 0 := by
  have hr := instrOk_regs h (l := x) (by simp [Emit.regs])
  unfold Emit.instrOk at h
  simp only [Bool.and_eq_true, Emit.inFrame, decide_eq_true_eq] at h
  exact ⟨hr.1, hr.2, h.2.1, h.2.2⟩

/-- Where the frame lies: from its suspended activations' end `e` up, below
the return addresses. -/
theorem frame_bounds (L : Lay t ctx c V B FB top) {a : Activation} {M : Raw.Mem}
    {s : State} {e r q : Nat} {stk : List Activation} (hk : SK t ctx c B FB s e r q stk)
    (hg : Good t ctx B a.fd) (hmi : MI ctx top S0 M)
    (hfr : M.frames = q + ctx.platform.frame a.fd.name) :
    FB ≤ e ∧ e + fsz a.fd ≤ FB + room ctx ∧ e + fsz a.fd + room ctx < 2 ^ t.xlen := by
  obtain ⟨hFe, heq, -⟩ := hk.bounds
  have hfrm := hmi.frames
  rw [hfr] at hfrm
  obtain ⟨-, hWF⟩ := hg.wb_le
  have hfit := L.fit
  unfold room at hfit hfrm ⊢
  omega

/-- A word of the frame that ends at `e + f`, at offset `off`. -/
theorem frame_addr {X e f W : Nat} {off : Int} (hlo : -(f : Int) ≤ off) (hhi : off + W ≤ 0)
    (hx : e + f < 2 ^ X) :
    ∃ A, ofInt X (((e + f : Nat) : Int) + off) = A ∧ e ≤ A ∧ A + W ≤ e + f := by
  have hzl : ((e + f : Nat) : Int) + off < (2 : Int) ^ X := by
    have : ((e + f : Nat) : Int) < ((2 ^ X : Nat) : Int) := by exact_mod_cast hx
    push_cast at this; omega
  refine ⟨(((e + f : Nat) : Int) + off).toNat, ?_, by omega, by omega⟩
  unfold ofInt
  rw [Int.emod_eq_of_lt (by omega) hzl]

/-- `ldf` (§6.2.4p6: an object of the function's automatic storage): a
word of the frame comes to a register. -/
theorem sim_ldf (H : Hyp t ctx c) (ht : t ∈ safecc.Target.all) (L : Lay t ctx c V B FB top)
    {a : Activation} {R : Raw.Regs} {stk : List Activation} {M : Raw.Mem} {s : State}
    (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s) {d : Nat} {off : Int} {nx : Nat}
    (hc : a.fd.body.code[a.pc]? = some (.ldf d off nx))
    {st' : Stk.State} {M' : Raw.Mem} (h : Stk.step ctx (.run a R stk) M = .ok (st', M')) :
    ∃ n s', (Rv.lts (cfgOf t ctx c V)).run (n + 1) s = .ok s' ∧
      Rel t ctx c B FB top S0 (st', M') s' := by
  have hrel' := hrel
  obtain ⟨hmi, hmr, hev, hss⟩ := hrel'
  cases hss with
  | @run _ _ _ e r q bf hk hg hp hpc hfr hrg hspc hcl hop =>
  obtain ⟨hcl0, -⟩ := open_of hg hc (fun _ _ e => by cases e) rfl (fun _ => rfl)
  obtain ⟨htpe, -⟩ := hop hcl0
  obtain ⟨S, hS, hsz, hok, -⟩ := hg.node hc
  obtain ⟨S', hS', -, -, -, hSnn⟩ := hg.frame
  rw [hS] at hS'; cases hS'
  obtain ⟨hd, hdo, hdtp, hdgp, hlo, hhi⟩ := instrOk_ldf hok
  have hSf : S = ((fsz a.fd : Nat) : Int) := by rw [hsz]; exact hSnn.symm
  obtain ⟨hFe, hef, he2⟩ := frame_bounds L hk hg hmi hfr
  have hX := H.xlen
  have hwb := H.wbx
  have hW : (Stk.wordBytes ctx) = wb t := by unfold Stk.wordBytes; rw [H.dm]
  change off + (wb t : Int) ≤ 0 at hhi
  -- the word's address
  obtain ⟨A, hAo, hAe, hA1⟩ := frame_addr (X := t.xlen) (e := e) (f := fsz a.fd) (W := wb t)
    (by rw [hSf] at hlo; exact hlo) hhi (by omega)
  have hfa : Stk.frameAddr ctx (Raw.view R a.slots) off = pure A := by
    unfold Stk.frameAddr
    rw [view_low tp_lt, htpe]
    simp only [Raw.Val.isWord, ↓reduceIte]
    rw [hX, bits_int (by omega), hAo]
  -- the source
  simp only [Stk.step, hc] at h
  obtain ⟨ad, M1, h1, h2⟩ := rbind_ok h
  rw [hfa] at h1
  obtain ⟨e1, e2⟩ := rpure_ok h1
  subst ad M1
  obtain ⟨x0, M2, h3, h4⟩ := rbind_ok h2
  rw [show (get : Raw.Act Raw.Mem) M = .ok (M, M) from rfl] at h3
  simp only [Except.ok.injEq, Prod.mk.injEq] at h3
  obtain ⟨e3, e4⟩ := h3
  subst x0 M2
  obtain ⟨e5, e6⟩ := rpure_ok h4
  subst st' M'
  rw [hW]
  have hwr : ∀ v, Raw.write R a.slots d v = (R.set d v, a.slots) := fun v => by
    simp [Raw.write, hd]
  rw [hwr]
  -- the machine
  have hcx : (cfgOf t ctx c V).xlen = t.xlen := rfl
  have hWp : 0 < wb t := by have := H.x32; omega
  have htpv : s.get (reg Stk.tp) = e + fsz a.fd := by
    rw [hrg.regs _ tp_lt tp_owned, htpe]; exact bits_int (by omega)
  obtain ⟨x, r', i, hfold, haddr⟩ := withOff_spec (cfgOf t ctx c V) (reg_ne_t4 tp_lt tp_owned)
    off (fun r i => .load (Emit.ldw t.xlen) (reg d) r i) s
  rw [hcx] at hfold haddr
  have hA' : trunc t.xlen ((s.set Emit.t4 x).get r' + i) = A := by
    rw [haddr, htpv]; exact hAo
  have hnd : safecc.C.Interp.inDevice ctx.platform A (Emit.ldw t.xlen).bytes = false := by
    rw [(word_ops ht).2.1]; exact L.not_dev' (by unfold room at *; omega) hWp
      (by have := hmi.floor; have := L.buf; omega)
  have hrd : (s.set Emit.t4 x).read A (wb t) = M.read A (wb t) := by
    rw [read_set]
    exact hmr.read (by omega) (fun k hk => hmi.clear_high (by have := L.buf; omega))
  have hlt : safecc.C.Mem.leValue (M.read A (wb t)) < 2 ^ t.xlen := by
    have := leValue_read_lt M A (wb t); rwa [hwb] at this
  have hs : (Emit.withOff t.xlen (reg Stk.tp) off
      fun r i => .load (Emit.ldw t.xlen) (reg d) r i).foldl (sexec (cfgOf t ctx c V)) s =
      (s.set Emit.t4 x).set (reg d) (safecc.C.Mem.leValue (M.read A (wb t))) := by
    rw [hfold]
    simp only [sexec]
    rw [hcx, hA']
    unfold Rv.loadBytes
    rw [show (cfgOf t ctx c V).platform = ctx.platform from rfl, hnd]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [(word_ops ht).2.1, hrd, (word_ops ht).2.2 _ hlt]
  have he : Emit.trInstr t.xlen (Emit.envOf t ctx) (wb t) a.fd.ret (.ldf d off nx) =
      (Emit.withOff t.xlen (reg Stk.tp) off
        fun r i => .load (Emit.ldw t.xlen) (reg d) r i).map fixed ++ [jmp nx] := rfl
  have hb : Bnd t.xlen (.int (safecc.C.Mem.leValue (M.read A (wb t)))) :=
    fun n e' => by cases e'; exact hlt
  have hdsp : d ≠ Stk.sp := by
    have := instrOk_keepsSp hok
    simpa [Emit.keepsSp] using this
  have hrg' := (hrg.set_t4 x).set hd hdo hdgp hb (fun e => absurd e hdsp)
  rw [bits_int hlt] at hrg'
  have hcln : Clean (cfgOf t ctx c V) s (Emit.withOff t.xlen (reg Stk.tp) off
      fun r i => .load (Emit.ldw t.xlen) (reg d) r i) := by
    refine withOff_clean (cfgOf t ctx c V) (reg_ne_t4 tp_lt tp_owned) _ _ _ fun x' r'' i' h => ?_
    show accessOk (cfgOf t ctx c V) false (trunc (cfgOf t ctx c V).xlen
      ((s.set Emit.t4 x').get r'' + i')) (Emit.ldw t.xlen).bytes
    rw [h, hcx, ← haddr, hA', (word_ops ht).2.1]
    exact load_ok L fun k hk =>
      ⟨by have := hmi.floor; have := L.buf; omega, by unfold room at *; omega⟩
  refine sim_line H hrel (sl := a.slots) hc (fun _ _ e => by cases e) rfl (fun _ => rfl)
    (by simp [Emit.succs]) he (withOff_simple _ _ _ _ fun _ _ => rfl)
    hcln hmi ?_ ?_ ?_ ?_ rfl ?_ <;>
    (try rw [hs])
  · exact (hmr.set _ _).set _ _
  · rw [St.set_events, St.set_events]; exact hev
  · exact hrg'
  · simp only [Raw.Regs.set, show Stk.tp ≠ d from Ne.symm hdtp, ↓reduceIte]
  · intro y _; rw [St.set_mem, St.set_mem]

/-- `stf` (§6.2.4p6: an object of the function's automatic storage): a
register's word goes to the frame, below the return addresses. -/
theorem sim_stf (H : Hyp t ctx c) (ht : t ∈ safecc.Target.all) (L : Lay t ctx c V B FB top)
    {a : Activation} {R : Raw.Regs} {stk : List Activation} {M : Raw.Mem} {s : State}
    (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s) {x : Nat} {off : Int} {nx : Nat}
    (hc : a.fd.body.code[a.pc]? = some (.stf off x nx))
    {st' : Stk.State} {M' : Raw.Mem} (h : Stk.step ctx (.run a R stk) M = .ok (st', M')) :
    ∃ n s', (Rv.lts (cfgOf t ctx c V)).run (n + 1) s = .ok s' ∧
      Rel t ctx c B FB top S0 (st', M') s' := by
  have hrel' := hrel
  obtain ⟨hmi, hmr, hev, hss⟩ := hrel'
  cases hss with
  | @run _ _ _ e r q bf hk hg hp hpc hfr hrg hspc hcl hop =>
  obtain ⟨hcl0, -⟩ := open_of hg hc (fun _ _ e => by cases e) rfl (fun _ => rfl)
  obtain ⟨htpe, -⟩ := hop hcl0
  obtain ⟨S, hS, hsz, hok, -⟩ := hg.node hc
  obtain ⟨S', hS', -, -, -, hSnn⟩ := hg.frame
  rw [hS] at hS'; cases hS'
  obtain ⟨hx, hxo, hlo, hhi⟩ := instrOk_stf hok
  have hSf : S = ((fsz a.fd : Nat) : Int) := by rw [hsz]; exact hSnn.symm
  obtain ⟨hFe, hef, he2⟩ := frame_bounds L hk hg hmi hfr
  have hX := H.xlen
  have hW : (Stk.wordBytes ctx) = wb t := by unfold Stk.wordBytes; rw [H.dm]
  change off + (wb t : Int) ≤ 0 at hhi
  obtain ⟨A, hAo, hAe, hA1⟩ := frame_addr (X := t.xlen) (e := e) (f := fsz a.fd) (W := wb t)
    (by rw [hSf] at hlo; exact hlo) hhi (by omega)
  have hfa : Stk.frameAddr ctx (Raw.view R a.slots) off = pure A := by
    unfold Stk.frameAddr
    rw [view_low tp_lt, htpe]
    simp only [Raw.Val.isWord, ↓reduceIte]
    rw [hX, bits_int (by omega), hAo]
  -- the source
  simp only [Stk.step, hc] at h
  obtain ⟨ad, M1, h1, h2⟩ := rbind_ok h
  rw [hfa] at h1
  obtain ⟨e1, e2⟩ := rpure_ok h1
  subst ad M1
  obtain ⟨u0, M2, h3, h4⟩ := rbind_ok h2
  change Except.ok ((), _) = _ at h3
  simp only [Except.ok.injEq, Prod.mk.injEq] at h3
  obtain ⟨-, e4⟩ := h3
  subst M2
  obtain ⟨e5, e6⟩ := rpure_ok h4
  subst st' M'
  rw [hW, hX, view_low hx]
  -- the machine
  have hcx : (cfgOf t ctx c V).xlen = t.xlen := rfl
  have hwb := H.wbx
  have hWp : 0 < wb t := by have := H.x32; omega
  have htpv : s.get (reg Stk.tp) = e + fsz a.fd := by
    rw [hrg.regs _ tp_lt tp_owned, htpe]; exact bits_int (by omega)
  obtain ⟨y, r', i, hfold, haddr⟩ := withOff_spec (cfgOf t ctx c V) (reg_ne_t4 tp_lt tp_owned)
    off (fun r i => .store (Emit.stw t.xlen) r (reg x) i) s
  rw [hcx] at hfold haddr
  have hA' : trunc t.xlen ((s.set Emit.t4 y).get r' + i) = A := by
    rw [haddr, htpv]; exact hAo
  have hnd : safecc.C.Interp.inDevice (cfgOf t ctx c V).platform A (Emit.stw t.xlen).bytes =
      false := by
    rw [(word_ops ht).1]; exact L.not_dev' (by unfold room at *; omega) hWp
      (by have := hmi.floor; have := L.buf; omega)
  have hs : (Emit.withOff t.xlen (reg Stk.tp) off
      fun r i => .store (Emit.stw t.xlen) r (reg x) i).foldl (sexec (cfgOf t ctx c V)) s =
      (s.set Emit.t4 y).write A (safecc.C.Mem.leBytes (wb t) ((R x).bits t.xlen)) := by
    rw [hfold]
    simp only [sexec]
    rw [hcx, hA', storeBytes_low (cfgOf t ctx c V) _ _ hnd, St.get_set_ne (reg_ne_t4 hx hxo),
      hrg.regs x hx hxo, (word_ops ht).1, leBytes_mod]
  have he : Emit.trInstr t.xlen (Emit.envOf t ctx) (wb t) a.fd.ret (.stf off x nx) =
      (Emit.withOff t.xlen (reg Stk.tp) off
        fun r i => .store (Emit.stw t.xlen) r (reg x) i).map fixed ++ [jmp nx] := rfl
  have hcln : Clean (cfgOf t ctx c V) s (Emit.withOff t.xlen (reg Stk.tp) off
      fun r i => .store (Emit.stw t.xlen) r (reg x) i) := by
    refine withOff_clean (cfgOf t ctx c V) (reg_ne_t4 tp_lt tp_owned) _ _ _ fun y' r i h => ?_
    show accessOk (cfgOf t ctx c V) true
      (trunc (cfgOf t ctx c V).xlen ((s.set Emit.t4 y').get r + i)) (Emit.stw t.xlen).bytes
    rw [h, hcx, ← haddr, hA', (word_ops ht).1]
    exact store_ok H L fun k hk =>
      ⟨⟨by have := hmi.floor; have := L.buf; omega, by unfold room at *; omega⟩,
        hmi.clear_high (by have := L.buf; omega)⟩
  refine sim_line H hrel (sl := a.slots) hc (fun _ _ e => by cases e) rfl (fun _ => rfl)
    (by simp [Emit.succs]) he (withOff_simple _ _ _ _ fun _ _ => rfl) hcln (hmi.write _ _) ?_ ?_
    ?_ rfl rfl ?_ <;> (try rw [hs])
  · exact (hmr.set _ _).write _ _
  · show (s.set Emit.t4 y).events = safecc.C.Interp.deviceEvents ctx.platform M.events
    rw [St.set_events]; exact hev
  · exact (hrg.set_t4 y).write _ _
  · intro y' hy'
    rw [write_mem_out _ _ (by rw [safecc.C.Mem.leBytes_length]; omega), St.set_mem]

end Fw

/-! ## Branches -/

section Cond

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Nat → Bool} {B FB top : Nat} {S0 : List Slot}

/-- The machine at the `j`-th of a node's trailing jumps `rest`, after
the node's straight-line code `l`, jumps to the successor. -/
theorem run_rest (H : Hyp t ctx c) {f : Stk.FunDef} {bf n : Nat} {i : Stk.Instr}
    (hp : Placed t ctx c f bf) (hi : f.body.code[n]? = some i) {rest : List Emit.Item}
    (he : Emit.trInstr t.xlen (Emit.envOf t ctx) (wb t) f.ret i = rest)
    {j s' : Nat} (hj : j < rest.length) (hrj : rest[j] = jmp s') (hs' : s' < f.body.code.size)
    (s : State) (hpc : s.pc = nodeAddr t ctx f bf n + 4 * j) :
    (Rv.lts (cfgOf t ctx c V)).run 1 s = .ok { s with pc := nodeAddr t ctx f bf s' } := by
  obtain ⟨-, hrest⟩ := placed_items (V := V) (l := []) H.valid hp hi (by rw [he]; rfl)
  obtain ⟨hc, -⟩ := hrest j hj
  simp only [List.length_nil, Nat.zero_add, hrj] at hc
  refine run_jmp H.valid hp hs' (by rw [hpc]; exact hc) ?_
  rw [hpc]; have := hp.pos n; omega

/-- `cond` (§6.8.4.1p2: the first substatement runs if the controlling
expression compares unequal to 0, the second otherwise): a `beq` against
`zero` skips to the second jump. -/
theorem sim_cond (H : Hyp t ctx c) {a : Activation} {R : Raw.Regs} {stk : List Activation}
    {M : Raw.Mem} {s : State} (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s)
    {u s1 s2 : Nat} (hc : a.fd.body.code[a.pc]? = some (.cond u s1 s2))
    {st' : Stk.State} {M' : Raw.Mem} (h : Stk.step ctx (.run a R stk) M = .ok (st', M')) :
    ∃ n s', (Rv.lts (cfgOf t ctx c V)).run (n + 1) s = .ok s' ∧
      Rel t ctx c B FB top S0 (st', M') s' := by
  have hrel' := hrel
  obtain ⟨hmi, hmr, hev, hss⟩ := hrel'
  cases hss with
  | @run _ _ _ e r q bf hk hg hp hpc hfr hrg hspc hcl hop =>
  obtain ⟨hcl0, hsu⟩ := open_of hg hc (fun _ _ e => by cases e) rfl (fun _ => rfl)
  obtain ⟨htp0, hra⟩ := hop hcl0
  obtain ⟨S, -, -, hok, -⟩ := hg.node hc
  obtain ⟨hu, huo⟩ := instrOk_regs hok (l := u) (by simp [Emit.regs])
  simp only [Stk.step, hc, view_low hu] at h
  split at h
  case isFalse => cases h
  obtain ⟨e1, e2⟩ := rpure_ok h
  subst st' M'
  rw [H.xlen]
  have he : Emit.trInstr t.xlen (Emit.envOf t ctx) (wb t) a.fd.ret (.cond u s1 s2) =
      [fixed (.branch .beq (reg u) Emit.zero 8), jmp s1, jmp s2] := rfl
  obtain ⟨-, hrest⟩ := placed_items (V := V) (l := []) H.valid hp hc (by rw [he]; rfl)
  obtain ⟨hc0, hb0⟩ := hrest 0 (by simp)
  obtain ⟨-, hb2⟩ := hrest 2 (by simp)
  simp only [List.length_nil, Nat.zero_add, Nat.mul_zero, Nat.add_zero] at hc0 hb0 hb2
  have hc0' : c.code (nodeAddr t ctx a.fd bf a.pc) = some (.branch .beq (reg u) Emit.zero 8) := hc0
  have hpos := hp.pos a.pc
  have hget : s.get (reg u) = (R u).bits t.xlen := hrg.regs u hu huo
  -- the branch
  have hbr : ∀ p, (p = if (R u).bits t.xlen = 0 then 8 else 4) →
      (Rv.lts (cfgOf t ctx c V)).run 1 s = .ok { s with pc := nodeAddr t ctx a.fd bf a.pc + p } := by
    intro p hp'
    refine run_one (cfgOf t ctx c V) (by show s.pc ≠ c.halt; omega) (by rw [hspc]; exact hc0')
      (H.valid _ _ hc0') ?_
    simp only [Rv.exec, Rv.BrOp.taken, hget, Emit.zero, St.get_zero, hspc]
    by_cases hz : (R u).bits t.xlen = 0
    · simp only [hz, ↓reduceIte] at hp' ⊢
      subst hp'
      simp only [beq_self_eq_true, ↓reduceIte, Rv.jumpTo]
      rw [show ((nodeAddr t ctx a.fd bf a.pc : Nat) : Int) + 8 =
        ((nodeAddr t ctx a.fd bf a.pc + 8 : Nat) : Int) by push_cast; rfl,
        show (cfgOf t ctx c V).xlen = t.xlen from rfl, trunc_nat (by omega)]
      have := hp.mod a.pc
      simp only [show (nodeAddr t ctx a.fd bf a.pc + 8) % 4 = 0 by omega, ↓reduceIte]
    · simp only [hz, ↓reduceIte] at hp' ⊢
      subst hp'
      simp only [show ((R u).bits t.xlen == 0) = false by simpa using hz, Bool.false_eq_true,
        ↓reduceIte]
      rw [show ((nodeAddr t ctx a.fd bf a.pc : Nat) : Int) + 4 =
        ((nodeAddr t ctx a.fd bf a.pc + 4 : Nat) : Int) by push_cast; rfl,
        show (cfgOf t ctx c V).xlen = t.xlen from rfl, trunc_nat (by omega)]
  -- the jump
  have hfin : ∀ nx ∈ Emit.succs (.cond u s1 s2), ∀ s' : State,
      (Rv.lts (cfgOf t ctx c V)).run 1 s = .ok s' →
      (∀ y, s'.mem y = s.mem y) → s'.events = s.events → s'.regs = s.regs →
      ∀ j, j < 3 → [fixed (.branch .beq (reg u) Emit.zero 8), jmp s1, jmp s2][j]! = jmp nx →
        s'.pc = nodeAddr t ctx a.fd bf a.pc + 4 * j →
        ∃ n s'', (Rv.lts (cfgOf t ctx c V)).run (n + 1) s = .ok s'' ∧
          Rel t ctx c B FB top S0 (.run { a with pc := nx } R stk, M) s'' := by
    intro nx hnx s' h1 hm hev' hrg' j hj hjx hpc'
    obtain ⟨hnx', hclx⟩ := hsu nx hnx
    refine ⟨1, { s' with pc := nodeAddr t ctx a.fd bf nx }, ?_, ?_⟩
    · rw [show (1 : Nat) + 1 = 1 + 1 from rfl, LTS.run_add_ok h1]
      refine run_rest H hp hc he (j := j) (by simpa using hj) ?_ hnx' s' hpc'
      rw [← hjx]; simp [hj]
    · refine rel_next hk hg hp hfr htp0 hra hnx' hclx hmi (fun y hy hcy => by
        show s'.mem y = _; rw [hm]; exact hmr y hy hcy) (by show s'.events = _; rw [hev']; exact hev)
        ((hrg.of_regs hrg').with_pc _) rfl rfl rfl (fun y _ _ => by show s'.mem y = _; rw [hm])
  by_cases hz : (R u).bits t.xlen = 0
  · have h1 := hbr 8 (by simp [hz])
    simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact hfin s2 (by simp [Emit.succs]) _ h1 (fun _ => rfl) rfl rfl 2 (by decide) rfl rfl
  · have h1 := hbr 4 (by simp [hz])
    simp only [show ((R u).bits t.xlen != 0) = true by simpa using hz, ↓reduceIte]
    exact hfin s1 (by simp [Emit.succs]) _ h1 (fun _ => rfl) rfl rfl 1 (by decide) rfl rfl

end Cond

/-! ## Jump tables -/

section Table

variable {t : safecc.Target} {ctx : Ctx Stk.Graph} {c : Linked} {V : Nat → Bool} {B FB top : Nat} {S0 : List Slot}

/-- Items `its` of function `f`, placed at `bf`, lie from address `p`. -/
def ItemsAt (t : safecc.Target) (ctx : Ctx Stk.Graph) (c : Linked) (f : Stk.FunDef) (bf p : Nat)
    (its : List Emit.Item) : Prop :=
  ∀ j (hj : j < its.length), c.code (p + 4 * j) = some (its[j] (nodeAddr t ctx f bf) (p + 4 * j)) ∧
    p + 4 * j + 4 < 2 ^ t.xlen

theorem ItemsAt.drop {f : Stk.FunDef} {bf p : Nat} {xs ys : List Emit.Item}
    (h : ItemsAt t ctx c f bf p (xs ++ ys)) : ItemsAt t ctx c f bf (p + 4 * xs.length) ys := by
  intro j hj
  have := h (xs.length + j) (by simp; omega)
  have e : (xs ++ ys)[xs.length + j]'(by simp; omega) = ys[j] := by
    rw [List.getElem_append_right (by omega)]; simp
  rw [e] at this
  rw [show p + 4 * xs.length + 4 * j = p + 4 * (xs.length + j) by omega]
  exact this

theorem ItemsAt.fixed (H : Hyp t ctx c) {f : Stk.FunDef} {bf p : Nat} {l : List Instr}
    {ys : List Emit.Item} (h : ItemsAt t ctx c f bf p (l.map fixed ++ ys)) :
    At (cfgOf t ctx c V) p l := by
  intro j hj
  have := (h j (by simp; omega)).1
  rw [List.getElem_append_left (by simpa using hj)] at this
  simp only [List.getElem_map] at this
  exact ⟨this, H.valid _ _ this⟩

/-- The chain of a jump table's cases. -/
abbrev chain (X u : Nat) (cs : List (Nat × Nat)) : List Emit.Item :=
  cs.flatMap fun (k, s) => (Emit.li X Emit.t4 k).map fixed ++
    [fixed (.branch .bne (reg u) Emit.t4 8), jmp s]

theorem lookup_mem {b v : Nat} : ∀ {cs : List (Nat × Nat)}, cs.lookup b = some v → v ∈ cs.map (·.2)
  | [], h => by cases h
  | (k, w) :: cs, h => by
    simp only [List.lookup] at h
    split at h
    · cases h; simp
    · simp [lookup_mem h]

/-- The chain from case list `cs` on jumps where the source does: to the
first case whose value is `u`'s, else to the default; `t4` changes. -/
theorem run_chain (H : Hyp t ctx c) {f : Stk.FunDef} {bf : Nat} (hp : Placed t ctx c f bf)
    {u dflt b : Nat} (hu : reg u ≠ Emit.t4) (hdf : dflt < f.body.code.size) :
    ∀ (cs : List (Nat × Nat)) (s : State),
      ItemsAt t ctx c f bf s.pc (chain t.xlen u cs ++ [jmp dflt]) →
      (∀ k ∈ cs, k.1 < 2 ^ t.xlen ∧ k.2 < f.body.code.size) → s.get (reg u) = b →
      c.halt < s.pc → s.pc % 4 = 0 →
      ∃ n x, (Rv.lts (cfgOf t ctx c V)).run (n + 1) s =
        .ok { s.set Emit.t4 x with pc := nodeAddr t ctx f bf ((cs.lookup b).getD dflt) }
  | [], s, hi, _, _, hpos, _ => by
    obtain ⟨hc, -⟩ := hi 0 (by simp)
    simp only [Nat.mul_zero, Nat.add_zero] at hc
    refine ⟨0, s.get Emit.t4, ?_⟩
    rw [set_t4_self]
    exact run_jmp H.valid hp hdf hc hpos
  | (k, sk) :: cs, s, hi, hcs, hb, hpos, hal => by
    obtain ⟨hk, hsk⟩ := hcs (k, sk) (by simp)
    have hi' : ItemsAt t ctx c f bf s.pc ((Emit.li t.xlen Emit.t4 k).map fixed ++
        ([fixed (.branch .bne (reg u) Emit.t4 8), jmp sk] ++ (chain t.xlen u cs ++ [jmp dflt]))) := by
      simpa [chain, List.append_assoc] using hi
    have hat := (ItemsAt.fixed (V := V) H hi')
    have hlt := (hi'.drop 0 (by simp)).2
    simp only [List.length_map, Nat.mul_zero, Nat.add_zero] at hlt
    have h1 := run_seq (cfgOf t ctx c V) _ s hat (li_simple _ _ _) (clean_noMem _ _ (li_noMem _ _ _))
      (by show _ < 2 ^ t.xlen; omega) (by show c.halt < s.pc; exact hpos)
    have hcx : (cfgOf t ctx c V).xlen = t.xlen := rfl
    rw [show (Emit.li t.xlen Emit.t4 k) = Emit.li (cfgOf t ctx c V).xlen Emit.t4 k from rfl,
      li_spec (cfgOf t ctx c V) t4_ne_zero, hcx, Nat.mod_eq_of_lt hk] at h1
    have hi2 := hi'.drop
    rw [List.length_map] at hi2
    generalize hL : (Emit.li t.xlen Emit.t4 k).length = L at h1 hi2
    obtain ⟨hcb, hbb⟩ := hi2 0 (by simp)
    obtain ⟨hcj, hbj⟩ := hi2 1 (by simp)
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hcb hbb hcj hbj
    have hcb' : c.code (s.pc + 4 * L) = some (.branch .bne (reg u) Emit.t4 8) := hcb
    have hub : (s.set Emit.t4 k).get (reg u) = b := by rw [St.get_set_ne hu, hb]
    have hkk : (s.set Emit.t4 k).get Emit.t4 = k := St.get_set_same t4_ne_zero
    by_cases hbk : b = k
    · -- this case: fall through to its jump
      subst hbk
      have h2 : (Rv.lts (cfgOf t ctx c V)).run 1 { s.set Emit.t4 b with pc := s.pc + 4 * L } =
          .ok { s.set Emit.t4 b with pc := s.pc + 4 * L + 4 } := by
        refine run_one (cfgOf t ctx c V) (by show s.pc + 4 * L ≠ c.halt; omega) hcb'
          (H.valid _ _ hcb') ?_
        show Rv.exec (cfgOf t ctx c V) { s.set Emit.t4 b with pc := s.pc + 4 * L } _ = _
        simp only [Rv.exec, Rv.BrOp.taken]
        rw [show ({ s.set Emit.t4 b with pc := s.pc + 4 * L } : State).get (reg u) = b from hub,
          show ({ s.set Emit.t4 b with pc := s.pc + 4 * L } : State).get Emit.t4 = b from hkk]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [show ((s.pc + 4 * L : Nat) : Int) + 4 = ((s.pc + 4 * L + 4 : Nat) : Int) by
          push_cast; rfl, hcx, trunc_nat (by omega)]
      have h3 := run_jmp (V := V) H.valid hp hsk (s := { s.set Emit.t4 b with pc := s.pc + 4 * L + 4 })
        (by show c.code (s.pc + 4 * L + 4) = _; exact hcj)
        (by show c.halt < s.pc + 4 * L + 4; omega)
      refine ⟨L + 1, b, ?_⟩
      rw [show L + 1 + 1 = L + (1 + 1) by omega, LTS.run_add_ok h1, LTS.run_add_ok h2, h3]
      simp [List.lookup]
    · -- another case: skip to the next
      have h2 : (Rv.lts (cfgOf t ctx c V)).run 1 { s.set Emit.t4 k with pc := s.pc + 4 * L } =
          .ok { s.set Emit.t4 k with pc := s.pc + 4 * L + 8 } := by
        refine run_one (cfgOf t ctx c V) (by show s.pc + 4 * L ≠ c.halt; omega) hcb'
          (H.valid _ _ hcb') ?_
        show Rv.exec (cfgOf t ctx c V) { s.set Emit.t4 k with pc := s.pc + 4 * L } _ = _
        simp only [Rv.exec, Rv.BrOp.taken]
        rw [show ({ s.set Emit.t4 k with pc := s.pc + 4 * L } : State).get (reg u) = b from hub,
          show ({ s.set Emit.t4 k with pc := s.pc + 4 * L } : State).get Emit.t4 = k from hkk]
        simp only [show (b != k) = true by simpa using hbk, ↓reduceIte, Rv.jumpTo]
        have hb2 := (hi2 2 (by simp)).2
        rw [show ((s.pc + 4 * L : Nat) : Int) + 8 = ((s.pc + 4 * L + 8 : Nat) : Int) by
          push_cast; rfl, hcx, trunc_nat (by omega)]
        simp only [show (s.pc + 4 * L + 8) % 4 = 0 by omega, ↓reduceIte]
      have hi3 := hi2.drop (xs := [fixed (.branch .bne (reg u) Emit.t4 8), jmp sk])
      simp only [List.length_cons, List.length_nil] at hi3
      obtain ⟨n, x, h3⟩ := run_chain H hp hu hdf cs { s.set Emit.t4 k with pc := s.pc + 4 * L + 8 }
        (by show ItemsAt t ctx c f bf (s.pc + 4 * L + 8) _
            rw [show s.pc + 4 * L + 8 = s.pc + 4 * L + 4 * (0 + 1 + 1) by omega]; exact hi3)
        (fun k hk => hcs k (by simp [hk])) hub (by show c.halt < s.pc + 4 * L + 8; omega)
        (by show (s.pc + 4 * L + 8) % 4 = 0; omega)
      refine ⟨L + 1 + n, x, ?_⟩
      rw [show L + 1 + n + 1 = L + (1 + (n + 1)) by omega, LTS.run_add_ok h1, LTS.run_add_ok h2,
        h3]
      simp only [List.lookup, show (b == k) = false by simpa using hbk]
      simp only [St.set_with_pc, St.set_set_same]

/-- `jumpTable` (§6.8.4.2p5: control jumps to the case whose value is the
controlling expression's, else to the default): each case loads its value
in `t4` and branches past its jump unless the values are equal. -/
theorem sim_jumpTable (H : Hyp t ctx c) {a : Activation} {R : Raw.Regs} {stk : List Activation}
    {M : Raw.Mem} {s : State} (hrel : Rel t ctx c B FB top S0 (.run a R stk, M) s)
    {u dflt : Nat} {cases : List (Nat × Nat)}
    (hc : a.fd.body.code[a.pc]? = some (.jumpTable u cases dflt))
    {st' : Stk.State} {M' : Raw.Mem} (h : Stk.step ctx (.run a R stk) M = .ok (st', M')) :
    ∃ n s', (Rv.lts (cfgOf t ctx c V)).run (n + 1) s = .ok s' ∧
      Rel t ctx c B FB top S0 (st', M') s' := by
  have hrel' := hrel
  obtain ⟨hmi, hmr, hev, hss⟩ := hrel'
  cases hss with
  | @run _ _ _ e r q bf hk hg hp hpc hfr hrg hspc hcl hop =>
  obtain ⟨hcl0, hsu⟩ := open_of hg hc (fun _ _ e => by cases e) rfl (fun _ => rfl)
  obtain ⟨htp0, hra⟩ := hop hcl0
  obtain ⟨S, -, -, hok, -⟩ := hg.node hc
  obtain ⟨hu, huo⟩ := instrOk_regs hok (l := u) (by simp [Emit.regs])
  have hks : ∀ k ∈ cases, k.1 < 2 ^ t.xlen := by
    unfold Emit.instrOk at hok
    simp only [Bool.and_eq_true, List.all_eq_true] at hok
    intro ⟨k1, k2⟩ hk
    simpa using hok.2 _ hk
  have hdf := (hsu dflt (by simp [Emit.succs])).1
  have hcs : ∀ k ∈ cases, k.1 < 2 ^ t.xlen ∧ k.2 < a.fd.body.code.size := fun k hk =>
    ⟨hks k hk, (hsu k.2 (by
      simp only [Emit.succs, List.mem_cons, List.mem_map]; exact Or.inr ⟨k, hk, rfl⟩)).1⟩
  -- the source
  simp only [Stk.step, hc, view_low hu] at h
  split at h
  case isFalse => cases h
  obtain ⟨e1, e2⟩ := rpure_ok h
  subst st' M'
  rw [H.xlen]
  -- the machine
  have he : Emit.trInstr t.xlen (Emit.envOf t ctx) (wb t) a.fd.ret (.jumpTable u cases dflt) =
      chain t.xlen u cases ++ [jmp dflt] := rfl
  obtain ⟨-, hrest⟩ := placed_items (V := V) (l := []) H.valid hp hc (by rw [he]; rfl)
  have hia : ItemsAt t ctx c a.fd bf s.pc (chain t.xlen u cases ++ [jmp dflt]) := by
    intro j hj
    have := hrest j hj
    simp only [List.length_nil, Nat.zero_add] at this
    rw [hspc]; exact this
  obtain ⟨n, x, hrun⟩ := run_chain H hp (reg_ne_t4 hu huo) hdf cases s hia hcs
    (hrg.regs u hu huo) (by rw [hspc]; exact hp.pos _) (by rw [hspc]; exact hp.mod _)
  have hnx : (cases.lookup ((R u).bits t.xlen)).getD dflt ∈ Emit.succs (.jumpTable u cases dflt) := by
    cases hl : cases.lookup ((R u).bits t.xlen) with
    | none => simp [Emit.succs]
    | some v => simp only [Option.getD_some, Emit.succs]; exact List.mem_cons_of_mem _ (lookup_mem hl)
  obtain ⟨hnx', hclx⟩ := hsu _ hnx
  refine ⟨n, _, hrun, rel_next hk hg hp hfr htp0 hra hnx' hclx hmi ?_ ?_
    ((hrg.set_t4 x).with_pc _) rfl rfl rfl fun y _ _ => ?_⟩
  · intro y hy hcy; show (s.set Emit.t4 x).mem y = _; rw [St.set_mem]; exact hmr y hy hcy
  · show (s.set Emit.t4 x).events = _; rw [St.set_events]; exact hev
  · show (s.set Emit.t4 x).mem y = _; rw [St.set_mem]

end Table

end safecc.Compiler.EmitProof
