-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.HardenProof
import safecc.Compiler.FlattenProof
import safecc.Compiler.RegStart
import safecc.Compiler.CfgProof

/-!
# Passes 1, 3 and 2 keep traps

The checked semantics (`safecc.Compiler.Checked`) makes an arithmetic
operator applied to operands on which it is undefined (§6.5p5, §6.5.5p5,
§6.5.5p6, §6.5.7p3, §6.5.7p4) end the program with `trapStatus`. The
first three passes do not know about it: they are proved for the plain
semantics. This file shows that each of them *keeps traps*: from a state
related to one in which the source traps, the target reaches a state in
which it traps too. With that, a pass's simulation lifts to the checked
semantics (`FwdSim.withTraps`).

* Pass 1 (`Flatten`): the C machine traps when the last operand arrives at
  the operator's frame; the flat machine is then one step before the
  instruction for the operator, with the operands in its temporaries.
* Pass 3 (`Registerise`): an instruction outside a pattern is unchanged.
  The compound assignment to a variable kept in a temporary becomes a
  conversion and a binary operator; the target traps at that operator.
* Pass 2 (`CfgGen`): the instruction is a node of the graph.
-/

namespace safecc.Compiler.CheckedProof

open safecc.C (Ident IntKind CType Value Pointer Env Ctx Act AllocId Mem DataModel Fault Platform
  startProgram mainType)
open safecc.C.Interp
open Flat (Temp Temps Instr Code)

/-! ## A trapping instruction -/

/-- Whether an instruction traps depends on the temporaries it mentions. -/
theorem traps_congr (dm : DataModel) {tmp tmp' : Temps} (i : Instr)
    (h : ∀ t ∈ i.temps, tmp' t = tmp t) : i.traps dm tmp' = i.traps dm tmp := by
  cases i with
  | unop d op k a =>
    cases op
    · simp only [Instr.temps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at h
      simp only [Instr.traps, h]
    · rfl
  | binop d op k a b =>
    simp only [Instr.temps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    simp only [Instr.traps, h]
  | assignOp d lk op ck post a old b =>
    simp only [Instr.temps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    simp only [Instr.traps, h]
  | _ => rfl

theorem traps_not_call {dm : DataModel} {tmp : Temps} {i : Instr} (h : i.traps dm tmp = true) :
    ∀ d fty f args, i ≠ .call d fty f args := by
  intro d fty f args e
  subst e
  cases h

/-- The flat machine at a trapping instruction: not final, its step fails,
and the fault is a trap. -/
theorem flat_traps {ctx : Ctx Flat.Stmt} (env : Env) (tmp : Temps) (k : Flat.Cont) {i : Instr}
    (m : Mem) (h : i.traps ctx.dm tmp = true) :
    (Flat.lts ctx).final (.code env (.instr i) tmp k, m) = none ∧
    ∃ f, (Flat.lts ctx).step (.code env (.instr i) tmp k, m) = .error f ∧
      Flat.trap ctx (.code env (.instr i) tmp k, m) f = some (Flat.trapped m) := by
  obtain ⟨f, hf⟩ := HardenProof.traps_fails (ctx := ctx) env m h
  refine ⟨rfl, f, ?_, ?_⟩
  · show Flat.step ctx (.code env (.instr i) tmp k) m = .error f
    rw [RegStep.step_instr ctx env tmp k (traps_not_call h), Kit.Act_bind_apply, hf]
  · simp only [Flat.trap, h, ↓reduceIte]

/-! ## The trace only grows -/

theorem flat_trap_eq {ctx : Ctx Flat.Stmt} {s : Flat.State} {m : Mem} {f : Fault}
    {t : Flat.State × Mem} (h : Flat.trap ctx (s, m) f = some t) : t = Flat.trapped m := by
  cases s with
  | code env c tmp k =>
    cases c with
    | instr i =>
      have h' : (if i.traps ctx.dm tmp then some (Flat.trapped m) else none) = some t := h
      split at h' <;> cases h'
      rfl
    | _ => cases h
  | _ => cases h

/-- A trap keeps the trace: steps of the checked flat machine only add
events. -/
theorem flat_checked_eventsGrow (ctx : Ctx Flat.Stmt) : (Flat.checked ctx).EventsGrow :=
  LTS.withTraps_eventsGrow (Flat.lts_eventsGrow ctx) (by
    rintro ⟨s, m⟩ f t h
    rw [flat_trap_eq h]
    exact List.prefix_refl _)

theorem cfg_trap_eq {ctx : Ctx Cfg.Graph} {s : Cfg.State} {m : Mem} {f : Fault}
    {t : Cfg.State × Mem} (h : Cfg.trap ctx (s, m) f = some t) : t = Cfg.trapped m := by
  cases s with
  | run a stk =>
    have h' : (match a.fd.body.code[a.pc]? with
      | some (.op i _) => if i.traps ctx.dm a.tmp then some (Cfg.trapped m) else none
      | _ => none) = some t := h
    split at h'
    · split at h' <;> cases h'
      rfl
    · cases h'
  | _ => cases h

/-- Steps of the checked graph machine only add events. -/
theorem cfg_checked_eventsGrow (ctx : Ctx Cfg.Graph) : (Cfg.checked ctx).EventsGrow :=
  LTS.withTraps_eventsGrow (Cfg.lts_eventsGrow ctx) (by
    rintro ⟨s, m⟩ f t h
    rw [cfg_trap_eq h]
    exact List.prefix_refl _)

/-! ## Pass 1 -/

section Flatten

open FlattenProof (Match MatchE mapCtx fstep frefl)

variable (ctx : Ctx safecc.C.Stmt)

/-- **Pass 1 keeps traps.** -/
theorem flatten_keep {a : safecc.C.Machine.State × Mem} {b : Flat.State × Mem} {f : Fault}
    {a' : safecc.C.Machine.State × Mem} (hab : Match ctx.funPtrs a b) (ht : cTrap ctx a f = some a') :
    ∃ n b1 f' b', (Flat.lts (mapCtx ctx)).run n b = .ok b1 ∧
      (Flat.lts (mapCtx ctx)).final b1 = none ∧ (Flat.lts (mapCtx ctx)).step b1 = .error f' ∧
      Flat.trap (mapCtx ctx) b1 f' = some b' ∧ Match ctx.funPtrs a' b' := by
  obtain ⟨s, m⟩ := a
  cases s with
  | retRv v k =>
    cases k with
    | nil => cases ht
    | cons fr k =>
      have ht' : (if frameTraps ctx.dm v fr then some (cTrapped m) else none) = some a' := ht
      by_cases hft : frameTraps ctx.dm v fr = true
      · simp only [hft, ↓reduceIte] at ht'
        cases ht'
        cases hab with
        | retRv hk hv =>
          rename_i d tmp K
          cases fr with
          | unopF op ik =>
            cases op with
            | bnot => cases hft
            | neg =>
              cases hk with
              | unopF h =>
                rename_i K env
                have htr : (Instr.unop d .neg ik d).traps ctx.dm tmp = true := by
                  simp only [Instr.traps, hv]; exact hft
                obtain ⟨hf, f', hs', htp⟩ := flat_traps (ctx := mapCtx ctx) env tmp K m htr
                exact ⟨1, _, f', _, fstep rfl frefl, hf, hs', htp, .final⟩
          | binop2F op ik x =>
            cases hk with
            | binop2F h ha =>
              rename_i d K env
              have htr : (Instr.binop d op ik d (d + 1)).traps ctx.dm tmp = true := by
                simp only [Instr.traps, ha, hv]
                cases v <;> first | cases hft | simpa [frameTraps] using hft
              obtain ⟨hf, f', hs', htp⟩ := flat_traps (ctx := mapCtx ctx) env tmp K m htr
              exact ⟨1, _, f', _, fstep rfl frefl, hf, hs', htp, .final⟩
          | assignOp3F lk op ck post p old =>
            cases hk with
            | assignOp3F h hp hold =>
              rename_i d K env
              have htr : (Instr.assignOp d lk op ck post d (d + 1) (d + 2)).traps
                  ctx.dm tmp = true := by
                simp only [Instr.traps, hold, hv]
                cases v <;> first | cases hft | simpa [frameTraps] using hft
              obtain ⟨hf, f', hs', htp⟩ := flat_traps (ctx := mapCtx ctx) env tmp K m htr
              exact ⟨1, _, f', _, fstep rfl frefl, hf, hs', htp, .final⟩
          | _ => cases hft
        | addr hk hq => cases hft
      · simp only [hft, Bool.false_eq_true, ↓reduceIte] at ht'
        cases ht'
  | _ => cases ht

/-- The flat machine with the checked semantics simulates the C machine
with the checked semantics. -/
def flattenSim : FwdSim (cChecked ctx) (Flat.checked (mapCtx ctx)) :=
  (FlattenProof.sim ctx).withTraps (cTrap ctx) (Flat.trap (mapCtx ctx))
    (fun hab _ _ ht => flatten_keep ctx hab ht)

end Flatten

/-! ## Pass 3 -/

section Registerise

open RegSim RegStep RegMem RegAct

variable {ctx : Ctx Flat.Stmt}

/-- **Pass 3 keeps traps.** -/
theorem reg_keep {a b : Flat.State × Mem} {f : Fault} {a' : Flat.State × Mem}
    (hab : RS ctx a b) (ht : Flat.trap ctx a f = some a') :
    ∃ n b1 f' b', (Flat.lts (tctx ctx)).run n b = .ok b1 ∧
      (Flat.lts (tctx ctx)).final b1 = none ∧ (Flat.lts (tctx ctx)).step b1 = .error f' ∧
      Flat.trap (tctx ctx) b1 f' = some b' ∧ RS ctx a' b' := by
  obtain ⟨s, m⟩ := a
  obtain ⟨t, bm⟩ := b
  obtain ⟨R, ho, hb, hc, hr⟩ := hab
  simp only at hb hr
  subst hb
  cases s with
  | code env c tmp k =>
    cases c with
    | instr i =>
      have ht' : (if i.traps ctx.dm tmp then some (Flat.trapped m) else none) = some a' := ht
      by_cases htr : i.traps ctx.dm tmp = true
      · simp only [htr, ↓reduceIte] at ht'
        cases ht'
        have hfin : RS ctx (Flat.trapped m) (Flat.trapped (erase R m)) :=
          ⟨R, ho, rfl, hc, .ret .nil (Nat.zero_le _) trivial⟩
        cases hr with
        | code hok hcur =>
          rename_i tmp' k'
          have htmp : ∀ t ∈ i.temps, tmp' t = tmp t := fun t ht =>
            hcur.2.1.temps t (hok.temp ht).1 (not_mem_fst (hok.temp ht).2)
          have htr' : i.traps (tctx ctx).dm tmp' = true := (traps_congr _ i htmp).trans htr
          obtain ⟨hf, f', hs', htp⟩ := flat_traps env tmp' k' (erase R m) htr'
          exact ⟨0, _, f', _, rfl, hf, hs', htp, hfin⟩
        | pre1 hx hok hcur => cases htr
        | pre3 hx hok hcur =>
          rename_i x _ _
          obtain ⟨rt, hx'⟩ := Option.isSome_iff_exists.mp hx
          have hp := hok.2.2 x rt.1 rt.2 hx'
          rcases okCode_pat hp with h | ⟨_, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩ |
            ⟨_, _, _, _, _, _, h, _⟩
          · cases h; cases htr
          all_goals cases h
        | reading hx hrd => cases hrd <;> cases htr
        | tail htl hokc hcur =>
          cases htl with
          | store hx hbd => cases htr
          | ptr hx hbd hod => cases htr
          | assign hx hbd hod =>
            rename_i tmp' k' d x r lk op ck post o b
            have hb := hokc.temp (t := b) (by simp [Instr.temps])
            have hoo := hokc.temp (t := o) (by simp [Instr.temps])
            have htb : tmp' b = tmp b := hcur.2.1.temps b hb.1 (not_mem_fst_cons hbd hb.2)
            have hto : tmp' o = tmp o := hcur.2.1.temps o hoo.1 (not_mem_fst_cons hod hoo.2)
            obtain ⟨o0, ky, y, ho0, hy, hky, hok⟩ :=
              HardenProof.assignOp_operands (b := false) (env := env) (m := m) (.inr ⟨rfl, htr⟩)
            have hcast : (Instr.cast d (.int ck) o).eval ctx env tmp' (erase R m) =
                .ok (.int ck (ctx.dm.convert ck o0), erase R m) := by
              simp only [Instr.eval, hto, ho0]
              exact castVal_int ctx ck lk o0 _
            have hreach := (Reach.seq_instr (ctx := ctx) (K := k')
              (c := .seq (.instr (.binop d op ck d b))
                (.seq (.instr (.cast d (.int lk) d)) (.seq (.instr (.norm r (.int lk) d))
                  (if post then .instr (.copy d o) else .skip))))
              (fun _ _ _ _ h => by cases h) hcast).trans
              (.one (b' := (.code env (.instr (.binop d op ck d b))
                ((tmp'.set d (.int ck (ctx.dm.convert ck o0))))
                (.codeSeqF env (.seq (.instr (.cast d (.int lk) d))
                  (.seq (.instr (.norm r (.int lk) d))
                    (if post then .instr (.copy d o) else .skip))) :: k'), erase R m)) rfl rfl)
            obtain ⟨n, hn⟩ := hreach
            have h1 : (tmp'.set d (.int ck (ctx.dm.convert ck o0))) d =
                .int ck (ctx.dm.convert ck o0) := by simp [Flat.Temps.set]
            have h2 : (tmp'.set d (.int ck (ctx.dm.convert ck o0))) b = .int ky y := by
              simp [Flat.Temps.set, hbd, htb, hy]
            have htr' : (Instr.binop d op ck d b).traps ctx.dm
                (tmp'.set d (.int ck (ctx.dm.convert ck o0))) = true := by
              simp only [Instr.traps, h1, h2]
              cases hs : op.isShift
              · simp [hky hs, hok]
              · simp [hok]
            obtain ⟨hf, f', hs', htp⟩ := flat_traps (ctx := tctx ctx) env _ _ (erase R m) htr'
            exact ⟨n + 1, _, f', _, hn, hf, hs', htp, hfin⟩
      · simp only [htr, Bool.false_eq_true, ↓reduceIte] at ht'
        cases ht'
    | _ => cases ht
  | _ => cases ht

/-- The registerised program with the checked semantics simulates the flat
program with the checked semantics. -/
def regSim (hdm : RegProof.DMPos ctx.dm) : FwdSim (Flat.checked ctx) (Flat.checked (tctx ctx)) :=
  (RegCorrect.sim hdm).withTraps (Flat.trap ctx) (Flat.trap (tctx ctx))
    (fun hab _ _ ht => reg_keep hab ht)

end Registerise

/-! ## Pass 2 -/

section CfgGen

open CfgProof (RS cctx gr act code_trFun)
open CfgSpec (TrC)

variable (ctx : Ctx Flat.Stmt)

/-- The graph machine at a trapping instruction, as `flat_traps`. -/
theorem cfg_traps {fd : Flat.FunDef} {ids : List AllocId} {n s : Cfg.Node} {i : Instr} {env : Env}
    {scopes : List Cfg.Scope} {tmp : Temps} {stk : Cfg.Stack} (m : Mem)
    (hn : (gr fd)[n]? = some (.op i s)) (h : i.traps ctx.dm tmp = true) :
    ∃ f, (Cfg.lts (cctx ctx)).step (.run (act fd ids n env scopes tmp) stk, m) = .error f ∧
      Cfg.trap (cctx ctx) (.run (act fd ids n env scopes tmp) stk, m) f =
        some (Cfg.trapped m) := by
  obtain ⟨f, hf⟩ := HardenProof.traps_fails (ctx := ctx) env m h
  refine ⟨f, ?_, ?_⟩
  · show Cfg.step (cctx ctx) (.run (act fd ids n env scopes tmp) stk) m = .error f
    have hcall := traps_not_call h
    simp only [Cfg.step, code_trFun, hn]
    cases i with
    | call d fty g args => exact absurd rfl (hcall d fty g args)
    | _ => rw [Kit.Act_bind_apply, CfgProof.eval_map, hf]
  · have h' : i.traps (cctx ctx).dm tmp = true := h
    simp only [Cfg.trap, code_trFun, hn, h', ↓reduceIte]

/-- **Pass 2 keeps traps.** -/
theorem cfg_keep {a : Flat.State × Mem} {b : Cfg.State × Mem} {f : Fault}
    {a' : Flat.State × Mem} (hab : (CfgProof.sim ctx).R a b)
    (ht : Flat.trap ctx a f = some a') :
    ∃ n b1 f' b', (Cfg.lts (cctx ctx)).run n b = .ok b1 ∧
      (Cfg.lts (cctx ctx)).final b1 = none ∧ (Cfg.lts (cctx ctx)).step b1 = .error f' ∧
      Cfg.trap (cctx ctx) b1 f' = some b' ∧ (CfgProof.sim ctx).R a' b' := by
  obtain ⟨s, m⟩ := a
  obtain ⟨cs, m0⟩ := b
  obtain ⟨hm, hr⟩ := hab
  cases hm
  cases s with
  | code env c tmp k =>
    cases c with
    | instr i =>
      have ht' : (if i.traps ctx.dm tmp then some (Flat.trapped m) else none) = some a' := ht
      by_cases htr : i.traps ctx.dm tmp = true
      · simp only [htr, ↓reduceIte] at ht'
        cases ht'
        cases hr with
        | code htc hk =>
          cases htc with
          | instr hi =>
            obtain ⟨f', hs', htp⟩ := cfg_traps ctx m hi htr
            exact ⟨0, _, f', _, rfl, rfl, hs', htp, rfl, .ret .nil⟩
      · simp only [htr, Bool.false_eq_true, ↓reduceIte] at ht'
        cases ht'
    | _ => cases ht
  | _ => cases ht

/-- The graph machine with the checked semantics simulates the flat
machine with the checked semantics. -/
def cfgSim : FwdSim (Flat.checked ctx) (Cfg.checked (cctx ctx)) :=
  (CfgProof.sim ctx).withTraps (Flat.trap ctx) (Cfg.trap (cctx ctx))
    (fun hab _ _ ht => cfg_keep ctx hab ht)

end CfgGen

/-! ## Pass 3b, from the start of the program -/

/-- The trap status is an `int` on the supported targets. -/
theorem trapStatus_inRange :
    ∀ t ∈ safecc.Target.all, t.dataModel.inRange .int trapStatus := by
  intro t ht
  simp only [safecc.Target.all, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl <;> decide

/-- **Pass 3b is correct** on the supported targets. If the graph program
starts up, so does the program with run-time checks, with the same
memory; and if the graph program does not fail in the checked semantics,
then the program with checks does not fail in the plain semantics, where
it terminates exactly when the graph program does in the checked
semantics, with the same exit status and trace, and otherwise produces the
same trace prefixes. -/
theorem harden_correct {t : safecc.Target} {prog : Cfg.Program} {pf : Platform}
    {ctx : Ctx Cfg.Graph} {m : Mem} {p : Pointer} (ht : t ∈ safecc.Target.all)
    (h : startProgram t prog pf = .ok (ctx, m, p))
    (hsafe : (Cfg.checked ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    startProgram t (Harden.trProg t prog) pf = .ok (HardenProof.hctx ctx, m, p) ∧
    (Cfg.lts (HardenProof.hctx ctx)).Safe (.call mainType (.ptr p) [] [], m) ∧
    (∀ v tr, (Cfg.checked ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Cfg.lts (HardenProof.hctx ctx)).Terminates (.call mainType (.ptr p) [] [], m) v tr) ∧
    ((Cfg.checked ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔
      (Cfg.lts (HardenProof.hctx ctx)).Diverges (.call mainType (.ptr p) [] [], m)) ∧
    (∀ tr, (Cfg.checked ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Cfg.lts (HardenProof.hctx ctx)).Observes (.call mainType (.ptr p) [] [], m) tr) := by
  obtain ⟨hdm, -, -⟩ := RegStart.start_good h
  refine ⟨?_, HardenProof.harden_sim_correct (hdm ▸ trapStatus_inRange t ht) hsafe⟩
  rw [show Harden.trProg t prog = Kit.mapProg (Harden.trBody t.dataModel) prog from rfl,
    Kit.startProgram_map, h]
  simp only [HardenProof.hctx, hdm]
  rfl

end safecc.Compiler.CheckedProof
