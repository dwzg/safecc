-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Guard.Checked
import safecc.Front.Guard.Loop
import safecc.Front.Guard.ZeroLoop
import safecc.EndToEndLoop

/-!
# A program that runs forever, compiled with the checks of the safe profile

`runFile_loop_spec` is about the executable without run-time checks. `driver_compileBounded_loop` is the same for `safecc --bounded`: the process never fails, and
where the source makes every number of turns of its loop, the process runs forever with the source's accesses to devices, or a check has ended it, which
happens only with checks that may fire where the source has a meaning.
-/

namespace safecc.Front.Guard

open safecc.C safecc.C.Interp
open safecc.C.Machine (LoopCall Gets)
open safecc.Compiler (LTS cLTS cChecked cTrap trapStatus)

/-- **The turns of the loop of `main` in the program with checks**, and with some objects set to 0 (`relProgram`): the machine gets to every turn
that the program without them comes to, with the same events, or a run of `main` stops with an error. -/
theorem loopCall_program {t : safecc.Target} (ht : t ∈ safecc.Target.all) {loose : Bool} {p q : Program}
    (h : relProgram loose t.dataModel p q = true) {pf : Platform} {ctx' : Ctx Stmt} {m : Mem} {mp : Pointer}
    (hst : startProgram t p pf = .ok (ctx', m, mp)) :
    ∃ ctx, startProgram t q pf = .ok (ctx, m, mp) ∧ ∀ n m', LoopCall ctx mp m n m' →
      (∃ m2, Gets ctx' n (.call mainType (.ptr mp) [] []) m m2 ∧ m2.events = m'.events) ∨
        ∃ k e, runMain t p pf k = .error e ∧ Halts e ∧ (Arith e = true → loose = true) := by
  have hk : ∀ k, runMain t p pf k = callFun ctx' k mainType (.ptr mp) [] m := by
    intro k; unfold runMain; rw [hst]; rfl
  rcases relProgram_cases h with h | ⟨T, xs, hT, h⟩
  · obtain ⟨ctx, h1, h2, h3, h4⟩ := startProgram_checks ht h hst
    refine ⟨ctx, h1, fun n m' hl => ?_⟩
    rcases loopCall_rel h3 h4 hl with h5 | ⟨e, he, ha, N, h5⟩
    · exact .inl ⟨m', by rw [h2]; exact h5, rfl⟩
    · exact .inr ⟨N, e, by rw [hk, h2]; exact h5 N (Nat.le_refl _), he, ha⟩
  · obtain ⟨ctx0, h1, h2, h3, h4⟩ := startProgram_checks ht h hst
    obtain ⟨ctx, h5, h6⟩ := startProgram_put h1
    obtain ⟨g1, g2, g3, g4, g5⟩ := startProgram_mem ht h5
    refine ⟨ctx, h5, fun n m' hl => ?_⟩
    obtain ⟨m2, h7, h8⟩ := Zero.loopCall_zero (xs := xs) g1 g2 g3 hl
    rw [hT] at g5
    rw [g4, ← Option.some.inj g5, ← h6] at h7
    rcases loopCall_rel h3 h4 h7 with h9 | ⟨e, he, ha, N, h9⟩
    · exact .inl ⟨m2, by rw [h2]; exact h9, h8⟩
    · exact .inr ⟨N, e, by rw [hk, h2]; exact h9 N (Nat.le_refl _), he, ha⟩

/-- **The program with checks in the checked semantics**, where the program `q` without them makes every number of turns: it runs
forever with the events of `q`, or, only with `loose = true`, it ends with status `trapStatus`. `T n m'` says that `q` comes to
the memory `m'` after `n` turns. -/
theorem cChecked_loops {t : safecc.Target} (ht : t ∈ safecc.Target.all) {loose : Bool} {p q : Program}
    (h : relProgram loose t.dataModel p q = true) {pf : Platform} {ctx ctxq : Ctx Stmt} {m : Mem} {mp : Pointer}
    (hst : startProgram t p pf = .ok (ctx, m, mp)) (hstq : startProgram t q pf = .ok (ctxq, m, mp))
    (hs : (cChecked ctx).Safe (.call mainType (.ptr mp) [] [], m))
    {T : Nat → Mem → Prop} (hT : ∀ n m', T n m' → LoopCall ctxq mp m n m') (hr : ∀ n, ∃ m', T n m') :
    ((cChecked ctx).Diverges (.call mainType (.ptr mp) [] [], m) ∧
      ∀ tr, (cChecked ctx).Observes (.call mainType (.ptr mp) [] [], m) tr ↔
        ∃ n m', T n m' ∧ tr <+: m'.events.reverse) ∨
      loose = true ∧ ∃ tr, (cChecked ctx).Terminates (.call mainType (.ptr mp) [] [], m) trapStatus tr := by
  obtain ⟨ctx1, h1, hrel⟩ := loopCall_program ht h hst
  rw [hstq] at h1
  cases h1
  by_cases hstop : ∃ k e, runMain t p pf k = .error e ∧ Halts e ∧ (Arith e = true → loose = true)
  · obtain ⟨k, e, h1, h2, h3⟩ := hstop
    rcases cChecked_of_error h1 h2.1 hst with ⟨h4, h5⟩ | ⟨j, f, h4⟩
    · exact .inr ⟨h3 h4, h5⟩
    · exact absurd h4 (hs j f)
  have hrel : ∀ n m', T n m' → ∃ m2, Gets ctx n (.call mainType (.ptr mp) [] []) m m2 ∧ m2.events = m'.events :=
    fun n m' hl => (hrel n m' (hT n m' hl)).resolve_right hstop
  obtain ⟨g1, g2, g3⟩ := safecc.Compiler.loops_behaviour (T := fun n m2 => Gets ctx n (.call mainType (.ptr mp) [] []) m m2 ∧ ∃ m', T n m' ∧ m2.events = m'.events)
    (fun n m' h => h.1) (fun n => by
      obtain ⟨m', h1⟩ := hr n
      obtain ⟨m2, h2, h3⟩ := hrel n m' h1
      exact ⟨m2, h2, m', h1, h3⟩)
  -- a run that does not fail is one of the checked semantics
  have hrun : ∀ n s', (cChecked ctx).run n (.call mainType (.ptr mp) [] [], m) = .ok s' ↔
      (cLTS ctx).run n (.call mainType (.ptr mp) [] [], m) = .ok s' := by
    intro n s'
    have hok : ∀ {s'}, (cLTS ctx).run n (.call mainType (.ptr mp) [] [], m) = .ok s' →
        (cChecked ctx).run n (.call mainType (.ptr mp) [] [], m) = .ok s' := fun h1 => by
      show ((cLTS ctx).withTraps (cTrap ctx)).run n _ = _
      exact LTS.run_withTraps_ok h1
    refine ⟨fun h1 => ?_, hok⟩
    cases h2 : (cLTS ctx).run n (.call mainType (.ptr mp) [] [], m) with
    | error f => exact absurd h2 (g1 n f)
    | ok s2 => exact (hok h2).symm.trans h1
  refine .inl ⟨fun n => ?_, fun tr => ?_⟩
  · obtain ⟨s', h1, h2⟩ := g2 n
    exact ⟨s', (hrun n s').2 h1, h2⟩
  · rw [show (cChecked ctx).Observes (.call mainType (.ptr mp) [] [], m) tr ↔ (cLTS ctx).Observes (.call mainType (.ptr mp) [] [], m) tr from
      ⟨fun ⟨n, s', h1, h2⟩ => ⟨n, s', (hrun n s').1 h1, h2⟩, fun ⟨n, s', h1, h2⟩ => ⟨n, s', (hrun n s').2 h1, h2⟩⟩, g3 tr]
    constructor
    · rintro ⟨n, m2, ⟨-, m', h1, h2⟩, h3⟩
      exact ⟨n, m', h1, by rw [← h2]; exact h3⟩
    · rintro ⟨n, m', h1, h2⟩
      obtain ⟨m2, h3, h4⟩ := hrel n m' h1
      exact ⟨n, m2, ⟨h3, m', h1, h4⟩, by rw [h4]; exact h2⟩

end safecc.Front.Guard

namespace safecc.Safe

open safecc.C safecc.C.Interp safecc.Front safecc.Front.Sem safecc.Front.Elab safecc.Compiler

/-- `driver_compileBounded_loop` for the input of the layout, and with any storage for calls that the program justifies (`StoreOk`). -/
theorem driver_loop_layout {t : Target} {path : String} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog pg pu p0 : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} {dev : Nat → Nat → Bool} {loose : Bool} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f → f.params = [])
    (hf : Front.forTarget t pg true = .ok prog)
    (hw : Wide.changes t pg = true → Wide.okProg t.dataModel pg = true)
    (hu0 : Elab.elabProgram t [(path, tu)] = .ok pu)
    (hrel : Guard.relProgram loose t.dataModel pg pu = true)
    (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used))
    (hchk : check t (Wide.withAdded t pg true) dev = .ok ())
    (hdev : ∀ a s, dev a s = true → inDevice o.pf a s = true)
    (hc : compileChecked t prog ly = .ok o)
    (hb : bounded t (Wide.withAdded t pg true) (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true) o.top = true)
    (hst : startProgram t prog (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true)
      (os ++ argvObjs (fs.lookup "main"))
      ((Wide.addedFuns t pg true ++ Front.Fp.needed used).map (·.name) ++ startFuns fs) m0)
    {ctx0 : Ctx Stmt} (hst0 : startProgram t (Front.Fp.withFuns ((Wide.addedFuns t pg true).map Wide.dummy)
      (Front.Fp.withFuns (Front.Fp.needed used) p0)) (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true) = .ok (ctx0, m, p))
    {st : FpStore} (hstore : StoreOk ctx0 st) :
    let L := Rv.eflts (o.cfg t)
    let P : LProg := { funs := fun g => fs.lookup g, room := (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true).frameRoom, objs := os,
                       startFrame := o.pf.frame ".start", fst := st, pf := o.pf }
    L.Safe s ∧
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
      let ms := lprotect (fun x => (ctx.globals.lookup x).getD default) os m1
      (∀ n, ∃ m', (P.withInput o.pf.input).Reaches t.dataModel ms n m') →
      (L.Diverges s ∧ (∀ x tr, ¬ L.Terminates s x tr) ∧
        ∀ tr, L.Observes s tr ↔
          ∃ n m', (P.withInput o.pf.input).Reaches t.dataModel ms n m' ∧ tr <+: deviceEvents o.pf m'.events.reverse) ∨
      loose = true ∧ ∃ tr0, ∀ x tr, L.Terminates s x tr ↔ x = trapStatus ∧ tr = tr0 := by
  obtain ⟨⟨ctx1, hst1, hS, hT, hD, hO⟩, m1, h1, -⟩ :=
    driver_compileBounded_src ht hu (fun f h => .inl (hmain f h)) hf hw hu0 hrel h0 hchk hdev hc hb hst hp hs hi hst0
  refine ⟨hS, m1, h1, fun hr => ?_⟩
  obtain ⟨ctx2, hst1', hgl1, -⟩ := checked_core ht hf hw hc hst hp hs
  rw [hst1] at hst1'
  cases hst1'
  -- the program without the checks starts alike
  obtain ⟨hfront, hrelW⟩ := front_rel ht hf hu0 hrel h0 hchk
  obtain ⟨ctxu, hstu, hctx⟩ := Guard.startProgram_rel ht hrelW hst1
  have hgl : ctx.globals = ctxu.globals := by rw [← hgl1, hctx]
  rw [hgl] at hu h1 hr ⊢
  -- its turns are those of the source
  obtain ⟨hps, hdm⟩ := psane_target ht
  have hsz : t.dataModel.sizeofInt = 4 ∧ t.dataModel.sizeofLongLong = 8 := by
    rcases hdm with e | e <;> rw [e] <;> decide
  obtain ⟨ld, hP, hokP⟩ := core_front (added := Wide.addedFuns t pg true) hu0 h0
  obtain ⟨hs1, hs2⟩ := Front.Fp.startProgram_core (pf := Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true) hsz hokP
  rw [← hP, hstu, hst0] at hs1
  cases hs1
  have hnm : ((Wide.addedFuns t pg true).map Wide.dummy ++ Front.Fp.needed used).map (·.name) =
      (Wide.addedFuns t pg true ++ Front.Fp.needed used).map (·.name) := by
    simp [Wide.dummy, Function.comp_def]
  obtain ⟨m0', hi', hloop⟩ := linkedUnit_loops
    (prog := Front.Fp.withFuns ((Wide.addedFuns t pg true).map Wide.dummy) (Front.Fp.withFuns (Front.Fp.needed used) p0))
    (pf := Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true) (ctx := ctx0) hps hdm hu hmain h0 hfront
    (by simp [Front.Fp.withFuns, List.append_assoc]) hst0 (userPlatform_frame t pg (Stk.stackPlatform o.pf o.top) true) hstore
    (dv := o.pf) (by rw [(Compiler.FrameProof.start_platform hst0).1]; exact userPlatform_dev_refl t pg o.pf o.top true)
  rw [hnm] at hi'
  obtain rfl : m0' = m0 := Option.some.inj (hi'.symm.trans hi)
  let P : LProg := { funs := fun g => fs.lookup g, room := (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true).frameRoom, objs := os,
                     startFrame := o.pf.frame ".start", fst := st, pf := o.pf }
  have hcore : ∀ n m', P.Reaches t.dataModel (lprotect (fun x => (ctx0.globals.lookup x).getD default) os m1) n m' →
      Machine.LoopCall (Front.Fp.coreCtx ctx0) p m n m' :=
    fun n m' h => Front.Fp.loopCall_core (hs2 _ _ _ hst0) (hloop m1 h1 n m' h)
  have hdev' : ∀ a s, dev a s = true → inDevice (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true) a s = true :=
    fun a s h => (Wide.userPlatform_inDevice t pg (Stk.stackPlatform o.pf o.top) true a s).trans (hdev a s h)
  have hsafe : (cChecked ctx1).Safe (.call mainType (.ptr p) [] [], m) :=
    checked_safe ht hchk hdev' hst1 (checked_room ht hchk hdev' (by rw [userPlatform_stack]; exact hst1) hb)
  rcases Guard.cChecked_loops ht hrelW hst1 hstu hsafe hcore hr with ⟨h2, h3⟩ | ⟨hl, tr0, h2⟩
  · refine .inl ⟨hD.mp h2, fun x tr hx => hx.not_diverges (hD.mp h2), fun tr => ?_⟩
    rw [hO tr]
    constructor
    · rintro ⟨tr0, h4, h5⟩
      obtain ⟨n, m', h6, h7⟩ := (h3 tr0).mp h4
      exact ⟨n, m', h6, h5.trans (h7.filterMap _)⟩
    · rintro ⟨n, m', h6, h7⟩
      exact ⟨_, (h3 _).mpr ⟨n, m', h6, List.prefix_refl _⟩, h7⟩
  · refine .inr ⟨hl, deviceEvents o.pf tr0, fun x tr => ?_⟩
    rw [hT x tr]
    constructor
    · rintro ⟨tr1, h3, rfl⟩
      obtain ⟨rfl, rfl⟩ := h3.unique h2
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨tr0, h2, rfl⟩

/-- **`safecc --bounded` for a program that runs forever, from the C source to the process** (§5.1.2.3p6). The hypotheses are those of
`driver_compileBounded_src`, and `main` has no parameters. The process never fails. And if `main` makes any number of turns of a loop in the surface semantics
(`LProg.Reaches`), then

* the process runs forever, and its accesses to devices are those of the source, no others and no fewer: it shows `tr` exactly if `tr` is a beginning of
  the accesses up to some turn; or
* a check has ended it: it terminates with status 134 (`trapStatus`), and with no other.

With `loose = false`, where the comparison accepts only checks that cannot fire in an execution that completes, the second case does not occur: all that comes before a
turn has completed.

Both hold for every input `I` with which the devices answer: one executable serves them all. -/
theorem driver_compileBounded_loop {t : Target} {path : String} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog pg pu p0 : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} {dev : Nat → Nat → Bool} {loose : Bool} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f → f.params = [])
    (hf : Front.forTarget t pg true = .ok prog)
    (hw : Wide.changes t pg = true → Wide.okProg t.dataModel pg = true)
    (hu0 : Elab.elabProgram t [(path, tu)] = .ok pu)
    (hrel : Guard.relProgram loose t.dataModel pg pu = true)
    (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used))
    (hchk : check t (Wide.withAdded t pg true) dev = .ok ())
    (hdev : ∀ a s, dev a s = true → inDevice o.pf a s = true)
    (hc : compileChecked t prog ly = .ok o)
    (hb : bounded t (Wide.withAdded t pg true) (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true) o.top = true)
    (hst : startProgram t prog (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true)
      (os ++ argvObjs (fs.lookup "main"))
      ((Wide.addedFuns t pg true ++ Front.Fp.needed used).map (·.name) ++ startFuns fs) m0)
    {ctx0 : Ctx Stmt} (hst0 : startProgram t (Front.Fp.withFuns ((Wide.addedFuns t pg true).map Wide.dummy)
      (Front.Fp.withFuns (Front.Fp.needed used) p0)) (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true) = .ok (ctx0, m, p)) :
    let P : LProg := { funs := fun g => fs.lookup g, room := (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true).frameRoom, objs := os,
                       startFrame := o.pf.frame ".start", fst := callStore ctx0, pf := o.pf }
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
      let ms := lprotect (fun x => (ctx.globals.lookup x).getD default) os m1
      ∀ I : Rv.Input,
        let L := Rv.eflts ((o.cfg t).withInput I)
        L.Safe s ∧
        ((∀ n, ∃ m', (P.withInput I).Reaches t.dataModel ms n m') →
        (L.Diverges s ∧ (∀ x tr, ¬ L.Terminates s x tr) ∧
          ∀ tr, L.Observes s tr ↔
            ∃ n m', (P.withInput I).Reaches t.dataModel ms n m' ∧ tr <+: deviceEvents o.pf m'.events.reverse) ∨
        loose = true ∧ ∃ tr0, ∀ x tr, L.Terminates s x tr ↔ x = trapStatus ∧ tr = tr0) := by
  intro P
  obtain ⟨ctx1, hst1, -⟩ := checked_core ht hf hw hc hst hp hs
  have hU : ∀ I : Rv.Input, Wide.userPlatform t pg (Stk.stackPlatform (o.withInput I).pf (o.withInput I).top) true =
      (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true).withInput I :=
    fun I => userPlatform_input t pg (Stk.stackPlatform o.pf o.top) I true
  have hbI : ∀ I : Rv.Input, bounded t (Wide.withAdded t pg true)
      (Wide.userPlatform t pg (Stk.stackPlatform (o.withInput I).pf (o.withInput I).top) true) (o.withInput I).top = true := by
    intro I
    have e : memBound t (Wide.withAdded t pg true) (Wide.userPlatform t pg (Stk.stackPlatform (o.withInput I).pf (o.withInput I).top) true)
        (o.withInput I).top = memBound t (Wide.withAdded t pg true) (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true) o.top := by
      have h1 : startProgram t (Wide.withAdded t pg true)
          (Stk.stackPlatform (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true) o.top) = .ok (ctx1, m, p) := by
        rw [userPlatform_stack]; exact hst1
      have h2 : startProgram t (Wide.withAdded t pg true)
          (Stk.stackPlatform (Wide.userPlatform t pg (Stk.stackPlatform (o.withInput I).pf (o.withInput I).top) true) (o.withInput I).top) =
            .ok (ctx1.withInput I, m, p) := by
        rw [userPlatform_stack, hU]; exact Pipeline.startProgram_withInput I hst1
      unfold memBound
      rw [h1, h2]
      rfl
    unfold bounded at hb ⊢
    rw [e]
    exact hb
  have hroom : ∀ I : Rv.Input, (Wide.userPlatform t pg (Stk.stackPlatform (o.withInput I).pf (o.withInput I).top) true).frameRoom =
      (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true).frameRoom := fun I => by rw [hU]; rfl
  have key := fun I : Rv.Input => driver_loop_layout (o := o.withInput I) (ctx := ctx.withInput I) (ctx0 := ctx0.withInput I) ht hu hmain hf hw hu0
    hrel h0 hchk hdev (compileChecked_withInput I hc) (hbI I) (by rw [hU]; exact Pipeline.startProgram_withInput I hst) hp hs
    (by rw [hU]; exact hi) (by rw [hU]; exact Pipeline.startProgram_withInput I hst0) (storeOk_input I)
  simp only [hroom] at key
  obtain ⟨-, m1, h1, -⟩ := key o.pf.input
  refine ⟨m1, h1, fun I => ?_⟩
  obtain ⟨hS, m2, h2, h3⟩ := key I
  obtain rfl : m2 = m1 := Except.ok.inj (h2.symm.trans h1)
  rw [Compiled.cfg_withInput] at hS h3
  exact ⟨hS, h3⟩

end safecc.Safe
