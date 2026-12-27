-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Guard.Front
import safecc.Safe.EndToEnd

/-!
# From the source to the program with checks

`safecc --safe` compiles the program that the elaborator gives with the
checks of the safe profile. The theorems from the source are about the
program without them. This module joins them for the programs that
`relProgram` accepts (`docs/planning/07-safe-profile.md`, stage 32):
`driver_compileSafe_src`.
-/

namespace safecc.Front.Guard

open safecc.C safecc.C.Interp
open safecc.Compiler (LTS cLTS cChecked cTrap cTrapped frameTraps trapStatus)

/-! ## An error in the checked semantics -/

theorem arith_err {dm : DataModel} {op : DataModel.ArithOp} {k : IntKind} {a b : Int} {u : UB}
    (h : dm.arith op k a b = .error u) : Arith (.ub u) = true := by
  have hw : ∀ r, dm.wrapOrOverflow k r = .error u → Arith (.ub u) = true := by
    intro r h
    unfold DataModel.wrapOrOverflow at h
    split at h
    · split at h
      · cases h
      · cases h; rfl
    · cases h
  unfold DataModel.arith at h
  split at h
  · exact hw _ h
  · exact hw _ h
  · exact hw _ h
  all_goals first
    | cases h
    | (split at h
       · cases h; rfl
       · split at h <;> cases h; rfl)
    | (split at h
       · cases h; rfl
       · split at h
         · split at h <;> cases h; rfl
         · cases h)
    | (split at h <;> cases h; rfl)

/-- A fault at a state where the checked semantics ends the program is one
of arithmetic. -/
theorem frameTraps_arith {ctx : Ctx Stmt} {v : Value} {fr : Machine.Frame} {K : List Machine.Frame} {m : Mem}
    {f : Fault} (ht : frameTraps ctx.dm v fr = true) (h : Machine.step ctx (.retRv v (fr :: K)) m = .error f) :
    Arith f.toStop = true := by
  unfold frameTraps at ht
  split at ht
  · split at ht
    · rename_i k _ k' x
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨rfl, ht⟩ := ht
      cases hn : ctx.dm.neg k' x with
      | ok y => rw [hn] at ht; cases ht
      | error u =>
        have hu : Arith (.ub u) = true := arith_err (op := .sub) (a := 0) (b := x) (k := k') (dm := ctx.dm) (by
          simpa [DataModel.arith, DataModel.neg, Int.zero_sub] using hn)
        have : unopVal ctx .neg k' (.int k' x) m = .error (.ub u) := by
          simp only [unopVal, asIntOf, ↓reduceIte, pure_bind, hn, liftUB]; rfl
        have h : (do let (a, m1) ← unopVal ctx .neg k' (.int k' x) m; pure (Machine.State.retRv a K, m1)) =
          .error f := h
        rw [this] at h
        cases h; exact hu
    · cases ht
  · split at ht
    · rename_i op k a _ kb y
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
      obtain ⟨h1, ht⟩ := ht
      cases hn : ctx.dm.arith op k a y with
      | ok y => rw [hn] at ht; cases ht
      | error u =>
        have hu := arith_err hn
        have : binopVal ctx op k a (.int kb y) m = .error (.ub u) := by
          unfold binopVal
          have h2 : (if op.isShift = true then asPromInt (.int kb y) else asIntOf k (.int kb y)) = pure y := by
            rcases h1 with h1 | rfl
            · simp [h1, asPromInt]
            · simp [asPromInt, asIntOf]
          rw [h2]
          simp only [pure_bind, hn, liftUB]; rfl
        have h : (do let (a, m1) ← binopVal ctx op k a (.int kb y) m; pure (Machine.State.retRv a K, m1)) =
          .error f := h
        rw [this] at h
        cases h; exact hu
    · cases ht
  · split at ht
    · rename_i lk op ck post p old _ _ o kb y ho
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
      obtain ⟨h1, ht⟩ := ht
      cases hn : ctx.dm.arith op ck o y with
      | ok y => rw [hn] at ht; cases ht
      | error u =>
        have hu := arith_err hn
        have : assignOpVal ctx lk op ck post p old (.int kb y) m = .error (.ub u) := by
          unfold assignOpVal
          have h2 : (if op.isShift = true then asPromInt (.int kb y) else asIntOf ck (.int kb y)) = pure y := by
            rcases h1 with h1 | rfl
            · simp [h1, asPromInt]
            · simp [asPromInt, asIntOf]
          have h3 : opLeft ctx.dm ck old = pure o := by unfold opLeft; simp only [ho]
          rw [h2, h3]
          simp only [pure_bind, hn, liftUB]; rfl
        have h : (do let (a, m1) ← assignOpVal ctx lk op ck post p old (.int kb y) m
                     pure (Machine.State.retRv a K, m1)) = .error f := h
        rw [this] at h
        cases h; exact hu
    · cases ht
  · cases ht

/-- A fault of the machine is one of a step. -/
theorem machine_error {ctx : Ctx Stmt} : ∀ {n : Nat} {s : Machine.State} {m : Mem} {f : Fault},
    Machine.run ctx n s m = .error f → ∃ k s1 m1, (cLTS ctx).run k (s, m) = .ok (s1, m1) ∧
      (cLTS ctx).final (s1, m1) = none ∧ Machine.step ctx s1 m1 = .error f
  | 0, s, m, f, h => by cases h
  | n + 1, s, m, f, h => by
    by_cases hs : s.isFinal = true
    · simp only [Machine.run, hs, ite_true] at h; cases h
    · have hn : (cLTS ctx).final (s, m) = none := by
        cases hc : (cLTS ctx).final (s, m) with
        | none => rfl
        | some _ => exact absurd (safecc.Compiler.cLTS_final_isFinal hc) hs
      simp only [Machine.run, hs, Bool.false_eq_true, ite_false] at h
      split at h
      · rename_i s1 m1 hst
        obtain ⟨k, s2, m2, h1, h2, h3⟩ := machine_error h
        exact ⟨k + 1, s2, m2, by rw [LTS.run_succ hn (by simpa [cLTS] using hst)]; exact h1, h2, h3⟩
      · rename_i g hst
        cases h
        exact ⟨0, s, m, rfl, hn, hst⟩

/-- **An error of the interpreter in the checked semantics**: the program
ends with status `trapStatus`, and the error is one of arithmetic, or the
checked semantics fails too. -/
theorem cChecked_of_error {t : safecc.Target} {prog : Program} {pf : Platform} {n : Nat} {e : Stop}
    {ctx : Ctx Stmt} {m : Mem} {p : Pointer} (hr : runMain t prog pf n = .error e) (he : e ≠ .outOfFuel)
    (hst : startProgram t prog pf = .ok (ctx, m, p)) :
    (Arith e = true ∧ ∃ tr, (cChecked ctx).Terminates (.call mainType (.ptr p) [] [], m) trapStatus tr) ∨
      ∃ k f, (cChecked ctx).run k (.call mainType (.ptr p) [] [], m) = .error f := by
  obtain ⟨n, hn⟩ := safecc.C.Machine.machine_of_interp hr (by simpa using he)
  simp only [Machine.runMain, hst, bind, Except.bind] at hn
  split at hn
  · cases hn
  · cases hn; exact absurd rfl he
  · rename_i f hrun
    cases hn
    obtain ⟨k, s1, m1, h1, h2, h3⟩ := machine_error hrun
    have h1 := LTS.run_withTraps_ok (trap := cTrap ctx) h1
    have h4 : (cLTS ctx).step (s1, m1) = .error f := h3
    cases ht : cTrap ctx (s1, m1) f with
    | some s2 =>
      refine .inl ?_
      unfold cTrap at ht
      split at ht
      · rename_i g v fr K m0 hs
        cases hs
        split at ht
        · rename_i hf
          cases ht
          refine ⟨frameTraps_arith hf h3, m1.events.reverse, k + 1, cTrapped m1, ?_, rfl, rfl⟩
          have h5 := LTS.withTraps_step_trap (trap := cTrap ctx) h4
            (show cTrap ctx (.retRv v (fr :: K), m1) g = some (cTrapped m1) by simp [cTrap, hf])
          have h6 := LTS.run_succ (L := (cLTS ctx).withTraps (cTrap ctx)) (s := (.retRv v (fr :: K), m1))
            (show ((cLTS ctx).withTraps (cTrap ctx)).final (.retRv v (fr :: K), m1) = none from h2) h5 0
          exact (LTS.run_add_ok h1).trans h6
        · cases ht
      · cases ht
    | none =>
      refine .inr ⟨k + 1, f, ?_⟩
      have h5 : ((cLTS ctx).withTraps (cTrap ctx)).step (s1, m1) = .error f := by
        simp only [LTS.withTraps, h4, ht]
      rw [show (cChecked ctx).run (k + 1) _ = _ from LTS.run_add_ok h1]
      show ((cLTS ctx).withTraps (cTrap ctx)).run 1 (s1, m1) = _
      simp [LTS.run, show ((cLTS ctx).withTraps (cTrap ctx)).final (s1, m1) = none from h2, h5]
      rfl

/-- **The program with checks in the checked semantics**: let `main` return
the integer `x` with the memory `m'` in the program `q`, and let `p` be `q`
with checks put in and in the safe profile (`Safe.check`). Then the checked
semantics does not fail on `p`, nor does `p` run out of memory, and it ends
with status `x` and the events of `m'`, or, only with `loose = true`, with
status `trapStatus`. -/
theorem cChecked_rel {t : safecc.Target} (ht : t ∈ safecc.Target.all) {loose : Bool} {p q : Program}
    (h : relProgram loose t.dataModel p q = true) {pf : Platform} {ctx : Ctx Stmt} {m : Mem} {mp : Pointer}
    {dev : Nat → Nat → Bool} (hc : Safe.check t p dev = .ok ())
    (hdev : ∀ a s, dev a s = true → inDevice pf a s = true)
    (hst : startProgram t p pf = .ok (ctx, m, mp)) {n : Nat} {k : IntKind} {x : Int} {m' : Mem}
    (hr : runMain t q pf n = .ok (.int k x, m')) :
    (cChecked ctx).Safe (.call mainType (.ptr mp) [] [], m) ∧
    ((cChecked ctx).Terminates (.call mainType (.ptr mp) [] [], m) x m'.events.reverse ∨
      loose = true ∧ ∃ tr, (cChecked ctx).Terminates (.call mainType (.ptr mp) [] [], m) trapStatus tr) := by
  have hk : ∀ k, runMain t p pf k = callFun ctx k mainType (.ptr mp) [] m := by
    intro k; unfold runMain; rw [hst]; rfl
  have hrel := runMain_rel ht h hst hr
  have hs : (cChecked ctx).Safe (.call mainType (.ptr mp) [] [], m) := by
    intro j f hf
    obtain ⟨-, i, hi⟩ := Safe.checked_fault_call ht hc hdev hst hf
    have hmono : ∀ i', i ≤ i' → callFun ctx i' mainType (.ptr mp) [] m = .error .outOfMemory := fun i' hii => by
      rw [callFun_mono _ _ _ hii m (by rw [hi]; simp), hi]
    rcases hrel with ⟨j, m2, h1, -⟩ | ⟨j, e, h1, h2, -⟩
    · rw [hk] at h1
      have h3 := callFun_mono mainType (.ptr mp) [] (Nat.le_max_left j i) m (by rw [h1]; simp)
      rw [h1, hmono _ (Nat.le_max_right j i)] at h3
      cases h3
    · rw [hk] at h1
      have h3 := callFun_mono mainType (.ptr mp) [] (Nat.le_max_left j i) m (by rw [h1]; simpa using h2.1)
      rw [h1, hmono _ (Nat.le_max_right j i)] at h3
      cases h3
      exact h2.2 rfl
  refine ⟨hs, ?_⟩
  rcases hrel with ⟨j, m2, h1, he⟩ | ⟨j, e, h1, h2, h3⟩
  · rw [← he]
    exact .inl (((safecc.Compiler.cChecked_safe_of_runMain h1 hst).2.1 _ _).mpr ⟨rfl, rfl⟩)
  · rcases cChecked_of_error h1 h2.1 hst with ⟨h4, h5⟩ | ⟨j, f, h4⟩
    · exact .inr ⟨h3 h4, h5⟩
    · exact absurd h4 (hs j f)

end safecc.Front.Guard

namespace safecc.Safe

open safecc.C safecc.C.Interp safecc.Front safecc.Front.Sem safecc.Front.Elab safecc.Compiler

/-- The functions of the lowering of the program `pg` with checks can stand in front of the unit, and `pg` and the program `pu` without the checks are
related with them in front too. -/
theorem front_rel {t : Target} {path : String} {tu : Ast.TransUnit} {prog pg pu p0 : Program} {used : List String} {dev : Nat → Nat → Bool}
    {loose : Bool} (ht : t ∈ Target.all) (hf : Front.forTarget t pg true = .ok prog)
    (hu0 : Elab.elabProgram t [(path, tu)] = .ok pu) (hrel : Guard.relProgram loose t.dataModel pg pu = true)
    (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used)) (hchk : check t (Wide.withAdded t pg true) dev = .ok ()) :
    InFront p0 ((Wide.addedFuns t pg true).map Wide.dummy ++ Front.Fp.needed used) ∧
      Guard.relProgram loose t.dataModel (Wide.withAdded t pg true)
        (Front.Fp.withFuns ((Wide.addedFuns t pg true).map Wide.dummy) pu) = true := by
  obtain ⟨hn, hg, hm⟩ := Guard.relProgram_names hrel
  refine ⟨inFront_added ht hu0 h0 hf hn hg, Guard.relProgram_withFuns (Guard.dummies_skip fun h => ?_) hrel⟩
  -- the check finds `main`, which no function in front is
  obtain ⟨-, -, -, -, -, -, -, -, -, fd, hfind, hty⟩ := check_ok hchk
  rw [← hm] at h
  obtain ⟨g, hgm, hgn⟩ := List.mem_map.1 h
  have hfd : fd ∈ (Wide.addedFuns t pg true).map Wide.dummy := by
    have h1 : ((Wide.addedFuns t pg true).map Wide.dummy ++ pg.funs).find? (fun fd => fd.name == pg.main) = some fd := hfind
    rw [List.find?_append] at h1
    cases h2 : ((Wide.addedFuns t pg true).map Wide.dummy).find? (fun fd => fd.name == pg.main) with
    | none =>
      have := List.find?_eq_none.1 h2 (Wide.dummy g) (List.mem_map_of_mem hgm)
      exact absurd (by simpa [Wide.dummy] using hgn) this
    | some f =>
      rw [h2] at h1
      cases h1
      exact List.mem_of_find?_eq_some h2
  obtain ⟨g', -, rfl⟩ := List.mem_map.1 hfd
  cases hty

/-- **`safecc --safe`, from the C source to the process** (§5.1.2.2.3). The
driver compiles a program `pg` with the checks of the safe profile: the one
that `elabProgram` gives with `guard := true`, and the checks that
`Front.Moves.program` puts in for pointers that move, here for one file `path`
with the translation unit `tu`. Nothing is asked of how `pg` is made.
The compiler takes `prog` for it (`forTarget`), on RV32 the program with 64-bit
integers lowered, for which the lowering must be proved (`Wide.okProg`). Let the
check of the profile accept `pg` (`check`; `Wide.withAdded` puts empty functions
in front for those of the lowering), and let it be the program that the
elaborator gives without the checks, with checks put in: `relProgram`, a
comparison of the two programs that computes. The C program has as much less
memory than the executable as the functions of the lowering may need
(`Wide.userPlatform`). For a program that the lowering does not change
(`Wide.changes`), and so on RV64, nothing is in front and the memory is that of
the executable.

If `main` returns `v` with the memory `m'` in the surface semantics, with the
addresses and the frames of the executable, then `v` is a value of `int`, the
process that the executable makes does not fail and does not run forever, and

* it terminates with exit status `v` and the accesses of `main` to devices as
  its trace, and with no other, or
* a check has ended it: it terminates with status 134 (`trapStatus`), and
  with no other.

With `loose = false`, where the comparison accepts only checks that cannot
fire in a run that has a meaning in the surface semantics, the second case
does not occur. With `loose = true` it can: `m[0][3]` for `int m[2][3]` has a
meaning there, since the surface semantics bounds pointers by the whole
object, but not in C (§6.5.6p8). -/
theorem driver_compileSafe_src {t : Target} {path : String} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog pg pu p0 : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} {dev : Nat → Nat → Bool} {loose : Bool} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (hf : Front.forTarget t pg true = .ok prog)
    (hw : Wide.changes t pg = true → Wide.okProg t.dataModel pg = true)
    (hu0 : Elab.elabProgram t [(path, tu)] = .ok pu)
    (hrel : Guard.relProgram loose t.dataModel pg pu = true)
    (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used))
    (hchk : check t (Wide.withAdded t pg true) dev = .ok ())
    (hdev : ∀ a s, dev a s = true → inDevice o.pf a s = true)
    (hc : compileChecked t prog ly = .ok o)
    (hst : startProgram t prog (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true)
      (os ++ argvObjs (fs.lookup "main"))
      ((Wide.addedFuns t pg true ++ Front.Fp.needed used).map (·.name) ++ startFuns fs) m0)
    {ctx0 : Ctx Stmt} (hst0 : startProgram t (Front.Fp.withFuns ((Wide.addedFuns t pg true).map Wide.dummy)
      (Front.Fp.withFuns (Front.Fp.needed used) p0)) (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true) = .ok (ctx0, m, p)) :
    let L := Rv.eflts (o.cfg t)
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
    ∀ v m', ({ funs := fun g => fs.lookup g, room := (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true).frameRoom, objs := os,
               startFrame := o.pf.frame ".start", fst := callStore ctx0 } : LProg).Returns t.dataModel
            ((fun x => (ctx.globals.lookup x).getD default) ".argv")
            (lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) v m' →
      t.dataModel.inRange .int v.toInt ∧ L.Safe s ∧
      ((∀ x tr, L.Terminates s x tr ↔
          x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∨
        loose = true ∧ ∃ tr0, ∀ x tr, L.Terminates s x tr ↔ x = trapStatus ∧ tr = tr0) ∧
      ¬ L.Diverges s := by
  obtain ⟨ctx1, hst1, hgl1, hbeh⟩ := checked_core ht hf hw hc hst hp hs
  -- the program without the checks starts alike
  obtain ⟨hfront, hrelW⟩ := front_rel ht hf hu0 hrel h0 hchk
  obtain ⟨ctxu, hstu, hctx⟩ := Guard.startProgram_rel ht hrelW hst1
  have hgl : ctx.globals = ctxu.globals := by rw [← hgl1, hctx]
  rw [hgl] at hu ⊢
  obtain ⟨m1, h1, h2⟩ := driver_core_run_front ht hu hmain hu0 hfront h0 (userPlatform_frame t pg (Stk.stackPlatform o.pf o.top) true) hstu rfl hi
    (dv := {}) (st := callStore ctx0) fun c h I => by rw [hst0] at h; cases h; exact storeOk_input I
  refine ⟨m1, h1, fun v m' hr => ?_⟩
  have h2 := h2 v m' hr
  obtain ⟨hin, n, hn⟩ := h2 (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true).input (DevOk.none _)
  obtain ⟨hsafe, hrun⟩ := Guard.cChecked_rel ht hrelW hchk
    (fun a s h => (Wide.userPlatform_inDevice t pg (Stk.stackPlatform o.pf o.top) true a s).trans (hdev a s h)) hst1 hn
  obtain ⟨hS, hT, hD, -⟩ := hbeh hsafe
  -- one run of the machine is the only one
  have hone : ∀ x tr0, (cChecked ctx1).Terminates (Wide.mainCall p m) x tr0 →
      (∀ y tr, (Rv.eflts (o.cfg t)).Terminates s y tr ↔ y = x ∧ tr = deviceEvents o.pf tr0) ∧
        ¬ (Rv.eflts (o.cfg t)).Diverges s := by
    intro x tr0 h
    refine ⟨fun y tr => ?_, fun hd => h.not_diverges (hD.mpr hd)⟩
    rw [hT y tr]
    constructor
    · rintro ⟨tr1, g1, rfl⟩
      obtain ⟨rfl, rfl⟩ := g1.unique h
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, h, rfl⟩
  rcases hrun with h | ⟨hl, tr0, h⟩
  · obtain ⟨h3, h4⟩ := hone _ _ h
    exact ⟨hin, hS, .inl h3, h4⟩
  · obtain ⟨h3, h4⟩ := hone _ _ h
    exact ⟨hin, hS, .inr ⟨hl, _, h3⟩, h4⟩

/-- **`safecc --bounded`, from the C source to the process.** As
`driver_compileSafe_src`, and the layout has room for the program's bound on
memory (`bounded`). Then the process never fails, whatever the program does,
and ends or runs forever as the core program does in the checked semantics,
also where the surface semantics gives `main` no meaning. -/
theorem driver_compileBounded_src {t : Target} {path : String} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog pg pu p0 : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} {dev : Nat → Nat → Bool} {loose : Bool} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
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
    let L := Rv.eflts (o.cfg t)
    (∃ ctx1, startProgram t (Wide.withAdded t pg true) (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true) = .ok (ctx1, m, p) ∧
      L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔ ∃ tr0, (cChecked ctx1).Terminates (Wide.mainCall p m) x tr0 ∧ deviceEvents o.pf tr0 = tr) ∧
      ((cChecked ctx1).Diverges (Wide.mainCall p m) ↔ L.Diverges s) ∧
      (∀ tr, L.Observes s tr ↔ ∃ tr0, (cChecked ctx1).Observes (Wide.mainCall p m) tr0 ∧ tr <+: deviceEvents o.pf tr0)) ∧
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
    ∀ v m', ({ funs := fun g => fs.lookup g, room := (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true).frameRoom, objs := os,
               startFrame := o.pf.frame ".start", fst := callStore ctx0 } : LProg).Returns t.dataModel
            ((fun x => (ctx.globals.lookup x).getD default) ".argv")
            (lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) v m' →
      t.dataModel.inRange .int v.toInt ∧
      ((∀ x tr, L.Terminates s x tr ↔
          x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∨
        loose = true ∧ ∃ tr0, ∀ x tr, L.Terminates s x tr ↔ x = trapStatus ∧ tr = tr0) ∧
      ¬ L.Diverges s := by
  obtain ⟨m1, h1, h2⟩ := driver_compileSafe_src ht hu hmain hf hw hu0 hrel h0 hchk hdev hc hst hp hs hi hst0
  exact ⟨compileBounded_wide ht (Wide.forTarget_lower ht hf) hw hchk hdev hc hb hst hp hs, m1, h1,
    fun v m' hr => ⟨(h2 v m' hr).1, (h2 v m' hr).2.2⟩⟩

end safecc.Safe
