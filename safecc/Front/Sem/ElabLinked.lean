-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabRun

/-!
# The program with the functions for floating-point arithmetic in front

`elabProgram` puts the functions for floating-point arithmetic that a
program uses in front of its own (`Fp.needed`), so start-up gives them
the first addresses after the objects. Here is `elabUnit_runStaticM` for
such a program: the core program of a translation unit with any functions
`hs` in front whose names start with `Fp.pre`, which no identifier of the
translation unit does (`implName`, §7.1.3p1), or are of no function and no
object of the unit, as those of the lowering of 64-bit integers
(`safecc.Front.Wide.lower` checks that). The memory the program
starts with has them too (`InitMem`, with their names before those of
`startFuns`); nothing else changes.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

/-- The functions `hs` may be in front of the program `p`: their names are
distinct, and each is reserved for the implementation, or names no
function and no object of `p`. -/
structure InFront (p : Program) (hs : List FunDef) : Prop where
  nodup : (hs.map (·.name)).Nodup
  pre : ∀ y ∈ hs.map (·.name), y.startsWith Fp.pre = true ∨
    (y ∉ p.funs.map (·.name) ∧ y ∉ p.globals.map (·.name))

/-- **The elaborator proved for a program with functions in front.** As
`elabUnit_runStaticM`, for the core program of the translation unit with
the functions `hs` before its own (`InFront`), and with a storage `st` of
the operations on floating types that is the program's (`StoreOk`). -/
theorem linkedUnit_runStaticM {t : Target} {pf : Platform} {frame : String → Nat}
    {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj} {p0 prog : Program}
    {used : List String} {ctx : Ctx Stmt} {m : Mem} {mainPtr : Pointer} (hs : PSane t.dataModel)
    (hdmt : t.dataModel = .lp64 ∨ t.dataModel = .ilp32)
    (hu : lunit t.dataModel frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabUnit t.dataModel tu = .ok (p0, used)) {hf : List FunDef} (hfront : InFront p0 hf)
    (hprog : prog = { p0 with funs := hf ++ p0.funs })
    (hst : startProgram t prog pf = .ok (ctx, m, mainPtr)) (hfr : pf.frame = frame)
    {st : FpStore} (hsto : StoreOk ctx st) {dv : Platform} (hdev : DevOk dv ctx.platform) :
    ∃ m0, InitMem t.dataModel t.xlen pf (os ++ argvObjs (fs.lookup "main"))
        (hf.map (·.name) ++ startFuns fs) m0 ∧
      ZeroObjs t.dataModel (os ++ argvObjs (fs.lookup "main"))
        (fun x => (ctx.globals.lookup x).getD default) m0 ∧
      (∀ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 →
        m = lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) ∧
      ∀ v m', ({ funs := fun g => fs.lookup g, room := pf.frameRoom, objs := os,
                 startFrame := frame ".start", fst := st, pf := dv } : LProg).RunsFrom
          t.dataModel (fun x => (ctx.globals.lookup x).getD default) m0 v m' →
        t.dataModel.inRange .int v.toInt ∧ ∃ N, ∀ n, N ≤ n →
          runMain t prog pf n = .ok (.int .int v.toInt, m') ∧
            runProgram t prog n pf = .ok v.toInt := by
  have hsz : t.dataModel.sizeOf (sizeKind t.dataModel) = t.dataModel.sizeofLong := by
    rcases hdmt with e | e <;> rw [e] <;> decide
  have hszp : t.dataModel.sizeOf (sizeKind t.dataModel) = t.dataModel.sizeofPointer := by
    rcases hdmt with e | e <;> rw [e] <;> decide
  generalize hptrs : (fun x => (ctx.globals.lookup x).getD default) = ptrs at hu ⊢
  have hptrs' : ∀ x p, ctx.globals.lookup x = some p → ptrs x = p := fun x p h => by
    rw [← hptrs]; simp [h]
  obtain ⟨E, hco, hpos, -, hft, hot, f, hfm, hret, funs, hfnames, hel, hcase⟩ :=
    elabUnit_progG hs frame ptrs hu hmain he
  have hco : defineAll t.dataModel prog.composites [] = some E := by rw [hprog]; exact hco
  have hob := lunit_objs hu
  have hft' : ∀ g f, fs.lookup g = some f → TExt f.σ.tags E ∧ ∀ ci ∈ f.σ.tags, 0 < ci.size :=
    fun g f hf => hft (g, f) (lookup_mem hf)
  have hpf : prog.funs = hf ++ p0.funs := by rw [hprog]
  have hnames : prog.funs.map (·.name) = hf.map (·.name) ++ p0.funs.map (·.name) := by
    rw [hpf, List.map_append]
  -- the functions in front have other names than the others
  have hndF : ∀ (l : List String), p0.funs.map (·.name) = l → l.Nodup →
      (∀ y ∈ l, y.startsWith Fp.pre = false) → (hf.map (·.name) ++ l).Nodup := fun l h0 h1 h2 =>
    List.nodup_append.2 ⟨hfront.nodup, h1, fun a ha b hb e => by
      rcases hfront.pre a ha with h | h
      · rw [e, h2 b hb] at h; cases h
      · rw [e, h0] at h; exact h.1 hb⟩
  have hobjF : ∀ (os' : List LObj), GlobalsR t.dataModel ptrs fs os' p0.globals os' →
      (∀ o ∈ os', o.name.startsWith Fp.pre = false) →
      ∀ y ∈ hf.map (·.name), ∀ o ∈ os', y ≠ o.name := fun os' hg h y hy o ho e => by
    rcases hfront.pre y hy with h' | h'
    · rw [e, h o ho] at h'; cases h'
    · rw [e, hg.names] at h'; exact h'.2 (List.mem_map_of_mem ho)
  have hobn : ∀ o ∈ os, o.name.startsWith Fp.pre = false := fun o ho =>
    implName_fp (lunit_objImpl hu o ho)
  rw [hfm]
  rcases hcase with ⟨hp, hgr, hmn, hfuns⟩ | ⟨hp, gs, hgr, hgl, hmn, hfuns⟩
  · -- `int main(void)`
    have hE : argvObjs (some f) = [] := by simp [argvObjs, hp]
    have hsf : hf.map (·.name) ++ startFuns fs = prog.funs.map (·.name) := by
      rw [hnames, hfuns, hfnames]; simp [startFuns, hfm, hp]
    rw [hE, List.append_nil, hsf]
    obtain ⟨hond, hdisj⟩ := lunit_distinct hu
    have hgr0 := hgr
    have hgr : GlobalsR t.dataModel ptrs fs os prog.globals os := by rw [hprog]; exact hgr
    have hmn : prog.main = "main" := by rw [hprog]; exact hmn
    obtain ⟨hdm, htenv, hplat, hmp, hptr, hga, m0, hzero, hinit, hrun⟩ := static_start hs hptrs' hgr hco
      hpos (by rw [hnames, hfuns, hfnames]; exact hndF _ (by rw [hfuns, hfnames]) (lunit_names _ _ _ _ hu) (lunit_noFp hu))
      (fun o ho => ⟨hot o ho, (hob o ho).1, (hob o ho).2⟩)
      (fun _ _ _ => ⟨hsz, hszp⟩) hond (by
        rw [hnames, hfuns, hfnames]
        intro y hy
        rcases List.mem_append.1 hy with hy | hy
        · exact hobjF os hgr0 hobn y hy
        · exact hdisj y hy)
      (fun g f hf => by
        rw [hnames, hfuns, hfnames]; exact List.mem_append_right _ (lookup_mem_keys hf)) hst
    refine ⟨m0, hinit, hzero, fun m1 hl => (hrun m1 hl).1, fun v m' hr => ?_⟩
    obtain ⟨m1, hl, hret'⟩ := hr
    obtain ⟨rfl, hsm⟩ := hrun m1 hl
    have hcf := coreFuns_ofG hfnames
      (fun fd hfd => hptr fd (by rw [hpf, hfuns]; exact List.mem_append_right _ hfd))
      (fun fd hfd => by
        obtain ⟨f, h1, h2, h3, h4, h5⟩ := hel fd hfd
        exact ⟨f, h1, h2, h3, h4, fun ctx call' a b c d st hst' pf hpf qs hq => (h5 ctx call' a b c d st hst' pf hpf qs hq).ret⟩)
      (elFacts_end hel hdm htenv hga (by rw [startProgram_mainName hst, hmn]))
      (elFacts_norm hel hdm htenv hga) hdm htenv hga
    obtain ⟨hv, hN⟩ := prog_main hs hdm hu hft' hcf rfl (by rw [hplat, hfr]) (by rw [hplat])
      htenv hsto hdev ⟨f, hfm, hret, hp⟩ hsm hret'
    rw [show corePtr ctx "main" = mainPtr by simp [corePtr, ← hmn, hmp]] at hN
    exact run_finish hst hv hN
  · -- `int main(int argc, char **argv)`
    have hne : f.params ≠ [] := fun h => by rw [h] at hp; cases hp
    have hE : argvObjs (some f) = [argvObj] := by simp [argvObjs, hne]
    have hsf : hf.map (·.name) ++ startFuns fs = prog.funs.map (·.name) := by
      rw [hnames, hfuns, List.map_append, withRet0_names, hfnames]
      simp [startFuns, hfm, hne, startFun]
    rw [hE, hsf]
    obtain ⟨hnd, hond, hdisj, hfp, hfn⟩ := args_names hu hfnames
    have hmn : prog.main = ".start" := by rw [hprog]; exact hmn
    have hgr' : GlobalsR t.dataModel ptrs fs (os ++ [argvObj]) prog.globals (os ++ [argvObj]) := by
      rw [hprog]; show GlobalsR _ _ _ _ p0.globals _
      rw [hgl]; exact (hgr.append globalsR_argv).mono fun o ho => List.mem_append_left _ ho
    obtain ⟨hdm, htenv, hplat, hmp, hptr, hga, m0, hzero, hinit, hrun⟩ := static_start hs hptrs' hgr' hco
      hpos (by rw [hnames, hfuns]; exact hndF _ (by rw [hfuns]) hnd hfp)
      (fun o ho => by
        rcases List.mem_append.1 ho with ho | ho
        · exact ⟨hot o ho, (hob o ho).1, (hob o ho).2⟩
        · rw [List.mem_singleton] at ho
          subst ho
          exact argvObj_ok (main_ptrBound hu hfm hp) E)
      (fun _ _ _ => ⟨hsz, hszp⟩) hond (by
        rw [hnames, hfuns]
        intro y hy
        rcases List.mem_append.1 hy with hy | hy
        · refine hobjF _ (by rw [hprog] at hgr'; exact hgr') (fun o ho => ?_) y hy
          rcases List.mem_append.1 ho with ho | ho
          · exact hobn o ho
          · rw [List.mem_singleton] at ho; subst ho; decide
        · exact hdisj y hy)
      (fun g f hf => by rw [hnames, hfuns]; exact List.mem_append_right _ (hfn g f hf)) hst
    have hnone : ∀ o ∈ [argvObj], o.init = none := by simp [argvObj]
    have hconst : ∀ o ∈ [argvObj], o.const = false := by simp [argvObj]
    refine ⟨m0, hinit, hzero, fun m1 hl => ?_, fun v m' hr => ?_⟩
    · have := (hrun m1 (by rw [linitObjs_append _ _ hnone]; exact hl)).1
      rwa [lprotect_append _ _ _ hconst] at this
    obtain ⟨m1, hl, hret'⟩ := hr
    obtain ⟨rfl, hsm⟩ := hrun m1 (by rw [linitObjs_append _ _ hnone]; exact hl)
    rw [lprotect_append _ _ _ hconst] at hsm hst
    have hcf := coreFuns_ofG (by rw [withRet0_names]; exact hfnames)
      (fun fd hfd => hptr fd (by
        rw [hpf, hfuns]; exact List.mem_append_right _ (List.mem_append_left _ hfd)))
      (withRet0_facts hel)
      (withRet0_end hel hdm htenv (fun o ho => hga o (List.mem_append_left _ ho))
        (by rw [hdm]; exact inRange_zero hs.sane _))
      (withRet0_norm hel hdm htenv fun o ho => hga o (List.mem_append_left _ ho))
      hdm htenv fun o ho => hga o (List.mem_append_left _ ho)
    obtain ⟨sp, id, hsp, hspid, hsf⟩ := hptr startFun (by rw [hpf, hfuns]; simp)
    obtain ⟨hv, hN⟩ := start_call hs hdm hu hft' hcf rfl (by rw [hplat, hfr]) (by rw [hplat]) rfl
      htenv hsto hdev hfm hret hp hsp hspid hsf (hga argvObj (by simp)) hsm hret'
    have hsp' : ctx.funPtrs.lookup ".start" = some sp := hsp
    rw [hmn, hsp'] at hmp
    cases hmp
    exact run_finish hst hv hN

end safecc.Front.Sem
