-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabLinked
import safecc.Front.Sem.Loop
import safecc.C.MachineLoop

/-!
# The elaborator on a program whose `main` does not return

`linkedUnit_runStaticM` starts from an execution in which `main` returns. Here is the same for the turns of a loop in `main`: where
`LProg.Reaches` gets to a memory after `n` turns, the core program does (`Machine.LoopCall`), with the same memory.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

/-- **The turns of the loop of `main` in the core program**, for the core program of the translation unit with
the functions `hf` before its own, as in `linkedUnit_runStaticM`, and a `main` without parameters. -/
theorem linkedUnit_loops {t : Target} {pf : Platform} {frame : String → Nat}
    {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj} {p0 prog : Program}
    {used : List String} {ctx : Ctx Stmt} {m : Mem} {mainPtr : Pointer} (hs : PSane t.dataModel)
    (hdmt : t.dataModel = .lp64 ∨ t.dataModel = .ilp32)
    (hu : lunit t.dataModel frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f → f.params = [])
    (he : Elab.elabUnit t.dataModel tu = .ok (p0, used)) {hf : List FunDef} (hfront : InFront p0 hf)
    (hprog : prog = { p0 with funs := hf ++ p0.funs })
    (hst : startProgram t prog pf = .ok (ctx, m, mainPtr)) (hfr : pf.frame = frame)
    {st : FpStore} (hsto : StoreOk ctx st) {dv : Platform} (hdev : DevOk dv ctx.platform) :
    ∃ m0, InitMem t.dataModel t.xlen pf (os ++ argvObjs (fs.lookup "main"))
        (hf.map (·.name) ++ startFuns fs) m0 ∧
      ∀ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 →
        ∀ n m', ({ funs := fun g => fs.lookup g, room := pf.frameRoom, objs := os,
                   startFrame := frame ".start", fst := st, pf := dv } : LProg).Reaches t.dataModel
            (lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) n m' →
          Machine.LoopCall ctx mainPtr m n m' := by
  have hsz : t.dataModel.sizeOf (sizeKind t.dataModel) = t.dataModel.sizeofLong := by
    rcases hdmt with e | e <;> rw [e] <;> decide
  have hszp : t.dataModel.sizeOf (sizeKind t.dataModel) = t.dataModel.sizeofPointer := by
    rcases hdmt with e | e <;> rw [e] <;> decide
  generalize hptrs : (fun x => (ctx.globals.lookup x).getD default) = ptrs at hu ⊢
  have hptrs' : ∀ x p, ctx.globals.lookup x = some p → ptrs x = p := fun x p h => by
    rw [← hptrs]; simp [h]
  obtain ⟨E, hco, hpos, -, hft, hot, f, hfm, hret, funs, hfnames, hel, hcase⟩ :=
    elabUnit_progG hs frame ptrs hu (fun f h => .inl (hmain f h)) he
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
    refine ⟨m0, hinit, fun m1 hl n m' hr => ?_⟩
    obtain ⟨rfl, hsm⟩ := hrun m1 hl
    have hcf := coreFuns_ofG hfnames
      (fun fd hfd => hptr fd (by rw [hpf, hfuns]; exact List.mem_append_right _ hfd))
      (fun fd hfd => by
        obtain ⟨f, h1, h2, h3, h4, h5⟩ := hel fd hfd
        exact ⟨f, h1, h2, h3, h4, fun ctx call' a b c d st hst' pf hpf qs hq => (h5 ctx call' a b c d st hst' pf hpf qs hq).ret⟩)
      (elFacts_end hel hdm htenv hga (by rw [startProgram_mainName hst, hmn]))
      (elFacts_norm hel hdm htenv hga) hdm htenv hga
    obtain ⟨d, e, call, f', hJ, hf1, -, hroom, hturn⟩ := hr
    have hf1 : fs.lookup "main" = some f' := hf1
    rw [hfm] at hf1
    cases hf1
    have hcalls := justified_callOk
      (P := { funs := fun g => fs.lookup g, room := pf.frameRoom, objs := os,
              startFrame := frame ".start", fst := st, pf := dv })
      (prog_bodiesOk hs hdm hu hft' hcf rfl (by rw [hplat, hfr]) (by rw [hplat]) htenv hsto hdev)
    -- the calls that come to a loop, by induction on how deep it is
    have hK : ∀ e, KOk t.dataModel ctx (LProg.CallTurns t.dataModel
        { funs := fun g => fs.lookup g, room := pf.frameRoom, objs := os,
          startFrame := frame ".start", fst := st, pf := dv } e) := by
      intro e
      induction e with
      | zero => exact fun _ _ _ _ _ _ _ _ _ h => h.elim
      | succ e ih =>
        rintro g r ts vs m n m' hm hvs ⟨d, call, f, ma, qs, mb, hJ, hg, rfl, rfl, hroom, hal, hst, hturn⟩ p hp
        have hg : fs.lookup g = some f := hg
        have hcg : g ∈ funs.map (·.name) := by rw [hfnames]; exact lookup_mem_keys hg
        obtain ⟨fd, hfd, rfl⟩ := List.mem_map.1 hcg
        obtain ⟨f1, h1, h2, h3, h4, h5⟩ := hel fd hfd
        rw [hg] at h1
        cases h1
        obtain ⟨p', id, hfp, hpid, hfu⟩ := hptr fd (by rw [hpf, hfuns]; exact List.mem_append_right _ hfd)
        rw [hp] at hfp
        cases hfp
        obtain ⟨hfm', hlok⟩ := lunit_mem hu _ f hg
        obtain ⟨-, h8, hty⟩ := lfunOk_facts hlok
        have hft1 := hft' _ f hg
        obtain ⟨hmb, hql, ids, -, hent⟩ := lenter_core hs hdm (by rw [htenv]; exact hft1.1) hft1.2 hp hpid hfu
          (by rw [hplat, hfr, hfm']) h2 h3 h4 (fun t h => ⟨(hty t h).1, (hty t h).2.1⟩) (fun t h => (hty t h).2.2) h8 hm hvs
          (by rw [hplat]; exact hroom) hal hst
        have hok := hcalls d call hJ
        have hag := h5 ctx call hdm htenv hga (fun g f' hg => by
          obtain ⟨q, _, _, hq, -⟩ := hcf g f' hg
          have := hok g f' hg
          rw [show corePtr ctx g = q by simp [corePtr, hq]] at this
          exact ⟨q, hq, this⟩) st hsto _ hdev qs hql
        exact ⟨fd, _, ids, mb, by unfold act; rw [show List.map (·.2) f.params = f.tys from rfl, hent (coreFunType f.ret f.tys false) (callable_refl ..)], hag.loop ih _ _ _ hmb hturn⟩
    have hok := hcalls d call hJ
    -- the core function `main`
    obtain ⟨fd, hfd, hfdn⟩ : ∃ fd ∈ funs, fd.name = "main" := by
      have : "main" ∈ funs.map (·.name) := by rw [hfnames]; exact lookup_mem_keys hfm
      obtain ⟨fd, h1, h2⟩ := List.mem_map.1 this
      exact ⟨fd, h1, h2⟩
    obtain ⟨f1, h1, h2, h3, h4, h5⟩ := hel fd hfd
    rw [hfdn, hfm] at h1
    cases h1
    obtain ⟨p, id, hfp, hpid, hfu⟩ := hptr fd (by rw [hpf, hfuns]; exact List.mem_append_right _ hfd)
    have hpe : p = mainPtr := by
      rw [hfdn, ← hmn, hmp] at hfp
      exact (Option.some.inj hfp).symm
    subst hpe
    have htys : f.tys = [] := by simp [LFun.tys, hp]
    have hps : fd.params = [] := by rw [htys] at h3; simpa using h3
    have hag := h5 ctx call hdm htenv hga (fun g f' hg => by
      obtain ⟨q, _, _, hq, -⟩ := hcf g f' hg
      have := hok g f' hg
      rw [show corePtr ctx g = q by simp [corePtr, hq]] at this
      exact ⟨q, hq, this⟩) st hsto _ hdev [] (by simp [hp])
    have hframe : ctx.platform.frame fd.name = f.frame := by rw [hplat, hfr, hfdn, (lunit_mem hu "main" f hfm).1]
    have hlook := lookupFun_ok hsm.2.1 hfp hpid hfu (by rw [hframe, hplat]; exact hroom)
    rw [hframe] at hlook
    have hl := hag.loop (hK e) _ _ _ (hsm.frames _) hturn
    rw [hps] at hl
    refine ⟨fd, [], [], _, ?_, hl⟩
    have hty : fd.type = mainType := by
      simp [Fun.type, h2, hret, hps, mainType]
    have hbp : ∀ m, Interp.bindParams ctx mainType mainType [] [] m = .ok (([], []), m) := fun _ => rfl
    ev_simp [enterFun, asPtr, hlook, hty, hps, hbp]
  · rw [hmain f hfm] at hp
    simp at hp

end safecc.Front.Sem
