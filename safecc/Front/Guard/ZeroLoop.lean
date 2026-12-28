-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.MachineLoop
import safecc.Front.Guard.ZeroSim

/-!
# The turns of a loop with objects set to 0

`zAll` relates executions that give a result; so it relates the turns of a loop, one by one: with some objects set to 0 (`Front.Zero`)
the program makes the same turns, to memories with the same events (`callZero_loop`).
-/

namespace safecc.Front.Guard.Zero

open safecc.C safecc.C.Interp safecc.C.Machine safecc.Front.Zero

variable {X : Nat} {ctx : Ctx Stmt} {F : List (AllocId × FunDef)}

theorem turns_zero (hz : ∀ n, ZAll X ctx F n) {env : C.Env} {c st : Option Expr} {b : Stmt} (xs : List Ident) {n : Nat} {m m1 : Mem}
    (h : Turns ctx env c st b n m m1) : ∀ m', MR X m m' →
    ∃ m1', Turns (other ctx F) env c st (put ctx.dm ctx.tenv xs b) n m' m1' ∧ MR X m1 m1' := by
  induction h with
  | zero => exact fun m' hm => ⟨m', .zero, hm⟩
  | @next n m ma f o mb mc md h1 h2 ho h3 _ ih =>
    intro m' hm
    obtain ⟨ma', g1, hma⟩ : ∃ ma', Machine.Goes (other ctx F) env c m' ma' ∧ MR X ma ma' := by
      cases c with
      | none => cases h1; exact ⟨m', rfl, hm⟩
      | some e =>
        obtain ⟨g, v, m0, h4, h5⟩ := h1
        obtain ⟨w, m0', ⟨N, h6⟩, hm0, hv⟩ := (hz g).rv env e m m' v m0 hm h4
        obtain ⟨t, ma', h7, hma, ht⟩ := (ref_truth hv).run m0 m0' true ma hm0 (act_ok.1 h5)
        subst ht
        exact ⟨ma', ⟨N, w, m0', h6 N (Nat.le_refl _), act_ok.2 h7⟩, hma⟩
    obtain ⟨o', mb', ⟨N, g2⟩, hmb, hor⟩ := (hz f).stmt env b none xs ma ma' o mb hma h2
    have ho' : o' = o := by
      rcases ho with rfl | rfl <;> cases hor <;> rfl
    subst ho'
    obtain ⟨mc', g3, hmc⟩ : ∃ mc', Machine.Steps (other ctx F) env st mb' mc' ∧ MR X mc mc' := by
      cases st with
      | none => cases h3; exact ⟨mb', rfl, hmb⟩
      | some e =>
        obtain ⟨g, v, h4⟩ := h3
        obtain ⟨w, mc', ⟨N, h6⟩, hmc, -⟩ := (hz g).rv env e mb mb' v mc hmb h4
        exact ⟨mc', ⟨N, w, h6 N (Nat.le_refl _)⟩, hmc⟩
    obtain ⟨md', g4, hmd⟩ := ih mc' hmc
    exact ⟨md', .next g1 (g2 N (Nat.le_refl _)) ho g3 g4, hmd⟩

theorem loopAt_zero {T : FunDef → FunDef} (hF : FunsR ctx F T) (hT : ∀ f, ∃ xs, (T f).body = put ctx.dm ctx.tenv xs f.body)
    (hz : ∀ n, ZAll X ctx F n) {env : C.Env} {s : Stmt} {n : Nat} {m m1 : Mem}
    (h : LoopAt ctx env s m n m1) : ∀ (xs : List Ident) m', MR X m m' →
    ∃ m1', LoopAt (other ctx F) env (put ctx.dm ctx.tenv xs s) m' n m1' ∧ MR X m1 m1' := by
  induction h with
  | «while» h =>
    intro xs m' hm
    obtain ⟨m1', h1, h2⟩ := turns_zero hz xs h m' hm
    exact ⟨m1', .while h1, h2⟩
  | «for» h =>
    intro xs m' hm
    obtain ⟨m1', h1, h2⟩ := turns_zero hz xs h m' hm
    exact ⟨m1', .for h1, h2⟩
  | left _ ih =>
    intro xs m' hm
    obtain ⟨m1', h1, h2⟩ := ih xs m' hm
    exact ⟨m1', .left h1, h2⟩
  | @right env s1 s2 f m ma n mb h _ ih =>
    intro xs m' hm
    obtain ⟨o, ma', ⟨N, h1⟩, hma, hor⟩ := (hz f).stmt env s1 none xs m m' _ ma hm h
    cases hor
    obtain ⟨m1', h2, h3⟩ := ih xs ma' hma
    exact ⟨m1', .right (h1 N (Nat.le_refl _)) h2, h3⟩
  | @block env ds s env1 ids m ma n mb h _ ih =>
    intro xs m' hm
    obtain ⟨r, ma', h1, hma, hr⟩ := (ref_allocObjects (F := F)).run m m' _ ma hm (act_ok.1 h)
    subst hr
    obtain ⟨m1', h2, h3⟩ := ih xs ma' hma
    exact ⟨m1', .block (act_ok.2 h1) h2, h3⟩
  | @doWhile env c b f o m ma n mb h ho ht =>
    intro xs m' hm
    obtain ⟨o', ma', ⟨N, h1⟩, hma, hor⟩ := (hz f).stmt env b none xs m m' _ ma hm h
    have ho' : o' = o := by
      rcases ho with rfl | rfl <;> cases hor <;> rfl
    subst ho'
    obtain ⟨m1', h2, h3⟩ := turns_zero hz xs ht ma' hma
    exact ⟨m1', .doWhile (h1 N (Nat.le_refl _)) ho h2, h3⟩
  | @ite env c s1 s2 t m ma n mb h _ ih =>
    intro xs m' hm
    obtain ⟨g, v, m0, h4, h5⟩ := h
    obtain ⟨w, m0', ⟨N, h6⟩, hm0, hv⟩ := (hz g).rv env c m m' v m0 hm h4
    obtain ⟨t', ma', h7, hma, ht⟩ := (ref_truth hv).run m0 m0' t ma hm0 (act_ok.1 h5)
    subst ht
    obtain ⟨m1', h2, h3⟩ := ih xs ma' hma
    refine ⟨m1', .ite ⟨N, w, m0', h6 N (Nat.le_refl _), act_ok.2 h7⟩ ?_, h3⟩
    split
    · rename_i ht; simpa [ht] using h2
    · rename_i ht; simpa [ht] using h2
  | labeled _ ih =>
    intro xs m' hm
    obtain ⟨m1', h1, h2⟩ := ih xs m' hm
    exact ⟨m1', .labeled h1, h2⟩
  | @call env fty e es f fv m ma g vs mb fd env1 ids mc n md h1 h2 h3 _ ih =>
    intro xs m' hm
    obtain ⟨w, ma', ⟨N, h4⟩, hma, hv⟩ := (hz f).rv env e m m' fv ma hm h1
    obtain ⟨ws, mb', ⟨N2, h5⟩, hmb, hvs⟩ := (hz g).args env es ma ma' vs mb hma h2
    obtain ⟨r, mc', h6, hmc, hr⟩ := (ref_enterFun hF hv (fty := fty) hvs).run mb mb' _ mc hmb (act_ok.1 h3)
    subst hr
    obtain ⟨ys, hy⟩ := hT fd
    obtain ⟨m1', h7, h8⟩ := ih ys mc' hmc
    exact ⟨m1', .call (h4 N (Nat.le_refl _)) (h5 N2 (Nat.le_refl _)) (act_ok.2 h6) (by rw [hy]; exact h7), h8⟩

/-- `main` comes to the same turns of its loop with some objects set to 0, with the same events. -/
theorem loopCall_zero {xs : List (Ident × Ident)} {p : Pointer} {m m1 : Mem} {n : Nat} (hw : m.WF)
    (hb : ∀ a ∈ m.allocs, a.base + a.size < 2 ^ (8 * ctx.dm.sizeofPointer)) (hl : m.limit ≤ 2 ^ (8 * ctx.dm.sizeofPointer))
    (h : LoopCall ctx p m n m1) :
    ∃ m1', LoopCall (other ctx (ctx.funcs.map fun f => (f.1, putFun ctx.dm ctx.tenv xs f.2))) p m n m1' ∧ m1'.events = m1.events := by
  have hF : FunsR ctx (ctx.funcs.map fun f => (f.1, putFun ctx.dm ctx.tenv xs f.2)) (putFun ctx.dm ctx.tenv xs) := by
    refine ⟨fun id f h => ?_, fun f => rfl⟩
    generalize ctx.funcs = l at h
    induction l with
    | nil => cases h
    | cons a l ih =>
      simp only [List.map_cons, List.lookup] at h ⊢
      split at h
      · cases h; rfl
      · exact ih h
  have hm : MR (2 ^ (8 * ctx.dm.sizeofPointer)) m m :=
    ⟨rfl, .of_get rfl fun i a b h1 h2 => by
      rw [h1] at h2; cases h2
      have ha := List.mem_of_getElem? h1
      exact ⟨rfl, .refl .refl _, hw a ha, hb a ha⟩, hl⟩
  obtain ⟨fd, env, ids, ma, h1, h2⟩ := h
  obtain ⟨r, ma', h3, hma, hr⟩ := (ref_enterFun hF (.refl (.ptr p)) (fty := mainType) .nil).run m m _ ma hm (act_ok.1 h1)
  subst hr
  obtain ⟨m1', h4, h5⟩ := loopAt_zero hF (fun f => ⟨_, rfl⟩) (zAll rfl hF (fun f => ⟨_, rfl⟩)) h2 _ ma' hma
  exact ⟨m1', ⟨_, env, ids, ma', act_ok.2 h3, h4⟩, h5.events⟩

end safecc.Front.Guard.Zero
