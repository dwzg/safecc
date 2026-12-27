-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Guard.Sim
import safecc.Front.Guard.ZeroSim
import safecc.Compiler.EraseStart
import safecc.Front.Sem.ElabStart
import safecc.Compiler.StackStart
import safecc.Compiler.SelStart
import safecc.Safe.Thm
import safecc.EndToEnd

/-!
# The run of `main` in a program with checks

Two programs that `relProgram` accepts start with the same memory
(`startProgram_rel`), since start-up (`C.startup`) does not depend on the
bodies of the functions. So the simulation `simAll` speaks of the call of
`main` (`runMain_checks`), and with it `Zero.callFun_zero`, about objects that are set to 0: `runMain_rel`.
-/

namespace safecc.Front.Guard

open safecc.C safecc.C.Interp safecc.Front.Sem

/-! ## What the comparison says -/

/-- What `relChecks` finds is so. -/
theorem relChecks_ok {loose : Bool} {dm : DataModel} {p q : Program} (h : relChecks loose dm p q = true) :
    p.composites = q.composites ∧ p.globals = q.globals ∧ p.main = q.main ∧ p.funs.length = q.funs.length ∧
      ∃ T, layouts dm q = some T ∧ (∀ c ∈ T, 0 < c.size) ∧
        ∀ x ∈ p.funs.zip q.funs, RelF loose dm T q.main (globalScope q) x.1 x.2 := by
  simp only [relChecks, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, sameList_eq sameGlobal_eq h4, h2, h3, ?_⟩
  split at h5
  · rename_i T hT
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h5
    refine ⟨T, hT, h5.1, fun x hx => ?_⟩
    have := h5.2 x hx
    simp only [relF, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨h6, h7, h8, h9⟩, h10⟩ := this
    exact ⟨h6, h7, h8, h9, relS_sound _ _ _ h10⟩
  · cases h5

theorem names_rel {loose : Bool} {dm : DataModel} {T : TypeEnv} {main : Ident} {G : Scope} :
    ∀ {fs gs : List FunDef}, fs.length = gs.length → (∀ x ∈ fs.zip gs, RelF loose dm T main G x.1 x.2) →
      fs.map (·.name) = gs.map (·.name)
  | [], [], _, _ => rfl
  | f :: fs, g :: gs, h, hr => by
    simp only [List.map_cons]
    rw [(hr (f, g) (by simp)).1, names_rel (by simpa using h) fun x hx => hr x (by simp [hx])]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h

theorem lookup_rel {R : FunDef → FunDef → Prop} : ∀ {ids : List AllocId} {fs gs : List FunDef},
    fs.length = gs.length → (∀ x ∈ fs.zip gs, R x.1 x.2) → ∀ id,
      ((ids.zip gs).lookup id = none ∧ (ids.zip fs).lookup id = none) ∨
        ∃ f g, (ids.zip fs).lookup id = some f ∧ (ids.zip gs).lookup id = some g ∧ R f g
  | [], _, _, _, _, _ => .inl ⟨rfl, rfl⟩
  | _ :: _, [], [], _, _, _ => .inl ⟨rfl, rfl⟩
  | i :: ids, f :: fs, g :: gs, h, hr, id => by
    simp only [List.zip_cons_cons, List.lookup]
    split
    · exact .inr ⟨f, g, rfl, rfl, hr (f, g) (by simp)⟩
    · exact lookup_rel (by simpa using h) (fun x hx => hr x (by simp [hx])) id
  | _ :: _, [], _ :: _, h, _, _ | _ :: _, _ :: _, [], h, _, _ => by simp at h

theorem zip_right {fs gs : List FunDef} (h : fs.length = gs.length) {g : FunDef} (hg : g ∈ gs) :
    ∃ f, (f, g) ∈ fs.zip gs := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hg
  refine ⟨fs[i]'(by omega), List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩⟩

/-! ## Start-up -/

/-- The allocations of `m` are the first ones of `m'`. -/
def Keeps (m m' : Mem) : Prop := m.places <+: m'.places

theorem ObjAt.keeps {ctx : Ctx Stmt} {m m' : Mem} {p : Pointer} {t : CType} (h : ObjAt ctx m p t)
    (he : Keeps m m') : ObjAt ctx m' p t := by
  intro z al hz
  obtain ⟨id, h1, h2⟩ := h z al hz
  obtain ⟨r, e⟩ := he
  refine ⟨id, h1, ?_⟩
  rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1]; exact h2

/-- Start-up allocates the objects of static storage duration, the last one
first in the list of their pointers, each of the size of its type
(§5.1.2p1, §6.2.4p3). -/
theorem startup_objs' {dm : DataModel} {xlen : Nat} {cs : List CompositeDef} {gs : List GlobalVar}
    {fs : List Ident} {pf : Platform} {r : Startup}
    (hz : ∀ t s a, sizeAlign dm r.tenv t = some (s, a) → 0 < s) (h : startup dm xlen cs gs fs pf = .ok r) :
    (∀ x t p, List.lookup x (gs.map fun g => (g.name, g.ty)).reverse = some t → r.globals.lookup x = some p →
      ∀ z al, sizeAlign dm r.tenv t = some (z, al) → ∃ id, p.prov = .alloc id ∧ r.mem.places[id]? = some (p.addr, z)) ∧
    ∀ x p, r.globals.lookup x = some p → ∃ id, p.prov = .alloc id ∧ id < r.mem.places.length := by
  unfold startup at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i E hE
  split at h
  · cases h
  split at h
  · cases h
  rename_i v1 hv1
  split at h
  · cases h
  rename_i v2 hv2
  split at h
  · cases h
  rename_i v3 hv3
  split at h
  · cases h
  rename_i v4 hv4
  cases h
  dsimp only at hz ⊢
  -- the objects
  have g1 := safecc.Safe.forIn_rel (P := fun (done : List GlobalVar) s =>
      ∀ x t p, List.lookup x (done.map fun g => (g.name, g.ty)) = some t → s.2.1.lookup x = some p →
        ∀ z al, sizeAlign dm E t = some (z, al) → ∃ id, p.prov = .alloc id ∧ s.1.places[id]? = some (p.addr, z))
      (Q := fun _ => True) (fun done g s r _ hs hf => ?_) gs (fun _ _ => trivial) [] _ _
      (fun x t p h => by cases h) hv1
  rotate_left
  · split at hf
    · rename_i s0 a0 hsz
      split at hf
      · rename_i m' id hal
        cases hf
        refine ⟨_, rfl, fun x t p h1 h2 z al h3 => ?_⟩
        have hx := Mem.alloc_extends hal
        have hnew : m'.places[id]? = some (m'.allocs[id]!.base, s0) := by
          have hp := hz _ _ _ hsz
          unfold Mem.alloc at hal
          dsimp only at hal
          split at hal
          · cases hal; simp [Mem.places, Nat.max_eq_left (Nat.succ_le_of_lt hp)]
          · cases hal
        simp only [List.map_cons, List.lookup] at h1 h2
        split at h1
        · rename_i hxg
          rw [hxg] at h2
          cases h1; cases h2
          rw [hsz] at h3; cases h3
          exact ⟨id, rfl, hnew⟩
        · rename_i hxg
          rw [hxg] at h2
          obtain ⟨id', h4, h5⟩ := hs x t p h1 h2 z al h3
          obtain ⟨r, e⟩ := hx.places
          refine ⟨id', h4, ?_⟩
          show m'.places[id']? = _
          rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h5).1]; exact h5
      · cases hf
    · cases hf
  have g0 : ∀ x p, v1.2.1.lookup x = some p → ∃ id, p.prov = .alloc id ∧ id < v1.1.places.length := by
    refine safecc.Compiler.RegStart.forIn_inv gs (fun s : Mem × List (Ident × Pointer) × List (Ident × AllocId) =>
      ∀ x p, s.2.1.lookup x = some p → ∃ id, p.prov = .alloc id ∧ id < s.1.places.length) (fun g s r hs hf => ?_) _ _
      (fun x p h => by cases h) hv1
    split at hf
    · split at hf
      · rename_i m' id hal
        cases hf
        obtain ⟨hid, a, hm', -⟩ := safecc.Safe.alloc_last hal
        have hl : m'.places.length = s.1.places.length + 1 := by simp [Mem.places, hm']
        intro x p h
        have h : List.lookup x ((g.name, _) :: s.2.1) = some p := h
        simp only [List.lookup] at h
        split at h
        · cases h
          exact ⟨id, rfl, show id < m'.places.length by rw [hl, hid]; simp [Mem.places]⟩
        · obtain ⟨id', h3, h4⟩ := hs x p h
          exact ⟨id', h3, show id' < m'.places.length by rw [hl]; exact Nat.lt_succ_of_lt h4⟩
      · cases hf
    · cases hf
  -- what follows keeps the allocations
  have g2 : Keeps v1.1 v2.1 := by
    refine safecc.Compiler.RegStart.forIn_inv fs (fun s => Keeps v1.1 s.1) ?_ _ _
      (show Keeps v1.1 v1.1 from List.prefix_refl _) hv2
    intro f s r hs hf
    split at hf
    · rename_i m' id hal
      cases hf
      exact List.IsPrefix.trans hs (Mem.alloc_extends hal).places
    · cases hf
  have g3 : Keeps v1.1 v3 := by
    refine safecc.Compiler.RegStart.forIn_inv gs (fun s => Keeps v1.1 s) ?_ _ _ g2 hv3
    intro g s r hs hf
    split at hf
    · split at hf
      · cases hf
      · rename_i m' hin
        cases hf
        refine safecc.Compiler.RegStart.forIn_inv g.init (fun s => Keeps v1.1 s) ?_ _ _ hs hin
        intro item s1 r1 hs1 hf1
        split at hf1
        · rename_i m2 hm2
          cases hf1
          split at hm2
          · exact List.IsPrefix.trans hs1 (Mem.storeBytes_extends hm2).places
          · split at hm2
            · exact List.IsPrefix.trans hs1 (Mem.storeBytes_extends hm2).places
            · cases hm2
        · cases hf1
    · cases hf
  have g4 : Keeps v1.1 v4 := by
    refine safecc.Compiler.RegStart.forIn_inv gs (fun s => Keeps v1.1 s) ?_ _ _ g3 hv4
    intro g s r hs hf
    split at hf
    · split at hf
      · cases hf
        exact List.IsPrefix.trans hs (by
          rw [← safecc.Compiler.SelStart.places_readOnly s ‹_›]; exact List.prefix_refl _)
      · cases hf; exact hs
    · cases hf; exact hs
  refine ⟨?_, fun x p hx => ?_⟩
  · intro x t p h1 h2 z al h3
    rw [List.append_nil, List.map_reverse] at g1
    obtain ⟨id, h4, h5⟩ := g1 x t p h1 h2 z al h3
    obtain ⟨r, e⟩ := g4
    refine ⟨id, h4, ?_⟩
    rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h5).1]; exact h5
  · -- each has an allocation
    obtain ⟨id, h1, h2⟩ := g0 x p hx
    exact ⟨id, h1, Nat.lt_of_lt_of_le h2 g4.length_le⟩

theorem startup_objs {dm : DataModel} {xlen : Nat} {cs : List CompositeDef} {gs : List GlobalVar}
    {fs : List Ident} {pf : Platform} {r : Startup}
    (hz : ∀ t s a, sizeAlign dm r.tenv t = some (s, a) → 0 < s) (h : startup dm xlen cs gs fs pf = .ok r) :
    ∀ x t p, List.lookup x (gs.map fun g => (g.name, g.ty)).reverse = some t → r.globals.lookup x = some p →
      ∀ z al, sizeAlign dm r.tenv t = some (z, al) → ∃ id, p.prov = .alloc id ∧ r.mem.places[id]? = some (p.addr, z) :=
  (startup_objs' hz h).1

theorem startup_layouts {dm : DataModel} {xlen : Nat} {cs : List CompositeDef} {gs : List GlobalVar}
    {fs : List Ident} {pf : Platform} {r : Startup} (h : startup dm xlen cs gs fs pf = .ok r) :
    cs.foldlM (init := []) (TypeEnv.define dm) = some r.tenv := by
  unfold startup at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i E hE
  have h1 := safecc.Compiler.SelStart.foldlM_tenv _ (fun e d e' h => by split at h <;> cases h; assumption) cs [] E hE
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  exact h1

theorem startup_paged {dm : DataModel} {xlen : Nat} {cs : List CompositeDef} {gs : List GlobalVar}
    {fs : List Ident} {pf : Platform} {r : Startup} (h : startup dm xlen cs gs fs pf = .ok r) : r.mem.Paged :=
  safecc.Compiler.StackProof.startup_inv Mem.Paged (fun _ => fun _ hq => by simp [Mem.empty, Mem.places] at hq)
    (fun hm hal => (Mem.alloc_extends hal).paged hm) (fun hm hst => (Mem.storeBytes_extends hst).paged hm)
    (fun id hm q hq => hm q (by rw [safecc.Compiler.SelStart.places_readOnly] at hq; exact hq)) h

/-- Two objects of static storage duration with different names are two
allocations (§6.2.4p3). -/
theorem startup_sep {dm : DataModel} {xlen : Nat} {cs : List CompositeDef} {gs : List GlobalVar}
    {fs : List Ident} {pf : Platform} {r : Startup} (h : startup dm xlen cs gs fs pf = .ok r) :
    ∀ x y p q, x ≠ y → r.globals.lookup x = some p → r.globals.lookup y = some q → p.prov ≠ q.prov := by
  unfold startup at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i E hE
  split at h
  · cases h
  split at h
  · cases h
  rename_i v1 hv1
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  dsimp only
  let P : Mem × List (Ident × Pointer) × List (Ident × AllocId) → Prop := fun s =>
    (∀ x p, s.2.1.lookup x = some p → ∃ id, p.prov = .alloc id ∧ id < s.1.allocs.length) ∧
    ∀ x y p q, x ≠ y → s.2.1.lookup x = some p → s.2.1.lookup y = some q → p.prov ≠ q.prov
  have g1 : P v1 := by
    refine safecc.Compiler.RegStart.forIn_inv gs P (fun g s r hs hf => ?_) _ _
      (show P _ from ⟨fun x p h => (by cases h), fun x y p q _ h => (by cases h)⟩) hv1
    split at hf
    · split at hf
      · rename_i m' id hal
        cases hf
        obtain ⟨hid, a, hm', -⟩ := safecc.Safe.alloc_last hal
        obtain ⟨h1, h2⟩ := hs
        have hl : m'.allocs.length = s.1.allocs.length + 1 := by rw [hm']; simp
        have hold : ∀ x p, s.2.1.lookup x = some p → p.prov ≠ .alloc id := fun x p h e => by
          obtain ⟨id', h3, h4⟩ := h1 x p h
          rw [h3] at e
          cases e
          exact absurd h4 (by rw [hid]; exact Nat.lt_irrefl _)
        refine ⟨fun x p h => ?_, fun x y p q hne hx hy => ?_⟩
        · have h : List.lookup x ((g.name, _) :: s.2.1) = some p := h
          simp only [List.lookup] at h
          split at h
          · cases h
            exact ⟨id, rfl, show id < m'.allocs.length by rw [hl, hid]; exact Nat.lt_succ_self _⟩
          · obtain ⟨id', h3, h4⟩ := h1 x p h
            exact ⟨id', h3, show id' < m'.allocs.length by rw [hl]; exact Nat.lt_succ_of_lt h4⟩
        · have hx : List.lookup x ((g.name, _) :: s.2.1) = some p := hx
          have hy : List.lookup y ((g.name, _) :: s.2.1) = some q := hy
          simp only [List.lookup] at hx hy
          split at hx
          · rename_i hxg
            cases hx
            split at hy
            · rename_i hyg
              exact absurd ((beq_iff_eq.1 hxg).trans (beq_iff_eq.1 hyg).symm) hne
            · exact (hold y q hy).symm
          · split at hy
            · cases hy; exact hold x p hx
            · exact h2 x y p q hne hx hy
      · cases hf
    · cases hf
  exact g1.2

/-- **The two programs start alike** (§5.1.2): with the same memory, and in
contexts that differ in the functions only, which are related. -/
theorem startProgram_checks {t : safecc.Target} (ht : t ∈ safecc.Target.all) {loose : Bool} {p q : Program}
    (h : relChecks loose t.dataModel p q = true) {pf : Platform} {ctx' : Ctx Stmt} {m : Mem} {mp : Pointer}
    (hst : startProgram t p pf = .ok (ctx', m, mp)) :
    ∃ ctx, startProgram t q pf = .ok (ctx, m, mp) ∧ ctx' = withFuncs ctx ctx'.funcs ∧
      Setup loose (globalScope q) ctx ctx'.funcs ∧ Good ctx (globalScope q) (globalScope q) [] m := by
  obtain ⟨hcs, hgs, hmn, hln, T, hT, hTp, hr⟩ := relChecks_ok h
  have hnm := names_rel hln hr
  unfold startProgram initProgram at hst ⊢
  rw [hcs, hgs, hnm, hmn] at hst
  cases hsu : startup t.dataModel t.xlen q.composites q.globals (q.funs.map (·.name)) pf with
  | error e => rw [hsu] at hst; cases hst
  | ok r =>
    rw [hsu] at hst
    simp only [bind, Except.bind, pure, Except.pure] at hst ⊢
    cases hm : r.funPtrs.lookup q.main with
    | none => rw [hm] at hst; cases hst
    | some mp' =>
      rw [hm] at hst
      cases hst
      refine ⟨_, rfl, rfl, ?_, ?_⟩
      · have hE : r.tenv = T := by
          have h1 := startup_layouts hsu
          rw [show q.composites.foldlM (init := []) (TypeEnv.define t.dataModel) = some T from hT] at h1
          exact (Option.some.inj h1).symm
        obtain ⟨hps, hdm⟩ := safecc.Front.Sem.psane_target ht
        refine ⟨hps.sane, ?_, ?_, ?_, ?_⟩
        · show 8192 ≤ 2 ^ (8 * t.dataModel.sizeofPointer)
          rcases hdm with e | e <;> rw [e] <;> decide
        · intro t' s a h1
          exact sizeAlign_posE hps (by rw [show _ = T from hE]; exact hTp) t' h1
        · intro x hx hn
          have h1 := (List.of_mem_zip hx).2
          obtain ⟨f, hf⟩ := zip_right hln (List.mem_reverse.1 h1)
          exact (hr _ hf).2.2.2.1 hn
        · refine lookup_rel (by simp [hln]) fun x hx => ?_
          have hz : p.funs.reverse.zip q.funs.reverse = (p.funs.zip q.funs).reverse := by
            simp only [List.zip, List.reverse_zipWith hln]
          rw [hz, List.mem_reverse] at hx
          rw [show (_ : TypeEnv) = T from hE]
          exact hr x hx
      · have hz : ∀ t' s a, sizeAlign t.dataModel r.tenv t' = some (s, a) → 0 < s := by
          intro t' s a h1
          have h2 := startup_layouts hsu
          rw [show q.composites.foldlM (init := []) (TypeEnv.define t.dataModel) = some T from hT] at h2
          rw [← Option.some.inj h2] at h1
          exact sizeAlign_posE (safecc.Front.Sem.psane_target ht).1 hTp t' h1
        have h1 := startup_objs hz hsu
        refine ⟨fun x t' p h2 h3 => h1 x t' p h2 (by simpa using h3),
          fun x t' p h2 h3 => h1 x t' p h2 (by simpa using h3), startup_paged hsu, ?_, ?_⟩ <;>
        exact ⟨fun x p' h2 => (startup_objs' hz hsu).2 x p' (by simpa using h2),
          fun p' q' h2 h3 => startup_sep hsu placeVar valueVar _ _ (by decide) (by simpa using h2) (by simpa using h3)⟩

/-- **`main` in the program with checks** (§5.1.2.2.3): when `main` returns
`v` with the memory `m'` in the program `q`, and `p` is `q` with checks put
in (`relChecks`), then `main` in `p` returns `v` with the memory `m'`, or
it stops with an error, which is not lack of memory; and with `loose = false`, not with an error of
arithmetic (`Arith`). -/
theorem runMain_checks {t : safecc.Target} (ht : t ∈ safecc.Target.all) {loose : Bool} {p q : Program}
    (h : relChecks loose t.dataModel p q = true) {pf : Platform} {ctx' : Ctx Stmt} {m : Mem} {mp : Pointer}
    (hst : startProgram t p pf = .ok (ctx', m, mp)) {n : Nat} {v : Value} {m' : Mem}
    (hr : runMain t q pf n = .ok (v, m')) :
    (∃ k, runMain t p pf k = .ok (v, m')) ∨
      ∃ k e, runMain t p pf k = .error e ∧ Halts e ∧ (Arith e = true → loose = true) := by
  obtain ⟨ctx, h1, h2, h3, h4⟩ := startProgram_checks ht h hst
  have hr' : callFun ctx n mainType (.ptr mp) [] m = .ok (v, m') := by
    unfold runMain at hr; rw [h1] at hr; exact hr
  have hk : ∀ k, runMain t p pf k = callFun ctx' k mainType (.ptr mp) [] m := by
    intro k; unfold runMain; rw [hst]; rfl
  rcases (simAll h3 n).call h4 v m' hr' with ⟨w, ⟨N, h5⟩, h6⟩ | ⟨e, h5, ⟨N, h6⟩, h7⟩
  · cases h6
    exact .inl ⟨N, by rw [hk, h2]; exact h5 N (Nat.le_refl _)⟩
  · exact .inr ⟨N, e, by rw [hk, h2]; exact h6 N (Nat.le_refl _), h5, h7⟩

/-! ## With objects set to 0 -/

/-- A program with objects set to 0 starts as it does without (§5.1.2). -/
theorem startProgram_put {t : safecc.Target} {T : TypeEnv} {xs : List (Ident × Ident)} {q : Program} {pf : Platform}
    {ctx' : Ctx Stmt} {m : Mem} {mp : Pointer}
    (h : startProgram t (Front.Zero.putProg t.dataModel T xs q) pf = .ok (ctx', m, mp)) :
    ∃ ctx, startProgram t q pf = .ok (ctx, m, mp) ∧
      ctx' = Zero.other ctx (ctx.funcs.map fun f => (f.1, Front.Zero.putFun t.dataModel T xs f.2)) := by
  have hn : (q.funs.map (Front.Zero.putFun t.dataModel T xs)).map (·.name) = q.funs.map (·.name) := by
    simp [Front.Zero.putFun, Function.comp_def]
  unfold startProgram initProgram at h ⊢
  simp only [Front.Zero.putProg, hn] at h
  cases hsu : startup t.dataModel t.xlen q.composites q.globals (q.funs.map (·.name)) pf with
  | error e => rw [hsu] at h; cases h
  | ok r =>
    rw [hsu] at h
    simp only [bind, Except.bind, pure, Except.pure] at h ⊢
    cases hm : r.funPtrs.lookup q.main with
    | none => rw [hm] at h; cases h
    | some mp' =>
      rw [hm] at h
      cases h
      refine ⟨_, rfl, ?_⟩
      dsimp only
      rw [← List.map_reverse, List.zip_map_right]
      rfl

/-- The memory in which a program starts: each object has its bytes and lies in the address space, and
the layouts are those of `layouts`. -/
theorem startProgram_mem {t : safecc.Target} (ht : t ∈ safecc.Target.all) {q : Program} {pf : Platform}
    {ctx : Ctx Stmt} {m : Mem} {mp : Pointer} (h : startProgram t q pf = .ok (ctx, m, mp)) :
    m.WF ∧ (∀ a ∈ m.allocs, a.base + a.size < 2 ^ (8 * ctx.dm.sizeofPointer)) ∧ m.limit ≤ 2 ^ (8 * ctx.dm.sizeofPointer) ∧
      ctx.dm = t.dataModel ∧ layouts t.dataModel q = some ctx.tenv := by
  have hx : t.xlen = 8 * t.dataModel.sizeofPointer := by
    simp only [safecc.Target.all, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> rfl
  unfold startProgram initProgram at h
  cases hsu : startup t.dataModel t.xlen q.composites q.globals (q.funs.map (·.name)) pf with
  | error e => rw [hsu] at h; cases h
  | ok r =>
    rw [hsu] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases hm : r.funPtrs.lookup q.main with
    | none => rw [hm] at h; cases h
    | some mp' =>
      rw [hm] at h
      cases h
      have hsb := safecc.Compiler.SelStart.startup_sb hsu
      rw [hx] at hsb
      refine ⟨(safecc.Compiler.Erase.startup_si hsu).1.wf, fun a ha => ?_, hsb.limit, rfl, startup_layouts hsu⟩
      have h1 := (hsb.bounded (a.base, a.size) (List.mem_map.2 ⟨a, ha, rfl⟩)).2
      exact Nat.lt_of_lt_of_le h1 hsb.limit

/-- What `relProgram` finds: checks put in, or checks put in after some objects were set to 0. -/
theorem relProgram_cases {loose : Bool} {dm : DataModel} {p q : Program} (h : relProgram loose dm p q = true) :
    relChecks loose dm p q = true ∨
      ∃ T xs, layouts dm q = some T ∧ relChecks loose dm p (Front.Zero.putProg dm T xs q) = true := by
  unfold relProgram at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact .inl h
  · split at h
    · rename_i T hT; exact .inr ⟨T, _, hT, h⟩
    · cases h

/-- **The two programs start alike** (§5.1.2): with the same memory, and in
contexts that differ in the functions only. -/
theorem startProgram_rel {t : safecc.Target} (ht : t ∈ safecc.Target.all) {loose : Bool} {p q : Program}
    (h : relProgram loose t.dataModel p q = true) {pf : Platform} {ctx' : Ctx Stmt} {m : Mem} {mp : Pointer}
    (hst : startProgram t p pf = .ok (ctx', m, mp)) :
    ∃ ctx, startProgram t q pf = .ok (ctx, m, mp) ∧ ctx' = withFuncs ctx ctx'.funcs := by
  rcases relProgram_cases h with h | ⟨T, xs, -, h⟩
  · obtain ⟨ctx, h1, h2, -⟩ := startProgram_checks ht h hst
    exact ⟨ctx, h1, h2⟩
  · obtain ⟨ctx, h1, h2, -⟩ := startProgram_checks ht h hst
    obtain ⟨ctx1, h3, h4⟩ := startProgram_put h1
    exact ⟨ctx1, h3, by rw [h2, h4]⟩

/-- **`main` in the program with checks** (§5.1.2.2.3): when `main` returns the integer
`x` with the memory `m'` in the program `q`, and `p` is `q` with checks put
in and objects set to 0 (`relProgram`), then `main` in `p` returns `x` with a memory that has the events of `m'`, or
it stops with an error, which is not lack of memory; and with `loose = false`, not with an error of
arithmetic (`Arith`). -/
theorem runMain_rel {t : safecc.Target} (ht : t ∈ safecc.Target.all) {loose : Bool} {p q : Program}
    (h : relProgram loose t.dataModel p q = true) {pf : Platform} {ctx' : Ctx Stmt} {m : Mem} {mp : Pointer}
    (hst : startProgram t p pf = .ok (ctx', m, mp)) {n : Nat} {i : IntKind} {x : Int} {m' : Mem}
    (hr : runMain t q pf n = .ok (.int i x, m')) :
    (∃ k m2, runMain t p pf k = .ok (.int i x, m2) ∧ m2.events = m'.events) ∨
      ∃ k e, runMain t p pf k = .error e ∧ Halts e ∧ (Arith e = true → loose = true) := by
  rcases relProgram_cases h with h | ⟨T, xs, hT, h⟩
  · rcases runMain_checks ht h hst hr with ⟨k, h1⟩ | h1
    · exact .inl ⟨k, m', h1, rfl⟩
    · exact .inr h1
  · obtain ⟨ctx0, h1, -⟩ := startProgram_checks ht h hst
    obtain ⟨ctx, h2, h3⟩ := startProgram_put h1
    obtain ⟨h4, h5, h6, h7, h8⟩ := startProgram_mem ht h2
    have hr' : callFun ctx n mainType (.ptr mp) [] m = .ok (.int i x, m') := by
      unfold runMain at hr; rw [h2] at hr; exact hr
    obtain ⟨k, r', m2, h9, h10, h11⟩ := Zero.callFun_zero (xs := xs) h4 h5 h6 hr'
    cases h11
    have h12 : runMain t (Front.Zero.putProg t.dataModel T xs q) pf k = .ok (.int i x, m2) := by
      unfold runMain
      rw [h1, h3]
      rw [hT] at h8
      rw [h7, ← Option.some.inj h8] at h9
      exact h9
    rcases runMain_checks ht h hst h12 with ⟨k, h1⟩ | h1
    · exact .inl ⟨k, m2, h1, h10⟩
    · exact .inr h1

end safecc.Front.Guard
