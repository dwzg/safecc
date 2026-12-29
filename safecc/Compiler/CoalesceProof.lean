-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Coalesce
import safecc.Compiler.SimplifyProof

/-!
# Pass 4c: the simulation proof

A forward simulation of the selection machine by itself, from a program to
the one whose operations write their results where they go
(`safecc.Compiler.Coalesce`). Every step of the source is matched by exactly
one step of the target, with the same memory.

In matching states the temporaries live at the node have the same value in
both programs (`Agree`), except at the node of a copy `x := t` that is left
out: there the target has in `x` what the source has in `t`.
-/

namespace safecc.Compiler.CoalesceProof

open safecc.C (CType Value Pointer Env Ctx Mem Fun mainType startProgram Platform)
open safecc.C.Interp
open Flat (Temp)
open Sel (Val Regs Op Instr Graph)
open Allocate (TSet)
open Coalesce
open Kit (mapFun mapCtx bind_ok bind_ok_of pure_ok)
open SelCorrect (stuck_ok)

/-! ## Operations -/

theorem into_dest {o : Op} {t : Temp} (h : o.dest = some t) (x : Temp) : (into x o).dest = some x := by
  cases o <;> first | rfl | cases h

theorem into_eval {ctx : Ctx Graph} (o : Op) (x : Temp) (env : Env) (r : Regs) :
    (into x o).eval ctx env r = o.eval ctx env r := by
  cases o <;> rfl

theorem into_call (o : Op) (x : Temp) : SelSim.Op.isCall (into x o) = SelSim.Op.isCall o := by
  cases o <;> rfl

/-! ## Bodies -/

/-- What the check says of an instruction `i` at node `n` and the one `i'` of
the target there. `ρ` says which nodes are copies left out, `L` which
temporaries are live. -/
inductive Node (ρ : Nat → Option (Temp × Temp)) (L : Nat → Temp → Prop) (n : Nat) (i : Instr) : Instr → Prop
  /-- The instruction stays. -/
  | same (hn : ρ n = none) (hs : ∀ s ∈ Allocate.Instr.succs i, ρ s = none)
      (hu : ∀ u ∈ Allocate.Instr.uses i, L n u)
      (hl : ∀ s ∈ Allocate.Instr.succs i, ∀ u, L s u → Allocate.Instr.dest i ≠ some u → L n u) : Node ρ L n i i
  /-- An operation writes `x` in place of `t`. -/
  | into {o : Op} {s : Nat} {t x : Temp} (hi : i = .op o s) (hn : ρ n = none) (hs : ρ s = some (t, x))
      (hd : o.dest = some t) (hx : ¬ L s x) (hu : ∀ u ∈ Allocate.Op.uses o, L n u)
      (hl : ∀ u, L s u → u ≠ t → L n u) : Node ρ L n i (.op (into x o) s)
  /-- A copy is left out. -/
  | copy {t x : Temp} {s : Nat} (hi : i = .op (.mv x t) s) (hn : ρ n = some (t, x)) (hs : ρ s = none)
      (ht : ¬ L s t) (hl : ∀ u, L s u → u ≠ x → L n u) : Node ρ L n i (.jump 0 s)
  /-- A jump to a copy left out. -/
  | pass {c : Temp × Temp} {k s : Nat} (hi : i = .jump k s) (hn : ρ n = some c) (hs : ρ s = some c)
      (hl : ∀ u, L s u → L n u) : Node ρ L n i i

/-- A body and its translation. -/
structure Rel (g g' : Graph) (ρ : Nat → Option (Temp × Temp)) (L : Nat → Temp → Prop) : Prop where
  entry : g'.entry = g.entry
  start : ρ g.entry = none
  node : ∀ n i, g.code[n]? = some i → ∃ i', g'.code[n]? = some i' ∧ Node ρ L n i i'

theorem copyOk_live {code : Array Instr} {live : Array TSet} {n : Nat} {t x : Temp}
    (h : copyOk code live n t x = true) : TSet.mem (live.getD n 0) x = false := by
  unfold copyOk at h
  split at h
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.2
  · simpa using h
  · cases h

theorem copyOk_copy {code : Array Instr} {live : Array TSet} {n : Nat} {t x : Temp} {i : Instr}
    (hi : code[n]? = some i) (hj : ∀ k s, i ≠ .jump k s)
    (h : copyOk code live n t x = true) : ∃ s, i = .op (.mv x t) s ∧ TSet.mem (live.getD s 0) t = false := by
  unfold copyOk at h
  split at h
  · rename_i x' t' s hc
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, -⟩, h1⟩, h2⟩ := h
    rw [hi] at hc
    cases hc
    exact ⟨s, rfl, h2⟩
  · rename_i hc
    rw [hi] at hc
    cases hc
    exact (hj _ _ rfl).elim
  · cases h

/-- What the check of the pass gives. -/
theorem rel_trBody (g : Graph) : ∃ ρ L, Rel g (trBody g) ρ L := by
  unfold trBody
  dsimp only
  generalize Allocate.liveness g = live
  generalize choose g live (Allocate.preds g.code) = C
  split
  · rename_i hc
    simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, Option.isNone_iff_eq_none] at hc
    obtain ⟨⟨hlive, hstart⟩, hc⟩ := hc
    refine ⟨at_ C, fun n t => TSet.mem (live.getD n 0) t = true, rfl, hstart, fun n i hi => ?_⟩
    refine ⟨trInstr C n i, by simp [Array.getElem?_mapIdx, hi], ?_⟩
    have hlt := (Array.getElem?_eq_some_iff.1 hi).1
    have hcn := hc n hlt
    simp only [hi] at hcn
    -- the liveness inequalities
    have hsub : TSet.subset (Allocate.transfer live i) (live.getD n 0) = true := by
      simp only [Allocate.liveOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hlive
      have := hlive.2 n hlt
      rwa [getElem!_pos g.code n hlt, (Array.getElem?_eq_some_iff.1 hi).2] at this
    have hu : ∀ u ∈ Allocate.Instr.uses i, TSet.mem (live.getD n 0) u = true := fun u hu =>
      TSet.subset_mem hsub (by
        simp only [Allocate.transfer, TSet.mem_or, TSet.mem_ofList, Bool.or_eq_true]
        exact .inl (List.contains_iff_mem.2 hu))
    have hl : ∀ s ∈ Allocate.Instr.succs i, ∀ u, TSet.mem (live.getD s 0) u = true →
        Allocate.Instr.dest i ≠ some u → TSet.mem (live.getD n 0) u = true := fun s hs u h hne =>
      TSet.subset_mem hsub (by
        simp only [Allocate.transfer, TSet.mem_or, Bool.or_eq_true]
        exact .inr (TSet.mem_eraseOpt_of _ _ _ (Allocate.mem_liveOut hs h) hne))
    cases hn : at_ C n with
    | some c =>
      by_cases hj : ∃ k s, i = .jump k s
      · obtain ⟨k, s, rfl⟩ := hj
        simp only [hn, Bool.and_eq_true, beq_iff_eq] at hcn
        exact .pass rfl hn hcn.1 fun u h => hl s (List.mem_singleton_self s) u h nofun
      · have hj : ∀ k s, i ≠ .jump k s := fun k s e => hj ⟨k, s, e⟩
        have hcn : copyOk g.code live n c.1 c.2 = true ∧ ∀ s ∈ Allocate.Instr.succs i, at_ C s = none := by
          cases i with
          | jump k s => exact (hj k s rfl).elim
          | _ => simpa only [hn, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] using hcn
        obtain ⟨s, rfl, ht⟩ := copyOk_copy hi hj hcn.1
        have hs := hcn.2 s (List.mem_singleton_self s)
        simp only [trInstr, hn, Option.isSome_some, ↓reduceIte]
        exact .copy rfl hn hs (fun h => Bool.noConfusion (ht.symm.trans h)) fun u h hne =>
          hl s (List.mem_singleton_self s) u h fun e => hne (Option.some.inj e).symm
    | none =>
      simp only [hn, List.all_eq_true] at hcn
      by_cases hall : ∀ s ∈ Allocate.Instr.succs i, at_ C s = none
      · have : trInstr C n i = i := by
          cases i with
          | op o s =>
            simp only [trInstr, hn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hall s (List.mem_singleton_self s)]
          | _ => rfl
        rw [this]
        exact .same hn hall hu hl
      · obtain ⟨s, hall⟩ := Classical.not_forall.1 hall
        obtain ⟨hs, hne⟩ := Classical.not_imp.1 hall
        have h1 := hcn s hs
        cases hp : at_ C s with
        | none => exact (hne hp).elim
        | some p =>
        obtain ⟨t, x⟩ := p
        rw [hp] at h1
        simp only [Bool.and_eq_true] at h1
        cases i with
        | op o s' =>
          cases List.mem_singleton.1 hs
          have hd : o.dest = some t := by simpa [writes] using h1.1
          have hx := copyOk_live h1.2
          simp only [trInstr, hn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hp]
          exact .into rfl hn hp hd (fun h => Bool.noConfusion (hx.symm.trans h)) hu fun u h hne =>
            hl s hs u h (by simp only [Allocate.Instr.dest, hd]; exact fun e => hne (Option.some.inj e).symm)
        | _ => exact absurd h1.1 (by simp [writes])
  · exact ⟨fun _ => none, fun _ _ => True, rfl, rfl, fun n i hi =>
      ⟨i, hi, .same rfl (fun _ _ => rfl) (fun _ _ => trivial) fun _ _ _ _ _ => trivial⟩⟩

/-! ## Matching states -/

/-- The context of the translated program. -/
abbrev tctx (ctx : Ctx Graph) : Ctx Graph := mapCtx trBody ctx

/-- The activation of the translated function, with registers `r`. -/
def tact (a : Sel.Activation) (r : Regs) : Sel.Activation :=
  { a with fd := mapFun trBody a.fd, regs := r }

@[simp] theorem tact_regs (a : Sel.Activation) (r : Regs) : (tact a r).regs = r := rfl

/-- How the registers agree at a node with the pair `c` and the live
temporaries `L`. -/
def Agree (c : Option (Temp × Temp)) (L : Temp → Prop) (r r' : Regs) : Prop :=
  match c with
  | none => ∀ u, L u → r u = r' u
  | some (t, x) => r t = r' x ∧ ∀ u, L u → u ≠ t → r u = r' u

/-- Matching call stacks: a waiting frame matches with every result. -/
inductive RS : Sel.Stack → Sel.Stack → Prop
  | nil : RS [] []
  | cons {f : Sel.Frame} {d' : Temp} {r' : Regs} {stk stk' : Sel.Stack} {ρ : Nat → Option (Temp × Temp)}
      {L : Nat → Temp → Prop} (rel : Rel f.act.fd.body (trBody f.act.fd.body) ρ L)
      (agree : ∀ v, Agree (ρ f.act.pc) (L f.act.pc) (f.act.regs.set f.d v) (r'.set d' v))
      (tail : RS stk stk') : RS (f :: stk) (⟨d', tact f.act r'⟩ :: stk')

/-- Matching machine states. -/
inductive MS : Sel.State → Sel.State → Prop
  | run {a : Sel.Activation} {r' : Regs} {stk stk' : Sel.Stack} {ρ : Nat → Option (Temp × Temp)}
      {L : Nat → Temp → Prop} (rel : Rel a.fd.body (trBody a.fd.body) ρ L)
      (agree : Agree (ρ a.pc) (L a.pc) a.regs r') (hst : RS stk stk') :
      MS (.run a stk) (.run (tact a r') stk')
  | call {fty : CType} {fv : Val} {vs : List Val} {stk stk' : Sel.Stack} (hst : RS stk stk') :
      MS (.call fty fv vs stk) (.call fty fv vs stk')
  | ret {v : Val} {stk stk' : Sel.Stack} (hst : RS stk stk') : MS (.ret v stk) (.ret v stk')

/-- Writing the same value to the same temporary. -/
theorem agree_set {L L' : Temp → Prop} {r r' : Regs} {d : Temp} (h : ∀ u, L u → r u = r' u)
    (hl : ∀ u, L' u → d ≠ u → L u) (v : Val) : Agree none L' (r.set d v) (r'.set d v) := by
  intro u hu
  show (if u = d then v else r u) = (if u = d then v else r' u)
  split
  · rfl
  · rename_i hne; exact h u (hl u hu fun e => hne e.symm)

/-- Writing it to `t` here and to `x` there. -/
theorem agree_into {L L' : Temp → Prop} {r r' : Regs} {t x : Temp} (h : ∀ u, L u → r u = r' u)
    (hx : ¬ L' x) (hl : ∀ u, L' u → u ≠ t → L u) (v : Val) :
    Agree (some (t, x)) L' (r.set t v) (r'.set x v) := by
  refine ⟨by simp [Regs.set], fun u hu hne => ?_⟩
  show (if u = t then v else r u) = (if u = x then v else r' u)
  have hne' : u ≠ x := fun e => hx (e ▸ hu)
  rw [ite_eq_right hne, ite_eq_right hne']
  exact h u (hl u hu hne)

/-! ## Steps -/

section Steps

variable (ctx : Ctx Graph)

theorem eval_tctx (o : Op) (env : Env) (r : Regs) : o.eval (tctx ctx) env r = o.eval ctx env r := by
  cases o <;> rfl

theorem callee_congr {r r' : Regs} {f : Flat.Callee} (h : ∀ t ∈ f.temps, r' t = r t) :
    Sel.callee (tctx ctx) r' f = Sel.callee ctx r f := by
  have := Sel.callee_map (ctx := ctx) (ctx' := tctx ctx) rfl rfl (φ := id) (f := f) h
  cases f <;> exact this

/-- An operation that is not a call, from a node that is no copy left out. -/
theorem op_target {a : Sel.Activation} {r' : Regs} {stk' : Sel.Stack} {o o' : Op} {s : Nat} {m m' : Mem}
    {v : Option Val} (hc : (tact a r').fd.body.code[(tact a r').pc]? = some (.op o' s))
    (hnc : SelSim.Op.isCall o' = false) (he : o'.eval ctx a.env r' = o.eval ctx a.env a.regs)
    (h : o.eval ctx a.env a.regs m = .ok (v, m')) :
    Sel.step (tctx ctx) (.run (tact a r') stk') m =
      .ok (.run (tact { a with pc := s, regs := Sel.setDest a.regs o.dest v } (Sel.setDest r' o'.dest v)) stk', m') := by
  rw [SelSim.step_op (tctx ctx) hc hnc, eval_tctx]
  show (o'.eval ctx a.env r' m).bind _ = _
  rw [he, h]
  rfl

theorem step_run {a : Sel.Activation} {r' : Regs} {stk stk' : Sel.Stack}
    {ρ : Nat → Option (Temp × Temp)} {L : Nat → Temp → Prop} (rel : Rel a.fd.body (trBody a.fd.body) ρ L)
    (agree : Agree (ρ a.pc) (L a.pc) a.regs r') (hst : RS stk stk')
    {m m' : Mem} {s' : Sel.State} (hs : Sel.step ctx (.run a stk) m = .ok (s', m')) :
    ∃ t', Sel.step (tctx ctx) (.run (tact a r') stk') m = .ok (t', m') ∧ MS s' t' := by
  cases hi : a.fd.body.code[a.pc]? with
  | none => simp only [Sel.step, hi] at hs; exact (stuck_ok hs).elim
  | some i =>
  obtain ⟨i', hi', hn⟩ := rel.node a.pc i hi
  have hc : (tact a r').fd.body.code[(tact a r').pc]? = some i' := hi'
  cases hn with
  | @copy t x s e hn hs0 ht hl =>
    -- a copy that is left out
    subst e
    rw [SelSim.step_op ctx hi rfl] at hs
    cases hs
    rw [hn] at agree
    refine ⟨.run (tact { a with pc := s, regs := a.regs.set x (a.regs t) } r') stk', ?_, .run rel ?_ hst⟩
    · simp only [Sel.step, hc, Cfg.closeScopes]; rfl
    · show Agree (ρ s) (L s) _ _
      rw [hs0]
      intro u hu
      show (if u = x then a.regs t else a.regs u) = r' u
      split
      · rename_i e; rw [e]; exact agree.1
      · rename_i hne; exact agree.2 u (hl u hu hne) fun e => ht (e ▸ hu)
  | @pass c k s e hn hs0 hl =>
    subst e
    simp only [Sel.step, hi] at hs
    obtain ⟨r, m1, h1, h⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨.run (tact { a with pc := s, env := r.1, scopes := r.2 } r') stk', ?_, .run rel ?_ hst⟩
    · simp only [Sel.step, hc]
      exact bind_ok_of h1 rfl
    · show Agree (ρ s) (L s) _ _
      rw [hn] at agree
      rw [hs0]
      exact ⟨agree.1, fun u h => agree.2 u (hl u h)⟩
  | @into o s t x e hn hρ hd hx hu hl =>
    subst e
    rw [hn] at agree
    have hu' : ∀ u ∈ Allocate.Op.uses o, a.regs u = r' u := fun u h => agree u (hu u h)
    by_cases hcall : ∃ d fty f args, o = .call d fty f args
    · obtain ⟨d, fty, f, args, rfl⟩ := hcall
      cases hd
      simp only [Sel.step, hi] at hs
      obtain ⟨fv, m1, h1, hs⟩ := bind_ok hs
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      have hf : Sel.callee (tctx ctx) r' f = Sel.callee ctx a.regs f :=
        callee_congr ctx fun t ht => (hu' _ (List.mem_append_left _ ht)).symm
      have hargs : args.map r' = args.map a.regs :=
        List.map_congr_left fun u h => (hu' _ (List.mem_append_right _ h)).symm
      refine ⟨_, ?_, .call (.cons (f := ⟨t, { a with pc := s }⟩) (r' := r') (d' := x) rel ?_ hst)⟩
      · simp only [Sel.step, hc, into, tact_regs, hf, hargs]
        exact bind_ok_of h1 rfl
      · intro v
        show Agree (ρ s) (L s) _ _
        rw [hρ]; exact agree_into agree hx hl v
    · have hnc : SelSim.Op.isCall o = false := by
        cases o with
        | call d fty f args => exact (hcall ⟨d, fty, f, args, rfl⟩).elim
        | _ => rfl
      rw [SelSim.step_op ctx hi hnc] at hs
      cases he : o.eval ctx a.env a.regs m with
      | error e => rw [he] at hs; cases hs
      | ok p =>
      rw [he] at hs
      cases hs
      refine ⟨_, op_target ctx hc (by rw [into_call]; exact hnc)
        (by rw [into_eval, SimplifyProof.eval_congr hu']) he, .run rel ?_ hst⟩
      show Agree (ρ s) (L s) _ _
      rw [hρ, hd, into_dest hd]
      cases hv : p.1 with
      | none => have := AllocProof.eval_some he hd; rw [hv] at this; cases this
      | some w => exact agree_into agree hx hl w
  | same hn hsucc hu hl =>
    rw [hn] at agree
    have hu' : ∀ u ∈ Allocate.Instr.uses i, a.regs u = r' u := fun u h => agree u (hu u h)
    have hL : ∀ s ∈ Allocate.Instr.succs i, Allocate.Instr.dest i = none → Agree (ρ s) (L s) a.regs r' := by
      intro s hs hd
      rw [hsucc s hs]
      exact fun u h => agree u (hl s hs u h (by rw [hd]; nofun))
    cases i with
    | jump k s =>
      simp only [Sel.step, hi] at hs
      obtain ⟨r, m1, h1, h⟩ := bind_ok hs
      obtain ⟨rfl, rfl⟩ := pure_ok h
      refine ⟨.run (tact { a with pc := s, env := r.1, scopes := r.2 } r') stk', ?_,
        .run rel (hL s (by simp [Allocate.Instr.succs]) rfl) hst⟩
      simp only [Sel.step, hc]
      exact bind_ok_of h1 rfl
    | cond t s1 s2 =>
      simp only [Sel.step, hi] at hs
      have ht : r' t = a.regs t := (hu' t (List.mem_singleton_self t)).symm
      split at hs
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := pure_ok hs
        have hm : (if (a.regs t).bits (Sel.xlen ctx) != 0 then s1 else s2) ∈
            Allocate.Instr.succs (.cond t s1 s2) := by split <;> simp [Allocate.Instr.succs]
        refine ⟨.run (tact { a with pc := if (a.regs t).bits (Sel.xlen ctx) != 0 then s1 else s2 }
          r') stk', ?_, .run rel (hL _ hm rfl) hst⟩
        simp only [Sel.step, hc, tact_regs, ht, hw, ↓reduceIte]
        rfl
      · exact (stuck_ok hs).elim
    | jumpTable t cases dflt =>
      simp only [Sel.step, hi] at hs
      have ht : r' t = a.regs t := (hu' t (List.mem_singleton_self t)).symm
      split at hs
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := pure_ok hs
        have hm : (cases.lookup ((a.regs t).bits (Sel.xlen ctx))).getD dflt ∈
            Allocate.Instr.succs (.jumpTable t cases dflt) := AllocProof.lookup_getD_mem
        refine ⟨.run (tact { a with pc := (cases.lookup ((a.regs t).bits (Sel.xlen ctx))).getD dflt }
          r') stk', ?_, .run rel (hL _ hm rfl) hst⟩
        simp only [Sel.step, hc, tact_regs, ht, hw, ↓reduceIte]
        rfl
      · exact (stuck_ok hs).elim
    | enter decls s =>
      simp only [Sel.step, hi] at hs
      obtain ⟨r, m1, h1, h⟩ := bind_ok hs
      obtain ⟨rfl, rfl⟩ := pure_ok h
      refine ⟨.run (tact { a with pc := s, env := r.1, scopes := (r.2, a.env) :: a.scopes } r') stk', ?_,
        .run rel (hL s (by simp [Allocate.Instr.succs]) rfl) hst⟩
      simp only [Sel.step, hc]
      exact bind_ok_of h1 rfl
    | uninit x ty s =>
      simp only [Sel.step, hi] at hs
      obtain ⟨r, m1, h1, h⟩ := bind_ok hs
      obtain ⟨rfl, rfl⟩ := pure_ok h
      refine ⟨.run (tact { a with pc := s } r') stk', ?_,
        .run rel (hL s (by simp [Allocate.Instr.succs]) rfl) hst⟩
      simp only [Sel.step, hc]
      exact bind_ok_of h1 rfl
    | unreachable => simp only [Sel.step, hi] at hs; exact (stuck_ok hs).elim
    | exit t =>
      have ht : r' t = a.regs t := (hu' t (List.mem_singleton_self t)).symm
      cases hw : a.regs t with
      | int n =>
        simp only [Sel.step, hi, hw] at hs
        obtain ⟨rfl, rfl⟩ := pure_ok hs
        refine ⟨.ret (.int n) [], ?_, .ret .nil⟩
        simp only [Sel.step, hc, tact_regs, ht, hw]
        rfl
      | _ => simp only [Sel.step, hi, hw] at hs; exact (stuck_ok hs).elim
    | ret t =>
      simp only [Sel.step, hi] at hs
      obtain ⟨r, m1, h1, h⟩ := bind_ok hs
      obtain ⟨v, m2, h2, h⟩ := bind_ok h
      obtain ⟨rfl, rfl⟩ := pure_ok h
      refine ⟨.ret (Sel.ofValue (Sel.xlen ctx) v) stk', ?_, .ret hst⟩
      have hv : (t.map fun t => Sel.toValue ctx.dm a.fd.ret (r' t)) =
          t.map fun t => Sel.toValue ctx.dm a.fd.ret (a.regs t) := by
        cases t with
        | none => rfl
        | some t => simp [hu' t (List.mem_singleton_self t)]
      simp only [Sel.step, hc]
      refine bind_ok_of h1 (bind_ok_of ?_ rfl)
      show leaveFun (tctx ctx) (mapFun trBody a.fd) a.params
        (.ret (t.map fun t => Sel.toValue ctx.dm a.fd.ret (r' t))) m1 = _
      rw [hv, Kit.leaveFun_map]
      exact h2
    | op o s =>
      have hs0 := hsucc s (List.mem_singleton_self s)
      have hl' := hl s (List.mem_singleton_self s)
      by_cases hcall : ∃ d fty f args, o = .call d fty f args
      · obtain ⟨d, fty, f, args, rfl⟩ := hcall
        simp only [Sel.step, hi] at hs
        obtain ⟨fv, m1, h1, hs⟩ := bind_ok hs
        obtain ⟨rfl, rfl⟩ := pure_ok hs
        have hf : Sel.callee (tctx ctx) r' f = Sel.callee ctx a.regs f :=
          callee_congr ctx fun t ht => (hu' _ (List.mem_append_left _ ht)).symm
        have hargs : args.map r' = args.map a.regs :=
          List.map_congr_left fun u h => (hu' _ (List.mem_append_right _ h)).symm
        refine ⟨_, ?_, .call (.cons (f := ⟨d, { a with pc := s }⟩) (r' := r') (d' := d) rel ?_ hst)⟩
        · simp only [Sel.step, hc, tact_regs, hf, hargs]
          exact bind_ok_of h1 rfl
        · intro v
          show Agree (ρ s) (L s) _ _
          rw [hs0]
          exact agree_set agree (fun u h hne => hl' u h fun e => hne (Option.some.inj e)) v
      · have hnc : SelSim.Op.isCall o = false := by
          cases o with
          | call d fty f args => exact (hcall ⟨d, fty, f, args, rfl⟩).elim
          | _ => rfl
        rw [SelSim.step_op ctx hi hnc] at hs
        cases he : o.eval ctx a.env a.regs m with
        | error e => rw [he] at hs; cases hs
        | ok p =>
        rw [he] at hs
        cases hs
        refine ⟨_, op_target ctx hc hnc (SimplifyProof.eval_congr hu') he, .run rel ?_ hst⟩
        show Agree (ρ s) (L s) _ _
        rw [hs0]
        cases hd : o.dest with
        | none => exact fun u h => agree u (hl' u h (by simp only [Allocate.Instr.dest, hd]; nofun))
        | some d =>
          cases hv : p.1 with
          | none => have := AllocProof.eval_some he hd; rw [hv] at this; cases this
          | some w =>
            exact agree_set agree (fun u h hne => hl' u h (by
              simp only [Allocate.Instr.dest, hd]; exact fun e => hne (Option.some.inj e))) w

theorem step_call {fty : CType} {fv : Val} {vs : List Val} {stk stk' : Sel.Stack} (hst : RS stk stk')
    {m m' : Mem} {s' : Sel.State} (hs : Sel.step ctx (.call fty fv vs stk) m = .ok (s', m')) :
    ∃ t', Sel.step (tctx ctx) (.call fty fv vs stk') m = .ok (t', m') ∧ MS s' t' := by
  simp only [Sel.step] at hs
  obtain ⟨p, m1, h1, h⟩ := bind_ok hs
  obtain ⟨fd, m2, h2, h⟩ := bind_ok h
  obtain ⟨br, m3, h3, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  let a0 : Sel.Activation :=
    { fd := fd, params := br.2, pc := fd.body.entry, env := br.1, scopes := [], regs := Sel.Regs.init }
  obtain ⟨ρ, L, rel⟩ := rel_trBody fd.body
  refine ⟨.run (tact a0 Sel.Regs.init) stk', ?_,
    .run (a := a0) rel (by rw [show ρ a0.pc = none from rel.start]; exact fun _ _ => rfl) hst⟩
  simp only [Sel.step]
  refine bind_ok_of h1 (bind_ok_of (Kit.lookupFun_map _ ctx h2) (bind_ok_of h3 ?_))
  simp only [tact, a0, mapFun, rel.entry]
  rfl

theorem step_ret {v : Val} {stk stk' : Sel.Stack} (hst : RS stk stk') {m m' : Mem}
    {s' : Sel.State} (hs : Sel.step ctx (.ret v stk) m = .ok (s', m')) :
    ∃ t', Sel.step (tctx ctx) (.ret v stk') m = .ok (t', m') ∧ MS s' t' := by
  cases hst with
  | nil => simp only [Sel.step] at hs; exact (stuck_ok hs).elim
  | @cons f d' r' stk stk' ρ L rel agree hst =>
    simp only [Sel.step] at hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact ⟨.run (tact { f.act with regs := f.act.regs.set f.d v } (r'.set d' v)) stk', rfl,
      .run rel (agree v) hst⟩

theorem final_eq {s t : Sel.State} (h : MS s t) (m : Mem) :
    (Sel.lts (tctx ctx)).final (t, m) = (Sel.lts ctx).final (s, m) := by
  cases h with
  | run => rfl
  | call => rfl
  | @ret v _ _ hst => cases hst <;> cases v <;> rfl

/-- The forward simulation of a program by its translation. -/
def sim : FwdSim (Sel.lts ctx) (Sel.lts (tctx ctx)) where
  R := fun a b => MS a.1 b.1 ∧ b.2 = a.2
  measure := fun _ => 0
  final := fun {a b} h _ => by
    obtain ⟨s, m⟩ := a
    obtain ⟨t, m'⟩ := b
    obtain ⟨hm, he⟩ := h
    dsimp only at he
    subst he
    exact final_eq ctx hm _
  events := fun {a b} h => by
    obtain ⟨s, m⟩ := a
    obtain ⟨t, m'⟩ := b
    obtain ⟨-, he⟩ := h
    dsimp only at he
    subst he
    rfl
  step := fun {a b a'} h hf hs => .inl (by
    obtain ⟨s, m⟩ := a
    obtain ⟨t, m0⟩ := b
    obtain ⟨s', m'⟩ := a'
    obtain ⟨hm, he⟩ := h
    dsimp only at he
    subst m0
    have hs' : Sel.step ctx s m = .ok (s', m') := hs
    obtain ⟨t', ht, hm'⟩ : ∃ t', Sel.step (tctx ctx) t m = .ok (t', m') ∧ MS s' t' := by
      cases hm with
      | run rel agree hst => exact step_run ctx rel agree hst hs'
      | call hst => exact step_call ctx hst hs'
      | ret hst => exact step_ret ctx hst hs'
    have hft : (Sel.lts (tctx ctx)).final (t, m) = none := by rw [final_eq ctx hm]; exact hf
    exact ⟨0, (t', m'), (Sel.lts (tctx ctx)).run_succ (s' := (t', m')) hft ht 0, hm', rfl⟩)

end Steps

/-! ## The theorem -/

/-- **Pass 4c is correct.** If a program of the selection language starts
up, so does its translation, with the same memory; and if the program does
not fail, then neither does the translation, which terminates exactly when
the program does, with the same exit status and trace, and otherwise
produces the same trace prefixes. -/
theorem coalesce_correct {t : safecc.Target} {prog : Sel.Program} {pf : Platform}
    {ctx : Ctx Graph} {m : Mem} {p : Pointer} (h : startProgram t prog pf = .ok (ctx, m, p))
    (hsafe : (Sel.lts ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    startProgram t (Coalesce.trProg prog) pf = .ok (tctx ctx, m, p) ∧
    (Sel.lts (tctx ctx)).Safe (.call mainType (.ptr p) [] [], m) ∧
    (∀ v tr, (Sel.lts ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Sel.lts (tctx ctx)).Terminates (.call mainType (.ptr p) [] [], m) v tr) ∧
    ((Sel.lts ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔
      (Sel.lts (tctx ctx)).Diverges (.call mainType (.ptr p) [] [], m)) ∧
    (∀ tr, (Sel.lts ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Sel.lts (tctx ctx)).Observes (.call mainType (.ptr p) [] [], m) tr) := by
  refine ⟨by unfold Coalesce.trProg; rw [Kit.startProgram_map, h]; rfl, ?_⟩
  exact (sim ctx).preserves (Sel.lts_eventsGrow _) ⟨.call .nil, rfl⟩ hsafe

end safecc.Compiler.CoalesceProof
