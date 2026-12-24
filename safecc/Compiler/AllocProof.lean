-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.AllocLive
import safecc.Compiler.SelStart

/-!
# Pass 5: the simulation proof

A forward simulation of the selection machine by the location machine for
programs whose allocation passed `Allocate.check`
(`docs/planning/04-compiler.md`, pass 5). Every step of the selection
machine is matched by exactly one step of the location machine.

The matching relation keeps memory, scopes, environments and program
counters equal; for registers it asks only that every temporary *live* at
the current node hold the same value as its location (`Agree`). A frame
waiting for a call to return asks that every temporary live after the call
except its result be in a location that the call keeps (callee-saved
register or stack slot) and other than the result's, and hold the same
value there; this is what makes the clobber of caller-saved registers on
return (`Loc.step`) harmless.
-/

namespace safecc.Compiler.AllocProof

open safecc.C (CType Value Pointer Env Ctx Act Mem Fun mainType startProgram Platform)
open safecc.C.Interp
open Flat (Temp)
open Sel (Val Regs Op Instr Graph)
open Allocate (TSet liveAt phi trBody check allocate)
open Kit (mapFun mapCtx bind_ok bind_ok_of pure_ok)
open SelCorrect (stuck_ok lookup_mem lookupFun_mem)

/-- The context of the allocated program. -/
abbrev tctx (ctx : Ctx Graph) : Ctx Graph := mapCtx trBody ctx

/-- The activation of the allocated function, with registers `r`. -/
def tact (a : Sel.Activation) (r : Regs) : Sel.Activation :=
  { a with fd := mapFun trBody a.fd, regs := r }

@[simp] theorem tact_regs (a : Sel.Activation) (r : Regs) : (tact a r).regs = r := rfl
@[simp] theorem tact_env (a : Sel.Activation) (r : Regs) : (tact a r).env = a.env := rfl

/-- The temporaries of `live` hold the same values in `r` as their
locations in `r'`. -/
def Agree (live : TSet) (φ : Temp → Loc.Loc) (r r' : Regs) : Prop :=
  ∀ t, TSet.mem live t → r t = r' (φ t)

/-- Matching call stacks. -/
inductive RS : Sel.Stack → Sel.Stack → Prop
  | nil : RS [] []
  | cons {f : Sel.Frame} {r' : Regs} {stk stk' : Sel.Stack}
      (ok : check f.act.fd.body (allocate f.act.fd.body) = true)
      (keep : ∀ t, TSet.mem (liveAt f.act.fd.body f.act.pc) t → t ≠ f.d →
        Loc.callerSaved (phi f.act.fd.body t) = false ∧
        phi f.act.fd.body t ≠ phi f.act.fd.body f.d ∧ f.act.regs t = r' (phi f.act.fd.body t))
      (tail : RS stk stk') :
      RS (f :: stk) (⟨phi f.act.fd.body f.d, tact f.act r'⟩ :: stk')

/-- Matching machine states. -/
inductive MS : Sel.State → Sel.State → Prop
  | run {a : Sel.Activation} {r' : Regs} {stk stk' : Sel.Stack}
      (ok : check a.fd.body (allocate a.fd.body) = true)
      (agree : Agree (liveAt a.fd.body a.pc) (phi a.fd.body) a.regs r') (hst : RS stk stk') :
      MS (.run a stk) (.run (tact a r') stk')
  | call {fty : CType} {fv : Val} {vs : List Val} {stk stk' : Sel.Stack} (hst : RS stk stk') :
      MS (.call fty fv vs stk) (.call fty fv vs stk')
  | ret {v : Val} {stk stk' : Sel.Stack} (hst : RS stk stk') : MS (.ret v stk) (.ret v stk')

/-- Every function of the context passed the check. -/
def CtxOK (ctx : Ctx Graph) : Prop :=
  ∀ fd ∈ ctx.funcs.map (·.2), check fd.body (allocate fd.body) = true

/-! ## Operations -/

theorem dest_rename (φ : Temp → Loc.Loc) (o : Op) :
    (Allocate.Op.rename φ o).dest = o.dest.map φ := by
  cases o <;> rfl

theorem isCall_rename (φ : Temp → Loc.Loc) (o : Op) :
    SelSim.Op.isCall (Allocate.Op.rename φ o) = SelSim.Op.isCall o := by
  cases o <;> rfl

/-- An operation reads the same values from the locations of its operands
as from the operands. -/
theorem eval_rename (ctx : Ctx Graph) {φ : Temp → Loc.Loc} {o : Op} {env : Env} {r r' : Regs}
    (hu : ∀ u ∈ Allocate.Op.uses o, r u = r' (φ u)) :
    (Allocate.Op.rename φ o).eval (tctx ctx) env r' = o.eval ctx env r := by
  cases o with
  | li => rfl
  | la => rfl
  | lfun => rfl
  | mv d a =>
    simp only [Allocate.Op.rename, Sel.Op.eval, ← hu a (by simp [Allocate.Op.uses])] <;> rfl
  | alu o d a b =>
    simp only [Allocate.Op.rename, Sel.Op.eval, ← hu a (by simp [Allocate.Op.uses]),
      ← hu b (by simp [Allocate.Op.uses])] <;> rfl
  | alui o d a imm =>
    simp only [Allocate.Op.rename, Sel.Op.eval, ← hu a (by simp [Allocate.Op.uses])] <;> rfl
  | ext d a s w =>
    simp only [Allocate.Op.rename, Sel.Op.eval, ← hu a (by simp [Allocate.Op.uses])] <;> rfl
  | toInt d a =>
    simp only [Allocate.Op.rename, Sel.Op.eval, ← hu a (by simp [Allocate.Op.uses])] <;> rfl
  | toPtr d a =>
    simp only [Allocate.Op.rename, Sel.Op.eval, ← hu a (by simp [Allocate.Op.uses])] <;> rfl
  | load d t a off =>
    simp only [Allocate.Op.rename, Sel.Op.eval, ← hu a (by simp [Allocate.Op.uses])] <;> rfl
  | store t a off b =>
    simp only [Allocate.Op.rename, Sel.Op.eval, ← hu a (by simp [Allocate.Op.uses]),
      ← hu b (by simp [Allocate.Op.uses])] <;> rfl
  | vload d k a =>
    simp only [Allocate.Op.rename, Sel.Op.eval, ← hu a (by simp [Allocate.Op.uses])] <;> rfl
  | vstore k a b =>
    simp only [Allocate.Op.rename, Sel.Op.eval, ← hu a (by simp [Allocate.Op.uses]),
      ← hu b (by simp [Allocate.Op.uses])] <;> rfl
  | call => rfl

/-- An operation with a destination produces a value. -/
theorem eval_some {ctx : Ctx Graph} {o : Op} {env : Env} {r : Regs} {m m' : Mem}
    {v : Option Val} (h : o.eval ctx env r m = .ok (v, m')) {d : Temp} (hd : o.dest = some d) :
    v.isSome := by
  cases o with
  | store => cases hd
  | vstore => cases hd
  | call => exact (stuck_ok h).elim
  | li | mv => obtain ⟨rfl, -⟩ := pure_ok h; rfl
  | alu | alui =>
    simp only [Sel.Op.eval] at h
    split at h
    · obtain ⟨rfl, -⟩ := pure_ok h; rfl
    · exact (stuck_ok h).elim
  | ext d a s w =>
    simp only [Sel.Op.eval] at h
    generalize r a = x at h
    cases x <;> dsimp only at h <;> repeat' split at h
    all_goals first
      | exact (stuck_ok h).elim
      | (obtain ⟨rfl, -⟩ := pure_ok h; rfl)
  | la | lfun =>
    simp only [Sel.Op.eval] at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    obtain ⟨rfl, -⟩ := pure_ok h; rfl
  | toInt d a | toPtr d a =>
    simp only [Sel.Op.eval] at h
    generalize r a = x at h
    rcases x with _ | ⟨_, _ | _⟩ | _ | _ | _ <;> (try dsimp only at h) <;> repeat' split at h
    all_goals first
      | exact (stuck_ok h).elim
      | (obtain ⟨rfl, -⟩ := pure_ok h; rfl)
      | (obtain ⟨_, _, _, h⟩ := bind_ok h; obtain ⟨rfl, -⟩ := pure_ok h; rfl)
  | load | vload =>
    simp only [Sel.Op.eval] at h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    obtain ⟨_, _, _, h⟩ := bind_ok h
    obtain ⟨rfl, -⟩ := pure_ok h; rfl

/-- Writing the destination of an operation keeps the agreement at its
successor. -/
theorem agree_setDest {g : Graph} (hok : check g (allocate g) = true) {n s : Nat} {o : Op}
    (hi : g.code[n]? = some (.op o s)) {r r' : Regs} (hag : Agree (liveAt g n) (phi g) r r')
    {v : Option Val} (hv : ∀ d, o.dest = some d → v.isSome)
    (hmv : ∀ d u, o = .mv d u → v = some (r u)) :
    Agree (liveAt g s) (phi g) (Sel.setDest r o.dest v)
      (Sel.setDest r' (o.dest.map (phi g)) v) := by
  intro t ht
  cases hd : o.dest with
  | none =>
    exact hag t (Allocate.live_succ hok hi (List.mem_singleton_self s) ht
      (by simp only [Allocate.Instr.dest, hd]; nofun))
  | some d =>
    cases v with
    | none => cases hv d hd
    | some w =>
    show (if t = d then w else r t) = (if phi g t = phi g d then w else r' (phi g t))
    by_cases htd : t = d
    · subst htd; simp
    have hlive := Allocate.live_succ hok hi (List.mem_singleton_self s) ht
      (by simp only [Allocate.Instr.dest, hd]; exact fun e => htd (Option.some.inj e).symm)
    simp only [htd, ↓reduceIte]
    rcases Allocate.write_ok hok hi hd ht with h | h | h
    · exact (htd h).elim
    · cases o with
      | mv d' u =>
        simp only [Allocate.Op.isMoveFrom, beq_iff_eq] at h
        subst h
        have hw := hmv d' u rfl
        cases hw
        split
        · rfl
        · exact hag u hlive
      | _ => simp [Allocate.Op.isMoveFrom] at h
    · simp only [h, ↓reduceIte]
      exact hag t hlive

/-! ## Steps -/

section Steps

variable (ctx : Ctx Graph)

theorem code_tact (a : Sel.Activation) (r : Regs) :
    (tact a r).fd.body.code[(tact a r).pc]? =
      (a.fd.body.code[a.pc]?).map (Allocate.Instr.rename (phi a.fd.body)) := by
  simp [tact, mapFun, Allocate.trBody_eq, Allocate.rename, Array.getElem?_map]

theorem lookup_getD_mem {cases : List (Nat × Nat)} {k : Nat} {dflt : Nat} :
    (cases.lookup k).getD dflt ∈ cases.map (·.2) ++ [dflt] := by
  cases h : cases.lookup k with
  | none => simp
  | some b => exact List.mem_append_left _ (lookup_mem h)

theorem step_run {a : Sel.Activation} {r' : Regs} {stk stk' : Sel.Stack}
    (hok : check a.fd.body (allocate a.fd.body) = true)
    (hag : Agree (liveAt a.fd.body a.pc) (phi a.fd.body) a.regs r') (hst : RS stk stk')
    {m m' : Mem} {s' : Sel.State} (hs : Sel.step ctx (.run a stk) m = .ok (s', m')) :
    ∃ t', Loc.step (tctx ctx) (.run (tact a r') stk') m = .ok (t', m') ∧ MS s' t' := by
  have hc := code_tact a r'
  cases hi : a.fd.body.code[a.pc]? with
  | none => simp only [Sel.step, hi] at hs; exact (stuck_ok hs).elim
  | some i =>
  rw [hi, Option.map_some] at hc
  have hu : ∀ u ∈ Allocate.Instr.uses i, a.regs u = r' (phi a.fd.body u) :=
    fun u hu => hag u (Allocate.live_use hok hi hu)
  have hsucc : ∀ s ∈ Allocate.Instr.succs i, Allocate.Instr.dest i = none →
      Agree (liveAt a.fd.body s) (phi a.fd.body) a.regs r' :=
    fun s hs hd t ht => hag t (Allocate.live_succ hok hi hs ht (by rw [hd]; nofun))
  cases i with
  | jump k s =>
    simp only [Sel.step, hi] at hs
    obtain ⟨r, m1, h1, h⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨.run (tact { a with pc := s, env := r.1, scopes := r.2 } r') stk', ?_,
      .run hok (hsucc s (by simp [Allocate.Instr.succs]) rfl) hst⟩
    simp only [Loc.step, Sel.step, hc, Allocate.Instr.rename]
    exact bind_ok_of h1 rfl
  | cond t s1 s2 =>
    simp only [Sel.step, hi] at hs
    split at hs
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      refine ⟨.run (tact { a with pc := if (a.regs t).bits (Sel.xlen ctx) != 0 then s1 else s2 }
        r') stk', ?_, .run hok (hsucc _ (by split <;> simp [Allocate.Instr.succs]) rfl) hst⟩
      simp only [Loc.step, Sel.step, hc, Allocate.Instr.rename, tact_regs,
        ← hu t (by simp [Allocate.Instr.uses]), hw, ↓reduceIte]
      rfl
    · exact (stuck_ok hs).elim
  | jumpTable t cases dflt =>
    simp only [Sel.step, hi] at hs
    split at hs
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      refine ⟨.run (tact { a with pc := (cases.lookup ((a.regs t).bits (Sel.xlen ctx))).getD dflt }
        r') stk', ?_, .run hok (hsucc _ lookup_getD_mem rfl) hst⟩
      simp only [Loc.step, Sel.step, hc, Allocate.Instr.rename, tact_regs,
        ← hu t (by simp [Allocate.Instr.uses]), hw, ↓reduceIte]
      rfl
    · exact (stuck_ok hs).elim
  | enter decls s =>
    simp only [Sel.step, hi] at hs
    obtain ⟨r, m1, h1, h⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨.run (tact { a with pc := s, env := r.1, scopes := (r.2, a.env) :: a.scopes } r')
      stk', ?_, .run hok (hsucc s (by simp [Allocate.Instr.succs]) rfl) hst⟩
    simp only [Loc.step, Sel.step, hc, Allocate.Instr.rename]
    exact bind_ok_of h1 rfl
  | uninit x ty s =>
    simp only [Sel.step, hi] at hs
    obtain ⟨r, m1, h1, h⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨.run (tact { a with pc := s } r') stk', ?_,
      .run hok (hsucc s (by simp [Allocate.Instr.succs]) rfl) hst⟩
    simp only [Loc.step, Sel.step, hc, Allocate.Instr.rename]
    exact bind_ok_of h1 rfl
  | unreachable => simp only [Sel.step, hi] at hs; exact (stuck_ok hs).elim
  | exit t =>
    cases hw : a.regs t with
    | int n =>
      simp only [Sel.step, hi, hw] at hs
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      refine ⟨.ret (.int n) [], ?_, .ret .nil⟩
      simp only [Loc.step, Sel.step, hc, Allocate.Instr.rename, tact_regs,
        ← hu t (by simp [Allocate.Instr.uses]), hw]
      rfl
    | _ => simp only [Sel.step, hi, hw] at hs; exact (stuck_ok hs).elim
  | ret t =>
    simp only [Sel.step, hi] at hs
    obtain ⟨r, m1, h1, h⟩ := bind_ok hs
    obtain ⟨v, m2, h2, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨.ret (Sel.ofValue (Sel.xlen ctx) v) stk', ?_, .ret hst⟩
    have hv : (t.map (phi a.fd.body)).map (fun t => Sel.toValue ctx.dm a.fd.ret (r' t)) =
        t.map fun t => Sel.toValue ctx.dm a.fd.ret (a.regs t) := by
      cases t with
      | none => rfl
      | some t => simp [hu t (by simp [Allocate.Instr.uses])]
    simp only [Loc.step, Sel.step, hc, Allocate.Instr.rename]
    refine bind_ok_of h1 (bind_ok_of ?_ rfl)
    rw [Option.map_map] at hv
    show leaveFun (tctx ctx) (mapFun trBody a.fd) a.params
      (.ret ((t.map (phi a.fd.body)).map fun t => Sel.toValue ctx.dm a.fd.ret (r' t))) m1 = _
    rw [Option.map_map, hv, Kit.leaveFun_map]
    exact h2
  | op o s =>
    by_cases hcall : ∃ d fty f args, o = .call d fty f args
    · obtain ⟨d, fty, f, args, rfl⟩ := hcall
      simp only [Sel.step, hi] at hs
      obtain ⟨fv, m1, h1, hs⟩ := bind_ok hs
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      have hf : Sel.callee (tctx ctx) r' (f.map (phi a.fd.body)) = Sel.callee ctx a.regs f :=
        Sel.callee_map rfl rfl fun t ht =>
          (hu t (by simp [Allocate.Instr.uses, Allocate.Op.uses, ht])).symm
      have hargs : (args.map (phi a.fd.body)).map r' = args.map a.regs := by
        rw [List.map_map]
        exact List.map_congr_left fun u hu' =>
          (hu u (by simp [Allocate.Instr.uses, Allocate.Op.uses, hu'])).symm
      refine ⟨_, ?_, .call (.cons (f := ⟨d, { a with pc := s }⟩) (r' := r') hok ?_ hst)⟩
      · simp only [Loc.step, Sel.step, hc, Allocate.Instr.rename, Allocate.Op.rename, tact_regs, hf, hargs]
        exact bind_ok_of h1 rfl
      · intro t ht hne
        obtain ⟨h1, h2⟩ := Allocate.call_ok hok hi ht hne
        exact ⟨h1, h2, hag t (Allocate.live_succ hok hi (List.mem_singleton_self s) ht
          (fun e => hne (Option.some.inj e).symm))⟩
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
      have hu' : ∀ u ∈ Allocate.Op.uses o, a.regs u = r' (phi a.fd.body u) := hu
      refine ⟨.run (tact { a with pc := s, regs := Sel.setDest a.regs o.dest p.1 }
        (Sel.setDest r' (o.dest.map (phi a.fd.body)) p.1)) stk', ?_,
        .run hok (agree_setDest hok hi hag (fun d hd => eval_some he hd) ?_) hst⟩
      · simp only [Loc.step]
        rw [SelSim.step_op (tctx ctx) hc (by rw [isCall_rename]; exact hnc), tact_regs, tact_env,
          eval_rename ctx hu',
          he, dest_rename]
        rfl
      · intro d u e
        subst e
        simp only [Sel.Op.eval] at he
        exact (pure_ok he).1.symm

theorem step_call (hc : CtxOK ctx) {fty : CType} {fv : Val} {vs : List Val}
    {stk stk' : Sel.Stack} (hst : RS stk stk') {m m' : Mem} {s' : Sel.State}
    (hs : Sel.step ctx (.call fty fv vs stk) m = .ok (s', m')) :
    ∃ t', Loc.step (tctx ctx) (.call fty fv vs stk') m = .ok (t', m') ∧ MS s' t' := by
  simp only [Sel.step] at hs
  obtain ⟨p, m1, h1, h⟩ := bind_ok hs
  obtain ⟨fd, m2, h2, h⟩ := bind_ok h
  obtain ⟨br, m3, h3, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  let a0 : Sel.Activation :=
    { fd := fd, params := br.2, pc := fd.body.entry, env := br.1, scopes := [],
      regs := Sel.Regs.init }
  refine ⟨.run (tact a0 Sel.Regs.init) stk', ?_,
    .run (a := a0) (hc fd (lookupFun_mem h2)) (fun _ _ => rfl) hst⟩
  simp only [Loc.step, Sel.step]
  exact bind_ok_of h1 (bind_ok_of (Kit.lookupFun_map _ ctx h2) (bind_ok_of h3 rfl))

theorem step_ret {v : Val} {stk stk' : Sel.Stack} (hst : RS stk stk') {m m' : Mem}
    {s' : Sel.State} (hs : Sel.step ctx (.ret v stk) m = .ok (s', m')) :
    ∃ t', Loc.step (tctx ctx) (.ret v stk') m = .ok (t', m') ∧ MS s' t' := by
  cases hst with
  | nil => simp only [Sel.step] at hs; exact (stuck_ok hs).elim
  | @cons f r' stk stk' hok keep hst =>
    simp only [Sel.step] at hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    refine ⟨.run (tact { f.act with regs := f.act.regs.set f.d v }
      ((Loc.clobber r').set (phi f.act.fd.body f.d) v)) stk', rfl, .run hok ?_ hst⟩
    intro t ht
    show (if t = f.d then v else f.act.regs t) =
      (if phi f.act.fd.body t = phi f.act.fd.body f.d then v else Loc.clobber r' _)
    by_cases htd : t = f.d
    · subst htd; simp
    · obtain ⟨h1, h2, h3⟩ := keep t ht htd
      simp only [htd, h2, ↓reduceIte, Loc.clobber, h1, Bool.false_eq_true]
      exact h3

theorem final_eq {s t : Sel.State} (h : MS s t) (m : Mem) :
    (Loc.lts (tctx ctx)).final (t, m) = (Sel.lts ctx).final (s, m) := by
  cases h with
  | run => rfl
  | call => rfl
  | @ret v _ _ hst => cases hst <;> cases v <;> rfl

/-- The forward simulation of the selection machine by the location
machine. -/
def sim (hc : CtxOK ctx) : FwdSim (Sel.lts ctx) (Loc.lts (tctx ctx)) where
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
    obtain ⟨t', ht, hm'⟩ : ∃ t', Loc.step (tctx ctx) t m = .ok (t', m') ∧ MS s' t' := by
      cases hm with
      | run hok hag hst => exact step_run ctx hok hag hst hs'
      | call hst => exact step_call ctx hc hst hs'
      | ret hst => exact step_ret ctx hst hs'
    have hft : (Loc.lts (tctx ctx)).final (t, m) = none := by rw [final_eq ctx hm]; exact hf
    exact ⟨0, (t', m'), (Loc.lts (tctx ctx)).run_succ (s' := (t', m')) hft ht 0, hm', rfl⟩)

/-- Register allocation preserves the behaviour of a program from the call
of `main`, if every function's allocation passed the check. -/
theorem alloc_sim_correct (hc : CtxOK ctx) {m : Mem} {p : Pointer}
    (hsafe : (Sel.lts ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    (Loc.lts (tctx ctx)).Safe (.call mainType (.ptr p) [] [], m) ∧
    (∀ v tr, (Sel.lts ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Loc.lts (tctx ctx)).Terminates (.call mainType (.ptr p) [] [], m) v tr) ∧
    ((Sel.lts ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔
      (Loc.lts (tctx ctx)).Diverges (.call mainType (.ptr p) [] [], m)) ∧
    (∀ tr, (Sel.lts ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Loc.lts (tctx ctx)).Observes (.call mainType (.ptr p) [] [], m) tr) :=
  (sim ctx hc).preserves (Loc.lts_eventsGrow _) ⟨.call .nil, rfl⟩ hsafe

end Steps

/-! ## The theorem -/

/-- A successful allocation is the program with every body allocated, and
every function passed the check. -/
theorem trProg_ok {prog prog' : Sel.Program} (h : Allocate.trProg prog = .ok prog') :
    prog' = Kit.mapProg trBody prog ∧ ∀ fd ∈ prog.funs, check fd.body (allocate fd.body) = true := by
  unfold Allocate.trProg at h
  split at h
  · cases h
  · rename_i hf
    cases h
    refine ⟨rfl, fun fd hfd => ?_⟩
    have := List.find?_eq_none.1 hf fd hfd
    simpa using this

/-- **Pass 5 is correct.** If register allocation succeeds and the
selected program starts up, so does the allocated program, with the same
memory; and if the selected program does not fail, then neither does the
allocated program, which terminates exactly when the selected program
does, with the same exit status and trace, and otherwise produces the same
trace prefixes. -/
theorem alloc_correct {t : safecc.Target} {prog prog' : Sel.Program} {pf : Platform}
    {ctx : Ctx Graph} {m : Mem} {p : Pointer} (ha : Allocate.trProg prog = .ok prog')
    (h : startProgram t prog pf = .ok (ctx, m, p))
    (hsafe : (Sel.lts ctx).Safe (.call mainType (.ptr p) [] [], m)) :
    startProgram t prog' pf = .ok (tctx ctx, m, p) ∧
    (Loc.lts (tctx ctx)).Safe (.call mainType (.ptr p) [] [], m) ∧
    (∀ v tr, (Sel.lts ctx).Terminates (.call mainType (.ptr p) [] [], m) v tr ↔
      (Loc.lts (tctx ctx)).Terminates (.call mainType (.ptr p) [] [], m) v tr) ∧
    ((Sel.lts ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔
      (Loc.lts (tctx ctx)).Diverges (.call mainType (.ptr p) [] [], m)) ∧
    (∀ tr, (Sel.lts ctx).Observes (.call mainType (.ptr p) [] [], m) tr ↔
      (Loc.lts (tctx ctx)).Observes (.call mainType (.ptr p) [] [], m) tr) := by
  obtain ⟨rfl, hok⟩ := trProg_ok ha
  obtain ⟨-, -, hfuns, -⟩ := SelStart.start_sel h
  exact ⟨by rw [Kit.startProgram_map, h]; rfl,
    alloc_sim_correct ctx (fun fd hfd => hok fd (hfuns fd hfd)) hsafe⟩

end safecc.Compiler.AllocProof
