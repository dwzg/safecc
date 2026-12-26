-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.MachineLoop
import safecc.Front.Guard.Sim

/-!
# The turns of a loop with checks put in

`simAll` relates executions that give a result. So does a loop that never ends, turn by turn: where the program without checks comes to a loop and makes
`n` turns of it, the program with checks does the same, with the same memory, or it stops with an error on the way (`loopAt_rel`), which is one of
arithmetic only if the checks are of the kind that may fire where the source has a meaning (`loose`).
-/

namespace safecc.Front.Guard

open safecc.C safecc.C.Interp safecc.C.Machine

variable {loose : Bool} {G : Scope} {ctx : Ctx Stmt} {F : List (AllocId × FunDef)}

/-- The statement `s` stops with an error, one of arithmetic only if `loose`. -/
def Stops (loose : Bool) (c : Ctx Stmt) (env : C.Env) (s : Stmt) (m : Mem) : Prop :=
  ∃ e, Halts e ∧ (Arith e = true → loose = true) ∧ Goes (fun f => execStmt c env f s none) m (.error e)

theorem goes_rv {c : Ctx Stmt} {env : C.Env} {f : Nat} {e : Expr} {m m1 : Mem} {v : Value} (h : evalRv c env f e m = .ok (v, m1)) :
    Goes (fun f => evalRv c env f e) m (.ok (v, m1)) :=
  ⟨f, fun k hk => by
    show evalRv c env k e m = _
    rw [evalRv_mono env e hk m (by rw [h]; simp), h]⟩

theorem goes_stmt {c : Ctx Stmt} {env : C.Env} {f : Nat} {s : Stmt} {m m1 : Mem} {o : Outcome}
    (h : execStmt c env f s none m = .ok (o, m1)) : Goes (fun f => execStmt c env f s none) m (.ok (o, m1)) :=
  ⟨f, fun k hk => by
    show execStmt c env k s none m = _
    rw [execStmt_mono env s none hk m (by rw [h]; simp), h]⟩

/-- The controlling expression of a loop, if any: it is not 0 with the checks either, or its evaluation stops. -/
theorem cond_rel (H : Setup loose G ctx F) {Γ : Scope} {env : C.Env} {a b : Option Expr} {m m1 : Mem}
    (hr : RelO loose ctx.dm ctx.tenv Γ .tr a b) (hg : Good ctx G Γ env m) (h : Machine.Goes ctx env b m m1) :
    Good ctx G Γ env m1 ∧ (Machine.Goes (withFuncs ctx F) env a m m1 ∨
      ∃ a' e, a = some a' ∧ Halts e ∧ (Arith e = true → loose = true) ∧
        Goes (fun f => evalRv (withFuncs ctx F) env f a') m (.error e)) := by
  match a, b, hr with
  | none, none, _ => cases h; exact ⟨hg, .inl rfl⟩
  | some a, some b, hr =>
    obtain ⟨f, v, m0, h1, h2⟩ := h
    refine ⟨(hg.mono (evalRv_ext H h1)).mono ((grows_truth v).ext _ _ _ (act_ok.1 h2)), ?_⟩
    rcases (simAll H f).expr hr hg v m0 h1 with ⟨w, ⟨N, h3⟩, h4⟩ | ⟨e, h3, h4, h5⟩
    · exact .inl ⟨N, w, m0, h3 N (Nat.le_refl _), act_ok.2 (h4 _ _ (act_ok.1 h2))⟩
    · exact .inr ⟨a, e, rfl, h3, h5, h4⟩

/-- The third clause of a `for` statement. -/
theorem step_rel (H : Setup loose G ctx F) {Γ : Scope} {env : C.Env} {a b : Option Expr} {m m1 : Mem}
    (hr : RelO loose ctx.dm ctx.tenv Γ .rv a b) (hg : Good ctx G Γ env m) (h : Machine.Steps ctx env b m m1) :
    Good ctx G Γ env m1 ∧ (Machine.Steps (withFuncs ctx F) env a m m1 ∨
      ∃ a' e, a = some a' ∧ Halts e ∧ (Arith e = true → loose = true) ∧
        Goes (fun f => evalRv (withFuncs ctx F) env f a') m (.error e)) := by
  match a, b, hr with
  | none, none, _ => cases h; exact ⟨hg, .inl rfl⟩
  | some a, some b, hr =>
    obtain ⟨f, v, h1⟩ := h
    refine ⟨hg.mono (evalRv_ext H h1), ?_⟩
    rcases (simAll H f).expr hr hg v m1 h1 with ⟨w, ⟨N, h3⟩, h4⟩ | ⟨e, h3, h4, h5⟩
    · exact .inl ⟨N, w, h3 N (Nat.le_refl _)⟩
    · exact .inr ⟨a, e, rfl, h3, h5, h4⟩

/-- A statement that gives a result. -/
theorem stmt_rel (H : Setup loose G ctx F) {Γ : Scope} {env : C.Env} {s' s : Stmt} {m m1 : Mem} {f : Nat} {o : Outcome}
    (hr : RelS loose ctx.dm ctx.tenv Γ s' s) (hg : Good ctx G Γ env m) (h : execStmt ctx env f s none m = .ok (o, m1)) :
    Good ctx G Γ env m1 ∧ ((∃ N, execStmt (withFuncs ctx F) env N s' none m = .ok (o, m1)) ∨ Stops loose (withFuncs ctx F) env s' m) := by
  refine ⟨hg.mono ((postAll H.sane f).stmt _ _ _ _ _ _ h).1, ?_⟩
  rcases (simAll H f).stmt hr hg o m1 h with ⟨w, ⟨N, h3⟩, h4⟩ | ⟨e, h3, h4, h5⟩
  · subst h4; exact .inl ⟨N, h3 N (Nat.le_refl _)⟩
  · exact .inr ⟨e, h3, h5, h4⟩

/-! ### A loop stops where a part of it does -/

variable {c : Ctx Stmt} {env : C.Env} {m m1 m2 m3 : Mem} {e : Stop}

macro "stmt_step" : tactic => `(tactic| (apply Goes.succ; simp only [execStmt.eq_def _ _ (_ + 1)]; refine Goes.bindErr ?_))

theorem for_cond_err {a : Expr} {st : Option Expr} {b : Stmt} (h : Goes (fun f => evalRv c env f a) m (.error e)) :
    Goes (fun f => execStmt c env f (.for (some a) st b) none) m (.error e) := by
  stmt_step; exact Goes.bindErr h

theorem while_cond_err {a : Expr} {b : Stmt} (h : Goes (fun f => evalRv c env f a) m (.error e)) :
    Goes (fun f => execStmt c env f (.while a b) none) m (.error e) := by
  stmt_step; exact Goes.bindErr h

/-- What a loop does after its body. -/
def afterBody (c : Ctx Stmt) (env : C.Env) (f : Nat) (oc st : Option Expr) (b : Stmt) (o : Outcome) : M Outcome :=
  match o with
  | .normal | .cont => match st with
    | some e => evalRv c env f e >>= fun _ => execStmt c env f (.for oc st b) none
    | none => execStmt c env f (.for oc st b) none
  | .brk => pure .normal
  | o => pure o

theorem for_go {oc st : Option Expr} {b : Stmt} (hc : Machine.Goes c env oc m m1)
    (h : Goes (fun f => execStmt c env f b none >>= afterBody c env f oc st b) m1 (.error e)) :
    Goes (fun f => execStmt c env f (.for oc st b) none) m (.error e) := by
  stmt_step
  cases oc with
  | none => cases hc; exact h
  | some a =>
    obtain ⟨f, v, m0, h1, h2⟩ := hc
    exact Goes.bind (goes_rv h1) (Goes.bind (Goes.const h2) h)

theorem while_go {a : Expr} {b : Stmt} (hc : Machine.Goes c env (some a) m m1)
    (h : Goes (fun f => execStmt c env f b none >>= fun o => match o with
      | .normal | .cont => execStmt c env f (.while a b) none
      | .brk => pure .normal
      | o => pure o) m1 (.error e)) : Goes (fun f => execStmt c env f (.while a b) none) m (.error e) := by
  stmt_step
  obtain ⟨f, v, m0, h1, h2⟩ := hc
  exact Goes.bind (goes_rv h1) (Goes.bind (Goes.const h2) h)

/-- **The turns of a `for` statement** with the checks: the same, or the statement stops. -/
theorem turnsFor_rel (H : Setup loose G ctx F) {Γ : Scope} {env : C.Env} {oc oc' st st' : Option Expr} {b b' : Stmt}
    (hc : RelO loose ctx.dm ctx.tenv Γ .tr oc' oc) (hs : RelO loose ctx.dm ctx.tenv Γ .rv st' st)
    (hb : RelS loose ctx.dm ctx.tenv Γ b' b) {n : Nat} {m m' : Mem} (h : Turns ctx env oc st b n m m') :
    Good ctx G Γ env m → Turns (withFuncs ctx F) env oc' st' b' n m m' ∨ Stops loose (withFuncs ctx F) env (.for oc' st' b') m := by
  induction h with
  | zero => exact fun _ => .inl .zero
  | @next n m m1 f o m2 m3 m' h1 h2 ho h3 _ ih =>
    intro hg
    obtain ⟨hg1, h1 | ⟨a, e, rfl, he, hl, h1⟩⟩ := cond_rel H hc hg h1
    rotate_left
    · exact .inr ⟨e, he, hl, for_cond_err h1⟩
    obtain ⟨hg2, ⟨N, h2⟩ | ⟨e, he, hl, h2⟩⟩ := stmt_rel H hb hg1 h2
    rotate_left
    · exact .inr ⟨e, he, hl, for_go h1 (Goes.bindErr h2)⟩
    have go : ∀ {e : Stop}, Goes (fun f => afterBody (withFuncs ctx F) env f oc' st' b' .normal) m2 (.error e) →
        Goes (fun f => execStmt (withFuncs ctx F) env f (.for oc' st' b') none) m (.error e) := fun h =>
      for_go h1 (Goes.bind (goes_stmt h2) (by rcases ho with rfl | rfl <;> exact h))
    obtain ⟨hg3, h3 | ⟨a, e, rfl, he, hl, h3⟩⟩ := step_rel H hs hg2 h3
    rotate_left
    · exact .inr ⟨e, he, hl, go (Goes.bindErr h3)⟩
    rcases ih hg3 with h4 | ⟨e, he, hl, h4⟩
    · exact .inl (.next h1 h2 ho h3 h4)
    · refine .inr ⟨e, he, hl, go ?_⟩
      cases st' with
      | none => cases h3; exact h4
      | some a =>
        obtain ⟨f, v, h3⟩ := h3
        exact Goes.bind (goes_rv h3) h4

/-- The same for a `while` statement. -/
theorem turnsWhile_rel (H : Setup loose G ctx F) {Γ : Scope} {env : C.Env} {a a' : Expr} {b b' : Stmt}
    (hc : Rel loose ctx.dm ctx.tenv Γ .tr a' a) (hb : RelS loose ctx.dm ctx.tenv Γ b' b) {n : Nat} {m m' : Mem}
    (h : Turns ctx env (some a) none b n m m') : Good ctx G Γ env m →
    Turns (withFuncs ctx F) env (some a') none b' n m m' ∨ Stops loose (withFuncs ctx F) env (.while a' b') m := by
  generalize hoc : some a = oc at h
  generalize hst : (none : Option Expr) = st at h
  induction h with
  | zero => exact fun _ => .inl .zero
  | @next n m m1 f o m2 m3 m' h1 h2 ho h3 _ ih =>
    subst hoc hst
    cases h3
    intro hg
    obtain ⟨hg1, h1 | ⟨a1, e, ha, he, hl, h1⟩⟩ := cond_rel H (a := some a') (b := some a) hc hg h1
    rotate_left
    · cases ha; exact .inr ⟨e, he, hl, while_cond_err h1⟩
    obtain ⟨hg2, ⟨N, h2⟩ | ⟨e, he, hl, h2⟩⟩ := stmt_rel H hb hg1 h2
    rotate_left
    · exact .inr ⟨e, he, hl, while_go h1 (Goes.bindErr h2)⟩
    rcases ih hg2 with h4 | ⟨e, he, hl, h4⟩
    · exact .inl (.next h1 h2 ho rfl h4)
    · exact .inr ⟨e, he, hl, while_go h1 (Goes.bind (goes_stmt h2) (by rcases ho with rfl | rfl <;> exact h4))⟩

/-- **Where the program without checks comes to a loop and makes `n` turns, the program with checks does the same**, with the same memory, or it stops. -/
theorem loopAt_rel (H : Setup loose G ctx F) {env : C.Env} {s : Stmt} {n : Nat} {m m' : Mem} (h : LoopAt ctx env s m n m') :
    ∀ {Γ : Scope} {s' : Stmt}, RelS loose ctx.dm ctx.tenv Γ s' s → Good ctx G Γ env m →
      LoopAt (withFuncs ctx F) env s' m n m' ∨ Stops loose (withFuncs ctx F) env s' m := by
  induction h with
  | «while» h =>
    intro Γ s' hr hg
    cases hr with
    | «while» he hb => exact (turnsWhile_rel H he hb h hg).imp .while id
  | «for» h =>
    intro Γ s' hr hg
    cases hr with
    | «for» hc hs hb => exact (turnsFor_rel H hc hs hb h hg).imp .for id
  | left _ ih =>
    intro Γ s' hr hg
    cases hr with
    | seq h1 h2 =>
      rcases ih h1 hg with h | ⟨e, he, hl, h⟩
      · exact .inl (.left h)
      · exact .inr ⟨e, he, hl, by stmt_step; exact Goes.bindErr h⟩
  | right h _ ih =>
    intro Γ s' hr hg
    cases hr with
    | seq h1 h2 =>
      obtain ⟨hg1, ⟨N, h3⟩ | ⟨e, he, hl, h3⟩⟩ := stmt_rel H h1 hg h
      · rcases ih h2 hg1 with h4 | ⟨e, he, hl, h4⟩
        · exact .inl (.right h3 h4)
        · exact .inr ⟨e, he, hl, by stmt_step; exact Goes.bind (goes_stmt h3) h4⟩
      · exact .inr ⟨e, he, hl, by stmt_step; exact Goes.bindErr h3⟩
  | block h _ ih =>
    intro Γ s' hr hg
    cases hr with
    | block ho h1 =>
      rcases ih h1 (hg.push H ho (act_ok.1 h)) with h4 | ⟨e, he, hl, h4⟩
      · exact .inl (.block h h4)
      · exact .inr ⟨e, he, hl, by stmt_step; exact Goes.bind (Goes.const h) (Goes.bindErr h4)⟩

/-- **`main` comes to the same turns of its loop with the checks**, or the call stops. -/
theorem loopCall_rel (H : Setup loose G ctx F) {p : Pointer} {m m' : Mem} {n : Nat} (hg : Good ctx G G [] m) (h : LoopCall ctx p m n m') :
    LoopCall (withFuncs ctx F) p m n m' ∨
      ∃ e, Halts e ∧ (Arith e = true → loose = true) ∧ Goes (fun f => callFun (withFuncs ctx F) f mainType (.ptr p) []) m (.error e) := by
  obtain ⟨fd, env, ids, m1, h1, h2⟩ := h
  obtain ⟨f, h3, h4, h5⟩ := enterFun_rel H hg (act_ok.1 h1)
  rcases loopAt_rel H h2 h4.2.2.2.2.2 h5 with h6 | ⟨e, he, hl, h6⟩
  · exact .inl ⟨f, env, ids, m1, act_ok.2 h3, h6⟩
  · refine .inr ⟨e, he, hl, ?_⟩
    apply Goes.succ
    simp only [callFun]
    exact Goes.bind (Goes.const (act_ok.2 h3)) (Goes.bindErr h6)

end safecc.Front.Guard
