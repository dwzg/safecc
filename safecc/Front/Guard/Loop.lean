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

/-- The controlling expression of an `if` statement: the same with the checks, or its evaluation stops. -/
theorem tests_rel (H : Setup loose G ctx F) {Γ : Scope} {env : C.Env} {a b : Expr} {t : Bool} {m m1 : Mem}
    (hr : Rel loose ctx.dm ctx.tenv Γ .tr a b) (hg : Good ctx G Γ env m) (h : Tests ctx env b t m m1) :
    Good ctx G Γ env m1 ∧ (Tests (withFuncs ctx F) env a t m m1 ∨
      ∃ e, Halts e ∧ (Arith e = true → loose = true) ∧ Goes (fun f => evalRv (withFuncs ctx F) env f a) m (.error e)) := by
  obtain ⟨f, v, m0, h1, h2⟩ := h
  refine ⟨(hg.mono (evalRv_ext H h1)).mono ((grows_truth v).ext _ _ _ (act_ok.1 h2)), ?_⟩
  rcases (simAll H f).expr hr hg v m0 h1 with ⟨w, ⟨N, h3⟩, h4⟩ | ⟨e, h3, h4, h5⟩
  · exact .inl ⟨N, w, m0, h3 N (Nat.le_refl _), act_ok.2 (h4 _ _ (act_ok.1 h2))⟩
  · exact .inr ⟨e, h3, h5, h4⟩

/-- What a `do` statement does after its body. -/
def afterDo (c : Ctx Stmt) (env : C.Env) (f : Nat) (a : Expr) (b : Stmt) (o : Outcome) : M Outcome :=
  match o with
  | .normal | .cont => evalRv c env f a >>= fun v => act (truth v) >>= fun t =>
      if t then execStmt c env f (.doWhile b a) none else pure .normal
  | .brk => pure .normal
  | o => pure o

theorem do_go {a : Expr} {b : Stmt} (h : Goes (fun f => execStmt c env f b none >>= afterDo c env f a b) m (.error e)) :
    Goes (fun f => execStmt c env f (.doWhile b a) none) m (.error e) := by
  stmt_step; exact h

/-- The same for a `do` statement, from where its controlling expression is evaluated. -/
theorem turnsDo_rel (H : Setup loose G ctx F) {Γ : Scope} {env : C.Env} {a a' : Expr} {b b' : Stmt}
    (hc : Rel loose ctx.dm ctx.tenv Γ .tr a' a) (hb : RelS loose ctx.dm ctx.tenv Γ b' b) {n : Nat} {m m' : Mem}
    (h : Turns ctx env (some a) none b n m m') : Good ctx G Γ env m →
    Turns (withFuncs ctx F) env (some a') none b' n m m' ∨
      ∃ e, Halts e ∧ (Arith e = true → loose = true) ∧
        Goes (fun f => afterDo (withFuncs ctx F) env f a' b' .normal) m (.error e) := by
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
    · cases ha; exact .inr ⟨e, he, hl, Goes.bindErr h1⟩
    have go : ∀ {e : Stop}, Goes (fun f => execStmt (withFuncs ctx F) env f (.doWhile b' a') none) m1 (.error e) →
        Goes (fun f => afterDo (withFuncs ctx F) env f a' b' .normal) m (.error e) := fun h => by
      obtain ⟨f, v, m0, h4, h5⟩ := h1
      exact Goes.bind (goes_rv h4) (Goes.bind (Goes.const h5) h)
    obtain ⟨hg2, ⟨N, h2⟩ | ⟨e, he, hl, h2⟩⟩ := stmt_rel H hb hg1 h2
    rotate_left
    · exact .inr ⟨e, he, hl, go (do_go (Goes.bindErr h2))⟩
    rcases ih hg2 with h4 | ⟨e, he, hl, h4⟩
    · exact .inl (.next h1 h2 ho rfl h4)
    · exact .inr ⟨e, he, hl, go (do_go (Goes.bind (goes_stmt h2) (by rcases ho with rfl | rfl <;> exact h4)))⟩

/-- A function is not entered through a null pointer (§6.5.2.2p1). -/
theorem enterFun_null {t : CType} {p : Pointer} {vs : List Value} {m m' : Mem} {r : FunDef × C.Env × List AllocId}
    (hm : m.Paged) (h1 : enterFun ctx t (.ptr p) vs m = .ok (r, m')) : p.addr ≠ 0 := by
  intro hp
  unfold enterFun at h1
  obtain ⟨q, m2, h2, h3⟩ := bind_ok h1
  cases h2
  obtain ⟨fd, m3, h4, -⟩ := bind_ok h3
  unfold lookupFun at h4
  cases hv : p.prov with
  | empty => rw [hv] at h4; cases h4
  | alloc id =>
    rw [hv] at h4
    obtain ⟨m4, m5, h5, h6⟩ := bind_ok h4
    cases h5
    cases hf : ctx.funcs.lookup id with
    | none => simp only [hf] at h6; cases h6
    | some f =>
      cases ha : m.allocs[id]? with
      | none => simp only [hf, ha] at h6; cases h6
      | some a =>
        simp only [hf, ha] at h6
        split at h6
        · rename_i hb
          have h2 : m.places[id]? = some (a.base, a.size) := by simp [Mem.places, ha]
          have h7 : 4096 ≤ a.base := (hm _ (List.mem_of_getElem? h2)).1
          have hb := beq_iff_eq.1 hb
          omega
        · cases h6

/-- The expression `a` stops with an error, one of arithmetic only if `loose`. -/
def StopsE (loose : Bool) (c : Ctx Stmt) (env : C.Env) (a : Expr) (m : Mem) : Prop :=
  ∃ e, Halts e ∧ (Arith e = true → loose = true) ∧ Goes (fun f => evalRv c env f a) m (.error e)

/-- The machine gets from the evaluation of `a` in the memory `m` to the memory `m'`, in `n` steps or more, or the evaluation stops. -/
def GetsE (loose : Bool) (c : Ctx Stmt) (env : C.Env) (a : Expr) (n : Nat) (m m' : Mem) : Prop :=
  (∀ k, Gets c n (.rv env a k) m m') ∨ StopsE loose c env a m

/-- An operator that evaluates `a` first gets to where `a` gets, or stops where it does. -/
theorem GetsE.first {a a1 : Expr} {n : Nat} {m m' : Mem} (h : GetsE loose c env a n m m')
    (hs : ∀ k, ∃ k', step c (.rv env a1 k) m = .ok (.rv env a k', m))
    (he : ∀ e, Goes (fun f => evalRv c env f a) m (.error e) → Goes (fun f => evalRv c env f a1) m (.error e)) :
    GetsE loose c env a1 n m m' := by
  rcases h with h | ⟨e, h1, h2, h3⟩
  · refine .inl fun k => ?_
    obtain ⟨k', hk⟩ := hs k
    exact (Gets.step rfl hk (h k')).mono (Nat.le_succ _)
  · exact .inr ⟨e, h1, h2, he e h3⟩

macro "getsE_first" h:term : tactic => `(tactic| exact GetsE.first $h (fun _ => ⟨_, rfl⟩)
  (fun _ h => by apply Goes.succ; simp only [evalRv]; exact Goes.bindErr h))

theorem GetsE.checkedIx {a x : Expr} {k : IntKind} {n : Nat} {m m' : Mem} (h : GetsE loose c env a n m m') :
    GetsE loose c env (checkedIx k a x) n m m' := by
  have h1 : GetsE loose c env (.binop .shl k a (.intConst .int 0)) n m m' := by getsE_first h
  have h2 : GetsE loose c env (.binop .add k (.binop .shl k a (.intConst .int 0)) x) n m m' := by getsE_first h1
  unfold Guard.checkedIx
  getsE_first h2

/-- A comma operator whose left operand gives a value gets to where its right operand gets. -/
theorem GetsE.comma {a x : Expr} {v : Value} {n : Nat} {m m1 m' : Mem} (hx : Goes (fun f => evalRv c env f x) m (.ok (v, m1)))
    (h : GetsE loose c env a n m1 m') : GetsE loose c env (.comma x a) n m m' := by
  rcases h with h | ⟨e, h1, h2, h3⟩
  · refine .inl fun k => ?_
    obtain ⟨N, hN⟩ := hx
    obtain ⟨j, hj⟩ := run_rv (hN N (Nat.le_refl _)) (.commaF env a :: k)
    refine (Gets.step (n := n) (s1 := .rv env x (.commaF env a :: k)) (m1 := m) rfl rfl ?_).mono (Nat.le_succ n)
    exact .after hj ((Gets.step (n := n) rfl rfl (h k)).mono (Nat.le_succ n)) (by omega)
  · refine .inr ⟨e, h1, h2, ?_⟩
    apply Goes.succ
    simp only [evalRv]
    exact Goes.bind hx h3

theorem GetsE.checkedPtr (H : Setup loose G ctx F) {a : Expr} {t : CType} {n : Nat} {m m' : Mem}
    (h : GetsE loose (withFuncs ctx F) env a n m m') : GetsE loose (withFuncs ctx F) env (checkedPtr t a) n m m' := by
  have h1 : GetsE loose (withFuncs ctx F) env (.ptrCmp .ne a (.nullPtr t)) n m m' := by getsE_first h
  have h2 : GetsE loose (withFuncs ctx F) env (.binop .div .int (.intConst .int 1) (.ptrCmp .ne a (.nullPtr t))) n m m' := by
    rcases h1 with h1 | ⟨e, h2, h3, h4⟩
    · refine .inl fun k => ?_
      obtain ⟨N, hN⟩ := goes_one H (env := env) m
      obtain ⟨j, hj⟩ := run_rv (hN N (Nat.le_refl _)) (.binop1F .div .int env (.ptrCmp .ne a (.nullPtr t)) :: k)
      refine (Gets.step (n := n) (s1 := .rv env (.intConst .int 1) (.binop1F .div .int env (.ptrCmp .ne a (.nullPtr t)) :: k))
        (m1 := m) rfl rfl ?_).mono (Nat.le_succ n)
      refine .after hj ((Gets.step (n := n) (s1 := .rv env (.ptrCmp .ne a (.nullPtr t)) (.binop2F .div .int 1 :: k)) (m1 := m)
        rfl ?_ (h1 _)).mono (Nat.le_succ n)) (by omega)
      simp [Machine.step, asIntOf, pure, StateT.pure, Except.pure, bind, StateT.bind, Except.bind]
    · exact .inr ⟨e, h2, h3, goes_binop2 (goes_one H m) h4⟩
  unfold Guard.checkedPtr
  getsE_first h2

/-- **A call that comes to a loop, with checks put in.** The function designator has the value `fv` without them, the arguments the values `vs`, and
the call gets to the memory `m'` with the checks in the function, or it stops (`hC`); then so does the call with checks in its operands and around it. -/
theorem call_rel (H : Setup loose G ctx F) {Γ : Scope} {env : C.Env} {fty : CType} {g : Expr} {bs : List Expr} {f1 f2 n : Nat}
    {fv : Value} {vs : List Value} {m m1 m2 m' : Mem} (h1 : evalRv ctx env f1 g m = .ok (fv, m1))
    (h2 : evalArgs ctx env f2 bs m1 = .ok (vs, m2)) (hnull : ∀ p, fv = .ptr p → p.addr ≠ 0)
    (hC : (∀ k, Gets (withFuncs ctx F) n (.call fty fv vs k) m2 m') ∨ ∃ e, Halts e ∧ (Arith e = true → loose = true) ∧
      Goes (fun f => callFun (withFuncs ctx F) f fty fv vs) m2 (.error e))
    (hg : Good ctx G Γ env m) {mode : Mode} {a b : Expr} (hr : Rel loose ctx.dm ctx.tenv Γ mode a b) :
    b = .call fty g bs → mode ≠ .lv → (∀ j, mode ≠ .dl j) → mode ≠ .pl → GetsE loose (withFuncs ctx F) env a n m m' := by
  -- the call itself, once its designator has its value
  have key : ∀ {f : Expr} {as : List Expr}, Goes (fun k => evalRv (withFuncs ctx F) env k f) m (.ok (fv, m1)) →
      as.length = bs.length → (∀ p ∈ as.zip bs, Rel loose ctx.dm ctx.tenv Γ .rv p.1 p.2) →
      GetsE loose (withFuncs ctx F) env (.call fty f as) n m m' := by
    intro f as hf hl has
    rcases (simAll H f2).args hl has (hg.mono (evalRv_ext H h1)) vs m2 h2 with ⟨ws, h3, h4⟩ | ⟨e, h3, h4, h5⟩
    · cases h4
      rcases hC with hC | ⟨e, h5, h6, h7⟩
      · obtain ⟨N, hN⟩ := hf
        obtain ⟨N2, hN2⟩ := h3
        exact .inl (gets_call (hN N (Nat.le_refl _)) (hN2 N2 (Nat.le_refl _)) hC)
      · exact .inr ⟨e, h5, h6, by apply Goes.succ; simp only [evalRv]; exact Goes.bind hf (Goes.bind h3 h7)⟩
    · exact .inr ⟨e, h3, h5, by apply Goes.succ; simp only [evalRv]; exact Goes.bind hf (Goes.bindErr h4)⟩
  induction hr with
  | dl_lv _ _ => exact fun _ _ h _ => absurd rfl (h _)
  | lv_dl _ _ _ => exact fun _ h _ _ => absurd rfl h
  | ix_rv _ ih | tr_rv _ ih | dp_rv _ ih => exact fun hb _ _ _ => ih hb (by simp) (by simp) (by simp)
  | cv_rv _ _ _ ih => exact fun hb _ _ _ => ih hb (by simp) (by simp) (by simp)
  | checkPtr _ _ ih => exact fun hb _ _ _ => (ih hb (by simp) (by simp) (by simp)).checkedPtr H
  | checkIx _ _ _ _ ih | checkRv _ _ _ _ _ _ ih => exact fun hb _ _ _ => (ih hb (by simp) (by simp) (by simp)).checkedIx
  | checkAny hl hc _ ih =>
    intro hb _ _ _
    rcases pureB_settles (ctx := withFuncs ctx F) (env := env)
      (e := .binop .div .int (.intConst .int 1) _) (by simp only [pureB, Bool.or_eq_true, Bool.and_eq_true]; exact .inl ⟨rfl, hc⟩) m
      with ⟨w, h3⟩ | ⟨e, h3, h4⟩
    · exact GetsE.comma h3 (ih hb (by simp) (by simp) (by simp))
    · exact .inr ⟨e, h3, fun _ => hl, by apply Goes.succ; simp only [checked, evalRv]; exact Goes.bindErr h4⟩
  | checkSure hc _ _ | checkUse hc _ _ => intro hb; subst hb; simp [sureOk, stepOf] at hc
  | constNum _ hc | constant _ hc => intro hb; subst hb; simp [constVal?] at hc
  | castNum _ _ _ ih | castCv _ _ _ _ _ ih =>
    intro hb _ _ _
    have := ih hb (by simp) (by simp) (by simp)
    getsE_first this
  | nonnull _ ih =>
    intro hb _ _ _
    have := ih hb (by simp) (by simp) (by simp)
    getsE_first this
  | call hf hl has _ _ =>
    intro hb _ _ _
    cases hb
    rcases (simAll H f1).expr hf hg fv m1 h1 with ⟨w, h3, h4⟩ | ⟨e, h3, h4, h5⟩
    · cases h4; exact key h3 hl has
    · exact .inr ⟨e, h3, h5, by apply Goes.succ; simp only [evalRv]; exact Goes.bindErr h4⟩
  | callPtr hs hf hl has _ _ =>
    intro hb _ _ _
    cases hb
    rcases checkedPtr_sim H hs ((simAll H f1).expr hf hg) fv m1 h1 with ⟨w, h3, h4⟩ | ⟨e, h3, h4, h5⟩
    · cases h4; exact key h3 hl has
    · refine .inr ⟨e, h3, fun ha => ?_, by apply Goes.succ; simp only [evalRv]; exact Goes.bindErr h4⟩
      rcases h5 ha with h | ⟨p, hp, h0⟩
      · exact h
      · exact absurd h0 (hnull p hp)
  | _ => intro hb; cases hb

/-- **Where the program without checks comes to a loop and makes `n` turns, the machine with the checks gets there too**, with the same memory, or the
statement stops. -/
theorem loopAt_rel (H : Setup loose G ctx F) {env : C.Env} {s : Stmt} {n : Nat} {m m' : Mem} (h : LoopAt ctx env s m n m') :
    ∀ {Γ : Scope} {s' : Stmt}, RelS loose ctx.dm ctx.tenv Γ s' s → Good ctx G Γ env m →
      (∀ k, Gets (withFuncs ctx F) n (.stmt env s' none k) m m') ∨ Stops loose (withFuncs ctx F) env s' m := by
  induction h with
  | «while» h =>
    intro Γ s' hr hg
    cases hr with
    | «while» he hb => exact (turnsWhile_rel H he hb h hg).imp Turns.while id
  | «for» h =>
    intro Γ s' hr hg
    cases hr with
    | «for» hc hs hb => exact (turnsFor_rel H hc hs hb h hg).imp Turns.for id
  | left _ ih =>
    intro Γ s' hr hg
    cases hr with
    | seq h1 h2 =>
      rcases ih h1 hg with h | ⟨e, he, hl, h⟩
      · exact .inl (gets_left h)
      · exact .inr ⟨e, he, hl, by stmt_step; exact Goes.bindErr h⟩
  | right h _ ih =>
    intro Γ s' hr hg
    cases hr with
    | seq h1 h2 =>
      obtain ⟨hg1, ⟨N, h3⟩ | ⟨e, he, hl, h3⟩⟩ := stmt_rel H h1 hg h
      · rcases ih h2 hg1 with h4 | ⟨e, he, hl, h4⟩
        · exact .inl (gets_right h3 h4)
        · exact .inr ⟨e, he, hl, by stmt_step; exact Goes.bind (goes_stmt h3) h4⟩
      · exact .inr ⟨e, he, hl, by stmt_step; exact Goes.bindErr h3⟩
  | block h _ ih =>
    intro Γ s' hr hg
    cases hr with
    | block h1 =>
      rcases ih h1 (hg.push H (act_ok.1 h)) with h4 | ⟨e, he, hl, h4⟩
      · exact .inl (gets_block h h4)
      · exact .inr ⟨e, he, hl, by stmt_step; exact Goes.bind (Goes.const h) (Goes.bindErr h4)⟩
  | doWhile h ho ht =>
    intro Γ s' hr hg
    cases hr with
    | doWhile hc hb =>
      obtain ⟨hg1, ⟨N, h1⟩ | ⟨e, he, hl, h1⟩⟩ := stmt_rel H hb hg h
      rotate_left
      · exact .inr ⟨e, he, hl, do_go (Goes.bindErr h1)⟩
      rcases turnsDo_rel H hc hb ht hg1 with h2 | ⟨e, he, hl, h2⟩
      · exact .inl (gets_doWhile h1 ho h2)
      · exact .inr ⟨e, he, hl, do_go (Goes.bind (goes_stmt h1) (by rcases ho with rfl | rfl <;> exact h2))⟩
  | @ite env c s1 s2 t m m1 n m' h _ ih =>
    intro Γ s' hr hg
    cases hr with
    | @ite _ a _ a1 _ a2 _ hc h1 h2 =>
      obtain ⟨hg1, h3 | ⟨e, he, hl, h3⟩⟩ := tests_rel H hc hg h
      rotate_left
      · exact .inr ⟨e, he, hl, by stmt_step; exact Goes.bindErr h3⟩
      have hrs : RelS loose ctx.dm ctx.tenv Γ (if t then a1 else a2) (if t then s1 else s2) := by
        cases t
        · exact h2
        · exact h1
      rcases ih hrs hg1 with h4 | ⟨e, he, hl, h4⟩
      · exact .inl (gets_ite h3 h4)
      · obtain ⟨f, v, m0, h5, h6⟩ := h3
        exact .inr ⟨e, he, hl, by stmt_step; exact Goes.bind (goes_rv h5) (Goes.bind (Goes.const h6) h4)⟩
  | labeled _ ih =>
    intro Γ s' hr hg
    cases hr with
    | labeled h1 =>
      rcases ih h1 hg with h4 | ⟨e, he, hl, h4⟩
      · exact .inl (gets_labeled h4)
      · exact .inr ⟨e, he, hl, by stmt_step; exact h4⟩
  | @call env fty g bs f1 fv m m1 f2 vs m2 fd env1 ids m3 n m' h1 h2 h3 _ ih =>
    intro Γ s' hr hg
    cases hr with
    | expr hr =>
      have hg2 := (hg.mono (evalRv_ext H h1)).mono ((postAll H.sane f2).args _ _ _ _ _ h2).1
      obtain ⟨f, h4, h5, h6⟩ := enterFun_rel H ⟨hg2.globals, hg2.globals, hg2.paged, hg2.ownG, hg2.ownG⟩ (act_ok.1 h3)
      have hC : (∀ k, Gets (withFuncs ctx F) n (.call fty fv vs k) m2 m') ∨ ∃ e, Halts e ∧ (Arith e = true → loose = true) ∧
          Goes (fun f => callFun (withFuncs ctx F) f fty fv vs) m2 (.error e) := by
        rcases ih h5.2.2.2.2 h6 with h7 | ⟨e, he, hl, h7⟩
        · exact .inl (gets_enter (act_ok.2 h4) h7)
        · refine .inr ⟨e, he, hl, ?_⟩
          apply Goes.succ
          simp only [callFun]
          exact Goes.bind (Goes.const (act_ok.2 h4)) (Goes.bindErr h7)
      rcases call_rel H h1 h2 (fun p hp => enterFun_null hg2.paged (hp ▸ act_ok.1 h3)) hC hg hr rfl (by simp) (by simp) (by simp) with
        h7 | ⟨e, he, hl, h7⟩
      · exact .inl (gets_expr h7)
      · exact .inr ⟨e, he, hl, by stmt_step; exact Goes.bindErr h7⟩

/-- **The machine gets to the same turns of the loop of `main` with the checks**, or the call stops. -/
theorem loopCall_rel (H : Setup loose G ctx F) {p : Pointer} {m m' : Mem} {n : Nat} (hg : Good ctx G G [] m) (h : LoopCall ctx p m n m') :
    Gets (withFuncs ctx F) n (.call mainType (.ptr p) [] []) m m' ∨
      ∃ e, Halts e ∧ (Arith e = true → loose = true) ∧ Goes (fun f => callFun (withFuncs ctx F) f mainType (.ptr p) []) m (.error e) := by
  obtain ⟨fd, env, ids, m1, h1, h2⟩ := h
  obtain ⟨f, h3, h4, h5⟩ := enterFun_rel H hg (act_ok.1 h1)
  rcases loopAt_rel H h2 h4.2.2.2.2 h5 with h6 | ⟨e, he, hl, h6⟩
  · exact .inl (gets_enter (act_ok.2 h3) h6 [])
  · refine .inr ⟨e, he, hl, ?_⟩
    apply Goes.succ
    simp only [callFun]
    exact Goes.bind (Goes.const (act_ok.2 h3)) (Goes.bindErr h6)

end safecc.Front.Guard
