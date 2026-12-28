-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.MachineEquiv

/-!
# The turns of a loop on the C machine

A loop that never ends gives the interpreter no result, but each of its turns has one. `Turns` puts turns together, and
`LoopAt` what a statement does before its loop; the C machine gets there (`LoopAt.run`), with at least one step for each turn.
-/

namespace safecc.C.Machine

open Interp

variable (ctx : Ctx Stmt)

/-- The controlling expression of a loop, if any, is not 0 (§6.8.5p4, §6.8.5.3p2). -/
def Goes (env : Env) (c : Option Expr) (m m1 : Mem) : Prop :=
  match c with
  | none => m1 = m
  | some e => ∃ f v m0, evalRv ctx env f e m = .ok (v, m0) ∧ act (truth v) m0 = .ok (true, m1)

/-- The controlling expression `c` of an `if` statement is evaluated, and `t` says whether it is not 0 (§6.8.4.1p2). -/
def Tests (env : Env) (c : Expr) (t : Bool) (m m1 : Mem) : Prop :=
  ∃ f v m0, evalRv ctx env f c m = .ok (v, m0) ∧ act (truth v) m0 = .ok (t, m1)

/-- The third clause of a `for` statement, if any, is evaluated (§6.8.5.3p1). -/
def Steps (env : Env) (st : Option Expr) (m m1 : Mem) : Prop :=
  match st with
  | none => m1 = m
  | some e => ∃ f v, evalRv ctx env f e m = .ok (v, m1)

/-- `n` turns of the loop `for (; c; st) b`, or `while (c) b` without `st`, from `m` to `m'`. -/
inductive Turns (env : Env) (c st : Option Expr) (b : Stmt) : Nat → Mem → Mem → Prop
  | zero {m} : Turns env c st b 0 m m
  | next {n m m1 f o m2 m3 m'} : Goes ctx env c m m1 → execStmt ctx env f b none m1 = .ok (o, m2) →
      o = .normal ∨ o = .cont → Steps ctx env st m2 m3 → Turns env c st b n m3 m' → Turns env c st b (n + 1) m m'

/-- The statement, executed from `m`, comes to a loop and makes `n` turns of it, to `m'`. The body of a `do` statement is executed once before the first
turn: a turn starts with the controlling expression, as that of a `while` statement does (§6.8.5p4). The loop may be in the body of a function that the
statement calls. -/
inductive LoopAt : Env → Stmt → Mem → Nat → Mem → Prop
  | while {env c b m n m'} : Turns ctx env (some c) none b n m m' → LoopAt env (.while c b) m n m'
  | for {env c st b m n m'} : Turns ctx env c st b n m m' → LoopAt env (.for c st b) m n m'
  | left {env s1 s2 m n m'} : LoopAt env s1 m n m' → LoopAt env (.seq s1 s2) m n m'
  | right {env s1 s2 f m m1 n m'} : execStmt ctx env f s1 none m = .ok (.normal, m1) → LoopAt env s2 m1 n m' →
      LoopAt env (.seq s1 s2) m n m'
  | block {env ds s env1 ids m m1 n m'} : act (allocObjects ctx env ds) m = .ok ((env1, ids), m1) →
      LoopAt env1 s m1 n m' → LoopAt env (.block ds s) m n m'
  | doWhile {env c b f o m m1 n m'} : execStmt ctx env f b none m = .ok (o, m1) → o = .normal ∨ o = .cont →
      Turns ctx env (some c) none b n m1 m' → LoopAt env (.doWhile b c) m n m'
  | ite {env c s1 s2 t m m1 n m'} : Tests ctx env c t m m1 → LoopAt env (if t then s1 else s2) m1 n m' →
      LoopAt env (.ite c s1 s2) m n m'
  | labeled {env l s m n m'} : LoopAt env s m n m' → LoopAt env (.labeled l s) m n m'
  | call {env fty e es f fv m m1 g vs m2 fd env1 ids m3 n m'} : evalRv ctx env f e m = .ok (fv, m1) →
      evalArgs ctx env g es m1 = .ok (vs, m2) → act (enterFun ctx fty fv vs) m2 = .ok ((fd, env1, ids), m3) →
      LoopAt env1 fd.body m3 n m' → LoopAt env (.expr (.call fty e es)) m n m'

variable {ctx}

/-- The machine gets from `s` and `m` to a state with the memory `m'` that is not final, in `n` steps or more. -/
def Gets (ctx : Ctx Stmt) (n : Nat) (s : State) (m m' : Mem) : Prop :=
  ∃ j s', n ≤ j ∧ run ctx j s m = .ok (s', m') ∧ s'.isFinal = false

theorem Gets.after {a n k : Nat} {s s1 : State} {m m1 m' : Mem} (h : run ctx a s m = .ok (s1, m1))
    (h2 : Gets ctx n s1 m1 m') (hk : k ≤ a + n) : Gets ctx k s m m' := by
  obtain ⟨j, s', hj, hr, hf⟩ := h2
  exact ⟨a + j, s', by omega, by rw [run_add_ok ctx h]; exact hr, hf⟩

theorem Gets.step {n : Nat} {s s1 : State} {m m1 m' : Mem} (hs : s.isFinal = false)
    (h : Machine.step ctx s m = .ok (s1, m1)) (h2 : Gets ctx n s1 m1 m') : Gets ctx (n + 1) s m m' :=
  Gets.after (a := 1) (by rw [run_step ctx hs h]; rfl) h2 (by omega)

theorem Gets.mono {n k : Nat} {s : State} {m m' : Mem} (h : Gets ctx n s m m') (hk : k ≤ n) : Gets ctx k s m m' := by
  obtain ⟨j, s', hj, h⟩ := h
  exact ⟨j, s', by omega, h⟩

theorem Gets.here {s : State} {m : Mem} (hs : s.isFinal = false) : Gets ctx 0 s m m := ⟨0, s, by omega, rfl, hs⟩

theorem run_stmt {env : Env} {f : Nat} {s : Stmt} {m m1 : Mem} {o : Outcome} (h : execStmt ctx env f s none m = .ok (o, m1))
    (k : Cont) : ∃ a, run ctx a (.stmt env s none k) m = .ok (.out o k, m1) :=
  (((simAll (ctx := ctx) f).stmt env s none k) m).1 _ _ h

theorem run_rv {env : Env} {f : Nat} {e : Expr} {m m1 : Mem} {v : Value} (h : evalRv ctx env f e m = .ok (v, m1))
    (k : Cont) : ∃ a, run ctx a (.rv env e k) m = .ok (.retRv v k, m1) :=
  (((simAll (ctx := ctx) f).rv env e k) m).1 _ _ h

theorem run_args {env : Env} {f : Nat} {es : List Expr} {m m1 : Mem} {vs : List Value} (h : evalArgs ctx env f es m = .ok (vs, m1))
    (k : Cont) : ∃ a, run ctx a (.args env es k) m = .ok (.retArgs vs k, m1) :=
  (((simAll (ctx := ctx) f).args env es k) m).1 _ _ h

theorem act_eq {α : Type} {x : Act α} {m m1 : Mem} {a : α} (h : act x m = .ok (a, m1)) : x m = .ok (a, m1) := by
  unfold act at h
  cases hx : x m with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; cases h; rfl

theorem step_truth {β : Type} {v : Value} {m0 m1 : Mem} {t : Bool} {d : Bool → β} (h : act (truth v) m0 = .ok (t, m1)) :
    (truth v >>= fun b => (pure (d b) : Act β)) m0 = .ok (d t, m1) := by
  rw [Act_bind_apply, act_eq h]
  rfl

/-- The turns of a `for` statement. -/
theorem Turns.for {env : Env} {c st : Option Expr} {b : Stmt} {n : Nat} {m m' : Mem} (h : Turns ctx env c st b n m m')
    (k : Cont) : Gets ctx n (.stmt env (.for c st b) none k) m m' := by
  induction h with
  | zero => exact .here rfl
  | @next n m m1 f o m2 m3 m' hc hb ho hs _ ih =>
    have body : Gets ctx n (.stmt env b none (.forF env c st b :: k)) m1 m' := by
      obtain ⟨a, ha⟩ := run_stmt hb (.forF env c st b :: k)
      refine .after ha (n := n) ?_ (by omega)
      cases st with
      | none =>
        cases hs
        refine (Gets.step (n := n) rfl ?_ ih).mono (by omega)
        rcases ho with rfl | rfl <;> rfl
      | some e =>
        obtain ⟨g, v, hv⟩ := hs
        obtain ⟨a2, ha2⟩ := run_rv hv (.forStepF env c (some e) b :: k)
        refine (Gets.step (n := n) (s1 := .rv env e (.forStepF env c (some e) b :: k)) (m1 := m2) rfl ?_ ?_).mono (by omega)
        · rcases ho with rfl | rfl <;> rfl
        · exact .after ha2 ((Gets.step (n := n) rfl rfl ih).mono (Nat.le_succ n)) (by omega)
    cases c with
    | none =>
      cases hc
      exact .step rfl rfl body
    | some e =>
      obtain ⟨g, v, m0, hv, ht⟩ := hc
      obtain ⟨a, ha⟩ := run_rv hv (.forCondF env e st b :: k)
      refine .step (s1 := .rv env e (.forCondF env e st b :: k)) (m1 := m) rfl rfl ?_
      refine .after ha ((Gets.step (n := n) (m1 := m1) rfl ?_ body).mono (Nat.le_succ n)) (by omega)
      exact step_truth ht

/-- The turns of a `while` statement. -/
theorem Turns.while {env : Env} {e : Expr} {b : Stmt} {n : Nat} {m m' : Mem} (h : Turns ctx env (some e) none b n m m')
    (k : Cont) : Gets ctx n (.stmt env (.while e b) none k) m m' := by
  generalize hc : some e = c at h
  generalize hs : (none : Option Expr) = st at h
  induction h with
  | zero => exact .here rfl
  | @next n m m1 f o m2 m3 m' hg hb ho hst _ ih =>
    subst hc hs
    cases hst
    obtain ⟨g, v, m0, hv, ht⟩ := hg
    obtain ⟨a, ha⟩ := run_rv hv (.whileCondF env e b :: k)
    refine .step (s1 := .rv env e (.whileCondF env e b :: k)) (m1 := m) rfl rfl ?_
    have hs1 : Machine.step ctx (.retRv v (.whileCondF env e b :: k)) m0 =
        .ok (.stmt env b none (.whileF env e b :: k), m1) := step_truth ht
    refine .after ha ((Gets.step (n := n) rfl hs1 ?_).mono (Nat.le_succ n)) (by omega)
    obtain ⟨a2, ha2⟩ := run_stmt hb (.whileF env e b :: k)
    refine .after ha2 ((Gets.step (n := n) rfl ?_ ih).mono (Nat.le_succ n)) (by omega)
    rcases ho with rfl | rfl <;> rfl

/-- The turns of a `do` statement, from where its controlling expression is evaluated. -/
theorem Turns.doWhile {env : Env} {e : Expr} {b : Stmt} {n : Nat} {m m' : Mem} (h : Turns ctx env (some e) none b n m m')
    (k : Cont) : Gets ctx n (.rv env e (.doWhileCondF env b e :: k)) m m' := by
  generalize hc : some e = c at h
  generalize hs : (none : Option Expr) = st at h
  induction h with
  | zero => exact .here rfl
  | @next n m m1 f o m2 m3 m' hg hb ho hst _ ih =>
    subst hc hs
    cases hst
    obtain ⟨g, v, m0, hv, ht⟩ := hg
    obtain ⟨a, ha⟩ := run_rv hv (.doWhileCondF env b e :: k)
    have hs1 : Machine.step ctx (.retRv v (.doWhileCondF env b e :: k)) m0 =
        .ok (.stmt env (.doWhile b e) none k, m1) := step_truth ht
    refine .after ha (.step (n := n) rfl hs1 ?_) (by omega)
    obtain ⟨a2, ha2⟩ := run_stmt hb (.doWhileF env b e :: k)
    refine (Gets.step (n := n) (s1 := .stmt env b none (.doWhileF env b e :: k)) (m1 := m1) rfl rfl ?_).mono (Nat.le_succ n)
    refine .after ha2 ((Gets.step (n := n) rfl ?_ ih).mono (Nat.le_succ n)) (by omega)
    rcases ho with rfl | rfl <;> rfl

/-- A `do` statement gets to its controlling expression after its body, and then to its turns. -/
theorem gets_doWhile {env : Env} {c : Expr} {b : Stmt} {f n : Nat} {o : Outcome} {m m1 m' : Mem}
    (h : execStmt ctx env f b none m = .ok (o, m1)) (ho : o = .normal ∨ o = .cont) (ht : Turns ctx env (some c) none b n m1 m')
    (k : Cont) : Gets ctx n (.stmt env (.doWhile b c) none k) m m' := by
  obtain ⟨a, ha⟩ := run_stmt h (.doWhileF env b c :: k)
  refine (Gets.step (n := n) (s1 := .stmt env b none (.doWhileF env b c :: k)) (m1 := m) rfl rfl ?_).mono (Nat.le_succ n)
  refine .after ha ((Gets.step (n := n) rfl ?_ (ht.doWhile k)).mono (Nat.le_succ n)) (by omega)
  rcases ho with rfl | rfl <;> rfl

/-- An `if` statement gets to where the substatement gets that its controlling expression selects. -/
theorem gets_ite {env : Env} {c : Expr} {s1 s2 : Stmt} {t : Bool} {n : Nat} {m m1 m' : Mem} (h : Tests ctx env c t m m1)
    (hg : ∀ k, Gets ctx n (.stmt env (if t then s1 else s2) none k) m1 m') (k : Cont) :
    Gets ctx n (.stmt env (.ite c s1 s2) none k) m m' := by
  obtain ⟨f, v, m0, hv, ht⟩ := h
  obtain ⟨a, ha⟩ := run_rv hv (.iteF env s1 s2 :: .catchF env (.ite c s1 s2) :: k)
  refine (Gets.step (n := n) (s1 := .rv env c (.iteF env s1 s2 :: .catchF env (.ite c s1 s2) :: k)) (m1 := m) rfl rfl ?_).mono
    (Nat.le_succ n)
  refine .after ha ((Gets.step (n := n) (m1 := m1) rfl ?_ (hg (.catchF env (.ite c s1 s2) :: k))).mono (Nat.le_succ n)) (by omega)
  exact step_truth ht

/-- A labeled statement gets to where its statement gets. -/
theorem gets_labeled {env : Env} {l : Label} {s : Stmt} {n : Nat} {m m' : Mem} (hg : ∀ k, Gets ctx n (.stmt env s none k) m m')
    (k : Cont) : Gets ctx n (.stmt env (.labeled l s) none k) m m' :=
  (Gets.step rfl rfl (hg _)).mono (Nat.le_succ _)

/-- A sequence gets to where its first statement gets. -/
theorem gets_left {env : Env} {s1 s2 : Stmt} {n : Nat} {m m' : Mem} (hg : ∀ k, Gets ctx n (.stmt env s1 none k) m m')
    (k : Cont) : Gets ctx n (.stmt env (.seq s1 s2) none k) m m' :=
  (Gets.step rfl rfl (hg _)).mono (Nat.le_succ _)

/-- A sequence whose first statement completes gets to where its second statement gets. -/
theorem gets_right {env : Env} {s1 s2 : Stmt} {f n : Nat} {m m1 m' : Mem} (h : execStmt ctx env f s1 none m = .ok (.normal, m1))
    (hg : ∀ k, Gets ctx n (.stmt env s2 none k) m1 m') (k : Cont) : Gets ctx n (.stmt env (.seq s1 s2) none k) m m' := by
  obtain ⟨a, ha⟩ := run_stmt h _
  exact (Gets.step rfl rfl (.after ha ((Gets.step rfl rfl (hg _)).mono (Nat.le_succ _)) (Nat.le_add_left _ _))).mono
    (Nat.le_succ _)

/-- A block gets to where its body gets. -/
theorem gets_block {env env1 : Env} {ds : List (Ident × CType)} {s : Stmt} {ids : List AllocId} {n : Nat} {m m1 m' : Mem}
    (h : act (allocObjects ctx env ds) m = .ok ((env1, ids), m1)) (hg : ∀ k, Gets ctx n (.stmt env1 s none k) m1 m')
    (k : Cont) : Gets ctx n (.stmt env (.block ds s) none k) m m' := by
  refine (Gets.step (s1 := .stmt env1 s none (.blockF ids :: k)) (m1 := m1) rfl ?_ (hg _)).mono (Nat.le_succ _)
  show (allocObjects ctx _ _ >>= fun r => _) _ = _
  rw [Act_bind_apply, act_eq h]
  rfl

/-- A call gets to where the body of the function gets. -/
theorem gets_enter {fty : CType} {fv : Value} {vs : List Value} {fd : FunDef} {env : Env} {ids : List AllocId} {m m1 m' : Mem}
    {n : Nat} (he : act (enterFun ctx fty fv vs) m = .ok ((fd, env, ids), m1)) (hg : ∀ k, Gets ctx n (.stmt env fd.body none k) m1 m')
    (k : Cont) : Gets ctx n (.call fty fv vs k) m m' := by
  refine (Gets.step (s1 := .stmt env fd.body none (.retF fd ids :: k)) (m1 := m1) rfl ?_ (hg _)).mono (Nat.le_succ _)
  show (enterFun ctx fty fv vs >>= fun r => _) _ = _
  rw [Act_bind_apply, act_eq he]
  rfl

/-- The evaluation of a call gets to where the call gets, after the function designator and the arguments (§6.5.2.2p10). -/
theorem gets_call {env : Env} {fty : CType} {e : Expr} {es : List Expr} {f g n : Nat} {fv : Value} {vs : List Value} {m m1 m2 m' : Mem}
    (h1 : evalRv ctx env f e m = .ok (fv, m1)) (h2 : evalArgs ctx env g es m1 = .ok (vs, m2))
    (hg : ∀ k, Gets ctx n (.call fty fv vs k) m2 m') (k : Cont) : Gets ctx n (.rv env (.call fty e es) k) m m' := by
  obtain ⟨a, ha⟩ := run_rv h1 (.call1F fty env es :: k)
  obtain ⟨b, hb⟩ := run_args h2 (.call2F fty fv :: k)
  refine (Gets.step (n := n) (s1 := .rv env e (.call1F fty env es :: k)) (m1 := m) rfl rfl ?_).mono (Nat.le_succ n)
  refine .after ha ((Gets.step (n := n) (s1 := .args env es (.call2F fty fv :: k)) (m1 := m1) rfl rfl ?_).mono (Nat.le_succ n)) (by omega)
  exact .after hb ((Gets.step (n := n) rfl rfl (hg k)).mono (Nat.le_succ n)) (by omega)

/-- An expression statement gets to where its expression gets. -/
theorem gets_expr {env : Env} {e : Expr} {n : Nat} {m m' : Mem} (hg : ∀ k, Gets ctx n (.rv env e k) m m') (k : Cont) :
    Gets ctx n (.stmt env (.expr e) none k) m m' :=
  (Gets.step rfl rfl (hg _)).mono (Nat.le_succ _)

/-- **The machine gets to each turn of the loop.** -/
theorem LoopAt.gets {env : Env} {s : Stmt} {m m' : Mem} {n : Nat} (h : LoopAt ctx env s m n m') :
    ∀ k : Cont, Gets ctx n (.stmt env s none k) m m' := by
  induction h with
  | «while» h => exact h.while
  | «for» h => exact h.for
  | left _ ih => exact gets_left ih
  | right h _ ih => exact gets_right h ih
  | block h _ ih => exact gets_block h ih
  | doWhile h ho ht => exact gets_doWhile h ho ht
  | ite h _ ih => exact gets_ite h ih
  | labeled _ ih => exact gets_labeled ih
  | call h1 h2 h3 _ ih => exact gets_expr (gets_call h1 h2 (gets_enter h3 ih))

/-- The program calls the function `main` at `p`, whose body comes to a loop and makes `n` turns of it, to the memory `m'`. -/
def LoopCall (ctx : Ctx Stmt) (p : Pointer) (m : Mem) (n : Nat) (m' : Mem) : Prop :=
  ∃ fd env ids m1, act (enterFun ctx mainType (.ptr p) []) m = .ok ((fd, env, ids), m1) ∧ LoopAt ctx env fd.body m1 n m'

theorem LoopCall.gets {p : Pointer} {m m' : Mem} {n : Nat} (h : LoopCall ctx p m n m') :
    Gets ctx n (.call mainType (.ptr p) [] []) m m' := by
  obtain ⟨fd, env, ids, m1, h1, h2⟩ := h
  exact gets_enter h1 h2.gets []

end safecc.C.Machine
