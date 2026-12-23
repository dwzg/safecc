-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Machine

/-!
# The abstract machine agrees with the interpreter

Main result (`Machine.runProgram_iff`): for every result `r` other than
running out of fuel,

  `(∃ fuel, runProgram t p fuel = r) ↔ (∃ steps, Machine.runProgram t p steps = r)`.

So the two semantics give every program the same exit status, the same
undefined behaviour, and the same verdict on non-termination: the machine
runs forever exactly when the interpreter runs out of fuel for every fuel.

## Proof outline

`Sim fuel c s post` relates an interpreter computation `c` (at a given
fuel) to the machine started in state `s`:
* if `c` returns `a`, the machine reaches `post a` with the same memory;
* if `c` faults, the machine faults in the same way;
* if `c` runs out of fuel, the machine takes at least `fuel` steps without
  faulting or finishing.

`simAll` proves `Sim` for every evaluation function, by induction on fuel;
each case composes `Sim` facts for the sub-computations with single machine
steps. The third clause makes the converse direction work: if the machine
finishes in `n` steps, then the interpreter with fuel `n + 1` cannot run
out of fuel, so it returns some result, and since the machine is
deterministic that result is the machine's.
-/

namespace safecc.C.Machine

open Interp

variable (ctx : Ctx Stmt)

/-! ### Runs -/

theorem run_final {s : State} (h : s.isFinal = true) (n : Nat) (m : Mem) :
    run ctx n s m = .ok (s, m) := by
  cases n <;> simp [run, h]

theorem run_step {s s' : State} {m m' : Mem} (hs : s.isFinal = false)
    (h : step ctx s m = .ok (s', m')) (n : Nat) : run ctx (n + 1) s m = run ctx n s' m' := by
  simp [run, hs, h]

theorem run_step_error {s : State} {m : Mem} {f : Fault} (hs : s.isFinal = false)
    (h : step ctx s m = .error f) (n : Nat) : run ctx (n + 1) s m = .error f := by
  simp [run, hs, h]

/-- Runs compose. -/
theorem run_add (a b : Nat) (s : State) (m : Mem) :
    run ctx (a + b) s m =
      (match run ctx a s m with
       | .ok (s', m') => run ctx b s' m'
       | .error f => .error f) := by
  induction a generalizing s m with
  | zero => simp [run]
  | succ a ih =>
    rw [Nat.succ_add]
    cases hf : s.isFinal
    · cases h : step ctx s m with
      | ok p => obtain ⟨s', m'⟩ := p; simp [run, hf, h, ih]
      | error f => simp [run, hf, h]
    · simp [run, hf, run_final ctx hf]

theorem run_add_ok {a b : Nat} {s s' : State} {m m' : Mem}
    (h : run ctx a s m = .ok (s', m')) : run ctx (a + b) s m = run ctx b s' m' := by
  rw [run_add, h]

theorem run_add_error {a b : Nat} {s : State} {m : Mem} {f : Fault}
    (h : run ctx a s m = .error f) : run ctx (a + b) s m = .error f := by
  rw [run_add, h]

/-- A run that ended in a final state or a fault stays there. -/
theorem run_mono_final {a b : Nat} {s F : State} {m m' : Mem} (hF : F.isFinal = true)
    (h : run ctx a s m = .ok (F, m')) (hab : a ≤ b) : run ctx b s m = .ok (F, m') := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [run_add_ok ctx h, run_final ctx hF]

theorem run_mono_error {a b : Nat} {s : State} {m : Mem} {f : Fault}
    (h : run ctx a s m = .error f) (hab : a ≤ b) : run ctx b s m = .error f := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact run_add_error ctx h

/-! ### The simulation judgement -/

theorem act_bind_apply {α β : Type} (x : Act α) (d : α → M β) (m : Mem) :
    (act x >>= d) m =
      (match x m with
       | .ok (a, m') => d a m'
       | .error f => .error f.toStop) := by
  show (do let (a, m') ← act x m; d a m') = _
  simp only [act]
  cases x m <;> rfl

theorem M_bind_apply {α β : Type} (c : M α) (d : α → M β) (m : Mem) :
    (c >>= d) m =
      (match c m with
       | .ok (a, m') => d a m'
       | .error e => .error e) := by
  show (do let (a, m') ← c m; d a m') = _
  cases c m <;> rfl

theorem Act_bind_apply {α β : Type} (x : Act α) (d : α → Act β) (m : Mem) :
    (x >>= d) m =
      (match x m with
       | .ok (a, m') => d a m'
       | .error f => .error f) := by
  show (do let (a, m') ← x m; d a m') = _
  cases x m <;> rfl

/-- `Sim fuel c s post`: the interpreter computation `c` and the machine
started in `s` agree (see the module documentation). -/
def Sim (fuel : Nat) {α : Type} (c : M α) (s : State) (post : α → State) : Prop :=
  ∀ m : Mem,
    (∀ a m', c m = .ok (a, m') → ∃ n, run ctx n s m = .ok (post a, m')) ∧
    (∀ f : Fault, c m = .error f.toStop → ∃ n, run ctx n s m = .error f) ∧
    (c m = .error .outOfFuel →
      ∃ n s' m', fuel ≤ n ∧ run ctx n s m = .ok (s', m') ∧ s'.isFinal = false)

variable {ctx}

theorem Sim.mono {f g : Nat} {α : Type} {c : M α} {s : State} {p : α → State}
    (h : Sim ctx f c s p) (hgf : g ≤ f) : Sim ctx g c s p := by
  intro m
  obtain ⟨h1, h2, h3⟩ := h m
  refine ⟨h1, h2, fun e => ?_⟩
  obtain ⟨n, s', m', hn, hr, hs⟩ := h3 e
  exact ⟨n, s', m', Nat.le_trans hgf hn, hr, hs⟩

theorem sim_pure {f : Nat} {α : Type} {a : α} {s : State} {p : α → State} (h : s = p a) :
    Sim ctx f (pure a) s p := by
  subst h
  intro m
  refine ⟨fun a' m' h => ?_, fun g h => ?_, fun h => ?_⟩
  · cases h; exact ⟨0, rfl⟩
  · cases h
  · cases h

theorem sim_fuel0 {α : Type} {s : State} {p : α → State} (hs : s.isFinal = false) :
    Sim ctx 0 (throw .outOfFuel) s p := by
  intro m
  refine ⟨fun a m' h => ?_, fun g h => ?_, fun _ => ⟨0, s, m, Nat.le_refl _, rfl, hs⟩⟩
  · cases h
  · cases g <;> cases h

theorem sim_bind {f : Nat} {α β : Type} {c : M α} {d : α → M β} {s : State}
    {p : α → State} {q : β → State}
    (hc : Sim ctx f c s p) (hd : ∀ a, Sim ctx f (d a) (p a) q) : Sim ctx f (c >>= d) s q := by
  intro m
  rw [M_bind_apply]
  obtain ⟨hc1, hc2, hc3⟩ := hc m
  cases hcm : c m with
  | error e =>
    refine ⟨fun b m' h => (by cases h), fun g h => ?_, fun h => ?_⟩
    · cases h; exact hc2 g hcm
    · cases h; exact hc3 hcm
  | ok r =>
    obtain ⟨a, m1⟩ := r
    obtain ⟨n1, hn1⟩ := hc1 a m1 hcm
    obtain ⟨hd1, hd2, hd3⟩ := hd a m1
    refine ⟨fun b m' h => ?_, fun g h => ?_, fun h => ?_⟩
    · obtain ⟨n2, hn2⟩ := hd1 b m' h
      exact ⟨n1 + n2, by rw [run_add_ok ctx hn1, hn2]⟩
    · obtain ⟨n2, hn2⟩ := hd2 g h
      exact ⟨n1 + n2, by rw [run_add_ok ctx hn1, hn2]⟩
    · obtain ⟨n2, s', m', hn, hr, hs⟩ := hd3 h
      exact ⟨n1 + n2, s', m', by omega, by rw [run_add_ok ctx hn1, hr], hs⟩

/-- A machine step that changes nothing but the state. -/
theorem sim_pstep {f : Nat} {α : Type} {c : M α} {s s1 : State} {p : α → State}
    (hs : s.isFinal = false) (h : ∀ m, step ctx s m = .ok (s1, m)) (hc : Sim ctx f c s1 p) :
    Sim ctx (f + 1) c s p := by
  intro m
  obtain ⟨h1, h2, h3⟩ := hc m
  refine ⟨fun a m' e => ?_, fun g e => ?_, fun e => ?_⟩
  · obtain ⟨n, hn⟩ := h1 a m' e
    exact ⟨n + 1, by rw [run_step ctx hs (h m), hn]⟩
  · obtain ⟨n, hn⟩ := h2 g e
    exact ⟨n + 1, by rw [run_step ctx hs (h m), hn]⟩
  · obtain ⟨n, s', m', hn, hr, hf⟩ := h3 e
    exact ⟨n + 1, s', m', by omega, by rw [run_step ctx hs (h m), hr], hf⟩

theorem sim_pstep0 {f : Nat} {α : Type} {c : M α} {s s1 : State} {p : α → State}
    (hs : s.isFinal = false) (h : ∀ m, step ctx s m = .ok (s1, m)) (hc : Sim ctx f c s1 p) :
    Sim ctx f c s p :=
  (sim_pstep hs h hc).mono (Nat.le_succ f)

/-- A machine step that performs the primitive action `x`, as the
interpreter does next. -/
theorem sim_astep {f : Nat} {α β : Type} {x : Act α} {d : α → M β} {s : State}
    {q : α → State} {p : β → State}
    (hs : s.isFinal = false) (h : ∀ m, step ctx s m = (x >>= fun a => pure (q a)) m)
    (hd : ∀ a, Sim ctx f (d a) (q a) p) : Sim ctx (f + 1) (act x >>= d) s p := by
  intro m
  rw [act_bind_apply]
  have hm := h m
  rw [Act_bind_apply] at hm
  cases hx : x m with
  | error g =>
    rw [hx] at hm
    refine ⟨fun b m' e => (by cases e), fun g' e => ?_, fun e => ?_⟩
    · have := Fault.toStop_inj (Except.error.inj e)
      exact ⟨1, by rw [run_step_error ctx hs hm, this]⟩
    · exact absurd (Except.error.inj e) (Fault.toStop_ne_outOfFuel g)
  | ok r =>
    obtain ⟨a, m1⟩ := r
    rw [hx] at hm
    have hm' : step ctx s m = .ok (q a, m1) := hm
    obtain ⟨hd1, hd2, hd3⟩ := hd a m1
    refine ⟨fun b m' e => ?_, fun g e => ?_, fun e => ?_⟩
    · obtain ⟨n, hn⟩ := hd1 b m' e
      exact ⟨n + 1, by rw [run_step ctx hs hm', hn]⟩
    · obtain ⟨n, hn⟩ := hd2 g e
      exact ⟨n + 1, by rw [run_step ctx hs hm', hn]⟩
    · obtain ⟨n, s', m', hn, hr, hf⟩ := hd3 e
      exact ⟨n + 1, s', m', by omega, by rw [run_step ctx hs hm', hr], hf⟩

theorem sim_astep0 {f : Nat} {α β : Type} {x : Act α} {d : α → M β} {s : State}
    {q : α → State} {p : β → State}
    (hs : s.isFinal = false) (h : ∀ m, step ctx s m = (x >>= fun a => pure (q a)) m)
    (hd : ∀ a, Sim ctx f (d a) (q a) p) : Sim ctx f (act x >>= d) s p :=
  (sim_astep hs h hd).mono (Nat.le_succ f)

/-- A machine step that performs the interpreter's last primitive action. -/
theorem sim_act {f : Nat} {α : Type} {x : Act α} {s : State} {p : α → State}
    (hs : s.isFinal = false) (h : ∀ m, step ctx s m = (x >>= fun a => pure (p a)) m) :
    Sim ctx f (act x) s p := by
  have e : act x = (act x >>= pure) := (bind_pure _).symm
  rw [e]
  exact sim_astep0 hs h (fun _ => sim_pure rfl)

/-- Both sides fail in the same way. -/
theorem sim_error {f : Nat} {α : Type} {c : M α} {s : State} {p : α → State} {g : Fault}
    (hs : s.isFinal = false) (h : ∀ m, step ctx s m = .error g)
    (hc : ∀ m, c m = .error g.toStop) : Sim ctx f c s p := by
  intro m
  refine ⟨fun a m' e => ?_, fun g' e => ?_, fun e => ?_⟩
  · rw [hc] at e; cases e
  · rw [hc] at e
    have := Fault.toStop_inj (Except.error.inj e)
    exact ⟨1, by rw [run_step_error ctx hs (h m), this]⟩
  · rw [hc] at e
    exact absurd (Except.error.inj e) (Fault.toStop_ne_outOfFuel g)

/-! ### Simulation of every evaluation function -/

variable (ctx)

/-- The simulation statement for all evaluation functions at one fuel. -/
structure SimAll (fuel : Nat) : Prop where
  lv : ∀ env e k, Sim ctx fuel (evalLv ctx env fuel e) (.lv env e k) (fun p => .retLv p k)
  rv : ∀ env e k, Sim ctx fuel (evalRv ctx env fuel e) (.rv env e k) (fun v => .retRv v k)
  args : ∀ env es k,
    Sim ctx fuel (evalArgs ctx env fuel es) (.args env es k) (fun vs => .retArgs vs k)
  call : ∀ fty fv vs k,
    Sim ctx fuel (callFun ctx fuel fty fv vs) (.call fty fv vs k) (fun v => .retRv v k)
  stmt : ∀ env s tgt k,
    Sim ctx fuel (execStmt ctx env fuel s tgt) (.stmt env s tgt k) (fun o => .out o k)

variable {ctx}

theorem simAll_zero : SimAll ctx 0 :=
  ⟨fun _ _ _ => sim_fuel0 rfl, fun _ _ _ => sim_fuel0 rfl, fun _ _ _ => sim_fuel0 rfl,
   fun _ _ _ _ => sim_fuel0 rfl, fun _ _ _ _ => sim_fuel0 rfl⟩

/-- A pure machine step, determined by unfolding `step`. -/
macro "pstep" : tactic => `(tactic| refine sim_pstep rfl (fun _ => rfl) ?_)
macro "pstep0" : tactic => `(tactic| refine sim_pstep0 rfl (fun _ => rfl) ?_)
macro "astep" : tactic => `(tactic| refine sim_astep rfl (fun _ => rfl) ?_)
macro "astep0" : tactic => `(tactic| refine sim_astep0 rfl (fun _ => rfl) ?_)
macro "fin_act" : tactic => `(tactic| exact sim_act rfl (fun _ => rfl))
macro "fin_err" : tactic => `(tactic| exact sim_error rfl (fun _ => rfl) (fun _ => rfl))

theorem simAll_lv {fuel : Nat} (ih : SimAll ctx fuel) (env : Env) (e : Expr) (k : Cont) :
    Sim ctx (fuel + 1) (evalLv ctx env (fuel + 1) e) (.lv env e k) (fun p => .retLv p k) := by
  cases e with
  | var x => fin_act
  | deref e =>
    pstep
    refine sim_bind (ih.rv env e _) fun v => ?_
    fin_act
  | member e kd tag f =>
    pstep
    refine sim_bind (ih.lv env e _) fun p => ?_
    fin_act
  | _ => fin_err

/-- A binary operator: evaluate the left operand, convert it with a primitive
action, evaluate the right operand, finish with a primitive action. -/
macro "binop_case" ih:term : tactic => `(tactic| (
  pstep
  refine sim_bind (($ih).rv _ _ _) fun _ => ?_
  astep0
  intro _
  refine sim_bind (($ih).rv _ _ _) fun _ => ?_
  fin_act))

theorem simAll_rv {fuel : Nat} (ih : SimAll ctx fuel) (env : Env) (e : Expr) (k : Cont) :
    Sim ctx (fuel + 1) (evalRv ctx env (fuel + 1) e) (.rv env e k) (fun v => .retRv v k) := by
  cases e with
  | intConst ik v => fin_act
  | nullPtr t => pstep; exact sim_pure rfl
  | load t e =>
    pstep
    refine sim_bind (ih.lv env e _) fun _ => ?_
    fin_act
  | addrOf e | decay e =>
    pstep
    refine sim_bind (ih.lv env e _) fun _ => ?_
    pstep0
    exact sim_pure rfl
  | funcAddr f => fin_act
  | unop op ik e | lnot e | cast _ dst e =>
    pstep
    refine sim_bind (ih.rv env e _) fun _ => ?_
    fin_act
  | binop op ik e1 e2 => binop_case ih
  | cmp op ik e1 e2 => binop_case ih
  | ptrCmp op e1 e2 => binop_case ih
  | ptrAdd elem e1 e2 => binop_case ih
  | ptrDiff elem e1 e2 => binop_case ih
  | logAnd e1 e2 =>
    pstep
    refine sim_bind (ih.rv env e1 _) fun _ => ?_
    astep0
    intro b
    cases b
    · exact sim_pure rfl
    · refine sim_bind (ih.rv env e2 _) fun _ => ?_
      fin_act
  | logOr e1 e2 =>
    pstep
    refine sim_bind (ih.rv env e1 _) fun _ => ?_
    astep0
    intro b
    cases b
    · refine sim_bind (ih.rv env e2 _) fun _ => ?_
      fin_act
    · exact sim_pure rfl
  | cond c e1 e2 =>
    pstep
    refine sim_bind (ih.rv env c _) fun _ => ?_
    astep0
    intro b
    exact ih.rv env _ k
  | assign t lhs rhs =>
    pstep
    refine sim_bind (ih.lv env lhs _) fun _ => ?_
    pstep0
    refine sim_bind (ih.rv env rhs _) fun _ => ?_
    fin_act
  | assignOp lk op ck post lhs rhs =>
    pstep
    refine sim_bind (ih.lv env lhs _) fun _ => ?_
    pstep0
    refine sim_bind (ih.rv env rhs _) fun _ => ?_
    astep0
    intro _
    fin_act
  | ptrAssignAdd elem post lhs n =>
    pstep
    refine sim_bind (ih.lv env lhs _) fun _ => ?_
    pstep0
    refine sim_bind (ih.rv env n _) fun _ => ?_
    astep0
    intro _
    fin_act
  | vload ik e =>
    pstep
    refine sim_bind (ih.lv env e _) fun _ => ?_
    fin_act
  | vstore ik lhs rhs =>
    pstep
    refine sim_bind (ih.lv env lhs _) fun _ => ?_
    pstep0
    refine sim_bind (ih.rv env rhs _) fun _ => ?_
    fin_act
  | comma e1 e2 =>
    pstep
    refine sim_bind (ih.rv env e1 _) fun _ => ?_
    pstep0
    exact ih.rv env e2 k
  | call fty f as =>
    pstep
    refine sim_bind (ih.rv env f _) fun fv => ?_
    pstep0
    refine sim_bind (ih.args env as _) fun vs => ?_
    pstep0
    exact ih.call fty fv vs k
  | var _ | deref _ | member _ _ _ _ => fin_err

theorem simAll_args {fuel : Nat} (ih : SimAll ctx fuel) (env : Env) (es : List Expr) (k : Cont) :
    Sim ctx (fuel + 1) (evalArgs ctx env (fuel + 1) es) (.args env es k)
      (fun vs => .retArgs vs k) := by
  cases es with
  | nil => pstep; exact sim_pure rfl
  | cons e es =>
    pstep
    refine sim_bind (ih.rv env e _) fun _ => ?_
    pstep0
    refine sim_bind (ih.args env es _) fun _ => ?_
    pstep0
    exact sim_pure rfl

theorem simAll_call {fuel : Nat} (ih : SimAll ctx fuel) (fty : CType) (fv : Value)
    (vs : List Value) (k : Cont) :
    Sim ctx (fuel + 1) (callFun ctx (fuel + 1) fty fv vs) (.call fty fv vs k)
      (fun v => .retRv v k) := by
  astep
  intro r
  refine sim_bind (ih.stmt _ _ _ _) fun _ => ?_
  fin_act

theorem sim_ite {f : Nat} {α : Type} {b : Bool} {c1 c2 : M α} {s1 s2 : State} {p : α → State}
    (h1 : b = true → Sim ctx f c1 s1 p) (h2 : b = false → Sim ctx f c2 s2 p) :
    Sim ctx f (if b then c1 else c2) (if b then s1 else s2) p := by
  cases b
  · exact h2 rfl
  · exact h1 rfl

/-- The `goto` handler at the end of every statement, for a statement that
never catches (the machine pushes no frame). -/
macro "nocatch" k:term : tactic => `(tactic|
  refine sim_bind (p := fun o => State.out o $k) ?_ (fun o => by cases o <;> exact sim_pure rfl))

/-- The same for a statement that catches: the machine has pushed `catchF`. -/
macro "catching" ih:term "," fr:term : tactic => `(tactic|
  refine sim_bind (p := fun o => State.out o $fr) ?_ (fun o => by
    cases o <;> (pstep0; first
      | exact sim_pure rfl
      | exact sim_ite (fun _ => ($ih).stmt _ _ _ _) (fun _ => sim_pure rfl))))

/-- After a loop body: `normal` and `continue` start the next iteration
(`next`), `break` ends the loop, other outcomes propagate. -/
theorem sim_loop_end {fuel : Nat} {k : Cont} {fr : Frame} {o : Outcome} {next : M Outcome}
    {sNext : State}
    (hn : step ctx (.out .normal (fr :: k)) = pure sNext)
    (hc : step ctx (.out .cont (fr :: k)) = pure sNext)
    (hb : step ctx (.out .brk (fr :: k)) = pure (.out .normal k))
    (hr : ∀ v, step ctx (.out (.ret v) (fr :: k)) = pure (.out (.ret v) k))
    (hg : ∀ l, step ctx (.out (.goto l) (fr :: k)) = pure (.out (.goto l) k))
    (hnext : Sim ctx fuel next sNext (fun o => .out o k)) :
    Sim ctx fuel (match o with
        | .normal | .cont => next
        | .brk => pure .normal
        | o => pure o) (.out o (fr :: k)) (fun o => .out o k) := by
  cases o with
  | normal => exact sim_pstep0 rfl (fun m => by rw [hn]; rfl) hnext
  | cont => exact sim_pstep0 rfl (fun m => by rw [hc]; rfl) hnext
  | brk => exact sim_pstep0 rfl (fun m => by rw [hb]; rfl) (sim_pure rfl)
  | ret v => exact sim_pstep0 rfl (fun m => by rw [hr]; rfl) (sim_pure rfl)
  | goto l => exact sim_pstep0 rfl (fun m => by rw [hg]; rfl) (sim_pure rfl)

theorem simAll_stmt {fuel : Nat} (ih : SimAll ctx fuel) (env : Env) (s : Stmt)
    (tgt : Option Label) (k : Cont) :
    Sim ctx (fuel + 1) (execStmt ctx env (fuel + 1) s tgt) (.stmt env s tgt k)
      (fun o => .out o k) := by
  cases s with
  | skip =>
    cases tgt with
    | none => nocatch k; pstep; exact sim_pure rfl
    | some l => fin_err
  | expr e =>
    cases tgt with
    | none =>
      nocatch k
      pstep
      refine sim_bind (ih.rv env e _) fun _ => ?_
      pstep0
      exact sim_pure rfl
    | some l => fin_err
  | seq s1 s2 =>
    cases tgt with
    | none =>
      pstep
      catching ih, Frame.catchF env (.seq s1 s2) :: k
      refine sim_bind (ih.stmt env s1 none _) fun o => ?_
      cases o with
      | normal => pstep0; exact ih.stmt env s2 none _
      | _ => pstep0; exact sim_pure rfl
    | some l =>
      pstep
      catching ih, Frame.catchF env (.seq s1 s2) :: k
      refine sim_ite (fun _ => ?_) (fun _ => ih.stmt env s2 _ _)
      refine sim_bind (ih.stmt env s1 _ _) fun o => ?_
      cases o with
      | normal => pstep0; exact ih.stmt env s2 none _
      | _ => pstep0; exact sim_pure rfl
  | ite c s1 s2 =>
    cases tgt with
    | none =>
      pstep
      catching ih, Frame.catchF env (.ite c s1 s2) :: k
      refine sim_bind (ih.rv env c _) fun _ => ?_
      astep0
      intro b
      exact ih.stmt env _ none _
    | some l =>
      pstep
      catching ih, Frame.catchF env (.ite c s1 s2) :: k
      exact ih.stmt env _ _ _
  | «while» c body =>
    nocatch k
    cases tgt with
    | none =>
      pstep
      refine sim_bind (ih.rv env c _) fun _ => ?_
      astep0
      intro b
      cases b
      · exact sim_pure rfl
      · refine sim_bind (ih.stmt env body none _) fun o => ?_
        exact sim_loop_end rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (ih.stmt env _ none k)
    | some l =>
      pstep
      refine sim_bind (ih.stmt env body _ _) fun o => ?_
      exact sim_loop_end rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (ih.stmt env _ none k)
  | doWhile body c =>
    nocatch k
    pstep
    refine sim_bind (ih.stmt env body tgt _) fun o => ?_
    refine sim_loop_end rfl rfl rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine sim_bind (ih.rv env c _) fun _ => ?_
    astep0
    intro b
    cases b
    · exact sim_pure rfl
    · exact ih.stmt env _ none k
  | «for» cond st body =>
    nocatch k
    have rest : ∀ tgt, Sim ctx fuel (do
        let o ← execStmt ctx env fuel body tgt
        match o with
        | .normal | .cont =>
          match st with
          | some e => do
            let _ ← evalRv ctx env fuel e
            execStmt ctx env fuel (.for cond st body) none
          | none => execStmt ctx env fuel (.for cond st body) none
        | .brk => pure .normal
        | o => pure o) (.stmt env body tgt (.forF env cond st body :: k))
          (fun o => .out o k) := by
      intro tgt
      refine sim_bind (ih.stmt env body tgt _) fun o => ?_
      cases st with
      | none => exact sim_loop_end rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (ih.stmt env _ none k)
      | some e =>
        refine sim_loop_end rfl rfl rfl (fun _ => rfl) (fun _ => rfl) ?_
        refine sim_bind (ih.rv env e _) fun _ => ?_
        pstep0
        exact ih.stmt env _ none k
    cases cond with
    | none => cases tgt <;> (pstep; exact rest _)
    | some c =>
      cases tgt with
      | none =>
        pstep
        refine sim_bind (ih.rv env c _) fun _ => ?_
        astep0
        intro b
        cases b
        · exact sim_pure rfl
        · exact rest none
      | some l => pstep; exact rest _
  | «break» =>
    cases tgt with
    | none => nocatch k; pstep; exact sim_pure rfl
    | some l => fin_err
  | «continue» =>
    cases tgt with
    | none => nocatch k; pstep; exact sim_pure rfl
    | some l => fin_err
  | «return» e =>
    cases tgt with
    | none =>
      nocatch k
      cases e with
      | none => pstep; exact sim_pure rfl
      | some e =>
        pstep
        refine sim_bind (ih.rv env e _) fun _ => ?_
        pstep0
        exact sim_pure rfl
    | some l => cases e <;> fin_err
  | block decls body =>
    nocatch k
    astep
    intro r
    refine sim_bind (ih.stmt _ body tgt _) fun o => ?_
    astep0
    intro _
    exact sim_pure rfl
  | labeled l s =>
    cases tgt with
    | none =>
      pstep
      catching ih, Frame.catchF env (.labeled l s) :: k
      exact ih.stmt env s none _
    | some l' =>
      pstep
      catching ih, Frame.catchF env (.labeled l s) :: k
      exact ih.stmt env s _ _
  | switch ik e body =>
    nocatch k
    cases tgt with
    | none =>
      pstep
      refine sim_bind (ih.rv env e _) fun _ => ?_
      astep0
      intro t
      cases t with
      | none => exact sim_pure rfl
      | some l =>
        refine sim_bind (ih.stmt env body _ _) fun o => ?_
        cases o <;> (pstep0; exact sim_pure rfl)
    | some l =>
      pstep
      refine sim_bind (ih.stmt env body _ _) fun o => ?_
      cases o <;> (pstep0; exact sim_pure rfl)
  | goto l =>
    cases tgt with
    | none => nocatch k; pstep; exact sim_pure rfl
    | some l => fin_err
  | uninit x t =>
    cases tgt with
    | none =>
      nocatch k
      astep
      intro _
      exact sim_pure rfl
    | some l => fin_err

/-- The interpreter and the machine agree at every fuel. -/
theorem simAll : ∀ fuel, SimAll ctx fuel
  | 0 => simAll_zero
  | fuel + 1 =>
    have ih := simAll fuel
    ⟨simAll_lv ih, simAll_rv ih, simAll_args ih, simAll_call ih, simAll_stmt ih⟩

/-! ### Determinism of runs -/

theorem run_final_unique {a b : Nat} {s F G : State} {m m1 m2 : Mem}
    (hF : F.isFinal = true) (hG : G.isFinal = true)
    (ha : run ctx a s m = .ok (F, m1)) (hb : run ctx b s m = .ok (G, m2)) : F = G ∧ m1 = m2 := by
  rcases Nat.le_total a b with h | h
  · rw [run_mono_final ctx hF ha h] at hb; cases hb; exact ⟨rfl, rfl⟩
  · rw [run_mono_final ctx hG hb h] at ha; cases ha; exact ⟨rfl, rfl⟩

theorem run_final_error {a b : Nat} {s F : State} {m m1 : Mem} {f : Fault}
    (hF : F.isFinal = true) (ha : run ctx a s m = .ok (F, m1)) (hb : run ctx b s m = .error f) :
    False := by
  rcases Nat.le_total a b with h | h
  · rw [run_mono_final ctx hF ha h] at hb; cases hb
  · rw [run_mono_error ctx hb h] at ha; cases ha

theorem run_error_unique {a b : Nat} {s : State} {m : Mem} {f g : Fault}
    (ha : run ctx a s m = .error f) (hb : run ctx b s m = .error g) : f = g := by
  rcases Nat.le_total a b with h | h
  · rw [run_mono_error ctx ha h] at hb; cases hb; rfl
  · rw [run_mono_error ctx hb h] at ha; cases ha; rfl

/-- A run that keeps going for at least as long as another one that ended
cannot still be in a non-final state. -/
theorem run_ended_longer {a b : Nat} {s s' : State} {m m' : Mem}
    (hb : run ctx b s m = .ok (s', m')) (hs' : s'.isFinal = false) (hab : a ≤ b)
    (ha : (∃ F m1, F.isFinal = true ∧ run ctx a s m = .ok (F, m1)) ∨
      ∃ f, run ctx a s m = .error f) : False := by
  rcases ha with ⟨F, m1, hF, ha⟩ | ⟨f, ha⟩
  · rw [run_mono_final ctx hF ha hab] at hb; cases hb; simp_all
  · rw [run_mono_error ctx ha hab] at hb; cases hb

/-! ### Whole programs -/

theorem State.isFinal_iff {s : State} : s.isFinal = true ↔ ∃ v, s = .retRv v [] := by
  constructor
  · intro h
    cases s with
    | retRv v k => cases k with
      | nil => exact ⟨v, rfl⟩
      | cons _ _ => simp [State.isFinal] at h
    | _ => simp [State.isFinal] at h
  · rintro ⟨v, rfl⟩; rfl

/-- Every result of the interpreter other than running out of fuel is also
a result of the machine, with the same final memory (and so the same
observable events). -/
theorem machine_of_interp {t : safecc.Target} {prog : Program} {pf : Platform} {fuel : Nat}
    {r : Except Stop (Value × Mem)} (h : safecc.C.runMain t prog pf fuel = r)
    (hr : r ≠ .error .outOfFuel) : ∃ n, Machine.runMain t prog pf n = r := by
  unfold safecc.C.runMain at h
  unfold Machine.runMain
  rcases hs : startProgram t prog pf with e | ⟨ctx, m, mainPtr⟩
  · rw [hs] at h; exact ⟨0, h⟩
  · rw [hs] at h
    simp only [bind, Except.bind] at h ⊢
    have hsim := (simAll (ctx := ctx) fuel).call mainType (.ptr mainPtr) [] [] m
    rcases hc : callFun ctx fuel mainType (.ptr mainPtr) [] m with e | ⟨v, m'⟩
    · rw [hc] at h
      subst h
      obtain ⟨f, rfl⟩ := Stop.eq_toStop e (fun he => hr (by rw [he]))
      obtain ⟨n, hn⟩ := hsim.2.1 f hc
      exact ⟨n, by simp [hn]⟩
    · rw [hc] at h
      obtain ⟨n, hn⟩ := hsim.1 v m' hc
      exact ⟨n, by simp [hn, ← h]⟩

/-- Every result of the machine other than running out of steps is also a
result of the interpreter (with one more unit of fuel than the machine took
steps), with the same final memory. -/
theorem interp_of_machine {t : safecc.Target} {prog : Program} {pf : Platform} {n : Nat}
    {r : Except Stop (Value × Mem)} (h : Machine.runMain t prog pf n = r)
    (hr : r ≠ .error .outOfFuel) : ∃ fuel, safecc.C.runMain t prog pf fuel = r := by
  unfold Machine.runMain at h
  unfold safecc.C.runMain
  rcases hs : startProgram t prog pf with e | ⟨ctx, m, mainPtr⟩
  · rw [hs] at h; exact ⟨0, h⟩
  · rw [hs] at h
    simp only [bind, Except.bind] at h ⊢
    refine ⟨n + 1, ?_⟩
    have hsim := (simAll (ctx := ctx) (n + 1)).call mainType (.ptr mainPtr) [] [] m
    rcases hrun : run ctx n (.call mainType (.ptr mainPtr) [] []) m with f | ⟨s, m1⟩
    · -- the machine faulted
      rw [hrun] at h
      rcases hc : callFun ctx (n + 1) mainType (.ptr mainPtr) [] m with e | ⟨v, m'⟩
      · by_cases he : e = .outOfFuel
        · subst he
          obtain ⟨n', s', m', hn', hr', hs'⟩ := hsim.2.2 hc
          exact (run_ended_longer hr' hs' (by omega) (Or.inr ⟨f, hrun⟩)).elim
        · obtain ⟨g, rfl⟩ := Stop.eq_toStop e he
          obtain ⟨n', hn'⟩ := hsim.2.1 g hc
          have := run_error_unique hrun hn'
          subst this
          exact h
      · obtain ⟨n', hn'⟩ := hsim.1 v m' hc
        exact (run_final_error rfl hn' hrun).elim
    · rw [hrun] at h
      cases hfin : s.isFinal
      · -- not final: the machine's result is `outOfFuel`, which is excluded
        exfalso
        apply hr
        rw [← h]
        cases s with
        | retRv v k => cases k with
          | nil => simp [State.isFinal] at hfin
          | cons _ _ => rfl
        | _ => rfl
      · obtain ⟨v, rfl⟩ := State.isFinal_iff.mp hfin
        rcases hc : callFun ctx (n + 1) mainType (.ptr mainPtr) [] m with e | ⟨v', m'⟩
        · by_cases he : e = .outOfFuel
          · subst he
            obtain ⟨n', s', m', hn', hr', hs'⟩ := hsim.2.2 hc
            exact (run_ended_longer hr' hs' (by omega) (Or.inl ⟨_, m1, rfl, hrun⟩)).elim
          · obtain ⟨g, rfl⟩ := Stop.eq_toStop e he
            obtain ⟨n', hn'⟩ := hsim.2.1 g hc
            exact (run_final_error rfl hrun hn').elim
        · obtain ⟨n', hn'⟩ := hsim.1 v' m' hc
          obtain ⟨he, hm⟩ := run_final_unique rfl rfl hrun hn'
          cases he
          subst hm
          exact h

/-- The machine and the interpreter give `main` the same results: return
value, final memory and observable events. -/
theorem runMain_iff (t : safecc.Target) (prog : Program) (pf : Platform)
    (r : Except Stop (Value × Mem)) (hr : r ≠ .error .outOfFuel) :
    (∃ fuel, safecc.C.runMain t prog pf fuel = r) ↔ (∃ n, Machine.runMain t prog pf n = r) :=
  ⟨fun ⟨_, h⟩ => machine_of_interp h hr, fun ⟨_, h⟩ => interp_of_machine h hr⟩

/-- Transfer the agreement to any function of `main`'s result that maps
running out of fuel to running out of fuel. -/
theorem lift_iff {β : Type} (F : Except Stop (Value × Mem) → Except Stop β)
    (hF : F (.error .outOfFuel) = .error .outOfFuel) (t : safecc.Target)
    (prog : Program) (pf : Platform) (r : Except Stop β) (hr : r ≠ .error .outOfFuel) :
    (∃ fuel, F (safecc.C.runMain t prog pf fuel) = r) ↔
      (∃ n, F (Machine.runMain t prog pf n) = r) := by
  constructor
  · rintro ⟨fuel, h⟩
    have hx : safecc.C.runMain t prog pf fuel ≠ .error .outOfFuel :=
      fun e => hr (by rw [← h, e, hF])
    obtain ⟨n, hn⟩ := machine_of_interp rfl hx
    exact ⟨n, by rw [hn, h]⟩
  · rintro ⟨n, h⟩
    have hx : Machine.runMain t prog pf n ≠ .error .outOfFuel :=
      fun e => hr (by rw [← h, e, hF])
    obtain ⟨fuel, hf⟩ := interp_of_machine rfl hx
    exact ⟨fuel, by rw [hf, h]⟩

/-- **The machine and the interpreter agree on exit statuses.** For every
result other than running out of fuel, the interpreter produces it for some
fuel exactly when the machine produces it within some number of steps. -/
theorem runProgram_iff (t : safecc.Target) (prog : Program) (pf : Platform)
    (r : Except Stop Int) (hr : r ≠ .error .outOfFuel) :
    (∃ fuel, safecc.C.runProgram t prog fuel pf = r) ↔
      (∃ n, Machine.runProgram t prog n pf = r) :=
  lift_iff (fun x => do let (v, _) ← x; exitStatus v) rfl t prog pf r hr

/-- **The machine and the interpreter agree on observable behaviour** of
terminating programs: exit status and the sequence of volatile accesses. -/
theorem runTrace_iff (t : safecc.Target) (prog : Program) (pf : Platform)
    (r : Except Stop (Int × List Event)) (hr : r ≠ .error .outOfFuel) :
    (∃ fuel, safecc.C.runTrace t prog pf fuel = r) ↔
      (∃ n, Machine.runTrace t prog pf n = r) :=
  lift_iff (fun x => do let (v, m) ← x; return (← exitStatus v, m.events.reverse)) rfl
    t prog pf r hr

/-- A program runs forever on the machine exactly when the interpreter runs
out of fuel for every fuel. -/
theorem diverges_iff (t : safecc.Target) (prog : Program) (pf : Platform) :
    (∀ fuel, safecc.C.runMain t prog pf fuel = .error .outOfFuel) ↔
      (∀ n, Machine.runMain t prog pf n = .error .outOfFuel) := by
  constructor
  · intro h n
    by_cases hn : Machine.runMain t prog pf n = .error .outOfFuel
    · exact hn
    · obtain ⟨fuel, hf⟩ := interp_of_machine rfl hn
      exact absurd (hf.symm.trans (h fuel)) hn
  · intro h fuel
    by_cases hf : safecc.C.runMain t prog pf fuel = .error .outOfFuel
    · exact hf
    · obtain ⟨n, hn⟩ := machine_of_interp rfl hf
      exact absurd (hn.symm.trans (h n)) hf

end safecc.C.Machine
