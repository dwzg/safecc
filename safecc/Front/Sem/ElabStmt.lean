-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Stmt
import safecc.Front.Sem.ElabAssign
import safecc.C.InterpMono
import safecc.Front.Elab.Stmt

/-!
# The elaborator on statements

The theorem (`elab_stmt`): for a statement of the fragment of
`safecc.Front.Sem.Stmt`, the core statement the elaborator gives ends,
in the core interpreter, for some fuel, with a result exactly when the
statement is related to it by `Exec`: the same way of completing and
the same memory, or the same undefined behaviour. So a statement whose
execution runs forever in the surface semantics runs out of fuel in the
interpreter for every fuel.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : Denv} {ctx : Ctx Stmt} {env : C.Env}

/-! ## The core statements -/

/-- The result of the core interpreter for a result of `Exec`. -/
def coreOut : SRes → Except Stop (Outcome × Mem)
  | .ok .normal m => .ok (.normal, m)
  | .ok .brk m => .ok (.brk, m)
  | .ok .cont m => .ok (.cont, m)
  | .ub u => .error (.ub u)

theorem coreOut_inj {r r' : SRes} (h : coreOut r = coreOut r') : r = r' := by
  cases r with
  | ok o m => cases o <;> cases r' with
    | ok o' m' => cases o' <;> simp [coreOut] at h ⊢ <;> exact h
    | ub u => simp [coreOut] at h
  | ub u => cases r' with
    | ok o' m' => cases o' <;> simp [coreOut] at h
    | ub u' => simp [coreOut] at h ⊢; exact h

theorem coreOut_ne {r : SRes} : coreOut r ≠ .error .outOfFuel := by
  cases r with
  | ok o m => cases o <;> simp [coreOut]
  | ub u => simp [coreOut]

theorem exec_expr (f : Nat) (ce : Expr) (m : Mem) :
    execStmt ctx env (f + 1) (.expr ce) none m =
      match evalRv ctx env f ce m with
      | .ok (_, m') => .ok (.normal, m')
      | .error e => .error e := by
  rw [execStmt]
  cases h : evalRv ctx env f ce m <;>
    simp [h, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

/-- A result that is not a `goto` leaving the statement. -/
def Tame (x : Except Stop (Outcome × Mem)) : Prop := ∀ l m, x ≠ .ok (.goto l, m)

theorem tame_coreOut (r : SRes) : Tame (coreOut r) := by
  intro l m; cases r with
  | ok o m' => cases o <;> simp [coreOut]
  | ub u => simp [coreOut]

theorem tame_error (e : Stop) : Tame (.error e) := by intro l m; simp

/-- The handler of `goto` at the end of `execStmt` passes a tame result on. -/
theorem bind_hnd {x : Except Stop (Outcome × Mem)} (G : Ident → Outcome → M Outcome)
    (h : Tame x) :
    (x.bind fun p => (match p.fst with
        | .goto l => G l p.fst
        | o => pure o) p.snd) = x := by
  rcases x with e | ⟨o, m'⟩
  · rfl
  · cases o with
    | goto l => exact absurd rfl (h l m')
    | _ => rfl

theorem exec_seq (f : Nat) (s1 s2 : Stmt) (m : Mem) (h1 : Tame (execStmt ctx env f s1 none m))
    (h2 : ∀ m', Tame (execStmt ctx env f s2 none m')) :
    execStmt ctx env (f + 1) (.seq s1 s2) none m =
      match execStmt ctx env f s1 none m with
      | .ok (.normal, m') => execStmt ctx env f s2 none m'
      | r => r := by
  rw [execStmt]
  simp only [bind, StateT.bind]
  rcases hx : execStmt ctx env f s1 none m with e | ⟨o, m1⟩
  · rfl
  · rw [hx] at h1
    cases o with
    | normal =>
      exact bind_hnd (fun l o => if (Stmt.seq s1 s2).catches l then
        execStmt ctx env f (.seq s1 s2) (some (.named l)) else pure o) (h2 m1)
    | goto l => exact absurd rfl (h1 l m1)
    | _ => rfl

theorem exec_ite (f : Nat) (c : Expr) (s1 s2 : Stmt) (m : Mem)
    (h1 : ∀ m', Tame (execStmt ctx env f s1 none m'))
    (h2 : ∀ m', Tame (execStmt ctx env f s2 none m')) :
    execStmt ctx env (f + 1) (.ite c s1 s2) none m =
      match evalRv ctx env f c m with
      | .error e => .error e
      | .ok (v, m1) =>
        match Interp.truth v m1 with
        | .error e => .error e.toStop
        | .ok (b, m2) => execStmt ctx env f (if b then s1 else s2) none m2 := by
  rw [execStmt]
  simp only [bind, StateT.bind]
  rcases hx : evalRv ctx env f c m with e | ⟨v, m1⟩
  · rfl
  · simp only [Except.bind, act]
    rcases ht : Interp.truth v m1 with e | ⟨b, m2⟩
    · rfl
    · simp only
      exact bind_hnd (fun l o => if (Stmt.ite c s1 s2).catches l then
        execStmt ctx env f (.ite c s1 s2) (some (.named l)) else pure o)
        (by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> first | exact h1 m2 | exact h2 m2)

theorem exec_while (f : Nat) (c : Expr) (b : Stmt) (m : Mem)
    (h1 : ∀ m', Tame (execStmt ctx env f b none m'))
    (h2 : ∀ m', Tame (execStmt ctx env f (.while c b) none m')) :
    execStmt ctx env (f + 1) (.while c b) none m =
      match evalRv ctx env f c m with
      | .error e => .error e
      | .ok (v, m1) =>
        match Interp.truth v m1 with
        | .error e => .error e.toStop
        | .ok (false, m1') => .ok (.normal, m1')
        | .ok (true, m1') =>
          match execStmt ctx env f b none m1' with
          | .ok (.brk, m2) => .ok (.normal, m2)
          | .ok (.normal, m2) => execStmt ctx env f (.while c b) none m2
          | .ok (.cont, m2) => execStmt ctx env f (.while c b) none m2
          | r => r := by
  rw [execStmt]
  simp only [bind, StateT.bind]
  rcases hx : evalRv ctx env f c m with e | ⟨v, m1⟩
  · rfl
  · simp only [Except.bind, act]
    rcases ht : Interp.truth v m1 with e | ⟨bb, m1'⟩
    · rfl
    · cases bb
      · rfl
      · simp only [↓reduceIte, StateT.bind]
        rcases hb : execStmt ctx env f b none m1' with e | ⟨o, m2⟩
        · rfl
        · have := h1 m1'; rw [hb] at this
          cases o with
          | normal | cont =>
            exact bind_hnd (fun l o => if (Stmt.while c b).catches l then
              execStmt ctx env f (.while c b) (some (.named l)) else pure o) (h2 m2)
          | goto l => exact absurd rfl (this l m2)
          | _ => rfl

theorem exec_skip (f : Nat) (m : Mem) :
    execStmt ctx env (f + 1) .skip none m = .ok (.normal, m) := by
  rw [execStmt]; rfl

theorem exec_break (f : Nat) (m : Mem) :
    execStmt ctx env (f + 1) .break none m = .ok (.brk, m) := by
  rw [execStmt]; rfl

theorem exec_continue (f : Nat) (m : Mem) :
    execStmt ctx env (f + 1) .continue none m = .ok (.cont, m) := by
  rw [execStmt]; rfl

theorem exec_zero (s : Stmt) (m : Mem) : execStmt ctx env 0 s none m = .error .outOfFuel := by
  rw [execStmt]; rfl

/-! ## Agreement -/

/-- The core statement `cs` agrees with the surface relation `P`: every
result `P` gives, `cs` gives with some fuel; and where `cs` does not run
out of fuel, `P` gives a result. -/
structure Agree (ctx : Ctx Stmt) (env : C.Env) (cs : Stmt) (P : Mem → SRes → Prop) : Prop where
  fwd : ∀ m r, P m r → ∃ f, execStmt ctx env f cs none m = coreOut r
  bwd : ∀ f m, execStmt ctx env f cs none m ≠ .error .outOfFuel → ∃ r, P m r

theorem exec_up {cs : Stmt} {f g : Nat} {m : Mem} {r : SRes}
    (h : execStmt ctx env f cs none m = coreOut r) (hfg : f ≤ g) :
    execStmt ctx env g cs none m = coreOut r := by
  rw [execStmt_mono env cs none hfg m (by rw [h]; exact coreOut_ne), h]

/-- What the core statement gives where it does not run out of fuel. -/
theorem Agree.exact {cs : Stmt} {P : Mem → SRes → Prop} (h : Agree ctx env cs P) {f : Nat}
    {m : Mem} (hf : execStmt ctx env f cs none m ≠ .error .outOfFuel) :
    ∃ r, P m r ∧ execStmt ctx env f cs none m = coreOut r := by
  obtain ⟨r, hr⟩ := h.bwd f m hf
  obtain ⟨g, hg⟩ := h.fwd m r hr
  refine ⟨r, hr, ?_⟩
  have e1 := execStmt_mono env cs none (Nat.le_max_left f g) m hf
  have e2 := exec_up (ctx := ctx) (env := env) hg (Nat.le_max_right f g)
  rw [← e1, e2]

theorem Agree.tame {cs : Stmt} {P : Mem → SRes → Prop} (h : Agree ctx env cs P) (f : Nat)
    (m : Mem) : Tame (execStmt ctx env f cs none m) := by
  by_cases hf : execStmt ctx env f cs none m = .error .outOfFuel
  · rw [hf]; exact tame_error _
  · obtain ⟨r, -, e⟩ := h.exact hf
    rw [e]; exact tame_coreOut r

/-- Agreement is the equivalence of the two semantics on every result. -/
theorem Agree.iff {cs : Stmt} {P : Mem → SRes → Prop} (h : Agree ctx env cs P) (m : Mem)
    (r : SRes) : P m r ↔ ∃ f, execStmt ctx env f cs none m = coreOut r := by
  constructor
  · exact h.fwd m r
  · rintro ⟨f, hf⟩
    obtain ⟨r', hr', e⟩ := h.exact (f := f) (m := m) (by rw [hf]; exact coreOut_ne)
    rw [hf] at e
    rw [coreOut_inj e]; exact hr'

/-! ## Expressions in statements -/

theorem Ev.exact' {ce : Expr} {k : IntKind} {r : Mem → Except UB Int} (h : Ev ctx env ce k r)
    {f : Nat} {m : Mem} (hf : evalRv ctx env f ce m ≠ .error .outOfFuel) :
    evalRv ctx env f ce m = coreRes k m (r m) := by
  obtain ⟨N, hN⟩ := h
  rw [← evalRv_mono env ce (Nat.le_max_left f N) m hf, hN _ (Nat.le_max_right f N)]

theorem coreRes_ne {k : IntKind} {m : Mem} {x : Except UB Int} :
    coreRes k m x ≠ .error .outOfFuel := by
  cases x <;> simp [coreRes]

theorem eval_up {ce : Expr} {k : IntKind} {r : Mem → Except UB Int} (h : Ev ctx env ce k r)
    (m : Mem) : ∃ N, ∀ f, N ≤ f → evalRv ctx env f ce m = coreRes k m (r m) := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun f hf => hN f hf m⟩

/-- The memory an evaluation leaves. -/
def effOf : Except Stop (Value × Mem) → Except Stop Mem
  | .ok (_, m') => .ok m'
  | .error e => .error e

/-- The core expression `ce`, evaluated for its side effect, leaves the
memory `g` gives, with enough fuel, or stops with its undefined
behaviour. -/
def DEv (ctx : Ctx Stmt) (env : C.Env) (ce : Expr) (g : Mem → Except UB Mem) : Prop :=
  ∃ N, ∀ f, N ≤ f → ∀ m, effOf (evalRv ctx env f ce m) = (g m).mapError .ub

theorem DEv.exact {ce : Expr} {g : Mem → Except UB Mem} (h : DEv ctx env ce g) {f : Nat}
    {m : Mem} (hf : evalRv ctx env f ce m ≠ .error .outOfFuel) :
    effOf (evalRv ctx env f ce m) = (g m).mapError .ub := by
  obtain ⟨N, hN⟩ := h
  rw [← evalRv_mono env ce (Nat.le_max_left f N) m hf, hN _ (Nat.le_max_right f N)]

theorem DEv.of_ev {ce : Expr} {k : IntKind} {r : Mem → Except UB Int} (h : Ev ctx env ce k r) :
    DEv ctx env ce (fun m => (r m).map fun _ => m) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun f hf m => ?_⟩
  rw [hN f hf m]
  cases hr : r m <;> simp [hr, coreRes, effOf, Except.map, Except.mapError]

theorem DEv.of_ev2 {ce : Expr} {k : IntKind} {r : Mem → Except UB (Int × Mem)}
    (h : Ev2 ctx env ce k r) : DEv ctx env ce (fun m => (r m).map Prod.snd) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun f hf m => ?_⟩
  rw [hN f hf m]
  rcases hr : r m with u | ⟨x, m'⟩ <;> simp [hr, coreRes2, effOf, Except.map, Except.mapError]

/-! ## Statements -/

theorem truth_intv (k : IntKind) (x : Int) (m : Mem) :
    Interp.truth (.int k x) m = .ok (x != 0, m) := rfl

/-- `fuel + 1` for a statement that needs one step more than `f`. -/
theorem fuel_succ {f : Nat} {m : Mem} {cs : Stmt}
    (h : execStmt ctx env f cs none m ≠ .error .outOfFuel) : ∃ g, f = g + 1 := by
  cases f with
  | zero => exact absurd (exec_zero cs m) h
  | succ g => exact ⟨g, rfl⟩

theorem agree_null : Agree ctx env .skip (Exec dm σ · (.expr none)) where
  fwd m r h := by cases h; exact ⟨1, exec_skip 0 m⟩
  bwd _ m _ := ⟨_, .null⟩

theorem agree_break : Agree ctx env .break (Exec dm σ · .break) where
  fwd m r h := by cases h; exact ⟨1, exec_break 0 m⟩
  bwd _ m _ := ⟨_, .brk⟩

theorem agree_continue : Agree ctx env .continue (Exec dm σ · .continue) where
  fwd m r h := by cases h; exact ⟨1, exec_continue 0 m⟩
  bwd _ m _ := ⟨_, .cont⟩

theorem agree_expr {ce : Expr} {e : Ast.Expr} (h : DEv ctx env ce (eff dm σ · e)) :
    Agree ctx env (.expr ce) (Exec dm σ · (.expr (some e))) where
  fwd m r hr := by
    obtain ⟨N, hN⟩ := h
    have hm : effOf (evalRv ctx env N ce m) = (eff dm σ m e).mapError .ub := hN N (Nat.le_refl _) m
    refine ⟨N + 1, ?_⟩
    rw [exec_expr]
    cases hr with
    | expr he =>
      rw [he] at hm
      rcases hv : evalRv ctx env N ce m with _ | ⟨v, m'⟩ <;> rw [hv] at hm <;>
        simp [effOf, Except.mapError] at hm
      subst hm; rfl
    | exprUB he =>
      rw [he] at hm
      rcases hv : evalRv ctx env N ce m with _ | ⟨v, m'⟩ <;> rw [hv] at hm <;>
        simp [effOf, Except.mapError] at hm
      subst hm; rfl
  bwd f m hf := by
    obtain ⟨g, rfl⟩ := fuel_succ hf
    rw [exec_expr] at hf
    have he : evalRv ctx env g ce m ≠ .error .outOfFuel := by
      intro h'; rw [h'] at hf; exact hf rfl
    have := h.exact he
    cases hg : eff dm σ m e with
    | ok m' => exact ⟨_, .expr hg⟩
    | error u => exact ⟨_, .exprUB hg⟩

theorem agree_ite {ce : Expr} {kc : IntKind} {c : Ast.Expr} {ct cf : Stmt}
    {P Q : Mem → SRes → Prop} (hc : Ev ctx env ce kc (val dm σ · c))
    (ht : Agree ctx env ct P) (hf : Agree ctx env cf Q) :
    Agree ctx env (.ite ce ct cf) (fun m r =>
      (val dm σ m c = .ok 0 ∧ Q m r) ∨ (∃ x, val dm σ m c = .ok x ∧ x ≠ 0 ∧ P m r) ∨
        (∃ u, val dm σ m c = .error u ∧ r = .ub u)) where
  fwd m r hr := by
    obtain ⟨N, hN⟩ := eval_up hc m
    rcases hr with ⟨hv, hq⟩ | ⟨x, hv, hx, hp⟩ | ⟨u, hv, rfl⟩
    · obtain ⟨g, hg⟩ := hf.fwd m r hq
      refine ⟨max N g + 1, ?_⟩
      rw [exec_ite _ _ _ _ _ (ht.tame _) (hf.tame _), hN _ (Nat.le_max_left _ _), hv]
      simp only [coreRes, truth_intv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact exec_up hg (Nat.le_max_right _ _)
    · obtain ⟨g, hg⟩ := ht.fwd m r hp
      refine ⟨max N g + 1, ?_⟩
      rw [exec_ite _ _ _ _ _ (ht.tame _) (hf.tame _), hN _ (Nat.le_max_left _ _), hv]
      simp only [coreRes, truth_intv, bne_iff_ne, ne_eq, hx, not_false_eq_true, ↓reduceIte]
      exact exec_up hg (Nat.le_max_right _ _)
    · refine ⟨N + 1, ?_⟩
      rw [exec_ite _ _ _ _ _ (ht.tame _) (hf.tame _), hN _ (Nat.le_refl _), hv]
      rfl
  bwd f m hf' := by
    obtain ⟨g, rfl⟩ := fuel_succ hf'
    rw [exec_ite _ _ _ _ _ (ht.tame _) (hf.tame _)] at hf'
    have he : evalRv ctx env g ce m ≠ .error .outOfFuel := by
      intro h'; rw [h'] at hf'; exact hf' rfl
    rw [hc.exact' he] at hf'
    rcases hv : val dm σ m c with u | x
    · exact ⟨_, .inr (.inr ⟨u, rfl, rfl⟩)⟩
    · rw [hv] at hf'
      simp only [coreRes, truth_intv] at hf'
      by_cases hx : x = 0
      · subst hx
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hf'
        obtain ⟨r, hr, -⟩ := hf.exact hf'
        exact ⟨r, .inl ⟨rfl, hr⟩⟩
      · simp only [bne_iff_ne, ne_eq, hx, not_false_eq_true, ↓reduceIte] at hf'
        obtain ⟨r, hr, -⟩ := ht.exact hf'
        exact ⟨r, .inr (.inl ⟨x, rfl, hx, hr⟩)⟩

theorem Agree.congr {cs : Stmt} {P Q : Mem → SRes → Prop} (h : Agree ctx env cs P)
    (hPQ : ∀ m r, P m r ↔ Q m r) : Agree ctx env cs Q :=
  ⟨fun m r hq => h.fwd m r ((hPQ m r).2 hq),
   fun f m hf => let ⟨r, hr⟩ := h.bwd f m hf; ⟨r, (hPQ m r).1 hr⟩⟩

theorem agree_skip : Agree ctx env .skip (fun m r => r = .ok .normal m) where
  fwd m r h := by subst h; exact ⟨1, exec_skip 0 m⟩
  bwd _ m _ := ⟨_, rfl⟩

theorem while_tame {ce : Expr} {cb : Stmt} {P : Mem → SRes → Prop} (hb : Agree ctx env cb P) :
    ∀ f m, Tame (execStmt ctx env f (.while ce cb) none m)
  | 0, m => by rw [exec_zero]; exact tame_error _
  | f + 1, m => by
    have ih := while_tame (ce := ce) hb f
    rw [exec_while _ _ _ _ (hb.tame _) ih]
    rcases evalRv ctx env f ce m with e | ⟨v, m1⟩
    · exact tame_error _
    · simp only
      rcases Interp.truth v m1 with e | ⟨bb, m1'⟩
      · exact tame_error _
      · cases bb
        · intro l m h; cases h
        · simp only
          have hbt := hb.tame f m1'
          rcases hx : execStmt ctx env f cb none m1' with e | ⟨o, m2⟩
          · exact tame_error _
          · rw [hx] at hbt
            cases o with
            | normal | cont => exact ih m2
            | brk => intro l m h; cases h
            | _ => exact hbt

theorem while_fwd {ce : Expr} {kc : IntKind} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : Ev ctx env ce kc (val dm σ · c)) (hb : Agree ctx env cb (Exec dm σ · b)) :
    ∀ {m st r}, Exec dm σ m st r → st = .while c b →
      ∃ f, execStmt ctx env f (.while ce cb) none m = coreOut r
  | m, _, _, .whileF hv, rfl => by
    obtain ⟨N, hN⟩ := eval_up hc m
    refine ⟨N + 1, ?_⟩
    rw [exec_while _ _ _ _ (hb.tame _) (while_tame hb _), hN _ (Nat.le_refl _), hv]
    rfl
  | m, _, _, .whileUB hv, rfl => by
    obtain ⟨N, hN⟩ := eval_up hc m
    refine ⟨N + 1, ?_⟩
    rw [exec_while _ _ _ _ (hb.tame _) (while_tame hb _), hN _ (Nat.le_refl _), hv]
    rfl
  | m, _, _, .whileBrk (x := x) (m' := m') hv hx hbody, rfl => by
    obtain ⟨N, hN⟩ := eval_up hc m
    obtain ⟨g, hg⟩ := hb.fwd m _ hbody
    refine ⟨max N g + 1, ?_⟩
    rw [exec_while _ _ _ _ (hb.tame _) (while_tame hb _), hN _ (Nat.le_max_left _ _), hv]
    simp only [coreRes, truth_intv, show (x != 0) = true by simpa using hx]
    rw [exec_up hg (Nat.le_max_right _ _)]
    rfl
  | m, _, _, .whileBodyUB (x := x) hv hx hbody, rfl => by
    obtain ⟨N, hN⟩ := eval_up hc m
    obtain ⟨g, hg⟩ := hb.fwd m _ hbody
    refine ⟨max N g + 1, ?_⟩
    rw [exec_while _ _ _ _ (hb.tame _) (while_tame hb _), hN _ (Nat.le_max_left _ _), hv]
    simp only [coreRes, truth_intv, show (x != 0) = true by simpa using hx]
    rw [exec_up hg (Nat.le_max_right _ _)]
    rfl
  | m, _, r, .whileNext (x := x) (o := o) (m' := m') hv hx hbody ho hrest, rfl => by
    obtain ⟨N, hN⟩ := eval_up hc m
    obtain ⟨g, hg⟩ := hb.fwd m _ hbody
    obtain ⟨w, hw⟩ := while_fwd hc hb hrest rfl
    refine ⟨max N (max g w) + 1, ?_⟩
    rw [exec_while _ _ _ _ (hb.tame _) (while_tame hb _), hN _ (Nat.le_max_left _ _), hv]
    simp only [coreRes, truth_intv, show (x != 0) = true by simpa using hx]
    rw [exec_up hg (by omega)]
    cases o with
    | normal => exact exec_up hw (by omega)
    | cont => exact exec_up hw (by omega)
    | brk => exact absurd rfl ho
  | _, _, _, .null, h | _, _, _, .expr _, h | _, _, _, .exprUB _, h | _, _, _, .ifThenT _ _ _, h
  | _, _, _, .ifThenF _, h | _, _, _, .ifThenUB _, h | _, _, _, .ifElseT _ _ _, h
  | _, _, _, .ifElseF _ _, h | _, _, _, .ifElseUB _, h | _, _, _, .brk, h | _, _, _, .cont, h
  | _, _, _, .block _, h | _, _, _, .doBrk _, h | _, _, _, .doBodyUB _, h
  | _, _, _, .doF _ _ _, h | _, _, _, .doCondUB _ _ _, h | _, _, _, .doNext _ _ _ _ _, h
  | _, _, _, .forInit _ _, h | _, _, _, .forInitUB _, h | _, _, _, .forF _, h
  | _, _, _, .forCondUB _, h | _, _, _, .forBrk _ _ _, h | _, _, _, .forBodyUB _ _ _, h
  | _, _, _, .forStepUB _ _ _ _ _, h | _, _, _, .forNext _ _ _ _ _ _, h => by cases h

theorem while_bwd {ce : Expr} {kc : IntKind} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : Ev ctx env ce kc (val dm σ · c)) (hb : Agree ctx env cb (Exec dm σ · b)) :
    ∀ f m, execStmt ctx env f (.while ce cb) none m ≠ .error .outOfFuel →
      ∃ r, Exec dm σ m (.while c b) r
  | 0, m, hf => absurd (exec_zero _ m) hf
  | f + 1, m, hf => by
    rw [exec_while _ _ _ _ (hb.tame _) (while_tame hb _)] at hf
    have he : evalRv ctx env f ce m ≠ .error .outOfFuel := by
      intro h'; rw [h'] at hf; exact hf rfl
    rw [hc.exact' he] at hf
    rcases hv : val dm σ m c with u | x
    · exact ⟨_, .whileUB hv⟩
    · rw [hv] at hf
      simp only [coreRes, truth_intv] at hf
      by_cases hx : x = 0
      · subst hx; exact ⟨_, .whileF hv⟩
      · simp only [show (x != 0) = true by simpa using hx] at hf
        have hbf : execStmt ctx env f cb none m ≠ .error .outOfFuel := by
          intro h'; rw [h'] at hf; exact hf rfl
        obtain ⟨rb, hrb, eb⟩ := hb.exact hbf
        rw [eb] at hf
        rcases rb with ⟨o, m2⟩ | u
        · cases o with
          | brk => exact ⟨_, .whileBrk hv hx hrb⟩
          | normal =>
            obtain ⟨r, hr⟩ := while_bwd hc hb f m2 hf
            exact ⟨r, .whileNext hv hx hrb (by decide) hr⟩
          | cont =>
            obtain ⟨r, hr⟩ := while_bwd hc hb f m2 hf
            exact ⟨r, .whileNext hv hx hrb (by decide) hr⟩
        · exact ⟨_, .whileBodyUB hv hx hrb⟩

theorem agree_while {ce : Expr} {kc : IntKind} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : Ev ctx env ce kc (val dm σ · c)) (hb : Agree ctx env cb (Exec dm σ · b)) :
    Agree ctx env (.while ce cb) (Exec dm σ · (.while c b)) :=
  ⟨fun _ _ h => while_fwd hc hb h rfl, while_bwd hc hb⟩

theorem agree_ifElse {ce : Expr} {kc : IntKind} {c : Ast.Expr} {ct cf : Stmt}
    {t e : Ast.Stmt} (hc : Ev ctx env ce kc (val dm σ · c))
    (ht : Agree ctx env ct (Exec dm σ · t)) (hf : Agree ctx env cf (Exec dm σ · e)) :
    Agree ctx env (.ite ce ct cf) (Exec dm σ · (.ifElse c t e)) := by
  refine (agree_ite hc ht hf).congr fun m r => ⟨?_, ?_⟩
  · rintro (⟨hv, h⟩ | ⟨x, hv, hx, h⟩ | ⟨u, hv, rfl⟩)
    · exact .ifElseF hv h
    · exact .ifElseT hv hx h
    · exact .ifElseUB hv
  · intro h
    cases h with
    | ifElseF hv h => exact .inl ⟨hv, h⟩
    | ifElseT hv hx h => exact .inr (.inl ⟨_, hv, hx, h⟩)
    | ifElseUB hv => exact .inr (.inr ⟨_, hv, rfl⟩)

theorem agree_ifThen {ce : Expr} {kc : IntKind} {c : Ast.Expr} {ct : Stmt} {t : Ast.Stmt}
    (hc : Ev ctx env ce kc (val dm σ · c)) (ht : Agree ctx env ct (Exec dm σ · t)) :
    Agree ctx env (.ite ce ct .skip) (Exec dm σ · (.ifThen c t)) := by
  refine (agree_ite hc ht agree_skip).congr fun m r => ⟨?_, ?_⟩
  · rintro (⟨hv, rfl⟩ | ⟨x, hv, hx, h⟩ | ⟨u, hv, rfl⟩)
    · exact .ifThenF hv
    · exact .ifThenT hv hx h
    · exact .ifThenUB hv
  · intro h
    cases h with
    | ifThenF hv => exact .inl ⟨hv, rfl⟩
    | ifThenT hv hx h => exact .inr (.inl ⟨_, hv, hx, h⟩)
    | ifThenUB hv => exact .inr (.inr ⟨_, hv, rfl⟩)

theorem agree_block {cs : Stmt} {items : List Ast.BlockItem}
    (h : Agree ctx env cs (ExecItems dm σ · items)) :
    Agree ctx env cs (Exec dm σ · (.compound items)) :=
  h.congr fun _ _ => ⟨.block, fun h => by cases h with | block h => exact h⟩

theorem agree_items_nil : Agree ctx env .skip (ExecItems dm σ · []) :=
  agree_skip.congr fun _ _ => ⟨fun h => by subst h; exact .nil, fun h => by cases h; rfl⟩

theorem agree_items_one {cs : Stmt} {l : Nat} {st : Ast.Stmt}
    (h : Agree ctx env cs (Exec dm σ · st)) :
    Agree ctx env cs (ExecItems dm σ · [.stmt l st]) := by
  refine h.congr fun m r => ⟨fun hr => ?_, fun hr => ?_⟩
  · rcases r with ⟨o, m'⟩ | u
    · cases o with
      | normal => exact .next hr .nil
      | brk => exact .stop hr (by intro _ h; cases h)
      | cont => exact .stop hr (by intro _ h; cases h)
    · exact .stop hr (by intro _ h; cases h)
  · cases hr with
    | next h1 h2 => cases h2; exact h1
    | stop h1 _ => exact h1

theorem agree_items_cons {cs cr : Stmt} {l : Nat} {st : Ast.Stmt} {rest : List Ast.BlockItem}
    (h1 : Agree ctx env cs (Exec dm σ · st)) (h2 : Agree ctx env cr (ExecItems dm σ · rest)) :
    Agree ctx env (.seq cs cr) (ExecItems dm σ · (.stmt l st :: rest)) where
  fwd m r hr := by
    cases hr with
    | next ha hb =>
      obtain ⟨g1, e1⟩ := h1.fwd m _ ha
      obtain ⟨g2, e2⟩ := h2.fwd _ r hb
      refine ⟨max g1 g2 + 1, ?_⟩
      rw [exec_seq _ _ _ _ (h1.tame _ _) (h2.tame _), exec_up e1 (Nat.le_max_left _ _)]
      exact exec_up e2 (Nat.le_max_right _ _)
    | stop ha hne =>
      obtain ⟨g1, e1⟩ := h1.fwd m _ ha
      refine ⟨g1 + 1, ?_⟩
      rw [exec_seq _ _ _ _ (h1.tame _ _) (h2.tame _), e1]
      rcases r with ⟨o, m'⟩ | u
      · cases o with
        | normal => exact absurd rfl (hne m')
        | _ => rfl
      · rfl
  bwd f m hf := by
    obtain ⟨g, rfl⟩ := fuel_succ hf
    rw [exec_seq _ _ _ _ (h1.tame _ _) (h2.tame _)] at hf
    have hf1 : execStmt ctx env g cs none m ≠ .error .outOfFuel := by
      intro h'; rw [h'] at hf; exact hf rfl
    obtain ⟨r1, hr1, e1⟩ := h1.exact hf1
    rw [e1] at hf
    rcases r1 with ⟨o, m'⟩ | u
    · cases o with
      | normal =>
        obtain ⟨r, hr⟩ := h2.bwd g m' hf
        exact ⟨r, .next hr1 hr⟩
      | brk => exact ⟨_, .stop hr1 (by intro _ h; cases h)⟩
      | cont => exact ⟨_, .stop hr1 (by intro _ h; cases h)⟩
    · exact ⟨_, .stop hr1 (by intro _ h; cases h)⟩

/-! ## `for` and `do` -/

/-- The controlling expression of a core loop, evaluated and tested; an
absent one is true. -/
def ccond (ctx : Ctx Stmt) (env : C.Env) (f : Nat) : Option Expr → Mem → Except Stop (Bool × Mem)
  | none, m => .ok (true, m)
  | some c, m =>
    match evalRv ctx env f c m with
    | .error e => .error e
    | .ok (v, m1) =>
      match Interp.truth v m1 with
      | .error e => .error e.toStop
      | .ok p => .ok p

/-- The third clause of a core `for`, evaluated for its side effect. -/
def cstep (ctx : Ctx Stmt) (env : C.Env) (f : Nat) : Option Expr → Mem → Except Stop Mem
  | none, m => .ok m
  | some e, m => effOf (evalRv ctx env f e m)

/-- What a core `for` does after its body completes normally or by `continue`. -/
def forNext (ctx : Ctx Stmt) (env : C.Env) (f : Nat) (oc st : Option Expr) (b : Stmt)
    (m : Mem) : Except Stop (Outcome × Mem) :=
  match cstep ctx env f st m with
  | .error e => .error e
  | .ok m' => execStmt ctx env f (.for oc st b) none m'

/-- What a core `do` does after its body completes normally or by `continue`. -/
def doNext (ctx : Ctx Stmt) (env : C.Env) (f : Nat) (b : Stmt) (c : Expr) (m : Mem) :
    Except Stop (Outcome × Mem) :=
  match ccond ctx env f (some c) m with
  | .error e => .error e
  | .ok (false, m') => .ok (.normal, m')
  | .ok (true, m') => execStmt ctx env f (.doWhile b c) none m'

theorem exec_for (f : Nat) (oc st : Option Expr) (b : Stmt) (m : Mem)
    (h1 : ∀ m', Tame (execStmt ctx env f b none m'))
    (h2 : ∀ m', Tame (execStmt ctx env f (.for oc st b) none m')) :
    execStmt ctx env (f + 1) (.for oc st b) none m =
      match ccond ctx env f oc m with
      | .error e => .error e
      | .ok (false, m1) => .ok (.normal, m1)
      | .ok (true, m1) =>
        match execStmt ctx env f b none m1 with
        | .ok (.brk, m2) => .ok (.normal, m2)
        | .ok (.normal, m2) => forNext ctx env f oc st b m2
        | .ok (.cont, m2) => forNext ctx env f oc st b m2
        | r => r := by
  cases oc with
  | none =>
    rw [execStmt.eq_def]
    dsimp only
    simp only [ccond, bind, StateT.bind]
    have := h1 m
    rcases hb : execStmt ctx env f b none m with e | ⟨o, m2⟩
    · rfl
    · rw [hb] at this
      cases o with
      | normal | cont =>
        simp only [Except.bind, forNext, cstep]
        cases st with
        | none =>
          dsimp only
          exact bind_hnd (fun l o => if (Stmt.for none none b).catches l then
            execStmt ctx env f (.for none none b) (some (.named l)) else pure o) (h2 m2)
        | some e =>
          simp only [StateT.bind, effOf]
          rcases hx : evalRv ctx env f e m2 with e' | ⟨v, m3⟩
          · rfl
          · simp only [bind, Except.bind]
            exact bind_hnd (fun l o => if (Stmt.for none (some e) b).catches l then
              execStmt ctx env f (.for none (some e) b) (some (.named l)) else pure o) (h2 m3)
      | goto l => exact absurd rfl (this l m2)
      | _ => rfl
  | some c =>
    rw [execStmt.eq_def]
    dsimp only
    simp only [ccond, bind, StateT.bind, act]
    rcases hx : evalRv ctx env f c m with e | ⟨v, m1⟩
    · rfl
    · simp only [Except.bind]
      rcases ht : Interp.truth v m1 with e | ⟨bb, m1'⟩
      · rfl
      · cases bb
        · rfl
        · simp only [↓reduceIte, StateT.bind]
          have := h1 m1'
          rcases hb : execStmt ctx env f b none m1' with e | ⟨o, m2⟩
          · rfl
          · rw [hb] at this
            cases o with
            | normal | cont =>
              simp only [bind, Except.bind, forNext, cstep]
              cases st with
              | none =>
                dsimp only
                exact bind_hnd (fun l o => if (Stmt.for (some c) none b).catches l then
                  execStmt ctx env f (.for (some c) none b) (some (.named l)) else pure o) (h2 m2)
              | some e =>
                simp only [StateT.bind, effOf]
                rcases hx : evalRv ctx env f e m2 with e' | ⟨v, m3⟩
                · rfl
                · simp only [bind, Except.bind]
                  exact bind_hnd (fun l o => if (Stmt.for (some c) (some e) b).catches l then
                    execStmt ctx env f (.for (some c) (some e) b) (some (.named l)) else pure o) (h2 m3)
            | goto l => exact absurd rfl (this l m2)
            | _ => rfl

theorem exec_do (f : Nat) (b : Stmt) (c : Expr) (m : Mem)
    (h1 : Tame (execStmt ctx env f b none m))
    (h2 : ∀ m', Tame (execStmt ctx env f (.doWhile b c) none m')) :
    execStmt ctx env (f + 1) (.doWhile b c) none m =
      match execStmt ctx env f b none m with
      | .ok (.brk, m2) => .ok (.normal, m2)
      | .ok (.normal, m2) => doNext ctx env f b c m2
      | .ok (.cont, m2) => doNext ctx env f b c m2
      | r => r := by
  rw [execStmt]
  simp only [bind, StateT.bind]
  rcases hb : execStmt ctx env f b none m with e | ⟨o, m2⟩
  · rfl
  · rw [hb] at h1
    cases o with
    | normal | cont =>
      simp only [Except.bind, doNext, ccond, act, StateT.bind]
      rcases hx : evalRv ctx env f c m2 with e | ⟨v, m3⟩
      · rfl
      · simp only [bind, Except.bind]
        rcases ht : Interp.truth v m3 with e | ⟨bb, m4⟩
        · rfl
        · cases bb
          · rfl
          · exact bind_hnd (fun l o => if (Stmt.doWhile b c).catches l then
              execStmt ctx env f (.doWhile b c) (some (.named l)) else pure o) (h2 m4)
    | goto l => exact absurd rfl (h1 l m2)
    | _ => rfl

/-- A tested condition as the core loop gives it. -/
def condRes (m : Mem) : Except UB Int → Except Stop (Bool × Mem)
  | .ok x => .ok (x != 0, m)
  | .error u => .error (.ub u)

/-- The core condition of a loop and the surface one: both absent, or
the core expression has the value of the surface one. -/
inductive CondR (dm : DataModel) (σ : Denv) (ctx : Ctx Stmt) (env : C.Env) :
    Option Expr → Option Ast.Expr → Prop
  | none : CondR dm σ ctx env none none
  | some {ce : Expr} {k : IntKind} {c : Ast.Expr} :
      Ev ctx env ce k (val dm σ · c) → CondR dm σ ctx env (some ce) (some c)

/-- The core third clause of a `for` and the surface one: both absent,
or the core expression has the side effect of the surface one. -/
inductive StepR (dm : DataModel) (σ : Denv) (ctx : Ctx Stmt) (env : C.Env) :
    Option Expr → Option Ast.Expr → Prop
  | none : StepR dm σ ctx env none none
  | some {ce : Expr} {e : Ast.Expr} :
      DEv ctx env ce (eff dm σ · e) → StepR dm σ ctx env (some ce) (some e)

theorem CondR.up {oc : Option Expr} {c : Option Ast.Expr} (h : CondR dm σ ctx env oc c)
    (m : Mem) : ∃ N, ∀ f, N ≤ f → ccond ctx env f oc m = condRes m (condv dm σ m c) := by
  cases h with
  | none => exact ⟨0, fun _ _ => rfl⟩
  | some hc =>
    obtain ⟨N, hN⟩ := eval_up hc m
    refine ⟨N, fun f hf => ?_⟩
    simp only [ccond, hN f hf, condv]
    cases val dm σ m _ <;> rfl

theorem CondR.exact {oc : Option Expr} {c : Option Ast.Expr} (h : CondR dm σ ctx env oc c)
    {f : Nat} {m : Mem} (hf : ccond ctx env f oc m ≠ .error .outOfFuel) :
    ccond ctx env f oc m = condRes m (condv dm σ m c) := by
  cases h with
  | none => rfl
  | @some ce _ _ hc =>
    have he : evalRv ctx env f ce m ≠ .error .outOfFuel := by
      intro h'; simp only [ccond, h'] at hf; exact hf rfl
    simp only [ccond, hc.exact' he, condv]
    cases val dm σ m _ <;> rfl

theorem StepR.up {cs : Option Expr} {st : Option Ast.Expr} (h : StepR dm σ ctx env cs st)
    (m : Mem) : ∃ N, ∀ f, N ≤ f → cstep ctx env f cs m = (stepv dm σ m st).mapError .ub := by
  cases h with
  | none => exact ⟨0, fun _ _ => rfl⟩
  | some hd =>
    obtain ⟨N, hN⟩ := hd
    exact ⟨N, fun f hf => hN f hf m⟩

theorem StepR.exact {cs : Option Expr} {st : Option Ast.Expr} (h : StepR dm σ ctx env cs st)
    {f : Nat} {m : Mem} (hf : cstep ctx env f cs m ≠ .error .outOfFuel) :
    cstep ctx env f cs m = (stepv dm σ m st).mapError .ub := by
  cases h with
  | none => rfl
  | @some ce _ hd =>
    have he : evalRv ctx env f ce m ≠ .error .outOfFuel := by
      intro h'; simp only [cstep, h', effOf] at hf; exact hf rfl
    exact hd.exact he

theorem for_tame {oc cs : Option Expr} {cb : Stmt} {P : Mem → SRes → Prop}
    (hb : Agree ctx env cb P) : ∀ f m, Tame (execStmt ctx env f (.for oc cs cb) none m)
  | 0, m => by rw [exec_zero]; exact tame_error _
  | f + 1, m => by
    have ih := for_tame (oc := oc) (cs := cs) hb f
    rw [exec_for _ _ _ _ _ (hb.tame _) ih]
    rcases ccond ctx env f oc m with e | ⟨bb, m1⟩
    · exact tame_error _
    · cases bb
      · intro l m h; cases h
      · simp only
        have hbt := hb.tame f m1
        rcases hx : execStmt ctx env f cb none m1 with e | ⟨o, m2⟩
        · exact tame_error _
        · rw [hx] at hbt
          have hn : Tame (forNext ctx env f oc cs cb m2) := by
            unfold forNext
            rcases cstep ctx env f cs m2 with e | m3
            · exact tame_error _
            · exact ih m3
          cases o with
          | normal | cont => exact hn
          | brk => intro l m h; cases h
          | _ => exact hbt

theorem for_fwd {oc cs : Option Expr} {c st : Option Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondR dm σ ctx env oc c) (hs : StepR dm σ ctx env cs st)
    (hb : Agree ctx env cb (Exec dm σ · b)) :
    ∀ {m s r}, Exec dm σ m s r → s = .for none c st b →
      ∃ f, execStmt ctx env f (.for oc cs cb) none m = coreOut r
  | m, _, _, .forF hv, rfl => by
    obtain ⟨N, hN⟩ := hc.up m
    refine ⟨N + 1, ?_⟩
    rw [exec_for _ _ _ _ _ (hb.tame _) (for_tame hb _), hN _ (Nat.le_refl _), hv]
    rfl
  | m, _, _, .forCondUB hv, rfl => by
    obtain ⟨N, hN⟩ := hc.up m
    refine ⟨N + 1, ?_⟩
    rw [exec_for _ _ _ _ _ (hb.tame _) (for_tame hb _), hN _ (Nat.le_refl _), hv]
    rfl
  | m, _, _, .forBrk (x := x) hv hx hbody, rfl => by
    obtain ⟨N, hN⟩ := hc.up m
    obtain ⟨g, hg⟩ := hb.fwd m _ hbody
    refine ⟨max N g + 1, ?_⟩
    rw [exec_for _ _ _ _ _ (hb.tame _) (for_tame hb _), hN _ (Nat.le_max_left _ _), hv]
    simp only [condRes, show (x != 0) = true by simpa using hx]
    rw [exec_up hg (Nat.le_max_right _ _)]
    rfl
  | m, _, _, .forBodyUB (x := x) hv hx hbody, rfl => by
    obtain ⟨N, hN⟩ := hc.up m
    obtain ⟨g, hg⟩ := hb.fwd m _ hbody
    refine ⟨max N g + 1, ?_⟩
    rw [exec_for _ _ _ _ _ (hb.tame _) (for_tame hb _), hN _ (Nat.le_max_left _ _), hv]
    simp only [condRes, show (x != 0) = true by simpa using hx]
    rw [exec_up hg (Nat.le_max_right _ _)]
    rfl
  | m, _, _, .forStepUB (x := x) (o := o) (m' := m') hv hx hbody ho hst, rfl => by
    obtain ⟨N, hN⟩ := hc.up m
    obtain ⟨g, hg⟩ := hb.fwd m _ hbody
    obtain ⟨S, hS⟩ := hs.up m'
    refine ⟨max N (max g S) + 1, ?_⟩
    rw [exec_for _ _ _ _ _ (hb.tame _) (for_tame hb _), hN _ (by omega), hv]
    simp only [condRes, show (x != 0) = true by simpa using hx]
    rw [exec_up hg (by omega)]
    cases o with
    | normal | cont =>
      simp only [coreOut, forNext]
      rw [hS _ (by omega), hst]
      rfl
    | brk => exact absurd rfl ho
  | m, _, r, .forNext (x := x) (o := o) (m' := m') (m'' := m'') hv hx hbody ho hst hrest, rfl => by
    obtain ⟨N, hN⟩ := hc.up m
    obtain ⟨g, hg⟩ := hb.fwd m _ hbody
    obtain ⟨S, hS⟩ := hs.up m'
    obtain ⟨w, hw⟩ := for_fwd hc hs hb hrest rfl
    refine ⟨max N (max g (max S w)) + 1, ?_⟩
    rw [exec_for _ _ _ _ _ (hb.tame _) (for_tame hb _), hN _ (by omega), hv]
    simp only [condRes, show (x != 0) = true by simpa using hx]
    rw [exec_up hg (by omega)]
    cases o with
    | normal | cont =>
      simp only [coreOut, forNext]
      rw [hS _ (by omega), hst]
      exact exec_up hw (by omega)
    | brk => exact absurd rfl ho
  | _, _, _, .null, h | _, _, _, .expr _, h | _, _, _, .exprUB _, h | _, _, _, .ifThenT _ _ _, h
  | _, _, _, .ifThenF _, h | _, _, _, .ifThenUB _, h | _, _, _, .ifElseT _ _ _, h
  | _, _, _, .ifElseF _ _, h | _, _, _, .ifElseUB _, h | _, _, _, .brk, h | _, _, _, .cont, h
  | _, _, _, .block _, h | _, _, _, .doBrk _, h | _, _, _, .doBodyUB _, h
  | _, _, _, .doF _ _ _, h | _, _, _, .doCondUB _ _ _, h | _, _, _, .doNext _ _ _ _ _, h
  | _, _, _, .forInit _ _, h | _, _, _, .forInitUB _, h | _, _, _, .whileF _, h
  | _, _, _, .whileUB _, h | _, _, _, .whileBrk _ _ _, h | _, _, _, .whileBodyUB _ _ _, h
  | _, _, _, .whileNext _ _ _ _ _, h => by cases h

theorem for_bwd {oc cs : Option Expr} {c st : Option Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondR dm σ ctx env oc c) (hs : StepR dm σ ctx env cs st)
    (hb : Agree ctx env cb (Exec dm σ · b)) :
    ∀ f m, execStmt ctx env f (.for oc cs cb) none m ≠ .error .outOfFuel →
      ∃ r, Exec dm σ m (.for none c st b) r
  | 0, m, hf => absurd (exec_zero _ m) hf
  | f + 1, m, hf => by
    rw [exec_for _ _ _ _ _ (hb.tame _) (for_tame hb _)] at hf
    have hcf : ccond ctx env f oc m ≠ .error .outOfFuel := by
      intro h'; rw [h'] at hf; exact hf rfl
    rw [hc.exact hcf] at hf
    rcases hv : condv dm σ m c with u | x
    · exact ⟨_, .forCondUB hv⟩
    · rw [hv] at hf
      simp only [condRes] at hf
      by_cases hx : x = 0
      · subst hx; exact ⟨_, .forF hv⟩
      · simp only [show (x != 0) = true by simpa using hx] at hf
        have hbf : execStmt ctx env f cb none m ≠ .error .outOfFuel := by
          intro h'; rw [h'] at hf; exact hf rfl
        obtain ⟨rb, hrb, eb⟩ := hb.exact hbf
        rw [eb] at hf
        rcases rb with ⟨o, m2⟩ | u
        · have step : o ≠ .brk → forNext ctx env f oc cs cb m2 ≠ .error .outOfFuel →
              ∃ r, Exec dm σ m (.for none c st b) r := fun ho hn => by
            unfold forNext at hn
            have hsf : cstep ctx env f cs m2 ≠ .error .outOfFuel := by
              intro h'; rw [h'] at hn; exact hn rfl
            rw [hs.exact hsf] at hn
            rcases hsv : stepv dm σ m2 st with u | m3
            · exact ⟨_, .forStepUB hv hx hrb ho hsv⟩
            · rw [hsv] at hn
              obtain ⟨r, hr⟩ := for_bwd hc hs hb f m3 hn
              exact ⟨r, .forNext hv hx hrb ho hsv hr⟩
          cases o with
          | brk => exact ⟨_, .forBrk hv hx hrb⟩
          | normal => exact step (by decide) hf
          | cont => exact step (by decide) hf
        · exact ⟨_, .forBodyUB hv hx hrb⟩

theorem agree_for_loop {oc cs : Option Expr} {c st : Option Ast.Expr} {cb : Stmt}
    {b : Ast.Stmt} (hc : CondR dm σ ctx env oc c) (hs : StepR dm σ ctx env cs st)
    (hb : Agree ctx env cb (Exec dm σ · b)) :
    Agree ctx env (.for oc cs cb) (Exec dm σ · (.for none c st b)) :=
  ⟨fun _ _ h => for_fwd hc hs hb h rfl, for_bwd hc hs hb⟩

/-- A `for` with a first clause: the core gives the clause as an
expression statement before the loop. -/
theorem agree_for_init {ie : Expr} {i : Ast.Expr} {cl : Stmt} {c st : Option Ast.Expr}
    {b : Ast.Stmt} (hi : DEv ctx env ie (eff dm σ · i))
    (hl : Agree ctx env cl (Exec dm σ · (.for none c st b))) :
    Agree ctx env (.seq (.expr ie) cl) (Exec dm σ · (.for (some i) c st b)) := by
  refine (agree_items_cons (l := 0) (agree_expr hi) (agree_items_one (l := 0) hl)).congr
    fun m r => ⟨fun h => ?_, fun h => ?_⟩
  · cases h with
    | next h1 h2 =>
      cases h1 with
      | expr he =>
        cases h2 with
        | next h3 h4 => cases h4; exact .forInit he h3
        | stop h3 _ => exact .forInit he h3
    | stop h1 hne =>
      cases h1 with
      | expr he => exact absurd rfl (hne _)
      | exprUB he => exact .forInitUB he
  · cases h with
    | forInit he hl' =>
      refine .next (.expr he) ?_
      rcases r with ⟨o, m'⟩ | u
      · cases o with
        | normal => exact .next hl' .nil
        | _ => exact .stop hl' (by intro _ h; cases h)
      · exact .stop hl' (by intro _ h; cases h)
    | forInitUB he => exact .stop (.exprUB he) (by intro _ h; cases h)

theorem do_tame {ce : Expr} {cb : Stmt} {P : Mem → SRes → Prop} (hb : Agree ctx env cb P) :
    ∀ f m, Tame (execStmt ctx env f (.doWhile cb ce) none m)
  | 0, m => by rw [exec_zero]; exact tame_error _
  | f + 1, m => by
    have ih := do_tame (ce := ce) hb f
    rw [exec_do _ _ _ _ (hb.tame _ _) ih]
    have hbt := hb.tame f m
    rcases hx : execStmt ctx env f cb none m with e | ⟨o, m2⟩
    · exact tame_error _
    · rw [hx] at hbt
      have hn : Tame (doNext ctx env f cb ce m2) := by
        unfold doNext
        rcases ccond ctx env f (some ce) m2 with e | ⟨bb, m3⟩
        · exact tame_error _
        · cases bb
          · intro l m h; cases h
          · exact ih m3
      cases o with
      | normal | cont => exact hn
      | brk => intro l m h; cases h
      | _ => exact hbt

theorem do_fwd {ce : Expr} {kc : IntKind} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : Ev ctx env ce kc (val dm σ · c)) (hb : Agree ctx env cb (Exec dm σ · b)) :
    ∀ {m s r}, Exec dm σ m s r → s = .doWhile b c →
      ∃ f, execStmt ctx env f (.doWhile cb ce) none m = coreOut r
  | m, _, _, .doBrk hbody, rfl => by
    obtain ⟨g, hg⟩ := hb.fwd m _ hbody
    refine ⟨g + 1, ?_⟩
    rw [exec_do _ _ _ _ (hb.tame _ _) (do_tame hb _), hg]
    rfl
  | m, _, _, .doBodyUB hbody, rfl => by
    obtain ⟨g, hg⟩ := hb.fwd m _ hbody
    refine ⟨g + 1, ?_⟩
    rw [exec_do _ _ _ _ (hb.tame _ _) (do_tame hb _), hg]
    rfl
  | m, _, _, .doF (o := o) (m' := m') hbody ho hv, rfl => by
    obtain ⟨g, hg⟩ := hb.fwd m _ hbody
    obtain ⟨N, hN⟩ := (CondR.some (dm := dm) (σ := σ) hc).up m'
    refine ⟨max g N + 1, ?_⟩
    rw [exec_do _ _ _ _ (hb.tame _ _) (do_tame hb _), exec_up hg (Nat.le_max_left _ _)]
    cases o with
    | normal | cont =>
      simp only [coreOut, doNext]
      rw [hN _ (Nat.le_max_right _ _)]
      simp only [condv, hv]
      rfl
    | brk => exact absurd rfl ho
  | m, _, _, .doCondUB (o := o) (m' := m') hbody ho hv, rfl => by
    obtain ⟨g, hg⟩ := hb.fwd m _ hbody
    obtain ⟨N, hN⟩ := (CondR.some (dm := dm) (σ := σ) hc).up m'
    refine ⟨max g N + 1, ?_⟩
    rw [exec_do _ _ _ _ (hb.tame _ _) (do_tame hb _), exec_up hg (Nat.le_max_left _ _)]
    cases o with
    | normal | cont =>
      simp only [coreOut, doNext]
      rw [hN _ (Nat.le_max_right _ _)]
      simp only [condv, hv]
      rfl
    | brk => exact absurd rfl ho
  | m, _, r, .doNext (o := o) (m' := m') (x := x) hbody ho hv hx hrest, rfl => by
    obtain ⟨g, hg⟩ := hb.fwd m _ hbody
    obtain ⟨N, hN⟩ := (CondR.some (dm := dm) (σ := σ) hc).up m'
    obtain ⟨w, hw⟩ := do_fwd hc hb hrest rfl
    refine ⟨max g (max N w) + 1, ?_⟩
    rw [exec_do _ _ _ _ (hb.tame _ _) (do_tame hb _), exec_up hg (by omega)]
    cases o with
    | normal | cont =>
      simp only [coreOut, doNext]
      rw [hN _ (by omega)]
      simp only [condv, hv, condRes, show (x != 0) = true by simpa using hx]
      exact exec_up hw (by omega)
    | brk => exact absurd rfl ho
  | _, _, _, .null, h | _, _, _, .expr _, h | _, _, _, .exprUB _, h | _, _, _, .ifThenT _ _ _, h
  | _, _, _, .ifThenF _, h | _, _, _, .ifThenUB _, h | _, _, _, .ifElseT _ _ _, h
  | _, _, _, .ifElseF _ _, h | _, _, _, .ifElseUB _, h | _, _, _, .brk, h | _, _, _, .cont, h
  | _, _, _, .block _, h | _, _, _, .forInit _ _, h | _, _, _, .forInitUB _, h
  | _, _, _, .forF _, h | _, _, _, .forCondUB _, h | _, _, _, .forBrk _ _ _, h
  | _, _, _, .forBodyUB _ _ _, h | _, _, _, .forStepUB _ _ _ _ _, h
  | _, _, _, .forNext _ _ _ _ _ _, h | _, _, _, .whileF _, h | _, _, _, .whileUB _, h
  | _, _, _, .whileBrk _ _ _, h | _, _, _, .whileBodyUB _ _ _, h
  | _, _, _, .whileNext _ _ _ _ _, h => by cases h

theorem do_bwd {ce : Expr} {kc : IntKind} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : Ev ctx env ce kc (val dm σ · c)) (hb : Agree ctx env cb (Exec dm σ · b)) :
    ∀ f m, execStmt ctx env f (.doWhile cb ce) none m ≠ .error .outOfFuel →
      ∃ r, Exec dm σ m (.doWhile b c) r
  | 0, m, hf => absurd (exec_zero _ m) hf
  | f + 1, m, hf => by
    rw [exec_do _ _ _ _ (hb.tame _ _) (do_tame hb _)] at hf
    have hbf : execStmt ctx env f cb none m ≠ .error .outOfFuel := by
      intro h'; rw [h'] at hf; exact hf rfl
    obtain ⟨rb, hrb, eb⟩ := hb.exact hbf
    rw [eb] at hf
    rcases rb with ⟨o, m2⟩ | u
    · have next : o ≠ .brk → doNext ctx env f cb ce m2 ≠ .error .outOfFuel →
          ∃ r, Exec dm σ m (.doWhile b c) r := fun ho hn => by
        unfold doNext at hn
        have hcf : ccond ctx env f (some ce) m2 ≠ .error .outOfFuel := by
          intro h'; rw [h'] at hn; exact hn rfl
        rw [(CondR.some (dm := dm) (σ := σ) hc).exact hcf] at hn
        simp only [condv] at hn
        rcases hv : val dm σ m2 c with u | x
        · exact ⟨_, .doCondUB hrb ho hv⟩
        · rw [hv] at hn
          simp only [condRes] at hn
          by_cases hx : x = 0
          · subst hx; exact ⟨_, .doF hrb ho hv⟩
          · simp only [show (x != 0) = true by simpa using hx] at hn
            obtain ⟨r, hr⟩ := do_bwd hc hb f m2 hn
            exact ⟨r, .doNext hrb ho hv hx hr⟩
      cases o with
      | brk => exact ⟨_, .doBrk hrb⟩
      | normal => exact next (by decide) hf
      | cont => exact next (by decide) hf
    · exact ⟨_, .doBodyUB hrb⟩

theorem agree_do {ce : Expr} {kc : IntKind} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : Ev ctx env ce kc (val dm σ · c)) (hb : Agree ctx env cb (Exec dm σ · b)) :
    Agree ctx env (.doWhile cb ce) (Exec dm σ · (.doWhile b c)) :=
  ⟨fun _ _ h => do_fwd hc hb h rfl, do_bwd hc hb⟩

/-! ## The elaborator -/

/-- The elaborator's state keeps what the theorems depend on: the
identifiers in scope, the data model, and the objects of the blocks. -/
structure Keeps (s s' : Elab.St) : Prop where
  ids : s'.ids = s.ids
  dm : s'.dm = s.dm
  blocks : s'.blocks = s.blocks

theorem Keeps.refl (s : Elab.St) : Keeps s s := ⟨rfl, rfl, rfl⟩

theorem Keeps.trans {s1 s2 s3 : Elab.St} (h1 : Keeps s1 s2) (h2 : Keeps s2 s3) : Keeps s1 s3 :=
  ⟨h2.ids.trans h1.ids, h2.dm.trans h1.dm, h2.blocks.trans h1.blocks⟩

theorem Agrees.keeps {s s' : Elab.St} (h : Agrees dm σ s ctx env) (hk : Keeps s s') :
    Agrees dm σ s' ctx env := h.of_eq hk.ids hk.dm

theorem ty_tyA {e : Ast.Expr} {k : IntKind} (h : ty dm σ e = some k) : tyA dm σ e = none := by
  cases e <;> simp_all [ty, tyA]

theorem elabCond_ok (hs : Sane dm) (hc : ctx.dm = dm) {c : Ast.Expr} {k : IntKind} {w : String}
    {s s' : Elab.St} {ce : Expr} (ha : Agrees dm σ s ctx env) (ht : ty dm σ c = some k)
    (he : elabCond c w s = .ok (ce, s')) :
    Keeps s s' ∧ Ev ctx env ce k (val dm σ · c) := by
  unfold elabCond at he
  simp only [bind, StateT.bind, Except.bind] at he
  obtain ⟨⟨v0, s1⟩, h1, he⟩ := bind_ok.1 he
  obtain ⟨⟨v, s2⟩, h2, he⟩ := bind_ok.1 he
  obtain ⟨tv, -, -, i, d, bl, ev⟩ := elab_int hs hc c _ ha ht h1 h2
  simp only [requireScalar_int tv, truth_int tv] at he
  cases he
  exact ⟨⟨i, d, bl⟩, ev⟩

theorem DEv.congr {ce : Expr} {g g' : Mem → Except UB Mem} (h : DEv ctx env ce g)
    (hg : ∀ m, g m = g' m) : DEv ctx env ce g' := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun f hf m => by rw [hN f hf m, hg m]⟩

theorem elabEffect_ok (hs : Sane dm) (hc : ctx.dm = dm) {e : Ast.Expr} {s s' : Elab.St}
    {ce : Expr} (ha : Agrees dm σ s ctx env) (hok : exprOk dm σ e = true)
    (he : elabEffect e s = .ok (ce, s')) :
    Keeps s s' ∧ DEv ctx env ce (eff dm σ · e) := by
  unfold elabEffect at he
  simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
  obtain ⟨⟨v0, s1⟩, h1, he⟩ := bind_ok.1 he
  rcases h2 : rval v0 s1 with _ | ⟨v, s2⟩ <;> rw [h2] at he <;> cases he
  unfold exprOk at hok
  cases hty : ty dm σ e with
  | some k =>
    obtain ⟨-, -, -, i, d, bl, ev⟩ := elab_int hs hc e _ ha hty h1 h2
    refine ⟨⟨i, d, bl⟩, (DEv.of_ev ev).congr fun m => ?_⟩
    simp [eff, ty_tyA hty]
  | none =>
    rw [hty] at hok
    simp only [Option.isSome_none, Bool.false_or, Option.isSome_iff_exists] at hok
    obtain ⟨k, hk⟩ := hok
    obtain ⟨-, -, i, d, bl, ev⟩ := elab_assign hs hc e _ ha hk h1 h2
    refine ⟨⟨i, d, bl⟩, (DEv.of_ev2 ev).congr fun m => ?_⟩
    simp [eff, hk]

theorem Agrees.push {s s' : Elab.St} (h : Agrees dm σ s ctx env) (hi : s'.ids = [] :: s.ids)
    (hd : s'.dm = s.dm) : Agrees dm σ s' ctx env :=
  have key : ∀ x, ([] :: s.ids).findSome? (·.lookup x) = s.ids.findSome? (·.lookup x) :=
    fun _ => rfl
  ⟨hd.trans h.dm, fun x k p hx => by rw [hi, key]; exact h.obj x k p hx,
    fun x v hx => by rw [hi, key]; exact h.enum x v hx⟩

theorem inBlock_ok {p : E (List Stmt)} {Q : List Stmt → Prop} {s s' : Elab.St} {cs : Stmt}
    (ha : Agrees dm σ s ctx env)
    (hp : ∀ s1 css s2, Agrees dm σ s1 ctx env → p s1 = .ok (css, s2) → Keeps s1 s2 ∧ Q css)
    (h : inBlock p s = .ok (cs, s')) : Keeps s s' ∧ ∃ css, cs = seqs css ∧ Q css := by
  unfold inBlock inScope at h
  simp only [bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
    pure, StateT.pure, Except.pure] at h
  split at h
  · cases h
  rename_i r hr
  split at hr
  · cases hr
  rename_i v heq
  obtain ⟨css, s2⟩ := v
  cases hr
  obtain ⟨⟨i2, d2, b2⟩, hq⟩ := hp _ css s2 (by exact ha.push rfl rfl) heq
  simp only at i2 d2 b2 h
  rw [b2] at h
  simp only [List.head?_cons, StateT.pure, Except.pure, pure] at h
  cases h
  exact ⟨⟨by simp [i2], d2, by simp⟩, css, rfl, hq⟩

theorem inLoop_ok {α : Type} {p : E α} {Q : α → Prop} {s s' : Elab.St} {x : α}
    (ha : Agrees dm σ s ctx env)
    (hp : ∀ s1 x s2, Agrees dm σ s1 ctx env → p s1 = .ok (x, s2) → Keeps s1 s2 ∧ Q x)
    (h : inLoop p s = .ok (x, s')) : Keeps s s' ∧ Q x := by
  unfold inLoop at h
  simp only [bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, pure, StateT.pure, Except.pure] at h
  split at h
  · cases h
  rename_i v heq
  obtain ⟨y, s2⟩ := v
  cases h
  obtain ⟨⟨i2, d2, b2⟩, hq⟩ := hp _ y s2 (by exact ha.of_eq rfl rfl) heq
  exact ⟨⟨i2, d2, b2⟩, hq⟩

/-- A body: a statement in a block of its own. -/
theorem body_ok {n : Nat} {b : Ast.Stmt} {s s' : Elab.St} {cs : Stmt}
    (ha : Agrees dm σ s ctx env)
    (ih : ∀ s1 cs s2, Agrees dm σ s1 ctx env → elabStmt n b s1 = .ok (cs, s2) →
      Keeps s1 s2 ∧ Agree ctx env cs (Exec dm σ · b))
    (h : inBlock (do return [← elabStmt n b]) s = .ok (cs, s')) :
    Keeps s s' ∧ Agree ctx env cs (Exec dm σ · b) := by
  obtain ⟨k, css, rfl, hq⟩ := inBlock_ok (Q := fun css => ∃ c, css = [c] ∧
    Agree ctx env c (Exec dm σ · b)) ha (fun s1 css s2 ha1 hp => by
      simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at hp
      split at hp
      · cases hp
      rename_i v heq
      obtain ⟨c, s3⟩ := v
      cases hp
      obtain ⟨k, hc⟩ := ih s1 c s3 ha1 heq
      exact ⟨k, c, rfl, hc⟩) h
  obtain ⟨c, rfl, hc⟩ := hq
  exact ⟨k, hc⟩

theorem mapM_effect_ok (hs : Sane dm) (hc : ctx.dm = dm) {oi : Option Ast.Expr}
    {s s' : Elab.St} {ci : Option Expr} (ha : Agrees dm σ s ctx env)
    (hok : oi.all (exprOk dm σ) = true) (h : oi.mapM elabEffect s = .ok (ci, s')) :
    Keeps s s' ∧ StepR dm σ ctx env ci oi := by
  cases oi with
  | none =>
    simp only [Option.mapM, pure, StateT.pure, Except.pure] at h
    cases h; exact ⟨Keeps.refl _, .none⟩
  | some e =>
    simp only [Option.all_some] at hok
    simp only [Option.mapM, Functor.map, StateT.map, bind, 
      Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    rename_i v heq
    obtain ⟨ce, s1⟩ := v
    cases h
    obtain ⟨k, hd⟩ := elabEffect_ok hs hc ha hok heq
    exact ⟨k, .some hd⟩

theorem mapM_cond_ok (hs : Sane dm) (hc : ctx.dm = dm) {oc : Option Ast.Expr} {w : String}
    {s s' : Elab.St} {cc : Option Expr} (ha : Agrees dm σ s ctx env)
    (hok : oc.all (fun c => (ty dm σ c).isSome) = true)
    (h : oc.mapM (elabCond · w) s = .ok (cc, s')) :
    Keeps s s' ∧ CondR dm σ ctx env cc oc := by
  cases oc with
  | none =>
    simp only [Option.mapM, pure, StateT.pure, Except.pure] at h
    cases h; exact ⟨Keeps.refl _, .none⟩
  | some c =>
    simp only [Option.all_some, Option.isSome_iff_exists] at hok
    obtain ⟨k, hk⟩ := hok
    simp only [Option.mapM, Functor.map, StateT.map, bind, 
      Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    rename_i v heq
    obtain ⟨ce, s1⟩ := v
    cases h
    obtain ⟨kp, hd⟩ := elabCond_ok hs hc ha hk heq
    exact ⟨kp, .some hd⟩

/-- The claim for statements and block items at one fuel of the
elaborator. -/
def StmtClaim (dm : DataModel) (σ : Denv) (ctx : Ctx Stmt) (env : C.Env) (n : Nat) : Prop :=
  (∀ st s cs s', stmtOk dm σ st = true → Agrees dm σ s ctx env →
    elabStmt n st s = .ok (cs, s') → Keeps s s' ∧ Agree ctx env cs (Exec dm σ · st)) ∧
  (∀ items s css s', itemsOk dm σ items = true → Agrees dm σ s ctx env →
    elabItems n items s = .ok (css, s') →
      Keeps s s' ∧ css.length = items.length ∧ Agree ctx env (seqs css) (ExecItems dm σ · items))

theorem stmtClaim_zero : StmtClaim dm σ ctx env 0 := by
  refine ⟨fun st s cs s' _ _ he => ?_, fun items s css s' _ _ he => ?_⟩
  · rw [elabStmt.eq_def] at he
    simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Except.bind] at he
    split at he <;> cases he
  · rw [elabItems.eq_def] at he
    simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Except.bind] at he
    split at he <;> cases he

theorem stmtClaim_succ (hs : Sane dm) (hc : ctx.dm = dm) {n : Nat}
    (ih : StmtClaim dm σ ctx env n) : StmtClaim dm σ ctx env (n + 1) := by
  refine ⟨fun st s cs s' hok ha he => ?_, fun items s css s' hok ha he => ?_⟩
  · rw [elabStmt.eq_def] at he
    cases st with
    | compound items =>
      simp only [stmtOk] at hok
      dsimp only at he
      obtain ⟨k, css, rfl, -, hq⟩ := inBlock_ok (Q := fun css => css.length = items.length ∧
        Agree ctx env (seqs css) (ExecItems dm σ · items)) ha
        (fun s1 css s2 ha1 hp => let ⟨k, hl, hq⟩ := ih.2 items s1 css s2 hok ha1 hp; ⟨k, hl, hq⟩) he
      exact ⟨k, agree_block hq⟩
    | expr e =>
      dsimp only at he
      cases e with
      | none =>
        simp only [pure, StateT.pure, Except.pure] at he
        cases he; exact ⟨Keeps.refl _, agree_null⟩
      | some e =>
        simp only [stmtOk] at hok
        simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
        split at he
        · cases he
        rename_i v heq
        obtain ⟨ce, s1⟩ := v
        cases he
        obtain ⟨k, hd⟩ := elabEffect_ok hs hc ha hok heq
        exact ⟨k, agree_expr hd⟩
    | ifThen c t =>
      simp only [stmtOk] at hok
      dsimp only at he
      simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hok
      obtain ⟨⟨kc, hkc⟩, hok⟩ := hok
      split at he
      · cases he
      rename_i v heq
      obtain ⟨ce, s1⟩ := v
      obtain ⟨k1, hc1⟩ := elabCond_ok hs hc ha hkc heq
      split at he
      · cases he
      rename_i v heq2
      obtain ⟨ct, s2⟩ := v
      cases he
      obtain ⟨k2, ht⟩ := body_ok (ha.keeps k1)
        (fun s1 cs s2 ha1 hp => ih.1 t s1 cs s2 hok ha1 hp) heq2
      exact ⟨k1.trans k2, agree_ifThen hc1 ht⟩
    | ifElse c t e =>
      simp only [stmtOk] at hok
      dsimp only at he
      simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hok
      obtain ⟨⟨⟨kc, hkc⟩, hokt⟩, hoke⟩ := hok
      split at he
      · cases he
      rename_i v heq
      obtain ⟨ce, s1⟩ := v
      obtain ⟨k1, hc1⟩ := elabCond_ok hs hc ha hkc heq
      split at he
      · cases he
      rename_i v heq2
      obtain ⟨ct, s2⟩ := v
      obtain ⟨k2, ht⟩ := body_ok (ha.keeps k1)
        (fun s1 cs s2 ha1 hp => ih.1 t s1 cs s2 hokt ha1 hp) heq2
      split at he
      · cases he
      rename_i v heq3
      obtain ⟨cf, s3⟩ := v
      cases he
      obtain ⟨k3, hf⟩ := body_ok ((ha.keeps k1).keeps k2)
        (fun s1 cs s2 ha1 hp => ih.1 e s1 cs s2 hoke ha1 hp) heq3
      exact ⟨(k1.trans k2).trans k3, agree_ifElse hc1 ht hf⟩
    | «while» c b =>
      simp only [stmtOk] at hok
      dsimp only at he
      simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hok
      obtain ⟨⟨kc, hkc⟩, hok⟩ := hok
      split at he
      · cases he
      rename_i v heq
      obtain ⟨ce, s1⟩ := v
      obtain ⟨k1, hc1⟩ := elabCond_ok hs hc ha hkc heq
      split at he
      · cases he
      rename_i v heq2
      obtain ⟨cb, s2⟩ := v
      cases he
      obtain ⟨k2, hb⟩ := inLoop_ok (Q := fun cb => Agree ctx env cb (Exec dm σ · b))
        (ha.keeps k1) (fun s1 x s2 ha1 hp => body_ok ha1
          (fun s1 cs s2 ha1 hp => ih.1 b s1 cs s2 hok ha1 hp) hp) heq2
      exact ⟨k1.trans k2, agree_while hc1 hb⟩
    | doWhile b c =>
      simp only [stmtOk] at hok
      dsimp only at he
      simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hok
      obtain ⟨⟨kc, hkc⟩, hok⟩ := hok
      split at he
      · cases he
      rename_i v heq
      obtain ⟨cb, s1⟩ := v
      obtain ⟨k1, hb⟩ := inLoop_ok (Q := fun cb => Agree ctx env cb (Exec dm σ · b)) ha
        (fun s1 x s2 ha1 hp => body_ok ha1
          (fun s1 cs s2 ha1 hp => ih.1 b s1 cs s2 hok ha1 hp) hp) heq
      split at he
      · cases he
      rename_i v heq2
      obtain ⟨ce, s2⟩ := v
      cases he
      obtain ⟨k2, hc1⟩ := elabCond_ok hs hc (ha.keeps k1) hkc heq2
      exact ⟨k1.trans k2, agree_do hc1 hb⟩
    | «for» i c st b =>
      simp only [stmtOk] at hok
      dsimp only at he
      simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
      simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨⟨hoi, hoc⟩, hos⟩, hob⟩ := hok
      split at he
      · cases he
      rename_i v heq
      obtain ⟨ci, s1⟩ := v
      obtain ⟨k1, hi⟩ := mapM_effect_ok hs hc ha hoi heq
      split at he
      · cases he
      rename_i v heq2
      obtain ⟨cc, s2⟩ := v
      obtain ⟨k2, hcc⟩ := mapM_cond_ok hs hc (ha.keeps k1) hoc heq2
      split at he
      · cases he
      rename_i v heq3
      obtain ⟨cst, s3⟩ := v
      obtain ⟨k3, hst⟩ := mapM_effect_ok hs hc ((ha.keeps k1).keeps k2) hos heq3
      split at he
      · cases he
      rename_i v heq4
      obtain ⟨cb, s4⟩ := v
      cases he
      obtain ⟨k4, hb⟩ := inLoop_ok (Q := fun cb => Agree ctx env cb (Exec dm σ · b))
        (((ha.keeps k1).keeps k2).keeps k3) (fun s1 x s2 ha1 hp => body_ok ha1
          (fun s1 cs s2 ha1 hp => ih.1 b s1 cs s2 hob ha1 hp) hp) heq4
      refine ⟨((k1.trans k2).trans k3).trans k4, ?_⟩
      have hl := agree_for_loop hcc hst hb
      cases hi with
      | none => exact hl
      | some hd => exact agree_for_init hd hl
    | «continue» =>
      dsimp only at he
      simp only [bind, StateT.bind, Except.bind, pure, Except.pure, get, getThe,
        MonadStateOf.get, StateT.get] at he
      split at he
      · simp [err, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, throw,
          throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure] at he
      · cases he; exact ⟨Keeps.refl _, agree_continue⟩
    | «break» =>
      dsimp only at he
      simp only [bind, StateT.bind, Except.bind, pure, Except.pure, get, getThe,
        MonadStateOf.get, StateT.get] at he
      split at he
      · simp [err, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, throw,
          throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure] at he
      · cases he; exact ⟨Keeps.refl _, agree_break⟩
    | _ => simp [stmtOk] at hok
  · rw [elabItems.eq_def] at he
    cases items with
    | nil =>
      dsimp only at he
      simp only [pure, StateT.pure, Except.pure] at he
      cases he
      exact ⟨Keeps.refl _, rfl, agree_items_nil⟩
    | cons it rest =>
      cases it with
      | decl l d => simp [itemsOk] at hok
      | stmt l st =>
        simp only [itemsOk, Bool.and_eq_true] at hok
        obtain ⟨hst, hrest⟩ := hok
        dsimp only at he
        simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, modify,
          modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at he
        split at he
        · cases he
        rename_i v heq
        obtain ⟨c, s2⟩ := v
        obtain ⟨k1, h1⟩ := ih.1 st _ c s2 hst (by exact ha.of_eq rfl rfl) heq
        split at he
        · cases he
        rename_i v heq2
        obtain ⟨cr, s3⟩ := v
        cases he
        have k1' : Keeps s s2 := ⟨k1.ids, k1.dm, k1.blocks⟩
        obtain ⟨k2, hl, h2⟩ := ih.2 rest s2 cr s3 hrest (ha.keeps k1') heq2
        refine ⟨k1'.trans k2, by simp [hl], ?_⟩
        cases cr with
        | nil =>
          cases rest with
          | nil => exact agree_items_one h1
          | cons _ _ => simp at hl
        | cons c2 cr =>
          cases rest with
          | nil => simp at hl
          | cons it2 rest2 =>
            show Agree ctx env (.seq c (seqs (c2 :: cr))) _
            exact agree_items_cons h1 h2

theorem stmtClaim (hs : Sane dm) (hc : ctx.dm = dm) : ∀ n, StmtClaim dm σ ctx env n
  | 0 => stmtClaim_zero
  | n + 1 => stmtClaim_succ hs hc (stmtClaim hs hc n)

/-- The elaborator on the third fragment: where its scopes agree with
the identifiers of the semantics, the core statement it gives for a
statement of the fragment ends, for some fuel, with a result exactly
when the statement's execution ends with it (`Exec`): the same way of
completing and the same memory, or the same undefined behaviour. -/
theorem elab_stmt (hs : Sane dm) (hc : ctx.dm = dm) {n : Nat} {st : Ast.Stmt}
    {s s' : Elab.St} {cs : Stmt} (hok : stmtOk dm σ st = true) (ha : Agrees dm σ s ctx env)
    (he : elabStmt n st s = .ok (cs, s')) :
    ∀ m r, Exec dm σ m st r ↔ ∃ f, execStmt ctx env f cs none m = coreOut r :=
  ((stmtClaim hs hc n).1 st s cs s' hok ha he).2.iff

/-- A statement whose execution does not end (a loop that runs forever)
gives a core statement that runs out of fuel for every fuel. -/
theorem elab_stmt_diverges (hs : Sane dm) (hc : ctx.dm = dm) {n : Nat} {st : Ast.Stmt}
    {s s' : Elab.St} {cs : Stmt} (hok : stmtOk dm σ st = true) (ha : Agrees dm σ s ctx env)
    (he : elabStmt n st s = .ok (cs, s')) {m : Mem} (hd : ∀ r, ¬ Exec dm σ m st r) (f : Nat) :
    execStmt ctx env f cs none m = .error .outOfFuel := by
  by_cases h : execStmt ctx env f cs none m = .error .outOfFuel
  · exact h
  obtain ⟨r, hr⟩ := ((stmtClaim hs hc n).1 st s cs s' hok ha he).2.bwd f m h
  exact absurd hr (hd r)

end safecc.Front.Sem
