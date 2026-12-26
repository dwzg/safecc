-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Stmt
import safecc.Front.Sem.ElabEff
import safecc.C.InterpMono
import safecc.Front.Elab.Stmt

/-!
# The elaborator on statements

The theorem (`elab_stmt`): for a statement of the fragment of
`safecc.Front.Sem.Stmt`, whose expressions may have side effects, the
core statement the elaborator gives refines the statement's execution
(`Exec`). Every result of the execution other than unsequenced accesses
to an object (§6.5p2), the core statement gives for some fuel: the same
way of completing and the same memory, or the same undefined behaviour.
Wherever the core statement does not run out of fuel, the execution has
a result, and it is the core's unless it is unsequenced accesses. So a
statement whose execution runs forever in the surface semantics runs
out of fuel in the interpreter for every fuel (`elab_stmt_diverges`).
As for `elab_eff`, the objects of character type in scope hold numbers
(`Plain`), and every execution keeps that (`Exec.plain`).
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : Denv} {ctx : Ctx Stmt} {env : C.Env}

/-! ## The core statements -/

/-- The result of the core interpreter for a result of `Exec` other
than unsequenced accesses, for which nothing is claimed. -/
def coreOut : SRes → Except Stop (Outcome × Mem)
  | .ok .normal m => .ok (.normal, m)
  | .ok .brk m => .ok (.brk, m)
  | .ok .cont m => .ok (.cont, m)
  | .ub u => .error (.ub u)
  | .unseq => .error .outOfFuel

theorem coreOut_inj {r r' : SRes} (hr : r ≠ .unseq) (hr' : r' ≠ .unseq)
    (h : coreOut r = coreOut r') : r = r' := by
  cases r with
  | ok o m => cases o <;> cases r' with
    | ok o' m' => cases o' <;> simp [coreOut] at h ⊢ <;> exact h
    | ub u => simp [coreOut] at h
    | unseq => exact absurd rfl hr'
  | ub u => cases r' with
    | ok o' m' => cases o' <;> simp [coreOut] at h
    | ub u' => simp [coreOut] at h ⊢; exact h
    | unseq => exact absurd rfl hr'
  | unseq => exact absurd rfl hr

theorem coreOut_ne {r : SRes} (hr : r ≠ .unseq) : coreOut r ≠ .error .outOfFuel := by
  cases r with
  | ok o m => cases o <;> simp [coreOut]
  | ub u => simp [coreOut]
  | unseq => exact absurd rfl hr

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
  | unseq => simp [coreOut]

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


/-! ## `for` and `do` -/

/-- The memory an evaluation leaves. -/
def effOf : Except Stop (Value × Mem) → Except Stop Mem
  | .ok (_, m') => .ok m'
  | .error e => .error e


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


theorem exec_ite' (f : Nat) (c : Expr) (s1 s2 : Stmt) (m : Mem)
    (h1 : ∀ m', Tame (execStmt ctx env f s1 none m'))
    (h2 : ∀ m', Tame (execStmt ctx env f s2 none m')) :
    execStmt ctx env (f + 1) (.ite c s1 s2) none m =
      match ccond ctx env f (some c) m with
      | .error e => .error e
      | .ok (b, m1) => execStmt ctx env f (if b then s1 else s2) none m1 := by
  rw [exec_ite _ _ _ _ _ h1 h2]
  simp only [ccond]
  rcases hx : evalRv ctx env f c m with e | ⟨v, m1⟩
  · rfl
  · dsimp only
    rcases ht : Interp.truth v m1 with e | ⟨b, m2⟩ <;> rfl

theorem exec_while' (f : Nat) (c : Expr) (b : Stmt) (m : Mem)
    (h1 : ∀ m', Tame (execStmt ctx env f b none m'))
    (h2 : ∀ m', Tame (execStmt ctx env f (.while c b) none m')) :
    execStmt ctx env (f + 1) (.while c b) none m =
      match ccond ctx env f (some c) m with
      | .error e => .error e
      | .ok (false, m1) => .ok (.normal, m1)
      | .ok (true, m1) =>
        match execStmt ctx env f b none m1 with
        | .ok (.brk, m2) => .ok (.normal, m2)
        | .ok (.normal, m2) => execStmt ctx env f (.while c b) none m2
        | .ok (.cont, m2) => execStmt ctx env f (.while c b) none m2
        | r => r := by
  rw [exec_while _ _ _ _ h1 h2]
  simp only [ccond]
  rcases hx : evalRv ctx env f c m with e | ⟨v, m1⟩
  · rfl
  · dsimp only
    rcases ht : Interp.truth v m1 with e | ⟨bb, m2⟩
    · rfl
    · cases bb <;> rfl

/-! ## Agreement -/

/-- The core statement `cs` agrees with the surface relation `P` in the
memories of which `I` holds: every
result `P` gives, other than unsequenced accesses, `cs` gives with some
fuel; where `cs` does not run out of fuel, `P` gives a result; and `cs`
never leaves by a `goto`. -/
structure Agree (I : Mem → Prop) (ctx : Ctx Stmt) (env : C.Env) (cs : Stmt) (P : Mem → SRes → Prop) : Prop where
  fwd : ∀ m r, I m → P m r → r ≠ .unseq → ∃ f, execStmt ctx env f cs none m = coreOut r
  bwd : ∀ f m, I m → execStmt ctx env f cs none m ≠ .error .outOfFuel → ∃ r, P m r
  tame : ∀ f m, Tame (execStmt ctx env f cs none m)

theorem exec_up {cs : Stmt} {f g : Nat} {m : Mem} {r : SRes}
    (h : execStmt ctx env f cs none m = coreOut r) (hr : r ≠ .unseq) (hfg : f ≤ g) :
    execStmt ctx env g cs none m = coreOut r := by
  rw [execStmt_mono env cs none hfg m (by rw [h]; exact coreOut_ne hr), h]

/-- What the core statement gives where it does not run out of fuel:
what `P` says, unless `P` finds unsequenced accesses. -/
theorem Agree.exact {I : Mem → Prop} {cs : Stmt} {P : Mem → SRes → Prop} (h : Agree I ctx env cs P) {f : Nat}
    {m : Mem} (pm : I m) (hf : execStmt ctx env f cs none m ≠ .error .outOfFuel) :
    ∃ r, P m r ∧ (r = .unseq ∨ execStmt ctx env f cs none m = coreOut r) := by
  obtain ⟨r, hr⟩ := h.bwd f m pm hf
  refine ⟨r, hr, ?_⟩
  by_cases hu : r = .unseq
  · exact .inl hu
  · right
    obtain ⟨g, hg⟩ := h.fwd m r pm hr hu
    have e1 := execStmt_mono env cs none (Nat.le_max_left f g) m hf
    have e2 := exec_up (ctx := ctx) (env := env) hg hu (Nat.le_max_right f g)
    rw [← e1, e2]

theorem Agree.congr {I : Mem → Prop} {cs : Stmt} {P Q : Mem → SRes → Prop} (h : Agree I ctx env cs P)
    (hPQ : ∀ m r, P m r ↔ Q m r) : Agree I ctx env cs Q :=
  ⟨fun m r pm hq hu => h.fwd m r pm ((hPQ m r).2 hq) hu,
   fun f m pm hf => let ⟨r, hr⟩ := h.bwd f m pm hf; ⟨r, (hPQ m r).1 hr⟩, h.tame⟩

theorem ofErr_ne {x : Err} (h : ofErr x ≠ .unseq) : ∃ u, x = .ub u := by
  cases x with
  | ub u => exact ⟨u, rfl⟩
  | unseq | room | clobbered => exact absurd rfl h

theorem failed_ne {r : SRes} (h : r.failed = true) {o : Out} {m : Mem} : r ≠ .ok o m := by
  rintro rfl; cases h

theorem coreOut_failed {r : SRes} (h : r.failed = true) (hu : r ≠ .unseq) :
    ∃ u, r = .ub u := by
  cases r with
  | ok o m => cases h
  | ub u => exact ⟨u, rfl⟩
  | unseq => exact absurd rfl hu

/-! ## Expressions in statements -/

theorem EvE.exact {ce : Expr} {k : IntKind} {r : Mem → Except Err (Int × Mem × Foot)}
    (h : EvE (Plain dm σ) ctx env ce k r) {f : Nat} {m : Mem} (pm : Plain dm σ m) (hf : evalRv ctx env f ce m ≠ .error .outOfFuel) :
    coreE k (r m) (evalRv ctx env f ce m) := by
  obtain ⟨⟨N, hN⟩, -⟩ := h
  have hm := hN (max f N) (Nat.le_max_right _ _) m pm
  rw [evalRv_mono env ce (Nat.le_max_left f N) m hf] at hm
  exact hm

/-- A core result is what a surface result says, except where that is
unsequenced accesses. -/
def ER {α : Type} : Except Err α → Except Stop α → Prop
  | .ok a, c => c = .ok a
  | .error (.ub u), c => c = .error (.ub u)
  | .error .unseq, _ | .error .room, _ | .error .clobbered, _ => True

theorem ER.ok {α : Type} {a : α} {c : Except Stop α} (h : ER (.ok a) c) : c = .ok a := h

theorem ER.ub {α : Type} {u : UB} {c : Except Stop α} (h : ER (.error (.ub u)) c) :
    c = .error (.ub u) := h

/-- The tested value of a controlling expression as the core gives it. -/
def tested : Except Err (Int × Mem) → Except Err (Bool × Mem)
  | .ok (x, m) => .ok (x != 0, m)
  | .error e => .error e

/-- The core controlling expression of a loop and the surface one: both
absent, or the core expression evaluates as the surface one. -/
inductive CondR (dm : DataModel) (σ : Denv) (ctx : Ctx Stmt) (env : C.Env) :
    Option Expr → Option Ast.Expr → Prop
  | none : CondR dm σ ctx env none none
  | some {ce : Expr} {k : IntKind} {c : Ast.Expr} :
      EvE (Plain dm σ) ctx env ce k (run dm σ · c) → CondR dm σ ctx env (some ce) (some c)

/-- The core third clause of a `for` and the surface one, or an
expression evaluated for its side effects. -/
inductive StepR (dm : DataModel) (σ : Denv) (ctx : Ctx Stmt) (env : C.Env) :
    Option Expr → Option Ast.Expr → Prop
  | none : StepR dm σ ctx env none none
  | some {ce : Expr} {k : IntKind} {e : Ast.Expr} :
      EvE (Plain dm σ) ctx env ce k (run dm σ · e) → StepR dm σ ctx env (some ce) (some e)

/-- A core value tested, as a core loop tests its controlling expression. -/
def ctruth : Except Stop (Value × Mem) → Except Stop (Bool × Mem)
  | .error e => .error e
  | .ok (v, m1) =>
    match Interp.truth v m1 with
    | .error e => .error e.toStop
    | .ok p => .ok p

theorem ccond_some (f : Nat) (c : Expr) (m : Mem) :
    ccond ctx env f (some c) m = ctruth (evalRv ctx env f c m) := by
  simp only [ccond, ctruth]

theorem cond_of {k : IntKind} {r : Except Err (Int × Mem × Foot)} {c : Except Stop (Value × Mem)}
    (h : coreE k r c) : ER (tested (r.map fun p => (p.1, p.2.1))) (ctruth c) := by
  rcases r with (u | _ | _ | _) | ⟨x, m', fp⟩
  · rw [coreE_ub h]; rfl
  · trivial
  · trivial
  · trivial
  · rw [coreE_ok h]; rfl

theorem step_of {k : IntKind} {r : Except Err (Int × Mem × Foot)} {c : Except Stop (Value × Mem)}
    (h : coreE k r c) : ER (r.map fun p => p.2.1) (effOf c) := by
  rcases r with (u | _ | _ | _) | ⟨x, m', fp⟩
  · rw [coreE_ub h]; rfl
  · trivial
  · trivial
  · trivial
  · rw [coreE_ok h]; rfl

theorem CondR.up {oc : Option Expr} {c : Option Ast.Expr} (h : CondR dm σ ctx env oc c)
    (m : Mem) (pm : Plain dm σ m) : ∃ N, ∀ f, N ≤ f → ER (tested (condv (cval dm σ) m c)) (ccond ctx env f oc m) := by
  cases h with
  | none => exact ⟨0, fun _ _ => rfl⟩
  | some hc =>
    obtain ⟨⟨N, hN⟩, -⟩ := hc
    exact ⟨N, fun f hf => by rw [ccond_some]; exact cond_of (hN f hf m pm)⟩

theorem CondR.exact {oc : Option Expr} {c : Option Ast.Expr} (h : CondR dm σ ctx env oc c)
    {f : Nat} {m : Mem} (pm : Plain dm σ m) (hf : ccond ctx env f oc m ≠ .error .outOfFuel) :
    ER (tested (condv (cval dm σ) m c)) (ccond ctx env f oc m) := by
  cases h with
  | none => rfl
  | @some ce _ _ hc =>
    have he : evalRv ctx env f ce m ≠ .error .outOfFuel := by
      intro h'; simp only [ccond, h'] at hf; exact hf rfl
    rw [ccond_some]; exact cond_of (hc.exact pm he)

theorem StepR.up {cs : Option Expr} {st : Option Ast.Expr} (h : StepR dm σ ctx env cs st)
    (m : Mem) (pm : Plain dm σ m) : ∃ N, ∀ f, N ≤ f → ER (stepv (eff dm σ) m st) (cstep ctx env f cs m) := by
  cases h with
  | none => exact ⟨0, fun _ _ => rfl⟩
  | some hd =>
    obtain ⟨⟨N, hN⟩, -⟩ := hd
    exact ⟨N, fun f hf => step_of (hN f hf m pm)⟩

theorem StepR.exact {cs : Option Expr} {st : Option Ast.Expr} (h : StepR dm σ ctx env cs st)
    {f : Nat} {m : Mem} (pm : Plain dm σ m) (hf : cstep ctx env f cs m ≠ .error .outOfFuel) :
    ER (stepv (eff dm σ) m st) (cstep ctx env f cs m) := by
  cases h with
  | none => rfl
  | @some ce _ _ hd =>
    have he : evalRv ctx env f ce m ≠ .error .outOfFuel := by
      intro h'; simp only [cstep, h', effOf] at hf; exact hf rfl
    exact step_of (hd.exact pm he)

theorem fuel_succ {f : Nat} {m : Mem} {cs : Stmt}
    (h : execStmt ctx env f cs none m ≠ .error .outOfFuel) : ∃ g, f = g + 1 := by
  cases f with
  | zero => exact absurd (exec_zero cs m) h
  | succ g => exact ⟨g, rfl⟩

/-- Tameness at fuel `0`. -/
theorem tame_zero (cs : Stmt) (m : Mem) : Tame (execStmt ctx env 0 cs none m) := by
  rw [exec_zero]; exact tame_error _

/-! ## What an execution leaves in memory -/

theorem eff_plain {m m' : Mem} {e : Ast.Expr} (pm : Plain dm σ m) (h : eff dm σ m e = .ok m') : Plain dm σ m' := by
  unfold eff at h
  rcases hr : run dm σ m e with x | ⟨x, m1, fp⟩ <;> rw [hr] at h <;> cases h
  exact run_plain e pm hr

theorem cval_plain {m m' : Mem} {x : Int} {e : Ast.Expr} (pm : Plain dm σ m) (h : cval dm σ m e = .ok (x, m')) :
    Plain dm σ m' := by
  unfold cval at h
  rcases hr : run dm σ m e with y | ⟨y, m1, fp⟩ <;> rw [hr] at h <;> cases h
  exact run_plain e pm hr

theorem condv_plain {m m' : Mem} {x : Int} {c : Option Ast.Expr} (pm : Plain dm σ m)
    (h : condv (cval dm σ) m c = .ok (x, m')) : Plain dm σ m' := by
  cases c with
  | none => cases h; exact pm
  | some c => exact cval_plain pm h

theorem stepv_plain {m m' : Mem} {c : Option Ast.Expr} (pm : Plain dm σ m)
    (h : stepv (eff dm σ) m c = .ok m') : Plain dm σ m' := by
  cases c with
  | none => cases h; exact pm
  | some c => exact eff_plain pm h

theorem ofErr_ok {x : Err} {o : Out} {m : Mem} (h : ofErr x = .ok o m) : False := by cases x <;> cases h

set_option maxHeartbeats 800000 in
mutual
/-- An execution of the fragment keeps the objects of character type in scope
as numbers. -/
theorem Exec.plain {m : Mem} {st : Ast.Stmt} {r : SRes} :
    Exec (eff dm σ) (cval dm σ) m st r → Plain dm σ m → ∀ {o m'}, r = .ok o m' → Plain dm σ m'
  | .null, pm, _, _, h => by cases h; exact pm
  | .expr he, pm, _, _, h => by cases h; exact eff_plain pm he
  | .exprErr _, _, _, _, h => (ofErr_ok h).elim
  | .ifThenT hv _ ht, pm, _, _, h => ht.plain (cval_plain pm hv) h
  | .ifThenF hv, pm, _, _, h => by cases h; exact cval_plain pm hv
  | .ifThenErr _, _, _, _, h => (ofErr_ok h).elim
  | .ifElseT hv _ ht, pm, _, _, h => ht.plain (cval_plain pm hv) h
  | .ifElseF hv ht, pm, _, _, h => ht.plain (cval_plain pm hv) h
  | .ifElseErr _, _, _, _, h => (ofErr_ok h).elim
  | .whileF hv, pm, _, _, h => by cases h; exact cval_plain pm hv
  | .whileErr _, _, _, _, h => (ofErr_ok h).elim
  | .whileBrk hv _ hb, pm, _, _, h => by cases h; exact hb.plain (cval_plain pm hv) rfl
  | .whileBodyErr hv _ hb _, pm, _, _, h => hb.plain (cval_plain pm hv) h
  | .whileNext hv _ hb _ hr, pm, _, _, h => hr.plain (hb.plain (cval_plain pm hv) rfl) h
  | .doBrk hb, pm, _, _, h => by cases h; exact hb.plain pm rfl
  | .doBodyErr hb _, pm, _, _, h => hb.plain pm h
  | .doF hb _ hv, pm, _, _, h => by cases h; exact cval_plain (hb.plain pm rfl) hv
  | .doCondErr _ _ _, _, _, _, h => (ofErr_ok h).elim
  | .doNext hb _ hv _ hr, pm, _, _, h => hr.plain (cval_plain (hb.plain pm rfl) hv) h
  | .forInit hi hr, pm, _, _, h => hr.plain (eff_plain pm hi) h
  | .forInitErr _, _, _, _, h => (ofErr_ok h).elim
  | .forF hv, pm, _, _, h => by cases h; exact condv_plain pm hv
  | .forCondErr _, _, _, _, h => (ofErr_ok h).elim
  | .forBrk hv _ hb, pm, _, _, h => by cases h; exact hb.plain (condv_plain pm hv) rfl
  | .forBodyErr hv _ hb _, pm, _, _, h => hb.plain (condv_plain pm hv) h
  | .forStepErr _ _ _ _ _, _, _, _, h => (ofErr_ok h).elim
  | .forNext hv _ hb _ hs hr, pm, _, _, h =>
    hr.plain (stepv_plain (hb.plain (condv_plain pm hv) rfl) hs) h
  | .brk, pm, _, _, h => by cases h; exact pm
  | .cont, pm, _, _, h => by cases h; exact pm
  | .block hi, pm, _, _, h => hi.plain pm h

theorem ExecItems.plain {m : Mem} {items : List Ast.BlockItem} {r : SRes} :
    ExecItems (eff dm σ) (cval dm σ) m items r → Plain dm σ m → ∀ {o m'}, r = .ok o m' → Plain dm σ m'
  | .nil, pm, _, _, h => by cases h; exact pm
  | .next h1 h2, pm, _, _, h => h2.plain (h1.plain pm rfl) h
  | .stop h1 _, pm, _, _, h => h1.plain pm h
end

/-! ## Statements -/

theorem exec_expr' (f : Nat) (ce : Expr) (m : Mem) :
    execStmt ctx env (f + 1) (.expr ce) none m =
      match cstep ctx env f (some ce) m with
      | .ok m' => .ok (.normal, m')
      | .error e => .error e := by
  rw [exec_expr]; simp only [cstep, effOf]
  rcases evalRv ctx env f ce m with e | ⟨v, m'⟩ <;> rfl

/-- `skip` leaves no jump to a label behind, with any fuel. -/
theorem tame_skip (f : Nat) (m : Mem) : Tame (execStmt ctx env f .skip none m) := by
  cases f with
  | zero => exact tame_zero _ _
  | succ g => rw [exec_skip]; intro l m' h; cases h

theorem tame_break (f : Nat) (m : Mem) : Tame (execStmt ctx env f .break none m) := by
  cases f with
  | zero => exact tame_zero _ _
  | succ g => rw [exec_break]; intro l m' h; cases h

theorem tame_continue (f : Nat) (m : Mem) : Tame (execStmt ctx env f .continue none m) := by
  cases f with
  | zero => exact tame_zero _ _
  | succ g => rw [exec_continue]; intro l m' h; cases h

theorem agree_skip : Agree (Plain dm σ) ctx env .skip (fun m r => r = .ok .normal m) where
  fwd m r _ h _ := by subst h; exact ⟨1, exec_skip 0 m⟩
  bwd _ m _ _ := ⟨_, rfl⟩
  tame := tame_skip

theorem agree_null : Agree (Plain dm σ) ctx env .skip (Exec (eff dm σ) (cval dm σ) · (.expr none)) :=
  agree_skip.congr fun _ _ => ⟨fun h => by subst h; exact .null, fun h => by cases h; rfl⟩

theorem agree_break : Agree (Plain dm σ) ctx env .break (Exec (eff dm σ) (cval dm σ) · .break) where
  fwd m r _ h _ := by cases h; exact ⟨1, exec_break 0 m⟩
  bwd _ m _ _ := ⟨_, .brk⟩
  tame := tame_break

theorem agree_continue : Agree (Plain dm σ) ctx env .continue (Exec (eff dm σ) (cval dm σ) · .continue) where
  fwd m r _ h _ := by cases h; exact ⟨1, exec_continue 0 m⟩
  bwd _ m _ _ := ⟨_, .cont⟩
  tame := tame_continue

theorem agree_expr {ce : Expr} {k : IntKind} {e : Ast.Expr} (h : EvE (Plain dm σ) ctx env ce k (run dm σ · e)) :
    Agree (Plain dm σ) ctx env (.expr ce) (Exec (eff dm σ) (cval dm σ) · (.expr (some e))) where
  fwd m r pm hr hu := by
    obtain ⟨N, hN⟩ := (StepR.some (dm := dm) (σ := σ) h).up m pm
    have hm := hN N (Nat.le_refl _)
    refine ⟨N + 1, ?_⟩
    rw [exec_expr']
    cases hr with
    | expr he =>
      rw [show stepv (eff dm σ) m (some e) = eff dm σ m e from rfl, he] at hm
      rw [ER.ok hm]; rfl
    | exprErr he =>
      obtain ⟨u, rfl⟩ := ofErr_ne hu
      rw [show stepv (eff dm σ) m (some e) = eff dm σ m e from rfl, he] at hm
      rw [ER.ub hm]; rfl
  bwd f m pm hf := by
    cases hg : eff dm σ m e with
    | ok m' => exact ⟨_, .expr hg⟩
    | error x => exact ⟨_, .exprErr hg⟩
  tame f m := by
    cases f with
    | zero => exact tame_zero _ _
    | succ g =>
      rw [exec_expr']
      rcases cstep ctx env g (some ce) m with e | m'
      · exact tame_error _
      · intro l m'' h; cases h

theorem agree_ite {ce : Expr} {c : Ast.Expr} {ct cf : Stmt} {P Q : Mem → SRes → Prop}
    (hc : CondR dm σ ctx env (some ce) (some c)) (ht : Agree (Plain dm σ) ctx env ct P)
    (hf : Agree (Plain dm σ) ctx env cf Q) :
    Agree (Plain dm σ) ctx env (.ite ce ct cf) (fun m r =>
      (∃ m1, cval dm σ m c = .ok (0, m1) ∧ Q m1 r) ∨
        (∃ x m1, cval dm σ m c = .ok (x, m1) ∧ x ≠ 0 ∧ P m1 r) ∨
        (∃ x, cval dm σ m c = .error x ∧ r = ofErr x)) where
  fwd m r pm hr hu := by
    obtain ⟨N, hN⟩ := hc.up m pm
    rcases hr with ⟨m1, hv, hq⟩ | ⟨x, m1, hv, hx, hp⟩ | ⟨x, hv, rfl⟩
    · obtain ⟨g, hg⟩ := hf.fwd m1 r (cval_plain pm hv) hq hu
      have hm := hN (max N g) (Nat.le_max_left _ _)
      rw [show condv (cval dm σ) m (some c) = cval dm σ m c from rfl, hv] at hm
      refine ⟨max N g + 1, ?_⟩
      rw [exec_ite' _ _ _ _ _ (ht.tame _) (hf.tame _), ER.ok hm]
      exact exec_up hg hu (Nat.le_max_right _ _)
    · obtain ⟨g, hg⟩ := ht.fwd m1 r (cval_plain pm hv) hp hu
      have hm := hN (max N g) (Nat.le_max_left _ _)
      rw [show condv (cval dm σ) m (some c) = cval dm σ m c from rfl, hv] at hm
      refine ⟨max N g + 1, ?_⟩
      rw [exec_ite' _ _ _ _ _ (ht.tame _) (hf.tame _), ER.ok hm]
      simp only [show (x != 0) = true by simpa using hx, ↓reduceIte]
      exact exec_up hg hu (Nat.le_max_right _ _)
    · obtain ⟨u, rfl⟩ := ofErr_ne hu
      have hm := hN N (Nat.le_refl _)
      rw [show condv (cval dm σ) m (some c) = cval dm σ m c from rfl, hv] at hm
      refine ⟨N + 1, ?_⟩
      rw [exec_ite' _ _ _ _ _ (ht.tame _) (hf.tame _), ER.ub hm]
      rfl
  bwd f m pm hf' := by
    obtain ⟨g, rfl⟩ := fuel_succ hf'
    rw [exec_ite' _ _ _ _ _ (ht.tame _) (hf.tame _)] at hf'
    have hcf : ccond ctx env g (some ce) m ≠ .error .outOfFuel := by
      intro h'; rw [h'] at hf'; exact hf' rfl
    have hm := hc.exact pm hcf
    rcases hv : cval dm σ m c with x | ⟨x, m1⟩
    · exact ⟨_, .inr (.inr ⟨x, rfl, rfl⟩)⟩
    · rw [show condv (cval dm σ) m (some c) = cval dm σ m c from rfl, hv] at hm
      rw [ER.ok hm] at hf'
      by_cases hx : x = 0
      · subst hx
        obtain ⟨r, hr⟩ := hf.bwd g m1 (cval_plain pm hv) hf'
        exact ⟨r, .inl ⟨m1, rfl, hr⟩⟩
      · simp only [show (x != 0) = true by simpa using hx, ↓reduceIte] at hf'
        obtain ⟨r, hr⟩ := ht.bwd g m1 (cval_plain pm hv) hf'
        exact ⟨r, .inr (.inl ⟨x, m1, rfl, hx, hr⟩)⟩
  tame f m := by
    cases f with
    | zero => exact tame_zero _ _
    | succ g =>
      rw [exec_ite' _ _ _ _ _ (ht.tame _) (hf.tame _)]
      rcases ccond ctx env g (some ce) m with e | ⟨b, m1⟩
      · exact tame_error _
      · cases b
        · exact hf.tame g m1
        · exact ht.tame g m1

theorem agree_ifElse {ce : Expr} {c : Ast.Expr} {ct cf : Stmt} {t e : Ast.Stmt}
    (hc : CondR dm σ ctx env (some ce) (some c))
    (ht : Agree (Plain dm σ) ctx env ct (Exec (eff dm σ) (cval dm σ) · t)) (hf : Agree (Plain dm σ) ctx env cf (Exec (eff dm σ) (cval dm σ) · e)) :
    Agree (Plain dm σ) ctx env (.ite ce ct cf) (Exec (eff dm σ) (cval dm σ) · (.ifElse c t e)) := by
  refine (agree_ite hc ht hf).congr fun m r => ⟨?_, ?_⟩
  · rintro (⟨m1, hv, h⟩ | ⟨x, m1, hv, hx, h⟩ | ⟨x, hv, rfl⟩)
    · exact .ifElseF hv h
    · exact .ifElseT hv hx h
    · exact .ifElseErr hv
  · intro h
    cases h with
    | ifElseF hv h => exact .inl ⟨_, hv, h⟩
    | ifElseT hv hx h => exact .inr (.inl ⟨_, _, hv, hx, h⟩)
    | ifElseErr hv => exact .inr (.inr ⟨_, hv, rfl⟩)

theorem agree_ifThen {ce : Expr} {c : Ast.Expr} {ct : Stmt} {t : Ast.Stmt}
    (hc : CondR dm σ ctx env (some ce) (some c)) (ht : Agree (Plain dm σ) ctx env ct (Exec (eff dm σ) (cval dm σ) · t)) :
    Agree (Plain dm σ) ctx env (.ite ce ct .skip) (Exec (eff dm σ) (cval dm σ) · (.ifThen c t)) := by
  refine (agree_ite hc ht agree_skip).congr fun m r => ⟨?_, ?_⟩
  · rintro (⟨m1, hv, rfl⟩ | ⟨x, m1, hv, hx, h⟩ | ⟨x, hv, rfl⟩)
    · exact .ifThenF hv
    · exact .ifThenT hv hx h
    · exact .ifThenErr hv
  · intro h
    cases h with
    | ifThenF hv => exact .inl ⟨_, hv, rfl⟩
    | ifThenT hv hx h => exact .inr (.inl ⟨_, _, hv, hx, h⟩)
    | ifThenErr hv => exact .inr (.inr ⟨_, hv, rfl⟩)

theorem agree_block {cs : Stmt} {items : List Ast.BlockItem}
    (h : Agree (Plain dm σ) ctx env cs (ExecItems (eff dm σ) (cval dm σ) · items)) :
    Agree (Plain dm σ) ctx env cs (Exec (eff dm σ) (cval dm σ) · (.compound items)) :=
  h.congr fun _ _ => ⟨.block, fun h => by cases h with | block h => exact h⟩

theorem agree_items_nil : Agree (Plain dm σ) ctx env .skip (ExecItems (eff dm σ) (cval dm σ) · []) :=
  agree_skip.congr fun _ _ => ⟨fun h => by subst h; exact .nil, fun h => by cases h; rfl⟩

theorem agree_items_one {cs : Stmt} {l : Nat} {st : Ast.Stmt}
    (h : Agree (Plain dm σ) ctx env cs (Exec (eff dm σ) (cval dm σ) · st)) :
    Agree (Plain dm σ) ctx env cs (ExecItems (eff dm σ) (cval dm σ) · [.stmt l st]) := by
  refine h.congr fun m r => ⟨fun hr => ?_, fun hr => ?_⟩
  · rcases r with ⟨o, m'⟩ | u | _
    · cases o with
      | normal => exact .next hr .nil
      | brk => exact .stop hr (by intro _ h; cases h)
      | cont => exact .stop hr (by intro _ h; cases h)
    · exact .stop hr (by intro _ h; cases h)
    · exact .stop hr (by intro _ h; cases h)
  · cases hr with
    | next h1 h2 => cases h2; exact h1
    | stop h1 _ => exact h1

theorem agree_items_cons {cs cr : Stmt} {l : Nat} {st : Ast.Stmt} {rest : List Ast.BlockItem}
    (h1 : Agree (Plain dm σ) ctx env cs (Exec (eff dm σ) (cval dm σ) · st)) (h2 : Agree (Plain dm σ) ctx env cr (ExecItems (eff dm σ) (cval dm σ) · rest)) :
    Agree (Plain dm σ) ctx env (.seq cs cr) (ExecItems (eff dm σ) (cval dm σ) · (.stmt l st :: rest)) where
  fwd m r pm hr hu := by
    cases hr with
    | next ha hb =>
      obtain ⟨g1, e1⟩ := h1.fwd m _ pm ha (by intro h; cases h)
      obtain ⟨g2, e2⟩ := h2.fwd _ r (ha.plain pm rfl) hb hu
      refine ⟨max g1 g2 + 1, ?_⟩
      rw [exec_seq _ _ _ _ (h1.tame _ _) (h2.tame _), exec_up e1 (by intro h; cases h)
        (Nat.le_max_left _ _)]
      exact exec_up e2 hu (Nat.le_max_right _ _)
    | stop ha hne =>
      obtain ⟨g1, e1⟩ := h1.fwd m _ pm ha hu
      refine ⟨g1 + 1, ?_⟩
      rw [exec_seq _ _ _ _ (h1.tame _ _) (h2.tame _), e1]
      rcases r with ⟨o, m'⟩ | u | _
      · cases o with
        | normal => exact absurd rfl (hne m')
        | _ => rfl
      · rfl
      · exact absurd rfl hu
  bwd f m pm hf := by
    obtain ⟨g, rfl⟩ := fuel_succ hf
    rw [exec_seq _ _ _ _ (h1.tame _ _) (h2.tame _)] at hf
    have hf1 : execStmt ctx env g cs none m ≠ .error .outOfFuel := by
      intro h'; rw [h'] at hf; exact hf rfl
    obtain ⟨r1, hr1, hor⟩ := h1.exact pm hf1
    rcases hor with rfl | e1
    · exact ⟨_, .stop hr1 (by intro _ h; cases h)⟩
    rw [e1] at hf
    rcases r1 with ⟨o, m'⟩ | u | _
    · cases o with
      | normal =>
        obtain ⟨r, hr⟩ := h2.bwd g m' (hr1.plain pm rfl) hf
        exact ⟨r, .next hr1 hr⟩
      | brk => exact ⟨_, .stop hr1 (by intro _ h; cases h)⟩
      | cont => exact ⟨_, .stop hr1 (by intro _ h; cases h)⟩
    · exact ⟨_, .stop hr1 (by intro _ h; cases h)⟩
    · exact ⟨_, .stop hr1 (by intro _ h; cases h)⟩
  tame f m := by
    cases f with
    | zero => exact tame_zero _ _
    | succ g =>
      rw [exec_seq _ _ _ _ (h1.tame _ _) (h2.tame _)]
      have t1 := h1.tame g m
      rcases hx : execStmt ctx env g cs none m with e | ⟨o, m'⟩
      · exact tame_error _
      · rw [hx] at t1
        cases o with
        | normal => exact h2.tame g m'
        | _ => exact t1

/-! ## Loops -/

theorem while_tame {ce : Expr} {cb : Stmt} (hb : ∀ f m, Tame (execStmt ctx env f cb none m)) :
    ∀ f m, Tame (execStmt ctx env f (.while ce cb) none m)
  | 0, m => tame_zero _ _
  | f + 1, m => by
    have ih := while_tame (ce := ce) hb f
    rw [exec_while' _ _ _ _ (hb _) ih]
    rcases ccond ctx env f (some ce) m with e | ⟨bb, m1⟩
    · exact tame_error _
    · cases bb
      · intro l m h; cases h
      · simp only
        have hbt := hb f m1
        rcases hx : execStmt ctx env f cb none m1 with e | ⟨o, m2⟩
        · exact tame_error _
        · rw [hx] at hbt
          cases o with
          | normal | cont => exact ih m2
          | brk => intro l m h; cases h
          | _ => exact hbt

theorem while_fwd {ce : Expr} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondR dm σ ctx env (some ce) (some c)) (hb : Agree (Plain dm σ) ctx env cb (Exec (eff dm σ) (cval dm σ) · b)) :
    ∀ {m st r}, Exec (eff dm σ) (cval dm σ) m st r → st = .while c b → r ≠ .unseq → Plain dm σ m →
      ∃ f, execStmt ctx env f (.while ce cb) none m = coreOut r
  | m, _, _, .whileF hv, rfl => fun hu pm => by
    obtain ⟨N, hN⟩ := hc.up m pm
    have hm := hN N (Nat.le_refl _)
    rw [show condv (cval dm σ) m (some c) = cval dm σ m c from rfl, hv] at hm
    refine ⟨N + 1, ?_⟩
    rw [exec_while' _ _ _ _ (hb.tame _) (while_tame hb.tame _), ER.ok hm]
    rfl
  | m, _, _, .whileErr hv, rfl => fun hu pm => by
    obtain ⟨u, rfl⟩ := ofErr_ne hu
    obtain ⟨N, hN⟩ := hc.up m pm
    have hm := hN N (Nat.le_refl _)
    rw [show condv (cval dm σ) m (some c) = cval dm σ m c from rfl, hv] at hm
    refine ⟨N + 1, ?_⟩
    rw [exec_while' _ _ _ _ (hb.tame _) (while_tame hb.tame _), ER.ub hm]
    rfl
  | m, _, _, .whileBrk (x := x) hv hx hbody, rfl => fun hu pm => by
    obtain ⟨N, hN⟩ := hc.up m pm
    obtain ⟨g, hg⟩ := hb.fwd _ _ (cval_plain pm hv) hbody (by intro h; cases h)
    have hm := hN (max N g) (Nat.le_max_left _ _)
    rw [show condv (cval dm σ) m (some c) = cval dm σ m c from rfl, hv] at hm
    refine ⟨max N g + 1, ?_⟩
    rw [exec_while' _ _ _ _ (hb.tame _) (while_tame hb.tame _), ER.ok hm]
    simp only [show (x != 0) = true by simpa using hx]
    rw [exec_up hg (by intro h; cases h) (Nat.le_max_right _ _)]
    rfl
  | m, _, r, .whileBodyErr (x := x) hv hx hbody hfl, rfl => fun hu pm => by
    obtain ⟨N, hN⟩ := hc.up m pm
    obtain ⟨g, hg⟩ := hb.fwd _ _ (cval_plain pm hv) hbody hu
    have hm := hN (max N g) (Nat.le_max_left _ _)
    rw [show condv (cval dm σ) m (some c) = cval dm σ m c from rfl, hv] at hm
    refine ⟨max N g + 1, ?_⟩
    rw [exec_while' _ _ _ _ (hb.tame _) (while_tame hb.tame _), ER.ok hm]
    simp only [show (x != 0) = true by simpa using hx]
    rw [exec_up hg hu (Nat.le_max_right _ _)]
    obtain ⟨u, rfl⟩ := coreOut_failed hfl hu
    rfl
  | m, _, r, .whileNext (x := x) (o := o) hv hx hbody ho hrest, rfl => fun hu pm => by
    obtain ⟨N, hN⟩ := hc.up m pm
    obtain ⟨g, hg⟩ := hb.fwd _ _ (cval_plain pm hv) hbody (by intro h; cases h)
    obtain ⟨w, hw⟩ := while_fwd hc hb hrest rfl hu (hbody.plain (cval_plain pm hv) rfl)
    have hm := hN (max N (max g w)) (by omega)
    rw [show condv (cval dm σ) m (some c) = cval dm σ m c from rfl, hv] at hm
    refine ⟨max N (max g w) + 1, ?_⟩
    rw [exec_while' _ _ _ _ (hb.tame _) (while_tame hb.tame _), ER.ok hm]
    simp only [show (x != 0) = true by simpa using hx]
    rw [exec_up hg (by intro h; cases h) (by omega)]
    cases o with
    | normal => exact exec_up hw hu (by omega)
    | cont => exact exec_up hw hu (by omega)
    | brk => exact absurd rfl ho
  | _, _, _, .null, h | _, _, _, .expr _, h | _, _, _, .exprErr _, h
  | _, _, _, .ifThenT _ _ _, h | _, _, _, .ifThenF _, h | _, _, _, .ifThenErr _, h
  | _, _, _, .ifElseT _ _ _, h | _, _, _, .ifElseF _ _, h | _, _, _, .ifElseErr _, h
  | _, _, _, .doBrk _, h | _, _, _, .doBodyErr _ _, h | _, _, _, .doF _ _ _, h
  | _, _, _, .doCondErr _ _ _, h | _, _, _, .doNext _ _ _ _ _, h | _, _, _, .forInit _ _, h
  | _, _, _, .forInitErr _, h | _, _, _, .forF _, h | _, _, _, .forCondErr _, h
  | _, _, _, .forBrk _ _ _, h | _, _, _, .forBodyErr _ _ _ _, h
  | _, _, _, .forStepErr _ _ _ _ _, h | _, _, _, .forNext _ _ _ _ _ _, h | _, _, _, .brk, h
  | _, _, _, .cont, h | _, _, _, .block _, h => by cases h

theorem while_bwd {ce : Expr} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondR dm σ ctx env (some ce) (some c)) (hb : Agree (Plain dm σ) ctx env cb (Exec (eff dm σ) (cval dm σ) · b)) :
    ∀ f m, Plain dm σ m → execStmt ctx env f (.while ce cb) none m ≠ .error .outOfFuel →
      ∃ r, Exec (eff dm σ) (cval dm σ) m (.while c b) r
  | 0, m, _, hf => absurd (exec_zero _ m) hf
  | f + 1, m, pm, hf => by
    rw [exec_while' _ _ _ _ (hb.tame _) (while_tame hb.tame _)] at hf
    have hcf : ccond ctx env f (some ce) m ≠ .error .outOfFuel := by
      intro h'; rw [h'] at hf; exact hf rfl
    have hm := hc.exact pm hcf
    rcases hv : cval dm σ m c with y | ⟨x, m1⟩
    · exact ⟨_, .whileErr hv⟩
    · rw [show condv (cval dm σ) m (some c) = cval dm σ m c from rfl, hv] at hm
      rw [ER.ok hm] at hf
      by_cases hx : x = 0
      · subst hx; exact ⟨_, .whileF hv⟩
      · simp only [show (x != 0) = true by simpa using hx] at hf
        have hbf : execStmt ctx env f cb none m1 ≠ .error .outOfFuel := by
          intro h'; rw [h'] at hf; exact hf rfl
        obtain ⟨rb, hrb, hor⟩ := hb.exact (cval_plain pm hv) hbf
        rcases hor with rfl | eb
        · exact ⟨_, .whileBodyErr hv hx hrb rfl⟩
        rw [eb] at hf
        rcases rb with ⟨o, m2⟩ | u | _
        · cases o with
          | brk => exact ⟨_, .whileBrk hv hx hrb⟩
          | normal =>
            obtain ⟨r, hr⟩ := while_bwd hc hb f m2 (hrb.plain (cval_plain pm hv) rfl) hf
            exact ⟨r, .whileNext hv hx hrb (by decide) hr⟩
          | cont =>
            obtain ⟨r, hr⟩ := while_bwd hc hb f m2 (hrb.plain (cval_plain pm hv) rfl) hf
            exact ⟨r, .whileNext hv hx hrb (by decide) hr⟩
        · exact ⟨_, .whileBodyErr hv hx hrb rfl⟩
        · exact ⟨_, .whileBodyErr hv hx hrb rfl⟩

theorem agree_while {ce : Expr} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondR dm σ ctx env (some ce) (some c)) (hb : Agree (Plain dm σ) ctx env cb (Exec (eff dm σ) (cval dm σ) · b)) :
    Agree (Plain dm σ) ctx env (.while ce cb) (Exec (eff dm σ) (cval dm σ) · (.while c b)) :=
  ⟨fun _ _ pm h hu => while_fwd hc hb h rfl hu pm, while_bwd hc hb, while_tame hb.tame⟩

theorem for_tame {oc cs : Option Expr} {cb : Stmt}
    (hb : ∀ f m, Tame (execStmt ctx env f cb none m)) : ∀ f m, Tame (execStmt ctx env f (.for oc cs cb) none m)
  | 0, m => tame_zero _ _
  | f + 1, m => by
    have ih := for_tame (oc := oc) (cs := cs) hb f
    rw [exec_for _ _ _ _ _ (hb _) ih]
    rcases ccond ctx env f oc m with e | ⟨bb, m1⟩
    · exact tame_error _
    · cases bb
      · intro l m h; cases h
      · simp only
        have hbt := hb f m1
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

-- Structural recursion over `Exec` with the `for` constructors' indices
-- needs more than the default heartbeats to set up (about twice).
set_option maxHeartbeats 400000 in
theorem for_fwd {oc cs : Option Expr} {c st : Option Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondR dm σ ctx env oc c) (hs : StepR dm σ ctx env cs st)
    (hb : Agree (Plain dm σ) ctx env cb (Exec (eff dm σ) (cval dm σ) · b)) :
    ∀ {m s r}, Exec (eff dm σ) (cval dm σ) m s r → s = .for none c st b → r ≠ .unseq → Plain dm σ m →
      ∃ f, execStmt ctx env f (.for oc cs cb) none m = coreOut r
  | m, _, _, .forF hv, rfl => fun hu pm => by
    obtain ⟨N, hN⟩ := hc.up m pm
    have hm := hN N (Nat.le_refl _)
    rw [hv] at hm
    refine ⟨N + 1, ?_⟩
    rw [exec_for _ _ _ _ _ (hb.tame _) (for_tame hb.tame _), ER.ok hm]
    rfl
  | m, _, _, .forCondErr hv, rfl => fun hu pm => by
    obtain ⟨u, rfl⟩ := ofErr_ne hu
    obtain ⟨N, hN⟩ := hc.up m pm
    have hm := hN N (Nat.le_refl _)
    rw [hv] at hm
    refine ⟨N + 1, ?_⟩
    rw [exec_for _ _ _ _ _ (hb.tame _) (for_tame hb.tame _), ER.ub hm]
    rfl
  | m, _, _, .forBrk (x := x) hv hx hbody, rfl => fun hu pm => by
    obtain ⟨N, hN⟩ := hc.up m pm
    obtain ⟨g, hg⟩ := hb.fwd _ _ (condv_plain pm hv) hbody (by intro h; cases h)
    have hm := hN (max N g) (Nat.le_max_left _ _)
    rw [hv] at hm
    refine ⟨max N g + 1, ?_⟩
    rw [exec_for _ _ _ _ _ (hb.tame _) (for_tame hb.tame _), ER.ok hm]
    simp only [show (x != 0) = true by simpa using hx]
    rw [exec_up hg (by intro h; cases h) (Nat.le_max_right _ _)]
    rfl
  | m, _, r, .forBodyErr (x := x) hv hx hbody hfl, rfl => fun hu pm => by
    obtain ⟨N, hN⟩ := hc.up m pm
    obtain ⟨g, hg⟩ := hb.fwd _ _ (condv_plain pm hv) hbody hu
    have hm := hN (max N g) (Nat.le_max_left _ _)
    rw [hv] at hm
    refine ⟨max N g + 1, ?_⟩
    rw [exec_for _ _ _ _ _ (hb.tame _) (for_tame hb.tame _), ER.ok hm]
    simp only [show (x != 0) = true by simpa using hx]
    rw [exec_up hg hu (Nat.le_max_right _ _)]
    obtain ⟨u, rfl⟩ := coreOut_failed hfl hu
    rfl
  | m, _, _, .forStepErr (x := x) (o := o) (m' := m') hv hx hbody ho hst, rfl => fun hu pm => by
    obtain ⟨u, rfl⟩ := ofErr_ne hu
    obtain ⟨N, hN⟩ := hc.up m pm
    obtain ⟨g, hg⟩ := hb.fwd _ _ (condv_plain pm hv) hbody (by intro h; cases h)
    obtain ⟨S, hS⟩ := hs.up m' (hbody.plain (condv_plain pm hv) rfl)
    have hm := hN (max N (max g S)) (by omega)
    rw [hv] at hm
    have hm2 := hS (max N (max g S)) (by omega)
    rw [hst] at hm2
    refine ⟨max N (max g S) + 1, ?_⟩
    rw [exec_for _ _ _ _ _ (hb.tame _) (for_tame hb.tame _), ER.ok hm]
    simp only [show (x != 0) = true by simpa using hx]
    rw [exec_up hg (by intro h; cases h) (by omega)]
    cases o with
    | normal | cont =>
      simp only [coreOut, forNext]
      rw [ER.ub hm2]
      rfl
    | brk => exact absurd rfl ho
  | m, _, r, .forNext (x := x) (o := o) (m' := m') (m'' := m'') hv hx hbody ho hst hrest, rfl =>
    fun hu pm => by
    obtain ⟨N, hN⟩ := hc.up m pm
    obtain ⟨g, hg⟩ := hb.fwd _ _ (condv_plain pm hv) hbody (by intro h; cases h)
    obtain ⟨S, hS⟩ := hs.up m' (hbody.plain (condv_plain pm hv) rfl)
    obtain ⟨w, hw⟩ := for_fwd hc hs hb hrest rfl hu
      (stepv_plain (hbody.plain (condv_plain pm hv) rfl) hst)
    have hm := hN (max N (max g (max S w))) (by omega)
    rw [hv] at hm
    have hm2 := hS (max N (max g (max S w))) (by omega)
    rw [hst] at hm2
    refine ⟨max N (max g (max S w)) + 1, ?_⟩
    rw [exec_for _ _ _ _ _ (hb.tame _) (for_tame hb.tame _), ER.ok hm]
    simp only [show (x != 0) = true by simpa using hx]
    rw [exec_up hg (by intro h; cases h) (by omega)]
    cases o with
    | normal | cont =>
      simp only [coreOut, forNext]
      rw [ER.ok hm2]
      dsimp only
      rw [exec_up hw hu (by omega)]
      rfl
    | brk => exact absurd rfl ho
  | _, _, _, .null, h | _, _, _, .expr _, h | _, _, _, .exprErr _, h
  | _, _, _, .ifThenT _ _ _, h | _, _, _, .ifThenF _, h | _, _, _, .ifThenErr _, h
  | _, _, _, .ifElseT _ _ _, h | _, _, _, .ifElseF _ _, h | _, _, _, .ifElseErr _, h
  | _, _, _, .whileF _, h | _, _, _, .whileErr _, h | _, _, _, .whileBrk _ _ _, h
  | _, _, _, .whileBodyErr _ _ _ _, h | _, _, _, .whileNext _ _ _ _ _, h | _, _, _, .doBrk _, h
  | _, _, _, .doBodyErr _ _, h | _, _, _, .doF _ _ _, h | _, _, _, .doCondErr _ _ _, h
  | _, _, _, .doNext _ _ _ _ _, h | _, _, _, .brk, h | _, _, _, .cont, h | _, _, _, .block _, h => by cases h

theorem for_bwd {oc cs : Option Expr} {c st : Option Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondR dm σ ctx env oc c) (hs : StepR dm σ ctx env cs st)
    (hb : Agree (Plain dm σ) ctx env cb (Exec (eff dm σ) (cval dm σ) · b)) :
    ∀ f m, Plain dm σ m → execStmt ctx env f (.for oc cs cb) none m ≠ .error .outOfFuel →
      ∃ r, Exec (eff dm σ) (cval dm σ) m (.for none c st b) r
  | 0, m, _, hf => absurd (exec_zero _ m) hf
  | f + 1, m, pm, hf => by
    rw [exec_for _ _ _ _ _ (hb.tame _) (for_tame hb.tame _)] at hf
    have hcf : ccond ctx env f oc m ≠ .error .outOfFuel := by
      intro h'; rw [h'] at hf; exact hf rfl
    have hm := hc.exact pm hcf
    rcases hv : condv (cval dm σ) m c with y | ⟨x, m1⟩
    · exact ⟨_, .forCondErr hv⟩
    · rw [hv] at hm
      rw [ER.ok hm] at hf
      by_cases hx : x = 0
      · subst hx; exact ⟨_, .forF hv⟩
      · simp only [show (x != 0) = true by simpa using hx] at hf
        have hbf : execStmt ctx env f cb none m1 ≠ .error .outOfFuel := by
          intro h'; rw [h'] at hf; exact hf rfl
        obtain ⟨rb, hrb, hor⟩ := hb.exact (condv_plain pm hv) hbf
        rcases hor with rfl | eb
        · exact ⟨_, .forBodyErr hv hx hrb rfl⟩
        rw [eb] at hf
        rcases rb with ⟨o, m2⟩ | u | _
        · have step : o ≠ .brk → forNext ctx env f oc cs cb m2 ≠ .error .outOfFuel →
              ∃ r, Exec (eff dm σ) (cval dm σ) m (.for none c st b) r := fun ho hn => by
            unfold forNext at hn
            have hsf : cstep ctx env f cs m2 ≠ .error .outOfFuel := by
              intro h'; rw [h'] at hn; exact hn rfl
            have hm2 := hs.exact (hrb.plain (condv_plain pm hv) rfl) hsf
            rcases hsv : stepv (eff dm σ) m2 st with y | m3
            · exact ⟨_, .forStepErr hv hx hrb ho hsv⟩
            · rw [hsv] at hm2
              rw [ER.ok hm2] at hn
              obtain ⟨r, hr⟩ := for_bwd hc hs hb f m3 (stepv_plain (hrb.plain (condv_plain pm hv) rfl) hsv) hn
              exact ⟨r, .forNext hv hx hrb ho hsv hr⟩
          cases o with
          | brk => exact ⟨_, .forBrk hv hx hrb⟩
          | normal => exact step (by decide) hf
          | cont => exact step (by decide) hf
        · exact ⟨_, .forBodyErr hv hx hrb rfl⟩
        · exact ⟨_, .forBodyErr hv hx hrb rfl⟩

theorem agree_for_loop {oc cs : Option Expr} {c st : Option Ast.Expr} {cb : Stmt}
    {b : Ast.Stmt} (hc : CondR dm σ ctx env oc c) (hs : StepR dm σ ctx env cs st)
    (hb : Agree (Plain dm σ) ctx env cb (Exec (eff dm σ) (cval dm σ) · b)) :
    Agree (Plain dm σ) ctx env (.for oc cs cb) (Exec (eff dm σ) (cval dm σ) · (.for none c st b)) :=
  ⟨fun _ _ pm h hu => for_fwd hc hs hb h rfl hu pm, for_bwd hc hs hb, for_tame hb.tame⟩

theorem exec_expr_inv {m : Mem} {e : Ast.Expr} {r : SRes} (h : Exec (eff dm σ) (cval dm σ) m (.expr (some e)) r) :
    (∃ m', eff dm σ m e = .ok m' ∧ r = .ok .normal m') ∨
      (∃ x, eff dm σ m e = .error x ∧ r = ofErr x) := by
  cases h with
  | expr he => exact .inl ⟨_, he, rfl⟩
  | exprErr he => exact .inr ⟨_, he, rfl⟩

/-- A `for` with a first clause: the core gives the clause as an
expression statement before the loop. -/
theorem agree_for_init {ie : Expr} {k : IntKind} {i : Ast.Expr} {cl : Stmt}
    {c st : Option Ast.Expr} {b : Ast.Stmt} (hi : EvE (Plain dm σ) ctx env ie k (run dm σ · i))
    (hl : Agree (Plain dm σ) ctx env cl (Exec (eff dm σ) (cval dm σ) · (.for none c st b))) :
    Agree (Plain dm σ) ctx env (.seq (.expr ie) cl) (Exec (eff dm σ) (cval dm σ) · (.for (some i) c st b)) := by
  refine (agree_items_cons (l := 0) (agree_expr hi) (agree_items_one (l := 0) hl)).congr
    fun m r => ⟨fun h => ?_, fun h => ?_⟩
  · cases h with
    | next h1 h2 =>
      rcases exec_expr_inv h1 with ⟨m', he, he'⟩ | ⟨x, he, he'⟩
      · cases he'
        cases h2 with
        | next h3 h4 => cases h4; exact .forInit he h3
        | stop h3 _ => exact .forInit he h3
      · cases x <;> cases he'
    | stop h1 hne =>
      rcases exec_expr_inv h1 with ⟨m', he, rfl⟩ | ⟨x, he, rfl⟩
      · exact absurd rfl (hne _)
      · exact .forInitErr he
  · cases h with
    | forInit he hl' =>
      refine .next (.expr he) ?_
      rcases r with ⟨o, m'⟩ | u | _
      · cases o with
        | normal => exact .next hl' .nil
        | _ => exact .stop hl' (by intro _ h; cases h)
      · exact .stop hl' (by intro _ h; cases h)
      · exact .stop hl' (by intro _ h; cases h)
    | forInitErr he =>
      rename_i x
      exact .stop (.exprErr he) (by intro _ h; cases x <;> cases h)

theorem do_tame {ce : Expr} {cb : Stmt} (hb : ∀ f m, Tame (execStmt ctx env f cb none m)) :
    ∀ f m, Tame (execStmt ctx env f (.doWhile cb ce) none m)
  | 0, m => tame_zero _ _
  | f + 1, m => by
    have ih := do_tame (ce := ce) hb f
    rw [exec_do _ _ _ _ (hb _ _) ih]
    have hbt := hb f m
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

theorem do_fwd {ce : Expr} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondR dm σ ctx env (some ce) (some c)) (hb : Agree (Plain dm σ) ctx env cb (Exec (eff dm σ) (cval dm σ) · b)) :
    ∀ {m s r}, Exec (eff dm σ) (cval dm σ) m s r → s = .doWhile b c → r ≠ .unseq → Plain dm σ m →
      ∃ f, execStmt ctx env f (.doWhile cb ce) none m = coreOut r
  | m, _, _, .doBrk hbody, rfl => fun hu pm => by
    obtain ⟨g, hg⟩ := hb.fwd m _ pm hbody (by intro h; cases h)
    refine ⟨g + 1, ?_⟩
    rw [exec_do _ _ _ _ (hb.tame _ _) (do_tame hb.tame _), hg]
    rfl
  | m, _, r, .doBodyErr hbody hfl, rfl => fun hu pm => by
    obtain ⟨g, hg⟩ := hb.fwd m _ pm hbody hu
    refine ⟨g + 1, ?_⟩
    rw [exec_do _ _ _ _ (hb.tame _ _) (do_tame hb.tame _), hg]
    obtain ⟨u, rfl⟩ := coreOut_failed hfl hu
    rfl
  | m, _, _, .doF (o := o) (m' := m') hbody ho hv, rfl => fun hu pm => by
    obtain ⟨g, hg⟩ := hb.fwd m _ pm hbody (by intro h; cases h)
    obtain ⟨N, hN⟩ := hc.up m' (hbody.plain pm rfl)
    have hm := hN (max g N) (Nat.le_max_right _ _)
    rw [show condv (cval dm σ) m' (some c) = cval dm σ m' c from rfl, hv] at hm
    refine ⟨max g N + 1, ?_⟩
    rw [exec_do _ _ _ _ (hb.tame _ _) (do_tame hb.tame _),
      exec_up hg (by intro h; cases h) (Nat.le_max_left _ _)]
    cases o with
    | normal | cont =>
      simp only [coreOut, doNext]
      rw [ER.ok hm]
      rfl
    | brk => exact absurd rfl ho
  | m, _, _, .doCondErr (o := o) (m' := m') hbody ho hv, rfl => fun hu pm => by
    obtain ⟨u, rfl⟩ := ofErr_ne hu
    obtain ⟨g, hg⟩ := hb.fwd m _ pm hbody (by intro h; cases h)
    obtain ⟨N, hN⟩ := hc.up m' (hbody.plain pm rfl)
    have hm := hN (max g N) (Nat.le_max_right _ _)
    rw [show condv (cval dm σ) m' (some c) = cval dm σ m' c from rfl, hv] at hm
    refine ⟨max g N + 1, ?_⟩
    rw [exec_do _ _ _ _ (hb.tame _ _) (do_tame hb.tame _),
      exec_up hg (by intro h; cases h) (Nat.le_max_left _ _)]
    cases o with
    | normal | cont =>
      simp only [coreOut, doNext]
      rw [ER.ub hm]
      rfl
    | brk => exact absurd rfl ho
  | m, _, r, .doNext (o := o) (m' := m') (x := x) hbody ho hv hx hrest, rfl => fun hu pm => by
    obtain ⟨g, hg⟩ := hb.fwd m _ pm hbody (by intro h; cases h)
    obtain ⟨N, hN⟩ := hc.up m' (hbody.plain pm rfl)
    obtain ⟨w, hw⟩ := do_fwd hc hb hrest rfl hu (cval_plain (hbody.plain pm rfl) hv)
    have hm := hN (max g (max N w)) (by omega)
    rw [show condv (cval dm σ) m' (some c) = cval dm σ m' c from rfl, hv] at hm
    refine ⟨max g (max N w) + 1, ?_⟩
    rw [exec_do _ _ _ _ (hb.tame _ _) (do_tame hb.tame _),
      exec_up hg (by intro h; cases h) (by omega)]
    cases o with
    | normal | cont =>
      simp only [coreOut, doNext]
      rw [ER.ok hm]
      simp only [show (x != 0) = true by simpa using hx]
      exact exec_up hw hu (by omega)
    | brk => exact absurd rfl ho
  | _, _, _, .null, h | _, _, _, .expr _, h | _, _, _, .exprErr _, h
  | _, _, _, .ifThenT _ _ _, h | _, _, _, .ifThenF _, h | _, _, _, .ifThenErr _, h
  | _, _, _, .ifElseT _ _ _, h | _, _, _, .ifElseF _ _, h | _, _, _, .ifElseErr _, h
  | _, _, _, .whileF _, h | _, _, _, .whileErr _, h | _, _, _, .whileBrk _ _ _, h
  | _, _, _, .whileBodyErr _ _ _ _, h | _, _, _, .whileNext _ _ _ _ _, h
  | _, _, _, .forInit _ _, h | _, _, _, .forInitErr _, h | _, _, _, .forF _, h
  | _, _, _, .forCondErr _, h | _, _, _, .forBrk _ _ _, h | _, _, _, .forBodyErr _ _ _ _, h
  | _, _, _, .forStepErr _ _ _ _ _, h | _, _, _, .forNext _ _ _ _ _ _, h | _, _, _, .brk, h
  | _, _, _, .cont, h | _, _, _, .block _, h => by cases h

theorem do_bwd {ce : Expr} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondR dm σ ctx env (some ce) (some c)) (hb : Agree (Plain dm σ) ctx env cb (Exec (eff dm σ) (cval dm σ) · b)) :
    ∀ f m, Plain dm σ m → execStmt ctx env f (.doWhile cb ce) none m ≠ .error .outOfFuel →
      ∃ r, Exec (eff dm σ) (cval dm σ) m (.doWhile b c) r
  | 0, m, _, hf => absurd (exec_zero _ m) hf
  | f + 1, m, pm, hf => by
    rw [exec_do _ _ _ _ (hb.tame _ _) (do_tame hb.tame _)] at hf
    have hbf : execStmt ctx env f cb none m ≠ .error .outOfFuel := by
      intro h'; rw [h'] at hf; exact hf rfl
    obtain ⟨rb, hrb, hor⟩ := hb.exact pm hbf
    rcases hor with rfl | eb
    · exact ⟨_, .doBodyErr hrb rfl⟩
    rw [eb] at hf
    rcases rb with ⟨o, m2⟩ | u | _
    · have next : o ≠ .brk → doNext ctx env f cb ce m2 ≠ .error .outOfFuel →
          ∃ r, Exec (eff dm σ) (cval dm σ) m (.doWhile b c) r := fun ho hn => by
        unfold doNext at hn
        have hcf : ccond ctx env f (some ce) m2 ≠ .error .outOfFuel := by
          intro h'; rw [h'] at hn; exact hn rfl
        have hm := hc.exact (hrb.plain pm rfl) hcf
        rcases hv : cval dm σ m2 c with y | ⟨x, m3⟩
        · exact ⟨_, .doCondErr hrb ho hv⟩
        · rw [show condv (cval dm σ) m2 (some c) = cval dm σ m2 c from rfl, hv] at hm
          rw [ER.ok hm] at hn
          by_cases hx : x = 0
          · subst hx; exact ⟨_, .doF hrb ho hv⟩
          · simp only [show (x != 0) = true by simpa using hx] at hn
            obtain ⟨r, hr⟩ := do_bwd hc hb f m3 (cval_plain (hrb.plain pm rfl) hv) hn
            exact ⟨r, .doNext hrb ho hv hx hr⟩
      cases o with
      | brk => exact ⟨_, .doBrk hrb⟩
      | normal => exact next (by decide) hf
      | cont => exact next (by decide) hf
    · exact ⟨_, .doBodyErr hrb rfl⟩
    · exact ⟨_, .doBodyErr hrb rfl⟩

theorem agree_do {ce : Expr} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondR dm σ ctx env (some ce) (some c)) (hb : Agree (Plain dm σ) ctx env cb (Exec (eff dm σ) (cval dm σ) · b)) :
    Agree (Plain dm σ) ctx env (.doWhile cb ce) (Exec (eff dm σ) (cval dm σ) · (.doWhile b c)) :=
  ⟨fun _ _ pm h hu => do_fwd hc hb h rfl hu pm, do_bwd hc hb, do_tame hb.tame⟩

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

theorem elabCond_ok (hs : Sane dm) (hc : ctx.dm = dm) {c : Ast.Expr} {w : String}
    {s s' : Elab.St} {ce : Expr} (ha : Agrees dm σ s ctx env) (hok : exprOk dm σ c = true)
    (he : elabCond c w s = .ok (ce, s')) :
    Keeps s s' ∧ CondR dm σ ctx env (some ce) (some c) := by
  unfold exprOk at hok
  obtain ⟨k, ht⟩ := Option.isSome_iff_exists.1 hok
  unfold elabCond at he
  simp only [bind, StateT.bind, Except.bind] at he
  obtain ⟨⟨v0, s1⟩, h1, he⟩ := bind_ok.1 he
  obtain ⟨⟨v, s2⟩, h2, he⟩ := bind_ok.1 he
  obtain ⟨tv, -, -, i, d, bl, ev⟩ := elab_eff hs hc c _ ha ht h1 h2
  simp only [requireScalar_int tv, truth_int tv] at he
  cases he
  exact ⟨⟨i, d, bl⟩, .some ev⟩

theorem elabEffect_ok (hs : Sane dm) (hc : ctx.dm = dm) {e : Ast.Expr} {s s' : Elab.St}
    {ce : Expr} (ha : Agrees dm σ s ctx env) (hok : exprOk dm σ e = true)
    (he : elabEffect e s = .ok (ce, s')) :
    Keeps s s' ∧ StepR dm σ ctx env (some ce) (some e) := by
  unfold exprOk at hok
  obtain ⟨k, ht⟩ := Option.isSome_iff_exists.1 hok
  unfold elabEffect at he
  simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
  obtain ⟨⟨v0, s1⟩, h1, he⟩ := bind_ok.1 he
  rcases h2 : rval v0 s1 with _ | ⟨v, s2⟩ <;> rw [h2] at he <;> cases he
  obtain ⟨-, -, -, i, d, bl, ev⟩ := elab_eff hs hc e _ ha ht h1 h2
  exact ⟨⟨i, d, bl⟩, .some ev⟩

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

/-- A statement in a block of its own (`Elab.oneBlock`). -/
theorem oneBlock_ok {p : E Stmt} {C : Stmt → Prop} {s s' : Elab.St} {cs : Stmt} (ha : Agrees dm σ s ctx env)
    (ih : ∀ s1 cs s2, Agrees dm σ s1 ctx env → p s1 = .ok (cs, s2) → Keeps s1 s2 ∧ C cs)
    (h : oneBlock p s = .ok (cs, s')) : Keeps s s' ∧ C cs := by
  obtain ⟨k, css, rfl, hq⟩ := inBlock_ok (Q := fun css => ∃ c, css = [c] ∧ C c) ha (fun s1 css s2 ha1 hp => by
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

/-- A body: a statement in a block of its own. -/
theorem body_ok {n : Nat} {b : Ast.Stmt} {s s' : Elab.St} {cs : Stmt}
    (ha : Agrees dm σ s ctx env)
    (ih : ∀ s1 cs s2, Agrees dm σ s1 ctx env → elabStmt n b s1 = .ok (cs, s2) →
      Keeps s1 s2 ∧ Agree (Plain dm σ) ctx env cs (Exec (eff dm σ) (cval dm σ) · b))
    (h : oneBlock (elabStmt n b) s = .ok (cs, s')) :
    Keeps s s' ∧ Agree (Plain dm σ) ctx env cs (Exec (eff dm σ) (cval dm σ) · b) :=
  oneBlock_ok (C := fun cs => Agree (Plain dm σ) ctx env cs (Exec (eff dm σ) (cval dm σ) · b)) ha ih h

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
    exact elabEffect_ok hs hc ha hok heq

theorem mapM_cond_ok (hs : Sane dm) (hc : ctx.dm = dm) {oc : Option Ast.Expr} {w : String}
    {s s' : Elab.St} {cc : Option Expr} (ha : Agrees dm σ s ctx env)
    (hok : oc.all (exprOk dm σ) = true)
    (h : oc.mapM (elabCond · w) s = .ok (cc, s')) :
    Keeps s s' ∧ CondR dm σ ctx env cc oc := by
  cases oc with
  | none =>
    simp only [Option.mapM, pure, StateT.pure, Except.pure] at h
    cases h; exact ⟨Keeps.refl _, .none⟩
  | some c =>
    simp only [Option.all_some] at hok
    simp only [Option.mapM, Functor.map, StateT.map, bind, 
      Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    rename_i v heq
    obtain ⟨ce, s1⟩ := v
    cases h
    exact elabCond_ok hs hc ha hok heq

/-- The claim for statements and block items at one fuel of the
elaborator. -/
def StmtClaim (dm : DataModel) (σ : Denv) (ctx : Ctx Stmt) (env : C.Env) (n : Nat) : Prop :=
  (∀ st s cs s', stmtOk dm σ st = true → Agrees dm σ s ctx env →
    elabStmt n st s = .ok (cs, s') → Keeps s s' ∧ Agree (Plain dm σ) ctx env cs (Exec (eff dm σ) (cval dm σ) · st)) ∧
  (∀ items s css s', itemsOk dm σ items = true → Agrees dm σ s ctx env →
    elabItems n items s = .ok (css, s') →
      Keeps s s' ∧ css.length = items.length ∧ Agree (Plain dm σ) ctx env (seqs css) (ExecItems (eff dm σ) (cval dm σ) · items))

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
        Agree (Plain dm σ) ctx env (seqs css) (ExecItems (eff dm σ) (cval dm σ) · items)) ha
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
        cases hd with
        | some hd => exact ⟨k, agree_expr hd⟩
    | ifThen c t =>
      simp only [stmtOk] at hok
      dsimp only at he
      refine oneBlock_ok
        (C := fun cs => Agree (Plain dm σ) ctx env cs (Exec (eff dm σ) (cval dm σ) · (.ifThen c t))) ha (fun s cs s' ha he => ?_) he
      simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hkc, hok⟩ := hok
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
      refine oneBlock_ok
        (C := fun cs => Agree (Plain dm σ) ctx env cs (Exec (eff dm σ) (cval dm σ) · (.ifElse c t e))) ha (fun s cs s' ha he => ?_) he
      simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
      simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨hkc, hokt⟩, hoke⟩ := hok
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
      refine oneBlock_ok
        (C := fun cs => Agree (Plain dm σ) ctx env cs (Exec (eff dm σ) (cval dm σ) · (.while c b))) ha (fun s cs s' ha he => ?_) he
      simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hkc, hok⟩ := hok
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
      obtain ⟨k2, hb⟩ := inLoop_ok (Q := fun cb => Agree (Plain dm σ) ctx env cb (Exec (eff dm σ) (cval dm σ) · b))
        (ha.keeps k1) (fun s1 x s2 ha1 hp => body_ok ha1
          (fun s1 cs s2 ha1 hp => ih.1 b s1 cs s2 hok ha1 hp) hp) heq2
      exact ⟨k1.trans k2, agree_while hc1 hb⟩
    | doWhile b c =>
      simp only [stmtOk] at hok
      dsimp only at he
      refine oneBlock_ok
        (C := fun cs => Agree (Plain dm σ) ctx env cs (Exec (eff dm σ) (cval dm σ) · (.doWhile b c))) ha (fun s cs s' ha he => ?_) he
      simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hkc, hok⟩ := hok
      split at he
      · cases he
      rename_i v heq
      obtain ⟨cb, s1⟩ := v
      obtain ⟨k1, hb⟩ := inLoop_ok (Q := fun cb => Agree (Plain dm σ) ctx env cb (Exec (eff dm σ) (cval dm σ) · b)) ha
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
      refine oneBlock_ok
        (C := fun cs => Agree (Plain dm σ) ctx env cs (Exec (eff dm σ) (cval dm σ) · (.for i c st b))) ha (fun s cs s' ha he => ?_) he
      unfold forStmt at he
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
      obtain ⟨k4, hb⟩ := inLoop_ok (Q := fun cb => Agree (Plain dm σ) ctx env cb (Exec (eff dm σ) (cval dm σ) · b))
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
            show Agree (Plain dm σ) ctx env (.seq c (seqs (c2 :: cr))) _
            exact agree_items_cons h1 h2

theorem stmtClaim (hs : Sane dm) (hc : ctx.dm = dm) : ∀ n, StmtClaim dm σ ctx env n
  | 0 => stmtClaim_zero
  | n + 1 => stmtClaim_succ hs hc (stmtClaim hs hc n)

/-- The elaborator on statements whose expressions may have side
effects: where its scopes agree with the identifiers of the semantics,
the core statement it gives for a statement of the fragment refines the
statement's execution (`Exec`). Every result of the execution other
than unsequenced accesses to an object (§6.5p2), the core statement
gives for some fuel: the same way of completing and the same memory, or
the same undefined behaviour. And wherever the core statement does not
run out of fuel, the execution has a result, and the core gives that
result unless it is unsequenced accesses, whose behaviour is undefined
and which the core may complete in any way. All this in the memories whose
objects of character type in scope hold numbers (`Plain`), as they do after
every execution from such a memory (`Exec.plain`). -/
theorem elab_stmt (hs : Sane dm) (hc : ctx.dm = dm) {n : Nat} {st : Ast.Stmt}
    {s s' : Elab.St} {cs : Stmt} (hok : stmtOk dm σ st = true) (ha : Agrees dm σ s ctx env)
    (he : elabStmt n st s = .ok (cs, s')) :
    (∀ m r, Plain dm σ m → Exec (eff dm σ) (cval dm σ) m st r → r ≠ .unseq →
      ∃ f, execStmt ctx env f cs none m = coreOut r) ∧
    (∀ f m, Plain dm σ m → execStmt ctx env f cs none m ≠ .error .outOfFuel →
      ∃ r, Exec (eff dm σ) (cval dm σ) m st r ∧ (r = .unseq ∨ execStmt ctx env f cs none m = coreOut r)) :=
  have h := ((stmtClaim hs hc n).1 st s cs s' hok ha he).2
  ⟨h.fwd, fun _ _ pm hf => h.exact pm hf⟩

/-- A statement whose execution does not end (a loop that runs forever)
gives a core statement that runs out of fuel for every fuel. -/
theorem elab_stmt_diverges (hs : Sane dm) (hc : ctx.dm = dm) {n : Nat} {st : Ast.Stmt}
    {s s' : Elab.St} {cs : Stmt} (hok : stmtOk dm σ st = true) (ha : Agrees dm σ s ctx env)
    (he : elabStmt n st s = .ok (cs, s')) {m : Mem} (pm : Plain dm σ m)
    (hd : ∀ r, ¬ Exec (eff dm σ) (cval dm σ) m st r) (f : Nat) :
    execStmt ctx env f cs none m = .error .outOfFuel := by
  by_cases h : execStmt ctx env f cs none m = .error .outOfFuel
  · exact h
  obtain ⟨r, hr⟩ := ((stmtClaim hs hc n).1 st s cs s' hok ha he).2.bwd f m pm h
  exact absurd hr (hd r)

end safecc.Front.Sem
