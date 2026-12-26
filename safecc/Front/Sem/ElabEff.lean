-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Effect
import safecc.Front.Sem.ElabAssign

/-!
# The elaborator on integer expressions with side effects

The theorem (`elab_eff`): for an expression of the fourth fragment
(`safecc.Front.Sem.Effect`), the core expression the elaborator gives
evaluates, in the core interpreter, in any memory whose objects of character
type in scope hold numbers (`Plain`), which it keeps so, to the value and the
memory `run` gives, or stops with the same undefined behaviour, wherever
`run` does not find unsequenced accesses. Where it does, the behaviour
is undefined (§6.5p2), and nothing is claimed.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : Denv} {P : Mem → Prop}

/-- The core result `c` is what the surface result `r` says: the value
at kind `k` and the memory, or the same undefined behaviour; anything
for unsequenced accesses. -/
def coreE (k : IntKind) : Except Err (Int × Mem × Foot) → Except Stop (Value × Mem) → Prop
  | .ok (x, m', _), c => c = .ok (.int k x, m')
  | .error (.ub u), c => c = .error (.ub u)
  | .error .unseq, _ | .error .room, _ | .error .clobbered, _ => True

/-- The core expression `ce` evaluates, with enough fuel, in every
memory of which `P` holds, as `r` says (`coreE`), and keeps `P`. -/
def EvE (P : Mem → Prop) (ctx : Ctx Stmt) (env : C.Env) (ce : Expr) (k : IntKind)
    (r : Mem → Except Err (Int × Mem × Foot)) : Prop :=
  (∃ N, ∀ f, N ≤ f → ∀ m, P m → coreE k (r m) (evalRv ctx env f ce m)) ∧
    ∀ m, P m → ∀ x m' fp, r m = .ok (x, m', fp) → P m'

variable {ctx : Ctx Stmt} {env : C.Env}

theorem lift_ok {α : Type} {x : Except UB α} {a : α} (h : lift x = .ok a) : x = .ok a := by
  cases x <;> simp_all [lift, Except.mapError]

theorem EvE.congr {ce : Expr} {k : IntKind} {r r' : Mem → Except Err (Int × Mem × Foot)}
    (h : EvE P ctx env ce k r) (he : ∀ m, r m = r' m) : EvE P ctx env ce k r' := by
  obtain ⟨⟨N, hN⟩, hk⟩ := h
  exact ⟨⟨N, fun f hf m pm => by rw [← he m]; exact hN f hf m pm⟩,
    fun m pm x m' fp hr => hk m pm x m' fp (by rw [he m]; exact hr)⟩

/-- What a composite evaluation leaves is what its last part leaves. -/
macro "keep!" h:ident : tactic => `(tactic| (
  try simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at $h:ident
  repeat' split at $h:ident
  all_goals first
    | (cases $h:ident; assumption)
    | (cases $h:ident; done)))

/-- What `coreE` says of a core result, by the surface result. -/
theorem coreE_ok {k : IntKind} {x : Int} {m' : Mem} {fp : Foot} {c : Except Stop (Value × Mem)}
    (h : coreE k (.ok (x, m', fp)) c) : c = .ok (.int k x, m') := h

theorem coreE_ub {k : IntKind} {u : UB} {c : Except Stop (Value × Mem)}
    (h : coreE k (.error (.ub u)) c) : c = .error (.ub u) := h

/-- The plumbing of the interpreter and of the surface semantics, unfolded. -/
macro "ee_simp" : tactic => `(tactic| simp [act, coreE, Interp.asPromInt, Interp.opLeft, Interp.opLeft?, lift, Except.mapError, bind, StateT.bind,
  Except.bind, pure, StateT.pure, Except.pure, Interp.liftUB, throw, throwThe, MonadExceptOf.throw,
  StateT.lift, Functor.map, Except.map, Fault.toStop, get, getThe, MonadStateOf.get, StateT.get,
  *])

macro "ee_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [act, coreE, Interp.asPromInt, Interp.opLeft, Interp.opLeft?, lift, Except.mapError, bind, StateT.bind,
  Except.bind, pure, StateT.pure, Except.pure, Interp.liftUB, throw, throwThe, MonadExceptOf.throw,
  StateT.lift, Functor.map, Except.map, Fault.toStop, get, getThe, MonadStateOf.get, StateT.get,
  $ts,*, *])

theorem EvE.binop {op : DataModel.ArithOp} {k k2 : IntKind} {e1 e2 : Expr}
    {r1 r2 : Mem → Except Err (Int × Mem × Foot)} (hc : ctx.dm = dm)
    (h1 : EvE P ctx env e1 k r1) (h2 : EvE P ctx env e2 k2 r2) (hk : op.isShift = false → k2 = k) :
    EvE P ctx env (.binop op k e1 e2) k (fun m => do
      let (x, m1, fa) ← r1 m
      let (y, m2, fb) ← r2 m1
      if fa.clash fb then throw .unseq
      let v ← lift (dm.arith op k x y)
      pure (v, m2, fa.union fb)) := by
  obtain ⟨⟨N1, hN1⟩, q1⟩ := h1
  obtain ⟨⟨N2, hN2⟩, q2⟩ := h2
  refine ⟨⟨max N1 N2 + 1, fun f hf m pm => ?_⟩, fun m pm x m' fp hx => by
    dsimp only [bind, Except.bind] at hx
    rcases hr1 : r1 m with e | ⟨y, m1, fa⟩
    · simp only [hr1] at hx; cases hx
    have p1 := q1 m pm _ _ _ hr1
    have p2 := q2 m1 p1
    simp only [hr1] at hx
    rcases hr2 : r2 m1 with e | ⟨z, m2, fb⟩
    · simp only [hr2] at hx; keep! hx
    have p2 := p2 _ _ _ hr2
    simp only [hr2] at hx
    keep! hx⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  have e1 := hN1 f (by omega) m pm
  rcases hr1 : r1 m with (u | _ | _ | _) | ⟨x, m1, fa⟩
  · rw [hr1] at e1; ee_simp [coreE_ub e1]
  · ee_simp
  · ee_simp
  · ee_simp
  · rw [hr1] at e1
    have e2 := hN2 f (by omega) m1 (q1 m pm _ _ _ hr1)
    rcases hr2 : r2 m1 with (u | _ | _ | _) | ⟨y, m2, fb⟩
    · rw [hr2] at e2; ee_simp [coreE_ok e1, coreE_ub e2, Interp.asIntOf]
    · ee_simp
    · ee_simp
    · ee_simp
    · rw [hr2] at e2
      cases hcl : fa.clash fb
      · cases hs : op.isShift
        · have := hk hs
          subst this
          cases hr : dm.arith op k2 x y <;>
            ee_simp [coreE_ok e1, coreE_ok e2, Interp.binopVal, Interp.asIntOf, Interp.asInt, hc]
        · cases hr : dm.arith op k x y <;>
            ee_simp [coreE_ok e1, coreE_ok e2, Interp.binopVal, Interp.asIntOf, Interp.asInt, hc]
      · ee_simp

theorem EvE.const (hc : ctx.dm = dm) {k : IntKind} {v : Int} (h : dm.inRange k v) :
    EvE P ctx env (.intConst k v) k (fun m => .ok (v, m, {})) := by
  refine ⟨⟨1, fun f hf m _ => ?_⟩, fun m pm x m' fp hx => by cases hx; exact pm⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  simp [act, Interp.constVal, hc, h, coreE, pure, StateT.pure, Except.pure]

theorem EvE.load (hc : ctx.dm = dm) {k : IntKind} {c : Ident} {p : Pointer}
    (hP : ∀ m, P m → ∀ bs, m.loadBytes p (dm.sizeOf k) (dm.sizeOf k) = .ok bs →
      decodeIntVal dm k bs = .int k <$> Mem.decodeInt dm k bs)
    (hl : (env.lookup c <|> ctx.globals.lookup c) = some p) :
    EvE P ctx env (.load (.int k) (.var c)) k (fun m => do
      let v ← lift (readInt dm m k p)
      pure (v, m, { rd := [p] })) := by
  obtain ⟨N, hN⟩ := Ev.load (env := env) hc hP hl
  refine ⟨⟨N, fun f hf m pm => ?_⟩, fun m pm x m' fp hx => by
    obtain ⟨_, -, hx⟩ := bind_ok.1 hx
    cases hx; exact pm⟩
  rw [hN f hf m pm]
  cases h : readInt dm m k p <;> ee_simp [coreRes]

theorem EvE.cast (hc : ctx.dm = dm) {ce : Expr} {ka k : IntKind}
    {r : Mem → Except Err (Int × Mem × Foot)} (h : EvE P ctx env ce ka r) (src : CType) :
    EvE P ctx env (.cast src (.int k) ce) k (fun m => do
      let (x, m1, fe) ← r m
      pure (dm.convert k x, m1, fe)) := by
  obtain ⟨⟨N, hN⟩, q1⟩ := h
  refine ⟨⟨N + 1, fun f hf m pm => ?_⟩, fun m pm x m' fp hx => by
    dsimp only [bind, Except.bind] at hx
    rcases hr1 : r m with e | ⟨y, m1, fa⟩
    · simp only [hr1] at hx; cases hx
    have p1 := q1 m pm _ _ _ hr1
    simp only [hr1] at hx
    keep! hx⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  have e1 := hN f (by omega) m pm
  rcases hr : r m with (u | _ | _ | _) | ⟨x, m1, fe⟩
  · rw [hr] at e1; ee_simp [coreE_ub e1]
  · ee_simp
  · ee_simp
  · ee_simp
  · rw [hr] at e1; ee_simp [coreE_ok e1, Interp.castVal, hc]

theorem EvE.neg {ce : Expr} {k : IntKind} {r : Mem → Except Err (Int × Mem × Foot)}
    (hc : ctx.dm = dm) (h : EvE P ctx env ce k r) :
    EvE P ctx env (.unop .neg k ce) k (fun m => do
      let (x, m1, fe) ← r m
      let v ← lift (dm.neg k x)
      pure (v, m1, fe)) := by
  obtain ⟨⟨N, hN⟩, q1⟩ := h
  refine ⟨⟨N + 1, fun f hf m pm => ?_⟩, fun m pm x m' fp hx => by
    dsimp only [bind, Except.bind] at hx
    rcases hr1 : r m with e | ⟨y, m1, fa⟩
    · simp only [hr1] at hx; cases hx
    have p1 := q1 m pm _ _ _ hr1
    simp only [hr1] at hx
    keep! hx⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  have e1 := hN f (by omega) m pm
  rcases hr : r m with (u | _ | _ | _) | ⟨x, m1, fe⟩
  · rw [hr] at e1; ee_simp [coreE_ub e1]
  · ee_simp
  · ee_simp
  · ee_simp
  · rw [hr] at e1
    cases hx : dm.neg k x <;> ee_simp [coreE_ok e1, Interp.unopVal, Interp.asIntOf, hc]

theorem EvE.bnot {ce : Expr} {k : IntKind} {r : Mem → Except Err (Int × Mem × Foot)}
    (hc : ctx.dm = dm) (h : EvE P ctx env ce k r) :
    EvE P ctx env (.unop .bnot k ce) k (fun m => do
      let (x, m1, fe) ← r m
      pure (dm.bnot k x, m1, fe)) := by
  obtain ⟨⟨N, hN⟩, q1⟩ := h
  refine ⟨⟨N + 1, fun f hf m pm => ?_⟩, fun m pm x m' fp hx => by
    dsimp only [bind, Except.bind] at hx
    rcases hr1 : r m with e | ⟨y, m1, fa⟩
    · simp only [hr1] at hx; cases hx
    have p1 := q1 m pm _ _ _ hr1
    simp only [hr1] at hx
    keep! hx⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  have e1 := hN f (by omega) m pm
  rcases hr : r m with (u | _ | _ | _) | ⟨x, m1, fe⟩
  · rw [hr] at e1; ee_simp [coreE_ub e1]
  · ee_simp
  · ee_simp
  · ee_simp
  · rw [hr] at e1; ee_simp [coreE_ok e1, Interp.unopVal, Interp.asIntOf, hc]

theorem EvE.lnot {ce : Expr} {k : IntKind} {r : Mem → Except Err (Int × Mem × Foot)}
    (h : EvE P ctx env ce k r) :
    EvE P ctx env (.lnot ce) .int (fun m => do
      let (x, m1, fe) ← r m
      pure (bit (x == 0), m1, fe)) := by
  obtain ⟨⟨N, hN⟩, q1⟩ := h
  refine ⟨⟨N + 1, fun f hf m pm => ?_⟩, fun m pm x m' fp hx => by
    dsimp only [bind, Except.bind] at hx
    rcases hr1 : r m with e | ⟨y, m1, fa⟩
    · simp only [hr1] at hx; cases hx
    have p1 := q1 m pm _ _ _ hr1
    simp only [hr1] at hx
    keep! hx⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  have e1 := hN f (by omega) m pm
  rcases hr : r m with (u | _ | _ | _) | ⟨x, m1, fe⟩
  · rw [hr] at e1; ee_simp [coreE_ub e1]
  · ee_simp
  · ee_simp
  · ee_simp
  · rw [hr] at e1
    by_cases hx : x = 0 <;> ee_simp [coreE_ok e1, Interp.lnotVal, Interp.truth, intVal, bit]

theorem EvE.cmp {op : DataModel.CmpOp} {k : IntKind} {e1 e2 : Expr}
    {r1 r2 : Mem → Except Err (Int × Mem × Foot)}
    (h1 : EvE P ctx env e1 k r1) (h2 : EvE P ctx env e2 k r2) :
    EvE P ctx env (.cmp op k e1 e2) .int (fun m => do
      let (x, m1, fa) ← r1 m
      let (y, m2, fb) ← r2 m1
      if fa.clash fb then throw .unseq
      pure (DataModel.cmp op x y, m2, fa.union fb)) := by
  obtain ⟨⟨N1, hN1⟩, q1⟩ := h1
  obtain ⟨⟨N2, hN2⟩, q2⟩ := h2
  refine ⟨⟨max N1 N2 + 1, fun f hf m pm => ?_⟩, fun m pm x m' fp hx => by
    dsimp only [bind, Except.bind] at hx
    rcases hr1 : r1 m with e | ⟨y, m1, fa⟩
    · simp only [hr1] at hx; cases hx
    have p1 := q1 m pm _ _ _ hr1
    have p2 := q2 m1 p1
    simp only [hr1] at hx
    rcases hr2 : r2 m1 with e | ⟨z, m2, fb⟩
    · simp only [hr2] at hx; keep! hx
    have p2 := p2 _ _ _ hr2
    simp only [hr2] at hx
    keep! hx⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  have e1 := hN1 f (by omega) m pm
  rcases hr1 : r1 m with (u | _ | _ | _) | ⟨x, m1, fa⟩
  · rw [hr1] at e1; ee_simp [coreE_ub e1]
  · ee_simp
  · ee_simp
  · ee_simp
  · rw [hr1] at e1
    have e2 := hN2 f (by omega) m1 (q1 m pm _ _ _ hr1)
    rcases hr2 : r2 m1 with (u | _ | _ | _) | ⟨y, m2, fb⟩
    · rw [hr2] at e2; ee_simp [coreE_ok e1, coreE_ub e2, Interp.asIntOf]
    · ee_simp
    · ee_simp
    · ee_simp
    · rw [hr2] at e2
      cases hcl : fa.clash fb
      · ee_simp [coreE_ok e1, coreE_ok e2, Interp.cmpVal, Interp.asIntOf]
      · ee_simp

theorem EvE.logAnd {k1 k2 : IntKind} {e1 e2 : Expr} {r1 r2 : Mem → Except Err (Int × Mem × Foot)}
    (h1 : EvE P ctx env e1 k1 r1) (h2 : EvE P ctx env e2 k2 r2) :
    EvE P ctx env (.logAnd e1 e2) .int (fun m => do
      let (x, m1, fa) ← r1 m
      if x == 0 then pure (0, m1, fa.settle) else do
        let (y, m2, fb) ← r2 m1
        pure (bit (y != 0), m2, fa.seq fb)) := by
  obtain ⟨⟨N1, hN1⟩, q1⟩ := h1
  obtain ⟨⟨N2, hN2⟩, q2⟩ := h2
  refine ⟨⟨max N1 N2 + 1, fun f hf m pm => ?_⟩, fun m pm x m' fp hx => by
    dsimp only [bind, Except.bind] at hx
    rcases hr1 : r1 m with e | ⟨y, m1, fa⟩
    · simp only [hr1] at hx; cases hx
    have p1 := q1 m pm _ _ _ hr1
    have p2 := q2 m1 p1
    simp only [hr1] at hx
    rcases hr2 : r2 m1 with e | ⟨z, m2, fb⟩
    · simp only [hr2] at hx; keep! hx
    have p2 := p2 _ _ _ hr2
    simp only [hr2] at hx
    keep! hx⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  have e1 := hN1 f (by omega) m pm
  rcases hr1 : r1 m with (u | _ | _ | _) | ⟨x, m1, fa⟩
  · rw [hr1] at e1; ee_simp [coreE_ub e1]
  · ee_simp
  · ee_simp
  · ee_simp
  · rw [hr1] at e1
    by_cases hx : x = 0
    · ee_simp [coreE_ok e1, Interp.truth, intVal]
    · have e2 := hN2 f (by omega) m1 (q1 m pm _ _ _ hr1)
      rcases hr2 : r2 m1 with (u | _ | _ | _) | ⟨y, m2, fb⟩
      · rw [hr2] at e2; ee_simp [coreE_ok e1, coreE_ub e2, Interp.truth]
      · ee_simp
      · ee_simp
      · ee_simp
      · rw [hr2] at e2
        ee_simp [coreE_ok e1, coreE_ok e2, Interp.truth, Interp.truthVal, intVal, bit]

theorem EvE.logOr {k1 k2 : IntKind} {e1 e2 : Expr} {r1 r2 : Mem → Except Err (Int × Mem × Foot)}
    (h1 : EvE P ctx env e1 k1 r1) (h2 : EvE P ctx env e2 k2 r2) :
    EvE P ctx env (.logOr e1 e2) .int (fun m => do
      let (x, m1, fa) ← r1 m
      if x == 0 then do
        let (y, m2, fb) ← r2 m1
        pure (bit (y != 0), m2, fa.seq fb)
      else pure (1, m1, fa.settle)) := by
  obtain ⟨⟨N1, hN1⟩, q1⟩ := h1
  obtain ⟨⟨N2, hN2⟩, q2⟩ := h2
  refine ⟨⟨max N1 N2 + 1, fun f hf m pm => ?_⟩, fun m pm x m' fp hx => by
    dsimp only [bind, Except.bind] at hx
    rcases hr1 : r1 m with e | ⟨y, m1, fa⟩
    · simp only [hr1] at hx; cases hx
    have p1 := q1 m pm _ _ _ hr1
    have p2 := q2 m1 p1
    simp only [hr1] at hx
    rcases hr2 : r2 m1 with e | ⟨z, m2, fb⟩
    · simp only [hr2] at hx; keep! hx
    have p2 := p2 _ _ _ hr2
    simp only [hr2] at hx
    keep! hx⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  have e1 := hN1 f (by omega) m pm
  rcases hr1 : r1 m with (u | _ | _ | _) | ⟨x, m1, fa⟩
  · rw [hr1] at e1; ee_simp [coreE_ub e1]
  · ee_simp
  · ee_simp
  · ee_simp
  · rw [hr1] at e1
    by_cases hx : x = 0
    · have e2 := hN2 f (by omega) m1 (q1 m pm _ _ _ hr1)
      rcases hr2 : r2 m1 with (u | _ | _ | _) | ⟨y, m2, fb⟩
      · rw [hr2] at e2; ee_simp [coreE_ok e1, coreE_ub e2, Interp.truth]
      · ee_simp
      · ee_simp
      · ee_simp
      · rw [hr2] at e2
        ee_simp [coreE_ok e1, coreE_ok e2, Interp.truth, Interp.truthVal, intVal, bit]
    · ee_simp [coreE_ok e1, Interp.truth, intVal]

theorem EvE.cond {kc k : IntKind} {c e1 e2 : Expr} {rc r1 r2 : Mem → Except Err (Int × Mem × Foot)}
    (hc : EvE P ctx env c kc rc) (h1 : EvE P ctx env e1 k r1) (h2 : EvE P ctx env e2 k r2) :
    EvE P ctx env (.cond c e1 e2) k (fun m => do
      let (x, m1, fc) ← rc m
      if x != 0 then do
        let (y, m2, fa) ← r1 m1
        pure (y, m2, fc.seq fa)
      else do
        let (y, m2, fb) ← r2 m1
        pure (y, m2, fc.seq fb)) := by
  obtain ⟨⟨Nc, hNc⟩, kc'⟩ := hc
  obtain ⟨⟨N1, hN1⟩, q1⟩ := h1
  obtain ⟨⟨N2, hN2⟩, q2⟩ := h2
  refine ⟨⟨max Nc (max N1 N2) + 1, fun f hf m pm => ?_⟩, fun m pm x m' fp hx => by
    dsimp only [bind, Except.bind] at hx
    rcases hrc : rc m with e | ⟨y, m1, fc⟩
    · simp only [hrc] at hx; cases hx
    have p1 := kc' m pm _ _ _ hrc
    simp only [hrc] at hx
    rcases hr1 : r1 m1 with e | ⟨z, m2, fa⟩ <;> rcases hr2 : r2 m1 with e' | ⟨z', m2', fb⟩ <;>
      simp only [hr1, hr2] at hx
    · keep! hx
    · have := q2 m1 p1 _ _ _ hr2; keep! hx
    · have := q1 m1 p1 _ _ _ hr1; keep! hx
    · have := q1 m1 p1 _ _ _ hr1; have := q2 m1 p1 _ _ _ hr2; keep! hx⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  have ec := hNc f (by omega) m pm
  rcases hrc : rc m with (u | _ | _ | _) | ⟨x, m1, fc⟩
  · rw [hrc] at ec; ee_simp [coreE_ub ec]
  · ee_simp
  · ee_simp
  · ee_simp
  · rw [hrc] at ec
    by_cases hx : x = 0
    · have e2 := hN2 f (by omega) m1 (kc' m pm _ _ _ hrc)
      rcases hr2 : r2 m1 with (u | _ | _ | _) | ⟨y, m2, fb⟩
      · rw [hr2] at e2; ee_simp [coreE_ok ec, coreE_ub e2, Interp.truth]
      · ee_simp
      · ee_simp
      · ee_simp
      · rw [hr2] at e2; ee_simp [coreE_ok ec, coreE_ok e2, Interp.truth]
    · have e1 := hN1 f (by omega) m1 (kc' m pm _ _ _ hrc)
      rcases hr1 : r1 m1 with (u | _ | _ | _) | ⟨y, m2, fa⟩
      · rw [hr1] at e1; ee_simp [coreE_ok ec, coreE_ub e1, Interp.truth]
      · ee_simp
      · ee_simp
      · ee_simp
      · rw [hr1] at e1; ee_simp [coreE_ok ec, coreE_ok e1, Interp.truth]

theorem EvE.comma {k1 k2 : IntKind} {e1 e2 : Expr} {r1 r2 : Mem → Except Err (Int × Mem × Foot)}
    (h1 : EvE P ctx env e1 k1 r1) (h2 : EvE P ctx env e2 k2 r2) :
    EvE P ctx env (.comma e1 e2) k2 (fun m => do
      let (_, m1, fa) ← r1 m
      let (y, m2, fb) ← r2 m1
      pure (y, m2, fa.seq fb)) := by
  obtain ⟨⟨N1, hN1⟩, q1⟩ := h1
  obtain ⟨⟨N2, hN2⟩, q2⟩ := h2
  refine ⟨⟨max N1 N2 + 1, fun f hf m pm => ?_⟩, fun m pm x m' fp hx => by
    dsimp only [bind, Except.bind] at hx
    rcases hr1 : r1 m with e | ⟨y, m1, fa⟩
    · simp only [hr1] at hx; cases hx
    have p1 := q1 m pm _ _ _ hr1
    have p2 := q2 m1 p1
    simp only [hr1] at hx
    rcases hr2 : r2 m1 with e | ⟨z, m2, fb⟩
    · simp only [hr2] at hx; keep! hx
    have p2 := p2 _ _ _ hr2
    simp only [hr2] at hx
    keep! hx⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  have e1 := hN1 f (by omega) m pm
  rcases hr1 : r1 m with (u | _ | _ | _) | ⟨x, m1, fa⟩
  · rw [hr1] at e1; ee_simp [coreE_ub e1]
  · ee_simp
  · ee_simp
  · ee_simp
  · rw [hr1] at e1
    have e2 := hN2 f (by omega) m1 (q1 m pm _ _ _ hr1)
    rcases hr2 : r2 m1 with (u | _ | _ | _) | ⟨y, m2, fb⟩
    · rw [hr2] at e2; ee_simp [coreE_ok e1, coreE_ub e2]
    · ee_simp
    · ee_simp
    · ee_simp
    · rw [hr2] at e2; ee_simp [coreE_ok e1, coreE_ok e2]

theorem EvE.assign (hs : Sane dm) (hc : ctx.dm = dm) {k : IntKind} {c : Ident} {p : Pointer}
    {rhs : Expr} {r : Mem → Except Err (Int × Mem × Foot)}
    (hP : ∀ m, P m → ∀ bs, m.loadBytes p (dm.sizeOf k) (dm.sizeOf k) = .ok bs →
      decodeIntVal dm k bs = .int k <$> Mem.decodeInt dm k bs)
    (hst : ∀ m m' z, P m → writeInt dm m k p z = .ok m' → P m')
    (hl : (env.lookup c <|> ctx.globals.lookup c) = some p) (h : EvE P ctx env rhs k r) :
    EvE P ctx env (.assign (.int k) (.var c) rhs) k (fun m => do
      let (y, m1, fr) ← r m
      if fr.pend.contains p then throw .unseq
      let m' ← lift (writeInt dm m1 k p (dm.convert k y))
      let z ← lift (readInt dm m' k p)
      pure (z, m', ⟨fr.rd, p :: fr.wr, p :: fr.pend⟩)) := by
  obtain ⟨⟨N, hN⟩, q1⟩ := h
  refine ⟨⟨N + 2, fun f hf m pm => ?_⟩, fun m pm x m' fp hx => by
    obtain ⟨⟨y, m1, fr⟩, h1, hx⟩ := bind_ok.1 hx
    have p1 := q1 m pm _ _ _ h1
    dsimp only at hx
    split at hx
    · cases hx
    obtain ⟨m2, h2, hx⟩ := bind_ok.1 hx
    obtain ⟨z, -, hx⟩ := bind_ok.1 hx
    cases hx
    exact hst _ _ _ p1 (lift_ok h2)⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g', f = g' + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  have e1 := hN (g + 1) (by omega) m pm
  simp only [bind, StateT.bind]
  rw [evalLv]
  have cc := convert_convert hs k
  rcases hr : r m with (u | _ | _ | _) | ⟨y, m1, fr⟩
  · rw [hr] at e1; ee_simp [coreE_ub e1, Interp.lookupVar]
  · ee_simp
  · ee_simp
  · ee_simp
  · rw [hr] at e1
    cases hp : fr.pend.contains p
    · have hp' : p ∉ fr.pend := by simpa using hp
      cases hw : writeInt dm m1 k p (dm.convert k y) with
      | error u =>
        unfold writeInt at hw
        ee_simp [coreE_ok e1, Interp.lookupVar, Interp.assignVal, Interp.storeVal,
          Interp.sizeAlignOf, sizeAlign, set, StateT.set, MonadStateOf.set, writeInt]
      | ok m' =>
        have hP := hP m' (hst _ _ _ (q1 m pm _ _ _ hr) hw)
        unfold writeInt at hw
        cases h1 : m'.loadBytes p (dm.sizeOf k) (dm.sizeOf k) with
        | error u =>
          ee_simp [coreE_ok e1, Interp.lookupVar, Interp.assignVal, Interp.storeVal,
            Interp.sizeAlignOf, sizeAlign, set, StateT.set, MonadStateOf.set, Interp.loadVal,
            writeInt, readInt]
        | ok bs =>
          have hP := hP bs h1
          cases h2 : Mem.decodeInt dm k bs <;>
          ee_simp [coreE_ok e1, Interp.lookupVar, Interp.assignVal, Interp.storeVal,
            Interp.sizeAlignOf, sizeAlign, set, StateT.set, MonadStateOf.set, Interp.loadVal,
            writeInt, readInt]
    · have hp' : p ∈ fr.pend := by simpa using hp
      ee_simp

theorem EvE.assignOp (hs : Sane dm) (hc : ctx.dm = dm) {lk ck kr : IntKind}
    {op : DataModel.ArithOp} {post : Bool} {c : Ident} {p : Pointer} {rhs : Expr}
    {r : Mem → Except Err (Int × Mem × Foot)}
    (hP : ∀ m, P m → ∀ bs, m.loadBytes p (dm.sizeOf lk) (dm.sizeOf lk) = .ok bs →
      decodeIntVal dm lk bs = .int lk <$> Mem.decodeInt dm lk bs)
    (hst : ∀ m m' z, P m → writeInt dm m lk p z = .ok m' → P m')
    (hl : (env.lookup c <|> ctx.globals.lookup c) = some p) (h : EvE P ctx env rhs kr r)
    (hk : op.isShift = false → kr = ck) :
    EvE P ctx env (.assignOp lk op ck post (.var c) rhs) lk (fun m => do
      let (v, m1, fr) ← r m
      if fr.wr.contains p then throw .unseq
      let old ← lift (readInt dm m1 lk p)
      let res ← lift (dm.arith op ck (dm.convert ck old) v)
      let m' ← lift (writeInt dm m1 lk p (dm.convert lk res))
      pure (if post then old else dm.convert lk res, m', ⟨p :: fr.rd, p :: fr.wr, p :: fr.pend⟩)) := by
  obtain ⟨⟨N, hN⟩, q1⟩ := h
  refine ⟨⟨N + 2, fun f hf m pm => ?_⟩, fun m pm x m' fp hx => by
    obtain ⟨⟨y, m1, fr⟩, h1, hx⟩ := bind_ok.1 hx
    have p1 := q1 m pm _ _ _ h1
    dsimp only at hx
    split at hx
    · cases hx
    obtain ⟨old, -, hx⟩ := bind_ok.1 hx
    obtain ⟨res, -, hx⟩ := bind_ok.1 hx
    obtain ⟨m2, h2, hx⟩ := bind_ok.1 hx
    cases hx
    exact hst _ _ _ p1 (lift_ok h2)⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g', f = g' + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  simp only [bind, StateT.bind]
  rw [evalLv]
  have cc := convert_convert hs lk
  have e1 := hN (g + 1) (by omega) m pm
  rcases hr : r m with (u | _ | _ | _) | ⟨v, m1, fr⟩
  · rw [hr] at e1
    ee_simp [coreE_ub e1, Interp.lookupVar]
  · ee_simp
  · ee_simp
  · ee_simp
  · rw [hr] at e1
    cases hp : fr.wr.contains p
    · have hp' : p ∉ fr.wr := by simpa using hp
      cases h1 : m1.loadBytes p (dm.sizeOf lk) (dm.sizeOf lk) with
      | error u =>
        ee_simp [coreE_ok e1, Interp.lookupVar, Interp.loadInt, Interp.loadVal, Interp.sizeAlignOf,
          sizeAlign, readInt]
      | ok bs =>
      have hP := hP m1 (q1 m pm _ _ _ hr) bs h1
      cases h2 : Mem.decodeInt dm lk bs with
      | error u =>
        ee_simp [coreE_ok e1, Interp.lookupVar, Interp.loadInt, Interp.loadVal, Interp.sizeAlignOf,
          sizeAlign, readInt]
      | ok old =>
      cases ha : dm.arith op ck (dm.convert ck old) v with
      | error u =>
        cases hsh : op.isShift
        · have := hk hsh; subst this
          ee_simp [coreE_ok e1, Interp.lookupVar, Interp.loadInt, Interp.loadVal,
            Interp.sizeAlignOf, sizeAlign, readInt, Interp.asInt, Interp.asIntOf,
            Interp.assignOpVal]
        · ee_simp [coreE_ok e1, Interp.lookupVar, Interp.loadInt, Interp.loadVal,
            Interp.sizeAlignOf, sizeAlign, readInt, Interp.asInt, Interp.asIntOf,
            Interp.assignOpVal]
      | ok res =>
        cases hw : m1.storeBytes p (Mem.encodeInt (dm.sizeOf lk) (dm.convert lk res))
            (dm.sizeOf lk) <;> cases post <;>
        · cases hsh : op.isShift
          · have := hk hsh; subst this
            ee_simp [coreE_ok e1, Interp.lookupVar, Interp.loadInt, Interp.loadVal,
              Interp.sizeAlignOf, sizeAlign, readInt, Interp.asInt, Interp.asIntOf,
              Interp.assignOpVal, Interp.storeVal, writeInt, set, StateT.set, MonadStateOf.set]
          · ee_simp [coreE_ok e1, Interp.lookupVar, Interp.loadInt, Interp.loadVal,
              Interp.sizeAlignOf, sizeAlign, readInt, Interp.asInt, Interp.asIntOf,
              Interp.assignOpVal, Interp.storeVal, writeInt, set, StateT.set, MonadStateOf.set]
    · have hp' : p ∈ fr.wr := by simpa using hp
      ee_simp [readInt]

/-- An integer expression converted to kind `k` (`toKind`, §6.3.1.3). -/
theorem EvE.toKindE (hs : Sane dm) (hc : ctx.dm = dm) {v : EV} {ka k : IntKind}
    {r : Mem → Except Err (Int × Mem × Foot)} (ht : v.t = .int ka) (h : EvE P ctx env v.e ka r)
    (hr : ∀ m x m' fp, r m = .ok (x, m', fp) → dm.inRange ka x) :
    EvE P ctx env (Elab.toKind k v) k (fun m => do
      let (x, m1, fe) ← r m
      pure (dm.convert k x, m1, fe)) := by
  unfold Elab.toKind
  split
  · rename_i he
    rw [ht] at he
    have e : ka = k := by simpa using he
    subst e
    refine h.congr fun m => ?_
    rcases hm : r m with u | ⟨x, m1, fe⟩
    · rfl
    · simp [bind, Except.bind, pure, Except.pure,
        dm.convert_of_inRange _ _ (hs.width _) (hr m x m1 fe hm)]
  · exact h.cast hc _

/-! ## The values of the fragment -/

theorem readInt_ok_inRange (h : Sane dm) {m : Mem} {k : IntKind} {p : Pointer} {x : Int}
    (hx : lift (readInt dm m k p) = .ok x) : dm.inRange k x :=
  readInt_inRange h (lift_ok hx)

theorem arithE_inRange (h : Sane dm) {aop : DataModel.ArithOp} {ka kb : IntKind} {x y v : Int}
    (hv : arithE dm aop ka kb x y = .ok v) :
    dm.inRange (if aop.isShift then dm.promote ka else dm.commonKind ka kb) v := by
  unfold arithE at hv
  cases hs : aop.isShift
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hv ⊢
    exact dm.arith_inRange' _ _ _ _ _ (h.width _) (dm.convert_inRange _ _ (h.width _))
      (fun _ => dm.convert_inRange _ _ (h.width _)) hv
  · simp only [hs, ↓reduceIte] at hv ⊢
    exact dm.arith_inRange' _ _ _ _ _ (h.width _) (dm.convert_inRange _ _ (h.width _))
      (fun e => by rw [hs] at e; cases e) hv

theorem run_inRange (h : Sane dm) :
    ∀ (e : Ast.Expr) (m : Mem) {k : IntKind} {x : Int} {m' : Mem} {fp : Foot},
      tyE dm σ e = some k → run dm σ m e = .ok (x, m', fp) → dm.inRange k x
  | .const (.int v k'), m, k, x, m', fp, ht, hv => by
    simp only [tyE] at ht
    split at ht
    · cases ht; simp only [run, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, -⟩ := hv; assumption
    · cases ht
  | .const (.char v k'), m, k, x, m', fp, ht, hv => by
    simp only [tyE] at ht
    split at ht
    · cases ht; simp only [run, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, -⟩ := hv; assumption
    · cases ht
  | .ident y, m, k, x, m', fp, ht, hv => by
    simp only [tyE] at ht
    split at ht
    · cases ht
    · simp only [run] at hv
      split at ht
      · rename_i k' p hy
        cases ht
        rw [hy] at hv
        simp only [bind, Except.bind, pure, Except.pure] at hv
        split at hv
        · cases hv
        · rename_i v hrd
          simp only [Except.ok.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, -⟩ := hv
          exact readInt_ok_inRange h hrd
      · rename_i v hy
        split at ht
        · cases ht
          rw [hy] at hv
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, -⟩ := hv
          assumption
        · cases ht
      · cases ht
  | .paren e, m, k, x, m', fp, ht, hv => run_inRange h e m ht hv
  | .unary op e, m, k, x, m', fp, ht, hv => by
    simp only [tyE] at ht
    split at ht
    · rename_i k0 he
      simp only [run, bind, Except.bind, he, Option.getD_some] at hv
      split at hv
      · cases hv
      rename_i v0 _
      obtain ⟨x0, m0, f0⟩ := v0
      dsimp only at hv
      split at hv
      · cases hv
      rename_i v hv'
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, -⟩ := hv
      have hv'' := lift_ok hv'
      split at ht
      · cases ht
        split at hv''
        · exact dm.neg_inRange _ _ _ (h.width _) hv''
        · split at hv''
          · cases hv''; exact dm.bnot_inRange _ _ (h.width _)
          · split at hv''
            · rename_i h1 _ _ h3; rcases h1 with h1 | h1 | h1 <;> subst h1 <;> simp at h3
            · cases hv''; exact dm.convert_inRange _ _ (h.width _)
      · split at ht
        · cases ht
          rename_i hop
          subst hop
          simp only [show ("!" : String) ≠ "-" by decide, show ("!" : String) ≠ "~" by decide,
            ↓reduceIte, pure, Except.pure] at hv''
          cases hv''
          exact inRange_bit h _
        · cases ht
    · cases ht
  | .binary op a b, m, k, x, m', fp, ht, hv => by
    simp only [tyE] at ht
    split at ht
    · rename_i ka kb ha hb
      simp only [run, bind, Except.bind, ha, hb, Option.getD_some] at hv
      split at hv
      · cases hv
      rename_i va _
      obtain ⟨xa, ma, fa⟩ := va
      dsimp only at hv
      cases hb' : run dm σ ma b with
      | error e => cases op <;> simp only [Option.some.injEq] at ht <;> subst ht <;>
          by_cases hx : xa = 0 <;> simp [hx, hb', pure, Except.pure] at hv <;>
          first | (obtain ⟨rfl, -⟩ := hv; first | exact inRange_zero h _ | simpa [bit] using inRange_bit h true) | skip
      | ok vb =>
        obtain ⟨y, mb, fb⟩ := vb
        cases op <;> simp only [Option.some.injEq] at ht <;> subst ht <;>
          by_cases hx : xa = 0 <;> by_cases hcl : fa.clash fb <;>
          simp [hx, hb', hcl, arithOf, cmpOf, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw] at hv
        all_goals first
          | (obtain ⟨rfl, -⟩ := hv; exact inRange_bit h _)
          | (obtain ⟨rfl, -⟩ := hv; exact inRange_zero h _)
          | (obtain ⟨rfl, -⟩ := hv; exact inRange_cmp h _ _ _)
          | (obtain ⟨rfl, -⟩ := hv; simpa [bit] using inRange_bit h true)
          | skip
        all_goals
          split at hv
          · cases hv
          rename_i v hv'
          simp only [Except.ok.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, -⟩ := hv
          simpa [DataModel.ArithOp.isShift] using arithE_inRange h (lift_ok hv')
    · cases ht
  | .cond c a b, m, k, x, m', fp, ht, hv => by
    simp only [tyE] at ht
    split at ht
    · rename_i kc ka kb hc ha hb
      cases ht
      simp only [run, bind, Except.bind, ha, hb, Option.getD_some] at hv
      split at hv
      · cases hv
      split at hv
      · split at hv
        · cases hv
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, -⟩ := hv; exact dm.convert_inRange _ _ (h.width _)
      · split at hv
        · cases hv
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, -⟩ := hv; exact dm.convert_inRange _ _ (h.width _)
    · cases ht
  | .comma a b, m, k, x, m', fp, ht, hv => by
    simp only [tyE] at ht
    split at ht
    · rename_i ka kb ha hb
      cases ht
      simp only [run, bind, Except.bind] at hv
      split at hv
      · cases hv
      rename_i va _
      obtain ⟨_, ma, fa⟩ := va
      dsimp only at hv
      split at hv
      · cases hv
      rename_i vb hvb
      obtain ⟨y, mb, fb⟩ := vb
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, -⟩ := hv
      exact run_inRange h b ma hb hvb
    · cases ht
  | .assign op l r, m, k, x, m', fp, ht, hv => by
    simp only [tyE] at ht
    split at ht
    · rename_i k' p kr htg htr
      split at ht
      · rename_i hop
        cases ht
        simp only [run, htg] at hv
        split at hv
        · simp only [bind, Except.bind] at hv
          split at hv
          · cases hv
          rename_i vr _
          obtain ⟨y, m1, fr⟩ := vr
          dsimp only at hv
          split at hv
          · cases hv
          simp only [pure, Except.pure] at hv
          split at hv
          · cases hv
          split at hv
          · cases hv
          rename_i z hz
          simp only [Except.ok.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, -⟩ := hv
          exact readInt_ok_inRange h hz
        · split at hv
          · simp only [bind, Except.bind] at hv
            repeat (split at hv; · cases hv)
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
            obtain ⟨rfl, -⟩ := hv
            exact dm.convert_inRange _ _ (h.width _)
          · rename_i hne _ hn
            rcases hop with hop | hop
            · exact absurd hop hne
            · rw [hn] at hop; cases hop
      · cases ht
    · cases ht
  | .prefix dec l, m, k, x, m', fp, ht, hv => by
    simp only [tyE] at ht
    split at ht
    · rename_i k' p htg
      cases ht
      simp only [run, htg, bind, Except.bind] at hv
      repeat (split at hv; · cases hv)
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, -⟩ := hv
      exact dm.convert_inRange _ _ (h.width _)
    · cases ht
  | .postfix dec l, m, k, x, m', fp, ht, hv => by
    simp only [tyE] at ht
    split at ht
    · rename_i k' p htg
      cases ht
      simp only [run, htg, bind, Except.bind] at hv
      split at hv
      · cases hv
      rename_i old hold
      repeat (split at hv; · cases hv)
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, -⟩ := hv
      exact readInt_ok_inRange h hold
    · cases ht
  | .string _, _, _, _, _, _, ht, _ | .generic .., _, _, _, _, _, ht, _
  | .index .., _, _, _, _, _, ht, _ | .call .., _, _, _, _, _, ht, _
  | .member .., _, _, _, _, _, ht, _ | .trailing .., _, _, _, _, _, ht, _ | .compound .., _, _, _, _, _, ht, _
  | .sizeofE _, _, _, _, _, _, ht, _ | .sizeofT _, _, _, _, _, _, ht, _
  | .alignofT _, _, _, _, _, _, ht, _ | .cast .., _, _, _, _, _, ht, _ => by simp [tyE] at ht
  | .const (.kw _), _, _, _, _, _, ht, _ | .const (.ident _), _, _, _, _, _, ht, _
  | .const (.float _), _, _, _, _, _, ht, _ | .const (.str ..), _, _, _, _, _, ht, _
  | .const (.punct _), _, _, _, _, _, ht, _ => by simp [tyE] at ht

/-! ## What the fragment leaves in memory -/

/-- An evaluation of the fragment keeps the objects of character type in scope
as numbers. -/
theorem run_plain : ∀ (e : Ast.Expr) {m m' : Mem} {x : Int} {fp : Foot},
    Plain dm σ m → run dm σ m e = .ok (x, m', fp) → Plain dm σ m'
  | .const (.int ..), m, m', x, fp, pm, h | .const (.char ..), m, m', x, fp, pm, h => by
    simp only [run] at h; cases h; exact pm
  | .const (.kw _), m, m', x, fp, pm, h | .const (.ident _), m, m', x, fp, pm, h
  | .const (.float _), m, m', x, fp, pm, h | .const (.str ..), m, m', x, fp, pm, h
  | .const (.punct _), m, m', x, fp, pm, h => by simp only [run] at h; cases h; exact pm
  | .ident y, m, m', x, fp, pm, h => by
    simp only [run] at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok.1 h; cases h; exact pm
    · cases h; exact pm
    · cases h; exact pm
  | .paren e, m, m', x, fp, pm, h => by simp only [run] at h; exact run_plain e pm h
  | .unary op e, m, m', x, fp, pm, h => by
    simp only [run] at h
    obtain ⟨⟨_, _, _⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    cases h; exact run_plain e pm h1
  | .binary op a b, m, m', x, fp, pm, h => by
    simp only [run] at h
    obtain ⟨⟨x1, m1, fa⟩, h1, h⟩ := bind_ok.1 h
    have p1 := run_plain a pm h1
    dsimp only at h
    rcases h2 : run dm σ m1 b with e | ⟨y, m2, fb⟩
    · simp only [h2] at h
      cases op <;> keep! h
    · have p2 := run_plain b p1 h2
      simp only [h2] at h
      by_cases hl : op = .land ∨ op = .lor
      · rcases hl with rfl | rfl <;> dsimp only at h <;> split at h <;> cases h <;> assumption
      · have h : (do
            if fa.clash fb then throw .unseq
            let v ← lift (match arithOf op, cmpOf op with
              | some aop, _ => arithE dm aop ((tyE dm σ a).getD .int) ((tyE dm σ b).getD .int) x1 y
              | none, some cop =>
                pure (DataModel.cmp cop (dm.convert (dm.commonKind ((tyE dm σ a).getD .int) ((tyE dm σ b).getD .int)) x1)
                  (dm.convert (dm.commonKind ((tyE dm σ a).getD .int) ((tyE dm σ b).getD .int)) y))
              | none, none => pure 0)
            pure (v, m2, fa.union fb) : Except Err (Int × Mem × Foot)) = .ok (x, m', fp) := by
          cases op <;> first | exact absurd (.inl rfl) hl | exact absurd (.inr rfl) hl | exact h
        cases hc : fa.clash fb <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        · obtain ⟨_, _, h⟩ := bind_ok.1 h
          cases h; exact p2
        · cases h
  | .cond c a b, m, m', x, fp, pm, h => by
    simp only [run] at h
    obtain ⟨⟨x1, m1, fa⟩, h1, h⟩ := bind_ok.1 h
    have p1 := run_plain c pm h1
    dsimp only at h
    split at h
    · obtain ⟨⟨_, _, _⟩, h2, h⟩ := bind_ok.1 h; cases h; exact run_plain a p1 h2
    · obtain ⟨⟨_, _, _⟩, h2, h⟩ := bind_ok.1 h; cases h; exact run_plain b p1 h2
  | .comma a b, m, m', x, fp, pm, h => by
    simp only [run] at h
    obtain ⟨⟨x1, m1, fa⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨⟨_, _, _⟩, h2, h⟩ := bind_ok.1 h
    cases h; exact run_plain b (run_plain a pm h1) h2
  | .assign op l r, m, m', x, fp, pm, h => by
    simp only [run] at h
    split at h
    rotate_left
    · cases h; exact pm
    split at h
    · obtain ⟨⟨y, m1, fr⟩, h1, h⟩ := bind_ok.1 h
      have p1 := run_plain r pm h1
      dsimp only at h
      split at h
      · cases h
      obtain ⟨m2, h2, h⟩ := bind_ok.1 h
      obtain ⟨_, _, h⟩ := bind_ok.1 h
      cases h; exact p1.store (lift_ok h2)
    · split at h
      rotate_left
      · cases h; exact pm
      obtain ⟨⟨y, m1, fr⟩, h1, h⟩ := bind_ok.1 h
      have p1 := run_plain r pm h1
      dsimp only at h
      split at h
      · cases h
      obtain ⟨_, _, h⟩ := bind_ok.1 h
      obtain ⟨_, _, h⟩ := bind_ok.1 h
      obtain ⟨m2, h2, h⟩ := bind_ok.1 h
      cases h; exact p1.store (lift_ok h2)
  | .prefix dec l, m, m', x, fp, pm, h | .postfix dec l, m, m', x, fp, pm, h => by
    simp only [run] at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok.1 h
      obtain ⟨_, _, h⟩ := bind_ok.1 h
      obtain ⟨m2, h2, h⟩ := bind_ok.1 h
      cases h; exact pm.store (lift_ok h2)
    · cases h; exact pm
  | .string _, m, m', x, fp, pm, h | .generic .., m, m', x, fp, pm, h | .index .., m, m', x, fp, pm, h
  | .call .., m, m', x, fp, pm, h | .member .., m, m', x, fp, pm, h | .trailing .., m, m', x, fp, pm, h
  | .compound .., m, m', x, fp, pm, h | .sizeofE _, m, m', x, fp, pm, h | .sizeofT _, m, m', x, fp, pm, h
  | .alignofT _, m, m', x, fp, pm, h | .cast .., m, m', x, fp, pm, h => by
    simp only [run] at h; cases h; exact pm

/-! ## The elaborator -/

/-- What the elaborator gives for an expression of the fragment. -/
def ResE (dm : DataModel) (σ : Denv) (ctx : Ctx Stmt) (env : C.Env) (e : Ast.Expr) (k : IntKind)
    (s : Elab.St) (v : EV) (s' : Elab.St) : Prop :=
  v.t = .int k ∧ v.lv = false ∧ v.fn = false ∧ s'.ids = s.ids ∧ s'.dm = s.dm ∧
    s'.blocks = s.blocks ∧ EvE (Plain dm σ) ctx env v.e k (fun m => run dm σ m e)

theorem run_paren (m : Mem) (e : Ast.Expr) : run dm σ m (.paren e) = run dm σ m e := by
  simp [run]

/-- The elaborator on the fourth fragment: the core expression it gives
for an integer expression whose operands may have side effects has the
expression's type, and evaluates, in the interpreter of the core
semantics, in any memory whose objects of character type in scope hold
numbers (`Plain`), to the value and the memory `run` gives, in which they
still do, or stops with the same undefined behaviour, wherever `run` finds no
unsequenced accesses to an object (§6.5p2); the scopes are unchanged. -/
theorem elab_eff (hs : Sane dm) (hc : ctx.dm = dm) :
    ∀ (e : Ast.Expr) (n : Nat) {s : Elab.St} {k : IntKind} {v0 v : EV} {s1 s' : Elab.St},
      Agrees dm σ s ctx env → tyE dm σ e = some k →
      elabExpr n e s = .ok (v0, s1) → rval v0 s1 = .ok (v, s') → ResE dm σ ctx env e k s v s'
  | e, 0, s, k, v0, v, s1, s', ha, ht, he, hr => absurd he elabExpr_zero
  | .const (.int x k'), n + 1, s, k, v0, v, s1, s', ha, ht, he, hr => by
    simp only [tyE] at ht
    split at ht
    · rename_i hin
      cases ht
      rw [elabExpr] at he
      el_simp at he
      cases he
      rw [rval_plain rfl rfl] at hr
      cases hr
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, (EvE.const hc hin).congr fun m => rfl⟩
    · cases ht
  | .const (.char x k'), n + 1, s, k, v0, v, s1, s', ha, ht, he, hr => by
    simp only [tyE] at ht
    split at ht
    · rename_i hin
      cases ht
      rw [elabExpr] at he
      el_simp at he
      cases he
      rw [rval_plain rfl rfl] at hr
      cases hr
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, (EvE.const hc hin).congr fun m => rfl⟩
    · cases ht
  | .paren e, n + 1, s, k, v0, v, s1, s', ha, ht, he, hr => by
    simp only [tyE] at ht
    rw [elabExpr] at he
    el_simp at he
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := elab_eff hs hc e n ha ht he hr
    exact ⟨h1, h2, h3, h4, h5, h6, h7.congr fun m => (run_paren m e).symm⟩
  | .ident x, n + 1, s, k, v0, v, s1, s', ha, ht, he, hr => by
    simp only [tyE] at ht
    split at ht
    · cases ht
    rename_i hres
    cases hσ : σ x with
    | none => simp [hσ] at ht
    | some d =>
      cases d with
      | obj k' p =>
        simp only [hσ, Option.some.injEq] at ht
        subst ht
        obtain ⟨c, le, lt, llv, lvol, lfn, lbits, ltmp, il, dl, bl, hl⟩ :=
          elab_ident_obj (n := n + 1) ha (by simpa using hres) hσ he
        unfold rval at hr
        simp [le, lt, llv, lvol, lfn, lbits, pure, StateT.pure, Except.pure] at hr
        obtain ⟨rfl, rfl⟩ := hr
        refine ⟨rfl, rfl, rfl, il, dl, bl, (EvE.load hc (fun _ hm _ hb => hm.decode hσ hb) hl).congr fun m => by simp [run, hσ]⟩
      | enumC w =>
        simp only [hσ] at ht
        split at ht
        · rename_i hin
          cases ht
          rw [elabExpr] at he
          split at he <;> try contradiction
          · rename_i hx; cases hx; simp [reserved] at hres
          rename_i hx
          cases hx
          simp only [lookupId] at he
          el_simp at he
          rw [ha.enum x w hσ] at he
          simp only [StateT.pure, pure, Except.pure] at he
          cases he
          rw [rval_plain rfl rfl] at hr
          cases hr
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, (EvE.const hc hin).congr fun m => by
            simp [run, hσ, pure, Except.pure]⟩
        · cases ht
  | .comma a b, n + 1, s, k, v0, v, s1, s', ha, ht, he, hr => by
    simp only [tyE] at ht
    split at ht
    · rename_i ka kb hta htb
      cases ht
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨a0, sa0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨a1, sa1⟩, h2, he⟩ := bind_ok.1 he
      obtain ⟨⟨b0, sb0⟩, h3, he⟩ := bind_ok.1 he
      obtain ⟨⟨b1, sb1⟩, h4, he⟩ := bind_ok.1 he
      cases he
      obtain ⟨-, -, -, ia, da, ba, eva⟩ := elab_eff hs hc a n ha hta h1 h2
      obtain ⟨tb, -, -, ib, db, bb, evb⟩ := elab_eff hs hc b n (ha.of_eq ia da) htb h3 h4
      rw [rval_plain rfl rfl] at hr
      cases hr
      exact ⟨tb, rfl, rfl, ib.trans ia, db.trans da, bb.trans ba,
        (eva.comma evb).congr fun m => by simp only [run]⟩
    · cases ht
  | .unary op e, n + 1, s, k, v0, v, s1, s', ha, ht, he, hr => by
    simp only [tyE] at ht
    split at ht
    · rename_i ke hte
      rw [elabExpr] at he
      split at he <;> try contradiction
      all_goals (rename_i hx; cases hx)
      all_goals (try (simp at ht; done))
      · -- `!e`
        simp only [show ("!" : String) ≠ "+" by decide, show ("!" : String) ≠ "-" by decide,
          show ("!" : String) ≠ "~" by decide, or_self, ↓reduceIte, Option.some.injEq] at ht
        subst ht
        el_simp at he
        obtain ⟨⟨a0, sa0⟩, h1, he⟩ := bind_ok.1 he
        obtain ⟨⟨a1, sa1⟩, h2, he⟩ := bind_ok.1 he
        obtain ⟨ta, la, fa, ia, da, ba, eva⟩ := elab_eff hs hc e n ha hte h1 h2
        simp only [requireScalar_int ta, truth_int ta] at he
        cases he
        rw [rval_plain rfl rfl] at hr
        cases hr
        exact ⟨rfl, rfl, rfl, ia, da, ba, (EvE.lnot eva).congr fun m => by
          rcases hv : run dm σ m e with (u | _ | _ | _) | ⟨x, m1, fe⟩ <;>
            simp [run, hv, bind, Except.bind, pure, Except.pure, lift, Except.mapError]⟩
      · rename_i hn1 hn2 hn3
        have hop : op = "+" ∨ op = "-" ∨ op = "~" := by
          by_cases hc' : op = "+" ∨ op = "-" ∨ op = "~"
          · exact hc'
          · simp only [hc', ↓reduceIte] at ht
            split at ht
            · exact absurd ‹_› hn3
            · cases ht
        simp only [hop, ↓reduceIte, Option.some.injEq] at ht
        subst ht
        el_simp at he
        obtain ⟨⟨a0, sa0⟩, h1, he⟩ := bind_ok.1 he
        obtain ⟨⟨a1, sa1⟩, h2, he⟩ := bind_ok.1 he
        obtain ⟨ta, la, fa, ia, da, ba, eva⟩ := elab_eff hs hc e n ha hte h1 h2
        have hf : isFloat a1.t = false := by rw [ta]; rfl
        simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, kindOf_int ta,
          StateT.bind] at he
        have hd : s.dm = dm := ha.dm
        have hrng : ∀ m x m' fp, run dm σ m e = .ok (x, m', fp) → dm.inRange ke x :=
          fun m x m' fp hx => run_inRange hs e m hte hx
        have evk := EvE.toKindE hs hc ta eva hrng (k := dm.promote ke)
        rcases hop with rfl | rfl | rfl
        · simp only [↓reduceIte, beq_self_eq_true, hd] at he
          cases he
          rw [rval_plain rfl rfl] at hr
          cases hr
          exact ⟨rfl, rfl, rfl, ia, da, ba, evk.congr fun m => by
            rcases hv : run dm σ m e with (u | _ | _ | _) | ⟨x, m1, fe⟩ <;>
              simp [run, hv, hte, bind, Except.bind, pure, Except.pure, lift, Except.mapError]⟩
        · simp only [↓reduceIte, beq_self_eq_true, hd, show ("-" == "+") = false by decide,
            Bool.false_eq_true] at he
          cases he
          rw [rval_plain rfl rfl] at hr
          cases hr
          exact ⟨rfl, rfl, rfl, ia, da, ba, (EvE.neg hc evk).congr fun m => by
            rcases hv : run dm σ m e with (u | _) | ⟨x, m1, fe⟩ <;>
              simp [run, hv, hte, bind, Except.bind, pure, Except.pure, lift, Except.mapError]⟩
        · simp only [↓reduceIte, beq_self_eq_true, hd, show ("~" == "+") = false by decide,
            show ("~" == "-") = false by decide, Bool.false_eq_true] at he
          cases he
          rw [rval_plain rfl rfl] at hr
          cases hr
          exact ⟨rfl, rfl, rfl, ia, da, ba, (EvE.bnot hc evk).congr fun m => by
            rcases hv : run dm σ m e with (u | _ | _ | _) | ⟨x, m1, fe⟩ <;>
              simp [run, hv, hte, bind, Except.bind, pure, Except.pure, lift, Except.mapError]⟩
    · cases ht
  | .cond c a b, n + 1, s, k, v0, v, s1, s', ha, ht, he, hr => by
    simp only [tyE] at ht
    split at ht
    · rename_i kc ka kb htc hta htb
      cases ht
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨c0, sc0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨c1, sc1⟩, h2, he⟩ := bind_ok.1 he
      obtain ⟨tC, -, -, ic, dc, bc, evC⟩ := elab_eff hs hc c n ha htc h1 h2
      simp only [requireScalar_int tC, truth_int tC] at he
      obtain ⟨⟨a0, sa0⟩, h3, he⟩ := bind_ok.1 he
      obtain ⟨⟨a1, sa1⟩, h4, he⟩ := bind_ok.1 he
      obtain ⟨tA, -, -, ia, da, ba, evA⟩ := elab_eff hs hc a n (ha.of_eq ic dc) hta h3 h4
      obtain ⟨⟨b0, sb0⟩, h5, he⟩ := bind_ok.1 he
      obtain ⟨⟨b1, sb1⟩, h6, he⟩ := bind_ok.1 he
      obtain ⟨tB, -, -, ib, db, bb, evB⟩ :=
        elab_eff hs hc b n ((ha.of_eq ic dc).of_eq ia da) htb h5 h6
      have rA : ∀ m x m' fp, run dm σ m a = .ok (x, m', fp) → dm.inRange ka x :=
        fun m x m' fp hx => run_inRange hs a m hta hx
      have rB : ∀ m x m' fp, run dm σ m b = .ok (x, m', fp) → dm.inRange kb x :=
        fun m x m' fp hx => run_inRange hs b m htb hx
      simp only [tA, tB, isFloat, isArith, Bool.or_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, ha.dm, StateT.pure, pure, Except.pure] at he
      cases he
      rw [rval_plain rfl rfl] at hr
      cases hr
      refine ⟨rfl, rfl, rfl, ib.trans (ia.trans ic), db.trans (da.trans dc),
        bb.trans (ba.trans bc), ?_⟩
      refine (EvE.cond evC (EvE.toKindE hs hc tA evA rA) (EvE.toKindE hs hc tB evB rB)).congr
        fun m => ?_
      simp only [run, hta, htb, Option.getD_some]
      rcases hC : run dm σ m c with (u | _ | _ | _) | ⟨x, m1, fc⟩
      · rfl
      · rfl
      · rfl
      · rfl
      · by_cases hx : x = 0
        · rcases hB : run dm σ m1 b with (u | _ | _ | _) | ⟨y, m2, fb⟩ <;>
            simp [hx, hB, bind, Except.bind, pure, Except.pure]
        · rcases hA : run dm σ m1 a with (u | _ | _ | _) | ⟨y, m2, fa⟩ <;>
            simp [hx, hA, bind, Except.bind, pure, Except.pure]
    · cases ht
  | .binary op a b, n + 1, s, k, v0, v, s1, s', ha, ht, he, hr => by
    simp only [tyE] at ht
    split at ht
    · rename_i ka kb hta htb
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨a0, sa0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨a1, sa1⟩, h2, he⟩ := bind_ok.1 he
      obtain ⟨⟨b0, sb0⟩, h3, he⟩ := bind_ok.1 he
      obtain ⟨⟨b1, sb1⟩, h4, he⟩ := bind_ok.1 he
      obtain ⟨tA, -, -, ia, da, ba, evA⟩ := elab_eff hs hc a n ha hta h1 h2
      obtain ⟨tB, -, -, ib, db, bb, evB⟩ := elab_eff hs hc b n (ha.of_eq ia da) htb h3 h4
      have hd : sb1.dm = dm := db.trans (da.trans ha.dm)
      have rA : ∀ m x m' fp, run dm σ m a = .ok (x, m', fp) → dm.inRange ka x :=
        fun m x m' fp hx => run_inRange hs a m hta hx
      have rB : ∀ m x m' fp, run dm σ m b = .ok (x, m', fp) → dm.inRange kb x :=
        fun m x m' fp hx => run_inRange hs b m htb hx
      have hids : sb1.ids = s.ids := ib.trans ia
      have hdm : sb1.dm = s.dm := db.trans da
      have hbl : sb1.blocks = s.blocks := bb.trans ba
      simp only [fltOps_int tA tB, Bool.false_eq_true, ↓reduceIte] at he
      cases op
      all_goals simp only [Option.some.injEq] at ht
      all_goals subst ht
      all_goals simp only [arithOp, cmpOp, tA, tB, addEV, isArith, isInt, isFloat, Bool.true_and,
        Bool.or_false, ↓reduceIte, arithBinop_int tA tB, intBinop_eq tA tB, cmpEV_int tA tB,
        requireScalar_int tA, requireScalar_int tB, truth_int tA, truth_int tB, hdm, ha.dm,
        StateT.bind, StateT.pure, pure, Except.pure, StateT.get,
        DataModel.ArithOp.isShift, Bool.false_eq_true] at he
      all_goals try simp only [bind, Except.bind, hd, beq_self_eq_true, ↓reduceIte,
        reduceCtorEq, beq_iff_eq] at he
      all_goals (cases he; rw [rval_plain rfl rfl] at hr; cases hr)
      all_goals refine ⟨rfl, rfl, rfl, hids, hdm, hbl, ?_⟩
      all_goals first
        | exact (EvE.binop hc (EvE.toKindE hs hc tA evA rA) (EvE.toKindE hs hc tB evB rB)
            (fun _ => rfl)).congr fun m => by
              simp only [run, hta, htb, Option.getD_some]
              all_goals
                rcases hA : run dm σ m a with (u | _ | _ | _) | ⟨x, m1, fa⟩
                · rfl
                · rfl
                · rfl
                · rfl
                · by_cases hx : x = 0 <;> rcases hB : run dm σ m1 b with (u | _ | _ | _) | ⟨y, m2, fb⟩ <;>
                    simp [hx, hB, bind, Except.bind, pure, Except.pure, arithE, arithOf, cmpOf,
                      DataModel.ArithOp.isShift, lift, Except.mapError, throw, throwThe,
                      MonadExceptOf.throw]
        | exact (EvE.binop hc (EvE.toKindE hs hc tA evA rA) (EvE.toKindE hs hc tB evB rB)
            (fun h => by simp [DataModel.ArithOp.isShift] at h)).congr fun m => by
              simp only [run, hta, htb, Option.getD_some]
              all_goals
                rcases hA : run dm σ m a with (u | _ | _ | _) | ⟨x, m1, fa⟩
                · rfl
                · rfl
                · rfl
                · rfl
                · by_cases hx : x = 0 <;> rcases hB : run dm σ m1 b with (u | _ | _ | _) | ⟨y, m2, fb⟩ <;>
                    simp [hx, hB, bind, Except.bind, pure, Except.pure, arithE, arithOf, cmpOf,
                      DataModel.ArithOp.isShift, lift, Except.mapError, throw, throwThe,
                      MonadExceptOf.throw]
        | exact (EvE.cmp (EvE.toKindE hs hc tA evA rA) (EvE.toKindE hs hc tB evB rB)).congr fun m => by
              simp only [run, hta, htb, Option.getD_some]
              all_goals
                rcases hA : run dm σ m a with (u | _ | _ | _) | ⟨x, m1, fa⟩
                · rfl
                · rfl
                · rfl
                · rfl
                · by_cases hx : x = 0 <;> rcases hB : run dm σ m1 b with (u | _ | _ | _) | ⟨y, m2, fb⟩ <;>
                    simp [hx, hB, bind, Except.bind, pure, Except.pure, arithOf, cmpOf,
                      lift, Except.mapError, throw, throwThe,
                      MonadExceptOf.throw]
        | exact (EvE.logAnd evA evB).congr fun m => by
              simp only [run]
              all_goals
                rcases hA : run dm σ m a with (u | _ | _ | _) | ⟨x, m1, fa⟩
                · rfl
                · rfl
                · rfl
                · rfl
                · by_cases hx : x = 0 <;> rcases hB : run dm σ m1 b with (u | _ | _ | _) | ⟨y, m2, fb⟩ <;>
                    simp [hx, hB, bind, Except.bind, pure, Except.pure
                      
                      ]
        | exact (EvE.logOr evA evB).congr fun m => by
              simp only [run]
              all_goals
                rcases hA : run dm σ m a with (u | _ | _ | _) | ⟨x, m1, fa⟩
                · rfl
                · rfl
                · rfl
                · rfl
                · by_cases hx : x = 0 <;> rcases hB : run dm σ m1 b with (u | _ | _ | _) | ⟨y, m2, fb⟩ <;>
                    simp [hx, hB, bind, Except.bind, pure, Except.pure, arithE, arithOf, cmpOf,
                      DataModel.ArithOp.isShift, lift, Except.mapError, throw, throwThe,
                      MonadExceptOf.throw]
    · cases ht
  | .assign op l r, n + 1, s, k, v0, v, s1, s', ha, ht, he, hr => by
    simp only [tyE] at ht
    split at ht
    · rename_i k' p kr htg htr
      split at ht
      · rename_i hop
        cases ht
        obtain ⟨x, rfl, hres, hσ⟩ := target_spec htg
        rw [elabExpr] at he
        split at he <;> try contradiction
        all_goals (rename_i hx; cases hx)
        · -- `=`
          el_simp at he
          obtain ⟨⟨l0, sl⟩, h1, he⟩ := bind_ok.1 he
          obtain ⟨c, le, lt, llv, lvol, lfn, lbits, ltmp, il, dl, bl, hl⟩ :=
            elab_ident_obj ha hres hσ h1
          obtain ⟨⟨u, s2⟩, h2, he⟩ := bind_ok.1 he
          have := requireModifiableE_state lt llv ltmp h2
          subst this
          obtain ⟨⟨r0, sr0⟩, h3, he⟩ := bind_ok.1 he
          obtain ⟨⟨r1, sr1⟩, h4, he⟩ := bind_ok.1 he
          obtain ⟨tr, -, -, ir, dr, br, evr⟩ := elab_eff hs hc r n (ha.of_eq il dl) htr h3 h4
          simp only [lt, convertTo_intS tr, assignEV_plain lbits lvol, le] at he
          cases he
          rw [rval_plain rfl rfl] at hr
          cases hr
          refine ⟨rfl, rfl, rfl, ir.trans il, dr.trans dl, br.trans bl, ?_⟩
          have rR : ∀ m y m' fp, run dm σ m r = .ok (y, m', fp) → dm.inRange kr y :=
            fun m y m' fp hy => run_inRange hs r m htr hy
          refine (EvE.assign hs hc (fun _ hm _ hb => hm.decode hσ hb) (fun _ _ _ hm hw => hm.store hw) hl (EvE.toKindE hs hc tr evr rR)).congr fun m => ?_
          rcases hv : run dm σ m r with (u | _ | _ | _) | ⟨y, m1, fr⟩ <;>
            simp [run, target, hres, hσ, hv, bind, Except.bind, pure, Except.pure,
              convert_convert hs]
        · -- `op=`
          rename_i hne
          obtain ⟨aop, haop⟩ : ∃ aop, compoundOf op = some aop := by
            rcases hop with h | h
            · exact absurd h hne
            · exact Option.isSome_iff_exists.1 h
          el_simp at he
          obtain ⟨⟨l0, sl⟩, h1, he⟩ := bind_ok.1 he
          obtain ⟨c, le, lt, llv, lvol, lfn, lbits, ltmp, il, dl, bl, hl⟩ :=
            elab_ident_obj ha hres hσ h1
          obtain ⟨⟨r0, sr0⟩, h3, he⟩ := bind_ok.1 he
          obtain ⟨⟨r1, sr1⟩, h4, he⟩ := bind_ok.1 he
          obtain ⟨tr, -, -, ir, dr, br, evr⟩ := elab_eff hs hc r n (ha.of_eq il dl) htr h3 h4
          simp only [assignArith_eq, haop] at he
          obtain ⟨rfl, rfl⟩ := assignOpEV_int (r := { r1 with src := some r }) lt llv ltmp lbits lvol tr he
          rw [show ∀ k, Elab.toKind k { r1 with src := some r } = Elab.toKind k r1 from fun _ => rfl,
            show ∀ k, Elab.toKind k { r1 with src := some r } = Elab.toKind k r1 from fun _ => rfl] at hr
          have hd := dr.trans (dl.trans ha.dm)
          have rR : ∀ m y m' fp, run dm σ m r = .ok (y, m', fp) → dm.inRange kr y :=
            fun m y m' fp hy => run_inRange hs r m htr hy
          have hop' : (op = "=") = False := propext ⟨hne, False.elim⟩
          cases hsh : aop.isShift
          · simp only [hsh, Bool.false_eq_true, ↓reduceIte, hd, le] at hr
            rw [rval_plain rfl rfl] at hr
            cases hr
            refine ⟨rfl, rfl, rfl, ir.trans il, dr.trans dl, br.trans bl, ?_⟩
            refine (EvE.assignOp hs hc (fun _ hm _ hb => hm.decode hσ hb) (fun _ _ _ hm hw => hm.store hw) hl (EvE.toKindE hs hc tr evr rR) (fun _ => rfl)).congr
              fun m => ?_
            rcases hv : run dm σ m r with (u | _ | _ | _) | ⟨y, m1, fr⟩ <;>
              simp [run, target, hres, hσ, hv, hop', haop, htr, arithE, hsh, bind,
                Except.bind, pure, Except.pure, lift, Except.mapError]
          · simp only [hsh, ↓reduceIte, hd, le] at hr
            rw [rval_plain rfl rfl] at hr
            cases hr
            refine ⟨rfl, rfl, rfl, ir.trans il, dr.trans dl, br.trans bl, ?_⟩
            refine (EvE.assignOp hs hc (fun _ hm _ hb => hm.decode hσ hb) (fun _ _ _ hm hw => hm.store hw) hl (EvE.toKindE hs hc tr evr rR)
              (fun h => by rw [hsh] at h; cases h)).congr fun m => ?_
            rcases hv : run dm σ m r with (u | _ | _ | _) | ⟨y, m1, fr⟩ <;>
              simp [run, target, hres, hσ, hv, hop', haop, htr, arithE, hsh, bind,
                Except.bind, pure, Except.pure, lift, Except.mapError]
      · cases ht
    · cases ht
  | .«prefix» dec l, n + 1, s, k, v0, v, s1, s', ha, ht, he, hr => by
    simp only [tyE] at ht
    split at ht
    · rename_i k' p htg
      cases ht
      obtain ⟨x, rfl, hres, hσ⟩ := target_spec htg
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨l0, sl⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨c, le, lt, llv, lvol, lfn, lbits, ltmp, il, dl, bl, hl⟩ := elab_ident_obj ha hres hσ h1
      have h1i : dm.inRange .int 1 := by simpa [bit] using inRange_bit hs true
      have evc : EvE (Plain dm σ) ctx env (Expr.intConst .int 1) .int (fun m => .ok (1, m, {})) :=
        EvE.const hc h1i
      have evk := fun K => EvE.toKindE (v := { e := .intConst .int 1, t := tInt }) (k := K) hs hc
        rfl evc (fun _ y _ _ hy => by cases hy; exact h1i)
      cases dec <;>
      · obtain ⟨rfl, rfl⟩ := assignOpEV_int (rk := .int) lt llv ltmp lbits lvol rfl he
        have hd := dl.trans ha.dm
        simp only [DataModel.ArithOp.isShift, Bool.false_eq_true, ↓reduceIte, hd, le] at hr
        rw [rval_plain rfl rfl] at hr
        cases hr
        refine ⟨rfl, rfl, rfl, il, dl, bl, ?_⟩
        refine (EvE.assignOp hs hc (fun _ hm _ hb => hm.decode hσ hb) (fun _ _ _ hm hw => hm.store hw) hl (evk _) (fun _ => rfl)).congr fun m => ?_
        cases h1 : readInt dm m k p <;>
          simp [run, target, hres, hσ, h1, arithE, DataModel.ArithOp.isShift, bind,
            Except.bind, pure, Except.pure, lift, Except.mapError]
    · cases ht
  | .«postfix» dec l, n + 1, s, k, v0, v, s1, s', ha, ht, he, hr => by
    simp only [tyE] at ht
    split at ht
    · rename_i k' p htg
      cases ht
      obtain ⟨x, rfl, hres, hσ⟩ := target_spec htg
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨l0, sl⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨c, le, lt, llv, lvol, lfn, lbits, ltmp, il, dl, bl, hl⟩ := elab_ident_obj ha hres hσ h1
      have h1i : dm.inRange .int 1 := by simpa [bit] using inRange_bit hs true
      have evc : EvE (Plain dm σ) ctx env (Expr.intConst .int 1) .int (fun m => .ok (1, m, {})) :=
        EvE.const hc h1i
      have evk := fun K => EvE.toKindE (v := { e := .intConst .int 1, t := tInt }) (k := K) hs hc
        rfl evc (fun _ y _ _ hy => by cases hy; exact h1i)
      cases dec <;>
      · obtain ⟨rfl, rfl⟩ := assignOpEV_int (rk := .int) lt llv ltmp lbits lvol rfl he
        have hd := dl.trans ha.dm
        simp only [DataModel.ArithOp.isShift, Bool.false_eq_true, ↓reduceIte, hd, le] at hr
        rw [rval_plain rfl rfl] at hr
        cases hr
        refine ⟨rfl, rfl, rfl, il, dl, bl, ?_⟩
        refine (EvE.assignOp hs hc (fun _ hm _ hb => hm.decode hσ hb) (fun _ _ _ hm hw => hm.store hw) hl (evk _) (fun _ => rfl)).congr fun m => ?_
        cases h1 : readInt dm m k p <;>
          simp [run, target, hres, hσ, h1, arithE, DataModel.ArithOp.isShift, bind,
            Except.bind, pure, Except.pure, lift, Except.mapError]
    · cases ht
  | .string _, _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .generic .., _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .index .., _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .call .., _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .member .., _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .trailing .., _ + 1, _, _, _, _, _, _, _, ht, _, _ | .compound .., _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .sizeofE _, _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .sizeofT _, _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .alignofT _, _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .cast .., _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .const (.kw _), _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .const (.ident _), _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .const (.float _), _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .const (.str ..), _ + 1, _, _, _, _, _, _, _, ht, _, _
  | .const (.punct _), _ + 1, _, _, _, _, _, _, _, ht, _, _ => by simp [tyE] at ht

end safecc.Front.Sem
