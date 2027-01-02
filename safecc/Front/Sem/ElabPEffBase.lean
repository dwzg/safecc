-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.PEff
import safecc.Front.Fp.Wrap
import safecc.Front.Sem.ElabBitBase
import safecc.Front.Sem.ElabPAssign
import safecc.Front.Sem.LdHalves
import safecc.Front.Sem.Order
import safecc.Front.Sem.ElabEff
import safecc.Front.Sem.ElabConst
import safecc.Front.Sem.ElabCall
import safecc.Front.Sem.ElabTyName
import safecc.Front.Sem.ElabCast

/-!
# The elaborator on pointers and arrays with side effects: the operators

What the theorem of `safecc.Front.Sem.ElabPEff` (`elab_peff`) needs of
each operator of the fragment. That theorem: for an expression of the fragment of
`safecc.Front.Sem.PEff`, where the surface semantics gives a value, a
memory and the accesses of the evaluation, the core expression the
elaborator gives evaluates, in the core interpreter, to that value and
that memory. As `elab_ptr` and `elab_pasg`, it is a refinement, for the
elaborator without the checks of the safe profile, in memories whose
objects are no larger than the largest value of `ptrdiff_t`: the checks
of the accesses (§6.5p2) only add evaluations the surface semantics
rejects, and nothing here depends on them.

The relations `QR` and `QL` are those of `elab_ptr` with the memory
passed from one operand to the next: an operand is evaluated in the
memory the operands before it have left. A store keeps the sizes of the
allocations, so the memories stay small (`Small.store`). Unlike those of
`elab_ptr`, they bound the fuel per run, not once for all memories: a
function call needs fuel that depends on the run (the depth of the calls,
the number of iterations of its loops). Where two runs are combined, the
larger of their bounds does for both.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}

/-- The core rvalue `ce` evaluates, in every small memory where `r` gives
a value, a memory and accesses, to that value of type `t` and that
memory, which is small too. The fuel it needs depends on the run: enough
fuel is some bound `N` for that memory, and any more. -/
def QR (dm : DataModel) (ctx : Ctx Stmt) (env : C.Env) (ce : Expr) (t : CType)
    (r : Mem → Except Err (SV × Mem × BFoot)) : Prop :=
  ∀ m, Small dm ctx m → ∀ v m' fp, r m = .ok (v, m', fp) →
    Fits dm t v ∧ Small dm ctx m' ∧ ∃ N, ∀ f, N ≤ f → evalRv ctx env f ce m = .ok (toVal t v, m')

/-- The core rvalue `ce`, evaluated as a void expression (§6.3.2.2p1),
evaluates as `r` says: in every small memory where `r` gives a result,
to some value, which is discarded, and the memory `r` gives, which is
small too. -/
def QD (dm : DataModel) (ctx : Ctx Stmt) (env : C.Env) (ce : Expr)
    (r : Mem → Except Err (SV × Mem × BFoot)) : Prop :=
  ∀ m, Small dm ctx m → ∀ v m' fp, r m = .ok (v, m', fp) →
    Small dm ctx m' ∧ ∃ N, ∀ f, N ≤ f → ∃ x, evalRv ctx env f ce m = .ok (x, m')

/-- The core rvalue `ce`, compared with 0 as `!`, `&&`, `||` and the
first operand of `?:` compare their operands (§6.5.3.3p5, §6.5.13p3,
§6.5.14p3, §6.5.15p4), as `r` says: in every small memory where `r`
gives a result, an integer, the core evaluates `ce`, with enough fuel,
to a value that compares unequal to 0 (`Interp.truth`) where the integer
is not 0, and leaves the memory `r` gives, which is small too. -/
def QT (dm : DataModel) (ctx : Ctx Stmt) (env : C.Env) (ce : Expr)
    (r : Mem → Except Err (SV × Mem × BFoot)) : Prop :=
  ∀ m, Small dm ctx m → ∀ v m' fp, r m = .ok (v, m', fp) →
    (∃ x, v = .int x) ∧ Small dm ctx m' ∧ ∃ N, ∀ f, N ≤ f → ∃ w,
      evalRv ctx env f ce m = .ok (w, m') ∧ Interp.truth w m' = .ok (v.toInt != 0, m')

/-- An rvalue that evaluates as `r` says evaluates so as a void
expression too. -/
theorem QR.qd {ce : Expr} {t : CType} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce t r) : QD dm ctx env ce r := by
  intro m hm v m' fp hv
  obtain ⟨-, hm', N, hN⟩ := h m hm v m' fp hv
  exact ⟨hm', N, fun f hf => ⟨_, hN f hf⟩⟩

/-- The core lvalue `ce` evaluates as `r` says: to the pointer it gives. -/
def QL (dm : DataModel) (ctx : Ctx Stmt) (env : C.Env) (ce : Expr)
    (r : Mem → Except Err (SV × Mem × BFoot)) : Prop :=
  ∀ m, Small dm ctx m → ∀ v m' fp, r m = .ok (v, m', fp) →
    ∃ p, v = .ptr p ∧ Small dm ctx m' ∧ ∃ N, ∀ f, N ≤ f → evalLv ctx env f ce m = .ok (p, m')

/-- An operand that says what its expression is (`EV.src`): the same value. -/
theorem QR.src {v : EV} {t : CType} {r : Mem → Except Err (SV × Mem × BFoot)} (x : Option Ast.Expr)
    (ht : v.t = t) (h : QR dm ctx env v.e t r) :
    ∃ v' : EV, v' = { v with src := x } ∧ v'.t = t ∧ QR dm ctx env v'.e t r := ⟨_, rfl, ht, h⟩

/-- `QR` for another surface function, which gives a result only where
the first gives the same value and memory. -/
theorem QR.mono {ce : Expr} {t : CType} {r r' : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce t r)
    (hr : ∀ m, Small dm ctx m → ∀ v m' fp, r' m = .ok (v, m', fp) → ∃ fp', r m = .ok (v, m', fp')) :
    QR dm ctx env ce t r' := by
  refine fun m hm v m' fp hv => ?_
  obtain ⟨fp', h'⟩ := hr m hm v m' fp hv
  exact h m hm v m' fp' h'

theorem QL.mono {ce : Expr} {r r' : Mem → Except Err (SV × Mem × BFoot)}
    (h : QL dm ctx env ce r)
    (hr : ∀ m, Small dm ctx m → ∀ v m' fp, r' m = .ok (v, m', fp) → ∃ fp', r m = .ok (v, m', fp')) :
    QL dm ctx env ce r' := by
  refine fun m hm v m' fp hv => ?_
  obtain ⟨fp', h'⟩ := hr m hm v m' fp hv
  exact h m hm v m' fp' h'

/-- An rvalue that evaluates with no effect (`REv`): as `r` says, where
`r` keeps the memory. -/
theorem QR.ofREv {ce : Expr} {t : CType} {r : Mem → Except UB SV}
    {R : Mem → Except Err (SV × Mem × BFoot)} (h : REv dm ctx env ce t r)
    (hR : ∀ m, Small dm ctx m → ∀ v m' fp, R m = .ok (v, m', fp) → m' = m ∧ r m = .ok v) :
    QR dm ctx env ce t R := by
  obtain ⟨N, hN⟩ := h
  refine fun m hm v m' fp hv => ?_
  obtain ⟨he, hr⟩ := hR m hm v m' fp hv
  rw [he]
  exact ⟨(hN N (Nat.le_refl _) m hm v hr).1, hm, N, fun f hf => (hN f hf m hm v hr).2⟩

theorem map_okE {ε α β : Type} {x : Except ε α} {f : α → β} {y : β} (h : x.map f = .ok y) :
    ∃ a, x = .ok a ∧ f a = y := by
  cases x <;> simp_all [Except.map]

theorem qbind_ok {α β : Type} {x : Except Err α} {f : α → Except Err β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

/-! ### Calls -/

/-- The core arguments `ces` evaluate as `r` says, in every small memory
where `r` gives values, with enough fuel for that run: to those values,
of the types `ts` of the parameters (§6.5.2.2p4, p7). -/
def QArgs (dm : DataModel) (ctx : Ctx Stmt) (env : C.Env) (ces : List Expr) (ts : List CType)
    (r : Mem → Except Err (List SV × Mem × BFoot)) : Prop :=
  ∀ m, Small dm ctx m → ∀ vs m' fp, r m = .ok (vs, m', fp) →
    FitsAll dm ts vs ∧ Small dm ctx m' ∧
      ∃ N, ∀ f, N ≤ f → evalArgs ctx env f ces m = .ok (List.zipWith toVal ts vs, m')

theorem QArgs.nil : QArgs dm ctx env [] [] fun m => .ok ([], m, {}) := by
  intro m hm vs m' fp h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨trivial, hm, 1, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalArgs]; rfl

theorem QArgs.cons {ce : Expr} {ces : List Expr} {t : CType} {ts : List CType}
    {r1 : Mem → Except Err (SV × Mem × BFoot)} {R : Mem → Except Err (List SV × Mem × BFoot)}
    (h1 : QR dm ctx env ce t r1) (h2 : QArgs dm ctx env ces ts R) :
    QArgs dm ctx env (ce :: ces) (t :: ts) (qargsCons r1 R) := by
  intro m hm vs m' fp h
  unfold qargsCons at h
  obtain ⟨⟨v, m1, f1⟩, e1, h⟩ := qbind_ok.1 h
  obtain ⟨⟨vs', m2, f2⟩, e2, h⟩ := qbind_ok.1 h
  rcases hcl : f1.clash f2 <;> simp only [hcl] at h
  case true => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  have h' : (v :: vs', m2, f1.union f2) = (vs, m', fp) := by
    simpa [pure, Except.pure] using h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl, rfl⟩ := h'
  obtain ⟨fv, hm1, N1, hN1⟩ := h1 m hm v m1 f1 e1
  obtain ⟨fvs, hm2, N2, hN2⟩ := h2 m1 hm1 vs' m2 f2 e2
  refine ⟨⟨fv, fvs⟩, hm2, max N1 N2 + 1, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalArgs]
  simp only [bind, StateT.bind, Except.bind, hN1 g (by omega), hN2 g (by omega), pure,
    StateT.pure, Except.pure, List.zipWith_cons_cons]

/-- A call of the core function at `p`, the address of `core`: the
arguments, then the call (§6.5.2.2p10). -/
theorem QR.call {core : Ident} {p : Pointer} {fty r : CType} {ps : List CType} {ces : List Expr}
    {R : Mem → Except Err (List SV × Mem × BFoot)} {call : List SV → Mem → Except Err (Option SV × Mem)}
    (hp : ctx.funPtrs.lookup core = some p) (hR : QArgs dm ctx env ces ps R)
    (hc : CallOk dm ctx fty p r ps call) (hfn : callable fty fty = true := by exact callable_refl ..) :
    QR dm ctx env (.call fty (.funcAddr core) ces) r (qcall R call) := by
  intro m hm v m' fp h
  unfold qcall at h
  obtain ⟨⟨vs, m1, fp1⟩, e1, h⟩ := qbind_ok.1 h
  obtain ⟨⟨v2, m2⟩, e2, h⟩ := qbind_ok.1 h
  rcases v2 with _ | v2
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨fvs, hm1, N1, hN1⟩ := hR m hm vs m1 fp1 e1
  obtain ⟨hm2, w, N2, hN2, hw⟩ := hc m1 hm1 vs fvs _ m2 e2
  obtain ⟨fv, rfl⟩ := hw _ rfl
  refine ⟨fv, hm2, max N1 N2 + 2, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  rw [evalRv]
  simp only [evalRv, funcVal, hp, act, bind, StateT.bind, Except.bind, pure, StateT.pure,
    Except.pure, hN1 (g + 1) (by omega), hN2 fty hfn (g + 1) (by omega)]

/-- A call of the core function at `p`, the address of `core`, as a void
expression (§6.3.2.2p1): the arguments, then the call (§6.5.2.2p10),
whose value, if any, is discarded (§6.5.2.2p5, §6.9.1p12). -/
theorem QD.call {core : Ident} {p : Pointer} {fty r : CType} {ps : List CType} {ces : List Expr}
    {R : Mem → Except Err (List SV × Mem × BFoot)} {call : List SV → Mem → Except Err (Option SV × Mem)}
    (hp : ctx.funPtrs.lookup core = some p) (hR : QArgs dm ctx env ces ps R)
    (hc : CallOk dm ctx fty p r ps call) (hfn : callable fty fty = true := by exact callable_refl ..) :
    QD dm ctx env (.call fty (.funcAddr core) ces) (qcallD R call) := by
  intro m hm v m' fp h
  unfold qcallD at h
  obtain ⟨⟨vs, m1, fp1⟩, e1, h⟩ := qbind_ok.1 h
  obtain ⟨⟨v2, m2⟩, e2, h⟩ := qbind_ok.1 h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, -⟩ := h
  obtain ⟨fvs, hm1, N1, hN1⟩ := hR m hm vs m1 fp1 e1
  obtain ⟨hm2, w, N2, hN2, -⟩ := hc m1 hm1 vs fvs _ m2 e2
  refine ⟨hm2, max N1 N2 + 2, fun f hf => ⟨w, ?_⟩⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  rw [evalRv]
  simp only [evalRv, funcVal, hp, act, bind, StateT.bind, Except.bind, pure, StateT.pure,
    Except.pure, hN1 (g + 1) (by omega), hN2 fty hfn (g + 1) (by omega)]

/-- The function a pointer points to, in a memory where the functions are
where the core program has them (`FunsAt`): the core program's pointer
to it is that pointer (§6.3.2.1p4, §6.5.2.2p1). -/
theorem FunsAt.fnOfPtr {m : Mem} (hm : FunsAt ctx m) {p : Pointer} {g : String}
    (h : fnOfPtr m p = some g) : ctx.funPtrs.lookup g = some p := by
  obtain ⟨prov, addr⟩ := p
  unfold Sem.fnOfPtr at h
  cases prov with
  | empty => cases h
  | alloc id =>
    dsimp only at h
    rcases ha : m.allocs[id]? with _ | a
    · simp [ha] at h
    rw [ha] at h
    dsimp only at h
    rcases hk : a.kind with _ | g'
    · simp [hk] at h
    rw [hk] at h
    dsimp only at h
    split at h
    · rename_i hb
      cases h
      rw [hm.2 id a g ha hk, hb]
    · cases h

/-- The parameter types of a function type of the fragment are object
types of the fragment whose values are passed (§6.5.2.2p4). -/
theorem parTys_mem {E : TypeEnv} : ∀ {ps : List CType}, parTys E ps = true →
    ∀ t ∈ ps, valTy t = true ∧ objTy E t = true
  | [], _, _, ht => by cases ht
  | a :: as, hp, t, ht => by
    simp only [parTys, Bool.and_eq_true] at hp
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨hp.1.1, hp.1.2⟩
    · exact parTys_mem hp.2 t ht

/-- A pointer-to-function type of the fragment points to a function of
at most eight parameters, of object types of the fragment whose values
are passed (`fnTy`, §6.5.2.2p4, §6.7.6.3p4). -/
theorem objTy_fnPtr {E : TypeEnv} {pq : Quals} {r : CType} {ps : List CType} {v : Bool}
    (h : objTy E (.pointer pq (.function r ps v)) = true) :
    ps.length ≤ 8 ∧ (∀ t ∈ ps, valTy t = true ∧ objTy E t = true) ∧ (v = true → ps = []) := by
  rcases objTy_ptr.1 h with (h | h) | ⟨-, h⟩
  · cases h
  · simp [opTy, objTy, flexTy] at h
  obtain ⟨r', ps', v', e, h8, -, hp, hv⟩ := fnTy_fun h
  simp only [CType.function.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact ⟨h8, parTys_mem hp, hv⟩

/-- The arguments of a call through a pointer, after the pointer
(`qargsCons`), then the call (`callVia`): the parts of a run. -/
theorem callVia_run {F : Mem → Except Err (SV × Mem × BFoot)}
    {R : Mem → Except Err (List SV × Mem × BFoot)} {r : CType} {ps : List CType} {m : Mem}
    {vs : List SV} {m1 : Mem} {fp : BFoot} {ov : Option SV} {m2 : Mem}
    (e1 : qargsCons F R m = .ok (vs, m1, fp)) (e2 : callVia σ r ps vs m1 = .ok (ov, m2)) :
    ∃ fv m0 f0 vs' f1 g, F m = .ok (fv, m0, f0) ∧ R m0 = .ok (vs', m1, f1) ∧
      fnOfPtr m1 fv.toPtr = some g ∧ sigFits σ g r ps = true ∧ σ.call g vs' m1 = .ok (ov, m2) := by
  unfold qargsCons at e1
  obtain ⟨⟨fv, m0, f0⟩, eF, e1⟩ := qbind_ok.1 e1
  obtain ⟨⟨vs', m1', f1⟩, eR, e1⟩ := qbind_ok.1 e1
  rcases hcl : f0.clash f1 <;> simp only [hcl] at e1
  case true => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at e1
  have e' : (fv :: vs', m1', f0.union f1) = (vs, m1, fp) := by
    simpa [pure, Except.pure] using e1
  simp only [Prod.mk.injEq] at e'
  obtain ⟨rfl, rfl, rfl⟩ := e'
  simp only [callVia] at e2
  rcases hg : fnOfPtr m1' fv.toPtr with _ | g
  · simp [hg, throw, throwThe, MonadExceptOf.throw] at e2
  rw [hg] at e2
  dsimp only at e2
  split at e2
  · rename_i hs
    exact ⟨fv, m0, f0, vs', f1, g, eF, eR, hg, hs, e2⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at e2

/-- The type of the definition of a function that may be called through a type
(`sigFits`). -/
theorem sigFits_some {g : String} {r : CType} {ps : List CType} (h : sigFits σ g r ps = true) :
    ∃ s, σ.sigs g = some s ∧ callable (.function s.1 s.2 false) (.function r ps false) = true := by
  unfold sigFits at h
  cases hs : σ.sigs g with
  | none => simp [hs] at h
  | some s => exact ⟨s, rfl, by simpa [hs] using h⟩

/-- A value of a type is one of a type that may stand for it (§6.5.2.2p9), and the
core has the same value for it. -/
theorem sameSlot_fits {t u : CType} (h : sameSlot t u = true) (v : SV) :
    (Fits dm u v ↔ Fits dm t v) ∧ toVal u v = toVal t v := by
  by_cases hp : ∃ q a, u = .pointer q a
  · obtain ⟨q, a, rfl⟩ := hp
    obtain ⟨q', a', rfl⟩ := sameSlot_ptr h
    cases v <;> simp [Fits, toVal]
  · rw [sameSlot_eq h fun q a e => hp ⟨q, a, e⟩]
    exact ⟨Iff.rfl, rfl⟩

theorem sameSlots_fits : ∀ {ts us : List CType}, sameSlots ts us = true → ∀ {vs : List SV}, FitsAll dm us vs →
    FitsAll dm ts vs ∧ List.zipWith toVal us vs = List.zipWith toVal ts vs
  | [], [], _, _, h => ⟨h, rfl⟩
  | t :: ts, u :: us, h, vs, hf => by
    simp only [sameSlots, Bool.and_eq_true] at h
    cases vs with
    | nil => exact hf.elim
    | cons v vs =>
      obtain ⟨h1, h2⟩ := sameSlots_fits h.2 hf.2
      have h3 := sameSlot_fits (dm := dm) h.1 v
      exact ⟨⟨h3.1.1 hf.1, h1⟩, by simp only [List.zipWith_cons_cons, h2, h3.2]⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp [sameSlots] at h

/-- A function called through a type compatible with its own (§6.5.2.2p9): values of the
parameter types of that type are values of its parameter types, and what it returns is a
value of the type that the call has. -/
theorem CallOk.through {p : Pointer} {r r' : CType} {ps ps' : List CType}
    {call : List SV → Mem → Except Err (Option SV × Mem)}
    (hc : CallOk dm ctx (Elab.coreFunType r' ps' false) p r' ps' call)
    (hcl : callable (.function r' ps' false) (.function r ps false) = true) (h8 : ps.length ≤ 8) :
    ∀ m, Small dm ctx m → ∀ vs, FitsAll dm ps vs → ∀ ov m', call vs m = .ok (ov, m') →
      Small dm ctx m' ∧ ∃ w N, (∀ f, N ≤ f →
        callFun ctx f (Elab.coreFunType r ps false) (.ptr p) (List.zipWith toVal ps vs) m = .ok (w, m')) ∧
        ∀ v, ov = some v → Fits dm r v ∧ w = toVal r v := by
  intro m hm vs hvs ov m' h
  have hcl' := hcl
  simp only [callable, Bool.and_eq_true, beq_self_eq_true, and_true] at hcl'
  obtain ⟨hr, hps⟩ := hcl'
  have h8' : ps'.length ≤ 8 := by rw [sameSlots_length hps]; exact h8
  obtain ⟨hvs', hz⟩ := sameSlots_fits hps hvs
  obtain ⟨hm', w, N, hN, hw⟩ := hc m hm vs hvs' ov m' h
  refine ⟨hm', w, N, fun f hf => ?_, fun v hv => ?_⟩
  · rw [hz]
    exact hN _ (by simpa [Elab.coreFunType, Elab.regParams, Elab.hasBlock, h8, h8', Nat.not_lt.2 h8, Nat.not_lt.2 h8'] using hcl) f hf
  · have h3 := sameSlot_fits (dm := dm) hr v
    exact ⟨h3.1.2 (hw v hv).1, by rw [(hw v hv).2, h3.2]⟩

/-- A call through the value of the core expression `fe` of a pointer
type, to a function of the return type `r` and the parameter types `ps`:
the pointer, then the arguments, then the call (§6.5.2.2p1, p10) of the
function the pointer points to, whose type is compatible with that of the call
(`callVia`, §6.5.2.2p9), which is the core function of its name. -/
theorem QR.callP {fe : Expr} {q : Quals} {t r : CType} {ps : List CType} {ces : List Expr}
    {F : Mem → Except Err (SV × Mem × BFoot)} {R : Mem → Except Err (List SV × Mem × BFoot)}
    (hF : QR dm ctx env fe (.pointer q t) F) (hR : QArgs dm ctx env ces ps R)
    (h8 : ps.length ≤ 8)
    (hsig : ∀ g r ps, σ.sigs g = some (r, ps) → ∀ vs m ov m', σ.call g vs m = .ok (ov, m') →
      ∃ p, ctx.funPtrs.lookup g = some p ∧
        CallOk dm ctx (Elab.coreFunType r ps false) p r ps (σ.call g)) :
    QR dm ctx env (.call (Elab.coreFunType r ps false) fe ces) r
      (qcall (qargsCons F R) (callVia σ r ps)) := by
  intro m hm v m' fp h
  unfold qcall at h
  obtain ⟨⟨vs, m1, fp1⟩, e1, h⟩ := qbind_ok.1 h
  obtain ⟨⟨v2, m2⟩, e2, h⟩ := qbind_ok.1 h
  rcases v2 with _ | v2
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨fv, m0, f0, vs', f1, g, eF, eR, hg, hs, ec⟩ := callVia_run e1 e2
  obtain ⟨-, hm0, N0, hN0⟩ := hF m hm fv m0 f0 eF
  obtain ⟨fvs, hm1, N1, hN1⟩ := hR m0 hm0 vs' m1 f1 eR
  obtain ⟨⟨r0, ps0⟩, hg0, hcl⟩ := sigFits_some hs
  obtain ⟨p, hp, hc⟩ := hsig g r0 ps0 hg0 _ _ _ _ ec
  rw [hm1.2.1.fnOfPtr hg] at hp
  cases hp
  obtain ⟨hm2, w, N2, hN2, hw⟩ := hc.through hcl h8 m1 hm1 vs' fvs _ m2 ec
  obtain ⟨fv', rfl⟩ := hw _ rfl
  refine ⟨fv', hm2, max (max N0 N1) N2 + 2, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  rw [evalRv]
  simp only [bind, StateT.bind, Except.bind, hN0 (g + 1) (by omega), hN1 (g + 1) (by omega), toVal,
    hN2 (g + 1) (by omega)]

/-- A call through a pointer, as `QR.callP`, evaluated as a void
expression (§6.3.2.2p1): its value, if any, is discarded (§6.5.2.2p5,
§6.9.1p12). -/
theorem QD.callP {fe : Expr} {q : Quals} {t r : CType} {ps : List CType} {ces : List Expr}
    {F : Mem → Except Err (SV × Mem × BFoot)} {R : Mem → Except Err (List SV × Mem × BFoot)}
    (hF : QR dm ctx env fe (.pointer q t) F) (hR : QArgs dm ctx env ces ps R)
    (h8 : ps.length ≤ 8)
    (hsig : ∀ g r ps, σ.sigs g = some (r, ps) → ∀ vs m ov m', σ.call g vs m = .ok (ov, m') →
      ∃ p, ctx.funPtrs.lookup g = some p ∧
        CallOk dm ctx (Elab.coreFunType r ps false) p r ps (σ.call g)) :
    QD dm ctx env (.call (Elab.coreFunType r ps false) fe ces)
      (qcallD (qargsCons F R) (callVia σ r ps)) := by
  intro m hm v m' fp h
  unfold qcallD at h
  obtain ⟨⟨vs, m1, fp1⟩, e1, h⟩ := qbind_ok.1 h
  obtain ⟨⟨v2, m2⟩, e2, h⟩ := qbind_ok.1 h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, -⟩ := h
  obtain ⟨fv, m0, f0, vs', f1, g, eF, eR, hg, hs, ec⟩ := callVia_run e1 e2
  obtain ⟨-, hm0, N0, hN0⟩ := hF m hm fv m0 f0 eF
  obtain ⟨fvs, hm1, N1, hN1⟩ := hR m0 hm0 vs' m1 f1 eR
  obtain ⟨⟨r0, ps0⟩, hg0, hcl⟩ := sigFits_some hs
  obtain ⟨p, hp, hc⟩ := hsig g r0 ps0 hg0 _ _ _ _ ec
  rw [hm1.2.1.fnOfPtr hg] at hp
  cases hp
  obtain ⟨hm2, w, N2, hN2, -⟩ := hc.through hcl h8 m1 hm1 vs' fvs _ m2 ec
  refine ⟨hm2, max (max N0 N1) N2 + 2, fun f hf => ⟨w, ?_⟩⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  rw [evalRv]
  simp only [bind, StateT.bind, Except.bind, hN0 (g + 1) (by omega), hN1 (g + 1) (by omega), toVal,
    hN2 (g + 1) (by omega)]

/-- A store keeps the functions where they are: it changes only bytes. -/
theorem FunsAt.store {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (hm : FunsAt ctx m) (h : m.storeBytes p bs al = .ok m') : FunsAt ctx m' := by
  obtain ⟨id, off, a, -, ha, -, rfl⟩ := storeBytes_ok h
  refine hm.keep (fun i b hb => ?_) (fun i a' ha' hl => ?_)
  · by_cases e : id = i
    · subst e
      rw [ha] at hb
      cases hb
      exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, rfl, rfl⟩
    · exact ⟨b, by rw [List.getElem?_set_ne e]; exact hb, rfl, rfl⟩
  · have := (List.getElem?_eq_some_iff.1 ha').1
    simp only [List.length_set] at this
    omega

/-- A store keeps the sizes of the allocations and the functions. -/
theorem Small.store {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat} (hm : Small dm ctx m)
    (h : m.storeBytes p bs al = .ok m') : Small dm ctx m' := by
  have hwf := store_wf hm.2.2.1 h
  have hfn := hm.2.1.store h
  obtain ⟨id, off, a, -, ha, -, rfl⟩ := storeBytes_ok h
  refine ⟨?_, hfn, hwf, hm.2.2.2.of rfl fun b hb => ?_⟩
  rotate_left
  · rcases List.mem_or_eq_of_mem_set hb with hb | rfl
    · exact ⟨b, hb, rfl, rfl⟩
    · exact ⟨a, List.mem_of_getElem? ha, rfl, rfl⟩
  intro b hb
  rcases List.mem_or_eq_of_mem_set hb with hb | rfl
  · exact hm.1 b hb
  · exact hm.1 a (List.mem_of_getElem? ha)

theorem QR.small {ce : Expr} {t : CType} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce t r) {m m' : Mem} {v : SV} {fp : BFoot} (hm : Small dm ctx m)
    (hr : r m = .ok (v, m', fp)) : Small dm ctx m' := by
  exact (h m hm v m' fp hr).2.1

theorem QL.small {ce : Expr} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QL dm ctx env ce r) {m m' : Mem} {v : SV} {fp : BFoot} (hm : Small dm ctx m)
    (hr : r m = .ok (v, m', fp)) : Small dm ctx m' := by
  obtain ⟨_, _, h', _⟩ := h m hm v m' fp hr
  exact h'

theorem QR.const (hc : ctx.dm = dm) {k : IntKind} {x : Int} (h : dm.inRange k x) :
    QR dm ctx env (.intConst k x) (.int k) (fun m => .ok (.int x, m, {})) := by
  obtain ⟨N, hN⟩ := REv.const (env := env) hc h
  refine fun m hm v m' fp hv => ?_
  simp only [Except.ok.injEq, Prod.mk.injEq] at hv
  obtain ⟨rfl, rfl, rfl⟩ := hv
  exact ⟨(hN N (Nat.le_refl _) m hm _ rfl).1, hm, N, fun f hf => (hN f hf m hm _ rfl).2⟩

/-- A function designator is no member (§6.3.2.1p4, §6.5.2.3). -/
theorem fnDes_bfExpr : ∀ {e : Ast.Expr}, (fnDes σ e).isSome = true → bfExpr e = false
  | .ident _, _ => rfl
  | .paren e, h => by simp only [fnDes] at h; simpa [bfExpr] using fnDes_bfExpr h
  | .member .., h => by simp [fnDes] at h
  | .const _, h | .string _, h | .unary .., h | .binary .., h | .cond .., h | .assign .., h
  | .comma .., h | .call .., h | .index .., h | .postfix .., h | .prefix .., h | .cast .., h
  | .sizeofE _, h | .sizeofT _, h | .alignofT _, h | .generic .., h | .trailing .., h | .compound .., h => by
    simp [fnDes] at h

/-- `*E` is no member (§6.5.2.3). -/
theorem derefE_bfExpr : ∀ {e : Ast.Expr}, derefE e = true → bfExpr e = false
  | .paren e, h => by simp only [derefE] at h; simpa [bfExpr] using derefE_bfExpr h
  | .member .., h => by simp [derefE] at h
  | .ident _, _ | .const _, _ | .string _, _ | .unary .., _ | .binary .., _ | .cond .., _
  | .assign .., _ | .comma .., _ | .call .., _ | .index .., _ | .postfix .., _ | .prefix .., _
  | .cast .., _ | .sizeofE _, _ | .sizeofT _, _ | .alignofT _, _ | .generic .., _
  | .trailing .., _ | .compound .., _ => rfl

/-- The elaborator gives a function designator for one of the fragment
(§6.3.2.1p4). -/
theorem elabExpr_fnDes {s s' : Elab.St} {v : EV} (ha : PAgrees dm σ s ctx env) :
    ∀ {e : Ast.Expr} {n : Nat}, (fnDes σ e).isSome = true → elabExpr n e s = .ok (v, s') →
      v.fn = true
  | .ident x, n, h, he => by
    simp only [fnDes] at h
    split at h
    · cases h
    rename_i hr
    split at h
    · rename_i g r ps w hσ
      obtain ⟨p, hx, -⟩ := ha.fn x g r ps w hσ
      cases n with
      | zero => rw [elabExpr] at he; exact absurd he err_ok
      | succ n =>
        rw [elabExpr] at he
        split at he <;> try contradiction
        · rename_i hx'; cases hx'; simp [reserved] at hr
        rename_i hx'
        cases hx'
        simp only [lookupId] at he
        el_simp at he
        rw [hx] at he
        simp only [noteRef, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
          StateT.modifyGet, StateT.pure, pure, Except.pure, bind, Except.bind] at he
        cases he
        rfl
    · cases h
  | .paren e, n, h, he => by
    simp only [fnDes] at h
    cases n with
    | zero => rw [elabExpr] at he; exact absurd he err_ok
    | succ n =>
      rw [elabExpr] at he
      el_simp at he
      exact elabExpr_fnDes ha h he
  | .member .., _, h, _ | .const _, _, h, _ | .string _, _, h, _ | .unary .., _, h, _
  | .binary .., _, h, _ | .cond .., _, h, _ | .assign .., _, h, _ | .comma .., _, h, _
  | .call .., _, h, _ | .index .., _, h, _ | .postfix .., _, h, _ | .prefix .., _, h, _
  | .cast .., _, h, _ | .sizeofE _, _, h, _ | .sizeofT _, _, h, _ | .alignofT _, _, h, _
  | .generic .., _, h, _ | .trailing .., _, h, _ | .compound .., _, h, _ => by simp [fnDes] at h

theorem fnAtFrom_some {g : String} : ∀ {as : List Allocation} {i : Nat} {p : Pointer},
    fnAtFrom g as i = some p → ∃ j a, as[j]? = some a ∧ a.kind = .function g ∧ p = ⟨.alloc (i + j), a.base⟩
  | [], _, _, h => by cases h
  | a :: as, i, p, h => by
    simp only [fnAtFrom] at h
    split at h
    · cases h; exact ⟨0, a, rfl, by assumption, rfl⟩
    · obtain ⟨j, b, h1, h2, h3⟩ := fnAtFrom_some h
      refine ⟨j + 1, b, by simpa using h1, h2, ?_⟩
      rw [h3, show i + 1 + j = i + (j + 1) by omega]

/-- The pointer to a function `g` the surface semantics finds in a memory
where the functions are where the core program has them (`FunsAt`) is
the core program's pointer to `g` (§6.3.2.1p4). -/
theorem FunsAt.fnAt {m : Mem} (hm : FunsAt ctx m) {g : String} {p : Pointer}
    (h : fnAt m g = some p) : ctx.funPtrs.lookup g = some p := by
  obtain ⟨j, a, h1, h2, rfl⟩ := fnAtFrom_some h
  simpa using hm.2 j a g h1 h2

/-- A function designator (§6.3.2.1p4): the core address of the function
`g`, the pointer to it the surface semantics finds in the memory. -/
theorem QR.funcAddr {g : String} {t : CType} {r : Mem → Except Err (SV × Mem × BFoot)}
    (hr : ∀ m v m' fp, r m = .ok (v, m', fp) → ∃ p, fnAt m g = some p ∧ v = .ptr p ∧ m' = m) :
    QR dm ctx env (.funcAddr g) (.pointer {} t) r := by
  intro m hm v m' fp hv
  obtain ⟨p, hp, rfl, rfl⟩ := hr m v m' fp hv
  refine ⟨trivial, hm, 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by omega⟩
  simp [evalRv, funcVal, hm.2.1.fnAt hp, act, toVal, SV.toPtr, pure, StateT.pure, Except.pure]

theorem qmap_ok {r : Mem → Except Err (SV × Mem × BFoot)} {g : Mem → SV → Except UB SV}
    {m : Mem} {w : SV} {m' : Mem} {fp : BFoot} (h : qmap r g m = .ok (w, m', fp)) :
    ∃ v, r m = .ok (v, m', fp) ∧ g m' v = .ok w := by
  unfold qmap at h
  obtain ⟨⟨v, m1, f⟩, h1, h⟩ := qbind_ok.1 h
  obtain ⟨w', h2, h⟩ := qbind_ok.1 h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨v, h1, lift_ok h2⟩

theorem qnum_ok {r : Mem → Except Err (SV × Mem × BFoot)} {m : Mem} {w : SV} {m' : Mem} {fp : BFoot}
    (h : qnum r m = .ok (w, m', fp)) : ∃ v, r m = .ok (v, m', fp) ∧ v.num = .ok w := by
  unfold qnum at h
  obtain ⟨⟨v, m1, f⟩, h1, h⟩ := qbind_ok.1 h
  obtain ⟨u, h2, h⟩ := qbind_ok.1 h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨v, h1, lift_ok h2⟩

theorem qnum_idem (r : Mem → Except Err (SV × Mem × BFoot)) : qnum (qnum r) = qnum r := by
  funext m
  have hn : ∀ v w : SV, v.num = .ok w → w.num = .ok w := by
    intro v w h
    cases v with
    | byte x t => cases t <;> cases h; rfl
    | _ => cases h; rfl
  unfold qnum
  cases r m with
  | error e => rfl
  | ok x =>
    cases h : x.1.num with
    | error u => simp only [bind, Except.bind, h]; rfl
    | ok w => simp only [bind, Except.bind, h, lift, Except.mapError, pure, Except.pure, hn _ _ h]

@[simp] theorem qnum_const (x : Int) (f : BFoot) :
    qnum (fun m => .ok (.int x, m, f)) = fun m => .ok (.int x, m, f) := rfl

theorem qnum_of {r : Mem → Except Err (SV × Mem × BFoot)} {m m' : Mem} {v w : SV} {fp : BFoot}
    (h : r m = .ok (v, m', fp)) (hn : v.num = .ok w) : qnum r m = .ok (w, m', fp) := by
  simp [qnum, h, hn, bind, Except.bind, lift, Except.mapError, pure, Except.pure]

/-- An operand that is a pointer, or a number already (`SV.num`). -/
theorem QR.num {ce : Expr} {t : CType} (ht : ∀ k, t = .int k → k.isChar = false)
    {r : Mem → Except Err (SV × Mem × BFoot)} (h : QR dm ctx env ce t r) : QR dm ctx env ce t (qnum r) := by
  refine fun m hm w m' fp hw => ?_
  obtain ⟨v, hv, hn⟩ := qnum_ok hw
  have := h m hm v m' fp hv
  rw [this.1.num_eq ht hn]
  exact this

theorem QR.numP {ce : Expr} {q : Quals} {t : CType} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce (.pointer q t) r) : QR dm ctx env ce (.pointer q t) (qnum r) :=
  h.num fun k e => by cases e

theorem QR.numF {ce : Expr} {k : FloatKind} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce (.float k) r) : QR dm ctx env ce (.float k) (qnum r) :=
  h.num fun k e => by cases e

/-- The conversion of a number, and the number of a converted value. -/
theorem SV.conv_num {k : IntKind} {v w : SV} (h : v.num = .ok w) : w.conv dm k = .int (dm.convert k w.toInt) := by
  cases v with
  | byte x t => cases t <;> cases h; rfl
  | _ => cases h; rfl

theorem SV.num_conv {k : IntKind} {v w : SV} (h : v.num = .ok w) :
    v.toInt = w.toInt ∧ (v.conv dm k).num = .ok (.int (dm.convert k w.toInt)) := by
  cases v with
  | byte x t => cases t <;> cases h; exact ⟨rfl, rfl⟩
  | _ => cases h; exact ⟨rfl, rfl⟩

/-- `W` gives what an evaluation gives, but for its accesses: the elaborator's
proofs do not depend on them. -/
def Same (W : (Mem → Except Err (SV × Mem × BFoot)) → Mem → Except Err (SV × Mem × BFoot)) : Prop :=
  ∀ r m v m' f, W r m = .ok (v, m', f) → ∃ f', r m = .ok (v, m', f')

theorem Same.id : Same fun r => r := fun _ _ _ _ f h => ⟨f, h⟩

theorem Same.settled : Same Sem.settled := by
  intro r m v m' f h
  obtain ⟨⟨v1, m1, f1⟩, h1, h⟩ := qbind_ok.1 h
  cases h
  exact ⟨f1, h1⟩

theorem QR.same {W} (hW : Same W) {ce : Expr} {t : CType} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce t r) : QR dm ctx env ce t (W r) :=
  h.mono fun m _ v m' f hv => hW r m v m' f hv

theorem QL.var {c : Ident} {p : Pointer} (hl : (env.lookup c <|> ctx.globals.lookup c) = some p) :
    QL dm ctx env (.var c) (fun m => .ok (.ptr p, m, {})) := by
  obtain ⟨N, hN⟩ := LEv.var (dm := dm) (ctx := ctx) hl
  refine fun m hm v m' fp hv => ?_
  simp only [Except.ok.injEq, Prod.mk.injEq] at hv
  obtain ⟨rfl, rfl, rfl⟩ := hv
  obtain ⟨q, h1, -⟩ := hN N (Nat.le_refl _) m hm _ rfl
  refine ⟨q, h1, hm, N, fun f hf => ?_⟩
  obtain ⟨q', h1', h2⟩ := hN f hf m hm _ rfl
  rw [h1] at h1'
  cases h1'
  exact h2

theorem QR.load_int (hs : Sane dm) (hc : ctx.dm = dm) {k : IntKind} {ce : Expr}
    {r : Mem → Except Err (SV × Mem × BFoot)} (h : QL dm ctx env ce r) :
    QR dm ctx env (.load (.int k) ce) (.int k) (qmap r fun m v => readSV dm m k v.toPtr) := by
  refine fun m hm w m' fp hv => ?_
  obtain ⟨v, hr, hv⟩ := qmap_ok hv
  obtain ⟨p, rfl, hm', N, hN⟩ := h m hm _ _ _ hr
  obtain ⟨h1, h2⟩ := loadVal_sv (ctx := ctx) hs hc hv
  refine ⟨h1, hm', N + 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  rw [show (SV.ptr p).toPtr = p from rfl] at h2
  simp only [bind, StateT.bind, hN f (by omega), Except.bind, act, h2]

/-- An event of the trace changes no object. -/
theorem Small.emit {m : Mem} (hm : Small dm ctx m) (e : List Event) : Small dm ctx (emitEv m e) := hm

/-- Only a pointer with provenance is read or written through
(TS 6010): so no access of the fragment goes to a device
(`Interp.isDeviceAccess`). -/
theorem prov_of_load {m : Mem} {p : Pointer} {n a : Nat} {bs : List MemByte}
    (h : m.loadBytes p n a = .ok bs) : (p.prov == .empty) = false := by
  obtain ⟨prov, addr⟩ := p
  cases prov with
  | empty =>
    simp [Mem.loadBytes, Mem.check, Mem.objectOf, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw] at h
  | alloc id => rfl

/-- A volatile read of the core language (§6.7.3p7), of an object of the
memory or a register of a device, is the read `vget`, one access. -/
theorem volatileLoad_ok (hs : Sane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) {k : IntKind} {m m' : Mem}
    {p : Pointer} {v : SV} (h : vget dm σ k m p = .ok (v, m')) :
    Fits dm (.int k) v ∧ volatileLoad ctx k p m = .ok (toVal (.int k) v, m') ∧ ∃ e, m' = emitEv m e := by
  unfold vget readVol at h
  obtain ⟨y, hy, h⟩ := mbind_ok.1 h
  obtain ⟨n, hn, h⟩ := mbind_ok.1 h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  split at hy
  · -- a register
    rename_i hd
    unfold devAt at hd
    simp only [Bool.and_eq_true] at hd
    obtain ⟨hin, hb⟩ := hdv _ _ hd.2
    have h1w := accessEvents_one (by simpa using hd.1.2 : dm.sizeOf k ≤ dm.sizeofPointer) .vread p.addr
    have hd' : isDeviceAccess ctx p (dm.sizeOf k) = true := by
      simp only [isDeviceAccess, hc, hin, Bool.and_true, hd.1]
    unfold readDev at hy
    split at hy
    · cases hy
    rename_i hal
    have hal' : p.addr % dm.sizeOf k = 0 := by simpa using hal
    rw [hb] at hy
    unfold volatileLoad
    by_cases hk : k = .bool
    · simp only [hk, ↓reduceIte] at hy
      split at hy
      · rename_i hle
        cases hy
        subst hk
        refine ⟨?_, ?_, _, rfl⟩
        · show dm.inRange .bool _
          simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned, DataModel.width,
            Bool.false_eq_true, ↓reduceIte]
          omega
        · ev_simp [Interp.sizeAlignOf, sizeAlign, hc, hd', hal', hle, h1w, emit, emitAccess, emitEv, modify, modifyGet,
            MonadStateOf.modifyGet, StateT.modifyGet, toVal, SV.toInt]
      · cases hy
    · simp only [hk, ↓reduceIte] at hy
      cases hy
      refine ⟨dm.convert_inRange _ _ (hs.width k), ?_, _, rfl⟩
      ev_simp [Interp.sizeAlignOf, sizeAlign, hc, hd', hal', hk, h1w, emit, emitAccess, emitEv, modify, modifyGet,
        MonadStateOf.modifyGet, StateT.modifyGet, toVal, SV.toInt]
  · obtain ⟨h1, h2⟩ := loadVal_sv (ctx := ctx) hs hc hy
    obtain ⟨x, -, hx, -, hnum, -⟩ := h1.num hn
    refine ⟨h1, ?_, _, rfl⟩
    obtain ⟨bs, hb, -⟩ := mbind_ok.1 hy
    have hd : isDeviceAccess ctx p (dm.sizeOf k) = false := by simp [isDeviceAccess, prov_of_load hb]
    unfold volatileLoad
    ev_simp [Interp.sizeAlignOf, sizeAlign, hc, hd, h2, Compiler.Kit.asInt_num hnum, hx, emit, emitAccess, emitEv, modify,
      modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- An evaluation by `r` of an lvalue, then a volatile read of its object of
type `k`. -/
def vloadRun (dm : DataModel) (σ : PEnv) (k : IntKind) (r : Mem → Except Err (SV × Mem × BFoot)) :
    Mem → Except Err (SV × Mem × BFoot) :=
  qmapM r fun m v => vget dm σ k m v.toPtr

theorem vloadRun_ok {k : IntKind} {r : Mem → Except Err (SV × Mem × BFoot)} {m m' : Mem} {w : SV}
    {fp : BFoot} (h : vloadRun dm σ k r m = .ok (w, m', fp)) :
    ∃ v m1, r m = .ok (v, m1, fp) ∧ vget dm σ k m1 v.toPtr = .ok (w, m') := by
  unfold vloadRun qmapM at h
  obtain ⟨⟨v, m1, f⟩, h1, h⟩ := qbind_ok.1 h
  obtain ⟨⟨w', m2⟩, h2, h⟩ := qbind_ok.1 h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨v, m1, h1, lift_ok h2⟩

theorem vloadRun_of {k : IntKind} {r : Mem → Except Err (SV × Mem × BFoot)} {m m1 : Mem} {v w : SV}
    {f : BFoot} {a : Bool} (h1 : r m = .ok (v, m1, f))
    (h2 : lconv dm σ m1 (some (.lv (.int k) ⟨a, true⟩)) v = .ok w) :
    vloadRun dm σ k r m = .ok (w, vrdMem dm (some (.lv (.int k) ⟨a, true⟩)) v w m1, f) := by
  obtain ⟨hx, n, hn⟩ := (lconv_int h2).2 rfl
  simp [vloadRun, qmapM, h1, vget, hx, hn, lift, Except.mapError, bind, Except.bind, pure,
    Except.pure, vrdMem, vevents, vsize, vseen]

/-- A volatile load of the core language: one access (§6.7.3p7). -/
theorem QR.vload (hs : Sane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) {k : IntKind} {ce : Expr}
    {r : Mem → Except Err (SV × Mem × BFoot)} (h : QL dm ctx env ce r) :
    QR dm ctx env (.vload (.int k) ce) (.int k) (vloadRun dm σ k r) := by
  refine fun m hm w m' fp hv => ?_
  obtain ⟨v, m1, hr, hx⟩ := vloadRun_ok hv
  obtain ⟨p, rfl, hm1, N, hN⟩ := h m hm _ _ _ hr
  obtain ⟨h1, h2, e, rfl⟩ := volatileLoad_ok (ctx := ctx) hs hc hdv hx
  refine ⟨h1, hm1.emit _, N + 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  simp only [SV.toPtr] at h2
  simp only [bind, StateT.bind, hN f (by omega), Except.bind, act, volatileRead, h2]

/-- As `vloadRun`, of a pointer object. -/
def vloadPRun (dm : DataModel) (r : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  qmapM r fun m v => do
    let p ← readPtr dm m v.toPtr
    pure (.ptr p, emitEv m (Interp.accessEvents dm.sizeofPointer .vread v.toPtr.addr dm.sizeofPointer p.addr))

theorem vloadPRun_of {q : Quals} {t : CType} {r : Mem → Except Err (SV × Mem × BFoot)} {m m1 : Mem} {v w : SV}
    {f : BFoot} {a : Bool} (h1 : r m = .ok (v, m1, f))
    (h2 : lconv dm σ m1 (some (.lv (.pointer q t) ⟨a, true⟩)) v = .ok w) :
    vloadPRun dm r m = .ok (w, vrdMem dm (some (.lv (.pointer q t) ⟨a, true⟩)) v w m1, f) := by
  simp only [lconv] at h2
  cases hx : readPtr dm m1 v.toPtr with
  | error u => simp [hx, Functor.map, Except.map] at h2
  | ok x =>
    simp only [hx, Functor.map, Except.map, Except.ok.injEq] at h2
    subst h2
    simp [vloadPRun, qmapM, h1, hx, lift, Except.mapError, bind, Except.bind, pure, Except.pure, vrdMem,
      vevents, vsize, vseen, SV.toPtr_ptr]

/-- A volatile load of a pointer of the core language: one access (§6.7.3p7), which is
observed with the address, and whose value keeps the provenance (TS 6010). -/
theorem QR.vloadP (hc : ctx.dm = dm) {q : Quals} {t : CType} {ce : Expr}
    {r : Mem → Except Err (SV × Mem × BFoot)} (h : QL dm ctx env ce r) :
    QR dm ctx env (.vload (.pointer q t) ce) (.pointer q t) (vloadPRun dm r) := by
  refine fun m hm w m' fp hv => ?_
  unfold vloadPRun qmapM at hv
  obtain ⟨⟨v, m1, f⟩, hr, hv⟩ := qbind_ok.1 hv
  obtain ⟨⟨w', m2⟩, h2, hv⟩ := qbind_ok.1 hv
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
  obtain ⟨rfl, rfl, rfl⟩ := hv
  obtain ⟨x, hx, h2⟩ := mbind_ok.1 (lift_ok h2)
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨p, rfl, hm1, N, hN⟩ := h m hm _ _ _ hr
  refine ⟨trivial, hm1.emit _, N + 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have hp := hN f (by omega)
  rw [evalRv]
  unfold readPtr at hx
  simp only [SV.toPtr] at hx
  simp only [bind, StateT.bind, hp]
  cases h1 : m1.loadBytes p dm.sizeofPointer dm.sizeofPointer with
  | error u => simp [h1, bind, Except.bind] at hx
  | ok bs =>
    simp only [h1, bind, Except.bind] at hx
    ev_simp [act, volatileRead, volatilePtrLoad, Interp.loadVal, Interp.sizeAlignOf, sizeAlign, hc, h1, hx, toVal,
      SV.toPtr, asPtr, accessEvents_one (Nat.le_refl _), emit, emitAccess, emitEv, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- As `vloadRun`, of a floating object that is accessed by the integer of its encoding. -/
def vloadFRun (dm : DataModel) (k : FloatKind) (r : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  qmapM r fun m v => do
    let b ← readFlt m k v.toPtr
    pure (.flt k b, emitEv m (Interp.accessEvents dm.sizeofPointer .vread v.toPtr.addr (fltSize k) b))

theorem vloadFRun_of {k : FloatKind} {rk : IntKind} (hk : Elab.Fp.repr k = some rk)
    {r : Mem → Except Err (SV × Mem × BFoot)} {m m1 : Mem} {v w : SV}
    {f : BFoot} {a : Bool} (h1 : r m = .ok (v, m1, f))
    (h2 : lconv dm σ m1 (some (.lv (.float k) ⟨a, true⟩)) v = .ok w) :
    vloadFRun dm k r m = .ok (w, vrdMem dm (some (.lv (.float k) ⟨a, true⟩)) v w m1, f) := by
  simp only [lconv] at h2
  cases hx : readFlt m1 k v.toPtr with
  | error u => simp [hx, Functor.map, Except.map] at h2
  | ok x =>
    simp only [hx, Functor.map, Except.map, Except.ok.injEq] at h2
    subst h2
    cases k <;> cases hk <;>
      simp [vloadFRun, qmapM, h1, hx, lift, Except.mapError, bind, Except.bind, pure, Except.pure, vrdMem,
        vevents, vsize, vseen, SV.toBits]

/-- The core reads a floating object as the integer of its encoding. -/
theorem loadVal_fltI (hs : PSane dm) (hc : ctx.dm = dm) {k : FloatKind} {rk : IntKind}
    (hk : Elab.Fp.repr k = some rk) {m : Mem} {p : Pointer} {b : Nat} (h : readFlt m k p = .ok b) :
    loadVal ctx (.int rk) p m = .ok (fltVal k b, m) ∧ fltVal k b = .int rk b ∧ dm.sizeOf rk = fltSize k ∧
      b < 2 ^ (8 * fltSize k) := by
  obtain ⟨-, hb⟩ := loadVal_flt (ctx := ctx) hs hc (k := k) (by cases k <;> first | rfl | cases hk) h
  refine ⟨?_, ?_, ?_, hb⟩
  · unfold readFlt at h
    obtain ⟨bs, hld, h⟩ := mbind_ok.1 h
    obtain ⟨vs, h2, rfl, -⟩ := decodeFlt_ok h
    obtain ⟨c1, c2⟩ := convert_enc hs hb
    cases k <;> cases hk
    · have h1 : m.loadBytes p 4 4 = .ok bs := hld
      ev_simp [Interp.loadVal, Interp.sizeAlignOf, sizeAlign, DataModel.sizeOf, hs.i32, h1, decodeIntVal, IntKind.isChar,
        Mem.decodeInt, h2, hc, c1 rfl, fltVal]
    · have h1 : m.loadBytes p 8 8 = .ok bs := hld
      ev_simp [Interp.loadVal, Interp.sizeAlignOf, sizeAlign, DataModel.sizeOf, hs.i64, h1, decodeIntVal, IntKind.isChar,
        Mem.decodeInt, h2, hc, c2 rfl, fltVal]
  · cases k <;> cases hk <;> rfl
  · cases k <;> cases hk <;> simp [DataModel.sizeOf, hs.i32, hs.i64, fltSize]

/-- A volatile load of a floating object of the core language: one access (§6.7.3p7) of the
integer of its encoding. -/
theorem QR.vloadF (hs : PSane dm) (hc : ctx.dm = dm) {k : FloatKind} {rk : IntKind}
    (hk : Elab.Fp.repr k = some rk) {ce : Expr}
    {r : Mem → Except Err (SV × Mem × BFoot)} (h : QL dm ctx env ce r) :
    QR dm ctx env (.vload (.int rk) ce) (.float k) (vloadFRun dm k r) := by
  refine fun m hm w m' fp hv => ?_
  unfold vloadFRun qmapM at hv
  obtain ⟨⟨v, m1, f⟩, hr, hv⟩ := qbind_ok.1 hv
  obtain ⟨⟨w', m2⟩, h2, hv⟩ := qbind_ok.1 hv
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
  obtain ⟨rfl, rfl, rfl⟩ := hv
  obtain ⟨x, hx, h2⟩ := mbind_ok.1 (lift_ok h2)
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨p, rfl, hm1, N, hN⟩ := h m hm _ _ _ hr
  simp only [SV.toPtr] at hx
  obtain ⟨h3, h4, h5, hb⟩ := loadVal_fltI (ctx := ctx) hs hc hk hx
  refine ⟨⟨rfl, hb⟩, hm1.emit _, N + 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have hp := hN f (by omega)
  have hd : isDeviceAccess ctx p (dm.sizeOf rk) = false := by
    unfold readFlt at hx
    obtain ⟨bs, hbs, -⟩ := mbind_ok.1 hx
    simp [isDeviceAccess, prov_of_load hbs]
  rw [evalRv]
  simp only [bind, StateT.bind, hp]
  rw [h4] at h3
  rw [h5] at hd
  ev_simp [act, volatileRead, volatileLoad, Interp.sizeAlignOf, sizeAlign, hc, hd, h3, h4, h5, asInt, toVal, SV.toPtr,
    SV.toBits, emit, emitAccess, emitEv, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

theorem QR.load_ptr (hc : ctx.dm = dm) {q : Quals} {t : CType} {ce : Expr}
    {r : Mem → Except Err (SV × Mem × BFoot)} (h : QL dm ctx env ce r) :
    QR dm ctx env (.load (.pointer q t) ce) (.pointer q t)
      (qmap r fun m v => (readPtr dm m v.toPtr).map .ptr) := by
  refine fun m hm w m' fp hv => ?_
  obtain ⟨v, hr, hv⟩ := qmap_ok hv
  obtain ⟨p, rfl, hm', N, hN⟩ := h m hm _ _ _ hr
  cases hx : readPtr dm m' p with
  | error u => simp [SV.toPtr, hx, Except.map] at hv
  | ok x =>
    simp only [SV.toPtr, hx, Except.map, Except.ok.injEq] at hv
    subst hv
    refine ⟨trivial, hm', N + 1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hp := hN f (by omega)
    rw [evalRv]
    unfold readPtr at hx
    simp only [bind, StateT.bind, hp]
    cases h1 : m'.loadBytes p dm.sizeofPointer dm.sizeofPointer with
    | error u => simp [h1, bind, Except.bind] at hx
    | ok bs =>
      simp only [h1, bind, Except.bind] at hx
      ev_simp [Interp.loadVal, Interp.sizeAlignOf, sizeAlign, hc, h1, hx, toVal, SV.toPtr]

theorem QR.load_flt (hs : PSane dm) (hc : ctx.dm = dm) {k : FloatKind} (hk : fragFlt k = true) {ce : Expr}
    {r : Mem → Except Err (SV × Mem × BFoot)} (h : QL dm ctx env ce r) :
    QR dm ctx env (.load (.float k) ce) (.float k)
      (qmap r fun m v => .flt k <$> readFlt m k v.toPtr) := by
  refine fun m hm w m' fp hv => ?_
  obtain ⟨v, hr, hv⟩ := qmap_ok hv
  obtain ⟨p, rfl, hm', N, hN⟩ := h m hm _ _ _ hr
  cases hx : readFlt m' k p with
  | error u => simp [SV.toPtr, hx, Functor.map, Except.map] at hv
  | ok b =>
    simp only [SV.toPtr, hx, Functor.map, Except.map, Except.ok.injEq] at hv
    subst hv
    obtain ⟨h1, h2⟩ := loadVal_flt (ctx := ctx) hs hc hk hx
    refine ⟨⟨rfl, h2⟩, hm', N + 1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hp := hN f (by omega)
    rw [evalRv]
    simp only [bind, StateT.bind, hp]
    ev_simp [h1, toVal, SV.toBits]

theorem QR.load_agg {k : CompositeKind} {tag : String} {n a : Nat} {ce : Expr}
    {r : Mem → Except Err (SV × Mem × BFoot)}
    (hsz : sizeAlign ctx.dm ctx.tenv (.composite k tag) = some (n, a))
    (h : QL dm ctx env ce r) :
    QR dm ctx env (.load (.composite k tag) ce) (.composite k tag)
      (qmap r fun m v => .agg <$> m.loadBytes v.toPtr n a) := by
  refine fun m hm w m' fp hv => ?_
  obtain ⟨v, hr, hv⟩ := qmap_ok hv
  obtain ⟨p, rfl, hm', N, hN⟩ := h m hm _ _ _ hr
  cases hx : m'.loadBytes p n a with
  | error u => simp [SV.toPtr, hx, Functor.map, Except.map] at hv
  | ok bs =>
    simp only [SV.toPtr, hx, Functor.map, Except.map, Except.ok.injEq] at hv
    subst hv
    refine ⟨trivial, hm', N + 1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hp := hN f (by omega)
    rw [evalRv]
    simp only [bind, StateT.bind, hp]
    ev_simp [Interp.loadVal, Interp.sizeAlignOf, hsz, hx, toVal]

theorem QR.addrOf {q : Quals} {t : CType} {ce : Expr} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QL dm ctx env ce r) : QR dm ctx env (.addrOf ce) (.pointer q t) r := by
  refine fun m hm v m' fp hv => ?_
  obtain ⟨p, rfl, hm', N, hN⟩ := h m hm v m' fp hv
  refine ⟨trivial, hm', N + 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have hp := hN f (by omega)
  rw [evalRv]
  simp [bind, StateT.bind, hp, Except.bind, pure, StateT.pure, Except.pure, toVal, SV.toPtr]

theorem QR.decay {q : Quals} {t : CType} {ce : Expr} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QL dm ctx env ce r) : QR dm ctx env (.decay ce) (.pointer q t) r := by
  refine fun m hm v m' fp hv => ?_
  obtain ⟨p, rfl, hm', N, hN⟩ := h m hm v m' fp hv
  refine ⟨trivial, hm', N + 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have hp := hN f (by omega)
  rw [evalRv]
  simp [bind, StateT.bind, hp, Except.bind, pure, StateT.pure, Except.pure, toVal, SV.toPtr]

theorem QL.deref {q : Quals} {t : CType} {ce : Expr} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce (.pointer q t) r) : QL dm ctx env (.deref ce) r := by
  refine fun m hm v m' fp hv => ?_
  obtain ⟨hf', hm', N, hN⟩ := h m hm v m' fp hv
  obtain ⟨p, rfl⟩ := hf'.ptr
  refine ⟨p, rfl, hm', N + 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have hp := hN f (by omega)
  rw [evalLv]
  simp [bind, StateT.bind, hp, Except.bind, toVal, SV.toPtr, act, Interp.asPtr, pure,
    StateT.pure, Except.pure]

theorem QL.member {ce : Expr} {r : Mem → Except Err (SV × Mem × BFoot)} {k : CompositeKind}
    {tag f : String} {o : Nat} {t : CType} (hc : ctx.dm = dm)
    (hm : memberOffset? ctx.tenv k tag f = some (o, t)) (h : QL dm ctx env ce r) :
    QL dm ctx env (.member ce k tag f) (qmap r fun _ v =>
      .ok (.ptr { v.toPtr with addr := (v.toPtr.addr + o) % 2 ^ (8 * dm.sizeofPointer) })) := by
  refine fun m hm' w m' fp hv => ?_
  obtain ⟨v, hr, hv⟩ := qmap_ok hv
  cases hv
  obtain ⟨p, rfl, hs', N, hN⟩ := h m hm' _ _ _ hr
  refine ⟨_, rfl, hs', N + 1, fun g hg => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  have hp := hN g (by omega)
  rw [evalLv]
  simp [bind, StateT.bind, hp, Except.bind, SV.toPtr, act, Interp.memberPtr, hm, hc, pure,
    StateT.pure, Except.pure]

theorem QL.chain (hc : ctx.dm = dm) {e0 e : Expr} {o : Nat} (h : MChain ctx.tenv e0 e o) :
    ∀ {r : Mem → Except Err (SV × Mem × BFoot)}, QL dm ctx env e0 r →
    QL dm ctx env e (qmap r fun _ v =>
      .ok (.ptr { v.toPtr with addr := (v.toPtr.addr + o) % 2 ^ (8 * dm.sizeofPointer) })) := by
  induction h with
  | one hm => exact fun hr => QL.member hc hm hr
  | step hm _ ih =>
    intro r hr
    refine (ih (QL.member hc hm hr)).mono fun m _ w m' fp hw => ⟨fp, ?_⟩
    obtain ⟨v, hv, hw⟩ := qmap_ok hw
    cases hw
    simp only [qmap, hv, bind, Except.bind, lift, Except.mapError, pure, Except.pure, SV.toPtr_ptr]
    rw [shift_shift]

theorem qbin_ok {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} {g : Mem → SV → SV → Except UB SV}
    {m : Mem} {w : SV} {m' : Mem} {fp : BFoot} (h : qbin r1 r2 g m = .ok (w, m', fp)) :
    ∃ v1 m1 f1 v2 f2, r1 m = .ok (v1, m1, f1) ∧ r2 m1 = .ok (v2, m', f2) ∧
      g m' v1 v2 = .ok w ∧ f1.clash f2 = false ∧ fp = f1.union f2 := by
  unfold qbin at h
  obtain ⟨⟨v1, m1, f1⟩, h1, h⟩ := qbind_ok.1 h
  obtain ⟨⟨v2, m2, f2⟩, h2, h⟩ := qbind_ok.1 h
  cases hc : f1.clash f2
  · simp only [hc] at h
    obtain ⟨w', h3, h⟩ := qbind_ok.1 h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨v1, m1, f1, v2, f2, h1, h2, lift_ok h3, hc, rfl⟩
  · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

theorem qbin_of {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} {g : Mem → SV → SV → Except UB SV}
    {m m1 m2 : Mem} {v1 v2 w : SV} {f1 f2 : BFoot} (h1 : r1 m = .ok (v1, m1, f1))
    (h2 : r2 m1 = .ok (v2, m2, f2)) (hg : g m2 v1 v2 = .ok w) (hc : f1.clash f2 = false) :
    qbin r1 r2 g m = .ok (w, m2, f1.union f2) := by
  simp [qbin, h1, h2, hg, hc, bind, Except.bind, lift, Except.mapError, pure, Except.pure]

theorem qmap_of {r : Mem → Except Err (SV × Mem × BFoot)} {g : Mem → SV → Except UB SV}
    {m m1 : Mem} {v w : SV} {f : BFoot} (h : r m = .ok (v, m1, f)) (hg : g m1 v = .ok w) :
    qmap r g m = .ok (w, m1, f) := by
  simp [qmap, h, hg, bind, Except.bind, lift, Except.mapError, pure, Except.pure]

theorem QR.sameMap {W} (hW : Same W) {ce : Expr} {t : CType} {r : Mem → Except Err (SV × Mem × BFoot)}
    {g : Mem → SV → Except UB SV} (h : QR dm ctx env ce t (qmap r g)) : QR dm ctx env ce t (qmap (W r) g) :=
  h.mono fun m _ v m' f hv => by
    obtain ⟨u, hu, hv⟩ := qmap_ok hv
    obtain ⟨f', hu⟩ := hW r m _ _ _ hu
    exact ⟨f', qmap_of hu hv⟩

/-- A core expression that evaluates one operand, then a step that does
not change the memory, as the surface function `g` on its value. -/
theorem QR.step1 {ce e1 : Expr} {t1 t : CType} {F : Value → Act Value}
    {r : Mem → Except Err (SV × Mem × BFoot)} {g : Mem → SV → Except UB SV}
    (hev : ∀ f m, evalRv ctx env (f + 1) ce m = (do
      let v ← evalRv ctx env f e1
      act (F v)) m)
    (h1 : QR dm ctx env e1 t1 r)
    (hg : ∀ v w m, Small dm ctx m → Fits dm t1 v → g m v = .ok w →
      Fits dm t w ∧ act (F (toVal t1 v)) m = .ok (toVal t w, m)) :
    QR dm ctx env ce t (qmap r g) := by
  refine fun m hm w m' fp hv => ?_
  obtain ⟨v, hr, hv⟩ := qmap_ok hv
  obtain ⟨hfv, hm', N, hN⟩ := h1 m hm _ _ _ hr
  obtain ⟨hfw, ha⟩ := hg v w m' hm' hfv hv
  refine ⟨hfw, hm', N + 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have hp := hN f (by omega)
  rw [hev]
  simp [bind, StateT.bind, hp, Except.bind, ha]

/-- `QR.step1`, where the operand is used as a number. -/
theorem QR.step1N {ce e1 : Expr} {t1 t : CType} {F : Value → Act Value}
    {r : Mem → Except Err (SV × Mem × BFoot)} {g : Mem → SV → Except UB SV}
    (hev : ∀ f m, evalRv ctx env (f + 1) ce m = (do
      let v ← evalRv ctx env f e1
      act (F v)) m)
    (h1 : QR dm ctx env e1 t1 r)
    (hg : ∀ u v w m, Small dm ctx m → Fits dm t1 u → u.num = .ok v → g m v = .ok w →
      Fits dm t w ∧ act (F (toVal t1 u)) m = .ok (toVal t w, m)) :
    QR dm ctx env ce t (qmap (qnum r) g) := by
  refine (QR.step1 (g := fun m u => u.num.bind (g m)) hev h1 fun u w m hm hf hv => ?_).mono
    fun m _ w m' fp hw => ⟨fp, ?_⟩
  · obtain ⟨v, h3, h4⟩ := bind_ok.1 hv
    exact hg u v w m hm hf h3 h4
  · obtain ⟨v, hr, hv⟩ := qmap_ok hw
    obtain ⟨u, hu, hn⟩ := qnum_ok hr
    exact qmap_of hu (bind_ok.2 ⟨v, hn, hv⟩)

/-- A core expression that evaluates one operand, a step on its value
that does not change the memory, the other operand, then a step on both
values, as the surface function `g` on the two values. -/
theorem QR.step2 {α : Type} {ce e1 e2 : Expr} {t1 t2 t : CType} {F : Value → Act α}
    {G : α → Value → Act Value} {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    {g : Mem → SV → SV → Except UB SV}
    (hev : ∀ f m, evalRv ctx env (f + 1) ce m = (do
      let v1 ← evalRv ctx env f e1
      let a ← act (F v1)
      let v2 ← evalRv ctx env f e2
      act (G a v2)) m)
    (h1 : QR dm ctx env e1 t1 r1) (h2 : QR dm ctx env e2 t2 r2)
    (hg : ∀ v1 v2 w m1 m2, Small dm ctx m2 → Fits dm t1 v1 → Fits dm t2 v2 → g m2 v1 v2 = .ok w →
      ∃ a, act (F (toVal t1 v1)) m1 = .ok (a, m1) ∧ Fits dm t w ∧
        act (G a (toVal t2 v2)) m2 = .ok (toVal t w, m2)) :
    QR dm ctx env ce t (qbin r1 r2 g) := by
  refine fun m hm w m' fp hv => ?_
  obtain ⟨v1, m1, f1, v2, f2, hr1, hr2, hv, -⟩ := qbin_ok hv
  obtain ⟨hf1, hm1, N1, hN1⟩ := h1 m hm _ _ _ hr1
  obtain ⟨hf2, hm2, N2, hN2⟩ := h2 m1 hm1 _ _ _ hr2
  obtain ⟨a, ha, hfw, hb⟩ := hg v1 v2 w m1 m' hm2 hf1 hf2 hv
  refine ⟨hfw, hm2, max N1 N2 + 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have hp1 := hN1 f (by omega)
  have hp2 := hN2 f (by omega)
  rw [hev]
  simp [bind, StateT.bind, hp1, Except.bind, ha, hp2, hb]

/-- `QR.step2`, where the second operand is used as a number. -/
theorem QR.step2N {α : Type} {ce e1 e2 : Expr} {t1 t2 t : CType} {F : Value → Act α}
    {G : α → Value → Act Value} {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    {g : Mem → SV → SV → Except UB SV}
    (hev : ∀ f m, evalRv ctx env (f + 1) ce m = (do
      let v1 ← evalRv ctx env f e1
      let a ← act (F v1)
      let v2 ← evalRv ctx env f e2
      act (G a v2)) m)
    (h1 : QR dm ctx env e1 t1 r1) (h2 : QR dm ctx env e2 t2 r2)
    (hg : ∀ v1 u2 v2 w m1 m2, Small dm ctx m2 → Fits dm t1 v1 → Fits dm t2 u2 → u2.num = .ok v2 →
      g m2 v1 v2 = .ok w → ∃ a, act (F (toVal t1 v1)) m1 = .ok (a, m1) ∧ Fits dm t w ∧
        act (G a (toVal t2 u2)) m2 = .ok (toVal t w, m2)) :
    QR dm ctx env ce t (qbin r1 (qnum r2) g) := by
  refine (QR.step2 (g := fun m v1 u2 => u2.num.bind (g m v1)) hev h1 h2
    fun v1 u2 w m1 m2 hm hf1 hf2 hv => ?_).mono fun m _ w m' fp hw => ⟨fp, ?_⟩
  · obtain ⟨v2, h3, h4⟩ := bind_ok.1 hv
    exact hg v1 u2 v2 w m1 m2 hm hf1 hf2 h3 h4
  · obtain ⟨v1, m1, f1, v2, f2, hr1, hr2, hv, hcl, rfl⟩ := qbin_ok hw
    obtain ⟨u, hu, hn⟩ := qnum_ok hr2
    exact qbin_of hr1 hu (bind_ok.2 ⟨v2, hn, hv⟩) hcl

theorem QR.binop (hs : Sane dm) (hc : ctx.dm = dm) {op : DataModel.ArithOp} {k k2 : IntKind}
    {e1 e2 : Expr} {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    (h1 : QR dm ctx env e1 (.int k) r1) (h2 : QR dm ctx env e2 (.int k2) r2)
    (hk : op.isShift = false → k2 = k) (hk1 : k.isChar = false := by nchar) (hk2 : k2.isChar = false := by nchar) :
    QR dm ctx env (.binop op k e1 e2) (.int k)
      (qbin r1 r2 fun _ v1 v2 => (dm.arith op k v1.toInt v2.toInt).map .int) := by
  refine QR.step2 (fun f m => by rw [evalRv]) h1 h2 fun v1 v2 w m1 m2 _ hf1 hf2 hv => ?_
  obtain ⟨x, rfl, hx⟩ := hf1.int hk1
  obtain ⟨y, rfl, hy⟩ := hf2.int hk2
  cases hz : dm.arith op k x y with
  | error u => simp [SV.toInt, hz, Except.map] at hv
  | ok z =>
    simp only [SV.toInt, hz, Except.map, Except.ok.injEq] at hv
    subst hv
    refine ⟨x, by ev_simp [toVal, SV.toInt, Interp.asIntOf, Interp.asInt], dm.arith_inRange' _ _ _ _ _
      (hs.width _) hx (fun e => by have := hk e; subst this; exact hy) hz, ?_⟩
    cases hsh : op.isShift
    · have := hk hsh
      subst this
      ev_simp [toVal, SV.toInt, Interp.binopVal, Interp.asIntOf, Interp.asInt, hc, hsh, hz]
    · ev_simp [toVal, SV.toInt, Interp.binopVal, Interp.asIntOf, Interp.asInt, hc, hsh, hz]

theorem QR.cmp (hs : Sane dm) {op : DataModel.CmpOp} {k : IntKind} {e1 e2 : Expr}
    {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    (h1 : QR dm ctx env e1 (.int k) r1) (h2 : QR dm ctx env e2 (.int k) r2)
    (hk : k.isChar = false := by nchar) :
    QR dm ctx env (.cmp op k e1 e2) (.int .int)
      (qbin r1 r2 fun _ v1 v2 => .ok (.int (DataModel.cmp op v1.toInt v2.toInt))) := by
  refine QR.step2 (fun f m => by rw [evalRv]) h1 h2 fun v1 v2 w m1 m2 _ hf1 hf2 hv => ?_
  obtain ⟨x, rfl, hx⟩ := hf1.int hk
  obtain ⟨y, rfl, hy⟩ := hf2.int hk
  cases hv
  refine ⟨x, by ev_simp [toVal, SV.toInt, Interp.asIntOf, Interp.asInt], inRange_cmp hs _ _ _, ?_⟩
  ev_simp [toVal, SV.toInt, Interp.cmpVal, Interp.asIntOf, Interp.asInt]

theorem QR.ptrAdd (hc : ctx.dm = dm) {q : Quals} {t : CType} {k : IntKind} {a : Nat}
    (hsz : sizeAlign ctx.dm ctx.tenv t = some (szOf dm σ.tags t, a)) {e1 e2 : Expr}
    {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    (h1 : QR dm ctx env e1 (.pointer q t) r1) (h2 : QR dm ctx env e2 (.int k) r2) :
    QR dm ctx env (.ptrAdd t e1 e2) (.pointer q t)
      (qbin r1 (qnum r2) fun m v1 v2 => padd dm σ m t v1.toPtr v2.toInt) := by
  subst hc
  refine QR.step2N (fun f m => by rw [evalRv]) h1 h2 fun v1 u2 v2 w m1 m2 _ hf1 hf2 hu hv => ?_
  obtain ⟨p, rfl⟩ := hf1.ptr
  obtain ⟨x, rfl, -, -, hx, -⟩ := hf2.num hu
  unfold padd at hv
  cases hq : m2.move (8 * ctx.dm.sizeofPointer) p x (szOf ctx.dm σ.tags t) with
  | error u => simp [SV.toInt, SV.toPtr, hq, Functor.map, Except.map] at hv
  | ok p' =>
    simp only [SV.toInt, SV.toPtr, hq, Functor.map, Except.map, Except.ok.injEq] at hv
    subst hv
    refine ⟨p, by ev_simp [toVal, SV.toPtr, Interp.asPtr], trivial, ?_⟩
    ev_simp [toVal_ptr, SV.toPtr, Interp.ptrAddVal, Interp.asPtr, Compiler.Kit.asInt_num hx,
      Interp.sizeAlignOf, hsz, hq]

theorem QR.ptrCmp (hs : Sane dm) {op : DataModel.CmpOp} {q q' : Quals} {t t' : CType}
    {e1 e2 : Expr} {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    (h1 : QR dm ctx env e1 (.pointer q t) r1) (h2 : QR dm ctx env e2 (.pointer q' t') r2) :
    QR dm ctx env (.ptrCmp op e1 e2) (.int .int)
      (qbin r1 r2 fun m v1 v2 => pcmp m op v1.toPtr v2.toPtr) := by
  refine QR.step2 (fun f m => by rw [evalRv]) h1 h2 fun v1 v2 w m1 m2 _ hf1 hf2 hv => ?_
  obtain ⟨p, rfl⟩ := hf1.ptr
  obtain ⟨p2, rfl⟩ := hf2.ptr
  refine ⟨p, by ev_simp [toVal, SV.toPtr, Interp.asPtr], ?_⟩
  unfold pcmp at hv
  simp only [SV.toPtr] at hv
  cases op
  case eq | ne =>
    cases he : m2.ptrEq p p2 with
    | error u => simp [he, Functor.map, Except.map] at hv
    | ok b =>
      simp only [he, Functor.map, Except.map, Except.ok.injEq] at hv
      subst hv
      refine ⟨inRange_bit hs _, ?_⟩
      ev_simp [toVal, SV.toInt, SV.toPtr, Interp.ptrCmpVal, Interp.asPtr, he, intVal, bit]
  all_goals
    cases he : m2.order p p2 with
    | error u => simp [he, Functor.map, Except.map] at hv
    | ok ab =>
      simp only [he, Functor.map, Except.map, Except.ok.injEq] at hv
      subst hv
      refine ⟨inRange_cmp hs _ _ _, ?_⟩
      ev_simp [toVal, SV.toInt, SV.toPtr, Interp.ptrCmpVal, Interp.asPtr, he]

/-- The number that a value has where it is converted to an integer type
(`qnumFor`), and its conversion (`SV.conv`): `SV.convTo`. -/
theorem qnumFor_ok {k : IntKind} {r : Mem → Except Err (SV × Mem × BFoot)} {m m' : Mem} {w : SV} {fp : BFoot}
    (h : qnumFor k r m = .ok (w, m', fp)) :
    ∃ v, r m = .ok (v, m', fp) ∧ v.convTo dm k = .ok (w.conv dm k) := by
  unfold qnumFor at h
  unfold SV.convTo
  split at h
  · rename_i hk
    exact ⟨w, h, by simp only [hk, ite_true]; rfl⟩
  · rename_i hk
    obtain ⟨v, h1, h2⟩ := qnum_ok h
    exact ⟨v, h1, by simp only [hk, h2, ite_false, Bool.false_eq_true]; rfl⟩

theorem qnumFor_int {k : IntKind} {r : Mem → Except Err (SV × Mem × BFoot)} {m m' : Mem} {w : SV} {fp : BFoot}
    (hx : ∃ x, w = .int x) (hw : r m = .ok (w, m', fp)) : qnumFor k r m = .ok (w, m', fp) := by
  obtain ⟨x, rfl⟩ := hx
  unfold qnumFor
  split
  · exact hw
  · exact qnum_of hw rfl

theorem QR.cast (hs : Sane dm) (hc : ctx.dm = dm) {ce : Expr} {ka k : IntKind}
    {r : Mem → Except Err (SV × Mem × BFoot)} (h : QR dm ctx env ce (.int ka) r) (src : CType) :
    QR dm ctx env (.cast src (.int k) ce) (.int k)
      (qmap (qnumFor k r) fun _ v => .ok (v.conv dm k)) := by
  refine fun m hm w m' fp hv => ?_
  obtain ⟨u, hu, hv⟩ := qmap_ok hv
  cases hv
  obtain ⟨v, hr, hcv⟩ := qnumFor_ok (dm := dm) hu
  obtain ⟨hfv, hm', N, hN⟩ := h m hm _ _ _ hr
  obtain ⟨h1, h2⟩ := castVal_sv (ctx := ctx) hs hc hfv hcv m'
  refine ⟨h1, hm', N + 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  simp only [bind, StateT.bind, hN f (by omega), Except.bind, act, h2]

theorem QR.neg (hs : Sane dm) (hc : ctx.dm = dm) {ce : Expr} {k : IntKind}
    {r : Mem → Except Err (SV × Mem × BFoot)} (h : QR dm ctx env ce (.int k) r) (hk : k.isChar = false := by nchar) :
    QR dm ctx env (.unop .neg k ce) (.int k)
      (qmap r fun _ w => (dm.neg k w.toInt).map .int) := by
  refine QR.step1 (fun f m => by rw [evalRv]) h fun v w m _ hf hv => ?_
  obtain ⟨x, rfl, -⟩ := hf.int hk
  cases hy : dm.neg k x with
  | error u => simp [SV.toInt, hy, Except.map] at hv
  | ok y =>
    simp only [SV.toInt, hy, Except.map, Except.ok.injEq] at hv
    subst hv
    exact ⟨dm.neg_inRange _ _ _ (hs.width _) hy,
      by ev_simp [toVal, SV.toInt, Interp.unopVal, Interp.asIntOf, hc, hy]⟩

theorem QR.bnot (hs : Sane dm) (hc : ctx.dm = dm) {ce : Expr} {k : IntKind}
    {r : Mem → Except Err (SV × Mem × BFoot)} (h : QR dm ctx env ce (.int k) r) (hk : k.isChar = false := by nchar) :
    QR dm ctx env (.unop .bnot k ce) (.int k)
      (qmap r fun _ w => .ok (.int (dm.bnot k w.toInt))) := by
  refine QR.step1 (fun f m => by rw [evalRv]) h fun v w m _ hf hv => ?_
  obtain ⟨x, rfl, -⟩ := hf.int hk
  cases hv
  exact ⟨dm.bnot_inRange _ _ (hs.width _),
    by ev_simp [toVal, SV.toInt, Interp.unopVal, Interp.asIntOf, hc]⟩

/-- An integer compared with 0 (§6.5.3.3p5, §6.5.13p3, §6.5.14p3,
§6.5.15p4). -/
theorem QR.test_int {k : IntKind} {ce : Expr} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce (.int k) r) : QT dm ctx env ce (qnum r) := by
  refine fun m hm w m' fp hw => ?_
  obtain ⟨v, hv, hn⟩ := qnum_ok hw
  obtain ⟨hf, hm', N, hN⟩ := h m hm v m' fp hv
  obtain ⟨x, rfl, -, -, hx, -⟩ := hf.num hn
  exact ⟨⟨x, rfl⟩, hm', N, fun f hf => ⟨_, hN f hf, Compiler.Kit.truth_num hx m'⟩⟩

/-- A pointer compared with 0, that is with a null pointer (§6.5.9p6,
§6.3.2.3p3): `qtest` gives 1 where it compares unequal. -/
theorem QR.test_ptr {q : Quals} {t : CType} {ce : Expr}
    {r : Mem → Except Err (SV × Mem × BFoot)} (h : QR dm ctx env ce (.pointer q t) r) :
    QT dm ctx env ce (qmap r fun m v => do
      let b ← m.ptrEq v.toPtr .null
      pure (.int (bit !b))) := by
  refine fun m hm v m' fp hv => ?_
  obtain ⟨w, hw, hv⟩ := qmap_ok hv
  obtain ⟨hf, hm', N, hN⟩ := h m hm w m' fp hw
  obtain ⟨p, rfl⟩ := hf.ptr
  rcases he : m'.ptrEq p .null with u | b <;>
    simp only [SV.toPtr, he, bind, Except.bind, pure, Except.pure, reduceCtorEq,
      Except.ok.injEq] at hv
  subst hv
  refine ⟨⟨_, rfl⟩, hm', N, fun f hf => ⟨_, hN f hf, ?_⟩⟩
  cases b <;> simp [toVal, SV.toPtr, SV.toInt, Interp.truth, liftUB, he, bit, bind, StateT.bind,
    get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind, Except.pure]

/-- An operand of a scalar type of the fragment compared with 0 as
`qtest` says (§6.5.3.3p5, §6.5.13p3, §6.5.14p3, §6.5.15p4). -/
theorem QR.test {st : FpStore} {t : CType} {c : Option Cl} {ce : Expr}
    {r : Mem → Except Err (SV × Mem × BFoot)} (hc : c.map Cl.vt = some t)
    (ht : testTy t = true) (hf : ∀ k, t ≠ .float k) (h : QR dm ctx env ce t r) :
    QT dm ctx env ce (qtest dm st c (qnum r)) := by
  cases t with
  | int k =>
    rw [show qtest dm st c (qnum r) = qnum r by simp [qtest, hc]]
    exact QR.test_int h
  | pointer q u =>
    unfold qtest
    split
    · rename_i heq
      rw [hc] at heq
      cases heq
      exact QR.test_ptr h.numP
    · rename_i heq
      rw [hc] at heq
      cases heq
    · rename_i hne _
      exact absurd hc (hne _ _)
  | float k => exact absurd rfl (hf k)
  | _ => simp [testTy] at ht

theorem requireScalar_test {v : EV} {t : CType} (h : v.t = t) (ht : testTy t = true) (w : String)
    (s : Elab.St) : requireScalar v w s = .ok ((), s) := by
  unfold requireScalar; rw [h]
  cases t <;> first | rfl | simp [testTy] at ht

/-- The elaborator tests an operand of a scalar type of the fragment
against 0 by the operand itself, without the checks of the safe profile
(§6.5.3.3p5, §6.5.13p3, §6.5.14p3, §6.5.15p4). -/
theorem truth_test {v : EV} {t : CType} (h : v.t = t) (ht : testTy t = true) (hf : ∀ k, t ≠ .float k) {s : Elab.St}
    (hg : s.guard = false) : Elab.truth v s = .ok (v.e, s) := by
  unfold Elab.truth; rw [h]
  cases t with
  | int k => rfl
  | pointer q u =>
    simp [hg, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind, pure,
      StateT.pure, Except.pure]
  | float k => exact absurd rfl (hf k)
  | _ => simp [testTy] at ht

theorem qtest_int {c : Option Cl} {k : IntKind} (r : Mem → Except Err (SV × Mem × BFoot))
    (hc : c.map Cl.vt = some (.int k)) {st : FpStore} : qtest dm st c r = r := by
  simp [qtest, hc]

theorem QR.lnot (hs : Sane dm) {ce : Expr} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QT dm ctx env ce r) :
    QR dm ctx env (.lnot ce) (.int .int)
      (qmap r fun _ w => .ok (.int (bit (w.toInt == 0)))) := by
  refine fun m hm v m' fp hv => ?_
  obtain ⟨w, hw, hv⟩ := qmap_ok hv
  cases hv
  obtain ⟨⟨x, rfl⟩, hm', N, hN⟩ := h m hm _ _ _ hw
  refine ⟨inRange_bit hs _, hm', N + 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  obtain ⟨u, hp, ht⟩ := hN f (by omega)
  rw [evalRv]
  by_cases hx : x = 0 <;> ev_simp [hp, ht, toVal, SV.toInt, Interp.lnotVal, intVal, bit, hx]

/-- An integer expression converted to kind `k` (`toKind`, §6.3.1.3), where a
character type keeps the byte that the value may carry. -/
theorem QR.toKindC (hs : Sane dm) (hc : ctx.dm = dm) {v : EV} {ka k : IntKind}
    {r : Mem → Except Err (SV × Mem × BFoot)} (ht : v.t = .int ka) (h : QR dm ctx env v.e (.int ka) r) :
    QR dm ctx env (Elab.toKind k v) (.int k)
      (qmap (qnumFor k r) fun _ w => .ok (w.conv dm k)) := by
  unfold Elab.toKind
  split
  · rename_i he
    rw [ht] at he
    have e : ka = k := by simpa using he
    subst e
    refine fun m hm v m' fp hv => ?_
    obtain ⟨u, hu, hv⟩ := qmap_ok hv
    cases hv
    obtain ⟨w, hw, hcv⟩ := qnumFor_ok (dm := dm) hu
    obtain ⟨hfw, hm', hp⟩ := h m hm _ _ _ hw
    rw [hfw.convTo hs hcv]
    exact ⟨hfw, hm', hp⟩
  · exact h.cast hs hc _

/-- An integer expression converted to a kind `k` that is no character type:
an operand after the usual arithmetic conversions (§6.3.1.8). -/
theorem QR.toKind (hs : Sane dm) (hc : ctx.dm = dm) {v : EV} {ka k : IntKind}
    {r : Mem → Except Err (SV × Mem × BFoot)} (ht : v.t = .int ka) (h : QR dm ctx env v.e (.int ka) r)
    (hk : k.isChar = false := by nchar) :
    QR dm ctx env (Elab.toKind k v) (.int k)
      (qmap (qnum r) fun _ w => .ok (.int (dm.convert k w.toInt))) := by
  refine (h.toKindC (k := k) hs hc ht).mono fun m _ v m' fp hv => ⟨fp, ?_⟩
  obtain ⟨u, hu, hv⟩ := qmap_ok hv
  cases hv
  refine qmap_of (v := u) (by unfold qnumFor; rw [hk]; exact hu) ?_
  obtain ⟨w, -, hn⟩ := qnum_ok hu
  rw [SV.conv_num hn]

/-- `QR.toKindC` for an operand that is a number already. -/
theorem QR.toKindI (hs : Sane dm) (hc : ctx.dm = dm) {v : EV} {ka k : IntKind}
    {r : Mem → Except Err (SV × Mem × BFoot)} (ht : v.t = .int ka) (h : QR dm ctx env v.e (.int ka) r)
    (hn : ∀ m v m' f, r m = .ok (v, m', f) → ∃ x, v = .int x) :
    QR dm ctx env (Elab.toKind k v) (.int k)
      (qmap r fun _ w => .ok (.int (dm.convert k w.toInt))) := by
  refine (h.toKindC (k := k) hs hc ht).mono fun m _ v m' fp hv => ⟨fp, ?_⟩
  obtain ⟨u, hu, hv⟩ := qmap_ok hv
  obtain ⟨x, rfl⟩ := hn _ _ _ _ hu
  exact qmap_of (qnumFor_int ⟨x, rfl⟩ hu) hv

/-- The core rvalue `ce` evaluates as `r` says, to a value that has the
number that `r` gives, but may carry a byte besides, if its kind `k` is a
character type. -/
def QN (dm : DataModel) (ctx : Ctx Stmt) (env : C.Env) (ce : Expr) (k : IntKind)
    (r : Mem → Except Err (SV × Mem × BFoot)) : Prop :=
  ∀ m, Small dm ctx m → ∀ v m' fp, r m = .ok (v, m', fp) →
    ∃ x, v = .int x ∧ Small dm ctx m' ∧ ∃ w : Value, w.num? = some x ∧
      (k.isChar = false → w = .int k x) ∧ ∃ N, ∀ f, N ≤ f → evalRv ctx env f ce m = .ok (w, m')

theorem QR.toQN {ce : Expr} {k : IntKind} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce (.int k) r) : QN dm ctx env ce k (qnum r) := by
  refine fun m hm w m' fp hw => ?_
  obtain ⟨v, hv, hn⟩ := qnum_ok hw
  obtain ⟨hf, hm', hN⟩ := h m hm v m' fp hv
  obtain ⟨x, rfl, -, -, hx, hk⟩ := hf.num hn
  exact ⟨x, rfl, hm', _, hx, hk, hN⟩

theorem QN.mono {ce : Expr} {k : IntKind} {r r' : Mem → Except Err (SV × Mem × BFoot)}
    (h : QN dm ctx env ce k r)
    (hr : ∀ m, Small dm ctx m → ∀ v m' fp, r' m = .ok (v, m', fp) → ∃ fp', r m = .ok (v, m', fp')) :
    QN dm ctx env ce k r' := by
  refine fun m hm v m' fp hv => ?_
  obtain ⟨fp', h'⟩ := hr m hm v m' fp hv
  exact h m hm v m' fp' h'

/-- A number converted to the kind `k` of a bit-field (§6.5.16.1p2), a
character type too. -/
theorem QR.toKindN (hs : Sane dm) (hc : ctx.dm = dm) {v : EV} {ka k : IntKind}
    {r : Mem → Except Err (SV × Mem × BFoot)} (ht : v.t = .int ka) (h : QR dm ctx env v.e (.int ka) r) :
    QN dm ctx env (Elab.toKind k v) k (qmap (qnum r) fun _ w => .ok (.int (dm.convert k w.toInt))) := by
  refine (h.toKindC (k := k) hs hc ht).toQN.mono fun m _ v m' fp hv => ⟨fp, ?_⟩
  obtain ⟨u, hu, hv⟩ := qmap_ok hv
  cases hv
  obtain ⟨w, hw, hn⟩ := qnum_ok hu
  obtain ⟨h1, h2⟩ := SV.num_conv (dm := dm) (k := k) hn
  unfold qnumFor
  split
  · exact qnum_of (qmap_of hw rfl) h2
  · exact qnum_of (qmap_of hu rfl) (by rw [SV.conv_num hn]; rfl)

theorem fltConst_ok {sp : String} {k : FloatKind} {b : Nat} (h : Sem.fltConst sp = some (k, b)) :
    Elab.Fp.literal sp = .ok (k, b) ∧ fragFlt k = true ∧ b < 2 ^ (8 * fltSize k) := by
  unfold Sem.fltConst at h
  split at h
  · rename_i h0
    split at h
    · rename_i hb
      cases h
      exact ⟨h0, hb⟩
    · cases h
  · cases h

theorem fltConst_frag {sp : String} {k : FloatKind} {b : Nat} (h : Sem.fltConst sp = some (k, b)) :
    fragFlt k = true := (fltConst_ok h).2.1

/-- A floating constant (§6.4.4.2): the elaborator has its encoding in the
integer type that holds it. -/
theorem QR.fltConst (hs : PSane dm) (hc : ctx.dm = dm) {k : FloatKind} {rk : IntKind} {b : Nat}
    (hr : Elab.Fp.repr k = some rk) (hb : b < 2 ^ (8 * fltSize k)) :
    QR dm ctx env (.intConst rk b) (.float k) (fun m => .ok (.flt k b, m, {})) := by
  obtain ⟨c1, c2⟩ := convert_enc hs hb
  refine fun m hm v m' fp hv => ?_
  simp only [Except.ok.injEq, Prod.mk.injEq] at hv
  obtain ⟨rfl, rfl, rfl⟩ := hv
  refine ⟨⟨rfl, hb⟩, hm, 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  cases k with
  | longDouble => cases hr
  | float =>
    cases hr
    have hi : ctx.dm.inRange .uint b := by
      rw [hc]; have := dm.convert_inRange .uint b (hs.sane.width .uint); rwa [c1 rfl] at this
    ev_simp [Interp.constVal, hi, toVal, SV.toBits, fltVal]
  | double =>
    cases hr
    have hi : ctx.dm.inRange .ullong b := by
      rw [hc]; have := dm.convert_inRange .ullong b (hs.sane.width .ullong); rwa [c2 rfl] at this
    ev_simp [Interp.constVal, hi, toVal, SV.toBits, fltVal]

/-! ### Operations on floating types -/

theorem runOp_ok {st : FpStore} {o : FOp} {m m' : Mem} {w : SV} :
    runOp dm st o m = .ok (w, m') ↔ ∃ v, fpRun dm st o m = .ok (v, m') ∧ w = v.sv := by
  unfold runOp
  rcases fpRun dm st o m with (_ | _) | ⟨v, m2⟩ <;> simp
  constructor
  · rintro ⟨rfl, rfl⟩; exact ⟨_, ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩

/-- The objects that a call for an operation leaves behind keep the memory
small. -/
theorem Small.leavesDead (hc : ctx.dm = dm) {m : Mem} (hm : Small dm ctx m) {as : List Allocation}
    (ha : ∀ a ∈ as, a.live = false ∧ a.kind = .object ∧ (a.size : Int) ≤ ctx.dm.maxValue (Front.ptrKind ctx.dm) ∧
      a.base + a.size ≤ m.limit ∧ a.bytes.length = a.size) :
    Small dm ctx { m with allocs := m.allocs ++ as } := by
  subst hc
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5, h6⟩ := hm
  refine ⟨fun a h => ?_, ⟨fun c p hp => ?_, fun id a g hi hk => ?_⟩, ?_, h5, fun a h => ?_⟩
  · rcases List.mem_append.1 h with h | h
    · exact h1 a h
    · exact (ha a h).2.2.1
  · obtain ⟨id, a, e1, e2, e3⟩ := h2 c p hp
    exact ⟨id, a, e1, by
      show (m.allocs ++ as)[id]? = _
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e2).1]; exact e2, e3⟩
  · have hi : (m.allocs ++ as)[id]? = some a := hi
    by_cases hl : id < m.allocs.length
    · rw [List.getElem?_append_left hl] at hi; exact h3 id a g hi hk
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hl)] at hi
      rw [(ha a (List.mem_of_getElem? hi)).2.1] at hk; cases hk
  · intro a h
    rcases List.mem_append.1 h with h | h
    · exact h4 a h
    · exact (ha a h).2.2.2.2
  · rcases List.mem_append.1 h with h | h
    · exact h6 a h
    · exact Nat.le_trans (ha a h).2.2.2.1 h5

/-- **The call for an operation**: where the semantics gives the operation
a value and a memory, with the storage of the program (`callStore`), the
core call on arguments that represent the operands returns that value and
that memory. -/
theorem QR.fpCallR (hc : ctx.dm = dm) {ces : List Expr} {ps ts : List CType} {r T : CType} {name : String}
    {R : Mem → Except Err (List SV × Mem × BFoot)} {o : List SV → FOp} {args : List SV → List Int}
    (hR : QArgs dm ctx env ces ps R)
    (ho : ∀ m vs m1 f, R m = .ok (vs, m1, f) → FitsAll dm ps vs → (o vs).callOf dm = some (name, T, ts, args vs) ∧
      List.zipWith fArg ts (args vs) = List.zipWith toVal ps vs)
    (hr : ∀ vs v, FitsAll dm ps vs → (o vs).val dm = some v → Fits dm r v.sv ∧ v.ret T = toVal r v.sv) :
    QR dm ctx env (.call (.function T ts false) (.funcAddr (Elab.Fp.pre ++ name)) ces) r
      (fun m => do
        let (vs, m1, f) ← R m
        let (w, m2) ← runOp dm (callStore ctx) (o vs) m1
        pure (w, m2, f)) := by
  subst hc
  intro m hm w m' fp h
  obtain ⟨⟨vs, m1, f⟩, e1, h⟩ := qbind_ok.1 h
  obtain ⟨⟨w', m2⟩, e2, h⟩ := qbind_ok.1 h
  cases h
  obtain ⟨fvs, hm1, N1, hN1⟩ := hR m hm vs m1 _ e1
  obtain ⟨v, e3, rfl⟩ := runOp_ok.1 e2
  obtain ⟨hv, hst⟩ := callStore_run e3
  obtain ⟨hco, hargs⟩ := ho _ vs _ _ e1 fvs
  obtain ⟨hf, hret⟩ := hr vs v fvs hv
  rw [hco] at hst
  obtain ⟨as, ⟨p, N2, hp, hN2, ha⟩, rfl⟩ := hst
  refine ⟨hf, hm1.leavesDead rfl ha, max N1 N2 + 2, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  rw [evalRv]
  have h2 := hN2 (g + 1) (by omega)
  rw [hargs, hret] at h2
  simp only [evalRv, funcVal, hp, act, bind, StateT.bind, Except.bind, pure, StateT.pure,
    Except.pure, hN1 (g + 1) (by omega), h2]

/-- `QR.fpCallR`, where what the operands are is enough. -/
theorem QR.fpCall (hc : ctx.dm = dm) {ces : List Expr} {ps ts : List CType} {r T : CType} {name : String}
    {R : Mem → Except Err (List SV × Mem × BFoot)} {o : List SV → FOp} {args : List SV → List Int}
    (hR : QArgs dm ctx env ces ps R)
    (ho : ∀ vs, FitsAll dm ps vs → (o vs).callOf dm = some (name, T, ts, args vs) ∧
      List.zipWith fArg ts (args vs) = List.zipWith toVal ps vs)
    (hr : ∀ vs v, FitsAll dm ps vs → (o vs).val dm = some v → Fits dm r v.sv ∧ v.ret T = toVal r v.sv) :
    QR dm ctx env (.call (.function T ts false) (.funcAddr (Elab.Fp.pre ++ name)) ces) r
      (fun m => do
        let (vs, m1, f) ← R m
        let (w, m2) ← runOp dm (callStore ctx) (o vs) m1
        pure (w, m2, f)) := .fpCallR hc hR (fun _ vs _ _ _ => ho vs) hr

theorem QArgs.one {ce : Expr} {t : CType} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce t r) :
    QArgs dm ctx env [ce] [t] fun m => (r m).map fun x => ([x.1], x.2.1, x.2.2) := by
  intro m hm vs m' fp hv
  obtain ⟨⟨v, m1, f⟩, e1, h1⟩ := map_okE hv
  cases h1
  obtain ⟨hf, hm', N, hN⟩ := h m hm _ _ _ e1
  refine ⟨⟨hf, trivial⟩, hm', N + 2, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  rw [evalArgs]
  simp only [bind, StateT.bind, Except.bind, hN (g + 1) (by omega), evalArgs, pure, StateT.pure, Except.pure,
    List.zipWith]

theorem QArgs.two {a b : Expr} {ta tb : CType} {ra rb : Mem → Except Err (SV × Mem × BFoot)}
    (ha : QR dm ctx env a ta ra) (hb : QR dm ctx env b tb rb) :
    QArgs dm ctx env [a, b] [ta, tb] (fun m => do
      let (v1, m1, f1) ← ra m
      let (v2, m2, f2) ← rb m1
      pure ([v1, v2], m2, f1.union f2)) := by
  intro m hm vs m' fp hv
  obtain ⟨⟨v1, m1, f1⟩, e1, h⟩ := qbind_ok.1 hv
  obtain ⟨⟨v2, m2, f2⟩, e2, h⟩ := qbind_ok.1 h
  cases h
  obtain ⟨h1, hm1, N1, hN1⟩ := ha m hm _ _ _ e1
  obtain ⟨h2, hm2, N2, hN2⟩ := hb m1 hm1 _ _ _ e2
  refine ⟨⟨h1, h2, trivial⟩, hm2, max N1 N2 + 3, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 3 := ⟨f - 3, by omega⟩
  rw [evalArgs]
  simp only [bind, StateT.bind, Except.bind, hN1 (g + 2) (by omega), evalArgs, hN2 (g + 1) (by omega), pure,
    StateT.pure, Except.pure, List.zipWith]

theorem fmtOf_width (k : FloatKind) : (fmtOf k).width = 8 * fltSize k := by cases k <;> rfl

theorem fmtOf_shape : ∀ k, Fp.Shape (fmtOf k)
  | .float => Fp.fits32.shape
  | .double => Fp.fits64.shape
  | .longDouble => Fp.shape128

/-- A constant or an operand of an operation is of its type (§6.2.6.1p4). -/
def CstV.ok (dm : DataModel) : CstV → Prop
  | .int k x => dm.inRange k x
  | .flt k b => b < 2 ^ (8 * fltSize k)

/-- A value of a constant. -/
def CstV.sv : CstV → SV
  | .int _ x => .int x
  | .flt k b => .flt k b

theorem Fits.cst {t : CType} {v u : SV} (ht : (∃ k, t = .int k) ∨ ∃ k, t = .float k) (h : Fits dm t u)
    (hn : u.num = .ok v) :
    (v.cst t).ty = t ∧ (v.cst t).ok dm ∧ (v.cst t).sv = v := by
  rcases ht with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨x, rfl, -, hx, -, -⟩ := h.num hn; exact ⟨rfl, hx, rfl⟩
  · obtain ⟨b, rfl, hb⟩ := h.flt; cases hn; exact ⟨rfl, hb, rfl⟩

theorem CstV.fits {c : CstV} (h : c.ok dm) : Fits dm c.ty c.sv := by
  cases c with
  | int k x => exact h
  | flt k b => exact ⟨rfl, h⟩

theorem CstV.cst_sv (c : CstV) : c.sv.cst c.ty = c := by cases c <;> rfl

/-- What the conversion of a value to another arithmetic type gives is a
value of that type (§6.3.1.4, §6.3.1.5). -/
theorem convOp_val (hs : PSane dm) {t : CType} {c : CstV} {o : FOp} {v : FVal} (ho : convOp t c = some o)
    (hv : o.val dm = some v) : ∃ c', v.cst t = some c' ∧ c'.ty = t ∧ c'.ok dm ∧ c'.sv = v.sv := by
  cases c with
  | int i x =>
    cases t <;> simp only [convOp, reduceCtorEq, Option.some.injEq] at ho
    subst ho
    cases hv
    rename_i k
    exact ⟨.flt k _, by simp [FVal.cst], rfl, by
      have := Fp.round_width (fmtOf_shape k) (decide (x < 0)) x.natAbs 0 false
      rwa [fmtOf_width] at this, rfl⟩
  | flt k b =>
    cases t <;> simp only [convOp, reduceCtorEq, Option.some.injEq] at ho
    · rename_i i
      subst ho
      by_cases hb : i = .bool
      · subst hb
        cases hv
        refine ⟨.int .bool _, rfl, rfl, ?_, rfl⟩
        simp only [CstV.ok]
        split <;> simp [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned, DataModel.width]
      · have hv' : (match Ieee.toInt (fmtOf k) b with
            | some x => if dm.inRange i x then some (.int x) else none
            | none => none) = some v := by
          cases i <;> first | exact absurd rfl hb | exact hv
        split at hv'
        · split at hv'
          · rename_i hr
            cases hv'
            exact ⟨.int i _, rfl, rfl, hr, rfl⟩
          · cases hv'
        · cases hv'
    · rename_i k'
      split at ho
      · cases ho
      · cases ho
        cases hv
        exact ⟨.flt k' _, by simp [FVal.cst], rfl, by
          have := Fp.convert_width (f := fmtOf k) (fmtOf_shape k') b
          rwa [fmtOf_width] at this, rfl⟩

/-- The arithmetic types of the fragment (§6.2.5p18). -/
def ArithTy (t : CType) : Prop := (∃ k, t = .int k) ∨ ∃ k, t = .float k ∧ fragFlt k = true

theorem ArithTy.lax {t : CType} (h : ArithTy t) : (∃ k, t = .int k) ∨ ∃ k, t = .float k := by
  rcases h with h | ⟨k, h, -⟩
  · exact .inl h
  · exact .inr ⟨k, h⟩

/-- The storage of an operation whose operand has the value `c`, if it is
known at translation. -/
noncomputable def cstSt (ctx : Ctx Stmt) (c : Option CstV) : FpStore :=
  if c.isSome then cstStore ctx.dm (callStore ctx) else callStore ctx

/-- The value `c` of an operand that is known at translation is the one
that `r` gives (§6.6p2), and no `long double`. -/
def CstOf (dm : DataModel) (t : CType) (r : Mem → Except Err (SV × Mem × BFoot)) (c : Option CstV) : Prop :=
  ∀ c0, c = some c0 → c0.ty = t ∧ c0.ok dm ∧ (∀ m x, r m = .ok x → x.1 = c0.sv ∧ x.2.1 = m) ∧
    t ≠ .float .longDouble

/-- What a constant evaluates to: its value; one of type `long double` is
an operation (`FOp.ldc`). -/
def cstRun (dm : DataModel) (st : FpStore) (c : CstV) (m : Mem) : Except Err (SV × Mem × BFoot) :=
  match c with
  | .flt .longDouble b => do
    let (w, m1) ← runOp dm st (.ldc b) m
    pure (w, m1, {})
  | c => .ok (c.sv, m, {})

theorem cstRun_nld {st : FpStore} {c : CstV} (h : c.ty ≠ .float .longDouble) (m : Mem) :
    cstRun dm st c m = .ok (c.sv, m, {}) := by
  cases c with
  | int => rfl
  | flt k => cases k <;> first | rfl | exact absurd rfl h

theorem CstOf.num {t : CType} {r : Mem → Except Err (SV × Mem × BFoot)} {c : Option CstV} (h : CstOf dm t r c) :
    CstOf dm t (qnum r) c := by
  refine fun c0 hc => ?_
  obtain ⟨h1, h2, h3, h4⟩ := h c0 hc
  refine ⟨h1, h2, fun m x hx => ?_, h4⟩
  obtain ⟨w, m', f⟩ := x
  obtain ⟨v, hv, hn⟩ := qnum_ok hx
  obtain ⟨g1, g2⟩ := h3 m _ hv
  simp only at g1 g2
  subst g1
  refine ⟨?_, g2⟩
  cases c0 <;> cases hn <;> rfl

theorem fpConv_ok {st : FpStore} {t vt : CType} {r : Mem → Except Err (SV × Mem × BFoot)} {m m' : Mem}
    {w : SV} {fp : BFoot} (h : fpConv dm st t vt r m = .ok (w, m', fp)) :
    ∃ v m1, r m = .ok (v, m1, fp) ∧
      ((convOp t (v.cst vt) = none ∧ w = v ∧ m' = m1) ∨
        ∃ o x, convOp t (v.cst vt) = some o ∧ fpRun dm st o m1 = .ok (x, m') ∧ w = x.sv) := by
  obtain ⟨⟨v, m1, f⟩, e1, h⟩ := qbind_ok.1 h
  dsimp only at h
  split at h
  · rename_i o ho
    obtain ⟨⟨w', m2⟩, e2, h⟩ := qbind_ok.1 h
    cases h
    obtain ⟨x, e3, rfl⟩ := runOp_ok.1 e2
    exact ⟨v, m1, e1, .inr ⟨o, x, ho, e3, rfl⟩⟩
  · rename_i ho
    cases h
    exact ⟨_, _, e1, .inl ⟨ho, rfl, rfl⟩⟩

/-- A constant of type `long double` (`ldConst`): the call that makes it
from the halves of its encoding. -/
theorem QR.ldConst (hs : PSane dm) (hc : ctx.dm = dm) {b : Nat} (hb : b < 2 ^ 128) :
    QR dm ctx env (ldConst b) (.float .longDouble) (cstRun dm (callStore ctx) (.flt .longDouble b)) := by
  have hw : dm.width .ullong = 64 := by simp [DataModel.width, DataModel.sizeOf, hs.i64, DataModel.charBit]
  have hu : ∀ {n : Nat}, n < 2 ^ 64 → dm.inRange .ullong (n : Int) := by
    intro n hn
    simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, hw, show dm.isSigned .ullong = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    omega
  have h1 := QR.const (env := env) (ctx := ctx) (dm := dm) hc (k := .ullong) (x := ((b % 2 ^ 64 : Nat) : Int)) (hu (Nat.mod_lt _ (by decide)))
  have h2 := QR.const (env := env) (ctx := ctx) (dm := dm) hc (k := .ullong) (x := ((b / 2 ^ 64 : Nat) : Int)) (hu (by omega))
  refine (QR.fpCall (r := .float .longDouble) (T := fTy .longDouble) (name := "mk128") (ts := [.int .ullong, .int .ullong])
    (o := fun vs => .ldc ((vs.headD (.int 0)).toInt.toNat + 2 ^ 64 * ((vs.drop 1).headD (.int 0)).toInt.toNat))
    (args := fun vs => [(vs.headD (.int 0)).toInt, ((vs.drop 1).headD (.int 0)).toInt])
    hc (QArgs.two h1 h2) (fun vs hf => ?_) (fun vs x hf hx => ?_)).mono fun m _ w m' fp hw => ⟨fp, ?_⟩
  · match vs, hf with
    | [v1, v2], hf =>
      obtain ⟨x, rfl, hx⟩ := hf.1.int rfl
      obtain ⟨y, rfl, hy⟩ := hf.2.1.int rfl
      simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, hw, show dm.isSigned .ullong = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hx hy
      refine ⟨?_, rfl⟩
      simp only [FOp.callOf, List.headD, List.drop, SV.toInt, Option.some.injEq, Prod.mk.injEq, true_and,
        List.cons.injEq, and_true]
      omega
  · match vs, hf with
    | [v, w], hf =>
      obtain ⟨x', rfl, hx'⟩ := hf.1.int rfl
      obtain ⟨y, rfl, hy⟩ := hf.2.1.int rfl
      simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, hw, show dm.isSigned .ullong = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hx' hy
      cases hx
      refine ⟨⟨rfl, ?_⟩, rfl⟩
      simp only [List.headD, List.drop, SV.toInt, fltSize]
      omega
  · simp only [cstRun] at hw
    obtain ⟨⟨w', m1⟩, e1, hw⟩ := qbind_ok.1 hw
    cases hw
    refine qbind_ok.2 ⟨([.int ((b % 2 ^ 64 : Nat) : Int), .int ((b / 2 ^ 64 : Nat) : Int)], m, {}), rfl,
      qbind_ok.2 ⟨(_, _), ?_, rfl⟩⟩
    have : (b % 2 ^ 64) + 2 ^ 64 * (b / 2 ^ 64) = b := Nat.mod_add_div ..
    simpa only [List.headD, List.drop, SV.toInt, Int.toNat_natCast, this] using e1

/-- A constant of the elaborator is the value (`cstE`). -/
theorem QR.cstE (hs : PSane dm) (hc : ctx.dm = dm) {c : CstV} {s s' : Elab.St} {e : Expr}
    (hok : c.ok dm) (h : cstE c s = .ok (e, s')) :
    s' = s ∧ QR dm ctx env e c.ty (cstRun dm (callStore ctx) c) := by
  cases c with
  | int k x => cases h; exact ⟨rfl, QR.const hc hok⟩
  | flt k b =>
    cases k with
    | float => cases h; exact ⟨rfl, QR.fltConst hs hc rfl hok⟩
    | double => cases h; exact ⟨rfl, QR.fltConst hs hc rfl hok⟩
    | longDouble => cases h; exact ⟨rfl, QR.ldConst hs hc hok⟩

theorem cstE_state {c : CstV} {s s' : Elab.St} {e : Expr} (h : cstE c s = .ok (e, s')) : s' = s := by
  cases c with
  | int => cases h; rfl
  | flt k b => cases k <;> (cases h; rfl)

/-- An operation computed at translation is the constant of its value. -/
theorem cstStore_run {st : FpStore} {o : FOp} {m m' : Mem} {x : FVal} {t : CType} {c : CstV}
    (hc : x.cst t = some c) (h : fpRun dm (cstStore dm st) o m = .ok (x, m')) :
    cstRun dm st c m = .ok (c.sv, m', {}) := by
  have hv := fpRun_val h
  simp only [fpRun, hv, cstStore] at h
  cases x with
  | int z =>
    cases t <;> simp only [FVal.cst, reduceCtorEq, Option.some.injEq] at hc
    subst hc
    cases h
    rw [leave_nil]; rfl
  | flt k b =>
    simp only [FVal.cst] at hc
    split at hc <;> cases hc
    cases k with
    | longDouble =>
      simp only at h
      refine qbind_ok.2 ⟨(.flt .longDouble b, m'), runOp_ok.2 ⟨.flt .longDouble b, ?_, rfl⟩, rfl⟩
      simpa only [fpRun, FOp.val] using h
    | _ => cases h; rw [leave_nil]; rfl

/-- One whose value is no `long double` leaves the memory as it is. -/
theorem cstStore_nld {st : FpStore} {o : FOp} {x : FVal} (h : o.val dm = some x) (hx : ∀ b, x ≠ .flt .longDouble b)
    (m : Mem) : fpRun dm (cstStore dm st) o m = .ok (x, m) := by
  simp only [fpRun, h, cstStore]
  cases x with
  | int => simp only [leave_nil]
  | flt k b => cases k <;> first | exact absurd rfl (hx b) | simp only [leave_nil]

theorem cstStore_eq {st : FpStore} {o : FOp} {m m' : Mem} {x : FVal} (h : fpRun dm (cstStore dm st) o m = .ok (x, m'))
    (hx : ∀ b, x ≠ .flt .longDouble b) : o.val dm = some x ∧ m' = m := by
  have hv := fpRun_val h
  rw [cstStore_nld hv hx] at h
  cases h
  exact ⟨hv, rfl⟩

/-- The integer types whose values go through `long long`, and the others
(§6.3.1.3p1). -/
theorem range_via (hs : PSane dm) {i : IntKind} {x : Int} (h : dm.inRange i x) :
    (viaSigned dm i = true → dm.inRange .llong x) ∧
    (viaSigned dm i = false → dm.inRange .ullong x) ∧
    (dm.isSigned i = false → dm.inRange .ullong x) ∧ (dm.isSigned i = true → dm.inRange .llong x) := by
  have hw := hs.wide i
  have hw0 := hs.sane.width i
  have e1 : dm.width .llong = 64 := by simp [DataModel.width, DataModel.sizeOf, hs.i64, DataModel.charBit]
  have e2 : dm.width .ullong = 64 := by simp [DataModel.width, DataModel.sizeOf, hs.i64, DataModel.charBit]
  have p1 : (2 : Int) ^ (dm.width i - 1) ≤ 2 ^ 63 := by exact_mod_cast Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
  have p2 : (2 : Int) ^ dm.width i ≤ 2 ^ 64 := by exact_mod_cast Nat.pow_le_pow_right (n := 2) (by decide) hw
  have p3 : dm.width i < 64 → (2 : Int) ^ dm.width i ≤ 2 ^ 63 := fun h => by exact_mod_cast Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
  have s1 : dm.isSigned .llong = true := rfl
  have s2 : dm.isSigned .ullong = false := rfl
  simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, s1, s2, e1, e2, ↓reduceIte,
    Bool.false_eq_true, viaSigned, Bool.or_eq_true, decide_eq_true_eq, Bool.or_eq_false_iff,
    decide_eq_false_iff_not] at h ⊢
  cases hsg : dm.isSigned i <;> simp only [hsg, ↓reduceIte, Bool.false_eq_true] at h ⊢
  · refine ⟨fun h1 => ?_, fun _ => ?_, fun _ => ?_, by simp⟩
    · have := p3 (by simpa using h1); omega
    · omega
    · omega
  · refine ⟨fun _ => ?_, by simp, by simp, fun _ => ?_⟩ <;> omega

theorem inRange_convert (hs : PSane dm) {k : IntKind} {x : Int} (h : dm.inRange k x) : dm.convert k x = x :=
  dm.convert_of_inRange k x (hs.sane.width k) h

theorem coreTy_f {k : FloatKind} (h : fragFlt k = true) : Elab.Fp.coreTy (.float k) = fTy k := by
  cases k <;> first | rfl | cases h

/-- The call for an operation on one operand (`QR.fpCall`). -/
theorem QR.fpCall1 (hc : ctx.dm = dm) {a : Expr} {p tc res T : CType} {name : String}
    {r : Mem → Except Err (SV × Mem × BFoot)} {o : SV → FOp} {arg : SV → Int}
    (h : QR dm ctx env a p r)
    (ho : ∀ v, Fits dm p v → (o v).callOf dm = some (name, T, [tc], [arg v]) ∧ fArg tc (arg v) = toVal p v)
    (hr : ∀ v x, Fits dm p v → (o v).val dm = some x → Fits dm res x.sv ∧ x.ret T = toVal res x.sv) :
    QR dm ctx env (.call (.function T [tc] false) (.funcAddr (Elab.Fp.pre ++ name)) [a]) res
      (fun m => do
        let (v, m1, f) ← r m
        let (w, m2) ← runOp dm (callStore ctx) (o v) m1
        pure (w, m2, f)) := by
  refine (QR.fpCall (o := fun vs => o (vs.headD (.int 0))) (args := fun vs => [arg (vs.headD (.int 0))])
    hc (QArgs.one h) (fun vs hf => ?_) (fun vs x hf hx => ?_)).mono fun m _ w m' fp hw => ⟨fp, ?_⟩
  · match vs, hf with
    | [v], hf => obtain ⟨h1, h2⟩ := ho v hf.1; exact ⟨h1, by simp [List.headD, h2]⟩
  · match vs, hf with
    | [v], hf => exact hr v x hf.1 hx
  · obtain ⟨⟨v, m1, f⟩, e1, hw⟩ := qbind_ok.1 hw
    exact qbind_ok.2 ⟨([v], m1, f), by simp [e1, Except.map], hw⟩

/-- The value of an integer operand, in the type of the call. -/
theorem QR.intArg (hs : PSane dm) (hc : ctx.dm = dm) {v : EV} {i k : IntKind}
    {r : Mem → Except Err (SV × Mem × BFoot)} (hv : v.t = .int i) (ev : QR dm ctx env v.e (.int i) r)
    (hk : ∀ x, dm.inRange i x → dm.inRange k x)
    (hkc : k.isChar = false := by nchar) : QR dm ctx env (Elab.toKind k v) (.int k) (qnum r) := by
  refine (QR.toKind (k := k) hs.sane hc hv ev hkc).mono fun m hm w m' fp hw => ⟨fp, ?_⟩
  obtain ⟨u, hu, hn⟩ := qnum_ok hw
  obtain ⟨x, rfl, -, hx, -⟩ := (ev m hm _ _ _ hu).1.num hn
  exact qmap_of hw (by simp [SV.toInt, inRange_convert hs (hk x hx)])

theorem QR.ofInt (hs : PSane dm) (hc : ctx.dm = dm) {v : EV} {i : IntKind} {k : FloatKind}
    {r : Mem → Except Err (SV × Mem × BFoot)} (hv : v.t = .int i) (ev : QR dm ctx env v.e (.int i) r) :
    (dm.isSigned i = true → QR dm ctx env (.call (.function (fTy k) [.int .llong] false)
      (.funcAddr (Elab.Fp.pre ++ ("i2" ++ fLetter k))) [Elab.toKind .llong v]) (.float k)
      (fpConv dm (callStore ctx) (.float k) (.int i) (qnum r))) ∧
    (dm.isSigned i = false → QR dm ctx env (.call (.function (fTy k) [.int .ullong] false)
      (.funcAddr (Elab.Fp.pre ++ ("u2" ++ fLetter k))) [Elab.toKind .ullong v]) (.float k)
      (fpConv dm (callStore ctx) (.float k) (.int i) (qnum r))) := by
  have hres : ∀ v x, (FOp.ofInt i k (SV.toInt v)).val dm = some x →
      Fits dm (.float k) x.sv ∧ x.ret (fTy k) = toVal (.float k) x.sv := by
    intro v x hx
    cases hx
    refine ⟨⟨rfl, ?_⟩, rfl⟩
    have := Fp.round_width (fmtOf_shape k) (decide (v.toInt < 0)) v.toInt.natAbs 0 false
    rwa [fmtOf_width] at this
  constructor <;> intro hsg
  · refine QR.fpCall1 (o := fun v => .ofInt i k v.toInt) (arg := fun v => v.toInt) hc
      (QR.intArg hs hc hv ev fun x hx => (range_via hs hx).2.2.2 hsg) (fun v hf => ?_) (fun v x _ => hres v x)
    obtain ⟨x, rfl, -⟩ := hf.int rfl
    exact ⟨by simp [FOp.callOf, hsg], rfl⟩
  · refine QR.fpCall1 (o := fun v => .ofInt i k v.toInt) (arg := fun v => v.toInt) hc
      (QR.intArg hs hc hv ev fun x hx => (range_via hs hx).2.2.1 hsg) (fun v hf => ?_) (fun v x _ => hres v x)
    obtain ⟨x, rfl, -⟩ := hf.int rfl
    exact ⟨by simp [FOp.callOf, hsg], rfl⟩

theorem toVal_flt {k : FloatKind} {v : SV} (h : Fits dm (.float k) v) :
    fArg (fTy k) (v.toBits : Int) = toVal (.float k) v := by
  obtain ⟨b, rfl, -⟩ := h.flt
  cases k <;> rfl

theorem QR.fltFlt (hc : ctx.dm = dm) {a : Expr} {k k' : FloatKind} (hne : k ≠ k')
    {r : Mem → Except Err (SV × Mem × BFoot)} (ev : QR dm ctx env a (.float k) r) :
    QR dm ctx env (.call (.function (fTy k') [fTy k] false)
      (.funcAddr (Elab.Fp.pre ++ (fLetter k ++ "2" ++ fLetter k'))) [a]) (.float k')
      (fpConv dm (callStore ctx) (.float k') (.float k) r) := by
  refine (QR.fpCall1 (o := fun v => .conv k k' v.toBits) (arg := fun v => v.toBits) hc ev
    (fun v hf => ⟨by simp [FOp.callOf, hne], toVal_flt hf⟩) (fun v x _ hx => ?_)).mono
      fun m _ w m' fp hw => ⟨fp, by simpa [fpConv, convOp, SV.cst, hne] using hw⟩
  cases hx
  refine ⟨⟨rfl, ?_⟩, rfl⟩
  have := Fp.convert_width (f := fmtOf k) (fmtOf_shape k') v.toBits
  rwa [fmtOf_width] at this

/-- A truth value is an `int` (§6.5.8p6). -/
theorem fbit_range (hs : PSane dm) (b : Bool) : dm.inRange .int (if b then 1 else 0) := by
  have hw : dm.width .int = 32 := by simp [DataModel.width, DataModel.sizeOf, hs.i32, DataModel.charBit]
  simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, hw,
    show dm.isSigned .int = true from rfl, ↓reduceIte]
  cases b <;> simp

/-- The call that tests a value against zero, of type `int`. -/
theorem QR.nz (hs : PSane dm) (hc : ctx.dm = dm) {a : Expr} {k : FloatKind} {o : Nat → FOp}
    (ho : ∀ b, (o b).callOf dm = some ("nz" ++ fSize k, .int .int, [fTy k], [(b : Int)]) ∧
      (o b).val dm = some (fbit (Ieee.nonzero (fmtOf k) b)))
    {r : Mem → Except Err (SV × Mem × BFoot)} (ev : QR dm ctx env a (.float k) r) :
    QR dm ctx env (.call (.function (.int .int) [fTy k] false)
      (.funcAddr (Elab.Fp.pre ++ ("nz" ++ fSize k))) [a]) (.int .int)
      (fun m => do
        let (v, m1, f) ← r m
        let (w, m2) ← runOp dm (callStore ctx) (o v.toBits) m1
        pure (w, m2, f)) := by
  refine QR.fpCall1 (o := fun v => o v.toBits) (arg := fun v => v.toBits) hc ev
    (fun v hf => ⟨(ho _).1, toVal_flt hf⟩) (fun v x _ hx => ?_)
  rw [(ho _).2] at hx
  cases hx
  exact ⟨fbit_range hs _, rfl⟩

/-- Integer constants as arguments. -/
theorem evalArgs_consts (hc : ctx.dm = dm) {m : Mem} : ∀ (ls : List (IntKind × Int)), (∀ l ∈ ls, dm.inRange l.1 l.2) →
    ∀ f, ls.length + 1 ≤ f → evalArgs ctx env f (ls.map fun l => .intConst l.1 l.2) m =
      .ok (ls.map fun l => .int l.1 l.2, m)
  | _, _, 0, hf => by omega
  | [], _, f + 1, _ => by rw [List.map_nil, evalArgs]; rfl
  | l :: ls, h, f + 1, hf => by
    have ih := evalArgs_consts hc ls (fun x hx => h x (List.mem_cons_of_mem _ hx)) (m := m) f
      (by simp only [List.length_cons] at hf; omega)
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [List.length_cons] at hf; omega⟩
    have hv : evalRv ctx env (g + 1) (.intConst l.1 l.2) m = .ok (.int l.1 l.2, m) := by
      rw [evalRv]
      simp [act, Interp.constVal, hc, h l List.mem_cons_self, pure, StateT.pure, Except.pure]
    rw [List.map_cons, evalArgs]
    simp only [bind, StateT.bind, Except.bind, hv, ih, pure, StateT.pure, Except.pure, List.map_cons]

theorem fitsAll_consts : ∀ (ls : List (IntKind × Int)), (∀ l ∈ ls, dm.inRange l.1 l.2) →
    FitsAll dm (ls.map fun l => .int l.1) (ls.map fun l => .int l.2)
  | [], _ => trivial
  | l :: ls, h => ⟨h l List.mem_cons_self, fitsAll_consts ls fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem zip_consts (f : CType → SV → Value) (hf : ∀ k x, f (.int k) (.int x) = .int k x) :
    ∀ (ls : List (IntKind × Int)), List.zipWith f (ls.map fun l => .int l.1) (ls.map fun l => .int l.2) =
      ls.map fun l => .int l.1 l.2
  | [] => rfl
  | l :: ls => by simp only [List.map_cons, List.zipWith_cons_cons, hf, zip_consts f hf ls]

theorem zip_fArg : ∀ (ls : List (IntKind × Int)), List.zipWith fArg (ls.map fun l => .int l.1) (ls.map fun l => l.2) =
      ls.map fun l => .int l.1 l.2
  | [] => rfl
  | l :: ls => by simp only [List.map_cons, List.zipWith_cons_cons, zip_fArg ls, fArg]

/-- The arguments of a conversion with the limits of the integer type, the constants
`ls`. -/
theorem QArgs.lim (hc : ctx.dm = dm) {ce : Expr} {t : CType} {ls : List (IntKind × Int)}
    {r : Mem → Except Err (SV × Mem × BFoot)} (h : QR dm ctx env ce t r) (hl : ∀ l ∈ ls, dm.inRange l.1 l.2) :
    QArgs dm ctx env (ce :: ls.map fun l => .intConst l.1 l.2) (t :: ls.map fun l => .int l.1)
      fun m => (r m).map fun x => (x.1 :: ls.map fun l => .int l.2, x.2.1, x.2.2) := by
  intro m hm vs m' fp hv
  obtain ⟨⟨v, m1, f⟩, e1, h3⟩ := map_okE hv
  cases h3
  obtain ⟨hf, hm', N, hN⟩ := h m hm _ _ _ e1
  refine ⟨⟨hf, fitsAll_consts ls hl⟩, hm', N + ls.length + 2, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalArgs]
  simp only [bind, StateT.bind, Except.bind, hN g (by omega), evalArgs_consts hc ls hl g (by omega),
    pure, StateT.pure, Except.pure, List.zipWith_cons_cons, zip_consts toVal (fun _ _ => rfl) ls]

/-- The call for a conversion with the limits `ls` of the integer type
(`FOp.callOf`, `limArgs`, `limArgsQ`). -/
theorem QR.fpCallLim (hc : ctx.dm = dm) {a : Expr} {p tc res T : CType} {name : String} {ls : List (IntKind × Int)}
    {r : Mem → Except Err (SV × Mem × BFoot)} {o : SV → FOp} {arg : SV → Int}
    (h : QR dm ctx env a p r) (hl : ∀ l ∈ ls, dm.inRange l.1 l.2)
    (ho : ∀ v, Fits dm p v → (o v).callOf dm = some (name, T, tc :: ls.map (fun l => .int l.1), arg v :: ls.map (·.2)) ∧
      fArg tc (arg v) = toVal p v)
    (hr : ∀ v x, Fits dm p v → (o v).val dm = some x → Fits dm res x.sv ∧ x.ret T = toVal res x.sv) :
    QR dm ctx env (.call (.function T (tc :: ls.map fun l => .int l.1) false) (.funcAddr (Elab.Fp.pre ++ name))
      (a :: ls.map fun l => .intConst l.1 l.2)) res
      (fun m => do
        let (v, m1, f) ← r m
        let (w, m2) ← runOp dm (callStore ctx) (o v) m1
        pure (w, m2, f)) := by
  refine (QR.fpCallR (o := fun vs => o (vs.headD (.int 0))) (args := fun vs => arg (vs.headD (.int 0)) :: ls.map (·.2))
    hc (QArgs.lim hc h hl) (fun m vs m1 f e hf => ?_) (fun vs x hf hx => ?_)).mono fun m _ w m' fp hw => ⟨fp, ?_⟩
  · obtain ⟨⟨v, m2, f2⟩, -, e2⟩ := map_okE e
    cases e2
    obtain ⟨h3, h4⟩ := ho v hf.1
    refine ⟨h3, ?_⟩
    simp only [List.headD, List.zipWith_cons_cons, h4, zip_fArg, zip_consts toVal (fun _ _ => rfl)]
  · match vs, hf with
    | v :: _, hf => exact hr v x hf.1 hx
  · obtain ⟨⟨v, m1, f⟩, e1, hw⟩ := qbind_ok.1 hw
    exact qbind_ok.2 ⟨(v :: ls.map fun l => .int l.2, m1, f), by simp [e1, Except.map], hw⟩

theorem toInt_val {k : FloatKind} {i : IntKind} {b : Nat} {x : FVal} (hb : i ≠ .bool)
    (hx : (FOp.toInt k i b).val dm = some x) : ∃ y, x = .int y ∧ dm.inRange i y := by
  have hx' : (match Ieee.toInt (fmtOf k) b with
      | some x => if dm.inRange i x then some (.int x) else none
      | none => none) = some x := by
    cases i <;> first | exact absurd rfl hb | exact hx
  split at hx'
  · split at hx'
    · rename_i hr; cases hx'; exact ⟨_, rfl, hr⟩
    · cases hx'
  · cases hx'

theorem fpConv_toInt {st : FpStore} {k : FloatKind} {i : IntKind} {r : Mem → Except Err (SV × Mem × BFoot)}
    {m : Mem} {w : SV} {m' : Mem} {fp : BFoot} (hw : fpConv dm st (.int i) (.float k) r m = .ok (w, m', fp)) :
    (do
      let (v, m1, f) ← r m
      let (w, m2) ← runOp dm st (.toInt k i v.toBits) m1
      pure (w, m2, f) : Except Err (SV × Mem × BFoot)) = .ok (w, m', fp) := by
  simpa [fpConv, convOp, SV.cst] using hw

/-- The value of a call for the conversion of a floating value to the integer
type `i` in a type `T` that has the values of `i`, converted to `i`. -/
theorem QR.toIntVia (hs : PSane dm) (hc : ctx.dm = dm) {e : Expr} {k : FloatKind} {i T : IntKind} (hb : i ≠ .bool)
    {r : Mem → Except Err (SV × Mem × BFoot)}
    (h1 : QR dm ctx env e (.int T) (fun m => do
      let (v, m1, f) ← r m
      let (w, m2) ← runOp dm (callStore ctx) (.toInt k i v.toBits) m1
      pure (w, m2, f))) :
    QR dm ctx env (Elab.toKind i { e := e, t := .int T }) (.int i)
      (fpConv dm (callStore ctx) (.int i) (.float k) r) := by
  have hin : ∀ {m w m' fp}, fpConv dm (callStore ctx) (.int i) (.float k) r m = .ok (w, m', fp) →
      ∃ y, w = .int y ∧ dm.inRange i y := by
    intro m w m' fp hw
    obtain ⟨v, m1, -, ⟨h, -⟩ | ⟨o, x, ho, hr, rfl⟩⟩ := fpConv_ok hw
    · simp [convOp, SV.cst] at h
    · simp only [convOp, SV.cst, Option.some.injEq] at ho
      subst ho
      obtain ⟨y, rfl, hy⟩ := toInt_val hb (fpRun_val hr)
      exact ⟨y, rfl, hy⟩
  refine (QR.toKindC (k := i) (v := { e := e, t := .int T }) hs.sane hc rfl h1).mono
    fun m hm w m' fp hw => ⟨fp, qmap_of (qnumFor_int (hw := fpConv_toInt hw)
      (let ⟨y, h, _⟩ := hin hw; ⟨y, h⟩)) ?_⟩
  obtain ⟨y, rfl, hy⟩ := hin hw
  simp [SV.conv, SV.toInt, inRange_convert hs hy]

/-- A floating value converted to `_Bool` (§6.3.1.2). -/
theorem QR.fltBool (hs : PSane dm) (hc : ctx.dm = dm) {a : Expr} {k : FloatKind}
    {r : Mem → Except Err (SV × Mem × BFoot)} (ev : QR dm ctx env a (.float k) r) :
    QR dm ctx env (.cast tInt (.int .bool) (.call (.function (.int .int) [fTy k] false)
      (.funcAddr (Elab.Fp.pre ++ ("nz" ++ fSize k))) [a])) (.int .bool)
      (fpConv dm (callStore ctx) (.int .bool) (.float k) r) := by
  have h1 := QR.nz hs hc (o := fun b => .toInt k .bool b) (fun b => ⟨rfl, rfl⟩) ev
  have h2 := QR.toKindC (k := .bool) (v := { e := _, t := .int .int }) hs.sane hc rfl h1
  refine h2.mono fun m hm w m' fp hw => ⟨fp, ?_⟩
  have hw := fpConv_toInt hw
  refine qmap_of (qnumFor_int (hw := hw) (by
    obtain ⟨⟨v, m1, f⟩, e1, hw⟩ := qbind_ok.1 hw
    obtain ⟨⟨w', m2⟩, e2, hw⟩ := qbind_ok.1 hw
    cases hw
    obtain ⟨x, e3, rfl⟩ := runOp_ok.1 e2
    have hx := fpRun_val e3
    simp only [FOp.val, Option.some.injEq] at hx
    subst hx
    exact ⟨_, rfl⟩)) ?_
  obtain ⟨⟨v, m1, f⟩, e1, hw⟩ := qbind_ok.1 hw
  obtain ⟨⟨w', m2⟩, e2, hw⟩ := qbind_ok.1 hw
  cases hw
  obtain ⟨x, e3, rfl⟩ := runOp_ok.1 e2
  have hx := fpRun_val e3
  simp only [FOp.val, Option.some.injEq] at hx
  subst hx
  simp only [fbit, FVal.sv, SV.conv, SV.toInt]
  split <;> simp [DataModel.convert]

/-- A `long double` converted to an integer type (§6.3.1.4p1): the function takes the
limits of the type in words (`limArgsQ`). -/
theorem QR.ldInt (hs : PSane dm) (hc : ctx.dm = dm) {a : Expr} {i : IntKind} (hb : i ≠ .bool)
    {r : Mem → Except Err (SV × Mem × BFoot)} (ev : QR dm ctx env a (.float .longDouble) r) :
    let ps := Elab.Fp.limPos (fmtOf .longDouble) (dm.isSigned i) (dm.width i)
    let ng := Elab.Fp.limNeg (fmtOf .longDouble) (dm.isSigned i) (dm.width i)
    let args : List Expr := [a, .intConst .ullong (ps / 2 ^ 64 : Nat), .intConst .ullong (ng / 2 ^ 64 : Nat),
      .intConst .ullong (ng % 2 ^ 64 : Nat)]
    let ts : List CType := [fTy .longDouble, .int .ullong, .int .ullong, .int .ullong]
    (viaSigned dm i = true → QR dm ctx env (Elab.toKind i
      { e := .call (.function (.int .llong) ts false) (.funcAddr (Elab.Fp.pre ++ "q2ic")) args,
        t := .int .llong }) (.int i)
      (fpConv dm (callStore ctx) (.int i) (.float .longDouble) r)) ∧
    (viaSigned dm i = false → QR dm ctx env (Elab.toKind i
      { e := .call (.function (.int .ullong) ts false) (.funcAddr (Elab.Fp.pre ++ "q2uc")) args,
        t := .int .ullong }) (.int i)
      (fpConv dm (callStore ctx) (.int i) (.float .longDouble) r)) := by
  intro ps ng args ts
  have hlt : ps < 2 ^ 128 ∧ ng < 2 ^ 128 := by
    have := hs.wide i
    have h2 : 64 ≤ (fmtOf .longDouble).bias := by decide
    exact Fp.lim_lt (fmtOf_shape .longDouble) (dm.isSigned i) (hs.sane.width i) (by omega)
  have hw : dm.width .ullong = 64 := by simp [DataModel.width, DataModel.sizeOf, hs.i64, DataModel.charBit]
  have hin : ∀ n : Nat, n < 2 ^ 64 → dm.inRange .ullong n := by
    intro n hn
    simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, hw,
      show dm.isSigned .ullong = false from rfl, Bool.false_eq_true, ↓reduceIte]
    omega
  have hl : ∀ l ∈ [(IntKind.ullong, ((ps / 2 ^ 64 : Nat) : Int)), (.ullong, ((ng / 2 ^ 64 : Nat) : Int)),
      (.ullong, ((ng % 2 ^ 64 : Nat) : Int))], dm.inRange l.1 l.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hin _ (by omega), hin _ (by omega), hin _ (by omega)⟩
  refine ⟨fun hvi => QR.toIntVia hs hc hb ?_, fun hvi => QR.toIntVia hs hc hb ?_⟩
  · exact QR.fpCallLim (res := .int .llong) (o := fun v => .toInt .longDouble i v.toBits) (arg := fun v => v.toBits)
      hc ev hl (T := .int .llong) (tc := fTy .longDouble) (name := "q2ic")
      (fun v hf => ⟨by
        cases i <;> first | exact absurd rfl hb | (simp only [FOp.callOf, hvi, ↓reduceIte]; rfl),
        toVal_flt hf⟩) (fun v x _ hx => by
          obtain ⟨y, rfl, hy⟩ := toInt_val hb hx
          exact ⟨(range_via hs hy).1 hvi, rfl⟩)
  · exact QR.fpCallLim (res := .int .ullong) (o := fun v => .toInt .longDouble i v.toBits) (arg := fun v => v.toBits)
      hc ev hl (T := .int .ullong) (tc := fTy .longDouble) (name := "q2uc")
      (fun v hf => ⟨by
        cases i <;> first | exact absurd rfl hb | (simp only [FOp.callOf, hvi, Bool.false_eq_true, ↓reduceIte]; rfl),
        toVal_flt hf⟩) (fun v x _ hx => by
          obtain ⟨y, rfl, hy⟩ := toInt_val hb hx
          exact ⟨(range_via hs hy).2.1 hvi, rfl⟩)

/-- A `float` or a `double` converted to an integer type (§6.3.1.4p1): the
function takes the limits of the type (`limArgs`). -/
theorem QR.fltInt (hs : PSane dm) (hc : ctx.dm = dm) {a : Expr} {k : FloatKind} (hk : k ≠ .longDouble) {i : IntKind}
    (hb : i ≠ .bool) {r : Mem → Except Err (SV × Mem × BFoot)} (ev : QR dm ctx env a (.float k) r) :
    (viaSigned dm i = true → QR dm ctx env (Elab.toKind i
      { e := .call (.function (.int .llong) [fTy k, fTy k, fTy k] false) (.funcAddr (Elab.Fp.pre ++ (fLetter k ++ "2ic")))
          [a, .intConst (fKind k) (Elab.Fp.limPos (fmtOf k) (dm.isSigned i) (dm.width i)),
            .intConst (fKind k) (Elab.Fp.limNeg (fmtOf k) (dm.isSigned i) (dm.width i))],
        t := .int .llong }) (.int i)
      (fpConv dm (callStore ctx) (.int i) (.float k) r)) ∧
    (viaSigned dm i = false → QR dm ctx env (Elab.toKind i
      { e := .call (.function (.int .ullong) [fTy k, fTy k, fTy k] false) (.funcAddr (Elab.Fp.pre ++ (fLetter k ++ "2uc")))
          [a, .intConst (fKind k) (Elab.Fp.limPos (fmtOf k) (dm.isSigned i) (dm.width i)),
            .intConst (fKind k) (Elab.Fp.limNeg (fmtOf k) (dm.isSigned i) (dm.width i))],
        t := .int .ullong }) (.int i)
      (fpConv dm (callStore ctx) (.int i) (.float k) r)) := by
  have hfk : fTy k = .int (fKind k) := by cases k <;> first | rfl | exact absurd rfl hk
  have hcall : ∀ b, i ≠ .bool → (FOp.toInt k i b).callOf dm =
      if viaSigned dm i then some (fLetter k ++ "2ic", .int .llong, [fTy k, fTy k, fTy k], limArgs dm k i b)
      else some (fLetter k ++ "2uc", .int .ullong, [fTy k, fTy k, fTy k], limArgs dm k i b) := by
    intro b hb
    cases k <;> cases i <;> first | exact absurd rfl hb | exact absurd rfl hk | rfl
  have hl : dm.inRange (fKind k) (Elab.Fp.limPos (fmtOf k) (dm.isSigned i) (dm.width i) : Int) ∧
      dm.inRange (fKind k) (Elab.Fp.limNeg (fmtOf k) (dm.isSigned i) (dm.width i) : Int) := by
    have hb : dm.width i ≤ (fmtOf k).bias := by
      have := hs.wide i
      have : 64 ≤ (fmtOf k).bias := by cases k <;> decide
      omega
    obtain ⟨l1, l2⟩ := Fp.lim_lt (fmtOf_shape k) (dm.isSigned i) (hs.sane.width i) hb
    have e : dm.width (fKind k) = (fmtOf k).width ∧ dm.isSigned (fKind k) = false := by
      cases k <;> first | exact absurd rfl hk | exact ⟨by
        simp [DataModel.width, DataModel.sizeOf, fKind, hs.i32, hs.i64, DataModel.charBit]; rfl, rfl⟩
    have l1' : ((Elab.Fp.limPos (fmtOf k) (dm.isSigned i) (dm.width i) : Nat) : Int) < 2 ^ (fmtOf k).width := by
      exact_mod_cast l1
    have l2' : ((Elab.Fp.limNeg (fmtOf k) (dm.isSigned i) (dm.width i) : Nat) : Int) < 2 ^ (fmtOf k).width := by
      exact_mod_cast l2
    simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, e.1, e.2, Bool.false_eq_true, ↓reduceIte]
    omega
  let ls : List (IntKind × Int) := [(fKind k, (Elab.Fp.limPos (fmtOf k) (dm.isSigned i) (dm.width i) : Int)),
    (fKind k, (Elab.Fp.limNeg (fmtOf k) (dm.isSigned i) (dm.width i) : Int))]
  have hl' : ∀ l ∈ ls, dm.inRange l.1 l.2 := by
    simp only [ls, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact hl
  refine ⟨fun hvi => QR.toIntVia hs hc hb ?_, fun hvi => QR.toIntVia hs hc hb ?_⟩
  · have := QR.fpCallLim (ls := ls) (res := .int .llong) (o := fun v => .toInt k i v.toBits) (arg := fun v => v.toBits)
      hc ev hl' (T := .int .llong) (tc := fTy k) (name := fLetter k ++ "2ic")
      (fun v hf => ⟨by rw [hcall v.toBits hb]; simp only [hvi, ↓reduceIte, limArgs, hfk]; rfl, toVal_flt hf⟩) (fun v x _ hx => by
          obtain ⟨y, rfl, hy⟩ := toInt_val hb hx
          exact ⟨(range_via hs hy).1 hvi, rfl⟩)
    simp only [ls, List.map_cons, List.map_nil, ← hfk] at this
    exact this
  · have := QR.fpCallLim (ls := ls) (res := .int .ullong) (o := fun v => .toInt k i v.toBits) (arg := fun v => v.toBits)
      hc ev hl' (T := .int .ullong) (tc := fTy k) (name := fLetter k ++ "2uc")
      (fun v hf => ⟨by rw [hcall v.toBits hb]; simp only [hvi, Bool.false_eq_true, ↓reduceIte, limArgs, hfk]; rfl,
        toVal_flt hf⟩) (fun v x _ hx => by
          obtain ⟨y, rfl, hy⟩ := toInt_val hb hx
          exact ⟨(range_via hs hy).2.1 hvi, rfl⟩)
    simp only [ls, List.map_cons, List.map_nil, ← hfk] at this
    exact this

/-- **A conversion between arithmetic types, one of them a floating type**
(§6.3.1.2, §6.3.1.4, §6.3.1.5): the elaborator's expression evaluates as
`fpConv` says, with the storage of the program, or none if the value of
the operand is known at translation. -/
theorem QR.arithConv (hs : PSane dm) (hc : ctx.dm = dm) {t vt : CType} {v : EV} {c : Option CstV}
    {r : Mem → Except Err (SV × Mem × BFoot)} {s s' : Elab.St} {e : Expr} (hd : s.dm = dm)
    (hg : s.guard = false)
    (hv : v.t = vt) (hvt : ArithTy vt) (htt : ArithTy t) (hne : (∃ k, t = .float k) ∨ ∃ k, vt = .float k)
    (ev : QR dm ctx env v.e vt r) (hcst : CstOf dm vt r c) (h : arithConvC t v c s = .ok (e, s')) :
    PKeeps s s' ∧ QR dm ctx env e t (fpConv dm (cstSt ctx c) t vt (qnum r)) := by
  subst hv
  replace hcst := hcst.num
  unfold arithConvC at h
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
    Except.bind, hd] at h
  split at h
  · -- a value of the type
    rename_i he
    have he : t = v.t := by simpa using he
    cases h
    refine ⟨PKeeps.refl _, he ▸ ev.mono fun m hm w m' fp hw => ?_⟩
    obtain ⟨w0, m1, e1, ⟨-, rfl, rfl⟩ | ⟨o, x, ho, -, -⟩⟩ := fpConv_ok hw
    · obtain ⟨u, hu, hn⟩ := qnum_ok e1
      have := (ev m hm _ _ _ hu).1.num_eq (fun k hk => by
        rcases hne with ⟨k', h⟩ | ⟨k', h⟩
        · rw [← he, h] at hk; cases hk
        · rw [h] at hk; cases hk) hn
      subst this
      exact ⟨fp, hu⟩
    · exfalso
      rw [he] at ho
      rcases hvt with ⟨k, hk⟩ | ⟨k, hk, -⟩ <;> rw [hk] at ho <;> simp [convOp, SV.cst] at ho
  rename_i hty
  have hty : t ≠ v.t := by simpa using hty
  rcases hc' : c.bind (·.conv dm t) with _ | c' <;> simp only [hc'] at h
  rotate_left
  · -- a constant
    obtain ⟨c0, rfl, hc0⟩ := Option.bind_eq_some_iff.1 hc'
    obtain ⟨h1, h2, h3, -⟩ := hcst c0 rfl
    have hco : ∃ o, convOp t c0 = some o ∧ (o.val dm).bind (·.cst t) = some c' := by
      simp only [CstV.conv, h1, Ne.symm hty, ↓reduceIte] at hc0
      split at hc0
      · rename_i o ho; exact ⟨o, ho, hc0⟩
      · exfalso
        split at hc0
        · rename_i k k' x
          rcases hne with ⟨k, h⟩ | ⟨k, h⟩
          · cases h
          · rw [← h1] at h; cases h
        · cases hc0
    obtain ⟨o, ho, hoc⟩ := hco
    obtain ⟨x, hx, hxc⟩ := Option.bind_eq_some_iff.1 hoc
    obtain ⟨c2, k1, k2, k3, k4⟩ := convOp_val hs ho hx
    rw [hxc] at k1
    cases k1
    obtain ⟨rfl, hq⟩ := QR.cstE (env := env) hs hc k3 h
    refine ⟨PKeeps.refl _, ?_⟩
    rw [k2] at hq
    refine hq.mono fun m _ w m' fp hw => ?_
    obtain ⟨w0, m1, e1, hh⟩ := fpConv_ok hw
    obtain ⟨g1, g2⟩ := h3 m _ e1
    simp only at g1 g2
    subst g1 g2
    rw [← h1, CstV.cst_sv] at hh
    rcases hh with ⟨hn, -, -⟩ | ⟨o', x', ho', hr, rfl⟩
    · rw [ho] at hn; cases hn
    · rw [ho] at ho'
      cases ho'
      simp only [cstSt, Option.isSome_some, ↓reduceIte, hc] at hr
      have hv' := fpRun_val hr
      rw [hx] at hv'
      cases hv'
      exact ⟨{}, by rw [← k4]; exact cstStore_run hxc hr⟩
  -- a call
  have hcn := hc'
  have hst : ∀ m w m' fp, fpConv dm (cstSt ctx c) t v.t (qnum r) m = .ok (w, m', fp) →
      fpConv dm (callStore ctx) t v.t (qnum r) m = .ok (w, m', fp) := by
    intro m w m' fp hw
    cases hcc : c with
    | none => simpa [hcc, cstSt] using hw
    | some c0 =>
      exfalso
      -- the constant has no value in the type: the operation neither
      obtain ⟨h1, h2, h3, -⟩ := hcst c0 hcc
      obtain ⟨w0, m1, e1, hh⟩ := fpConv_ok hw
      obtain ⟨g1, g2⟩ := h3 m _ e1
      simp only at g1 g2
      subst g1 g2
      rw [← h1, CstV.cst_sv] at hh
      rcases hh with ⟨hn, -, -⟩ | ⟨o', x', ho', hr, rfl⟩
      · rcases htt with ⟨k, rfl⟩ | ⟨k, rfl, -⟩ <;> cases c0 <;> simp [convOp] at hn
        · rcases hne with ⟨k, h⟩ | ⟨k, h⟩
          · cases h
          · rw [← h1] at h; cases h
        · exact hty (by rw [← h1, hn]; rfl)
      · have hx := fpRun_val hr
        obtain ⟨c2, k1, -⟩ := convOp_val hs ho' hx
        simp only [hcc, Option.bind_some, CstV.conv, h1, Ne.symm hty, ↓reduceIte] at hcn
        simp [ho', hx, k1] at hcn
  have go : ∀ {e0}, QR dm ctx env e0 t (fpConv dm (callStore ctx) t v.t (qnum r)) →
      QR dm ctx env e0 t (fpConv dm (cstSt ctx c) t v.t (qnum r)) := fun h0 =>
    h0.mono fun m _ w m' fp hw => ⟨fp, hst m w m' fp hw⟩
  clear hst hcn hcst
  rcases htt with ⟨i, rfl⟩ | ⟨k, rfl, hk⟩ <;> rcases hvt with ⟨j, hj⟩ | ⟨k', hk', hkf⟩
  · rcases hne with ⟨k, h⟩ | ⟨k, h⟩
    · cases h
    · rw [hj] at h; cases h
  · -- a floating type to an integer type
    rw [hk'] at h ev go ⊢
    have hi : fpInfo k' = pure (fSize k', fLetter k', fTy k') := by cases k' <;> first | rfl | cases hkf
    simp only [hi, pure, StateT.pure, Except.pure] at h
    have q1 := QR.fltBool hs hc ev.numF
    split at h
    · rename_i hb
      have hb : i = .bool := by simpa using hb
      cases h
      refine ⟨PKeeps.refl _, go ?_⟩
      subst hb
      cases k' <;> first | exact q1 | cases hkf
    rename_i hb
    have hb : i ≠ .bool := by simpa using hb
    obtain ⟨_, _, h0, h⟩ := st_bind_ok.1 h
    cases h0
    split at h
    · -- a `long double`
      rename_i hld
      have hld : k' = .longDouble := by simpa using hld
      subst hld
      obtain ⟨q2, q3⟩ := QR.ldInt hs hc hb ev.numF
      split at h
      · rename_i hvi
        cases h
        exact ⟨PKeeps.refl _, go (q2 hvi)⟩
      · rename_i hvi
        cases h
        exact ⟨PKeeps.refl _, go (q3 (by simpa [viaSigned] using hvi))⟩
    · rename_i hld
      have hld : k' ≠ .longDouble := by simpa using hld
      obtain ⟨q2, q3⟩ := QR.fltInt hs hc hld hb ev.numF
      split at h
      · rename_i hvi
        cases h
        refine ⟨PKeeps.refl _, go ?_⟩
        have := q2 hvi
        cases k' <;> first | exact this | exact absurd rfl hld
      · rename_i hvi
        cases h
        refine ⟨PKeeps.refl _, go ?_⟩
        have := q3 (by simpa [viaSigned] using hvi)
        cases k' <;> first | exact this | exact absurd rfl hld
  · -- an integer type to a floating type
    rw [hj] at h ev go ⊢
    have hi : fpInfo k = pure (fSize k, fLetter k, fTy k) := by cases k <;> first | rfl | cases hk
    simp only [hi, pure, StateT.pure, Except.pure] at h
    obtain ⟨q1, q2⟩ := QR.ofInt (k := k) hs hc hj ev
    split at h
    · rename_i hsg
      cases h
      refine ⟨PKeeps.refl _, go ?_⟩
      have := q1 hsg
      cases k <;> first | exact this | cases hk
    · rename_i hsg
      cases h
      refine ⟨PKeeps.refl _, go ?_⟩
      have := q2 (by simpa using hsg)
      cases k <;> first | exact this | cases hk
  · -- a floating type to another
    rw [hk'] at h ev go hty ⊢
    have hi : fpInfo k = pure (fSize k, fLetter k, fTy k) := by cases k <;> first | rfl | cases hk
    have hi' : fpInfo k' = pure (fSize k', fLetter k', fTy k') := by cases k' <;> first | rfl | cases hkf
    simp only [hi, hi', pure, StateT.pure, Except.pure] at h
    cases h
    refine ⟨PKeeps.refl _, go ?_⟩
    have := QR.fltFlt (k := k') (k' := k) hc (fun e => hty (by rw [e])) ev.numF
    cases k <;> cases k' <;> first | exact this | cases hk | cases hkf

theorem fpConv_cst (hs : PSane dm) {t vt : CType} {c0 : CstV} {r : Mem → Except Err (SV × Mem × BFoot)}
    (hc : ctx.dm = dm) (hty : (∃ k, t = .float k) ∨ ∃ k, vt = .float k) (htt : ArithTy t)
    (hcst : CstOf dm vt r (some c0)) (hnt : t ≠ .float .longDouble) {m m' : Mem} {w : SV} {fp : BFoot}
    (hw : fpConv dm (cstSt ctx (some c0)) t vt r m = .ok (w, m', fp)) :
    ∃ c', c0.conv dm t = some c' ∧ c'.ty = t ∧ c'.ok dm ∧ w = c'.sv ∧ m' = m := by
  obtain ⟨h1, h2, h3, -⟩ := hcst c0 rfl
  obtain ⟨w0, m1, e1, hh⟩ := fpConv_ok hw
  obtain ⟨g1, g2⟩ := h3 m _ e1
  simp only at g1 g2
  subst g1 g2
  rw [← h1, CstV.cst_sv] at hh
  by_cases ht : c0.ty = t
  · refine ⟨c0, by simp [CstV.conv, ht], ht, h2, ?_⟩
    rcases hh with ⟨-, rfl, rfl⟩ | ⟨o, x, ho, -, -⟩
    · exact ⟨rfl, rfl⟩
    · exfalso
      cases c0 <;> simp only [CstV.ty] at ht <;> subst ht <;> simp [convOp] at ho
  rcases hh with ⟨hn, -, -⟩ | ⟨o, x, ho, hr, rfl⟩
  · exfalso
    rcases htt with ⟨k, rfl⟩ | ⟨k, rfl, -⟩ <;> cases c0 <;> simp [convOp] at hn
    · rcases hty with ⟨k, h⟩ | ⟨k, h⟩
      · cases h
      · rw [← h1] at h; cases h
    · exact ht (by rw [hn]; rfl)
  · simp only [cstSt, Option.isSome_some, ↓reduceIte, hc] at hr
    obtain ⟨c2, k1, k2, k3, k4⟩ := convOp_val hs ho (fpRun_val hr)
    obtain ⟨hx, rfl⟩ := cstStore_eq hr fun b hb => by
      subst hb
      simp only [FVal.cst] at k1
      split at k1
      · exact hnt (by assumption)
      · cases k1
    exact ⟨c2, by simp [CstV.conv, ht, ho, hx, k1], k2, k3, k4.symm, rfl⟩

/-- An arithmetic operator on two constants, one of a floating type. -/
theorem CstV.arith_flt {op : DataModel.ArithOp} {a b : CstV} {f : FArith} (hf : FArith.of op = some f)
    (h : (∃ k, a.ty = .float k) ∨ ∃ k, b.ty = .float k) :
    CstV.arith dm op a b = match a.conv dm (.float (fcomTy a.ty b.ty)), b.conv dm (.float (fcomTy a.ty b.ty)) with
      | some (.flt _ x), some (.flt _ y) =>
        some (.flt (fcomTy a.ty b.ty) (f.eval (fmtOf (fcomTy a.ty b.ty)) x y))
      | _, _ => none := by
  cases a <;> cases b
  · rcases h with ⟨k, h⟩ | ⟨k, h⟩ <;> cases h
  all_goals
    simp only [CstV.arith, hf, CstV.ty, fcomTy]
    generalize CstV.conv _ _ _ = X
    generalize CstV.conv _ _ _ = Y
    rcases X with _ | (_ | _) <;> rcases Y with _ | (_ | _) <;> rfl

/-- A comparison of two constants, one of a floating type. -/
theorem CstV.cmp_flt {op : DataModel.CmpOp} {a b : CstV}
    (h : (∃ k, a.ty = .float k) ∨ ∃ k, b.ty = .float k) :
    CstV.cmp dm op a b = match a.conv dm (.float (fcomTy a.ty b.ty)), b.conv dm (.float (fcomTy a.ty b.ty)) with
      | some (.flt _ x), some (.flt _ y) =>
        ((FOp.cmp op (fcomTy a.ty b.ty) x y).val dm).bind (·.cst (.int .int))
      | _, _ => none := by
  cases a <;> cases b
  · rcases h with ⟨k, h⟩ | ⟨k, h⟩ <;> cases h
  all_goals
    simp only [CstV.cmp, CstV.ty, fcomTy]
    generalize CstV.conv _ _ _ = X
    generalize CstV.conv _ _ _ = Y
    rcases X with _ | (_ | _) <;> rcases Y with _ | (_ | _) <;> rfl

/-- The value of a comparison of two constants of a floating type. -/
theorem cmp_cst {op : DataModel.CmpOp} {k : FloatKind} {x y : Nat} {c : CstV}
    (h : ((FOp.cmp op k x y).val dm).bind (·.cst (.int .int)) = some c) :
    c.ty = .int .int ∧ c.sv = (fbit (fcmp op (fmtOf k) x y)).sv := by
  simp only [FOp.val, fbit, Option.bind_some, FVal.cst, Option.some.injEq] at h
  subst h
  exact ⟨rfl, rfl⟩

theorem fcomTy_frag {a b : CType} (ha : ArithTy a) (hb : ArithTy b)
    (h : (∃ k, a = .float k) ∨ ∃ k, b = .float k) : fragFlt (fcomTy a b) = true := by
  rcases ha with ⟨i, rfl⟩ | ⟨i, rfl, ha⟩ <;> rcases hb with ⟨j, rfl⟩ | ⟨j, rfl, hb⟩
  · rcases h with ⟨k, h⟩ | ⟨k, h⟩ <;> cases h
  · exact hb
  · exact ha
  · cases i <;> cases j <;> first | rfl | (cases ha; done) | (cases hb; done)

/-- The common type of two types is `long double` only if one of them is. -/
theorem fcomTy_nld {a b : CType} (ha : a ≠ .float .longDouble) (hb : b ≠ .float .longDouble) :
    fcomTy a b ≠ .longDouble := by
  rcases a with _ | _ | (_ | _ | _) | _ | _ | _ | _ <;> rcases b with _ | _ | (_ | _ | _) | _ | _ | _ | _ <;>
    simp_all [fcomTy, fcommon]

theorem commonType_flt {a b : CType} (ha : ArithTy a) (hb : ArithTy b)
    (h : (∃ k, a = .float k) ∨ ∃ k, b = .float k) (s : Elab.St) :
    commonType a b s = .ok (.float (fcomTy a b), s) := by
  rcases ha with ⟨i, rfl⟩ | ⟨i, rfl, ha⟩ <;> rcases hb with ⟨j, rfl⟩ | ⟨j, rfl, hb⟩
  · rcases h with ⟨k, h⟩ | ⟨k, h⟩ <;> cases h
  · rfl
  · rfl
  · cases i <;> cases j <;> rfl

theorem fpInfo_frag {k : FloatKind} (h : fragFlt k = true) (s : Elab.St) :
    fpInfo k s = .ok ((fSize k, fLetter k, fTy k), s) := by
  cases k <;> first | rfl | cases h

theorem fpBin_ok {st s1 s2 : FpStore} {k : FloatKind} {op : Nat → Nat → FOp} {t1 t2 : CType}
    {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} {m m' : Mem} {w : SV} {fp : BFoot}
    (h : fpBin dm st s1 s2 k op t1 t2 r1 r2 m = .ok (w, m', fp)) :
    ∃ v1 m1 f1 v2 m2 f2 x, fpConv dm s1 (.float k) t1 r1 m = .ok (v1, m1, f1) ∧
      fpConv dm s2 (.float k) t2 r2 m1 = .ok (v2, m2, f2) ∧ f1.clash f2 = false ∧
      fpRun dm st (op v1.toBits v2.toBits) m2 = .ok (x, m') ∧ w = x.sv ∧ fp = f1.union f2 := by
  obtain ⟨⟨v1, m1, f1⟩, e1, h⟩ := qbind_ok.1 h
  obtain ⟨⟨v2, m2, f2⟩, e2, h⟩ := qbind_ok.1 h
  cases hc : f1.clash f2 <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  · obtain ⟨⟨w', m3⟩, e3, h⟩ := qbind_ok.1 (show (runOp dm st (op v1.toBits v2.toBits) m2 >>= _) = _ from h)
    cases h
    obtain ⟨x, e4, rfl⟩ := runOp_ok.1 e3
    exact ⟨v1, m1, f1, v2, m2, f2, x, e1, e2, hc, e4, rfl, rfl⟩
  · cases h

/-- The call for an operation on two operands of the floating type `k`
(`QR.fpCall`). -/
theorem QR.fpCall2 (hc : ctx.dm = dm) {a b : Expr} {k : FloatKind} {res T : CType} {name : String}
    {st s1 s2 : FpStore} {t1 t2 : CType} {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} {o : Nat → Nat → FOp}
    (h1 : QR dm ctx env a (.float k) (fpConv dm s1 (.float k) t1 r1))
    (h2 : QR dm ctx env b (.float k) (fpConv dm s2 (.float k) t2 r2))
    (ho : ∀ x y : Nat, (o x y).callOf dm = some (name, T, [fTy k, fTy k], [(x : Int), (y : Int)]))
    (hr : ∀ x y v, x < 2 ^ (8 * fltSize k) → y < 2 ^ (8 * fltSize k) → (o x y).val dm = some v →
      Fits dm res v.sv ∧ v.ret T = toVal res v.sv) (hst : st = callStore ctx) :
    QR dm ctx env (.call (.function T [fTy k, fTy k] false) (.funcAddr (Elab.Fp.pre ++ name)) [a, b]) res
      (fpBin dm st s1 s2 k o t1 t2 r1 r2) := by
  subst hst
  refine (QR.fpCall (o := fun vs => o (vs.headD (.int 0)).toBits ((vs.drop 1).headD (.int 0)).toBits)
    (args := fun vs => [((vs.headD (.int 0)).toBits : Int), (((vs.drop 1).headD (.int 0)).toBits : Int)])
    hc (QArgs.two h1 h2) (fun vs hf => ?_) (fun vs x hf hx => ?_)).mono fun m _ w m' fp hw => ⟨fp, ?_⟩
  · match vs, hf with
    | [v, w], hf =>
      exact ⟨ho _ _, by simp [List.headD, toVal_flt hf.1, toVal_flt hf.2.1]⟩
  · match vs, hf with
    | [v, w], hf =>
      obtain ⟨x1, rfl, b1⟩ := hf.1.flt
      obtain ⟨x2, rfl, b2⟩ := hf.2.1.flt
      exact hr _ _ x b1 b2 hx
  · obtain ⟨v1, m1, f1, v2, m2, f2, x, e1, e2, -, e3, rfl, rfl⟩ := fpBin_ok hw
    refine qbind_ok.2 ⟨([v1, v2], m2, f1.union f2), ?_, qbind_ok.2 ⟨(x.sv, m'), runOp_ok.2 ⟨x, e3, rfl⟩, rfl⟩⟩
    exact qbind_ok.2 ⟨_, e1, qbind_ok.2 ⟨_, e2, rfl⟩⟩

theorem FArith.eval_lt {f : FArith} {k : FloatKind} {x y : Nat} (hx : x < 2 ^ (8 * fltSize k))
    (hy : y < 2 ^ (8 * fltSize k)) : f.eval (fmtOf k) x y < 2 ^ (8 * fltSize k) := by
  rw [← fmtOf_width] at hx hy ⊢
  have hs := fmtOf_shape k
  cases f with
  | add => exact Fp.add_width hs hx hy
  | sub =>
    simp only [FArith.eval, Ieee.sub]
    split
    · exact Fp.nan_width hs
    · exact Fp.add_width hs hx (Fp.neg_width hs hy)
  | mul => exact Fp.mul_width hs x y
  | div => exact Fp.div_width hs x y

/-- **`+`, `-`, `*` and `/` on operands of floating type** (§6.5.5,
§6.5.6). -/
theorem QR.fpArith (hs : PSane dm) (hc : ctx.dm = dm) {ta tb : CType} {a b v : EV} {ca cb : Option CstV}
    {ra rb : Mem → Except Err (SV × Mem × BFoot)} {s s' : Elab.St} {op : DataModel.ArithOp} {f : FArith}
    (hd : s.dm = dm) (hg : s.guard = false) (hta : a.t = ta) (htb : b.t = tb) (ha : ArithTy ta) (hb : ArithTy tb)
    (hfl : (∃ k, ta = .float k) ∨ ∃ k, tb = .float k) (hf : FArith.of op = some f)
    (eva : QR dm ctx env a.e ta ra) (evb : QR dm ctx env b.e tb rb)
    (hca : CstOf dm ta ra ca) (hcb : CstOf dm tb rb cb) (h : fpArith op a b ca cb s = .ok (v, s')) :
    PKeeps s s' ∧ v = { e := v.e, t := .float (fcomTy ta tb) } ∧
      QR dm ctx env v.e (.float (fcomTy ta tb))
        (fpBin dm (cstSt ctx (ca.bind fun x => cb.bind fun y => x.arith dm op y)) (cstSt ctx ca) (cstSt ctx cb)
          (fcomTy ta tb) (.arith f (fcomTy ta tb)) ta tb (qnum ra) (qnum rb)) := by
  have hk := fcomTy_frag ha hb hfl
  have hat : ArithTy (.float (fcomTy ta tb)) := .inr ⟨_, rfl, hk⟩
  have hfa : (∃ k, CType.float (fcomTy ta tb) = .float k) ∨ ∃ k, ta = .float k := .inl ⟨_, rfl⟩
  have hfb : (∃ k, CType.float (fcomTy ta tb) = .float k) ∨ ∃ k, tb = .float k := .inl ⟨_, rfl⟩
  unfold Elab.fpArith at h
  obtain ⟨s0, s1, h0, h⟩ := st_bind_ok.1 h
  cases h0
  obtain ⟨t, s1, h0, h⟩ := st_bind_ok.1 h
  rw [hta, htb, commonType_flt ha hb hfl] at h0
  cases h0
  simp only [hf, hd] at h
  rcases hcc : (ca.bind fun x => cb.bind fun y => x.arith dm op y) with _ | c <;> simp only [hcc] at h
  rotate_left
  · -- computed here
    obtain ⟨c1, hc1, hcc⟩ := Option.bind_eq_some_iff.1 hcc
    obtain ⟨c2, hc2, hcc⟩ := Option.bind_eq_some_iff.1 hcc
    subst hc1 hc2
    obtain ⟨h1, -, -, n1⟩ := hca c1 rfl
    obtain ⟨h2, -, -, n2⟩ := hcb c2 rfl
    have hKn := fcomTy_nld n1 n2
    have hKt : CType.float (fcomTy ta tb) ≠ .float .longDouble := fun h => hKn (CType.float.inj h)
    have hfl' : (∃ k, c1.ty = .float k) ∨ ∃ k, c2.ty = .float k := by rw [h1, h2]; exact hfl
    simp only [Option.bind_some, CstV.arith_flt hf hfl', h1, h2] at hcc
    split at hcc
    rotate_left
    · cases hcc
    rename_i k1 x k2 y e1 e2
    cases hcc
    obtain ⟨e, s2, h3, h⟩ := st_bind_ok.1 h
    cases h
    have key : ∀ m w m' fp, fpBin dm (cstSt ctx (some (CstV.flt (fcomTy ta tb) (f.eval (fmtOf (fcomTy ta tb)) x y))))
        (cstSt ctx (some c1)) (cstSt ctx (some c2)) (fcomTy ta tb) (.arith f (fcomTy ta tb)) ta tb (qnum ra) (qnum rb) m =
          .ok (w, m', fp) → w = .flt (fcomTy ta tb) (f.eval (fmtOf (fcomTy ta tb)) x y) ∧ m' = m ∧
            (CstV.flt (fcomTy ta tb) (f.eval (fmtOf (fcomTy ta tb)) x y)).ok dm := by
      intro m w m' fp hw
      obtain ⟨v1, m1, f1, v2, m2, f2, z, g1, g2, -, g3, rfl, rfl⟩ := fpBin_ok hw
      obtain ⟨c1', k1, k2, k3, rfl, rfl⟩ := fpConv_cst hs hc hfa hat hca.num hKt g1
      obtain ⟨c2', l1, l2, l3, rfl, rfl⟩ := fpConv_cst hs hc hfb hat hcb.num hKt g2
      rw [e1] at k1; cases k1
      rw [e2] at l1; cases l1
      simp only [CstV.ty, CType.float.injEq] at k2 l2
      subst k2
      simp only [cstSt, Option.isSome_some, ↓reduceIte, CstV.sv, SV.toBits, hc] at g3
      have hv := fpRun_val g3
      cases hv
      obtain ⟨-, rfl⟩ := cstStore_eq g3 fun b hb => hKn (FVal.flt.inj hb).1
      simp only [CstV.ok, l2] at k3 l3
      exact ⟨rfl, rfl, FArith.eval_lt k3 l3⟩
    by_cases hok : (CstV.flt (fcomTy ta tb) (f.eval (fmtOf (fcomTy ta tb)) x y)).ok dm
    · obtain ⟨rfl, hq⟩ := QR.cstE (env := env) (c := CstV.flt (fcomTy ta tb) (f.eval (fmtOf (fcomTy ta tb)) x y)) hs hc hok h3
      refine ⟨PKeeps.refl _, rfl, hq.mono fun m _ w m' fp hw => ?_⟩
      obtain ⟨rfl, rfl, -⟩ := key m w m' fp hw
      exact ⟨{}, cstRun_nld (c := .flt (fcomTy ta tb) _) hKt _⟩
    · obtain rfl := cstE_state h3
      exact ⟨PKeeps.refl _, rfl, fun m _ w m' fp hw => absurd (key m w m' fp hw).2.2 hok⟩
  · -- a call
    obtain ⟨i, s1, h0, h⟩ := st_bind_ok.1 h
    rw [fpInfo_frag hk] at h0
    cases h0
    obtain ⟨x, s2, h1, h⟩ := st_bind_ok.1 h
    obtain ⟨y, s3, h2, h⟩ := st_bind_ok.1 h
    cases h
    obtain ⟨k1, q1⟩ := QR.arithConv hs hc hd hg hta ha hat hfa eva hca h1
    obtain ⟨k2, q2⟩ := QR.arithConv hs hc (k1.dm.trans hd) (k1.guard.trans hg) htb hb hat hfb evb hcb h2
    refine ⟨k1.trans k2, rfl, ?_⟩
    have := QR.fpCall2 (res := .float (fcomTy ta tb)) (o := .arith f (fcomTy ta tb)) hc q1 q2 (fun x y => rfl)
      (fun x y v hx hy hv => by cases hv; exact ⟨⟨rfl, FArith.eval_lt hx hy⟩, rfl⟩)
      (st := cstSt ctx none) rfl
    revert this
    generalize fcomTy ta tb = K at *
    intro this
    cases K <;> first | exact this | cases hk

/-- **Comparisons of operands of floating type** (§6.5.8, §6.5.9). -/
theorem QR.fpCmp (hs : PSane dm) (hc : ctx.dm = dm) {ta tb : CType} {a b v : EV} {ca cb : Option CstV}
    {ra rb : Mem → Except Err (SV × Mem × BFoot)} {s s' : Elab.St} {op : DataModel.CmpOp}
    (hd : s.dm = dm) (hg : s.guard = false) (hta : a.t = ta) (htb : b.t = tb) (ha : ArithTy ta) (hb : ArithTy tb)
    (hfl : (∃ k, ta = .float k) ∨ ∃ k, tb = .float k)
    (eva : QR dm ctx env a.e ta ra) (evb : QR dm ctx env b.e tb rb)
    (hca : CstOf dm ta ra ca) (hcb : CstOf dm tb rb cb) (h : fpCmp op a b ca cb s = .ok (v, s')) :
    PKeeps s s' ∧ v = { e := v.e, t := tInt } ∧
      QR dm ctx env v.e (.int .int)
        (fpBin dm (cstSt ctx (ca.bind fun x => cb.bind fun y => x.cmp dm op y)) (cstSt ctx ca) (cstSt ctx cb)
          (fcomTy ta tb) (.cmp op (fcomTy ta tb)) ta tb (qnum ra) (qnum rb)) := by
  have hk := fcomTy_frag ha hb hfl
  have hat : ArithTy (.float (fcomTy ta tb)) := .inr ⟨_, rfl, hk⟩
  unfold Elab.fpCmp at h
  obtain ⟨s0, s1, h0, h⟩ := st_bind_ok.1 h
  cases h0
  obtain ⟨t, s1, h0, h⟩ := st_bind_ok.1 h
  rw [hta, htb, commonType_flt ha hb hfl] at h0
  cases h0
  simp only [hd] at h
  rcases hcc : (ca.bind fun x => cb.bind fun y => x.cmp dm op y) with _ | c <;> simp only [hcc] at h
  rotate_left
  · -- computed here
    have hh := h
    obtain ⟨c1, hc1, hcc⟩ := Option.bind_eq_some_iff.1 hcc
    obtain ⟨c2, hc2, hcc⟩ := Option.bind_eq_some_iff.1 hcc
    subst hc1 hc2
    obtain ⟨h1, -, -, n1⟩ := hca c1 rfl
    obtain ⟨h2, -, -, n2⟩ := hcb c2 rfl
    have hKt : CType.float (fcomTy ta tb) ≠ .float .longDouble := fun h => fcomTy_nld n1 n2 (CType.float.inj h)
    have hfl' : (∃ k, c1.ty = .float k) ∨ ∃ k, c2.ty = .float k := by rw [h1, h2]; exact hfl
    replace hcc : CstV.cmp dm op c1 c2 = some c := hcc
    rw [CstV.cmp_flt hfl', h1, h2] at hcc
    split at hcc
    rotate_left
    · cases hcc
    rename_i k1 x k2 y e1 e2
    obtain ⟨hct, hcs⟩ := cmp_cst hcc
    obtain ⟨e, s2, h3, h4⟩ := st_bind_ok.1 hh
    cases h4
    have hok : c.ok dm := by
      cases c with
      | flt => cases hct
      | int k z =>
        cases hct
        have := fbit_range hs (fcmp op (fmtOf (fcomTy ta tb)) x y)
        have hz : z = if fcmp op (fmtOf (fcomTy ta tb)) x y = true then 1 else 0 := SV.int.inj hcs
        rw [← hz] at this
        exact this
    obtain ⟨rfl, hq⟩ := QR.cstE (env := env) (c := c) hs hc hok h3
    rw [hct] at hq
    refine ⟨PKeeps.refl _, rfl, hq.mono fun m _ w m' fp hw => ?_⟩
    obtain ⟨v1, m1, f1, v2, m2, f2, z, g1, g2, -, g3, rfl, rfl⟩ := fpBin_ok hw
    obtain ⟨c1', k1, k2, k3, rfl, rfl⟩ := fpConv_cst hs hc (.inl ⟨_, rfl⟩) hat hca.num hKt g1
    obtain ⟨c2', l1, l2, l3, rfl, rfl⟩ := fpConv_cst hs hc (.inl ⟨_, rfl⟩) hat hcb.num hKt g2
    rw [e1] at k1; cases k1
    rw [e2] at l1; cases l1
    simp only [cstSt, Option.isSome_some, ↓reduceIte, CstV.sv, SV.toBits, hc] at g3
    have hv := fpRun_val g3
    cases hv
    obtain ⟨-, rfl⟩ := cstStore_eq g3 fun b hb => by cases hb
    exact ⟨{}, by rw [cstRun_nld (by rw [hct]; simp), hcs]⟩
  obtain ⟨i, s1, h0, h⟩ := st_bind_ok.1 h
  rw [fpInfo_frag hk] at h0
  cases h0
  obtain ⟨x, s2, h1, h⟩ := st_bind_ok.1 h
  obtain ⟨y, s3, h2, h⟩ := st_bind_ok.1 h
  cases h
  obtain ⟨k1, q1⟩ := QR.arithConv hs hc hd hg hta ha hat (.inl ⟨_, rfl⟩) eva hca h1
  obtain ⟨k2, q2⟩ := QR.arithConv hs hc (k1.dm.trans hd) (k1.guard.trans hg) htb hb hat (.inl ⟨_, rfl⟩) evb hcb h2
  refine ⟨k1.trans k2, rfl, ?_⟩
  have := QR.fpCall2 (res := .int .int) (o := .cmp op (fcomTy ta tb)) hc q1 q2 (fun x y => rfl)
    (fun x y v hx hy hv => by cases hv; exact ⟨fbit_range hs _, rfl⟩) (st := cstSt ctx none) rfl
  revert this
  generalize fcomTy ta tb = K at *
  intro this
  cases K <;> first | exact this | cases hk

theorem fpStep_ok {st : FpStore} {o : Nat → FOp} {r : Mem → Except Err (SV × Mem × BFoot)} {m m' : Mem}
    {w : SV} {fp : BFoot} (h : fpUn dm st o r m = .ok (w, m', fp)) :
    ∃ v m1 x, r m = .ok (v, m1, fp) ∧ fpRun dm st (o v.toBits) m1 = .ok (x, m') ∧ w = x.sv := by
  obtain ⟨⟨v, m1, f⟩, e1, h⟩ := qbind_ok.1 h
  obtain ⟨⟨w', m2⟩, e2, h⟩ := qbind_ok.1 h
  cases h
  obtain ⟨x, e3, rfl⟩ := runOp_ok.1 e2
  exact ⟨v, m1, x, e1, e3, rfl⟩

/-- The sign bit of an encoding, changed (§6.5.3.3p3). -/
theorem neg_xor {n a : Nat} (h : a < 2 ^ (n + 1)) :
    a ^^^ 2 ^ n = if a ≥ 2 ^ n then a - 2 ^ n else a + 2 ^ n := by
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [Nat.pow_succ] at h
  split
  · rename_i hge
    have e : a = 2 ^ n * 1 + (a - 2 ^ n) := by omega
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    conv => lhs; rw [e]
    rw [Nat.testBit_two_pow_mul_add _ (by omega)]
    split
    · rename_i hi
      simp [show n ≠ i by omega]
    · rename_i hi
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show a - 2 ^ n < 2 ^ n by omega) (Nat.pow_le_pow_right (by decide) (by omega)))]
      by_cases hin : n = i
      · subst hin; simp
      · have : (1 : Nat).testBit (i - n) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (1 : Nat) < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [this, hin]
  · rename_i hlt
    have e : a + 2 ^ n = 2 ^ n * 1 + a := by omega
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_two_pow, e, Nat.testBit_two_pow_mul_add _ (by omega)]
    split
    · rename_i hi
      simp [show n ≠ i by omega]
    · rename_i hi
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show a < 2 ^ n by omega) (Nat.pow_le_pow_right (by decide) (by omega)))]
      by_cases hin : n = i
      · subst hin; simp
      · have : (1 : Nat).testBit (i - n) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (1 : Nat) < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [this, hin]

/-- `-` on an operand of a floating type (§6.5.3.3p3), which is no call:
an operator on the encoding. -/
theorem QR.fpNeg (hs : PSane dm) (hc : ctx.dm = dm) {a v : EV} {k : FloatKind} {c : Option CstV} {st : FpStore}
    {r : Mem → Except Err (SV × Mem × BFoot)} {s s' : Elab.St} (hd : s.dm = dm) (ht : a.t = .float k)
    (hk : fragFlt k = true) (ev : QR dm ctx env a.e (.float k) r) (hcst : CstOf dm (.float k) r c)
    (hst : k ≠ .longDouble → ∀ x m, st (.neg k x) m = some []) (hsl : k = .longDouble → st = callStore ctx)
    (h : fpNegC a c s = .ok (v, s')) :
    PKeeps s s' ∧ v = { e := v.e, t := .float k } ∧
      QR dm ctx env v.e (.float k) (fpUn dm st (.neg k) r) := by
  unfold Elab.fpNegC at h
  obtain ⟨s0, s1, h0, h⟩ := st_bind_ok.1 h
  cases h0
  simp only [hd] at h
  by_cases hkl : k = .longDouble
  · -- a call
    subst hkl
    obtain rfl : c = none := by
      cases c with
      | none => rfl
      | some c0 => exact absurd rfl (hcst c0 rfl).2.2.2
    simp only [Option.bind_none, ht] at h
    cases h
    refine ⟨PKeeps.refl _, rfl, ?_⟩
    rw [hsl rfl]
    refine (QR.fpCall1 (o := fun v => .neg .longDouble v.toBits) (arg := fun v => v.toBits) hc ev
      (fun v hf => ⟨rfl, toVal_flt hf⟩) (fun v x hf hx => ?_)).mono fun m _ w m' fp hw => ⟨fp, hw⟩
    obtain ⟨y, rfl, hy⟩ := hf.flt
    cases hx
    refine ⟨⟨rfl, ?_⟩, rfl⟩
    have := Fp.neg_width (fmtOf_shape .longDouble) (a := y) (by rw [fmtOf_width]; exact hy)
    rwa [fmtOf_width] at this
  replace hst := hst hkl
  -- what the operation gives
  have key : ∀ {m w m' fp}, Small dm ctx m → fpUn dm st (.neg k) r m = .ok (w, m', fp) →
      ∃ x, r m = .ok (.flt k x, m', fp) ∧ x < 2 ^ (8 * fltSize k) ∧ w = .flt k (Ieee.neg (fmtOf k) x) ∧
        Ieee.neg (fmtOf k) x < 2 ^ (8 * fltSize k) := by
    intro m w m' fp hm hw
    obtain ⟨v, m1, x, e1, e2, rfl⟩ := fpStep_ok hw
    obtain ⟨y, rfl, hy⟩ := (ev m hm _ _ _ e1).1.flt
    have hv := fpRun_val e2
    simp only [fpRun, hv, hst] at e2
    cases e2
    cases hv
    rw [leave_nil]
    refine ⟨y, e1, hy, rfl, ?_⟩
    have := Fp.neg_width (fmtOf_shape k) (a := y) (by rw [fmtOf_width]; exact hy)
    rwa [fmtOf_width] at this
  rcases hcc : (c.bind fun x => x.neg dm) with _ | c' <;> simp only [hcc] at h
  · -- on the encoding
    have hx : ∀ {n : Nat} {ik : IntKind}, 8 * fltSize k = n + 1 → (fmtOf k).width - 1 = n →
        dm.width ik = n + 1 → dm.isSigned ik = false → toVal (.float k) = (fun v : SV => Value.int ik v.toBits) →
        QR dm ctx env (.binop .bxor ik a.e (.intConst ik (2 ^ n))) (.float k) (fpUn dm st (.neg k) r) := by
      intro n ik h1 h2 h3 h4 h5 m hm w m' fp hw
      obtain ⟨x, e1, hx, rfl, hn⟩ := key hm hw
      obtain ⟨-, hm', N, hN⟩ := ev m hm _ _ _ e1
      refine ⟨⟨rfl, hn⟩, hm', N + 2, fun f hf => ?_⟩
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
      have hp : (2 : Nat) ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      have hin : dm.inRange ik (2 ^ n) := by
        simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, h4, h3, Bool.false_eq_true, ↓reduceIte]
        have : ((2 ^ n : Nat) : Int) < ((2 ^ (n + 1) : Nat) : Int) := by exact_mod_cast hp
        push_cast at this
        have h0 : (0 : Int) ≤ 2 ^ n := Int.le_of_lt (Int.pow_pos (by decide))
        exact ⟨h0, by omega⟩
      have harith : dm.arith .bxor ik (x : Int) (2 ^ n) = .ok ((Ieee.neg (fmtOf k) x : Nat) : Int) := by
        rw [h1] at hx
        simp only [DataModel.arith, DataModel.ofBits, h4, Bool.false_eq_true, ↓reduceIte, DataModel.toBits]
        congr 1
        rw [show ((2 : Int) ^ n) = ((2 ^ n : Nat) : Int) by push_cast; rfl]
        simp only [BitVec.ofInt_natCast, BitVec.toNat_xor, BitVec.toNat_ofNat, h3]
        rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hp, neg_xor hx]
        simp only [Ieee.neg, h2]
      rw [evalRv]
      simp only [bind, StateT.bind, Except.bind, hN (g + 1) (by omega), h5, SV.toBits]
      rw [evalRv]
      ev_simp [Interp.constVal, hin, Interp.binopVal, Interp.asIntOf, Interp.asInt, hc, harith,
        DataModel.ArithOp.isShift]
    rw [ht] at h
    cases k with
    | longDouble => exact absurd rfl hkl
    | float =>
      cases h
      exact ⟨PKeeps.refl _, rfl, hx (n := 31) rfl rfl
        (by simp [DataModel.width, DataModel.sizeOf, hs.i32, DataModel.charBit]) rfl rfl⟩
    | double =>
      cases h
      exact ⟨PKeeps.refl _, rfl, hx (n := 63) rfl rfl
        (by simp [DataModel.width, DataModel.sizeOf, hs.i64, DataModel.charBit]) rfl rfl⟩
  · -- computed here
    obtain ⟨c1, hc1, hcc⟩ := Option.bind_eq_some_iff.1 hcc
    subst hc1
    obtain ⟨h1, h2, h3, -⟩ := hcst c1 rfl
    cases c1 with
    | int => cases h1
    | flt k1 b =>
      cases h1
      cases hcc
      obtain ⟨e, s2, h4, h⟩ := st_bind_ok.1 h
      cases h
      have hok : (CstV.flt k (Ieee.neg (fmtOf k) b)).ok dm := by
        have := Fp.neg_width (fmtOf_shape k) (a := b) (by rw [fmtOf_width]; exact h2)
        rwa [fmtOf_width] at this
      obtain ⟨rfl, hq⟩ := QR.cstE (env := env) (c := .flt k (Ieee.neg (fmtOf k) b)) hs hc hok h4
      refine ⟨PKeeps.refl _, by rw [ht], hq.mono fun m hm w m' fp hw => ?_⟩
      obtain ⟨x, e1, hx, rfl, -⟩ := key hm hw
      obtain ⟨g1, g2⟩ := h3 m _ e1
      cases g1
      simp only at g2
      subst g2
      exact ⟨{}, cstRun_nld (c := .flt k _) (fun h => hkl (CType.float.inj h)) _⟩

/-- An operand of a floating type compared with 0 (§6.5.3.3p5, §6.5.13p3,
§6.5.14p3, §6.5.15p4, §6.8.4.1p2): the call gives 1 where it is not equal
to 0, a NaN included. -/
theorem QR.fpTest (hs : PSane dm) (hc : ctx.dm = dm) {a : EV} {k : FloatKind} {e : Expr}
    {r : Mem → Except Err (SV × Mem × BFoot)} {s s' : Elab.St} (ht : a.t = .float k)
    (hk : fragFlt k = true) (ev : QR dm ctx env a.e (.float k) r)
    (h : fpTruth a s = .ok (e, s')) :
    PKeeps s s' ∧ QR dm ctx env e (.int .int) (fpUn dm (callStore ctx) (.test k) r) := by
  unfold Elab.fpTruth at h
  rw [ht] at h
  obtain ⟨i, s1, h0, h⟩ := st_bind_ok.1 h
  rw [fpInfo_frag hk] at h0
  cases h0
  cases h
  refine ⟨PKeeps.refl _, ?_⟩
  have := QR.nz hs hc (o := .test k) (fun b => ⟨rfl, rfl⟩) ev
  cases k <;> first | exact this | cases hk

/-! The storage of the semantics: none, or that of the program. -/

theorem fpRun_le {st st' : FpStore} (h : StLe st st') {o : FOp} {m : Mem} {x : FVal × Mem}
    (hr : fpRun dm st o m = .ok x) : fpRun dm st' o m = .ok x := by
  unfold fpRun at hr ⊢
  split at hr
  · cases hr
  · split at hr
    · cases hr
    · rename_i as hs
      rw [h _ _ _ hs]
      exact hr

theorem runOp_le {st st' : FpStore} (h : StLe st st') {o : FOp} {m : Mem} {x : SV × Mem}
    (hr : runOp dm st o m = .ok x) : runOp dm st' o m = .ok x := by
  obtain ⟨w, m'⟩ := x
  obtain ⟨v, h1, h2⟩ := runOp_ok.1 hr
  exact runOp_ok.2 ⟨v, fpRun_le h h1, h2⟩

theorem fpConv_le {st st' : FpStore} (h : StLe st st') {t vt : CType}
    {r : Mem → Except Err (SV × Mem × BFoot)} {m : Mem} {x : SV × Mem × BFoot}
    (hr : fpConv dm st t vt r m = .ok x) : fpConv dm st' t vt r m = .ok x := by
  obtain ⟨⟨v, m1, f⟩, e1, hr⟩ := qbind_ok.1 hr
  refine qbind_ok.2 ⟨_, e1, ?_⟩
  dsimp only at hr ⊢
  split at hr
  · obtain ⟨y, e2, hr⟩ := qbind_ok.1 hr
    exact qbind_ok.2 ⟨y, runOp_le h e2, hr⟩
  · exact hr

theorem fpUn_le {st st' : FpStore} (h : StLe st st') {o : Nat → FOp}
    {r : Mem → Except Err (SV × Mem × BFoot)} {m : Mem} {x : SV × Mem × BFoot}
    (hr : fpUn dm st o r m = .ok x) : fpUn dm st' o r m = .ok x := by
  obtain ⟨⟨v, m1, f⟩, e1, hr⟩ := qbind_ok.1 hr
  obtain ⟨y, e2, hr⟩ := qbind_ok.1 hr
  exact qbind_ok.2 ⟨_, e1, qbind_ok.2 ⟨y, runOp_le h e2, hr⟩⟩

theorem fpBin_le {st st' s1 s1' s2 s2' : FpStore} (h : StLe st st') (h1 : StLe s1 s1') (h2 : StLe s2 s2')
    {k : FloatKind} {o : Nat → Nat → FOp} {t1 t2 : CType}
    {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} {m : Mem} {x : SV × Mem × BFoot}
    (hr : fpBin dm st s1 s2 k o t1 t2 r1 r2 m = .ok x) : fpBin dm st' s1' s2' k o t1 t2 r1 r2 m = .ok x := by
  obtain ⟨w, m', fp⟩ := x
  obtain ⟨v1, m1, f1, v2, m2, f2, x, e1, e2, hc, e3, rfl, rfl⟩ := fpBin_ok hr
  refine qbind_ok.2 ⟨_, fpConv_le h1 e1, qbind_ok.2 ⟨_, fpConv_le h2 e2, ?_⟩⟩
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  exact qbind_ok.2 ⟨_, runOp_ok.2 ⟨_, fpRun_le h e3, rfl⟩, rfl⟩

/-- The storage of a conversion in the semantics is that of `cstSt`. -/
theorem fpAt_le (hc : ctx.dm = dm) (h : StoreOk ctx σ.fst) (e : Ast.Expr) :
    StLe (σ.fpAt dm e).fst (cstSt ctx (fcVal dm e)) := by
  intro o m as hs
  simp only [PEnv.fpAt, cstSt] at hs ⊢
  split at hs
  · rename_i hf
    simp only [hf, ↓reduceIte, hc]
    unfold cstStore at hs ⊢
    split at hs
    · exact h _ _ _ hs
    · exact hs
  · rename_i hf; simp only [hf, ↓reduceIte]; exact h _ _ _ hs

theorem QR.toQT {k : IntKind} {ce : Expr} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce (.int k) r) : QT dm ctx env ce (qnum r) := QR.test_int h

theorem QT.mono {ce : Expr} {r r' : Mem → Except Err (SV × Mem × BFoot)} (h : QT dm ctx env ce r)
    (hr : ∀ m, Small dm ctx m → ∀ v m' fp, r' m = .ok (v, m', fp) → ∃ fp', r m = .ok (v, m', fp')) :
    QT dm ctx env ce r' := by
  refine fun m hm v m' fp hv => ?_
  obtain ⟨fp', h'⟩ := hr m hm v m' fp hv
  exact h m hm v m' fp' h'

/-- The elaborator tests an operand of a scalar type of the fragment
against 0 (`Elab.truth`): an integer or a pointer by the operand itself,
without the checks of the safe profile, and a floating value by a call
(§6.5.3.3p5, §6.5.13p3, §6.5.14p3, §6.5.15p4, §6.8.4.1p2). -/
theorem truth_ok (hs : PSane dm) (hc : ctx.dm = dm) {st : FpStore} (hst : StoreOk ctx st) {v : EV} {t : CType}
    {c : Option Cl} {r : Mem → Except Err (SV × Mem × BFoot)} {s s' : Elab.St} {e : Expr} (hv : v.t = t)
    (ht : testTy t = true) (hf : ∀ k, t = .float k → fragFlt k = true) (hg : s.guard = false)
    (hcl : c.map Cl.vt = some t) (ev : QR dm ctx env v.e t r) (he : Elab.truth v s = .ok (e, s')) :
    PKeeps s s' ∧ QT dm ctx env e (qtest dm st c (qnum r)) := by
  cases t with
  | float k =>
    have he : fpTruth v s = .ok (e, s') := by
      unfold Elab.truth at he
      rw [hv] at he
      exact he
    obtain ⟨k1, q1⟩ := QR.fpTest hs hc hv (hf k rfl) ev.numF he
    refine ⟨k1, QT.mono (QR.toQT q1) fun m _ w m' fp hw => ⟨fp, ?_⟩⟩
    simp only [qtest, hcl] at hw
    have hw := fpUn_le hst hw
    obtain ⟨v, m1, x, -, e2, rfl⟩ := fpStep_ok hw
    refine qnum_of hw ?_
    have hv := fpRun_val e2
    cases hv
    rfl
  | int k =>
    rw [truth_test hv rfl (by simp) hg] at he
    cases he
    exact ⟨PKeeps.refl _, QR.test hcl rfl (by simp) ev⟩
  | pointer q u =>
    rw [truth_test hv rfl (by simp) hg] at he
    cases he
    exact ⟨PKeeps.refl _, QR.test hcl rfl (by simp) ev⟩
  | _ => simp [testTy] at ht

/-- A pointer converted by a cast (`pconv`) is the same pointer
(§6.3.2.3p7). -/
theorem pconv_ptr {E : TypeEnv} {t : CType} {m : Mem} {p : Pointer} {w : SV}
    (h : pconv dm E t m (.ptr p) = .ok w) : w = .ptr p := by
  simp only [pconv] at h
  rcases hsa : sizeAlign dm E t with _ | ⟨sz, al⟩ <;> simp only [hsa] at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h; exact h.symm
  · by_cases hn : (p != .null) = true ∧ al ≠ 0 ∧ p.addr % al ≠ 0
    · simp [hn, throw, throwThe, MonadExceptOf.throw] at h
    · simp only [hn, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h; exact h.symm

/-- A pointer converted by a cast to a pointer to objects of type `t`
(§6.3.2.3p7): the core program checks its alignment as `pconv` does. -/
theorem QR.ptrCast (hc : ctx.dm = dm) {E : TypeEnv} {q q' : Quals}
    {t t' : CType} (hE : sizeAlign dm ctx.tenv t = sizeAlign dm E t) {ce : Expr} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce (.pointer q' t') r) (src : CType) :
    QR dm ctx env (.cast src (.pointer q t) ce) (.pointer q t)
      (qmap r fun m v => pconv dm E t m v) := by
  refine QR.step1 (fun f m => by rw [evalRv]) h fun v w m _ hf hv => ?_
  obtain ⟨p, rfl⟩ := hf.ptr
  have e := pconv_ptr hv
  subst e
  refine ⟨trivial, ?_⟩
  unfold pconv at hv
  rcases hsa : sizeAlign dm E t with _ | ⟨sz, al⟩ <;> simp only [hsa] at hv <;> rw [hsa] at hE
  · ev_simp [toVal, SV.toPtr, Interp.castVal, hc, hE]
  · split at hv
    · cases hv
    · rename_i hn
      ev_simp [toVal, SV.toPtr, Interp.castVal, hc, hE]
      have hn' : ¬(¬p = .null ∧ ¬al = 0 ∧ ¬p.addr % al = 0) := by simpa using hn
      simp only [hn', ↓reduceIte]
      rfl

/-- The first element of a flexible array member (§6.7.2.1p18): the core lvalue that
the elaborator gives for it (`selectMember_flex`) finds it as `flexAddr` does. -/
theorem QL.flexMember (hs : Sane dm) (hc : ctx.dm = dm) {t T : CType} {o : Nat}
    (hE : sizeAlign dm ctx.tenv t = sizeAlign dm σ.tags t) (ho : dm.inRange (pdKind dm) (o : Int)) {ce : Expr}
    {r : Mem → Except Err (SV × Mem × BFoot)} (h : QL dm ctx env ce r) :
    QL dm ctx env (.deref (.cast (.pointer {} (.int .uchar)) (.pointer {} t)
        (.ptrAdd (.int .uchar) (.cast (.pointer {} T) (.pointer {} (.int .uchar)) (.addrOf ce))
          (.intConst (pdKind dm) o))))
      (qmap r fun m v => flexAddr dm σ m o t v) := by
  have hu : ∀ E, sizeAlign dm E (.int .uchar) = some (1, 1) := fun E => by simp [sizeAlign, DataModel.sizeOf]
  have h1 := QR.ptrCast (q := {}) (E := σ.tags) (t := .int .uchar) hc (by rw [hu, hu])
    (QR.addrOf (q := {}) (t := T) h) (.pointer {} T)
  have h2 := QR.ptrAdd (σ := σ) (a := 1) hc (by rw [hc, hu]; simp [szOf, hu]) h1 (QR.const hc ho)
  have h3 := QR.ptrCast (q := {}) (E := σ.tags) hc hE h2 (.pointer {} (.int .uchar))
  refine (QL.deref h3).mono fun m hm v m' fp hv => ?_
  obtain ⟨u, h4, h5⟩ := qmap_ok hv
  obtain ⟨p, rfl, -⟩ := h m hm _ _ _ h4
  unfold flexAddr at h5
  obtain ⟨w, h6, h5⟩ := mbind_ok.1 h5
  refine ⟨_, qmap_of (qbin_of (qmap_of h4 (g := fun m v => pconv dm σ.tags (.int .uchar) m v) ?_)
    (qnum_of (r := fun m => .ok (.int (o : Int), m, {})) rfl rfl) h6
    (by simp [BFoot.clash, meets])) h5⟩
  simp [pconv, hu, pure, Except.pure, Nat.mod_one]

/-- The number of a value of integer type, converted to a pointer. -/
theorem castVal_ptr_num {v : Value} {x : Int} {q : Quals} {t : CType} {m : Mem} (h : v.num? = some x) :
    castVal ctx (.pointer q t) v m = .ok (.ptr (m.intToPtr (ctx.dm.convert .ulong x).toNat), m) := by
  cases v with
  | int => cases h; rfl
  | byte k y t => cases t <;> cases h; rfl
  | _ => cases h

/-- An integer converted by a cast to a pointer type (§6.3.2.3p5): the
pointer the core gives, as `pconv` says. -/
theorem QR.intToPtr (hc : ctx.dm = dm) {E : TypeEnv} {q : Quals} {t : CType} {ka : IntKind}
    {ce : Expr} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce (.int ka) r) (src : CType) :
    QR dm ctx env (.cast src (.pointer q t) ce) (.pointer q t)
      (qmap (qnum r) fun m v => pconv dm E t m v) := by
  refine QR.step1N (fun f m => by rw [evalRv]) h fun u v w m _ hf hn hv => ?_
  obtain ⟨x, rfl, -, -, hx, -⟩ := hf.num hn
  simp only [pconv, pure, Except.pure, Except.ok.injEq] at hv
  subst hv
  exact ⟨trivial, by ev_simp [toVal_ptr, SV.toPtr, SV.toInt, castVal_ptr_num hx, hc]⟩

/-- Exposing an object keeps the sizes and the places of the
allocations. -/
theorem Small.ptrToInt {m : Mem} (hm : Small dm ctx m) (p : Pointer) :
    Small dm ctx (m.ptrToInt p).1 := by
  unfold Mem.ptrToInt
  cases p.prov with
  | empty => exact hm
  | alloc id =>
    have key : ∀ (i : Nat) (a : Allocation), (m.expose [id]).allocs[i]? = some a →
        ∃ b : Allocation, m.allocs[i]? = some b ∧ a.size = b.size ∧ a.base = b.base ∧
          a.bytes = b.bytes := by
      intro i a h
      simp only [Mem.expose, List.getElem?_map, List.getElem?_zipIdx] at h
      rcases hb : m.allocs[i]? with _ | b <;> simp only [hb, Option.map_none, Option.map_some,
        reduceCtorEq, Option.some.injEq] at h
      refine ⟨b, rfl, ?_⟩
      split at h <;> subst h <;> exact ⟨rfl, rfl, rfl⟩
    refine ⟨fun a ha => ?_, hm.2.1.keep (fun i a h => ?_) (fun i a' ha' hl => ?_),
      WF_of hm.2.2.1 fun a ha => ?_, hm.2.2.2.of rfl fun a ha => ?_⟩
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
      obtain ⟨b, hb, hs, -⟩ := key i a hi
      rw [hs]
      exact hm.1 b (List.mem_of_getElem? hb)
    · simp only [Mem.expose, List.getElem?_map, List.getElem?_zipIdx, h, Option.map_some]
      exact ⟨_, rfl, by split <;> rfl, by split <;> rfl⟩
    · have := (List.getElem?_eq_some_iff.1 ha').1
      simp only [Mem.expose, List.length_map, List.length_zipIdx] at this
      omega
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
      obtain ⟨b, hb, hs, -, hbs⟩ := key i a hi
      exact ⟨b, List.mem_of_getElem? hb, by rw [hbs], hs⟩
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
      obtain ⟨b, hb, hs, hb', -⟩ := key i a hi
      exact ⟨b, List.mem_of_getElem? hb, hb', hs⟩

theorem qmapM_ok {r : Mem → Except Err (SV × Mem × BFoot)} {g : Mem → SV → Except UB (SV × Mem)}
    {m : Mem} {w : SV} {m' : Mem} {fp : BFoot} (h : qmapM r g m = .ok (w, m', fp)) :
    ∃ v m1, r m = .ok (v, m1, fp) ∧ g m1 v = .ok (w, m') := by
  unfold qmapM at h
  obtain ⟨⟨v, m1, f⟩, h1, h⟩ := qbind_ok.1 h
  obtain ⟨⟨w', m2⟩, h2, h⟩ := qbind_ok.1 h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨v, m1, h1, lift_ok h2⟩

/-- A pointer converted by a cast to an integer type (§6.3.2.3p6,
§6.3.1.2p1): the integer and the memory the core gives, as `pToInt`
says. -/
theorem QR.ptrToInt (hs : Sane dm) (hc : ctx.dm = dm) {q : Quals} {t : CType} {k : IntKind}
    {ce : Expr} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce (.pointer q t) r) (src : CType) :
    QR dm ctx env (.cast src (.int k) ce) (.int k)
      (qmapM r fun m v => pToInt dm k m v.toPtr) := by
  refine fun m hm w m' fp hw => ?_
  obtain ⟨v, m1, hr, hv⟩ := qmapM_ok hw
  obtain ⟨hf, hm1, N, hN⟩ := h m hm _ _ _ hr
  obtain ⟨p, rfl⟩ := hf.ptr
  have hcast : act (castVal ctx (.int k) (.ptr p)) m1 = .ok (toVal (.int k) w, m') ∧
      Fits dm (.int k) w ∧ Small dm ctx m' := by
    unfold pToInt at hv
    by_cases hb : k = .bool
    · subst hb
      simp only [↓reduceIte, SV.toPtr] at hv
      rcases he : m1.ptrEq p .null with u | b <;> rw [he] at hv
      · cases hv
      simp only [Functor.map, Except.map, Except.ok.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      refine ⟨?_, ?_, hm1⟩
      · ev_simp [toVal, SV.toInt, Interp.castVal, Interp.truth, he]
        cases b <;> rfl
      · have := dm.convert_inRange .bool (if b then 0 else 1) (hs.width _)
        cases b <;> simpa [DataModel.convert, Fits] using this
    · simp only [hb, ↓reduceIte, SV.toPtr] at hv
      by_cases hin : dm.inRange k (m1.ptrToInt p).2
      · simp only [hin, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        refine ⟨?_, hin, hm1.ptrToInt p⟩
        cases k <;> first | exact absurd rfl hb | skip
        all_goals
          ev_simp [toVal, SV.toInt, Interp.castVal, exposeAddr, set, MonadStateOf.set,
            StateT.set, hc, hin]
      · simp [hin, throw, throwThe, MonadExceptOf.throw] at hv
  obtain ⟨hc1, hfw, hm'⟩ := hcast
  refine ⟨hfw, hm', N + 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  simp only [bind, StateT.bind, hN f (by omega), Except.bind, toVal]
  exact hc1

/-- An integer cast from an address constant with no object (§6.6p9),
which the elaborator folds, as `offsetof` (§7.19p3): the integer constant
is what `pToInt` gives, and the memory is left as it is, the object the
pointer points to, if any, being exposed already (TS 6010). -/
theorem QR.ptrToIntConst (hs : PSane dm) (hc : ctx.dm = dm) {tenv : TypeEnv}
    (hte : TExt tenv ctx.tenv) {static : Ident → Bool} {q : Quals} {t : CType} {k : IntKind}
    {ce : Expr} {a : Int} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce (.pointer q t) r) (hcl : closedConst ce = true)
    (hv : Elab.constVal dm tenv static ce = some (.addr none a)) :
    QR dm ctx env (.intConst k (dm.convert k a)) (.int k)
      (qmapM r fun m v => pToInt dm k m v.toPtr) := by
  refine fun m hm w m' fp hw => ?_
  obtain ⟨v, m1, hr, hv'⟩ := qmapM_ok hw
  obtain ⟨hf, hm1, N, hN⟩ := h m hm _ _ _ hr
  obtain ⟨p, rfl⟩ := hf.ptr
  obtain ⟨e1, ⟨p', hp', ha⟩, hx⟩ := closed_const hc hte hs.size hcl hv (hN N (Nat.le_refl _))
  subst m1
  simp only [toVal, SV.toPtr, Value.ptr.injEq] at hp'
  subst hp'
  simp only [CExp] at hx
  have key : w = .int (dm.convert k a) ∧ m' = m := by
    unfold pToInt at hv'
    by_cases hb : k = .bool
    · subst hb
      simp only [↓reduceIte, SV.toPtr] at hv'
      rcases he : m.ptrEq p .null with u | b <;> rw [he] at hv'
      · cases hv'
      simp only [Functor.map, Except.map, Except.ok.injEq, Prod.mk.injEq] at hv'
      obtain ⟨rfl, rfl⟩ := hv'
      rw [ptrEq_ok he]
      refine ⟨?_, rfl⟩
      simp only [DataModel.convert, ↓reduceIte, ← ha, Pointer.null]
      by_cases h0 : p.addr = 0 <;> simp [h0]
    · simp only [hb, ↓reduceIte, SV.toPtr] at hv'
      have e1 : m.ptrToInt p = (m, p.addr) := by
        unfold Mem.ptrToInt
        cases hp : p.prov with
        | empty => rfl
        | alloc id =>
          obtain ⟨b, hb', he⟩ := hx id hp
          simp [expose_exposed hb' he]
      simp only [e1] at hv'
      by_cases hin : dm.inRange k p.addr
      · simp only [hin, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv'
        obtain ⟨rfl, rfl⟩ := hv'
        refine ⟨?_, rfl⟩
        rw [← ha, dm.convert_of_inRange _ _ (hs.sane.width _) hin]
      · simp [hin, throw, throwThe, MonadExceptOf.throw] at hv'
  obtain ⟨rfl, e2⟩ := key
  subst m'
  exact QR.const hc (dm.convert_inRange _ _ (hs.sane.width _)) m hm _ m {} rfl

theorem Fits.toPtr_int {k : IntKind} {v : SV} (h : Fits dm (.int k) v) : v.toPtr = .null := by
  cases v <;> first | rfl | cases h

/-- A null pointer constant (§6.3.2.3p3), an integer constant expression
with the value 0 that the elaborator folds (`closedConst`), converted to
a pointer type: the null pointer, as the integer 0 converted by `pconv`
(§6.3.2.3p5). -/
theorem QR.nullCast (hs : PSane dm) (hc : ctx.dm = dm) {tenv : TypeEnv}
    (hte : TExt tenv ctx.tenv) {static : Ident → Bool} {E : TypeEnv} {q : Quals} {t t' : CType}
    {ka k0 : IntKind} {ce : Expr} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce (.int ka) r) (hcl : closedConst ce = true)
    (hv : Elab.constVal dm tenv static ce = some (.int k0 0)) :
    QR dm ctx env (.nullPtr t') (.pointer q t) (qmap (qnum r) fun m v => pconv dm E t m v) := by
  refine fun m hm w m' fp hw => ?_
  obtain ⟨v, hr, hv'⟩ := qmap_ok hw
  obtain ⟨u, hr, hn⟩ := qnum_ok hr
  obtain ⟨hf, hm1, N, hN⟩ := h m hm _ _ _ hr
  obtain ⟨x, rfl, -, -, hnx, -⟩ := hf.num hn
  obtain ⟨e1, hx, -⟩ := closed_const hc hte hs.size hcl hv (hN N (Nat.le_refl _))
  subst m'
  simp only [CValIs] at hx
  rw [hx] at hnx
  cases hnx
  simp only [pconv, SV.toInt, pure, Except.pure, Except.ok.injEq] at hv'
  subst hv'
  have e0 : m.intToPtr (dm.convert .ulong 0).toNat = .null := by
    simp [DataModel.convert, Mem.intToPtr]
  rw [e0]
  refine ⟨trivial, hm, 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  simp [toVal, SV.toPtr, pure, StateT.pure, Except.pure]

/-- A null pointer constant (§6.3.2.3p3) converted implicitly to a
pointer type, as by assignment (§6.5.16.1p1, p2), or compared with a
pointer (§6.5.9p5): the core has the null pointer, and does not evaluate
the constant, whose evaluation the surface semantics makes: it leaves
memory as it is (`closed_const`). -/
theorem QR.nullConv (hs : PSane dm) (hc : ctx.dm = dm) {tenv : TypeEnv}
    (hte : TExt tenv ctx.tenv) {static : Ident → Bool} {q : Quals} {t t' : CType}
    {ka k0 : IntKind} {ce : Expr} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce (.int ka) r) (hcl : closedConst ce = true)
    (hv : Elab.constVal dm tenv static ce = some (.int k0 0)) :
    QR dm ctx env (.nullPtr t') (.pointer q t) (qmap r fun _ v => .ok (.ptr v.toPtr)) := by
  refine fun m hm w m' fp hw => ?_
  obtain ⟨v, hr, hv'⟩ := qmap_ok hw
  obtain ⟨hf, hm1, N, hN⟩ := h m hm _ _ _ hr
  obtain ⟨e1, -, -⟩ := closed_const hc hte hs.size hcl hv (hN N (Nat.le_refl _))
  subst m'
  simp only [hf.toPtr_int, Except.ok.injEq] at hv'
  subst hv'
  refine ⟨trivial, hm, 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  simp [toVal, SV.toPtr, pure, StateT.pure, Except.pure]

/-- `QR.nullConv` where the constant is used as a number (§6.5.15p6). -/
theorem QR.nullConvN (hs : PSane dm) (hc : ctx.dm = dm) {tenv : TypeEnv}
    (hte : TExt tenv ctx.tenv) {static : Ident → Bool} {q : Quals} {t t' : CType}
    {ka k0 : IntKind} {ce : Expr} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce (.int ka) r) (hcl : closedConst ce = true)
    (hv : Elab.constVal dm tenv static ce = some (.int k0 0)) :
    QR dm ctx env (.nullPtr t') (.pointer q t) (qmap (qnum r) fun _ v => .ok (.ptr v.toPtr)) := by
  refine (QR.nullConv hs hc hte h hcl hv).mono fun m hm v m' fp hw => ⟨fp, ?_⟩
  obtain ⟨u, hu, hw⟩ := qmap_ok hw
  obtain ⟨w, hr, hn⟩ := qnum_ok hu
  obtain ⟨x, rfl, -⟩ := (h m hm _ _ _ hr).1.num hn
  exact qmap_of hr (by rw [(h m hm _ _ _ hr).1.toPtr_int]; exact hw)

/-- The elaborator's test for a null pointer constant (`isNullConst`,
§6.3.2.3p3) on an integer value: an integer constant expression
(`iceExpr`, §6.6p6) that it folds to 0. -/
theorem isNullConst_int {v : EV} {ka : IntKind} (ht : v.t = .int ka) (hl : v.lv = false)
    (hf : v.fn = false) (nv : v.nullVoid = false) {s s' : Elab.St} {b : Bool}
    (h : isNullConst v s = .ok (b, s')) :
    s' = s ∧ (b = true → iceExpr v.e = true ∧
      ∃ k0, Elab.constVal s.dm s.tenv (fun x => s.isGlobalName x) v.e = some (.int k0 0)) := by
  simp only [isNullConst, nv, intConstOf, hl, hf, ht, isInt, Elab.cval, bind, StateT.bind, get,
    getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind,
    Bool.false_eq_true, ↓reduceIte, Bool.or_self, Bool.not_true] at h
  rcases hcv : Elab.constVal s.dm s.tenv (fun x => s.isGlobalName x) v.e with
    _ | ⟨k0, x0⟩ | ⟨b', a⟩ | qb <;> rw [hcv] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp

/-- An integer converted as if by assignment to a pointer type
(`convertTo`, §6.5.16.1p1): the elaborator takes only a null pointer
constant, which it makes the null pointer (§6.3.2.3p3). -/
theorem convertTo_null {q : Quals} {u : CType} {v : EV} {ka : IntKind} (ht : v.t = .int ka)
    (hl : v.lv = false) (hf : v.fn = false) (nv : v.nullVoid = false) {w : String}
    {s s' : Elab.St} {e : Expr} (h : convertTo (.pointer q u) v w s = .ok (e, s')) :
    e = .nullPtr (.pointer q u) ∧ s' = s ∧ iceExpr v.e = true ∧
      ∃ k0, Elab.constVal s.dm s.tenv (fun x => s.isGlobalName x) v.e = some (.int k0 0) := by
  simp only [convertTo, ht] at h
  obtain ⟨⟨b, s1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨rfl, hb⟩ := isNullConst_int ht hl hf nv h1
  cases b
  · simp [err, throw, throwThe, MonadExceptOf.throw] at h
    all_goals cases h
  · simp only [↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, hb rfl⟩

/-- The comparison of a pointer with an integer (§6.5.9p2): the
elaborator takes only a null pointer constant, which it makes the null
pointer of the type of the pointer (§6.3.2.3p3, §6.5.9p5). -/
theorem cmpEV_pnull {op : DataModel.CmpOp} {a b : EV} {q : Quals} {t : CType} {ka : IntKind}
    (ht : a.t = .pointer q t) (hb : b.t = .int ka) (hl : b.lv = false) (hf : b.fn = false)
    (nv : b.nullVoid = false) {s s' : Elab.St} {v : EV} (h : cmpEV op a b s = .ok (v, s')) :
    v = { e := .ptrCmp op a.e (.nullPtr a.t), t := tInt } ∧ s' = s ∧ iceExpr b.e = true ∧
      ∃ k0, Elab.constVal s.dm s.tenv (fun x => s.isGlobalName x) b.e = some (.int k0 0) := by
  unfold cmpEV at h
  simp only [ht, hb, isFloat, isArith, Bool.false_or, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte] at h
  obtain ⟨⟨c, s1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨rfl, hc⟩ := isNullConst_int hb hl hf nv h1
  cases c
  · simp [err, throw, throwThe, MonadExceptOf.throw] at h
    all_goals cases h
  · by_cases heq : (op == .eq || op == .ne) = true
    · simp only [heq, Bool.and_self, ↓reduceIte, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by rw [ht], rfl, hc rfl⟩
    · simp only [heq, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      simp [err, throw, throwThe, MonadExceptOf.throw] at h
      all_goals cases h

/-- The comparison of an integer with a pointer (§6.5.9p2), as
`cmpEV_pnull`. -/
theorem cmpEV_nullp {op : DataModel.CmpOp} {a b : EV} {q : Quals} {t : CType} {ka : IntKind}
    (ha : a.t = .int ka) (ht : b.t = .pointer q t) (hl : a.lv = false) (hf : a.fn = false)
    (nv : a.nullVoid = false) {s s' : Elab.St} {v : EV} (h : cmpEV op a b s = .ok (v, s')) :
    v = { e := .ptrCmp op (.nullPtr b.t) b.e, t := tInt } ∧ s' = s ∧ iceExpr a.e = true ∧
      ∃ k0, Elab.constVal s.dm s.tenv (fun x => s.isGlobalName x) a.e = some (.int k0 0) := by
  unfold cmpEV at h
  simp only [ht, ha, isFloat, isArith, Bool.false_or, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨c, s1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨rfl, hc⟩ := isNullConst_int ha hl hf nv h1
  cases c
  · simp [err, throw, throwThe, MonadExceptOf.throw] at h
    all_goals cases h
  · by_cases heq : (op == .eq || op == .ne) = true
    · simp only [heq, Bool.and_self, ↓reduceIte, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by rw [ht], rfl, hc rfl⟩
    · simp only [heq, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      simp [err, throw, throwThe, MonadExceptOf.throw] at h
      all_goals cases h

/-- The equality of a pointer to an object type and a pointer to `void`
(§6.5.9p2): the elaborator compares the pointers as they are (§6.5.9p5,
p6). -/
theorem cmpEV_void {op : DataModel.CmpOp} {a b : EV} {qa qb : Quals} {ta tb : CType}
    (ha : a.t = .pointer qa ta) (hb : b.t = .pointer qb tb) (hop : op = .eq ∨ op = .ne)
    (hv : ta = .void ∨ tb = .void) (hwa : (ta == .void || opTy σ.tags ta) = true)
    (hwb : (tb == .void || opTy σ.tags tb) = true) (s : Elab.St) :
    cmpEV op a b s = .ok ({ e := .ptrCmp op a.e b.e, t := tInt }, s) := by
  have hfa := ptee_isFunc hwa
  have hfb := ptee_isFunc hwb
  have heq : (op == .eq || op == .ne) = true := by rcases hop with rfl | rfl <;> rfl
  unfold cmpEV
  rcases hv with rfl | rfl <;>
    simp [ha, hb, heq, isFloat, isArith, hfa, hfb, pure, StateT.pure, Except.pure]

/-- A comparison of two pointers that the elaborator takes (§6.5.8p2,
§6.5.9p2) compares them as they are. -/
theorem cmpEV_ptrs {op : DataModel.CmpOp} {a b v : EV} {qa qb : Quals} {ta tb : CType}
    {s s' : Elab.St} (ha : a.t = .pointer qa ta) (hb : b.t = .pointer qb tb)
    (h : cmpEV op a b s = .ok (v, s')) :
    v = { e := .ptrCmp op a.e b.e, t := tInt } ∧ s' = s := by
  unfold cmpEV at h
  simp only [ha, hb, isFloat, isArith, isInt, Bool.or_self, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte] at h
  split at h
  all_goals split at h
  all_goals first
    | exact absurd h err_ok
    | (simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
       exact ⟨h.1.symm, h.2.symm⟩)

/-- A null pointer constant converted as if by assignment to the pointer
type `t` (§6.5.16.1p1, p2, §6.3.2.3p3): the null pointer, which the
surface semantics gets from the value of the constant. -/
theorem QR.nullConvert (hs : PSane dm) (hc : ctx.dm = dm) {s s' : Elab.St}
    (ha : PAgrees dm σ s ctx env) {q : Quals} {u : CType} {v : EV} {ka : IntKind}
    (ht : v.t = .int ka) (hl : v.lv = false) (hf : v.fn = false) (nv : v.nullVoid = false)
    {w : String} {e : Expr} {r : Mem → Except Err (SV × Mem × BFoot)}
    (hr : QR dm ctx env v.e (.int ka) r) (h : convertTo (.pointer q u) v w s = .ok (e, s')) :
    s' = s ∧ QR dm ctx env e (.pointer q u) (qmap r fun _ v => .ok (.ptr v.toPtr)) := by
  obtain ⟨rfl, rfl, hice, k0, hcv⟩ := convertTo_null ht hl hf nv h
  rw [ha.dm, ha.tenv] at hcv
  exact ⟨rfl, QR.nullConv hs hc ha.ctenv hr (iceExpr_closed _ hice) hcv⟩

/-- A null pointer constant of type `void *` (§6.3.2.3p3) converted as if
by assignment to another pointer type (§6.5.16.1p1): the null pointer,
which `pconv` keeps. -/
theorem QR.nullVoidConv {E : TypeEnv} {q : Quals} {a t' : CType}
    {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env (.nullPtr (.pointer {} .void)) (.pointer {} .void) r) :
    QR dm ctx env (.nullPtr t') (.pointer q a) (qmap r fun m v => pconv dm E a m v) := by
  refine fun m hm w m' fp hw => ?_
  obtain ⟨v, hr, hv⟩ := qmap_ok hw
  obtain ⟨hf, hm', N, hN⟩ := h m hm _ _ _ hr
  obtain ⟨p, rfl⟩ := hf.ptr
  have e := pconv_ptr hv
  subst e
  have h1 := hN (N + 1) (by omega)
  rw [evalRv] at h1
  simp only [toVal, SV.toPtr, pure, StateT.pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq, Value.ptr.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  refine ⟨trivial, hm, 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  simp [toVal, SV.toPtr, pure, StateT.pure, Except.pure]

/-- A conversion between arithmetic types, one of them a floating type
(`fpConv`). -/
theorem ptrConvRun_flt {t vt : CType} {c : Option Cl} (r : Mem → Except Err (SV × Mem × BFoot))
    (h : c.map Cl.vt = some vt) (hf : fltConv t vt = true) :
    ptrConvRun dm σ t c r = fpConv dm σ.fst t vt (qnum r) := by
  unfold ptrConvRun
  rw [h]
  cases t <;> cases vt <;> simp_all [fltConv]

theorem ptrConvRun_fltN {t vt : CType} {c : Option Cl} (r : Mem → Except Err (SV × Mem × BFoot))
    (h : c.map Cl.vt = some vt) (hf : fltConv t vt = true) :
    ptrConvRun dm σ t c (qnum r) = ptrConvRun dm σ t c r := by
  rw [ptrConvRun_flt _ h hf, ptrConvRun_flt _ h hf, qnum_idem]

theorem ptrConvRun_self {t : CType} {c : Option Cl} (r : Mem → Except Err (SV × Mem × BFoot))
    (h : c.map Cl.vt = some t) (hf : ∀ k, t ≠ .float k := by simp) (hi : ∀ k, t ≠ .int k := by simp) :
    ptrConvRun dm σ t c r = r := by
  unfold ptrConvRun
  rw [h]
  cases t <;> simp_all

/-- An integer converted as if by assignment to an integer type: `argConv`
converts it, `ptrConvRun` asks that it is a number where the type is no
character type. -/
theorem ptrConvRun_int {c : Option Cl} {k k' : IntKind}
    (r : Mem → Except Err (SV × Mem × BFoot)) (h : c.map Cl.vt = some (.int k')) :
    ptrConvRun dm σ (.int k) c r = qnumFor k r := by
  unfold ptrConvRun
  rw [h]

/-- A pointer converted as if by assignment to an integer type, `_Bool`. -/
theorem ptrConvRun_bool {c : Option Cl} {k : IntKind} {q : Quals} {u : CType}
    (r : Mem → Except Err (SV × Mem × BFoot)) (h : c.map Cl.vt = some (.pointer q u)) :
    ptrConvRun dm σ (.int k) c r = qmapM r fun m1 v => pToInt dm k m1 v.toPtr := by
  unfold ptrConvRun
  rw [h]

/-- An integer converted as if by assignment to a pointer type: a null
pointer constant (§6.5.16.1p1). -/
theorem ptrConvRun_nullc {q : Quals} {u : CType} {c : Option Cl} {k : IntKind}
    (r : Mem → Except Err (SV × Mem × BFoot)) (h : c.map Cl.vt = some (.int k)) :
    ptrConvRun dm σ (.pointer q u) c r = r := by
  unfold ptrConvRun
  rw [h]

/-- An operand converted as if by assignment to a type that is neither a
pointer nor an integer type, where neither it nor the operand is of a
floating type: `ptrConvRun` leaves it as it is. -/
theorem ptrConvRun_nptr {t vt : CType} {c : Option Cl} (r : Mem → Except Err (SV × Mem × BFoot))
    (hc : c.map Cl.vt = some vt) (hf : fltConv t vt = false) (h : ∀ q a, t ≠ .pointer q a)
    (hi : ∀ k, t ≠ .int k) :
    ptrConvRun dm σ t c r = r := by
  unfold ptrConvRun
  rw [hc]
  cases t <;> cases vt <;> simp_all [fltConv]

/-- The storage of operations on floating types does not matter to a
pointer. -/
theorem ptrConvRun_at {e : Ast.Expr} {q : Quals} {a : CType} {c : Option Cl}
    {r : Mem → Except Err (SV × Mem × BFoot)} :
    ptrConvRun dm (σ.fpAt dm e) (.pointer q a) c r = ptrConvRun dm σ (.pointer q a) c r := by
  unfold ptrConvRun
  cases c.map Cl.vt with
  | none => rfl
  | some vt => cases vt <;> rfl

theorem ptrConvRun_ne {q r' : Quals} {a b : CType} {c : Option Cl}
    (r : Mem → Except Err (SV × Mem × BFoot)) (h : c.map Cl.vt = some (.pointer r' b))
    (hne : CType.pointer r' b ≠ .pointer q a) :
    ptrConvRun dm σ (.pointer q a) c r = qmap r fun m v => pconv dm σ.tags a m v := by
  simp only [ptrConvRun, h, hne, ↓reduceIte]

theorem qseq_ok {f : BFoot} {r : Mem → Except Err (SV × Mem × BFoot)} {m m' : Mem} {v : SV}
    {fp : BFoot} (h : qseq f r m = .ok (v, m', fp)) : ∃ f', r m = .ok (v, m', f') := by
  unfold qseq at h
  obtain ⟨⟨v1, m1, f1⟩, h1, h⟩ := qbind_ok.1 h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, -⟩ := h
  exact ⟨f1, h1⟩

theorem QR.logAnd (hs : Sane dm) {e1 e2 : Expr}
    {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    (h1 : QT dm ctx env e1 r1) (h2 : QT dm ctx env e2 r2) :
    QR dm ctx env (.logAnd e1 e2) (.int .int) (fun m => do
      let (v1, m1, f1) ← r1 m
      if v1.toInt == 0 then pure (.int 0, m1, f1.settle)
      else qseq f1 (qmap r2 fun _ v2 => pure (.int (bit (v2.toInt != 0)))) m1) := by
  refine fun m hm v m' fp hv => ?_
  obtain ⟨⟨w1, m1, f1⟩, hw1, hv⟩ := qbind_ok.1 hv
  obtain ⟨⟨x, rfl⟩, hm1, N1, hN1⟩ := h1 m hm _ _ _ hw1
  by_cases hx : x = 0
  · subst hx
    simp only [SV.toInt, beq_self_eq_true, ite_true, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl, -⟩ := hv
    refine ⟨inRange_zero hs _, hm1, N1 + 1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨u1, hp1, ht1⟩ := hN1 f (by omega)
    rw [evalRv]
    ev_simp [hp1, ht1, toVal, SV.toInt, intVal]
  · simp only [SV.toInt, hx, beq_iff_eq, ite_false] at hv
    obtain ⟨f2, hv⟩ := qseq_ok hv
    obtain ⟨w2, hw2, hv⟩ := qmap_ok hv
    simp only [pure, Except.pure, Except.ok.injEq] at hv
    subst hv
    obtain ⟨⟨y, rfl⟩, hm2, N2, hN2⟩ := h2 m1 hm1 _ _ _ hw2
    refine ⟨inRange_bit hs _, hm2, max N1 N2 + 1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨u1, hp1, ht1⟩ := hN1 f (by omega)
    obtain ⟨u2, hp2, ht2⟩ := hN2 f (by omega)
    rw [evalRv]
    ev_simp [hp1, ht1, hp2, ht2, toVal, SV.toInt, Interp.truthVal, intVal, bit, hx]

theorem QR.logOr (hs : Sane dm) {e1 e2 : Expr}
    {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    (h1 : QT dm ctx env e1 r1) (h2 : QT dm ctx env e2 r2) :
    QR dm ctx env (.logOr e1 e2) (.int .int) (fun m => do
      let (v1, m1, f1) ← r1 m
      if v1.toInt == 0 then qseq f1 (qmap r2 fun _ v2 => pure (.int (bit (v2.toInt != 0)))) m1
      else pure (.int 1, m1, f1.settle)) := by
  refine fun m hm v m' fp hv => ?_
  obtain ⟨⟨w1, m1, f1⟩, hw1, hv⟩ := qbind_ok.1 hv
  obtain ⟨⟨x, rfl⟩, hm1, N1, hN1⟩ := h1 m hm _ _ _ hw1
  by_cases hx : x = 0
  · subst hx
    simp only [SV.toInt, beq_self_eq_true, ite_true] at hv
    obtain ⟨f2, hv⟩ := qseq_ok hv
    obtain ⟨w2, hw2, hv⟩ := qmap_ok hv
    simp only [pure, Except.pure, Except.ok.injEq] at hv
    subst hv
    obtain ⟨⟨y, rfl⟩, hm2, N2, hN2⟩ := h2 m1 hm1 _ _ _ hw2
    refine ⟨inRange_bit hs _, hm2, max N1 N2 + 1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨u1, hp1, ht1⟩ := hN1 f (by omega)
    obtain ⟨u2, hp2, ht2⟩ := hN2 f (by omega)
    rw [evalRv]
    ev_simp [hp1, ht1, hp2, ht2, toVal, SV.toInt, Interp.truthVal, intVal, bit]
  · simp only [SV.toInt, hx, beq_iff_eq, ite_false, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl, -⟩ := hv
    refine ⟨show dm.inRange .int 1 by simpa [bit] using inRange_bit hs true, hm1, N1 + 1,
      fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨u1, hp1, ht1⟩ := hN1 f (by omega)
    rw [evalRv]
    ev_simp [hp1, ht1, toVal, SV.toInt, intVal, hx]

theorem QR.cond {t : CType} {c e1 e2 : Expr}
    {rc r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    (hc : QT dm ctx env c rc) (h1 : QR dm ctx env e1 t r1)
    (h2 : QR dm ctx env e2 t r2) :
    QR dm ctx env (.cond c e1 e2) t (fun m => do
      let (w, m1, fc) ← rc m
      if w.toInt != 0 then qseq fc r1 m1 else qseq fc r2 m1) := by
  refine fun m hm v m' fp hv => ?_
  obtain ⟨⟨w, m1, fc⟩, hw, hv⟩ := qbind_ok.1 hv
  obtain ⟨⟨x, rfl⟩, hm1, Nc, hNc⟩ := hc m hm _ _ _ hw
  by_cases hx : x = 0
  · subst hx
    simp only [SV.toInt, bne_self_eq_false, Bool.false_eq_true, ite_false] at hv
    obtain ⟨f2, hw2⟩ := qseq_ok hv
    obtain ⟨hf2, hm2, N2, hN2⟩ := h2 m1 hm1 _ _ _ hw2
    refine ⟨hf2, hm2, max Nc N2 + 1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨u, hpc, htc⟩ := hNc f (by omega)
    have hp2 := hN2 f (by omega)
    rw [evalRv]
    ev_simp [hpc, htc, hp2, SV.toInt]
  · simp only [SV.toInt, bne_iff_ne, ne_eq, hx, not_false_eq_true, ite_true] at hv
    obtain ⟨⟨v1, m2, f1⟩, hw1, hv⟩ := qbind_ok.1 hv
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl, -⟩ := hv
    obtain ⟨hf1, hm2, N1, hN1⟩ := h1 m1 hm1 _ _ _ hw1
    refine ⟨hf1, hm2, max Nc N1 + 1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨u, hpc, htc⟩ := hNc f (by omega)
    have hp1 := hN1 f (by omega)
    rw [evalRv]
    ev_simp [hpc, htc, hp1, hx, SV.toInt]

/-- `E1, E2` (§6.5.17p2): the core evaluates `E1` as a void expression,
then `E2`. -/
theorem QR.comma {t2 : CType} {e1 e2 : Expr} {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    (h1 : QD dm ctx env e1 r1) (h2 : QR dm ctx env e2 t2 r2) :
    QR dm ctx env (.comma e1 e2) t2 (fun m => do
      let (_, m1, f1) ← r1 m
      qseq f1 r2 m1) := by
  refine fun m hm v m' fp hv => ?_
  obtain ⟨⟨w, m1, f1⟩, hw, hv⟩ := qbind_ok.1 hv
  obtain ⟨f2, hw2⟩ := qseq_ok hv
  obtain ⟨hm1, N1, hN1⟩ := h1 m hm _ _ _ hw
  obtain ⟨hf2, hm2, N2, hN2⟩ := h2 m1 hm1 _ _ _ hw2
  refine ⟨hf2, hm2, max N1 N2 + 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  obtain ⟨x1, hp1⟩ := hN1 f (by omega)
  have hp2 := hN2 f (by omega)
  rw [evalRv]
  ev_simp [hp1, hp2]

/-- `(void)E1, E2` (§6.5.17p2, §6.5.4p2): the core evaluates `E1` and
converts its value to `void`, which changes nothing (§6.3.2.2p1). -/
theorem QR.commaVoid {t2 src : CType} {e1 e2 : Expr}
    {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    (h1 : QD dm ctx env e1 r1) (h2 : QR dm ctx env e2 t2 r2) :
    QR dm ctx env (.comma (.cast src .void e1) e2) t2 (fun m => do
      let (_, m1, f1) ← r1 m
      qseq f1 r2 m1) := by
  refine fun m hm v m' fp hv => ?_
  obtain ⟨⟨w, m1, f1⟩, hw, hv⟩ := qbind_ok.1 hv
  obtain ⟨f2, hw2⟩ := qseq_ok hv
  obtain ⟨hm1, N1, hN1⟩ := h1 m hm _ _ _ hw
  obtain ⟨hf2, hm2, N2, hN2⟩ := h2 m1 hm1 _ _ _ hw2
  refine ⟨hf2, hm2, max N1 N2 + 2, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  obtain ⟨x1, hp1⟩ := hN1 f (by omega)
  have hp2 := hN2 (f + 1) (by omega)
  have hc1 : ∃ x, evalRv ctx env (f + 1) (.cast src .void e1) m = .ok (x, m1) := by
    rw [evalRv]
    simp [hp1, bind, StateT.bind, Except.bind, act, castVal, pure, StateT.pure, Except.pure]
  obtain ⟨x, hx⟩ := hc1
  rw [evalRv]
  ev_simp [hx, hp2]

theorem QR.ptrDiff (hs : PSane dm) (hc : ctx.dm = dm) {q q' : Quals} {t t' : CType} {a : Nat}
    (hsz : sizeAlign ctx.dm ctx.tenv t = some (szOf dm σ.tags t, a)) {e1 e2 : Expr}
    {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    (h1 : QR dm ctx env e1 (.pointer q t) r1) (h2 : QR dm ctx env e2 (.pointer q' t') r2) :
    QR dm ctx env (Elab.toKind (pdKind dm) { e := .ptrDiff t e1 e2, t := .int .long })
      (.int (pdKind dm))
      (qbin r1 r2 fun m v1 v2 => pdiff dm σ m t v1.toPtr v2.toPtr) := by
  have hd : QR dm ctx env (.ptrDiff t e1 e2) (.int .long)
      (qbin r1 r2 fun m v1 v2 => pdiff dm σ m t v1.toPtr v2.toPtr) := by
    refine QR.step2 (fun f m => by rw [evalRv]) h1 h2 fun v1 v2 w m1 m2 _ hf1 hf2 hv => ?_
    obtain ⟨p, rfl⟩ := hf1.ptr
    obtain ⟨p2, rfl⟩ := hf2.ptr
    obtain ⟨d, rfl, hb, hs', hq, hd⟩ := pdiff_ok hv
    simp only [SV.toPtr] at hb hq
    refine ⟨p, by ev_simp [toVal, SV.toPtr, Interp.asPtr], hs.long _ hd, ?_⟩
    have hb' := hs.long _ hb
    have hs'' := hs.long _ hs'
    have hd' := hs.long _ hd
    have hsz' : sizeAlign dm ctx.tenv t = some (szOf dm σ.tags t, a) := hc ▸ hsz
    ev_simp [toVal, SV.toInt, SV.toPtr, Interp.ptrDiffVal, Interp.asPtr,
      Interp.sizeAlignOf, hsz', hq, hc, hb', hs'', hd']
  refine (hd.toKind hs.sane hc rfl).mono fun m _ v m' fp hv => ?_
  obtain ⟨v1, m1, f1, v2, f2, hr1, hr2, hg, hcl, rfl⟩ := qbin_ok hv
  obtain ⟨d, rfl, -, -, -, hd⟩ := pdiff_ok hg
  refine ⟨_, qmap_of (qnum_of (qbin_of hr1 hr2 hg hcl) rfl) ?_⟩
  simp [SV.toInt, dm.convert_of_inRange _ _ (hs.sane.width _) hd]

/-- `p - n` as the core program has it: `p + (-n)`, with `-n` in
`ptrdiff_t` (`ptrPlus`). -/
theorem QR.ptrSub (hs : PSane dm) (hc : ctx.dm = dm) {q : Quals} {t : CType} {k : IntKind}
    {a : Nat} (hsz : sizeAlign ctx.dm ctx.tenv t = some (szOf dm σ.tags t, a))
    (hpos : 0 < szOf dm σ.tags t)
    {e1 : Expr} {v2 : EV} {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} (ht : v2.t = .int k)
    (h1 : QR dm ctx env e1 (.pointer q t) r1) (h2 : QR dm ctx env v2.e (.int k) r2) :
    QR dm ctx env (.ptrAdd t e1 (.unop .neg (pdKind dm) (Elab.toKind (pdKind dm) v2)))
      (.pointer q t)
      (qbin r1 (qnum r2) fun m v1 w => padd dm σ m t v1.toPtr (-w.toInt)) := by
  refine (QR.ptrAdd hc hsz h1 (QR.neg hs.sane hc (QR.toKind hs.sane hc ht h2))).mono
    fun m hm v m' fp hv => ?_
  obtain ⟨w1, m1, f1, w2, f2, hw1, hw2, hv', hcl, rfl⟩ := qbin_ok hv
  have hpa := hv'
  unfold padd at hpa
  cases hq : m'.move (8 * dm.sizeofPointer) w1.toPtr (-w2.toInt) (szOf dm σ.tags t) with
  | error u => simp [hq, Functor.map, Except.map] at hpa
  | ok p' =>
    obtain ⟨u2, hu2, hn2⟩ := qnum_ok hw2
    have hm' : Small dm ctx m' := h2.small (h1.small hm hw1) hu2
    obtain ⟨b1, b2⟩ := move_bound hs hm' hpos hq
    have hsg := hs.signed
    have hw := hs.sane.width (pdKind dm)
    have hpow : (1 : Int) ≤ 2 ^ (dm.width (pdKind dm) - 1) := Int.pow_pos (by decide)
    have hr : dm.inRange (pdKind dm) w2.toInt := by
      unfold DataModel.inRange DataModel.minValue DataModel.maxValue
      unfold DataModel.maxValue at b1 b2
      simp only [hsg, ite_true] at b1 b2 ⊢
      omega
    have hr' : dm.inRange (pdKind dm) (-w2.toInt) := by
      unfold DataModel.inRange DataModel.minValue DataModel.maxValue
      unfold DataModel.maxValue at b1 b2
      simp only [hsg, ite_true] at b1 b2 ⊢
      omega
    have hn : dm.neg (pdKind dm) w2.toInt = .ok (-w2.toInt) := by
      simp [DataModel.neg, DataModel.wrapOrOverflow, hsg, hr']
    refine ⟨_, qbin_of hw1 (qnum_of (qmap_of (w := .int (-w2.toInt)) (qmap_of hw2 rfl) ?_) rfl) ?_ hcl⟩
    · simp [SV.toInt_int, dm.convert_of_inRange _ _ hw hr, hn, Except.map]
    · simpa [SV.toInt_int] using hv'

/-- The checks of `qstore`. -/
def qchk (dm : DataModel) (σ : PEnv) (t : CType) (cmp : Bool) (p : SV) (fl fr : BFoot) : Bool :=
  fl.clash fr || meets [⟨p.toPtr, szOf dm σ.tags t, none⟩] (fl.pend ++ fr.pend) ||
    (cmp && meets [⟨p.toPtr, szOf dm σ.tags t, none⟩] fr.wr)

theorem qstore_ok {t : CType} {cmp : Bool} {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    {g : Mem → Pointer → SV → Except UB (SV × Mem)}
    {m : Mem} {w : SV} {m' : Mem} {fp : BFoot} (h : qstore dm σ t cmp r1 r2 g m = .ok (w, m', fp)) :
    ∃ p m1 f1 v m2 f2, r1 m = .ok (p, m1, f1) ∧ r2 m1 = .ok (v, m2, f2) ∧
      g m2 p.toPtr v = .ok (w, m') ∧ qchk dm σ t cmp p f1 f2 = false ∧
      fp = ⟨(if cmp then [⟨p.toPtr, szOf dm σ.tags t, none⟩] else []) ++ f1.rd ++ f2.rd,
        ⟨p.toPtr, szOf dm σ.tags t, none⟩ :: (f1.wr ++ f2.wr),
        ⟨p.toPtr, szOf dm σ.tags t, none⟩ :: (f1.pend ++ f2.pend)⟩ := by
  unfold qstore at h
  obtain ⟨⟨p, m1, f1⟩, h1, h⟩ := qbind_ok.1 h
  obtain ⟨⟨v, m2, f2⟩, h2, h⟩ := qbind_ok.1 h
  cases hc : qchk dm σ t cmp p f1 f2
  · simp only [qchk] at hc
    simp only [hc] at h
    obtain ⟨⟨w', m3⟩, h3, h⟩ := qbind_ok.1 h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨p, m1, f1, v, m2, f2, h1, h2, lift_ok h3, by simp [qchk, hc], rfl⟩
  · simp only [qchk] at hc
    simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

theorem qstore_of {t : CType} {cmp : Bool} {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    {g : Mem → Pointer → SV → Except UB (SV × Mem)} {m m1 m2 m3 : Mem} {p v w : SV}
    {f1 f2 : BFoot} (h1 : r1 m = .ok (p, m1, f1)) (h2 : r2 m1 = .ok (v, m2, f2))
    (hg : g m2 p.toPtr v = .ok (w, m3)) (hc : qchk dm σ t cmp p f1 f2 = false) :
    ∃ fp, qstore dm σ t cmp r1 r2 g m = .ok (w, m3, fp) := by
  simp only [qchk] at hc
  simp only [qstore, h1, h2, hg, hc, bind, Except.bind, lift, Except.mapError, pure,
    Except.pure, ite_false, Bool.false_eq_true]
  exact ⟨_, rfl⟩

/-- A core assignment: the lvalue, the operand, then a step on both. -/
theorem QR.stepA {cmp : Bool} {ce e1 e2 : Expr} {t2 t : CType} {G : Pointer → Value → Act Value}
    {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    {g : Mem → Pointer → SV → Except UB (SV × Mem)}
    (hev : ∀ f m, evalRv ctx env (f + 1) ce m = (do
      let p ← evalLv ctx env f e1
      let v ← evalRv ctx env f e2
      act (G p v)) m)
    (h1 : QL dm ctx env e1 r1) (h2 : QR dm ctx env e2 t2 r2)
    (hg : ∀ p v w m2 m3, Small dm ctx m2 → Fits dm t2 v → g m2 p v = .ok (w, m3) →
      Small dm ctx m3 ∧ Fits dm t w ∧ act (G p (toVal t2 v)) m2 = .ok (toVal t w, m3)) :
    QR dm ctx env ce t (qstore dm σ t cmp r1 r2 g) := by
  refine fun m hm w m' fp hv => ?_
  obtain ⟨p, m1, f1, v, m2, f2, hr1, hr2, hv, -⟩ := qstore_ok hv
  obtain ⟨q, rfl, hm1, N1, hN1⟩ := h1 m hm _ _ _ hr1
  obtain ⟨hf2, hm2, N2, hN2⟩ := h2 m1 hm1 _ _ _ hr2
  obtain ⟨hm3, hfw, hb⟩ := hg q v w m2 m' hm2 hf2 hv
  refine ⟨hfw, hm3, max N1 N2 + 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have hp1 := hN1 f (by omega)
  have hp2 := hN2 f (by omega)
  rw [hev]
  simp [bind, StateT.bind, hp1, Except.bind, hp2, hb]

/-- `QR.stepA` and `QR.stepB` with an operand that is used as a number:
the checks and the memory of `qstore` are the same. -/
theorem qstore_num {t : CType} {cmp : Bool} {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    {g : Mem → Pointer → SV → Except UB (SV × Mem)} {m m' : Mem} {w : SV} {fp : BFoot}
    (h : qstore dm σ t cmp r1 (qnum r2) g m = .ok (w, m', fp)) :
    ∃ fp', qstore dm σ t cmp r1 r2 (fun m p u => u.num.bind (g m p)) m = .ok (w, m', fp') := by
  obtain ⟨p, m1, f1, v, m2, f2, h1, h2, hg, hc, -⟩ := qstore_ok h
  obtain ⟨u, hu, hn⟩ := qnum_ok h2
  exact qstore_of h1 hu (bind_ok.2 ⟨v, hn, hg⟩) hc

/-- A core compound assignment: the lvalue, the operand, a read of the
object, then a step on the three. -/
theorem QR.stepB {α : Type} {cmp : Bool} {ce e1 e2 : Expr} {t2 t : CType} {F : Pointer → Act α}
    {G : Pointer → α → Value → Act Value}
    {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    {g : Mem → Pointer → SV → Except UB (SV × Mem)}
    (hev : ∀ f m, evalRv ctx env (f + 1) ce m = (do
      let p ← evalLv ctx env f e1
      let v ← evalRv ctx env f e2
      let a ← act (F p)
      act (G p a v)) m)
    (h1 : QL dm ctx env e1 r1) (h2 : QR dm ctx env e2 t2 r2)
    (hg : ∀ p v w m2 m3, Small dm ctx m2 → Fits dm t2 v → g m2 p v = .ok (w, m3) →
      ∃ a, act (F p) m2 = .ok (a, m2) ∧
        Small dm ctx m3 ∧ Fits dm t w ∧ act (G p a (toVal t2 v)) m2 = .ok (toVal t w, m3)) :
    QR dm ctx env ce t (qstore dm σ t cmp r1 r2 g) := by
  refine fun m hm w m' fp hv => ?_
  obtain ⟨p, m1, f1, v, m2, f2, hr1, hr2, hv, -⟩ := qstore_ok hv
  obtain ⟨q, rfl, hm1, N1, hN1⟩ := h1 m hm _ _ _ hr1
  obtain ⟨hf2, hm2, N2, hN2⟩ := h2 m1 hm1 _ _ _ hr2
  obtain ⟨a, ha, hm3, hfw, hb⟩ := hg q v w m2 m' hm2 hf2 hv
  refine ⟨hfw, hm3, max N1 N2 + 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have hp1 := hN1 f (by omega)
  have hp2 := hN2 f (by omega)
  rw [hev]
  simp [bind, StateT.bind, hp1, Except.bind, ha, hp2, hb]

theorem QR.assign_int (hs : Sane dm) (hc : ctx.dm = dm) {k : IntKind} {ce1 ce2 : Expr}
    {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} (h1 : QL dm ctx env ce1 r1)
    (h2 : QR dm ctx env ce2 (.int k) r2) :
    QR dm ctx env (.assign (.int k) ce1 ce2) (.int k) (qstore dm σ (.int k) false r1 r2 fun m p v => do
      let m' ← pstore dm σ m (.int k) p v
      let w ← lconv dm σ m' (some (.lv (.int k) {})) (.ptr p)
      pure (w, m')) := by
  refine QR.stepA (fun f m => by rw [evalRv]) h1 h2 fun q v w m2 m3 hm2 hfv hr => ?_
  obtain ⟨m4, hm4, hr⟩ := mbind_ok.1 hr
  obtain ⟨w1, hw1, hr⟩ := mbind_ok.1 hr
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨h1, h2⟩ := assignVal_sv (ctx := ctx) hs hc hfv hm4 ((lconv_int hw1).1 rfl)
  refine ⟨?_, h1, by unfold act; rw [h2]⟩
  cases v with
  | int x => exact hm2.store hm4
  | byte x t => exact hm2.store hm4
  | _ => cases hfv

theorem QR.assign_ptr (hc : ctx.dm = dm) {q : Quals} {t : CType} {ce1 ce2 : Expr}
    {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} (h1 : QL dm ctx env ce1 r1)
    (h2 : QR dm ctx env ce2 (.pointer q t) r2) :
    QR dm ctx env (.assign (.pointer q t) ce1 ce2) (.pointer q t) (qstore dm σ (.pointer q t) false r1 r2 fun m p v => do
      let m' ← pstore dm σ m (.pointer q t) p v
      let w ← lconv dm σ m' (some (.lv (.pointer q t) {})) (.ptr p)
      pure (w, m')) := by
  refine QR.stepA (fun f m => by rw [evalRv]) h1 h2 fun a v w m2 m3 hm2 hfv hr => ?_
  obtain ⟨m4, hm4, hr⟩ := mbind_ok.1 hr
  obtain ⟨w1, hw1, hr⟩ := mbind_ok.1 hr
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨b, rfl⟩ := hfv.ptr
  simp only [lconv, SV.toPtr] at hw1
  simp only [pstore, SV.toPtr] at hm4
  cases hx : readPtr dm m4 a with
  | error u => simp [hx, Functor.map, Except.map] at hw1
  | ok y =>
    simp only [hx, Functor.map, Except.map, Except.ok.injEq] at hw1
    subst hw1
    refine ⟨hm2.store hm4, trivial, ?_⟩
    unfold readPtr at hx
    cases h3 : m4.loadBytes a dm.sizeofPointer dm.sizeofPointer with
    | error u => simp [h3, bind, Except.bind] at hx
    | ok bs =>
      simp only [h3, bind, Except.bind] at hx
      ev_simp [toVal, SV.toPtr, assignVal, storeVal, loadVal, Interp.sizeAlignOf,
        sizeAlign, hc, hm4, h3, hx, set, StateT.set, MonadStateOf.set]

theorem QR.assign_flt (hs : PSane dm) (hc : ctx.dm = dm) {k : FloatKind} (hk : fragFlt k = true)
    {ce1 ce2 : Expr} {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} (h1 : QL dm ctx env ce1 r1)
    (h2 : QR dm ctx env ce2 (.float k) r2) :
    QR dm ctx env (.assign (.float k) ce1 ce2) (.float k) (qstore dm σ (.float k) false r1 r2 fun m p v => do
      let m' ← pstore dm σ m (.float k) p v
      let w ← lconv dm σ m' (some (.lv (.float k) {})) (.ptr p)
      pure (w, m')) := by
  refine QR.stepA (fun f m => by rw [evalRv]) h1 h2 fun a v w m2 m3 hm2 hfv hr => ?_
  obtain ⟨m4, hm4, hr⟩ := mbind_ok.1 hr
  obtain ⟨w1, hw1, hr⟩ := mbind_ok.1 hr
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨b, rfl, hb⟩ := hfv.flt
  simp only [lconv, SV.toPtr] at hw1
  simp only [pstore, SV.toBits] at hm4
  cases hx : readFlt m4 k a with
  | error u => simp [hx, Functor.map, Except.map] at hw1
  | ok y =>
    simp only [hx, Functor.map, Except.map, Except.ok.injEq] at hw1
    subst hw1
    obtain ⟨h3, h4⟩ := loadVal_flt (ctx := ctx) hs hc hk hx
    refine ⟨hm2.store hm4, ⟨rfl, h4⟩, ?_⟩
    ev_simp [toVal, SV.toBits, assignVal, storeVal_flt hs hc hk hb hm4, h3]

theorem QR.assign_agg {k : CompositeKind} {tag : String} {n a : Nat} (hc : ctx.dm = dm)
    (hsz : sizeAlign dm σ.tags (.composite k tag) = some (n, a)) (hte : TExt σ.tags ctx.tenv)
    {ce1 ce2 : Expr} {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} (h1 : QL dm ctx env ce1 r1)
    (h2 : QR dm ctx env ce2 (.composite k tag) r2) :
    QR dm ctx env (.assign (.composite k tag) ce1 ce2) (.composite k tag)
      (qstore dm σ (.composite k tag) false r1 r2 fun m p v => do
        let m' ← pstore dm σ m (.composite k tag) p v
        let w ← lconv dm σ m' (some (.lv (.composite k tag) {})) (.ptr p)
        pure (w, m')) := by
  refine QR.stepA (fun f m => by rw [evalRv]) h1 h2 fun q v w m2 m3 hm2 hfv hr => ?_
  obtain ⟨m4, hm4, hr⟩ := mbind_ok.1 hr
  obtain ⟨w1, hw1, hr⟩ := mbind_ok.1 hr
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  cases v with
  | int _ | byte _ _ | ptr _ | flt _ _ => cases hfv
  | agg bs =>
  simp only [pstore, hsz] at hm4
  split at hm4
  · rename_i hlen
    simp only [lconv, hsz, SV.toPtr] at hw1
    cases hx : m4.loadBytes q n a with
    | error u => simp [hx, Functor.map, Except.map] at hw1
    | ok bs' =>
      simp only [hx, Functor.map, Except.map, Except.ok.injEq] at hw1
      subst hw1
      refine ⟨hm2.store hm4, trivial, ?_⟩
      have hsz' : sizeAlign ctx.dm ctx.tenv (.composite k tag) = some (n, a) := by
        rw [hc]; exact sizeAlign_ext hte _ hsz
      ev_simp [toVal, assignVal, storeVal, loadVal, Interp.sizeAlignOf, hsz', hlen, hm4,
        hx, set, StateT.set, MonadStateOf.set]
  · cases hm4

theorem QR.assignOp (hs : Sane dm) (hc : ctx.dm = dm) {lk ck kr : IntKind}
    {op : DataModel.ArithOp} {post : Bool} {ce1 ce2 : Expr}
    {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    (h1 : QL dm ctx env ce1 r1) (h2 : QR dm ctx env ce2 (.int kr) r2)
    (hk : op.isShift = false → kr = ck) (hck : ck.isChar = false := by nchar)
    (hkr : kr.isChar = false := by nchar) :
    QR dm ctx env (.assignOp lk op ck post ce1 ce2) (.int lk) (qstore dm σ (.int lk) true r1 r2 fun m2 p v => do
      let old ← readSV dm m2 lk p
      let _ ← old.num
      let res ← dm.arith op ck (dm.convert ck old.toInt) v.toInt
      let m' ← writeInt dm m2 lk p (dm.convert lk res)
      pure (if post then old else .int (dm.convert lk res), m')) := by
  refine QR.stepB (fun f m => by rw [evalRv]) h1 h2 fun q v w m2 m3 hm2 hfv hr => ?_
  obtain ⟨old, hold, hr⟩ := mbind_ok.1 hr
  obtain ⟨n, hn, hr⟩ := mbind_ok.1 hr
  obtain ⟨res, hres, hr⟩ := mbind_ok.1 hr
  obtain ⟨m4, hm4, hr⟩ := mbind_ok.1 hr
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨x, rfl, hx⟩ := hfv.int hkr
  obtain ⟨hfo, hld⟩ := loadVal_sv (ctx := ctx) hs hc hold
  obtain ⟨g1, g2⟩ := assignOpVal_sv (ctx := ctx) (post := post) hs hc hck hk hfo hn hres hm4
  exact ⟨_, by unfold act; rw [hld], hm2.store hm4, g1, by unfold act; rw [toVal_int]; rw [SV.toInt_int] at g2; rw [g2]⟩

theorem QR.ptrAssignAdd (hc : ctx.dm = dm) {q : Quals} {t : CType} {k : IntKind} {a : Nat}
    {post : Bool} (hsz : sizeAlign ctx.dm ctx.tenv t = some (szOf dm σ.tags t, a))
    {ce1 ce2 : Expr} {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} (h1 : QL dm ctx env ce1 r1)
    (h2 : QR dm ctx env ce2 (.int k) r2) :
    QR dm ctx env (.ptrAssignAdd t post ce1 ce2) (.pointer q t) (qstore dm σ (.pointer q t) true r1 (qnum r2) fun m2 p v => do
      let old ← readPtr dm m2 p
      let new ← m2.move (8 * dm.sizeofPointer) old v.toInt (szOf dm σ.tags t)
      let m' ← pstore dm σ m2 (.pointer q t) p (.ptr new)
      pure (.ptr (if post then old else new), m')) := by
  refine (QR.stepB (cmp := true) (g := fun m2 p u => u.num.bind fun v => do
      let old ← readPtr dm m2 p
      let new ← m2.move (8 * dm.sizeofPointer) old v.toInt (szOf dm σ.tags t)
      let m' ← pstore dm σ m2 (.pointer q t) p (.ptr new)
      pure (.ptr (if post then old else new), m')) (fun f m => by rw [evalRv]) h1 h2
    fun b u w m2 m3 hm2 hfv hr => ?_).mono fun m _ w m' fp hw => qstore_num hw
  obtain ⟨v, hn, hr⟩ := bind_ok.1 hr
  obtain ⟨old, hold, hr⟩ := mbind_ok.1 hr
  obtain ⟨new, hnew, hr⟩ := mbind_ok.1 hr
  obtain ⟨m4, hm4, hr⟩ := mbind_ok.1 hr
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨y, rfl, -, -, hy, -⟩ := hfv.num hn
  have hsz' : sizeAlign dm ctx.tenv t = some (szOf dm σ.tags t, a) := by rw [hc] at hsz; exact hsz
  simp only [SV.toInt_int] at hnew
  simp only [pstore, SV.toPtr] at hm4
  unfold readPtr at hold
  cases h3 : m2.loadBytes b dm.sizeofPointer dm.sizeofPointer with
  | error u => simp [h3, bind, Except.bind] at hold
  | ok bs =>
    simp only [h3, bind, Except.bind] at hold
    refine ⟨old, by ev_simp [Interp.loadPtr, Interp.loadVal, Interp.sizeAlignOf, sizeAlign, hc,
      h3, hold, Interp.asPtr], hm2.store hm4, trivial, ?_⟩
    ev_simp [toVal_ptr, SV.toPtr, Compiler.Kit.asInt_num hy, Interp.asPtr,
      Interp.ptrAssignAddVal, Interp.sizeAlignOf, hsz', hnew, Interp.storeVal, sizeAlign, hc,
      hm4, set, StateT.set, MonadStateOf.set]

theorem QR.ptrAssignSub (hs : PSane dm) (hc : ctx.dm = dm) {q : Quals} {t : CType}
    {k : IntKind} {a : Nat} {post : Bool}
    (hsz : sizeAlign ctx.dm ctx.tenv t = some (szOf dm σ.tags t, a)) (hpos : 0 < szOf dm σ.tags t)
    {ce1 : Expr} {v2 : EV} {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} (ht : v2.t = .int k)
    (h1 : QL dm ctx env ce1 r1) (h2 : QR dm ctx env v2.e (.int k) r2) :
    QR dm ctx env (.ptrAssignAdd t post ce1 (.unop .neg (pdKind dm) (Elab.toKind (pdKind dm) v2)))
      (.pointer q t) (qstore dm σ (.pointer q t) true r1 (qnum r2) fun m2 p v => do
        let old ← readPtr dm m2 p
        let new ← m2.move (8 * dm.sizeofPointer) old (-v.toInt) (szOf dm σ.tags t)
        let m' ← pstore dm σ m2 (.pointer q t) p (.ptr new)
        pure (.ptr (if post then old else new), m')) := by
  refine (QR.ptrAssignAdd (q := q) (post := post) hc hsz h1
    (QR.neg hs.sane hc (QR.toKind hs.sane hc ht h2))).mono fun m hm x m' fp hx => ?_
  obtain ⟨p, m1, f1, w, m2, f2, hp, hw, hx, hck, -⟩ := qstore_ok hx
  have hx0 := hx
  obtain ⟨old, hold, hx⟩ := mbind_ok.1 hx
  obtain ⟨new, hnew, hx⟩ := mbind_ok.1 hx
  obtain ⟨u, hu, -⟩ := qnum_ok hw
  have hm2 : Small dm ctx m2 := h2.small (h1.small hm hp) hu
  obtain ⟨b1, b2⟩ := move_bound hs hm2 hpos hnew
  have hsg := hs.signed
  have hwd := hs.sane.width (pdKind dm)
  have hr : dm.inRange (pdKind dm) w.toInt := by
    unfold DataModel.inRange DataModel.minValue DataModel.maxValue
    unfold DataModel.maxValue at b1 b2
    simp only [hsg, ite_true] at b1 b2 ⊢
    omega
  have hr' : dm.inRange (pdKind dm) (-w.toInt) := by
    unfold DataModel.inRange DataModel.minValue DataModel.maxValue
    unfold DataModel.maxValue at b1 b2
    simp only [hsg, ite_true] at b1 b2 ⊢
    omega
  have hng : dm.neg (pdKind dm) w.toInt = .ok (-w.toInt) := by
    simp [DataModel.neg, DataModel.wrapOrOverflow, hsg, hr']
  refine qstore_of hp (qnum_of (qmap_of (w := .int (-w.toInt)) (qmap_of hw rfl) ?_) rfl) ?_ hck
  · simp [SV.toInt_int, dm.convert_of_inRange _ _ hwd hr, hng, Except.map]
  · simpa [SV.toInt_int] using hx0

theorem fbinCl_wf {E : TypeEnv} {op : Ast.BinOp} {k : FloatKind} {c : Cl} (hk : fragFlt k = true)
    (h : fbinCl op k = some c) : c.WF E := by
  unfold fbinCl at h
  split at h
  · split at h
    · cases h; exact hk
    · cases h
  · cases h; rfl
  · cases h

/-- The type of the parameter for the arguments after the named ones is one
of the fragment. -/
theorem objTy_argsTy (E : TypeEnv) : objTy E argsTy = true := by simp [objTy, argsTy]

mutual
theorem qty_wf : ∀ (e : Ast.Expr) {c : Cl}, qty dm σ e = some c → c.WFx σ.tags
  | .const (.int v k), c, h | .const (.char v k), c, h => by
    simp only [qty] at h
    split at h
    · cases h; rfl
    · cases h
  | .ident x, c, h => by
    rcases hr : reserved x with _ | _
    rotate_left
    · rw [(qty_reserved dm σ hr h).1]; rfl
    simp only [qty, hr, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · split at h
      · rename_i ho; cases h; exact .of ho
      · cases h
    · split at h
      · cases h; rfl
      · cases h
    · split at h
      · cases h; assumption
      · cases h
    · cases h
  | .paren e, c, h => qty_wf e h
  | .unary op e, c, h => by
    simp only [qty] at h
    split at h
    · rename_i ce he
      split at h
      · split at h
        · rename_i t q
          split at h
          · cases h
          rename_i hfx
          cases h
          have := (qty_wf e he).obj (by simpa using hfx)
          simp [Cl.WFx, objTy, this]
        · split at h
          · cases h; exact qty_wf e he
          · cases h
      · split at h
        · split at h
          · split at h
            · rename_i ho
              cases h
              rw [Bool.and_eq_true, Bool.and_eq_true, opTy, Bool.or_comm] at ho
              exact ho.1
            · split at h
              · rename_i ho
                cases h
                exact objTy_ptr.2 (.inr ⟨rfl, ho⟩)
              · cases h
          · cases h
        · split at h
          · split at h
            · cases h; rfl
            · split at h
              · cases h; rfl
              · cases h
          · split at h
            · rename_i hvt _
              cases h
              have := (qty_wf e he).vt
              rw [hvt] at this
              exact this
            · split at h
              · cases h; rfl
              · cases h
          · split at h
            · cases h; rfl
            · cases h
          · cases h
    · cases h
  | .index a i, c, h => by
    simp only [qty] at h
    split at h
    · split at h
      · split at h
        · rename_i ho; cases h; exact .of (Bool.and_eq_true_iff.1 ho).1
        · cases h
      · split at h
        · rename_i ho; cases h; exact .of (Bool.and_eq_true_iff.1 ho).1
        · cases h
      · cases h
    · cases h
  | .binary op a b, c, h => by
    simp only [qty] at h
    split at h
    · rename_i ca cb ha hb
      have wa := (qty_wf a ha).vt
      have wb := (qty_wf b hb).vt
      split at h
      · cases h; rfl
      split at h
      · split at h <;> cases h <;> rfl
      · rename_i ka kb h1 h2
        rw [h1] at wa
        rw [h2] at wb
        refine (fbinCl_wf ?_ h).x
        cases ka <;> cases kb <;> first | rfl | (cases wa; done) | (cases wb; done)
      · rename_i ka _ h1 h2
        rw [h1] at wa
        exact (fbinCl_wf wa h).x
      · rename_i _ kb h1 h2
        rw [h2] at wb
        exact (fbinCl_wf wb h).x
      · rename_i q t h1 h2
        split at h
        · split at h
          · cases h; rw [h1] at wa; exact wa
          · cases h
        · split at h
          · cases h; rfl
          · cases h
      · rename_i q t h1 h2
        split at h
        · split at h
          · cases h; rw [h2] at wb; exact wb
          · cases h
        · split at h
          · cases h; rfl
          · cases h
      · split at h
        · split at h
          · cases h; rfl
          · cases h
        · split at h
          · split at h
            · cases h; rfl
            · cases h
          · split at h
            · cases h; rfl
            · cases h
      · cases h
    · cases h
  | .cond c a b, c', h => by
    simp only [qty] at h
    split at h
    · rename_i ca' cb' hpa hpb
      have wa := (qty_wf a hpa).vt
      have wb := (qty_wf b hpb).vt
      split at h
      · cases h; rfl
      · rename_i hva hvb
        rw [hva] at wa
        rw [hvb] at wb
        split at h
        · rename_i hff
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hff
          rcases hff with hff | rfl
          rotate_left
          · simp only [condPtr, ↓reduceIte, Option.map_some, Option.some.injEq] at h
            subst h
            have nf : ∀ {t : CType}, (t = .void ∨ opTy σ.tags t = true) → fnTy σ.tags t = true →
                False := by
              intro t h1 h2
              rcases h1 with rfl | h1
              · simp [fnTy] at h2
              · have h1 := opTy_funTy h1
                obtain ⟨_, _, _, rfl, -⟩ := fnTy_fun h2
                cases h1
            rcases objTy_ptr.1 wa with h1 | ⟨rfl, h1⟩ <;>
              rcases objTy_ptr.1 wb with h2 | ⟨rfl, h2⟩
            · exact objTy_ptr.2 (.inl h1)
            · exact (nf h1 h2).elim
            · exact (nf h2 h1).elim
            · exact objTy_ptr.2 (.inr ⟨rfl, h1⟩)
          replace wa := objTy_ptr_old wa hff.1
          replace wb := objTy_ptr_old wb hff.2
          simp only [condPtr] at h
          split at h
          · cases h
            exact objTy_ptr.2 (.inl (by simpa using wa))
          · split at h <;> (try split at h) <;> cases h <;> first
              | exact objTy_ptr.2 (.inl (by simpa using wa))
              | exact objTy_ptr.2 (.inl (by simpa using wb))
              | exact objTy_ptr.2 (.inl (.inl rfl))
        · split at h
          · cases h; exact wb
          · split at h
            · cases h; exact wa
            · cases h
      · split at h
        · cases h
          rename_i hva _ _
          show objTy σ.tags _ = true
          rw [← hva]
          exact wa
        · cases h
      · split at h
        · cases h
          rename_i hvb _
          show objTy σ.tags _ = true
          rw [← hvb]
          exact wb
        · cases h
      · rename_i hva _
        split at h
        · cases h
          show objTy σ.tags _ = true
          rw [← hva]
          exact wa
        · cases h
      · rename_i ka kb _ h1 h2
        rw [h1] at wa
        rw [h2] at wb
        cases h
        show fragFlt (fcommon ka kb) = true
        cases ka <;> cases kb <;> first | rfl | (cases wa; done) | (cases wb; done)
      · rename_i ka _ _ h1 h2
        rw [h1] at wa
        cases h
        exact wa
      · rename_i _ kb _ h1 h2
        rw [h2] at wb
        cases h
        exact wb
      · cases h
    · cases h
  | .comma a b, c, h => by
    rw [qty_comma] at h
    split at h
    · rename_i ca cb ha hb
      cases h
      exact (qty_wf b hb).vt
    · cases h
  | .member e arrow f, c, h => by
    simp only [qty] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (rename_i ho; cases h; first
        | rfl
        | exact .of (Bool.and_eq_true_iff.1 ho).1
        | exact ⟨by simp [flexTy, (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ho).1).1],
            (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ho).1).2⟩)
      | (rcases rvCl_some _ _ h with ⟨o, t, hr, rfl⟩ | ⟨-, b, -, rfl⟩
         · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ho, _⟩ := rvMem_some _ _ hr
           exact ho
         · rfl)
  | .assign op l r, c, h => by
    have wl : ∀ {t q}, qty dm σ l = some (.lv t q) → (flexTy σ.tags t || objTy σ.tags t) = true :=
      fun hl => (qty_wf l hl).1
    simp only [qty] at h
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; first | rfl | exact wl ‹_›)
  | .prefix _ l, c, h => by
    simp only [qty] at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · rename_i hl
      split at h
      · cases h; exact (qty_wf l hl).1
      · cases h
    · rename_i hl
      split at h
      · cases h; exact (qty_wf l hl).1
      · cases h
    · split at h
      · cases h; rfl
      · cases h
  | .postfix _ l, c, h => by
    simp only [qty] at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · rename_i hl
      split at h
      · cases h; exact (qty_wf l hl).1
      · cases h
    · rename_i hl
      split at h
      · cases h; exact (qty_wf l hl).1
      · cases h
    · split at h
      · cases h; rfl
      · cases h
  | .call f args, c, h => by
    simp only [qty, callCl] at h
    repeat' split at h
    all_goals first | (cases h; done) | skip
    all_goals
      rename_i hr
      cases h
      simp only [Bool.and_eq_true] at hr
      first | exact hr.1.1.2 | exact hr.1.2
  | .sizeofE _, _, h | .sizeofT _, _, h | .alignofT _, _, h => by
    simp only [qty] at h
    repeat' split at h
    all_goals first | (cases h; done) | (rw [(szCl_some dm h).1]; rfl)
  | .compound (.mk _ _) _ _, _, h => by
    simp only [qty] at h
    repeat' split at h
    all_goals first | (cases h; done) | skip
    rename_i ho
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ho
    cases h
    exact Cl.WF.x (c := .lv _ _) ⟨ho.1.1, ho.1.2⟩
  | .trailing _ _, c, h => by
    simp only [qty] at h
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; exact objTy_argsTy σ.tags)
  | .string tk, c, h => by
    obtain ⟨k, vs, rfl⟩ := qty_string dm σ h
    simp only [qty] at h
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; exact Cl.WF.x (c := .lv _ _) ⟨‹_›, rfl⟩)
  | .generic c0 as, _, h => by
    simp only [qty] at h
    repeat' split at h
    all_goals first | (cases h; done) | skip
    rename_i e ce hsel _
    cases h
    obtain ⟨i, -, hi⟩ := Option.bind_eq_some_iff.1 hsel
    exact qtyGen_wf as (List.mem_of_getElem? hi)
  | .cast tn e, c, h => by
    simp only [qty, castCl] at h
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; first | rfl | assumption)
  | .const (.float sp), c, h => by
    simp only [qty] at h
    split at h
    · rename_i hf
      cases h
      exact fltConst_frag hf
    · cases h
  | .const (.kw _), _, h | .const (.ident _), _, h
  | .const (.str ..), _, h | .const (.punct _), _, h => by simp [qty] at h

/-- `qty_wf` for the expressions of generic associations. -/
theorem qtyGen_wf : ∀ (as : List Ast.GenericAssoc) {e : Ast.Expr} {c : Cl},
    (e, some c) ∈ qtyGen dm σ as → c.WFx σ.tags
  | [], _, _, h => by simp [qtyGen] at h
  | .mk _ e' :: as, e, c, h => by
    simp only [qtyGen, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨-, h⟩ | h
    · exact qty_wf e' h.symm
    · exact qtyGen_wf as h
end

theorem qmap_qmap (r : Mem → Except Err (SV × Mem × BFoot)) (c : SV → SV)
    (g : Mem → SV → Except UB SV) :
    qmap (qmap r fun _ v => .ok (c v)) g = qmap r (fun m v => g m (c v)) := by
  funext m
  unfold qmap
  cases h : r m with
  | error e => simp [bind, Except.bind]
  | ok x => obtain ⟨v, m1, f⟩ := x; simp [bind, Except.bind, lift, Except.mapError, pure, Except.pure]

theorem qbin_qmap (r1 r2 : Mem → Except Err (SV × Mem × BFoot)) (c1 c2 : SV → SV)
    (g : Mem → SV → SV → Except UB SV) :
    qbin (qmap r1 fun _ v => .ok (c1 v)) (qmap r2 fun _ v => .ok (c2 v)) g =
      qbin r1 r2 (fun m v1 v2 => g m (c1 v1) (c2 v2)) := by
  funext m
  unfold qbin qmap
  cases h1 : r1 m with
  | error e => simp [bind, Except.bind]
  | ok x =>
    obtain ⟨v1, m1, f1⟩ := x
    cases h2 : r2 m1 with
    | error e => simp [h2, bind, Except.bind, lift, Except.mapError, pure, Except.pure]
    | ok y =>
      obtain ⟨v2, m2, f2⟩ := y
      simp [h2, bind, Except.bind, lift, Except.mapError, pure, Except.pure]

theorem qstore_qmap (t : CType) (cmp : Bool) (r1 r2 : Mem → Except Err (SV × Mem × BFoot))
    (c : SV → SV) (g : Mem → Pointer → SV → Except UB (SV × Mem)) :
    qstore dm σ t cmp r1 (qmap r2 fun _ v => .ok (c v)) g =
      qstore dm σ t cmp r1 r2 (fun m2 p v => g m2 p (c v)) := by
  funext m
  unfold qstore qmap
  cases h1 : r1 m with
  | error e => simp [bind, Except.bind]
  | ok x =>
    obtain ⟨v1, m1, f1⟩ := x
    cases h2 : r2 m1 with
    | error e => simp [h2, bind, Except.bind]
    | ok y =>
      obtain ⟨v2, m2, f2⟩ := y
      simp [h2, bind, Except.bind, lift, Except.mapError, pure, Except.pure]

theorem qmap_pure (r : Mem → Except Err (SV × Mem × BFoot)) :
    qmap r (fun _ v => pure v) = r := by
  funext m
  unfold qmap
  cases h : r m with
  | error e => simp [bind, Except.bind]
  | ok x => obtain ⟨v, m1, f⟩ := x; simp [bind, Except.bind, lift, Except.mapError, pure, Except.pure]

theorem qbin_qmap2 (r1 r2 : Mem → Except Err (SV × Mem × BFoot)) (c2 : SV → SV)
    (g : Mem → SV → SV → Except UB SV) :
    qbin r1 (qmap r2 fun _ v => .ok (c2 v)) g = qbin r1 r2 (fun m v1 v2 => g m v1 (c2 v2)) := by
  have := qbin_qmap r1 r2 id c2 g
  simp only [id] at this
  rw [← this]
  congr 1
  exact (qmap_pure r1).symm

theorem qbin_qmap1 (r1 r2 : Mem → Except Err (SV × Mem × BFoot)) (c1 : SV → SV)
    (g : Mem → SV → SV → Except UB SV) :
    qbin (qmap r1 fun _ v => .ok (c1 v)) r2 g = qbin r1 r2 (fun m v1 v2 => g m (c1 v1) v2) := by
  have := qbin_qmap r1 r2 c1 id g
  simp only [id] at this
  rw [← this]
  congr 1
  exact (qmap_pure r2).symm

/-- The type name `void` names `void` (§6.7.2p2, §6.7.7). -/
theorem elabTypeName_void {n : Nat} {tn : Ast.TypeName} {s s' : Elab.St} {qt : QType}
    (hv : voidName tn = true) (h : elabTypeName n tn s = .ok (qt, s')) :
    s' = s ∧ qt.ty = .void := by
  obtain ⟨specs, ⟨ptrs, d⟩⟩ := tn
  have e1 : specs = [.prim "void"] ∧ ptrs = [] ∧ d = .none := by
    unfold voidName at hv
    split at hv
    · rename_i h'; cases h'; exact ⟨rfl, rfl, rfl⟩
    · cases hv
  obtain ⟨rfl, rfl, rfl⟩ := e1
  cases n with
  | zero => rw [elabTypeName] at h; exact absurd h err_ok
  | succ n =>
  rw [elabTypeName] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rcases h1 : elabSpecs n [.prim "void"] s with _ | ⟨info, s1⟩ <;> simp only [h1] at h
  · cases h
  have hsp : s1 = s ∧ info = { ty := { ty := .void } } := by
    cases n with
    | zero => rw [elabSpecs] at h1; exact absurd h1 err_ok
    | succ n =>
    rw [elabSpecs] at h1
    simp only [bind, StateT.bind, Except.bind] at h1
    rw [forIn_yield _ _ specStep] at h1
    · rw [specStep_fold [.prim "void"] (ks := ["void"]) (c := {}) _ _ _ _ rfl] at h1
      have ht : (({} : PrimCount).add "void").type = .ok .void := rfl
      have hz : (({} : PrimCount).add "void").total ≠ 0 := by decide
      simp [ht, hz, pure, StateT.pure, Except.pure] at h1
      exact ⟨h1.2.symm, h1.1.symm⟩
    · intro x hx b s
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      rfl
  obtain ⟨e1, rfl⟩ := hsp
  subst s1
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, StateT.bind] at h
  rcases h2 : elabDeclarator n { ty := .void } (.mk [] .none) s with _ | ⟨di, s2⟩ <;>
    simp only [h2] at h
  · cases h
  obtain ⟨rfl, rfl⟩ := elabDeclarator_none rfl h2
  simp only [pure, StateT.pure, Except.pure] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- Whether a core expression is the null pointer of type `void *`
(§6.3.2.3p3). -/
def isNullVoidE : Expr → Bool
  | .nullPtr t => t == .pointer {} .void
  | _ => false

/-- The elaborator knows the address of the object that a value of a
structure or union type, which it gives for `e`, is the value of
(`Elab.valAddr`), where `e` is no call (`aggE`), and reads a bit-field of it
from the object that it is assigned to, where it is (`asgE`, `Elab.adRead`). -/
def aggOk (e : Ast.Expr) (v : EV) : Bool :=
  match v.t with
  | .composite k tag => (!aggE e || (valAddr k tag v.e).isSome) && (!asgE e || ((valAddr k tag v.e).bind (adRead id)).isSome)
  | _ => true

mutual
/-- Whether `lvRead` gives an expression does not depend on what is read. -/
theorem lvRead_isSome (rd rd' : Expr → Expr) : ∀ (e : Expr), (lvRead rd e).isSome = (lvRead rd' e).isSome
  | .var _ => rfl
  | .member e k tag f => by simp only [lvRead]; exact lvRead_isSome _ _ e
  | .deref a => by simp only [lvRead]; exact adRead_isSome _ _ a
  | .intConst .. | .nullPtr .. | .addrOf .. | .decay .. | .funcAddr .. | .unop .. | .lnot .. | .cast ..
  | .binop .. | .cmp .. | .ptrCmp .. | .ptrAdd .. | .ptrDiff .. | .logAnd .. | .logOr .. | .assignOp ..
  | .ptrAssignAdd .. | .vload .. | .vstore .. | .call .. | .load .. | .assign .. | .comma .. | .cond .. => rfl

theorem adRead_isSome (rd rd' : Expr → Expr) : ∀ (e : Expr), (adRead rd e).isSome = (adRead rd' e).isSome
  | .addrOf e => by simp only [adRead]; exact lvRead_isSome _ _ e
  | .comma a b => by simp only [adRead, Option.isSome_map, adRead_isSome rd rd' b]
  | .cond c a b => by
    have h1 := adRead_isSome rd rd' a
    have h2 := adRead_isSome rd rd' b
    simp only [adRead]
    revert h1 h2
    generalize adRead rd a = a1
    generalize adRead rd' a = a2
    generalize adRead rd b = b1
    generalize adRead rd' b = b2
    intro h1 h2
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all
  | .intConst .. | .nullPtr .. | .var .. | .deref .. | .member .. | .decay .. | .funcAddr .. | .unop .. | .lnot ..
  | .cast .. | .binop .. | .cmp .. | .ptrCmp .. | .ptrAdd .. | .ptrDiff .. | .logAnd .. | .logOr .. | .assignOp ..
  | .ptrAssignAdd .. | .vload .. | .vstore .. | .call .. | .load .. | .assign .. => rfl
end

/-- An object that the program names, or a member of one, is read as it is. -/
theorem simpleLv_lvRead : ∀ {e : Expr}, simpleLv e = true → ∀ rd, (lvRead rd e).isSome = true
  | .var _, _, _ => rfl
  | .member e _ _ _, h, _ => by simp only [lvRead]; exact simpleLv_lvRead (e := e) (by simpa [simpleLv] using h) _
  | .intConst .., h, _ | .nullPtr .., h, _ | .addrOf .., h, _ | .decay .., h, _ | .funcAddr .., h, _
  | .unop .., h, _ | .lnot .., h, _ | .cast .., h, _ | .binop .., h, _ | .cmp .., h, _ | .ptrCmp .., h, _
  | .ptrAdd .., h, _ | .ptrDiff .., h, _ | .logAnd .., h, _ | .logOr .., h, _ | .assignOp .., h, _
  | .ptrAssignAdd .., h, _ | .vload .., h, _ | .vstore .., h, _ | .call .., h, _ | .load .., h, _
  | .assign .., h, _ | .comma .., h, _ | .cond .., h, _ | .deref .., h, _ => by simp [simpleLv] at h

/-- A value the elaborator gives for the expression `e` and marks as a
null pointer constant of type `void *` (`nullVoid`, §6.3.2.3p3) has that
type, is the null pointer of it, and `e` is a cast (`castE`). And a value of
a structure or union type is that of an object of which the elaborator knows
the address (`Elab.valAddr`), where `e` is no call (`aggE`). -/
def NVOk (e : Ast.Expr) (v : EV) : Bool :=
  (!v.nullVoid || (v.t == .pointer {} .void && isNullVoidE v.e && castE e)) && aggOk e v

theorem NVOk.int {e : Ast.Expr} {v : EV} {k : IntKind} (h : NVOk e v = true)
    (ht : v.t = .int k) : v.nullVoid = false := by
  simp only [NVOk, ht, Bool.and_eq_true] at h
  simpa using h.1

theorem NVOk.null {e : Ast.Expr} {v : EV} (h : NVOk e v = true) (hn : v.nullVoid = true) :
    v.t = .pointer {} .void ∧ v.e = .nullPtr (.pointer {} .void) := by
  simp only [NVOk, hn, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
  replace h := h.1
  refine ⟨h.1.1, ?_⟩
  have h2 := h.1.2
  generalize v.e = x at h2 ⊢
  cases x <;> simp_all [isNullVoidE]

theorem NVOk.cast {e : Ast.Expr} {v : EV} (h : NVOk e v = true) (hc : castE e = false) :
    v.nullVoid = false := by
  simp only [NVOk, hc, Bool.and_eq_true] at h
  simpa using h.1

/-- The address of the object a value of a structure or union type is the
value of (`aggOk`). -/
theorem NVOk.agg {e : Ast.Expr} {v : EV} {k : CompositeKind} {tag : String}
    (h : NVOk e v = true) (ht : v.t = .composite k tag) (ha : aggE e = true) :
    ∃ a, valAddr k tag v.e = some a := by
  simp only [NVOk, aggOk, ht, ha, Bool.and_eq_true, Bool.not_true, Bool.false_or] at h
  exact Option.isSome_iff_exists.1 h.2.1

/-- What reads the object that a value is assigned to (`aggOk`). -/
theorem NVOk.asg {e : Ast.Expr} {v : EV} {k : CompositeKind} {tag : String}
    (h : NVOk e v = true) (ht : v.t = .composite k tag) (ha : asgE e = true) :
    ∃ a, valAddr k tag v.e = some a ∧ ∀ rd, (adRead rd a).isSome = true := by
  simp only [NVOk, aggOk, ht, ha, Bool.and_eq_true, Bool.not_true, Bool.false_or] at h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h.2.2
  obtain ⟨a, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
  exact ⟨a, h1, fun rd => by rw [← adRead_isSome id rd, h2]; rfl⟩

/-- An lvalue is no value of an assignment (§6.5.16p3). -/
theorem qty_lv_asgE : ∀ (e : Ast.Expr) {t : CType} {q : Qual}, qty dm σ e = some (.lv t q) → asgE e = false
  | .paren e, _, _, h => by simp only [qty] at h; exact qty_lv_asgE e h
  | .cond c a b, _, _, h => by
    simp only [qty] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (obtain ⟨x, -, h⟩ := Option.map_eq_some_iff.1 h; cases h)
  | .comma a b, _, _, h => by
    rw [qty_comma] at h
    repeat' split at h
    all_goals cases h
  | .assign op l r, _, _, h => by
    simp only [qty] at h
    repeat' split at h
    all_goals cases h
  | .ident _, _, _, _ | .const _, _, _, _ | .string _, _, _, _ | .unary .., _, _, _ | .binary .., _, _, _
  | .index .., _, _, _ | .postfix .., _, _, _ | .prefix .., _, _, _ | .cast .., _, _, _ | .sizeofE _, _, _, _
  | .sizeofT _, _, _, _ | .alignofT _, _, _, _ | .generic .., _, _, _ | .trailing .., _, _, _
  | .compound .., _, _, _ | .member _ true _, _, _, _ | .call .., _, _, _ => rfl
  | .member e false f, _, _, h => by
    simp only [qty] at h
    split at h
    · rename_i c hc
      cases c with
      | lv t q => simp only [asgE]; exact qty_lv_asgE e hc
      | rv t => simp [Cl.base, rvCl_notlv] at h
    · cases h

/-- A value of a type that is no structure or union type, and that is not
marked as a null pointer constant. -/
theorem NVOk.ofT {e : Ast.Expr} {v : EV} {t : CType} (hn : v.nullVoid = false) (ht : v.t = t)
    (hc : compTy t = false) : NVOk e v = true := by
  subst ht
  unfold NVOk aggOk
  cases h : v.t <;> simp_all [compTy]

/-- `e, b` has the value of `b` (§6.5.17p2). -/
theorem aggOk_comma {a b : Ast.Expr} {v : EV} {ea : Expr} (h : NVOk b v = true) :
    aggOk (.comma a b) { e := .comma ea v.e, t := v.t } = true := by
  simp only [NVOk, Bool.and_eq_true] at h
  replace h := h.2
  unfold aggOk at h ⊢
  cases hv : v.t with
  | composite k tag =>
    simp only [hv, Bool.and_eq_true] at h ⊢
    simp only [aggE, asgE, valAddr]
    revert h
    cases valAddr k tag v.e with
    | none => simp
    | some a => simp [adRead]
  | _ => rfl

/-- `c ? a : b` has the value of `a` or `b` (§6.5.15p4). -/
theorem aggOk_cond {c a b : Ast.Expr} {va vb : EV} {k : CompositeKind} {tag : String} {ec : Expr}
    (ha : NVOk a va = true) (ta : va.t = .composite k tag) (hb : NVOk b vb = true)
    (tb : vb.t = .composite k tag) :
    aggOk (.cond c a b) { e := .cond ec va.e vb.e, t := .composite k tag } = true := by
  simp only [aggOk, aggE, asgE, Bool.and_eq_true]
  constructor
  · cases h1 : aggE a
    · simp
    cases h2 : aggE b
    · simp
    obtain ⟨x, hx⟩ := NVOk.agg ha ta h1
    obtain ⟨y, hy⟩ := NVOk.agg hb tb h2
    simp [valAddr, hx, hy]
  · cases h1 : asgE a
    · simp
    cases h2 : asgE b
    · simp
    obtain ⟨x, hx, hx'⟩ := NVOk.asg ha ta h1
    obtain ⟨y, hy, hy'⟩ := NVOk.asg hb tb h2
    obtain ⟨x2, hx2⟩ := Option.isSome_iff_exists.1 (hx' id)
    obtain ⟨y2, hy2⟩ := Option.isSome_iff_exists.1 (hy' id)
    simp [valAddr, hx, hy, adRead, hx2, hy2]

/-- `l = r` has the value of the object `l` designates, after the assignment
(§6.5.16p3). -/
theorem aggOk_assign {op : String} {l r : Ast.Expr} {v : EV} {k : CompositeKind} {tag : String}
    {er : Expr} (ht : v.t = .composite k tag) (h : bfBase l = true → simpleLv v.e = true) :
    aggOk (.assign op l r) { e := .assign v.t v.e er, t := v.t } = true := by
  simp only [aggOk, ht, aggE, asgE]
  cases hb : bfBase l
  · simp
  · simp [valAddr, adRead, simpleLv_lvRead (h hb), h hb]

/-- A value that is not marked as a null pointer constant. -/
theorem NVOk.of {e : Ast.Expr} {v : EV} (hn : v.nullVoid = false) (h : aggOk e v = true) :
    NVOk e v = true := by simp [NVOk, hn, h]

/-- A value converted as if by assignment to its own pointer type
(§6.5.16.1p1, p2): the elaborator leaves it as it is. -/
theorem convertTo_self {e : Ast.Expr} {v : EV} {q : Quals} {u : CType} (nv : NVOk e v = true)
    (ht : v.t = .pointer q u) (hu : objTy σ.tags (.pointer q u) = true) {w : String}
    {s : Elab.St} : convertTo (.pointer q u) v w s = .ok (v.e, s) := by
  by_cases hn : v.nullVoid = true
  · obtain ⟨h1, h2⟩ := NVOk.null nv hn
    rw [ht] at h1
    simp only [convertTo, ht, hn, ↓reduceIte, pure, StateT.pure, Except.pure, h2, h1]
  · simp only [Bool.not_eq_true] at hn
    simp only [convertTo, ht, hn, compatible_ptr hu, Bool.true_or, Bool.not_true,
      Bool.and_not_self, Bool.or_self, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      pure, StateT.pure, Except.pure]

/-- A pointer converted as if by assignment to a pointer type other
than its own, to the same type with more qualifiers, or one of them a
pointer to `void` (§6.5.16.1p1): the elaborator casts it (§6.3.2.3p1,
p2, p7), or gives the null pointer of the type for a null pointer
constant of type `void *` (§6.3.2.3p3). -/
theorem convertTo_vptr {v : EV} {q r : Quals} {a b : CType}
    (ht : v.t = .pointer r b) (hne : CType.pointer r b ≠ .pointer q a)
    (hv : (compatible a b || (a == .void && !funTy b) || (b == .void && !funTy a)) = true)
    (hq : ((q.const || !r.const) && (q.volatile || !r.volatile)) = true) {w : String} {s : Elab.St} :
    convertTo (.pointer q a) v w s =
      .ok (if v.nullVoid then .nullPtr (.pointer q a) else .cast v.t (.pointer q a) v.e, s) := by
  by_cases hn : v.nullVoid = true
  · simp only [convertTo, ht, hn, ↓reduceIte, pure, StateT.pure, Except.pure]
  · simp only [Bool.not_eq_true] at hn
    have hc : (compatible a b || (a == .void && !isFunc b) || (b == .void && !isFunc a)) = true := by
      have e : ∀ t : CType, funTy t = isFunc t := fun t => by cases t <;> rfl
      rwa [← e, ← e]
    have hq' : ((r.const && !q.const) || (r.volatile && !q.volatile)) = false := by
      revert hq
      cases q.const <;> cases r.const <;> cases q.volatile <;> cases r.volatile <;> decide
    have hne' : (CType.pointer r b == CType.pointer q a) = false := by simpa using hne
    simp only [convertTo, ht, hn, hc, hq', hne', Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      pure, StateT.pure, Except.pure]

/-- An evaluation that changes nothing (§5.1.2.3p2): it leaves the memory as
it is, and gives the same in a memory that reads as it did (`Reads`) at the
bytes it reads. -/
def Quiet (r : Mem → Except Err (SV × Mem × BFoot)) : Prop :=
  ∀ m v m' fp, r m = .ok (v, m', fp) → m' = m ∧ ∀ M, Reads m M fp.rd → r M = .ok (v, M, fp)

/-- An evaluation by `r` leaves the memory `m1`, and gives the same again there, also after accesses to
volatile objects. -/
def Twice (r : Mem → Except Err (SV × Mem × BFoot)) : Prop :=
  ∀ m v m1 f, r m = .ok (v, m1, f) → ∀ es, r (emitEv m1 es) = .ok (v, emitEv m1 es, f)

theorem Quiet.twice {r : Mem → Except Err (SV × Mem × BFoot)} (h : Quiet r) : Twice r := by
  intro m v m1 f h1 es
  obtain ⟨rfl, h2⟩ := h _ _ _ _ h1
  exact h2 _ (Reads.emit _ _ _)

/-- What the elaborator and the semantics have to do with an lvalue that designates a volatile
`long double` (`ldFree`), which is evaluated once for each half that is read (`Elab.rval`): it has no effects. -/
def LdTwice (e : Expr) (r : Mem → Except Err (SV × Mem × BFoot)) (t : CType) (vq : Bool) : Prop :=
  ldVol t vq = true → effectFree e = true ∧ Twice r

theorem LdTwice.nld {e : Expr} {r : Mem → Except Err (SV × Mem × BFoot)} {t : CType} {vq : Bool} (h : ldVol t vq = false) :
    LdTwice e r t vq := fun h1 => by rw [h] at h1; cases h1

/-- The value of an lvalue that is no volatile `long double` is put together by no operation. -/
theorem vjoin_nld {st : FpStore} {c : Option Cl} (h : ∀ t q, c = some (.lv t q) → ldVol t q.volatile = false) (w : SV) (m : Mem) :
    vjoin dm st c w m = .ok m := by
  unfold vjoin
  split
  · rename_i hv
    unfold vty at hv
    split at hv
    · rename_i t b
      have := h _ _ rfl
      split at hv <;> cases hv
      cases this
    · cases hv
  · rfl

/-- 1 is a value of `ptrdiff_t` (§7.20.3p2). -/
theorem one_pd (hs : PSane dm) : dm.inRange (ptrdiffKind dm) 1 := by
  have h : ∀ k : IntKind, k ≠ .bool → dm.inRange k 1 := by
    intro k hk
    have hw : 8 ≤ dm.width k := by
      have := hs.sane.pos k
      cases k <;> first | exact absurd rfl hk | (simp only [DataModel.width, DataModel.charBit]; omega)
    have h1 : 2 ^ 7 ≤ 2 ^ (dm.width k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ 8 ≤ 2 ^ dm.width k := Nat.pow_le_pow_right (by decide) hw
    have h1' : (2 : Int) ^ 7 ≤ (2 : Int) ^ (dm.width k - 1) := by exact_mod_cast h1
    have h2' : (2 : Int) ^ 8 ≤ (2 : Int) ^ dm.width k := by exact_mod_cast h2
    simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue]
    split <;> omega
  refine h _ fun h1 => ?_
  have h2 := hs.signed
  rw [show pdKind dm = .bool from h1] at h2
  cases h2

/-- The conversion of an lvalue that is no volatile `long double`. -/
theorem qconv_nld {c : Option Cl} (hn : ∀ t q, c = some (.lv t q) → ldVol t q.volatile = false) {v w : SV} {m m' : Mem}
    {f f' : BFoot} (h : qconv dm σ c (v, m, f) = .ok (w, m', f')) : lconv dm σ m c v = .ok w ∧ m' = vrdMem dm c v w m := by
  unfold qconv at h
  obtain ⟨w', h2, h⟩ := qbind_ok.1 h
  rw [vjoin_nld hn] at h
  cases h
  exact ⟨lift_eq_ok.1 h2, rfl⟩

/-- A step of no elements is none (§6.5.6p8). -/
theorem padd_zero {m : Mem} {t : CType} {p : Pointer} {v : SV} (h : padd dm σ m t p 0 = .ok v) : v = .ptr p := by
  unfold padd at h
  obtain ⟨q, hq, rfl⟩ := map_okE h
  rcases Mem.move_ok hq with ⟨-, rfl⟩ | h
  · simp
  · rw [(Mem.ptrAdd_sum h).1]; simp

/-- The half `i` of the object of type `long double` that the core lvalue `ce` designates (`Elab.ldHalf`): `ce`, the
conversion of the pointer (§6.3.2.3p7) and the step to the half (§6.5.6p8). -/
theorem QL.ldHalf (hs : PSane dm) (hc : ctx.dm = dm) {ce : Expr} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QL dm ctx env ce r) {i : Nat} (hi : i = 0 ∨ i = 1) :
    QL dm ctx env (Elab.ldHalf dm (.float .longDouble) ce i) (fun m => do
      let (v, m1, f) ← r m
      let a ← lift (pconv dm σ.tags (.int .ullong) m1 v)
      let b ← lift (padd dm σ m1 (.int .ullong) a.toPtr (i : Int))
      pure (b, m1, f)) := by
  have hsz : dm.sizeOf .ullong = 8 := by simp [DataModel.sizeOf, hs.i64]
  have hE : ∀ E : TypeEnv, sizeAlign dm E (.int .ullong) = some (8, 8) := fun E => by simp [sizeAlign, hsz]
  have h0 := QR.ptrCast (E := σ.tags) (q := {}) (t := .int .ullong) hc (by rw [hE, hE])
    (QR.addrOf (q := {}) (t := .float .longDouble) h) (.pointer {} (.float .longDouble))
  rcases hi with rfl | rfl
  · refine (QL.deref h0).mono fun m hm v m' fp hv => ?_
    obtain ⟨⟨v1, m1, f⟩, g1, hv⟩ := qbind_ok.1 hv
    obtain ⟨a, g2, hv⟩ := qbind_ok.1 hv
    obtain ⟨b, g3, hv⟩ := qbind_ok.1 hv
    cases hv
    obtain ⟨p, rfl, -⟩ := h m hm _ _ _ g1
    have ga := pconv_ptr (lift_eq_ok.1 g2)
    subst ga
    cases padd_zero (lift_eq_ok.1 g3)
    exact ⟨_, qmap_of g1 (lift_eq_ok.1 g2)⟩
  · have h1 := QR.ptrAdd (σ := σ) (a := 8) hc (by rw [hc, hE]; simp [szOf, hE]) h0
      (QR.const (env := env) (ctx := ctx) (dm := dm) hc (k := ptrdiffKind dm) (x := 1) (one_pd hs))
    refine (QL.deref h1).mono fun m hm v m' fp hv => ?_
    obtain ⟨⟨v1, m1, f⟩, g1, hv⟩ := qbind_ok.1 hv
    obtain ⟨a, g2, hv⟩ := qbind_ok.1 hv
    obtain ⟨b, g3, hv⟩ := qbind_ok.1 hv
    cases hv
    exact ⟨_, qbin_of (v2 := .int 1) (f2 := {}) (qmap_of g1 (lift_eq_ok.1 g2)) (qnum_of (v := .int 1) rfl rfl)
      (lift_eq_ok.1 g3) (by simp [BFoot.clash, meets])⟩

/-- The value of a volatile `long double` that `r` gives, an evaluation without effects: its halves are read, the low
one first, and put together (`Elab.ldLoad`, §6.7.3p7). -/
theorem QR.ldLoad (hs : PSane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) (hst : StoreOk ctx σ.fst) {ce : Expr}
    {r : Mem → Except Err (SV × Mem × BFoot)} (hq : Twice r) (h : QL dm ctx env ce r) {a : Bool} :
    QR dm ctx env (Elab.ldLoad dm (.float .longDouble) ce) (.float .longDouble)
      (fun m => r m >>= qconv dm σ (some (.lv (.float .longDouble) ⟨a, true⟩))) := by
  have hw : dm.width .ullong = 64 := by simp [DataModel.width, DataModel.sizeOf, hs.i64, DataModel.charBit]
  have hsz : dm.sizeOf .ullong = 8 := by simp [DataModel.sizeOf, hs.i64]
  have hE : ∀ E : TypeEnv, sizeAlign dm E (.int .ullong) = some (8, 8) := fun E => by simp [sizeAlign, hsz]
  have h0 := QR.ptrCast (E := σ.tags) (q := {}) (t := .int .ullong) hc (by rw [hE, hE])
    (QR.addrOf (q := {}) (t := .float .longDouble) h) (.pointer {} (.float .longDouble))
  have h1 := QR.ptrAdd (σ := σ) (a := 8) hc (by rw [hc, hE]; simp [szOf, hE]) h0
    (QR.const (env := env) (ctx := ctx) (dm := dm) hc (k := ptrdiffKind dm) (x := 1) (one_pd hs))
  have l0 := QR.vload (σ := σ) hs.sane hc hdv (k := .ullong) (QL.deref h0)
  have l1 := QR.vload (σ := σ) hs.sane hc hdv (k := .ullong) (QL.deref h1)
  refine (QR.fpCall (r := .float .longDouble) (T := fTy .longDouble) (name := "mk128") (ts := [.int .ullong, .int .ullong])
    (o := fun vs => .ldc ((vs.headD (.int 0)).toInt.toNat + 2 ^ 64 * ((vs.drop 1).headD (.int 0)).toInt.toNat))
    (args := fun vs => [(vs.headD (.int 0)).toInt, ((vs.drop 1).headD (.int 0)).toInt])
    hc (QArgs.two l0 l1) (fun vs hf => ?_) (fun vs x hf hx => ?_)).mono fun m hm w m' fp hv => ?_
  · match vs, hf with
    | [v1, v2], hf =>
      obtain ⟨x, rfl, hx⟩ := hf.1.int rfl
      obtain ⟨y, rfl, hy⟩ := hf.2.1.int rfl
      simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, hw, show dm.isSigned .ullong = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hx hy
      refine ⟨?_, rfl⟩
      simp only [FOp.callOf, List.headD, List.drop, SV.toInt, Option.some.injEq, Prod.mk.injEq, true_and,
        List.cons.injEq, and_true]
      omega
  · match vs, hf with
    | [v, w], hf =>
      obtain ⟨x', rfl, hx'⟩ := hf.1.int rfl
      obtain ⟨y, rfl, hy⟩ := hf.2.1.int rfl
      simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, hw, show dm.isSigned .ullong = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hx' hy
      cases hx
      refine ⟨⟨rfl, ?_⟩, rfl⟩
      simp only [List.headD, List.drop, SV.toInt, fltSize]
      omega
  · obtain ⟨⟨v, m1, f⟩, g1, hv⟩ := qbind_ok.1 hv
    unfold qconv at hv
    obtain ⟨w', g2, hv⟩ := qbind_ok.1 hv
    obtain ⟨m2, g3, hv⟩ := qbind_ok.1 hv
    cases hv
    obtain ⟨p, rfl, -⟩ := h m hm _ _ _ g1
    replace g2 := lift_eq_ok.1 g2
    simp only [lconv, SV.toPtr_ptr] at g2
    obtain ⟨b, hb, rfl⟩ := map_okE g2
    obtain ⟨hlt, hal, ⟨id, hid⟩, r0, r1, hadd⟩ := readFlt_halves hs hb
    -- the memory after the first access
    let mA := emitEv m1 (Interp.accessEvents dm.sizeofPointer .vread p.addr 8 ((b % 2 ^ 64 : Nat) : Int))
    have gA := hq _ _ _ _ g1 (Interp.accessEvents dm.sizeofPointer .vread p.addr 8 ((b % 2 ^ 64 : Nat) : Int))
    have cv : ∀ M, pconv dm σ.tags (.int .ullong) M (.ptr p) = .ok (.ptr p) := fun M => by
      simp only [pconv, hE]
      rw [if_neg (by rintro ⟨-, -, h⟩; exact h hal)]
      rfl
    have rd : ∀ (M : Mem) (P : Pointer) (x : Nat), (∃ id, P.prov = .alloc id) → readInt dm M .ullong P = .ok (x : Int) →
        lconv dm σ M (some (.lv (.int .ullong) ⟨false, true⟩)) (.ptr P) = .ok (.int x) := by
      rintro M P x ⟨i, hi⟩ hr
      simp [lconv, SV.toPtr_ptr, readVol, devAt, hi, readSV_plain (k := .ullong) rfl, hr, Except.map, SV.num, bind, Except.bind, pure, Except.pure]
    have e0 := vloadRun_of (σ := σ) (a := false) (qmap_of g1 (cv m1)) (rd m1 p _ ⟨id, hid⟩ r0)
    have hp : padd dm σ mA (.int .ullong) p 1 = .ok (.ptr { p with addr := p.addr + 8 }) := by
      unfold padd
      rw [show szOf dm σ.tags (.int .ullong) = 8 by simp [szOf, hE], Mem.move_of (show mA.ptrAdd p 1 8 = _ from hadd)]
      rfl
    have hcl : f.clash {} = false := by simp [BFoot.clash, meets]
    have hb1 : qbin (qmap r fun m v => pconv dm σ.tags (.int .ullong) m v) (qnum fun m => .ok (.int 1, m, {}))
        (fun m v1 v2 => padd dm σ m (.int .ullong) v1.toPtr v2.toInt) mA =
          .ok (.ptr { p with addr := p.addr + 8 }, mA, f.union {}) :=
      qbin_of (qmap_of gA (cv mA)) (qnum_of (v := .int 1) rfl rfl) hp hcl
    have e1 := vloadRun_of (σ := σ) (a := false) hb1 (rd mA { p with addr := p.addr + 8 } _ ⟨id, hid⟩ r1)
    simp only [vjoin, vty_f] at g3
    rcases g3' : runOp dm σ.fst (.ldc (SV.flt .longDouble b).toBits) (vrdMem dm (some (.lv (.float .longDouble) ⟨a, true⟩)) (.ptr p)
        (.flt .longDouble b) m1) with _ | ⟨v3, m3⟩ <;> rw [g3'] at g3 <;> cases g3
    obtain ⟨x3, g4, rfl⟩ := runOp_ok.1 g3'
    have g5 := fpRun_le hst g4
    have hx3 : x3 = .flt .longDouble b := by
      have := fpRun_val g5
      cases this; rfl
    subst hx3
    have hsum : b % 2 ^ 64 + 2 ^ 64 * (b / 2 ^ 64) = b := Nat.mod_add_div ..
    -- the memory after the second access
    let mB := emitEv mA (Interp.accessEvents dm.sizeofPointer .vread (p.addr + 8) 8 ((b / 2 ^ 64 : Nat) : Int))
    have mm : ∀ (M : Mem) (P : Pointer) (x : Nat), vrdMem dm (some (.lv (.int .ullong) ⟨false, true⟩)) (.ptr P) (.int x) M =
        emitEv M (Interp.accessEvents dm.sizeofPointer .vread P.addr 8 (x : Int)) := fun M P x => by
      simp only [vrdMem, vty_int, vevents, vsize, hsz, vseen, SV.toInt, SV.toPtr_ptr]
    rw [mm] at e0 e1
    have hm3 : vrdMem dm (some (.lv (.float .longDouble) ⟨a, true⟩)) (.ptr p) (.flt .longDouble b) m1 = mB := by
      simp only [vrdMem, vty_f, vevents, vseen, SV.toBits, SV.toPtr_ptr, mB, mA, emitEv, List.append_assoc, Int.natCast_ediv,
        Int.natCast_emod]
      rfl
    rw [hm3] at g5
    refine ⟨_, qbind_ok.2 ⟨([.int ((b % 2 ^ 64 : Nat) : Int), .int ((b / 2 ^ 64 : Nat) : Int)], mB, _),
      qbind_ok.2 ⟨(.int ((b % 2 ^ 64 : Nat) : Int), mA, f), e0, qbind_ok.2 ⟨(.int ((b / 2 ^ 64 : Nat) : Int), mB, f.union {}), ?_, rfl⟩⟩, qbind_ok.2 ⟨(.flt .longDouble b, m3), runOp_ok.2 ⟨.flt .longDouble b, ?_, rfl⟩, rfl⟩⟩⟩
    · exact e1
    · simpa only [List.headD, List.drop, SV.toInt, SV.toBits, Int.toNat_natCast, hsum] using g5

/-- What the elaborator gives for an expression of the fragment of
classification `c`: the state kept, the flags of `c`, and a core
expression that refines the surface semantics (`qrun`); one that designates a volatile
`long double` may be evaluated twice (`LdTwice`). -/
def QRes (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (e : Ast.Expr) (s : Elab.St)
    (v : EV) (s' : Elab.St) : Cl → Prop
  | .lv t q => PKeeps s s' ∧ v.fn = false ∧ v.bits = none ∧ v.lv = true ∧ v.t = t ∧
      v.const = q.const ∧ v.volatile = q.volatile ∧ QL dm ctx env v.e (fun m => qrun dm σ m e) ∧
      LdTwice v.e (fun m => qrun dm σ m e) t q.volatile
  | .rv t => PKeeps s s' ∧ v.fn = false ∧ v.lv = false ∧ NVOk e v = true ∧ v.t = t ∧
      QR dm ctx env v.e t (fun m => qrun dm σ m e)

theorem qval_ok {e : Ast.Expr} {m m' : Mem} {w : SV} {fp : BFoot}
    (hn : ∀ t q, qty dm σ e = some (.lv t q) → ldVol t q.volatile = false) (h : qval dm σ m e = .ok (w, m', fp)) :
    ∃ v m1 f, qrun dm σ m e = .ok (v, m1, f) ∧ lconv dm σ m1 (qty dm σ e) v = .ok w ∧
      m' = vrdMem dm (qty dm σ e) v w m1 := by
  unfold qval at h
  obtain ⟨⟨v, m1, f⟩, h1, h⟩ := qbind_ok.1 h
  unfold qconv at h
  obtain ⟨w', h2, h⟩ := qbind_ok.1 h
  rw [vjoin_nld hn] at h
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, -⟩ := h
  exact ⟨v, m1, f, h1, lift_ok h2, rfl⟩

theorem qval_def {e : Ast.Expr} :
    (fun m => qrun dm σ m e >>= qconv dm σ (qty dm σ e)) = fun m => qval dm σ m e := rfl

/-- Lvalue conversion (§6.3.2.1p2, p3) by the elaborator (`rval`) gives
the value the surface semantics gives (`qval`). -/
theorem rval_qval (hs : PSane dm) (hc : ctx.dm = dm) {e : Ast.Expr} {c : Cl} {s s' : Elab.St}
    (ha : PAgrees dm σ s' ctx env)
    {v : EV} (hp : qty dm σ e = some c) (h : QRes dm σ ctx env e s v s' c) :
    ∃ v', rval v s' = .ok (v', s') ∧ v'.lv = false ∧ v'.fn = false ∧ NVOk e v' = true ∧
      v'.t = c.vt ∧
      QR dm ctx env v'.e c.vt (fun m => qval dm σ m e) := by
  have hw := qty_wf e hp
  cases c with
  | rv t =>
    obtain ⟨-, hf, hl, hn, ht, hr⟩ := h
    refine ⟨v, rval_plain hf hl, hl, hf, hn, ht, hr.mono fun m _ w m' fp hw => ?_⟩
    obtain ⟨v, m1, f, h1, h2, rfl⟩ := qval_ok (by rw [hp]; rintro _ _ ⟨⟩; all_goals first | rfl | exact ldVol_nv) hw
    simp only [hp, lconv, pure, Except.pure, Except.ok.injEq] at h2
    subst h2
    exact ⟨f, by simpa [hp, vrdMem] using h1⟩
  | lv t q =>
    obtain ⟨-, hf, hb, hl, ht, hq, hvol, hr, htw⟩ := h
    obtain ⟨hw, hvt⟩ := hw
    cases t with
    | int k =>
      obtain ⟨qc, qv⟩ := q
      cases qv with
      | true =>
        -- a volatile object: one access (§6.7.3p7)
        refine ⟨{ e := .vload (.int k) v.e, t := .int k }, ?_, rfl, rfl, rfl, rfl, ?_⟩
        · unfold rval; simp [hf, hl, hb, ht, hvol, pure, StateT.pure, Except.pure]
        · refine (QR.vload hs.sane hc ha.dev hr).mono fun m _ w m' fp hw => ?_
          obtain ⟨v, m1, f, h1, h2, rfl⟩ := qval_ok (by rw [hp]; rintro _ _ ⟨⟩; all_goals first | rfl | exact ldVol_nv) hw
          rw [hp] at h2 ⊢
          exact ⟨f, vloadRun_of (σ := σ) h1 h2⟩
      | false =>
      refine ⟨{ e := .load (.int k) v.e, t := .int k }, ?_, rfl, rfl, rfl, rfl, ?_⟩
      · unfold rval; simp [hf, hl, hb, ht, hvol, pure, StateT.pure, Except.pure]
      · refine (QR.load_int hs.sane hc hr).mono fun m _ w m' fp hw => ?_
        obtain ⟨v, m1, f, h1, h2, rfl⟩ := qval_ok (by rw [hp]; rintro _ _ ⟨⟩; all_goals first | rfl | exact ldVol_nv) hw
        rw [hp] at h2
        replace h2 := (lconv_int h2).1 rfl
        exact ⟨f, by simpa [hp, vrdMem] using qmap_of h1 h2⟩
    | pointer q' u =>
      obtain ⟨qc, qv⟩ := q
      cases qv with
      | true =>
        -- a volatile object: one access (§6.7.3p7)
        refine ⟨{ e := .vload (.pointer q' u) v.e, t := .pointer q' u }, ?_, rfl, rfl, rfl, rfl, ?_⟩
        · unfold rval; simp [hf, hl, hb, ht, hvol, pure, StateT.pure, Except.pure]
        · refine (QR.vloadP hc hr).mono fun m _ w m' fp hw => ?_
          obtain ⟨v, m1, f, h1, h2, rfl⟩ := qval_ok (by rw [hp]; rintro _ _ ⟨⟩; all_goals first | rfl | exact ldVol_nv) hw
          rw [hp] at h2 ⊢
          exact ⟨f, vloadPRun_of (σ := σ) h1 h2⟩
      | false =>
      refine ⟨{ e := .load (.pointer q' u) v.e, t := .pointer q' u }, ?_, rfl, rfl, rfl, rfl, ?_⟩
      · unfold rval; simp [hf, hl, hb, ht, hvol, pure, StateT.pure, Except.pure]
      · refine (QR.load_ptr hc hr).mono fun m _ w m' fp hw => ?_
        obtain ⟨v, m1, f, h1, h2, rfl⟩ := qval_ok (by rw [hp]; rintro _ _ ⟨⟩; all_goals first | rfl | exact ldVol_nv) hw
        simp only [hp, lconv] at h2
        exact ⟨f, by simpa [hp, vrdMem] using qmap_of h1 h2⟩
    | array u n =>
      refine ⟨{ e := .decay v.e, t := .pointer q.quals u }, ?_, rfl, rfl, rfl, rfl, ?_⟩
      · unfold rval; simp [hf, hl, hb, ht, hvol, hq, pure, StateT.pure, Except.pure]
      · refine (QR.decay hr).mono fun m _ w m' fp hw => ?_
        obtain ⟨v, m1, f, h1, h2, rfl⟩ := qval_ok (by rw [hp]; rintro _ _ ⟨⟩; all_goals first | rfl | exact ldVol_nv) hw
        simp only [hp, lconv, pure, Except.pure, Except.ok.injEq] at h2
        subst h2
        exact ⟨f, by simpa [hp, vrdMem] using h1⟩
    | composite k tag =>
      replace hw : objTy σ.tags (.composite k tag) = true := hw
      simp only [objTy, Option.isSome_iff_exists] at hw
      obtain ⟨ci, hci⟩ := hw
      have hsa : sizeAlign dm σ.tags (.composite k tag) = some (ci.size, ci.align) := by
        simp [sizeAlign, hci]
      refine ⟨{ e := .load (.composite k tag) v.e, t := .composite k tag }, ?_, rfl, rfl,
        NVOk.of rfl (by simp [aggOk, valAddr, qty_lv_asgE e hp]), rfl, ?_⟩
      · unfold rval
        simp [hf, hl, hb, ht, pure, StateT.pure, Except.pure, isComplete, bind, StateT.bind,
          get, getThe, MonadStateOf.get, StateT.get, Except.bind, ha.dm, ha.tenv, hsa]
      · refine (QR.load_agg (by rw [hc]; exact sizeAlign_ext ha.ctenv _ hsa) hr).mono fun m _ w m' fp hw => ?_
        obtain ⟨v, m1, f, h1, h2, rfl⟩ := qval_ok (by rw [hp]; rintro _ _ ⟨⟩; all_goals first | rfl | exact ldVol_nv) hw
        simp only [hp, lconv, hsa] at h2
        exact ⟨f, by simpa [hp, vrdMem] using qmap_of h1 h2⟩
    | float k =>
      obtain ⟨qc, qv⟩ := q
      cases qv with
      | true =>
        -- a volatile object: one access (§6.7.3p7)
        by_cases hk : k = .longDouble
        · -- (or two, one for each half)
          subst hk
          obtain ⟨hfree, hqu⟩ := htw rfl
          refine ⟨{ e := Elab.ldLoad dm (.float .longDouble) v.e, t := .float .longDouble }, ?_, rfl, rfl, rfl, rfl, ?_⟩
          · unfold rval
            simp [hf, hl, hb, ht, hvol, Elab.Fp.repr, hfree, ha.dm, pure, StateT.pure, Except.pure, bind, StateT.bind, get,
              getThe, MonadStateOf.get, StateT.get, Except.bind]
          · refine (QR.ldLoad hs hc ha.dev ha.fst hqu hr (a := qc)).mono fun m _ w m' fp hw => ⟨fp, ?_⟩
            rwa [← hp]
        obtain ⟨rk, hrk⟩ : ∃ rk, Elab.Fp.repr k = some rk := by
          cases k with
          | longDouble => exact absurd rfl hk
          | _ => exact ⟨_, rfl⟩
        refine ⟨{ e := .vload (.int rk) v.e, t := .float k }, ?_, rfl, rfl, rfl, rfl, ?_⟩
        · unfold rval; simp [hf, hl, hb, ht, hvol, hrk, pure, StateT.pure, Except.pure]
        · refine (QR.vloadF hs hc hrk hr).mono fun m _ w m' fp hw => ?_
          obtain ⟨v, m1, f, h1, h2, rfl⟩ := qval_ok (by rw [hp]; rintro _ _ ⟨⟩; all_goals first | rfl | exact ldVol_nv | (cases k <;> first | rfl | exact absurd rfl hk)) hw
          rw [hp] at h2 ⊢
          exact ⟨f, vloadFRun_of (σ := σ) hrk h1 h2⟩
      | false =>
      refine ⟨{ e := .load (.float k) v.e, t := .float k }, ?_, rfl, rfl, rfl, rfl, ?_⟩
      · unfold rval; cases k <;> simp [hf, hl, hb, ht, hvol, Elab.Fp.repr, pure, StateT.pure, Except.pure]
      · refine (QR.load_flt hs hc hw hr).mono fun m _ w m' fp hw => ?_
        obtain ⟨v, m1, f, h1, h2, rfl⟩ := qval_ok (by rw [hp]; rintro _ _ ⟨⟩; all_goals first | rfl | exact ldVol_nv) hw
        simp only [hp, lconv] at h2
        exact ⟨f, by simpa [hp, vrdMem] using qmap_of h1 h2⟩
    | _ => simp [flexTy, objTy] at hw

/-- An operand: the elaborator's value of it, converted (`rval`). -/
theorem QRes.rval (hs : PSane dm) (hc : ctx.dm = dm) {e : Ast.Expr} {c : Cl} {s s1 s2 : Elab.St}
    {v0 v : EV} (ha : PAgrees dm σ s ctx env) (hp : qty dm σ e = some c)
    (h : QRes dm σ ctx env e s v0 s1 c)
    (hr : Elab.rval v0 s1 = .ok (v, s2)) :
    PKeeps s s2 ∧ v.lv = false ∧ v.fn = false ∧ v.t = c.vt ∧
      QR dm ctx env v.e c.vt (fun m => qval dm σ m e) := by
  have hk : PKeeps s s1 := by cases c <;> exact h.1
  obtain ⟨v', h1, h2, h3, -, h4, h5⟩ := rval_qval hs hc (ha.keep hk) hp h
  rw [h1] at hr
  cases hr
  exact ⟨hk, h2, h3, h4, h5⟩

theorem QRes.rval_nv (hs : PSane dm) (hc : ctx.dm = dm) {e : Ast.Expr} {c : Cl}
    {s s1 s2 : Elab.St} {v0 v : EV} (ha : PAgrees dm σ s ctx env) (hp : qty dm σ e = some c)
    (h : QRes dm σ ctx env e s v0 s1 c) (hr : Elab.rval v0 s1 = .ok (v, s2)) :
    NVOk e v = true := by
  have hk : PKeeps s s1 := by cases c <;> exact h.1
  obtain ⟨v', h1, -, -, h3, -, -⟩ := rval_qval hs hc (ha.keep hk) hp h
  rw [h1] at hr
  cases hr
  exact h3

/-- No integer constant expression is a member (§6.6p6). -/
theorem iceVal_bfExpr : ∀ {e : Ast.Expr}, bfExpr e = true → iceVal dm σ e = none
  | .member .., _ => by simp [iceVal, iceValS]
  | .paren e, h => by simp only [bfExpr] at h; simp only [iceVal, iceValS]; exact iceVal_bfExpr h
  | .ident _, h | .const _, h | .string _, h | .unary .., h | .binary .., h | .cond .., h
  | .assign .., h | .comma .., h | .call .., h | .index .., h | .postfix .., h | .prefix .., h
  | .cast .., h | .sizeofE _, h | .sizeofT _, h | .alignofT _, h | .generic .., h
  | .trailing .., h | .compound .., h => by simp [bfExpr] at h

/-- No integer constant expression is a function designator (§6.6p6). -/
theorem iceVal_fnDes : ∀ {e : Ast.Expr}, (fnDes σ e).isSome = true → iceVal dm σ e = none
  | .ident x, h => by
    simp only [fnDes] at h
    split at h
    · cases h
    split at h
    · rename_i hσ; simp [iceVal, iceValS, enumOf, hσ]
    · cases h
  | .paren e, h => by simp only [fnDes] at h; simp only [iceVal, iceValS]; exact iceVal_fnDes h
  | .member .., h | .const _, h | .string _, h | .unary .., h | .binary .., h | .cond .., h
  | .assign .., h | .comma .., h | .call .., h | .index .., h | .postfix .., h | .prefix .., h
  | .cast .., h | .sizeofE _, h | .sizeofT _, h | .alignofT _, h | .generic .., h
  | .trailing .., h | .compound .., h => by simp [fnDes] at h

/-- No integer constant expression is an expression `*E` (§6.6p6). -/
theorem iceVal_derefE : ∀ {e : Ast.Expr}, derefE e = true → iceVal dm σ e = none
  | .paren e, h => by simp only [derefE] at h; simp only [iceVal, iceValS]; exact iceVal_derefE h
  | .generic .., _ => by simp [iceVal, iceValS]
  | .unary op e, h => by
    have : op = "*" := by
      unfold derefE at h
      split at h
      · rename_i heq; cases heq; rfl
      · rename_i heq; cases heq
      · rename_i heq; cases heq
      · cases h
    subst this
    simp only [iceVal, iceValS]
    split
    · simp only [show ("*" : String) ≠ "+" by decide, show ("*" : String) ≠ "-" by decide,
        show ("*" : String) ≠ "~" by decide, show ("*" : String) ≠ "!" by decide, ite_false]
    · rfl
  | .ident _, h | .member .., h | .const _, h | .string _, h | .binary .., h | .cond .., h
  | .assign .., h | .comma .., h | .call .., h | .index .., h | .postfix .., h | .prefix .., h
  | .cast .., h | .sizeofE _, h | .sizeofT _, h | .alignofT _, h
  | .trailing .., h | .compound .., h => by simp [derefE] at h

/-- A simple assignment to a bit-field (§6.5.16.1p2, `Elab.bitAssign`):
the core expression stores the value as the surface semantics does
(`qbfStore`), in the bytes of the bit-field at `P`, through the
elaborator's own object at `ps`, and gives the value of the bit-field
after the store (§6.5.16p3). -/
theorem QR.bfStoreC (hs : PSane dm) (hc : ctx.dm = dm) {lv ve : Expr} {P : SV} {b : BitF}
    (hl : LEv dm ctx env lv (fun _ => .ok (.ptr
      { P.toPtr with addr := (P.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) })))
    {core : Ident} {ps : Pointer} (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps)
    (hw0 : 0 < b.width) (hwk : b.width ≤ dm.width b.kind)
    (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
    (hj : ((b.bit / 8 + bfCount b.bit b.width : Nat) : Int) ≤ dm.maxValue (pdKind dm))
    {R : Mem → Except Err (SV × Mem × BFoot)}
    (hv : QN dm ctx env ve b.kind (qmap R fun _ w => .ok (.int (dm.convert b.kind w.toInt)))) :
    QR dm ctx env (bfStoreExpr dm lv core ve b.bit b.width b.kind) (.int (bitKind dm b.kind b.width))
      (qbfStore dm b ps (fun m => pure (P, m, {})) R) := by
  intro m hm w m' fp h
  obtain ⟨p, m1, f1, v, m2, f2, m3, y, h1, h2, hne, h3, h3r, h4, rfl⟩ := qbfStore_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl, rfl⟩ := h1
  obtain ⟨x0, hx0, hm2, w0, hw0', -, N, hN⟩ := hv m hm (.int (dm.convert b.kind v.toInt)) m2 f2
    (by simp [qmap, h2, bind, Except.bind, lift, pure, Except.pure, Except.mapError])
  obtain ⟨hm4, hfit, N', hN'⟩ := bfStore_core hs hc hl hsc hne hw0 hwk hsw hj
    (x := dm.convert b.kind v.toInt) (by cases hx0; exact hw0') hm hm2 ⟨N, hN⟩
    h3 h3r h4 (fun _ _ _ _ => rfl)
  exact ⟨hfit, hm4, N', fun f hf => by simpa [toVal, SV.toInt] using hN' f hf⟩

open Classical in
/-- The core lvalue `ce` of the object at offset `o` in the one that `r1`
designates, an evaluation that changes nothing (`Quiet`), evaluated in each of
the memories `Ms i`, `i < n`, which read as `m1` where the evaluation in `m1`
reads: it gives the same object. -/
theorem QL.bytes {r1 : Mem → Except Err (SV × Mem × BFoot)} (hq1 : Quiet r1) {ce : Expr} {o : Nat}
    (hl : QL dm ctx env ce (qoff dm o r1)) {m1 : Mem} {p : SV} {f1 : BFoot}
    (h1 : r1 m1 = .ok (p, m1, f1)) (Ms : Nat → Except UB Mem) (n : Nat)
    (hM : ∀ i M, i < n → Ms i = .ok M → Small dm ctx M ∧ Reads m1 M f1.rd) :
    ∃ RL, LEv dm ctx env ce RL ∧ ∀ i M, i < n → Ms i = .ok M →
      RL M = .ok (.ptr { p.toPtr with addr := (p.toPtr.addr + o) % 2 ^ (8 * dm.sizeofPointer) }) := by
  generalize hp : ({ p.toPtr with addr := (p.toPtr.addr + o) % 2 ^ (8 * dm.sizeofPointer) } : Pointer) = P0
  have hl' : ∀ M, Small dm ctx M → r1 M = .ok (p, M, f1) → ∃ N, ∀ f, N ≤ f →
      evalLv ctx env f ce M = .ok (P0, M) := by
    intro M hs hr
    obtain ⟨P, hP, -, N0, hN0⟩ := hl M hs (.ptr P0) M f1 (qmap_of hr (by rw [hp]))
    cases hP
    exact ⟨N0, hN0⟩
  have key : ∀ j, j ≤ n → ∃ N, ∀ i M, i < j → Ms i = .ok M → ∀ f, N ≤ f →
      evalLv ctx env f ce M = .ok (P0, M) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0, fun i M h => absurd h (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj
      obtain ⟨N, hN⟩ := ih (by omega)
      cases hMj : Ms j with
      | error u =>
        refine ⟨N, fun i M hi hMi f hf => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hN i M hi hMi f hf
        · rw [hMj] at hMi; cases hMi
      | ok M0 =>
        obtain ⟨hs0, hr0⟩ := hM j M0 (by omega) hMj
        obtain ⟨N0, hN0⟩ := hl' M0 hs0 ((hq1 _ _ _ _ h1).2 M0 hr0)
        refine ⟨max N N0, fun i M hi hMi f hf => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hN i M hi hMi f (by omega)
        · rw [hMj] at hMi; cases hMi
          exact hN0 f (by omega)
  obtain ⟨N, hN⟩ := key n (Nat.le_refl _)
  refine ⟨fun M => if ∃ i, i < n ∧ Ms i = .ok M then .ok (.ptr P0) else .error .invalidDeref,
    ⟨N, fun f hf M _ v hv => ?_⟩, fun i M hi hMi => ite_eq_left ⟨i, hi, hMi⟩⟩
  dsimp only at hv
  split at hv
  · rename_i h
    obtain ⟨i, hi, hMi⟩ := h
    cases hv
    exact ⟨P0, rfl, hN i M hi hMi f hf⟩
  · cases hv

/-- `QL.bytes` for the memories between the stores of the bytes of a
bit-field (`bfStoreBytes`), none of which the evaluation of `ce` reads. -/
theorem QL.stores {r1 : Mem → Except Err (SV × Mem × BFoot)} (hq1 : Quiet r1) {ce : Expr} {b : BitF}
    (hl : QL dm ctx env ce (qoff dm b.off r1)) {m1 : Mem} {p : SV} {f1 : BFoot}
    (h1 : r1 m1 = .ok (p, m1, f1)) {m3 m4 : Mem} {U : Nat} (hm3 : Small dm ctx m3) (hr : Reads m1 m3 f1.rd)
    (hh : hits [⟨⟨p.toPtr.prov, (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) + b.bit / 8⟩,
      bfCount b.bit b.width, some (b.bit % 8, b.width)⟩] f1.rd = false)
    (_ : bfStoreBytes dm { p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }
      b.bit b.width U m3 (bfCount b.bit b.width) = .ok m4) :
    ∃ RL, LEv dm ctx env ce RL ∧ ∀ i M, i < bfCount b.bit b.width →
      bfStoreBytes dm { p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }
        b.bit b.width U m3 i = .ok M →
      RL M = .ok (.ptr { p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }) :=
  QL.bytes hq1 hl h1 (fun i => bfStoreBytes dm
      { p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) } b.bit b.width U m3 i) _
    fun i M hi hMi => ⟨bfStoreBytes_small hm3 hMi, hr.trans (Reads.bfStore
      (q := { p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }) hh i
      (Nat.le_of_lt hi) hm3.2.2.1 hMi)⟩

/-- A simple assignment to a bit-field (§6.5.16.1p2, `Elab.bitAssign`, which
evaluates the lvalue `lv` of its bytes again for each byte): the core
expression stores the value as the surface semantics does (`qbfStoreR`),
through the elaborator's own object at `ps`, and gives the value of the
bit-field after the store (§6.5.16p3). The evaluation of `lv` changes nothing
(`Quiet`), and it reads neither the bytes that are stored nor that object
(`qbfStore_rd`), so that each time it gives the same object. -/
theorem QR.bfStore (hs : PSane dm) (hc : ctx.dm = dm) {r1 : Mem → Except Err (SV × Mem × BFoot)}
    (hq1 : Quiet r1) {lv ve : Expr} {b : BitF} (hl : QL dm ctx env lv (qoff dm b.off r1))
    {core : Ident} {ps : Pointer} (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps)
    (hw0 : 0 < b.width) (hwk : b.width ≤ dm.width b.kind)
    (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
    (hj : ((b.bit / 8 + bfCount b.bit b.width : Nat) : Int) ≤ dm.maxValue (pdKind dm))
    {R : Mem → Except Err (SV × Mem × BFoot)}
    (hv : QN dm ctx env ve b.kind (qmap R fun _ w => .ok (.int (dm.convert b.kind w.toInt)))) :
    QR dm ctx env (bfStoreExpr dm lv core ve b.bit b.width b.kind)
      (.int (bitKind dm b.kind b.width)) (qbfStoreR dm b ps r1 R) := by
  intro m hm w m' fp h
  unfold qbfStoreR at h
  obtain ⟨⟨v, m1, fr⟩, h0, h⟩ := qbind_ok'.1 h
  have hst := h
  obtain ⟨p, m1', f1, v', m2, f2, m3, y, h1, h2, hne, h3, h3r, h4, rfl⟩ := qbfStore_ok h
  obtain ⟨hh, hp⟩ := qbfStore_rd hst h1
  obtain rfl := (hq1 _ _ _ _ h1).1
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl, rfl⟩ := h2
  obtain ⟨x0, hx0, hm1, w0, hw0', -, N, hN⟩ := hv m hm (.int (dm.convert b.kind v.toInt)) m1' fr
    (by simp [qmap, h0, bind, Except.bind, lift, pure, Except.pure, Except.mapError])
  obtain ⟨RL, hL, hRL⟩ := QL.stores hq1 hl h1 (hm1.storeW h3) (Reads.write h3 hp) hh h4
  obtain ⟨hm4, hfit, N', hN'⟩ := bfStore_core hs hc hL hsc hne hw0 hwk hsw hj
    (x := dm.convert b.kind v.toInt) (by cases hx0; exact hw0') hm hm1 ⟨N, hN⟩
    h3 h3r h4 hRL
  exact ⟨hfit, hm4, N', fun f hf => by simpa [toVal, SV.toInt] using hN' f hf⟩

/-- The value of a bit-field lvalue of the fragment (`Elab.rval`): the read
`bitRV` (§6.3.2.1p2). -/
theorem rval_bitEV {s : Elab.St} {vb : EV} {k : CompositeKind} {tag rn : String} {c : Bool}
    {b : BitF} (hd : s.dm = dm) (hfree : effectFree vb.e = true) (hvol : vb.volatile = false)
    (hkind : bitKind dm b.kind b.width = bfKind dm b.kind b.width) :
    rval (bitEV vb k tag rn c b) s = .ok (bitRV dm (.member vb.e k tag rn) b, s) := by
  unfold rval
  simp [bitEV, hfree, effectFree, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure, Except.bind, hd, hkind, bitRV, hvol]

/-- The lvalue conversion of a bit-field of a structure that an expression with
side effects designates (`Elab.markSrc`): through its address, kept. -/
theorem rval_bitEVP {s : Elab.St} {vb : EV} {k : CompositeKind} {tag rn : String} {c : Bool}
    {b : BitF} {e : Ast.Expr} {pc : Ident} (hd : s.dm = dm)
    (hkind : bitKind dm b.kind b.width = bfKind dm b.kind b.width)
    (hpl : bitPlace (bitEV vb k tag rn c b (some e)) .after placeName s = .ok (some pc, s)) :
    rval (bitEV vb k tag rn c b (some e)) s =
      .ok ({ e := afterPre (placeExpr (some pc) (.member vb.e k tag rn))
               (bitRV dm (bfVia (some pc) (.member vb.e k tag rn)) b).e,
             t := .int (bfKind dm b.kind b.width) }, s) := by
  unfold rval
  simp only [show (bitEV vb k tag rn c b (some e)).src = some e from rfl,
    show (bitEV vb k tag rn c b (some e)).fn = false from rfl, show (bitEV vb k tag rn c b (some e)).lv = true from rfl,
    show (bitEV vb k tag rn c b (some e)).bits = some (b.bit, b.width) from rfl,
    show (bitEV vb k tag rn c b (some e)).unit = none from rfl,
    show (bitEV vb k tag rn c b (some e)).t = .int b.kind from rfl,
    show (bitEV vb k tag rn c b (some e)).e = .member vb.e k tag rn from rfl, Bool.not_true, Bool.false_eq_true,
    Option.isSome_some, ↓reduceIte, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.pure, Except.bind, hpl, hd, hkind, bitRV, afterPre, placeExpr, bfVia, Option.map_some]

/-- The expression `E` after the store `st` of the right operand and that of an
address, `pl`, if there is one: with `first`, that comes before. -/
def stashOrd (first : Bool) (st : Expr) (pl : Option Expr) (E : Expr) : Expr :=
  if first then afterPre pl (.comma st E) else .comma st (afterPre pl E)

/-- The elaborator on an assignment to a bit-field, not volatile, whose
address is fixed or kept in the object `pl`, which stores the value `new`
gives from the value of the bit-field (`Elab.bitAssign`, §6.5.16.2p3),
after `stash`: the core expression `bfStoreExpr`, with the state `new` leaves. -/
theorem bitAssign_upd {s s2 : Elab.St} {vb : EV} {k : CompositeKind} {tag rn : String} {c : Bool}
    {b : BitF} {new : EV → Elab.E Expr} {ve : Expr} {core : Ident} {qt : QType} {st simple : Bool}
    {o : Option Ast.Expr} {pl : Option Ident} {st0 : Expr} {first : Bool} (hd : s.dm = dm) (hfix : pl = none → fixedLv vb.e = true)
    (hvol : vb.volatile = false)
    (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
    (hsc : s.ids.findSome? (·.lookup scratchName) = some (.var core qt st))
    (hnew : new ⟨(bitRV dm (bfVia pl (.member vb.e k tag rn)) b).e, .int (bitKind dm b.kind b.width), false,
      false, false, false, false, false, none, none, none⟩ s = .ok (ve, s2)) :
    bitAssign (bitEV vb k tag rn c b o) new false simple pl (some st0) first s =
      .ok ({ e := stashOrd first st0 (placeExpr pl (.member vb.e k tag rn))
               (bfStoreExpr dm (bfVia pl (.member vb.e k tag rn)) core ve b.bit b.width b.kind),
             t := .int (bitKind dm b.kind b.width) }, s2) := by
  unfold bitAssign
  cases pl with
  | none =>
    have hcond : fixedLv (.member vb.e k tag rn) = true := by simpa only [fixedLv] using hfix rfl
    simp only [bitRV, bfVia] at hnew
    cases first <;>
    simp [bitEV, hcond, hvol, hd, afterPre, scratchVar, lookupId, hsc, bind,
      StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
      Except.bind, bfStoreExpr, bfStored, bfScratch, bitStores_eq, hnew, placeExpr, bfVia, stashOrd]
  | some c =>
    simp only [bitRV, bfVia] at hnew
    cases first <;>
    simp [bitEV, hvol, hd, afterPre, scratchVar, lookupId, hsc, bind,
      StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
      Except.bind, bfStoreExpr, bfStored, bfScratch, bitStores_eq, hnew, placeExpr, bfVia, stashOrd]

/-- The value a compound assignment `l op= r` to a bit-field stores
(§6.5.16.2p3), from the value `cur` of the bit-field, of kind `ck`, and
`r`, of kind `rk`: the usual arithmetic conversions (§6.3.1.8), or the
integer promotions of each operand for a shift (§6.5.7p3). -/
def bfOpEV (dm : DataModel) (aop : DataModel.ArithOp) (cur r : EV) (ck rk : IntKind) : EV :=
  if aop.isShift then
    { e := .binop aop (dm.promote ck) (toKind (dm.promote ck) cur) (toKind (dm.promote rk) r),
      t := .int (dm.promote ck) }
  else
    { e := .binop aop (dm.commonKind ck rk) (toKind (dm.commonKind ck rk) cur)
        (toKind (dm.commonKind ck rk) r), t := .int (dm.commonKind ck rk) }

/-- The bit-field `b` read through the core lvalue `lv`, as a value of
the kind `bitKind`. -/
def bitCur (dm : DataModel) (lv : Expr) (b : BitF) : EV :=
  ⟨(bitRV dm lv b).e, .int (bitKind dm b.kind b.width), false, false, false, false, false, false, none, none, none⟩

/-- The right operand of a compound assignment to a bit-field, of kind `kr`, as the elaborator keeps it in the scratch object
`core` (`Elab.assignOpEV`, §6.5.16p3): the store of its value converted
to `unsigned long long` (§6.3.1.3). -/
def stashExpr (core : Ident) (kr : IntKind) (re : Expr) : Expr :=
  .assign (.int .ullong) (.var core) (if kr == .ullong then re else .cast (.int kr) (.int .ullong) re)

/-- The right operand of kind `kr` read back from the scratch object
`core`, converted to `kr` (§6.3.1.3), as `Elab.assignOpEV` gives it. -/
def stashedEV (core : Ident) (kr : IntKind) : EV :=
  ⟨if kr == .ullong then .load (.int .ullong) (.var core)
    else .cast (.int .ullong) (.int kr) (.load (.int .ullong) (.var core)),
    .int kr, false, false, false, false, false, false, none, none, none⟩

/-- The object that keeps the address of the bit-field that an assignment
stores (`Elab.bitPlace`): none for one of an object the program names. -/
theorem bitPlace_eq {s : Elab.St} {l : EV} {way : LvWay} {pn : String} {pl : Option Ident}
    (hv : l.volatile = false) (h : way = .twice ∧ pl = none ∨ (way = .after ∨ way = .before) ∧ ∃ c qt st, pl = some c ∧
      s.ids.findSome? (·.lookup pn) = some (.var c qt st)) : bitPlace l way pn s = .ok (pl, s) := by
  unfold bitPlace
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl | rfl, c, qt, st, rfl, h⟩
  · rfl
  all_goals
    simp [hv, lookupId, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      Except.pure, Except.bind]

/-- The elaborator on a compound assignment to a bit-field of the
fragment, whose lvalue has no effects (`Elab.assignOpEV`, §6.5.16.2p3,
§6.5.16p3): the right operand kept in the scratch object first, then the
address of the bit-field in the object `pl`, if there is one, then the
store `bfStoreExpr` of the value `bfOpEV` computes from the bit-field's
value and the value kept. -/
theorem assignOpEV_bit {step bway : LvWay} {pn : String} {o : Option Ast.Expr} {s s' : Elab.St} {vb : EV} {k : CompositeKind} {tag rn : String}
    {b : BitF} {aop : DataModel.ArithOp} {r v : EV} {kr : IntKind} {core : Ident} {qt : QType}
    {st : Bool} {pl : Option Ident} (hd : s.dm = dm) (hfix : pl = none → fixedLv vb.e = true)
    (hvol : vb.volatile = false)
    (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
    (hsc : s.ids.findSome? (·.lookup scratchName) = some (.var core qt st))
    (ht : r.t = .int kr) {c : Bool} (hpl : bitPlace (bitEV vb k tag rn c b o) bway pn s = .ok (pl, s))
    (he : assignOpEV aop false (bitEV vb k tag rn c b o) r step bway pn s = .ok (v, s')) :
    s' = s ∧ v = ⟨stashOrd (bway == .before) (stashExpr core kr r.e) (placeExpr pl (.member vb.e k tag rn))
        (bfStoreExpr dm (bfVia pl (.member vb.e k tag rn)) core
          (toKind b.kind (bfOpEV dm aop (bitCur dm (bfVia pl (.member vb.e k tag rn)) b) (stashedEV core kr)
            (bitKind dm b.kind b.width) kr)) b.bit b.width b.kind),
        .int (bitKind dm b.kind b.width), false, false, false, false, false, false, none, none, none⟩ := by
  have e1 : (bitEV vb k tag rn c b o).t = .int b.kind := rfl
  have e2 : (bitEV vb k tag rn c b o).bits = some (b.bit, b.width) := rfl
  unfold assignOpEV at he
  simp only [e1, e2, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, Except.bind,
    isFloat, isInt, ht, Bool.false_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Option.isSome_some, kindOf, pure, StateT.pure, Except.pure] at he
  obtain ⟨⟨u, s1⟩, h1, he⟩ := bind_ok.1 he
  have e3 := requireModifiable_st h1
  subst e3
  cases hrm : requireModifiable (bitEV vb k tag rn c b o) s1 with
  | error => simp [hrm] at he
  | ok p =>
  obtain ⟨u3, s3⟩ := p
  have e4 := requireModifiable_st hrm
  subst e4
  simp only [hrm, hpl] at he
  simp only [Bool.not_false, ↓reduceIte,
    StateT.bind, bind, Except.bind, scratchVar, lookupId, hsc, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.pure] at he
  rw [bitAssign_upd (s2 := s3) (ve := (toKind b.kind (bfOpEV dm aop (bitCur dm (bfVia pl (.member vb.e k tag rn)) b)
          (stashedEV core kr) (bitKind dm b.kind b.width) kr))) hd hfix hvol hsw hsc] at he
  · simp only [Except.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨rfl, rfl⟩
  · simp only [StateT.bind, StateT.pure, bind, Except.bind, pure, Except.pure, hd]
    unfold bfOpEV bitCur stashedEV
    cases aop.isShift <;> rfl

theorem bfOpEV_t {aop : DataModel.ArithOp} {cur r : EV} {ck kr : IntKind} :
    (bfOpEV dm aop cur r ck kr).t =
      .int (if aop.isShift then dm.promote ck else dm.commonKind ck kr) := by
  unfold bfOpEV; cases aop.isShift <;> rfl

/-- The value a compound assignment to a bit-field stores (`bfOpEV`)
refines `qbfUpd` (§6.5.16.2p3, §6.3.1.8, §6.5.7p3). -/
theorem QR.bfOpN (hs : Sane dm) (hc : ctx.dm = dm) {aop : DataModel.ArithOp} {cur r : EV}
    {ck kr : IntKind} {R1 R2 : Mem → Except Err (SV × Mem × BFoot)}
    (htc : cur.t = .int ck) (htr : r.t = .int kr)
    (h1 : QR dm ctx env cur.e (.int ck) R1) (h2 : QR dm ctx env r.e (.int kr) R2) :
    QR dm ctx env (bfOpEV dm aop cur r ck kr).e
      (.int (if aop.isShift then dm.promote ck else dm.commonKind ck kr))
      (qbfUpd dm aop ck kr (qnum R1) (qnum R2)) := by
  unfold bfOpEV qbfUpd
  cases hsh : aop.isShift
  · exact QR.binop hs hc (QR.toKind hs hc htc h1 (commonKind_notChar ..))
      (QR.toKind hs hc htr h2 (commonKind_notChar ..)) (fun _ => rfl) (commonKind_notChar ..) (commonKind_notChar ..)
  · exact QR.binop hs hc (QR.toKind hs hc htc h1 (promote_notChar ..))
      (QR.toKind hs hc htr h2 (promote_notChar ..)) (fun h => by rw [hsh] at h; cases h) (promote_notChar ..)
      (promote_notChar ..)

theorem qbfUpd_mono {aop : DataModel.ArithOp} {ck kr : IntKind} {R1 R2 R1' R2' : Mem → Except Err (SV × Mem × BFoot)}
    (h1 : ∀ m x, R1 m = .ok x → R1' m = .ok x) (h2 : ∀ m x, R2 m = .ok x → R2' m = .ok x) {m : Mem}
    {x : SV × Mem × BFoot} (h : qbfUpd dm aop ck kr R1 R2 m = .ok x) : qbfUpd dm aop ck kr R1' R2' m = .ok x := by
  obtain ⟨w, m', fp⟩ := x
  unfold qbfUpd at h ⊢
  obtain ⟨v1, m1, f1, v2, f2, e1, e2, e3, hc, rfl⟩ := qbin_ok h
  obtain ⟨u1, a1, b1⟩ := qmap_ok e1
  obtain ⟨u2, a2, b2⟩ := qmap_ok e2
  exact qbin_of (qmap_of (h1 _ _ a1) b1) (qmap_of (h2 _ _ a2) b2) e3 hc

/-- The value of `qbfUpd` is a number. -/
theorem qbfUpd_int {aop : DataModel.ArithOp} {ck kr : IntKind} {R1 R2 : Mem → Except Err (SV × Mem × BFoot)}
    {m m' : Mem} {v : SV} {f : BFoot} (h : qbfUpd dm aop ck kr R1 R2 m = .ok (v, m', f)) : ∃ x, v = .int x := by
  unfold qbfUpd at h
  obtain ⟨_, _, _, _, _, _, _, hg, _, _⟩ := qbin_ok h
  obtain ⟨z, -, rfl⟩ := map_okE hg
  exact ⟨z, rfl⟩

theorem QR.bfOp (hs : Sane dm) (hc : ctx.dm = dm) {aop : DataModel.ArithOp} {cur r : EV}
    {ck kr : IntKind} {R1 R2 : Mem → Except Err (SV × Mem × BFoot)}
    (htc : cur.t = .int ck) (htr : r.t = .int kr)
    (h1 : QR dm ctx env cur.e (.int ck) R1) (h2 : QR dm ctx env r.e (.int kr) R2)
    (hn1 : ∀ m v m' f, R1 m = .ok (v, m', f) → ∃ x, v = .int x)
    (hn2 : ∀ m v m' f, R2 m = .ok (v, m', f) → ∃ x, v = .int x) :
    QR dm ctx env (bfOpEV dm aop cur r ck kr).e
      (.int (if aop.isShift then dm.promote ck else dm.commonKind ck kr))
      (qbfUpd dm aop ck kr R1 R2) := by
  have key : ∀ {R : Mem → Except Err (SV × Mem × BFoot)},
      (∀ m v m' f, R m = .ok (v, m', f) → ∃ x, v = .int x) → ∀ m x, R m = .ok x → qnum R m = .ok x := by
    rintro R hn m ⟨v, m', f⟩ h
    obtain ⟨x, rfl⟩ := hn _ _ _ _ h
    exact qnum_of h rfl
  exact (QR.bfOpN hs hc htc htr h1 h2).mono fun m _ w m' f hw => ⟨f, qbfUpd_mono (key hn1) (key hn2) hw⟩

theorem qbfPost_ok {b : BitF} {ps : Pointer} {aop : DataModel.ArithOp}
    {r1 R : Mem → Except Err (SV × Mem × BFoot)} {m m' : Mem} {w : SV} {fp : BFoot}
    (h : qbfPost dm b ps aop r1 R m = .ok (w, m', fp)) :
    ∃ p m1 f1 x m2 f2 m3 y nv, r1 m = .ok (p, m1, f1) ∧ R m1 = .ok (x, m2, f2) ∧
      ({ p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) } : Pointer).prov
        ≠ ps.prov ∧
      hits [⟨⟨p.toPtr.prov, (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) + b.bit / 8⟩,
        bfCount b.bit b.width, some (b.bit % 8, b.width)⟩] f1.rd = false ∧
      f1.rd.any (fun s => s.1.prov == ps.prov) = false ∧
      writeInt dm m2 .ullong ps (dm.convert .ullong x.toInt) = .ok m3 ∧
      readInt dm m3 .ullong ps = .ok y ∧
      dm.arith aop (dm.commonKind (bfKind dm b.kind b.width) .int)
        (dm.convert (dm.commonKind (bfKind dm b.kind b.width) .int)
          (dm.convert (bfKind dm b.kind b.width) y))
        (dm.convert (dm.commonKind (bfKind dm b.kind b.width) .int) 1) = .ok nv ∧
      bfStoreBytes dm { p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }
        b.bit b.width (bfBits b.width (dm.convert b.kind nv) * 2 ^ (b.bit % 8)).toNat m3
        (bfCount b.bit b.width) = .ok m' ∧
      w = .int (dm.convert (bfKind dm b.kind b.width) y) := by
  unfold qbfPost at h
  obtain ⟨⟨p, m1, f1⟩, h1, h⟩ := qbind_ok'.1 h
  obtain ⟨⟨x, m2, f2⟩, h2, h⟩ := qbind_ok'.1 h
  dsimp only at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rename_i hne
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hne
  obtain ⟨⟨hne, hh⟩, hp⟩ := hne
  obtain ⟨m3, h3, h⟩ := qbind_ok'.1 h
  obtain ⟨y, h4, h⟩ := qbind_ok'.1 h
  obtain ⟨nv, h5, h⟩ := qbind_ok'.1 h
  obtain ⟨m4, h6, h⟩ := qbind_ok'.1 h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, -⟩ := h
  exact ⟨p, m1, f1, x, m2, f2, m3, y, nv, h1, h2, hne, hh, hp, lift_eq_ok.1 h3, lift_eq_ok.1 h4,
    lift_eq_ok.1 h5, lift_eq_ok.1 h6, rfl⟩

/-- The constant 1 of `E++` and `E--` (§6.5.2.4p2). -/
def oneEV : EV := { e := .intConst .int 1, t := tInt }

/-- The elaborator on `E++` or `E--` on a bit-field of the fragment
(`Elab.assignOpEV` with `post`, §6.5.2.4p2): `bfPostExpr`, with the new
value `bfOpEV` computes from the value kept in the scratch object
(`postCur`), converted to the declared type. -/
theorem assignOpEV_post {s s' : Elab.St} {vb : EV} {k : CompositeKind} {tag rn : String}
    {b : BitF} {aop : DataModel.ArithOp} {v : EV} {core : Ident} {qt : QType}
    {st : Bool} (hd : s.dm = dm)
    {way bway : LvWay} {pn : String} {o : Option Ast.Expr} {pl : Option Ident} (hfix : pl = none → fixedLv vb.e = true)
    (hvol : vb.volatile = false)
    (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
    (hsc : s.ids.findSome? (·.lookup scratchName) = some (.var core qt st)) {c : Bool}
    (hpl : bitPlace (bitEV vb k tag rn c b o) bway pn s = .ok (pl, s))
    (he : assignOpEV aop true (bitEV vb k tag rn c b o) oneEV way bway pn s = .ok (v, s')) :
    s' = s ∧ v = ⟨afterPre (placeExpr pl (.member vb.e k tag rn))
        (bfPostExpr dm (bfVia pl (.member vb.e k tag rn)) core b
          (toKind b.kind (bfOpEV dm aop (postCur dm core b) oneEV (bitKind dm b.kind b.width) .int))),
        .int (bitKind dm b.kind b.width), false, false, false, false, false, false, none, none, none⟩ := by
  have e1 : (bitEV vb k tag rn c b o).t = .int b.kind := rfl
  have e2 : (bitEV vb k tag rn c b o).bits = some (b.bit, b.width) := rfl
  unfold assignOpEV at he
  simp only [e1, e2, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, Except.bind,
    isFloat, isInt, oneEV, tInt, Bool.false_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Option.isSome_some, kindOf, pure, StateT.pure, Except.pure] at he
  obtain ⟨⟨u, s1⟩, h1, he⟩ := bind_ok.1 he
  have e3 := requireModifiable_st h1
  subst e3
  cases hrm : requireModifiable (bitEV vb k tag rn c b o) s1 with
  | error => simp [hrm] at he
  | ok p =>
  obtain ⟨u3, s3⟩ := p
  have e4 := requireModifiable_st hrm
  subst e4
  simp only [hrm, hpl] at he
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.bind, bind, Except.bind] at he
  rw [bitAssign_post (ve := (toKind b.kind (bfOpEV dm aop (postCur dm core b) oneEV
          (bitKind dm b.kind b.width) .int))) hd hfix hvol hsw hsc] at he
  · simp only [StateT.pure, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨rfl, rfl⟩
  · simp only [StateT.bind, StateT.pure, bind, Except.bind, pure, Except.pure, hd]
    unfold bfOpEV postCur
    cases aop.isShift <;> rfl

/-- `E++` or `E--` on a bit-field (§6.5.2.4p2, `Elab.bitAssign` with `post`,
which evaluates the lvalue `lv` of its bytes again for each byte, as for
`QR.bfStore`): the core expression stores the bits as the surface semantics
does (`qbfPost`), through the elaborator's own object at `ps`, and gives the
value read. -/
theorem QR.bfPost (hs : PSane dm) (hc : ctx.dm = dm) {r1 : Mem → Except Err (SV × Mem × BFoot)}
    (hq1 : Quiet r1) {lv : Expr} {b : BitF} (hl : QL dm ctx env lv (qoff dm b.off r1))
    {core : Ident} {ps : Pointer} (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps)
    (hw0 : 0 < b.width) (hwk : b.width ≤ dm.width b.kind)
    (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
    (hj : ((b.bit / 8 + bfCount b.bit b.width : Nat) : Int) ≤ dm.maxValue (pdKind dm))
    {aop : DataModel.ArithOp} (haop : aop.isShift = false)
    {R : Mem → Except Err (SV × Mem × BFoot)}
    (hR : ∀ m v m' f, R m = .ok (v, m', f) → m' = m)
    (hcur : QR dm ctx env (bitRV dm lv b).e (.int (bitKind dm b.kind b.width)) R) :
    QR dm ctx env (bfPostExpr dm lv core b
        (Elab.toKind b.kind (bfOpEV dm aop (postCur dm core b) oneEV (bitKind dm b.kind b.width) .int)))
      (.int (bitKind dm b.kind b.width)) (qbfPost dm b ps aop r1 R) := by
  have hkind := bitKind_bfKind dm b.kind b.width
  intro m hm w m' fp h
  obtain ⟨p, m1, f1, x, m2, f2, m3, y, nv, h1, h2, hne, hh, hp, h3, h3r, hnv, h4, rfl⟩ := qbfPost_ok h
  obtain rfl := (hq1 _ _ _ _ h1).1
  have e2 := hR _ _ _ _ h2
  obtain ⟨hfit, hm2, N, hN⟩ := hcur _ hm x m2 f2 h2
  obtain ⟨x', rfl, -⟩ := hfit.int (bitKind_spec hs.sane hwk).1
  rw [← hkind] at hnv
  rw [← hkind]
  -- the new value, from the scratch object
  let rk := bitKind dm b.kind b.width
  let ck := dm.commonKind rk .int
  have hP : REv dm ctx env (postCur dm core b).e (.int rk) _ :=
    REv.cast hs.sane hc (REv.load_int (k := .ullong) hs.sane hc (LEv.var hsc)) (.int .ullong) (k := rk)
  have h1i : dm.inRange .int 1 := by simpa [bit] using inRange_bit hs.sane true
  have hop := REv.binop hs.sane hc (op := aop)
    (REv.toKind hs.sane hc (k := ck) rfl hP (commonKind_notChar ..))
    (REv.toKind hs.sane hc (k := ck) (v := oneEV) rfl (REv.const (env := env) hc h1i) (commonKind_notChar ..))
    (fun _ => rfl) (commonKind_notChar ..) (commonKind_notChar ..)
  let G : Except UB Int → Except UB SV := fun r =>
    ((((Except.map SV.int r).bind fun v => Except.ok (SV.int (dm.convert rk v.toInt))).bind
        fun w => Except.ok (SV.int (dm.convert ck w.toInt))).bind fun v1 =>
          ((Except.ok (SV.int 1)).bind fun w => Except.ok (SV.int (dm.convert ck w.toInt))).bind fun v2 =>
            Except.map SV.int (dm.arith aop ck v1.toInt v2.toInt)).bind
      fun w => Except.ok (SV.int (dm.convert b.kind w.toInt))
  have hve : REv dm ctx env (Elab.toKind b.kind (bfOpEV dm aop (postCur dm core b) oneEV rk .int)) (.int b.kind)
      (fun m => G (readInt dm m .ullong ps)) := by
    refine (REv.toKindC hs.sane hc (k := b.kind)
      (v := bfOpEV dm aop (postCur dm core b) oneEV rk .int) (by rw [bfOpEV_t, haop])
      (by unfold bfOpEV; rw [haop]; exact hop)).mono fun m _ v hv => ?_
    cases hz : readInt dm m .ullong ps with
    | error u => simp [G, hz, Except.map, Except.bind] at hv
    | ok z =>
      simp only [G, hz, Except.map, Except.bind, SV.toInt_int] at hv
      cases ha : dm.arith aop ck (dm.convert ck (dm.convert rk z)) (dm.convert ck 1) with
      | error u => rw [ha] at hv; cases hv
      | ok y =>
        rw [ha] at hv
        simp only [numR, SV.toPtr_ptr, readSV_plain (k := .ullong) rfl, hz, Except.map, Except.bind, SV.convTo_int,
          SV.num, SV.toInt_int, pure, Except.pure, ha]
        exact hv
  have hm3 : Small dm ctx m3 := hm2.storeW h3
  obtain ⟨RL, hL, hRL⟩ := QL.stores hq1 hl h1 hm3 (e2 ▸ Reads.write h3 hp) hh h4
  obtain ⟨hm4, N', hN'⟩ := bfPost_core hs hc hL hsc hne hw0 hsw hj (x := x')
    (G := G) hve hm hm2 ⟨N, fun f hf => by simpa [toVal, SV.toInt] using hN f hf⟩
    (by simpa [SV.toInt] using h3) h3r (X := dm.convert b.kind nv)
    (by simp only [G, rk, ck, Except.bind, Except.map, SV.toInt, hnv]) h4
    hRL
  exact ⟨dm.convert_inRange _ _ (hs.sane.width _), hm4, N',
    fun f hf => by simpa [toVal, SV.toInt] using hN' f hf⟩

/-- The value kept in the scratch object (`stashedEV`) refines
`qstashed`. -/
theorem QR.stashed (hs : Sane dm) (hc : ctx.dm = dm) {core : Ident} {ps : Pointer}
    (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps) (kr : IntKind) (y : SV) (fr : BFoot) :
    QR dm ctx env (stashedEV core kr).e (.int kr) (qstashed dm ps kr y fr) := by
  have hl := REv.load_int (k := .ullong) hs hc (LEv.var (dm := dm) hsc)
  have hR : ∀ m1 v1 m1' fp1, qstashed dm ps kr y fr m1 = .ok (v1, m1', fp1) →
      m1' = m1 ∧ ∃ z, readInt dm m1 .ullong ps = .ok z ∧ v1 = .int (dm.convert kr z) := by
    intro m1 v1 m1' fp1 h1
    unfold qstashed at h1
    obtain ⟨z1, hz1, h1⟩ := qbind_ok'.1 h1
    split at h1
    · rename_i hy
      cases h1
      exact ⟨rfl, z1, lift_eq_ok.1 hz1, by rw [hy]⟩
    · cases h1
  unfold stashedEV
  split
  · rename_i hk
    have e : kr = .ullong := by simpa using hk
    subst e
    refine QR.ofREv hl (fun m1 _ v1 m1' fp1 h1 => ?_)
    obtain ⟨rfl, z, hz, rfl⟩ := hR _ _ _ _ h1
    refine ⟨rfl, ?_⟩
    simp only [Except.bind, SV.toPtr_ptr, readSV_plain (k := .ullong) rfl, hz, Except.map,
      dm.convert_of_inRange _ _ (hs.width _) (readInt_inRange hs hz)]
  · refine QR.ofREv (REv.cast hs hc hl (.int .ullong) (k := kr)) (fun m1 _ v1 m1' fp1 h1 => ?_)
    obtain ⟨rfl, z, hz, rfl⟩ := hR _ _ _ _ h1
    exact ⟨rfl, by simp only [Except.bind, SV.toPtr_ptr, readSV_plain (k := .ullong) rfl, hz, Except.map, SV.convTo_int]⟩

/-- The store of the right operand in the scratch object (`stashExpr`). -/
theorem evalRv_stashExpr (hs : Sane dm) (hc : ctx.dm = dm) {core : Ident} {ps : Pointer}
    (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps) {re : Expr} {kr : IntKind}
    {y z : Int} {m m1 m2 : Mem} {w0 : Value} {N0 : Nat} (hm : Small dm ctx m) (hm1 : m1.WF)
    (hw0 : w0.num? = some y) (hk0 : kr.isChar = false → w0 = .int kr y)
    (hN0 : ∀ f, N0 ≤ f → evalRv ctx env f re m = .ok (w0, m1))
    (hw : writeInt dm m1 .ullong ps (dm.convert .ullong y) = .ok m2)
    (hz : readInt dm m2 .ullong ps = .ok z) :
    ∃ N, ∀ f, N ≤ f → evalRv ctx env f (stashExpr core kr re) m = .ok (.int .ullong z, m2) := by
  obtain ⟨NV, hNV⟩ := LEv.var (dm := dm) (ctx := ctx) (env := env) hsc
  have hcc : dm.convert .ullong (dm.convert .ullong y) = dm.convert .ullong y := convert_convert hs _ _
  refine ⟨max NV N0 + 2, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  obtain ⟨pv, hpv, hlv⟩ := hNV (g + 1) (by omega) m hm _ rfl
  cases hpv
  unfold stashExpr
  split
  · rename_i hkr
    have e : kr = .ullong := by simpa using hkr
    subst e
    exact evalRv_assign_int (x := y) hc hm1 hlv (hk0 rfl ▸ hN0 (g + 1) (by omega)) hw hz
  · exact evalRv_assign_int hc hm1 hlv
      (evalRv_castNum (src := .int kr) (k := .ullong) hc rfl hw0 (hN0 g (by omega))) (by rw [hcc]; exact hw) hz

/-- The store of the right operand in the scratch object (`stashExpr`),
before what is evaluated after it. -/
theorem evalRv_stash (hs : Sane dm) (hc : ctx.dm = dm) {core : Ident} {ps : Pointer}
    (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps) {re e : Expr} {kr : IntKind}
    {y z : Int} {m m1 m2 m' : Mem} {w0 w : Value} {N0 N' : Nat} (hm : Small dm ctx m) (hm1 : m1.WF)
    (hw0 : w0.num? = some y) (hk0 : kr.isChar = false → w0 = .int kr y)
    (hN0 : ∀ f, N0 ≤ f → evalRv ctx env f re m = .ok (w0, m1))
    (hw : writeInt dm m1 .ullong ps (dm.convert .ullong y) = .ok m2)
    (hz : readInt dm m2 .ullong ps = .ok z)
    (hN' : ∀ f, N' ≤ f → evalRv ctx env f e m2 = .ok (w, m')) :
    ∃ N, ∀ f, N ≤ f → evalRv ctx env f (.comma (stashExpr core kr re) e) m = .ok (w, m') := by
  obtain ⟨N, hN⟩ := evalRv_stashExpr hs hc hsc hm hm1 hw0 hk0 hN0 hw hz
  refine ⟨max N N' + 1, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  exact evalRv_comma (hN g (by omega)) (hN' g (by omega))

theorem scratchPtr_ids {σ : PEnv} {ps : Pointer} (h : scratchPtr σ = some ps) :
    σ.ids scratchId = some (.obj (.int .ullong) {} ps) := by
  unfold scratchPtr at h
  split at h
  · rename_i p hp; cases h; exact hp
  · cases h

/-- An encoding of at most 64 bits stored in an `unsigned long long` is
read back. -/
theorem readInt_kept (hs : PSane dm) {m m' : Mem} {p : Pointer} {b : Nat} (hm : m.WF) (hb : b < 2 ^ 64)
    (h : writeInt dm m .ullong p (b : Int) = .ok m') : readInt dm m' .ullong p = .ok (b : Int) := by
  have hr : dm.inRange .ullong (b : Int) := by
    have h8 := hs.i64
    simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
      DataModel.width, DataModel.sizeOf, DataModel.charBit, h8, Bool.false_eq_true, ↓reduceIte]
    omega
  unfold writeInt at h
  have h1 := Mem.load_store_same hm h
  rw [encodeInt_length] at h1
  unfold readInt
  simp only [h1, bind, Except.bind]
  exact Mem.decodeInt_encodeInt dm .ullong b (by simp) (hs.sane.width _) hr

/-- A value of a floating type kept in the scratch object (`stashedEV`),
read back. -/
theorem QR.stashedF (hs : PSane dm) (hc : ctx.dm = dm) {core : Ident} {ps : Pointer}
    (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps) {k : FloatKind} {ik : IntKind}
    (hk : Elab.Fp.repr k = some ik) (fr : BFoot) {b : Nat} (hb : b < 2 ^ (8 * fltSize k)) :
    QR dm ctx env (stashedEV core ik).e (.float k) (fun m => do
      let z ← lift (readInt dm m .ullong ps)
      if z = (b : Int) then pure (.flt k b, m, fr) else throw .unseq) := by
  intro m hm v m' fp h
  obtain ⟨z, hz, h⟩ := qbind_ok'.1 h
  split at h
  rotate_left
  · cases h
  rename_i hzb
  cases h
  have hr : dm.convert ik (b : Int) = b := by
    refine dm.convert_of_inRange _ _ (hs.sane.width _) ?_
    have h4 := hs.i32
    have h8 := hs.i64
    cases k <;> cases hk <;> simp only [fltSize] at hb <;>
      simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
        DataModel.width, DataModel.sizeOf, DataModel.charBit, h4, h8, Bool.false_eq_true, ↓reduceIte] <;>
      omega
  have hu : dm.convert .ullong z = z := by
    refine dm.convert_of_inRange _ _ (hs.sane.width _) ?_
    have h8 := hs.i64
    cases k <;> cases hk <;> simp only [fltSize] at hb <;>
      simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
        DataModel.width, DataModel.sizeOf, DataModel.charBit, h8, Bool.false_eq_true, ↓reduceIte] <;>
      omega
  obtain ⟨-, hm', N, hN⟩ := QR.stashed hs.sane hc hsc ik (.int z) fr m hm (.int (dm.convert ik z)) m fr
    (qbind_ok'.2 ⟨z, hz, by simp only [SV.toInt_int, hu, ↓reduceIte]; rfl⟩)
  refine ⟨⟨rfl, hb⟩, hm', N, fun f hf => ?_⟩
  rw [hN f hf, hzb]
  cases k <;> cases hk <;> simp only [toVal, SV.toInt, SV.toBits, hr] <;> rfl

/-! ### The address of a bit-field kept (`qbfPlaced`) -/

/-- The elaborator on a simple assignment to a bit-field at a fixed address
(`Elab.assignEV`). -/
theorem assignEV_fixed {pn : String} {s : Elab.St} {vb : EV} {k : CompositeKind} {tag rn : String} {c : Bool} {b : BitF}
    {o : Option Ast.Expr}
    {core : Ident} {qt : QType} {st : Bool} (hd : s.dm = dm) (hfix : fixedLv vb.e = true)
    (hvol : vb.volatile = false) (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
    (hsc : s.ids.findSome? (·.lookup scratchName) = some (.var core qt st)) (x : Expr) :
    assignEV (bitEV vb k tag rn c b o) x .twice pn s =
      .ok ({ e := bfStoreExpr dm (.member vb.e k tag rn) core x b.bit b.width b.kind,
             t := .int (bitKind dm b.kind b.width) }, s) := by
  unfold assignEV
  simp only [show (bitEV vb k tag rn c b o).bits.isSome = true from rfl, ↓reduceIte, bitPlace, show (LvWay.twice == LvWay.after || LvWay.twice == LvWay.before) = false from rfl,
    show (LvWay.twice == LvWay.before) = false from rfl, Bool.false_and, Bool.false_eq_true, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
  exact bitAssign_simple hd hfix hvol hsw hsc

/-- The elaborator on a simple assignment to a bit-field through its address,
kept in the object `c` (`Elab.assignEV`). -/
theorem assignEV_place {pn : String} {s : Elab.St} {vb : EV} {k : CompositeKind} {tag rn : String} {cq : Bool} {b : BitF}
    {o : Option Ast.Expr} {way : LvWay} {c core : Ident} {qt : QType} {st : Bool} (hd : s.dm = dm)
    (hvol : vb.volatile = false) (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
    (hsc : s.ids.findSome? (·.lookup scratchName) = some (.var core qt st))
    (hpl : bitPlace (bitEV vb k tag rn cq b o) way pn s = .ok (some c, s)) (x : Expr) :
    assignEV (bitEV vb k tag rn cq b o) x way pn s =
      .ok ({ e := stashOrd (way == .before) (stashExpr core b.kind x) (placeExpr (some c) (.member vb.e k tag rn))
               (bfStoreExpr dm (bfVia (some c) (.member vb.e k tag rn)) core (stashedEV core b.kind).e
                 b.bit b.width b.kind),
             t := .int (bitKind dm b.kind b.width) }, s) := by
  unfold assignEV
  simp only [show (bitEV vb k tag rn cq b o).bits.isSome = true from rfl, ↓reduceIte, bind, StateT.bind, hpl,
    Except.bind, show (bitEV vb k tag rn cq b o).t = .int b.kind from rfl,
    show (bitEV vb k tag rn cq b o).unit.isSome = false from rfl, Bool.false_eq_true, Option.map_some, scratchVar, lookupId, hsc, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]
  exact bitAssign_upd (simple := true) (pl := some c) hd nofun hvol hsw hsc rfl

/-- The object that keeps an address (`placed`) is all that its evaluation
reads. -/
theorem placed_quiet (pp q : Pointer) : Quiet (placed dm pp q) := by
  intro m v m' fp h
  unfold placed at h
  obtain ⟨p, hp, h⟩ := qbind_ok.1 h
  split at h
  rotate_left
  · cases h
  rename_i hpq
  cases h
  refine ⟨rfl, fun M hM => ?_⟩
  have e : readPtr dm M pp = readPtr dm m pp := by
    unfold readPtr
    rw [hM.load ⟨pp, dm.sizeofPointer, none⟩ (by simp) pp dm.sizeofPointer dm.sizeofPointer rfl (Nat.le_refl _)
      (Nat.le_refl _), hM.decode]
  simp only [placed, e, hp, hpq, bind, Except.bind, ↓reduceIte, pure, Except.pure]

/-- The lvalue through the address `q` that the object `c` keeps. -/
theorem QL.via (hc : ctx.dm = dm) {c : Ident} {pp q : Pointer} {lv : Expr}
    (hp : (env.lookup c <|> ctx.globals.lookup c) = some pp) (hq : q.addr < 2 ^ (8 * dm.sizeofPointer)) :
    QL dm ctx env (bfVia (some c) lv) (qoff dm 0 (placed dm pp q)) := by
  refine (QL.deref (QR.load_ptr (q := {}) (t := .int .uchar) hc (QL.var (dm := dm) hp))).mono
    fun m _ v m' fp hv => ?_
  obtain ⟨w, hw, hg⟩ := qmap_ok hv
  unfold placed at hw
  obtain ⟨p, hp, hw⟩ := qbind_ok.1 hw
  split at hw
  rotate_left
  · cases hw
  rename_i hpq
  cases hw
  cases hg
  refine ⟨{}, qmap_of rfl ?_⟩
  rw [SV.toPtr_ptr, lift_eq_ok.1 hp, hpq, SV.toPtr_ptr, Nat.add_zero, Nat.mod_eq_of_lt hq]
  rfl

/-- The value of a bit-field through an lvalue of its bytes whose evaluation
changes nothing (`qbfGet`, §6.3.2.1p2). -/
theorem QR.bfGet (hs : PSane dm) (hc : ctx.dm = dm) {r : Mem → Except Err (SV × Mem × BFoot)} (hq : Quiet r)
    {lv : Expr} {b : BitF} (hl : QL dm ctx env lv (qoff dm b.off r))
    (hw0 : 0 < b.width) (hwk : b.width ≤ dm.width b.kind) (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
    (hj : ((b.bit / 8 + bfCount b.bit b.width : Nat) : Int) ≤ dm.maxValue (pdKind dm)) :
    QR dm ctx env (bitRV dm lv b).e (.int (bitKind dm b.kind b.width)) (qbfGet dm b r) := by
  intro m hm w m' fp hw
  unfold qbfGet at hw
  obtain ⟨⟨p, m1, f1⟩, h1, hw⟩ := qbind_ok.1 hw
  obtain ⟨x, hx, hw⟩ := qbind_ok.1 hw
  cases hw
  obtain rfl := (hq _ _ _ _ h1).1
  obtain ⟨RL, hL, hRL⟩ := QL.bytes hq hl h1 (fun _ => .ok m') 1
    fun i M _ hM => by cases hM; exact ⟨hm, Reads.refl _ _⟩
  obtain ⟨N, hN⟩ := REv.bitRead hs hc hL hw0 hwk hsw hj
  have hx := lift_eq_ok.1 hx
  refine ⟨(hN N (Nat.le_refl _) m' hm (.int x) ?_).1, hm, N, fun f hf => (hN f hf m' hm (.int x) ?_).2⟩
  all_goals
    simp only [hRL 0 m' (by omega) rfl, Except.bind, SV.toPtr_ptr]
    simp only [bfRead] at hx
    obtain ⟨y, hy, hx⟩ := mbind_ok.1 hx
    cases hx
    simp only [hy, Except.map]

theorem qbfGet_mem {r : Mem → Except Err (SV × Mem × BFoot)} (hq : Quiet r) {b : BitF} {m m' : Mem} {v : SV}
    {f : BFoot} (h : qbfGet dm b r m = .ok (v, m', f)) : m' = m := by
  unfold qbfGet at h
  obtain ⟨⟨p, m1, f1⟩, h1, h⟩ := qbind_ok.1 h
  obtain ⟨x, -, h⟩ := qbind_ok.1 h
  cases h
  exact (hq _ _ _ _ h1).1

/-- An integer in the range of `unsigned long long` stored is read back. -/
theorem readInt_range (hs : PSane dm) {m m' : Mem} {p : Pointer} {z : Int} (hm : m.WF) (hz : dm.inRange .ullong z)
    (h : writeInt dm m .ullong p z = .ok m') : readInt dm m' .ullong p = .ok z := by
  unfold writeInt at h
  have h1 := Mem.load_store_same hm h
  rw [encodeInt_length] at h1
  unfold readInt
  simp only [h1, bind, Except.bind]
  exact Mem.decodeInt_encodeInt dm .ullong z (by simp) (hs.sane.width _) hz

/-- The right operand of an assignment, of kind `kr`, evaluated first and kept
in the object at `ps` (`stashExpr`), before what is evaluated after it. -/
theorem QR.stash (hs : PSane dm) (hc : ctx.dm = dm) {core : Ident} {ps : Pointer}
    (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps) {re E : Expr} {kr : IntKind} {t : CType}
    {R : Mem → Except Err (SV × Mem × BFoot)} {F : SV → BFoot → Mem → Except Err (SV × Mem × BFoot)}
    (hr : QN dm ctx env re kr R) (hE : ∀ y fr, QR dm ctx env E t (F y fr)) :
    QR dm ctx env (.comma (stashExpr core kr re) E) t (fun m => do
      let (y, m1, fr) ← R m
      let m2 ← lift (writeInt dm m1 .ullong ps (dm.convert .ullong y.toInt))
      F y fr m2) := by
  intro m hm w m' fp h
  obtain ⟨⟨y, m1, fr⟩, h0, h⟩ := qbind_ok.1 h
  obtain ⟨m2, hw2, hF⟩ := qbind_ok.1 h
  replace hw2 := lift_eq_ok.1 hw2
  obtain ⟨y', rfl, hm1, w0, hw0, hk0, N0, hN0⟩ := hr m hm y m1 fr h0
  obtain ⟨hfit, hm', N', hN'⟩ := hE _ fr m2 (hm1.storeW hw2) w m' fp hF
  exact ⟨hfit, hm', evalRv_stash hs.sane hc hsc hm hm1.2.2.1 hw0 hk0 hN0
    hw2 (readInt_range hs hm1.2.2.1 (dm.convert_inRange _ _ (hs.sane.width _)) hw2) hN'⟩

/-- **An assignment to a bit-field through its address, kept** (`qbfPlaced`,
§6.5.16p3): the lvalue `lv` of its bytes is evaluated once and its address
kept in the object at `pp`, through which `E` reads and stores them. -/
theorem QR.place (hc : ctx.dm = dm) {c : Ident} {pp : Pointer}
    (hp : (env.lookup c <|> ctx.globals.lookup c) = some pp) {lv E : Expr} {b : BitF} {t : CType}
    {r1 : Mem → Except Err (SV × Mem × BFoot)} (hl : QL dm ctx env lv (qoff dm b.off r1))
    {K : (Mem → Except Err (SV × Mem × BFoot)) → Mem → Except Err (SV × Mem × BFoot)}
    (hE : ∀ q : Pointer, q.addr < 2 ^ (8 * dm.sizeofPointer) → QR dm ctx env E t (K (placed dm pp q))) (fr : BFoot) :
    QR dm ctx env (afterPre (placeExpr (some c) lv) E) t (qbfPlaced dm b pp r1 fr K) := by
  intro m hm w m' fp h
  unfold qbfPlaced at h
  obtain ⟨⟨p, m1, fl⟩, h1, h⟩ := qbind_ok.1 h
  dsimp only at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  obtain ⟨m2, h2, h⟩ := qbind_ok.1 h
  obtain ⟨u, h3, h⟩ := qbind_ok.1 h
  obtain ⟨⟨v, m3, f3⟩, h4, h⟩ := qbind_ok.1 h
  cases h
  replace h2 := lift_eq_ok.1 h2
  unfold placed at h3
  obtain ⟨q, hq, h3⟩ := qbind_ok.1 h3
  split at h3
  rotate_left
  · cases h3
  rename_i hqe
  replace hq := lift_eq_ok.1 hq
  have hlt : q.addr < 2 ^ (8 * dm.sizeofPointer) := by rw [hqe]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have h1' : qoff dm b.off r1 m = .ok (.ptr q, m1, fl) := qmap_of h1 (by rw [hqe])
  rw [← hqe] at h2 h4
  let σ0 : PEnv := { ids := fun _ => none }
  have hasg := QR.assign_ptr (σ := σ0) hc (QL.var (dm := dm) hp) ((QR.decay (q := {}) (t := .int .uchar) hl).mono
    (r' := fun m => (qoff dm b.off r1 m).map fun r => (r.1, r.2.1, {})) fun m _ v m' fp hv => by
      obtain ⟨⟨v1, m1, f1⟩, h1, hv⟩ := map_okE hv
      cases hv; exact ⟨f1, h1⟩)
  obtain ⟨-, hm2, N1, hN1⟩ := hasg m hm (.ptr q) m2 _ (qstore_of (cmp := false) (f1 := {}) (f2 := {}) rfl
    (by rw [h1']; rfl) (show _ = Except.ok (SV.ptr q, m2) from by
      simp only [pstore, h2, bind, Except.bind, lconv, SV.toPtr_ptr, hq, Functor.map, Except.map, pure, Except.pure])
    (by simp [qchk, BFoot.clash, meets])).choose_spec
  obtain ⟨hfit, hm', N2, hN2⟩ := hE q hlt m2 hm2 _ _ _ h4
  refine ⟨hfit, hm', max N1 N2 + 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  exact evalRv_comma (hN1 f (by omega)) (hN2 f (by omega))

/-- What `qbfPlaced` gives where the right operand has been evaluated, from what
its steps give. -/
theorem qbfPlaced_of {b : BitF} {pp : Pointer} {r1 : Mem → Except Err (SV × Mem × BFoot)}
    {K : (Mem → Except Err (SV × Mem × BFoot)) → Mem → Except Err (SV × Mem × BFoot)} {m m1 m2 m' : Mem}
    {p w : SV} {fl f : BFoot} {u : SV × Mem × BFoot} (h1 : r1 m = .ok (p, m1, fl))
    (hh : meets [bfSpan dm b p.toPtr] fl.pend = false)
    (h2 : lift (m1.storeBytes pp (Mem.encodePtr dm.sizeofPointer
      { p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }) dm.sizeofPointer) = .ok m2)
    (h3 : placed dm pp { p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) } m2 = .ok u)
    (h4 : K (placed dm pp { p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }) m2 =
      .ok (w, m', f)) : ∃ fp, qbfPlaced dm b pp r1 {} K m = .ok (w, m', fp) := by
  refine ⟨⟨fl.rd ++ [], bfSpan dm b p.toPtr :: (fl.wr ++ []), bfSpan dm b p.toPtr :: (fl.pend ++ [])⟩, ?_⟩
  have h0 : (fl.clash {} || meets [bfSpan dm b p.toPtr] (fl.pend ++ [])) = false := by
    rw [List.append_nil, hh]; simp [BFoot.clash, meets]
  unfold qbfPlaced
  simp only [bfSpan] at h0
  simp only [h1, bind, Except.bind, h0, Bool.false_eq_true, ↓reduceIte, h2, h3, h4, pure, Except.pure, bfSpan]

/-- An access that does not touch what either pends does not touch what the first
does. -/
theorem meets_left {sp as bs : List Span} (h : meets sp (as ++ bs) = false) : meets sp as = false := by
  simp only [meets, List.any_eq_false] at h ⊢
  intro x hx
  have := h x hx
  simp only [List.any_append, Bool.or_eq_true, not_or, Bool.not_eq_true] at this ⊢
  exact this.1

/-- As `QR.place`, where the right operand is evaluated after the address is kept,
and kept then (`qbfPlacedL`, §6.5.16p3). -/
theorem QR.placeL (hc : ctx.dm = dm) {c : Ident} {pp : Pointer}
    (hp : (env.lookup c <|> ctx.globals.lookup c) = some pp) {lv E : Expr} {b : BitF}
    {t : CType} {r1 R2 : Mem → Except Err (SV × Mem × BFoot)} (hl : QL dm ctx env lv (qoff dm b.off r1))
    {keep : Mem → SV → Except UB Mem}
    {K : SV → BFoot → (Mem → Except Err (SV × Mem × BFoot)) → Mem → Except Err (SV × Mem × BFoot)}
    (hE : ∀ q : Pointer, q.addr < 2 ^ (8 * dm.sizeofPointer) → QR dm ctx env E t (fun m => do
      let (y, m1, fr) ← R2 m
      let m2 ← lift (keep m1 y)
      K y fr (placed dm pp q) m2)) :
    QR dm ctx env (afterPre (placeExpr (some c) lv) E) t (qbfPlacedL dm b pp keep r1 R2 K) := by
  refine (QR.place hc hp hl (K := fun r m => do
      let (y, m1, fr) ← R2 m
      let m2 ← lift (keep m1 y)
      K y fr r m2) hE {}).mono fun m _ v m' fp h => ?_
  unfold qbfPlacedL at h
  obtain ⟨⟨p, m1, fl⟩, h1, h⟩ := qbind_ok.1 h
  dsimp only at h
  obtain ⟨m2, h2, h⟩ := qbind_ok.1 h
  obtain ⟨u, h3, h⟩ := qbind_ok.1 h
  obtain ⟨⟨y, m3, fr⟩, h4, h⟩ := qbind_ok.1 h
  dsimp only at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rename_i hh
  obtain ⟨m4, h5, h⟩ := qbind_ok.1 h
  obtain ⟨⟨w, m5, f5⟩, h6, h⟩ := qbind_ok.1 h
  cases h
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hh
  exact qbfPlaced_of h1 (meets_left hh.2) h2 h3
    (qbind_ok.2 ⟨(y, m3, fr), h4, qbind_ok.2 ⟨m4, h5, h6⟩⟩)

/-- The store of a value that `R2`, which changes nothing, computes in the
bit-field `b` of the structure that `r1` gives (`qbfStore`). -/
theorem QR.bfStoreQ (hs : PSane dm) (hc : ctx.dm = dm) {r1 : Mem → Except Err (SV × Mem × BFoot)}
    (hq1 : Quiet r1) {lv ve : Expr} {b : BitF} (hl : QL dm ctx env lv (qoff dm b.off r1))
    {core : Ident} {ps : Pointer} (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps)
    (hw0 : 0 < b.width) (hwk : b.width ≤ dm.width b.kind)
    (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
    (hj : ((b.bit / 8 + bfCount b.bit b.width : Nat) : Int) ≤ dm.maxValue (pdKind dm))
    {R : Mem → Except Err (SV × Mem × BFoot)} (hR : ∀ m v m' f, R m = .ok (v, m', f) → m' = m)
    (hv : QN dm ctx env ve b.kind (qmap R fun _ w => .ok (.int (dm.convert b.kind w.toInt)))) :
    QR dm ctx env (bfStoreExpr dm lv core ve b.bit b.width b.kind) (.int (bitKind dm b.kind b.width))
      (qbfStore dm b ps r1 R) := by
  intro m hm w m' fp h
  have hst := h
  obtain ⟨p, m1, f1, v, m2, f2, m3, y, h1, h2, hne, h3, h3r, h4, rfl⟩ := qbfStore_ok h
  obtain ⟨hh, hp⟩ := qbfStore_rd hst h1
  obtain rfl := (hq1 _ _ _ _ h1).1
  obtain rfl := hR _ _ _ _ h2
  obtain ⟨x0, hx0, -, w0, hw0', -, N, hN⟩ := hv _ hm (.int (dm.convert b.kind v.toInt)) _ f2 (qmap_of h2 rfl)
  obtain ⟨RL, hL, hRL⟩ := QL.stores hq1 hl h1 (hm.storeW h3) (Reads.write h3 hp) hh h4
  obtain ⟨hm4, hfit, N', hN'⟩ := bfStore_core hs hc hL hsc hne hw0 hwk hsw hj
    (x := dm.convert b.kind v.toInt) (by cases hx0; exact hw0') hm hm ⟨N, hN⟩
    h3 h3r h4 hRL
  exact ⟨hfit, hm4, N', fun f hf => by simpa [toVal, SV.toInt] using hN' f hf⟩

/-- The value that is kept is read without a change. -/
theorem qstashed_mem {ps : Pointer} {kr : IntKind} {y : SV} {fr : BFoot} {m m' : Mem} {v : SV} {f : BFoot}
    (h : qstashed dm ps kr y fr m = .ok (v, m', f)) : m' = m := by
  unfold qstashed at h
  obtain ⟨z, -, h⟩ := qbind_ok.1 h
  split at h <;> cases h; rfl

theorem qstashed_int {ps : Pointer} {kr : IntKind} {y : SV} {fr : BFoot} {m m' : Mem} {v : SV} {f : BFoot}
    (h : qstashed dm ps kr y fr m = .ok (v, m', f)) : ∃ x, v = .int x := by
  unfold qstashed at h
  obtain ⟨z, -, h⟩ := qbind_ok.1 h
  split at h <;> cases h; exact ⟨_, rfl⟩

theorem qbfGet_int {r : Mem → Except Err (SV × Mem × BFoot)} {b : BitF} {m m' : Mem} {v : SV}
    {f : BFoot} (h : qbfGet dm b r m = .ok (v, m', f)) : ∃ x, v = .int x := by
  unfold qbfGet at h
  obtain ⟨⟨p, m1, f1⟩, h1, h⟩ := qbind_ok.1 h
  obtain ⟨x, -, h⟩ := qbind_ok.1 h
  cases h; exact ⟨_, rfl⟩

/-- The store of a compound assignment to a bit-field, once its right operand
is kept (`qbfUpd`). -/
theorem QR.bfUpdIn (hs : PSane dm) (hc : ctx.dm = dm) {r1 : Mem → Except Err (SV × Mem × BFoot)}
    (hq1 : Quiet r1) {lv : Expr} {b : BitF} (hl : QL dm ctx env lv (qoff dm b.off r1))
    {core : Ident} {ps : Pointer} (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps)
    (hw0 : 0 < b.width) (hwk : b.width ≤ dm.width b.kind)
    (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
    (hj : ((b.bit / 8 + bfCount b.bit b.width : Nat) : Int) ≤ dm.maxValue (pdKind dm))
    {aop : DataModel.ArithOp} {kr : IntKind} {R1 : Mem → Except Err (SV × Mem × BFoot)}
    (hR1 : ∀ m v m' f, R1 m = .ok (v, m', f) → m' = m)
    (hcur : QR dm ctx env (bitRV dm lv b).e (.int (bitKind dm b.kind b.width)) R1)
    (hn1 : ∀ m v m' f, R1 m = .ok (v, m', f) → ∃ x, v = .int x) (y : SV) (fr : BFoot) :
    QR dm ctx env (bfStoreExpr dm lv core
        (Elab.toKind b.kind (bfOpEV dm aop (bitCur dm lv b) (stashedEV core kr)
          (bitKind dm b.kind b.width) kr)) b.bit b.width b.kind)
      (.int (bitKind dm b.kind b.width))
      (qbfStore dm b ps r1 (qbfUpd dm aop (bfKind dm b.kind b.width) kr R1 (qstashed dm ps kr y fr))) := by
  refine QR.bfStoreQ hs hc hq1 hl hsc hw0 hwk hsw hj (fun m v m' f h => ?_) ?_
  · obtain ⟨v1, m1, f1, v2, f2, h1, h2, -⟩ := qbin_ok h
    obtain ⟨u1, hu1, -⟩ := qmap_ok h1
    obtain ⟨u2, hu2, -⟩ := qmap_ok h2
    obtain rfl := hR1 _ _ _ _ hu1
    exact qstashed_mem hu2
  · rw [← bitKind_bfKind dm b.kind b.width]
    refine (QR.toKindN hs.sane hc (k := b.kind) (v := bfOpEV dm aop (bitCur dm lv b) (stashedEV core kr)
      (bitKind dm b.kind b.width) kr) bfOpEV_t
      (QR.bfOp hs.sane hc rfl rfl hcur (QR.stashed hs.sane hc hsc kr y fr) hn1 fun _ _ _ _ h => qstashed_int h)).mono
        fun m _ w m' f hw => ⟨f, ?_⟩
    obtain ⟨v, hv, hw⟩ := qmap_ok hw
    obtain ⟨z, rfl⟩ := qbfUpd_int hv
    exact qmap_of (qnum_of hv rfl) hw

/-- A compound assignment to a bit-field (§6.5.16.2p3, `Elab.assignOpEV`,
which keeps the right operand in the scratch object and evaluates the lvalue
`lv` of its bytes again for each byte, as for `QR.bfStore`): the core
expression stores the value as the surface semantics does (`qbfUpdR`). -/
theorem QR.bfUpd (hs : PSane dm) (hc : ctx.dm = dm) {r1 : Mem → Except Err (SV × Mem × BFoot)}
    (hq1 : Quiet r1) {lv : Expr} {b : BitF} (hl : QL dm ctx env lv (qoff dm b.off r1))
    {core : Ident} {ps : Pointer} (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps)
    (hw0 : 0 < b.width) (hwk : b.width ≤ dm.width b.kind)
    (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
    (hj : ((b.bit / 8 + bfCount b.bit b.width : Nat) : Int) ≤ dm.maxValue (pdKind dm))
    {aop : DataModel.ArithOp} {re : Expr} {kr : IntKind}
    {R1 R2 : Mem → Except Err (SV × Mem × BFoot)}
    (hR1 : ∀ m v m' f, R1 m = .ok (v, m', f) → m' = m)
    (hcur : QR dm ctx env (bitRV dm lv b).e (.int (bitKind dm b.kind b.width)) R1)
    (hn1 : ∀ m v m' f, R1 m = .ok (v, m', f) → ∃ x, v = .int x)
    (hr : QN dm ctx env re kr R2) :
    QR dm ctx env (.comma (stashExpr core kr re) (bfStoreExpr dm lv core
        (Elab.toKind b.kind (bfOpEV dm aop (bitCur dm lv b) (stashedEV core kr)
          (bitKind dm b.kind b.width) kr)) b.bit b.width b.kind))
      (.int (bitKind dm b.kind b.width)) (qbfUpdR dm b ps aop kr r1 R1 R2) :=
  QR.stash hs hc hsc hr (QR.bfUpdIn hs hc hq1 hl hsc hw0 hwk hsw hj hR1 hcur hn1)

/-- The bit-field `b` at the address that is kept: at offset 0 there. -/
abbrev atPlace (b : BitF) : BitF := { b with off := 0 }

/-- The value kept in the scratch object, converted to its kind once more. -/
theorem QN.stashed (hs : PSane dm) (hc : ctx.dm = dm) {core : Ident} {ps : Pointer}
    (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps) (k : IntKind) (y : SV) :
    QN dm ctx env (stashedEV core k).e k (qmap (qstashed dm ps k y {}) fun _ w => .ok (.int (dm.convert k w.toInt))) :=
  (QR.stashed hs.sane hc hsc k y {}).toQN.mono fun m _ v m' fp h => by
    obtain ⟨w, hw, hg⟩ := qmap_ok h
    refine ⟨fp, ?_⟩
    unfold qstashed at hw ⊢
    obtain ⟨z, hz, hw⟩ := qbind_ok.1 hw
    split at hw
    rotate_left
    · cases hw
    rename_i e
    cases hw
    cases hg
    exact qnum_of (qbind_ok.2 ⟨z, hz, if_pos e⟩) (by simp only [SV.toInt_int, convert_convert hs.sane]; rfl)

/-- A simple assignment to a bit-field through its address (`qbfStoreP`,
`Elab.assignEV`). -/
theorem QR.bfStoreP (hs : PSane dm) (hc : ctx.dm = dm) {c core : Ident} {ps pp : Pointer}
    (hp : (env.lookup c <|> ctx.globals.lookup c) = some pp)
    (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps) {lv ve : Expr} {b : BitF}
    {r1 R : Mem → Except Err (SV × Mem × BFoot)} (hl : QL dm ctx env lv (qoff dm b.off r1))
    (hw0 : 0 < b.width) (hwk : b.width ≤ dm.width b.kind)
    (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
    (hj : ((b.bit / 8 + bfCount b.bit b.width : Nat) : Int) ≤ dm.maxValue (pdKind dm))
    (hv : QN dm ctx env ve b.kind (qmap R fun _ w => .ok (.int (dm.convert b.kind w.toInt)))) :
    QR dm ctx env (.comma (stashExpr core b.kind ve) (afterPre (placeExpr (some c) lv)
        (bfStoreExpr dm (bfVia (some c) lv) core (stashedEV core b.kind).e b.bit b.width b.kind)))
      (.int (bitKind dm b.kind b.width)) (qbfStoreP dm b ps pp r1 R) := by
  refine (QR.stash hs hc hsc hv fun y fr => QR.place hc hp hl
    (K := fun r => qbfStore dm (atPlace b) ps r (qstashed dm ps b.kind y {})) (fun q hq =>
      QR.bfStoreQ (b := atPlace b) hs hc (placed_quiet pp q) (QL.via hc hp hq) hsc hw0 hwk hsw hj
        (fun _ _ _ _ h => qstashed_mem h) (QN.stashed hs hc hsc b.kind _)) fr).mono ?_
  · intro m _ v m' fp h
    unfold qbfStoreP at h
    obtain ⟨⟨y, m1, fr⟩, h0, h⟩ := qbind_ok.1 h
    exact ⟨fp, qbind_ok.2 ⟨(.int (dm.convert b.kind y.toInt), m1, fr), qmap_of h0 rfl, h⟩⟩

/-- A compound assignment to a bit-field through its address (`qbfUpdP`,
`Elab.assignOpEV`). -/
theorem QR.bfUpdP (hs : PSane dm) (hc : ctx.dm = dm) {c core : Ident} {ps pp : Pointer}
    (hp : (env.lookup c <|> ctx.globals.lookup c) = some pp)
    (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps) {lv re : Expr} {b : BitF}
    {r1 R2 : Mem → Except Err (SV × Mem × BFoot)} (hl : QL dm ctx env lv (qoff dm b.off r1))
    (hw0 : 0 < b.width) (hwk : b.width ≤ dm.width b.kind)
    (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
    (hj : ((b.bit / 8 + bfCount b.bit b.width : Nat) : Int) ≤ dm.maxValue (pdKind dm))
    {aop : DataModel.ArithOp} {kr : IntKind} (hr : QN dm ctx env re kr R2) :
    QR dm ctx env (.comma (stashExpr core kr re) (afterPre (placeExpr (some c) lv)
        (bfStoreExpr dm (bfVia (some c) lv) core
          (Elab.toKind b.kind (bfOpEV dm aop (bitCur dm (bfVia (some c) lv) b) (stashedEV core kr)
            (bitKind dm b.kind b.width) kr)) b.bit b.width b.kind)))
      (.int (bitKind dm b.kind b.width)) (qbfUpdP dm b ps pp aop kr r1 R2) :=
  QR.stash hs hc hsc hr fun y fr => QR.place hc hp hl
    (K := fun r => qbfStore dm (atPlace b) ps r (qbfUpd dm aop (bfKind dm b.kind b.width) kr (qbfGet dm (atPlace b) r)
      (qstashed dm ps kr y fr))) (fun q hq =>
      QR.bfUpdIn (b := atPlace b) hs hc (placed_quiet pp q) (QL.via hc hp hq) hsc hw0 hwk hsw hj
        (fun _ _ _ _ h => qbfGet_mem (placed_quiet pp q) h)
        (QR.bfGet (b := atPlace b) hs hc (placed_quiet pp q) (QL.via hc hp hq) hw0 hwk hsw hj)
        (fun _ _ _ _ h => qbfGet_int h) y fr) fr

/-- `QR.bfStoreP` with the structure determined first (`qbfStoreL`). -/
theorem QR.bfStoreL (hs : PSane dm) (hc : ctx.dm = dm) {c core : Ident} {ps pp : Pointer}
    (hp : (env.lookup c <|> ctx.globals.lookup c) = some pp)
    (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps) {lv ve : Expr} {b : BitF}
    {r1 R : Mem → Except Err (SV × Mem × BFoot)} (hl : QL dm ctx env lv (qoff dm b.off r1))
    (hw0 : 0 < b.width) (hwk : b.width ≤ dm.width b.kind)
    (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
    (hj : ((b.bit / 8 + bfCount b.bit b.width : Nat) : Int) ≤ dm.maxValue (pdKind dm))
    (hv : QN dm ctx env ve b.kind (qmap R fun _ w => .ok (.int (dm.convert b.kind w.toInt)))) :
    QR dm ctx env (afterPre (placeExpr (some c) lv) (.comma (stashExpr core b.kind ve)
        (bfStoreExpr dm (bfVia (some c) lv) core (stashedEV core b.kind).e b.bit b.width b.kind)))
      (.int (bitKind dm b.kind b.width)) (qbfStoreL dm b ps pp r1 R) :=
  QR.placeL hc hp hl fun q hq => (QR.stash hs hc hsc hv
    (F := fun y _ => qbfStore dm (atPlace b) ps (placed dm pp q) (qstashed dm ps b.kind y {})) fun y _ =>
    QR.bfStoreQ (b := atPlace b) hs hc (placed_quiet pp q) (QL.via hc hp hq) hsc hw0 hwk hsw hj
      (fun _ _ _ _ h => qstashed_mem h) (QN.stashed hs hc hsc b.kind y)).mono fun m _ v m' fp h => by
    obtain ⟨⟨y, m1, fr⟩, h0, h⟩ := qbind_ok.1 h
    exact ⟨fp, qbind_ok.2 ⟨(.int (dm.convert b.kind y.toInt), m1, fr), qmap_of h0 rfl, h⟩⟩

/-- `QR.bfUpdP` with the structure determined first (`qbfUpdL`). -/
theorem QR.bfUpdL (hs : PSane dm) (hc : ctx.dm = dm) {c core : Ident} {ps pp : Pointer}
    (hp : (env.lookup c <|> ctx.globals.lookup c) = some pp)
    (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps) {lv re : Expr} {b : BitF}
    {r1 R2 : Mem → Except Err (SV × Mem × BFoot)} (hl : QL dm ctx env lv (qoff dm b.off r1))
    (hw0 : 0 < b.width) (hwk : b.width ≤ dm.width b.kind)
    (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
    (hj : ((b.bit / 8 + bfCount b.bit b.width : Nat) : Int) ≤ dm.maxValue (pdKind dm))
    {aop : DataModel.ArithOp} {kr : IntKind} (hr : QN dm ctx env re kr R2) :
    QR dm ctx env (afterPre (placeExpr (some c) lv) (.comma (stashExpr core kr re)
        (bfStoreExpr dm (bfVia (some c) lv) core
          (Elab.toKind b.kind (bfOpEV dm aop (bitCur dm (bfVia (some c) lv) b) (stashedEV core kr)
            (bitKind dm b.kind b.width) kr)) b.bit b.width b.kind)))
      (.int (bitKind dm b.kind b.width)) (qbfUpdL dm b ps pp aop kr r1 R2) :=
  QR.placeL hc hp hl fun q hq => QR.stash hs hc hsc hr fun y fr =>
    QR.bfUpdIn (b := atPlace b) hs hc (placed_quiet pp q) (QL.via hc hp hq) hsc hw0 hwk hsw hj
      (fun _ _ _ _ h => qbfGet_mem (placed_quiet pp q) h)
      (QR.bfGet (b := atPlace b) hs hc (placed_quiet pp q) (QL.via hc hp hq) hw0 hwk hsw hj)
      (fun _ _ _ _ h => qbfGet_int h) y fr

/-- The value of a bit-field of a structure that an expression with side effects
designates (`qbfGetP`, `Elab.rval`). -/
theorem QR.bfGetP (hs : PSane dm) (hc : ctx.dm = dm) {c : Ident} {pp : Pointer}
    (hp : (env.lookup c <|> ctx.globals.lookup c) = some pp) {lv : Expr} {b : BitF}
    {r1 : Mem → Except Err (SV × Mem × BFoot)} (hl : QL dm ctx env lv (qoff dm b.off r1))
    (hw0 : 0 < b.width) (hwk : b.width ≤ dm.width b.kind)
    (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
    (hj : ((b.bit / 8 + bfCount b.bit b.width : Nat) : Int) ≤ dm.maxValue (pdKind dm)) :
    QR dm ctx env (afterPre (placeExpr (some c) lv) (bitRV dm (bfVia (some c) lv) b).e)
      (.int (bitKind dm b.kind b.width)) (qbfGetP dm b pp r1) := by
  refine (QR.place hc hp hl (K := fun r => qbfGet dm (atPlace b) r) (fun q hq =>
    QR.bfGet (b := atPlace b) hs hc (placed_quiet pp q) (QL.via hc hp hq) hw0 hwk hsw hj) {}).mono
      fun m _ v m' fp h => ?_
  unfold qbfGetP at h
  obtain ⟨⟨p, m1, fl⟩, h1, h⟩ := qbind_ok.1 h
  dsimp only at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rename_i hh
  obtain ⟨m2, h2, h⟩ := qbind_ok.1 h
  obtain ⟨u, h3, h⟩ := qbind_ok.1 h
  obtain ⟨⟨w, m3, f3⟩, h4, h⟩ := qbind_ok.1 h
  cases h
  exact qbfPlaced_of h1 (by simpa using hh) h2 h3 h4

/-- `E++` or `E--` on a bit-field through its address (`qbfPostP`,
`Elab.assignOpEV`). -/
theorem QR.bfPostP (hs : PSane dm) (hc : ctx.dm = dm) {c core : Ident} {ps pp : Pointer}
    (hp : (env.lookup c <|> ctx.globals.lookup c) = some pp)
    (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps) {lv : Expr} {b : BitF}
    {r1 : Mem → Except Err (SV × Mem × BFoot)} (hl : QL dm ctx env lv (qoff dm b.off r1))
    (hw0 : 0 < b.width) (hwk : b.width ≤ dm.width b.kind)
    (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
    (hj : ((b.bit / 8 + bfCount b.bit b.width : Nat) : Int) ≤ dm.maxValue (pdKind dm))
    {aop : DataModel.ArithOp} (haop : aop.isShift = false) :
    QR dm ctx env (afterPre (placeExpr (some c) lv) (bfPostExpr dm (bfVia (some c) lv) core b
        (Elab.toKind b.kind (bfOpEV dm aop (postCur dm core b) oneEV (bitKind dm b.kind b.width) .int))))
      (.int (bitKind dm b.kind b.width)) (qbfPostP dm b ps pp aop r1) :=
  QR.place hc hp hl (K := fun r => qbfPost dm (atPlace b) ps aop r (qbfGet dm (atPlace b) r)) (fun q hq =>
    QR.bfPost (b := atPlace b) hs hc (placed_quiet pp q) (QL.via hc hp hq) hsc hw0 hwk hsw hj haop
      (fun _ _ _ _ h => qbfGet_mem (placed_quiet pp q) h)
      (QR.bfGet (b := atPlace b) hs hc (placed_quiet pp q) (QL.via hc hp hq) hw0 hwk hsw hj)) {}

/-- What the elaborator gives for a bit-field of the fragment, which the
surface semantics reads (§6.3.2.1p2, `bfMem`): an lvalue with its bits,
whose conversion (`rval`, which keeps the state) is a value of the
promoted type (§6.3.1.1p2) that refines `qrun`. -/
def BfRes (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (e : Ast.Expr) (s : Elab.St)
    (v : EV) (s' : Elab.St) (c : Cl) : Prop :=
  bfExpr e = true ∧
  ∃ k, c = .rv (.int k) ∧ PKeeps s s' ∧ ∃ v', Elab.rval v s' = .ok (v', s') ∧ v'.lv = false ∧
    v'.fn = false ∧ v'.nullVoid = false ∧ v'.t = .int k ∧
    QR dm ctx env v'.e (.int k) (fun m => qrun dm σ m e)

/-- What the elaborator gives for a function designator of the fragment
(`fnDes`, or `*E` of a pointer to a function, `derefE`), which the surface semantics converts to a pointer to the
function (§6.3.2.1p4): a designator of a function of the type `t`
(`EV.fn`), whose conversion (`rval`, which keeps the state) is the
pointer, which refines `qrun`. -/
def FnRes (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (e : Ast.Expr) (s : Elab.St)
    (v : EV) (s' : Elab.St) (c : Cl) : Prop :=
  ((fnDes σ e).isSome || derefE e) = true ∧ ∃ t, c = .rv (.pointer {} t) ∧ PKeeps s s' ∧ v.fn = true ∧ v.t = t ∧
    QR dm ctx env v.e (.pointer {} t) (fun m => qrun dm σ m e)

/-- What the elaborator gives for an expression of the fragment: as
`QRes` says, for a bit-field as `BfRes` says, or for a function
designator as `FnRes` says. -/
def QResB (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (e : Ast.Expr) (s : Elab.St)
    (v : EV) (s' : Elab.St) (c : Cl) : Prop :=
  QRes dm σ ctx env e s v s' c ∨ BfRes dm σ ctx env e s v s' c ∨ FnRes dm σ ctx env e s v s' c

/-- Function-to-pointer conversion by the elaborator (§6.3.2.1p4). -/
theorem rval_fn {v : EV} (h : v.fn = true) (s : Elab.St) :
    Elab.rval v s = .ok ({ e := v.e, t := .pointer {} v.t }, s) := by
  unfold rval; simp [h, pure, StateT.pure, Except.pure]

theorem QResB.pkeeps {e : Ast.Expr} {c : Cl} {s s1 : Elab.St} {v0 : EV}
    (h : QResB dm σ ctx env e s v0 s1 c) : PKeeps s s1 := by
  rcases h with h | ⟨_, _, _, hk, _⟩ | ⟨_, _, _, hk, _⟩
  · cases c <;> exact h.1
  · exact hk
  · exact hk

/-- The value of a bit-field of the fragment, as `Elab.bitAssign` reads
it (`bitCur`), refines `qrun` (§6.3.2.1p2), from what `elab_peff` says
of the bit-field. -/
theorem bfCur_qr (hs : PSane dm) (hc : ctx.dm = dm) {s s1 : Elab.St} {vb : EV}
    {k : CompositeKind} {tag rn : String} {c : Bool} {b : BitF} {l : Ast.Expr} {cl : Cl}
    (ha : PAgrees dm σ s ctx env) (freeb : effectFree vb.e = true) (volb : vb.volatile = false)
    (hkind : bitKind dm b.kind b.width = bfKind dm b.kind b.width)
    (h : QResB dm σ ctx env l s (bitEV vb k tag rn c b) s1 cl) :
    QR dm ctx env (bitCur dm (.member vb.e k tag rn) b).e
      (.int (bitKind dm b.kind b.width)) (fun m => qrun dm σ m l) := by
  rcases h with h | ⟨-, kk, rfl, hk1, v', hrv, -, -, -, ht, evr⟩ | ⟨-, -, -, -, hf, -⟩
  · cases cl with
    | lv => exact absurd h.2.2.1 (by simp [bitEV])
    | rv => exact absurd h.2.2.1 (by simp [bitEV])
  · rw [rval_bitEV ((ha.keep hk1).dm) freeb volb hkind] at hrv
    simp only [Except.ok.injEq, Prod.mk.injEq] at hrv
    obtain ⟨rfl, -⟩ := hrv
    simp only [bitRV, CType.int.injEq] at ht
    subst ht
    rw [hkind]
    exact evr
  · exact absurd hf (by simp [bitEV])

/-- An lvalue of the fragment is no bit-field. -/
theorem QResB.lv {e : Ast.Expr} {t : CType} {q : Qual} {s s1 : Elab.St} {v0 : EV}
    (h : QResB dm σ ctx env e s v0 s1 (.lv t q)) : QRes dm σ ctx env e s v0 s1 (.lv t q) := by
  rcases h with h | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
  · exact h
  · cases h
  · cases h

/-- An operand: the elaborator's value of it, converted (`rval`). -/
theorem QResB.rval (hs : PSane dm) (hc : ctx.dm = dm) {e : Ast.Expr} {c : Cl} {s s1 s2 : Elab.St}
    {v0 v : EV} (ha : PAgrees dm σ s ctx env) (hp : qty dm σ e = some c)
    (h : QResB dm σ ctx env e s v0 s1 c)
    (hr : Elab.rval v0 s1 = .ok (v, s2)) :
    PKeeps s s2 ∧ v.lv = false ∧ v.fn = false ∧ v.t = c.vt ∧
      QR dm ctx env v.e c.vt (fun m => qval dm σ m e) := by
  rcases h with h | ⟨-, k, rfl, hk, v', h1, h2, h3, -, h4, h5⟩ | ⟨-, t, rfl, hk, hf, ht, h5⟩
  · exact h.rval hs hc ha hp hr
  · rw [h1] at hr
    cases hr
    refine ⟨hk, h2, h3, h4, h5.mono fun m _ w m' fp hw => ?_⟩
    obtain ⟨v, m1, f, h1, h2, rfl⟩ := qval_ok (by rw [hp]; rintro _ _ ⟨⟩; all_goals first | rfl | exact ldVol_nv) hw
    simp only [hp, lconv, pure, Except.pure, Except.ok.injEq] at h2
    subst h2
    exact ⟨f, by simpa [hp, vrdMem] using h1⟩
  · rw [rval_fn hf] at hr
    cases hr
    refine ⟨hk, rfl, rfl, by simp [ht, Cl.vt], h5.mono fun m _ w m' fp hw => ?_⟩
    obtain ⟨v, m1, f, h1, h2, rfl⟩ := qval_ok (by rw [hp]; rintro _ _ ⟨⟩; all_goals first | rfl | exact ldVol_nv) hw
    simp only [hp, lconv, pure, Except.pure, Except.ok.injEq] at h2
    subst h2
    exact ⟨f, by simpa [hp, vrdMem] using h1⟩

theorem QResB.rval_nv (hs : PSane dm) (hc : ctx.dm = dm) {e : Ast.Expr} {c : Cl}
    {s s1 s2 : Elab.St} {v0 v : EV} (ha : PAgrees dm σ s ctx env) (hp : qty dm σ e = some c)
    (h : QResB dm σ ctx env e s v0 s1 c) (hr : Elab.rval v0 s1 = .ok (v, s2)) :
    NVOk e v = true := by
  rcases h with h | ⟨-, k, rfl, hk, v', h1, -, -, h3, h4, -⟩ | ⟨-, t, rfl, hk, hf, -⟩
  · exact h.rval_nv hs hc ha hp hr
  · rw [h1] at hr
    cases hr
    simp [NVOk, h3, aggOk, h4]
  · rw [rval_fn hf] at hr
    cases hr
    simp [NVOk, aggOk]

theorem qtyArgs_length {o : Bool} : ∀ (as : List Ast.Expr) (ts : List CType),
    qtyArgs dm σ o as ts = true → as.length = ts.length
  | [], [], _ => rfl
  | _ :: as, _ :: ts, h => by
    simp only [qtyArgs, Bool.and_eq_true] at h
    simp [qtyArgs_length as ts h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [qtyArgs] at h

theorem qtyArgs_trailing {o : Bool} : ∀ (as : List Ast.Expr) (ts : List CType), qtyArgs dm σ o as ts = true →
    ∀ a t, as.getLast? = some a → ts.getLast? = some t → (isTrailing a = true ↔ t = argsTy)
  | [], _, _, _, _, h, _ => by cases h
  | _ :: _, [], h, _, _, _, _ => by simp [qtyArgs] at h
  | [a], t :: ts, h, a', t', ha, ht => by
    have hl := qtyArgs_length _ _ h
    obtain rfl : ts = [] := List.eq_nil_of_length_eq_zero (by simpa using hl.symm)
    simp only [List.getLast?_singleton, Option.some.injEq] at ha ht
    subst ha ht
    simp only [qtyArgs, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.2, beq_iff_eq]
  | _ :: _ :: _, [_], h, _, _, _, _ => by have := qtyArgs_length _ _ h; simp at this
  | a :: b :: as, t :: u :: ts, h, a', t', ha, ht => by
    rw [List.getLast?_cons_cons] at ha ht
    rw [qtyArgs, Bool.and_eq_true] at h
    exact qtyArgs_trailing (b :: as) (u :: ts) h.2 a' t' ha ht

/-- The elaborator on `E.f` and `E->f`, where it gives for `E`, and for its value, a core
expression that is not to be evaluated twice where `volIn` says so (`hfree`): it selects `f`
of a core lvalue of the structure, which evaluates as the surface semantics evaluates `E` (`qbase`). -/
theorem elab_bfStruct (hs : PSane dm) (hc : ctx.dm = dm) {e : Ast.Expr} {arrow : Bool} {f : String}
    {n : Nat} {s s1 : Elab.St} {v : EV} {ce : Cl} {k : CompositeKind} {tag : String} {q : Qual}
    (ha : PAgrees dm σ s ctx env) (hq : qty dm σ e = some ce)
    (ih : ∀ v0 s0, elabExpr n e s = .ok (v0, s0) → QResB dm σ ctx env e s v0 s0 ce)
    (hbase : ce.base arrow = some (.composite k tag, q))
    (hfree : ∀ b0, pureE e = true → volBase arrow (volIn dm σ e) (some ce) = some b0 →
      ∀ v0 s0, elabExpr n e s = .ok (v0, s0) → (arrow = false → effectFree v0.e = !b0) ∧ ∀ v1 s1, rval v0 s0 = .ok (v1, s1) → arrow = true → effectFree v1.e = !b0)
    (he : elabExpr (n + 1) (.member e arrow f) s = .ok (v, s1)) :
    ∃ vb s2, PKeeps s s2 ∧ vb.t = .composite k tag ∧ vb.const = q.const ∧ vb.volatile = q.volatile ∧
      QL dm ctx env vb.e (fun m => qbase dm σ m (.member e arrow f)) ∧
      (∀ b0, pureE e = true → volBase arrow (volIn dm σ e) (some ce) = some b0 → effectFree vb.e = !b0) ∧
      (arrow = false → ∃ v0 s0, elabExpr n e s = .ok (v0, s0) ∧ vb.e = v0.e) ∧
      (selectMember vb f >>= fun m => markSrc e vb.e m) s2 = .ok (v, s1) := by
  cases arrow with
  | false =>
    cases ce with
    | rv _ => simp [Cl.base] at hbase
    | lv t0 q0 =>
    simp only [Cl.base, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbase
    obtain ⟨rfl, rfl⟩ := hbase
    rw [elabExpr] at he
    el_simp at he
    obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
    obtain ⟨k1, f1, b1, l1, t1, q1, vol1, ev1, -⟩ := (ih v0 s0 h1).lv
    have hf0 := fun b0 hp hb => (hfree b0 hp hb _ _ h1).1 rfl
    dsimp only at he
    simp only [l1, t1] at he
    exact ⟨v0, s0, k1, t1, q1, vol1, by simpa only [qbase, Bool.false_eq_true, ↓reduceIte] using ev1, hf0,
      fun _ => ⟨v0, _, h1, rfl⟩, he⟩
  | true =>
    simp only [Cl.base, ↓reduceIte] at hbase
    split at hbase
    rotate_left
    · cases hbase
    rename_i q' t' hvt
    simp only [Option.some.injEq, Prod.mk.injEq] at hbase
    obtain ⟨rfl, rfl⟩ := hbase
    have hw := (qty_wf e hq).vt
    rw [hvt] at hw
    replace hw := objTy_ptr_comp hw
    rw [elabExpr] at he
    el_simp at he
    obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
    simp only [↓reduceIte] at h1
    obtain ⟨⟨va, sa⟩, h2, h1⟩ := bind_ok.1 h1
    obtain ⟨⟨vb, sb⟩, h3, h1⟩ := bind_ok.1 h1
    obtain ⟨kb, lb, fb, tb, evb⟩ := (ih _ _ h2).rval hs hc ha hq h3
    have hf0 := fun b0 hp hb => (hfree b0 hp hb _ _ h2).2 _ _ h3 rfl
    have hab := ha.keep kb
    rw [hvt] at tb evb
    dsimp only at h1
    rw [derefEV_eq tb (σ := σ) (by simpa using hw) sb hab.guard] at h1
    cases h1
    dsimp only at he
    exact ⟨_, _, kb, rfl, rfl, rfl, by simpa only [qbase, ↓reduceIte, qval_def] using QL.deref evb,
      fun hp => by simpa [effectFree] using hf0 hp, nofun, he⟩

/-- The elaborator on `E.f` and `E->f` where `f` is a bit-field of the
fragment (§6.5.2.3p3, p4), and it gives for `E`, and for its value, a core
expression that is not to be evaluated twice where `volIn` says so (`hfree`): the bit-field of a core lvalue of the
structure, which evaluates as the surface semantics evaluates `E` (`qbase`),
without effects, and is not volatile. -/
theorem elab_bfLv (hs : PSane dm) (hc : ctx.dm = dm) {e : Ast.Expr} {arrow : Bool} {f : String}
    {n : Nat} {s s1 : Elab.St} {v : EV} {ce : Cl} {k : CompositeKind} {tag : String} {q : Qual} {b : BitF}
    (ha : PAgrees dm σ s ctx env) (hq : qty dm σ e = some ce)
    (ih : ∀ v0 s0, elabExpr n e s = .ok (v0, s0) → QResB dm σ ctx env e s v0 s0 ce)
    (hbase : ce.base arrow = some (.composite k tag, q)) (hqv : q.volatile = false)
    (hbf : bfOf dm σ k tag f = some b)
    (hfree : ∀ b0, pureE e = true → volBase arrow (volIn dm σ e) (some ce) = some b0 →
      ∀ v0 s0, elabExpr n e s = .ok (v0, s0) → (arrow = false → effectFree v0.e = !b0) ∧ ∀ v1 s1, rval v0 s0 = .ok (v1, s1) → arrow = true → effectFree v1.e = !b0)
    (he : elabExpr (n + 1) (.member e arrow f) s = .ok (v, s1)) :
    ∃ vb rn tr, PKeeps s s1 ∧ v = bitEV vb k tag rn (σ.cq k tag f).const b (if pureE e && effectFree vb.e then none else some e) ∧
      memberOffset? σ.tags k tag rn = some (b.off, tr) ∧
      QL dm ctx env vb.e (fun m => qbase dm σ m (.member e arrow f)) ∧ vb.volatile = false ∧
      (∀ b0, pureE e = true → volBase arrow (volIn dm σ e) (some ce) = some b0 → effectFree vb.e = !b0) ∧ vb.const = q.const ∧
      (arrow = false → ∃ v0 s0, elabExpr n e s = .ok (v0, s0) ∧ vb.e = v0.e) := by
  obtain ⟨vb, s2, k1, t1, c1, v1, ev, hf, he0, h⟩ := elab_bfStruct hs hc ha hq ih hbase hfree he
  obtain ⟨rn, tr, hr, hx⟩ := selectMarked_bits (ha.keep k1) t1 (by rw [v1]; exact hqv) hbf h
  cases hx
  exact ⟨vb, rn, tr, k1, rfl, hr, ev, by rw [v1]; exact hqv, hf, c1, he0⟩

/-- A call of the fragment passes the arguments after the named ones as one,
which the elaborator takes as it is. -/
theorem qtyArgs_callForm {o : Bool} {as : List Ast.Expr} {ts : List CType} (h : qtyArgs dm σ o as ts = true)
    (h8 : ts.length ≤ 8) : callForm as ts false = (as, ts, false) :=
  callForm_eq (qtyArgs_length as ts h) h8 (qtyArgs_trailing as ts h)

/-- A pointer argument is passed as it is (`argConv`). -/
theorem QR.argPtr {q : Quals} {u : CType} {ce : Expr} {R : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce (.pointer q u) R) :
    QR dm ctx env ce (.pointer q u) (qmap R fun _ x => .ok (argConv dm (.pointer q u) x)) := by
  refine fun m hm x m' fp hx => ?_
  obtain ⟨y, e1, hx⟩ := qmap_ok hx
  simp only [argConv, Except.ok.injEq] at hx
  subst hx
  have hy := h m hm _ _ _ e1
  obtain ⟨p, rfl⟩ := hy.1.ptr
  exact hy

/-- A value of a pointer type converted as if by assignment to a pointer
type (§6.5.16.1p1, p2): the elaborator's conversion refines
`ptrConvRun`. Either the types are the same, or one points to `void`;
a null pointer constant of type `void *` is the null pointer
(§6.3.2.3p3). -/
theorem QR.ptrConvert (hc : ctx.dm = dm) {a : Ast.Expr} {c : Cl} {s : Elab.St} {nz nv0 : Bool}
    (hp : qty dm σ a = some c)
    (ha : PAgrees dm σ s ctx env) {v : EV} (nv : NVOk a v = true) {q r' : Quals} {u b : CType}
    (hvt : c.vt = .pointer r' b) (t2 : v.t = .pointer r' b)
    (ev2 : QR dm ctx env v.e (.pointer r' b) fun m => qval dm σ m a)
    (hok : ptrAsg (.pointer q u) (.pointer r' b) nz nv0 = true) (hnv : nv0 = true → v.nullVoid = true) {w : String} {e : Expr} {s3 : Elab.St}
    (hu : (u = .void ∨ opTy σ.tags u = true) ∨ (q = {} ∧ fnTy σ.tags u = true))
    (h3 : convertTo (.pointer q u) v w s = .ok (e, s3)) :
    s3 = s ∧ QR dm ctx env e (.pointer q u) (ptrConvRun dm (σ.fpAt dm a) (.pointer q u) (qty dm σ a)
      fun m => qval dm σ m a) := by
  rw [ptrConvRun_at]
  have hmap : (qty dm σ a).map Cl.vt = some (.pointer r' b) := by rw [hp, ← hvt]; rfl
  have hw := (qty_wf a hp).vt
  rw [hvt] at hw
  by_cases hne : CType.pointer r' b = .pointer q u
  · rw [ptrConvRun_self _ (hmap.trans (by rw [hne]))]
    cases hne
    rw [convertTo_self nv t2 hw] at h3
    simp only [Except.ok.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    exact ⟨rfl, ev2⟩
  · by_cases hn : v.nullVoid = true
    · -- a null pointer constant `(void *)0`: the null pointer
      obtain ⟨h1, h2⟩ := NVOk.null nv hn
      rw [t2] at h1
      cases h1
      rw [h2] at ev2
      unfold convertTo at h3
      simp only [t2, hn, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      rw [ptrConvRun_ne _ hmap hne]
      exact ⟨rfl, QR.nullVoidConv ev2⟩
    have hok' : ((compatible u b || (u == .void && !funTy b) || (b == .void && !funTy u)) &&
        ((q.const || !r'.const) && (q.volatile || !r'.volatile))) = true := by
      have : nv0 = false := by
        cases e : nv0
        · rfl
        · exact absurd (hnv e) hn
      simpa [ptrAsg, hne, this, and_assoc] using hok
    rw [Bool.and_eq_true] at hok'
    rw [convertTo_vptr t2 hne hok'.1 hok'.2] at h3
    simp only [Except.ok.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    rw [ptrConvRun_ne _ hmap hne]
    refine ⟨rfl, ?_⟩
    split
    · rename_i hn
      obtain ⟨h1, h2⟩ := NVOk.null nv hn
      rw [t2] at h1
      cases h1
      rw [h2] at ev2
      exact QR.nullVoidConv ev2
    · exact QR.ptrCast hc (sizeAlign_ptee_ext (q := q) ha.ctenv (objTy_ptr.2 hu)) ev2 _

/-- A pointer operand of a conditional operator converted to the pointer
type `T` of the result (§6.5.15p6): a null pointer constant `(void *)0`
the null pointer of `T` (§6.3.2.3p3), and another pointer as `pconv`
converts it if `T` is not its type (`condArm`). -/
theorem QR.condPtrArm (hc : ctx.dm = dm) {x : Ast.Expr} {cx : Cl} {s : Elab.St}
    (hp : qty dm σ x = some cx) (ha : PAgrees dm σ s ctx env) {v : EV} (nv : NVOk x v = true)
    {q r' : Quals} {u b : CType} (hvt : cx.vt = .pointer r' b) (t2 : v.t = .pointer r' b)
    (ev : QR dm ctx env v.e (.pointer r' b) fun m => qval dm σ m x)
    (hu : v.nullVoid = true ∨ CType.pointer r' b = .pointer q u ∨ u = .void ∨ opTy σ.tags u = true) :
    QR dm ctx env (if v.nullVoid then .nullPtr (.pointer q u)
        else if CType.pointer r' b == .pointer q u then v.e
        else .cast (.pointer r' b) (.pointer q u) v.e) (.pointer q u)
      (condArm dm σ (.pointer q u) (qty dm σ x) fun m => qvalN dm σ m x) := by
  replace ev : QR dm ctx env v.e (.pointer r' b) fun m => qvalN dm σ m x := ev.numP
  have hmap : (qty dm σ x).map Cl.vt = some (.pointer r' b) := by rw [hp, ← hvt]; rfl
  have harm : condArm dm σ (.pointer q u) (qty dm σ x) (fun m => qvalN dm σ m x) =
      ptrConvRun dm σ (.pointer q u) (qty dm σ x) (fun m => qvalN dm σ m x) := by
    simp only [condArm, hmap]
  rw [harm]
  by_cases hne : CType.pointer r' b = .pointer q u
  · rw [ptrConvRun_self _ (hmap.trans (by rw [hne]))]
    cases hne
    split
    · rename_i hn
      obtain ⟨h1, h2⟩ := NVOk.null nv hn
      rw [h2] at ev
      rw [t2] at h1
      cases h1
      exact ev
    · simp only [beq_self_eq_true, ↓reduceIte]
      exact ev
  · rw [ptrConvRun_ne _ hmap hne]
    split
    · rename_i hn
      obtain ⟨h1, h2⟩ := NVOk.null nv hn
      rw [t2] at h1
      cases h1
      rw [h2] at ev
      exact QR.nullVoidConv ev
    · rename_i hn
      replace hu := (hu.resolve_left hn).resolve_left hne
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact QR.ptrCast hc (sizeAlign_objTy_ext ha.ctenv hu) ev _

/-- Whether the elaborator marks an operand as a null pointer constant of
type `void *` (`nullVoid`, §6.3.2.3p3) is what the surface semantics
says (`voidNull`), where it says it: an operand that is not a cast is
none (`NVOk`), and for a cast, `elab_voidNull`. -/
theorem nv_voidNull (hs : Sane dm) {x : Ast.Expr} {n : Nat} {s s1 s2 : Elab.St} {v0 v : EV}
    {b : Bool} (ha : IceAgrees dm σ s) (h1 : elabExpr n x s = .ok (v0, s1))
    (h2 : Elab.rval v0 s1 = .ok (v, s2)) (nv : NVOk x v = true)
    (hb : voidNull dm σ x = some b) : v.nullVoid = b := by
  cases hc : castE x
  · rw [voidNull_castE x hc] at hb
    cases hb
    exact NVOk.cast nv hc
  · obtain ⟨hl, hf, hn⟩ := elab_voidNull hs x n ha hc hb h1
    rw [rval_plain hf hl] at h2
    simp only [Except.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact hn

/-- The type the elaborator gives a conditional operator with two pointer
operands (§6.5.15p6) is the one `condPtr` gives, where the elaborator's
null pointer constants of type `void *` (`nullVoid`) are the surface
semantics' (`voidNull`, `nv_voidNull`). -/
theorem condPtr_sel {a1 b1 : EV} {x y : Ast.Expr} {qa qb : Quals} {ta tb T : CType}
    (nvA : ∀ b, voidNull dm σ x = some b → a1.nullVoid = b)
    (nvB : ∀ b, voidNull dm σ y = some b → b1.nullVoid = b)
    (wa : (ta == .void || opTy σ.tags ta) = true)
    (wb : (tb == .void || opTy σ.tags tb) = true)
    (hT : condPtr qa ta qb tb (voidNull dm σ x) (voidNull dm σ y) = some T) :
    ∃ q u, T = .pointer q u ∧
      (if a1.nullVoid = true then StateT.pure (CType.pointer
              { const := qa.const || qb.const, volatile := qa.volatile || qb.volatile } tb)
            else if b1.nullVoid = true then StateT.pure (CType.pointer
              { const := qa.const || qb.const, volatile := qa.volatile || qb.volatile } ta)
            else if compatible ta tb = true then StateT.pure (CType.pointer
              { const := qa.const || qb.const, volatile := qa.volatile || qb.volatile } (compositeTy ta tb))
            else if (ta == CType.void && !isFunc tb || tb == CType.void && !isFunc ta) = true then
              StateT.pure (CType.pointer
                { const := qa.const || qb.const, volatile := qa.volatile || qb.volatile } CType.void)
            else err (toString "the operands of ?: have the pointer types " ++
              toString (CType.pointer qa ta) ++ toString " and " ++
              toString (CType.pointer qb tb) ++ toString " (C17 6.5.15p3)") : E CType) =
            StateT.pure T := by
  have hfa := ptee_isFunc wa
  have hfb := ptee_isFunc wb
  simp only [condPtr] at hT
  split at hT
  · rename_i hab
    subst hab
    cases hT
    refine ⟨_, _, rfl, ?_⟩
    simp [compatible_ptee wa, compositeTy_self]
  rename_i hab
  rcases hx : voidNull dm σ x with _ | (_ | _)
  · simp [hx] at hT
  · have na := nvA _ hx
    rcases hy : voidNull dm σ y with _ | (_ | _)
    · simp [hx, hy] at hT
    · have nb := nvB _ hy
      simp only [hx, hy] at hT
      split at hT
      · rename_i hv
        cases hT
        have hcm : compatible ta tb = false := by
          rcases hv with rfl | rfl
          · cases tb <;> simp_all [compatible]
          · cases ta <;> simp_all [compatible]
        refine ⟨_, _, rfl, ?_⟩
        rcases hv with rfl | rfl
        · simp [na, nb, hcm, hfb]
        · have hta : (ta == CType.void) = false := by simpa using hab
          simp [na, nb, hcm, hfa, hta]
      · cases hT
    · have nb := nvB _ hy
      simp only [hx, hy, Option.some.injEq] at hT
      subst hT
      exact ⟨_, _, rfl, by simp [na, nb]⟩
  · have na := nvA _ hx
    simp only [hx, Option.some.injEq] at hT
    subst hT
    exact ⟨_, _, rfl, by simp [na]⟩


/-! ### Constants computed at translation -/

theorem CstV.sv_cst {c : CstV} {t : CType} (h : c.ty = t) : c.sv.cst t = c := by
  subst h; exact CstV.cst_sv c

/-- An operation with the storage `st` that has a value leaves the memory as it
is; if not `ld`, it need not where the value is a `long double`. -/
def NoStore (dm : DataModel) (ld : Bool) (st : FpStore) : Prop :=
  ∀ {o : FOp} {x : FVal} (m : Mem), o.val dm = some x → (ld = false → ∀ b, x ≠ .flt .longDouble b) →
    fpRun dm st o m = .ok (x, m)

theorem noStore_cst (st : FpStore) : NoStore dm false (cstStore dm st) :=
  fun m h hx => cstStore_nld h (hx rfl) m

/-- The scope `σ` is one where `fcValG dm ld ec` gives the values of
expressions: that of an expression in a program that runs, without an
enumeration constant (`fcVal`), or that of an initializer that is computed
before the program starts, whose operations use no storage (`PEnv.atStart`). -/
structure CstAt (σ : PEnv) (ld : Bool) (ec : String → Option Int) : Prop where
  enum : ∀ x v, ec x = some v → σ.ids x = some (.enumC v)
  start : ld = true → ∀ o m, σ.fst o m = some []
  run : ld = false → ec = fun _ => none

theorem CstAt.ofRun (σ : PEnv) : CstAt σ false (fun _ => none) := ⟨nofun, nofun, fun _ => rfl⟩

/-- The storage of the operations on an expression built from constants, where
those of type `long double` count only if none is used (`PEnv.atStart`). -/
theorem noStore_fpAt {ld : Bool} {ec : String → Option Int} (hσ : CstAt σ ld ec) {e : Ast.Expr} {c : CstV}
    (h : fcValG dm ld ec e = some c) : NoStore dm ld (σ.fpAt dm e).fst := by
  cases ld with
  | false =>
    rw [hσ.run rfl] at h
    rw [show (σ.fpAt dm e).fst = cstStore dm σ.fst by simp [PEnv.fpAt, fcVal, h]]
    exact noStore_cst _
  | true =>
    intro o x m hv _
    have : (σ.fpAt dm e).fst o m = some [] := by
      simp only [PEnv.fpAt]
      split
      · unfold cstStore
        split
        · exact hσ.start rfl _ _
        · rfl
      · exact hσ.start rfl _ _
    simp only [fpRun, hv, this, leave_nil]

/-- The conversion of a constant. -/
theorem fpConv_const (hs : PSane dm) {ld : Bool} {st : FpStore} (hst : NoStore dm ld st) {t : CType} {c0 c' : CstV}
    (hnt : ld = false → t ≠ .float .longDouble) {r : Mem → Except Err (SV × Mem × BFoot)}
    {m : Mem} (hft : fltConv t c0.ty = true) (hr : r m = .ok (c0.sv, m, {}))
    (hc : c0.conv dm t = some c') : fpConv dm st t c0.ty r m = .ok (c'.sv, m, {}) ∧ c'.ty = t ∧
      (c0.ok dm → c'.ok dm) := by
  by_cases ht : c0.ty = t
  · simp only [CstV.conv, ht, ↓reduceIte, Option.some.injEq] at hc
    subst hc
    refine ⟨?_, ht, id⟩
    refine qbind_ok.2 ⟨_, hr, ?_⟩
    dsimp only
    rw [CstV.cst_sv]
    have : convOp t c0 = none := by
      subst ht
      cases c0 <;> simp_all [convOp, CstV.ty, fltConv]
    rw [this]; rfl
  · simp only [CstV.conv, ht, ↓reduceIte] at hc
    split at hc
    · rename_i o ho
      obtain ⟨x, hx, hxc⟩ := Option.bind_eq_some_iff.1 hc
      obtain ⟨c2, k1, k2, k3, k4⟩ := convOp_val hs ho hx
      rw [hxc] at k1
      cases k1
      refine ⟨?_, k2, fun _ => k3⟩
      refine qbind_ok.2 ⟨_, hr, ?_⟩
      dsimp only
      rw [CstV.cst_sv, ho]
      refine qbind_ok.2 ⟨(c'.sv, m), runOp_ok.2 ⟨x, ?_, k4⟩, rfl⟩
      refine hst m hx (fun hl b hb => ?_)
      subst hb
      simp only [FVal.cst] at hxc
      split at hxc
      · exact hnt hl (by assumption)
      · cases hxc
    · split at hc
      · rename_i k k' x
        simp [fltConv, CstV.ty] at hft
      · cases hc

theorem cstOp_eq (op : Ast.BinOp) : cstOp op = arithOf op := by cases op <;> rfl

theorem cstCmp_eq (op : Ast.BinOp) : cstCmp op = cmpOf op := by cases op <;> rfl

/-- An integer constant converted to an integer type (§6.3.1.3). -/
theorem conv_int (hs : PSane dm) {k0 k : IntKind} {x : Int} {c : CstV} (h2 : (CstV.int k0 x).ok dm)
    (h : (CstV.int k0 x).conv dm (.int k) = some c) : c = .int k (dm.convert k x) := by
  simp only [CstV.conv, CstV.ty, convOp] at h
  by_cases hkk : k0 = k
  · subst hkk
    simp only [↓reduceIte, Option.some.injEq] at h
    rw [← h, inRange_convert hs h2]
  · simp only [CType.int.injEq, hkk, ↓reduceIte, Option.some.injEq] at h
    exact h.symm

/-- The type of a conditional operator on constants, one of a floating type. -/
theorem common_flt {y z : CstV} (h : (∃ k, y.ty = .float k) ∨ ∃ k, z.ty = .float k) :
    CstV.common dm y z = .float (fcomTy y.ty z.ty) := by
  cases y <;> cases z <;> first | rfl | (rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h)

theorem qseq_const {r : Mem → Except Err (SV × Mem × BFoot)} {m : Mem} {v : SV}
    (h : r m = .ok (v, m, {})) : qseq {} r m = .ok (v, m, {}) := by
  simp [qseq, h, BFoot.seq, bind, Except.bind, pure, Except.pure]

theorem qmap_const {r : Mem → Except Err (SV × Mem × BFoot)} {g : Mem → SV → Except UB SV} {m : Mem} {v w : SV}
    (h : r m = .ok (v, m, {})) (hg : g m v = .ok w) : qmap r g m = .ok (w, m, {}) := by
  simp [qmap, h, hg, lift, Except.mapError, bind, Except.bind, pure, Except.pure]

theorem primNames_specs : ∀ {ss : List Ast.Spec} {ks : List String}, primNames ss = some ks →
    primSpecs ss = some (ks, {})
  | [], ks, h => by cases h; rfl
  | .prim k :: ss, ks, h => by
    simp only [primNames, Option.map_eq_some_iff] at h
    obtain ⟨ks', h', rfl⟩ := h
    simp [primSpecs, primNames_specs h']
  | .storage _ :: _, _, h | .qual _ :: _, _, h | .func _ :: _, _, h | .su .. :: _, _, h | .suRef .. :: _, _, h
  | .enum .. :: _, _, h | .enumRef _ :: _, _, h | .typedefName _ :: _, _, h | .alignasT _ :: _, _, h
  | .alignasE _ :: _, _, h => by simp [primNames] at h

theorem lookup_memP {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | (x, y) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i he; cases h; rw [eq_of_beq he]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_memP h)

theorem castPrims_ty : ∀ x ∈ castPrims, primTy x.1 = some x.2 := by decide +kernel

theorem castNum_ty {ld : Bool} {st : String → Option (CompositeKind × String)} {td : String → Option (CType × Qual)}
    {tn : Ast.TypeName} {t : CType} (h : castNum ld tn = some t) :
    ltyName st td tn = some t ∧ ArithTy t := by
  unfold castNum at h
  split at h
  · rename_i ss
    obtain ⟨ks, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have h3 : primTy ks = some t := by
      cases ld with
      | false => exact castPrims_ty _ (lookup_memP h2)
      | true =>
        rcases List.mem_cons.1 (lookup_memP h2) with h | h
        · cases h; decide
        · exact castPrims_ty _ h
    refine ⟨by simp [ltyName, lbaseP, lbase, primNames_specs h1, h3, ptrDecl, restrictFn], ?_⟩
    simp only [primTy] at h3
    split at h3
    · cases h3; exact .inl ⟨_, rfl⟩
    · split at h3
      · rename_i k _
        split at h3
        · rename_i hk; cases h3; exact .inr ⟨_, rfl, hk⟩
        · cases h3
      · cases h3
  · cases h

/-- `fcVal` converts to no `long double` (`castPrims`). -/
theorem castNum_nld {tn : Ast.TypeName} {t : CType} (h : castNum false tn = some t) : t ≠ .float .longDouble := by
  unfold castNum at h
  split at h
  · obtain ⟨ks, -, h2⟩ := Option.bind_eq_some_iff.1 h
    have : ∀ x ∈ castPrims, x.2 ≠ .float .longDouble := by decide +kernel
    exact this _ (lookup_memP h2)
  · cases h

theorem qval_rv {e : Ast.Expr} {t : CType} (hq : qty dm σ e = some (.rv t)) {m : Mem} {v : SV}
    (h : qrun dm σ m e = .ok (v, m, {})) : (qrun dm σ m e >>= qconv dm σ (qty dm σ e)) = .ok (v, m, {}) := by
  rw [h, hq]
  simp [qconv, vjoin, lconv, rdOf, vrdOf, vrdMem, lift, Except.mapError, bind, Except.bind, pure, Except.pure]

theorem CstV.sv_num (c : CstV) : c.sv.num = .ok c.sv := by cases c <;> rfl

theorem qval_rvN {e : Ast.Expr} {c : CstV} (hq : qty dm σ e = some (.rv c.ty)) {m : Mem}
    (h : qrun dm σ m e = .ok (c.sv, m, {})) :
    (qrun dm σ m e >>= qconvN dm σ (qty dm σ e)) = .ok (c.sv, m, {}) := by
  rw [show (qrun dm σ m e >>= qconvN dm σ (qty dm σ e)) = qvalN dm σ m e from congrFun (qvalN_def dm σ e) m]
  exact qnum_of (qval_rv hq h) c.sv_num

/-- A cast between arithmetic types, one of them a floating type
(`castRun`). -/
theorem castRun_flt {tn : Ast.TypeName} {off : Option Nat} {e : Ast.Expr} {t vt : CType} {c : Option Cl}
    {r : Mem → Except Err (SV × Mem × BFoot)} {m : Mem} (hl : ltyName σ.stags σ.tds tn = some t)
    (hc : c.map Cl.vt = some vt) (hf : fltConv t vt = true) :
    castRun dm (σ.fpAt dm e) tn off c r m = fpConv dm (σ.fpAt dm e).fst t vt (qnum r) m := by
  have hl' : ltyName (σ.fpAt dm e).stags (σ.fpAt dm e).tds tn = some t := hl
  unfold castRun
  rw [hl', hc]
  cases t <;> cases vt <;> simp_all [fltConv]

/-- The storage of operations on floating types does not matter to another
cast. -/
theorem castRun_nf {tn : Ast.TypeName} {off : Option Nat} {e : Ast.Expr} {t vt : CType} (hl : ltyName σ.stags σ.tds tn = some t)
    {c : Option Cl} (hc : c.map Cl.vt = some vt) (hf : fltConv t vt = false)
    {r : Mem → Except Err (SV × Mem × BFoot)} {m : Mem} :
    castRun dm (σ.fpAt dm e) tn off c r m = castRun dm σ tn off c r m := by
  have hl' : ltyName (σ.fpAt dm e).stags (σ.fpAt dm e).tds tn = some t := hl
  unfold castRun
  rw [hl', hl, hc]
  cases t <;> cases vt <;> first | rfl | cases hf

/-- The comparison with 0 of an expression with the value of a constant
(`CstV.truth`): it is that of an integer, or one before the program starts,
which uses no storage. -/
theorem qtest_const {ld : Bool} {ec : String → Option Int} (hσ : CstAt σ ld ec) {c0 : CstV} {b : Bool}
    {r : Mem → Except Err (SV × Mem × BFoot)} (hr : ∀ m, r m = .ok (c0.sv, m, {})) (ht : c0.truth ld = some b) :
    ∃ w : Int, (∀ m, qtest dm σ.fst (some (.rv c0.ty)) r m = .ok (.int w, m, {})) ∧ (w != 0) = b := by
  cases c0 with
  | int k x => cases ht; exact ⟨x, hr, rfl⟩
  | flt k u =>
    simp only [CstV.truth, Option.ite_none_right_eq_some, Option.some.injEq] at ht
    obtain ⟨hl, rfl⟩ := ht
    refine ⟨if Ieee.nonzero (fmtOf k) u then 1 else 0, fun m => ?_, by cases Ieee.nonzero (fmtOf k) u <;> rfl⟩
    refine qbind_ok.2 ⟨_, hr m, qbind_ok.2 ⟨(_, m), runOp_ok.2 ⟨fbit (Ieee.nonzero (fmtOf k) u), ?_, rfl⟩, rfl⟩⟩
    simp only [fpRun, FOp.val, CstV.sv, SV.toBits, hσ.start hl, leave_nil]

/-- **A constant that is computed at translation is what the semantics
gives** (`fcValG`, §6.6p2): the type and the value of the expression, which
changes nothing. With constants of type `long double` (`ld`) this is so where
the operations use no storage. -/
theorem fcValG_run (hs : PSane dm) {ld : Bool} {ec : String → Option Int}
    (hσ : CstAt σ ld ec) :
    ∀ (e : Ast.Expr) {c : CstV}, fcValG dm ld ec e = some c →
    qty dm σ e = some (.rv c.ty) ∧ c.ok dm ∧ ArithTy c.ty ∧ (∀ m, qrun dm σ m e = .ok (c.sv, m, {})) ∧
      (ld = false → c.ty ≠ .float .longDouble)
  | .const (.int v k), c, h | .const (.char v k), c, h => by
    simp only [fcValG, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨hr, rfl⟩ := h
    exact ⟨by simp [qty, hr, CstV.ty], hr, .inl ⟨k, rfl⟩, fun m => by simp only [qrun]; rfl, fun _ => by simp [CstV.ty]⟩
  | .const (.float sp), c, h => by
    simp only [fcValG] at h
    obtain ⟨⟨k, b⟩, hf, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨-, h2, h3⟩ := fltConst_ok hf
    dsimp only at h
    split at h
    · cases h
    rename_i hkl
    cases h
    refine ⟨by simp [qty, hf, CstV.ty], h3, .inr ⟨k, rfl, h2⟩, fun m => ?_, fun hl h => hkl (by
      simp [hl, CType.float.inj h])⟩
    simp only [qrun, hf]
    cases k with
    | longDouble =>
      have hl : ld = true := by cases ld <;> simp_all
      exact qbind_ok.2 ⟨(.flt .longDouble b, m), runOp_ok.2 ⟨.flt .longDouble b, by
        simp only [fpRun, FOp.val, hσ.start hl, leave_nil], rfl⟩, rfl⟩
    | _ => rfl
  | .const (.kw _), _, h | .const (.ident _), _, h | .const (.str ..), _, h | .const (.punct _), _, h => by
    simp [fcValG] at h
  | .paren e, c, h => by
    simp only [fcValG] at h
    obtain ⟨h1, h2, h3, h4, hn⟩ := fcValG_run hs hσ e h
    exact ⟨by simp only [qty]; exact h1, h2, h3, fun m => by simp only [qrun]; exact h4 m, hn⟩
  | .unary op e, c, h => by
    have h0 := h
    simp only [fcValG] at h
    split at h
    · rename_i hop
      subst hop
      obtain ⟨c0, hc0, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨h1, h2, h3, h4, hn⟩ := fcValG_run hs hσ e hc0
      have h5 := fun m => qval_rvN h1 (h4 m)
      cases c0 with
      | int k x =>
        simp only [CstV.neg] at h
        split at h
        · rename_i z hz
          cases h
          refine ⟨by simp [qty, h1, CstV.ty, Cl.vt], ?_, .inl ⟨_, rfl⟩, fun m => ?_, fun _ => by simp [CstV.ty]⟩
          · exact dm.neg_inRange _ _ _ (hs.sane.width _) hz
          · simp only [qrun, show ("-" : String) ≠ "&" by decide, h1, fltOf, CstV.ty, Cl.vt, Option.map_some,
              ↓reduceIte, Option.isSome_none, Bool.false_eq_true, and_false, show ("-" : String) ≠ "!" by decide]
            refine qmap_of (h1 ▸ h5 m) ?_
            simp [show ("-" : String) ≠ "*" by decide, CstV.sv, SV.toInt, kindOfCl, CstV.ty, Cl.vt, hz,
              Functor.map, Except.map]
        · cases h
      | flt k b =>
        cases h
        have hk : fragFlt k = true := by
          rcases h3 with ⟨_, h⟩ | ⟨_, h, h'⟩ <;> cases h; exact h'
        refine ⟨by simp [qty, h1, CstV.ty, Cl.vt], ?_, h3, fun m => ?_, hn⟩
        · have := Fp.neg_width (fmtOf_shape k) (a := b) (by rw [fmtOf_width]; exact h2)
          rwa [fmtOf_width] at this
        · simp only [qrun, show ("-" : String) ≠ "&" by decide, h1, fltOf, CstV.ty, Cl.vt, Option.map_some,
            ↓reduceIte, Option.isSome_some, and_self, Option.getD_some]
          refine qbind_ok.2 ⟨_, h1 ▸ h5 m, qbind_ok.2 ⟨(.flt k (Ieee.neg (fmtOf k) b), m), runOp_ok.2 ⟨.flt k (Ieee.neg (fmtOf k) b), ?_, rfl⟩, rfl⟩⟩
          exact noStore_fpAt hσ h0 m rfl (fun hl b' hb => hn hl (by rw [(FVal.flt.inj hb).1]; rfl))
    · split at h
      · rename_i hop
        subst hop
        obtain ⟨c0, hc0, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨h1, h2, h3, h4, hn⟩ := fcValG_run hs hσ e hc0
        have h5 := fun m => qval_rvN h1 (h4 m)
        cases c0 with
        | int k x =>
          refine ⟨by simp [qty, h1, CstV.ty, CstV.pos, Cl.vt], dm.convert_inRange _ _ (hs.sane.width _),
            .inl ⟨_, rfl⟩, fun m => ?_, fun _ => by simp [CstV.ty, CstV.pos]⟩
          simp only [qrun, show ("+" : String) ≠ "&" by decide, h1, fltOf, CstV.ty, Cl.vt, Option.map_some,
              ↓reduceIte, Option.isSome_none, Bool.false_eq_true, and_false, show ("+" : String) ≠ "!" by decide]
          refine qmap_of (h1 ▸ h5 m) ?_
          simp [show ("+" : String) ≠ "*" by decide, show ("+" : String) ≠ "-" by decide,
            show ("+" : String) ≠ "~" by decide, show ("+" : String) ≠ "!" by decide, CstV.sv, CstV.pos, SV.toInt,
            kindOfCl, CstV.ty, Cl.vt, pure, Except.pure]
        | flt k b =>
          refine ⟨by simp [qty, h1, CstV.ty, CstV.pos, Cl.vt], h2, h3, fun m => ?_, hn⟩
          simp only [qrun, show ("+" : String) ≠ "&" by decide, h1, fltOf, CstV.ty, Cl.vt, Option.map_some,
            ↓reduceIte, Option.isSome_some, and_self, show ("+" : String) ≠ "-" by decide, false_and]
          exact h1 ▸ h5 m
      split at h
      · -- `!` (§6.5.3.3p5)
        rename_i hop
        subst hop
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨c0, hc0, ht⟩ := Option.bind_eq_some_iff.1 hb
        obtain ⟨h1, h2, h3, h4, hn⟩ := fcValG_run hs hσ e hc0
        obtain ⟨w, h5, rfl⟩ := qtest_const (dm := dm) hσ (fun m => qval_rvN h1 (h4 m)) ht
        refine ⟨?_, inRange_bit hs.sane _, .inl ⟨_, rfl⟩, fun m => ?_, fun _ => by simp [CstV.ty]⟩
        · cases c0 <;> simp [qty, h1, CstV.ty, Cl.vt]
        · have h5 := h5 m
          rw [← h1] at h5
          simp only [qrun, show ("!" : String) ≠ "&" by decide, show ("!" : String) ≠ "-" by decide,
            show ("!" : String) ≠ "+" by decide, false_and, ↓reduceIte]
          refine qmap_of h5 ?_
          simp [CstV.sv, SV.toInt, pure, Except.pure, bne]
      · -- `~` on an integer (§6.5.3.3p4)
        rename_i hm hp hnn
        split at h
        rotate_left
        · cases h
        rename_i k x hc0
        obtain ⟨h1, h2, h3, h4, hn⟩ := fcValG_run hs hσ e hc0
        have h5 := fun m => qval_rvN h1 (h4 m)
        split at h
        · rename_i hop
          subst hop
          cases h
          refine ⟨by simp [qty, h1, CstV.ty, Cl.vt], dm.bnot_inRange _ _ (hs.sane.width _), .inl ⟨_, rfl⟩,
            fun m => ?_, fun _ => by simp [CstV.ty]⟩
          simp only [qrun, show ("~" : String) ≠ "&" by decide, h1, fltOf, CstV.ty, Cl.vt, Option.map_some,
              ↓reduceIte, Option.isSome_none, Bool.false_eq_true, and_false, show ("~" : String) ≠ "!" by decide]
          refine qmap_of (h1 ▸ h5 m) ?_
          simp [show ("~" : String) ≠ "*" by decide, show ("~" : String) ≠ "-" by decide, CstV.sv, SV.toInt,
            kindOfCl, CstV.ty, Cl.vt, pure, Except.pure]
        · cases h
  | .binary op a b, c, h => by
    have h0 := h
    simp only [fcValG] at h
    split at h
    rotate_left 2
    · cases h
    rotate_left
    · -- a comparison (§6.5.8, §6.5.9)
      rename_i x y hop hx hy
      rcases hcop : cstCmp op with _ | cop <;> simp only [hcop] at h
      · -- `&&` and `||` (§6.5.13, §6.5.14)
        obtain ⟨a1, a2, a3, a4, an⟩ := fcValG_run hs hσ a hx
        obtain ⟨b1, b2, b3, b4, bn⟩ := fcValG_run hs hσ b hy
        split at h
        rotate_left
        · cases h
        rename_i x' y' htx hty
        cases h
        obtain ⟨xa, a5, rfl⟩ := qtest_const (dm := dm) hσ (fun m => qval_rvN a1 (a4 m)) htx
        obtain ⟨xb, b5, rfl⟩ := qtest_const (dm := dm) hσ (fun m => qval_rvN b1 (b4 m)) hty
        rw [← a1] at a5
        rw [← b1] at b5
        have hl : op = .land ∨ op = .lor := by cases op <;> simp_all [cstOp, cstCmp]
        refine ⟨?_, inRange_bit hs.sane _, .inl ⟨_, rfl⟩, fun m => ?_, fun _ => by simp [CstV.ty]⟩
        · have ha : testTy x.ty = true := by
            rcases a3 with ⟨_, h⟩ | ⟨_, h, h'⟩ <;> rw [h] <;> first | rfl | exact h'
          have hb : testTy y.ty = true := by
            rcases b3 with ⟨_, h⟩ | ⟨_, h, h'⟩ <;> rw [h] <;> first | rfl | exact h'
          rcases hl with rfl | rfl <;> simp only [qty, a1, b1, Cl.vt, ha, hb] <;> rfl
        · have hb : ∀ {w : SV}, .int (bit (xb != 0)) = w →
              qseq {} (qmap (qtest dm σ.fst (qty dm σ b) fun m => qrun dm σ m b >>= qconvN dm σ (qty dm σ b))
                fun _ vb => pure (.int (bit (vb.toInt != 0)))) m = .ok (w, m, {}) := by
            rintro w rfl
            exact qseq_const (qmap_const (v := .int xb) (b5 m) (by simp [SV.toInt, pure, Except.pure]))
          rcases hl with rfl | rfl
          · simp only [qrun, CstV.sv, ↓reduceIte]
            refine qbind_ok.2 ⟨(.int xa, m, {}), a5 m, ?_⟩
            by_cases hx0 : xa = 0
            · simp [hx0, SV.toInt, bit, BFoot.settle, pure, Except.pure]
            · simp only [SV.toInt, beq_iff_eq, hx0, ↓reduceIte]
              exact hb (by rw [show (xa != 0) = true by simpa using hx0, Bool.true_and])
          · simp only [qrun, CstV.sv, reduceCtorEq, ↓reduceIte]
            refine qbind_ok.2 ⟨(.int xa, m, {}), a5 m, ?_⟩
            by_cases hx0 : xa = 0
            · simp only [SV.toInt, beq_iff_eq, hx0, ↓reduceIte]
              exact hb (by simp)
            · simp [hx0, SV.toInt, bit, BFoot.settle, pure, Except.pure]
      rw [cstOp_eq] at hop
      rw [cstCmp_eq] at hcop
      obtain ⟨a1, a2, a3, a4, an⟩ := fcValG_run hs hσ a hx
      obtain ⟨b1, b2, b3, b4, bn⟩ := fcValG_run hs hσ b hy
      have a5 := fun m => qval_rvN a1 (a4 m)
      have b5 := fun m => qval_rvN b1 (b4 m)
      have hnl : ¬ (op = .land ∨ op = .lor) := by rintro (rfl | rfl) <;> cases hcop
      by_cases hfl : (∃ k, x.ty = .float k) ∨ ∃ k, y.ty = .float k
      · rw [CstV.cmp_flt hfl] at h
        have hK := fcomTy_frag a3 b3 hfl
        have hKn := fun hl => fcomTy_nld (an hl) (bn hl)
        generalize hKe : fcomTy x.ty y.ty = K at h hK hKn
        have hKt : ld = false → CType.float K ≠ .float .longDouble := fun hl h => hKn hl (CType.float.inj h)
        split at h
        rotate_left
        · cases h
        rename_i k1 u k2 v e1 e2
        obtain ⟨hct, hcs⟩ := cmp_cst h
        have g1 : fltConv (.float K) x.ty = true := by
          rcases a3 with ⟨_, h⟩ | ⟨_, h, -⟩ <;> rw [h] <;> rfl
        have g2 : fltConv (.float K) y.ty = true := by
          rcases b3 with ⟨_, h⟩ | ⟨_, h, -⟩ <;> rw [h] <;> rfl
        refine ⟨?_, ?_, .inl ⟨_, hct⟩, fun m => ?_, fun _ => by rw [hct]; simp⟩
        · have hq : fbinCl op K = some (.rv (.int .int)) := by simp [fbinCl, hop, hcop]
          rw [hct]
          simp only [qty, a1, b1, hnl, false_and, ↓reduceIte, Cl.vt]
          rcases a3 with ⟨i, hi⟩ | ⟨i, hi, -⟩ <;> rcases b3 with ⟨j, hj⟩ | ⟨j, hj, -⟩ <;>
            rw [hi, hj] at hKe ⊢ <;> simp only [fcomTy] at hKe ⊢
          · rcases hfl with ⟨k, h⟩ | ⟨k, h⟩
            · rw [hi] at h; cases h
            · rw [hj] at h; cases h
          all_goals (rw [hKe]; exact hq)
        · cases c with
          | flt => cases hct
          | int k z =>
            cases hct
            have := fbit_range hs (fcmp cop (fmtOf K) u v)
            have hz : z = if fcmp cop (fmtOf K) u v = true then 1 else 0 := SV.int.inj hcs
            rw [← hz] at this
            exact this
        · have hc : fltConv x.ty y.ty = true := by
            rcases a3 with ⟨i, hi⟩ | ⟨i, hi, -⟩ <;> rcases b3 with ⟨j, hj⟩ | ⟨j, hj, -⟩ <;> rw [hi, hj] <;> try rfl
            rcases hfl with ⟨k, h⟩ | ⟨k, h⟩
            · rw [hi] at h; cases h
            · rw [hj] at h; cases h
          have hrun : fpBin dm (σ.fpAt dm (.binary op a b)).fst (σ.fpAt dm a).fst (σ.fpAt dm b).fst K (fbinOp op K) x.ty y.ty
              (fun m => qrun dm σ m a >>= qconvN dm σ (qty dm σ a))
              (fun m => qrun dm σ m b >>= qconvN dm σ (qty dm σ b)) m = .ok (c.sv, m, {}) := by
            refine qbind_ok.2 ⟨_, (fpConv_const hs (noStore_fpAt hσ hx) hKt g1 (a5 m) e1).1, qbind_ok.2 ⟨_, (fpConv_const hs (noStore_fpAt hσ hy) hKt g2 (b5 m) e2).1, ?_⟩⟩
            simp only [show BFoot.clash {} {} = false from rfl, Bool.false_eq_true, ↓reduceIte]
            refine qbind_ok.2 ⟨(c.sv, m), runOp_ok.2 ⟨fbit (fcmp cop (fmtOf K) u v), ?_, hcs⟩, rfl⟩
            simp only [fbinOp, hcop, CstV.sv, SV.toBits]
            exact noStore_fpAt hσ h0 m rfl (fun _ b hb => by cases hb)
          have hrun' : fpBin dm (σ.fpAt dm (.binary op a b)).fst (σ.fpAt dm a).fst (σ.fpAt dm b).fst
              (fcomTy x.ty y.ty) (fbinOp op (fcomTy x.ty y.ty)) x.ty y.ty
              (fun m => qrun dm σ m a >>= qconvN dm σ (qty dm σ a))
              (fun m => qrun dm σ m b >>= qconvN dm σ (qty dm σ b)) m = .ok (c.sv, m, {}) := by
            rw [hKe]; exact hrun
          simp only [qrun, a1, b1, Option.map_some, Cl.vt, Option.getD_some]
          simp only [a1, b1] at hrun'
          cases op <;> first | (exact absurd (.inl rfl) hnl; done) | (exact absurd (.inr rfl) hnl; done) |
            (simp only [hc, ↓reduceIte]; exact hrun')
      · -- two integers
        cases x with
        | flt k _ => exact absurd (.inl ⟨k, rfl⟩) hfl
        | int ka xa =>
        cases y with
        | flt k _ => exact absurd (.inr ⟨k, rfl⟩) hfl
        | int kb xb =>
        simp only [CstV.cmp, Option.some.injEq] at h
        subst h
        refine ⟨?_, ?_, .inl ⟨_, rfl⟩, fun m => ?_, fun _ => by simp [CstV.ty]⟩
        · simp only [qty, a1, b1, hnl, false_and, ↓reduceIte, Cl.vt, CstV.ty]
          cases op <;> cases hcop <;> rfl
        · have hb : ∀ b : Bool, dm.inRange .int (bit b) := fun b => inRange_bit hs.sane b
          simp only [CstV.ok]
          cases cop <;> exact hb _
        · have a5 := a5 m
          have b5 := b5 m
          simp only [a1, b1] at a5 b5
          have hb : ∀ (g : Mem → SV → SV → Except UB SV) {w : SV}, g m (.int xa) (.int xb) = .ok w →
              qbin (fun m => qrun dm σ m a >>= qconvN dm σ (some (Cl.rv (.int ka))))
                (fun m => qrun dm σ m b >>= qconvN dm σ (some (Cl.rv (.int kb)))) g m = .ok (w, m, {}) := by
            intro g w hg
            simp only [CstV.sv, CstV.ty] at a5 b5
            refine qbind_ok.2 ⟨_, a5, qbind_ok.2 ⟨_, b5, ?_⟩⟩
            simp only [show BFoot.clash {} {} = false from rfl, Bool.false_eq_true, ↓reduceIte]
            exact qbind_ok.2 ⟨w, by rw [hg]; rfl, rfl⟩
          simp only [qrun, a1, b1, Option.map_some, Cl.vt, Option.getD_some, CstV.ty, CstV.sv]
          cases op <;> cases hcop <;>
            (simp only [fltConv, Bool.false_eq_true, ↓reduceIte, cmpOf]
             refine hb _ ?_
             simp only [arithOf, kindOfCl, Option.map_some, Cl.vt, SV.toInt, pure, Except.pure])
    rename_i aop x y hop hx hy
    rw [cstOp_eq] at hop
    obtain ⟨a1, a2, a3, a4, an⟩ := fcValG_run hs hσ a hx
    obtain ⟨b1, b2, b3, b4, bn⟩ := fcValG_run hs hσ b hy
    have a5 := fun m => qval_rvN a1 (a4 m)
    have b5 := fun m => qval_rvN b1 (b4 m)
    have hnl : ¬ (op = .land ∨ op = .lor) := by rintro (rfl | rfl) <;> cases hop
    have hcm : cmpOf op = none := by cases op <;> first | rfl | cases hop
    by_cases hfl : (∃ k, x.ty = .float k) ∨ ∃ k, y.ty = .float k
    · -- a floating type
      rcases hf : FArith.of aop with _ | f
      · exfalso
        cases x <;> cases y <;> simp_all [CstV.arith, CstV.ty]
      rw [CstV.arith_flt hf hfl] at h
      have hK := fcomTy_frag a3 b3 hfl
      have hKn := fun hl => fcomTy_nld (an hl) (bn hl)
      generalize hKe : fcomTy x.ty y.ty = K at h hK hKn
      have hKt : ld = false → CType.float K ≠ .float .longDouble := fun hl h => hKn hl (CType.float.inj h)
      split at h
      rotate_left
      · cases h
      rename_i k1 u k2 v e1 e2
      cases h
      have g1 : fltConv (.float K) x.ty = true := by
        rcases a3 with ⟨_, h⟩ | ⟨_, h, -⟩ <;> rw [h] <;> rfl
      have g2 : fltConv (.float K) y.ty = true := by
        rcases b3 with ⟨_, h⟩ | ⟨_, h, -⟩ <;> rw [h] <;> rfl
      have o1 := (fpConv_const (m := Mem.empty 64) (r := fun m => .ok (x.sv, m, {})) hs (noStore_fpAt hσ hx) hKt g1 rfl e1).2
      have o2 := (fpConv_const (m := Mem.empty 64) (r := fun m => .ok (y.sv, m, {})) hs (noStore_fpAt hσ hy) hKt g2 rfl e2).2
      refine ⟨?_, FArith.eval_lt ?_ ?_, .inr ⟨K, rfl, hK⟩, fun m => ?_, hKt⟩
      · have hq : fbinCl op K = some (.rv (.float K)) := by simp [fbinCl, hop, hf]
        simp only [qty, a1, b1, hnl, false_and, ↓reduceIte, Cl.vt]
        rcases a3 with ⟨i, hi⟩ | ⟨i, hi, -⟩ <;> rcases b3 with ⟨j, hj⟩ | ⟨j, hj, -⟩ <;>
          rw [hi, hj] at hKe ⊢ <;> simp only [fcomTy] at hKe ⊢
        · rcases hfl with ⟨k, h⟩ | ⟨k, h⟩
          · rw [hi] at h; cases h
          · rw [hj] at h; cases h
        all_goals (rw [hKe]; exact hq)
      · have := o1.1; cases this; exact o1.2 a2
      · have := o2.1; cases this; exact o2.2 b2
      · have hc : fltConv x.ty y.ty = true := by
          rcases a3 with ⟨i, hi⟩ | ⟨i, hi, -⟩ <;> rcases b3 with ⟨j, hj⟩ | ⟨j, hj, -⟩ <;> rw [hi, hj] <;> try rfl
          rcases hfl with ⟨k, h⟩ | ⟨k, h⟩
          · rw [hi] at h; cases h
          · rw [hj] at h; cases h
        have hrun : fpBin dm (σ.fpAt dm (.binary op a b)).fst (σ.fpAt dm a).fst (σ.fpAt dm b).fst K (fbinOp op K) x.ty y.ty
            (fun m => qrun dm σ m a >>= qconvN dm σ (qty dm σ a))
            (fun m => qrun dm σ m b >>= qconvN dm σ (qty dm σ b)) m =
              .ok (.flt K (f.eval (fmtOf K) u v), m, {}) := by
          refine qbind_ok.2 ⟨_, (fpConv_const hs (noStore_fpAt hσ hx) hKt g1 (a5 m) e1).1, qbind_ok.2 ⟨_, (fpConv_const hs (noStore_fpAt hσ hy) hKt g2 (b5 m) e2).1, ?_⟩⟩
          simp only [show BFoot.clash {} {} = false from rfl, Bool.false_eq_true, ↓reduceIte]
          refine qbind_ok.2 ⟨(.flt K (f.eval (fmtOf K) u v), m), runOp_ok.2 ⟨.flt K (f.eval (fmtOf K) u v), ?_, rfl⟩, rfl⟩
          simp only [fbinOp, hcm, hop, Option.bind_some, hf, Option.getD_some, CstV.sv, SV.toBits]
          exact noStore_fpAt hσ h0 m rfl (fun hl b hb => hKn hl (FVal.flt.inj hb).1)
        rw [← hKe] at hrun
        have hrun' : fpBin dm (σ.fpAt dm (.binary op a b)).fst (σ.fpAt dm a).fst (σ.fpAt dm b).fst
            (fcomTy x.ty y.ty) (fbinOp op (fcomTy x.ty y.ty)) x.ty y.ty
            (fun m => qrun dm σ m a >>= qconvN dm σ (qty dm σ a))
            (fun m => qrun dm σ m b >>= qconvN dm σ (qty dm σ b)) m =
              .ok (.flt (fcomTy x.ty y.ty) (f.eval (fmtOf (fcomTy x.ty y.ty)) u v), m, {}) := by
          exact hrun
        simp only [qrun, a1, b1, Option.map_some, Cl.vt, Option.getD_some]
        simp only [a1, b1] at hrun'
        cases op <;> first | (exact absurd (.inl rfl) hnl; done) | (exact absurd (.inr rfl) hnl; done) |
          (simp only [hc, ↓reduceIte]; rw [← hKe]; exact hrun')
    · -- two integers
      cases x with
      | flt k _ => exact absurd (.inl ⟨k, rfl⟩) hfl
      | int ka xa =>
      cases y with
      | flt k _ => exact absurd (.inr ⟨k, rfl⟩) hfl
      | int kb xb =>
      simp only [CstV.arith] at h
      split at h
      rotate_left
      · cases h
      rename_i z hz
      cases h
      have hkind : qty dm σ (.binary op a b) =
          some (.rv (.int (if aop.isShift then dm.promote ka else dm.commonKind ka kb))) := by
        simp only [qty, a1, b1, hnl, false_and, ↓reduceIte, Cl.vt, CstV.ty]
        cases op <;> cases hop <;> rfl
      refine ⟨hkind, ?_, .inl ⟨_, rfl⟩, fun m => ?_, fun _ => by simp [CstV.ty]⟩
      · cases hsh : aop.isShift <;> simp only [hsh, ↓reduceIte, Bool.false_eq_true] at hz ⊢
        · exact dm.arith_inRange' _ _ _ _ _ (hs.sane.width _) (dm.convert_inRange _ _ (hs.sane.width _))
            (fun _ => dm.convert_inRange _ _ (hs.sane.width _)) hz
        · exact dm.arith_inRange' _ _ _ _ _ (hs.sane.width _) (dm.convert_inRange _ _ (hs.sane.width _))
            (fun h => by rw [hsh] at h; cases h) hz
      · have a5 := a5 m
        have b5 := b5 m
        simp only [a1, b1] at a5 b5
        have hb : ∀ (g : Mem → SV → SV → Except UB SV) {w : SV}, g m (.int xa) (.int xb) = .ok w →
            qbin (fun m => qrun dm σ m a >>= qconvN dm σ (some (Cl.rv (.int ka))))
              (fun m => qrun dm σ m b >>= qconvN dm σ (some (Cl.rv (.int kb)))) g m = .ok (w, m, {}) := by
          intro g w hg
          simp only [CstV.sv, CstV.ty] at a5 b5
          refine qbind_ok.2 ⟨_, a5, qbind_ok.2 ⟨_, b5, ?_⟩⟩
          simp only [show BFoot.clash {} {} = false from rfl, Bool.false_eq_true, ↓reduceIte]
          exact qbind_ok.2 ⟨w, by rw [hg]; rfl, rfl⟩
        simp only [qrun, a1, b1, Option.map_some, Cl.vt, Option.getD_some, CstV.ty, CstV.sv]
        cases op <;> cases hop <;>
          (simp only [fltConv, Bool.false_eq_true, ↓reduceIte, cmpOf]
           refine hb _ ?_
           simp only [arithOf, kindOfCl, Option.map_some, Cl.vt, SV.toInt]
           simp only [DataModel.ArithOp.isShift, Bool.false_eq_true, ↓reduceIte] at hz ⊢
           simp only [hz, Functor.map, Except.map])
  | .cast tn e, c, h => by
    simp only [fcValG] at h
    split at h
    rotate_left
    · cases h
    rename_i t hk
    obtain ⟨c0, hc0, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨h1, h2, h3, h4, hn⟩ := fcValG_run hs hσ e hc0
    obtain ⟨hl, hta⟩ := castNum_ty (st := σ.stags) (td := σ.tds) hk
    have hl' : ltyName (σ.fpAt dm e).stags (σ.fpAt dm e).tds tn = some t := hl
    by_cases hfc : fltConv t c0.ty = true
    · -- a floating type (§6.3.1.4, §6.3.1.5)
      have hnt : ld = false → t ≠ .float .longDouble := fun hl => castNum_nld (by rw [← hl]; exact hk)
      have h6 := fun m => fpConv_const (m := m) (r := qnum fun m => qrun dm σ m e >>= qconv dm σ (qty dm σ e)) hs
        (noStore_fpAt hσ hc0) hnt hfc
        (qnum_of (qval_rv h1 (h4 m)) c0.sv_num) h
      have hty := (h6 (Mem.empty 64)).2.1
      refine ⟨?_, (h6 (Mem.empty 64)).2.2 h2, by rw [hty]; exact hta, fun m => ?_, fun hl => by rw [hty]; exact hnt hl⟩
      · rw [qty_cast, hty]
        simp only [castCl, hl, h1, Cl.vt]
        rcases hta with ⟨i, rfl⟩ | ⟨i, rfl, hi⟩ <;> rcases h3 with ⟨_, h⟩ | ⟨_, h, -⟩ <;> rw [h] <;> simp [*]
      · rw [qrun_cast]
        have := (h6 m).1
        rw [castRun_flt hl (by rw [h1]; rfl) hfc]
        exact this
    · -- integer types (§6.3.1.3)
      replace hfc : fltConv t c0.ty = false := by simpa using hfc
      obtain ⟨k, rfl⟩ : ∃ k, t = .int k := by
        rcases hta with h | ⟨i, rfl, -⟩
        · exact h
        · rcases h3 with ⟨_, h⟩ | ⟨_, h, -⟩ <;> rw [h] at hfc <;> cases hfc
      cases c0 with
      | flt => cases hfc
      | int k0 x =>
      have hc : c = .int k (dm.convert k x) := by
        simp only [CstV.conv, CstV.ty, convOp] at h
        by_cases hkk : k0 = k
        · subst hkk
          simp only [↓reduceIte, Option.some.injEq] at h
          rw [← h, inRange_convert hs h2]
        · simp only [CType.int.injEq, hkk, ↓reduceIte, Option.some.injEq] at h
          exact h.symm
      subst hc
      refine ⟨?_, dm.convert_inRange _ _ (hs.sane.width _), .inl ⟨k, rfl⟩, fun m => ?_, fun _ => by simp [CstV.ty]⟩
      · rw [qty_cast]; simp [castCl, hl, h1, Cl.vt, CstV.ty]
      · rw [qrun_cast, castRun_nf hl (by rw [h1]; rfl) hfc]
        have := qval_rv h1 (h4 m)
        simp only [castRun, hl, h1, Option.map_some, Cl.vt, CstV.ty] at this ⊢
        exact qmap_const (qnumFor_int ⟨x, rfl⟩ this) rfl
  | .cond c0 a b, c, h => by
    simp only [fcValG] at h
    split at h
    rotate_left
    · cases h
    rename_i x0 y z hc ha hb
    obtain ⟨x', ht, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c1, -, c3, c4, -⟩ := fcValG_run hs hσ c0 hc
    obtain ⟨a1, a2, a3, a4, an⟩ := fcValG_run hs hσ a ha
    obtain ⟨b1, b2, b3, b4, bn⟩ := fcValG_run hs hσ b hb
    obtain ⟨x, c5, rfl⟩ := qtest_const (dm := dm) hσ (fun m => qval_rvN c1 (c4 m)) ht
    rw [← c1] at c5
    have a5 := fun m => qval_rvN a1 (a4 m)
    have b5 := fun m => qval_rvN b1 (b4 m)
    have hq : qty dm σ (.cond c0 a b) = some (.rv (CstV.common dm y z)) := by
      have hx : testTy x0.ty = true := by
        rcases c3 with ⟨_, h⟩ | ⟨_, h, h'⟩ <;> rw [h] <;> first | rfl | exact h'
      simp only [qty, c1, a1, b1, Cl.vt, condTy, hx]
      cases x0 <;> cases y <;> cases z <;> rfl
    by_cases hfl : (∃ k, y.ty = .float k) ∨ ∃ k, z.ty = .float k
    · -- a floating type
      have hK := fcomTy_frag a3 b3 hfl
      have hKn := fun hl => fcomTy_nld (an hl) (bn hl)
      rw [common_flt hfl] at h hq
      generalize fcomTy y.ty z.ty = K at h hK hq hKn
      have hKt : ld = false → CType.float K ≠ .float .longDouble := fun hl h => hKn hl (CType.float.inj h)
      have g1 : fltConv (.float K) y.ty = true := by
        rcases a3 with ⟨_, h⟩ | ⟨_, h, -⟩ <;> rw [h] <;> rfl
      have g2 : fltConv (.float K) z.ty = true := by
        rcases b3 with ⟨_, h⟩ | ⟨_, h, -⟩ <;> rw [h] <;> rfl
      have key : c.ty = .float K ∧ c.ok dm ∧ ∀ m, (if x != 0 then
          ptrConvRun dm (σ.fpAt dm a) (.float K) (qty dm σ a) (fun m => qrun dm σ m a >>= qconvN dm σ (qty dm σ a)) m
          else ptrConvRun dm (σ.fpAt dm b) (.float K) (qty dm σ b)
            (fun m => qrun dm σ m b >>= qconvN dm σ (qty dm σ b)) m) = .ok (c.sv, m, {}) := by
        rw [ptrConvRun_flt _ (vt := y.ty) (by rw [a1]; rfl) g1, ptrConvRun_flt _ (vt := z.ty) (by rw [b1]; rfl) g2]
        by_cases hx : (x != 0) = true
        · simp only [hx, ↓reduceIte] at h ⊢
          have := fun m => fpConv_const (r := qnum fun m => qrun dm σ m a >>= qconvN dm σ (qty dm σ a)) hs (noStore_fpAt hσ ha) hKt g1
            (qnum_of (a5 m) y.sv_num) h
          exact ⟨(this (Mem.empty 64)).2.1, (this (Mem.empty 64)).2.2 a2, fun m => (this m).1⟩
        · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h ⊢
          have := fun m => fpConv_const (r := qnum fun m => qrun dm σ m b >>= qconvN dm σ (qty dm σ b)) hs (noStore_fpAt hσ hb) hKt g2
            (qnum_of (b5 m) z.sv_num) h
          exact ⟨(this (Mem.empty 64)).2.1, (this (Mem.empty 64)).2.2 b2, fun m => (this m).1⟩
      refine ⟨by rw [hq, key.1], key.2.1, .inr ⟨K, key.1, hK⟩, fun m => ?_, fun hl => by rw [key.1]; exact hKt hl⟩
      have h3 := key.2.2 m
      simp only [qrun, hq, Option.map_some, Cl.vt]
      refine qbind_ok.2 ⟨(.int x, m, {}), c5 m, ?_⟩
      simp only [SV.toInt]
      by_cases hx : (x != 0) = true
      · simp only [hx, ↓reduceIte] at h3 ⊢
        exact qseq_const h3
      · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h3 ⊢
        exact qseq_const h3
    · -- two integers
      cases y with
      | flt k _ => exact absurd (.inl ⟨k, rfl⟩) hfl
      | int ky vy =>
      cases z with
      | flt k _ => exact absurd (.inr ⟨k, rfl⟩) hfl
      | int kz vz =>
      simp only [CstV.common] at h hq
      have key : c = .int (dm.commonKind ky kz) (dm.convert (dm.commonKind ky kz) (if x != 0 then vy else vz)) := by
        by_cases hx : (x != 0) = true
        · simp only [hx, ↓reduceIte] at h ⊢; exact conv_int hs a2 h
        · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact conv_int hs b2 h
      subst key
      refine ⟨hq, dm.convert_inRange _ _ (hs.sane.width _), .inl ⟨_, rfl⟩, fun m => ?_, fun _ => by simp [CstV.ty]⟩
      simp only [qrun, hq, Option.map_some, Cl.vt]
      refine qbind_ok.2 ⟨(.int x, m, {}), c5 m, ?_⟩
      simp only [SV.toInt]
      by_cases hx : (x != 0) = true
      · simp only [hx, ↓reduceIte]
        refine qseq_const (qmap_const (a5 m) ?_)
        simp [kindOfCl, a1, b1, Cl.vt, CstV.ty, CstV.sv, SV.toInt, pure, Except.pure]
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]
        refine qseq_const (qmap_const (b5 m) ?_)
        simp [kindOfCl, a1, b1, Cl.vt, CstV.ty, CstV.sv, SV.toInt, pure, Except.pure]
  | .ident x, c, h => by
    simp only [fcValG] at h
    split at h
    · cases h
    rename_i hres
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨hr, rfl⟩ := h
    exact ⟨by simp [qty, hres, hσ.enum x v hv, hr, CstV.ty], hr, .inl ⟨_, rfl⟩,
      fun m => by simp only [qrun, hres, hσ.enum x v hv]; rfl, fun _ => by simp [CstV.ty]⟩
  | .sizeofT tn, c, h => by
    simp only [fcValG] at h
    split at h
    rotate_left
    · cases h
    rename_i t hk
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨hr, rfl⟩ := h
    obtain ⟨hl, hta⟩ := castNum_ty (st := σ.stags) (td := σ.tds) hk
    have hz : szVal dm σ.tags false t = some (numSize dm t) := by
      have : sizeAlign dm σ.tags t = some (numSize dm t, numSize dm t) := by
        rcases hta with ⟨k, rfl⟩ | ⟨k, rfl, -⟩
        · rfl
        · exact sizeAlign_flt dm σ.tags k
      simp only [szVal, this, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
      exact if_pos hr
    exact ⟨by simp only [qty, hl, szCl, hz]; rfl, hr, .inl ⟨_, rfl⟩,
      fun m => by simp only [qrun, hl, Option.map_some, szNum, hz]; rfl, fun _ => by simp [CstV.ty]⟩
  | .string _, _, h | .sizeofE _, _, h | .alignofT _, _, h
  | .index .., _, h | .call .., _, h | .member .., _, h | .postfix .., _, h | .prefix .., _, h
  | .assign .., _, h | .comma .., _, h | .trailing .., _, h | .compound .., _, h | .generic .., _, h => by
    simp [fcValG] at h

theorem fcVal_run (hs : PSane dm) (e : Ast.Expr) {c : CstV} (h : fcVal dm e = some c) :
    qty dm σ e = some (.rv c.ty) ∧ c.ok dm ∧ ArithTy c.ty ∧ (∀ m, qrun dm σ m e = .ok (c.sv, m, {})) ∧
      c.ty ≠ .float .longDouble :=
  let ⟨h1, h2, h3, h4, h5⟩ := fcValG_run hs (.ofRun σ) e h
  ⟨h1, h2, h3, h4, h5 rfl⟩

/-- The value of an operand that is a constant (`CstOf`). -/
theorem cstOf (hs : PSane dm) {e : Ast.Expr} {c : Cl} (hq : qty dm σ e = some c) :
    CstOf dm c.vt (fun m => qval dm σ m e) (fcVal dm e) := by
  intro c0 h0
  obtain ⟨h1, h2, h3, h4, hn⟩ := fcVal_run (σ := σ) hs e h0
  rw [hq] at h1
  cases h1
  refine ⟨rfl, h2, fun m x hx => ?_, hn⟩
  have hx : qval dm σ m e = .ok x := hx
  have := qval_rv hq (h4 m)
  rw [show (qrun dm σ m e >>= qconv dm σ (qty dm σ e)) = qval dm σ m e from rfl, hx] at this
  cases this
  exact ⟨rfl, rfl⟩

theorem arithTy_obj {E : TypeEnv} {t vt : CType} (hf : fltConv t vt = true) (ht : objTy E t = true)
    (hv : objTy E vt = true) :
    ArithTy t ∧ ArithTy vt ∧ ((∃ k, t = .float k) ∨ ∃ k, vt = .float k) := by
  cases t <;> cases vt <;> simp only [fltConv, Bool.false_eq_true] at hf
  · exact ⟨.inl ⟨_, rfl⟩, .inr ⟨_, rfl, hv⟩, .inr ⟨_, rfl⟩⟩
  · exact ⟨.inr ⟨_, rfl, ht⟩, .inl ⟨_, rfl⟩, .inl ⟨_, rfl⟩⟩
  · exact ⟨.inr ⟨_, rfl, ht⟩, .inr ⟨_, rfl, hv⟩, .inl ⟨_, rfl⟩⟩

theorem arithTy_flt {t vt : CType} (hf : fltConv t vt = true) (ht : objTy σ.tags t = true)
    (hv : objTy σ.tags vt = true) :
    ArithTy t ∧ ArithTy vt ∧ ((∃ k, t = .float k) ∨ ∃ k, vt = .float k) := arithTy_obj hf ht hv

/-- An operator on operands of floating types is `fltOps`, or `&&` or
`||`. -/
theorem fltOps_no {op : Ast.BinOp} {a b : EV} {ta tb : CType} (hf : fltOps op a b = false) (ha : a.t = ta)
    (hb : b.t = tb) (hc : fltConv ta tb = true)
    (hl : ¬ ((op = .land ∨ op = .lor) ∧ testTy ta = true ∧ testTy tb = true)) : False := by
  simp only [fltOps, ha, hb] at hf
  refine hl ⟨?_, by cases ta <;> cases tb <;> simp_all [fltConv, testTy], by
    cases ta <;> cases tb <;> simp_all [fltConv, testTy]⟩
  cases op <;> first | exact .inl rfl | exact .inr rfl |
    (exfalso; cases ta <;> cases tb <;> simp_all [fltConv, isFloat, isArith, isInt])

/-- **A value converted as if by assignment between arithmetic types, one
of them a floating type** (§6.5.16.1p2, §6.3.1.4, §6.3.1.5). -/
theorem arithConv_ok (hs : PSane dm) (hc : ctx.dm = dm) {a : Ast.Expr} {c : Cl} {t : CType}
    {s s' : Elab.St} {v : EV} {e : Expr} (ha : PAgrees dm σ s ctx env) (hq : qty dm σ a = some c)
    (hf : fltConv t c.vt = true) (hto : objTy σ.tags t = true) (ht : v.t = c.vt)
    (ev : QR dm ctx env v.e c.vt fun m => qval dm σ m a)
    (h : Elab.arithConv t { v with src := some a } s = .ok (e, s')) :
    PKeeps s s' ∧ QR dm ctx env e t (ptrConvRun dm (σ.fpAt dm a) t (qty dm σ a) fun m => qval dm σ m a) := by
  obtain ⟨h1, h2, h3⟩ := arithTy_obj hf hto (qty_wf a hq).vt
  obtain ⟨s0, s1, h0, h⟩ := st_bind_ok.1 h
  cases h0
  simp only [Option.bind_some, ha.dm] at h
  obtain ⟨k1, q1⟩ := QR.arithConv (v := { v with src := some a }) hs hc ha.dm ha.guard ht h2 h1 h3 ev (cstOf hs hq) h
  refine ⟨k1, ?_⟩
  rw [ptrConvRun_flt _ (by rw [hq]; rfl) hf]
  exact q1.mono fun m _ w m' fp hw => ⟨fp, fpConv_le (fpAt_le hc ha.fst a) hw⟩

theorem convertTo_fp (hs : PSane dm) (hc : ctx.dm = dm) {a : Ast.Expr} {c : Cl} {t : CType} {w : String}
    {s s' : Elab.St} {v : EV} {e : Expr} (ha : PAgrees dm σ s ctx env) (hq : qty dm σ a = some c)
    (hf : fltConv t c.vt = true) (hto : objTy σ.tags t = true) (ht : v.t = c.vt)
    (ev : QR dm ctx env v.e c.vt fun m => qval dm σ m a)
    (h : convertTo t { v with src := some a } w s = .ok (e, s')) :
    PKeeps s s' ∧ QR dm ctx env e t (ptrConvRun dm (σ.fpAt dm a) t (qty dm σ a) fun m => qval dm σ m a) := by
  refine arithConv_ok hs hc ha hq hf hto ht ev ?_
  have key : ∀ vt, v.t = vt → fltConv t vt = true →
      convertTo t { v with src := some a } w s = Elab.arithConv t { v with src := some a } s := by
    intro vt h1 h2
    unfold convertTo
    dsimp only
    rw [h1]
    cases t <;> cases vt <;> simp only [fltConv, Bool.false_eq_true] at h2 <;> rfl
  rw [key _ ht hf] at h
  exact h

/-- What expression a value is of matters only to a conversion between
arithmetic types, one of them a floating type. -/
theorem convertTo_src {t : CType} {v : EV} {x : Option Ast.Expr} {w : String} (h : fltConv t v.t = false) :
    convertTo t { v with src := x } w = convertTo t v w := by
  obtain ⟨e, vt, a1, a2, a3, a4, a5, a6, a7, a8⟩ := v
  cases t <;> cases vt <;> first | rfl | (cases h; done) | (rename_i k _ _; cases k <;> rfl)

/-- Whether a value of type `vt` converted to the type `t` as if by assignment is converted by more than `toKind` and a cast between pointers:
between arithmetic types, one of them a floating type, or from a pointer to `_Bool`. -/
def cnv (t vt : CType) : Bool := fltConv t vt || toBool t vt

theorem cnv_flt {t vt : CType} (h : cnv t vt = false) : fltConv t vt = false := (Bool.or_eq_false_iff.1 h).1

theorem cnv_bool {k : IntKind} {q : Quals} {u : CType} (h : (k == IntKind.bool) = true) : cnv (.int k) (.pointer q u) = true := h

theorem cnv_no {k : IntKind} {q : Quals} {u : CType} (h : (k == IntKind.bool) = true) (hf : cnv (.int k) (.pointer q u) = false) : False := by
  rw [cnv_bool h] at hf; cases hf

/-- **A value converted as if by assignment**, where `cnv` says that the conversion is one of these. -/
theorem convertTo_cnv (hs : PSane dm) (hc : ctx.dm = dm) {a : Ast.Expr} {c : Cl} {t : CType} {w : String}
    {s s' : Elab.St} {v : EV} {e : Expr} (ha : PAgrees dm σ s ctx env) (hq : qty dm σ a = some c)
    (hf : cnv t c.vt = true) (hto : objTy σ.tags t = true) (ht : v.t = c.vt)
    (ev : QR dm ctx env v.e c.vt fun m => qval dm σ m a)
    (h : convertTo t { v with src := some a } w s = .ok (e, s')) :
    PKeeps s s' ∧ QR dm ctx env e t (ptrConvRun dm (σ.fpAt dm a) t (qty dm σ a) fun m => qval dm σ m a) := by
  by_cases hf1 : fltConv t c.vt = true
  · exact convertTo_fp hs hc ha hq hf1 hto ht ev h
  obtain ⟨q, u, rfl, hvt⟩ : ∃ q u, t = .int .bool ∧ c.vt = .pointer q u := by
    have h2 : toBool t c.vt = true := (Bool.or_eq_true_iff.1 hf).resolve_left hf1
    revert h2
    cases t <;> cases c.vt <;> first
      | (intro h2; cases h2; done)
      | (rename_i k q u; intro h2; exact ⟨q, u, by rw [beq_iff_eq.1 h2], rfl⟩)
  rw [hvt] at ht ev
  rw [convertTo_src (by rw [ht]; rfl)] at h
  simp only [convertTo, ht, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨PKeeps.refl _, ?_⟩
  rw [ptrConvRun_bool _ (by rw [hq]; exact congrArg some hvt)]
  exact QR.ptrToInt hs.sane hc ev _

/-- The type of an object that an arithmetic value initializes, or that a
function returns, is one of the fragment (`linitOk`, `retOk`). -/
theorem fltConv_obj {E : TypeEnv} {t vt : CType} (hf : cnv t vt = true)
    (h : ∀ k, t = .float k → fragFlt k = true) : objTy E t = true := by
  cases t <;> cases vt <;> first | (cases hf; done) | rfl | exact h _ rfl

/-- A value of a type converted to the type is itself. -/
theorem QR.argConv (hs : PSane dm) {ce : Expr} {t : CType} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce t r) : QR dm ctx env ce t (qmap r fun _ x => .ok (argConv dm t x)) := by
  intro m hm v m' fp hv
  obtain ⟨w, hw, hv⟩ := qmap_ok hv
  cases hv
  have h1 := h m hm _ _ _ hw
  have e : Sem.argConv dm t w = w := by
    cases t with
    | int k =>
      have hf := h1.1
      cases w with
      | int x => exact congrArg SV.int (inRange_convert hs hf)
      | byte x t => exact congrArg (SV.byte · t) (inRange_convert hs hf.2)
      | _ => cases hf
    | pointer q u =>
      obtain ⟨p, rfl⟩ := h1.1.ptr
      rfl
    | _ => rfl
  rw [e]
  exact h1

theorem fltOps_types {op : Ast.BinOp} {a b : EV} {ta tb : CType} (ha : a.t = ta) (hb : b.t = tb)
    (h : fltOps op a b = true) (wa : objTy σ.tags ta = true) (wb : objTy σ.tags tb = true) :
    ArithTy ta ∧ ArithTy tb ∧ ((∃ k, ta = .float k) ∨ ∃ k, tb = .float k) ∧ op ≠ .land ∧ op ≠ .lor := by
  simp only [fltOps, Bool.and_eq_true, bne_iff_ne, ne_eq, ha, hb] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨?_, ?_, ?_, h4, h5⟩
  · cases ta <;> simp_all [isArith, isInt, isFloat, ArithTy, objTy]
  · cases tb <;> simp_all [isArith, isInt, isFloat, ArithTy, objTy]
  · cases ta <;> cases tb <;> simp_all [isArith, isInt, isFloat]

/-- **A binary operator on arithmetic operands, one of them of a floating
type** (§6.5.5, §6.5.6, §6.5.8, §6.5.9, §6.3.1.8): the elaborator's
expression evaluates as the semantics says (`fpBin`). -/
theorem fpBinary_ok (hs : PSane dm) (hc : ctx.dm = dm) {a b : Ast.Expr} {ca cb c : Cl} {a1 b1 v : EV}
    {op : Ast.BinOp} {s s' : Elab.St} (ha : PAgrees dm σ s ctx env) (hpa : qty dm σ a = some ca)
    (hpb : qty dm σ b = some cb) (tA : a1.t = ca.vt) (tB : b1.t = cb.vt)
    (evA : QR dm ctx env a1.e ca.vt fun m => qval dm σ m a) (evB : QR dm ctx env b1.e cb.vt fun m => qval dm σ m b)
    (hf : fltOps op a1 b1 = true) (ht : qty dm σ (.binary op a b) = some c)
    (he : fpBinary op { a1 with src := some a } { b1 with src := some b } s = .ok (v, s')) :
    ∃ t, c = .rv t ∧ ArithTy t ∧ PKeeps s s' ∧ v = { e := v.e, t := t } ∧
      QR dm ctx env v.e t fun m => qrun dm σ m (.binary op a b) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := fltOps_types tA tB hf (qty_wf a hpa).vt (qty_wf b hpb).vt
  have hnl : ¬ (op = .land ∨ op = .lor) := by rintro (h | h) <;> contradiction
  have hfc : fltConv ca.vt cb.vt = true := by
    rcases h1 with ⟨i, hi⟩ | ⟨i, hi, -⟩ <;> rcases h2 with ⟨j, hj⟩ | ⟨j, hj, -⟩ <;> rw [hi, hj] <;> try rfl
    rcases h3 with ⟨k, h⟩ | ⟨k, h⟩
    · rw [hi] at h; cases h
    · rw [hj] at h; cases h
  -- the classification
  have hq : fbinCl op (fcomTy ca.vt cb.vt) = some c := by
    simp only [qty, hpa, hpb, hnl, false_and, ↓reduceIte] at ht
    rcases h1 with ⟨i, hi⟩ | ⟨i, hi, -⟩ <;> rcases h2 with ⟨j, hj⟩ | ⟨j, hj, -⟩ <;> rw [hi, hj] at ht ⊢ <;>
      try exact ht
    rcases h3 with ⟨k, h⟩ | ⟨k, h⟩
    · rw [hi] at h; cases h
    · rw [hj] at h; cases h
  -- the semantics
  have hrun : ∀ m, qrun dm σ m (.binary op a b) =
      fpBin dm (σ.fpAt dm (.binary op a b)).fst (σ.fpAt dm a).fst (σ.fpAt dm b).fst (fcomTy ca.vt cb.vt)
        (fbinOp op (fcomTy ca.vt cb.vt)) ca.vt cb.vt (fun m => qvalN dm σ m a) (fun m => qvalN dm σ m b) m := by
    intro m
    simp only [← qvalN_run, qrun, hpa, hpb, Option.map_some, Option.getD_some]
    cases op <;> first | (exact absurd rfl h4; done) | (exact absurd rfl h5; done) |
      simp only [hfc, ↓reduceIte]
  obtain ⟨s0, s1, h0, he⟩ := st_bind_ok.1 he
  cases h0
  simp only [Option.bind_some, ha.dm] at he
  rcases hA : Elab.arithOp op with _ | aop <;> simp only [hA] at he
  rotate_left
  · -- an arithmetic operator
    have hop : arithOf op = some aop := by rw [← hA]; cases op <;> rfl
    have hcm : cmpOf op = none := by cases op <;> first | rfl | cases hop
    rcases hfa : FArith.of aop with _ | f
    · simp [fbinCl, hop, hfa] at hq
    obtain ⟨k1, e1, q1⟩ := QR.fpArith (a := { a1 with src := some a }) (b := { b1 with src := some b }) hs hc ha.dm ha.guard
      tA tB h1 h2 h3 hfa evA evB (cstOf hs hpa) (cstOf hs hpb) he
    simp only [fbinCl, hop, hfa, Option.isSome_some, ↓reduceIte, Option.some.injEq] at hq
    refine ⟨_, hq.symm, .inr ⟨_, rfl, fcomTy_frag h1 h2 h3⟩, k1, e1, q1.mono fun m _ w m' fp hw => ⟨fp, ?_⟩⟩
    rw [hrun] at hw
    have hfo : fbinOp op (fcomTy ca.vt cb.vt) = .arith f (fcomTy ca.vt cb.vt) := by
      simp [fbinOp, hcm, hop, hfa]
    rw [hfo] at hw
    refine fpBin_le ?_ (fpAt_le hc ha.fst a) (fpAt_le hc ha.fst b) hw
    have := fpAt_le (dm := dm) hc ha.fst (.binary op a b)
    have e : fcVal dm (.binary op a b) =
        (fcVal dm a).bind fun x => (fcVal dm b).bind fun y => x.arith dm aop y := by
      simp only [fcVal, fcValG, cstOp_eq, hop]
      cases fcValG dm false (fun _ => none) a <;> cases fcValG dm false (fun _ => none) b <;> rfl
    rwa [e] at this
  rcases hB : Elab.cmpOp op with _ | cop <;> simp only [hB] at he
  rotate_left
  · -- a comparison
    have hcm : cmpOf op = some cop := by rw [← hB]; cases op <;> rfl
    have hop : arithOf op = none := by rw [← hA]; cases op <;> rfl
    obtain ⟨k1, e1, q1⟩ := QR.fpCmp (a := { a1 with src := some a }) (b := { b1 with src := some b }) hs hc ha.dm ha.guard
      tA tB h1 h2 h3 evA evB (cstOf hs hpa) (cstOf hs hpb) he
    simp only [fbinCl, hop, hcm, Option.some.injEq] at hq
    refine ⟨_, hq.symm, .inl ⟨_, rfl⟩, k1, e1, q1.mono fun m _ w m' fp hw => ⟨fp, ?_⟩⟩
    rw [hrun] at hw
    have hfo : fbinOp op (fcomTy ca.vt cb.vt) = .cmp cop (fcomTy ca.vt cb.vt) := by
      simp [fbinOp, hcm]
    rw [hfo] at hw
    refine fpBin_le ?_ (fpAt_le hc ha.fst a) (fpAt_le hc ha.fst b) hw
    have := fpAt_le (dm := dm) hc ha.fst (.binary op a b)
    have e : fcVal dm (.binary op a b) =
        (fcVal dm a).bind fun x => (fcVal dm b).bind fun y => x.cmp dm cop y := by
      simp only [fcVal, fcValG, cstOp_eq, hop, cstCmp_eq, hcm]
      cases fcValG dm false (fun _ => none) a <;> cases fcValG dm false (fun _ => none) b <;> rfl
    rwa [e] at this
  · exact absurd he err_ok

/-- `-` on an operand of a floating type (§6.5.3.3p3). -/
theorem fpNeg_ok (hs : PSane dm) (hc : ctx.dm = dm) {a : Ast.Expr} {ca : Cl} {a1 v : EV} {k : FloatKind}
    {s s' : Elab.St} (ha : PAgrees dm σ s ctx env) (hpa : qty dm σ a = some ca) (hk : ca.vt = .float k)
    (tA : a1.t = .float k) (evA : QR dm ctx env a1.e (.float k) fun m => qval dm σ m a)
    (he : fpNegC a1 (fcVal dm a) s = .ok (v, s')) :
    PKeeps s s' ∧ v = { e := v.e, t := .float k } ∧
      QR dm ctx env v.e (.float k) fun m => qrun dm σ m (.unary "-" a) := by
  have hkf : fragFlt k = true := by have := (qty_wf a hpa).vt; rw [hk] at this; exact this
  have hst : k ≠ .longDouble → ∀ x m, cstSt ctx (fcVal dm (.unary "-" a)) (.neg k x) m = some [] := by
    intro hkl x m
    unfold cstSt
    split
    · cases k <;> first | exact absurd rfl hkl | rfl
    · simp only [callStore]
      cases k <;> first | exact absurd rfl hkl | rfl
  have hcst := cstOf (σ := σ) hs hpa
  rw [hk] at hcst
  have hsl : k = .longDouble → cstSt ctx (fcVal dm (.unary "-" a)) = callStore ctx := by
    intro hkl
    have : fcVal dm (.unary "-" a) = none := by
      cases h : fcVal dm a with
      | none => simp [fcVal, fcValG, h]
      | some c0 => exact absurd (by rw [hkl]) (hcst c0 h).2.2.2
    simp [cstSt, this]
  obtain ⟨k1, e1, q1⟩ := QR.fpNeg hs hc ha.dm tA hkf evA.numF hcst.num hst hsl he
  refine ⟨k1, e1, q1.mono fun m _ w m' fp hw => ⟨fp, ?_⟩⟩
  have hfl : fltOf (qty dm σ a) = some k := by simp [fltOf, hpa, hk]
  simp only [qrun, show ("-" : String) ≠ "&" by decide, hfl, Option.isSome_some, and_self, ↓reduceIte,
    Option.getD_some, qvalN_run] at hw
  exact fpUn_le (fpAt_le hc ha.fst (.unary "-" a)) hw

/-- An argument of a call: its value, converted as if by assignment to
the type `t` of its parameter (§6.5.2.2p7). -/
theorem QRes.arg (hs : PSane dm) (hc : ctx.dm = dm) {a : Ast.Expr} {c : Cl} {t : CType}
    {s s1 s2 s3 : Elab.St} {v0 v : EV} {e : Expr} {w : String} (ha : PAgrees dm σ s ctx env)
    (hp : qty dm σ a = some c) {nz nv0 : Bool} (hok : argOk (some c) nz nv0 t = true)
    (hnv : nv0 = true → v.nullVoid = true)
    (hto : objTy σ.tags t = true) (h : QResB dm σ ctx env a s v0 s1 c) (hr : Elab.rval v0 s1 = .ok (v, s2))
    (h3 : convertTo t { v with src := some a } w s2 = .ok (e, s3)) :
    PKeeps s s3 ∧
      QR dm ctx env e t (qmap (ptrConvRun dm (σ.fpAt dm a) t (qty dm σ a) fun m => qval dm σ m a)
        fun _ x => .ok (argConv dm t x)) := by
  have nv := h.rval_nv hs hc ha hp hr
  obtain ⟨k2, l2, f2, t2, ev2⟩ := h.rval hs hc ha hp hr
  have hmap : (qty dm σ a).map Cl.vt = some c.vt := by rw [hp]; rfl
  by_cases hfl : cnv t c.vt = true
  · obtain ⟨k3, q3⟩ := convertTo_cnv hs hc (ha.keep k2) hp hfl hto t2 ev2 h3
    exact ⟨k2.trans k3, q3.argConv hs⟩
  replace hfl : cnv t c.vt = false := by simpa using hfl
  rw [convertTo_src (by rw [t2]; exact cnv_flt hfl)] at h3
  cases t with
  | int k =>
    unfold argOk at hok
    rcases hvt : c.vt <;> simp only [hvt] at hok <;> try cases hok
    rotate_left
    · rw [hvt] at hfl; cases hfl
    · rw [hvt] at hfl; exact (cnv_no hok hfl).elim
    rw [hvt] at t2 ev2 hmap
    rw [ptrConvRun_int _ hmap]
    simp only [convertTo, t2, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    exact ⟨k2, QR.toKindC hs.sane hc t2 ev2⟩
  | float k =>
    unfold argOk at hok
    rcases hvt : c.vt <;> simp only [hvt] at hok <;> (try cases hok) <;> rw [hvt] at hfl <;> cases hfl
  | void | array _ _ | function _ _ _ => simp [argOk] at hok
  | composite ck tag =>
    -- a structure or union of the parameter's type, whose value is a
    -- copy of its bytes (§6.5.2.2p4)
    rw [ptrConvRun_nptr _ hmap (cnv_flt hfl) (by simp) (by simp)]
    simp only [argOk, beq_iff_eq] at hok
    rw [hok] at t2 ev2
    simp only [convertTo, t2, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    refine ⟨k2, ev2.mono fun m _ x m' fp hx => ?_⟩
    simp only [qmap, bind, Except.bind] at hx
    rcases hq : qval dm σ m a with _ | ⟨y, m1, f1⟩ <;> rw [hq] at hx
    · cases hx
    · simp only [argConv, lift, Except.mapError, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      exact ⟨_, rfl⟩
  | pointer q u =>
    simp only [argOk] at hok
    rcases hvt : c.vt with _ | ka | _ | ⟨r', b⟩ | _ | _ | _ <;> rw [hvt] at hok
    · simp [ptrAsg] at hok
    · -- a null pointer constant (§6.3.2.3p3)
      simp only [ptrAsg, Bool.or_eq_true, beq_iff_eq, reduceCtorEq, false_or] at hok
      rw [hvt] at t2 ev2 hmap
      rw [ptrConvRun_nullc _ hmap]
      obtain ⟨rfl, ev⟩ := QR.nullConvert hs hc (ha.keep k2) t2 l2 f2 (NVOk.int nv t2) ev2 h3
      exact ⟨k2, by simpa only [argConv] using ev⟩
    · simp [ptrAsg] at hok
    · rw [hvt] at t2 ev2
      obtain ⟨rfl, ev⟩ := QR.ptrConvert hc hp (ha.keep k2) nv hvt t2 ev2 hok hnv (objTy_ptee' hto) h3
      exact ⟨k2, QR.argPtr ev⟩
    all_goals simp [ptrAsg] at hok

/-- What the elaborator gives for the name that `va_start` uses (§7.16.1.4):
the value of the parameter that points to the arguments, as a value of the
type `va_list`. -/
theorem elabExpr_vaStart {x : String} {n : Nat} {s s' : Elab.St} {v : EV} {q : Qual} {p : Pointer}
    (ha : PAgrees dm σ s ctx env) (hr : reserved x = true)
    (hi : σ.ids argsName = some (.obj argsTy q p)) (he : elabExpr (n + 1) (.ident x) s = .ok (v, s')) :
    s' = s ∧ ∃ core, (env.lookup core <|> ctx.globals.lookup core) = some p ∧
      v = { e := .cast argsTy slotPtr (.load argsTy (.var core)), t := slotPtr } := by
  obtain rfl : x = "__safecc_va_start" := by simpa [reserved] using hr
  obtain ⟨core, qt, st, hf, hq, -, -, hl⟩ := ha.obj _ _ _ _ hi
  rw [elabExpr] at he
  simp only [lookupId] at he
  el_simp at he
  rw [hf] at he
  cases he
  exact ⟨rfl, core, hl, by rw [hq]⟩

/-- The value that `va_start` gives, in the core. -/
theorem QR.vaStart (hc : ctx.dm = dm) {core : Ident} {p : Pointer}
    (hl : (env.lookup core <|> ctx.globals.lookup core) = some p) :
    QR dm ctx env (.cast argsTy slotPtr (.load argsTy (.var core))) slotPtr (vaStartRun dm σ p) := by
  refine (QR.ptrCast (E := σ.tags) hc (by simp only [sizeAlign]) (QR.load_ptr hc (QL.var hl)) argsTy).mono
    fun m _ w m' fp hw => ⟨{}, ?_⟩
  obtain ⟨v, h1, h2⟩ := qmap_ok hw
  rw [qconv_none dm σ (vty_none rfl)] at h1
  obtain ⟨u, h3, h1⟩ := qbind_ok.1 h1
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl, rfl⟩ := h1
  exact qmap_of (qmap_of rfl (lift_ok h3)) h2

/-- The elaborator's correctness on the expressions of the fragment for
which the fuel is less than `N`: what `elab_peff` says, as a hypothesis
for the arguments of a call. -/
def ElabBelow (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (N : Nat) : Prop :=
  ∀ (e : Ast.Expr) (n : Nat), n < N → ∀ {s : Elab.St} {c : Cl} {v : EV} {s' : Elab.St},
    PAgrees dm σ s ctx env → qty dm σ e = some c →
    elabExpr n e s = .ok (v, s') → QResB dm σ ctx env e s v s' c

/-- `elab_simple` for an lvalue of the fragment that may be volatile. -/
theorem elab_simpleQ {N : Nat} (ih : ElabBelow dm σ ctx env N) :
    ∀ (e : Ast.Expr) (n : Nat), n < N → bfBase e = true → ∀ {s : Elab.St} {t : CType} {q : Qual} {v : EV}
      {s' : Elab.St}, PAgrees dm σ s ctx env → flexTy σ.tags t = false → qty dm σ e = some (.lv t q) →
      elabExpr n e s = .ok (v, s') → simpleLv v.e = true
  | e, 0, _, _, s, t, q, v, s', ha, hfx, ht, he => by
    rw [elabExpr] at he
    simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Except.bind] at he
    split at he <;> cases he
  | .ident x, n + 1, _, _, s, t, q, v, s', ha, hfx, ht, he => by
    have hres := qty_ident_lv dm σ ht
    simp only [qty, hres, Bool.false_eq_true, ↓reduceIte] at ht
    rw [elabExpr] at he
    split at he <;> try contradiction
    · rename_i hx; cases hx; simp [reserved] at hres
    rename_i hx
    cases hx
    simp only [lookupId] at he
    el_simp at he
    rcases hσ : σ.ids x with _ | ⟨t', c, p⟩ | w | _ <;> simp only [hσ, reduceCtorEq] at ht
    · obtain ⟨core, qt, st, hf, -⟩ := ha.obj x t' c p hσ
      rw [hf] at he
      cases st
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.pure, pure, Except.pure] at he
        cases he
        rfl
      · simp only [↓reduceIte, noteRef, StateT.bind, modify, modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet, StateT.pure, pure, Except.pure, bind,
          Except.bind] at he
        cases he
        rfl
    · split at ht <;> cases ht
    · split at ht <;> cases ht
  | .paren e, n + 1, hn, hb, s, t, q, v, s', ha, hfx, ht, he => by
    simp only [qty] at ht
    rw [elabExpr] at he
    el_simp at he
    exact elab_simpleQ ih e n (by omega) hb ha hfx ht he
  | .member e false f, n + 1, hn, hb, s, t, q, v, s', ha, hfx, ht, he => by
    simp only [bfBase] at hb
    simp only [qty] at ht
    rcases hq : qty dm σ e with _ | ce <;> simp only [hq] at ht
    · cases ht
    rcases hbase : ce.base false with _ | ⟨_ | _ | _ | _ | _ | _ | ⟨k, tag⟩, q'⟩ <;>
      simp only [hbase, Bool.false_eq_true, ↓reduceIte, rvCl_notlv] at ht <;> try cases ht
    cases ce with
    | rv _ => simp [Cl.base] at hbase
    | lv t0 q0 =>
      simp only [Cl.base, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbase
      obtain ⟨rfl, rfl⟩ := hbase
      rcases hm : σ.member? k tag f with _ | ⟨o, t1, c1⟩ <;> simp only [hm] at ht
      · split at ht
        · cases ht
        split at ht
        · split at ht <;> cases ht
        · split at ht
          · split at ht
            · rename_i h; cases ht
              simp only [Bool.and_eq_true] at h
              simp [flexTy, h.1.1] at hfx
            · cases ht
          · cases ht
      · rw [elabExpr] at he
        el_simp at he
        obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
        have hr : QRes dm σ ctx env e s v0 s0 (.lv (.composite k tag) q0) :=
          (ih e n (by omega) ha hq h1).resolve_right fun h => by
            rcases h with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
        obtain ⟨k1, f1, b1, l1, t1', q1, vol1, ev1⟩ := hr
        have ha1 := ha.keep k1
        dsimp only at he
        simp only [l1, t1', StateT.pure, pure, Except.pure] at he
        obtain ⟨ce1, hch, hx⟩ := selectMarked_agree ha1 t1' hm he
        cases hx
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        rw [hch.simpleLv]
        exact elab_simpleQ ih e n (by omega) hb ha rfl hq h1
  | .member _ true _, _ + 1, _, hb, _, _, _, _, _, _, _, _, _ | .const _, _ + 1, _, hb, _, _, _, _, _, _, _, _, _
  | .string _, _ + 1, _, hb, _, _, _, _, _, _, _, _, _ | .unary .., _ + 1, _, hb, _, _, _, _, _, _, _, _, _
  | .binary .., _ + 1, _, hb, _, _, _, _, _, _, _, _, _ | .cond .., _ + 1, _, hb, _, _, _, _, _, _, _, _, _
  | .assign .., _ + 1, _, hb, _, _, _, _, _, _, _, _, _ | .comma .., _ + 1, _, hb, _, _, _, _, _, _, _, _, _
  | .call .., _ + 1, _, hb, _, _, _, _, _, _, _, _, _ | .index .., _ + 1, _, hb, _, _, _, _, _, _, _, _, _
  | .postfix .., _ + 1, _, hb, _, _, _, _, _, _, _, _, _ | .prefix .., _ + 1, _, hb, _, _, _, _, _, _, _, _, _
  | .cast .., _ + 1, _, hb, _, _, _, _, _, _, _, _, _ | .sizeofE _, _ + 1, _, hb, _, _, _, _, _, _, _, _, _
  | .sizeofT _, _ + 1, _, hb, _, _, _, _, _, _, _, _, _ | .alignofT _, _ + 1, _, hb, _, _, _, _, _, _, _, _, _
  | .generic .., _ + 1, _, hb, _, _, _, _, _, _, _, _, _
  | .trailing .., _ + 1, _, hb, _, _, _, _, _, _, _, _, _ | .compound .., _ + 1, _, hb, _, _, _, _, _, _, _, _, _ => by
    simp [bfBase] at hb

/-- A null pointer constant `(void *)0` has the type `void *` (§6.3.2.3p3). -/
theorem voidNull_ty : ∀ {e : Ast.Expr} {c : Cl}, qty dm σ e = some c → voidNull dm σ e = some true →
    c.vt = .pointer {} .void
  | .paren e, c, hq, h => by
    simp only [voidNull] at h
    simp only [qty] at hq
    exact voidNull_ty hq h
  | .cast tn e, c, hq, h => by
    simp only [voidNull] at h
    split at h
    · rename_i ht
      rw [qty_cast] at hq
      simp only [castCl, ltyName_noTd (td := σ.tds) ht] at hq
      repeat' split at hq
      all_goals first | (cases hq; done) | (cases hq; simp_all [Cl.vt]; done)
    · split at h <;> cases h
  | .ident _, _, _, h | .const _, _, _, h | .string _, _, _, h | .generic .., _, _, h | .index .., _, _, h
  | .call .., _, _, h | .member .., _, _, h | .postfix .., _, _, h | .compound .., _, _, h
  | .prefix .., _, _, h | .unary .., _, _, h | .sizeofE _, _, _, h | .sizeofT _, _, _, h
  | .alignofT _, _, _, h | .binary .., _, _, h | .cond .., _, _, h | .assign .., _, _, h
  | .comma .., _, _, h | .trailing .., _, _, h => by simp [voidNull] at h

/-- An argument of the fragment is passed as if by assignment (§6.5.2.2p7), also without a
prototype, where its type is right (`oldFits`, §6.5.2.2p6). -/
theorem convertArg_eq {o : Bool} {p : CType} {v : EV} {a : Ast.Expr} {w : String} {s s' : Elab.St} {e : CType × Expr}
    {c : Cl} {nz nv : Bool} (ho : (!o || oldFits p (((some c).map Cl.vt).getD .void)) = true)
    (hq : argOk (some c) nz nv p = true) (hv : nv = true → c.vt = .pointer {} .void) (ht : v.t = c.vt)
    (h : convertArg o p v a w s = .ok (e, s')) :
    e.1 = p ∧ convertTo p { v with src := some a } w s = .ok (e.2, s') := by
  have key : (if o then oldArg p v else none) = none := by
    cases o with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_or, Option.map_some, Option.getD_some, ↓reduceIte] at ho ⊢
      unfold oldArg
      rw [ht, ho]
      split
      · rfl
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i q a' r b hvt
        simp only [argOk, ptrAsg, hvt] at hq
        rw [if_neg]
        intro hd
        by_cases hnv : nv = true
        · have := hv hnv
          rw [hvt] at this
          cases this
          simp at hd
        · simp only [hnv, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
            Bool.not_eq_true'] at hq hd
          rcases hq with hq | ⟨⟨-, h1⟩, h2⟩
          · cases hq; simp at hd
          · rcases hd with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all
      · rfl
  unfold convertArg at h
  rw [key] at h
  obtain ⟨e', s2, h1, h⟩ := st_bind_ok.1 h
  cases h
  exact ⟨rfl, h1⟩

theorem oldFits_sign {p vt : CType} (h : oldFits p vt = true) : oldSign p vt = false := by
  unfold oldSign
  split
  · rename_i a b
    have : oldKind a = oldKind b := by simpa [oldFits] using h
    simp [this]
  · rfl

/-- Where the types do not differ in their sign alone, an argument is converted as by assignment. -/
theorem argVal_conv {o : Bool} {t vt : CType} (h : (!o || oldFits t vt) = true) :
    (fun (_ : Mem) w => argVal dm o t vt w) = fun _ w => .ok (argConv dm t w) := by
  funext _ w
  cases o with
  | false => simp [argVal]
  | true => simp [argVal, oldFits_sign (by simpa using h)]

/-- What the elaborator does with an argument whose type differs from the one of its parameter only in the sign
(`oldSign`, §6.5.2.2p6): it shifts the value in the signed type `s` by 0. -/
theorem oldArg_sign {p vt : CType} {v : EV} (h : oldSign p vt = true) (ht : v.t = vt) :
    ∃ a b s, p = .int a ∧ vt = .int b ∧ s.isChar = false ∧ (a.isChar = true → b.isChar = false) ∧
      (s = .int ∨ s = .long ∨ s = .llong) ∧
      (oldKind a = s ∧ oldKind b = s.toUnsigned ∨ oldKind a = s.toUnsigned ∧ oldKind b = s) ∧
      oldArg p v = some (p, toKind a { e := .binop .shl s (toKind s v) (.intConst s 0), t := .int s }) := by
  subst ht
  rcases hp : p with _ | a | _ | _ | _ | _ | _ <;> rcases hv : v.t with _ | b | _ | _ | _ | _ | _ <;>
    rw [hp, hv] at h <;> try (cases h; done)
  cases a <;> cases b <;> first
    | (cases h; done)
    | exact ⟨_, _, .int, rfl, rfl, rfl, by decide, by decide, by decide, by unfold oldArg; rw [hv]; rfl⟩
    | exact ⟨_, _, .long, rfl, rfl, rfl, by decide, by decide, by decide, by unfold oldArg; rw [hv]; rfl⟩
    | exact ⟨_, _, .llong, rfl, rfl, rfl, by decide, by decide, by decide, by unfold oldArg; rw [hv]; rfl⟩

/-- A value that a signed type and the corresponding unsigned one have is not negative. -/
theorem inRange_sign {s : IntKind} (hs : s = .int ∨ s = .long ∨ s = .llong) {x : Int}
    (h : dm.inRange s.toUnsigned x) : 0 ≤ x := by
  have := h.1
  rcases hs with rfl | rfl | rfl <;> simpa [DataModel.minValue, DataModel.isSigned, IntKind.toUnsigned] using this

/-- A shift by 0 (§6.5.7p4). -/
theorem arith_shl0 (hs : Sane dm) {s : IntKind} {x : Int} (hx : dm.inRange s x) (h0 : 0 ≤ x) :
    dm.arith .shl s x 0 = .ok x := by
  have hw : ¬ dm.width s = 0 := by have := hs.width s; omega
  simp [DataModel.arith, hw, hx, h0, dm.convert_of_inRange s x (hs.width s) hx]

/-- An argument of a call without a prototype whose type differs from the one of its parameter only in the sign
(§6.5.2.2p6): where both types have its value, the core has it too. -/
theorem QRes.argSign (hs : PSane dm) (hc : ctx.dm = dm) {a : Ast.Expr} {c : Cl} {t : CType}
    {s s1 s2 s3 : Elab.St} {v0 v : EV} {e : CType × Expr} {w : String} (ha : PAgrees dm σ s ctx env)
    (hp : qty dm σ a = some c) (hg : oldSign t c.vt = true)
    (h : QResB dm σ ctx env a s v0 s1 c) (hr : Elab.rval v0 s1 = .ok (v, s2))
    (h3 : convertArg true t v a w s2 = .ok (e, s3)) :
    PKeeps s s3 ∧ e.1 = t ∧
      QR dm ctx env e.2 t (qmap (ptrConvRun dm (σ.fpAt dm a) t (qty dm σ a) fun m => qval dm σ m a)
        fun _ x => argVal dm true t (((qty dm σ a).map Cl.vt).getD .void) x) := by
  obtain ⟨k2, -, -, t2, ev2⟩ := h.rval hs hc ha hp hr
  obtain ⟨ka, kb, sk, rfl, hvt, hsc, hab, hsk, hk, hold⟩ := oldArg_sign hg t2
  unfold convertArg at h3
  simp only [↓reduceIte, hold, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  have hmap : (qty dm σ a).map Cl.vt = some (.int kb) := by rw [hp, ← hvt]; rfl
  rw [hvt] at t2 ev2
  refine ⟨k2, rfl, ?_⟩
  rw [ptrConvRun_int _ hmap, hmap]
  have h1 := QR.binop (op := .shl) hs.sane hc (QR.toKind (k := sk) hs.sane hc t2 ev2 hsc)
    (QR.const hc (k := sk) (x := 0) (inRange_zero hs.sane sk)) (by intro h; cases h) hsc hsc
  refine (QR.toKindC (k := ka) hs.sane hc (v := { e := _, t := .int sk }) rfl h1).mono fun m hm y m' fp hy => ?_
  obtain ⟨u, hu, hy⟩ := qmap_ok hy
  -- the value is a number
  obtain ⟨x, hn, rfl, hx⟩ : ∃ x, qnum (fun m => qval dm σ m a) m = .ok (.int x, m', fp) ∧ u = .int x ∧
      dm.inRange kb x := by
    unfold qnumFor at hu
    split at hu
    · rename_i hch
      have hf := (ev2 m hm _ _ _ hu).1
      obtain ⟨x, rfl, hx⟩ := hf.int (hab hch)
      exact ⟨x, qnum_of hu rfl, rfl, hx⟩
    · obtain ⟨z, hz, hn⟩ := qnum_ok hu
      obtain ⟨x, rfl, -, hx, -⟩ := (ev2 m hm _ _ _ hz).1.num hn
      exact ⟨x, hu, rfl, hx⟩
  have hb : dm.inRange (oldKind ka) x ∧ dm.inRange (oldKind kb) x := by
    unfold argVal at hy
    simp only [Option.getD_some, hvt ▸ hg, SV.toInt, oldBoth, Bool.true_and] at hy
    split at hy
    · cases hy
    · rename_i hn
      have hn : decide (dm.inRange (oldKind ka) x) = true ∧ decide (dm.inRange (oldKind kb) x) = true := by
        rw [Bool.not_eq_true, Bool.not_eq_false'] at hn
        exact Bool.and_eq_true_iff.1 hn
      exact ⟨of_decide_eq_true hn.1, of_decide_eq_true hn.2⟩
  have hy' : argConv dm (.int ka) (.int x) = y := by
    unfold argVal at hy
    split at hy
    · cases hy
    · cases hy; rfl
  have hsx : dm.inRange sk x ∧ 0 ≤ x := by
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hb
    · exact ⟨hb.1, inRange_sign hsk hb.2⟩
    · exact ⟨hb.2, inRange_sign hsk hb.1⟩
  have hq : qmap (qnum fun m => qval dm σ m a) (fun _ w => .ok (.int (dm.convert sk w.toInt))) m =
      .ok (.int x, m', fp) := qmap_of hn (by simp [SV.toInt, inRange_convert hs hsx.1])
  have hsh := qbin_of (r2 := fun m => .ok (.int 0, m, {})) (g := fun _ v1 v2 => (dm.arith .shl sk v1.toInt v2.toInt).map .int)
    (w := .int x) hq rfl (by simp [SV.toInt, arith_shl0 hs.sane hsx.1 hsx.2, Except.map]) (by simp [BFoot.clash, meets])
  exact ⟨_, qmap_of (qnumFor_int ⟨x, rfl⟩ hsh) (by rw [← hy']; rfl)⟩

/-- The arguments of a call of the fragment as the elaborator gives
them (`ArgsOf`) evaluate in the core as `qrunArgs` says (`QArgs`), where
the elaborator is correct below the fuel `N`. -/
theorem argsOf_qargsB (hs : PSane dm) (hc : ctx.dm = dm) {N : Nat} {o : Bool}
    (ih : ElabBelow dm σ ctx env N) :
    ∀ (as : List Ast.Expr) (ts : List CType) (i : Nat) (s0 s1 : Elab.St) (es : List (CType × Expr)),
      PAgrees dm σ s0 ctx env → qtyArgs dm σ o as ts = true → (∀ t ∈ ts, objTy σ.tags t = true) →
      ArgsOf N o as ts i s0 es s1 →
      PKeeps s0 s1 ∧ es.map (·.1) = ts ∧ QArgs dm ctx env (es.map (·.2)) ts (fun m => qrunArgs dm σ m o as ts)
  | [], [], _, _, _, _, _, _, _, hA => by
    obtain ⟨rfl, rfl⟩ := hA
    exact ⟨PKeeps.refl _, rfl, QArgs.nil⟩
  | a :: as, t :: ts, i, s0, s1, es, ha0, hq, hts, hA => by
    obtain ⟨n', hn', v0, s2, v1, s3, e, s4, es', h1, h2, h3, rfl, hA⟩ := hA
    simp only [qtyArgs, Bool.and_eq_true] at hq
    obtain ⟨⟨⟨hq1, -⟩, ho⟩, hq2⟩ := hq
    rcases hqa : qty dm σ a with _ | ca
    · simp [hqa, argOk] at hq1
    rw [hqa] at hq1 ho
    have hR := ih a n' hn' ha0 hqa h1
    obtain ⟨-, -, -, t1, -⟩ := hR.rval hs hc ha0 hqa h2
    by_cases ho1 : (!o || oldFits t (((some ca).map Cl.vt).getD .void)) = true
    rotate_left
    · rw [Bool.or_eq_true, or_iff_right ho1] at ho
      obtain rfl : o = true := by cases o <;> simp_all
      obtain ⟨k1, he1, ev⟩ := QRes.argSign hs hc ha0 hqa ho hR h2 h3
      obtain ⟨k2, hes, evs⟩ := argsOf_qargsB hs hc ih as ts (i + 1) s4 s1 es' (ha0.keep k1) hq2
        (fun t' h' => hts t' (List.mem_cons_of_mem _ h')) hA
      exact ⟨k1.trans k2, by simp [he1, hes], QArgs.cons ev evs⟩
    replace ho := ho1
    obtain ⟨he1, h3⟩ := convertArg_eq ho hq1 (fun h => voidNull_ty hqa (by simpa using h)) t1 h3
    have hnv := fun h : (voidNull dm σ a == some true) = true =>
      nv_voidNull hs.sane ha0.ice h1 h2 (hR.rval_nv hs hc ha0 hqa h2) (by simpa using h)
    obtain ⟨k1, ev⟩ := QRes.arg hs hc ha0 hqa hq1 hnv (hts t List.mem_cons_self) hR h2 h3
    rw [← argVal_conv ho, ← hqa] at ev
    obtain ⟨k2, hes, evs⟩ := argsOf_qargsB hs hc ih as ts (i + 1) s4 s1 es' (ha0.keep k1) hq2
      (fun t' h' => hts t' (List.mem_cons_of_mem _ h')) hA
    exact ⟨k1.trans k2, by simp [he1, hes], QArgs.cons ev evs⟩
  | [], _ :: _, _, _, _, _, _, _, _, hA | _ :: _, [], _, _, _, _, _, _, _, hA => by
    simp [ArgsOf] at hA

/-- The semantics and the elaborator promote an argument in the same way
(§6.5.2.2p6). -/
theorem promoteArg_eq (t : CType) : promoteArg dm t = argPromote dm t := by
  rcases t with _ | _ | (_ | _ | _) | _ | _ | _ | _ <;> rfl

/-- What a call gives the type of the called function (`callTy`): it is as it is, or the function has no prototype and
gets one of the types of the arguments. -/
theorem callTy_some {c c' : Cl} {as : Unit → List CType} (h : callTy (some c) as = some c') :
    c' = c ∨ ∃ pq r, c.vt = .pointer pq (.function r [] true) ∧
      c' = .rv (.pointer pq (.function r (as ()) false)) := by
  unfold callTy at h
  split at h
  · rename_i pq r hv
    split at h
    · cases h; exact .inl rfl
    · rename_i t ts ha
      cases h
      exact .inr ⟨pq, r, by simpa using hv, by rw [ha]⟩
  · cases h; exact .inl rfl

/-- The arguments of a call through a pointer to a function without a prototype are not put together as one. -/
theorem qtyProm_trailing {o : Bool} : ∀ (as : List Ast.Expr), qtyArgs dm σ o as (qtyProm dm σ as) = true →
    ∀ a ∈ as, isTrailing a = false
  | [], _, _, h => by cases h
  | b :: as, h, a, ha => by
    simp only [qtyProm, qtyArgs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · cases hb : isTrailing a with
      | false => rfl
      | true =>
        have := h.1.1.1
        rw [hb, if_pos rfl] at this
        rcases hq : qty dm σ a with _ | c <;> simp [hq, argOk] at this
    · exact qtyProm_trailing as h.2 a ha

/-- The elaborator takes the arguments of a call through a pointer to a function without a prototype one by one. -/
theorem qtyProm_callForm {o : Bool} {as : List Ast.Expr} (h : qtyArgs dm σ o as (qtyProm dm σ as) = true) :
    callForm as [] true = (as, [], true) := by
  have hfl : flatArgs as = as := by
    unfold flatArgs
    split
    · rename_i x bs hl
      have := qtyProm_trailing as h _ (List.mem_of_getLast? hl)
      cases this
    · rfl
  simp [callForm, hfl]

/-- The arguments of a call through a pointer to a function without a prototype, as the elaborator promotes them
(`elabTrailing`, §6.5.2.2p6), have the types the semantics gives them (`qtyProm`), and evaluate in the core as
`qrunArgs` says, where the elaborator is correct below the fuel `N`. -/
theorem elabTrailing_qargs (hs : PSane dm) (hc : ctx.dm = dm) {N : Nat} (ih : ElabBelow dm σ ctx env N) :
    ∀ (as : List Ast.Expr) (n : Nat) (s0 s1 : Elab.St) (es : List (CType × Expr)), n ≤ N →
      PAgrees dm σ s0 ctx env → qtyArgs dm σ false as (qtyProm dm σ as) = true →
      (∀ t ∈ qtyProm dm σ as, objTy σ.tags t = true) → elabTrailing n as s0 = .ok (es, s1) →
      PKeeps s0 s1 ∧ es.map (·.1) = qtyProm dm σ as ∧
        QArgs dm ctx env (es.map (·.2)) (qtyProm dm σ as) (fun m => qrunArgs dm σ m false as (qtyProm dm σ as))
  | _, 0, _, _, _, _, _, _, _, h => by rw [elabTrailing] at h; exact absurd h err_ok
  | [], n + 1, _, _, _, _, _, _, _, h => by
    rw [elabTrailing] at h <;> try (intro h; cases h)
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨PKeeps.refl _, rfl, QArgs.nil⟩
  | a :: as, n + 1, s0, s1, es, hn, ha0, hq, hts, h => by
    have htr := qtyProm_trailing _ hq a List.mem_cons_self
    simp only [qtyProm, htr, Bool.false_eq_true, ↓reduceIte] at hq hts ⊢
    simp only [qtyArgs, Bool.and_eq_true] at hq
    obtain ⟨⟨⟨hq1, -⟩, -⟩, hq2⟩ := hq
    rcases hqa : qty dm σ a with _ | ca
    · simp [hqa, argOk] at hq1
    have htt : trailTy dm (some ca) = argPromote dm ca.vt := rfl
    rw [hqa, htt] at hq1 hts
    rw [htt]
    rw [elabTrailing] at h
    obtain ⟨v0, s2, h1, h⟩ := st_bind_ok.1 h
    obtain ⟨v1, s3, h2, h⟩ := st_bind_ok.1 h
    have hR := ih a n (by omega) ha0 hqa h1
    obtain ⟨k0, -, -, t1, -⟩ := hR.rval hs hc ha0 hqa h2
    have h' : (do
        let t := promoteArg (← get).dm v1.t
        let e ← convertTo t { v1 with src := some a } "an argument"
        return (t, e) :: (← elabTrailing n as) : E (List (CType × Expr))) s3 = .ok (es, s1) := by
      revert h
      rw [t1]
      cases hvt : ca.vt <;> rw [hvt] at hq1 <;> first
        | exact id
        | (simp [argPromote, argOk] at hq1; done)
    clear h
    obtain ⟨s4, s5, e3, h'⟩ := st_bind_ok.1 h'
    cases e3
    have hpt : promoteArg s3.dm v1.t = argPromote dm ca.vt := by
      rw [(ha0.keep k0).dm, t1, promoteArg_eq]
    rw [hpt] at h'
    obtain ⟨e, s6, h3, h'⟩ := st_bind_ok.1 h'
    obtain ⟨es', s7, h4, h'⟩ := st_bind_ok.1 h'
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    have hnv := fun h : (voidNull dm σ a == some true) = true =>
      nv_voidNull hs.sane ha0.ice h1 h2 (hR.rval_nv hs hc ha0 hqa h2) (by simpa using h)
    obtain ⟨k1, ev⟩ := QRes.arg hs hc ha0 hqa hq1 hnv (hts _ List.mem_cons_self) hR h2 h3
    rw [← argVal_conv (o := false) (vt := ((qty dm σ a).map Cl.vt).getD .void) rfl] at ev
    obtain ⟨k2, hes, evs⟩ := elabTrailing_qargs hs hc ih as n s6 s7 es' (by omega) (ha0.keep k1) hq2
      (fun t' h' => hts t' (List.mem_cons_of_mem _ h')) h4
    exact ⟨k1.trans k2, by simp [hes], QArgs.cons ev evs⟩

/-- The function an identifier that is not reserved denotes. -/
theorem fnId_some {f : Ast.Expr} {g : String} {r : CType} {ps : List CType}
    (h : fnId σ f = some (g, r, ps)) :
    ∃ x v, (Ast.oldFn f).2 = .ident x ∧ reserved x = false ∧ σ.ids x = some (.fn g r ps v) := by
  unfold fnId at h
  split at h
  · rename_i x hx0
    split at h
    · cases h
    rename_i hr
    split at h
    · rename_i hσ
      cases h
      exact ⟨x, _, hx0, by simpa using hr, hσ⟩
    · cases h
  · cases h

/-- A callee that is an expression of the fragment is not marked (`Ast.oldFn`). -/
theorem oldFn_qty {f : Ast.Expr} {c : Cl} (h : qty dm σ f = some c) : Ast.oldFn f = (false, f) := by
  unfold Ast.oldFn
  split
  · rename_i e
    simp only [qty] at h
    repeat' split at h
    all_goals simp_all
  · rfl

/-- A call that may be evaluated as a void expression is a call of a
function with a prototype, which an identifier that is not reserved
denotes, or which the value of an expression of a pointer-to-function
type of the fragment points to, with arguments that may be passed to its
parameters (§6.5.2.2p1, p2). -/
theorem discOk_call {f : Ast.Expr} {args : List Ast.Expr}
    (h : discOk dm σ (.call f args) = true) :
    (∃ g r ps, fnId σ f = some (g, r, ps) ∧ (∀ t ∈ ps, objTy σ.tags t = true) ∧
        qtyArgs dm σ (Ast.oldFn f).1 args ps = true) ∨
      (fnId σ f = none ∧ ∃ c0 c pq r ps v, qty dm σ f = some c0 ∧
        callTy (some c0) (fun _ => qtyProm dm σ args) = some c ∧ c.vt = .pointer pq (.function r ps v) ∧
        objTy σ.tags (.pointer pq (.function r ps v)) = true ∧
          qtyArgs dm σ (Ast.oldFn f).1 args ps = true) := by
  simp only [discOk, vcallOk, qty_callId, callCl, vcallB, vret, Bool.or_eq_true] at h
  rcases hf : fnId σ f with _ | ⟨g, r, ps⟩
  · right
    refine ⟨rfl, ?_⟩
    simp only [hf] at h
    rcases hq : qty dm σ f with _ | c0
    · simp [hq, callTy] at h
    rw [hq] at h
    rcases hct : callTy (some c0) (fun _ => qtyProm dm σ args) with _ | c
    · simp [hct] at h
    simp only [hct, Option.map_some] at h
    rcases hv : c.vt with _ | _ | _ | ⟨pq, t⟩ | _ <;> simp only [hv] at h <;>
      try (simp at h; done)
    rcases t with _ | _ | _ | _ | _ | ⟨r, ps, v⟩ | _ <;> try (simp at h; done)
    refine ⟨c0, c, pq, r, ps, v, rfl, hct, hv, ?_⟩
    rcases h with h | h
    · dsimp only at h
      split at h
      · rename_i hb; simp only [Bool.and_eq_true] at hb; exact ⟨hb.1.1.1, hb.2⟩
      · cases h
    · cases r <;> try (simp at h; done)
      dsimp only at h
      split at h
      · rename_i e
        split at e
        · rename_i ho; cases e; exact ⟨ho, h⟩
        · cases e
      · cases h
  · left
    refine ⟨g, r, ps, rfl, ?_⟩
    simp only [hf] at h
    rcases h with h | h
    · split at h
      · rename_i hb
        simp only [Bool.and_eq_true] at hb
        exact ⟨List.all_eq_true.1 hb.1.2, hb.2⟩
      · cases h
    · cases r <;> simp only [Bool.false_eq_true] at h
      split at h
      · rename_i e
        split at e
        · rename_i ho; cases e; exact ⟨List.all_eq_true.1 ho, h⟩
        · cases e
      · cases h

/-- What the elaborator gives for a call through an expression `f` of a
pointer-to-function type of the fragment (§6.5.2.2p1): the core call,
of the type of the call, of the value of `f` (§6.3.2.1p2, p4), which
refines `qval`, with the arguments, which refine `qrunArgs`. The
elaborator is correct below the fuel `n + 2`. -/
theorem elab_callP (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat}
    (ih : ElabBelow dm σ ctx env (n + 2)) {f : Ast.Expr} {args : List Ast.Expr} {pq : Quals}
    {r : CType} {ps : List CType} {w : Bool} {c0 c : Cl} {s s' : Elab.St} {v : EV}
    (ha : PAgrees dm σ s ctx env) (hq : qty dm σ f = some c0)
    (hct : callTy (some c0) (fun _ => qtyProm dm σ args) = some c)
    (hvt : c.vt = .pointer pq (.function r ps w))
    (hobj : objTy σ.tags (.pointer pq (.function r ps w)) = true)
    (hqa : qtyArgs dm σ (Ast.oldFn f).1 args ps = true)
    (he : elabExpr (n + 2) (.call f args) s = .ok (v, s')) :
    ∃ fe ces t, PKeeps s s' ∧ v = { e := .call (coreFunType r ps false) fe ces, t := r } ∧
      QR dm ctx env fe (.pointer pq t) (fun m => qval dm σ m f) ∧
      QArgs dm ctx env ces ps (fun m => qrunArgs dm σ m (Ast.oldFn f).1 args ps) := by
  have ho := oldFn_qty hq
  have he' := he
  rw [elabExpr] at he'
  el_simp at he'
  rw [ho] at he' hqa ⊢
  dsimp only at he' hqa ⊢
  rcases h0 : elabExpr (n + 1) f s with _ | ⟨v0, s1⟩ <;> rw [h0] at he'
  · cases he'
  dsimp only at he'
  rcases h1 : rval v0 s1 with _ | ⟨fv, s2⟩ <;> rw [h1] at he'
  · cases he'
  obtain ⟨k1, -, -, ht, hF⟩ :=
    (ih f (n + 1) (by omega) ha hq h0).rval hs hc ha hq h1
  obtain ⟨h8, hts, hw⟩ := objTy_fnPtr hobj
  rcases callTy_some hct with rfl | ⟨pq', r', hv0, rfl⟩
  rotate_left
  · -- a function without a prototype, called with arguments
    cases hvt
    rw [hv0] at ht hF
    obtain ⟨extra, s3, h3, hv⟩ := elabExpr_callN h0 h1 ht (ha.keep k1).guard (qtyProm_callForm hqa) ho he
    obtain ⟨k2, hes, hQ⟩ := elabTrailing_qargs hs hc ih args (n + 1) s2 s3 extra (by omega) (ha.keep k1) hqa
      (fun t ht => (hts t ht).2) h3
    rw [hes] at hv
    obtain ⟨rfl, rfl⟩ := hv h8
    exact ⟨fv.e, _, _, k1.trans k2, rfl, hF, hQ⟩
  rw [hvt] at ht hF
  cases w with
  | true =>
    obtain rfl := hw rfl
    cases args with
    | cons a as => simp [qtyArgs] at hqa
    | nil =>
    obtain ⟨rfl, rfl⟩ := elabExpr_callP0 h0 h1 ht (ha.keep k1).guard ho he
    exact ⟨fv.e, _, _, k1, rfl, hF, by simpa only [qrunArgs, pure, Except.pure] using QArgs.nil⟩
  | false =>
  obtain ⟨named, hargs, rfl⟩ := elabExpr_callP h0 h1 ht
    (ha.keep k1).guard (qtyArgs_length args ps hqa) h8 (qtyArgs_callForm hqa h8) ho he
  obtain ⟨k2, -, hQ⟩ := argsOf_qargsB hs hc ih args ps 1 s2 s' named (ha.keep k1) hqa
    (fun t ht => (hts t ht).2) hargs
  exact ⟨fv.e, _, _, k1.trans k2, rfl, hF, hQ⟩

/-- A call of a function that returns `void` (`vcallOk`), of the function an
identifier denotes. -/
theorem vcallOk_ret {f : Ast.Expr} {args : List Ast.Expr} {g : String} {r : CType} {ps : List CType}
    (h : vcallOk dm σ (.call f args) = true) (hf : fnId σ f = some (g, r, ps)) : r = .void := by
  simp only [vcallOk, vcallB, vret, hf] at h
  cases r <;> first | rfl | cases h

/-- A call of a function that returns `void` (`vcallOk`), through a pointer. -/
theorem vcallOk_retP {f : Ast.Expr} {args : List Ast.Expr} {q : Quals} {r : CType} {ps : List CType}
    (h : vcallOk dm σ (.call f args) = true) (hf : fnId σ f = none)
    {w : Bool} (hq : (callTy (qty dm σ f) fun _ => qtyProm dm σ args).map Cl.vt = some (.pointer q (.function r ps w))) : r = .void := by
  simp only [vcallOk, vcallB, vret, hf, hq] at h
  cases r <;> first | rfl | cases h

/-- What the elaborator gives for a call, evaluated as a void expression
(§6.3.2.2p1, §6.8.3p2, §6.5.17p2): the core evaluates it as `qdisc` says,
which discards its value, if any (§6.5.2.2p5, §6.9.1p12). The elaborator
is correct below the fuel `N`, for the callee and the arguments. The
expression has the type `void` if the function returns `void` (`vcallOk`,
§6.5.2.2p5). -/
theorem elab_callT (hs : PSane dm) (hc : ctx.dm = dm) {N : Nat} (ih : ElabBelow dm σ ctx env N)
    {f : Ast.Expr} {args : List Ast.Expr} {s s1 s2 : Elab.St} {v0 v : EV}
    (ha : PAgrees dm σ s ctx env) (hok : discOk dm σ (.call f args) = true)
    (h1 : elabExpr N (.call f args) s = .ok (v0, s1))
    (h2 : rval v0 s1 = .ok (v, s2)) :
    PKeeps s s2 ∧ QD dm ctx env v.e (fun m => qdisc dm σ m (.call f args)) ∧
      (vcallOk dm σ (.call f args) = true → v.t = .void) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := by
    match N, h1 with
    | 0, h1 => rw [elabExpr] at h1; exact absurd h1 err_ok
    | 1, h1 =>
      rw [elabExpr] at h1
      el_simp at h1
      cases h0 : elabExpr 0 (Ast.oldFn f).2 s with
      | error => simp [h0] at h1
      | ok x => rw [elabExpr] at h0; exact absurd h0 err_ok
    | n + 2, _ => exact ⟨n, rfl⟩
  rcases discOk_call hok with ⟨g, r, ps, hf, hpt, hqa⟩ | ⟨hf, c0, c, pq, r, ps, w, hq, hct, hvt, hobj, hqa⟩
  · obtain ⟨x, _, hfx, hr, hσ⟩ := fnId_some hf
    obtain ⟨p, hx, ⟨h8, hw⟩, hp, hcall⟩ := ha.fn x g r ps _ hσ
    generalize hcore : g = core at hx hp
    rw [ha.dm] at hcall
    obtain ⟨named, hargs, rfl⟩ :=
      elabExpr_call hx hw hr ha.guard (qtyArgs_length args ps hqa) h8 (qtyArgs_callForm hqa h8) hfx h1
    rw [rval_plain rfl rfl, Except.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have k0 : PKeeps s { s with refs := core :: s.refs } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, rfl, rfl⟩
    obtain ⟨k1, hes, hQ⟩ := argsOf_qargsB hs hc ih args ps 1 _ _ named (ha.keep k0) hqa
      hpt hargs
    rw [hes, ite_self]
    refine ⟨k0.trans k1, ?_, fun hv => vcallOk_ret hv hf⟩
    simpa only [qdisc, callRun, hf, ↓reduceIte] using QD.call hp hQ hcall
  · obtain ⟨fe, ces, t, k, rfl, hF, hQ⟩ := elab_callP hs hc ih ha hq hct hvt hobj hqa h1
    rw [rval_plain rfl rfl, Except.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    refine ⟨k, ?_, fun hv => vcallOk_retP hv hf (by rw [hq, hct]; exact congrArg some hvt)⟩
    have := QD.callP (σ := σ) (r := r) hF hQ (objTy_fnPtr hobj).1 fun g r ps hg => by
      have := ha.sigs g r ps hg; rwa [ha.dm] at this
    simpa only [qdisc, callRun, hf, hq, hct, hvt, Option.map_some, ↓reduceIte, qval] using this

/-- `elab_callT` without the type. -/
theorem elab_callD (hs : PSane dm) (hc : ctx.dm = dm) {N : Nat} (ih : ElabBelow dm σ ctx env N)
    {f : Ast.Expr} {args : List Ast.Expr} {s s1 s2 : Elab.St} {v0 v : EV}
    (ha : PAgrees dm σ s ctx env) (hok : discOk dm σ (.call f args) = true)
    (h1 : elabExpr N (.call f args) s = .ok (v0, s1))
    (h2 : rval v0 s1 = .ok (v, s2)) :
    PKeeps s s2 ∧ QD dm ctx env v.e (fun m => qdisc dm σ m (.call f args)) :=
  let ⟨k, q, _⟩ := elab_callT hs hc ih ha hok h1 h2
  ⟨k, q⟩

/-- What the elaborator gives for `*E`, where `E` has a pointer-to-function
type (§6.5.3.2p4): a designator of the function (`FnRes`), whose
conversion is the value of `E`, where the surface semantics gives one
(`derefFn`). -/
theorem elab_derefFn (hs : PSane dm) (hc : ctx.dm = dm) {e : Ast.Expr} {ce c : Cl}
    {s s0 s1 s' : Elab.St} {v0 v1 v : EV} (ha : PAgrees dm σ s ctx env)
    (hq : qty dm σ e = some ce) (hf : fnPtrCl (qty dm σ e) = true)
    (ht : qty dm σ (.unary "*" e) = some c) (h : QResB dm σ ctx env e s v0 s0 ce)
    (h2 : rval v0 s0 = .ok (v1, s1)) (he : derefEV v1 s1 = .ok (v, s')) :
    FnRes dm σ ctx env (.unary "*" e) s v s' c := by
  obtain ⟨k1, -, -, t1, ev1⟩ := h.rval hs hc ha hq h2
  have hf' := hf
  simp only [fnPtrCl, hq, Option.map_some] at hf'
  split at hf'
  · rename_i q t hvt
    simp only [Option.some.injEq] at hvt
    have hno : opTy σ.tags t = false := by cases t <;> simp_all [funTy, opTy, flexTy, objTy]
    simp only [qty, hq, show ("*" : String) ≠ "&" by decide, ite_false, ite_true, hvt, hno,
      Bool.false_and, Bool.false_eq_true, Option.ite_none_right_eq_some, Option.some.injEq] at ht
    obtain ⟨-, rfl⟩ := ht
    have hw := (qty_wf e hq).vt
    rw [hvt] at t1 ev1 hw
    obtain rfl : q = {} := by
      rcases objTy_ptr.1 hw with (rfl | h) | ⟨h, -⟩
      · cases hf'
      · rw [opTy_funTy h] at hf'; cases hf'
      · exact h
    have hfn : isFunc t = true := by cases t <;> first | rfl | simp [funTy] at hf'
    unfold derefEV at he
    simp only [t1, hfn, ite_true, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨by simp [derefE], t, rfl, k1, rfl, rfl, ?_⟩
    intro m hm w m' fp hw
    simp only [qrun, show ("*" : String) ≠ "&" by decide, show ("*" : String) ≠ "!" by decide,
      ite_false, ite_true, hf] at hw
    unfold qmap at hw
    obtain ⟨⟨u, m1, f⟩, e1, hw⟩ := qbind_ok.1 hw
    obtain ⟨w', e2, hw⟩ := qbind_ok.1 hw
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl, rfl⟩ := hw
    simp only [derefFn] at e2
    split at e2
    · simp only [lift, Except.mapError, pure, Except.pure, Except.ok.injEq] at e2
      subst e2
      exact ev1.numP m hm _ _ _ ((qvalN_run dm σ m e).symm.trans e1)
    · cases e2
  · cases hf'

end safecc.Front.Sem
