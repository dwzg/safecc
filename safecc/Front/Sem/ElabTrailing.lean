-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabLit

/-!
# The elaborator on the arguments after the named ones

What the elaborator gives for the arguments of a call that are for no
parameter of the function (§6.5.2.2p7), which `Ast.nameUnit` puts together
as one (`Ast.Expr.trailing`): assignments that store them, promoted
(§6.5.2.2p6), in the object that a declaration of the innermost enclosing
block declares for them, one after the other, and the address of that
object. The core evaluates it as `qrun` says (`elab_trailing`).

The elaborator's correctness on the arguments is an hypothesis here
(`ElabBelow`), as in `safecc.Front.Sem.ElabLit`.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env} {K : Nat}

/-- What an argument for no parameter is, that the fragment has: its
promoted value may initialize an object of its promoted type (§6.5.16.1p1). -/
theorem trailOk_some {a : Ast.Expr} (h : trailOk dm σ (qty dm σ a) = true) :
    ∃ cl, qty dm σ a = some cl ∧ trailTy dm (qty dm σ a) = argPromote dm cl.vt ∧ valTy cl.vt = true ∧
      objTy σ.tags (argPromote dm cl.vt) = true ∧
      linitOk dm σ (argPromote dm cl.vt) a = true := by
  rcases hq : qty dm σ a with _ | cl <;> rw [hq] at h
  · simp [trailOk] at h
  have ht : trailTy dm (some cl) = argPromote dm cl.vt := rfl
  simp only [trailOk, ht, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨cl, rfl, ht, h1, h2, ?_⟩
  unfold linitOk
  rw [hq]
  rcases hvt : cl.vt with _ | k | k | ⟨q, t⟩ | _ | _ | _ <;> rw [hvt] at h1 h2 <;>
    simp only [valTy, Bool.false_eq_true] at h1 <;> simp only [argPromote, hvt]
  · cases k <;> first | (simp [fragFlt] at h1; done) | rfl
  · simp [ptrAsg]
  · simp

/-- An argument begins after the elements that are taken, and ends after it begins. -/
theorem slotPos_le {E : TypeEnv} (t : CType) (i : Nat) : i ≤ slotPos dm E t i ∧ slotPos dm E t i ≤ slotEnd dm E t i := by
  refine ⟨?_, by unfold slotEnd; omega⟩
  unfold slotPos
  split
  · split <;> omega
  · exact Nat.le_refl _

theorem slotsEnd_le {E : TypeEnv} : ∀ (ts : List CType) (i : Nat), i ≤ slotsEnd dm E ts i
  | [], _ => Nat.le_refl _
  | t :: ts, i => by
    rw [slotsEnd]
    have h1 := slotPos_le (dm := dm) (E := E) t i
    have h2 := slotsEnd_le (E := E) ts (slotEnd dm E t i)
    omega

/-- Where the arguments fit, each has an object type, so none is for the parameter of the type `argsTy`. -/
theorem slotsFit_trailing {E : TypeEnv} {T : CType} {as : List Ast.Expr}
    (h : slotsFit dm E (qtyProm dm σ as) T = true) : ∀ a ∈ as, isTrailing a = false := by
  have hv : CType.void ∉ qtyProm dm σ as := by
    intro hm
    unfold slotsFit at h
    split at h
    · simp only [Bool.and_eq_true, List.all_eq_true] at h
      have := h.1 _ hm
      simp [oneSlot, sizeAlign] at this
    · simp only [Bool.and_eq_true, List.all_eq_true] at h
      have := h.1 _ hm
      simp [sizeAlign] at this
    · cases h
  intro a ha
  cases hb : isTrailing a with
  | false => rfl
  | true =>
    refine absurd ?_ hv
    clear h hv
    induction as with
    | nil => cases ha
    | cons b bs ih =>
      rw [qtyProm]
      rcases List.mem_cons.1 ha with rfl | ha
      · simp [hb]
      · exact List.mem_cons_of_mem _ (ih ha)

/-- The object that keeps the argument at the element `i`, in the core (`Elab.argStores`):
as `slotRun` says. -/
theorem QL.slot (hs : PSane dm) (hc : ctx.dm = dm) (hx : TExt σ.tags ctx.tenv) {core : Ident}
    {p : Pointer} (hl : (env.lookup core <|> ctx.globals.lookup core) = some p) {t : CType}
    (ht : objTy σ.tags t = true) {i : Nat} (hi : (i : Int) ≤ dm.maxValue (pdKind dm)) :
    QL dm ctx env (.deref (.cast slotPtr (.pointer {} t)
      (.ptrAdd (.int .ullong) (.decay (.var core)) (.intConst (ptrdiffKind dm) i)))) (slotRun dm σ t p i) := by
  have hr : dm.inRange (pdKind dm) (i : Int) := by
    have h0 := (inRange_zero hs.sane (pdKind dm)).1
    exact ⟨by omega, hi⟩
  have hsz : sizeAlign ctx.dm ctx.tenv (.int .ullong) =
      some (szOf dm σ.tags (.int .ullong), dm.sizeOf .ullong) := by
    simp [sizeAlign, szOf, hc]
  refine (QL.deref (QR.ptrCast (E := σ.tags) hc (sizeAlign_objTy_ext hx (.inr (opTy_of ht)))
    (QR.ptrAdd (σ := σ) hc hsz (QR.decay (q := {}) (QL.var hl)) (QR.const hc hr)) slotPtr)).mono
    fun m _ w m' fp hw => ?_
  unfold slotRun at hw
  obtain ⟨u, h1, hw⟩ := qbind_ok.1 hw
  obtain ⟨u', h2, hw⟩ := qbind_ok.1 hw
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl, rfl⟩ := hw
  exact ⟨_, qmap_of (qbin_of rfl rfl (lift_ok h1) rfl) (lift_ok h2)⟩

theorem qtrailCons_ok {r1 R : Mem → Except Err (Mem × BFoot)} {m m' : Mem} {fp : BFoot}
    (h : qtrailCons r1 R m = .ok (m', fp)) :
    ∃ m1 f1 f2, r1 m = .ok (m1, f1) ∧ R m1 = .ok (m', f2) := by
  unfold qtrailCons at h
  obtain ⟨⟨m1, f1⟩, h1, h⟩ := qbind_ok.1 h
  obtain ⟨⟨m2, f2⟩, h2, h⟩ := qbind_ok.1 h
  cases hcl : f1.clash f2 <;> simp only [hcl] at h
  · simp only [pure, Except.pure, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨m1, f1, f2, h1, h2⟩
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- An effect on the memory is a void expression (§6.8.3p2). -/
theorem EffP.qd {ce : Expr} {F : Mem → Except Err Mem} (h : EffP dm ctx env ce F) :
    QD dm ctx env ce fun m => (F m).map fun m' => (.int 0, m', {}) := by
  intro m hm v m' fp hv
  obtain ⟨m1, h1, h2⟩ := map_ok hv
  simp only [Prod.mk.injEq] at h2
  obtain ⟨-, rfl, -⟩ := h2
  exact h m hm m1 h1

/-- The arguments for no parameter as the elaborator gives them
(`Elab.elabTrailing`): of the types that the semantics gives them, and the stores of them in the
object `core` that keeps them, at `p`, of which the first `i` elements are taken,
followed by `last`, are evaluated as `qrunTrail` says. -/
theorem elabTrailing_ok (hs : PSane dm) (hc : ctx.dm = dm) (ihE : ElabBelow dm σ ctx env K)
    {core : Ident} {p : Pointer} (hl : (env.lookup core <|> ctx.globals.lookup core) = some p)
    {last : Expr} {T : CType} (hlast : QR dm ctx env last T fun m => .ok (.ptr p, m, {})) :
    ∀ (as : List Ast.Expr) (n : Nat) (s s' : Elab.St) (es : List (CType × Expr)), n ≤ K →
      PAgrees dm σ s ctx env → qtyTrail dm σ as = true → (∀ a ∈ as, isTrailing a = false) →
      elabTrailing n as s = .ok (es, s') →
      PKeeps s s' ∧ es.map (·.1) = qtyProm dm σ as ∧
      ∀ i : Nat, (slotsEnd dm σ.tags (qtyProm dm σ as) i : Int) ≤ dm.maxValue (pdKind dm) →
        QR dm ctx env ((argStores dm σ.tags core es i).foldr (fun st acc => Expr.comma st acc) last) T
          fun m => (qrunTrail dm σ m p i as).map fun r => (.ptr p, r.1, r.2)
  | _, 0, s, s', es, _, _, _, _, h => by rw [elabTrailing] at h; exact absurd h err_ok
  | [], n + 1, s, s', es, _, _, _, _, h => by
    rw [elabTrailing] at h <;> try (intro h; cases h)
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨PKeeps.refl _, by rw [qtyProm]; rfl, fun i _ => hlast.mono fun m _ v m' fp hv => ⟨{}, ?_⟩⟩
    simp only [qrunTrail, pure, Except.pure, Except.map, Except.ok.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl, rfl⟩ := hv
    rfl
  | a :: as, n + 1, s, s', es, hn, ha, hq, hnt, h => by
    rw [qtyTrail, Bool.and_eq_true] at hq
    obtain ⟨cl, hqa, htt, hval, hot, hio⟩ := trailOk_some hq.1
    rw [elabTrailing] at h
    obtain ⟨v0, s1, e1, h⟩ := st_bind_ok.1 h
    obtain ⟨v, s2, e2, h⟩ := st_bind_ok.1 h
    obtain ⟨k2, -, -, t2, -⟩ := (ihE a n (by omega) ha hqa e1).rval hs hc ha hqa e2
    have h' : (do
        let t := promoteArg (← get).dm v.t
        let e ← convertTo t { v with src := some a } "an argument"
        return (t, e) :: (← elabTrailing n as) : E (List (CType × Expr))) s2 = .ok (es, s') := by
      revert h
      rw [t2]
      cases hvt : cl.vt <;> rw [hvt] at hval <;> simp only [valTy, Bool.false_eq_true] at hval <;> exact id
    clear h
    obtain ⟨s3, s4, e3, h'⟩ := st_bind_ok.1 h'
    cases e3
    have hpt : promoteArg s2.dm v.t = argPromote dm cl.vt := by
      rw [(ha.keep k2).dm, t2, promoteArg_eq]
    rw [hpt] at h'
    obtain ⟨e, s5, e4, h'⟩ := st_bind_ok.1 h'
    obtain ⟨es', s6, e5, h'⟩ := st_bind_ok.1 h'
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    have hst := fun i hi => elabStore_ok (σ := σ) hs hc ihE ha hio hot
      (QL.slot (i := i) hs hc ha.ctenv hl hot hi) (show n < K by omega) e1 e2 e4
    have hk0 : ((0 : Nat) : Int) ≤ dm.maxValue (pdKind dm) :=
      (inRange_zero hs.sane (pdKind dm)).2
    have k5 := (hst 0 hk0).1
    have hpr : qtyProm dm σ (a :: as) = argPromote dm cl.vt :: qtyProm dm σ as := by
      rw [qtyProm, hnt a List.mem_cons_self, htt]; rfl
    obtain ⟨k6, hlen, hrec⟩ := elabTrailing_ok hs hc ihE hl hlast as n s5 s6 es' (by omega)
      (ha.keep k5) hq.2 (fun b hb => hnt b (List.mem_cons_of_mem _ hb)) e5
    refine ⟨k5.trans k6, by rw [hpr, List.map_cons, hlen], fun i hi => ?_⟩
    · rw [hpr, slotsEnd] at hi
      have hp := slotPos_le (dm := dm) (E := σ.tags) (argPromote dm cl.vt) i
      have he := slotsEnd_le (dm := dm) (E := σ.tags) (qtyProm dm σ as) (slotEnd dm σ.tags (argPromote dm cl.vt) i)
      rw [argStores, List.foldr_cons]
      refine (QR.comma ((hst _ (by omega)).2 Same.id).qd (hrec _ hi)).mono fun m _ v m' fp hv => ?_
      obtain ⟨⟨m1, f⟩, h1, h2⟩ := map_ok hv
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      rw [qrunTrail] at h1
      obtain ⟨m0, f1, f2, h3, h4⟩ := qtrailCons_ok h1
      rw [htt] at h3 h4
      have h3 : lstore dm σ m (argPromote dm cl.vt) (slotRun dm σ (argPromote dm cl.vt) p (slotPos dm σ.tags (argPromote dm cl.vt) i))
          (ptrConvRun dm (σ.fpAt dm a) (argPromote dm cl.vt) (qty dm σ a) fun m => qval dm σ m a) = .ok m0 :=
        lstoreF_ok h3
      exact ⟨_, by rw [h3]; simp [Except.map, qseq, h4, bind, Except.bind, pure, Except.pure]; rfl⟩

/-- **The elaborator is correct on the arguments of a call after the named
ones** (§6.5.2.2p6, p7), where it is on each of them: the core expression
stores them in the object that keeps them and is its address. -/
theorem elab_trailing (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} (ihE : ElabBelow dm σ ctx env n)
    {x : String} {as : List Ast.Expr} {s s' : Elab.St} {c : Cl} {v : EV} (ha : PAgrees dm σ s ctx env)
    (ht : qty dm σ (.trailing x as) = some c)
    (he : elabExpr (n + 1) (.trailing x as) s = .ok (v, s')) :
    QRes dm σ ctx env (.trailing x as) s v s' c := by
  rw [elabExpr] at he
  simp only [qty] at ht
  by_cases hemp : as.isEmpty = true
  · simp only [hemp, ↓reduceIte, Option.some.injEq] at ht he
    subst ht
    cases he
    refine ⟨PKeeps.refl _, rfl, rfl, NVOk.of rfl rfl, rfl, QR.nullPtr.mono fun m _ v m' fp h => ⟨fp, ?_⟩⟩
    simpa only [qrun, hemp, ↓reduceIte, pure, Except.pure] using h
  simp only [hemp, Bool.false_eq_true, ↓reduceIte] at ht he
  split at ht
  rotate_left
  · cases ht
  rename_i T q p hid
  split at ht
  rotate_left
  · cases ht
  rename_i hb
  cases ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨hfit, hk⟩, hq⟩ := hb
  obtain ⟨core, qt, st, hfind, h1, h2, h3, hcore⟩ := ha.obj _ _ _ _ hid
  have hlook : ∀ s0 : Elab.St, s0.ids = s.ids → lookupId x s0 = .ok (some (.var core qt st), s0) := by
    intro s0 h0
    simp [lookupId, h0, hfind, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
      StateT.get, pure, StateT.pure, Except.pure]
  obtain ⟨sg, sg', eg, he⟩ := st_bind_ok.1 he
  cases eg
  obtain ⟨es, s1, e1, he⟩ := st_bind_ok.1 he
  have hlast : QR dm ctx env (.cast slotPtr argsTy (.decay (.var core))) argsTy
      fun m => .ok (.ptr p, m, {}) :=
    (QR.ptrCast (E := σ.tags) hc (by simp only [sizeAlign]) (QR.decay (q := {}) (t := .int .ullong) (QL.var hcore)) slotPtr).mono
      fun m _ w m' fp hw => ⟨{}, by
        simp only [Except.ok.injEq, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl, rfl⟩ := hw
        exact qmap_of rfl rfl⟩
  obtain ⟨k1, hle, hrun⟩ := elabTrailing_ok hs hc ihE hcore hlast as n s s1 es (Nat.le_refl n) ha hq
    (slotsFit_trailing hfit) e1
  obtain ⟨r0, s2, e2, he⟩ := st_bind_ok.1 he
  rw [hlook s1 k1.ids] at e2
  cases e2
  obtain ⟨t0, c0, v0⟩ := qt
  dsimp only at h1
  subst h1
  cases st with
  | true => exact absurd he err_ok
  | false =>
  dsimp only at he
  obtain ⟨s3, s4, e3, he⟩ := st_bind_ok.1 he
  cases e3
  have hall : slotsFit s1.dm s1.tenv (es.map (·.1)) t0 = true := by
    rw [(ha.keep k1).dm, (ha.keep k1).tenv, hle]
    exact hfit
  simp only [hall, ↓reduceIte, pure, StateT.pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨k1, rfl, rfl, NVOk.of rfl rfl, rfl, ?_⟩
  rw [ha.dm, (ha.keep k1).tenv]
  refine (hrun 0 hk).mono fun m _ w m' fp hw => ⟨fp, ?_⟩
  simp only [qrun, hemp, Bool.false_eq_true, ↓reduceIte, hid] at hw
  obtain ⟨⟨m1, f⟩, h4, h5⟩ := qbind_ok.1 hw
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h5
  obtain ⟨rfl, rfl, rfl⟩ := h5
  rw [h4]; rfl

end safecc.Front.Sem
