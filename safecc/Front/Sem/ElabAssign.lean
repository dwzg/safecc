-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Assign
import safecc.Front.Sem.ElabInt

/-!
# The elaborator on assignments

The theorem (`elab_assign`): for an expression of the fragment of
`safecc.Front.Sem.Assign`, the core expression the elaborator gives
evaluates, in the core interpreter, to the value and the memory the
surface semantics gives, or stops with the undefined behaviour it gives;
and the elaborator keeps the identifiers in scope. As for `elab_int`, the
objects of character type in scope hold numbers (`Plain`), and they do so
after it.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : Denv} {P : Mem → Prop} {ctx : Ctx Stmt} {env : C.Env}

theorem convert_convert (hs : Sane dm) (k : IntKind) (x : Int) :
    dm.convert k (dm.convert k x) = dm.convert k x :=
  dm.convert_of_inRange _ _ (hs.width k) (dm.convert_inRange _ _ (hs.width k))

/-- What the core interpreter gives for a result of the surface
semantics that changes the memory. -/
def coreRes2 (k : IntKind) : Except UB (Int × Mem) → Except Stop (Value × Mem)
  | .ok (x, m) => .ok (.int k x, m)
  | .error u => .error (.ub u)

/-- `Ev` for an expression with a side effect, which keeps `P`. -/
def Ev2 (P : Mem → Prop) (ctx : Ctx Stmt) (env : C.Env) (ce : Expr) (k : IntKind)
    (r : Mem → Except UB (Int × Mem)) : Prop :=
  (∃ N, ∀ f, N ≤ f → ∀ m, P m → evalRv ctx env f ce m = coreRes2 k (r m)) ∧
    ∀ m, P m → ∀ x m', r m = .ok (x, m') → P m'

theorem Ev2.congr {ce : Expr} {k : IntKind} {r r' : Mem → Except UB (Int × Mem)}
    (h : Ev2 P ctx env ce k r) (he : ∀ m, r m = r' m) : Ev2 P ctx env ce k r' := by
  obtain ⟨⟨N, hN⟩, hk⟩ := h
  exact ⟨⟨N, fun f hf m pm => by rw [hN f hf m pm, he m]⟩, fun m pm x m' hr => hk m pm x m' (by rw [he m]; exact hr)⟩

theorem Ev2.assign (hs : Sane dm) (hc : ctx.dm = dm) {k : IntKind} {c : Ident} {p : Pointer}
    (hP : ∀ m, P m → ∀ bs, m.loadBytes p (dm.sizeOf k) (dm.sizeOf k) = .ok bs →
      decodeIntVal dm k bs = .int k <$> Mem.decodeInt dm k bs)
    (hst : ∀ m m' z, P m → writeInt dm m k p z = .ok m' → P m')
    {rhs : Expr} {r : Mem → Except UB Int}
    (hl : (env.lookup c <|> ctx.globals.lookup c) = some p) (h : Ev P ctx env rhs k r) :
    Ev2 P ctx env (.assign (.int k) (.var c) rhs) k (fun m => do
      let y ← r m
      let m' ← writeInt dm m k p (dm.convert k y)
      let z ← readInt dm m' k p
      pure (z, m')) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨⟨N + 2, fun f hf m pm => ?_⟩, fun m pm x m' hx => by
    obtain ⟨y, -, hx⟩ := bind_ok.1 hx
    obtain ⟨m1, h1, hx⟩ := bind_ok.1 hx
    obtain ⟨z, -, hx⟩ := bind_ok.1 hx
    cases hx
    exact hst _ _ _ pm h1⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g', f = g' + 1 := ⟨f - 1, by omega⟩
  have e2 := hN (g + 1) (by omega) m pm
  rw [evalRv]
  simp only [bind, StateT.bind]
  rw [evalLv]
  have cc := convert_convert hs k
  cases hr : r m with
  | error u => ev_simp! [Interp.lookupVar, coreRes2]
  | ok y =>
    cases hw : writeInt dm m k p (dm.convert k y) with
    | error u =>
      unfold writeInt at hw
      ev_simp! [Interp.lookupVar, Interp.assignVal, Interp.storeVal, Interp.sizeAlignOf, sizeAlign,
        set, StateT.set, MonadStateOf.set, coreRes2, writeInt]
    | ok m' =>
      have hP := hP m' (hst _ _ _ pm hw)
      unfold writeInt at hw
      cases h1 : m'.loadBytes p (dm.sizeOf k) (dm.sizeOf k) with
      | error u =>
        ev_simp! [Interp.lookupVar, Interp.assignVal, Interp.storeVal, Interp.sizeAlignOf, sizeAlign,
          set, StateT.set, MonadStateOf.set, Interp.loadVal, coreRes2, writeInt, readInt]
      | ok bs =>
        have hP := hP bs h1
        cases h2 : Mem.decodeInt dm k bs <;>
        ev_simp! [Interp.lookupVar, Interp.assignVal, Interp.storeVal, Interp.sizeAlignOf, sizeAlign,
          set, StateT.set, MonadStateOf.set, Interp.loadVal, coreRes2, writeInt, readInt]

theorem Ev2.assignOp (hs : Sane dm) (hc : ctx.dm = dm) {lk ck kr : IntKind}
    {op : DataModel.ArithOp} {post : Bool} {c : Ident} {p : Pointer} {rhs : Expr}
    {r : Mem → Except UB Int}
    (hP : ∀ m, P m → ∀ bs, m.loadBytes p (dm.sizeOf lk) (dm.sizeOf lk) = .ok bs →
      decodeIntVal dm lk bs = .int lk <$> Mem.decodeInt dm lk bs)
    (hst : ∀ m m' z, P m → writeInt dm m lk p z = .ok m' → P m')
    (hl : (env.lookup c <|> ctx.globals.lookup c) = some p) (h : Ev P ctx env rhs kr r)
    (hk : op.isShift = false → kr = ck) :
    Ev2 P ctx env (.assignOp lk op ck post (.var c) rhs) lk (fun m => do
      let v ← r m
      let old ← readInt dm m lk p
      let res ← dm.arith op ck (dm.convert ck old) v
      let m' ← writeInt dm m lk p (dm.convert lk res)
      pure (if post then old else dm.convert lk res, m')) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨⟨N + 2, fun f hf m pm => ?_⟩, fun m pm x m' hx => by
    obtain ⟨y, -, hx⟩ := bind_ok.1 hx
    obtain ⟨old, -, hx⟩ := bind_ok.1 hx
    obtain ⟨res, -, hx⟩ := bind_ok.1 hx
    obtain ⟨m1, h1, hx⟩ := bind_ok.1 hx
    cases hx
    exact hst _ _ _ pm h1⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g', f = g' + 1 := ⟨f - 1, by omega⟩
  have e2 := hN (g + 1) (by omega) m pm
  rw [evalRv]
  simp only [bind, StateT.bind]
  rw [evalLv]
  have cc := convert_convert hs lk
  cases hr : r m with
  | error u =>
    ev_simp! [Interp.lookupVar, coreRes2]
  | ok v =>
  cases h1 : m.loadBytes p (dm.sizeOf lk) (dm.sizeOf lk) with
  | error u =>
    ev_simp! [Interp.lookupVar, Interp.loadInt, Interp.loadVal, Interp.sizeAlignOf, sizeAlign,
      coreRes2, readInt]
  | ok bs =>
  have hP := hP m pm bs h1
  cases h2 : Mem.decodeInt dm lk bs with
  | error u =>
    ev_simp! [Interp.lookupVar, Interp.loadInt, Interp.loadVal, Interp.sizeAlignOf, sizeAlign,
      coreRes2, readInt]
  | ok old =>
  cases ha : dm.arith op ck (dm.convert ck old) v with
  | error u =>
    cases hsh : op.isShift
    · have := hk hsh; subst this
      ev_simp! [Interp.lookupVar, Interp.loadInt, Interp.loadVal, Interp.sizeAlignOf, sizeAlign,
        coreRes2, readInt, Interp.asInt, Interp.asIntOf, Interp.assignOpVal]
    · ev_simp! [Interp.lookupVar, Interp.loadInt, Interp.loadVal, Interp.sizeAlignOf, sizeAlign,
        coreRes2, readInt, Interp.asInt, Interp.asIntOf, Interp.assignOpVal]
  | ok res =>
  cases hw : m.storeBytes p (Mem.encodeInt (dm.sizeOf lk) (dm.convert lk res)) (dm.sizeOf lk) <;>
  · cases hsh : op.isShift <;> cases post
    all_goals try (have := hk hsh; subst this)
    all_goals
      ev_simp! [Interp.lookupVar, Interp.loadInt, Interp.loadVal, Interp.sizeAlignOf, sizeAlign,
        coreRes2, readInt, Interp.asInt, Interp.asIntOf, Interp.assignOpVal, Interp.storeVal,
        writeInt, set, StateT.set, MonadStateOf.set]

theorem assignArith_eq (op : String) : assignArith op = compoundOf op := by
  unfold assignArith compoundOf; rfl

theorem requireModifiable_state {l : EV} {k : IntKind} {s s' : Elab.St} {u : Unit}
    (ht : l.t = .int k) (hl : l.lv = true) (htm : l.temp = false)
    (h : requireModifiable l s = .ok (u, s')) : s' = s := by
  unfold requireModifiable at h
  cases hc : l.const
  · simp only [hl, htm, hc, ht, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, isComplete,
      hasConstMember, get, getThe, MonadStateOf.get, StateT.get] at h
    simp [sizeAlign, hasQualMember, StateT.get, StateT.bind, Except.bind, StateT.pure, pure,
      Except.pure, bind] at h
    exact h.symm
  · simp [hl, htm, hc, err, throw, throwThe, MonadExceptOf.throw, StateT.lift, bind,
      StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure] at h

/-- As `requireModifiable_state`, for the left operand of `=`. -/
theorem requireModifiableE_state {e : Ast.Expr} {l : EV} {k : IntKind} {s s' : Elab.St} {u : Unit}
    (ht : l.t = .int k) (hl : l.lv = true) (htm : l.temp = false)
    (h : requireModifiableE e l s = .ok (u, s')) : s' = s := by
  unfold requireModifiableE at h
  split at h
  · cases h; rfl
  · exact requireModifiable_state ht hl htm h

theorem assignEV_plain {l : EV} {r : Expr} (hb : l.bits = none) (hv : l.volatile = false)
    {bway : LvWay} {pn : String} (s : Elab.St) : assignEV l r bway pn s = .ok ({ e := .assign l.t l.e r, t := l.t }, s) := by
  unfold assignEV
  simp [hb, hv, pure, StateT.pure, Except.pure]

theorem convertTo_int {v : EV} {k kr : IntKind} (ht : v.t = .int kr) (w : String) (s : Elab.St) :
    convertTo (.int k) v w s = .ok (Elab.toKind k v, s) := by
  unfold convertTo; rw [ht]; rfl

/-- As `convertTo_int`, for a value that says what its expression is. -/
theorem convertTo_intS {v : EV} {k kr : IntKind} (ht : v.t = .int kr) (x : Option Ast.Expr) (w : String)
    (s : Elab.St) : convertTo (.int k) { v with src := x } w s = .ok (Elab.toKind k v, s) :=
  convertTo_int (v := { v with src := x }) ht w s

theorem assignOpEV_int {step : LvWay} {bway : LvWay} {pn : String} {op : DataModel.ArithOp} {post : Bool} {l r v0 : EV} {s s1 : Elab.St}
    {lk rk : IntKind} (ht : l.t = .int lk) (hl : l.lv = true) (htm : l.temp = false)
    (hb : l.bits = none) (hv : l.volatile = false) (hr : r.t = .int rk)
    (h : assignOpEV op post l r step bway pn s = .ok (v0, s1)) :
    s1 = s ∧ v0 = if op.isShift then
        { e := .assignOp lk op (s.dm.promote lk) post l.e (Elab.toKind (s.dm.promote rk) r),
          t := .int lk }
      else
        { e := .assignOp lk op (s.dm.commonKind lk rk) post l.e
            (Elab.toKind (s.dm.commonKind lk rk) r), t := .int lk } := by
  unfold assignOpEV at h
  simp only [bind, StateT.bind, Except.bind] at h
  cases hR : requireModifiable l s with
  | error e => rw [hR] at h; cases h
  | ok us =>
    obtain ⟨u, s2⟩ := us
    have := requireModifiable_state ht hl htm hR
    subst this
    rw [hR] at h
    simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, ht, hr, isFloat,
      isInt, Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hb, hv,
      Option.isSome_none] at h
    cases hs : op.isShift <;>
      simp [hs, StateT.bind, Except.bind, kindOf_int hr, StateT.pure, pure, Except.pure, bind] at h <;>
      exact ⟨h.2.symm, h.1.symm⟩

theorem elab_ident_obj {n : Nat} {x : String} {k : IntKind} {p : Pointer} {s s1 : Elab.St}
    {l : EV} (ha : Agrees dm σ s ctx env) (hres : reserved x = false)
    (hσ : σ x = some (.obj k p)) (he : elabExpr n (.ident x) s = .ok (l, s1)) :
    ∃ c, l.e = .var c ∧ l.t = .int k ∧ l.lv = true ∧ l.volatile = false ∧ l.fn = false ∧
      l.bits = none ∧ l.temp = false ∧ s1.ids = s.ids ∧ s1.dm = s.dm ∧ s1.blocks = s.blocks ∧
      (env.lookup c <|> ctx.globals.lookup c) = some p := by
  cases n with
  | zero =>
    rw [elabExpr] at he
    simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Except.bind] at he
    split at he <;> cases he
  | succ n =>
    rw [elabExpr] at he
    split at he <;> try contradiction
    · rename_i hx; cases hx; simp [reserved] at hres
    rename_i hx
    cases hx
    simp only [lookupId] at he
    el_simp at he
    obtain ⟨c, q, st, hf, hq, hv, hl⟩ := ha.obj x k p hσ
    rw [hf] at he
    refine ⟨c, ?_⟩
    cases st
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.pure, pure, Except.pure] at he
      cases he
      exact ⟨rfl, hq, rfl, hv, rfl, rfl, rfl, rfl, rfl, rfl, hl⟩
    · simp only [↓reduceIte, noteRef, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, StateT.pure, pure, Except.pure, bind, Except.bind] at he
      cases he
      exact ⟨rfl, hq, rfl, hv, rfl, rfl, rfl, rfl, rfl, rfl, hl⟩

theorem target_spec {l : Ast.Expr} {k : IntKind} {p : Pointer} (h : target σ l = some (k, p)) :
    ∃ x, l = .ident x ∧ reserved x = false ∧ σ x = some (.obj k p) := by
  unfold target at h
  split at h
  · rename_i x
    split at h
    · cases h
    · rename_i hres
      split at h
      · rename_i k' p' hx
        cases h
        exact ⟨x, rfl, by simpa using hres, hx⟩
      · cases h
  · cases h

theorem elabExpr_zero {e : Ast.Expr} {s s1 : Elab.St} {v : EV} :
    elabExpr 0 e s ≠ .ok (v, s1) := by
  intro he
  rw [elabExpr] at he
  simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, Except.bind] at he
  split at he <;> cases he

/-- The elaborator on the second fragment: the core expression it gives
for an assignment to an object of integer type, or an increment or
decrement of one, has the type of the object, and evaluates, in the
interpreter of the core semantics, in any memory whose objects of character
type in scope hold numbers (`Plain`), to the value and the memory `exec`
gives, in which they still do, or stops with the same undefined behaviour;
the scopes are unchanged. -/
theorem elab_assign (hs : Sane dm) (hc : ctx.dm = dm) (e : Ast.Expr) (n : Nat) {s : Elab.St}
    {k : IntKind} {v0 v : EV} {s1 s' : Elab.St}
    (ha : Agrees dm σ s ctx env) (ht : tyA dm σ e = some k)
    (he : elabExpr n e s = .ok (v0, s1)) (hr : rval v0 s1 = .ok (v, s')) :
    v.t = .int k ∧ v.lv = false ∧ s'.ids = s.ids ∧ s'.dm = s.dm ∧ s'.blocks = s.blocks ∧
      Ev2 (Plain dm σ) ctx env v.e k (fun m => exec dm σ m e) := by
  cases n with
  | zero => exact absurd he elabExpr_zero
  | succ n =>
  cases e with
  | assign op l r =>
    simp only [tyA] at ht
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
          obtain ⟨tr, -, -, ir, dr, br, evr⟩ := elab_int hs hc r n (ha.of_eq il dl) htr h3 h4
          simp only [lt, convertTo_intS tr, assignEV_plain lbits lvol, le] at he
          cases he
          rw [rval_plain rfl rfl] at hr
          cases hr
          refine ⟨rfl, rfl, ir.trans il, dr.trans dl, br.trans bl, ?_⟩
          have rR : ∀ m y, val dm σ m r = .ok y → dm.inRange kr y :=
            fun m y hy => val_inRange hs m r htr hy
          refine (Ev2.assign hs hc (fun _ hm _ hb => hm.decode hσ hb) (fun _ _ _ hm hw => hm.store hw) hl (Ev.toKindE hs hc tr evr rR)).congr fun m => ?_
          cases hv : val dm σ m r <;>
            simp [exec, target, hres, hσ, hv, Except.map, bind, Except.bind, pure, Except.pure,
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
          obtain ⟨tr, -, -, ir, dr, br, evr⟩ := elab_int hs hc r n (ha.of_eq il dl) htr h3 h4
          simp only [assignArith_eq, haop] at he
          obtain ⟨rfl, rfl⟩ := assignOpEV_int (r := { r1 with src := some r }) lt llv ltmp lbits lvol tr he
          rw [show ∀ k, Elab.toKind k { r1 with src := some r } = Elab.toKind k r1 from fun _ => rfl,
            show ∀ k, Elab.toKind k { r1 with src := some r } = Elab.toKind k r1 from fun _ => rfl] at hr
          have hd := dr.trans (dl.trans ha.dm)
          have rR : ∀ m y, val dm σ m r = .ok y → dm.inRange kr y :=
            fun m y hy => val_inRange hs m r htr hy
          have hop' : (op = "=") = False := propext ⟨hne, False.elim⟩
          cases hsh : aop.isShift
          · simp only [hsh, Bool.false_eq_true, ↓reduceIte, hd, le] at hr
            rw [rval_plain rfl rfl] at hr
            cases hr
            refine ⟨rfl, rfl, ir.trans il, dr.trans dl, br.trans bl, ?_⟩
            refine (Ev2.assignOp hs hc (fun _ hm _ hb => hm.decode hσ hb) (fun _ _ _ hm hw => hm.store hw) hl (Ev.toKindE hs hc tr evr rR) (fun _ => rfl)).congr
              fun m => ?_
            cases h1 : readInt dm m k p <;> cases hv : val dm σ m r <;>
              simp [exec, target, hres, hσ, hv, h1, hop', haop, htr, update, hsh, Except.map, bind,
                Except.bind, pure, Except.pure]
          · simp only [hsh, ↓reduceIte, hd, le] at hr
            rw [rval_plain rfl rfl] at hr
            cases hr
            refine ⟨rfl, rfl, ir.trans il, dr.trans dl, br.trans bl, ?_⟩
            refine (Ev2.assignOp hs hc (fun _ hm _ hb => hm.decode hσ hb) (fun _ _ _ hm hw => hm.store hw) hl (Ev.toKindE hs hc tr evr rR)
              (fun h => by rw [hsh] at h; cases h)).congr fun m => ?_
            cases h1 : readInt dm m k p <;> cases hv : val dm σ m r <;>
              simp [exec, target, hres, hσ, hv, h1, hop', haop, htr, update, hsh, Except.map, bind,
                Except.bind, pure, Except.pure]
      · cases ht
    · cases ht
  | «prefix» dec l =>
    simp only [tyA] at ht
    split at ht
    · rename_i k' p htg
      cases ht
      obtain ⟨x, rfl, hres, hσ⟩ := target_spec htg
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨l0, sl⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨c, le, lt, llv, lvol, lfn, lbits, ltmp, il, dl, bl, hl⟩ := elab_ident_obj ha hres hσ h1
      have h1i : dm.inRange .int 1 := by simpa [bit] using inRange_bit hs true
      have evc : Ev (Plain dm σ) ctx env (Expr.intConst .int 1) .int (fun _ => .ok 1) := Ev.const hc h1i
      have evk := fun K => Ev.toKindE (v := { e := .intConst .int 1, t := tInt }) (k := K) hs hc
        rfl evc (fun _ y hy => by cases hy; exact h1i)
      cases dec <;>
      · obtain ⟨rfl, rfl⟩ := assignOpEV_int (rk := .int) lt llv ltmp lbits lvol rfl he
        have hd := dl.trans ha.dm
        simp only [DataModel.ArithOp.isShift, Bool.false_eq_true, ↓reduceIte, hd, le] at hr
        rw [rval_plain rfl rfl] at hr
        cases hr
        refine ⟨rfl, rfl, il, dl, bl, ?_⟩
        refine (Ev2.assignOp hs hc (fun _ hm _ hb => hm.decode hσ hb) (fun _ _ _ hm hw => hm.store hw) hl (evk _) (fun _ => rfl)).congr fun m => ?_
        cases h1 : readInt dm m k p <;>
          simp [exec, target, hres, hσ, h1, update, DataModel.ArithOp.isShift, Except.map, bind,
            Except.bind, pure, Except.pure]
    · cases ht
  | «postfix» dec l =>
    simp only [tyA] at ht
    split at ht
    · rename_i k' p htg
      cases ht
      obtain ⟨x, rfl, hres, hσ⟩ := target_spec htg
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨l0, sl⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨c, le, lt, llv, lvol, lfn, lbits, ltmp, il, dl, bl, hl⟩ := elab_ident_obj ha hres hσ h1
      have h1i : dm.inRange .int 1 := by simpa [bit] using inRange_bit hs true
      have evc : Ev (Plain dm σ) ctx env (Expr.intConst .int 1) .int (fun _ => .ok 1) := Ev.const hc h1i
      have evk := fun K => Ev.toKindE (v := { e := .intConst .int 1, t := tInt }) (k := K) hs hc
        rfl evc (fun _ y hy => by cases hy; exact h1i)
      cases dec <;>
      · obtain ⟨rfl, rfl⟩ := assignOpEV_int (rk := .int) lt llv ltmp lbits lvol rfl he
        have hd := dl.trans ha.dm
        simp only [DataModel.ArithOp.isShift, Bool.false_eq_true, ↓reduceIte, hd, le] at hr
        rw [rval_plain rfl rfl] at hr
        cases hr
        refine ⟨rfl, rfl, il, dl, bl, ?_⟩
        refine (Ev2.assignOp hs hc (fun _ hm _ hb => hm.decode hσ hb) (fun _ _ _ hm hw => hm.store hw) hl (evk _) (fun _ => rfl)).congr fun m => ?_
        cases h1 : readInt dm m k p <;>
          simp [exec, target, hres, hσ, h1, update, DataModel.ArithOp.isShift, Except.map, bind,
            Except.bind, pure, Except.pure]
    · cases ht
  | _ => simp [tyA] at ht

end safecc.Front.Sem
