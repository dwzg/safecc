-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabPEffBase

/-!
# An expression without side effects gives a core expression without

What the elaborator gives for an expression that its form shows to have no
side effect (`pureE`) is a core expression that may be evaluated again
(`Elab.effectFree`). So the elaborator evaluates the lvalue of a compound
assignment of a floating type twice, and needs no object to keep its
address in (`Elab.fpAssignOp`, §6.5.16.2p3).
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}

/-- An expression of the form `quietE` that is no lvalue has no structure
or union type: those are of objects (§6.5.2.3p3). -/
theorem quietE_noAgg : ∀ (e : Ast.Expr), quietE e = true → ∀ k tag, qty dm σ e ≠ some (.rv (.composite k tag))
  | .paren e, h, k, tag, hq => quietE_noAgg e h k tag (by simpa [qty] using hq)
  | .ident x, _, k, tag, hq => by
    simp only [qty] at hq
    repeat' split at hq
    all_goals cases hq
  | .const (.int ..), _, k, tag, hq | .const (.char ..), _, k, tag, hq => by
    simp only [qty] at hq
    split at hq <;> cases hq
  | .member e arrow f, h, k, tag, hq => by
    simp only [qty] at hq
    split at hq
    · rename_i c hc
      split at hq
      · repeat' split at hq
        all_goals cases hq
      · split at hq
        · cases hq
        · obtain ⟨k', tag', h1⟩ := rvCl_agg dm σ hq
          cases h1
          exact quietE_noAgg e h k' tag' hc
    · cases hq
  | .unary op e, h, k, tag, hq => by
    simp only [quietE, Bool.and_eq_true] at h
    simp only [qty] at hq
    repeat' split at hq
    all_goals first | (cases hq; done) | (cases hq; rename_i heq; exact quietE_noAgg e h.2 k tag heq)
  | .index a i, _, k, tag, hq => by
    simp only [qty] at hq
    repeat' split at hq
    all_goals cases hq
  | .binary op a b, _, k, tag, hq => by
    simp only [qty, fbinCl] at hq
    repeat' split at hq
    all_goals cases hq
  | .string _, h, _, _, _ | .sizeofE _, h, _, _, _ | .sizeofT _, h, _, _, _ | .alignofT _, h, _, _, _
  | .call .., h, _, _, _ | .postfix .., h, _, _, _ | .prefix .., h, _, _, _ | .assign .., h, _, _, _
  | .cond .., h, _, _, _ | .comma .., h, _, _, _ | .trailing .., h, _, _, _ | .compound .., h, _, _, _ | .generic .., h, _, _, _
  | .const (.kw _), h, _, _, _ | .const (.ident _), h, _, _, _
  | .const (.float _), h, _, _, _ | .const (.str ..), h, _, _, _ | .const (.punct _), h, _, _, _ => by
    simp [quietE] at h
  | .cast tn e, _, k, tag, hq => by
    simp only [qty, castCl] at hq
    repeat' split at hq
    all_goals cases hq

/-- `volIn` says nothing of a volatile bit-field. -/
theorem volIn_member {e : Ast.Expr} {arrow b : Bool} {f : String} (h : volIn dm σ (.member e arrow f) = some b) :
    bfMemV dm σ e arrow f = none ∧ volBase arrow (volIn dm σ e) (qty dm σ e) = some b := by
  cases hv : bfMemV dm σ e arrow f with
  | none => rw [volIn_memV hv] at h; exact ⟨rfl, h⟩
  | some x =>
    exfalso
    unfold bfMemV at hv
    simp only [volIn] at h
    split at hv
    · rename_i k tag q hb
      simp [hb, hv] at h
    · cases hv

/-- An expression of the form `pureE` is one of the form `quietE`. -/
theorem pureE_quietE : ∀ {e : Ast.Expr}, pureE e = true → quietE e = true
  | .ident _, _ | .const (.int ..), _ | .const (.char ..), _ => rfl
  | .paren e, h | .member e _ _, h => pureE_quietE (e := e) h
  | .cast _ e, h => by simpa [quietE] using pureE_quietE (e := e) (by simpa [pureE] using h)
  | .unary op e, h => by
    simp only [pureE, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    simp only [quietE, pureE_quietE h.2, Bool.and_true]
    simpa using h.1
  | .index a i, h => by
    simp only [pureE, Bool.and_eq_true] at h
    simp [quietE, pureE_quietE h.1, pureE_quietE h.2]
  | .binary op a b, h => by
    simp only [pureE, Bool.and_eq_true] at h
    simp [quietE, h.1.1, pureE_quietE h.1.2, pureE_quietE h.2]
  | .string _, h | .cond .., h | .assign .., h | .comma .., h | .call .., h
  | .postfix .., h | .prefix .., h | .sizeofE _, h | .sizeofT _, h
  | .alignofT _, h | .generic .., h | .trailing .., h | .compound .., h | .const (.kw _), h | .const (.ident _), h
  | .const (.float _), h | .const (.str ..), h | .const (.punct _), h => by simp [pureE] at h

/-- Reading a bit-field through an lvalue without side effects has none. -/
theorem bitRV_free {lv : Expr} (h : effectFree lv = true) (b : BitF) : effectFree (bitRV dm lv b).e = true := by
  have hpart : ∀ (wk : IntKind) (i j : Nat), effectFree (if i == 0 then
      .cast (.int .uchar) (.int wk) (.load (.int .uchar) (elemLv dm (.int .uchar) lv j)) else
      .binop .shl wk (.cast (.int .uchar) (.int wk) (.load (.int .uchar) (elemLv dm (.int .uchar) lv j)))
        (.intConst .int (8 * i))) = true := by
    intro wk i j
    split <;> simp [effectFree, elemLv, h]
  have hfold : ∀ (wk : IntKind) (f : Nat → Expr), (∀ i, effectFree (f i) = true) → ∀ (l : List Nat) (a : Expr),
      effectFree a = true → effectFree (l.foldl (fun acc j => .binop .bor wk acc (f j)) a) = true := by
    intro wk f hf l
    induction l with
    | nil => exact fun _ h => h
    | cons x l ih => exact fun a ha => ih _ (by simp [effectFree, ha, hf])
  have hbytes : ∀ is, effectFree (bitBytes dm (fun i => elemLv dm (.int .uchar) lv i) b.bit b.width false is) =
      true := by
    intro is
    unfold bitBytes
    cases is with
    | nil => rfl
    | cons i rest => exact hfold _ _ (fun i => hpart _ _ _) _ _ (hpart _ _ _)
  have hload : effectFree (bitLoad dm (fun i => elemLv dm (.int .uchar) lv i) b.bit b.width false) = true := by
    unfold bitLoad bitField
    dsimp only
    split <;> split <;> simp [effectFree, hbytes]
  have hto : ∀ (a b : IntKind) (x : Expr), effectFree x = true →
      effectFree (if a == b then x else .cast (.int a) (.int b) x) = true := by
    intro a b x hx
    split <;> simpa [effectFree] using hx
  unfold bitRV bitValue
  dsimp only
  split
  · exact hto _ _ _ hload
  · split
    · exact hto _ _ _ (by simpa [effectFree] using hload)
    · exact hto _ _ _ (by simpa [effectFree] using hload)

theorem toKind_vol (v : EV) (k : IntKind) : effectFree (toKind k v) = effectFree v.e := by
  unfold toKind; split <;> simp [effectFree]

/-- What the elaborator gives for an expression of the classification `c`
whose evaluation has a volatile access if `b` (`volIn`): a core expression
without effects (`Elab.effectFree`) unless `b`, and so its value (`rval`),
unless the conversion has an access too (`vty`). -/
def VolRes (v : EV) (s : Elab.St) (b : Bool) (c : Cl) : Prop :=
  effectFree v.e = !b ∧ ∀ v1 s1, rval v s = .ok (v1, s1) →
    effectFree v1.e = !(b || (vty (some c)).isSome)

/-- The value of an lvalue of the fragment. -/
theorem rval_vol {v v1 : EV} {s s1 : Elab.St} {t : CType} {q : Qual} (ht : v.t = t) (hv : v.volatile = q.volatile)
    (hw : volTy t q = true) (hb : v.bits = none) (hl : v.lv = true) (hf : v.fn = false)
    (hr : rval v s = .ok (v1, s1)) :
    effectFree v1.e = (effectFree v.e && !(vty (some (.lv t q))).isSome) := by
  by_cases hld : ldVol t q.volatile = true
  · obtain ⟨rfl, hq⟩ := ldVol_some hld
    have h1 : (vty (some (.lv (.float .longDouble) q))).isSome = true := by
      obtain ⟨a, b⟩ := q; cases hq; rfl
    unfold rval at hr
    simp only [hf, hl, hb, ht, hv, hq, Elab.Fp.repr, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hr
    obtain ⟨_, _, h0, hr⟩ := st_bind_ok.1 hr
    cases h0
    rw [h1, Bool.not_true, Bool.and_false]
    split at hr
    · cases hr; rfl
    · obtain ⟨⟨pre, lv⟩, _, -, hr⟩ := st_bind_ok.1 hr
      cases hr
      cases pre <;> rfl
  unfold rval at hr
  simp only [hf, hl, hb, ht, Bool.false_eq_true, ↓reduceIte, Bool.not_true, bind, StateT.bind, pure, StateT.pure,
    Except.pure, Except.bind] at hr
  cases t with
  | array => cases hr; simp [effectFree]
  | int k =>
    obtain ⟨qc, qv⟩ := q
    cases hr
    cases qv with
    | true => simp [hv, effectFree]
    | false => simp [hv, effectFree]
  | pointer =>
    obtain ⟨qc, qv⟩ := q
    cases qv with
    | true => simp only [hv, ↓reduceIte] at hr; cases hr; simp [effectFree]
    | false => simp only [hv, Bool.false_eq_true, ↓reduceIte] at hr; cases hr; simp [effectFree]
  | composite =>
    obtain ⟨b, s2, -, hr⟩ := st_bind_ok.1 hr
    split at hr
    · exact absurd hr err_bind_ok
    · cases hr; simp [effectFree]
  | float k =>
    obtain ⟨qc, qv⟩ := q
    cases k <;> cases qv <;> first | (exact absurd rfl hld) |
      (simp only [hv, Elab.Fp.repr, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hr; cases hr; simp [effectFree])
  | _ => exact absurd hr err_ok

theorem VolRes.of {v : EV} {s : Elab.St} {b : Bool} {t : CType} {q : Qual} (h : effectFree v.e = !b)
    (ht : v.t = t) (hv : v.volatile = q.volatile) (hw : volTy t q = true) (hb : v.bits = none)
    (hl : v.lv = true) (hf : v.fn = false) : VolRes v s b (.lv t q) :=
  ⟨h, fun _ _ hr => by rw [rval_vol ht hv hw hb hl hf hr, h]; cases b <;> simp⟩

theorem VolRes.fn {v : EV} {s : Elab.St} {b : Bool} {t : CType} (h : effectFree v.e = !b) (hf : v.fn = true) :
    VolRes v s b (.rv t) :=
  ⟨h, fun v1 s1 hr => by rw [rval_fn hf] at hr; cases hr; simpa using h⟩

theorem VolRes.value {v : EV} {s : Elab.St} {b : Bool} {t : CType} (h : effectFree v.e = !b)
    (hf : v.fn = false) (hl : v.lv = false) :
    VolRes v s b (.rv t) := ⟨h, fun v1 s1 hr => by
  unfold rval at hr
  simp only [hf, hl, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hr
  cases hr; simpa using h⟩

/-- `*p` for a pointer value. -/
theorem derefEV_vol {p v : EV} {q : Quals} {t : CType} {b : Bool} {s s' : Elab.St} (hp : p.t = .pointer q t)
    (h : effectFree p.e = !b) (hg : s.guard = false) (hw : isFunc t = false → volTy t (.of q) = true)
    (he : derefEV p s = .ok (v, s')) :
    VolRes v s' b (if isFunc t then .rv (.pointer {} t) else .lv t (.of q)) := by
  unfold derefEV at he
  simp only [hp] at he
  cases hf : isFunc t
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at he ⊢
    cases hv : t == .void
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, get, getThe, MonadStateOf.get,
        StateT.get, pure, StateT.pure, Except.pure, Except.bind, hg, Bool.false_and] at he
      cases he
      exact .of (by simpa only [effectFree] using h) rfl rfl (hw hf) rfl rfl rfl
    · simp only [hv, ↓reduceIte] at he
      exact absurd he err_bind_ok
  · simp only [hf, ↓reduceIte] at he ⊢
    cases he
    exact .fn h rfl

theorem MChain.free {E : TypeEnv} {e0 e : Expr} {o : Nat} (h : MChain E e0 e o) :
    effectFree e = effectFree e0 := by
  induction h with
  | one => rfl
  | step _ _ ih => exact ih

/-- The structure of a bit-field of an object that the program names has no volatile access. -/
theorem volIn_bfStr {e : Ast.Expr} {f : String} {ce : Cl} {r : CType × Qual} (h : bfBase (.member e false f) = true)
    (hq : qty dm σ e = some ce) (hb : ce.base false = some r) :
    volBase false (volIn dm σ e) (some ce) = some false := by
  cases ce with
  | rv _ => simp [Cl.base] at hb
  | lv t q => exact volIn_bfBase (e := e) (by simpa [bfBase] using h) hq

/-- What `volConv` says of an operand. -/
theorem volConv_some {b : Option Bool} {c : Option Cl} {r : Bool} (h : volConv b c = some r) :
    ∃ b0 c0, b = some b0 ∧ c = some c0 ∧ r = (b0 || (vty (some c0)).isSome) ∧
      ((∃ k, c0.vt = .int k) ∨ ∃ q t, c0.vt = .pointer q t) := by
  unfold volConv at h
  split at h
  · rename_i b0 c0
    split at h
    · rename_i hv; cases h; exact ⟨b0, c0, rfl, rfl, rfl, .inl ⟨_, hv⟩⟩
    · rename_i hv; cases h; exact ⟨b0, c0, rfl, rfl, rfl, .inr ⟨_, _, hv⟩⟩
    · cases h
  · cases h

/-- What `volBase` says of the operand `e` of `e.f` and `e->f`, and of `*e`, for what the
elaborator gives for it (`elab_vol`). -/
theorem volBase_res {e : Ast.Expr} {v : EV} {s : Elab.St} {c : Cl} {arrow r : Bool}
    (h : ∀ {b}, volIn dm σ e = some b → VolRes v s b c) (hq : qty dm σ e = some c)
    (hb : volBase arrow (volIn dm σ e) (some c) = some r) :
    (arrow = false → effectFree v.e = !r) ∧
      ∀ v1 s1, rval v s = .ok (v1, s1) → arrow = true → effectFree v1.e = !r := by
  cases arrow with
  | false => exact ⟨fun _ => (h hb).1, fun _ _ _ h => by cases h⟩
  | true =>
    obtain ⟨b0, c0, h1, h2, rfl, -⟩ := volConv_some hb
    cases h2
    exact ⟨nofun, fun v1 s1 hr _ => (h h1).2 v1 s1 hr⟩

theorem volBase_free {e : Ast.Expr} {v : EV} {s : Elab.St} {c : Cl} {r : Bool}
    (h : ∀ {b}, volIn dm σ e = some b → VolRes v s b c) (hq : qty dm σ e = some c)
    (hb : volConv (volIn dm σ e) (qty dm σ e) = some r) (v1 : EV) (s1 : Elab.St)
    (hr : rval v s = .ok (v1, s1)) : effectFree v1.e = !r := by
  rw [hq] at hb
  exact (volBase_res (arrow := true) h hq hb).2 v1 s1 hr rfl

theorem volOr_some {a b : Option Bool} {r : Bool} (h : volOr a b = some r) :
    ∃ x y, a = some x ∧ b = some y ∧ r = (x || y) := by
  unfold volOr at h
  split at h
  · cases h; exact ⟨_, _, rfl, rfl, rfl⟩
  · cases h

/-- An integer constant expression has no effect (§6.6p6). -/
theorem iceExpr_free : ∀ e : Expr, iceExpr e = true → effectFree e = true
  | .intConst .., _ => rfl
  | .unop _ _ e, h | .lnot e, h => iceExpr_free e h
  | .cast (.int _) (.int _) e, h => iceExpr_free e h
  | .binop _ _ a b, h | .cmp _ _ a b, h | .logAnd a b, h | .logOr a b, h => by
    simp only [iceExpr, Bool.and_eq_true] at h
    simp only [effectFree, iceExpr_free a h.1, iceExpr_free b h.2, Bool.and_self]
  | .cond c a b, h => by
    simp only [iceExpr, Bool.and_eq_true] at h
    simp only [effectFree, iceExpr_free c h.1.1, iceExpr_free a h.1.2, iceExpr_free b h.2, Bool.and_self]

theorem ptrCl_some {c : Cl} (h : ptrCl (some c) = true) : ∃ q t, c.vt = .pointer q t := by
  unfold ptrCl at h
  split at h
  · rename_i q t hv; exact ⟨q, t, by simpa using hv⟩
  · cases h

theorem intCl_some {c : Cl} (h : intCl (some c) = true) : ∃ k, c.vt = .int k := by
  unfold intCl at h
  split at h
  · rename_i k hv; exact ⟨k, by simpa using hv⟩
  · cases h

/-- What the elaborator finds for the object that keeps an address. -/
theorem placeAt_ids {σ : PEnv} {pn : String} {pp : Pointer} (h : placeAt σ pn = some pp) :
    σ.ids pn = some (.obj (.pointer {} .void) {} pp) := by
  unfold placeAt at h
  split at h
  · rename_i heq; cases h; exact heq
  · cases h

/-- The object that keeps the address of a bit-field (`Elab.bitPlace`), where
it is in scope. -/
theorem bitPlace_place {s : Elab.St} (ha : PAgrees dm σ s ctx env) {pn : String} (h : (placeAt σ pn).isSome = true) {l : EV}
    (hv : l.volatile = false) :
    ∃ c pp, placeAt σ pn = some pp ∧ (∀ way, way = .after ∨ way = .before → bitPlace l way pn s = .ok (some c, s)) ∧
      (env.lookup c <|> ctx.globals.lookup c) = some pp := by
  obtain ⟨pp, hpp⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨c, qt, st, hfind, -, -, -, hc⟩ := ha.obj _ _ _ _ (placeAt_ids hpp)
  exact ⟨c, pp, hpp, fun way hw => bitPlace_eq hv (.inr ⟨hw, c, qt, st, rfl, hfind⟩), hc⟩

theorem fltOf_some {c : Option Cl} {k : FloatKind} (h : fltOf c = some k) : ∃ cr, c = some cr ∧ cr.vt = .float k := by
  unfold fltOf at h
  cases c with
  | none => cases h
  | some cr =>
    refine ⟨cr, rfl, ?_⟩
    simp only [Option.map_some] at h
    split at h
    · rename_i hv; cases h; simpa using hv
    · cases h

/-- The conversion of a floating value that is no constant to an integer type is
a call (`Elab.arithConv`). -/
theorem arithConv_call {k : IntKind} {fk : FloatKind} {v : EV} {s s' : Elab.St} {e : Expr} (ht : v.t = .float fk)
    (hcv : v.src.bind (fcVal s.dm) = none) (h : Elab.arithConv (.int k) v s = .ok (e, s')) : effectFree e = false := by
  unfold Elab.arithConv arithConvC at h
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
    Except.bind, ht, hcv, Option.bind_none, show (CType.int k == .float fk) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, fpInfo_frag (k := fk) rfl] at h
  repeat' split at h
  all_goals (cases h; simp [effectFree, toKind_vol, fpEmit])

/-- **The elaborator gives a core expression without effects for an
expression whose form shows none** (`quietE`) **exactly where it has no
access to a volatile object** (`volIn`, §5.1.2.3p2): so the elaborator and
the semantics agree on where the value of an operand is kept
(`Elab.volatileOnce`, `vstash`). -/
theorem elab_vol (hs : PSane dm) (hc : ctx.dm = dm) {N : Nat} (ih : ElabBelow dm σ ctx env N) :
    ∀ (e : Ast.Expr) (n : Nat), n < N → quietE e = true → ∀ {s : Elab.St} {c : Cl} {b : Bool} {v : EV}
      {s' : Elab.St}, PAgrees dm σ s ctx env → qty dm σ e = some c → volIn dm σ e = some b →
      elabExpr n e s = .ok (v, s') → VolRes v s' b c
  | e, 0, _, _, s, c, b, v, s', ha, ht, _, he => by
    rw [elabExpr] at he
    exact absurd he err_ok
  | .const (.int x k), n + 1, _, _, s, c, b, v, s', ha, ht, hb, he
  | .const (.char x k), n + 1, _, _, s, c, b, v, s', ha, ht, hb, he => by
    rw [elabExpr] at he
    el_simp at he
    cases he
    simp only [volIn, Option.some.injEq] at hb
    subst hb
    simp only [qty, Option.ite_none_right_eq_some, Option.some.injEq] at ht
    obtain ⟨-, rfl⟩ := ht
    exact .value rfl rfl rfl
  | .ident x, n + 1, hn, _, s, c, b, v, s', ha, ht, hb, he => by
    simp only [volIn, Option.some.injEq] at hb
    subst hb
    have hR := ih (.ident x) (n + 1) hn ha ht he
    have hwf := qty_wf _ ht
    rcases hres : reserved x with _ | _
    rotate_left
    · obtain ⟨rfl, q, p, hi⟩ := qty_reserved dm σ hres ht
      obtain ⟨-, core, -, rfl⟩ := elabExpr_vaStart ha hres hi he
      exact .value rfl rfl rfl
    have hsh : effectFree v.e = true := by
      simp only [qty, hres, Bool.false_eq_true, ↓reduceIte] at ht
      rw [elabExpr] at he
      split at he <;> try contradiction
      · rename_i hx; cases hx; simp [reserved] at hres
      rename_i hx
      cases hx
      simp only [lookupId] at he
      el_simp at he
      cases hσ : σ.ids x with
      | none => simp [hσ] at ht
      | some d =>
        cases d with
        | obj t q p =>
          obtain ⟨core, qt, st, hf, -⟩ := ha.obj x t q p hσ
          rw [hf] at he
          cases st
          · simp only [Bool.false_eq_true, ↓reduceIte, StateT.pure, pure, Except.pure] at he
            cases he; rfl
          · simp only [↓reduceIte, noteRef, StateT.bind, modify, modifyGet,
              MonadStateOf.modifyGet, StateT.modifyGet, StateT.pure, pure, Except.pure, bind,
              Except.bind] at he
            cases he; rfl
        | enumC w =>
          rw [ha.enum x w hσ] at he
          simp only [StateT.pure, pure, Except.pure] at he
          cases he; rfl
        | fn g r ps v =>
          obtain ⟨p, hx, -, -, -⟩ := ha.fn x g r ps v hσ
          rw [hx] at he
          simp only [noteRef, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
            StateT.modifyGet, StateT.pure, pure, Except.pure, bind, Except.bind] at he
          cases he; rfl
        | tdef => simp [hσ] at ht
    rcases hR with hR | ⟨hb, -⟩ | ⟨-, t, rfl, -, hf, -⟩
    · cases c with
      | lv t q => exact .of hsh hR.2.2.2.2.1 hR.2.2.2.2.2.2.1 hwf.2 hR.2.2.1 hR.2.2.2.1 hR.2.1
      | rv t => exact .value hsh hR.2.1 hR.2.2.1
    · cases hb
    · exact .fn hsh hf
  | .paren e, n + 1, hn, hp, s, c, b, v, s', ha, ht, hb, he => by
    rw [elabExpr] at he
    el_simp at he
    exact elab_vol hs hc ih e n (by omega) hp ha (by simpa [qty] using ht) (by simpa [volIn] using hb) he
  | .member e arrow f, n + 1, hn, hp, s, c, b, v, s', ha, ht, hvb, he => by
    have hR := ih (.member e arrow f) (n + 1) hn ha ht he
    have hwf := qty_wf _ ht
    simp only [quietE] at hp
    obtain ⟨hbv, hvb⟩ := volIn_member hvb
    have ht0 := ht
    simp only [qty] at ht
    split at ht
    rotate_left
    · cases ht
    rename_i ce hpe
    split at ht
    · rename_i k tag q hb
      replace hbv : bfOfV dm σ k tag f q = none := by simpa [bfMemV, hpe, hb] using hbv
      split at ht
      · -- a member that is no bit-field
        rename_i o t c' hm
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
        obtain ⟨hot, rfl⟩ := ht
        rcases hR with hR | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
        rotate_left
        · cases h
        · cases h
        refine .of ?_ hR.2.2.2.2.1 hR.2.2.2.2.2.2.1 hwf.2 hR.2.2.1 hR.2.2.2.1 hR.2.1
        cases arrow with
        | false =>
          cases ce with
          | rv _ => simp [Cl.base] at hb
          | lv t0 q0 =>
            simp only [Cl.base, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, rfl⟩ := hb
            rw [elabExpr] at he
            el_simp at he
            obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
            obtain ⟨k1, f1, b1, l1, t1, q1, vol1, ev1, -⟩ := (ih e n (by omega) ha hpe h1).lv
            simp only [volBase, Bool.false_eq_true, ↓reduceIte] at hvb
            have hf0 := (elab_vol hs hc ih e n (by omega) hp ha hpe hvb h1).1
            dsimp only at he
            simp only [l1, t1] at he
            obtain ⟨ce1, hch, hx⟩ := selectMarked_agree (ha.keep k1) t1 hm he
            cases hx
            rw [hch.free]; exact hf0
        | true =>
          simp only [Cl.base, ↓reduceIte] at hb
          split at hb
          · rename_i q' t' hvt
            simp only [Option.some.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, rfl⟩ := hb
            have hw := (qty_wf e hpe).vt
            rw [hvt] at hw
            replace hw := objTy_ptr_comp hw
            rw [elabExpr] at he
            el_simp at he
            obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
            simp only [↓reduceIte] at h1
            obtain ⟨⟨va, sa⟩, h2, h1⟩ := bind_ok.1 h1
            obtain ⟨⟨vb, sb⟩, h3, h1⟩ := bind_ok.1 h1
            obtain ⟨kb, lb, fb, tb, evb⟩ := (ih e n (by omega) ha hpe h2).rval hs hc ha hpe h3
            have hf0 := volBase_free (elab_vol hs hc ih e n (by omega) hp ha hpe · h2) hpe hvb _ _ h3
            have hab := ha.keep kb
            rw [hvt] at tb
            dsimp only at h1
            rw [derefEV_eq tb (σ := σ) (by simpa using hw) sb hab.guard] at h1
            cases h1
            dsimp only at he
            obtain ⟨ce1, hch, hx⟩ := selectMarked_agree hab rfl hm he
            cases hx
            rw [hch.free]; simpa [effectFree] using hf0
          · cases hb
      · -- a bit-field
        rw [hbv] at ht
        dsimp only at ht
        split at ht
        rotate_left
        · -- a flexible array member (§6.7.2.1p18)
          split at ht
          rotate_left
          · cases ht
          rename_i o t c' hfm
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
          obtain ⟨-, rfl⟩ := ht
          rcases hR with hR | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
          rotate_left
          · cases h
          · cases h
          refine .of ?_ hR.2.2.2.2.1 hR.2.2.2.2.2.2.1 hwf.2 hR.2.2.1 hR.2.2.2.1 hR.2.1
          cases arrow with
          | false =>
            cases ce with
            | rv _ => simp [Cl.base] at hb
            | lv t0 q0 =>
              simp only [Cl.base, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
              obtain ⟨rfl, rfl⟩ := hb
              rw [elabExpr] at he
              el_simp at he
              obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
              obtain ⟨k1, f1, b1, l1, t1, q1, vol1, ev1, -⟩ := (ih e n (by omega) ha hpe h1).lv
              simp only [volBase, Bool.false_eq_true, ↓reduceIte] at hvb
              have hf0 := (elab_vol hs hc ih e n (by omega) hp ha hpe hvb h1).1
              dsimp only at he
              simp only [l1, t1] at he
              have hx := selectMember_flex (ha.keep k1).mem t1 hfm (selectMarked_flex (ha.keep k1).mem t1 hfm he)
              cases hx
              simpa [effectFree] using hf0
          | true =>
            simp only [Cl.base, ↓reduceIte] at hb
            split at hb
            · rename_i q' t' hvt
              simp only [Option.some.injEq, Prod.mk.injEq] at hb
              obtain ⟨rfl, rfl⟩ := hb
              have hw := (qty_wf e hpe).vt
              rw [hvt] at hw
              replace hw := objTy_ptr_comp hw
              rw [elabExpr] at he
              el_simp at he
              obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
              simp only [↓reduceIte] at h1
              obtain ⟨⟨va, sa⟩, h2, h1⟩ := bind_ok.1 h1
              obtain ⟨⟨vb, sb⟩, h3, h1⟩ := bind_ok.1 h1
              obtain ⟨kb, lb, fb, tb, evb⟩ := (ih e n (by omega) ha hpe h2).rval hs hc ha hpe h3
              have hf0 := volBase_free (elab_vol hs hc ih e n (by omega) hp ha hpe · h2) hpe hvb _ _ h3
              have hab := ha.keep kb
              rw [hvt] at tb
              dsimp only at h1
              rw [derefEV_eq tb (σ := σ) (by simpa using hw) sb hab.guard] at h1
              cases h1
              dsimp only at he
              have hx := selectMember_flex hab.mem rfl hfm (selectMarked_flex hab.mem rfl hfm he)
              cases hx
              simpa [effectFree] using hf0
            · cases hb
        rename_i bb hbf
        simp only [quietE_pureE _ hp, ↓reduceIte] at ht
        split at ht
        rotate_left
        · cases ht
        rename_i hbb
        cases ht
        rw [Bool.and_eq_true, Bool.not_eq_true'] at hbb
        obtain ⟨hvf, hqv⟩ := hbb
        obtain ⟨bf, tb, -, -, -, -, -, -, -, hw0, hwk, hsw, hj⟩ := bfOf_some hbf
        have hkind := bitKind_bfKind dm bb.kind bb.width
        obtain ⟨vb, rn, tr, k1, rfl, -, -, h2, h3, -⟩ := elab_bfLv hs hc ha hpe
          (fun v0 s0 h => ih e n (by omega) ha hpe h) hb hqv hbf (fun b0 _ hvb0 v0 s0 h => volBase_res (elab_vol hs hc ih e n (by omega) hp ha hpe · h) hpe hvb0) he
        have hpp := quietE_pureE _ hp
        rw [hpe] at hvb hvf
        replace h3 := h3 b hpp hvb
        refine ⟨by simpa [bitEV, effectFree] using h3, fun v1 s1 hr => ?_⟩
        cases b with
        | false =>
          replace h3 : effectFree vb.e = true := h3
          simp only [hpp, h3, Bool.and_self, ↓reduceIte] at hr
          rw [rval_bitEV (ha.keep k1).dm h3 h2 hkind] at hr
          cases hr
          simpa using bitRV_free (by simpa [effectFree] using h3) bb
        | true =>
          -- its address is kept
          replace h3 : effectFree vb.e = false := h3
          have hpl : (placePtr σ).isSome = true := by
            simpa [bfDir, hpp, hvb] using hvf
          obtain ⟨pc, pp, -, hbp, -⟩ := bitPlace_place (ha.keep k1) hpl
            (l := bitEV vb k tag rn (σ.cq k tag f).const bb (some e)) h2
          simp only [hpp, h3, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hr
          rw [rval_bitEVP (ha.keep k1).dm hkind (hbp _ (.inl rfl))] at hr
          cases hr
          rfl
    · -- a member of a value that is no lvalue: not of this form
      exfalso
      split at ht
      · cases ht
      · obtain ⟨k', tag', h1⟩ := rvCl_agg dm σ ht
        cases h1
        exact quietE_noAgg e hp k' tag' hpe
  | .unary op e, n + 1, hn, hp, s, c, b, v, s', ha, ht, hvb, he => by
    simp only [quietE, Bool.and_eq_true] at hp
    obtain ⟨-, hp⟩ := hp
    by_cases hna : op = "&"
    · subst hna
      simp only [volIn, ↓reduceIte] at hvb
      simp only [qty, ↓reduceIte] at ht
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
      cases hpe : qty dm σ e with
      | none => rw [hpe] at ht; cases ht
      | some ce =>
      have hf0 := (elab_vol hs hc ih e n (by omega) hp ha hpe hvb h1).1
      have hg0 : s0.guard = false := (ha.keep (ih e n (by omega) ha hpe h1).pkeeps).guard
      obtain ⟨t0, rfl⟩ : ∃ t0, c = .rv t0 := by
        rw [hpe] at ht
        repeat' split at ht
        all_goals first | (cases ht; exact ⟨_, rfl⟩) | cases ht
      repeat' split at he
      all_goals first
        | (cases he; exact .value hf0 rfl rfl)
        | exact absurd he err_ok
        | exact absurd he err_bind_ok
        | (simp only [StateT.bind, StateT.get, bind, Except.bind, pure, Except.pure] at he
           split at he
           · exact absurd he err_bind_ok
           · simp only [StateT.pure, StateT.bind, StateT.get, bind, Except.bind, pure, Except.pure, hg0,
               Bool.false_eq_true, ↓reduceIte] at he
             cases he; exact .value hf0 rfl rfl)
    by_cases hst : op = "*"
    · subst hst
      simp only [volIn, show ("*" : String) ≠ "&" by decide, ↓reduceIte] at hvb
      simp only [qty, show ("*" : String) ≠ "&" by decide, ↓reduceIte] at ht
      split at ht
      rotate_left
      · cases ht
      rename_i ce hpe
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨v1, s1⟩, h2, he⟩ := bind_ok.1 he
      obtain ⟨k1, l1, f1, t1, ev1⟩ := (ih e n (by omega) ha hpe h1).rval hs hc ha hpe h2
      split at ht
      rotate_left
      · cases ht
      rename_i q t hvt
      have hf0 := volBase_free (elab_vol hs hc ih e n (by omega) hp ha hpe · h1) hpe hvb _ _ h2
      rw [hvt] at t1
      split at ht
      · rename_i hot
        cases ht
        simp only [Bool.and_eq_true] at hot
        have hnf : isFunc t = false := by cases t <;> first | rfl | simp [opTy, objTy, flexTy] at hot
        have := derefEV_vol (b := b) t1 (by simpa using hf0) (ha.keep k1).guard (fun _ => hot.1.2) he
        simpa [hnf] using this
      · split at ht
        · rename_i hft
          cases ht
          obtain ⟨r, ps, v, rfl, -⟩ := fnTy_fun hft
          exact derefEV_vol (b := b) t1 (by simpa using hf0) (ha.keep k1).guard (fun h => by cases h) he
        · cases ht
    · -- `+e`, `-e`, `~e` of an integer
      simp only [volIn, hna, hst, ↓reduceIte, Option.ite_none_right_eq_some] at hvb
      obtain ⟨⟨hop, hic⟩, hvb⟩ := hvb
      obtain ⟨b0, ce, hb0, hpe, rfl, -⟩ := volConv_some hvb
      rw [hpe] at hic
      obtain ⟨k, hvt⟩ := intCl_some hic
      simp only [qty, hpe, hna, hst, ↓reduceIte, hvt, hop, Option.some.injEq] at ht
      subst ht
      rw [elabExpr] at he
      split at he <;> try contradiction
      all_goals (rename_i hx; cases hx)
      · exact absurd rfl hna
      · exact absurd rfl hst
      · exact absurd hop (by decide)
      el_simp at he
      obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨v1, s1⟩, h2, he⟩ := bind_ok.1 he
      obtain ⟨k1, l1, f1, t1, ev1⟩ := (ih e n (by omega) ha hpe h1).rval hs hc ha hpe h2
      have hf0 := (elab_vol hs hc ih e n (by omega) hp ha hpe hb0 h1).2 _ _ h2
      rw [hvt] at t1
      have hf : isFloat v1.t = false := by rw [t1]; rfl
      simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, kindOf_int t1,
        StateT.bind] at he
      rcases hop with rfl | rfl | rfl
      · simp only [↓reduceIte, beq_self_eq_true] at he
        cases he
        exact .value (by rw [toKind_vol]; exact hf0) rfl rfl
      · simp only [↓reduceIte, beq_self_eq_true, show ("-" == "+") = false by decide,
          Bool.false_eq_true] at he
        cases he
        exact .value (by rw [effectFree, toKind_vol]; exact hf0) rfl rfl
      · simp only [↓reduceIte, beq_self_eq_true, show ("~" == "+") = false by decide,
          show ("~" == "-") = false by decide, Bool.false_eq_true] at he
        cases he
        exact .value (by rw [effectFree, toKind_vol]; exact hf0) rfl rfl
  | .cast tn e, n + 1, hn, hp, s, c, b, v, s', ha, ht, hvb, he => by
    simp only [quietE] at hp
    simp only [volIn] at hvb
    split at hvb
    rotate_left
    · rename_i q t hty
      simp only [Option.ite_none_right_eq_some, Bool.or_eq_true] at hvb
      obtain ⟨hic, hvb⟩ := hvb
      obtain ⟨b0, ce, hb0, hpe, rfl, -⟩ := volConv_some hvb
      rw [hpe] at hic
      rcases hic with hic | hic
      rotate_left
      · -- an integer to a pointer type
        obtain ⟨ke, hvt⟩ := intCl_some hic
        simp only [qty, castCl, hty, hpe, hvt, Option.ite_none_right_eq_some, Option.some.injEq] at ht
        obtain ⟨-, rfl⟩ := ht
        rw [elabExpr] at he
        el_simp at he
        rcases h0 : elabTypeName n tn s with _ | ⟨qt, s0⟩ <;> simp only [h0, reduceCtorEq] at he
        obtain ⟨e0, hqt⟩ := elabTypeName_ltyName ha.stag ha.tdef hty h0
        rw [e0] at he
        rcases h1 : elabExpr n e s with _ | ⟨v0, s1⟩ <;> simp only [h1, reduceCtorEq] at he
        rcases h2 : rval v0 s1 with _ | ⟨v1, s2⟩ <;> simp only [h2, reduceCtorEq] at he
        have hev := ih e n (by omega) ha hpe h1
        obtain ⟨k1, l1, f1, t1, ev1⟩ := hev.rval hs hc ha hpe h2
        have nv := hev.rval_nv hs hc ha hpe h2
        have hf0 := (elab_vol hs hc ih e n (by omega) hp ha hpe hb0 h1).2 _ _ h2
        rw [hvt] at t1
        simp only [hqt, t1] at he
        obtain ⟨⟨z, s3⟩, h3, he⟩ := bind_ok.1 he
        obtain ⟨rfl, hz⟩ := isNullConst_int t1 l1 f1 (NVOk.int nv t1) h3
        cases z with
        | true =>
          rw [iceExpr_free _ (hz rfl).1] at hf0
          cases he
          exact .value hf0 rfl rfl
        | false =>
          cases he
          exact .value (by simpa [effectFree] using hf0) rfl rfl
      -- a pointer to another pointer type
      obtain ⟨qe, te, hvt⟩ := ptrCl_some hic
      simp only [qty, castCl, hty, hpe, hvt, Option.ite_none_right_eq_some, Option.some.injEq] at ht
      obtain ⟨-, rfl⟩ := ht
      rw [elabExpr] at he
      el_simp at he
      rcases h0 : elabTypeName n tn s with _ | ⟨qt, s0⟩ <;> simp only [h0, reduceCtorEq] at he
      obtain ⟨e0, hqt⟩ := elabTypeName_ltyName ha.stag ha.tdef hty h0
      rw [e0] at he
      rcases h1 : elabExpr n e s with _ | ⟨v0, s1⟩ <;> simp only [h1, reduceCtorEq] at he
      rcases h2 : rval v0 s1 with _ | ⟨v1, s2⟩ <;> simp only [h2, reduceCtorEq] at he
      obtain ⟨k1, l1, f1, t1, ev1⟩ := (ih e n (by omega) ha hpe h1).rval hs hc ha hpe h2
      have hf0 := (elab_vol hs hc ih e n (by omega) hp ha hpe hb0 h1).2 _ _ h2
      rw [hvt] at t1
      simp only [hqt, t1] at he
      cases he
      exact .value (by split <;> simpa [effectFree] using hf0) rfl rfl
    · cases hvb
    rename_i k hty
    split at hvb
    rotate_left
    · -- a floating value, converted by a call (§6.3.1.4)
      rename_i hic
      obtain ⟨hfl, hvb⟩ := Option.ite_none_right_eq_some.1 hvb
      cases hvb
      rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at hfl
      obtain ⟨hfl, hcv⟩ := hfl
      obtain ⟨fk, hfl⟩ := Option.isSome_iff_exists.1 hfl
      obtain ⟨ce, hpe, hvt⟩ := fltOf_some hfl
      rw [elabExpr] at he
      el_simp at he
      rcases h0 : elabTypeName n tn s with _ | ⟨qt, s0⟩ <;> simp only [h0, reduceCtorEq] at he
      obtain ⟨e0, hqt⟩ := elabTypeName_ltyName ha.stag ha.tdef hty h0
      rw [e0] at he
      rcases h1 : elabExpr n e s with _ | ⟨v0, s1⟩ <;> simp only [h1, reduceCtorEq] at he
      rcases h2 : rval v0 s1 with _ | ⟨v1, s2⟩ <;> simp only [h2, reduceCtorEq] at he
      obtain ⟨k1, l1, f1, t1, ev1⟩ := (ih e n (by omega) ha hpe h1).rval hs hc ha hpe h2
      rw [hvt] at t1
      simp only [qty, castCl, hty, hpe, hvt, Option.some.injEq] at ht
      subst ht
      obtain ⟨ve, vt, vl, vc, vv, vf, vn, vp, vb, vs⟩ := v1
      cases t1
      simp only [hqt] at he
      obtain ⟨⟨x, s3⟩, h3, he⟩ := bind_ok.1 he
      have hx := arithConv_call (k := k) (fk := fk) rfl
        (by simp only [Option.bind_some, (ha.keep k1).dm]; exact hcv) h3
      cases he
      exact .value hx rfl rfl
    rename_i hic
    obtain ⟨b0, ce, hb0, hpe, rfl, -⟩ := volConv_some hvb
    rw [hpe] at hic
    obtain ⟨ke, hvt⟩ := intCl_some hic
    simp only [qty, castCl, hty, hpe, hvt, Option.some.injEq] at ht
    subst ht
    rw [elabExpr] at he
    el_simp at he
    rcases h0 : elabTypeName n tn s with _ | ⟨qt, s0⟩ <;> simp only [h0, reduceCtorEq] at he
    obtain ⟨e0, hqt⟩ := elabTypeName_ltyName ha.stag ha.tdef hty h0
    rw [e0] at he
    rcases h1 : elabExpr n e s with _ | ⟨v0, s1⟩ <;> simp only [h1, reduceCtorEq] at he
    rcases h2 : rval v0 s1 with _ | ⟨v1, s2⟩ <;> simp only [h2, reduceCtorEq] at he
    obtain ⟨k1, l1, f1, t1, ev1⟩ := (ih e n (by omega) ha hpe h1).rval hs hc ha hpe h2
    have hf0 := (elab_vol hs hc ih e n (by omega) hp ha hpe hb0 h1).2 _ _ h2
    rw [hvt] at t1
    simp only [hqt, t1] at he
    cases he
    exact .value (by rw [toKind_vol]; exact hf0) rfl rfl
  | .index a i, n + 1, hn, hp, s, c, b, v, s', ha, ht, hvb, he => by
    simp only [quietE, Bool.and_eq_true] at hp
    simp only [volIn] at hvb
    obtain ⟨xa, xi, hva', hvi', rfl⟩ := volOr_some hvb
    obtain ⟨ba, ca, hba, hpa, rfl, -⟩ := volConv_some hva'
    obtain ⟨bi, ci, hbi, hpi, rfl, -⟩ := volConv_some hvi'
    simp only [qty, hpa, hpi] at ht
    rw [elabExpr] at he
    el_simp at he
    obtain ⟨⟨a0, sa0⟩, h1, he⟩ := bind_ok.1 he
    obtain ⟨⟨a1, sa1⟩, h2, he⟩ := bind_ok.1 he
    obtain ⟨ka, -, -, tA, evA⟩ := (ih a n (by omega) ha hpa h1).rval hs hc ha hpa h2
    have fA := (elab_vol hs hc ih a n (by omega) hp.1 ha hpa hba h1).2 _ _ h2
    obtain ⟨⟨i0, si0⟩, h3, he⟩ := bind_ok.1 he
    obtain ⟨⟨i1, si1⟩, h4, he⟩ := bind_ok.1 he
    obtain ⟨ki, -, -, tI, evI⟩ := (ih i n (by omega) (ha.keep ka) hpi h3).rval hs hc (ha.keep ka) hpi h4
    have fI := (elab_vol hs hc ih i n (by omega) hp.2 (ha.keep ka) hpi hbi h3).2 _ _ h4
    have hk := ka.trans ki
    have hg : si1.guard = false := hk.guard.trans ha.guard
    have hd : si1.dm = dm := hk.dm.trans ha.dm
    obtain ⟨⟨i2, si2⟩, h5, he5⟩ := bind_ok.1 he
    clear he
    have hi : i2 = i1 ∧ si2 = si1 := by
      revert h5
      dsimp only
      generalize a0.t = T
      generalize a1.e = E
      intro h5
      split at h5
      · simp [StateT.get, bind, StateT.bind, hg, pure,
          StateT.pure, Except.pure, Except.bind] at h5
        exact ⟨h5.1.symm, h5.2.symm⟩
      · rename_i p
        simp only [StateT.get, bind, StateT.bind, pure,
          Except.pure, Except.bind] at h5
        cases hL : List.lookup p si1.counts with
        | none =>
          simp only [hL, StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h5
          exact ⟨h5.1.symm, h5.2.symm⟩
        | some ck =>
          simp only [hL, hg, Bool.false_eq_true, ite_false, StateT.pure, pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at h5
          exact ⟨h5.1.symm, h5.2.symm⟩
      · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h5
        exact ⟨h5.1.symm, h5.2.symm⟩
    obtain ⟨hi1, hi2⟩ := hi
    subst i2 si2
    obtain ⟨⟨p1, sp1⟩, h6, he⟩ := bind_ok.1 he5
    split at ht
    · rename_i q t ki' hva hvi
      simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at ht
      obtain ⟨hot, rfl⟩ := ht
      rw [hva] at tA
      rw [hvi] at tI
      rw [addEV_pi tA tI, ptrPlus_eq hs tA tI hot.1.1 false si1 (ha.keep hk)] at h6
      cases h6
      have hnf : isFunc t = false := by cases t <;> first | rfl | simp [objTy] at hot
      have := derefEV_vol (p := { e := .ptrAdd t a1.e i1.e, t := a1.t })
        (b := ba || (vty (some ca)).isSome || (bi || (vty (some ci)).isSome)) tA
        (by simp only [effectFree, Bool.false_eq_true, ↓reduceIte, fA, fI, Bool.not_or]) hg (fun _ => hot.1.2) he
      simpa [hnf] using this
    · rename_i ki' q t hva hvi
      simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at ht
      obtain ⟨hot, rfl⟩ := ht
      rw [hva] at tA
      rw [hvi] at tI
      rw [addEV_ip tA tI, ptrPlus_eq hs tI tA hot.1.1 false si1 (ha.keep hk)] at h6
      cases h6
      have hnf : isFunc t = false := by cases t <;> first | rfl | simp [objTy] at hot
      have := derefEV_vol (p := { e := .ptrAdd t i1.e a1.e, t := i1.t })
        (b := ba || (vty (some ca)).isSome || (bi || (vty (some ci)).isSome)) tI
        (by simp only [effectFree, Bool.false_eq_true, ↓reduceIte, fA, fI, Bool.not_or]; rw [Bool.and_comm]) hg
        (fun _ => hot.1.2) he
      simpa [hnf] using this
    · cases ht
  | .binary op a b, n + 1, hn, hp, s, c, bb, v, s', ha, ht, hvb, he => by
    simp only [quietE, Bool.and_eq_true, cstOp_eq] at hp
    obtain ⟨⟨hop, hpa'⟩, hpb'⟩ := hp
    simp only [volIn, Option.ite_none_right_eq_some] at hvb
    obtain ⟨-, hvb⟩ := hvb
    obtain ⟨xa, xi, hva', hvi', rfl⟩ := volOr_some hvb
    obtain ⟨ba, ca, hba, hpa, rfl, hta⟩ := volConv_some hva'
    obtain ⟨bi, cb, hbi, hpb, rfl, htb⟩ := volConv_some hvi'
    simp only [qty, hpa, hpb] at ht
    rw [elabExpr] at he
    el_simp at he
    obtain ⟨⟨a0, sa0⟩, h1, he⟩ := bind_ok.1 he
    obtain ⟨⟨a1, sa1⟩, h2, he⟩ := bind_ok.1 he
    obtain ⟨ka, -, -, tA, evA⟩ := (ih a n (by omega) ha hpa h1).rval hs hc ha hpa h2
    obtain ⟨⟨b0, sb0⟩, h3, he⟩ := bind_ok.1 he
    obtain ⟨⟨b1, sb1⟩, h4, he⟩ := bind_ok.1 he
    obtain ⟨kb, -, -, tB, evB⟩ := (ih b n (by omega) (ha.keep ka) hpb h3).rval hs hc (ha.keep ka) hpb h4
    have hk := ka.trans kb
    have hg : sb1.guard = false := hk.guard.trans ha.guard
    have hd : sb1.dm = dm := hk.dm.trans ha.dm
    have hnl : ¬ (op = .land ∨ op = .lor) := by rintro (rfl | rfl) <;> cases hop
    simp only [hnl, false_and, ↓reduceIte] at ht
    have hna : (∀ k, ca.vt ≠ .float k) ∧ ∀ k, cb.vt ≠ .float k := by
      constructor <;> intro k h
      · rcases hta with ⟨_, h'⟩ | ⟨_, _, h'⟩ <;> rw [h] at h' <;> cases h'
      · rcases htb with ⟨_, h'⟩ | ⟨_, _, h'⟩ <;> rw [h] at h' <;> cases h'
    have fA := (elab_vol hs hc ih a n (by omega) hpa' ha hpa hba h1).2 _ _ h2
    have fB := (elab_vol hs hc ih b n (by omega) hpb' (ha.keep ka) hpb hbi h3).2 _ _ h4
    generalize (ba || (vty (some ca)).isSome) = xa at *
    generalize (bi || (vty (some cb)).isSome) = xb at *
    have hfo : fltOps op a1 b1 = false := by
      have h1 : isFloat a1.t = false := by
        rw [tA]; cases h : ca.vt <;> first | rfl | exact absurd h (hna.1 _)
      have h2 : isFloat b1.t = false := by
        rw [tB]; cases h : cb.vt <;> first | rfl | exact absurd h (hna.2 _)
      simp [fltOps, h1, h2]
    simp only [hfo, Bool.false_eq_true, ↓reduceIte] at he
    have hadd : op = .add → addEV a1 b1 sb1 = .ok (v, s') := by
      rintro rfl
      dsimp only at he
      simp only [StateT.get, bind, StateT.bind, pure,
        Except.pure, Except.bind] at he
      revert he
      generalize a1.t = TA
      generalize a1.e = EA
      generalize b1.e = EB
      intro he
      split at he
      · rename_i q pt t p k x
        cases hL : List.lookup p sb1.counts with
        | none => simpa [hL] using he
        | some ck => simpa [hL, hg] using he
      · exact he
    split at ht
    · -- two integers
      rename_i _ _ ka' kb' hva hvb
      rw [hva] at tA
      rw [hvb] at tB
      cases op
      all_goals first | (cases hop; done) | skip
      all_goals try (have he := hadd rfl; simp only [addEV] at he)
      all_goals try dsimp only at he
      all_goals simp only [arithOp, tA, tB, isArith, isInt, isFloat, Bool.true_and, Bool.or_false,
        arithBinop_int tA tB, intBinop_eq tA tB, hd,
        DataModel.ArithOp.isShift, Bool.false_eq_true, ↓reduceIte] at he
      all_goals (cases he; cases ht; exact .value (by simp [effectFree, toKind_vol, fA, fB]) rfl rfl)
    · rename_i hva hvb; exact absurd hva (hna.1 _)
    · rename_i hva hvb; exact absurd hva (hna.1 _)
    · rename_i hva hvb; exact absurd hvb (hna.2 _)
    · -- a pointer and an integer
      rename_i _ _ q t kb' hva hvb
      rw [hva] at tA
      rw [hvb] at tB
      split at ht
      rotate_left
      · cases op <;> first | (cases hop; done) | simp_all
      rename_i hop'
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
      obtain ⟨hot, rfl⟩ := ht
      rcases hop' with rfl | rfl
      · have he := hadd rfl
        rw [addEV_pi tA tB, ptrPlus_eq hs tA tB hot false sb1 (ha.keep hk)] at he
        cases he
        exact .value (by simp [effectFree, fA, fB]) rfl rfl
      · dsimp only at he
        simp only [tA, tB, ptrPlus_eq hs tA tB hot true sb1 (ha.keep hk), ite_true] at he
        cases he
        exact .value (by simp [effectFree, fA, toKind_vol, fB]) rfl rfl
    · -- an integer and a pointer
      rename_i _ _ ka' q t hva hvb
      rw [hva] at tA
      rw [hvb] at tB
      split at ht
      rotate_left
      · cases op <;> first | (cases hop; done) | simp_all
      rename_i hop'
      subst hop'
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
      obtain ⟨hot, rfl⟩ := ht
      have he := hadd rfl
      rw [addEV_ip tA tB, ptrPlus_eq hs tB tA hot false sb1 (ha.keep hk)] at he
      cases he
      exact .value (by simp [effectFree, fA, fB, Bool.and_comm]) rfl rfl
    · -- two pointers
      rename_i _ _ qa ta qb tb hva hvb
      rw [hva] at tA
      rw [hvb] at tB
      split at ht
      · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
        obtain ⟨⟨hop', -⟩, rfl⟩ := ht
        rcases hop' with rfl | rfl <;> cases hop
      rename_i hne
      have hte : ta = tb := Decidable.not_not.1 hne
      subst hte
      split at ht
      · rename_i hop'
        subst hop'
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
        obtain ⟨hot, rfl⟩ := ht
        dsimp only at he
        simp only [tA, tB, compatible_refl ta, Bool.not_true, Bool.false_eq_true, ite_false,
          elemOf, objTy_isComplete hs hot sb1 (ha.keep hk), bind, StateT.bind, Except.bind, pure,
          StateT.pure, Except.pure] at he
        cases he
        exact .value (by simp [toKind_vol, effectFree, fA, fB]) rfl rfl
      · cases op <;> first | (cases hop; done) | simp_all [cmpOf]
    · cases ht
  | .string _, _ + 1, _, h, _, _, _, _, _, _, _, _, _ | .sizeofE _, _ + 1, _, h, _, _, _, _, _, _, _, _, _
  | .sizeofT _, _ + 1, _, h, _, _, _, _, _, _, _, _, _ | .alignofT _, _ + 1, _, h, _, _, _, _, _, _, _, _, _
  | .call .., _ + 1, _, h, _, _, _, _, _, _, _, _, _ | .postfix .., _ + 1, _, h, _, _, _, _, _, _, _, _, _
  | .prefix .., _ + 1, _, h, _, _, _, _, _, _, _, _, _ | .assign .., _ + 1, _, h, _, _, _, _, _, _, _, _, _
  | .cond .., _ + 1, _, h, _, _, _, _, _, _, _, _, _ | .comma .., _ + 1, _, h, _, _, _, _, _, _, _, _, _
  | .trailing .., _ + 1, _, h, _, _, _, _, _, _, _, _, _ | .compound .., _ + 1, _, h, _, _, _, _, _, _, _, _, _ | .generic .., _ + 1, _, h, _, _, _, _, _, _, _, _, _
  | .const (.kw _), _ + 1, _, h, _, _, _, _, _, _, _, _, _
  | .const (.ident _), _ + 1, _, h, _, _, _, _, _, _, _, _, _ | .const (.float _), _ + 1, _, h, _, _, _, _, _, _, _, _, _
  | .const (.str ..), _ + 1, _, h, _, _, _, _, _, _, _, _, _ | .const (.punct _), _ + 1, _, h, _, _, _, _, _, _, _, _, _ => by
    simp [quietE] at h
termination_by _ n => n

/-! ### The compound assignment of a floating type -/

/-- An lvalue is no constant that is computed at translation. -/
theorem fcVal_lv (hs : PSane dm) {e : Ast.Expr} {t : CType} {q : Qual} (h : qty dm σ e = some (.lv t q)) :
    fcVal dm e = none := by
  cases hf : fcVal dm e with
  | none => rfl
  | some c =>
    have := (fcVal_run (σ := σ) hs e hf).1
    rw [h] at this; cases this

/-- The lvalue conversion of a value is the value (§6.3.2.1p2). -/
theorem qval_rvE {e : Ast.Expr} {t : CType} (h : qty dm σ e = some (.rv t)) (m : Mem) :
    qval dm σ m e = qrun dm σ m e := by
  unfold qval
  rw [h]
  cases qrun dm σ m e with
  | error x => rfl
  | ok r =>
    obtain ⟨v, m1, f⟩ := r
    simp [qconv, vjoin, lconv, rdOf, vrdMem, vrdOf, lift, Except.mapError, bind, Except.bind, pure, Except.pure]

theorem fasgOk_some {l r : Ast.Expr} {vl : Option Bool} {pl sc : Bool} {aop : DataModel.ArithOp} {t tr : CType}
    (h : fasgOk σ l r vl pl sc aop t tr = true) :
    fltConv t tr = true ∧ (∃ f, FArith.of aop = some f) ∧ sc = true ∧ lvWay σ l r vl pl ≠ .none := by
  simp only [fasgOk, Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem Quiet.pure (v : SV) : Quiet fun m => .ok (v, m, {}) := by
  intro m w m' fp h
  cases h
  exact ⟨rfl, fun _ _ => rfl⟩

/-- The lvalue conversion of an object that is not volatile. -/
theorem Quiet.qconv {r : Mem → Except Err (SV × Mem × BFoot)} (h : Quiet r) {c : Option Cl}
    (hc : vty c = none) : Quiet fun m => r m >>= Sem.qconv dm σ c := by
  intro m w m' fp hw
  obtain ⟨⟨v, m1, f⟩, h1, hw⟩ := qbind_ok.1 hw
  rw [qconv_none dm σ hc] at hw
  obtain ⟨w', h2, hw⟩ := qbind_ok.1 hw
  cases hw
  obtain ⟨rfl, h3⟩ := h _ _ _ _ h1
  refine ⟨rfl, fun M hM => ?_⟩
  show (r M >>= Sem.qconv dm σ c) = _
  rw [h3 M (hM.mono fun s hs => List.mem_append_right _ hs)]
  show Sem.qconv dm σ c (v, M, f) = _
  rw [qconv_none dm σ hc]
  have : lconv dm σ M c v = lconv dm σ m1 c v := hM.lconv hc fun s hs => List.mem_append_left _ hs
  simp only [this, h2, bind, Except.bind, Pure.pure, Except.pure]

theorem Quiet.qnum {r : Mem → Except Err (SV × Mem × BFoot)} (h : Quiet r) : Quiet (Sem.qnum r) := by
  intro m w m' fp hw
  obtain ⟨v, h1, h2⟩ := qnum_ok hw
  obtain ⟨rfl, h3⟩ := h _ _ _ _ h1
  exact ⟨rfl, fun M hM => qnum_of (h3 M hM) h2⟩

theorem Quiet.qnumFor {r : Mem → Except Err (SV × Mem × BFoot)} (h : Quiet r) (k : IntKind) :
    Quiet (Sem.qnumFor k r) := by
  unfold Sem.qnumFor
  split
  · exact h
  · exact h.qnum

theorem Quiet.qconvN {r : Mem → Except Err (SV × Mem × BFoot)} (h : Quiet r) {c : Option Cl}
    (hc : vty c = none) : Quiet fun m => r m >>= Sem.qconvN dm σ c := by
  have := (h.qconv (dm := dm) (σ := σ) hc).qnum
  simpa only [bind_qconvN] using this

theorem Quiet.qmap {r : Mem → Except Err (SV × Mem × BFoot)} (h : Quiet r) {g : Mem → SV → Except UB SV}
    (hg : ∀ m M rd v, Reads m M rd → g M v = g m v) : Quiet (Sem.qmap r g) := by
  intro m w m' fp hw
  obtain ⟨v, h1, h2⟩ := qmap_ok hw
  obtain ⟨rfl, h3⟩ := h _ _ _ _ h1
  exact ⟨rfl, fun M hM => qmap_of (h3 M hM) (by rw [hg _ _ _ _ hM]; exact h2)⟩

theorem Quiet.qbin {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} (h1 : Quiet r1) (h2 : Quiet r2)
    {g : Mem → SV → SV → Except UB SV} (hg : ∀ m M rd v w, Reads m M rd → g M v w = g m v w) :
    Quiet (Sem.qbin r1 r2 g) := by
  intro m w m' fp hw
  obtain ⟨v1, m1, f1, v2, f2, e1, e2, e3, hcl, rfl⟩ := qbin_ok hw
  obtain ⟨rfl, k1⟩ := h1 _ _ _ _ e1
  obtain ⟨rfl, k2⟩ := h2 _ _ _ _ e2
  exact ⟨rfl, fun M hM => qbin_of (k1 M (hM.mono fun s hs => List.mem_append_left _ hs))
    (k2 M (hM.mono fun s hs => List.mem_append_right _ hs)) (by rw [hg _ _ _ _ _ hM]; exact e3) hcl⟩

/-- What `padd` and `pdiff` ask of the memory. -/
theorem Reads.padd {m M : Mem} {rd : List Span} (h : Reads m M rd) (t : CType) (p : Pointer) (n : Int) :
    padd dm σ M t p n = padd dm σ m t p n := by simp only [Sem.padd, h.move]

theorem Reads.pdiff {m M : Mem} {rd : List Span} (h : Reads m M rd) (t : CType) (p q : Pointer) :
    pdiff dm σ M t p q = pdiff dm σ m t p q := by simp only [Sem.pdiff, h.dist]

theorem Reads.pconv {m M : Mem} {rd : List Span} (h : Reads m M rd) (E : TypeEnv) (t : CType) (v : SV) :
    pconv dm E t M v = pconv dm E t m v := by
  cases v <;> simp only [Sem.pconv, h.intToPtr]

theorem Reads.aggVal {m M : Mem} {rd : List Span} (h : Reads m M rd) (o : Nat) (t : CType) (v : SV) :
    aggVal dm σ M o t v = aggVal dm σ m o t v := by
  cases v <;> cases t <;> simp only [Sem.aggVal, h.decode]

theorem Reads.derefFn {m M : Mem} {rd : List Span} (h : Reads m M rd) (v : SV) :
    derefFn M v = derefFn m v := by simp only [Sem.derefFn, h.fnOfPtr]

/-- What `volConv` says of an operand without a volatile access. -/
theorem volConv_false {b : Option Bool} {c : Option Cl} (h : volConv b c = some false) :
    ∃ c0, b = some false ∧ c = some c0 ∧ vty (some c0) = none := by
  obtain ⟨b0, c0, rfl, rfl, h, -⟩ := volConv_some h
  replace h := Bool.or_eq_false_iff.1 h.symm
  exact ⟨c0, by rw [h.1], rfl, by cases hk : vty (some c0) <;> simp_all⟩

theorem volOr_false {a b : Option Bool} (h : volOr a b = some false) : a = some false ∧ b = some false := by
  obtain ⟨x, y, rfl, rfl, h'⟩ := volOr_some h
  replace h := Bool.or_eq_false_iff.1 h'.symm
  exact ⟨by rw [h.1], by rw [h.2]⟩

/-- **An expression whose form shows no side effect but a volatile access**
(`quietE`)**, and which has none of those** (`volIn`)**, changes nothing**
(§5.1.2.3p2): evaluated again, or in another memory that reads as this one
where the evaluation reads (`Reads`), it gives the same. -/
theorem qrun_quiet : ∀ (e : Ast.Expr), quietE e = true → ∀ {c : Cl}, qty dm σ e = some c →
    volIn dm σ e = some false → Quiet fun m => qrun dm σ m e
  | .ident x, _, _, ht, _ => by
    rcases hres : reserved x with _ | _
    rotate_left
    · obtain ⟨-, q, p, hi⟩ := qty_reserved dm σ hres ht
      simp only [qrun, hres, ↓reduceIte, hi]
      exact ((Quiet.pure _).qconv (vty_none rfl)).qmap fun _ _ _ _ hM => hM.pconv _ _ _
    intro m v m' fp h
    simp only [qrun, hres, Bool.false_eq_true, ↓reduceIte] at h ⊢
    split at h
    · cases h; exact ⟨rfl, fun _ _ => rfl⟩
    · cases h; exact ⟨rfl, fun _ _ => rfl⟩
    · rename_i g _ _ _ _
      split at h
      · rename_i p hp
        cases h
        exact ⟨rfl, fun M hM => by rw [hM.fnAt g, hp]; rfl⟩
      · cases h
    · cases h; exact ⟨rfl, fun _ _ => rfl⟩
  | .const (.int x k), _, _, _, _ | .const (.char x k), _, _, _, _ => by
    simp only [qrun]; exact Quiet.pure _
  | .paren e, hp, _, ht, hv => by
    simp only [qrun]
    exact qrun_quiet e hp (by simpa [qty] using ht) (by simpa [volIn] using hv)
  | .member e arrow f, hp, c, ht, hv => by
    simp only [quietE] at hp
    obtain ⟨hbv, hv⟩ := volIn_member hv
    simp only [qty] at ht
    split at ht
    rotate_left
    · cases ht
    rename_i ce hpe
    rw [hpe] at hv
    have key : Quiet (if arrow then fun m => qrun dm σ m e >>= Sem.qconv dm σ (some ce)
        else fun m => qrun dm σ m e) := by
      cases arrow with
      | false => exact qrun_quiet e hp hpe hv
      | true =>
        obtain ⟨c0, h1, h2, h3⟩ := volConv_false hv
        cases h2
        exact (qrun_quiet e hp hpe h1).qconv h3
    simp only [qrun, hbv, hpe, show bfDir e (volBase arrow (volIn dm σ e) (some ce)) = true by simp [bfDir, quietE_pureE _ hp, hv], Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    split
    · intro m v m' fp h
      obtain ⟨⟨r, m1, f1⟩, h1, h⟩ := qbind_ok.1 h
      obtain ⟨x, h2, h⟩ := qbind_ok.1 h
      cases h
      obtain ⟨rfl, h3⟩ := key _ _ _ _ h1
      refine ⟨rfl, fun M hM => ?_⟩
      dsimp only
      rw [h3 M (hM.mono fun s hs => List.mem_cons_of_mem _ hs)]
      simp only [bind, Except.bind, hM.bfRead (List.mem_cons_self ..), h2, Pure.pure, Except.pure]
    · refine key.qmap fun m M rd v hM => ?_
      repeat' split
      all_goals first
        | rfl
        | exact hM.aggVal _ _ _
        | (simp only [flexAddr, padd, hM.ptrAdd, hM.move, hM.pconv]; done)
  | .unary op e, hp, c, ht, hv => by
    simp only [quietE, Bool.and_eq_true] at hp
    obtain ⟨-, hp⟩ := hp
    by_cases hna : op = "&"
    · subst hna
      simp only [volIn, ↓reduceIte] at hv
      simp only [qty, ↓reduceIte] at ht
      simp only [qrun, ↓reduceIte]
      cases hpe : qty dm σ e with
      | none => rw [hpe] at ht; cases ht
      | some ce => exact qrun_quiet e hp hpe hv
    by_cases hst : op = "*"
    · subst hst
      simp only [volIn, show ("*" : String) ≠ "&" by decide, ↓reduceIte] at hv
      simp only [qty, show ("*" : String) ≠ "&" by decide, ↓reduceIte] at ht
      split at ht
      rotate_left
      · cases ht
      rename_i ce hpe
      rw [hpe] at hv
      obtain ⟨c0, h1, h2, hk⟩ := volConv_false hv
      cases h2
      have hq := (qrun_quiet e hp hpe h1).qconvN (dm := dm) (σ := σ) hk
      rw [← hpe] at hq
      simp only [qrun, show ("*" : String) ≠ "&" by decide, show ("*" : String) ≠ "-" by decide,
        show ("*" : String) ≠ "+" by decide, show ("*" : String) ≠ "!" by decide, false_and, ↓reduceIte]
      refine hq.qmap fun m M rd v hM => ?_
      split
      · exact hM.derefFn v
      · rfl
    · simp only [volIn, hna, hst, ↓reduceIte, Option.ite_none_right_eq_some] at hv
      obtain ⟨⟨hop, hic⟩, hv⟩ := hv
      obtain ⟨ce, hb, hpe, hk⟩ := volConv_false hv
      rw [hpe] at hic
      obtain ⟨k, hvt⟩ := intCl_some hic
      have hq := (qrun_quiet e hp hpe hb).qconvN (dm := dm) (σ := σ) hk
      rw [← hpe] at hq
      have hfl : fltOf (qty dm σ e) = none := by simp [fltOf, hpe, hvt]
      have hnb : op ≠ "!" := by rintro rfl; exact absurd hop (by decide)
      simp only [qrun, hna, hnb, hst, hfl, Option.isSome_none, Bool.false_eq_true, and_false, ↓reduceIte]
      refine hq.qmap fun m M rd v _ => ?_
      dsimp only
  | .cast tn e, hp, c, ht, hv => by
    simp only [quietE] at hp
    simp only [volIn] at hv
    split at hv
    rotate_left
    · -- a pointer to another pointer type, or an integer to a pointer
      rename_i q t hty
      simp only [Option.ite_none_right_eq_some, Bool.or_eq_true] at hv
      obtain ⟨hic, hv⟩ := hv
      obtain ⟨ce, hb, hpe, hk⟩ := volConv_false hv
      rw [hpe] at hic
      obtain ⟨vt, hvt, hnf⟩ : ∃ vt, ce.vt = vt ∧ fltConv (.pointer q t) vt = false := by
        rcases hic with hic | hic
        · obtain ⟨qe, te, hvt⟩ := ptrCl_some hic; exact ⟨_, hvt, rfl⟩
        · obtain ⟨ke, hvt⟩ := intCl_some hic; exact ⟨_, hvt, rfl⟩
      have hq := (qrun_quiet e hp hpe hb).qconv (dm := dm) (σ := σ) hk
      rw [← hpe] at hq
      have he : (fun m => qrun dm σ m (.cast tn e)) = Sem.qmap (Sem.qnum fun m => qrun dm σ m e >>= Sem.qconv dm σ (qty dm σ e))
          (fun m1 v => pconv dm σ.tags t m1 v) := by
        funext m
        rw [qrun_cast, castRun_nf hty (vt := vt) (by rw [hpe, ← hvt]; rfl) hnf]
        simp only [castRun, hty, hpe, Option.map_some, hvt]
      rw [he]
      exact hq.qnum.qmap fun _ _ _ _ hM => hM.pconv _ _ _
    · cases hv
    rename_i k hty
    split at hv
    rotate_left
    · split at hv <;> cases hv
    rename_i hic
    obtain ⟨ce, hb, hpe, hk⟩ := volConv_false hv
    rw [hpe] at hic
    obtain ⟨ke, hvt⟩ := intCl_some hic
    have hq := (qrun_quiet e hp hpe hb).qconv (dm := dm) (σ := σ) hk
    rw [← hpe] at hq
    have he : (fun m => qrun dm σ m (.cast tn e)) = Sem.qmap (Sem.qnumFor k fun m => qrun dm σ m e >>= Sem.qconv dm σ (qty dm σ e))
        (fun _ v => .ok (v.conv dm k)) := by
      funext m
      rw [qrun_cast, castRun_nf hty (vt := .int ke) (by rw [hpe, ← hvt]; rfl) rfl]
      simp only [castRun, hty, hpe, Option.map_some, hvt]
      rfl
    rw [he]
    exact (hq.qnumFor k).qmap fun _ _ _ _ _ => rfl
  | .index a i, hp, c, ht, hv => by
    simp only [quietE, Bool.and_eq_true] at hp
    simp only [volIn] at hv
    obtain ⟨hva, hvi⟩ := volOr_false hv
    obtain ⟨ca, hba, hpa, hka⟩ := volConv_false hva
    obtain ⟨ci, hbi, hpi, hki⟩ := volConv_false hvi
    have qa := (qrun_quiet a hp.1 hpa hba).qconvN (dm := dm) (σ := σ) hka
    have qi := (qrun_quiet i hp.2 hpi hbi).qconvN (dm := dm) (σ := σ) hki
    rw [← hpa] at qa
    rw [← hpi] at qi
    simp only [qrun]
    split
    · exact qa.qbin qi fun _ _ _ _ _ hM => hM.padd _ _ _
    · exact qi.qbin qa fun _ _ _ _ _ hM => hM.padd _ _ _
    · exact Quiet.pure _
  | .binary op a b, hp, c, ht, hv => by
    simp only [quietE, Bool.and_eq_true, cstOp_eq] at hp
    obtain ⟨⟨hop, hpa'⟩, hpb'⟩ := hp
    simp only [volIn, Option.ite_none_right_eq_some] at hv
    obtain ⟨-, hv⟩ := hv
    obtain ⟨hva, hvi⟩ := volOr_false hv
    obtain ⟨ca, hba, hpa, hka⟩ := volConv_false hva
    obtain ⟨cb, hbi, hpb, hki⟩ := volConv_false hvi
    have hta : ∀ k, ca.vt ≠ .float k := by
      obtain ⟨_, _, _, h1, -, h⟩ := volConv_some hva
      intro k h'
      rw [hpa] at h1; cases h1
      rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h'] at h <;> cases h
    have htb : ∀ k, cb.vt ≠ .float k := by
      obtain ⟨_, _, _, h1, -, h⟩ := volConv_some hvi
      intro k h'
      rw [hpb] at h1; cases h1
      rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h'] at h <;> cases h
    have qa := (qrun_quiet a hpa' hpa hba).qconvN (dm := dm) (σ := σ) hka
    have qb := (qrun_quiet b hpb' hpb hbi).qconvN (dm := dm) (σ := σ) hki
    have hfc : fltConv ca.vt cb.vt = false := by
      cases h1 : ca.vt <;> cases h2 : cb.vt <;> first
        | rfl | exact absurd h1 (hta _) | exact absurd h2 (htb _)
    simp only [qrun, hpa, hpb, Option.map_some, Option.getD_some, hfc, Bool.false_eq_true, ↓reduceIte]
    cases op <;> first
      | (cases hop; done)
      | (dsimp only
         split
         · exact qb.qbin qa fun _ _ _ _ _ hM => hM.padd _ _ _
         · refine qa.qbin qb fun m M rd v w hM => ?_
           repeat' split
           all_goals first
             | rfl
             | exact hM.padd _ _ _
             | exact hM.pdiff _ _ _
             | simp_all [cmpOf])
  | .string _, h, _, _, _ | .sizeofE _, h, _, _, _ | .sizeofT _, h, _, _, _
  | .alignofT _, h, _, _, _ | .call .., h, _, _, _ | .postfix .., h, _, _, _
  | .prefix .., h, _, _, _ | .assign .., h, _, _, _ | .cond .., h, _, _, _
  | .comma .., h, _, _, _ | .trailing .., h, _, _, _ | .compound .., h, _, _, _ | .generic .., h, _, _, _
  | .const (.kw _), h, _, _, _
  | .const (.ident _), h, _, _, _ | .const (.float _), h, _, _, _
  | .const (.str ..), h, _, _, _ | .const (.punct _), h, _, _, _ => by
    simp [quietE] at h

/-- The structure that a bit-field `E.f` or `E->f` is a member of (`qbase`),
where `E` shows no side effect and has none: its evaluation changes nothing. -/
theorem qbase_quiet {e : Ast.Expr} {arrow : Bool} {f : String} (hp : pureE e = true) {ce : Cl}
    (hq : qty dm σ e = some ce) (hv : volBase arrow (volIn dm σ e) (some ce) = some false) :
    Quiet fun m => qbase dm σ m (.member e arrow f) := by
  cases arrow with
  | false => simpa only [qbase, Bool.false_eq_true, ↓reduceIte] using qrun_quiet e (pureE_quietE hp) hq hv
  | true =>
    simp only [qbase, ↓reduceIte]
    obtain ⟨c0, h1, h2, h3⟩ := volConv_false hv
    cases h2
    exact (qrun_quiet e (pureE_quietE hp) hq h1).qconv (by rw [hq]; exact h3)

/-- The elaborator gives for `E`, and for the pointer that the value of `E`
is, a core expression that may be evaluated twice or not, where `E` shows no side
effect, as `volIn` says (`elab_vol`). -/
theorem elab_free (hs : PSane dm) (hc : ctx.dm = dm) {N : Nat} (ih : ElabBelow dm σ ctx env N)
    {e : Ast.Expr} {n : Nat} (hn : n < N) (hp : pureE e = true) {s : Elab.St} {ce : Cl}
    (ha : PAgrees dm σ s ctx env) (hq : qty dm σ e = some ce) {b0 arrow : Bool}
    (hv : volBase arrow (volIn dm σ e) (some ce) = some b0) (v0 : EV) (s0 : Elab.St)
    (h : elabExpr n e s = .ok (v0, s0)) : (arrow = false → effectFree v0.e = !b0) ∧
      ∀ v1 s1, rval v0 s0 = .ok (v1, s1) → arrow = true → effectFree v1.e = !b0 :=
  volBase_res (elab_vol hs hc ih e n hn (pureE_quietE hp) ha hq · h) hq hv

/-- A core lvalue that names an object, or a member of one, is at a fixed
address. -/
theorem fixedLv_simple : ∀ {e : Expr}, simpleLv e = true → fixedLv e = true
  | .var _, _ => rfl
  | .member e _ _ _, h => by simpa only [fixedLv] using fixedLv_simple (e := e) (by simpa only [simpleLv] using h)

/-- **What the elaborator gives for a bit-field that is assigned to** (`bfL`,
§6.5.16p2): a bit-field of a core lvalue of its structure, which evaluates as
`qbase` says. Its address is fixed where the program names the object (`bfBase`),
whose evaluation is then without effects, and the elaborator has the object for it
elsewhere. -/
theorem elab_bfL (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} (ih : ElabBelow dm σ ctx env (n + 1))
    {l : Ast.Expr} {b : BitF} {s s1 : Elab.St} {v : EV} (ha : PAgrees dm σ s ctx env)
    (hb : bfL dm σ l = some b) (he : elabExpr n l s = .ok (v, s1)) :
    ∃ vb k tag rn tr c o, PKeeps s s1 ∧ v = bitEV vb k tag rn c b o ∧
      memberOffset? σ.tags k tag rn = some (b.off, tr) ∧
      QL dm ctx env (.member vb.e k tag rn) (qoff dm b.off fun m => qbase dm σ m l) ∧
      vb.volatile = false ∧
      (bfBase l = true → o = none ∧ fixedLv vb.e = true ∧ effectFree vb.e = true ∧ Quiet (fun m => qbase dm σ m l) ∧
        qty dm σ l = some (.rv (.int (bfKind dm b.kind b.width))) ∧
        ∀ m v m' fp, qrun dm σ m l = .ok (v, m', fp) → m' = m) ∧
      (bfBase l = true ∨ (placePtr σ).isSome = true) ∧
      (∀ t q, qty dm σ l ≠ some (.lv t q)) ∧
      0 < b.width ∧ b.width ≤ dm.width b.kind ∧
      b.bit % 8 + b.width ≤ dm.width .ullong ∧
      ((b.bit / 8 + bfCount b.bit b.width : Nat) : Int) ≤ dm.maxValue (pdKind dm) := by
  obtain ⟨e, arrow, f, ce, k, tag, q, rfl, hq, hv, hbase, -, hqv, hbf, hpl⟩ := bfL_some hb
  obtain ⟨bf, tb, -, -, -, -, -, -, -, hw0, hwk, hsw, hj⟩ := bfOf_some hbf
  cases n with
  | zero => rw [elabExpr] at he; exact absurd he err_ok
  | succ n =>
  obtain ⟨vb, rn, tr, k1, rfl, hrn, evb, h2, h3, -, h5⟩ := elab_bfLv hs hc ha hq
    (fun v0 s0 h => ih e n (by omega) ha hq h) hbase hqv hbf
    (fun _ hp hv => elab_free hs hc ih (by omega) hp ha hq hv) he
  have hfix : bfBase (.member e arrow f) = true → fixedLv vb.e = true := fun hb => by
    cases arrow with
    | true => simp [bfBase] at hb
    | false =>
      obtain ⟨v0, s0, h0, e0⟩ := h5 rfl
      cases ce with
      | rv => simp [Cl.base] at hbase
      | lv t q0 =>
        simp only [Cl.base, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbase
        obtain ⟨rfl, rfl⟩ := hbase
        simp only [bfBase] at hb
        rw [e0]
        exact fixedLv_simple (elab_simple hs hc e n hb ha (qty_bfBase e hb hq hqv rfl).1 h0)
  have hqty : ∀ t q, qty dm σ (.member e arrow f) ≠ some (.lv t q) := by
    intro t q'
    simp only [qty, hq, hbase, bfOf_member hbf, hbf, bfOfV_none hbf hqv]
    split <;> simp
  refine ⟨vb, k, tag, rn, tr, _, _, k1, rfl, hrn, QL.member hc (memberOffset_ext ha.ctenv hrn) evb,
    h2, fun hb => ?_, hpl, hqty, hw0, hwk, hsw, hj⟩
  have hp : pureE e = true := by
    have := bfBase_pureE _ hb
    simpa [pureE] using this
  obtain rfl : arrow = false := by cases arrow <;> simp_all [bfBase]
  have hv0 : volBase false (volIn dm σ e) (some ce) = some false := by
    exact volIn_bfStr hb hq hbase
  have hty : qty dm σ (.member e false f) = some (.rv (.int (bfKind dm b.kind b.width))) := by
    simp [qty, hq, hbase, bfOf_member hbf, hbf, bfOfV_none hbf hqv, bfDir, hp, hv0, hqv]
  have hfr := h3 _ hp hv0
  exact ⟨by simp [hp, hfr], hfix hb, hfr, qbase_quiet hp hq hv0, hty, fun m v m' fp h =>
    (qrun_quiet (.member e false f) (by simpa [quietE] using pureE_quietE hp) hty
      (by rw [volIn_memV (by simp [bfMemV, hq, hbase, bfOfV_none hbf hqv]), hq]; exact hv0) m v m' fp h).1⟩

/-- The value of a bit-field that is assigned to is a number. -/
theorem bfL_int {l : Ast.Expr} {b : BitF} (hb : bfL dm σ l = some b) (hbb : bfBase l = true) (m : Mem) (v : SV) (m' : Mem) (fp : BFoot)
    (h : qrun dm σ m l = .ok (v, m', fp)) : ∃ x, v = .int x := by
  obtain ⟨e, arrow, f, ce, k, tag, q, rfl, hq, -, hbase, -, hqv, hbf, -⟩ := bfL_some hb
  have hbv : bfMemV dm σ e arrow f = none := by simp [bfMemV, hq, hbase, bfOfV_none hbf hqv]
  have hbm : bfMem dm σ e arrow f = some b := by simp [bfMem, hq, hbase, hbf]
  have hp : pureE e = true := by simpa [pureE] using bfBase_pureE _ hbb
  obtain rfl : arrow = false := by cases arrow <;> simp_all [bfBase]
  have hv0 : volBase false (volIn dm σ e) (some ce) = some false := by
    exact volIn_bfStr hbb hq hbase
  simp only [qrun, hq, hbm, hbv, bfDir, hp, hv0, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] at h
  obtain ⟨_, -, h⟩ := qbind_ok.1 h
  obtain ⟨x, -, h⟩ := qbind_ok.1 h
  cases h
  exact ⟨x, rfl⟩

/-- **Reading a bit-field** (§6.3.2.1p2, §6.3.1.1p2): the elaborator's value of
it (`Elab.rval`, which keeps its state) is the value the surface semantics
gives, of the promoted type. -/
theorem elab_bfRead (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} (ih : ElabBelow dm σ ctx env (n + 1))
    {e : Ast.Expr} {arrow : Bool} {f : String} {s s1 : Elab.St} {v : EV} {ce : Cl} {k : CompositeKind}
    {tag : String} {q : Qual} {b : BitF} (ha : PAgrees dm σ s ctx env) (hq : qty dm σ e = some ce)
    (hok : (bfDir e (volBase arrow (volIn dm σ e) (some ce)) || (!pureE e || (volBase arrow (volIn dm σ e) (some ce)).isSome) && (placePtr σ).isSome) = true)
    (hbase : ce.base arrow = some (.composite k tag, q)) (hqv : q.volatile = false)
    (hbf : bfOf dm σ k tag f = some b) (he : elabExpr (n + 1) (.member e arrow f) s = .ok (v, s1)) :
    BfRes dm σ ctx env (.member e arrow f) s v s1 (.rv (.int (bfKind dm b.kind b.width))) := by
  obtain ⟨bf, -, -, -, -, -, -, -, -, hw0, hwk, hsw, hj⟩ := bfOf_some hbf
  have hkind := bitKind_bfKind dm b.kind b.width
  obtain ⟨vb, rn, tr, k1, rfl, hrn, evb, h2, h3, -⟩ := elab_bfLv hs hc ha hq
    (fun v0 s0 h => ih e n (by omega) ha hq h) hbase hqv hbf
    (fun _ hp hv => elab_free hs hc ih (by omega) hp ha hq hv) he
  have hbm : bfMem dm σ e arrow f = some b := by simp [bfMem, hq, hbase, hbf]
  have hbv : bfMemV dm σ e arrow f = none := by simp [bfMemV, hq, hbase, bfOfV_none hbf hqv]
  have hl := QL.member hc (memberOffset_ext ha.ctenv hrn) evb
  cases hd : bfDir e (volBase arrow (volIn dm σ e) (some ce)) with
  | true =>
    have hd' := hd
    simp only [bfDir, Bool.and_eq_true, beq_iff_eq] at hd'
    obtain ⟨hp, hv⟩ := hd'
    have hfr : effectFree vb.e = true := h3 _ hp hv
    simp only [hp, hfr, Bool.and_self, ↓reduceIte]
    refine ⟨rfl, _, rfl, k1, bitRV dm (.member vb.e k tag rn) b, rval_bitEV (ha.keep k1).dm hfr h2 hkind,
      rfl, rfl, rfl, rfl, ?_⟩
    have h := QR.bfGet hs hc (qbase_quiet (f := f) hp hq hv) hl hw0 hwk hsw hj
    rw [hkind] at h
    refine h.mono fun m _ w m' fp hw => ⟨fp, ?_⟩
    simp only [qrun, hq, hbm, hbv, hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hw
    unfold qbfGet
    cases arrow <;> simpa only [qbase, hq, Bool.false_eq_true, ↓reduceIte] using hw
  | false =>
    simp only [hd, Bool.false_or, Bool.and_eq_true] at hok
    obtain ⟨hor, hok⟩ := hok
    have hnd : (pureE e && effectFree vb.e) = false := by
      cases hp : pureE e with
      | false => rfl
      | true =>
        simp only [hp, Bool.not_true, Bool.false_or, Option.isSome_iff_exists] at hor
        obtain ⟨b0, hv⟩ := hor
        rw [h3 b0 hp hv]
        cases b0 with
        | true => rfl
        | false => simp [bfDir, hp, hv] at hd
    simp only [hnd, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨pc, pp, hpp, hbp, hplace⟩ := bitPlace_place (ha.keep k1) (pn := placeName) hok
      (l := bitEV vb k tag rn (σ.cq k tag f).const b (some e)) h2
    replace hpp : placePtr σ = some pp := hpp
    refine ⟨rfl, _, rfl, k1, _, rval_bitEVP (ha.keep k1).dm hkind (hbp _ (.inl rfl)), rfl, rfl, rfl, rfl, ?_⟩
    have h := QR.bfGetP hs hc hplace hl hw0 hwk hsw hj
    rw [hkind] at h
    refine h.mono fun m _ w m' fp hw => ⟨fp, ?_⟩
    simp only [qrun, hq, hbm, hbv, hd, Bool.not_false, ↓reduceIte, hpp] at hw
    cases arrow <;> simpa only [qbase, hq, Bool.false_eq_true, ↓reduceIte] using hw

/-- `qrun_quiet` for the value of an expression. -/
theorem qval_quiet {e : Ast.Expr} (hq : quietE e = true)
    (hv : volConv (volIn dm σ e) (qty dm σ e) = some false) : Quiet fun m => qval dm σ m e := by
  obtain ⟨c, h1, h2, h3⟩ := volConv_false hv
  exact (qrun_quiet e hq h2 h1).qconv (by rw [h2]; exact h3)

/-- The memory after the conversion of an operand reads as the one before,
at an object that was there: only dead objects are new (`fpRun_mem`). -/
theorem fpConv_read {st : FpStore} {t vt : CType} {r : Mem → Except Err (SV × Mem × BFoot)} {m m' : Mem}
    {w : SV} {fp : BFoot} (hr : ∀ v m1 f, r m = .ok (v, m1, f) → m1 = m)
    (h : fpConv dm st t vt r m = .ok (w, m', fp))
    {p : Pointer} {k : IntKind} (hp : ∀ id, p.prov = .alloc id → id < m.allocs.length) :
    readInt dm m' k p = readInt dm m k p := by
  obtain ⟨v1, m1, h1, h2⟩ := fpConv_ok h
  obtain rfl := hr _ _ _ h1
  rcases h2 with ⟨-, -, rfl⟩ | ⟨o, x, -, h2, -⟩
  · rfl
  · unfold readInt; rw [(fpRun_check h2 hp _ _).2]

theorem qnum_sub {r r' : Mem → Except Err (SV × Mem × BFoot)} {m : Mem}
    {x : SV × Mem × BFoot} (hr : ∀ y, r m = .ok y → r' m = .ok y) (h : qnum r m = .ok x) : qnum r' m = .ok x := by
  obtain ⟨w, m', f⟩ := x
  obtain ⟨v, h1, h2⟩ := qnum_ok h
  exact qnum_of (hr _ h1) h2

theorem fpConv_sub {st : FpStore} {t vt : CType} {r r' : Mem → Except Err (SV × Mem × BFoot)} {m : Mem}
    {x : SV × Mem × BFoot} (hr : ∀ y, r m = .ok y → r' m = .ok y) (h : fpConv dm st t vt r m = .ok x) :
    fpConv dm st t vt r' m = .ok x := by
  obtain ⟨y, h1, h⟩ := qbind_ok.1 h
  exact qbind_ok.2 ⟨y, hr _ h1, h⟩

/-- A store is into an object of the memory. -/
theorem writeInt_alloc {m m' : Mem} {k : IntKind} {p : Pointer} {z : Int} (h : writeInt dm m k p z = .ok m') :
    ∀ id, p.prov = .alloc id → id < m'.allocs.length := by
  intro id hid
  unfold writeInt at h
  obtain ⟨id', off, a, hc, ha, -, rfl⟩ := storeBytes_ok h
  obtain ⟨-, -, hp, -⟩ := Mem.check_some hc
  rw [hid] at hp
  cases hp
  simpa using (List.getElem?_eq_some_iff.1 ha).1

/-- What an evaluation of an operation on two operands takes from them. -/
theorem fpBin_congr {st s1 s2 : FpStore} {k : FloatKind} {op : Nat → Nat → FOp} {t1 t2 : CType}
    {r1 r2 r1' r2' : Mem → Except Err (SV × Mem × BFoot)} {m : Mem} {x : SV × Mem × BFoot}
    (h1 : r1' m = r1 m) (h2 : ∀ v m1 f, fpConv dm s1 (.float k) t1 r1 m = .ok (v, m1, f) → r2' m1 = r2 m1)
    (h : fpBin dm st s1 s2 k op t1 t2 r1 r2 m = .ok x) : fpBin dm st s1 s2 k op t1 t2 r1' r2' m = .ok x := by
  have e1 : fpConv dm s1 (.float k) t1 r1' m = fpConv dm s1 (.float k) t1 r1 m := by
    unfold fpConv; rw [h1]
  unfold fpBin at h ⊢
  rw [e1]
  cases hc : fpConv dm s1 (.float k) t1 r1 m with
  | error e => rw [hc] at h; cases h
  | ok y =>
    obtain ⟨v1, m1, f1⟩ := y
    rw [hc] at h
    have e2 : fpConv dm s2 (.float k) t2 r2' m1 = fpConv dm s2 (.float k) t2 r2 m1 := by
      unfold fpConv; rw [h2 _ _ _ hc]
    simp only [bind, Except.bind] at h ⊢
    rw [e2]; exact h

/-- The elaborator's own object (`Elab.scratchVar`), where it is in scope. -/
theorem scratchVar_ok {s s' : Elab.St} {ps : Pointer} {tmp : Ident} (ha : PAgrees dm σ s ctx env)
    (hps : scratchPtr σ = some ps) (h : scratchVar s = .ok (tmp, s')) :
    s' = s ∧ (env.lookup tmp <|> ctx.globals.lookup tmp) = some ps := by
  obtain ⟨core, qt, st, hfind, -, -, -, hcore⟩ := ha.obj _ _ _ _ (scratchPtr_ids hps)
  unfold scratchVar at h
  simp only [lookupId, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    Except.pure, Except.bind, scratchName] at h
  rw [show s.ids.findSome? (·.lookup ".scratch") = some (.var core qt st) from hfind] at h
  cases h; exact ⟨rfl, hcore⟩

/-- The value of a core lvalue of an arithmetic type (§6.3.2.1p2). -/
theorem QR.loadLv (hs : PSane dm) (hc : ctx.dm = dm) {t : CType} (hot : objTy σ.tags t = true) (ht : ArithTy t)
    {lve : Expr} {r : Mem → Except Err (SV × Mem × BFoot)} (h : QL dm ctx env lve r) :
    QR dm ctx env (.load t lve) t fun m => r m >>= qconv dm σ (some (.lv t {})) := by
  have key : ∀ {g : Mem → SV → Except UB SV}, (∀ m v, lconv dm σ m (some (.lv t {})) v = g m v) →
      ∀ m v m' fp, (r m >>= qconv dm σ (some (.lv t {}))) = .ok (v, m', fp) → ∃ fp', qmap r g m = .ok (v, m', fp') := by
    intro g hg m v m' fp hv
    obtain ⟨⟨p, m1, f1⟩, h1, hv⟩ := qbind_ok.1 hv
    rw [qconv_none dm σ (vty_none rfl)] at hv
    obtain ⟨w, h2, hv⟩ := qbind_ok.1 hv
    cases hv
    exact ⟨f1, qmap_of h1 (by rw [← hg]; exact lift_eq_ok.1 h2)⟩
  rcases ht with ⟨k, rfl⟩ | ⟨k, rfl, hk⟩
  · refine (QR.load_int hs.sane hc h).mono fun m _ v m' fp hv => key (g := fun m v => readSV dm m k v.toPtr) (fun m v => ?_) m v m' fp hv
    simp only [lconv, Bool.false_eq_true, ↓reduceIte]
  · exact (QR.load_flt hs hc hk h).mono fun m _ v m' fp hv => key (fun _ _ => rfl) m v m' fp hv

/-- A volatile object of arithmetic type that is no `long double` is one the implementation accesses once. -/
theorem fltRepr_vol {t : CType} {vq : Bool} (ht : ArithTy t) (h : ldVol t vq = false) :
    vq = true → (fltRepr t).isSome = true := by
  rintro rfl
  rcases ht with ⟨k, rfl⟩ | ⟨k, rfl, -⟩
  · rfl
  · cases k <;> first | rfl | cases h

/-- A volatile object of arithmetic type that the implementation does not access once is a `long double`. -/
theorem ldVol_isNone {t : CType} {vq : Bool} (ht : ArithTy t) : (vq && (fltRepr t).isNone) = ldVol t vq := by
  rcases ht with ⟨k, rfl⟩ | ⟨k, rfl, -⟩
  · cases vq <;> rfl
  · cases k <;> cases vq <;> rfl

theorem ldVol_repr {t : CType} {vq : Bool} (h : vq = true → (fltRepr t).isSome = true) : ldVol t vq = false := by
  cases hl : ldVol t vq with
  | false => rfl
  | true => obtain ⟨rfl, rfl⟩ := ldVol_some hl; cases h rfl

/-- `QR.loadLv` for an object that is volatile if `vq`, where the elaborator accesses it as
such (`Elab.accLoad`). -/
theorem QR.accLoad (hs : PSane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) {t : CType} {vq : Bool} (hot : objTy σ.tags t = true)
    (ht : ArithTy t) (hv0 : vq = true → (fltRepr t).isSome = true)
    {lve : Expr} {r : Mem → Except Err (SV × Mem × BFoot)} (h : QL dm ctx env lve r) :
    QR dm ctx env (Elab.accLoad vq t lve) t fun m => r m >>= qconv dm σ (some (.lv t ⟨false, vq⟩)) := by
  cases vq with
  | false => exact QR.loadLv hs hc hot ht h
  | true =>
    obtain ⟨rk, hrk⟩ := Option.isSome_iff_exists.1 (hv0 rfl)
    cases t with
    | int k =>
      cases hrk
      refine (QR.vload hs.sane hc hdv h).mono fun m _ v m' fp hv => ?_
      obtain ⟨⟨p, m1, f1⟩, h1, hv⟩ := qbind_ok.1 hv
      obtain ⟨h2, rfl⟩ := qconv_nld (by rintro _ _ ⟨⟩; exact ldVol_repr hv0) hv
      exact ⟨f1, vloadRun_of (σ := σ) h1 h2⟩
    | float k =>
      have hk : Elab.Fp.repr k = some rk := hrk
      simp only [Elab.accLoad, hrk]
      refine (QR.vloadF hs hc hk h).mono fun m _ v m' fp hv => ?_
      obtain ⟨⟨p, m1, f1⟩, h1, hv⟩ := qbind_ok.1 hv
      obtain ⟨h2, rfl⟩ := qconv_nld (by rintro _ _ ⟨⟩; exact ldVol_repr hv0) hv
      exact ⟨f1, vloadFRun_of (σ := σ) hk h1 h2⟩
    | _ => cases hrk

/-- A value of the type `k` converted to `k` is itself. -/
theorem Fits.conv (hs : Sane dm) {k : IntKind} {v : SV} (h : Fits dm (.int k) v) : v.conv dm k = v := by
  cases v with
  | int x => exact congrArg SV.int (dm.convert_of_inRange _ _ (hs.width _) h)
  | byte x t => exact congrArg (SV.byte · t) (dm.convert_of_inRange _ _ (hs.width _) h.2)
  | _ => cases h

/-- A volatile write of the core language (§6.7.3p7), to an object of the
memory or a register of a device, of a value `v` of the type of the object, is the store `vasgn`, one
access. A register is no object, so there the memory only gets the access. -/
theorem volatileStore_ok (hs : Sane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) {k : IntKind} {m m' : Mem}
    {p : Pointer} {v w : SV} (hf : Fits dm (.int k) v) (h : vasgn dm σ k m p v = .ok (w, m')) :
    w = v ∧ volatileStore ctx k p (toVal (.int k) v) m = .ok (toVal (.int k) v, m') ∧
      ∃ m1 e, (m1 = m ∨ writeSV dm m k p v = .ok m1) ∧ m' = emitEv m1 e := by
  unfold vasgn vput at h
  rw [hf.conv hs] at h
  obtain ⟨n, hn, h⟩ := mbind_ok.1 h
  obtain ⟨m2, h1, h⟩ := mbind_ok.1 h
  obtain ⟨m1, hw, h1⟩ := mbind_ok.1 h1
  cases h
  cases h1
  obtain ⟨x, rfl, hx, hr, hnum, hk⟩ := hf.num hn
  have has : asIntFor k (toVal (.int k) v) m = .ok (x, m) := by
    cases hc : k.isChar with
    | true => simp only [asIntFor, hc, ↓reduceIte]; exact Compiler.Kit.asInt_num hnum m
    | false => rw [hk hc, Compiler.Kit.asIntFor_int]; rfl
  have hcv : dm.convert k x = x := dm.convert_of_inRange _ _ (hs.width _) hr
  have htag : convTag k x (toVal (.int k) v) = toVal (.int k) v := by
    cases v with
    | int y => cases hx; rfl
    | byte y t => cases hx; rfl
    | _ => cases hf
  unfold writeVol at hw
  split at hw
  · -- a register
    rename_i hd
    unfold devAt at hd
    simp only [Bool.and_eq_true] at hd
    have hd' : isDeviceAccess ctx p (dm.sizeOf k) = true := by
      simp only [isDeviceAccess, hc, (hdv _ _ hd.2).1, Bool.and_true, hd.1]
    split at hw
    · cases hw
    rename_i hal
    have hal' : p.addr % dm.sizeOf k = 0 := by simpa using hal
    cases hw
    refine ⟨rfl, ?_, m, _, .inl rfl, rfl⟩
    unfold volatileStore
    ev_simp [Interp.sizeAlignOf, sizeAlign, hc, hd', hal', has, hcv, htag, hx, emit, emitAccess, emitEv, modify,
      modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  · refine ⟨rfl, ?_, m1, _, .inr hw, rfl⟩
    have hst := storeVal_sv (ctx := ctx) hc hf hw
    have hd : isDeviceAccess ctx p (dm.sizeOf k) = false := by
      have : ∃ bs, m.storeBytes p bs (dm.sizeOf k) = .ok m1 := by
        cases v with
        | int x => exact ⟨_, hw⟩
        | byte x t => exact ⟨_, hw⟩
        | _ => cases hf
      obtain ⟨bs, this⟩ := this
      obtain ⟨id, off, a, hck, -⟩ := storeBytes_ok this
      obtain ⟨-, -, hp, -⟩ := Mem.check_some hck
      simp [isDeviceAccess, hp]
    unfold volatileStore
    ev_simp [Interp.sizeAlignOf, sizeAlign, hc, hd, has, hcv, htag, hst, hx, emit, emitAccess, emitEv, modify,
      modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- A volatile store of the core language: a simple assignment to a volatile
object (§6.5.16.1p2, §6.7.3p7), of a value converted to its type. -/
theorem QR.vstore (hs : Sane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) {k : IntKind} {ce1 ce2 : Expr}
    {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} (h1 : QL dm ctx env ce1 r1)
    (h2 : QR dm ctx env ce2 (.int k) r2) :
    QR dm ctx env (.vstore (.int k) ce1 ce2) (.int k) (qstore dm σ (.int k) false r1 r2 (vasgn dm σ k)) := by
  refine QR.stepA (fun f m => by rw [evalRv]) h1 h2 fun q v w m2 m3 hm2 hfv hr => ?_
  obtain ⟨rfl, h3, m1, e, hw, rfl⟩ := volatileStore_ok (ctx := ctx) hs hc hdv hfv hr
  refine ⟨?_, hfv, by simp only [act, volatileWrite, h3]⟩
  refine Small.emit ?_ _
  rcases hw with rfl | hw
  · exact hm2
  cases w with
  | int x => exact hm2.store hw
  | byte x t => exact hm2.store hw
  | _ => cases hfv

/-- The core stores a floating object as the integer of its encoding. -/
theorem storeVal_fltI (hs : PSane dm) (hc : ctx.dm = dm) {k : FloatKind} {rk : IntKind}
    (hk : Elab.Fp.repr k = some rk) {m m' : Mem} {p : Pointer} {b : Nat} (hb : b < 2 ^ (8 * fltSize k))
    (h : m.storeBytes p (Mem.encodeInt (fltSize k) b) (fltSize k) = .ok m') :
    storeVal ctx (.int rk) p (.int rk b) m = .ok ((), m') ∧ dm.convert rk b = b := by
  have h1 := storeVal_flt (ctx := ctx) hs hc (k := k) (by cases k <;> first | rfl | cases hk) hb h
  obtain ⟨c1, c2⟩ := convert_enc hs hb
  refine ⟨?_, by cases k <;> cases hk <;> first | exact c1 rfl | exact c2 rfl⟩
  rw [← h1]
  cases k <;> cases hk <;>
    simp [Interp.storeVal, Interp.sizeAlignOf, sizeAlign, hc, DataModel.sizeOf, hs.i32, hs.i64, fltVal]

/-- As `QR.vstore`, for a volatile object of floating type, which is accessed by the integer
of its encoding. -/
theorem QR.vstoreF (hs : PSane dm) (hc : ctx.dm = dm) {k : FloatKind} {rk : IntKind}
    (hk : Elab.Fp.repr k = some rk) {ce1 ce2 : Expr}
    {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} (h1 : QL dm ctx env ce1 r1)
    (h2 : QR dm ctx env ce2 (.float k) r2) :
    QR dm ctx env (.vstore (.int rk) ce1 ce2) (.float k)
      (qstore dm σ (.float k) false r1 r2 (vasgnP dm σ (.float k))) := by
  refine QR.stepA (fun f m => by rw [evalRv]) h1 h2 fun a v w m2 m3 hm2 hfv hr => ?_
  obtain ⟨m4, hm4, hr⟩ := mbind_ok.1 hr
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨b, rfl, hb⟩ := hfv.flt
  simp only [pstore, SV.toBits] at hm4
  obtain ⟨h3, h4⟩ := storeVal_fltI (ctx := ctx) hs hc hk hb hm4
  have hsz : dm.sizeOf rk = fltSize k := by
    cases k <;> cases hk <;> simp [DataModel.sizeOf, hs.i32, hs.i64, fltSize]
  have hv : fltVal k b = .int rk b := by cases k <;> cases hk <;> rfl
  have hch : rk.isChar = false := by cases k <;> cases hk <;> rfl
  have hd : isDeviceAccess ctx a (fltSize k) = false := by
    obtain ⟨id, off, al, hck, -⟩ := storeBytes_ok hm4
    obtain ⟨-, -, hp, -⟩ := Mem.check_some hck
    simp [isDeviceAccess, hp]
  refine ⟨Small.emit (hm2.store hm4) _, ⟨rfl, hb⟩, ?_⟩
  ev_simp [act, volatileWrite, volatileStore, asIntFor, hch, asPromInt, toVal, SV.toBits, hv, h4, convTag, hd, hsz, h3, hc,
    Interp.sizeAlignOf, sizeAlign, vsize, vseen, emit, emitAccess, emitEv, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- The store of an assignment to an object of arithmetic type, as the elaborator makes it (`Elab.accStore`). -/
theorem QR.accStore (hs : PSane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) {t tr : CType} {vq : Bool} (hot : objTy σ.tags t = true)
    (hfc : fltConv t tr = true) (hv : vq = true → (fltRepr t).isSome = true) {ce1 ce2 : Expr}
    {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} (h1 : QL dm ctx env ce1 r1) (h2 : QR dm ctx env ce2 t r2) :
    QR dm ctx env (Elab.accStore vq t ce1 ce2) t (qstore dm σ t false r1 r2 (fput dm σ vq t)) := by
  cases vq with
  | false =>
    cases t with
    | int k =>
      have e : fput dm σ false (.int k) = fun m2 p v => (do
          let m' ← pstore dm σ m2 (.int k) p (Sem.argConv dm (.int k) v)
          let w ← lconv dm σ m' (some (.lv (.int k) {})) (.ptr p)
          pure (w, m')) := by funext m p v; simp [fput, Sem.argConv]
      refine (QR.assign_int (σ := σ) hs.sane hc h1 (h2.argConv hs)).mono fun m _ w m' fp hx => ⟨fp, ?_⟩
      rw [e] at hx
      simpa [qstore_qmap, argConv, SV.toInt_int] using hx
    | float k => exact QR.assign_flt hs hc hot h1 h2
    | _ => cases hfc
  | true =>
    obtain ⟨rk, hrk⟩ := Option.isSome_iff_exists.1 (hv rfl)
    cases t with
    | int k =>
      cases hrk
      exact QR.vstore hs.sane hc hdv h1 h2
    | float k =>
      have hk : Elab.Fp.repr k = some rk := hrk
      simp only [Elab.accStore, hrk]
      exact QR.vstoreF hs hc hk h1 h2
    | _ => cases hrk

/-- An integer is read from an object of the memory. -/
theorem readInt_alloc {m : Mem} {k : IntKind} {p : Pointer} {x : Int} (h : readInt dm m k p = .ok x) :
    ∀ id, p.prov = .alloc id → id < m.allocs.length := by
  intro id hid
  unfold readInt Mem.loadBytes at h
  obtain ⟨bs, h1, -⟩ := mbind_ok.1 h
  obtain ⟨⟨id', off⟩, h2, -⟩ := mbind_ok.1 h1
  obtain ⟨a, ha, hp, -⟩ := Mem.check_some h2
  rw [hid] at hp
  cases hp
  exact (List.getElem?_eq_some_iff.1 ha).1

theorem widePtr_ids {σ : PEnv} {ps : Pointer} (h : widePtr σ = some ps) :
    σ.ids wideName = some (.obj (.float .longDouble) {} ps) := by
  unfold widePtr at h
  split at h
  · rename_i p hp; cases h; exact hp
  · cases h

/-- What `st` stores and `rd` reads is a value of the floating type `k` in the
elaborator's own object at `ps` (`stash`, `unstash`). -/
structure Stashes (dm : DataModel) (ctx : Ctx Stmt) (env : C.Env) (k : FloatKind) (ps : Pointer)
    (st : Expr → Expr) (rd : Expr) : Prop where
  read : ∀ {b : Nat}, b < 2 ^ (8 * fltSize k) → ∀ fr : BFoot, QR dm ctx env rd (.float k) (fun m => do
    let z ← lift (unstash dm k m ps)
    if z = (b : Int) then pure (.flt k b, m, fr) else throw .unseq)
  keep : ∀ {y : Expr} {b N0 : Nat} {m m1 m2 : Mem}, Small dm ctx m → Small dm ctx m1 → b < 2 ^ (8 * fltSize k) →
    (∀ f, N0 ≤ f → evalRv ctx env f y m = .ok (fltVal k b, m1)) → stash dm k m1 ps b = .ok m2 →
    Small dm ctx m2 ∧ unstash dm k m2 ps = .ok (b : Int) ∧
      ∃ w N, ∀ f, N ≤ f → evalRv ctx env f (st y) m = .ok (w, m2)

/-- A value of type `long double` in the elaborator's object for one (`wideName`). -/
theorem wide_stashes (hs : PSane dm) (hc : ctx.dm = dm) {c : Ident} {ps : Pointer}
    (hcore : (env.lookup c <|> ctx.globals.lookup c) = some ps) :
    Stashes dm ctx env .longDouble ps (fun y => .assign (.float .longDouble) (.var c) y) (.load (.float .longDouble) (.var c)) := by
  refine ⟨?_, ?_⟩
  · intro b hb fr
    refine (QR.load_flt hs hc (k := .longDouble) rfl (QL.var hcore)).mono fun m _ v m' fp hv => ?_
    obtain ⟨z, hz, hv⟩ := qbind_ok'.1 hv
    split at hv
    rotate_left
    · cases hv
    rename_i hzb
    cases hv
    replace hz := lift_eq_ok.1 hz
    simp only [unstash, ↓reduceIte] at hz
    cases hr : readFlt m .longDouble ps with
    | error _ => rw [hr] at hz; cases hz
    | ok n =>
      rw [hr] at hz
      cases hz
      obtain rfl : n = b := by exact Int.ofNat.inj hzb
      exact ⟨{}, qmap_of rfl (by simp only [SV.toPtr, hr]; rfl)⟩
  · intro y b N0 m m1 m2 hm hm1 hb hN0 hw
    simp only [stash, unstash, ↓reduceIte] at hw ⊢
    have hr : readFlt m2 .longDouble ps = .ok b := by
      unfold readFlt
      have h1 := Mem.load_store_same hm1.2.2.1 hw
      rw [encodeInt_length] at h1
      rw [show fltSize .longDouble = 16 from rfl, h1]
      exact decodeFlt_enc (k := .longDouble) hb
    refine ⟨hm1.store hw, by rw [hr]; rfl, fltVal .longDouble b, ?_⟩
    obtain ⟨NV, hNV⟩ := LEv.var (dm := dm) (ctx := ctx) (env := env) hcore
    refine ⟨max NV N0 + 1, fun f hf => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨pv, hpv, hlv⟩ := hNV g (by omega) m hm _ rfl
    cases hpv
    rw [evalRv]
    simp only [bind, StateT.bind, hlv, Except.bind, hN0 g (by omega)]
    unfold Interp.assignVal
    simp only [bind, StateT.bind, storeVal_flt (ctx := ctx) hs hc (k := .longDouble) rfl hb hw, Except.bind,
      (loadVal_flt (ctx := ctx) hs hc (k := .longDouble) rfl hr).1]
    unfold act
    simp only [StateT.bind, storeVal_flt (ctx := ctx) hs hc (k := .longDouble) rfl hb hw, bind, Except.bind,
      (loadVal_flt (ctx := ctx) hs hc (k := .longDouble) rfl hr).1]
/-- The value of a floating type fits in the elaborator's own object. -/
theorem fltSize_lt {K : FloatKind} {ik : IntKind} (hk : Elab.Fp.repr K = some ik) {b : Nat} (hb : b < 2 ^ (8 * fltSize K)) :
    b < 2 ^ 64 := by
  cases K <;> first | (cases hk; done) | (simp only [fltSize] at hb; omega)

/-- The elaborator's own objects for the values of floating types
(`Elab.stashF`), where they are in scope (`stashPtr`). -/
theorem stashF_ok (hs : PSane dm) (hc : ctx.dm = dm) {s s' : Elab.St} (ha : PAgrees dm σ s ctx env) {k : FloatKind}
    {ps : Pointer} (hps : stashPtr σ k = some ps) {res : Option ((Expr → Expr) × Expr)}
    (h : stashF k s = .ok (res, s')) :
    s' = s ∧ ∃ st rd, res = some (st, rd) ∧ Stashes dm ctx env k ps st rd := by
  have key : ∀ {ik : IntKind}, Elab.Fp.repr k = some ik → s' = s ∧ ∃ st rd, res = some (st, rd) ∧ Stashes dm ctx env k ps st rd := by
    intro ik hik
    have hkl : k ≠ .longDouble := by rintro rfl; cases hik
    rw [stashPtr, if_neg hkl] at hps
    unfold stashF at h
    simp only [hik] at h
    obtain ⟨tmp, s1, h1, h2⟩ := st_bind_ok.1 h
    clear h
    obtain ⟨rfl, hcore⟩ := scratchVar_ok ha hps h1
    cases h2
    refine ⟨rfl, _, _, rfl, ?_, ?_⟩
    · intro b hb fr
      have := QR.stashedF hs hc hcore hik fr hb
      simpa only [unstash, if_neg hkl, stashedEV] using this
    · intro y b N0 m m1 m2 hm hm1 hb hN0 hw
      simp only [stash, unstash, if_neg hkl] at hw ⊢
      have hz := readInt_kept hs hm1.2.2.1 (fltSize_lt hik hb) hw
      have hNy : ∀ f, N0 ≤ f → evalRv ctx env f y m = .ok (.int ik (b : Int), m1) := fun f hf => by
        rw [hN0 f hf]; cases k <;> cases hik <;> rfl
      have hwy : writeInt dm m1 .ullong ps (dm.convert .ullong (b : Int)) = .ok m2 := by
        rw [dm.convert_of_inRange _ _ (hs.sane.width _) (readInt_inRange hs.sane hz)]; exact hw
      exact ⟨hm1.storeW hw, hz, _, evalRv_stashExpr hs.sane hc hcore hm hm1.2.2.1 rfl (fun _ => rfl) hNy hwy hz⟩
  cases k with
  | float => exact key rfl
  | double => exact key rfl
  | longDouble =>
    rw [stashPtr, if_pos rfl] at hps
    obtain ⟨c, qt, stc, hfind, -, -, -, hcore⟩ := ha.obj _ _ _ _ (widePtr_ids hps)
    unfold stashF at h
    simp only [show Elab.Fp.repr .longDouble = none from rfl] at h
    obtain ⟨o, s1, h1, h⟩ := st_bind_ok.1 h
    have h1' : o = some (.var c qt stc) ∧ s1 = s := by
      simp only [lookupId, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
        Except.pure, Except.bind] at h1
      rw [hfind] at h1
      cases h1; exact ⟨rfl, rfl⟩
    rw [h1'.1, h1'.2] at h
    cases h
    exact ⟨rfl, _, _, rfl, wide_stashes hs hc hcore⟩

/-- What is kept is read from an object of the memory. -/
theorem unstash_alloc {m : Mem} {k : FloatKind} {p : Pointer} {x : Int} (h : unstash dm k m p = .ok x) :
    ∀ id, p.prov = .alloc id → id < m.allocs.length := by
  unfold unstash at h
  split at h
  · intro id hid
    cases hr : readFlt m k p with
    | error _ => rw [hr] at h; cases h
    | ok n =>
      unfold readFlt Mem.loadBytes at hr
      obtain ⟨bs, h1, -⟩ := mbind_ok.1 hr
      obtain ⟨⟨id', off⟩, h2, -⟩ := mbind_ok.1 h1
      obtain ⟨a, ha, hp, -⟩ := Mem.check_some h2
      rw [hid] at hp
      cases hp
      exact (List.getElem?_eq_some_iff.1 ha).1
  · exact readInt_alloc h

/-- The conversion of an lvalue leaves what is kept in the elaborator's own object. -/
theorem qconvN_unstash {c : Option Cl} {v w : SV} {m m1 : Mem} {f f1 : BFoot} {p : Pointer} {k : FloatKind}
    (h : qconvN dm σ c (v, m, f) = .ok (w, m1, f1)) (hp : ∀ id, p.prov = .alloc id → id < m.allocs.length) :
    unstash dm k m1 p = unstash dm k m p ∧ ∀ id, p.prov = .alloc id → id < m1.allocs.length := by
  obtain ⟨⟨w', _, _⟩, h1, h⟩ := qbind_ok'.1 (show qconvN dm σ _ _ = _ from h)
  obtain ⟨_, -, h⟩ := qbind_ok'.1 h
  cases h
  obtain ⟨w', -, h⟩ := qbind_ok'.1 (show qconv dm σ _ _ = _ from h1)
  obtain ⟨m2, hj, h⟩ := qbind_ok'.1 h
  cases h
  have hu : unstash dm k (vrdMem dm c v w' m) p = unstash dm k m p ∧
      ∀ id, p.prov = .alloc id → id < (vrdMem dm c v w' m).allocs.length := by
    unfold vrdMem; split <;> exact ⟨rfl, hp⟩
  unfold vjoin at hj
  split at hj
  · rcases hr : runOp dm σ.fst (.ldc w'.toBits) (vrdMem dm c v w' m) with _ | ⟨x, m3⟩ <;> rw [hr] at hj <;> cases hj
    obtain ⟨x', hx, -⟩ := runOp_ok.1 hr
    refine ⟨?_, fun id hid => ?_⟩
    · rw [← hu.1]; unfold unstash readFlt readInt; simp only [(fpRun_check hx hu.2 _ _).2]
    · have := List.getElem?_eq_getElem (hu.2 id hid)
      exact (List.getElem?_eq_some_iff.1 ((fpRun_mem hx).1 id _ this)).1
  · cases hj; exact hu

/-- As `fpConv_read`, for what is kept in the elaborator's own object. -/
theorem fpConv_unstash {st : FpStore} {t vt : CType} {r : Mem → Except Err (SV × Mem × BFoot)} {m m' : Mem}
    {w : SV} {fp : BFoot} {p : Pointer} {k : FloatKind}
    (hr : ∀ v m1 f, r m = .ok (v, m1, f) → unstash dm k m1 p = unstash dm k m p ∧ ∀ id, p.prov = .alloc id → id < m1.allocs.length)
    (h : fpConv dm st t vt r m = .ok (w, m', fp)) :
    unstash dm k m' p = unstash dm k m p := by
  obtain ⟨v1, m1, h1, h2⟩ := fpConv_ok h
  obtain ⟨hm, hp1⟩ := hr _ _ _ h1
  rw [← hm]
  rcases h2 with ⟨-, -, rfl⟩ | ⟨o, x, -, h2, -⟩
  · rfl
  · unfold unstash readFlt readInt; simp only [(fpRun_check h2 hp1 _ _).2]

/-- **What `E1 op= E2` stores, where one operand has a floating type**
(§6.5.16.2p3): the operation `op` on the value of the object, which the core
expression `ce` gives, and the value `ye` of `E2` in the common real type `K`
(§6.3.1.8p1), converted to the type `t` of the object (§6.5.16.1p2). -/
theorem fpCalc_run (hs : PSane dm) (hc : ctx.dm = dm) {l r : Ast.Expr} {aop : DataModel.ArithOp} {t tr : CType}
    {K : FloatKind} {f : FArith} {s6 s7 s' : Elab.St} {b : EV} {x ce ye : Expr}
    {rc ry : Mem → Except Err (SV × Mem × BFoot)}
    (ha5 : PAgrees dm σ s6 ctx env) (hfc : fltConv t tr = true) (a1 : ArithTy t)
    (hKe : fcomTy t tr = K) (hkf : fragFlt K = true) (hf : FArith.of aop = some f) (hfl : fcVal dm l = none)
    (qc : QR dm ctx env ce t rc) (qy : QR dm ctx env ye (.float K) ry)
    (h7 : fpArith aop { e := ce, t := t } { e := ye, t := .float K } none none s6 = .ok (b, s7))
    (h8 : convertTo t b "assignment" s7 = .ok (x, s')) :
    PKeeps s6 s' ∧ QR dm ctx env x t (ptrConvRun dm (σ.fpAt dm (.binary (binOf aop) l r)) t
        (some (.rv (.float K))) (fpBin dm (σ.fpAt dm (.binary (binOf aop) l r)).fst (σ.fpAt dm l).fst (σ.fpAt dm l).fst K
          (fbinOp (binOf aop) K) t (.float K) (qnum rc) (qnum ry))) := by
  have hfb : fcVal dm (.binary (binOf aop) l r) = none := by
    simp only [fcVal, fcValG] at hfl ⊢
    simp only [hfl]
    split <;> simp_all
  have hK : fltConv t (.float K) = true := by cases t <;> first | rfl | cases hfc
  have hKK : fcomTy t (.float K) = K := by
    subst hKe
    cases t with
    | int k =>
      cases h : tr with
      | float _ => rfl
      | _ => rw [h] at hfc; cases hfc
    | float k =>
      cases h : tr with
      | int _ => cases k <;> rfl
      | float k2 => cases k <;> cases k2 <;> rfl
      | _ => rw [h] at hfc; cases hfc
    | _ => cases hfc
  have hop : fbinOp (binOf aop) K = .arith f K := by
    simp [fbinOp, cmpOf_binOf, arithOf_binOf, hf]
  have hst := fpAt_le (dm := dm) hc ha5.fst (.binary (binOf aop) l r)
  have hstl := fpAt_le (dm := dm) hc ha5.fst l
  rw [hfb] at hst
  rw [hfl] at hstl
  obtain ⟨k6, eb, qb⟩ := QR.fpArith (env := env) hs hc ha5.dm ha5.guard (a := { e := ce, t := t })
    (b := { e := ye, t := .float K }) (ta := t) (tb := .float K) (ca := none) (cb := none)
    rfl rfl a1 (.inr ⟨_, rfl, hkf⟩) (.inr ⟨_, rfl⟩) hf qc qy
    (fun _ h => by cases h) (fun _ h => by cases h) h7
  rw [hKK] at eb qb
  have h8' : arithConvC t b none s7 = .ok (x, s') := by
    rw [eb] at h8 ⊢
    cases t <;> first | exact h8 | cases hfc
  obtain ⟨k7, q7⟩ := QR.arithConv hs hc (ha5.keep k6).dm (ha5.keep k6).guard (by rw [eb]) (.inr ⟨_, rfl, hkf⟩) a1
    (.inr ⟨_, rfl⟩) (qb.mono (r' := fpBin dm (σ.fpAt dm (.binary (binOf aop) l r)).fst (σ.fpAt dm l).fst (σ.fpAt dm l).fst K
        (fbinOp (binOf aop) K) t (.float K) (qnum rc) (qnum ry)) fun m _ w m' fp hw => ⟨fp, by
      rw [hop] at hw
      exact fpBin_le hst hstl hstl hw⟩) (fun _ h => by cases h) h8'
  exact ⟨k6.trans k7, q7.mono fun m _ w m' fp hw => ⟨fp, by
    rw [ptrConvRun_flt _ rfl hK] at hw; exact fpConv_le hst hw⟩⟩

/-- The value that `E1 op= E2` stores where one operand has a floating type (`fpStep`, `fpStepP`,
§6.5.16.2p3): the core expression `ce` reads the object that `r1'` gives, with its own access only, and the
elaborator's own object at `ps` holds the value of `E2`. -/
theorem fpNew_run (hs : PSane dm) (hc : ctx.dm = dm) {l r : Ast.Expr} {aop : DataModel.ArithOp} {t tr : CType} {vq : Bool}
    {ps : Pointer} {ce : Expr} {K : FloatKind} {f : FArith} {s6 s7 s' : Elab.St} {b : EV} {x : Expr}
    {st : Expr → Expr} {rd : Expr} {r1' : Mem → Except Err (SV × Mem × BFoot)}
    (ha5 : PAgrees dm σ s6 ctx env) (hfc : fltConv t tr = true) (a1 : ArithTy t)
    (hKe : fcomTy t tr = K) (hkf : fragFlt K = true) (hf : FArith.of aop = some f)
    (hfl : fcVal dm l = none) (hS : Stashes dm ctx env K ps st rd)
    (qc : QR dm ctx env ce t fun m => r1' m >>= qconv dm σ (some (.lv t ⟨false, vq⟩)))
    (h7 : fpArith aop { e := ce, t := t } { e := rd, t := .float K } none none s6 = .ok (b, s7))
    (h8 : convertTo t b "assignment" s7 = .ok (x, s')) :
    PKeeps s6 s' ∧ ∀ {m3 m5 : Mem} {p v : SV} {fl fr f2' : BFoot} {b' : Nat},
      r1' m3 = .ok (p, m3, fl) → b' < 2 ^ (8 * fltSize K) → unstash dm K m3 ps = .ok (b' : Int) →
      ptrConvRun dm (σ.fpAt dm (.binary (binOf aop) l r)) t (some (.rv (.float K)))
        (fpBin dm (σ.fpAt dm (.binary (binOf aop) l r)).fst (σ.fpAt dm l).fst (σ.fpAt dm l).fst K (fbinOp (binOf aop) K)
          t (.float K) (fun m => qconvN dm σ (some (.lv t ⟨false, vq⟩)) (p, m, {})) (fun m => pure (.flt K b', m, fr))) m3 =
        .ok (v, m5, f2') →
      ∃ r2, QR dm ctx env x t r2 ∧ r2 m3 = .ok (v, m5, f2') := by
  -- the read of the object, with its own access only
  let r0 : Mem → Except Err (SV × Mem × BFoot) := fun m => (r1' m).map fun x => (x.1, x.2.1, {})
  have qv : QR dm ctx env ce t fun m => r0 m >>= qconv dm σ (some (.lv t ⟨false, vq⟩)) :=
    qc.mono fun m _ v m' fp hv => by
      obtain ⟨x, hx, hv⟩ := qbind_ok.1 hv
      obtain ⟨⟨p, m1, f1⟩, h1, rfl⟩ := map_okE hx
      unfold qconv at hv
      obtain ⟨w, hw, hv⟩ := qbind_ok.1 hv
      obtain ⟨m2, hj, hv⟩ := qbind_ok.1 hv
      cases hv
      exact ⟨_, qbind_ok.2 ⟨_, h1, qbind_ok.2 ⟨_, hw, qbind_ok.2 ⟨_, hj, rfl⟩⟩⟩⟩
  have hK : fltConv t (.float K) = true := by cases t <;> first | rfl | cases hfc
  have hopK : ∀ (fr : BFoot) (y : Nat), y < 2 ^ (8 * fltSize K) → _ := fun fr y hy =>
    fpCalc_run (r := r) hs hc ha5 hfc a1 hKe hkf hf hfl qv (hS.read hy fr) h7 h8
  refine ⟨(hopK {} 0 (Nat.two_pow_pos _)).1, fun {m3 m5 p v fl fr f2' b'} h1 hb' hz e2 => ?_⟩
  have hal := unstash_alloc hz
  have hqv : qnum (fun m => r0 m >>= qconv dm σ (some (.lv t ⟨false, vq⟩))) m3 = qconvN dm σ (some (.lv t ⟨false, vq⟩)) (p, m3, {}) := by
    rw [← bind_qconvN]; simp only [r0, h1]; rfl
  refine ⟨_, (hopK fr b' hb').2, ?_⟩
  rw [ptrConvRun_flt _ rfl hK] at e2 ⊢
  refine fpConv_sub (fun x hx => qnum_sub (fun x hx => fpBin_congr hqv (fun v1 m6 f6 hc1 => ?_) hx) hx) e2
  have hr := fpConv_unstash (p := ps) (k := K) (fun v2 m7 f7 h7 => qconvN_unstash h7 hal) hc1
  unfold qnum
  simp only [hr, hz, lift, Except.mapError, bind, Except.bind, ↓reduceIte]
  rfl

/-- **The last step of `E1 op= E2` where one operand has a floating type**
(`fpStep`, §6.5.16.2p3): the core expression that reads the object that the
lvalue `lve` designates, computes the operation with the value that the
elaborator's own object at `ps` holds, and stores the result through `lve`.
`lve` evaluates as `r1'` says, and gives the object that `E1` designates. -/
theorem fpStep_run (hs : PSane dm) (hc : ctx.dm = dm) {l r : Ast.Expr} {aop : DataModel.ArithOp} {t tr : CType} {vq : Bool}
    {ps : Pointer} {lve : Expr} {K : FloatKind} {f : FArith} {s6 s7 s' : Elab.St} {b : EV} {x : Expr}
    {st : Expr → Expr} {rd : Expr} {r1' : Mem → Except Err (SV × Mem × BFoot)}
    (ha5 : PAgrees dm σ s6 ctx env) (hot : objTy σ.tags t = true) (hv : vq = true → (fltRepr t).isSome = true) (hfc : fltConv t tr = true) (a1 : ArithTy t)
    (hKe : fcomTy t tr = K) (hkf : fragFlt K = true) (hf : FArith.of aop = some f)
    (hfl : fcVal dm l = none) (hS : Stashes dm ctx env K ps st rd)
    (hql : QL dm ctx env lve r1')
    (h7 : fpArith aop { e := accLoad vq t lve, t := t } { e := rd, t := .float K } none none s6 = .ok (b, s7))
    (h8 : convertTo t b "assignment" s7 = .ok (x, s')) :
    PKeeps s6 s' ∧ ∀ {m3 m' : Mem} {p w : SV} {fl fr fp : BFoot} {b' : Nat}, Small dm ctx m3 →
      r1' m3 = .ok (p, m3, fl) → b' < 2 ^ (8 * fltSize K) → unstash dm K m3 ps = .ok (b' : Int) →
      fpStep dm σ vq l r (binOf aop) t tr p fl (.flt K b') fr m3 = .ok (w, m', fp) →
      Fits dm t w ∧ Small dm ctx m' ∧
        ∃ N, ∀ f, N ≤ f → evalRv ctx env f (accStore vq t lve x) m3 = .ok (toVal t w, m') := by
  obtain ⟨hk, hnew⟩ := fpNew_run (r := r) hs hc ha5 hfc a1 hKe hkf hf hfl hS (QR.accLoad (σ := σ) hs hc ha5.dev hot a1 hv hql) h7 h8
  refine ⟨hk, fun {m3 m' p w fl fr fp b'} hm2 h1 hb' hz h' => ?_⟩
  unfold fpStep at h'
  rw [hKe] at h'
  obtain ⟨p', m4, f1', v, m5, f2', e1, e2, e3, e4, -⟩ := qstore_ok h'
  cases e1
  obtain ⟨r2, hq, e2'⟩ := hnew h1 hb' hz e2
  exact (QR.accStore (σ := σ) hs hc ha5.dev hot hfc hv hql hq) m3 hm2 w m' _ (qstore_of h1 e2' e3 e4).choose_spec

/-- The value of `ce`, kept in the elaborator's own object and read again. -/
theorem Stashes.via {K : FloatKind} {ps : Pointer} {st : Expr → Expr} {rd : Expr}
    (hS : Stashes dm ctx env K ps st rd) {ce : Expr} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce (.float K) r) :
    QR dm ctx env (.comma (st ce) rd) (.float K) (fun m => do
      let (y, m1, f) ← r m
      let m2 ← lift (stash dm K m1 ps y.toBits)
      pure (y, m2, f)) := by
  intro m hm v m' fp hv
  obtain ⟨⟨y, m1, f⟩, h1, hv⟩ := qbind_ok'.1 hv
  obtain ⟨m2, h2, hv⟩ := qbind_ok'.1 hv
  cases hv
  replace h2 := lift_eq_ok.1 h2
  obtain ⟨hfy, hm1, N0, hN0⟩ := h m hm _ _ _ h1
  obtain ⟨b, rfl, hb⟩ := hfy.flt
  obtain ⟨hm2, hz, w, N, hN⟩ := hS.keep hm hm1 hb hN0 h2
  obtain ⟨-, -, N', hN'⟩ := hS.read hb {} m' hm2 (.flt K b) m' {} (qbind_ok'.2 ⟨_, lift_eq_ok.2 hz, by simp; rfl⟩)
  refine ⟨hfy, hm2, max N N' + 1, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  exact evalRv_comma (hN g (by omega)) (hN' g (by omega))

/-- **`E1++` and `E1--` on an object of a floating type** (`fpPostStep`,
§6.5.2.4p2), as `fpStep_run`: the old value is kept in the elaborator's own
object when it is read, and read from there after the store. -/
theorem fpPost_run (hs : PSane dm) (hc : ctx.dm = dm) {l : Ast.Expr} {aop : DataModel.ArithOp} {vq : Bool}
    {ps : Pointer} {lve : Expr} {k : FloatKind} {f : FArith} {s6 s7 s' : Elab.St} {b : EV} {x y0 : Expr}
    {st : Expr → Expr} {rd : Expr} {r1' : Mem → Except Err (SV × Mem × BFoot)}
    (ha5 : PAgrees dm σ s6 ctx env) (hot : objTy σ.tags (.float k) = true)
    (hv : vq = true → (fltRepr (.float k)).isSome = true)
    (hf : FArith.of aop = some f) (hfl : fcVal dm l = none) (hS : Stashes dm ctx env k ps st rd)
    (hql : QL dm ctx env lve r1')
    (hy : QR dm ctx env y0 (.float k)
      (fpConv dm (σ.fpAt dm oneE).fst (.float k) (.int .int) fun m => pure (.int 1, m, {})))
    (h7 : fpArith aop { e := .comma (st (accLoad vq (.float k) lve)) rd, t := .float k } { e := y0, t := .float k }
      none none s6 = .ok (b, s7))
    (h8 : convertTo (.float k) b "assignment" s7 = .ok (x, s')) :
    PKeeps s6 s' ∧ ∀ {m3 m' : Mem} {p w : SV} {fl fp : BFoot}, Small dm ctx m3 →
      r1' m3 = .ok (p, m3, fl) → fpPostStep dm σ vq ps l (binOf aop) k p fl m3 = .ok (w, m', fp) →
      Fits dm (.float k) w ∧ Small dm ctx m' ∧
        ∃ N, ∀ f, N ≤ f → evalRv ctx env f (.comma (accStore vq (.float k) lve x) rd) m3 = .ok (toVal (.float k) w, m') := by
  let r0 : Mem → Except Err (SV × Mem × BFoot) := fun m => (r1' m).map fun x => (x.1, x.2.1, {})
  have a1 : ArithTy (.float k) := .inr ⟨_, rfl, hot⟩
  have qv : QR dm ctx env (accLoad vq (.float k) lve) (.float k) fun m => r0 m >>= qconvN dm σ (some (.lv (.float k) ⟨false, vq⟩)) :=
    ((QR.accLoad (σ := σ) hs hc ha5.dev hot a1 hv hql).num (by simp)).mono fun m _ v m' fp hv => by
      rw [bind_qconvN] at hv
      obtain ⟨u, hu, hn⟩ := qnum_ok hv
      obtain ⟨x, hx, hv⟩ := qbind_ok.1 hu
      obtain ⟨⟨p, m1, f1⟩, h1, rfl⟩ := map_okE hx
      unfold qconv at hv
      obtain ⟨w, hw, hv⟩ := qbind_ok.1 hv
      obtain ⟨m2, hj, hv⟩ := qbind_ok.1 hv
      cases hv
      exact ⟨_, qnum_of (qbind_ok.2 ⟨_, h1, qbind_ok.2 ⟨_, hw, qbind_ok.2 ⟨_, hj, rfl⟩⟩⟩) hn⟩
  have hkk : fcomTy (.float k) (.float k) = k := by cases k <;> rfl
  obtain ⟨hk, hq⟩ := fpCalc_run (tr := .float k) (r := oneE) hs hc ha5 rfl a1 hkk hot hf hfl (hS.via qv) hy h7 h8
  refine ⟨hk, fun {m3 m' p w fl fp} hm3 h1 h => ?_⟩
  unfold fpPostStep at h
  obtain ⟨⟨y, m4, f4⟩, h2, h⟩ := qbind_ok'.1 h
  obtain ⟨⟨w1, m5, f5⟩, h3, h⟩ := qbind_ok'.1 h
  obtain ⟨z, hz, h⟩ := qbind_ok'.1 h
  split at h
  · cases h
  rename_i hne
  simp only [ne_eq, Decidable.not_not] at hne
  cases h
  replace hz := lift_eq_ok.1 hz
  have hr0 : ∀ g : SV × Mem × BFoot → Except Err (SV × Mem × BFoot), (r0 m3 >>= g) = g (p, m3, {}) := by
    intro g; simp only [r0, h1]; rfl
  obtain ⟨hfy, -, -⟩ := qv m3 hm3 y m4 f4 (by show (r0 m3 >>= _) = _; rw [hr0]; exact h2)
  obtain ⟨b0, rfl, hb0⟩ := hfy.flt
  obtain ⟨p', m6, f1', v, m7, f2', e1, e2, e3, e4, -⟩ := qstore_ok h3
  cases e1
  unfold fpPostNew at e2
  rw [ptrConvRun_flt _ rfl rfl] at e2 hq
  have e2' := fpConv_sub (r' := qnum (fpBin dm (σ.fpAt dm (.binary (binOf aop) l oneE)).fst (σ.fpAt dm l).fst
      (σ.fpAt dm l).fst k (fbinOp (binOf aop) k) (.float k) (.float k)
      (qnum fun m => do
        let (y, m1, f) ← (r0 m >>= qconvN dm σ (some (.lv (.float k) ⟨false, vq⟩)))
        let m2 ← lift (stash dm k m1 ps y.toBits)
        pure (y, m2, f))
      (qnum (fpConv dm (σ.fpAt dm oneE).fst (.float k) (.int .int) fun m => pure (.int 1, m, {}))))) (fun x hx =>
    qnum_sub (fun x hx => by
      refine fpBin_congr ?_ (fun _ m8 _ _ => ?_) hx
      · unfold qnum
        simp only [hr0]
        rcases hu : qconvN dm σ (some (.lv (.float k) ⟨false, vq⟩)) (p, m3, {}) with _ | ⟨v1, m1, f1⟩ <;>
          simp only [hu, bind, Except.bind]
        rw [h2] at hu
        cases hu
        rcases lift (stash dm k m4 ps (SV.flt k b0).toBits) with _ | m2 <;> rfl
      · unfold qnum
        rcases hu : fpConv dm (σ.fpAt dm oneE).fst (.float k) (.int .int) (fun m => pure (.int 1, m, {})) m8 with _ | ⟨v1, m1, f1⟩ <;>
          simp only [hu, bind, Except.bind]
        obtain ⟨v2, -, -, ⟨hn, -, -⟩ | ⟨o, x, -, -, rfl⟩⟩ := fpConv_ok hu
        · rename_i h9 _; cases h9; cases hn
        · cases x <;> rfl) hx) e2
  obtain ⟨-, hm5, N, hN⟩ := (QR.accStore (σ := σ) (tr := .float k) hs hc ha5.dev hot rfl hv hql hq) m3 hm3 w1 m' _ (qstore_of h1 e2' e3 e4).choose_spec
  rw [hne] at hz
  obtain ⟨hf1, -, N', hN'⟩ := hS.read hb0 {} m' hm5 (.flt k b0) m' {} (qbind_ok'.2 ⟨_, lift_eq_ok.2 hz, by simp [SV.toBits]; rfl⟩)
  refine ⟨hf1, hm5, max N N' + 1, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  exact evalRv_comma (hN g (by omega)) (hN' g (by omega))

/-- What `Elab.fpUpdate` gives for `E1 op= E2`: the value of `E2` is kept, and
the rest does what `fpStep` says (`fpStep_run`). -/
theorem fpUpdate_ok (hs : PSane dm) (hc : ctx.dm = dm) {l r : Ast.Expr} {aop : DataModel.ArithOp} {t tr : CType} {vq : Bool}
    {ps : Pointer} {lve y0 : Expr} {K : FloatKind} {f : FArith} {s6 s' : Elab.St}
    {r1' : Mem → Except Err (SV × Mem × BFoot)} {res : Option (Option Expr × Expr)}
    (ha5 : PAgrees dm σ s6 ctx env) (hot : objTy σ.tags t = true) (hv : vq = true → (fltRepr t).isSome = true) (hfc : fltConv t tr = true) (a1 : ArithTy t)
    (hKe : fcomTy t tr = K) (hkf : fragFlt K = true) (hf : FArith.of aop = some f)
    (hfl : fcVal dm l = none) (hps : stashPtr σ K = some ps) (hql : QL dm ctx env lve r1')
    (h : fpUpdate vq aop false K t lve y0 s6 = .ok (res, s')) :
    PKeeps s6 s' ∧ ∃ st rd body, Stashes dm ctx env K ps st rd ∧ res = some (some (st y0), body) ∧
      ∀ {m3 m' : Mem} {p w : SV} {fl fr fp : BFoot} {b' : Nat}, Small dm ctx m3 →
        r1' m3 = .ok (p, m3, fl) → b' < 2 ^ (8 * fltSize K) → unstash dm K m3 ps = .ok (b' : Int) →
        fpStep dm σ vq l r (binOf aop) t tr p fl (.flt K b') fr m3 = .ok (w, m', fp) →
        Fits dm t w ∧ Small dm ctx m' ∧ ∃ N, ∀ f, N ≤ f → evalRv ctx env f body m3 = .ok (toVal t w, m') := by
  unfold fpUpdate at h
  obtain ⟨o, s7, h1, h⟩ := st_bind_ok.1 h
  obtain ⟨rfl, st, rd, rfl, hS⟩ := stashF_ok hs hc ha5 hps h1
  simp only [ldVol_isNone a1, ldVol_repr hv, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b, s8, h7, h⟩ := st_bind_ok.1 h
  obtain ⟨x, s9, h8, h⟩ := st_bind_ok.1 h
  cases h
  obtain ⟨hk, hrun⟩ := fpStep_run (r := r) hs hc ha5 hot hv hfc a1 hKe hkf hf hfl hS hql h7 h8
  exact ⟨hk, st, rd, _, hS, rfl, hrun⟩

/-- What it gives for `E1++` and `E1--` (`fpPostStep`, `fpPost_run`). -/
theorem fpUpdate_post (hs : PSane dm) (hc : ctx.dm = dm) {l : Ast.Expr} {aop : DataModel.ArithOp} {vq : Bool}
    {ps : Pointer} {lve y0 : Expr} {k : FloatKind} {f : FArith} {s6 s' : Elab.St}
    {r1' : Mem → Except Err (SV × Mem × BFoot)} {res : Option (Option Expr × Expr)}
    (ha5 : PAgrees dm σ s6 ctx env) (hot : objTy σ.tags (.float k) = true)
    (hv : vq = true → (fltRepr (.float k)).isSome = true)
    (hf : FArith.of aop = some f) (hfl : fcVal dm l = none) (hps : stashPtr σ k = some ps)
    (hql : QL dm ctx env lve r1')
    (hy : QR dm ctx env y0 (.float k)
      (fpConv dm (σ.fpAt dm oneE).fst (.float k) (.int .int) fun m => pure (.int 1, m, {})))
    (h : fpUpdate vq aop true k (.float k) lve y0 s6 = .ok (res, s')) :
    PKeeps s6 s' ∧ ∃ body, res = some (none, body) ∧
      ∀ {m3 m' : Mem} {p w : SV} {fl fp : BFoot}, Small dm ctx m3 →
        r1' m3 = .ok (p, m3, fl) → fpPostStep dm σ vq ps l (binOf aop) k p fl m3 = .ok (w, m', fp) →
        Fits dm (.float k) w ∧ Small dm ctx m' ∧
          ∃ N, ∀ f, N ≤ f → evalRv ctx env f body m3 = .ok (toVal (.float k) w, m') := by
  unfold fpUpdate at h
  obtain ⟨o, s7, h1, h⟩ := st_bind_ok.1 h
  obtain ⟨rfl, st, rd, rfl, hS⟩ := stashF_ok hs hc ha5 hps h1
  simp only [ldVol_isNone (vq := vq) (t := .float k) (.inr ⟨_, rfl, hot⟩), ldVol_repr hv, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b, s8, h7, h⟩ := st_bind_ok.1 h
  obtain ⟨x, s9, h8, h⟩ := st_bind_ok.1 h
  cases h
  obtain ⟨hk, hrun⟩ := fpPost_run hs hc ha5 hot hv hf hfl hS hql hy h7 h8
  exact ⟨hk, _, rfl, hrun⟩

/-- `E1`, evaluated once, and its address kept in the elaborator's own object
(`addrKept`). -/
theorem addrKept_run (hc : ctx.dm = dm) {place : Ident} {pp : Pointer} {t : CType} {le : Expr}
    {r1 : Mem → Except Err (SV × Mem × BFoot)}
    (hplace : (env.lookup place <|> ctx.globals.lookup place) = some pp) (ev1 : QL dm ctx env le r1)
    {m m1 : Mem} {p : SV} {fl : BFoot} (hm : Small dm ctx m) (h : addrKept dm σ pp t r1 m = .ok (p, m1, fl)) :
    ∃ P, p = .ptr P ∧ readPtr dm m1 pp = .ok P ∧ Small dm ctx m1 ∧
      ∃ w N, ∀ f, N ≤ f → evalRv ctx env f (.assign (.pointer {} t) (.var place) (.addrOf le)) m = .ok (w, m1) := by
  obtain ⟨⟨p0, m0, fl0⟩, h1, h⟩ := qbind_ok'.1 h
  obtain ⟨m2, h4, h⟩ := qbind_ok'.1 h
  obtain ⟨q, hq, h⟩ := qbind_ok'.1 h
  split at h
  · cases h
  rename_i hne
  simp only [ne_eq, Decidable.not_not] at hne
  cases h
  replace h4 := lift_eq_ok.1 h4
  replace hq := lift_eq_ok.1 hq
  rw [hne] at hq
  obtain ⟨P, rfl, hm3, -⟩ := ev1 m hm _ _ _ h1
  rw [SV.toPtr_ptr] at h4 hq
  have hasg := QR.assign_ptr (σ := σ) hc (QL.var (dm := dm) hplace) ((QR.addrOf (q := {}) (t := t) ev1).mono
    (r' := fun m => (r1 m).map fun r => (r.1, r.2.1, {})) fun m _ v m' fp hv => by
      obtain ⟨⟨v1, m1, f1⟩, h1, hv⟩ := map_okE hv
      cases hv; exact ⟨f1, h1⟩)
  obtain ⟨-, hm4, N1, hN1⟩ := hasg m hm (.ptr P) m1 _ (qstore_of (cmp := false) (f1 := {}) (f2 := {}) rfl
    (by rw [h1]; rfl) (show _ = Except.ok (SV.ptr P, m1) from by
      simp only [h4, bind, Except.bind, lconv, SV.toPtr_ptr, hq, Functor.map, Except.map, pure, Except.pure])
    (by simp [qchk, BFoot.clash, meets])).choose_spec
  exact ⟨P, rfl, hq, hm4, _, N1, hN1⟩

/-- The lvalue that reads the address kept at `pp` designates the object
there. -/
theorem QL.kept (hc : ctx.dm = dm) {place : Ident} {pp : Pointer} (t : CType)
    (hplace : (env.lookup place <|> ctx.globals.lookup place) = some pp) (fl : BFoot) :
    QL dm ctx env (.deref (.load (.pointer {} t) (.var place)))
      (fun m => (lift (readPtr dm m pp)).bind fun P => .ok (.ptr P, m, fl)) :=
  QL.deref (QR.load_ptr (q := {}) (t := t) hc (QL.var (dm := dm) hplace)) |>.mono fun m _ v m' fp hv => by
    obtain ⟨P, hP, hv⟩ := qbind_ok'.1 hv
    cases hv
    exact ⟨{}, qmap_of rfl (by rw [SV.toPtr_ptr, lift_eq_ok.1 hP]; rfl)⟩

/-! ### A volatile `long double`, stored in two halves (`Sem.ldPut`) -/

/-- What `ldHeld` checks. -/
theorem ldHeld_ok {ws pp p : Pointer} {b : Nat} {m : Mem} {u : Unit}
    (h : ldHeld dm ws pp p (.flt .longDouble b) m = .ok u) :
    readPtr dm m pp = .ok p ∧ readFlt m .longDouble ws = .ok b := by
  unfold ldHeld at h
  obtain ⟨q, hq, h⟩ := qbind_ok'.1 h
  obtain ⟨z, hz, h⟩ := qbind_ok'.1 h
  split at h
  · cases h
  rename_i hne
  simp only [ne_eq, not_or, Decidable.not_not, SV.toBits] at hne
  obtain ⟨rfl, rfl⟩ := hne
  refine ⟨lift_eq_ok.1 hq, ?_⟩
  replace hz := lift_eq_ok.1 hz
  simp only [unstash, ↓reduceIte] at hz
  obtain ⟨n, hn, h1⟩ := map_okE hz
  rw [hn, Int.ofNat.inj h1]

/-- The store of one half of the value that the elaborator's object at `ws` holds in the volatile object whose address
is at `pp` (`ldHalfPut`). -/
theorem ldHalfPut_run (hs : PSane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) {c place : Ident} {ws pp : Pointer}
    (hw : (env.lookup c <|> ctx.globals.lookup c) = some ws)
    (hplace : (env.lookup place <|> ctx.globals.lookup place) = some pp)
    {m m1 : Mem} {p : Pointer} {b : Nat} {u : Unit} (hm : Small dm ctx m)
    (hh : ldHeld dm ws pp p (.flt .longDouble b) m = .ok u) {i x : Nat} (hi : i = 0 ∧ x = b % 2 ^ 64 ∨ i = 1 ∧ x = b / 2 ^ 64)
    (h : ldHalfPut dm σ p (i : Int) (x : Int) m = .ok m1) :
    Small dm ctx m1 ∧ ∃ w N, ∀ f, N ≤ f → evalRv ctx env f
      (.vstore (.int .ullong) (Elab.ldHalf dm (.float .longDouble) (.deref (.load (.pointer {} (.float .longDouble)) (.var place))) i)
        (.load (.int .ullong) (Elab.ldHalf dm (.float .longDouble) (.var c) i))) m = .ok (w, m1) := by
  have hsz : dm.sizeOf .ullong = 8 := by simp [DataModel.sizeOf, hs.i64]
  have hE : ∀ E : TypeEnv, sizeAlign dm E (.int .ullong) = some (8, 8) := fun E => by simp [sizeAlign, hsz]
  have hso : szOf dm σ.tags (.int .ullong) = 8 := by simp [szOf, hE]
  have hi01 : i = 0 ∨ i = 1 := by rcases hi with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  obtain ⟨hpp, hws⟩ := ldHeld_ok hh
  obtain ⟨hlt, hal, ⟨id, hid⟩, r0, r1, hadd⟩ := readFlt_halves hs hws
  have hx : x < 2 ^ 64 := by omega
  -- the half of the elaborator's object
  have cv : pconv dm σ.tags (.int .ullong) m (.ptr ws) = .ok (.ptr ws) := by
    simp only [pconv, hE]
    rw [if_neg (by rintro ⟨-, -, h⟩; exact h hal)]
    rfl
  have rv : ∃ q, padd dm σ m (.int .ullong) ws (i : Int) = .ok (.ptr q) ∧ readInt dm m .ullong q = .ok (x : Int) := by
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨ws, ?_, r0⟩
      have h0 : m.ptrAdd ws 0 8 = .ok ws := by
        unfold Mem.ptrAdd at hadd ⊢
        obtain ⟨⟨id', a⟩, ho, hadd⟩ := mbind_ok.1 hadd
        rw [ho]
        simp only [bind, Except.bind] at hadd ⊢
        split at hadd
        · cases hadd
        rename_i hn
        rw [if_neg hn, if_neg (by omega)]
        simp
        rfl
      unfold padd
      rw [hso, show ((0 : Nat) : Int) = 0 from rfl, Mem.move_of h0]
      rfl
    · refine ⟨_, ?_, r1⟩
      unfold padd
      rw [hso, show ((1 : Nat) : Int) = 1 from rfl, Mem.move_of hadd]
      rfl
  obtain ⟨q, hq, hrq⟩ := rv
  -- the half of the object
  unfold ldHalfPut at h
  obtain ⟨a0, g1, h⟩ := qbind_ok'.1 h
  obtain ⟨a, g2, h⟩ := qbind_ok'.1 h
  obtain ⟨m2, g3, h⟩ := qbind_ok'.1 h
  cases h
  replace g3 := lift_eq_ok.1 g3
  have hql := QL.ldHalf (σ := σ) hs hc (QL.kept (dm := dm) hc (.float .longDouble) hplace {}) hi01
  have hqr := QR.load_int (k := .ullong) hs.sane hc (QL.ldHalf (σ := σ) hs hc (QL.var (dm := dm) hw) hi01)
  have hst := QR.vstore (σ := σ) hs.sane hc hdv hql hqr
  have hcv : dm.convert .ullong (x : Int) = x := dm.convert_of_inRange _ _ (hs.sane.width _) (readInt_inRange hs.sane hrq)
  have hdev : devAt dm σ a.toPtr 8 = false := by
    have g3' : m.storeBytes a.toPtr _ _ = .ok m2 := g3
    obtain ⟨id, off, al, hck, -⟩ := storeBytes_ok g3'
    obtain ⟨-, -, hp, -⟩ := Mem.check_some hck
    simp [devAt, hp]
  have hex : ∀ {R1 R2 : Mem → Except Err (SV × Mem × BFoot)}, R1 m = .ok (a, m, {}) → R2 m = .ok (.int x, m, {}) →
      ∃ fp, qstore dm σ (.int .ullong) false R1 R2 (vasgn dm σ .ullong) m =
        .ok (.int x, emitEv m2 (Interp.accessEvents dm.sizeofPointer .vwrite a.toPtr.addr 8 (x : Int)), fp) := fun e1 e2 =>
    qstore_of e1 e2 (by
      simp only [vasgn, vput, writeVol, hsz, hdev, SV.num, SV.conv, hcv, writeSV, SV.toInt, bind, Except.bind, pure, Except.pure,
        Bool.false_eq_true, ↓reduceIte]
      rw [show writeInt dm m .ullong a.toPtr (x : Int) = .ok m2 from g3]) (by simp [qchk, BFoot.clash, meets])
  obtain ⟨-, hm1, N, hN⟩ := hst m hm _ _ _ (hex
    (by exact qbind_ok'.2 ⟨(.ptr p, m, {}), by rw [hpp]; rfl, qbind_ok'.2 ⟨a0, g1, qbind_ok'.2 ⟨a, g2, rfl⟩⟩⟩)
    (by exact qmap_of (qbind_ok'.2 ⟨(.ptr ws, m, {}), rfl, qbind_ok'.2 ⟨.ptr ws, lift_eq_ok.2 cv,
      qbind_ok'.2 ⟨.ptr q, lift_eq_ok.2 hq, rfl⟩⟩⟩) (by rw [SV.toPtr_ptr, readSV_plain (k := .ullong) rfl, hrq]; rfl))).choose_spec
  exact ⟨hm1, _, N, hN⟩

/-- **The store of a volatile `long double`** (`Sem.ldPut`, `Elab.ldPut`): its halves, the low one first, by one access
each (§6.7.3p7), from the value and through the address that the elaborator keeps. -/
theorem ldPut_run (hs : PSane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) {c place : Ident} {ws pp : Pointer}
    (hw : (env.lookup c <|> ctx.globals.lookup c) = some ws)
    (hplace : (env.lookup place <|> ctx.globals.lookup place) = some pp)
    {m m' : Mem} {p : Pointer} {b : Nat} (hm : Small dm ctx m) (hb : b < 2 ^ (8 * fltSize .longDouble))
    (h : ldPut dm σ ws pp p (.flt .longDouble b) m = .ok m') :
    Small dm ctx m' ∧ ∃ N, ∀ f, N ≤ f → evalRv ctx env f
      (Elab.ldPut dm (.float .longDouble) c (.deref (.load (.pointer {} (.float .longDouble)) (.var place)))) m =
        .ok (fltVal .longDouble b, m') := by
  unfold ldPut at h
  obtain ⟨u0, h0, h⟩ := qbind_ok'.1 h
  obtain ⟨m1, h1, h⟩ := qbind_ok'.1 h
  obtain ⟨u1, h2, h⟩ := qbind_ok'.1 h
  obtain ⟨m2, h3, h⟩ := qbind_ok'.1 h
  obtain ⟨u2, h4, h⟩ := qbind_ok'.1 h
  cases h
  obtain ⟨hm1, w1, N1, hN1⟩ := ldHalfPut_run (σ := σ) hs hc hdv hw hplace hm h0 (i := 0) (x := b % 2 ^ 64) (.inl ⟨rfl, rfl⟩) h1
  obtain ⟨hm2, w2, N2, hN2⟩ := ldHalfPut_run (σ := σ) hs hc hdv hw hplace hm1 h2 (i := 1) (x := b / 2 ^ 64) (.inr ⟨rfl, rfl⟩) h3
  have hrd := (wide_stashes (env := env) (ctx := ctx) hs hc hw).read hb {} m' hm2 (.flt .longDouble b) m' {} (qbind_ok'.2 ⟨(b : Int), by
    simp only [unstash, ↓reduceIte, (ldHeld_ok h4).2]; rfl, by simp; rfl⟩)
  obtain ⟨-, -, N3, hN3⟩ := hrd
  refine ⟨hm2, max N1 (max N2 N3) + 2, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  exact evalRv_comma (hN1 (g + 1) (by omega)) (evalRv_comma (hN2 g (by omega)) (hN3 g (by omega)))

/-- As `fpStep_run`, for a volatile `long double` (`fpStepP`), whose address the elaborator keeps in the object
`place`. -/
theorem fpStepP_run (hs : PSane dm) (hc : ctx.dm = dm) {l r : Ast.Expr} {aop : DataModel.ArithOp} {tr : CType}
    {ws pp : Pointer} {c place : Ident} {K : FloatKind} {f : FArith} {s6 s7 s' : Elab.St} {b : EV} {x rd : Expr}
    {st : Expr → Expr} (ha5 : PAgrees dm σ s6 ctx env) (hfc : fltConv (.float .longDouble) tr = true)
    (hKe : fcomTy (.float .longDouble) tr = K) (hkf : fragFlt K = true) (hf : FArith.of aop = some f)
    (hfl : fcVal dm l = none) (hS : Stashes dm ctx env K ws st rd)
    (hw : (env.lookup c <|> ctx.globals.lookup c) = some ws)
    (hplace : (env.lookup place <|> ctx.globals.lookup place) = some pp)
    (h7 : fpArith aop
      { e := Elab.ldLoad dm (.float .longDouble) (.deref (.load (.pointer {} (.float .longDouble)) (.var place))), t := .float .longDouble }
      { e := rd, t := .float K } none none s6 = .ok (b, s7))
    (h8 : convertTo (.float .longDouble) b "assignment" s7 = .ok (x, s')) :
    PKeeps s6 s' ∧ ∀ {m3 m' : Mem} {P : Pointer} {w : SV} {fl fr fp : BFoot} {b' : Nat}, Small dm ctx m3 →
      readPtr dm m3 pp = .ok P → b' < 2 ^ (8 * fltSize K) → unstash dm K m3 ws = .ok (b' : Int) →
      fpStepP dm σ true ws pp l r (binOf aop) (.float .longDouble) tr (.ptr P) fl (.flt K b') fr m3 = .ok (w, m', fp) →
      Fits dm (.float .longDouble) w ∧ Small dm ctx m' ∧
        ∃ N, ∀ f, N ≤ f → evalRv ctx env f (.comma (.assign (.float .longDouble) (.var c) x)
          (Elab.ldPut dm (.float .longDouble) c (.deref (.load (.pointer {} (.float .longDouble)) (.var place))))) m3 =
            .ok (toVal (.float .longDouble) w, m') := by
  have a1 : ArithTy (.float .longDouble) := .inr ⟨_, rfl, rfl⟩
  have hnew := fun fl : BFoot => fpNew_run (r := r) (vq := true) hs hc ha5 hfc a1 hKe hkf hf hfl hS
    (QR.ldLoad (σ := σ) (a := false) hs hc ha5.dev ha5.fst (fun m v m1 f h es => by
      obtain ⟨P, hP, h⟩ := qbind_ok'.1 h
      cases h
      exact qbind_ok'.2 ⟨P, hP, rfl⟩) (QL.kept (dm := dm) hc (.float .longDouble) hplace fl)) h7 h8
  refine ⟨(hnew {}).1, fun {m3 m' P w fl fr fp b'} hm3 hP hb' hz h' => ?_⟩
  unfold fpStepP at h'
  rw [if_pos (show ldVol _ _ = true from rfl), hKe] at h'
  obtain ⟨⟨v, m1, f1⟩, h0, h'⟩ := qbind_ok'.1 h'
  obtain ⟨m2, h2, h'⟩ := qbind_ok'.1 h'
  obtain ⟨m4, h3, h'⟩ := qbind_ok'.1 h'
  cases h'
  obtain ⟨p', m5, f1', v', m6, f2', e1, e2, e3, e4, -⟩ := qstore_ok h0
  cases e1
  cases e3
  obtain ⟨r2, hq, e2'⟩ := (hnew fl).2 (by rw [hP]; rfl) hb' hz e2
  obtain ⟨hfv, hm1, N0, hN0⟩ := hq m3 hm3 _ _ _ e2'
  obtain ⟨bv, rfl, hbv⟩ := hfv.flt
  obtain ⟨hm2, -, w0, N1, hN1⟩ := (wide_stashes (env := env) (ctx := ctx) hs hc hw).keep hm3 hm1 hbv hN0 (lift_eq_ok.1 h2)
  obtain ⟨hm', N2, hN2⟩ := ldPut_run hs hc ha5.dev hw hplace hm2 hbv h3
  refine ⟨hfv, hm', max N1 N2 + 1, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  exact evalRv_comma (hN1 g (by omega)) (hN2 g (by omega))

/-- What the fragment asks of an lvalue that designates a volatile `long double` (`ldFree`). -/
theorem ldFree_dir {t : CType} {vq : Bool} {e : Ast.Expr} {x : Option Bool} (h : ldFree t vq (bfDir e x) = true)
    (hl : ldVol t vq = true) : pureE e = true ∧ x = some false := by
  simpa [ldFree, hl, bfDir] using h

/-- Such an lvalue may be evaluated twice (`LdTwice`). -/
theorem LdTwice.of {ce : Expr} {e : Ast.Expr} {t : CType} {vq : Bool} {c : Cl} (hq : qty dm σ e = some c)
    (h : ldVol t vq = true → quietE e = true ∧ volIn dm σ e = some false ∧ effectFree ce = true) :
    LdTwice ce (fun m => qrun dm σ m e) t vq := fun hl => by
  obtain ⟨h1, h2, h3⟩ := h hl
  exact ⟨h3, Quiet.twice (qrun_quiet e h1 hq h2)⟩

/-- **`E1 = E2` for a volatile `long double`** (`Sem.ldAsg`, `Elab.ldAssign`, §6.5.16.1p2): `E2` is evaluated and kept,
then `E1`, once, and its address kept, and the halves of the value are stored. -/
theorem QR.ldAssign (hs : PSane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) {c place : Ident} {ws pp : Pointer}
    (hw : (env.lookup c <|> ctx.globals.lookup c) = some ws)
    (hplace : (env.lookup place <|> ctx.globals.lookup place) = some pp) {le x : Expr}
    {r1 rr : Mem → Except Err (SV × Mem × BFoot)} (h1 : QL dm ctx env le r1) (h2 : QR dm ctx env x (.float .longDouble) rr) :
    QR dm ctx env (Elab.ldAssign dm (.float .longDouble) c place le x) (.float .longDouble) (ldAsg dm σ ws pp r1 rr) := by
  intro m hm w m' fp h
  unfold ldAsg at h
  obtain ⟨⟨y, m1, fr⟩, g1, h⟩ := qbind_ok'.1 h
  obtain ⟨m2, g2, h⟩ := qbind_ok'.1 h
  obtain ⟨⟨p, m3, fl⟩, g3, h⟩ := qbind_ok'.1 h
  obtain ⟨⟨_, _, f⟩, -, h⟩ := qbind_ok'.1 h
  obtain ⟨m4, g4, h⟩ := qbind_ok'.1 h
  cases h
  obtain ⟨hfy, hm1, N0, hN0⟩ := h2 m hm _ _ _ g1
  obtain ⟨b, rfl, hb⟩ := hfy.flt
  obtain ⟨hm2, -, w0, N1, hN1⟩ := (wide_stashes (env := env) (ctx := ctx) hs hc hw).keep hm hm1 hb hN0 (lift_eq_ok.1 g2)
  obtain ⟨P, rfl, -, hm3, w1, N2, hN2⟩ := addrKept_run hc hplace h1 hm2 g3
  obtain ⟨hm4, N3, hN3⟩ := ldPut_run hs hc hdv hw hplace hm3 hb g4
  refine ⟨hfy, hm4, max N1 (max N2 N3) + 2, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  exact evalRv_comma (hN1 (g + 1) (by omega)) (evalRv_comma (hN2 g (by omega)) (hN3 g (by omega)))

/-- The elaborator on a store to a volatile `long double` whose lvalue has no effects, where its objects for a value and an
address are in scope. -/
theorem assignEV_ld {l : EV} {x : Expr} {v : EV} {s s' : Elab.St} {ws pp : Pointer} (ha : PAgrees dm σ s ctx env)
    (hws : widePtr σ = some ws) (hpp : placePtr σ = some pp) (tl : l.t = .float .longDouble) (hb : l.bits = none)
    (hv : l.volatile = true) (hf : effectFree l.e = true) {bway : LvWay} {pn : String}
    (he : assignEV l x bway pn s = .ok (v, s')) :
    s' = s ∧ ∃ c place, v = { e := Elab.ldAssign dm (.float .longDouble) c place l.e x, t := .float .longDouble } ∧
      (env.lookup c <|> ctx.globals.lookup c) = some ws ∧ (env.lookup place <|> ctx.globals.lookup place) = some pp := by
  obtain ⟨c, qt, stc, hfind, -, -, -, hcore⟩ := ha.obj _ _ _ _ (widePtr_ids hws)
  obtain ⟨place, qtp, stp, hfindp, -, -, -, hplace⟩ := ha.obj _ _ _ _ (placeAt_ids hpp)
  have hwv : wideVar s = .ok (some c, s) := by
    simp only [wideVar, lookupId, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      Except.pure, Except.bind]
    rw [hfind]
    rfl
  have hpv : lookupId placeName s = .ok (some (.var place qtp stp), s) := by
    simp only [lookupId, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      Except.pure, Except.bind]
    rw [hfindp]
  unfold assignEV at he
  simp only [hb, hv, tl, hf, Elab.Fp.repr, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at he
  obtain ⟨s0, s1, h0, he⟩ := st_bind_ok.1 he
  cases h0
  obtain ⟨o, s1, h1, he⟩ := st_bind_ok.1 he
  rw [hwv] at h1
  cases h1
  obtain ⟨o, s1, h1, he⟩ := st_bind_ok.1 he
  rw [hpv] at h1
  cases h1
  cases he
  exact ⟨rfl, c, place, by rw [ha.dm], hcore, hplace⟩

/-- As `fpUpdate_ok`, for the object whose address the elaborator keeps in the object `place` (`fpStepP`). -/
theorem fpUpdateP_ok (hs : PSane dm) (hc : ctx.dm = dm) {l r : Ast.Expr} {aop : DataModel.ArithOp} {t tr : CType} {vq : Bool}
    {ps pp : Pointer} {place : Ident} {y0 : Expr} {K : FloatKind} {f : FArith} {s6 s' : Elab.St}
    {res : Option (Option Expr × Expr)}
    (ha5 : PAgrees dm σ s6 ctx env) (hot : objTy σ.tags t = true) (hfc : fltConv t tr = true) (a1 : ArithTy t)
    (hKe : fcomTy t tr = K) (hkf : fragFlt K = true) (hf : FArith.of aop = some f)
    (hfl : fcVal dm l = none) (hps : stashPtr σ K = some ps)
    (hplace : (env.lookup place <|> ctx.globals.lookup place) = some pp)
    (h : fpUpdate vq aop false K t (.deref (.load (.pointer {} t) (.var place))) y0 s6 = .ok (res, s')) :
    PKeeps s6 s' ∧ ∃ st rd body, Stashes dm ctx env K ps st rd ∧ res = some (some (st y0), body) ∧
      ∀ {m3 m' : Mem} {P : Pointer} {w : SV} {fl fr fp : BFoot} {b' : Nat}, Small dm ctx m3 →
        readPtr dm m3 pp = .ok P → b' < 2 ^ (8 * fltSize K) → unstash dm K m3 ps = .ok (b' : Int) →
        fpStepP dm σ vq ps pp l r (binOf aop) t tr (.ptr P) fl (.flt K b') fr m3 = .ok (w, m', fp) →
        Fits dm t w ∧ Small dm ctx m' ∧ ∃ N, ∀ f, N ≤ f → evalRv ctx env f body m3 = .ok (toVal t w, m') := by
  cases hl : ldVol t vq with
  | false =>
    have hrun := fun fl : BFoot => fpUpdate_ok (r := r) hs hc ha5 hot (fltRepr_vol a1 hl) hfc a1 hKe hkf hf hfl hps
      (QL.kept (dm := dm) hc t hplace fl) h
    obtain ⟨k6, st, rd, body, hS, rfl, -⟩ := hrun {}
    refine ⟨k6, st, rd, body, hS, rfl, fun {m3 m' P w fl fr fp b'} hm3 hq hb hz h => ?_⟩
    obtain ⟨-, st', rd', body', -, hres, hr⟩ := hrun fl
    simp only [Option.some.injEq, Prod.mk.injEq] at hres
    obtain ⟨-, rfl⟩ := hres
    unfold fpStepP at h
    rw [hl, if_neg (by decide)] at h
    exact hr hm3 (by rw [hq]; rfl) hb hz h
  | true =>
    obtain ⟨rfl, rfl⟩ := ldVol_some hl
    have hK : K = .longDouble := by
      subst hKe
      cases tr with
      | int => rfl
      | float k => cases k <;> rfl
      | _ => cases hfc
    subst hK
    unfold fpUpdate at h
    obtain ⟨o, s7, h1, h⟩ := st_bind_ok.1 h
    obtain ⟨rfl, st, rd, rfl, hS⟩ := stashF_ok hs hc ha5 hps h1
    have hps' : widePtr σ = some ps := by simpa [stashPtr] using hps
    obtain ⟨c, qt, stc, hfind, -, -, -, hcore⟩ := ha5.obj _ _ _ _ (widePtr_ids hps')
    have hwv : wideVar s7 = .ok (some c, s7) := by
      simp only [wideVar, lookupId, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
        Except.pure, Except.bind]
      rw [hfind]
      rfl
    simp only [ldVol_isNone a1, hl, ↓reduceIte] at h
    obtain ⟨o, s8, h2, h⟩ := st_bind_ok.1 h
    rw [hwv] at h2
    cases h2
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨s8, s9, h3, h⟩ := st_bind_ok.1 h
    cases h3
    obtain ⟨b, s8, h7, h⟩ := st_bind_ok.1 h
    obtain ⟨x, s9, h8, h⟩ := st_bind_ok.1 h
    cases h
    rw [ha5.dm] at h7 ⊢
    obtain ⟨hk, hrun⟩ := fpStepP_run (r := r) hs hc ha5 hfc hKe hkf hf hfl hS hcore hplace h7 h8
    exact ⟨hk, st, rd, _, hS, rfl, hrun⟩

/-- The ways that find the object (`lvWay`), and what they are for the
elaborator (`formWay`). -/
theorem lvWay_cases {P : String → Option Bool} (hP : ∀ x b, nfId σ x = some b → P x = some b)
    {l r : Ast.Expr} {vl : Option Bool} {pl : Bool} (h : lvWay σ l r vl pl ≠ .none) :
    (formWay P l r = .twice ∧ pureE l = true ∧ vl = some false ∧ lvWay σ l r vl pl = .twice) ∨
    (pl = true ∧ (formWay P l r = .twice ∧ pureE l = true ∧ vl = some true ∨ formWay P l r = .after) ∧
      lvWay σ l r vl pl = .after) ∨
    (pl = true ∧ formWay P l r = .before ∧ lvWay σ l r vl pl = .before) := by
  have hp : formWay (nfId σ) l r = .twice → pureE l = true := by
    unfold formWay
    intro h
    by_cases h1 : pureE l = true
    · exact h1
    · rw [ite_eq_right h1] at h
      repeat' split at h
      all_goals cases h
  have hm : formWay P l r = formWay (nfId σ) l r := formWay_mono hP fun h0 => h (by
    unfold lvWay; rw [h0]; cases vl <;> cases pl <;> rfl)
  rw [hm]
  unfold lvWay at h ⊢
  cases hw : formWay (nfId σ) l r with
  | twice =>
    rw [hw] at h
    rcases vl with _ | _ | _
    · exact absurd rfl h
    · exact .inl ⟨rfl, hp hw, rfl, rfl⟩
    · cases pl with
      | true => exact .inr (.inl ⟨rfl, .inl ⟨rfl, hp hw, rfl⟩, rfl⟩)
      | false => exact absurd rfl h
  | after =>
    rw [hw] at h
    cases pl with
    | true => exact .inr (.inl ⟨rfl, .inr rfl, by cases vl <;> rfl⟩)
    | false => exact absurd (by cases vl <;> rfl) h
  | before =>
    rw [hw] at h
    cases pl with
    | true => exact .inr (.inr ⟨rfl, rfl, by cases vl <;> rfl⟩)
    | false => exact absurd (by cases vl <;> rfl) h
  | none =>
    rw [hw] at h
    exact absurd (by cases vl <;> cases pl <;> rfl) h

/-- An identifier that designates an object of no floating type does so for the
elaborator. -/
theorem nfVar_of {s : Elab.St} (ha : PAgrees dm σ s ctx env) (x : String) (b : Bool) (h : nfId σ x = some b) :
    nfVar s x = some b := by
  unfold nfId at h
  split at h
  · rename_i t q p hx
    obtain ⟨c, qt, st, hfind, ht, -⟩ := ha.obj _ _ _ _ hx
    unfold nfVar
    rw [hfind]
    simp only [ht]
    rw [← h]
    cases t <;> rfl
  · cases h

/-- **The elaborator on `E1 op= E2` where one operand has a floating type**
(§6.5.16.2p3), and `E1` has no side effect: the core expression keeps the
value of `E2` in the elaborator's own object and then evaluates `E1` twice.
Both times `E1` designates the object that `fpAsg` determines once, as it
leaves the memory as it is (`qrun_quiet`). -/
theorem fpAssignOp_ok {bway : LvWay} {pn : String} (hs : PSane dm) (hc : ctx.dm = dm) {l r : Ast.Expr} {aop : DataModel.ArithOp} {t : CType}
    {cr : Cl} {ps : Pointer} {l0 r1 v : EV} {s2 s' : Elab.St} (ha2 : PAgrees dm σ s2 ctx env)
    {vq : Bool} (hv : vq = true → (fltRepr t).isSome = true)
    (hpl : qty dm σ l = some (.lv t ⟨false, vq⟩)) (t1 : l0.t = t) (b1 : l0.bits = none) (vol1 : l0.volatile = vq)
    (ev1 : QL dm ctx env l0.e fun m => qrun dm σ m l)
    (hfree : effectFree l0.e = true) (hpr : qty dm σ r = some cr) (t2 : r1.t = cr.vt)
    (ev2 : QR dm ctx env r1.e cr.vt fun m => qval dm σ m r) (hps : stashPtr σ (fcomTy t cr.vt) = some ps)
    (hfc : fltConv t cr.vt = true) (hf : ∃ f, FArith.of aop = some f) (hpu : pureE l = true)
    (hvl : volIn dm σ l = some false)
    (he : fpAssignOp aop false l0 { r1 with src := some r } .twice bway pn s2 = .ok (v, s')) :
    PKeeps s2 s' ∧ v = { e := v.e, t := t } ∧
      QR dm ctx env v.e t (fpAsg dm σ vq ps l r (binOf aop) t cr.vt (fun m => qrun dm σ m l)
        (fun m => qvalN dm σ m r)) := by
  obtain ⟨f, hf⟩ := hf
  have hot : objTy σ.tags t = true := (qty_wf l hpl).obj (by cases t <;> first | rfl | cases hfc)
  have hfl := fcVal_lv hs hpl
  obtain ⟨a1, a2, a3⟩ := arithTy_obj hfc hot (qty_wf r hpr).vt
  have hkf := fcomTy_frag a1 a2 a3
  -- the elaborator
  unfold fpAssignOp at he
  have hvn : (vq && (fltRepr t).isNone) = false := by rw [ldVol_isNone a1]; exact ldVol_repr hv
  simp only [b1, vol1, hfree, t1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    Bool.and_self] at he
  obtain ⟨ug, sg, hg0, he⟩ := st_bind_ok.1 he
  cases hg0
  simp only [ha2.guard, Bool.false_or, hvn, Bool.false_and, Bool.and_false, Bool.and_self, Bool.false_eq_true, Bool.not_false, ↓reduceIte] at he
  obtain ⟨u0, s3, h3, he⟩ := st_bind_ok.1 he
  cases h3
  simp only [Option.bind_some, ha2.dm] at he
  obtain ⟨T, s5, h5, he⟩ := st_bind_ok.1 he
  rw [show r1.t = cr.vt from t2, commonType_flt a1 a2 a3] at h5
  cases h5
  unfold fpAsg
  generalize hKe : fcomTy t cr.vt = K at *
  dsimp only at he
  obtain ⟨y0, s5, h5, he⟩ := st_bind_ok.1 he
  -- the right operand, converted (§6.3.1.8p1)
  obtain ⟨k5, qy⟩ := QR.arithConv hs hc ha2.dm ha2.guard (show ({ r1 with src := some r } : EV).t = cr.vt from t2) a2
    (.inr ⟨_, rfl, hkf⟩) (.inl ⟨_, rfl⟩) ev2 (cstOf hs hpr) h5
  have ha5 := ha2.keep k5
  obtain ⟨res, s6, h6, he⟩ := st_bind_ok.1 he
  obtain ⟨k6, st, rd, body, hS, rfl, hrun⟩ := fpUpdate_ok (r := r) hs hc ha5 hot hv hfc a1 hKe hkf hf hfl hps ev1 h6
  cases he
  refine ⟨k5.trans k6, rfl, ?_⟩
  intro m hm w m' fp h
  obtain ⟨⟨y, m1, fr⟩, h0, h⟩ := qbind_ok'.1 h
  obtain ⟨m2, hw2, h⟩ := qbind_ok'.1 h
  obtain ⟨⟨p, m3, fl⟩, h1, h'⟩ := qbind_ok'.1 h
  clear h
  replace hw2 := lift_eq_ok.1 hw2
  dsimp only at hw2 h1 h'
  -- `E1` leaves the memory as it is, so what the core evaluates twice is
  -- what `fpAsg` evaluates once
  obtain rfl := (qrun_quiet l (pureE_quietE hpu) hpl hvl _ _ _ _ h1).1
  obtain ⟨hfy, hm1, N0, hN0⟩ := qy m hm y m1 fr (fpConv_le (fpAt_le hc ha2.fst r) h0)
  obtain ⟨b', rfl, hb'⟩ := hfy.flt
  obtain ⟨hm3, hz, w0, N1, hN1⟩ := hS.keep hm hm1 hb' hN0 hw2
  obtain ⟨hfit, hm', N', hN'⟩ := hrun hm3 h1 hb' hz h'
  refine ⟨hfit, hm', max N1 N' + 1, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  exact evalRv_comma (hN1 g (by omega)) (hN' g (by omega))

/-- **The elaborator on `E1 op= E2` where one operand has a floating type and
`E1` must not be evaluated twice** (§6.5.16.2p3): the core expression
evaluates `E1` once and keeps the address it gives (`placePtr`), after the value
of `E2` or, with `before`, before it, and reads and stores the object through
that, as `fpAsgP` and `fpAsgL` say. -/
theorem fpPlaceOp_ok (hs : PSane dm) (hc : ctx.dm = dm) {l r : Ast.Expr} {aop : DataModel.ArithOp} {t : CType}
    {cr : Cl} {ps pp : Pointer} {l0 r1 : EV} {s2 s' : Elab.St} {res : Option EV} {before : Bool}
    (ha2 : PAgrees dm σ s2 ctx env)
    {vq : Bool}
    (hpl : qty dm σ l = some (.lv t ⟨false, vq⟩)) (t1 : l0.t = t) (vol1 : l0.volatile = vq) (ev1 : QL dm ctx env l0.e fun m => qrun dm σ m l)
    (hpr : qty dm σ r = some cr) (t2 : r1.t = cr.vt)
    (ev2 : QR dm ctx env r1.e cr.vt fun m => qval dm σ m r) (hps : stashPtr σ (fcomTy t cr.vt) = some ps)
    {pn : String} (hpp : placeAt σ pn = some pp)
    (hfc : fltConv t cr.vt = true) (hf : ∃ f, FArith.of aop = some f)
    (he : fpPlaceOp aop false before pn l0 { r1 with src := some r } s2 = .ok (res, s')) :
    PKeeps s2 s' ∧ ∃ E, res = some { e := E, t := t } ∧
      QR dm ctx env E t ((if before then fpAsgL else fpAsgP) dm σ vq ps pp l r (binOf aop) t cr.vt
        (fun m => qrun dm σ m l) (fun m => qvalN dm σ m r)) := by
  obtain ⟨f, hf⟩ := hf
  have hot : objTy σ.tags t = true := (qty_wf l hpl).obj (by cases t <;> first | rfl | cases hfc)
  have hfl := fcVal_lv hs hpl
  obtain ⟨a1, a2, a3⟩ := arithTy_obj hfc hot (qty_wf r hpr).vt
  have hkf := fcomTy_frag a1 a2 a3
  obtain ⟨place, qtp, stp, hfindp, -, -, -, hplace⟩ := ha2.obj _ _ _ _ (placeAt_ids hpp)
  unfold fpPlaceOp at he
  obtain ⟨u0, s3, h3, he⟩ := st_bind_ok.1 he
  cases h3
  simp only [t1, vol1, Option.bind_some, ha2.dm] at he
  obtain ⟨T, s5, h5, he⟩ := st_bind_ok.1 he
  rw [show r1.t = cr.vt from t2, commonType_flt a1 a2 a3] at h5
  cases h5
  obtain ⟨o, s5, h5, he⟩ := st_bind_ok.1 he
  have h5' : o = some (.var place qtp stp) ∧ s5 = s2 := by
    simp only [lookupId, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      Except.pure, Except.bind] at h5
    rw [hfindp] at h5
    cases h5; exact ⟨rfl, rfl⟩
  rw [h5'.1, h5'.2] at he
  simp only [Bool.or_false] at he
  obtain ⟨y0, s6, h5, he⟩ := st_bind_ok.1 he
  obtain ⟨k5, qy⟩ := QR.arithConv hs hc ha2.dm ha2.guard (show ({ r1 with src := some r } : EV).t = cr.vt from t2) a2
    (.inr ⟨_, rfl, hkf⟩) (.inl ⟨_, rfl⟩) ev2 (cstOf hs hpr) h5
  have ha5 := ha2.keep k5
  obtain ⟨res0, s7, h6, he⟩ := st_bind_ok.1 he
  obtain ⟨k6, st, rd, body, hS, rfl, hbody⟩ := fpUpdateP_ok (r := r) hs hc ha5 hot hfc a1 rfl hkf hf hfl hps hplace h6
  cases he
  refine ⟨k5.trans k6, _, rfl, ?_⟩
  cases before with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro m hm w m' fp h
    unfold fpAsgP at h
    obtain ⟨⟨y, m1, fr⟩, h0, h⟩ := qbind_ok'.1 h
    obtain ⟨m2, hw2, h⟩ := qbind_ok'.1 h
    obtain ⟨⟨p, m3, fl⟩, h1, h⟩ := qbind_ok'.1 h
    obtain ⟨z, hz, h⟩ := qbind_ok'.1 h
    replace hw2 := lift_eq_ok.1 hw2
    replace hz := lift_eq_ok.1 hz
    dsimp only at hw2 h1 hz h
    obtain ⟨hfy, hm1, N0, hN0⟩ := qy m hm y m1 fr (fpConv_le (fpAt_le hc ha2.fst r) h0)
    obtain ⟨b', rfl, hb'⟩ := hfy.flt
    obtain ⟨hm2, -, w0, N1, hN1⟩ := hS.keep hm hm1 hb' hN0 hw2
    split at h
    · cases h
    rename_i hne
    simp only [ne_eq, Decidable.not_not, SV.toBits] at hne
    rw [hne] at hz
    obtain ⟨P, rfl, hq, hm3, w1, N2, hN2⟩ := addrKept_run hc hplace ev1 hm2 h1
    obtain ⟨hfit, hm', N', hN'⟩ := hbody hm3 hq hb' hz h
    refine ⟨hfit, hm', max N1 (max N2 N') + 2, fun f hf => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
    exact evalRv_comma (hN1 (g + 1) (by omega)) (evalRv_comma (hN2 g (by omega)) (hN' g (by omega)))
  | true =>
    simp only [↓reduceIte]
    intro m hm w m' fp h
    unfold fpAsgL at h
    obtain ⟨⟨p, m1, fl⟩, h1, h⟩ := qbind_ok'.1 h
    obtain ⟨⟨y, m2, fr⟩, h0, h⟩ := qbind_ok'.1 h
    obtain ⟨m3, hw2, h⟩ := qbind_ok'.1 h
    obtain ⟨q, hq, h⟩ := qbind_ok'.1 h
    replace hw2 := lift_eq_ok.1 hw2
    replace hq := lift_eq_ok.1 hq
    dsimp only at hw2 h1 h0 hq h
    split at h
    · cases h
    rename_i hne
    simp only [ne_eq, Decidable.not_not] at hne
    rw [hne] at hq
    obtain ⟨P, rfl, -, hm1, w1, N1, hN1⟩ := addrKept_run hc hplace ev1 hm h1
    obtain ⟨hfy, hm2, N0, hN0⟩ := qy m1 hm1 y m2 fr (fpConv_le (fpAt_le hc ha2.fst r) h0)
    obtain ⟨b', rfl, hb'⟩ := hfy.flt
    obtain ⟨hm3, hz, w0, N2, hN2⟩ := hS.keep hm1 hm2 hb' hN0 hw2
    obtain ⟨hfit, hm', N', hN'⟩ := hbody hm3 hq hb' hz h
    refine ⟨hfit, hm', max N1 (max N2 N') + 2, fun f hf => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
    exact evalRv_comma (hN1 (g + 1) (by omega)) (evalRv_comma (hN2 g (by omega)) (hN' g (by omega)))

/-- The constant 1 of `E++`, converted to the type of `E` (§6.5.2.4p2,
§6.3.1.8p1). -/
theorem one_flt (hs : PSane dm) (hc : ctx.dm = dm) {s s' : Elab.St} (ha : PAgrees dm σ s ctx env) {k : FloatKind}
    {y0 : Expr}
    (h : arithConvC (.float k) { e := .intConst .int 1, t := tInt, src := some oneE } (fcVal dm oneE) s = .ok (y0, s')) :
    PKeeps s s' ∧ QR dm ctx env y0 (.float k)
      (fpConv dm (σ.fpAt dm oneE).fst (.float k) (.int .int) fun m => pure (.int 1, m, {})) := by
  have h1i : dm.inRange .int 1 := by simpa [bit] using inRange_bit hs.sane true
  have hq1 : qty dm σ oneE = some (.rv (.int .int)) := by simp [oneE, qty, h1i]
  have hv1 : (fun m => qval dm σ m oneE) = fun m => .ok (.int 1, m, {}) := by
    funext m
    rw [qval_rvE hq1]
    simp [oneE, qrun, pure, Except.pure]
  have hcst := cstOf hs hq1
  rw [hv1] at hcst
  obtain ⟨k1, q1⟩ := QR.arithConv (env := env) hs hc ha.dm ha.guard rfl (.inl ⟨_, rfl⟩) (.inr ⟨_, rfl, rfl⟩) (.inl ⟨_, rfl⟩)
    (QR.const hc h1i) hcst h
  exact ⟨k1, q1.mono fun m _ w m' fp hw => ⟨fp, fpConv_le (fpAt_le hc ha.fst oneE) hw⟩⟩

/-- The elaborator on `E1++` and `E1--` on an object of a floating type
(§6.5.2.4p2), where `E1` has no side effect (`fpPostStep`, `LvWay.twice`). -/
theorem fpAssignOp_post {bway : LvWay} {pn : String} (hs : PSane dm) (hc : ctx.dm = dm) {l : Ast.Expr} {aop : DataModel.ArithOp} {k : FloatKind}
    {ps : Pointer} {l0 v : EV} {s2 s' : Elab.St} (ha2 : PAgrees dm σ s2 ctx env)
    {vq : Bool} (hv : vq = true → (fltRepr (.float k)).isSome = true)
    (hpl : qty dm σ l = some (.lv (.float k) ⟨false, vq⟩)) (t1 : l0.t = .float k) (b1 : l0.bits = none) (vol1 : l0.volatile = vq)
    (ev1 : QL dm ctx env l0.e fun m => qrun dm σ m l) (hfree : effectFree l0.e = true)
    (hps : stashPtr σ k = some ps) (hf : ∃ f, FArith.of aop = some f) (hpu : pureE l = true)
    (hvl : volIn dm σ l = some false)
    (he : fpAssignOp aop true l0 { e := .intConst .int 1, t := tInt, src := some oneE } .twice bway pn s2 = .ok (v, s')) :
    PKeeps s2 s' ∧ v = { e := v.e, t := .float k } ∧
      QR dm ctx env v.e (.float k) (fpPostBy dm σ vq .twice ps (placePtr σ) l (binOf aop) k (fun m => qrun dm σ m l)) := by
  obtain ⟨f, hf⟩ := hf
  have hot : objTy σ.tags (.float k) = true := (qty_wf l hpl).1
  have hfl := fcVal_lv hs hpl
  have a1 : ArithTy (.float k) := .inr ⟨_, rfl, hot⟩
  have hkk : fcomTy (.float k) (.int .int) = k := by cases k <;> rfl
  unfold fpAssignOp at he
  have hvn : (vq && (fltRepr (.float k)).isNone) = false := by
    cases vq with
    | false => rfl
    | true => simp [hv rfl, ← Option.not_isSome]
  simp only [b1, vol1, hfree, t1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    Bool.and_self] at he
  obtain ⟨ug, sg, hg0, he⟩ := st_bind_ok.1 he
  cases hg0
  simp only [ha2.guard, Bool.false_or, hvn, Bool.false_and, Bool.and_false, Bool.and_self, Bool.false_eq_true, Bool.not_false, ↓reduceIte] at he
  obtain ⟨u0, s3, h3, he⟩ := st_bind_ok.1 he
  cases h3
  simp only [Option.bind_some, ha2.dm] at he
  obtain ⟨T, s5, h5, he⟩ := st_bind_ok.1 he
  rw [show tInt = .int .int from rfl, commonType_flt a1 (.inl ⟨_, rfl⟩) (.inl ⟨_, rfl⟩), hkk] at h5
  cases h5
  dsimp only at he
  obtain ⟨y0, s5, h5, he⟩ := st_bind_ok.1 he
  obtain ⟨k5, qy⟩ := one_flt hs hc ha2 h5
  obtain ⟨res, s6, h6, he⟩ := st_bind_ok.1 he
  obtain ⟨k6, body, rfl, hrun⟩ := fpUpdate_post hs hc (ha2.keep k5) hot hv hf hfl hps ev1 qy h6
  cases he
  refine ⟨k5.trans k6, rfl, ?_⟩
  intro m hm w m' fp h
  unfold fpPostBy at h
  obtain ⟨⟨p, m1, fl⟩, h1, h2⟩ := qbind_ok'.1 h
  clear h
  obtain rfl := (qrun_quiet l (pureE_quietE hpu) hpl hvl _ _ _ _ h1).1
  exact hrun hm h1 h2

/-- The elaborator on `E1++` and `E1--` on an object of a floating type
(§6.5.2.4p2), where `E1` must not be evaluated twice (`fpPlaceOp_ok`). -/
theorem fpPlaceOp_post (hs : PSane dm) (hc : ctx.dm = dm) {l : Ast.Expr} {aop : DataModel.ArithOp} {k : FloatKind}
    {ps pp : Pointer} {l0 : EV} {s2 s' : Elab.St} {res : Option EV} {before : Bool} {way : LvWay}
    (ha2 : PAgrees dm σ s2 ctx env)
    {vq : Bool} (hv : vq = true → (fltRepr (.float k)).isSome = true)
    (hpl : qty dm σ l = some (.lv (.float k) ⟨false, vq⟩)) (t1 : l0.t = .float k) (vol1 : l0.volatile = vq) (ev1 : QL dm ctx env l0.e fun m => qrun dm σ m l)
    (hps : stashPtr σ k = some ps) (hpp : placePtr σ = some pp) (hf : ∃ f, FArith.of aop = some f)
    (hw : way = .after ∨ way = .before)
    (he : fpPlaceOp aop true before placeName l0 { e := .intConst .int 1, t := tInt, src := some oneE } s2 = .ok (res, s')) :
    PKeeps s2 s' ∧ ∃ E, res = some { e := E, t := .float k } ∧
      QR dm ctx env E (.float k) (fpPostBy dm σ vq way ps (placePtr σ) l (binOf aop) k (fun m => qrun dm σ m l)) := by
  obtain ⟨f, hf⟩ := hf
  have hot : objTy σ.tags (.float k) = true := (qty_wf l hpl).1
  have hfl := fcVal_lv hs hpl
  have a1 : ArithTy (.float k) := .inr ⟨_, rfl, hot⟩
  have hkk : fcomTy (.float k) (.int .int) = k := by cases k <;> rfl
  obtain ⟨place, qtp, stp, hfindp, -, -, -, hplace⟩ := ha2.obj _ _ _ _ (placeAt_ids hpp)
  unfold fpPlaceOp at he
  obtain ⟨u0, s3, h3, he⟩ := st_bind_ok.1 he
  cases h3
  simp only [t1, vol1, Option.bind_some, ha2.dm] at he
  obtain ⟨T, s5, h5, he⟩ := st_bind_ok.1 he
  rw [show tInt = .int .int from rfl, commonType_flt a1 (.inl ⟨_, rfl⟩) (.inl ⟨_, rfl⟩), hkk] at h5
  cases h5
  obtain ⟨o, s5, h5, he⟩ := st_bind_ok.1 he
  have h5' : o = some (.var place qtp stp) ∧ s5 = s2 := by
    simp only [lookupId, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      Except.pure, Except.bind] at h5
    rw [hfindp] at h5
    cases h5; exact ⟨rfl, rfl⟩
  rw [h5'.1, h5'.2] at he
  simp only [Bool.or_true, ↓reduceIte] at he
  obtain ⟨y0, s6, h5, he⟩ := st_bind_ok.1 he
  obtain ⟨k5, qy⟩ := one_flt hs hc ha2 h5
  obtain ⟨res0, s7, h6, he⟩ := st_bind_ok.1 he
  have hrun := fun fl : BFoot => fpUpdate_post hs hc (ha2.keep k5) hot hv hf hfl hps
    (QL.kept (dm := dm) hc (.float k) hplace fl) qy h6
  obtain ⟨k6, body, rfl, -⟩ := hrun {}
  cases he
  refine ⟨k5.trans k6, _, rfl, ?_⟩
  intro m hm w m' fp h
  have h : (addrKept dm σ pp (.float k) (fun m => qrun dm σ m l) m >>= fun x =>
      fpPostStep dm σ vq ps l (binOf aop) k x.1 x.2.2 x.2.1) = .ok (w, m', fp) := by
    rcases hw with rfl | rfl <;> (rw [hpp] at h; exact h)
  obtain ⟨⟨p, m1, fl⟩, h1, h⟩ := qbind_ok'.1 h
  obtain ⟨P, rfl, hq, hm1, w1, N1, hN1⟩ := addrKept_run hc hplace ev1 hm h1
  obtain ⟨-, body', hres, hr⟩ := hrun fl
  cases hres
  obtain ⟨hfit, hm', N', hN'⟩ := hr hm1 (by rw [hq]; rfl) h
  refine ⟨hfit, hm', max N1 N' + 1, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  exact evalRv_comma (hN1 g (by omega)) (hN' g (by omega))

/-- The elaborator on a compound assignment, or `++` or `--`, where one
operand has a floating type: `Elab.fpAssignOp`, with the constant 1 for
`++` and `--` (§6.5.3.1p2). -/
theorem assignOpEV_flt {aop : DataModel.ArithOp} {post : Bool} {l r v : EV} {s s' : Elab.St} {tr : CType}
    {way : LvWay} {bway : LvWay} {pn : String} (hf : fltConv l.t tr = true) (hr : r.t = tr) (he : assignOpEV aop post l r way bway pn s = .ok (v, s')) :
    fpAssignOp aop post l { r with src := r.src.or (some oneE) } way bway pn s = .ok (v, s') := by
  have hc : (isFloat l.t || (isInt l.t && isFloat r.t)) = true := by
    rw [hr]
    cases h : l.t <;> cases h' : tr <;> rw [h, h'] at hf <;> first | (cases hf; done) | rfl
  unfold assignOpEV at he
  simp only [bind, StateT.bind, Except.bind] at he
  cases hR : requireModifiable l s with
  | error e => rw [hR] at he; cases he
  | ok us =>
    obtain ⟨u, s2⟩ := us
    have := requireModifiable_st hR
    subst this
    rw [hR] at he
    simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, hc, ↓reduceIte] at he
    cases hx : fpAssignOp aop post l { r with src := r.src.or (some oneE) } way bway pn s2 with
    | error e => rw [show (some (Ast.Expr.const (.int 1 .int))) = some oneE from rfl, hx] at he; cases he
    | ok x => rw [show (some (Ast.Expr.const (.int 1 .int))) = some oneE from rfl, hx] at he; exact he

/-- A way that `lvWay` gives is one of `formWay`. -/
theorem formWay_of_lvWay {l r : Ast.Expr} {vl : Option Bool} {pl : Bool} (h : lvWay σ l r vl pl ≠ .none) :
    formWay (nfId σ) l r ≠ .none := fun h0 => h (by
  unfold lvWay; rw [h0]; cases vl <;> cases pl <;> rfl)

/-- A way of `bfWay` is one of `formWay`. -/
theorem formWay_of_bfWay {P : String → Option Bool} {l r : Ast.Expr} (h : bfWay P l r ≠ .none) :
    formWay P l r ≠ .none := by
  by_cases hp : pureE l = true
  · unfold formWay; rw [if_pos hp]; decide
  · have hb : bfBase l = false := by
      cases hb : bfBase l with
      | false => rfl
      | true => exact absurd (bfBase_pureE _ hb) hp
    unfold bfWay at h
    rwa [hb, if_neg (by decide), if_neg hp] at h

/-- The name of the object for the address of one that is not volatile. -/
theorem placeNm_nv {b : Bool} (h : b = false) (w : LvWay) (r : Ast.Expr) : placeNm w r = placeNm (placeWay b w) r := by
  rw [h]; rfl

/-- The elaborator and the semantics keep the address in the same object
(`Elab.placeNm`). -/
theorem placeNm_of {s : Elab.St} (ha : PAgrees dm σ s ctx env) {l r : Ast.Expr} (h : formWay (nfId σ) l r ≠ .none) :
    placeNm (formWay (nfVar s) l r) r = placeNm (formWay (nfId σ) l r) r := by
  rw [formWay_mono (nfVar_of ha) h]

/-- `Elab.fpAssignOp` on `E1 op= E2`, by the way in which the implementation
finds the object (`fpAsgBy`): the elaborator and the semantics take the same
(`lvWay_cases`, `elab_vol`). -/
theorem fpAsgBy_ok (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} (ih : ElabBelow dm σ ctx env (n + 1))
    {l r : Ast.Expr} {aop : DataModel.ArithOp} {t : CType}
    {bway : LvWay} {pn : String} {cr : Cl} {ps : Pointer} {l0 r1 v : EV} {s s1 s2 s' : Elab.St} (ha : PAgrees dm σ s ctx env)
    (h1 : elabExpr n l s = .ok (l0, s1)) (ha2 : PAgrees dm σ s2 ctx env)
    {vq : Bool} (htw : ldVol t vq = true → effectFree l0.e = true)
    (hpl : qty dm σ l = some (.lv t ⟨false, vq⟩)) (t1 : l0.t = t) (b1 : l0.bits = none) (vol1 : l0.volatile = vq)
    (ev1 : QL dm ctx env l0.e fun m => qrun dm σ m l)
    (hpr : qty dm σ r = some cr) (t2 : r1.t = cr.vt)
    (ev2 : QR dm ctx env r1.e cr.vt fun m => qval dm σ m r) (hps : stashPtr σ (fcomTy t cr.vt) = some ps)
    (hfc : fltConv t cr.vt = true) (hf : ∃ f, FArith.of aop = some f)
    (hway : lvWay σ l r (ldIn t vq (volIn dm σ l)) (placeAt σ pn).isSome ≠ .none)
    {P : String → Option Bool} (hP : ∀ x b, nfId σ x = some b → P x = some b)
    (he : fpAssignOp aop false l0 { r1 with src := some r } (formWay P l r) bway pn s2 = .ok (v, s')) :
    PKeeps s2 s' ∧ ∃ E, v = { e := E, t := t } ∧
      QR dm ctx env E t (fpAsgBy dm σ vq (lvWay σ l r (ldIn t vq (volIn dm σ l)) (placeAt σ pn).isSome) ps (placeAt σ pn) l r (binOf aop)
        t cr.vt (fun m => qrun dm σ m l) (fun m => qvalN dm σ m r)) := by
  have a1 : ArithTy t := (arithTy_obj hfc ((qty_wf l hpl).obj (by cases t <;> first | rfl | cases hfc)) (qty_wf r hpr).vt).1
  -- the address is kept
  have key : ∀ {w : LvWay}, (w == .twice && effectFree l0.e && !ldVol t vq) = false → w ≠ .none → (placeAt σ pn).isSome = true →
      fpAssignOp aop false l0 { r1 with src := some r } w bway pn s2 = .ok (v, s') →
      PKeeps s2 s' ∧ ∃ E pp, placeAt σ pn = some pp ∧ v = { e := E, t := t } ∧
        QR dm ctx env E t ((if w == .before then fpAsgL else fpAsgP) dm σ vq ps pp l r (binOf aop) t cr.vt
          (fun m => qrun dm σ m l) (fun m => qvalN dm σ m r)) := by
    intro w h2 hw hpl' he
    obtain ⟨pp, hpp⟩ := Option.isSome_iff_exists.1 hpl'
    unfold fpAssignOp at he
    have hvn : (vq && (ldVol t vq && !effectFree l0.e)) = false := by
      cases hl : ldVol t vq with
      | false => simp
      | true => simp [htw hl]
    simp only [b1, vol1, t1, ldVol_isNone a1, h2, bne_iff_ne, ne_eq, hw, not_false_eq_true, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte] at he
    obtain ⟨ug, sg, hg0, he⟩ := st_bind_ok.1 he
    cases hg0
    simp only [ha2.guard, Bool.false_or, hvn, Bool.false_eq_true, Bool.not_false, ↓reduceIte] at he
    obtain ⟨u0, s5, h5, he⟩ := st_bind_ok.1 he
    obtain ⟨k3, E, rfl, q3⟩ := fpPlaceOp_ok hs hc ha2 hpl t1 vol1 ev1 hpr t2 ev2 hps hpp hfc hf h5
    cases he
    exact ⟨k3, E, pp, hpp, rfl, q3⟩
  rcases lvWay_cases hP hway with ⟨hw, hpu, hvl, hl⟩ | ⟨hpl', hw, hl⟩ | ⟨hpl', hw, hl⟩
  · have hld : ldVol t vq = false := by
      cases hl : ldVol t vq with
      | false => rfl
      | true => unfold ldIn at hvl; rw [if_pos hl] at hvl; cases h : volIn dm σ l <;> rw [h] at hvl <;> cases hvl
    replace hvl : volIn dm σ l = some false := by simpa [ldIn, hld] using hvl
    have hfree : effectFree l0.e = true := (elab_vol hs hc ih l n (by omega) (pureE_quietE hpu) ha hpl hvl h1).1
    rw [hw] at he
    obtain ⟨k3, e3, q3⟩ := fpAssignOp_ok hs hc ha2 (fltRepr_vol a1 hld) hpl t1 b1 vol1 ev1 hfree hpr t2 ev2 hps hfc hf hpu hvl he
    exact ⟨k3, _, e3, by rw [hl]; exact q3⟩
  · have h2 : (formWay P l r == .twice && effectFree l0.e && !ldVol t vq) = false := by
      rcases hw with ⟨-, hpu, hvl⟩ | hw
      · cases hld : ldVol t vq with
        | true => simp
        | false =>
        replace hvl : volIn dm σ l = some true := by simpa [ldIn, hld] using hvl
        rw [(elab_vol hs hc ih l n (by omega) (pureE_quietE hpu) ha hpl hvl h1).1]; simp
      · rw [hw]; rfl
    have h3 : (formWay P l r == .before) = false := by rcases hw with ⟨hw, -⟩ | hw <;> rw [hw] <;> rfl
    obtain ⟨k3, E, pp, hpp, e3, q3⟩ := key h2 (by rcases hw with ⟨hw, -⟩ | hw <;> rw [hw] <;> decide) hpl' he
    rw [h3] at q3
    exact ⟨k3, E, e3, by rw [hl, hpp]; exact q3⟩
  · obtain ⟨k3, E, pp, hpp, e3, q3⟩ := key (by rw [hw]; rfl) (by rw [hw]; decide) hpl' he
    rw [hw] at q3
    exact ⟨k3, E, e3, by rw [hl, hpp]; exact q3⟩

/-- What the elaborator gives for a compound assignment where one operand
has a floating type (§6.5.16.2p2, p3), if it is right for the operands. -/
theorem elab_fltAsg (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} (ih : ElabBelow dm σ ctx env (n + 1))
    {op : String} {l r : Ast.Expr} {aop : DataModel.ArithOp} {t : CType} {cr : Cl} {v : EV} {s s' : Elab.St}
    (ha : PAgrees dm σ s ctx env) (hop : ¬ op = "=") (haop : compoundOf op = some aop)
    {vq : Bool}
    (hpl : qty dm σ l = some (.lv t ⟨false, vq⟩)) (hpr : qty dm σ r = some cr)
    (hfa : fasgOk σ l r (ldIn t vq (volIn dm σ l)) (placeFor σ l r).isSome (stashPtr σ (fcomTy t cr.vt)).isSome aop t cr.vt = true)
    (he : elabExpr (n + 1) (.assign op l r) s = .ok (v, s')) :
    QRes dm σ ctx env (.assign op l r) s v s' (.rv t) := by
  have htc : compTy t = false := by
    have := (fasgOk_some hfa).1
    cases t <;> first | rfl | cases this
  rw [elabExpr] at he
  split at he <;> try contradiction
  all_goals (rename_i hx; cases hx)
  all_goals try exact absurd rfl hop
  el_simp at he
  obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
  obtain ⟨⟨r0, s3⟩, h3, he⟩ := bind_ok.1 he
  obtain ⟨⟨r1, s4⟩, h4, he⟩ := bind_ok.1 he
  simp only [assignArith_eq, haop] at he
  have hl := (ih l n (by omega) ha hpl h1).lv
  have hl' := hl
  obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1, htw⟩ := hl'
  have ha1 := ha.keep k1
  obtain ⟨k2, -, -, t2, ev2⟩ := (ih r n (by omega) ha1 hpr h3).rval hs hc ha1 hpr h4
  have he := assignOpEV_flt (r := { r1 with src := some r }) (tr := cr.vt) (by rw [t1]; exact (fasgOk_some hfa).1) t2 he
  simp only [Option.some_or] at he
  obtain ⟨hfc, hf, hsc, hway⟩ := fasgOk_some hfa
  obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.1 hsc
  have hnfl : (!isFloat l1.t && !isFloat r1.t) = false := by
    rw [t1, t2]
    cases t <;> cases hcv : cr.vt <;> rw [hcv] at hfc <;> first | rfl | cases hfc
  rw [← placeNm_nv (b := l1.volatile && (l1.bits.isNone && (!isFloat l1.t && !isFloat r1.t))) (by
    rw [hnfl]; simp), placeNm_of (ha1.keep k2) (formWay_of_lvWay hway)] at he
  obtain ⟨k3, E, rfl, q3⟩ := fpAsgBy_ok hs hc ih ha h1 (ha1.keep k2) (fun h => (htw h).1) hpl t1 b1 vol1 ev1 hpr t2 ev2 hps hfc hf hway (nfVar_of (ha1.keep k2)) he
  have hnv : NVOk (.assign op l r) { e := E, t := t } = true := NVOk.ofT (t := t) rfl rfl htc
  refine ⟨(k1.trans k2).trans k3, rfl, rfl, hnv, rfl, ?_⟩
  refine q3.mono fun m _ x m' fp hx => ⟨fp, ?_⟩
  cases t with
  | int k =>
    cases vq <;>
      simpa [qrun, qvalN, qval, qrun_qconvN, hop, haop, hpl, vkind, vptr_arith hfc, hpr, hfc, hps, placeFor, ldIn, ldVol] using hx
  | float k => simpa [qrun, qvalN, qval, qrun_qconvN, hop, haop, hpl, vptr_arith hfc, hpr, hfc, hps, placeFor] using hx
  | _ => cases hfc

/-- What it gives for `++E` and `--E` of a floating type (§6.5.3.1p2). -/
theorem elab_fltPre (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} (ih : ElabBelow dm σ ctx env (n + 1))
    {dec : Bool} {l : Ast.Expr} {k : FloatKind} {v : EV} {s s' : Elab.St}
    (ha : PAgrees dm σ s ctx env) {vq : Bool}
    (hpl : qty dm σ l = some (.lv (.float k) ⟨false, vq⟩))
    (hsc : (stashPtr σ k).isSome = true) (hway : lvWay σ l oneE (ldIn (.float k) vq (volIn dm σ l)) (placePtr σ).isSome ≠ .none)
    (he : elabExpr (n + 1) (.prefix dec l) s = .ok (v, s')) :
    QRes dm σ ctx env (.prefix dec l) s v s' (.rv (.float k)) := by
  rw [elabExpr] at he
  el_simp at he
  obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
  obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1, htw⟩ := (ih l n (by omega) ha hpl h1).lv
  obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.1 hsc
  have hkk : fcomTy (.float k) (.int .int) = k := by cases k <;> rfl
  have h1i : dm.inRange .int 1 := by simpa [bit] using inRange_bit hs.sane true
  have hq1 : qty dm σ oneE = some (.rv (.int .int)) := by simp [oneE, qty, h1i]
  have hv1 : (fun m => qval dm σ m oneE) = fun m => .ok (.int 1, m, {}) := by
    funext m
    rw [qval_rvE hq1]
    simp [oneE, qrun, pure, Except.pure]
  have hv2 : (fun m => qvalN dm σ m oneE) = fun m => .ok (.int 1, m, {}) := by
    unfold qvalN; rw [hv1]; rfl
  have he := assignOpEV_flt (r := { e := .intConst .int 1, t := tInt }) (tr := .int .int) (by rw [t1]; rfl) rfl he
  simp only [Option.none_or] at he
  obtain ⟨k3, E, rfl, q3⟩ := fpAsgBy_ok (r1 := { e := .intConst .int 1, t := tInt }) hs hc ih ha h1 (ha.keep k1)
    (fun h => (htw h).1) hpl t1 b1 vol1 ev1 hq1 rfl (by rw [hv1]; exact QR.const hc h1i) (show stashPtr σ (fcomTy _ (.int .int)) = _ from by rw [hkk]; exact hps) rfl
    (by cases dec <;> exact ⟨_, rfl⟩) hway (nfVar_of (ha.keep k1)) he
  have hnv : NVOk (.prefix dec l) { e := E, t := .float k } = true := NVOk.ofT (t := .float k) rfl rfl rfl
  refine ⟨k1.trans k3, rfl, rfl, hnv, rfl, ?_⟩
  refine q3.mono fun m _ x m' fp hx => ⟨fp, ?_⟩
  rw [hv2]
  simpa [qrun, qval, hpl, fltTyp, Cl.vt, pure, Except.pure, hps, hkk, placePtr] using hx

/-- What it gives for `E++` and `E--` of a floating type (§6.5.2.4p2). -/
theorem elab_fltPost (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} (ih : ElabBelow dm σ ctx env (n + 1))
    {dec : Bool} {l : Ast.Expr} {k : FloatKind} {v : EV} {s s' : Elab.St}
    (ha : PAgrees dm σ s ctx env) {vq : Bool} (hv : vq = true → (fltRepr (.float k)).isSome = true)
    (hpl : qty dm σ l = some (.lv (.float k) ⟨false, vq⟩))
    (hsc : (stashPtr σ k).isSome = true) (hway : lvWay σ l oneE (volIn dm σ l) (placePtr σ).isSome ≠ .none)
    (he : elabExpr (n + 1) (.postfix dec l) s = .ok (v, s')) :
    QRes dm σ ctx env (.postfix dec l) s v s' (.rv (.float k)) := by
  rw [elabExpr] at he
  el_simp at he
  obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
  obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1, -⟩ := (ih l n (by omega) ha hpl h1).lv
  obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.1 hsc
  have ha1 := ha.keep k1
  have he := assignOpEV_flt (r := { e := .intConst .int 1, t := tInt }) (tr := .int .int) (by rw [t1]; rfl) rfl he
  simp only [Option.none_or] at he
  have hf : ∃ f, FArith.of (if dec = true then .sub else .add) = some f := by cases dec <;> exact ⟨_, rfl⟩
  have fin : PKeeps s1 s' ∧ ∃ E, v = { e := E, t := .float k } ∧
      QR dm ctx env E (.float k) (fpPostBy dm σ vq (lvWay σ l oneE (volIn dm σ l) (placePtr σ).isSome) ps (placePtr σ) l
        (binOf (if dec = true then .sub else .add)) k (fun m => qrun dm σ m l)) := by
    have key : ∀ {w w' : LvWay} {bway : LvWay}, (w == .twice && effectFree l1.e) = false → w ≠ .none → (placePtr σ).isSome = true →
        w' = .after ∨ w' = .before →
        fpAssignOp (if dec = true then .sub else .add) true l1 { e := .intConst .int 1, t := tInt, src := some oneE } w bway placeName s1 = .ok (v, s') →
        PKeeps s1 s' ∧ ∃ E, v = { e := E, t := .float k } ∧
          QR dm ctx env E (.float k) (fpPostBy dm σ vq w' ps (placePtr σ) l
            (binOf (if dec = true then .sub else .add)) k (fun m => qrun dm σ m l)) := by
      intro w w' _ h2 hw hpl' hw' he
      obtain ⟨pp, hpp⟩ := Option.isSome_iff_exists.1 hpl'
      unfold fpAssignOp at he
      have hvn : (vq && (fltRepr (.float k)).isNone) = false := by
        cases vq with
        | false => rfl
        | true => simp [hv rfl, ← Option.not_isSome]
      simp only [b1, vol1, h2, t1, bne_iff_ne, ne_eq, hw, not_false_eq_true, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte] at he
      obtain ⟨ug, sg, hg0, he⟩ := st_bind_ok.1 he
      cases hg0
      simp only [ha1.guard, Bool.false_or, hvn, Bool.false_and, Bool.and_false, Bool.not_false, Bool.and_true, h2, Bool.false_eq_true, ↓reduceIte] at he
      obtain ⟨u0, s5, h5, he⟩ := st_bind_ok.1 he
      obtain ⟨k3, E, rfl, q3⟩ := fpPlaceOp_post hs hc ha1 hv hpl t1 vol1 ev1 hps hpp hf hw' h5
      cases he
      exact ⟨k3, E, rfl, q3⟩
    rcases lvWay_cases (nfVar_of ha1) hway with ⟨hw, hpu, hvl, hl⟩ | ⟨hpl', hw, hl⟩ | ⟨hpl', hw, hl⟩
    · have hfree : effectFree l1.e = true := (elab_vol hs hc ih l n (by omega) (pureE_quietE hpu) ha hpl hvl h1).1
      rw [show formWay (nfVar s1) l (.const (.int 1 .int)) = _ from hw] at he
      obtain ⟨k3, e3, q3⟩ := fpAssignOp_post hs hc ha1 hv hpl t1 b1 vol1 ev1 hfree hps hf hpu hvl he
      exact ⟨k3, _, e3, by rw [hl]; exact q3⟩
    · have h2 : (formWay (nfVar s1) l oneE == .twice && effectFree l1.e) = false := by
        rcases hw with ⟨-, hpu, hvl⟩ | hw
        · rw [(elab_vol hs hc ih l n (by omega) (pureE_quietE hpu) ha hpl hvl h1).1]; simp
        · rw [hw]; rfl
      rw [hl]
      exact key h2 (by rcases hw with ⟨hw, -⟩ | hw <;> rw [hw] <;> decide) hpl' (.inl rfl) he
    · rw [hl]
      exact key (w := formWay (nfVar s1) l oneE) (by rw [hw]; rfl) (by rw [hw]; decide) hpl' (.inr rfl) he
  obtain ⟨k3, E, rfl, q3⟩ := fin
  have hnv : NVOk (.postfix dec l) { e := E, t := .float k } = true := NVOk.ofT (t := .float k) rfl rfl rfl
  refine ⟨k1.trans k3, rfl, rfl, hnv, rfl, ?_⟩
  refine q3.mono fun m _ x m' fp hx => ⟨fp, ?_⟩
  simpa [qrun, hpl, hps] using hx

end safecc.Front.Sem
