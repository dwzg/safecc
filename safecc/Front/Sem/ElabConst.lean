-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabTyName
import safecc.Front.Sem.LStmt
import safecc.Front.Sem.ConstVal

/-!
# Integer constant expressions folded by the elaborator, in any scope

The size of an array (§6.7.6.2p1), an array designator (§6.7.9p6) and
the constant of a `case` label (§6.8.4.2p3) are integer constant
expressions (§6.6p6), which the elaborator folds with `Elab.elabICE`. The
surface semantics takes their values with `iceVal`.

`elabICE_ice` says that `elabICE` gives the type and the value `iceVal`
gives an integer constant expression of the fragment, and leaves the
elaborator's state as it is. Unlike `elabICE_iceVal`, it needs no core
context: only that the elaborator's scopes have the enumeration constants
and the structure and union tags of the surface semantics (`IceAgrees`),
so it holds at file scope as in a function. It is a refinement: it says
nothing where the elaborator fails.
-/

namespace safecc.Front.Sem

open safecc.C safecc.Front.Elab

variable {dm : DataModel} {σ : PEnv}

/-- The elaborator's state agrees with the identifiers in scope `σ` on
what an integer constant expression may use (§6.6p6): the data model,
the enumeration constants (§6.4.4.3) and the structure and union tags,
which a type name in a cast may name (§6.7.2.3p4). -/
structure IceAgrees (dm : DataModel) (σ : PEnv) (s : Elab.St) : Prop where
  dm : s.dm = dm
  enum : ∀ x v, σ.ids x = some (.enumC v) → s.ids.findSome? (·.lookup x) = some (.enumConst v)
  stag : ∀ tg k c, σ.stags tg = some (k, c) →
    s.tags.findSome? (·.lookup tg) = some { isEnum := false, kind := k, core := c }

theorem PAgrees.ice {s : Elab.St} {ctx : Ctx Stmt} {env : C.Env} (h : PAgrees dm σ s ctx env) :
    IceAgrees dm σ s :=
  ⟨h.dm, h.enum, h.stag⟩

/-- The enumeration constants in scope depend on the identifiers only. -/
theorem PEnv.ecs_of_ids {σ τ : PEnv} (h : σ.ids = τ.ids) : σ.ecs = τ.ecs := by
  unfold PEnv.ecs; rw [h]

/-- The agreement of enumeration constants (`PEnv.ofEcs`) depends on the
data model and the identifiers in scope only. -/
theorem IceAgrees.of_ids {ec : String → Option Int} {s s' : Elab.St}
    (h : IceAgrees dm (PEnv.ofEcs ec) s) (hi : s'.ids = s.ids) (hd : s'.dm = dm) :
    IceAgrees dm (PEnv.ofEcs ec) s' :=
  ⟨hd, by rw [hi]; exact h.enum, fun _ _ _ h => by simp [PEnv.ofEcs] at h⟩

/-- Without enumeration constants or tags (`PEnv.noIds`), the state need
only have the data model. -/
theorem IceAgrees.noIds {s : Elab.St} (h : s.dm = dm) : IceAgrees dm PEnv.noIds s :=
  ⟨h, fun _ _ h => by simp [PEnv.noIds] at h, fun _ _ _ h => by simp [PEnv.noIds] at h⟩

theorem szKind_eq (dm : DataModel) : sizeKind dm = szKind dm := rfl

/-- What `szVal` gives: the size or the alignment of a complete type, in
the range of `size_t` (§6.5.3.4p2, p3, p5). -/
theorem szVal_some {E : TypeEnv} {al : Bool} {t : CType} {z : Nat} (h : szVal dm E al t = some z) :
    ∃ n a, sizeAlign dm E t = some (n, a) ∧ z = (if al then a else n) ∧
      dm.inRange (szKind dm) (z : Int) := by
  unfold szVal at h
  rcases ht : sizeAlign dm E t with _ | ⟨n, a⟩ <;> rw [ht] at h
  · cases h
  simp only [Option.bind_some] at h
  by_cases hr : dm.inRange (szKind dm) (((if al then a else n : Nat)) : Int)
  · rw [if_pos hr] at h; cases h; exact ⟨n, a, rfl, rfl, hr⟩
  · rw [if_neg hr] at h; cases h

/-- The size and the alignment of a type do not change where more types
are complete (`TExt`). -/
theorem szVal_ext {E E' : TypeEnv} (hx : TExt E E') {al : Bool} {t : CType} {z : Nat}
    (h : szVal dm E al t = some z) : szVal dm E' al t = some z := by
  obtain ⟨n, a, ht, rfl, hr⟩ := szVal_some h
  simp only [szVal, sizeAlign_ext hx t ht, Option.bind_some]
  rw [if_pos hr]

theorem szVal_inRange {E : TypeEnv} {al : Bool} {t : CType} {z : Nat}
    (h : szVal dm E al t = some z) : dm.inRange (szKind dm) (z : Int) := by
  obtain ⟨_, _, _, _, hr⟩ := szVal_some h
  exact hr

/-- The elaborator's `sizeof` of a type (`Elab.sizeOf`): what `szVal`
gives (§6.5.3.4p2). -/
theorem elab_sizeOf {s : Elab.St} {t : CType} {z : Nat}
    (h : szVal s.dm s.tenv false t = some z) : Elab.sizeOf t s = .ok (z, s) := by
  obtain ⟨n, a, ht, rfl, -⟩ := szVal_some h
  simp [Elab.sizeOf, ht, get, getThe, MonadStateOf.get, StateT.get, bind,
    StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

/-- The elaborator's `_Alignof` of a type (`Elab.alignOf`): what `szVal`
gives (§6.5.3.4p3). -/
theorem elab_alignOf {s : Elab.St} {t : CType} {z : Nat}
    (h : szVal s.dm s.tenv true t = some z) : Elab.alignOf t s = .ok (z, s) := by
  obtain ⟨n, a, ht, rfl, -⟩ := szVal_some h
  simp [Elab.alignOf, ht, get, getThe, MonadStateOf.get, StateT.get, bind,
    StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

theorem omap_toOption {α β : Type} {e : Except UB α} {f : α → β} {p : β} :
    Option.map f e.toOption = some p ↔ ∃ z, e = .ok z ∧ f z = p := by
  cases e <;> simp [Except.toOption]

theorem okVal_ok {α : Type} {e : Except UB α} {z : α} (h : e = .ok z) : okVal e = some z := by
  subst h; rfl

/-- A floating constant (`fltImm`) is a value of a floating type. -/
theorem fltImm_flt : ∀ {e : Ast.Expr} {c : CstV}, fltImm dm e = some c →
    ∃ (sp : String) (k : FloatKind) (b : Nat), c = .flt k b ∧ fltConst sp = some (k, b) ∧ k ≠ .longDouble
  | .const (.float sp), c, h => by
    simp only [fltImm, fcVal, fcValG] at h
    obtain ⟨⟨k, b⟩, hf, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · cases h
    rename_i hk
    cases h
    exact ⟨sp, k, b, rfl, hf, by simpa using hk⟩
  | .paren e, c, h => by simp only [fltImm] at h; exact fltImm_flt h
  | .const (.int ..), _, h | .const (.char ..), _, h | .const (.kw _), _, h | .const (.ident _), _, h
  | .const (.str ..), _, h | .const (.punct _), _, h
  | .ident _, _, h | .unary .., _, h | .binary .., _, h | .cond .., _, h | .string _, _, h
  | .generic .., _, h | .index .., _, h | .call .., _, h | .member .., _, h | .postfix .., _, h
  | .trailing .., _, h | .compound .., _, h | .prefix .., _, h | .sizeofE _, _, h | .sizeofT _, _, h
  | .alignofT _, _, h | .assign .., _, h | .comma .., _, h | .cast .., _, h => by simp [fltImm] at h

theorem fltImm_fcVal : ∀ {e : Ast.Expr} {c : CstV}, fltImm dm e = some c → fcVal dm e = some c
  | .const (.float sp), c, h => h
  | .paren e, c, h => by simp only [fltImm] at h; simp only [fcVal, fcValG]; exact fltImm_fcVal h
  | .const (.int ..), _, h | .const (.char ..), _, h | .const (.kw _), _, h | .const (.ident _), _, h
  | .const (.str ..), _, h | .const (.punct _), _, h
  | .ident _, _, h | .unary .., _, h | .binary .., _, h | .cond .., _, h | .string _, _, h
  | .generic .., _, h | .index .., _, h | .call .., _, h | .member .., _, h | .postfix .., _, h
  | .trailing .., _, h | .compound .., _, h | .prefix .., _, h | .sizeofE _, _, h | .sizeofT _, _, h
  | .alignofT _, _, h | .assign .., _, h | .comma .., _, h | .cast .., _, h => by simp [fltImm] at h

/-- A floating value converted to an integer type is one of that type
(§6.3.1.4p1, §6.3.1.2). -/
theorem conv_flt_int (hs : Sane dm) {k : FloatKind} {b : Nat} {i j : IntKind} {x : Int}
    (h : (CstV.flt k b).conv dm (.int i) = some (.int j x)) : j = i ∧ dm.inRange i x := by
  simp only [CstV.conv, CstV.ty, convOp, reduceCtorEq, ↓reduceIte] at h
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
  cases v with
  | flt k' b' => simp only [FVal.cst] at h; split at h <;> cases h
  | int z =>
    simp only [FVal.cst, Option.some.injEq, CstV.int.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    have hb : ∀ b, dm.inRange .bool (bit b) := by
      intro b
      have := dm.convert_inRange .bool (bit b) (hs.width _)
      rwa [show dm.convert .bool (bit b) = bit b by cases b <;> rfl] at this
    by_cases hi : i = .bool
    · subst hi
      simp only [FOp.val, fbit, Option.some.injEq, FVal.int.injEq] at hv
      subst hv
      simpa [bit] using hb (Ieee.nonzero (fmtOf k) b)
    · simp only [FOp.val] at hv
      split at hv
      · split at hv
        · rename_i hr; cases hv; exact hr
        · cases hv
      · cases hv

/-- The value of an integer constant expression is one of its type
(§6.6p4): an operation whose result is not representable has no value. -/
theorem iceValS_inRange (hs : Sane dm) {td : String → Option (CType × Qual)}
    {sz : Ast.Expr → Option Nat} {gen : Ast.Expr → Option (IntKind × Int)}
    (hz : ∀ e z, sz e = some z → dm.inRange (szKind dm) (z : Int)) (hg : ∀ e k x, gen e = some (k, x) → dm.inRange k x) :
    ∀ (e : Ast.Expr) {k : IntKind} {x : Int}, iceValS dm σ td sz gen e = some (k, x) → dm.inRange k x
  | .const (.int v k'), k, x, h | .const (.char v k'), k, x, h => by
    simp only [iceValS] at h
    split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    assumption
  | .ident y, k, x, h => by
    simp only [iceValS] at h
    split at h
    · cases h
    split at h
    · split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
      obtain ⟨rfl, rfl⟩ := h
      assumption
    · cases h
  | .paren e, k, x, h => by
    simp only [iceValS] at h
    exact iceValS_inRange hs hz hg e h
  | .unary op e, k, x, h => by
    simp only [iceValS] at h
    rcases he : iceValS dm σ td sz gen e with _ | ⟨k0, x0⟩ <;> rw [he] at h
    · cases h
    dsimp only at h
    by_cases h1 : op = "+"
    · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact dm.convert_inRange _ _ (hs.width _)
    by_cases h2 : op = "-"
    · simp only [h2, ↓reduceIte] at h
      obtain ⟨z, hz, hz'⟩ := omap_toOption.1 h
      cases hz'
      exact dm.neg_inRange _ _ _ (hs.width _) hz
    by_cases h3 : op = "~"
    · simp only [h3, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := h; exact dm.bnot_inRange _ _ (hs.width _)
    by_cases h4 : op = "!"
    · simp only [h4, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := h; exact inRange_bit hs _
    simp [h1, h2, h3, h4] at h
  | .cast tn e, k, x, h => by
    simp only [iceValS] at h
    split at h
    · cases h; exact dm.convert_inRange _ _ (hs.width _)
    · rename_i k1 c hi hc
      split at h
      · rename_i k2 x1 hcv
        cases h
        obtain ⟨sp, k0, b, rfl, -, -⟩ := fltImm_flt hc
        exact (conv_flt_int hs hcv).2
      · cases h
    · obtain ⟨z, h1, h2⟩ := Option.map_eq_some_iff.1 h
      cases h2; exact hz _ _ h1
  | .binary op a b, k, x, h => by
    simp only [iceValS] at h
    rcases hia : iceValS dm σ td sz gen a with _ | ⟨ka, xa⟩ <;> rw [hia] at h
    · cases h
    rcases hib : iceValS dm σ td sz gen b with _ | ⟨kb, xb⟩ <;> rw [hib] at h
    · cases h
    dsimp only at h
    cases op <;> simp only [arithOf, cmpOf, DataModel.ArithOp.isShift, Option.some.injEq,
      Prod.mk.injEq, ↓reduceIte, Bool.false_eq_true] at h
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := h; first | exact inRange_bit hs _ | exact inRange_cmp hs _ _ _)
      | (obtain ⟨z, hz, hz'⟩ := omap_toOption.1 h
         simp only [Prod.mk.injEq] at hz'
         obtain ⟨rfl, rfl⟩ := hz'
         exact dm.arith_inRange' _ _ _ _ _ (hs.width _) (dm.convert_inRange _ _ (hs.width _))
           (fun _ => dm.convert_inRange _ _ (hs.width _)) hz)
      | (obtain ⟨z, hz, hz'⟩ := omap_toOption.1 h
         simp only [Prod.mk.injEq] at hz'
         obtain ⟨rfl, rfl⟩ := hz'
         exact dm.arith_inRange' _ _ _ _ _ (hs.width _) (dm.convert_inRange _ _ (hs.width _))
           (fun h => by simp [DataModel.ArithOp.isShift] at h) hz)
  | .cond c a b, k, x, h => by
    simp only [iceValS] at h
    split at h
    · cases h; exact dm.convert_inRange _ _ (hs.width _)
    · cases h
  | .sizeofE e, k, x, h => by
    simp only [iceValS] at h
    split at h
    · obtain ⟨z, h1, h2⟩ := Option.map_eq_some_iff.1 h
      cases h2; exact szVal_inRange h1
    · obtain ⟨z, h1, h2⟩ := Option.map_eq_some_iff.1 h
      cases h2; exact hz _ _ h1
  | .sizeofT tn, k, x, h | .alignofT tn, k, x, h => by
    simp only [iceValS] at h
    split at h
    · obtain ⟨z, h1, h2⟩ := Option.map_eq_some_iff.1 h
      cases h2; exact szVal_inRange h1
    · obtain ⟨z, h1, h2⟩ := Option.map_eq_some_iff.1 h
      cases h2; exact hz _ _ h1
  | .generic c as, k, x, h => by
    simp only [iceValS] at h
    exact hg _ _ _ h
  | .string _, _, _, h
  | .index .., _, _, h
  | .call .., _, _, h
  | .member .., _, _, h
  | .postfix .., _, _, h
  | .trailing .., _, _, h | .compound .., _, _, h
  | .prefix .., _, _, h
  | .assign .., _, _, h
  | .comma .., _, _, h
  | .const (.kw _), _, _, h
  | .const (.ident _), _, _, h
  | .const (.float _), _, _, h
  | .const (.str ..), _, _, h
  | .const (.punct _), _, _, h => by
    simp [iceValS] at h

theorem iceVal_inRange (hs : Sane dm) (e : Ast.Expr) {k : IntKind} {x : Int}
    (h : iceVal dm σ e = some (k, x)) : dm.inRange k x :=
  iceValS_inRange hs (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) e h

/-- The conversion of a folded integer constant to the kind `k`
(§6.3.1.3), as `Elab.toKind` makes it. -/
theorem constVal_toKind (hs : Sane dm) {v : EV} {k0 k : IntKind} {x : Int} {tenv : TypeEnv}
    {static : Ident → Bool} (ht : v.t = .int k0) (hr : dm.inRange k0 x)
    (hv : Elab.constVal dm tenv static v.e = some (.int k0 x)) :
    Elab.constVal dm tenv static (Elab.toKind k v) = some (.int k (dm.convert k x)) := by
  unfold Elab.toKind
  rw [ht]
  by_cases hk : k0 = k
  · subst hk
    simp [hv, dm.convert_of_inRange _ _ (hs.width _) hr]
  · have : (CType.int k0 == CType.int k) = false := by simp [hk]
    simp [this, Elab.constVal, hv]

/-- A conversion of a core integer constant expression to an integer
type (`Elab.toKind`, §6.3.1.3) is one (§6.6p6). -/
theorem iceExpr_toKind {v : EV} {k0 : IntKind} (k : IntKind) (ht : v.t = .int k0)
    (hi : iceExpr v.e = true) : iceExpr (Elab.toKind k v) = true := by
  unfold Elab.toKind
  rw [ht]
  split
  · exact hi
  · simpa [iceExpr] using hi

/-- The elaborator folds the `sizeof` and `_Alignof` expressions and the
casts to which `sz` gives a value to that value, of type `size_t`
(§6.5.3.4p2, p3, p5, §7.19p3),
in the state `s`, which it leaves unchanged. -/
structure SzAgrees (dm : DataModel) (sz : Ast.Expr → Option Nat) (s : Elab.St) : Prop where
  inRange : ∀ e z, sz e = some z → dm.inRange (szKind dm) (z : Int)
  fold : ∀ e z, sz e = some z → ∀ n v s', elabExpr n e s = .ok (v, s') →
    s' = s ∧ v = { e := .intConst (szKind dm) z, t := .int (szKind dm) }

theorem SzAgrees.none (s : Elab.St) : SzAgrees dm (fun _ => none) s :=
  ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

theorem SzAgrees.res {sz : Ast.Expr → Option Nat} {s s' : Elab.St} (hz : SzAgrees dm sz s)
    {e : Ast.Expr} {n : Nat} {k : IntKind} {x : Int} {v : EV}
    (h : (sz e).map (fun z : Nat => (szKind dm, (z : Int))) = some (k, x))
    (he : elabExpr n e s = .ok (v, s')) :
    s' = s ∧ v.t = .int k ∧ v.lv = false ∧ v.fn = false ∧
      (∀ tenv static, Elab.constVal dm tenv static v.e = some (.int k x)) ∧
      v.nullVoid = false ∧ iceExpr v.e = true := by
  obtain ⟨z, h1, h2⟩ := Option.map_eq_some_iff.1 h
  cases h2
  obtain ⟨rfl, rfl⟩ := hz.fold _ _ h1 _ _ _ he
  exact ⟨rfl, rfl, rfl, rfl, fun _ _ => by simp [Elab.constVal, hz.inRange _ _ h1], rfl, rfl⟩

/-- The elaborator folds each generic selection to which `gen` gives a value to that
value, of its type (§6.5.1.1p4), in the state `s`, which it leaves unchanged. -/
structure GenAgrees (dm : DataModel) (gen : Ast.Expr → Option (IntKind × Int)) (s : Elab.St) : Prop where
  inRange : ∀ e k x, gen e = some (k, x) → dm.inRange k x
  fold : ∀ e k x, gen e = some (k, x) → ∀ n v s', elabExpr n e s = .ok (v, s') →
    s' = s ∧ v.t = .int k ∧ v.lv = false ∧ v.fn = false ∧
      (∀ tenv static, Elab.constVal dm tenv static v.e = some (.int k x)) ∧
      v.nullVoid = false ∧ iceExpr v.e = true

theorem GenAgrees.none (s : Elab.St) : GenAgrees dm (fun _ => none) s :=
  ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

/-- The elaborator on a floating constant (`fltImm`). -/
theorem elab_fltImm : ∀ {e : Ast.Expr} {k : FloatKind} {b : Nat} (n : Nat) {s s' : Elab.St} {v : EV},
    fltImm dm e = some (.flt k b) → elabExpr n e s = .ok (v, s') →
    s' = s ∧ v.t = .float k ∧ v.lv = false ∧ v.fn = false
  | _, _, _, 0, _, _, _, _, he => by rw [elabExpr] at he; exact absurd he err_ok
  | .const (.float sp), k, b, n + 1, s, s', v, h, he => by
    obtain ⟨sp', k', b', hc, -, hk⟩ := fltImm_flt h
    cases hc
    simp only [fltImm, fcVal, fcValG] at h
    obtain ⟨⟨k1, b1⟩, hf, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · cases h
    cases h
    unfold fltConst at hf
    split at hf
    rotate_left
    · cases hf
    rename_i k2 b2 hl
    split at hf
    rotate_left
    · cases hf
    cases hf
    rw [elabExpr] at he
    simp only [hl] at he
    split at he
    · cases he; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases he; exact ⟨rfl, rfl, rfl, rfl⟩
  | .paren e, k, b, n + 1, s, s', v, h, he => by
    simp only [fltImm] at h
    rw [elabExpr] at he
    el_simp at he
    exact elab_fltImm n h he
  | .const (.int ..), _, _, _ + 1, _, _, _, h, _ | .const (.char ..), _, _, _ + 1, _, _, _, h, _
  | .const (.kw _), _, _, _ + 1, _, _, _, h, _ | .const (.ident _), _, _, _ + 1, _, _, _, h, _
  | .const (.str ..), _, _, _ + 1, _, _, _, h, _ | .const (.punct _), _, _, _ + 1, _, _, _, h, _
  | .ident _, _, _, _ + 1, _, _, _, h, _ | .unary .., _, _, _ + 1, _, _, _, h, _
  | .binary .., _, _, _ + 1, _, _, _, h, _ | .cond .., _, _, _ + 1, _, _, _, h, _
  | .string _, _, _, _ + 1, _, _, _, h, _ | .generic .., _, _, _ + 1, _, _, _, h, _
  | .index .., _, _, _ + 1, _, _, _, h, _ | .call .., _, _, _ + 1, _, _, _, h, _
  | .member .., _, _, _ + 1, _, _, _, h, _ | .postfix .., _, _, _ + 1, _, _, _, h, _
  | .trailing .., _, _, _ + 1, _, _, _, h, _ | .compound .., _, _, _ + 1, _, _, _, h, _
  | .prefix .., _, _, _ + 1, _, _, _, h, _ | .sizeofE _, _, _, _ + 1, _, _, _, h, _
  | .sizeofT _, _, _, _ + 1, _, _, _, h, _ | .alignofT _, _, _, _ + 1, _, _, _, h, _
  | .assign .., _, _, _ + 1, _, _, _, h, _ | .comma .., _, _, _ + 1, _, _, _, h, _
  | .cast .., _, _, _ + 1, _, _, _, h, _ => by simp [fltImm] at h

/-- **What the elaborator gives for an integer constant expression**
(§6.6p6, p11), in any scope: for an expression of the fragment whose
type and value are `k` and `x` (`iceVal`), the elaborator's core
expression is a value of type `k`, not an lvalue nor a function, which
it folds (`Elab.constVal`) to `x`, an integer constant expression of the
elaborator too (`iceExpr`) and no null pointer constant of type `void *`
(`nullVoid`); and its state is unchanged. -/
theorem elab_iceS (hs : Sane dm) {td : String → Option (CType × Qual)}
    {sz : Ast.Expr → Option Nat} {gen : Ast.Expr → Option (IntKind × Int)} :
    ∀ (e : Ast.Expr) (n : Nat) {s : Elab.St} {k : IntKind} {x : Int} {v : EV} {s' : Elab.St},
      IceAgrees dm σ s → TdOk td s.ids → SzAgrees dm sz s → GenAgrees dm gen s → iceValS dm σ td sz gen e = some (k, x) → elabExpr n e s = .ok (v, s') →
      s' = s ∧ v.t = .int k ∧ v.lv = false ∧ v.fn = false ∧
        (∀ tenv static, Elab.constVal dm tenv static v.e = some (.int k x)) ∧
        v.nullVoid = false ∧ iceExpr v.e = true
  | e, 0, s, k, x, v, s', ha, htd, hz0, hg0, hi, he => by
    rw [elabExpr] at he
    simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Except.bind] at he
    split at he <;> cases he
  | .const (.int y k'), n + 1, s, k, x, v, s', ha, htd, hz0, hg0, hi, he
  | .const (.char y k'), n + 1, s, k, x, v, s', ha, htd, hz0, hg0, hi, he => by
    simp only [iceValS] at hi
    split at hi <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    rename_i hin
    rw [elabExpr] at he
    el_simp at he
    cases he
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ => by simp [Elab.constVal, hin], rfl, rfl⟩
  | .paren e, n + 1, s, k, x, v, s', ha, htd, hz0, hg0, hi, he => by
    simp only [iceValS] at hi
    rw [elabExpr] at he
    el_simp at he
    exact elab_iceS hs e n ha htd hz0 hg0 hi he
  | .ident y, n + 1, s, k, x, v, s', ha, htd, hz0, hg0, hi, he => by
    simp only [iceValS] at hi
    split at hi
    · cases hi
    rename_i hres
    rw [elabExpr] at he
    split at he <;> try contradiction
    · rename_i hx; cases hx; simp [reserved] at hres
    rename_i hx
    cases hx
    simp only [lookupId] at he
    el_simp at he
    cases hσ : σ.ids y with
    | none => simp [hσ, enumOf] at hi
    | some d =>
      cases d <;> simp only [hσ, enumOf, reduceCtorEq] at hi
      rename_i w
      split at hi <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      rename_i hin
      rw [ha.enum y _ hσ] at he
      simp only [StateT.pure, pure, Except.pure] at he
      cases he
      exact ⟨rfl, rfl, rfl, rfl, fun _ _ => by simp [Elab.constVal, hin], rfl, rfl⟩
  | .unary op e, n + 1, s, k, x, v, s', ha, htd, hz0, hg0, hi, he => by
    simp only [iceValS] at hi
    rcases hie : iceValS dm σ td sz gen e with _ | ⟨k0, x0⟩ <;> rw [hie] at hi
    · cases hi
    dsimp only at hi
    have r0 := iceValS_inRange hs hz0.inRange hg0.inRange e hie
    rw [elabExpr] at he
    split at he <;> try contradiction
    all_goals (rename_i hx; cases hx)
    · simp at hi
    · simp at hi
    · -- `!e`
      simp only [show ("!" : String) ≠ "+" by decide, show ("!" : String) ≠ "-" by decide,
        show ("!" : String) ≠ "~" by decide, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      el_simp at he
      obtain ⟨⟨a0, sa0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨a1, sa1⟩, h2, he⟩ := bind_ok.1 he
      obtain ⟨rfl, ta, la, fa, ca, -, ia⟩ := elab_iceS hs e n ha htd hz0 hg0 hie h1
      rw [rval_plain fa la] at h2
      cases h2
      simp only [requireScalar_int ta, truth_int ta] at he
      cases he
      refine ⟨rfl, rfl, rfl, rfl, fun tenv static => ?_, rfl, by simp [iceExpr, ia]⟩
      by_cases hx : x0 = 0 <;> simp [Elab.constVal, ca, CVal.truth, hx, bit]
    · rename_i hn1 hn2 hn3
      have hop : op = "+" ∨ op = "-" ∨ op = "~" := by
        by_cases hc' : op = "+" ∨ op = "-" ∨ op = "~"
        · exact hc'
        · rcases not_or.1 hc' with ⟨h1, h2⟩
          rcases not_or.1 h2 with ⟨h2, h3⟩
          simp [h1, h2, h3] at hi
          exact absurd hi.1 hn3
      el_simp at he
      obtain ⟨⟨a0, sa0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨a1, sa1⟩, h2, he⟩ := bind_ok.1 he
      obtain ⟨rfl, ta, la, fa, ca, -, ia⟩ := elab_iceS hs e n ha htd hz0 hg0 hie h1
      rw [rval_plain fa la] at h2
      cases h2
      have hf : isFloat a0.t = false := by rw [ta]; rfl
      simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, kindOf_int ta,
        StateT.bind] at he
      have hd : sa0.dm = dm := ha.dm
      have ck := fun tenv static =>
        constVal_toKind (tenv := tenv) (static := static) (k := dm.promote k0) hs ta r0 (ca _ _)
      rcases hop with rfl | rfl | rfl
      · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        simp only [↓reduceIte, beq_self_eq_true, hd] at he
        cases he
        exact ⟨rfl, rfl, rfl, rfl, ck, rfl, by simp [iceExpr_toKind _ ta ia]⟩
      · simp only [show ("-" : String) ≠ "+" by decide, ↓reduceIte] at hi
        obtain ⟨z, hz, hz'⟩ := omap_toOption.1 hi
        simp only [Prod.mk.injEq] at hz'
        obtain ⟨rfl, rfl⟩ := hz'
        simp only [↓reduceIte, beq_self_eq_true, hd, show ("-" == "+") = false by decide,
          Bool.false_eq_true] at he
        cases he
        exact ⟨rfl, rfl, rfl, rfl, fun tenv static => by
          simp [Elab.constVal, ck tenv static, okVal_ok hz],
            rfl, by simp [iceExpr, iceExpr_toKind _ ta ia]⟩
      · simp only [show ("~" : String) ≠ "+" by decide, show ("~" : String) ≠ "-" by decide,
          ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        simp only [↓reduceIte, beq_self_eq_true, hd, show ("~" == "+") = false by decide,
          show ("~" == "-") = false by decide, Bool.false_eq_true] at he
        cases he
        exact ⟨rfl, rfl, rfl, rfl, fun tenv static => by simp [Elab.constVal, ck tenv static],
          rfl, by simp [iceExpr, iceExpr_toKind _ ta ia]⟩
  | .cast tn e, n + 1, s, k, x, v, s', ha, htd, hz0, hg0, hi, he => by
    simp only [iceValS] at hi
    split at hi
    · rename_i k1 k0 x0 hlt hie
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      have r0 := iceValS_inRange hs hz0.inRange hg0.inRange e hie
      rw [elabExpr] at he
      el_simp at he
      rcases h0 : elabTypeName n tn s with _ | ⟨qt, s0⟩ <;> simp only [h0, reduceCtorEq] at he
      obtain ⟨hs0, hqt⟩ := elabTypeName_ltyName ha.stag htd hlt h0
      rw [hs0] at he
      rcases h1 : elabExpr n e s with _ | ⟨a0, sa0⟩ <;> simp only [h1, reduceCtorEq] at he
      obtain ⟨rfl, ta, la, fa, ca, -, ia⟩ := elab_iceS hs e n ha htd hz0 hg0 hie h1
      rw [rval_plain fa la] at he
      simp only [hqt, ta, StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨rfl, rfl, rfl, rfl, fun tenv static => constVal_toKind hs ta r0 (ca _ _),
        rfl, by simp [iceExpr_toKind _ ta ia]⟩
    · -- a floating constant
      rename_i k1 c hlt hie hc
      split at hi
      rotate_left
      · cases hi
      rename_i k2 x1 hcv
      cases hi
      obtain ⟨sp, fk, b, rfl, -, -⟩ := fltImm_flt hc
      obtain ⟨rfl, hr⟩ := conv_flt_int hs hcv
      rw [elabExpr] at he
      el_simp at he
      rcases h0 : elabTypeName n tn s with _ | ⟨qt, s0⟩ <;> simp only [h0, reduceCtorEq] at he
      obtain ⟨hs0, hqt⟩ := elabTypeName_ltyName ha.stag htd hlt h0
      rw [hs0] at he
      rcases h1 : elabExpr n e s with _ | ⟨a0, sa0⟩ <;> simp only [h1, reduceCtorEq] at he
      obtain ⟨rfl, ta, la, fa⟩ := elab_fltImm n hc h1
      rw [rval_plain fa la] at he
      simp only [hqt, ta] at he
      obtain ⟨E, s2, h2, he⟩ := st_bind_ok.1 he
      cases he
      have h2' : E = .intConst k2 x ∧ s' = sa0 := by
        unfold arithConv arithConvC at h2
        obtain ⟨u, s3, h3, h2⟩ := st_bind_ok.1 h2
        cases h3
        obtain ⟨u, s3, h3, h2⟩ := st_bind_ok.1 h2
        cases h3
        simp only [ta, Option.bind_some, ha.dm, fltImm_fcVal hc, hcv] at h2
        cases h2
        exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := h2'
      exact ⟨rfl, rfl, rfl, rfl, fun _ _ => by simp [Elab.constVal, hr], rfl, rfl⟩
    · exact hz0.res hi he
  | .binary op a b, n + 1, s, k, x, v, s', ha, htd, hz0, hg0, hi, he => by
    simp only [iceValS] at hi
    rcases hia : iceValS dm σ td sz gen a with _ | ⟨ka, xa⟩ <;> rw [hia] at hi
    · cases hi
    rcases hib : iceValS dm σ td sz gen b with _ | ⟨kb, xb⟩ <;> rw [hib] at hi
    · cases hi
    dsimp only at hi
    have ra := iceValS_inRange hs hz0.inRange hg0.inRange a hia
    have rb := iceValS_inRange hs hz0.inRange hg0.inRange b hib
    have hd : s.dm = dm := ha.dm
    rw [elabExpr] at he
    el_simp at he
    obtain ⟨⟨a0, sa0⟩, h1, he⟩ := bind_ok.1 he
    obtain ⟨⟨a1, sa1⟩, h2, he⟩ := bind_ok.1 he
    obtain ⟨rfl, tA, lA, fA, cA, -, iA⟩ := elab_iceS hs a n ha htd hz0 hg0 hia h1
    rw [rval_plain fA lA] at h2
    cases h2
    obtain ⟨⟨b0, sb0⟩, h3, he⟩ := bind_ok.1 he
    obtain ⟨⟨b1, sb1⟩, h4, he⟩ := bind_ok.1 he
    obtain ⟨rfl, tB, lB, fB, cB, -, iB⟩ := elab_iceS hs b n ha htd hz0 hg0 hib h3
    rw [rval_plain fB lB] at h4
    cases h4
    have ck := fun (k : IntKind) tenv static =>
      constVal_toKind (tenv := tenv) (static := static) (k := k) hs tA ra (cA _ _)
    have ckb := fun (k : IntKind) tenv static =>
      constVal_toKind (tenv := tenv) (static := static) (k := k) hs tB rb (cB _ _)
    simp only [fltOps_int tA tB, Bool.false_eq_true, ↓reduceIte] at he
    cases op
    all_goals simp only [arithOf, cmpOf, Option.some.injEq, Prod.mk.injEq] at hi
    all_goals simp only [arithOp, cmpOp, tA, tB, addEV, isArith, isInt, isFloat, Bool.true_and,
      Bool.or_false, ↓reduceIte, arithBinop_int tA tB, intBinop_eq tA tB, cmpEV_int tA tB,
      requireScalar_int tA, requireScalar_int tB, truth_int tA, truth_int tB, hd,
      StateT.bind, StateT.pure, pure, Except.pure, StateT.get,
      DataModel.ArithOp.isShift, Bool.false_eq_true] at he
    all_goals try simp only [bind, Except.bind, hd, beq_self_eq_true, ↓reduceIte,
      reduceCtorEq, beq_iff_eq] at he
    all_goals (simp only [Except.ok.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he)
    all_goals first
      | (obtain ⟨z, hz, hz'⟩ := omap_toOption.1 hi
         simp only [Prod.mk.injEq] at hz'
         obtain ⟨rfl, rfl⟩ := hz'
         refine ⟨rfl, rfl, rfl, rfl, fun tenv static => ?_,
           rfl, by simp [iceExpr, iceExpr_toKind _ tA iA, iceExpr_toKind _ tB iB]⟩
         simp [Elab.constVal, ck, ckb, okVal_ok hz])
      | (obtain ⟨rfl, rfl⟩ := hi
         refine ⟨rfl, rfl, rfl, rfl, fun tenv static => ?_,
           rfl, by simp [iceExpr, iceExpr_toKind _ tA iA, iceExpr_toKind _ tB iB, iA, iB]⟩
         first
           | (simp [Elab.constVal, ck, ckb]; done)
           | (simp [Elab.constVal, ck, ckb, DataModel.arith, okVal]; done)
           | (cases h0 : (xa != 0) <;> cases h1 : (xb != 0) <;>
               simp [Elab.constVal, cA, cB, CVal.truth, h0, h1, bit]))
  | .cond c a b, n + 1, s, k, x, v, s', ha, htd, hz0, hg0, hi, he => by
    simp only [iceValS] at hi
    split at hi
    · rename_i kc xc ka xa kb xb hic hia hib
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      have ra := iceValS_inRange hs hz0.inRange hg0.inRange a hia
      have rb := iceValS_inRange hs hz0.inRange hg0.inRange b hib
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨c0, sc0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨c1, sc1⟩, h2, he⟩ := bind_ok.1 he
      obtain ⟨rfl, tC, lC, fC, cC, -, iC⟩ := elab_iceS hs c n ha htd hz0 hg0 hic h1
      rw [rval_plain fC lC] at h2
      cases h2
      simp only [requireScalar_int tC, truth_int tC] at he
      obtain ⟨⟨a0, sa0⟩, h3, he⟩ := bind_ok.1 he
      obtain ⟨⟨a1, sa1⟩, h4, he⟩ := bind_ok.1 he
      obtain ⟨rfl, tA, lA, fA, cA, -, iA⟩ := elab_iceS hs a n ha htd hz0 hg0 hia h3
      rw [rval_plain fA lA] at h4
      cases h4
      obtain ⟨⟨b0, sb0⟩, h5, he⟩ := bind_ok.1 he
      obtain ⟨⟨b1, sb1⟩, h6, he⟩ := bind_ok.1 he
      obtain ⟨rfl, tB, lB, fB, cB, -, iB⟩ := elab_iceS hs b n ha htd hz0 hg0 hib h5
      rw [rval_plain fB lB] at h6
      cases h6
      simp only [tA, tB, isFloat, isArith, Bool.or_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, ha.dm, StateT.pure, pure, Except.pure] at he
      cases he
      refine ⟨rfl, rfl, rfl, rfl, fun tenv static => ?_,
        rfl, by simp [iceExpr, iceExpr_toKind _ tA iA, iceExpr_toKind _ tB iB, iC]⟩
      have h1 := constVal_toKind (tenv := tenv) (static := static)
        (k := dm.commonKind ka kb) hs tA ra (cA _ _)
      have h2 := constVal_toKind (tenv := tenv) (static := static)
        (k := dm.commonKind ka kb) hs tB rb (cB _ _)
      cases hx : (xc != 0) <;> simp [Elab.constVal, cC, CVal.truth, hx, h1, h2]
    · cases hi
  | .sizeofE e, n + 1, s, k, x, v, s', ha, htd, hz0, hg0, hi, he => by
    simp only [iceValS] at hi
    rcases hie : iceValS dm σ td sz gen e with _ | ⟨k0, x0⟩ <;> rw [hie] at hi
    · exact hz0.res hi he
    obtain ⟨z, hz, hz'⟩ := Option.map_eq_some_iff.1 hi
    simp only [Prod.mk.injEq] at hz'
    obtain ⟨rfl, rfl⟩ := hz'
    rw [elabExpr] at he
    el_simp at he
    rcases h1 : elabExpr n e s with _ | ⟨a0, sa0⟩ <;> simp only [h1, reduceCtorEq] at he
    obtain ⟨rfl, ta, -, fa, -, -, -⟩ := elab_iceS hs e n ha htd hz0 hg0 hie h1
    simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, fa, Bool.false_eq_true,
      ↓reduceIte, pure, Except.pure] at he
    split at he
    · exact absurd he errBind_ok
    · have hz' : szVal sa0.dm sa0.tenv false a0.t = some z := by
        rw [ta, ha.dm]; exact szVal_ext (TExt.nil _) hz
      simp only [StateT.bind, elab_sizeOf hz', StateT.pure, pure, Except.pure
        ] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨rfl, by rw [ha.dm, szKind_eq], rfl, rfl,
        fun _ _ => by simp [Elab.constVal, ha.dm, szVal_inRange hz, szKind_eq], rfl, rfl⟩
  | .sizeofT tn, n + 1, s, k, x, v, s', ha, htd, hz0, hg0, hi, he => by
    simp only [iceValS] at hi
    rcases hlt : ltyName (fun _ => none) (fun _ => none) tn with _ | t <;> rw [hlt] at hi
    · exact hz0.res hi he
    obtain ⟨z, hz, hz'⟩ := Option.map_eq_some_iff.1 hi
    simp only [Prod.mk.injEq] at hz'
    obtain ⟨rfl, rfl⟩ := hz'
    rw [elabExpr] at he
    el_simp at he
    rcases h0 : elabTypeName n tn s with _ | ⟨qt, s0⟩ <;> simp only [h0, reduceCtorEq] at he
    obtain ⟨rfl, hqt⟩ := elabTypeName_ltyName (fun _ _ _ h => by cases h) (TdOk.none _) hlt h0
    have hz' : szVal s0.dm s0.tenv false t = some z := by
      rw [ha.dm]; exact szVal_ext (TExt.nil _) hz
    rw [hqt, elab_sizeOf hz'] at he
    simp only [Except.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨rfl, by rw [ha.dm, szKind_eq], rfl, rfl,
      fun _ _ => by simp [Elab.constVal, ha.dm, szVal_inRange hz, szKind_eq], rfl, rfl⟩
  | .alignofT tn, n + 1, s, k, x, v, s', ha, htd, hz0, hg0, hi, he => by
    simp only [iceValS] at hi
    rcases hlt : ltyName (fun _ => none) (fun _ => none) tn with _ | t <;> rw [hlt] at hi
    · exact hz0.res hi he
    obtain ⟨z, hz, hz'⟩ := Option.map_eq_some_iff.1 hi
    simp only [Prod.mk.injEq] at hz'
    obtain ⟨rfl, rfl⟩ := hz'
    rw [elabExpr] at he
    el_simp at he
    rcases h0 : elabTypeName n tn s with _ | ⟨qt, s0⟩ <;> simp only [h0, reduceCtorEq] at he
    obtain ⟨rfl, hqt⟩ := elabTypeName_ltyName (fun _ _ _ h => by cases h) (TdOk.none _) hlt h0
    have hz' : szVal s0.dm s0.tenv true t = some z := by
      rw [ha.dm]; exact szVal_ext (TExt.nil _) hz
    rw [hqt, elab_alignOf hz'] at he
    simp only [Except.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨rfl, by rw [ha.dm, szKind_eq], rfl, rfl,
      fun _ _ => by simp [Elab.constVal, ha.dm, szVal_inRange hz, szKind_eq], rfl, rfl⟩
  | .generic c as, n + 1, s, k, x, v, s', ha, htd, hz0, hg0, hi, he => by
    simp only [iceValS] at hi
    exact hg0.fold _ _ _ hi _ _ _ he
  | .string _, _ + 1, _, _, _, _, _, _, _, _, _, hi, _
  | .index .., _ + 1, _, _, _, _, _, _, _, _, _, hi, _
  | .call .., _ + 1, _, _, _, _, _, _, _, _, _, hi, _
  | .member .., _ + 1, _, _, _, _, _, _, _, _, _, hi, _
  | .postfix .., _ + 1, _, _, _, _, _, _, _, _, _, hi, _
  | .trailing .., _ + 1, _, _, _, _, _, _, _, _, _, hi, _ | .compound .., _ + 1, _, _, _, _, _, _, _, _, _, hi, _
  | .prefix .., _ + 1, _, _, _, _, _, _, _, _, _, hi, _
  | .assign .., _ + 1, _, _, _, _, _, _, _, _, _, hi, _
  | .comma .., _ + 1, _, _, _, _, _, _, _, _, _, hi, _
  | .const (.kw _), _ + 1, _, _, _, _, _, _, _, _, _, hi, _
  | .const (.ident _), _ + 1, _, _, _, _, _, _, _, _, _, hi, _
  | .const (.float _), _ + 1, _, _, _, _, _, _, _, _, _, hi, _
  | .const (.str ..), _ + 1, _, _, _, _, _, _, _, _, _, hi, _
  | .const (.punct _), _ + 1, _, _, _, _, _, _, _, _, _, hi, _ => by simp [iceValS] at hi

theorem elab_ice (hs : Sane dm) (e : Ast.Expr) (n : Nat) {s : Elab.St} {k : IntKind} {x : Int}
    {v : EV} {s' : Elab.St} (ha : IceAgrees dm σ s) (hi : iceVal dm σ e = some (k, x))
    (he : elabExpr n e s = .ok (v, s')) :
    s' = s ∧ v.t = .int k ∧ v.lv = false ∧ v.fn = false ∧
      (∀ tenv static, Elab.constVal dm tenv static v.e = some (.int k x)) ∧
      v.nullVoid = false ∧ iceExpr v.e = true :=
  elab_iceS hs e n ha (.none _) (.none s) (.none s) hi he

/-- **`elabICE` folds an integer constant expression of the fragment to
its value** (§6.6p6, p11), in any scope: the size of an array
(§6.7.6.2p1), an array designator (§6.7.9p6) or a `case` label
(§6.8.4.2p3) has the type and the value `iceVal` gives, and the
elaborator's state is unchanged. -/
theorem elabICE_iceS (hs : Sane dm) {td : String → Option (CType × Qual)}
    {sz : Ast.Expr → Option Nat} {gen : Ast.Expr → Option (IntKind × Int)} {e : Ast.Expr} {n : Nat} {what : String}
    {s s' : Elab.St}
    {k k' : IntKind} {x x' : Int} (ha : IceAgrees dm σ s)
    (htd : TdOk td s.ids) (hz : SzAgrees dm sz s) (hg : GenAgrees dm gen s) (hi : iceValS dm σ td sz gen e = some (k, x))
    (he : elabICE n e what s = .ok ((k', x'), s')) : s' = s ∧ k' = k ∧ x' = x := by
  cases n with
  | zero => rw [elabICE] at he; exact absurd he err_ok
  | succ n =>
  rw [elabICE] at he
  simp only [st_bind_ok] at he
  obtain ⟨v0, s1, h1, v, s2, h2, he⟩ := he
  obtain ⟨rfl, ht, hl, hf, hc, -, -⟩ := elab_iceS hs e n ha htd hz hg hi h1
  rw [rval_plain hf hl] at h2
  simp only [Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨c, m1, h3, h5⟩ := he
  simp only [Elab.cval, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, pure,
    StateT.pure, Except.pure, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  rw [ht, ha.dm, hc] at h5
  simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h5
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h5
  exact ⟨rfl, rfl, rfl⟩

theorem elabICE_ice (hs : Sane dm) {e : Ast.Expr} {n : Nat} {what : String} {s s' : Elab.St}
    {k k' : IntKind} {x x' : Int} (ha : IceAgrees dm σ s) (hi : iceVal dm σ e = some (k, x))
    (he : elabICE n e what s = .ok ((k', x'), s')) : s' = s ∧ k' = k ∧ x' = x :=
  elabICE_iceS hs ha (.none _) (.none s) (.none s) hi he

/-- The enumeration constants of `σ` alone (`PEnv.ofEcs`) agree with the
elaborator's state where `σ` does. -/
theorem IceAgrees.ofEcs {s : Elab.St} (h : IceAgrees dm σ s) : IceAgrees dm (PEnv.ofEcs σ.ecs) s :=
  ⟨h.dm, fun x v hx => h.enum x v (by
      simp only [PEnv.ofEcs, PEnv.ecs, Option.map_eq_some_iff] at hx
      obtain ⟨w, hw, hv⟩ := hx
      cases hv
      unfold enumOf at hw
      split at hw <;> simp_all),
    fun _ _ _ h => by simp [PEnv.ofEcs] at h⟩

/-- Without enumeration constants, the state need only have the data
model. -/
theorem IceAgrees.noEcs {s : Elab.St} (h : s.dm = dm) : IceAgrees dm (PEnv.ofEcs fun _ => none) s :=
  ⟨h, fun _ _ h => by simp [PEnv.ofEcs] at h, fun _ _ _ h => by simp [PEnv.ofEcs] at h⟩

theorem enumOf_map (o : Option Int) : enumOf (o.map PDen.enumC) = o := by
  cases o <;> rfl

/-- The constants of `case` labels, array sizes and designators with the
enumeration constants of `σ` in scope are those of the integer constant
expressions in `σ` (§6.6p6). -/
theorem caseVal_ecs (e : Ast.Expr) : caseVal dm σ.ecs e = (iceVal dm σ e).map (·.2) := by
  unfold caseVal
  rw [iceVal_congrE dm σ (fun x => by simp only [PEnv.ofEcs, enumOf_map]; rfl) e]

/-- **The constants of the fragment as the elaborator folds them**: the
constant of a `case` label (§6.8.4.2p3), an array designator (§6.7.9p6)
and the size of an array (§6.7.6.2p1) of the fragment (`caseVal`), with
the enumeration constants `ec` in scope, are what `elabICE` gives where
the elaborator has them, in any scope, and its state is unchanged. -/
theorem elabICE_caseValE (hs : Sane dm) {ec : String → Option Int} {e : Ast.Expr} {w : Int}
    (hw : caseVal dm ec e = some w) {n : Nat} {what : String} {s s' : Elab.St}
    {p : IntKind × Int} (ha : IceAgrees dm (PEnv.ofEcs ec) s)
    (h : elabICE n e what s = .ok (p, s')) : p.2 = w ∧ s' = s := by
  obtain ⟨⟨k, x⟩, hi, rfl⟩ := Option.map_eq_some_iff.1 hw
  obtain ⟨k', x'⟩ := p
  obtain ⟨rfl, -, rfl⟩ := elabICE_ice hs ha hi h
  exact ⟨rfl, rfl⟩

/-- `elabICE_caseValE` without enumeration constants. -/
theorem elabICE_caseVal (hs : Sane dm) {e : Ast.Expr} {w : Int}
    (hw : caseVal dm (fun _ => none) e = some w)
    {n : Nat} {what : String} {s s' : Elab.St} {p : IntKind × Int} (hd : s.dm = dm)
    (h : elabICE n e what s = .ok (p, s')) : p.2 = w ∧ s' = s :=
  elabICE_caseValE hs hw (IceAgrees.noEcs hd) h

/-- A function that gives the sizes of array declarators (`ldirect`) as
`elabICE` gives them in the state `s`, which it leaves unchanged. -/
def SizeOk (sz : Ast.Expr → Option Int) (s : Elab.St) : Prop :=
  ∀ (e : Ast.Expr) (v : Int) (n : Nat) (what : String) (p : IntKind × Int) (s' : Elab.St),
    sz e = some v → elabICE n e what s = .ok (p, s') → s' = s ∧ p.2 = v

/-- The size of an array declarator of the fragment, an integer constant
(§6.6p6). -/
theorem elabICE_lit {n : Nat} {v : Nat} {k : IntKind} {w : String} {s s' : Elab.St}
    {r : IntKind × Int} (h : elabICE n (.const (.int v k)) w s = .ok (r, s')) :
    s' = s ∧ r = (k, (v : Int)) := by
  cases n with
  | zero => rw [elabICE] at h; exact absurd h err_ok
  | succ n =>
  rw [elabICE] at h
  simp only [bind, StateT.bind, Except.bind] at h
  cases n with
  | zero =>
    rw [elabExpr] at h; simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind,
      get, getThe, MonadStateOf.get, StateT.get, Except.bind, StateT.lift, pure, Except.pure] at h
  | succ n =>
  rw [elabExpr] at h
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, Except.bind, StateT.pure] at h
  rw [rval_plain rfl rfl] at h
  simp only at h
  rcases hc : Elab.cval (.intConst k ↑v) s with _ | ⟨cv, s2⟩ <;> rw [hc] at h
  · cases h
  simp only [Elab.cval, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
    pure, StateT.pure, Except.pure, Except.bind, Except.ok.injEq, Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  dsimp only at h
  simp only [Elab.constVal] at h
  by_cases hin : s.dm.inRange k ↑v
  · simp only [hin, decide_true, ↓reduceIte, StateT.pure, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    exact ⟨h.2.symm, h.1.symm⟩
  · simp only [hin, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    exact absurd h err_ok

/-- An integer constant as the size of an array (§6.4.4.1, §6.7.6.2p1). -/
theorem elabICE_litSize {e : Ast.Expr} {v : Int} (hv : litSize e = some v) {n : Nat}
    {what : String} {s s' : Elab.St} {p : IntKind × Int} (h : elabICE n e what s = .ok (p, s')) :
    s' = s ∧ p.2 = v := by
  cases e with
  | const c =>
    cases c with
    | int y k =>
      simp only [litSize, Option.some.injEq] at hv
      subst hv
      obtain ⟨rfl, rfl⟩ := elabICE_lit h
      exact ⟨rfl, rfl⟩
    | _ => simp [litSize] at hv
  | _ => simp [litSize] at hv

theorem sizeOk_lit (s : Elab.St) : SizeOk litSize s :=
  fun _ _ _ _ _ _ hv h => elabICE_litSize hv h

/-- The sizes of the array declarators of a declaration of the fragment
(`lsize`) are those the elaborator gives them. -/
theorem sizeOk_lsize (hs : Sane dm) {ec : String → Option Int} {s : Elab.St}
    (ha : IceAgrees dm (PEnv.ofEcs ec) s) : SizeOk (lsize dm ec) s := by
  intro e v n what p s' hv h
  unfold lsize at hv
  rcases hl : litSize e with _ | y <;> rw [hl] at hv
  · obtain ⟨h1, h2⟩ := elabICE_caseValE hs hv ha h
    exact ⟨h2, h1⟩
  · simp only [Option.some_or, Option.some.injEq] at hv
    subst hv
    exact elabICE_litSize hl h

/-- `sizeOk_lsize` without enumeration constants. -/
theorem sizeOk_lsize0 (hs : Sane dm) {s : Elab.St} (hd : s.dm = dm) :
    SizeOk (lsize dm fun _ => none) s :=
  sizeOk_lsize hs (IceAgrees.noEcs hd)

theorem isVoidPtr_ne {q : Quals} {p : CType} (h : ¬CType.pointer q p = .pointer {} .void) :
    (isVoidPtr (.pointer q p) && q == {}) = false := by
  cases p <;> simp_all [isVoidPtr]

/-- An expression that is not a cast (`castE`) is not a null pointer
constant of type `void *` (`voidNull`, §6.3.2.3p3). -/
theorem voidNull_castE : ∀ x : Ast.Expr, castE x = false → voidNull dm σ x = some false
  | .paren e, h => by
    simp only [castE] at h
    simp only [voidNull]
    exact voidNull_castE e h
  | .cast .., h => by simp [castE] at h
  | .const _, _ | .ident _, _ | .unary .., _ | .binary .., _ | .cond .., _ | .string _, _
  | .generic .., _ | .index .., _ | .call .., _ | .member .., _ | .postfix .., _
  | .trailing .., _ | .compound .., _ | .prefix .., _ | .sizeofE _, _ | .sizeofT _, _ | .alignofT _, _
  | .assign .., _ | .comma .., _ => by simp [voidNull]

/-- **The null pointer constants of type `void *` of the surface semantics
and of the elaborator agree** (§6.3.2.3p3): for a cast (`castE`), in
parentheses or not, whether the elaborator marks it as a null pointer
constant of type `void *` (`nullVoid`) is what `voidNull` says, where it
says it: a cast to `void *` of an integer constant expression of the
fragment (`iceVal`) is one if the value is 0 (`elab_ice`), and a cast to
another type of the fragment is none. -/
theorem elab_voidNull (hs : Sane dm) :
    ∀ (x : Ast.Expr) (n : Nat) {s s' : Elab.St} {v : EV} {b : Bool},
      IceAgrees dm σ s → castE x = true → voidNull dm σ x = some b →
      elabExpr n x s = .ok (v, s') → v.lv = false ∧ v.fn = false ∧ v.nullVoid = b
  | x, 0, s, s', v, b, ha, hx, hb, he => by
    rw [elabExpr] at he
    simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Except.bind] at he
    split at he <;> cases he
  | .paren e, n + 1, s, s', v, b, ha, hx, hb, he => by
    simp only [castE] at hx
    simp only [voidNull] at hb
    rw [elabExpr] at he
    el_simp at he
    exact elab_voidNull hs e n ha hx hb he
  | .cast tn e, n + 1, s, s', v, b, ha, hx, hb, he => by
    simp only [voidNull] at hb
    rw [elabExpr] at he
    el_simp at he
    rcases hl : ltyName σ.stags (fun _ => none) tn with _ | t
    · simp [hl] at hb
    rcases h0 : elabTypeName n tn s with _ | ⟨qt, s0⟩ <;> simp only [h0, reduceCtorEq] at he
    obtain ⟨hs0, hqt⟩ := elabTypeName_ltyName ha.stag (TdOk.none _) hl h0
    rw [hs0] at he
    rcases h1 : elabExpr n e s with _ | ⟨a0, sa0⟩ <;> simp only [h1, reduceCtorEq] at he
    rcases h2 : rval a0 sa0 with _ | ⟨a1, sa1⟩ <;> simp only [h2, reduceCtorEq] at he
    rw [hqt] at he
    by_cases hv : t = .pointer {} .void
    · subst hv
      simp only [hl, ↓reduceIte] at hb
      rcases hie : iceVal dm σ e with _ | ⟨k, x0⟩ <;> simp only [hie, reduceCtorEq,
        Option.some.injEq] at hb
      subst hb
      obtain ⟨hsa, ta, la, fa, ca, na, ia⟩ := elab_ice hs e n ha hie h1
      subst hsa
      rw [rval_plain fa la] at h2
      simp only [Except.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      have hn : isNullConst a0 sa0 = .ok (x0 == 0, sa0) := by
        simp [isNullConst, na, intConstOf, la, fa, ta, isInt, Elab.cval, ia, ha.dm, ca, bind,
          StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
          Except.pure, Except.bind]
      rw [ta] at he
      dsimp only at he
      simp only [StateT.bind, hn, bind, Except.bind] at he
      split at he
      · rename_i hz
        simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        simp [hz, isVoidPtr]
      · rename_i hz
        simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        simpa using hz
    · simp only [hl, hv, ↓reduceIte, Option.isSome_some, Option.some.injEq] at hb
      subst hb
      generalize a1.t = u at he
      have hpure : ∀ {w : EV} {s1 : Elab.St}, (StateT.pure w : E EV) s1 = .ok (v, s') → w = v := by
        intro w s1 h
        simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        exact h.1
      cases t <;> cases u <;> dsimp only at he
      all_goals first
        | (obtain rfl := hpure he; exact ⟨rfl, rfl, rfl⟩)
        | exact absurd he err_ok
        | (obtain ⟨z, s1, -, he⟩ := st_bind_ok.1 he
           obtain rfl := hpure he
           exact ⟨rfl, rfl, rfl⟩)
        | skip
      case neg.int.pointer =>
        obtain ⟨z, s1, -, he⟩ := st_bind_ok.1 he
        split at he
        · split at he
          · obtain ⟨z2, s2, -, he⟩ := st_bind_ok.1 he
            obtain rfl := hpure he
            exact ⟨rfl, rfl, rfl⟩
          · obtain rfl := hpure he
            exact ⟨rfl, rfl, rfl⟩
        · obtain rfl := hpure he
          exact ⟨rfl, rfl, rfl⟩
      case neg.pointer.int =>
        obtain ⟨z, s1, -, he⟩ := st_bind_ok.1 he
        split at he
        · obtain rfl := hpure he
          exact ⟨rfl, rfl, isVoidPtr_ne hv⟩
        · obtain rfl := hpure he
          exact ⟨rfl, rfl, rfl⟩
  | .const _, n + 1, _, _, _, _, _, hx, _, _ | .ident _, n + 1, _, _, _, _, _, hx, _, _
  | .unary .., n + 1, _, _, _, _, _, hx, _, _ | .binary .., n + 1, _, _, _, _, _, hx, _, _
  | .cond .., n + 1, _, _, _, _, _, hx, _, _ | .string _, n + 1, _, _, _, _, _, hx, _, _
  | .generic .., n + 1, _, _, _, _, _, hx, _, _ | .index .., n + 1, _, _, _, _, _, hx, _, _
  | .call .., n + 1, _, _, _, _, _, hx, _, _ | .member .., n + 1, _, _, _, _, _, hx, _, _
  | .postfix .., n + 1, _, _, _, _, _, hx, _, _ | .trailing .., n + 1, _, _, _, _, _, hx, _, _ | .compound .., n + 1, _, _, _, _, _, hx, _, _
  | .prefix .., n + 1, _, _, _, _, _, hx, _, _ | .sizeofE _, n + 1, _, _, _, _, _, hx, _, _
  | .sizeofT _, n + 1, _, _, _, _, _, hx, _, _ | .alignofT _, n + 1, _, _, _, _, _, hx, _, _
  | .assign .., n + 1, _, _, _, _, _, hx, _, _ | .comma .., n + 1, _, _, _, _, _, hx, _, _ => by
    simp [castE] at hx

end safecc.Front.Sem
