-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabDecl
import safecc.Front.Sem.LDim

/-!
# The elaborator on initializer lists

The elaborator reads an initializer list as a list of leaves
(`Elab.initObject`, `Elab.initList`, `Elab.initItems`), with designators
(§6.7.9p17, p18) and elided braces (§6.7.9p20), as the surface semantics
reads it (`lobj`, `llist`, `litems`, §6.7.9p17–p20). On a list of the
fragment they agree (`flat_claims`): the leaves that give values are
those of the surface semantics, one each, in order, at the same offsets
and of the same types, with core lvalues that designate the subobjects
the surface semantics steps to (`LvAt`), and values that the elaborator
gives for their expressions (`Leaves`). The leaves of a union
(§6.7.9p17) are marks that its first member is initialized. The scalars
an automatic object's initializer zeroes (`Elab.scalarLeaves`,
§6.7.9p10, p21) are those of the surface semantics (`lscalars`), and so
are the stores `Elab.autoStores` makes (`autoStores_gen`).
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}

/-! ## Types -/

theorem sizeOf_eq {t : CType} {s : Elab.St} {n a : Nat} (h : sizeAlign s.dm s.tenv t = some (n, a)) :
    Elab.sizeOf t s = .ok (n, s) := by
  simp [Elab.sizeOf, h, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, Except.bind,
    pure, StateT.pure, Except.pure]

theorem sizeOf_ok {t : CType} {s s' : Elab.St} {n : Nat} (h : Elab.sizeOf t s = .ok (n, s')) :
    s' = s ∧ szOf s.dm s.tenv t = n := by
  rcases hsa : sizeAlign s.dm s.tenv t with _ | ⟨n', a⟩
  · simp only [Elab.sizeOf, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
      Except.bind, pure, Except.pure] at h
    rw [hsa] at h
    exact absurd h err_ok
  · rw [sizeOf_eq hsa, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simp [szOf, hsa]⟩

/-- A type of `laggOk` is an object type of the fragment. -/
theorem laggOk_obj {E : TypeEnv} : ∀ {n : Nat} {t : CType}, laggOk dm E n t = true → objTy E t = true
  | 0, _, h => by simp [laggOk] at h
  | n + 1, .int _, _ => rfl
  | n + 1, .pointer q t, h => h
  | n + 1, .array t len, h => by
    simp only [laggOk, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    simp only [objTy, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨h.1.1, laggOk_obj h.2⟩
  | n + 1, .composite k tag, h => by
    simp only [laggOk] at h
    split at h
    · rename_i ci hci
      simp [objTy, hci]
    · cases h
  | n + 1, .void, h | n + 1, .float _, h | n + 1, .function .., h => by simp [laggOk] at h

/-- The member types of a structure or union of `laggOk`. -/
theorem laggOk_mem {E : TypeEnv} {n : Nat} {k : CompositeKind} {tag : String} {ci : CompositeInfo}
    (h : laggOk dm E (n + 1) (.composite k tag) = true) (hci : E.find? k tag = some ci) :
    ci.decl.members ≠ [] ∧ ∀ m ∈ ci.decl.members, laggOk dm E n m.ty = true := by
  simp only [laggOk, hci, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at h
  exact h.1

/-- The members of a union of `laggOk`: distinct names, each at an offset
(§6.7.2.1p16). -/
theorem laggOk_union {E : TypeEnv} {n : Nat} {tag : String} {ci : CompositeInfo}
    (h : laggOk dm E (n + 1) (.composite .union tag) = true) (hci : E.find? .union tag = some ci) :
    ci.offsets.length = ci.decl.members.length ∧ (ci.decl.members.map (·.name)).Nodup := by
  simp only [laggOk, hci, Bool.and_eq_true] at h
  have := h.2
  simp at this
  exact this

/-- More fuel. -/
theorem laggOk_mono {E : TypeEnv} : ∀ {n : Nat} {t : CType}, laggOk dm E n t = true →
    laggOk dm E (n + 1) t = true
  | 0, _, h => by simp [laggOk] at h
  | n + 1, .int _, _ => rfl
  | n + 1, .pointer q t, h => h
  | n + 1, .array t len, h => by
    simp only [laggOk, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, laggOk_mono h.2⟩
  | n + 1, .composite k tag, h => by
    rw [laggOk] at h ⊢
    split at h
    · rename_i ci hci
      simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
      exact ⟨⟨h.1.1, fun m hm => laggOk_mono (h.1.2 m hm)⟩, h.2⟩
    · cases h
  | n + 1, .void, h | n + 1, .float _, h | n + 1, .function .., h => by simp [laggOk] at h

/-- The structures and unions have no bit-fields: no object has. -/
theorem hasBitFields_noRun {s : Elab.St}
    (hrun : ∀ ci ∈ s.tenv, ∀ m ∈ ci.decl.members, isRunMember m.name = false) :
    ∀ (n : Nat) (t : CType), hasBitFields s n t = false
  | 0, _ => by simp [hasBitFields]
  | n + 1, .array t _ => by simp only [hasBitFields]; exact hasBitFields_noRun hrun n t
  | n + 1, .composite k tag => by
    simp only [hasBitFields]
    split
    · rename_i ci hci
      rw [List.any_eq_false]
      intro m hm
      simp [hrun ci (List.mem_of_find?_eq_some hci) m hm, hasBitFields_noRun hrun n m.ty]
    · rfl
  | n + 1, .int _ | n + 1, .void | n + 1, .float _ | n + 1, .pointer .. | n + 1, .function .. => by
    simp [hasBitFields]

theorem bitZero_noRun {s : Elab.St}
    (hrun : ∀ ci ∈ s.tenv, ∀ m ∈ ci.decl.members, isRunMember m.name = false) (t : CType)
    (lv : Expr) : bitZero fuel t lv s = .ok ([], s) := by
  rw [show fuel = 99999 + 1 from rfl, bitZero]
  simp [hasBitFields_noRun hrun, get, getThe, MonadStateOf.get, StateT.get, bind,
    StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

/-- The members of a structure or union without bit-fields, as the
source has them (§6.7.2.1p12): each member, with its number and offset. -/
theorem fields_noRun {k : CompositeKind} {tag : String} {ci : CompositeInfo} {s : Elab.St}
    (hci : s.tenv.find? k tag = some ci)
    (hrun : ∀ m ∈ ci.decl.members, isRunMember m.name = false) :
    s.fields k tag = some (((List.range ci.decl.members.length).zip
      (ci.decl.members.zip ci.offsets)).map fun (i, m, o) => Field.plain i o m) := by
  unfold St.fields
  rw [hci]
  simp only [Option.some.injEq]
  apply flatMap_single
  rintro ⟨i, m, o⟩ hx
  have hm := (List.of_mem_zip (List.of_mem_zip hx).2).1
  simp [hrun m hm]

theorem fields_get {k : CompositeKind} {tag : String} {ci : CompositeInfo} {s : Elab.St}
    (hci : s.tenv.find? k tag = some ci)
    (hrun : ∀ m ∈ ci.decl.members, isRunMember m.name = false) {i : Nat} {fs : List Field}
    (hf : s.fields k tag = some fs) {x : Field} (hx : fs[i]? = some x) :
    ∃ m o, ci.decl.members[i]? = some m ∧ ci.offsets[i]? = some o ∧ x = .plain i o m := by
  rw [fields_noRun hci hrun, Option.some.injEq] at hf
  subst hf
  rw [List.getElem?_map] at hx
  obtain ⟨⟨j, m, o⟩, hj, rfl⟩ := Option.map_eq_some_iff.1 hx
  rw [List.getElem?_zip_eq_some, List.getElem?_zip_eq_some] at hj
  obtain ⟨h1, h2, h3⟩ := hj
  have := (List.getElem?_eq_some_iff.1 h1)
  simp only [List.getElem_range] at this
  obtain ⟨-, rfl⟩ := this
  exact ⟨m, o, h2, h3, rfl⟩

/-! ## Lvalues of subobjects -/

theorem minValue_le_zero (k : IntKind) : dm.minValue k ≤ 0 := by
  unfold DataModel.minValue
  split
  · have : (0 : Int) < 2 ^ (dm.width k - 1) := Int.pow_pos (by decide)
    omega
  · exact Int.le_refl 0

/-- The core lvalue `lv` designates the subobject that the steps `path`
lead to from the object that `lv0` designates (§6.5.2.1p2, §6.5.2.3p3). -/
def LvAt (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (lv0 lv : Expr)
    (path : List LStep) : Prop :=
  ∀ r, QL dm ctx env lv0 r → QL dm ctx env lv (path.foldl (lstep dm σ) r)

theorem LvAt.nil {lv0 : Expr} : LvAt dm σ ctx env lv0 lv0 [] := fun _ h => h

/-- Element `j` of an array (§6.5.2.1p2). -/
theorem LvAt.elem (hs : PSane dm) (hc : ctx.dm = dm) (hct : TExt σ.tags ctx.tenv)
    (hpos : ∀ ci ∈ σ.tags, 0 < ci.size) {lv0 lv : Expr} {path : List LStep}
    (h : LvAt dm σ ctx env lv0 lv path) {elem : CType} (hot : objTy σ.tags elem = true) {j : Nat}
    (hj : (j : Int) ≤ dm.maxValue (pdKind dm)) :
    LvAt dm σ ctx env lv0 (elemLv dm elem lv j) (path ++ [.elem elem j]) := by
  intro r hr
  rw [List.foldl_append]
  obtain ⟨a, hsz, -⟩ := objTy_size hs σ.tags hpos elem hot
  exact QL.deref (q := {}) (QR.ptrAdd (σ := σ) (by rw [hc]; exact sizeAlign_ext hct _ hsz) (QR.decay (h r hr))
    (QR.const hc ⟨Int.le_trans (minValue_le_zero _) (Int.natCast_nonneg j), hj⟩))

/-- A member of a structure or union (§6.5.2.3p3). -/
theorem LvAt.mem (hc : ctx.dm = dm) (hct : TExt σ.tags ctx.tenv) {lv0 lv : Expr}
    {path : List LStep} (h : LvAt dm σ ctx env lv0 lv path) {k : CompositeKind} {tag f : String}
    {o : Nat} {t : CType} (hm : memberOffset? σ.tags k tag f = some (o, t)) :
    LvAt dm σ ctx env lv0 (.member lv k tag f) (path ++ [.mem o]) := by
  intro r hr
  rw [List.foldl_append]
  exact QL.member hc (memberOffset_ext hct hm) (h r hr)

/-! ## Leaves -/

/-- A conversion of an integer to an integer type, or of a pointer to a
pointer type, as for simple assignment (§6.5.16.1p2), leaves the state
alone. -/
theorem convertTo_state {t : CType} {v : EV} {w : String} {s s' : Elab.St} {x : Expr}
    (h : convertTo t v w s = .ok (x, s'))
    (ht : (∃ k k', t = .int k ∧ v.t = .int k') ∨
      (∃ q a q' b, t = .pointer q a ∧ v.t = .pointer q' b) ∨
      (∃ q a k', t = .pointer q a ∧ v.t = .int k' ∧ v.lv = false ∧ v.fn = false ∧
        v.nullVoid = false)) :
    s' = s := by
  rcases ht with ⟨k, k', rfl, hv⟩ | ⟨q, a, q', b, rfl, hv⟩ | ⟨q, a, k', rfl, hv, hl, hf, nv⟩
  rotate_left 2
  · exact (convertTo_null hv hl hf nv h).2.1
  · simp only [convertTo, hv, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    exact h.2.symm
  · simp only [convertTo, hv] at h
    split at h
    · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact h.2.symm
    · simp only [bind] at h
      split at h
      · exact absurd h err_bind_ok
      · split at h
        · exact absurd h err_bind_ok
        · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          exact h.2.symm

/-- The value of an expression that initializes a scalar of the fragment
has the type the surface semantics gives it. -/
theorem leaf_vt (hs : PSane dm) (hc : ctx.dm = dm) {t : CType} {e : Ast.Expr}
    {s1 s2 s3 : Elab.St} {v0 v : EV} (ha : PAgrees dm σ s1 ctx env)
    (hok : lok dm σ t e = true) {n : Nat} (h1 : elabExpr n e s1 = .ok (v0, s2))
    (h2 : rval v0 s2 = .ok (v, s3)) :
    PKeeps s1 s3 ∧ ((∃ k k', t = .int k ∧ v.t = .int k') ∨
      (∃ q a q' b, t = .pointer q a ∧ v.t = .pointer q' b) ∨
      (∃ q a k', t = .pointer q a ∧ v.t = .int k' ∧ v.lv = false ∧ v.fn = false ∧
        v.nullVoid = false)) := by
  simp only [lok, Bool.and_eq_true] at hok
  obtain ⟨hsc, hok⟩ := hok
  unfold linitOk at hok
  rcases hq : qty dm σ e with _ | cl <;> simp only [hq] at hok
  · cases hok
  have ev := elab_peff hs hc e n ha hq h1
  have nv := ev.rval_nv hs hc ha hq h2
  obtain ⟨k2, l2, f2, t2, -⟩ := ev.rval hs hc ha hq h2
  refine ⟨k2, ?_⟩
  rw [t2]
  cases t <;> rcases hvt : cl.vt <;> simp only [hvt] at hok <;> (try cases hok) <;>
    simp only [scalarTy, Bool.false_eq_true] at hsc
  · exact .inl ⟨_, _, rfl, rfl⟩
  · rw [hvt] at t2
    exact .inr (.inr ⟨_, _, _, rfl, rfl, l2, f2, NVOk.int nv t2⟩)
  · exact .inr (.inl ⟨_, _, _, _, rfl, rfl⟩)

/-- What the elaboration of an expression that initializes a scalar of
the fragment keeps. -/
theorem leaf_keeps (hs : PSane dm) (hc : ctx.dm = dm) {t : CType} {e : Ast.Expr}
    {s1 s2 s3 s4 : Elab.St} {v0 v : EV} {val : Expr} (ha : PAgrees dm σ s1 ctx env)
    (hok : lok dm σ t e = true) {n : Nat} (h1 : elabExpr n e s1 = .ok (v0, s2))
    (h2 : rval v0 s2 = .ok (v, s3)) (h3 : convertTo t v "initialization" s3 = .ok (val, s4)) :
    PKeeps s1 s4 := by
  obtain ⟨k, ht⟩ := leaf_vt hs hc ha hok h1 h2
  rw [convertTo_state h3 ht]
  exact k

/-- The elaborator's leaves `ls` of an initializer list, elaborated from
the state `s` to `s'`, and the leaves `sls` of the surface semantics, one
each, in order: a leaf that gives a value is at the offset and of the
type of its surface leaf, with a core lvalue that designates its scalar
(`LvAt`) and the value the elaborator gives for its expression, converted
as for simple assignment (§6.7.9p11), or the character of a string
literal (§6.7.9p14); a mark that a union is initialized through a
member is a mark of the surface semantics (§6.7.9p17). -/
inductive Leaves (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (lv0 : Expr) :
    Elab.St → List Leaf → List LLeaf → Elab.St → Prop
  | nil {s : Elab.St} : Leaves dm σ ctx env lv0 s [] [] s
  | pick {s s' : Elab.St} {l : Leaf} {ls : List Leaf} {sl : LLeaf} {sls : List LLeaf} {j : Nat} :
      l.pick = some j → sl.pk = some j → l.off = sl.off → l.ty = sl.ty → l.bits = none →
      Leaves dm σ ctx env lv0 s ls sls s' → Leaves dm σ ctx env lv0 s (l :: ls) (sl :: sls) s'
  | leaf {s s1 s2 s3 s' : Elab.St} {l : Leaf} {ls : List Leaf} {sl : LLeaf} {sls : List LLeaf}
      {n : Nat} {v0 v : EV} :
      elabExpr n sl.e s = .ok (v0, s1) → rval v0 s1 = .ok (v, s2) →
      convertTo sl.ty v "initialization" s2 = .ok (l.val, s3) →
      l.off = sl.off → l.ty = sl.ty → l.pick = none → l.bits = none →
      LvAt dm σ ctx env lv0 l.lv sl.path → lok dm σ sl.ty sl.e = true →
      objTy σ.tags sl.ty = true → sl.cv = none → sl.pk = none →
      Leaves dm σ ctx env lv0 s3 ls sls s' → Leaves dm σ ctx env lv0 s (l :: ls) (sl :: sls) s'
  | chr {s s' : Elab.St} {l : Leaf} {ls : List Leaf} {sl : LLeaf} {sls : List LLeaf}
      {k : IntKind} {v : Int} :
      sl.cv = some v → sl.ty = .int k → l.val = .intConst k (dm.convert k v) →
      l.off = sl.off → l.ty = sl.ty → l.pick = none → l.bits = none →
      LvAt dm σ ctx env lv0 l.lv sl.path → sl.pk = none →
      Leaves dm σ ctx env lv0 s ls sls s' → Leaves dm σ ctx env lv0 s (l :: ls) (sl :: sls) s'

theorem Leaves.append {lv0 : Expr} {s1 s2 s3 : Elab.St} {ls1 ls2 : List Leaf}
    {sls1 sls2 : List LLeaf} (h1 : Leaves dm σ ctx env lv0 s1 ls1 sls1 s2)
    (h2 : Leaves dm σ ctx env lv0 s2 ls2 sls2 s3) :
    Leaves dm σ ctx env lv0 s1 (ls1 ++ ls2) (sls1 ++ sls2) s3 := by
  induction h1 with
  | nil => exact h2
  | pick e1 e2 e3 e4 e5 _ ih => exact .pick e1 e2 e3 e4 e5 (ih h2)
  | leaf e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 _ ih =>
    exact .leaf e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 (ih h2)
  | chr e1 e2 e3 e4 e5 e6 e7 e8 e9 _ ih => exact .chr e1 e2 e3 e4 e5 e6 e7 e8 e9 (ih h2)

/-- What the elaboration of the expressions of leaves keeps. -/
theorem Leaves.keeps (hs : PSane dm) (hc : ctx.dm = dm) {lv0 : Expr} {s s' : Elab.St}
    {ls : List Leaf} {sls : List LLeaf} (h : Leaves dm σ ctx env lv0 s ls sls s')
    (ha : PAgrees dm σ s ctx env) : PKeeps s s' := by
  induction h with
  | nil => exact PKeeps.refl _
  | pick _ _ _ _ _ _ ih => exact ih ha
  | leaf e1 e2 e3 _ _ _ _ _ e9 _ _ _ _ ih =>
    have k := leaf_keeps hs hc ha e9 e1 e2 e3
    exact k.trans (ih (ha.keep k))
  | chr _ _ _ _ _ _ _ _ _ _ ih => exact ih ha

/-- The leaves that give values (§6.7.9p17). -/
theorem Leaves.vals {lv0 : Expr} {s s' : Elab.St} {ls : List Leaf} {sls : List LLeaf}
    (h : Leaves dm σ ctx env lv0 s ls sls s') :
    (ls.filter fun l => l.pick.isNone).map (fun l => (l.off, l.ty)) =
      (sls.filter fun l => l.pk.isNone).map fun l => (l.off, l.ty) := by
  induction h with
  | nil => rfl
  | pick e1 e2 _ _ _ _ ih => simpa [e1, e2] using ih
  | leaf _ _ _ e4 e5 e6 _ _ _ _ _ e12 _ ih => simp [e6, e4, e5, e12, ih]
  | chr _ _ _ e4 e5 e6 _ _ e9 _ ih => simp [e6, e4, e5, e9, ih]

/-- The marks: the unions and the members they are initialized through
(§6.7.9p17). -/
theorem Leaves.picks {lv0 : Expr} {s s' : Elab.St} {ls : List Leaf} {sls : List LLeaf}
    (h : Leaves dm σ ctx env lv0 s ls sls s') :
    ls.filterMap (fun l => l.pick.map fun j => (l.off, l.ty, j)) =
      sls.filterMap fun l => l.pk.map fun j => (l.off, l.ty, j) := by
  induction h with
  | nil => rfl
  | pick e1 e2 e3 e4 _ _ ih => simp [e1, e2, e3, e4, ih]
  | leaf _ _ _ _ _ e6 _ _ _ _ _ e12 _ ih => simp [e6, e12, ih]
  | chr _ _ _ _ _ e6 _ _ e9 _ ih => simp [e6, e9, ih]

theorem Leaves.marks {lv0 : Expr} {s s' : Elab.St} {ls : List Leaf} {sls : List LLeaf}
    (h : Leaves dm σ ctx env lv0 s ls sls s') : ∀ l ∈ ls, l.bits = none := by
  induction h with
  | nil => simp
  | pick _ _ _ _ e5 _ ih =>
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact e5
    · exact ih l hl
  | leaf _ _ _ _ _ _ e7 _ _ _ _ _ _ ih =>
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact e7
    · exact ih l hl
  | chr _ _ _ _ _ _ e7 _ _ _ ih =>
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact e7
    · exact ih l hl

/-- Each surface leaf that is no mark initializes a scalar (§6.7.9p11,
p14). -/
theorem Leaves.scalars {lv0 : Expr} {s s' : Elab.St} {ls : List Leaf} {sls : List LLeaf}
    (h : Leaves dm σ ctx env lv0 s ls sls s') :
    ∀ l ∈ sls, l.pk = none → scalarTy l.ty = true := by
  induction h with
  | nil => simp
  | pick _ e2 _ _ _ _ ih =>
    intro l hl hn
    rcases List.mem_cons.1 hl with rfl | hl
    · rw [e2] at hn; cases hn
    · exact ih l hl hn
  | leaf _ _ _ _ _ _ _ _ e9 _ _ _ _ ih =>
    intro l hl hn
    rcases List.mem_cons.1 hl with rfl | hl
    · simp only [lok, Bool.and_eq_true] at e9; exact e9.1
    · exact ih l hl hn
  | chr _ e2 _ _ _ _ _ _ _ _ ih =>
    intro l hl hn
    rcases List.mem_cons.1 hl with rfl | hl
    · rw [e2]; rfl
    · exact ih l hl hn

/-! ## The subobjects of the elaborator -/

/-- The number of subobjects the elaborator gives an aggregate for an
initializer list: that of the surface semantics, but for a union, which
takes one initializer whatever the number (§6.7.9p17). -/
theorem fieldCount_ok {t : CType} {s s' : Elab.St} {c : Nat}
    (hrun : ∀ ci ∈ s.tenv, ∀ m ∈ ci.decl.members, isRunMember m.name = false)
    (hlay : ∀ tag ci, s.tenv.find? .struct tag = some ci →
      ci.offsets.length = ci.decl.members.length)
    (h : fieldCount t s = .ok (c, s')) :
    s' = s ∧ ((∃ tag, t = .composite .union tag) ∨ lcount s.tenv t = some c) := by
  cases t with
  | composite k tag =>
    rcases hci : s.tenv.find? k tag with _ | ci
    · simp only [fieldCount, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
        Except.bind, pure, Except.pure] at h
      unfold St.fields at h
      rw [hci] at h
      exact absurd h err_ok
    · simp only [fieldCount, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
        Except.bind, pure, Except.pure, fields_noRun hci (hrun ci (List.mem_of_find?_eq_some hci)),
        StateT.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, ?_⟩
      cases k with
      | union => exact .inl ⟨tag, rfl⟩
      | struct => right; simp [lcount, hci, hlay tag ci hci]
  | _ =>
    simp only [fieldCount, 
      pure, Except.pure, StateT.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, .inr rfl⟩

theorem sbind_ok' {α β : Type} {x : E α} {f : α → E β} {s : Elab.St} {r : β × Elab.St}
    (h : StateT.bind x f s = .ok r) : ∃ a s1, x s = .ok (a, s1) ∧ f a s1 = .ok r := by
  simp only [StateT.bind, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i v hv
    exact ⟨v.1, v.2, hv, h⟩

theorem plain_get (ms : List Member) (os : List Nat) (i : Nat) :
    (((List.range ms.length).zip (ms.zip os)).map fun (x : Nat × Member × Nat) =>
      Field.plain x.1 x.2.2 x.2.1)[i]? =
    match ms[i]?, os[i]? with
    | some m, some o => some (.plain i o m)
    | _, _ => none := by
  rw [List.getElem?_map]
  rcases h1 : ms[i]? with _ | m <;> rcases h2 : os[i]? with _ | o
  · have := List.getElem?_eq_none_iff.1 h1; simp; omega
  · have := List.getElem?_eq_none_iff.1 h1; simp; omega
  · have := List.getElem?_eq_none_iff.1 h2; simp; omega
  · have hi : i < ms.length := (List.getElem?_eq_some_iff.1 h1).1
    have : ((List.range ms.length).zip (ms.zip os))[i]? = some (i, m, o) := by
      rw [List.getElem?_zip_eq_some, List.getElem?_zip_eq_some]
      exact ⟨by simp [hi], h1, h2⟩
    simp [this]

/-- Subobject `i` of an aggregate or union, as the elaborator finds it for
an initializer list: element `i` of an array (§6.5.2.1p2), or member `i`
of a structure or union without bit-fields, of the number `i` in the
core type. -/
theorem fieldObject_ok {t : CType} {off : Nat} {lv : Expr} {i : Nat} {s s' : Elab.St}
    {r : Nat × CType × Expr × Option (Nat × Nat) × Nat}
    (hrun : ∀ ci ∈ s.tenv, ∀ m ∈ ci.decl.members, isRunMember m.name = false)
    (h : fieldObject t off lv i s = .ok (r, s')) :
    s' = s ∧ ((∃ elem len, t = .array elem len ∧
        r = (off + i * szOf s.dm s.tenv elem, elem, elemLv s.dm elem lv i, none, i)) ∨
      (∃ k tag ci m o, t = .composite k tag ∧ s.tenv.find? k tag = some ci ∧
        ci.decl.members[i]? = some m ∧ ci.offsets[i]? = some o ∧
        r = (off + o, m.ty, .member lv k tag m.name, none, i))) := by
  cases t with
  | array elem len =>
    simp only [fieldObject, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
      Except.bind, pure, Except.pure] at h
    rcases h1 : Elab.sizeOf elem s with _ | ⟨sz, s1⟩
    · rw [h1] at h; cases h
    rw [h1] at h
    obtain ⟨rfl, hsz⟩ := sizeOf_ok h1
    simp only [StateT.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, .inl ⟨elem, len, rfl, by rw [hsz]⟩⟩
  | composite k tag =>
    rcases hci : s.tenv.find? k tag with _ | ci
    · simp only [fieldObject, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
        Except.bind, pure, Except.pure] at h
      unfold St.fields at h
      rw [hci] at h
      exact absurd h err_ok
    · simp only [fieldObject, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
        Except.bind, pure, Except.pure] at h
      rw [fields_noRun hci (hrun ci (List.mem_of_find?_eq_some hci))] at h
      dsimp only at h
      rw [plain_get] at h
      rcases h1 : ci.decl.members[i]? with _ | m <;> rcases h2 : ci.offsets[i]? with _ | o <;>
        simp only [h1, h2] at h
      all_goals try exact absurd h err_ok
      simp only [StateT.pure] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, .inr ⟨k, tag, ci, m, o, rfl, hci, h1, h2, rfl⟩⟩
  | _ =>
    simp only [fieldObject, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
      Except.bind, pure, Except.pure] at h
    exact absurd h err_ok

/-- Subobject `i` of an aggregate or union, as the elaborator finds it for
the scalars it zeroes (§6.7.9p10, p21). -/
theorem subObject_ok {t : CType} {off : Nat} {lv : Expr} {i : Nat} {s s' : Elab.St}
    {r : Nat × CType × Expr} (h : subObject t off lv i s = .ok (r, s')) :
    s' = s ∧ ((∃ elem len, t = .array elem len ∧
        r = (off + i * szOf s.dm s.tenv elem, elem, elemLv s.dm elem lv i)) ∨
      (∃ k tag ci m o, t = .composite k tag ∧ s.tenv.find? k tag = some ci ∧
        ci.decl.members[i]? = some m ∧ ci.offsets[i]? = some o ∧
        r = (off + o, m.ty, .member lv k tag m.name))) := by
  cases t with
  | array elem len =>
    simp only [subObject, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
      Except.bind, pure, Except.pure] at h
    rcases h1 : Elab.sizeOf elem s with _ | ⟨sz, s1⟩
    · rw [h1] at h; cases h
    rw [h1] at h
    obtain ⟨rfl, hsz⟩ := sizeOf_ok h1
    simp only [StateT.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, .inl ⟨elem, len, rfl, by rw [hsz]⟩⟩
  | composite k tag =>
    rcases hci : s.tenv.find? k tag with _ | ci
    · simp only [subObject, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
        Except.bind, pure, Except.pure, hci] at h
      exact absurd h err_ok
    · simp only [subObject, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
        Except.bind, pure, Except.pure, hci] at h
      rcases h1 : ci.decl.members[i]? with _ | m <;> rcases h2 : ci.offsets[i]? with _ | o <;>
        simp only [h1, h2] at h
      all_goals try exact absurd h err_ok
      simp only [StateT.pure] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, .inr ⟨k, tag, ci, m, o, rfl, hci, h1, h2, rfl⟩⟩
  | _ =>
    simp only [subObject, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
      Except.bind, pure, Except.pure] at h
    exact absurd h err_ok

theorem memberOffset_go {f : String} : ∀ (ms : List Member) (os : List Nat) (m : Member) (o : Nat),
    (ms.map (·.name)).Nodup → (m, o) ∈ ms.zip os → m.name = f →
    memberOffset?.go f ms os = some (o, m.ty)
  | [], _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, h, _ => by simp at h
  | m' :: ms, o' :: os, m, o, hn, h, hf => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rw [memberOffset?.go]
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [hf]
    · have hne : (m'.name == f) = false := by
        rw [beq_eq_false_iff_ne]
        rintro rfl
        exact hn.1 ⟨m, List.of_mem_zip h |>.1, hf⟩
      rw [hne]
      exact memberOffset_go ms os m o hn.2 h hf

theorem memberOffset_lay {E : TypeEnv} {tag : String} {ci : CompositeInfo}
    (hci : E.find? .struct tag = some ci) (hn : (ci.decl.members.map (·.name)).Nodup)
    {m : Member} {o : Nat} (h : (m, o) ∈ ci.decl.members.zip ci.offsets) :
    memberOffset? E .struct tag m.name = some (o, m.ty) := by
  simp only [memberOffset?, hci]
  exact memberOffset_go _ _ m o hn h rfl

theorem mem_zip_get {α β : Type} {xs : List α} {ys : List β} {i : Nat} {x : α} {y : β}
    (h1 : xs[i]? = some x) (h2 : ys[i]? = some y) : (x, y) ∈ xs.zip ys :=
  List.mem_iff_getElem?.2 ⟨i, List.getElem?_zip_eq_some.2 ⟨h1, h2⟩⟩

/-- A string literal is not an expression of the fragment. -/
theorem asString_qty : ∀ {x : Ast.Expr} {p : IntKind × List Nat}, asString x = some p →
    qty dm σ x = none
  | .string (.str _ _), _, _ => rfl
  | .paren x, _, h => by simp only [asString] at h; simp only [qty]; exact asString_qty h

theorem lok_qty {t : CType} {x : Ast.Expr} (h : lok dm σ t x = true) : (qty dm σ x).isSome := by
  simp only [lok, Bool.and_eq_true] at h
  have h := h.2
  unfold linitOk at h
  rcases hq : qty dm σ x with _ | cl
  · rw [hq] at h; cases h
  · rfl

/-- The names of the members of a structure or union without bit-fields. -/
theorem fields_names {k : CompositeKind} {tag : String} {ci : CompositeInfo} {s : Elab.St}
    (hci : s.tenv.find? k tag = some ci)
    (hrun : ∀ m ∈ ci.decl.members, isRunMember m.name = false)
    (hlen : ci.offsets.length = ci.decl.members.length) {fs : List Field}
    (hf : s.fields k tag = some fs) : fs.map Field.name = ci.decl.members.map (·.name) := by
  rw [fields_noRun hci hrun, Option.some.injEq] at hf
  subst hf
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, plain_get, List.getElem?_map]
  rcases h1 : ci.decl.members[i]? with _ | m
  · rfl
  · have : i < ci.offsets.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.1 h1).1
    rw [List.getElem?_eq_getElem this]
    rfl

/-- A designator of a member that is no anonymous structure or union
names it (§6.7.2.1p13, §6.7.9p7). -/
theorem memberPath_direct {s : Elab.St} {k : CompositeKind} {tag f : String} {fs : List Field}
    (hf : s.fields k tag = some fs) (hm : fs.any (·.name == f) = true) :
    memberPath s fuel k tag f = some [f] := by
  rw [show fuel = 99999 + 1 from rfl, memberPath, hf]
  simp [hm]

/-- The constant of a `case` label of the fragment, as the elaborator
finds it. -/
theorem elabICE_const {e : Ast.Expr} {w : Int} (hw : caseVal dm e = some w) {n : Nat}
    {what : String} {s s' : Elab.St} {p : IntKind × Int} (hd : s.dm = dm)
    (h : elabICE n e what s = .ok (p, s')) : p.2 = w ∧ s' = s := by
  cases n with
  | zero =>
    rw [elabICE] at h
    simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Except.bind, pure, Except.pure, StateT.lift] at h
  | succ n =>
    unfold caseVal at hw
    split at hw
    · rename_i v k
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hw
      obtain ⟨hin, rfl⟩ := hw
      rw [elabICE] at h
      simp only [bind, StateT.bind, Except.bind] at h
      cases n with
      | zero =>
        rw [elabExpr] at h
        simp [err, throw, throwThe, MonadExceptOf.throw, get, getThe, MonadStateOf.get,
          StateT.get, Except.bind, pure, Except.pure, StateT.lift, StateT.bind, bind] at h
      | succ n =>
        rw [elabExpr] at h
        simp [pure, StateT.pure, Except.pure, rval_plain, StateT.bind, Except.bind, bind, Elab.cval,
          get, getThe, MonadStateOf.get, StateT.get, Elab.constVal, hd, hin] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
    · rename_i v k
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hw
      obtain ⟨hin, rfl⟩ := hw
      rw [elabICE] at h
      simp only [bind, StateT.bind, Except.bind] at h
      cases n with
      | zero =>
        rw [elabExpr] at h
        simp [err, throw, throwThe, MonadExceptOf.throw, get, getThe, MonadStateOf.get,
          StateT.get, Except.bind, pure, Except.pure, StateT.lift, StateT.bind, bind] at h
      | succ n =>
        rw [elabExpr] at h
        simp [pure, StateT.pure, Except.pure, rval_plain, StateT.bind, Except.bind, bind, Elab.cval,
          get, getThe, MonadStateOf.get, StateT.get, Elab.constVal, hd, hin] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
    · simp at hw

/-! ## The surface semantics: an expression for a subaggregate -/

/-- An expression for a scalar, not a subaggregate (§6.7.9p11), is its
leaf. -/
theorem lstrOf_expr {t : CType} {x : Ast.Expr} (hx : lstr x = none) :
    lstrOf t (.expr x) = none := by
  unfold lstrOf; split <;> simp_all

theorem lstrOf_one {t : CType} {x : Ast.Expr} {b : Bool} (hx : lstr x = none) :
    lstrOf t (.list [.mk [] (.expr x)] b) = none := by
  unfold lstrOf; split <;> simp_all

theorem lstrOf_list {t : CType} {items : List Ast.InitItem} {b : Bool}
    (hx : ∀ x, items = [.mk [] (.expr x)] → lstr x = none) :
    lstrOf t (.list items b) = none := by
  unfold lstrOf; split <;> simp_all

theorem lobj_expr {E : TypeEnv} {ok : CType → Ast.Expr → Bool} {x : Ast.Expr} {n : Nat}
    {t : CType} {off : Nat} {path : List LStep} {ls : List LLeaf}
    (hx : lstrOf t (.expr x) = none)
    (h : lobj dm E ok n t off path (.expr x) = some ls) :
    ls = [⟨off, t, path, x, none, none⟩] ∧ ok t x = true ∧ lelide (.expr x) t = false := by
  cases n with
  | zero => simp [lobj] at h
  | succ n =>
    simp only [lobj, hx] at h
    cases t <;> simp only [reduceCtorEq] at h <;> (try split at h) <;>
      (try simp only [Option.some.injEq, reduceCtorEq] at h) <;> (try cases h) <;>
      exact ⟨rfl, by assumption, rfl⟩

/-- An expression that starts a list without braces for a subaggregate
(§6.7.9p20), and that the list takes, is a leaf of it: it initializes a
scalar. -/
theorem first_leaf {E : TypeEnv} {ok : CType → Ast.Expr → Bool} {x : Ast.Expr}
    (hx : lstr x = none) : ∀ n : Nat,
    (∀ (t : CType) (off : Nat) (path : List LStep) (rest : List Ast.InitItem)
      (braced first : Bool) (idx count : Nat) (sls : List LLeaf) (rest' : List Ast.InitItem),
      litems dm E ok n t off path (.mk [] (.expr x) :: rest) braced first idx count =
        some (sls, rest') → rest'.length < rest.length + 1 →
        ∃ l ∈ sls, l.e = x ∧ ok l.ty x = true) ∧
    (∀ (t : CType) (off : Nat) (path : List LStep) (rest : List Ast.InitItem)
      (braced first : Bool) (sls : List LLeaf) (rest' : List Ast.InitItem),
      llist dm E ok n t off path (.mk [] (.expr x) :: rest) braced first = some (sls, rest') →
      rest'.length < rest.length + 1 → ∃ l ∈ sls, l.e = x ∧ ok l.ty x = true)
  | 0 => ⟨fun _ _ _ _ _ _ _ _ _ _ h => by simp [litems] at h,
      fun _ _ _ _ _ _ _ _ h => by simp [llist] at h⟩
  | n + 1 => by
    have ih := first_leaf (E := E) (ok := ok) hx n
    refine ⟨fun t off path rest braced first idx count sls rest' h hl => ?_,
      fun t off path rest braced first sls rest' h hl => ?_⟩
    · simp only [litems, List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, ldesig, Bool.false_or] at h
      split at h
      · split at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          simp at hl
      · split at h
        · cases h
        rename_i soff sty spath _
        split at h
        · split at h
          · rename_i ls r1 h1
            split at h
            · cases h
            rename_i hr1
            obtain ⟨⟨ls2, r2⟩, -, he⟩ := Option.map_eq_some_iff.1 h
            simp only [Prod.mk.injEq] at he
            obtain ⟨rfl, -⟩ := he
            obtain ⟨l, hl1, hl2⟩ := ih.2 _ _ _ _ _ _ _ _ h1 (by omega)
            exact ⟨l, List.mem_append_left _ (List.mem_append_right _ hl1), hl2⟩
          · cases h
        · split at h
          · rename_i ls h1
            obtain ⟨⟨ls2, r2⟩, -, he⟩ := Option.map_eq_some_iff.1 h
            simp only [Prod.mk.injEq] at he
            obtain ⟨rfl, -⟩ := he
            obtain ⟨rfl, hok, -⟩ := lobj_expr (lstrOf_expr hx) h1
            exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)),
              rfl, hok⟩
          · cases h
    · simp only [llist] at h
      split at h
      · exact ih.1 _ _ _ _ _ _ _ _ _ _ h hl
      · cases h

theorem lelide_str {x : Ast.Expr} {t : CType} (h : lelide (.expr x) t = true) : lstr x = none := by
  revert h; unfold lelide; split <;> simp_all

/-- An expression for an aggregate or union is a string literal for an
array of characters (§6.7.9p14). -/
theorem lobj_expr_agg {E : TypeEnv} {ok : CType → Ast.Expr → Bool} {x : Ast.Expr} {n : Nat}
    {t : CType} {off : Nat} {path : List LStep} {ls : List LLeaf}
    (h : lobj dm E ok n t off path (.expr x) = some ls) :
    (∀ e l, t = .array e l → ∃ k len, t = .array (.int k) len ∧ (lstr x).isSome = true) ∧
      ∀ k tag, t = .composite k tag → False := by
  cases n with
  | zero => simp [lobj] at h
  | succ n =>
    simp only [lobj] at h
    rcases hso : lstrOf t (.expr x) with _ | ⟨k, len, x', k', vs⟩
    · rw [hso] at h
      dsimp only at h
      refine ⟨fun e l he => ?_, fun k tag he => ?_⟩ <;> subst he <;> simp at h
    · obtain ⟨rfl, hi, hx⟩ := lstrOf_some hso
      rcases hi with hi | ⟨b, hi⟩ <;> cases hi
      exact ⟨fun _ _ _ => ⟨_, _, rfl, by simp [hx]⟩, fun _ _ h => by cases h⟩

/-! ## The leaves of an initializer list -/

/-- The claim on `initObject`. -/
def InitObjC (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (lv0 : Expr) (n : Nat) : Prop :=
  ∀ (N : Nat) (t : CType) (off : Nat) (lv : Expr) (path : List LStep) (i : Ast.Init)
    (s s' : Elab.St) (r : List Leaf × Nat) (sls : List LLeaf),
    PAgrees dm σ s ctx env → laggOk dm σ.tags N t = true → LvAt dm σ ctx env lv0 lv path →
    lobj dm σ.tags (lok dm σ) n t off path i = some sls →
    initObject n t off lv i s = .ok (r, s') → Leaves dm σ ctx env lv0 s r.1 sls s'

/-- The claim on `initList`. -/
def InitListC (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (lv0 : Expr) (n : Nat) : Prop :=
  ∀ (N : Nat) (t : CType) (off : Nat) (lv : Expr) (path : List LStep)
    (items : List Ast.InitItem) (braced first : Bool) (s s' : Elab.St)
    (r : List Leaf × List Ast.InitItem × Nat) (sls : List LLeaf) (rest : List Ast.InitItem),
    PAgrees dm σ s ctx env → laggOk dm σ.tags N t = true → LvAt dm σ ctx env lv0 lv path →
    llist dm σ.tags (lok dm σ) n t off path items braced first = some (sls, rest) →
    initList n t off lv items braced first s = .ok (r, s') →
    r.2.1 = rest ∧ Leaves dm σ ctx env lv0 s r.1 sls s'

theorem bind_ok' {α β : Type} {x : E α} {f : α → E β} {s : Elab.St} {r : β × Elab.St}
    (h : (x >>= f) s = .ok r) : ∃ a s1, x s = .ok (a, s1) ∧ f a s1 = .ok r :=
  sbind_ok' h

/-- The elaborator's string literal is the surface semantics' (§6.4.5). -/
theorem asString_eq (x : Ast.Expr) : asString x = lstr x := by
  fun_induction asString x <;> simp_all [lstr]

theorem szOf_int (E : TypeEnv) (k : IntKind) : szOf dm E (.int k) = dm.sizeOf k := by
  simp [szOf, sizeAlign]

/-- The leaves of characters of a string literal, at indices of the
array (§6.7.9p14). -/
theorem chars_leaves (hs : PSane dm) (hc : ctx.dm = dm) (hct : TExt σ.tags ctx.tenv)
    (hpos : ∀ ci ∈ σ.tags, 0 < ci.size) {lv0 lv : Expr} {path : List LStep}
    (hlv : LvAt dm σ ctx env lv0 lv path) {e : IntKind} {off len : Nat} {x : Ast.Expr}
    {s : Elab.St} (hlen : (len : Int) ≤ dm.maxValue (pdKind dm)) :
    ∀ L : List (Nat × Nat), (∀ q ∈ L, q.1 < len) →
    Leaves dm σ ctx env lv0 s
      (L.map fun q => (⟨off + q.1 * dm.sizeOf e, .int e,
        elemLv dm (.int e) lv q.1, .intConst e (dm.convert e q.2), none, none⟩ : Leaf))
      (L.map fun q => (⟨off + q.1 * szOf dm σ.tags (.int e), .int e,
        path ++ [.elem (.int e) q.1], x, some (q.2 : Int), none⟩ : LLeaf)) s
  | [], _ => .nil
  | (i, v) :: L, hL => by
    have hi := hL (i, v) (List.mem_cons_self ..)
    refine .chr rfl rfl rfl (by simp [szOf_int]) rfl rfl rfl
      (LvAt.elem hs hc hct hpos hlv rfl (by simp only at hi; omega)) rfl
      (chars_leaves hs hc hct hpos hlv hlen L fun q hq => hL q (List.mem_cons_of_mem _ hq))

/-- A string literal that initializes an array of characters
(§6.7.9p14): the elaborator's leaves are those of the surface
semantics. -/
theorem stringLeaves_ok (hs : PSane dm) (hc : ctx.dm = dm) {lv0 lv : Expr}
    {path : List LStep} {N : Nat} {e k : IntKind} {len off : Nat} {x : Ast.Expr}
    {vs : List Nat} {s s' : Elab.St} {r : List Leaf × Nat} {sls : List LLeaf}
    (ha : PAgrees dm σ s ctx env) (hag : laggOk dm σ.tags N (.array (.int e) len) = true)
    (hlv : LvAt dm σ ctx env lv0 lv path)
    (hsur : (if lstrFits dm k e then lchars dm σ.tags e len off path x vs else none) = some sls)
    (h : stringLeaves e len off lv vs s = .ok (r, s')) :
    Leaves dm σ ctx env lv0 s r.1 sls s' := by
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := by
    cases N with
    | zero => simp [laggOk] at hag
    | succ N => exact ⟨N, rfl⟩
  simp only [laggOk, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hag
  obtain ⟨⟨hl0, hlm⟩, -⟩ := hag
  have hf : lstrFits dm k e = true := by
    cases hf : lstrFits dm k e
    · simp [hf] at hsur
    · rfl
  simp only [hf, ↓reduceIte, lchars] at hsur
  split at hsur
  · cases hsur
  rename_i hvl
  simp only [Option.some.injEq] at hsur
  subst hsur
  simp only [stringLeaves, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
    Except.bind, pure, Except.pure] at h
  rw [ha.dm] at h
  have hc1 : (len != 0 && decide (vs.length > len)) = false := by
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]; omega
  simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h
  have hc2 : (len == 0 || decide (vs.length < len)) = decide (vs.length < len) := by
    simp [hl0]
  simp only [hc2] at h
  obtain ⟨rfl, rfl⟩ := h
  try simp only [decide_eq_true_eq]
  refine chars_leaves hs hc ha.ctenv ha.pos hlv hlm _ fun q hq => ?_
  have := (List.of_mem_zip hq).1
  simp only [List.mem_range] at this
  split at this <;> (try simp only [List.length_append, List.length_cons, List.length_nil] at this) <;>
    omega

theorem get_bind_ok {β : Type} {f : Elab.St → E β} {s : Elab.St} {r : β × Elab.St}
    (h : (get >>= f) s = .ok r) : f s s = .ok r := by
  simpa [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind, pure,
    Except.pure] using h

theorem initObjC_succ (hs : PSane dm) (hc : ctx.dm = dm) {lv0 : Expr} {n : Nat}
    (ihO : InitObjC dm σ ctx env lv0 n) (ihL : InitListC dm σ ctx env lv0 n) :
    InitObjC dm σ ctx env lv0 (n + 1) := by
  intro N t off lv path i s s' r sls ha hag hlv hsur h
  rcases hso : lstrOf t i with _ | ⟨k, len, x, k', vs⟩
  case some =>
    -- a string literal, perhaps in braces (§6.7.9p14)
    obtain ⟨rfl, hi, hx⟩ := lstrOf_some hso
    simp only [lobj, hso] at hsur
    rw [initObject.eq_def] at h
    rcases hi with rfl | ⟨b, rfl⟩ <;> dsimp only at h <;> rw [asString_eq, hx] at h <;>
      dsimp only at h <;> have h := get_bind_ok h <;> try dsimp only at h
    · split at h
      · exact absurd h err_bind_ok
      · exact stringLeaves_ok hs hc ha hag hlv hsur h
    · split at h
      · exact stringLeaves_ok hs hc ha hag hlv hsur h
      · exact absurd h err_ok
  -- a list for an aggregate or union
  have hlist : ∀ (items : List Ast.InitItem) (b : Bool) (a : List Leaf × List Ast.InitItem × Nat)
      (s1 : Elab.St), lstrOf t (.list items b) = none →
      lobj dm σ.tags (lok dm σ) (n + 1) t off path (.list items b) = some sls →
      (∃ e l, t = .array e l) ∨ (∃ k tag, t = .composite k tag) →
      initList n t off lv items true true s = .ok (a, s1) →
      a.2.1 = [] ∧ Leaves dm σ ctx env lv0 s a.1 sls s1 := by
    intro items b a s1 hn hs1 hag' h1
    have key : ∀ ls, llist dm σ.tags (lok dm σ) n t off path items true true = some (ls, []) →
        sls = ls → a.2.1 = [] ∧ Leaves dm σ ctx env lv0 s a.1 sls s1 := by
      rintro ls hl rfl
      exact ihL N t off lv path items true true s s1 a sls [] ha hag hlv hl h1
    rcases hag' with ⟨e, l, rfl⟩ | ⟨k, tag, rfl⟩ <;> simp only [lobj, hn] at hs1 <;>
      split at hs1 <;> (try cases hs1) <;> split at hs1 <;> (try cases hs1) <;>
      exact key _ (by assumption) rfl
  rw [initObject.eq_def] at h
  dsimp only at h
  split at h
  · rename_i e len x
    have hx : asString x = none := by
      rw [asString_eq]
      simpa [lstrOf] using hso
    simp only [hx] at h
    exact absurd h err_ok
  · rename_i e len x b
    have hx : asString x = none := by
      rw [asString_eq]
      simpa [lstrOf] using hso
    simp only [hx, bind, StateT.bind, Except.bind] at h
    split at h
    · cases h
    rename_i a ha'
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact (hlist _ b a.1 a.2 hso hsur (.inl ⟨_, _, rfl⟩) ha').2
  · exact absurd h err_ok
  · simp [lobj, hso] at hsur
  · rename_i elem len items b _
    simp only [bind, StateT.bind, Except.bind] at h
    split at h
    · cases h
    rename_i a ha'
    obtain ⟨e1, e2⟩ := hlist _ b a.1 a.2 hso hsur (.inl ⟨_, _, rfl⟩) ha'
    simp only [e1, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure,
      StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact e2
  · rename_i k tag items b
    simp only [bind, StateT.bind, Except.bind] at h
    split at h
    · cases h
    rename_i a ha'
    obtain ⟨e1, e2⟩ := hlist _ b a.1 a.2 hso hsur (.inr ⟨_, _, rfl⟩) ha'
    simp only [e1, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure,
      StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact e2
  · rename_i x h0 h1 h2
    have hs1 : sls = [⟨off, t, path, x, none, none⟩] ∧ lok dm σ t x = true := by
      cases t with
      | array => exact absurd rfl (h1 _ _)
      | composite => exact absurd rfl (h2 _ _)
      | _ =>
        simp only [lobj, hso] at hsur
        split at hsur
        · simp only [Option.some.injEq] at hsur
          exact ⟨hsur.symm, by assumption⟩
        · cases hsur
    obtain ⟨rfl, hok⟩ := hs1
    obtain ⟨v0, s1, e1, h⟩ := sbind_ok' h
    obtain ⟨v, s2, e2, h⟩ := sbind_ok' h
    obtain ⟨val, s3, e3, h⟩ := sbind_ok' h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .leaf e1 e2 e3 rfl rfl rfl rfl hlv hok (laggOk_obj hag) rfl rfl .nil
  · rename_i i' b h0 h1 h2
    have : lobj dm σ.tags (lok dm σ) (n + 1) t off path (.list [.mk [] i'] b) =
        lobj dm σ.tags (lok dm σ) n t off path i' := by
      cases t with
      | array => exact absurd rfl (h1 _ _)
      | composite => exact absurd rfl (h2 _ _)
      | _ => simp only [lobj, lstrOf]
    rw [this] at hsur
    exact ihO N t off lv path i' s s' r sls ha hag hlv hsur h
  · exact absurd h err_ok

/-- Subobject `j` of the current object, as the elaborator finds it, is
the one the surface semantics steps to (§6.5.2.1p2, §6.5.2.3p3). -/
theorem sub_ok (hs : PSane dm) (hc : ctx.dm = dm) {lv0 lv : Expr} {path : List LStep}
    {N : Nat} {t : CType} {off j : Nat} {s s2 : Elab.St}
    {q : Nat × CType × Expr × Option (Nat × Nat) × Nat} (ha : PAgrees dm σ s ctx env)
    (hag : laggOk dm σ.tags (N + 1) t = true) (hlv : LvAt dm σ ctx env lv0 lv path)
    (hj : ∀ e len, t = .array e len → j < len) (hF : fieldObject t off lv j s = .ok (q, s2)) :
    s2 = s ∧ ∃ soff sty slv spath, q = (soff, sty, slv, none, j) ∧
      lsub dm σ.tags t off path j = some (soff, sty, spath) ∧
      LvAt dm σ ctx env lv0 slv spath ∧ laggOk dm σ.tags N sty = true := by
  have hrun : ∀ ci ∈ s.tenv, ∀ m ∈ ci.decl.members, isRunMember m.name = false := by
    rw [ha.tenv]; exact ha.noRun
  obtain ⟨rfl, hq⟩ := fieldObject_ok hrun hF
  refine ⟨rfl, ?_⟩
  rcases hq with ⟨elem, len, rfl, rfl⟩ | ⟨k, tag, ci, m, o, rfl, hci, h1, h2, rfl⟩
  · simp only [laggOk, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hag
    have hj := hj _ _ rfl
    rw [ha.dm, ha.tenv]
    refine ⟨_, _, _, _, rfl, rfl, ?_, hag.2⟩
    have hot := laggOk_obj hag.2
    exact LvAt.elem hs hc ha.ctenv ha.pos hlv hot (by omega)
  · rw [ha.tenv] at hci
    obtain ⟨-, hmem⟩ := laggOk_mem hag hci
    refine ⟨off + o, m.ty, _, path ++ [.mem o], rfl, by simp [lsub, hci, h1, h2], ?_,
      hmem m (List.mem_of_getElem? h1)⟩
    apply LvAt.mem hc ha.ctenv hlv
    cases k with
    | struct =>
      obtain ⟨-, hnd, -⟩ := ha.lay tag ci hci
      exact memberOffset_lay hci hnd (mem_zip_get h1 h2)
    | union =>
      obtain ⟨-, hnd⟩ := laggOk_union hag hci
      simp only [memberOffset?, hci]
      exact memberOffset_go _ _ m o hnd (mem_zip_get h1 h2) rfl

/-- The elaborator reads the items of a list for an array whatever the
number of its elements: that it takes is `count`, and `unb`. -/
theorem fieldObject_arr {e : CType} (L1 L2 : Nat) :
    fieldObject (.array e L1) = fieldObject (.array e L2) := rfl

theorem initItems_len {e : CType} (L1 L2 : Nat) : ∀ (n off : Nat) (lv : Expr)
    (items : List Ast.InitItem) (braced first : Bool) (idx used count : Nat) (unb : Bool)
    (acc : List Leaf),
    initItems n (.array e L1) off lv items braced first idx used count unb acc =
      initItems n (.array e L2) off lv items braced first idx used count unb acc
  | 0, _, _, _, _, _, _, _, _, _, _ => by rw [initItems.eq_def, initItems.eq_def]
  | n + 1, off, lv, [], braced, first, idx, used, count, unb, acc => by
    rw [initItems.eq_def, initItems.eq_def]
  | n + 1, off, lv, .mk desig i :: rest, braced, first, idx, used, count, unb, acc => by
    rw [initItems.eq_def, initItems.eq_def]
    dsimp only
    simp only [initItems_len L1 L2 n, fieldObject_arr L1 L2, Bool.false_eq_true, ↓reduceIte]

/-- The claim on `initItems`. -/
def InitItemsC (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (lv0 : Expr) (n : Nat) :
    Prop :=
  ∀ (N : Nat) (t : CType) (off : Nat) (lv : Expr) (path : List LStep)
    (items : List Ast.InitItem) (braced first : Bool) (idx used count count' : Nat) (unb : Bool)
    (acc : List Leaf) (s s' : Elab.St) (r : List Leaf × List Ast.InitItem × Nat)
    (sls : List LLeaf) (rest : List Ast.InitItem),
    PAgrees dm σ s ctx env → laggOk dm σ.tags (N + 1) t = true → LvAt dm σ ctx env lv0 lv path →
    lcount σ.tags t = some count' →
    ((unb = false ∧ ((∃ tag, t = .composite .union tag) ∨ count = count')) ∨
      (unb = true ∧ braced = true ∧ ∃ e L, t = .array e L)) →
    litems dm σ.tags (lok dm σ) n t off path items braced first idx count' = some (sls, rest) →
    initItems n t off lv items braced first idx used count unb acc s = .ok (r, s') →
    r.2.1 = rest ∧ ∃ ls, r.1 = acc ++ ls ∧ Leaves dm σ ctx env lv0 s ls sls s' ∧
      ((∃ e L, t = .array e L) → r.2.2 = max used (lspan path.length sls))


theorem lfull_other {t : CType} (ht : ∀ tag, t = .composite .union tag → False) (b : Bool)
    (j c : Nat) : lfull t b j c = decide (c ≤ j) := by
  unfold lfull
  split
  · exact absurd rfl (ht _)
  · rfl

theorem finish_o {lv0 : Expr} {s s2 s3 : Elab.St} {acc ls1 ls2 : List Leaf}
    {sls1 sls2 : List LLeaf} {t : CType} {off j : Nat} {path : List LStep}
    (ht : ∀ tag, t = .composite .union tag → False) (h1 : Leaves dm σ ctx env lv0 s ls1 sls1 s2)
    (h2 : Leaves dm σ ctx env lv0 s2 ls2 sls2 s3) :
    ∃ ls, acc ++ ls1 ++ ls2 = acc ++ ls ∧
      Leaves dm σ ctx env lv0 s ls (lmark t off path j ++ sls1 ++ sls2) s3 := by
  have : lmark t off path j = [] := by
    unfold lmark; split
    · exact absurd rfl (ht _)
    · rfl
  rw [this, List.nil_append]
  exact ⟨ls1 ++ ls2, by simp, h1.append h2⟩

/-- The mark that a union is initialized through member `j` (§6.7.9p17). -/
theorem finish_u {lv0 : Expr} {s s2 s3 : Elab.St} {acc ls1 ls2 : List Leaf} {P : Leaf}
    {sls1 sls2 : List LLeaf} {tag : String} {off j : Nat} {path : List LStep}
    (hp : P.pick = some j) (hb : P.bits = none) (ho : P.off = off)
    (hty : P.ty = .composite .union tag)
    (h1 : Leaves dm σ ctx env lv0 s ls1 sls1 s2) (h2 : Leaves dm σ ctx env lv0 s2 ls2 sls2 s3) :
    ∃ ls, acc ++ [P] ++ ls1 ++ ls2 = acc ++ ls ∧
      Leaves dm σ ctx env lv0 s ls (lmark (.composite .union tag) off path j ++ sls1 ++ sls2) s3 :=
  ⟨P :: (ls1 ++ ls2), by simp, .pick hp rfl ho hty hb (h1.append h2)⟩

/-- `finish_o`, and the elements the leaves span (§6.7.9p22). -/
theorem finish_o' {lv0 : Expr} {s s2 s3 : Elab.St} {acc ls1 ls2 : List Leaf}
    {sls1 sls2 : List LLeaf} {t : CType} {off j used u : Nat} {path : List LStep}
    (ht : ∀ tag, t = .composite .union tag → False) (h1 : Leaves dm σ ctx env lv0 s ls1 sls1 s2)
    (h2 : Leaves dm σ ctx env lv0 s2 ls2 sls2 s3)
    (hu : (∃ e L, t = .array e L) → u = max (max used (j + 1)) (lspan path.length sls2))
    (hsp : (∃ e L, t = .array e L) →
      lspan path.length (lmark t off path j ++ sls1 ++ sls2) = max (j + 1) (lspan path.length sls2)) :
    ∃ ls, acc ++ ls1 ++ ls2 = acc ++ ls ∧
      Leaves dm σ ctx env lv0 s ls (lmark t off path j ++ sls1 ++ sls2) s3 ∧
      ((∃ e L, t = .array e L) → u = max used (lspan path.length (lmark t off path j ++ sls1 ++ sls2))) := by
  obtain ⟨ls, e, L⟩ := finish_o (acc := acc) (j := j) (off := off) (path := path) ht h1 h2
  exact ⟨ls, e, L, fun ha => by rw [hu ha, hsp ha]; omega⟩

/-- `finish_u`: a union is no array. -/
theorem finish_u' {lv0 : Expr} {s s2 s3 : Elab.St} {acc ls1 ls2 : List Leaf} {P : Leaf}
    {sls1 sls2 : List LLeaf} {tag : String} {off j u used : Nat} {path : List LStep}
    (hp : P.pick = some j) (hb : P.bits = none) (ho : P.off = off)
    (hty : P.ty = .composite .union tag)
    (h1 : Leaves dm σ ctx env lv0 s ls1 sls1 s2) (h2 : Leaves dm σ ctx env lv0 s2 ls2 sls2 s3) :
    ∃ ls, acc ++ [P] ++ ls1 ++ ls2 = acc ++ ls ∧
      Leaves dm σ ctx env lv0 s ls (lmark (.composite .union tag) off path j ++ sls1 ++ sls2) s3 ∧
      ((∃ e L, CType.composite .union tag = .array e L) →
        u = max used (lspan path.length (lmark (.composite .union tag) off path j ++ sls1 ++ sls2))) :=
  ⟨P :: (ls1 ++ ls2), by simp, .pick hp rfl ho hty hb (h1.append h2), fun ⟨_, _, he⟩ => by cases he⟩

/-- The leaves of a subobject that takes an initializer are some. -/
theorem ne_obj {E : TypeEnv} {ok : CType → Ast.Expr → Bool} {n N : Nat} {t : CType} {off : Nat}
    {path : List LStep} {i : Ast.Init} {ls : List LLeaf} (hag : laggOk dm E N t = true)
    (h : lobj dm E ok n t off path i = some ls) : ls ≠ [] :=
  (lnonempty n).1 N t off path i ls hag h

theorem ne_desig {E : TypeEnv} {ok : CType → Ast.Expr → Bool} {n N : Nat} {t : CType} {off : Nat}
    {path : List LStep} {d : List Ast.Designator} {i : Ast.Init} {r r' : List Ast.InitItem}
    {ls : List LLeaf} (hag : laggOk dm E N t = true)
    (h : llist dm E ok n t off path (.mk d i :: r) false true = some (ls, r')) (hd : d ≠ []) :
    ls ≠ [] := by
  intro h0
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := by
    cases N with
    | zero => simp [laggOk] at hag
    | succ N => exact ⟨N, rfl⟩
  obtain ⟨-, h2⟩ := (lnonempty n).2.1 _ _ _ _ _ _ _ _ _ hag h h0
  exact absurd (h2 _ _ _ rfl hd) (by simp)

theorem ne_elide {E : TypeEnv} {ok : CType → Ast.Expr → Bool} {n N : Nat} {t : CType} {off : Nat}
    {path : List LStep} {i : Ast.Init} {r r' : List Ast.InitItem}
    {ls : List LLeaf} (hag : laggOk dm E N t = true)
    (h : llist dm E ok n t off path (.mk [] i :: r) false false = some (ls, r'))
    (hl : r'.length < r.length + 1) : ls ≠ [] := by
  intro h0
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := by
    cases N with
    | zero => simp [laggOk] at hag
    | succ N => exact ⟨N, rfl⟩
  obtain ⟨rfl, -⟩ := (lnonempty n).2.1 _ _ _ _ _ _ _ _ _ hag h h0
  simp at hl

theorem initItemsC_succ (hs : PSane dm) (hc : ctx.dm = dm) {lv0 : Expr} {n : Nat}
    (ihO : InitObjC dm σ ctx env lv0 n) (ihL : InitListC dm σ ctx env lv0 n)
    (ihI : InitItemsC dm σ ctx env lv0 n) : InitItemsC dm σ ctx env lv0 (n + 1) := by
  intro N t off lv path items braced first idx used count count' unb acc s s' r sls rest ha hag hlv
    hcnt hcc hsur h
  rcases items with _ | ⟨⟨desig, i⟩, rest0⟩
  · simp only [litems, Option.some.injEq, Prod.mk.injEq] at hsur
    obtain ⟨rfl, rfl⟩ := hsur
    rw [initItems.eq_def] at h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, [], by simp, .nil, fun _ => by simp⟩
  rw [initItems.eq_def] at h
  dsimp only at h
  simp only [litems] at hsur
  by_cases hb : (!desig.isEmpty && !(braced || first)) = true
  · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsur
    simp only [hb, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := hsur
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, [], by simp, .nil, fun _ => by simp⟩
  simp only [hb, Bool.false_eq_true, ↓reduceIte] at hsur h
  rcases hd : ldesig dm σ.tags t idx desig with _ | ⟨j, d'⟩
  · rw [hd] at hsur; cases hsur
  rw [hd] at hsur
  dsimp only at hsur
  obtain ⟨p, s1, hD, hK⟩ := sbind_ok' h
  have hdes : p = (j, d') ∧ s1 = s := by
    clear hK h hsur
    rcases desig with _ | ⟨d0, ds⟩
    · simp only [ldesig, Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hD
      exact ⟨hD.1.symm, hD.2.symm⟩
    · cases d0 with
      | index e =>
        simp only [ldesig] at hd
        split at hd
        · rename_i elem len v hv
          split at hd
          · cases hd
          rename_i hv0
          simp only [Option.some.injEq, Prod.mk.injEq] at hd
          obtain ⟨rfl, rfl⟩ := hd
          dsimp only at hD
          simp only [bind, StateT.bind, Except.bind] at hD
          split at hD
          · cases hD
          rename_i q hE
          obtain ⟨e1, e2⟩ := elabICE_const hv ha.dm hE
          rw [e1] at hD
          simp only [hv0, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at hD
          exact ⟨hD.1.symm, hD.2.symm.trans e2⟩
        · cases hd
      | field f =>
        simp only [ldesig] at hd
        split at hd
        · rename_i tag
          rcases hci : σ.tags.find? .struct tag with _ | ci
          · rw [hci] at hd; cases hd
          rw [hci] at hd
          obtain ⟨j0, hj0, he⟩ := Option.map_eq_some_iff.1 hd
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have hci' : s.tenv.find? .struct tag = some ci := by rw [ha.tenv]; exact hci
          have hrun := ha.noRun ci (List.mem_of_find?_eq_some hci)
          obtain ⟨hlen, -, -⟩ := ha.lay tag ci hci
          have hfs := fields_noRun hci' hrun
          have hnm := fields_names hci' hrun hlen hfs
          have hany : (((List.range ci.decl.members.length).zip (ci.decl.members.zip ci.offsets)).map
              fun (i, m, o) => Field.plain i o m).any (·.name == f) = true := by
            have : (ci.decl.members.map (·.name)).findIdx? (· == f) = some j0 := by
              rw [List.findIdx?_map]; exact hj0
            rw [← hnm] at this
            rw [List.findIdx?_map] at this
            obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 this
            exact List.any_eq_true.2 ⟨_, List.getElem_mem hlt, hp⟩
          have hidx : (((List.range ci.decl.members.length).zip (ci.decl.members.zip ci.offsets)).map
              fun (i, m, o) => Field.plain i o m).findIdx? (·.name == f) = some j0 := by
            have : (ci.decl.members.map (·.name)).findIdx? (· == f) = some j0 := by
              rw [List.findIdx?_map]; exact hj0
            rw [← hnm, List.findIdx?_map] at this
            exact this
          simp only [get, getThe, MonadStateOf.get, StateT.get, StateT.bind, bind, Except.bind,
            pure, Except.pure] at hD
          rw [hfs] at hD
          simp only [StateT.get, StateT.bind, bind, Except.bind, pure, Except.pure] at hD
          rw [memberPath_direct hfs hany] at hD
          dsimp only at hD
          rw [hidx] at hD
          simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, List.map_nil,
            List.nil_append] at hD
          exact ⟨hD.1.symm, hD.2.symm⟩
        · rename_i tag
          rcases hci : σ.tags.find? .union tag with _ | ci
          · rw [hci] at hd; cases hd
          rw [hci] at hd
          obtain ⟨j0, hj0, he⟩ := Option.map_eq_some_iff.1 hd
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have hci' : s.tenv.find? .union tag = some ci := by rw [ha.tenv]; exact hci
          have hrun := ha.noRun ci (List.mem_of_find?_eq_some hci)
          obtain ⟨hlen, -⟩ := laggOk_union hag hci
          have hfs := fields_noRun hci' hrun
          have hnm := fields_names hci' hrun hlen hfs
          have hany : (((List.range ci.decl.members.length).zip (ci.decl.members.zip ci.offsets)).map
              fun (i, m, o) => Field.plain i o m).any (·.name == f) = true := by
            have : (ci.decl.members.map (·.name)).findIdx? (· == f) = some j0 := by
              rw [List.findIdx?_map]; exact hj0
            rw [← hnm] at this
            rw [List.findIdx?_map] at this
            obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 this
            exact List.any_eq_true.2 ⟨_, List.getElem_mem hlt, hp⟩
          have hidx : (((List.range ci.decl.members.length).zip (ci.decl.members.zip ci.offsets)).map
              fun (i, m, o) => Field.plain i o m).findIdx? (·.name == f) = some j0 := by
            have : (ci.decl.members.map (·.name)).findIdx? (· == f) = some j0 := by
              rw [List.findIdx?_map]; exact hj0
            rw [← hnm, List.findIdx?_map] at this
            exact this
          simp only [get, getThe, MonadStateOf.get, StateT.get, StateT.bind, bind, Except.bind,
            pure, Except.pure] at hD
          rw [hfs] at hD
          simp only [StateT.get, StateT.bind, bind, Except.bind, pure, Except.pure] at hD
          rw [memberPath_direct hfs hany] at hD
          dsimp only at hD
          rw [hidx] at hD
          simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, List.map_nil,
            List.nil_append] at hD
          exact ⟨hD.1.symm, hD.2.symm⟩
        · cases hd
  obtain ⟨rfl, hs1⟩ := hdes
  subst s1
  dsimp only at hK
  -- whether the current object is a union
  have hfo : ∀ (q : Nat × CType × Expr × Option (Nat × Nat) × Nat) (s2 : Elab.St),
      fieldObject t off lv j s = .ok (q, s2) → (∀ e len, t = .array e len → j < len) →
      s2 = s ∧ ∃ soff sty slv spath,
      q = (soff, sty, slv, none, j) ∧ lsub dm σ.tags t off path j = some (soff, sty, spath) ∧
      LvAt dm σ ctx env lv0 slv spath ∧ laggOk dm σ.tags N sty = true :=
    fun q s2 hF hj => sub_ok hs hc ha hag hlv hj hF
  split at hK
  case' h_1 =>
    rename_i tag
    rcases hcc with ⟨rfl, -⟩ | ⟨-, -, e0, L0, he⟩
    all_goals first | (cases he; done) | skip
    simp only [ge_iff_le, ↓reduceIte] at hK
    simp only [lfull] at hsur
  case' h_2 =>
    rename_i ht
    rcases hcc with ⟨rfl, ⟨tag, rfl⟩ | rfl⟩ | ⟨rfl, hbr, e0, L0, rfl⟩
    · exact absurd rfl (ht tag)
    all_goals first
      | (have _ := hbr
         subst hbr
         -- an array of unknown size takes what the list has (§6.7.9p22)
         rw [lfull_other ht] at hsur
         split at hsur
         · simp at hsur
         rename_i hS)
      | (simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
           ge_iff_le] at hK
         rw [lfull_other ht] at hsur)
  all_goals
    first
      | (have _ := hS
         simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hK)
      | (split at hK
         · rename_i hC
           simp only [hC, ↓reduceIte] at hsur
           cases hde : desig.isEmpty <;> cases braced <;>
             simp only [hde, Bool.not_true, Bool.not_false, Bool.or_true, Bool.or_false,
               Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Option.some.injEq, Prod.mk.injEq
               ] at hsur hK <;>
             (try exact absurd hK err_bind_ok) <;> (try exact absurd hK err_ok) <;>
             (try exact Option.noConfusion hsur)
           all_goals
             simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hK
             obtain ⟨rfl, rfl⟩ := hsur
             obtain ⟨rfl, rfl⟩ := hK
             exact ⟨rfl, [], by simp, .nil, fun _ => by simp⟩
         rename_i hC
         simp only [hC, Bool.false_eq_true, ↓reduceIte] at hsur)
    obtain ⟨q, s2, hF, hK⟩ := sbind_ok' hK
    obtain ⟨hs2, soff, sty, slv, spath, rfl, hls, hlvS, hagS⟩ :=
      hfo q s2 hF (fun e len he => by
        first
          | (cases he; done)
          | (subst he
             simp only [lcount, Option.some.injEq] at hcnt
             subst hcnt
             simp only [decide_eq_true_eq] at hC
             omega)
          | (cases he
             simp only [lcount, Option.some.injEq] at hcnt
             subst hcnt
             simp only [decide_eq_true_eq] at hS
             omega))
    subst s2
    rw [hls] at hsur
    dsimp only at hsur hK
    split at hK
    · -- designators for the subobject (§6.7.9p18)
      rename_i hd'
      simp only [hd', ↓reduceIte] at hsur
      obtain ⟨x1, s3, hL, hK⟩ := sbind_ok' hK
      split at hsur
      · rename_i ls rest' hl
        obtain ⟨⟨ls2, rest2⟩, hI', he⟩ := Option.map_eq_some_iff.1 hsur
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨e1, L1⟩ := ihL N sty soff slv spath _ false true _ s3 x1 ls rest' ha hagS hlvS hl hL
        rw [e1] at hK
        have ha3 := ha.keep (L1.keeps hs hc ha)
        obtain ⟨e2, ls3, e3, L2, U2⟩ := ihI N _ off lv path _ _ false (j + 1) _ _ _ _ _ s3 s' r ls2
          rest2 ha3 hag hlv hcnt
          (by first | exact .inl ⟨rfl, .inl ⟨_, rfl⟩⟩ | exact .inl ⟨rfl, .inr rfl⟩ |
            exact .inr ⟨rfl, rfl, _, _, rfl⟩) hI' hK
        refine ⟨e2, ?_⟩
        rw [e3]
        first
          | exact finish_o' ht L1 L2 U2 (fun ⟨_, _, he⟩ => by
              cases he; exact lspan_step hls ((lpaths n).2.1 _ _ _ _ _ _ _ _ hl) (ne_desig hagS hl (by simpa using hd')))
          | exact finish_u' rfl rfl rfl rfl L1 L2
      · cases hsur
    rename_i hd'
    cases i with
    | list items b =>
      -- a list for the subobject (§6.7.9p17)
      dsimp only at hK
      simp only [hd', lelide, Bool.false_eq_true, ↓reduceIte] at hsur
      obtain ⟨x1, s3, hO, hK⟩ := sbind_ok' hK
      split at hsur
      · rename_i ls hl
        obtain ⟨⟨ls2, rest2⟩, hI', he⟩ := Option.map_eq_some_iff.1 hsur
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have L1 := ihO N sty soff slv spath _ _ s3 x1 ls ha hagS hlvS hl hO
        have ha3 := ha.keep (L1.keeps hs hc ha)
        obtain ⟨e2, ls3, e3, L2, U2⟩ := ihI N _ off lv path _ _ false (j + 1) _ _ _ _ _ s3 s' r ls2
          rest2 ha3 hag hlv hcnt
          (by first | exact .inl ⟨rfl, .inl ⟨_, rfl⟩⟩ | exact .inl ⟨rfl, .inr rfl⟩ |
            exact .inr ⟨rfl, rfl, _, _, rfl⟩) hI' hK
        refine ⟨e2, ?_⟩
        rw [e3]
        first
          | exact finish_o' ht L1 L2 U2 (fun ⟨_, _, he⟩ => by
              cases he; exact lspan_step hls ((lpaths n).1 _ _ _ _ _ hl) (ne_obj hagS hl))
          | exact finish_u' rfl rfl rfl rfl L1 L2
      · cases hsur
    | expr x =>
    dsimp only at hK
    obtain ⟨b, s4, hW, hKW⟩ := bind_ok' hK
    clear hK
    by_cases hel : lelide (.expr x) sty = true
    · -- braces elided: the subaggregate takes the initializers it needs (§6.7.9p20)
      simp only [hd', hel, Bool.false_eq_true, ↓reduceIte] at hsur
      split at hsur
      · rename_i ls rest' hl
        split at hsur
        · cases hsur
        rename_i hlen
        obtain ⟨⟨ls2, rest2⟩, hI', he⟩ := Option.map_eq_some_iff.1 hsur
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨l, -, -, hok⟩ := (first_leaf (lelide_str hel) n).2 _ _ _ _ _ _ _ _ hl (by omega)
        have hb : b = false ∧ s4 = s := by
          clear hKW
          split at hW
          · rcases hx : asString x with _ | p
            · simp only [hx, Option.isSome_none, pure, StateT.pure, Except.pure, Except.ok.injEq,
                Prod.mk.injEq] at hW
              exact ⟨hW.1.symm, hW.2.symm⟩
            · have := lok_qty hok
              rw [asString_qty hx] at this
              cases this
          · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hW
            exact ⟨hW.1.symm, hW.2.symm⟩
          · simp only [get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, bind,
              StateT.bind, Except.bind, pure, Except.pure, StateT.pure] at hW
            split at hW
            · cases hW
            rename_i v0s hE
            split at hW
            · cases hW
            rename_i vs hR
            simp only [Except.ok.injEq, Prod.mk.injEq] at hW
            obtain ⟨-, ht⟩ := leaf_vt hs hc ha hok hE hR
            refine ⟨?_, hW.2.symm⟩
            rw [← hW.1]
            rcases ht with ⟨k, k', -, hv⟩ | ⟨q, a, q', b', -, hv⟩ | ⟨q, a, k', -, hv, -⟩ <;>
              simp [hv]
          · rename_i h1 h2 h3
            exfalso
            cases sty with
            | array e l => cases e <;> first | exact h1 _ _ rfl | exact h2 _ _ rfl | skip
            | composite => exact h3 _ _ rfl
            | _ => simp [lelide] at hel
        obtain ⟨rfl, rfl⟩ := hb
        simp only [Bool.false_eq_true, ↓reduceIte] at hKW
        obtain ⟨x1, s3, hL, hK⟩ := sbind_ok' hKW
        obtain ⟨e1, L1⟩ := ihL N sty soff slv spath _ false false _ s3 x1 ls rest' ha hagS hlvS hl hL
        rw [e1] at hK
        simp only [hlen, ↓reduceIte] at hK
        have ha3 := ha.keep (L1.keeps hs hc ha)
        obtain ⟨e2, ls3, e3, L2, U2⟩ := ihI N _ off lv path _ _ false (j + 1) _ _ _ _ _ s3 s' r ls2
          rest2 ha3 hag hlv hcnt
          (by first | exact .inl ⟨rfl, .inl ⟨_, rfl⟩⟩ | exact .inl ⟨rfl, .inr rfl⟩ |
            exact .inr ⟨rfl, rfl, _, _, rfl⟩) hI' hK
        refine ⟨e2, ?_⟩
        rw [e3]
        first
          | exact finish_o' ht L1 L2 U2 (fun ⟨_, _, he⟩ => by
              cases he; exact lspan_step hls ((lpaths n).2.1 _ _ _ _ _ _ _ _ hl) (ne_elide hagS hl (by omega)))
          | exact finish_u' rfl rfl rfl rfl L1 L2
      · cases hsur
    · -- an expression for a scalar (§6.7.9p11)
      simp only [hd', hel, Bool.false_eq_true, ↓reduceIte] at hsur
      split at hsur
      · rename_i ls hl
        have hb : b = true ∧ s4 = s := by
          clear hKW
          have hag := lobj_expr_agg hl
          split at hW
          · rename_i e0 l0
            obtain ⟨k0, len0, he0, hxs⟩ := hag.1 _ _ rfl
            rw [asString_eq] at hW
            simp only [hxs, pure, StateT.pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at hW
            exact ⟨hW.1.symm, hW.2.symm⟩
          · rename_i e0 l0 hne
            obtain ⟨k0, len0, he0, -⟩ := hag.1 _ _ rfl
            cases he0
            first | exact (hne _ _ rfl).elim | exact (hne _ _ rfl rfl).elim | simp_all
          · exact absurd rfl (hag.2 _ _)
          · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hW
            exact ⟨hW.1.symm, hW.2.symm⟩
        obtain ⟨rfl, rfl⟩ := hb
        simp only [↓reduceIte] at hKW
        obtain ⟨x1, s3, hO, hK⟩ := sbind_ok' hKW
        obtain ⟨⟨ls2, rest2⟩, hI', he⟩ := Option.map_eq_some_iff.1 hsur
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have L1 := ihO N sty soff slv spath _ _ s3 x1 ls ha hagS hlvS hl hO
        have ha3 := ha.keep (L1.keeps hs hc ha)
        obtain ⟨e2, ls3, e3, L2, U2⟩ := ihI N _ off lv path _ _ false (j + 1) _ _ _ _ _ s3 s' r ls2
          rest2 ha3 hag hlv hcnt
          (by first | exact .inl ⟨rfl, .inl ⟨_, rfl⟩⟩ | exact .inl ⟨rfl, .inr rfl⟩ |
            exact .inr ⟨rfl, rfl, _, _, rfl⟩) hI' hK
        refine ⟨e2, ?_⟩
        rw [e3]
        first
          | exact finish_o' ht L1 L2 U2 (fun ⟨_, _, he⟩ => by
              cases he; exact lspan_step hls ((lpaths n).1 _ _ _ _ _ hl) (ne_obj hagS hl))
          | exact finish_u' rfl rfl rfl rfl L1 L2
      · cases hsur

theorem initListC_succ {lv0 : Expr} {n : Nat} (ihI : InitItemsC dm σ ctx env lv0 n) :
    InitListC dm σ ctx env lv0 (n + 1) := by
  intro N t off lv path items braced first s s' r sls rest ha hag hlv hsur h
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := by
    cases N with
    | zero => simp [laggOk] at hag
    | succ N => exact ⟨N, rfl⟩
  simp only [llist] at hsur
  rcases hcnt : lcount σ.tags t with _ | c
  · rw [hcnt] at hsur; cases hsur
  rw [hcnt] at hsur
  dsimp only at hsur
  rw [initList.eq_def] at h
  dsimp only at h
  obtain ⟨c', s1, hFC, h⟩ := bind_ok' h
  have hrun : ∀ ci ∈ s.tenv, ∀ m ∈ ci.decl.members, isRunMember m.name = false := by
    rw [ha.tenv]; exact ha.noRun
  have hlay : ∀ tag ci, s.tenv.find? .struct tag = some ci →
      ci.offsets.length = ci.decl.members.length := fun tag ci hci => by
    rw [ha.tenv] at hci; exact (ha.lay tag ci hci).1
  obtain ⟨hs1, hcc⟩ := fieldCount_ok hrun hlay hFC
  subst s1
  have hinc : isIncompleteArray t = false := by
    cases t with
    | array e len =>
      simp only [laggOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hag
      simp only [isIncompleteArray]
      split
      · rename_i h'; cases h'; exact absurd rfl hag.1.1
      · rfl
    | _ => rfl
  rw [hinc] at h
  have hcc' : (∃ tag, t = .composite .union tag) ∨ c' = c := by
    rcases hcc with h' | h'
    · exact .inl h'
    · rw [ha.tenv, hcnt] at h'; cases h'; exact .inr rfl
  obtain ⟨e1, ls, e2, L, -⟩ := ihI N t off lv path items braced first 0 0 c' c false [] s s' r sls
    rest ha hag hlv hcnt (.inl ⟨rfl, hcc'⟩) hsur h
  rw [List.nil_append] at e2
  exact ⟨e1, e2 ▸ L⟩

/-- A string literal that initializes an array, not in braces, is read
as in braces (§6.7.9p14, `unbraceAt`). -/
theorem initObject_unbraceAt {e : CType} {len n off : Nat} {lv : Expr} {i0 : Ast.Init}
    {items : List Ast.InitItem} {b : Bool} {s : Elab.St} {r : (List Leaf × Nat) × Elab.St}
    (hi : unbraceAt (.array e len) i0 = .list items b)
    (h : initObject n (.array e len) off lv i0 s = .ok r) :
    initObject n (.array e len) off lv (.list items b) s = .ok r := by
  cases i0 with
  | list items' b' => simp only [unbraceAt] at hi; rw [← hi]; exact h
  | expr x =>
    simp only [unbraceAt] at hi
    split at hi
    · rename_i hxs
      simp only [Ast.Init.list.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      obtain ⟨⟨k', vs⟩, hx⟩ := Option.isSome_iff_exists.1 hxs
      cases n with
      | zero => rw [initObject.eq_def] at h; exact absurd h err_ok
      | succ n =>
        cases e with
        | int k =>
          rw [initObject.eq_def] at h ⊢
          dsimp only at h ⊢
          rw [asString_eq, hx] at h ⊢
          dsimp only at h ⊢
          have h := get_bind_ok h
          simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
            pure, Except.pure]
          split at h
          · exact absurd h err_bind_ok
          · rename_i hf
            simp only [Bool.not_eq_true'] at hf
            simp only [hf, ↓reduceIte]
            exact h
        | _ => rw [initObject.eq_def] at h; exact absurd h err_ok
    · cases hi

/-- The initializer of an array, a structure or a union, read as the
list `unbraceAt` gives (§6.7.9p14, p16). -/
theorem initObject_ub {t : CType} {n off : Nat} {lv : Expr} {i0 : Ast.Init}
    {items : List Ast.InitItem} {b : Bool} {s : Elab.St} {r : (List Leaf × Nat) × Elab.St}
    (ht : (∃ e len, t = .array e len) ∨ (∃ k tag, t = .composite k tag))
    (hi : unbraceAt t i0 = .list items b)
    (h : initObject n t off lv i0 s = .ok r) :
    initObject n t off lv (.list items b) s = .ok r := by
  rcases ht with ⟨e, len, rfl⟩ | ⟨k, tag, rfl⟩
  · exact initObject_unbraceAt hi h
  · simp only [unbraceAt] at hi; rw [← hi]; exact h

/-- The elaborator reads an initializer list as the surface semantics
does (§6.7.9p17–p20): by induction on the depth. -/
theorem flat_claims (hs : PSane dm) (hc : ctx.dm = dm) (lv0 : Expr) :
    ∀ n, InitObjC dm σ ctx env lv0 n ∧ InitListC dm σ ctx env lv0 n ∧ InitItemsC dm σ ctx env lv0 n
  | 0 => ⟨by unfold InitObjC; intros; rename_i h; rw [initObject.eq_def] at h; exact absurd h err_ok,
    by unfold InitListC; intros; rename_i h; rw [initList.eq_def] at h; exact absurd h err_ok,
    by unfold InitItemsC; intros; rename_i h; rw [initItems.eq_def] at h; exact absurd h err_ok⟩
  | n + 1 =>
    have ih := flat_claims hs hc lv0 n
    ⟨initObjC_succ hs hc ih.1 ih.2.1, initListC_succ ih.2.2, initItemsC_succ hs hc ih.1 ih.2.1 ih.2.2⟩

/-! ## Implicit initialization -/

/-- A loop of the elaborator over a list, by a relation `R` between the
elements done, the value and the state, that each step keeps. -/
theorem forIn_rel {α β : Type} (R : List α → β → Elab.St → Prop) {f : α → β → E (ForInStep β)} :
    ∀ (l done : List α) (b : β) (s s' : Elab.St) (r : β),
    (∀ a ∈ l, ∀ pre b1 s1 y s2, R pre b1 s1 → f a b1 s1 = .ok (y, s2) →
      ∃ b2, y = .yield b2 ∧ R (pre ++ [a]) b2 s2) →
    R done b s → forIn l b f s = .ok (r, s') → R (done ++ l) r s'
  | [], done, b, s, s', r, _, hR, h => by
    simp only [List.forIn_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa using hR
  | a :: l, done, b, s, s', r, hf, hR, h => by
    simp only [List.forIn_cons, bind, StateT.bind, Except.bind] at h
    cases h1 : f a b s with
    | error e => rw [h1] at h; cases h
    | ok x =>
      obtain ⟨y, s2⟩ := x
      rw [h1] at h
      obtain ⟨b2, rfl, hR2⟩ := hf a (List.mem_cons_self ..) done b s y s2 hR h1
      have := forIn_rel R l (done ++ [a]) b2 s2 s' r
        (fun a' ha' => hf a' (List.mem_cons_of_mem _ ha')) hR2 h
      simpa using this

theorem lookup_upd {α β : Type} [BEq α] [LawfulBEq α] (a k : α) (j : β) (L : List (α × β)) :
    ((a, j) :: L.filter (·.1 != a)).lookup k = if (k == a) = true then some j else L.lookup k := by
  cases e : (k == a)
  · simp only [List.lookup, e, Bool.false_eq_true, ↓reduceIte]
    induction L with
    | nil => rfl
    | cons x L ih =>
      obtain ⟨x1, x2⟩ := x
      cases hx : (x1 != a)
      · have : x1 = a := by simpa using hx
        subst this
        simp [List.filter, List.lookup, e, ih]
      · simp only [List.filter, hx, List.lookup]
        split <;> simp_all
  · simp [List.lookup, e]

/-- `resolveUnions` on leaves that initialize each union through one
member (§6.7.9p17): the values are the leaves that are no marks, and
each union is initialized through the member of its marks. -/
theorem resolveUnions_ok {leaves : List Leaf} {s s' : Elab.St} {r : List Leaf × Picks}
    (hcons : ∀ l ∈ leaves, ∀ l' ∈ leaves, ∀ j j', l.pick = some j → l'.pick = some j' →
      l.off = l'.off → l.ty = l'.ty → j = j')
    (h : resolveUnions leaves s = .ok (r, s')) :
    r.1 = leaves.filter (·.pick.isNone) ∧ s' = s ∧
      ∀ o u j, r.2.lookup (o, u) = some j ↔
        ∃ l ∈ leaves, l.pick = some j ∧ l.off = o ∧ l.ty = u := by
  unfold resolveUnions at h
  simp only [bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  rename_i v hv
  simp only [pure] at h
  obtain ⟨rfl, rfl⟩ := h
  have := forIn_rel (fun pre (b : Array Leaf × Picks) s1 => s1 = s ∧
      b.1.toList = pre.filter (·.pick.isNone) ∧ (∀ x ∈ pre, x ∈ leaves) ∧
      ∀ o u j, b.2.lookup (o, u) = some j ↔ ∃ l ∈ pre, l.pick = some j ∧ l.off = o ∧ l.ty = u)
      leaves [] _ s v.2 v.1
    (fun l hl pre b1 s1 y s2 hR hf => by
      obtain ⟨rfl, h1, hsub, h2⟩ := hR
      have hsub' : ∀ x ∈ pre ++ [l], x ∈ leaves := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hsub x hx
        · rw [List.mem_singleton.1 hx]; exact hl
      rcases hpl : l.pick with _ | j
      · rw [hpl] at hf
        dsimp only at hf
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        refine ⟨_, rfl, rfl, by simp [h1, hpl], hsub', fun o u j' => ?_⟩
        rw [h2]
        constructor
        · rintro ⟨l', hl', e⟩; exact ⟨l', List.mem_append_left _ hl', e⟩
        · rintro ⟨l', hl', e1, e2⟩
          rcases List.mem_append.1 hl' with hl' | hl'
          · exact ⟨l', hl', e1, e2⟩
          · rw [List.mem_singleton.1 hl', hpl] at e1; cases e1
      · rw [hpl] at hf
        dsimp only at hf
        have hnew : ∀ o u j', (((l.off, l.ty), j) :: b1.2.filter (·.1 != (l.off, l.ty))).lookup
            (o, u) = some j' ↔ ∃ l' ∈ pre ++ [l], l'.pick = some j' ∧ l'.off = o ∧ l'.ty = u := by
          intro o u j'
          rw [lookup_upd]
          by_cases e : (o, u) = (l.off, l.ty)
          · simp only [e, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            constructor
            · rintro rfl; exact ⟨l, by simp, hpl, rfl, rfl⟩
            · rintro ⟨l', hl', e1, e2, e3⟩
              exact hcons l hl l' (hsub' l' hl') j j' hpl e1 e2.symm e3.symm
          · have e' : ((o, u) == (l.off, l.ty)) = false := by simpa using e
            simp only [e', Bool.false_eq_true, ↓reduceIte]
            rw [h2]
            constructor
            · rintro ⟨l', hl', ee⟩; exact ⟨l', List.mem_append_left _ hl', ee⟩
            · rintro ⟨l', hl', e1, e2, e3⟩
              rcases List.mem_append.1 hl' with hl' | hl'
              · exact ⟨l', hl', e1, e2, e3⟩
              · rw [List.mem_singleton.1 hl'] at e2 e3
                exact absurd (by rw [e2, e3]) e
        rcases hj' : List.lookup (l.off, l.ty) b1.2 with _ | j'
        · rw [hj'] at hf
          dsimp only at hf
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl⟩ := hf
          exact ⟨_, rfl, rfl, by simp [h1, hpl], hsub', hnew⟩
        · rw [hj'] at hf
          dsimp only at hf
          obtain ⟨l0, hl0, e1, e2, e3⟩ := (h2 _ _ _).1 hj'
          have : j' = j := hcons l0 (hsub l0 hl0) l hl j' j e1 hpl e2 e3
          subst this
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure, StateT.pure,
            Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl⟩ := hf
          exact ⟨_, rfl, rfl, by simp [h1, hpl], hsub', hnew⟩)
    ⟨rfl, rfl, by simp, by simp⟩ hv
  obtain ⟨rfl, e1, -, e2⟩ := this
  exact ⟨e1, rfl, by simpa using e2⟩

/-- Subobject `j` of an aggregate or union, as the elaborator finds it for
the scalars it zeroes, is the one the surface semantics steps to. -/
theorem subObj_ok (hs : PSane dm) (hc : ctx.dm = dm) {lv0 lv : Expr} {path : List LStep}
    {N : Nat} {t : CType} {off j : Nat} {s s2 : Elab.St} {q : Nat × CType × Expr}
    (ha : PAgrees dm σ s ctx env)
    (hag : laggOk dm σ.tags (N + 1) t = true) (hlv : LvAt dm σ ctx env lv0 lv path)
    (hj : ∀ e len, t = .array e len → j < len) (hF : subObject t off lv j s = .ok (q, s2)) :
    s2 = s ∧ ∃ spath, lsub dm σ.tags t off path j = some (q.1, q.2.1, spath) ∧
      LvAt dm σ ctx env lv0 q.2.2 spath ∧ laggOk dm σ.tags N q.2.1 = true := by
  obtain ⟨rfl, hq⟩ := subObject_ok hF
  refine ⟨rfl, ?_⟩
  rcases hq with ⟨elem, len, rfl, rfl⟩ | ⟨k, tag, ci, m, o, rfl, hci, h1, h2, rfl⟩
  · simp only [laggOk, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hag
    have hj := hj _ _ rfl
    rw [ha.dm, ha.tenv]
    refine ⟨_, rfl, ?_, hag.2⟩
    exact LvAt.elem hs hc ha.ctenv ha.pos hlv (laggOk_obj hag.2) (by omega)
  · rw [ha.tenv] at hci
    obtain ⟨-, hmem⟩ := laggOk_mem hag hci
    refine ⟨path ++ [.mem o], by simp [lsub, hci, h1, h2], ?_, hmem m (List.mem_of_getElem? h1)⟩
    apply LvAt.mem hc ha.ctenv hlv
    cases k with
    | struct =>
      obtain ⟨-, hnd, -⟩ := ha.lay tag ci hci
      exact memberOffset_lay hci hnd (mem_zip_get h1 h2)
    | union =>
      obtain ⟨-, hnd⟩ := laggOk_union hag hci
      simp only [memberOffset?, hci]
      exact memberOffset_go _ _ m o hnd (mem_zip_get h1 h2) rfl

/-- The scalars the elaborator zeroes, and those of the surface semantics
(§6.7.9p10, p21): at the same offsets, of the same types, with core
lvalues that designate them. -/
inductive SLeaves (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (lv0 : Expr) :
    List (Nat × CType × Expr) → List (Nat × CType × List LStep) → Prop
  | nil : SLeaves dm σ ctx env lv0 [] []
  | cons {z : Nat × CType × Expr} {w : Nat × CType × List LStep} {zs ws} :
      z.1 = w.1 → z.2.1 = w.2.1 → LvAt dm σ ctx env lv0 z.2.2 w.2.2 → scalarTy w.2.1 = true →
      SLeaves dm σ ctx env lv0 zs ws → SLeaves dm σ ctx env lv0 (z :: zs) (w :: ws)

theorem SLeaves.append {lv0 : Expr} {zs ws zs' ws'} (h1 : SLeaves dm σ ctx env lv0 zs ws)
    (h2 : SLeaves dm σ ctx env lv0 zs' ws') : SLeaves dm σ ctx env lv0 (zs ++ zs') (ws ++ ws') := by
  induction h1 with
  | nil => exact h2
  | cons e1 e2 e3 e4 _ ih => exact .cons e1 e2 e3 e4 ih

theorem sl_forIn (hs : PSane dm) (hc : ctx.dm = dm) {lv0 : Expr} {picks : Picks}
    {pk : Nat → CType → Nat} {n N : Nat}
    {t : CType} {off c : Nat} {lv : Expr} {path : List LStep} {s s' : Elab.St}
    {zs : List (Nat × CType × Expr)} (ha : PAgrees dm σ s ctx env)
    (hag : laggOk dm σ.tags (N + 1) t = true) (hlv : LvAt dm σ ctx env lv0 lv path)
    (hcnt : ∀ e len, t = .array e len → c = len)
    (ih : ∀ (t' : CType) (off' : Nat) (lv' : Expr) (path' : List LStep)
      (zs' : List (Nat × CType × Expr)) (s1' : Elab.St),
      laggOk dm σ.tags N t' = true → LvAt dm σ ctx env lv0 lv' path' →
      scalarLeaves picks n t' off' lv' s = .ok (zs', s1') →
      s1' = s ∧ SLeaves dm σ ctx env lv0 zs' (lscalars dm σ.tags pk n t' off' path'))
    (h : forIn (List.range c) [] (fun i (acc : List (Nat × CType × Expr)) => (do
      let x ← subObject t off lv i
      let y ← scalarLeaves picks n x.2.1 x.1 x.2.2
      pure (ForInStep.yield (acc ++ y)) : E (ForInStep (List (Nat × CType × Expr))))) s =
        .ok (zs, s')) :
    s' = s ∧ SLeaves dm σ ctx env lv0 zs ((List.range c).flatMap fun i =>
      match lsub dm σ.tags t off path i with
      | some (o, t', p') => lscalars dm σ.tags pk n t' o p'
      | none => []) := by
  have := forIn_rel (fun pre (acc : List (Nat × CType × Expr)) s1 => s1 = s ∧
      SLeaves dm σ ctx env lv0 acc (pre.flatMap fun i =>
        match lsub dm σ.tags t off path i with
        | some (o, t', p') => lscalars dm σ.tags pk n t' o p'
        | none => [])) (List.range c) [] [] s s' zs
    (fun i hi pre acc s1 y s2 hR hf => by
      obtain ⟨hs1, hR⟩ := hR
      subst s1
      obtain ⟨q, s3, hF, hf⟩ := bind_ok' hf
      obtain ⟨hs3, spath, hls, hlvS, hagS⟩ :=
        subObj_ok hs hc ha hag hlv
          (fun e len he => by rw [← hcnt e len he]; exact List.mem_range.1 hi) hF
      subst s3
      obtain ⟨ys, s4, hY, hf⟩ := bind_ok' hf
      obtain ⟨hs4, hS⟩ := ih _ _ _ _ _ _ hagS hlvS hY
      subst s4
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      refine ⟨_, rfl, rfl, ?_⟩
      rw [List.flatMap_append]
      refine hR.append ?_
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hls]
      exact hS)
    ⟨rfl, .nil⟩ h
  obtain ⟨e1, e2⟩ := this
  exact ⟨e1, e2⟩

theorem scalarLeaves_ok (hs : PSane dm) (hc : ctx.dm = dm) {lv0 : Expr} {picks : Picks}
    {pk : Nat → CType → Nat} (hp : ∀ a, (picks.lookup a).getD 0 = pk a.1 a.2) : ∀ (n N : Nat) (t : CType) (off : Nat) (lv : Expr)
    (path : List LStep) (s s' : Elab.St) (zs : List (Nat × CType × Expr)),
    PAgrees dm σ s ctx env → laggOk dm σ.tags N t = true → LvAt dm σ ctx env lv0 lv path →
    scalarLeaves picks n t off lv s = .ok (zs, s') →
    s' = s ∧ SLeaves dm σ ctx env lv0 zs (lscalars dm σ.tags pk n t off path)
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by rw [scalarLeaves] at h; exact absurd h err_ok
  | n + 1, N, t, off, lv, path, s, s', zs, ha, hag, hlv, h => by
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := by
      cases N with
      | zero => simp [laggOk] at hag
      | succ N => exact ⟨N, rfl⟩
    rw [scalarLeaves.eq_def] at h
    dsimp only at h
    split at h
    · rename_i tag
      rw [hp] at h
      obtain ⟨q, s2, hF, h⟩ := bind_ok' h
      obtain ⟨hs2, spath, hls, hlvS, hagS⟩ :=
        subObj_ok hs hc ha hag hlv (fun _ _ he => by cases he) hF
      subst s2
      obtain ⟨e1, e2⟩ := scalarLeaves_ok hs hc hp n N _ _ _ spath s s' zs ha hagS hlvS h
      refine ⟨e1, ?_⟩
      simp only [lscalars, hls]
      exact e2
    · rename_i elem len
      obtain ⟨c, s1, hC, h⟩ := bind_ok' h
      simp only [subCount, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hC
      obtain ⟨rfl, rfl⟩ := hC
      obtain ⟨zs', s2, hL, h⟩ := bind_ok' h
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := sl_forIn hs hc ha hag hlv (c := len) (fun _ _ he => by cases he; rfl)
        (fun t' off' lv' path' zs'' s1' h1 h2 h3 => scalarLeaves_ok hs hc hp n N t' off' lv' path'
          s s1' zs'' ha h1 h2 h3) hL
      rw [lscalars]
      exact this
    · rename_i k tag hk
      obtain ⟨ci, hci⟩ : ∃ ci, σ.tags.find? k tag = some ci := by
        simp only [laggOk] at hag
        split at hag
        · exact ⟨_, by assumption⟩
        · cases hag
      have hkb : (k == .union) = false := by cases k <;> simp_all
      obtain ⟨c, s1, hC, h⟩ := bind_ok' h
      simp only [subCount, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
        Except.bind, pure, Except.pure] at hC
      rw [ha.tenv, hci] at hC
      simp only [hkb, Bool.false_eq_true, ↓reduceIte, StateT.pure
        ] at hC
      obtain ⟨rfl, rfl⟩ := hC
      obtain ⟨zs', s2, hL, h⟩ := bind_ok' h
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := sl_forIn hs hc ha hag hlv (c := ci.decl.members.length)
        (fun _ _ he => by cases he)
        (fun t' off' lv' path' zs'' s1' h1 h2 h3 => scalarLeaves_ok hs hc hp n N t' off' lv' path'
          s s1' zs'' ha h1 h2 h3) hL
      cases k with
      | union => exact absurd rfl hk
      | struct =>
        rw [lscalars] <;> first | (simp only [hci]; exact this) | simp
    · rename_i h1 h2 h3
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hsc : scalarTy t = true := by
        cases t with
        | int => rfl
        | pointer => rfl
        | array => exact absurd rfl (h2 _ _)
        | composite => exact absurd rfl (h3 _ _)
        | _ => simp [laggOk] at hag
      have : lscalars dm σ.tags pk (n + 1) t off path = [(off, t, path)] := by
        cases t with
        | array => exact absurd rfl (h2 _ _)
        | composite => exact absurd rfl (h3 _ _)
        | _ => rfl
      rw [this]
      exact ⟨rfl, .cons rfl rfl hlv hsc .nil⟩

theorem SLeaves.filter {lv0 : Expr} (p : Nat → CType → Bool) {zs ws}
    (h : SLeaves dm σ ctx env lv0 zs ws) :
    SLeaves dm σ ctx env lv0 (zs.filter fun z => p z.1 z.2.1) (ws.filter fun w => p w.1 w.2.1) := by
  induction h with
  | nil => exact .nil
  | cons e1 e2 e3 e4 _ ih =>
    rename_i z w _ _
    simp only [List.filter_cons, e1, e2]
    split
    · exact .cons e1 e2 e3 e4 ih
    · exact ih

theorem SLeaves.map_eq {lv0 : Expr} {zs ws} (h : SLeaves dm σ ctx env lv0 zs ws) :
    zs.map (fun z => (z.1, z.2.1)) = ws.map fun w => (w.1, w.2.1) := by
  induction h with
  | nil => rfl
  | cons e1 e2 _ _ _ ih => simp [e1, e2, ih]

theorem SLeaves.scalar {lv0 : Expr} {zs ws} (h : SLeaves dm σ ctx env lv0 zs ws) :
    ∀ z ∈ zs, scalarTy z.2.1 = true := by
  induction h with
  | nil => simp
  | cons e1 e2 _ e4 _ ih =>
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · rw [e2]; exact e4
    · exact ih z hz

/-- The stores of an automatic object that a list initializes
(§6.7.9p10, p17, p19, p21): zero for each scalar no leaf initializes,
then the leaves in order. -/
theorem autoStores_gen (hs : PSane dm) (hc : ctx.dm = dm) {lv0 : Expr} {N : Nat} {t : CType}
    {c' : Bool} {used : Nat} {leaves : List Leaf} {sls : List LLeaf} {s s' : Elab.St}
    {r : List Expr × CType} {pk : Nat → CType → Nat} (ha : PAgrees dm σ s ctx env)
    (hag : laggOk dm σ.tags N t = true)
    (hagg : (∃ e len, t = .array e len) ∨ (∃ k tag, t = .composite k tag))
    (hmk : ∀ l ∈ leaves, l.bits = none)
    (hcons : ∀ l ∈ leaves, ∀ l' ∈ leaves, ∀ j j', l.pick = some j → l'.pick = some j' →
      l.off = l'.off → l.ty = l'.ty → j = j')
    (hpk : ∀ o u j, (∃ l ∈ leaves, l.pick = some j ∧ l.off = o ∧ l.ty = u) → pk o u = j)
    (hpk0 : ∀ o u, (∀ l ∈ leaves, ∀ j, l.pick = some j → l.off = o → l.ty = u → False) →
      pk o u = 0)
    (hvals : (leaves.filter fun l => l.pick.isNone).map (fun l => (l.off, l.ty)) =
      (sls.filter fun l => l.pk.isNone).map fun l => (l.off, l.ty))
    (hsc : ∀ l ∈ sls, l.pk = none → scalarTy l.ty = true)
    (h : autoStores { ty := t, const := c' } lv0 leaves used s = .ok (r, s')) :
    s' = s ∧ r.2 = t ∧ ∃ zs, SLeaves dm σ ctx env lv0 zs ((lscalars dm σ.tags pk lfuel t 0 []).filter
      fun z => !lcovers dm σ.tags sls z.1 z.2.1) ∧
      r.1 = zs.map (fun z => Expr.assign z.2.1 z.2.2 (zeroE z.2.1)) ++
        (leaves.filter fun l => l.pick.isNone).map (fun l => .assign l.ty l.lv l.val) := by
  simp only [autoStores] at h
  obtain ⟨⟨⟨leaves', picks⟩, s1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨e1, rfl, hlk⟩ := resolveUnions_ok hcons h1
  have hp : ∀ a, (picks.lookup a).getD 0 = pk a.1 a.2 := by
    rintro ⟨o, u⟩
    rcases hl : picks.lookup (o, u) with _ | j
    · refine (hpk0 o u fun l hl' j hj ho hu => ?_).symm
      have := (hlk o u j).2 ⟨l, hl', hj, ho, hu⟩
      simp only at this
      rw [hl] at this; cases this
    · exact (hpk o u j ((hlk o u j).1 (by simpa using hl))).symm
  simp only at e1
  subst e1
  have hLsc : ∀ l ∈ leaves.filter fun l => l.pick.isNone, scalarTy l.ty = true := by
    intro l hl
    have : (l.off, l.ty) ∈ (sls.filter fun l => l.pk.isNone).map fun l => (l.off, l.ty) :=
      hvals ▸ List.mem_map_of_mem hl
    obtain ⟨l', hl', he⟩ := List.mem_map.1 this
    simp only [Prod.mk.injEq] at he
    obtain ⟨hl', hn⟩ := List.mem_filter.1 hl'
    rw [← he.2]; exact hsc l' hl' (by simpa using hn)
  have hLb : ∀ l ∈ leaves.filter fun l => l.pick.isNone, l.bits = none := fun l hl => hmk l (List.mem_filter.1 hl).1
  have hct : completeArray t used = t := by
    cases t with
    | array e len =>
      cases N with
      | zero => cases hag
      | succ N =>
        simp only [laggOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hag
        simp only [completeArray]
        split
        · rename_i h'; cases h'; exact absurd rfl hag.1.1
        · rfl
    | _ => rfl
  have hw : (leaves.filter fun l => l.pick.isNone).any (fun l => l.off == 0 && l.ty == t) =
      false := by
    rw [List.any_eq_false]
    intro l hl'
    have := hLsc l hl'
    rcases hagg with ⟨e, len, rfl⟩ | ⟨k, tag, rfl⟩ <;> revert this <;> cases l.ty <;>
      simp [scalarTy]
  rcases hagg with ⟨e, len, rfl⟩ | ⟨k, tag, rfl⟩ <;>
    simp only [hct, hw, Bool.not_false, Bool.and_true, ↓reduceIte] at h
  all_goals
    have hrun : ∀ ci ∈ s1.tenv, ∀ m ∈ ci.decl.members, isRunMember m.name = false := by
      rw [ha.tenv]; exact ha.noRun
    rw [bind_of (bitZero_noRun hrun _ lv0)] at h
    rw [bind_of (forIn_eq (leaves.filter fun l => l.pick.isNone) []
      (g := fun l cov => (l.off, szOf dm σ.tags l.ty) :: cov) ?hc)] at h
    case hc =>
      intro l hl cov
      simp only [hLb l hl, Option.isNone_none, ↓reduceIte, bind, StateT.bind, Except.bind]
      rw [sizeOf_scalar (hLsc l hl), ha.dm, ha.tenv]
      simp [szOf, pure, StateT.pure, Except.pure]
      cases sizeAlign dm σ.tags l.ty <;> rfl
    obtain ⟨zs, s2, hZ, h⟩ := bind_ok' h
    obtain ⟨hs2, hSL⟩ := scalarLeaves_ok hs hc hp fuel N _ 0 lv0 [] s1 s2 zs ha hag LvAt.nil hZ
    subst s2
    generalize hcov : List.foldl (fun b a => (a.off, szOf dm σ.tags a.ty) :: b) []
      (leaves.filter fun l => l.pick.isNone) = cov at h
    rw [bind_of (forIn_eq _ [] (g := fun x out =>
      if (!cov.any fun c => decide (c.1 < x.1 + szOf dm σ.tags x.2.1) && decide (x.1 < c.1 + c.2)) = true
      then out ++ [.assign x.2.1 x.2.2 (zeroE x.2.1)] else out) ?hz)] at h
    case hz =>
      intro x hx out
      have hxsc := hSL.scalar x hx
      rw [bind_of (sizeOf_scalar hxsc s1)]
      have hz : zeroOf x.2.1 s1 = .ok (zeroE x.2.1, s1) := by
        clear h hZ hSL hx hcov
        obtain ⟨o, u, e⟩ := x
        dsimp only at hxsc ⊢
        cases u <;> simp only [scalarTy, Bool.false_eq_true] at hxsc <;> rfl
      have hsz : (sizeAlign s1.dm s1.tenv x.2.1).elim 0 (·.1) = szOf dm σ.tags x.2.1 := by
        rw [ha.dm, ha.tenv]; simp only [szOf]; cases sizeAlign dm σ.tags x.2.1 <;> rfl
      rw [hsz]
      split
      · rw [bind_of hz, bind_of (bind_of (assignEV_plain
          (l := { e := x.2.2, t := x.2.1, lv := true }) rfl rfl s1))]
        rfl
      · rfl
    rw [bind_of (forIn_eq _ _ (g := fun l out => out ++ [.assign l.ty l.lv l.val]) ?hl)] at h
    case hl =>
      intro l hl out
      simp only [bind, StateT.bind, Except.bind, hLb l hl]
      rw [assignEV_plain (l := { e := l.lv, t := l.ty, lv := true, bits := none }) rfl rfl]
      rfl
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, rfl, zs.filter fun x => !cov.any fun c =>
      decide (c.1 < x.1 + szOf dm σ.tags x.2.1) && decide (x.1 < c.1 + c.2), ?_, ?_⟩
    · have hcv : ∀ (o : Nat) (u : CType), (cov.any fun c =>
          decide (c.1 < o + szOf dm σ.tags u) && decide (o < c.1 + c.2)) =
          lcovers dm σ.tags sls o u := by
        intro o u
        rw [← hcov, foldl_cons_rev, List.append_nil, List.any_reverse, List.any_map]
        have := congrArg (List.map fun p : Nat × CType => (p.1, szOf dm σ.tags p.2)) hvals
        simp only [List.map_map, Function.comp_def] at this
        unfold lcovers
        rw [← List.any_map (f := fun l : Leaf => (l.off, szOf dm σ.tags l.ty))
          (p := fun c => decide (c.1 < o + szOf dm σ.tags u) && decide (o < c.1 + c.2)), this,
          List.any_map, List.any_filter]
        simp only [Function.comp_def, Bool.and_assoc]
      have e : (fun z : Nat × CType × List LStep => !lcovers dm σ.tags sls z.1 z.2.1) =
          fun w => !cov.any fun c =>
            decide (c.1 < w.1 + szOf dm σ.tags w.2.1) && decide (w.1 < c.1 + c.2) := by
        funext w; rw [hcv]
      rw [e, show lfuel = fuel from rfl]
      exact hSL.filter fun o u => !cov.any fun c =>
        decide (c.1 < o + szOf dm σ.tags u) && decide (o < c.1 + c.2)
    · rw [foldl_append_map (fun l : Leaf => Expr.assign l.ty l.lv l.val), foldl_filter_map]
      simp

theorem findSome_const {α β : Type} {f : α → Option β} {j : β} :
    ∀ {L : List α}, (∀ x ∈ L, f x = none ∨ f x = some j) → (∃ x ∈ L, f x = some j) →
      L.findSome? f = some j
  | [], _, ⟨_, hx, _⟩ => by simp at hx
  | x :: L, h1, ⟨y, hy, e⟩ => by
    rw [List.findSome?_cons]
    rcases h1 x (List.mem_cons_self ..) with h | h
    · rw [h]
      dsimp only
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [h] at e; cases e
      · exact findSome_const (fun z hz => h1 z (List.mem_cons_of_mem _ hz)) ⟨y, hy, e⟩
    · rw [h]

theorem mem_picks {ls : List Leaf} {o : Nat} {u : CType} {j : Nat} :
    (o, u, j) ∈ ls.filterMap (fun l => l.pick.map fun j => (l.off, l.ty, j)) ↔
      ∃ l ∈ ls, l.pick = some j ∧ l.off = o ∧ l.ty = u := by
  simp only [List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨l, hl, j', hj, rfl, rfl, rfl⟩; exact ⟨l, hl, hj, rfl, rfl⟩
  · rintro ⟨l, hl, hj, rfl, rfl⟩; exact ⟨l, hl, j, hj, rfl, rfl, rfl⟩

theorem mem_pks {ls : List LLeaf} {o : Nat} {u : CType} {j : Nat} :
    (o, u, j) ∈ ls.filterMap (fun l => l.pk.map fun j => (l.off, l.ty, j)) ↔
      ∃ l ∈ ls, l.pk = some j ∧ l.off = o ∧ l.ty = u := by
  simp only [List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨l, hl, j', hj, rfl, rfl, rfl⟩; exact ⟨l, hl, hj, rfl, rfl⟩
  · rintro ⟨l, hl, hj, rfl, rfl⟩; exact ⟨l, hl, j, hj, rfl, rfl, rfl⟩

/-- The marks of a list of the fragment (`lpkOk`): each union is
initialized through one member (§6.7.9p17), which `lpick` finds. -/
theorem Leaves.pickOk {lv0 : Expr} {s s' : Elab.St} {ls : List Leaf} {sls : List LLeaf}
    (h : Leaves dm σ ctx env lv0 s ls sls s') (hok : lpkOk sls = true) :
    (∀ l ∈ ls, ∀ l' ∈ ls, ∀ j j', l.pick = some j → l'.pick = some j' →
      l.off = l'.off → l.ty = l'.ty → j = j') ∧
    (∀ o u j, (∃ l ∈ ls, l.pick = some j ∧ l.off = o ∧ l.ty = u) → lpick sls o u = j) ∧
    (∀ o u, (∀ l ∈ ls, ∀ j, l.pick = some j → l.off = o → l.ty = u → False) →
      lpick sls o u = 0) := by
  have hP := h.picks
  have tr : ∀ o u j, (∃ l ∈ ls, l.pick = some j ∧ l.off = o ∧ l.ty = u) ↔
      ∃ l ∈ sls, l.pk = some j ∧ l.off = o ∧ l.ty = u := by
    intro o u j; rw [← mem_picks, ← mem_pks, hP]
  have hok' : ∀ l ∈ sls, ∀ l' ∈ sls, ∀ j j', l.pk = some j → l'.pk = some j' →
      l.off = l'.off → l.ty = l'.ty → j = j' := by
    intro l hl l' hl' j j' hj hj' ho ht
    simp only [lpkOk, List.all_eq_true] at hok
    have := hok l hl l' hl'
    simp [hj, hj', ho, ht] at this
    exact this
  refine ⟨fun l hl l' hl' j j' hj hj' ho ht => ?_, fun o u j hx => ?_, fun o u hn => ?_⟩
  · obtain ⟨sl, hsl, e1, e2, e3⟩ := (tr _ _ _).1 ⟨l, hl, hj, rfl, rfl⟩
    obtain ⟨sl', hsl', e1', e2', e3'⟩ := (tr _ _ _).1 ⟨l', hl', hj', rfl, rfl⟩
    exact hok' sl hsl sl' hsl' j j' e1 e1' (by rw [e2, e2', ho]) (by rw [e3, e3', ht])
  · obtain ⟨sl, hsl, e1, rfl, rfl⟩ := (tr _ _ _).1 hx
    unfold lpick
    rw [findSome_const (j := j)]
    · rfl
    · intro y hy
      obtain ⟨hy, hf⟩ := List.mem_filter.1 hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      rcases hpy : y.pk with _ | j'
      · exact .inl rfl
      · exact .inr (by rw [hok' y hy sl hsl j' j hpy e1 hf.1 hf.2])
    · exact ⟨sl, List.mem_filter.2 ⟨hsl, by simp⟩, e1⟩
  · unfold lpick
    rw [List.findSome?_eq_none_iff.2]
    · rfl
    · intro y hy
      obtain ⟨hy, hf⟩ := List.mem_filter.1 hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      rcases hpy : y.pk with _ | j'
      · rfl
      · obtain ⟨l, hl, e1, e2, e3⟩ := (tr o u j').2 ⟨y, hy, hpy, hf.1, hf.2⟩
        exact (hn l hl j' e1 e2 e3).elim

end safecc.Front.Sem
