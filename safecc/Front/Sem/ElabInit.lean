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

variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env} {K : Nat}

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
  | n + 1, .float _, h => h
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
  | n + 1, .void, h | n + 1, .function .., h => by simp [laggOk] at h

/-- The member types of a structure or union of `laggOk`. -/
theorem laggOk_mem {E : TypeEnv} {n : Nat} {k : CompositeKind} {tag : String} {ci : CompositeInfo}
    (h : laggOk dm E (n + 1) (.composite k tag) = true) (hci : E.find? k tag = some ci) :
    ci.decl.members ≠ [] ∧ ∀ m ∈ ci.decl.members, laggOk dm E n m.ty = true := by
  simp only [laggOk, hci, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at h
  exact ⟨h.1.1, fun m hm => h.1.2 m hm⟩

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
  | n + 1, .float _, h => h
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
  | n + 1, .void, h | n + 1, .function .., h => by simp [laggOk] at h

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
def LvAtQ (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (lv0 lv : Expr)
    (path : List LStep) : Prop :=
  ∀ r, QL dm ctx env lv0 r → QL dm ctx env lv (path.foldl (lstep dm σ) r)

theorem LvAtQ.nil {lv0 : Expr} : LvAtQ dm σ ctx env lv0 lv0 [] := fun _ h => h

/-- Element `j` of an array (§6.5.2.1p2). -/
theorem LvAtQ.elem (hs : PSane dm) (hc : ctx.dm = dm) (hct : TExt σ.tags ctx.tenv)
    (hpos : ∀ ci ∈ σ.tags, 0 < ci.size) {lv0 lv : Expr} {path : List LStep}
    (h : LvAtQ dm σ ctx env lv0 lv path) {elem : CType} (hot : objTy σ.tags elem = true) {j : Nat}
    (hj : (j : Int) ≤ dm.maxValue (pdKind dm)) :
    LvAtQ dm σ ctx env lv0 (elemLv dm elem lv j) (path ++ [.elem elem j]) := by
  intro r hr
  rw [List.foldl_append]
  obtain ⟨a, hsz, -⟩ := objTy_size hs σ.tags hpos elem hot
  exact QL.deref (q := {}) (QR.ptrAdd (σ := σ) hc (by rw [hc]; exact sizeAlign_ext hct _ hsz) (QR.decay (h r hr))
    (QR.const hc ⟨Int.le_trans (minValue_le_zero _) (Int.natCast_nonneg j), hj⟩))

/-- A member of a structure or union (§6.5.2.3p3). -/
theorem LvAtQ.mem (hc : ctx.dm = dm) (hct : TExt σ.tags ctx.tenv) {lv0 lv : Expr}
    {path : List LStep} (h : LvAtQ dm σ ctx env lv0 lv path) {k : CompositeKind} {tag f : String}
    {o : Nat} {t : CType} (hm : memberOffset? σ.tags k tag f = some (o, t)) :
    LvAtQ dm σ ctx env lv0 (.member lv k tag f) (path ++ [.mem o]) := by
  intro r hr
  rw [List.foldl_append]
  exact QL.member hc (memberOffset_ext hct hm) (h r hr)

/-- A step from the pointer that `r` gives to a subobject, as the core
evaluates it: `lstep` without the accesses. -/
def lstepU (dm : DataModel) (σ : PEnv) (r : Mem → Except UB SV) : LStep → Mem → Except UB SV
  | .elem t i => fun m => (r m).bind fun v => padd dm σ m t v.toPtr i
  | .mem o => fun m => (r m).bind fun v =>
    .ok (.ptr { v.toPtr with addr := (v.toPtr.addr + o) % 2 ^ (8 * dm.sizeofPointer) })

/-- The core lvalue `lv` designates, with fuel that does not depend on the
memory, the subobject that the steps `path` lead to from the object that
`lv0` designates (`LvAt`), as `lstepU` finds it. -/
def LvAtE (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (lv0 lv : Expr)
    (path : List LStep) : Prop :=
  ∀ R, LEv dm ctx env lv0 R → LEv dm ctx env lv (path.foldl (lstepU dm σ) R)

theorem LvAtE.nil {lv0 : Expr} : LvAtE dm σ ctx env lv0 lv0 [] := fun _ h => h

theorem LvAtE.elem (hs : PSane dm) (hc : ctx.dm = dm) (hct : TExt σ.tags ctx.tenv)
    (hpos : ∀ ci ∈ σ.tags, 0 < ci.size) {lv0 lv : Expr} {path : List LStep}
    (h : LvAtE dm σ ctx env lv0 lv path) {elem : CType} (hot : objTy σ.tags elem = true) {j : Nat}
    (hj : (j : Int) ≤ dm.maxValue (pdKind dm)) :
    LvAtE dm σ ctx env lv0 (elemLv dm elem lv j) (path ++ [.elem elem j]) := by
  intro R hR
  rw [List.foldl_append]
  obtain ⟨a, hsz, -⟩ := objTy_size hs σ.tags hpos elem hot
  refine (LEv.deref (q := {}) (REv.ptrAdd (σ := σ) (k := ptrdiffKind dm) hc
    (by rw [hc]; exact sizeAlign_ext hct _ hsz) (REv.decay (h R hR))
    (REv.const hc ⟨Int.le_trans (minValue_le_zero _) (Int.natCast_nonneg j), hj⟩))).mono
    fun m _ v hv => ?_
  simpa [lstepU, Except.bind, SV.toInt] using hv

theorem LvAtE.mem (hc : ctx.dm = dm) (hct : TExt σ.tags ctx.tenv) {lv0 lv : Expr}
    {path : List LStep} (h : LvAtE dm σ ctx env lv0 lv path) {k : CompositeKind} {tag f : String}
    {o : Nat} {t : CType} (hm : memberOffset? σ.tags k tag f = some (o, t)) :
    LvAtE dm σ ctx env lv0 (.member lv k tag f) (path ++ [.mem o]) := by
  intro R hR
  rw [List.foldl_append]
  exact LEv.member hc (memberOffset_ext hct hm) (h R hR)

theorem fixedLv_elemLv {elem : CType} {lv : Expr} (h : fixedLv lv = true) (j : Nat) :
    fixedLv (elemLv dm elem lv j) = true := by
  simp [elemLv, fixedLv, h]

/-- The core lvalue `lv` designates the subobject that the steps `path`
lead to from the object that `lv0` designates (§6.5.2.1p2, §6.5.2.3p3):
as the surface semantics finds it (`LvAtQ`), as the core does
(`LvAtE`), and without side effects if `lv0` has none. -/
def LvAt (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (lv0 lv : Expr)
    (path : List LStep) : Prop :=
  LvAtQ dm σ ctx env lv0 lv path ∧ LvAtE dm σ ctx env lv0 lv path ∧
    (fixedLv lv0 = true → fixedLv lv = true)

theorem LvAt.nil {lv0 : Expr} : LvAt dm σ ctx env lv0 lv0 [] := ⟨LvAtQ.nil, LvAtE.nil, id⟩

/-- Element `j` of an array (§6.5.2.1p2). -/
theorem LvAt.elem (hs : PSane dm) (hc : ctx.dm = dm) (hct : TExt σ.tags ctx.tenv)
    (hpos : ∀ ci ∈ σ.tags, 0 < ci.size) {lv0 lv : Expr} {path : List LStep}
    (h : LvAt dm σ ctx env lv0 lv path) {elem : CType} (hot : objTy σ.tags elem = true) {j : Nat}
    (hj : (j : Int) ≤ dm.maxValue (pdKind dm)) :
    LvAt dm σ ctx env lv0 (elemLv dm elem lv j) (path ++ [.elem elem j]) :=
  ⟨h.1.elem hs hc hct hpos hot hj, h.2.1.elem hs hc hct hpos hot hj,
    fun e => fixedLv_elemLv (h.2.2 e) j⟩

/-- A member of a structure or union (§6.5.2.3p3). -/
theorem LvAt.mem (hc : ctx.dm = dm) (hct : TExt σ.tags ctx.tenv) {lv0 lv : Expr}
    {path : List LStep} (h : LvAt dm σ ctx env lv0 lv path) {k : CompositeKind} {tag f : String}
    {o : Nat} {t : CType} (hm : memberOffset? σ.tags k tag f = some (o, t)) :
    LvAt dm σ ctx env lv0 (.member lv k tag f) (path ++ [.mem o]) :=
  ⟨h.1.mem hc hct hm, h.2.1.mem hc hct hm, fun e => by simpa [fixedLv] using h.2.2 e⟩

/-- A bit-field leaf of the fragment (`lbfOk`): of a declared type
`_Bool`, `int` or `unsigned int` (§6.7.2.1p5), with a width that the
type has (§6.7.2.1p4), inside an `unsigned int` from the byte of its
first bit. -/
def BitOk (dm : DataModel) (sl : LLeaf) : Prop :=
  ∀ bit w, sl.bf = some (bit, w) → ∃ k, sl.ty = .int k ∧ 0 < w ∧
    w ≤ dm.width k ∧ bit % 8 + w ≤ dm.width .ullong ∧
    ((bit / 8 + bfCount bit w : Nat) : Int) ≤ dm.maxValue (pdKind dm) ∧
    ∃ pre o, sl.path = pre ++ [.mem o]

/-! ## Leaves -/

/-- A conversion of an integer to an integer type, or of a pointer to a
pointer type, as for simple assignment (§6.5.16.1p2), leaves the state
alone. -/
theorem convertTo_state {t : CType} {v : EV} {w : String} {s s' : Elab.St} {x : Expr}
    (h : convertTo t v w s = .ok (x, s'))
    (ht : (∃ k k', t = .int k ∧ v.t = .int k') ∨
      (∃ q a q' b, t = .pointer q a ∧ v.t = .pointer q' b) ∨
      (∃ q a k', t = .pointer q a ∧ v.t = .int k' ∧ v.lv = false ∧ v.fn = false ∧
        v.nullVoid = false) ∨ ∃ k tag, t = .composite k tag ∧ v.t = t) :
    s' = s := by
  rcases ht with ⟨k, k', rfl, hv⟩ | ⟨q, a, q', b, rfl, hv⟩ | ⟨q, a, k', rfl, hv, hl, hf, nv⟩ |
    ⟨k, tag, rfl, hv⟩
  rotate_left 3
  · simp only [convertTo, hv, beq_self_eq_true, Bool.and_self, ↓reduceIte, pure, StateT.pure,
      Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.symm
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
theorem leaf_vt (hs : PSane dm) (hc : ctx.dm = dm) (ih : ElabBelow dm σ ctx env K) {t : CType} {e : Ast.Expr}
    {s1 s2 s3 : Elab.St} {v0 v : EV} (ha : PAgrees dm σ s1 ctx env)
    (hok : lok dm σ t e = true) {n : Nat} (hn : n < K) (h1 : elabExpr n e s1 = .ok (v0, s2))
    (h2 : rval v0 s2 = .ok (v, s3)) :
    PKeeps s1 s3 ∧ ((∃ k k', t = .int k ∧ v.t = .int k') ∨
      (∃ q a q' b, t = .pointer q a ∧ v.t = .pointer q' b) ∨
      (∃ q a k', t = .pointer q a ∧ v.t = .int k' ∧ v.lv = false ∧ v.fn = false ∧
        v.nullVoid = false) ∨ (∃ k tag, t = .composite k tag ∧ v.t = t) ∨
      cnv t v.t = true) := by
  simp only [lok, Bool.and_eq_true] at hok
  obtain ⟨hsc, hok⟩ := hok
  unfold linitOk at hok
  rcases hq : qty dm σ e with _ | cl <;> simp only [hq] at hok
  · cases hok
  have ev := ih e n hn ha hq h1
  have nv := ev.rval_nv hs hc ha hq h2
  obtain ⟨k2, l2, f2, t2, -⟩ := ev.rval hs hc ha hq h2
  refine ⟨k2, ?_⟩
  rw [t2]
  clear hsc
  cases t <;> rcases hvt : cl.vt <;> simp only [hvt] at hok <;> (try cases hok)
  · exact .inl ⟨_, _, rfl, rfl⟩
  · exact .inr (.inr (.inr (.inr rfl)))
  · exact .inr (.inr (.inr (.inr (cnv_bool hok))))
  · exact .inr (.inr (.inr (.inr rfl)))
  · exact .inr (.inr (.inr (.inr rfl)))
  · rw [hvt] at t2
    exact .inr (.inr (.inl ⟨_, _, _, rfl, rfl, l2, f2, NVOk.int nv t2⟩))
  · exact .inr (.inl ⟨_, _, _, _, rfl, rfl⟩)
  · exact .inr (.inr (.inr (.inl ⟨_, _, rfl, by simpa using hok⟩)))

/-- The value the elaborator gives for an expression of the fragment has the
type of the expression. -/
theorem elab_vt (hs : PSane dm) (hc : ctx.dm = dm) (ih : ElabBelow dm σ ctx env K) {e : Ast.Expr} {cl : Cl} {s1 s2 s3 : Elab.St}
    {v0 v : EV} (ha : PAgrees dm σ s1 ctx env) (hq : qty dm σ e = some cl) {n : Nat} (hn : n < K)
    (h1 : elabExpr n e s1 = .ok (v0, s2)) (h2 : rval v0 s2 = .ok (v, s3)) : v.t = cl.vt := by
  obtain ⟨-, -, -, h, -⟩ := (ih e n hn ha hq h1).rval hs hc ha hq h2
  exact h

/-- An expression initializes a structure or union as a whole where it is of
its type (§6.7.9p13). -/
theorem lok_comp {k : CompositeKind} {tag : String} {e : Ast.Expr} {cl : Cl}
    (hq : qty dm σ e = some cl) :
    lok dm σ (.composite k tag) e = true ↔ cl.vt = .composite k tag := by
  simp only [lok, scalarTy, compTy, Bool.or_true, Bool.true_and, linitOk, hq]
  cases h : cl.vt <;> simp

/-- What the elaboration of an expression that initializes a scalar of
the fragment keeps. -/
theorem leaf_keeps (hs : PSane dm) (hc : ctx.dm = dm) (ih : ElabBelow dm σ ctx env K) {t : CType} {e : Ast.Expr}
    {s1 s2 s3 s4 : Elab.St} {v0 v : EV} {val : Expr} (ha : PAgrees dm σ s1 ctx env)
    (hok : lok dm σ t e = true) {n : Nat} (hn : n < K) (h1 : elabExpr n e s1 = .ok (v0, s2))
    (h2 : rval v0 s2 = .ok (v, s3)) (h3 : convertTo t { v with src := some e } "initialization" s3 = .ok (val, s4)) :
    PKeeps s1 s4 := by
  obtain ⟨k, ht⟩ := leaf_vt hs hc ih ha hok hn h1 h2
  by_cases hfl : cnv t v.t = true
  · -- a floating type: the conversion may be a call
    simp only [lok, linitOk, Bool.and_eq_true] at hok
    rcases hq : qty dm σ e with _ | cl
    · simp [hq] at hok
    obtain ⟨-, -, -, t2, ev2⟩ := (ih e n hn ha hq h1).rval hs hc ha hq h2
    rw [t2] at hfl
    have hot : objTy σ.tags t = true := fltConv_obj hfl fun k' hk => by
      subst hk
      have h' := hok.2
      simp only [hq] at h'
      cases hv : cl.vt <;> rw [hv] at h' hfl <;> first | exact h' | cases hfl
    exact k.trans (convertTo_cnv hs hc (ha.keep k) hq hfl hot t2 ev2 h3).1
  · rw [convertTo_src (cnv_flt (by simpa using hfl))] at h3
    rw [convertTo_state h3 (by
      rcases ht with h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
      · exact absurd h hfl)]
    exact k

/-- The elaborator's leaves `ls` of an initializer list, elaborated from
the state `s` to `s'`, and the leaves `sls` of the surface semantics, one
each, in order: a leaf that gives a value is at the offset and of the
type of its surface leaf, with a core lvalue that designates its scalar
(`LvAt`) and the value the elaborator gives for its expression, converted
as for simple assignment (§6.7.9p11), or the character of a string
literal (§6.7.9p14); a mark that a union is initialized through a
member is a mark of the surface semantics (§6.7.9p17). Between them, the
elaborator may have elaborated expressions of leaves that are overridden
(§6.7.9p19, `Leaves.over`), which keeps what `PKeeps` says. -/
inductive Leaves (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (K : Nat) (lv0 : Expr) :
    Elab.St → List Leaf → List LLeaf → Elab.St → Prop
  | nil {s : Elab.St} : Leaves dm σ ctx env K lv0 s [] [] s
  | pick {s s' : Elab.St} {l : Leaf} {ls : List Leaf} {sl : LLeaf} {sls : List LLeaf} {j : Nat} :
      l.pick = some j → sl.pk = some j → l.off = sl.off → l.ty = sl.ty → l.bits = none →
      sl.bf = none →
      Leaves dm σ ctx env K lv0 s ls sls s' → Leaves dm σ ctx env K lv0 s (l :: ls) (sl :: sls) s'
  | leaf {s s1 s2 s3 s' : Elab.St} {l : Leaf} {ls : List Leaf} {sl : LLeaf} {sls : List LLeaf}
      {n : Nat} {v0 v : EV} (hnK : n < K) :
      elabExpr n sl.e s = .ok (v0, s1) → rval v0 s1 = .ok (v, s2) →
      convertTo sl.ty { v with src := some sl.e } "initialization" s2 = .ok (l.val, s3) →
      l.off = sl.off → l.ty = sl.ty → l.pick = none → l.bits = sl.bf →
      LvAt dm σ ctx env lv0 l.lv sl.path → lok dm σ sl.ty sl.e = true →
      objTy σ.tags sl.ty = true → sl.cv = none → sl.pk = none →
      BitOk dm sl → l.src = some sl.e →
      Leaves dm σ ctx env K lv0 s3 ls sls s' → Leaves dm σ ctx env K lv0 s (l :: ls) (sl :: sls) s'
  | chr {s s' : Elab.St} {l : Leaf} {ls : List Leaf} {sl : LLeaf} {sls : List LLeaf}
      {k : IntKind} {v : Int} :
      sl.cv = some v → sl.ty = .int k → l.val = .intConst k (dm.convert k v) →
      l.off = sl.off → l.ty = sl.ty → l.pick = none → l.bits = none →
      LvAt dm σ ctx env lv0 l.lv sl.path → sl.pk = none → sl.bf = none → l.src = none →
      Leaves dm σ ctx env K lv0 s ls sls s' → Leaves dm σ ctx env K lv0 s (l :: ls) (sl :: sls) s'
  | skip {s s1 s' : Elab.St} {ls : List Leaf} {sls : List LLeaf} :
      PKeeps s s1 → Leaves dm σ ctx env K lv0 s1 ls sls s' → Leaves dm σ ctx env K lv0 s ls sls s'

theorem Leaves.append {lv0 : Expr} {s1 s2 s3 : Elab.St} {ls1 ls2 : List Leaf}
    {sls1 sls2 : List LLeaf} (h1 : Leaves dm σ ctx env K lv0 s1 ls1 sls1 s2)
    (h2 : Leaves dm σ ctx env K lv0 s2 ls2 sls2 s3) :
    Leaves dm σ ctx env K lv0 s1 (ls1 ++ ls2) (sls1 ++ sls2) s3 := by
  induction h1 with
  | nil => exact h2
  | pick e1 e2 e3 e4 e5 e6 _ ih => exact .pick e1 e2 e3 e4 e5 e6 (ih h2)
  | leaf hnK e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 _ ih =>
    exact .leaf hnK e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 (ih h2)
  | chr e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 _ ih => exact .chr e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 (ih h2)
  | skip k _ ih => exact .skip k (ih h2)

/-- What the elaboration of the expressions of leaves keeps. -/
theorem Leaves.keeps (hs : PSane dm) (hc : ctx.dm = dm) (ihE : ElabBelow dm σ ctx env K) {lv0 : Expr} {s s' : Elab.St}
    {ls : List Leaf} {sls : List LLeaf} (h : Leaves dm σ ctx env K lv0 s ls sls s')
    (ha : PAgrees dm σ s ctx env) : PKeeps s s' := by
  induction h with
  | nil => exact PKeeps.refl _
  | pick _ _ _ _ _ _ _ ih => exact ih ha
  | leaf hnK e1 e2 e3 _ _ _ _ _ e9 _ _ _ _ e14 _ ih =>
    have k := leaf_keeps hs hc ihE ha e9 hnK e1 e2 e3
    exact k.trans (ih (ha.keep k))
  | chr _ _ _ _ _ _ _ _ _ _ e11 _ ih => exact ih ha
  | skip k _ ih => exact k.trans (ih (ha.keep k))

/-- The leaves that give values (§6.7.9p17). -/
theorem Leaves.vals {lv0 : Expr} {s s' : Elab.St} {ls : List Leaf} {sls : List LLeaf}
    (h : Leaves dm σ ctx env K lv0 s ls sls s') :
    (ls.filter fun l => l.pick.isNone).map (fun l => (l.off, l.ty)) =
      (sls.filter fun l => l.pk.isNone).map fun l => (l.off, l.ty) := by
  induction h with
  | nil => rfl
  | pick e1 e2 _ _ _ _ _ ih => simpa [e1, e2] using ih
  | leaf _ _ _ _ e4 e5 e6 _ _ _ _ _ e12 _ e14 _ ih => simp [e6, e4, e5, e12, ih]
  | chr _ _ _ e4 e5 e6 _ _ e9 _ e11 _ ih => simp [e6, e4, e5, e9, ih]
  | skip _ _ ih => exact ih

/-- The marks: the unions and the members they are initialized through
(§6.7.9p17). -/
theorem Leaves.picks {lv0 : Expr} {s s' : Elab.St} {ls : List Leaf} {sls : List LLeaf}
    (h : Leaves dm σ ctx env K lv0 s ls sls s') :
    ls.filterMap (fun l => l.pick.map fun j => (l.off, l.ty, j)) =
      sls.filterMap fun l => l.pk.map fun j => (l.off, l.ty, j) := by
  induction h with
  | nil => rfl
  | pick e1 e2 e3 e4 _ _ _ ih => simp [e1, e2, e3, e4, ih]
  | leaf _ _ _ _ _ _ e6 _ _ _ _ _ e12 _ e14 _ ih => simp [e6, e12, ih]
  | chr _ _ _ _ _ e6 _ _ e9 _ e11 _ ih => simp [e6, e9, ih]
  | skip _ _ ih => exact ih

/-- The leaves of bit-fields (§6.7.2.1p9): those of the surface
semantics, with where their bits are. -/
theorem Leaves.bits {lv0 : Expr} {s s' : Elab.St} {ls : List Leaf} {sls : List LLeaf}
    (h : Leaves dm σ ctx env K lv0 s ls sls s') :
    (ls.filter fun l => l.pick.isNone).map (fun l => (l.off, l.ty, l.bits)) =
      (sls.filter fun l => l.pk.isNone).map fun l => (l.off, l.ty, l.bf) := by
  induction h with
  | nil => rfl
  | pick e1 e2 _ _ _ _ _ ih => simpa [e1, e2] using ih
  | leaf _ _ _ _ e4 e5 e6 e7 _ _ _ _ e12 _ e14 _ ih => simp [e6, e4, e5, e7, e12, ih]
  | chr _ _ _ e4 e5 e6 e7 _ e9 e10 e11 _ ih => simp [e6, e4, e5, e7, e9, e10, ih]
  | skip _ _ ih => exact ih

/-- Each leaf that is no mark initializes a subobject of an object type of
the fragment (§6.7.9p11, p13, p14). -/
theorem Leaves.objs {lv0 : Expr} {s s' : Elab.St} {ls : List Leaf} {sls : List LLeaf}
    (h : Leaves dm σ ctx env K lv0 s ls sls s') :
    ∀ l ∈ ls, l.pick = none → objTy σ.tags l.ty = true := by
  induction h with
  | nil => simp
  | pick e1 _ _ _ _ _ _ ih =>
    intro l hl hn
    rcases List.mem_cons.1 hl with rfl | hl
    · rw [e1] at hn; cases hn
    · exact ih l hl hn
  | leaf _ _ _ _ _ e5 _ _ _ _ e10 _ _ _ e14 _ ih =>
    intro l hl hn
    rcases List.mem_cons.1 hl with rfl | hl
    · rw [e5]; exact e10
    · exact ih l hl hn
  | chr _ e2 _ _ e5 _ _ _ _ _ e11 _ ih =>
    intro l hl hn
    rcases List.mem_cons.1 hl with rfl | hl
    · rw [e5, e2]; rfl
    · exact ih l hl hn
  | skip _ _ ih => exact ih

/-! ## The subobjects of the elaborator -/

/-- A member as the elaborator has it (`Elab.Field`). -/
def LFld.toField : LFld → Field
  | .plain i o m => .plain i o m
  | .bits i o b => .bits i o b

@[simp] theorem LFld.toField_name (f : LFld) : f.toField.name = f.name := by cases f <;> rfl

/-- The members of a structure or union as the elaborator lists them for
an initializer list are those of the surface semantics (`lflds`). -/
theorem fields_eq (s : Elab.St) (k : CompositeKind) (tag : String) :
    s.fields k tag = (lflds s.tenv s.bitFields k tag).map (·.map LFld.toField) := by
  unfold St.fields lflds
  cases s.tenv.find? k tag with
  | none => rfl
  | some ci =>
    simp only [Option.map_some, Option.some.injEq, List.map_flatMap]
    congr 1
    funext x
    obtain ⟨i, m, o⟩ := x
    dsimp only
    split <;> simp [LFld.toField]

/-- The number of subobjects the elaborator gives an aggregate for an
initializer list: that of the surface semantics, but for a union, which
takes one initializer whatever the number (§6.7.9p17). -/
theorem fieldCount_ok {t : CType} {s s' : Elab.St} {c : Nat}
    (h : fieldCount t s = .ok (c, s')) :
    s' = s ∧ ∀ c', lcount s.tenv s.bitFields t = some c' →
      (∃ tag, t = .composite .union tag) ∨ c = c' := by
  cases t with
  | composite k tag =>
    simp only [fieldCount, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
      Except.bind, pure, Except.pure, fields_eq] at h
    rcases hf : lflds s.tenv s.bitFields k tag with _ | fs
    · rw [hf] at h; exact absurd h err_ok
    rw [hf] at h
    simp only [Option.map_some, StateT.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, fun c' hc' => ?_⟩
    cases k with
    | union => exact .inl ⟨tag, rfl⟩
    | struct =>
      right
      simp only [lcount, hf, Option.bind_some] at hc'
      split at hc'
      · cases hc'
      · simp only [Option.some.injEq] at hc'
        rw [← hc']; simp
  | _ =>
    simp only [fieldCount, pure, Except.pure, StateT.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, fun c' hc' => .inr ?_⟩
    simp only [lcount, Option.some.injEq] at hc'
    exact hc'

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
of a structure or union as the source declares them (`lflds`), a
bit-field in the member of the core type that holds it. -/
theorem fieldObject_ok {t : CType} {off : Nat} {lv : Expr} {i : Nat} {s s' : Elab.St}
    {r : Nat × CType × Expr × Option (Nat × Nat) × Nat}
    (h : fieldObject t off lv i s = .ok (r, s')) :
    s' = s ∧ ((∃ elem len, t = .array elem len ∧
        r = (off + i * szOf s.dm s.tenv elem, elem, elemLv s.dm elem lv i, none, i)) ∨
      (∃ k tag fs f, t = .composite k tag ∧ lflds s.tenv s.bitFields k tag = some fs ∧
        fs[i]? = some f ∧
        ((∃ j o m, f = .plain j o m ∧ r = (off + o, m.ty, .member lv k tag m.name, none, j)) ∨
          (∃ j o b, f = .bits j o b ∧
            r = (off + o, .int b.kind, .member lv k tag b.run, some (b.bit, b.width), j))))) := by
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
    simp only [fieldObject, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
      Except.bind, pure, Except.pure, fields_eq] at h
    rcases hf : lflds s.tenv s.bitFields k tag with _ | fs
    · rw [hf] at h; exact absurd h err_ok
    rw [hf] at h
    simp only [Option.map_some, List.getElem?_map] at h
    rcases hfi : fs[i]? with _ | f
    · rw [hfi] at h; exact absurd h err_ok
    rw [hfi] at h
    refine ⟨?_, .inr ⟨k, tag, fs, f, rfl, hf, hfi, ?_⟩⟩ <;>
    cases f with
    | plain j o m =>
      simp only [Option.map_some, LFld.toField, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      first | exact h.2.symm | exact .inl ⟨j, o, m, rfl, h.1.symm⟩
    | bits j o b =>
      simp only [Option.map_some, LFld.toField, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      first | exact h.2.symm | exact .inr ⟨j, o, b, rfl, h.1.symm⟩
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

/-- The elaborator's path to a member that is no flexible array member is
that of the surface semantics (`lfpath`, §6.7.2.1p13). -/
theorem memberPath_lfpath {s : Elab.St} : ∀ (n : Nat) (k : CompositeKind) (tag f : String),
    memberPath { s with flex := [] } n k tag f = lfpath s.tenv s.bitFields n k tag f
  | 0, _, _, _ => rfl
  | n + 1, k, tag, f => by
    rw [memberPath, lfpath,
      show ({ s with flex := [] } : Elab.St).fields k tag = s.fields k tag from rfl, fields_eq]
    rcases lflds s.tenv s.bitFields k tag with _ | fs
    · rfl
    simp only [Option.map_some, List.any_map, List.lookup_nil, Option.map_none, Function.comp_def,
      LFld.toField_name, List.findSome?_map]
    rw [show ((none : Option String) == some f) = false from rfl, Bool.or_false]
    split
    · rfl
    · congr 1
      funext x
      cases x with
      | plain i o m =>
        simp only [LFld.toField]
        split
        · rename_i k' tag' _ _
          rw [memberPath_lfpath n k' tag' f]
          simp_all
        · rename_i h
          split
          · rename_i k' tag' h1 h2; exact absurd h2 (h k' tag' h1)
          · rfl
      | bits i o b => rfl

/-- The constant of a `case` label or of an array designator of the
fragment (§6.6p6), as the elaborator finds it (`elabICE_caseVal`). -/
theorem elabICE_const (hs : Sane dm) {e : Ast.Expr} {w : Int} (hw : caseVal dm (fun _ => none) e = some w)
    {n : Nat} {what : String} {s s' : Elab.St} {p : IntKind × Int} (hd : s.dm = dm)
    (h : elabICE n e what s = .ok (p, s')) : p.2 = w ∧ s' = s :=
  elabICE_caseVal hs hw hd h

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

theorem lobj_expr {ec : String → Option Int} {E : TypeEnv} {B : LBits} {ok : CType → Ast.Expr → Bool} {x : Ast.Expr} {n : Nat}
    {t : CType} {off : Nat} {path : List LStep} {ls : List LLeaf}
    (hx : lstrOf t (.expr x) = none)
    (h : lobj dm ec E B ok n t off path (.expr x) = some ls) :
    ls = [⟨off, t, path, x, none, none, none⟩] ∧ ok t x = true ∧ lelide ok (.expr x) t = false := by
  cases n with
  | zero => simp [lobj] at h
  | succ n =>
    simp only [lobj, hx] at h
    cases t <;> simp only [reduceCtorEq] at h <;> (try split at h) <;>
      (try simp only [Option.some.injEq, reduceCtorEq] at h) <;> (try cases h) <;>
      rename_i ho <;> exact ⟨rfl, ho, by simp [lelide, ho]⟩

/-- An expression that starts a list without braces for a subaggregate
(§6.7.9p20), and that the list takes, is a leaf of it: it initializes a
scalar. -/
theorem first_leaf {ec : String → Option Int} {E : TypeEnv} {B : LBits} {ok : CType → Ast.Expr → Bool} {x : Ast.Expr}
    (hx : lstr x = none) : ∀ n : Nat,
    (∀ (t : CType) (off : Nat) (path : List LStep) (rest : List Ast.InitItem)
      (braced first : Bool) (idx count : Nat) (sls : List LLeaf) (rest' : List Ast.InitItem),
      litems dm ec E B ok n t off path (.mk [] (.expr x) :: rest) braced first idx count =
        some (sls, rest') → rest'.length < rest.length + 1 →
        ∃ l ∈ sls, l.e = x ∧ ok l.ty x = true) ∧
    (∀ (t : CType) (off : Nat) (path : List LStep) (rest : List Ast.InitItem)
      (braced first : Bool) (sls : List LLeaf) (rest' : List Ast.InitItem),
      llist dm ec E B ok n t off path (.mk [] (.expr x) :: rest) braced first = some (sls, rest') →
      rest'.length < rest.length + 1 → ∃ l ∈ sls, l.e = x ∧ ok l.ty x = true)
  | 0 => ⟨fun _ _ _ _ _ _ _ _ _ _ h => by simp [litems] at h,
      fun _ _ _ _ _ _ _ _ h => by simp [llist] at h⟩
  | n + 1 => by
    have ih := first_leaf (ec := ec) (E := E) (B := B) (ok := ok) hx n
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
        rename_i soff sty spath bf jj _
        have hmb : ∀ {ls : List LLeaf} {l : LLeaf}, l ∈ ls →
            ∃ l' ∈ lbits bf ls, l'.e = l.e ∧ l'.ty = l.ty := by
          intro ls l hl
          cases bf with
          | none => exact ⟨l, hl, rfl, rfl⟩
          | some b => exact ⟨_, List.mem_map_of_mem hl, rfl, rfl⟩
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
            obtain ⟨l', hl', e1, e2⟩ := hmb hl1
            exact ⟨l', List.mem_append_left _ (List.mem_append_right _ hl'), by rw [e1, e2]; exact hl2⟩
          · cases h
        · split at h
          · rename_i ls h1
            obtain ⟨⟨ls2, r2⟩, -, he⟩ := Option.map_eq_some_iff.1 h
            simp only [Prod.mk.injEq] at he
            obtain ⟨rfl, -⟩ := he
            obtain ⟨rfl, hok, -⟩ := lobj_expr (lstrOf_expr hx) h1
            obtain ⟨l', hl', e1, e2⟩ := hmb (List.mem_singleton_self _)
            exact ⟨l', List.mem_append_left _ (List.mem_append_right _ hl'), by rw [e1, e2]; exact ⟨rfl, hok⟩⟩
          · cases h
    · simp only [llist] at h
      split at h
      · exact ih.1 _ _ _ _ _ _ _ _ _ _ h hl
      · cases h

theorem lelide_str {ok : CType → Ast.Expr → Bool} {x : Ast.Expr} {t : CType}
    (h : lelide ok (.expr x) t = true) : lstr x = none := by
  revert h; unfold lelide; split <;> simp_all

/-- An expression for an aggregate or union is a string literal for an
array of characters (§6.7.9p14), or of the type of a structure or union
(§6.7.9p13). -/
theorem lobj_expr_agg {ec : String → Option Int} {E : TypeEnv} {B : LBits} {ok : CType → Ast.Expr → Bool} {x : Ast.Expr} {n : Nat}
    {t : CType} {off : Nat} {path : List LStep} {ls : List LLeaf}
    (h : lobj dm ec E B ok n t off path (.expr x) = some ls) :
    (∀ e l, t = .array e l → ∃ k len, t = .array (.int k) len ∧ (lstr x).isSome = true) ∧
      ∀ k tag, t = .composite k tag → ok t x = true := by
  cases n with
  | zero => simp [lobj] at h
  | succ n =>
    simp only [lobj] at h
    rcases hso : lstrOf t (.expr x) with _ | ⟨k, len, x', k', vs⟩
    · rw [hso] at h
      dsimp only at h
      refine ⟨fun e l he => ?_, fun k tag he => ?_⟩ <;> subst he <;> simp at h
      exact h.1
    · obtain ⟨rfl, hi, hx⟩ := lstrOf_some hso
      rcases hi with hi | ⟨b, hi⟩ <;> cases hi
      exact ⟨fun _ _ _ => ⟨_, _, rfl, by simp [hx]⟩, fun _ _ h => by cases h⟩

/-! ## The leaves of an initializer list -/

/-- The claim on `initObject`. -/
def InitObjC (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (K : Nat) (lv0 : Expr) (n : Nat) : Prop :=
  ∀ (m : Nat), n ≤ m → ∀ (N : Nat) (t : CType) (off : Nat) (lv : Expr) (path : List LStep) (i : Ast.Init)
    (s s' : Elab.St) (r : List Leaf × Nat) (sls : List LLeaf),
    PAgrees dm σ s ctx env → laggOk dm σ.tags N t = true → LvAt dm σ ctx env lv0 lv path →
    lobj dm σ.ecs σ.tags σ.bits (lok dm σ) m t off path i = some sls →
    initObject n t off lv i s = .ok (r, s') → Leaves dm σ ctx env K lv0 s r.1 sls s'

/-- The claim on `initList`. -/
def InitListC (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (K : Nat) (lv0 : Expr) (n : Nat) : Prop :=
  ∀ (m : Nat), n ≤ m → ∀ (N : Nat) (t : CType) (off : Nat) (lv : Expr) (path : List LStep)
    (items : List Ast.InitItem) (braced first : Bool) (s s' : Elab.St)
    (r : List Leaf × List Ast.InitItem × Nat) (sls : List LLeaf) (rest : List Ast.InitItem),
    PAgrees dm σ s ctx env → laggOk dm σ.tags N t = true → LvAt dm σ ctx env lv0 lv path →
    llist dm σ.ecs σ.tags σ.bits (lok dm σ) m t off path items braced first = some (sls, rest) →
    initList n t off lv items braced first s = .ok (r, s') →
    r.2.1 = rest ∧ Leaves dm σ ctx env K lv0 s r.1 sls s'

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
    Leaves dm σ ctx env K lv0 s
      (L.map fun q => (⟨off + q.1 * dm.sizeOf e, .int e,
        elemLv dm (.int e) lv q.1, .intConst e (dm.convert e q.2), none, none, none⟩ : Leaf))
      (L.map fun q => (⟨off + q.1 * szOf dm σ.tags (.int e), .int e,
        path ++ [.elem (.int e) q.1], x, some (q.2 : Int), none, none⟩ : LLeaf)) s
  | [], _ => .nil
  | (i, v) :: L, hL => by
    have hi := hL (i, v) (List.mem_cons_self ..)
    refine .chr rfl rfl rfl (by simp [szOf_int]) rfl rfl rfl
      (LvAt.elem hs hc hct hpos hlv rfl (by simp only at hi; omega)) rfl rfl rfl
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
    Leaves dm σ ctx env K lv0 s r.1 sls s' := by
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

theorem initObjC_succ (hs : PSane dm) (hc : ctx.dm = dm) (ihE : ElabBelow dm σ ctx env K) {lv0 : Expr}
    {n : Nat} (hnK : n < K)
    (ihO : InitObjC dm σ ctx env K lv0 n) (ihL : InitListC dm σ ctx env K lv0 n) :
    InitObjC dm σ ctx env K lv0 (n + 1) := by
  intro m' hm' N t off lv path i s s' r sls ha hag hlv hsur h
  obtain ⟨m, rfl⟩ : ∃ m, m' = m + 1 := ⟨m' - 1, by omega⟩
  have hm : n ≤ m := by omega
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
      lobj dm σ.ecs σ.tags σ.bits (lok dm σ) (m + 1) t off path (.list items b) = some sls →
      (∃ e l, t = .array e l) ∨ (∃ k tag, t = .composite k tag) →
      initList n t off lv items true true s = .ok (a, s1) →
      a.2.1 = [] ∧ Leaves dm σ ctx env K lv0 s a.1 sls s1 := by
    intro items b a s1 hn hs1 hag' h1
    have key : ∀ ls, llist dm σ.ecs σ.tags σ.bits (lok dm σ) m t off path items true true = some (ls, []) →
        sls = ls → a.2.1 = [] ∧ Leaves dm σ ctx env K lv0 s a.1 sls s1 := by
      rintro ls hl rfl
      exact ihL m hm N t off lv path items true true s s1 a sls [] ha hag hlv hl h1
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
  · -- a structure or union, initialized with a value of its type (§6.7.9p13)
    rename_i k tag x
    obtain ⟨rfl, hok, -⟩ := lobj_expr hso hsur
    obtain ⟨v0, s1, e1, h⟩ := sbind_ok' h
    obtain ⟨v, s2, e2, h⟩ := sbind_ok' h
    obtain ⟨val, s3, e3, h⟩ := sbind_ok' h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .leaf hnK e1 e2 e3 rfl rfl rfl rfl hlv hok (laggOk_obj hag) rfl rfl (fun _ _ h => by cases h) rfl .nil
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
    have hs1 : sls = [⟨off, t, path, x, none, none, none⟩] ∧ lok dm σ t x = true := by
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
    exact .leaf hnK e1 e2 e3 rfl rfl rfl rfl hlv hok (laggOk_obj hag) rfl rfl (fun _ _ h => by cases h) rfl .nil
  · rename_i i' b h0 h1 h2
    have : lobj dm σ.ecs σ.tags σ.bits (lok dm σ) (m + 1) t off path (.list [.mk [] i'] b) =
        lobj dm σ.ecs σ.tags σ.bits (lok dm σ) m t off path i' := by
      cases t with
      | array => exact absurd rfl (h1 _ _)
      | composite => exact absurd rfl (h2 _ _)
      | _ => simp only [lobj, lstrOf]
    rw [this] at hsur
    exact ihO m hm N t off lv path i' s s' r sls ha hag hlv hsur h
  · exact absurd h err_ok

/-- The offset of a member of a structure or union of `laggOk`
(§6.7.2.1p15, p16). -/
theorem memberOffset_get {s : Elab.St} {N : Nat} {k : CompositeKind} {tag : String} {ci : CompositeInfo}
    {j : Nat} {m : Member} {o : Nat} (ha : PAgrees dm σ s ctx env)
    (hag : laggOk dm σ.tags (N + 1) (.composite k tag) = true) (hci : σ.tags.find? k tag = some ci)
    (h1 : ci.decl.members[j]? = some m) (h2 : ci.offsets[j]? = some o) :
    memberOffset? σ.tags k tag m.name = some (o, m.ty) := by
  cases k with
  | struct =>
    obtain ⟨-, hnd, -⟩ := ha.lay tag ci hci
    exact memberOffset_lay hci hnd (mem_zip_get h1 h2)
  | union =>
    obtain ⟨-, hnd⟩ := laggOk_union hag hci
    simp only [memberOffset?, hci]
    exact memberOffset_go _ _ m o hnd (mem_zip_get h1 h2) rfl

/-- Subobject `j` of the current object, as the elaborator finds it, is
the one the surface semantics steps to (§6.5.2.1p2, §6.5.2.3p3): for a
bit-field, the member of the core type that holds it, with the same
bits. -/
theorem sub_ok (hs : PSane dm) (hc : ctx.dm = dm) {lv0 lv : Expr} {path : List LStep}
    {N : Nat} {t : CType} {off j : Nat} {s s2 : Elab.St}
    {q : Nat × CType × Expr × Option (Nat × Nat) × Nat} (ha : PAgrees dm σ s ctx env)
    (hag : laggOk dm σ.tags (N + 1) t = true) (hlv : LvAt dm σ ctx env lv0 lv path)
    (hj : ∀ e len, t = .array e len → j < len) (hF : fieldObject t off lv j s = .ok (q, s2))
    {soff : Nat} {sty : CType} {spath : List LStep} {bf : Option (Nat × Nat)} {jj : Nat}
    (hsub : lfsub dm σ.tags σ.bits t off path j = some (soff, sty, spath, bf, jj)) :
    s2 = s ∧ ∃ slv, q = (soff, sty, slv, bf, jj) ∧
      LvAt dm σ ctx env lv0 slv spath ∧ laggOk dm σ.tags N sty = true := by
  have hagS := laggOk_lfsub hag hsub
  obtain ⟨rfl, hq⟩ := fieldObject_ok hF
  refine ⟨rfl, ?_⟩
  rcases hq with ⟨elem, len, rfl, rfl⟩ | ⟨k, tag, fs, f, rfl, hfs, hfi, hq⟩
  · simp only [lfsub, Option.some.injEq, Prod.mk.injEq] at hsub
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsub
    simp only [laggOk, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hag
    have hj := hj _ _ rfl
    rw [ha.dm, ha.tenv]
    refine ⟨_, rfl, ?_, hagS⟩
    exact LvAt.elem hs hc ha.ctenv ha.pos hlv (laggOk_obj hag.2) (by omega)
  · rw [ha.tenv, ha.bits] at hfs
    obtain ⟨ci, j', m, o', hci, h1, h2, hk⟩ := lflds_mem hfs (List.mem_of_getElem? hfi)
    have hmo := memberOffset_get ha hag hci h1 h2
    simp only [lfsub, hfs, hfi] at hsub
    rcases hq with ⟨j0, o, m0, rfl, rfl⟩ | ⟨j0, o, b, rfl, rfl⟩
    · rcases hk with ⟨-, hk⟩ | ⟨b, -, -, -, hk⟩ <;> cases hk
      simp only [Option.some.injEq, Prod.mk.injEq] at hsub
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsub
      exact ⟨_, rfl, LvAt.mem hc ha.ctenv hlv hmo, hagS⟩
    · rcases hk with ⟨-, hk⟩ | ⟨b', -, -, hbr, hk⟩ <;> cases hk
      cases hok : lbfOk dm b
      · simp [hok] at hsub
      · simp only [hok, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsub
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsub
        rw [← hbr] at hmo
        exact ⟨_, rfl, LvAt.mem hc ha.ctenv hlv hmo, hagS⟩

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
def InitItemsC (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (K : Nat) (lv0 : Expr) (n : Nat) :
    Prop :=
  ∀ (m : Nat), n ≤ m → ∀ (N : Nat) (t : CType) (off : Nat) (lv : Expr) (path : List LStep)
    (items : List Ast.InitItem) (braced first : Bool) (idx used count count' : Nat) (unb : Bool)
    (acc : List Leaf) (s s' : Elab.St) (r : List Leaf × List Ast.InitItem × Nat)
    (sls : List LLeaf) (rest : List Ast.InitItem),
    PAgrees dm σ s ctx env → laggOk dm σ.tags (N + 1) t = true → LvAt dm σ ctx env lv0 lv path →
    lcount σ.tags σ.bits t = some count' →
    ((unb = false ∧ ((∃ tag, t = .composite .union tag) ∨ count = count')) ∨
      (unb = true ∧ braced = true ∧ ∃ e L, t = .array e L)) →
    litems dm σ.ecs σ.tags σ.bits (lok dm σ) m t off path items braced first idx count' = some (sls, rest) →
    initItems n t off lv items braced first idx used count unb acc s = .ok (r, s') →
    r.2.1 = rest ∧ ∃ ls, r.1 = acc ++ ls ∧ Leaves dm σ ctx env K lv0 s ls sls s' ∧
      ((∃ e L, t = .array e L) → r.2.2 = max used (lspan path.length sls))


theorem lfull_other {t : CType} (ht : ∀ tag, t = .composite .union tag → False) (b : Bool)
    (j c : Nat) : lfull t b j c = decide (c ≤ j) := by
  unfold lfull
  split
  · exact absurd rfl (ht _)
  · rfl

theorem finish_o {lv0 : Expr} {s s2 s3 : Elab.St} {acc ls1 ls2 : List Leaf}
    {sls1 sls2 : List LLeaf} {t : CType} {off j : Nat} {path : List LStep}
    (ht : ∀ tag, t = .composite .union tag → False) (h1 : Leaves dm σ ctx env K lv0 s ls1 sls1 s2)
    (h2 : Leaves dm σ ctx env K lv0 s2 ls2 sls2 s3) :
    ∃ ls, acc ++ ls1 ++ ls2 = acc ++ ls ∧
      Leaves dm σ ctx env K lv0 s ls (lmark t off path j ++ sls1 ++ sls2) s3 := by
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
    (h1 : Leaves dm σ ctx env K lv0 s ls1 sls1 s2) (h2 : Leaves dm σ ctx env K lv0 s2 ls2 sls2 s3) :
    ∃ ls, acc ++ [P] ++ ls1 ++ ls2 = acc ++ ls ∧
      Leaves dm σ ctx env K lv0 s ls (lmark (.composite .union tag) off path j ++ sls1 ++ sls2) s3 :=
  ⟨P :: (ls1 ++ ls2), by simp, .pick hp rfl ho hty hb rfl (h1.append h2)⟩

/-- `finish_o`, and the elements the leaves span (§6.7.9p22). -/
theorem finish_o' {lv0 : Expr} {s s2 s3 : Elab.St} {acc ls1 ls2 : List Leaf}
    {sls1 sls2 : List LLeaf} {t : CType} {off j jj used u : Nat} {path : List LStep}
    (ht : ∀ tag, t = .composite .union tag → False) (h1 : Leaves dm σ ctx env K lv0 s ls1 sls1 s2)
    (h2 : Leaves dm σ ctx env K lv0 s2 ls2 sls2 s3)
    (hu : (∃ e L, t = .array e L) → u = max (max used (j + 1)) (lspan path.length sls2))
    (hsp : (∃ e L, t = .array e L) →
      lspan path.length (lmark t off path jj ++ sls1 ++ sls2) = max (j + 1) (lspan path.length sls2)) :
    ∃ ls, acc ++ ls1 ++ ls2 = acc ++ ls ∧
      Leaves dm σ ctx env K lv0 s ls (lmark t off path jj ++ sls1 ++ sls2) s3 ∧
      ((∃ e L, t = .array e L) → u = max used (lspan path.length (lmark t off path jj ++ sls1 ++ sls2))) := by
  obtain ⟨ls, e, L⟩ := finish_o (acc := acc) (j := jj) (off := off) (path := path) ht h1 h2
  exact ⟨ls, e, L, fun ha => by rw [hu ha, hsp ha]; omega⟩

/-- `finish_u`: a union is no array. -/
theorem finish_u' {lv0 : Expr} {s s2 s3 : Elab.St} {acc ls1 ls2 : List Leaf} {P : Leaf}
    {sls1 sls2 : List LLeaf} {tag : String} {off j u used : Nat} {path : List LStep}
    (hp : P.pick = some j) (hb : P.bits = none) (ho : P.off = off)
    (hty : P.ty = .composite .union tag)
    (h1 : Leaves dm σ ctx env K lv0 s ls1 sls1 s2) (h2 : Leaves dm σ ctx env K lv0 s2 ls2 sls2 s3) :
    ∃ ls, acc ++ [P] ++ ls1 ++ ls2 = acc ++ ls ∧
      Leaves dm σ ctx env K lv0 s ls (lmark (.composite .union tag) off path j ++ sls1 ++ sls2) s3 ∧
      ((∃ e L, CType.composite .union tag = .array e L) →
        u = max used (lspan path.length (lmark (.composite .union tag) off path j ++ sls1 ++ sls2))) :=
  ⟨P :: (ls1 ++ ls2), by simp, .pick hp rfl ho hty hb rfl (h1.append h2), fun ⟨_, _, he⟩ => by cases he⟩

/-- The leaves of a subobject that takes an initializer are some. -/
theorem ne_obj {ec : String → Option Int} {E : TypeEnv} {B : LBits} {ok : CType → Ast.Expr → Bool} {n N : Nat} {t : CType} {off : Nat}
    {path : List LStep} {i : Ast.Init} {ls : List LLeaf} (hag : laggOk dm E N t = true)
    (h : lobj dm ec E B ok n t off path i = some ls) : ls ≠ [] :=
  (lnonempty n).1 N t off path i ls hag h

theorem ne_desig {ec : String → Option Int} {E : TypeEnv} {B : LBits} {ok : CType → Ast.Expr → Bool} {n N : Nat} {t : CType} {off : Nat}
    {path : List LStep} {d : List Ast.Designator} {i : Ast.Init} {r r' : List Ast.InitItem}
    {ls : List LLeaf} (hag : laggOk dm E N t = true)
    (h : llist dm ec E B ok n t off path (.mk d i :: r) false true = some (ls, r')) (hd : d ≠ []) :
    ls ≠ [] := by
  intro h0
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := by
    cases N with
    | zero => simp [laggOk] at hag
    | succ N => exact ⟨N, rfl⟩
  obtain ⟨-, h2⟩ := (lnonempty n).2.1 _ _ _ _ _ _ _ _ _ hag h h0
  exact absurd (h2 _ _ _ rfl hd) (by simp)

theorem ne_elide {ec : String → Option Int} {E : TypeEnv} {B : LBits} {ok : CType → Ast.Expr → Bool} {n N : Nat} {t : CType} {off : Nat}
    {path : List LStep} {i : Ast.Init} {r r' : List Ast.InitItem}
    {ls : List LLeaf} (hag : laggOk dm E N t = true)
    (h : llist dm ec E B ok n t off path (.mk [] i :: r) false false = some (ls, r'))
    (hl : r'.length < r.length + 1) : ls ≠ [] := by
  intro h0
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := by
    cases N with
    | zero => simp [laggOk] at hag
    | succ N => exact ⟨N, rfl⟩
  obtain ⟨rfl, -⟩ := (lnonempty n).2.1 _ _ _ _ _ _ _ _ _ hag h h0
  simp at hl

/-- The leaves of a bit-field, as the elaborator marks them (`initItems`):
with where its bits are. -/
@[reducible] def markL (bf : Option (Nat × Nat)) (ls : List Leaf) : List Leaf :=
  match bf with
  | some b => ls.map fun l => { l with bits := some b }
  | none => ls

/-- The leaves of the initializer of a bit-field (§6.7.2.1p9): the
elaborator's say where its bits are, as the surface semantics' do. -/
theorem Leaves.mark {lv0 : Expr} {s s' : Elab.St} {ls : List Leaf} {sls : List LLeaf}
    (h : Leaves dm σ ctx env K lv0 s ls sls s') (bf : Option (Nat × Nat))
    (hb : ∀ bit w, bf = some (bit, w) → ∀ sl ∈ sls, sl.pk = none ∧ sl.cv = none ∧
      BitOk dm { sl with bf := bf }) :
    Leaves dm σ ctx env K lv0 s (markL bf ls) (lbits bf sls) s' := by
  rcases bf with _ | ⟨bit, w⟩
  · exact h
  replace hb := hb bit w rfl
  simp only [markL, lbits]
  revert hb
  induction h with
  | nil => intro _; exact .nil
  | pick _ e2 _ _ _ _ _ _ =>
    intro hb; exact absurd e2 (by rw [(hb _ (List.mem_cons_self ..)).1]; simp)
  | leaf hnK e1 e2 e3 e4 e5 e6 _ e8 e9 e10 e11 e12 _ e14 _ ih =>
    intro hb
    exact .leaf hnK e1 e2 e3 e4 e5 e6 rfl e8 e9 e10 e11 e12 (hb _ (List.mem_cons_self ..)).2.2 e14
      (ih fun sl hsl => hb sl (List.mem_cons_of_mem _ hsl))
  | chr e1 _ _ _ _ _ _ _ _ _ e11 _ _ =>
    intro hb; exact absurd e1 (by rw [(hb _ (List.mem_cons_self ..)).2.1]; simp)
  | skip k _ ih => intro hb; exact .skip k (ih hb)

/-- A bit-field of the fragment (`lfsub`, `lbfOk`). -/
theorem lfsub_bits {E : TypeEnv} {B : LBits} {t : CType} {off : Nat} {path : List LStep}
    {i soff : Nat} {sty : CType} {spath : List LStep} {bit w jj : Nat}
    (h : lfsub dm E B t off path i = some (soff, sty, spath, some (bit, w), jj)) :
    ∃ k, sty = .int k ∧ 0 < w ∧ w ≤ dm.width k ∧ bit % 8 + w ≤ dm.width .ullong ∧
      ((bit / 8 + bfCount bit w : Nat) : Int) ≤ dm.maxValue (pdKind dm) ∧
      ∃ o, spath = path ++ [.mem o] := by
  unfold lfsub at h
  split at h
  · simp at h
  · split at h
    · split at h
      · simp at h
      · rename_i b _
        split at h
        · rename_i hok
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, rfl, ⟨rfl, rfl⟩, -⟩ := h
          simp only [lbfOk, Bool.and_eq_true, decide_eq_true_eq] at hok
          exact ⟨_, rfl, hok.1.1.1, hok.1.1.2, hok.1.2, hok.2, _, rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- The leaves of the initializer of an integer (§6.7.9p11): one, of the
expression. -/
theorem lobj_int {ec : String → Option Int} {E : TypeEnv} {B : LBits}
    {ok : CType → Ast.Expr → Bool} {k : IntKind} :
    ∀ {n : Nat} {off : Nat} {path : List LStep} {i : Ast.Init} {ls : List LLeaf},
    lobj dm ec E B ok n (.int k) off path i = some ls →
      ∀ l ∈ ls, l.pk = none ∧ l.cv = none ∧ l.ty = .int k ∧ l.path = path
  | 0, _, _, _, _, h => by simp [lobj] at h
  | n + 1, off, path, i, ls, h => by
    cases i with
    | expr x =>
      simp only [lobj, lstrOf] at h
      cases hx : ok (.int k) x <;>
        simp only [hx, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Option.some.injEq] at h
      subst h
      intro l hl
      rw [List.mem_singleton.1 hl]
      exact ⟨rfl, rfl, rfl, rfl⟩
    | list items b =>
      rcases items with _ | ⟨⟨desig, i'⟩, _ | ⟨it2, rest⟩⟩
      · simp [lobj, lstrOf] at h
      · rcases desig with _ | ⟨d, ds⟩
        · simp only [lobj, lstrOf] at h
          exact lobj_int h
        · simp [lobj, lstrOf] at h
      · simp [lobj, lstrOf] at h

/-- No list initializes an integer with designators (§6.7.9p6, p7). -/
theorem llist_int {ec : String → Option Int} {E : TypeEnv} {B : LBits}
    {ok : CType → Ast.Expr → Bool} {k : IntKind} {n : Nat} {off : Nat} {path : List LStep}
    {items : List Ast.InitItem} {braced first : Bool} {ls : List LLeaf}
    {rest : List Ast.InitItem}
    (h : llist dm ec E B ok n (.int k) off path items braced first = some (ls, rest)) :
    ls = [] := by
  cases n with
  | zero => simp [llist] at h
  | succ n =>
    simp only [llist, lcount] at h
    cases n with
    | zero => simp [litems] at h
    | succ n =>
      rcases items with _ | ⟨⟨desig, i⟩, rest0⟩
      · simp only [litems, Option.some.injEq, Prod.mk.injEq] at h
        exact h.1.symm
      simp only [litems] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact h.1.symm
      rcases desig with _ | ⟨d0, ds⟩
      · simp only [ldesig, lfull, Nat.zero_le, decide_true, ↓reduceIte] at h
        split at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact h.1.symm
      · cases d0 <;> simp [ldesig] at h

/-- The leaves of a bit-field (`lfsub`) of the fragment (`BitOk`). -/
theorem bitsOk_of {E : TypeEnv} {B : LBits} {t : CType} {off : Nat} {path : List LStep}
    {i soff : Nat} {sty : CType} {spath : List LStep} {bf : Option (Nat × Nat)} {jj : Nat}
    (hls : lfsub dm E B t off path i = some (soff, sty, spath, bf, jj)) {ls : List LLeaf}
    (hl : ∀ k, sty = .int k → ∀ sl ∈ ls, sl.pk = none ∧ sl.cv = none ∧ sl.ty = .int k ∧
      sl.path = spath) :
    ∀ bit w, bf = some (bit, w) → ∀ sl ∈ ls, sl.pk = none ∧ sl.cv = none ∧
      BitOk dm { sl with bf := bf } := by
  intro bit w hbf sl hsl
  subst hbf
  obtain ⟨k, rfl, h2, h3, h4, h5, o, rfl⟩ := lfsub_bits hls
  obtain ⟨p1, p2, p3, p4⟩ := hl k rfl sl hsl
  refine ⟨p1, p2, fun bit' w' he => ?_⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨k, p3, h2, h3, h4, h5, path, o, p4⟩

theorem initItemsC_succ (hs : PSane dm) (hc : ctx.dm = dm) (ihE : ElabBelow dm σ ctx env K) {lv0 : Expr}
    {n : Nat} (hnK : n < K)
    (ihO : InitObjC dm σ ctx env K lv0 n) (ihL : InitListC dm σ ctx env K lv0 n)
    (ihI : InitItemsC dm σ ctx env K lv0 n) : InitItemsC dm σ ctx env K lv0 (n + 1) := by
  intro m' hm' N t off lv path items braced first idx used count count' unb acc s s' r sls rest ha hag hlv
    hcnt hcc hsur h
  obtain ⟨m, rfl⟩ : ∃ m, m' = m + 1 := ⟨m' - 1, by omega⟩
  have hm : n ≤ m := by omega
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
  rcases hd : ldesig dm σ.ecs σ.tags σ.bits t idx desig with _ | ⟨j, d'⟩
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
          obtain ⟨e1, e2⟩ := elabICE_caseValE hs.sane hv ha.ice.ofEcs hE
          rw [e1] at hD
          simp only [hv0, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at hD
          exact ⟨hD.1.symm, hD.2.symm.trans e2⟩
        · cases hd
      | field f =>
        simp only [ldesig] at hd
        split at hd
        · rename_i k tag
          rcases hfl : lflds σ.tags σ.bits k tag with _ | fs
          · rw [hfl] at hd; cases hd
          rcases hpt : lfpath σ.tags σ.bits fuel k tag f with _ | (_ | ⟨g, path⟩) <;>
            simp only [hfl, hpt, reduceCtorEq] at hd
          obtain ⟨j0, hj0, he⟩ := Option.map_eq_some_iff.1 hd
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have hfs : s.fields k tag = some (fs.map LFld.toField) := by
            rw [fields_eq, ha.tenv, ha.bits, hfl]; rfl
          have hidx : (fs.map LFld.toField).findIdx? (·.name == g) = some j0 := by
            rw [List.findIdx?_map]
            simpa [Function.comp_def] using hj0
          have hpath : memberPath { s with flex := [] } fuel k tag f = some (g :: path) := by
            rw [memberPath_lfpath, ha.tenv, ha.bits, hpt]
          simp only [get, getThe, MonadStateOf.get, StateT.get, StateT.bind, bind, Except.bind,
            pure, Except.pure] at hD
          rw [hfs] at hD
          simp only [StateT.get, StateT.bind, bind, Except.bind, pure, Except.pure] at hD
          rw [hpath] at hD
          dsimp only at hD
          rw [hidx] at hD
          simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hD
          exact ⟨hD.1.symm, hD.2.symm⟩
        · cases hd
  obtain ⟨rfl, hs1⟩ := hdes
  subst s1
  dsimp only at hK
  -- whether the current object is a union
  have hfo : ∀ (q : Nat × CType × Expr × Option (Nat × Nat) × Nat) (s2 : Elab.St),
      fieldObject t off lv j s = .ok (q, s2) → (∀ e len, t = .array e len → j < len) →
      ∀ soff sty spath bf jj, lfsub dm σ.tags σ.bits t off path j = some (soff, sty, spath, bf, jj) →
      s2 = s ∧ ∃ slv, q = (soff, sty, slv, bf, jj) ∧
      LvAt dm σ ctx env lv0 slv spath ∧ laggOk dm σ.tags N sty = true :=
    fun q s2 hF hj _ _ _ _ _ hsub => sub_ok hs hc ha hag hlv hj hF hsub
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
    split at hsur
    · cases hsur
    rename_i soff sty spath bf jj hls
    obtain ⟨hs2, slv, rfl, hlvS, hagS⟩ :=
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
             omega)) _ _ _ _ _ hls
    subst s2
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
        obtain ⟨e1, L1⟩ := ihL m hm N sty soff slv spath _ false true _ s3 x1 ls rest' ha hagS hlvS hl hL
        have L1' := L1.mark bf (bitsOk_of hls fun k hk sl hsl => by
          subst hk; rw [llist_int hl] at hsl; cases hsl)
        rw [e1] at hK
        have ha3 := ha.keep (L1.keeps hs hc ihE ha)
        obtain ⟨e2, ls3, e3, L2, U2⟩ := ihI m hm N _ off lv path _ _ false (j + 1) _ _ _ _ _ s3 s' r ls2
          rest2 ha3 hag hlv hcnt
          (by first | exact .inl ⟨rfl, .inl ⟨_, rfl⟩⟩ | exact .inl ⟨rfl, .inr rfl⟩ |
            exact .inr ⟨rfl, rfl, _, _, rfl⟩) hI' hK
        refine ⟨e2, ?_⟩
        rw [e3]
        first
          | exact finish_o' ht L1' L2 U2 (fun ⟨_, _, he⟩ => by
              cases he; exact lspan_step hls ((lpaths m).2.1 _ _ _ _ _ _ _ _ hl) (ne_desig hagS hl (by simpa using hd')))
          | exact finish_u' rfl rfl rfl rfl L1' L2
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
        have L1 := ihO m hm N sty soff slv spath _ _ s3 x1 ls ha hagS hlvS hl hO
        have L1' := L1.mark bf (bitsOk_of hls fun k hk => by subst hk; exact lobj_int hl)
        have ha3 := ha.keep (L1.keeps hs hc ihE ha)
        obtain ⟨e2, ls3, e3, L2, U2⟩ := ihI m hm N _ off lv path _ _ false (j + 1) _ _ _ _ _ s3 s' r ls2
          rest2 ha3 hag hlv hcnt
          (by first | exact .inl ⟨rfl, .inl ⟨_, rfl⟩⟩ | exact .inl ⟨rfl, .inr rfl⟩ |
            exact .inr ⟨rfl, rfl, _, _, rfl⟩) hI' hK
        refine ⟨e2, ?_⟩
        rw [e3]
        first
          | exact finish_o' ht L1' L2 U2 (fun ⟨_, _, he⟩ => by
              cases he; exact lspan_step hls ((lpaths m).1 _ _ _ _ _ hl) (ne_obj hagS hl))
          | exact finish_u' rfl rfl rfl rfl L1' L2
      · cases hsur
    | expr x =>
    dsimp only at hK
    obtain ⟨b, s4, hW, hKW⟩ := bind_ok' hK
    clear hK
    by_cases hel : lelide (lok dm σ) (.expr x) sty = true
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
        obtain ⟨l, -, -, hok⟩ := (first_leaf (lelide_str hel) m).2 _ _ _ _ _ _ _ _ hl (by omega)
        have hb : b = false ∧ s4 = s := by
          clear hKW
          split at hW
          · rcases hx : asString x with _ | p
            · simp only [hx, Option.isSome_none, pure, StateT.pure, Except.pure, Except.ok.injEq,
                Prod.mk.injEq] at hW
              exact ⟨hW.1.symm, hW.2.symm⟩
            · rw [asString_eq, lelide_str hel] at hx
              cases hx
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
            obtain ⟨cl, hcl⟩ := Option.isSome_iff_exists.1 (lok_qty hok)
            refine ⟨?_, hW.2.symm⟩
            rw [← hW.1, elab_vt hs hc ihE ha hcl hnK hE hR]
            simp only [lelide, Bool.and_eq_true, Bool.not_eq_true'] at hel
            simp only [beq_eq_false_iff_ne, ne_eq]
            intro hv
            rw [(lok_comp hcl).2 hv] at hel
            cases hel.2
          · rename_i h1 h2 h3
            exfalso
            cases sty with
            | array e l => cases e <;> first | exact h1 _ _ rfl | exact h2 _ _ rfl | skip
            | composite => exact h3 _ _ rfl
            | _ => simp [lelide] at hel
        obtain ⟨rfl, rfl⟩ := hb
        simp only [Bool.false_eq_true, ↓reduceIte] at hKW
        obtain ⟨x1, s3, hL, hK⟩ := sbind_ok' hKW
        obtain ⟨e1, L1⟩ := ihL m hm N sty soff slv spath _ false false _ s3 x1 ls rest' ha hagS hlvS hl hL
        have L1' := L1.mark bf (bitsOk_of hls fun k hk => by subst hk; simp [lelide] at hel)
        rw [e1] at hK
        simp only [hlen, ↓reduceIte] at hK
        have ha3 := ha.keep (L1.keeps hs hc ihE ha)
        obtain ⟨e2, ls3, e3, L2, U2⟩ := ihI m hm N _ off lv path _ _ false (j + 1) _ _ _ _ _ s3 s' r ls2
          rest2 ha3 hag hlv hcnt
          (by first | exact .inl ⟨rfl, .inl ⟨_, rfl⟩⟩ | exact .inl ⟨rfl, .inr rfl⟩ |
            exact .inr ⟨rfl, rfl, _, _, rfl⟩) hI' hK
        refine ⟨e2, ?_⟩
        rw [e3]
        first
          | exact finish_o' ht L1' L2 U2 (fun ⟨_, _, he⟩ => by
              cases he; exact lspan_step hls ((lpaths m).2.1 _ _ _ _ _ _ _ _ hl) (ne_elide hagS hl (by omega)))
          | exact finish_u' rfl rfl rfl rfl L1' L2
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
          · have hokw := hag.2 _ _ rfl
            obtain ⟨cl, hcl⟩ := Option.isSome_iff_exists.1 (lok_qty hokw)
            simp only [get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, bind,
              StateT.bind, Except.bind, pure, Except.pure, StateT.pure] at hW
            split at hW
            · cases hW
            rename_i v0s hE
            split at hW
            · cases hW
            rename_i vs hR
            simp only [Except.ok.injEq, Prod.mk.injEq] at hW
            refine ⟨?_, hW.2.symm⟩
            rw [← hW.1, elab_vt hs hc ihE ha hcl hnK hE hR]
            simpa using (lok_comp hcl).1 hokw
          · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hW
            exact ⟨hW.1.symm, hW.2.symm⟩
        obtain ⟨rfl, rfl⟩ := hb
        simp only [↓reduceIte] at hKW
        obtain ⟨x1, s3, hO, hK⟩ := sbind_ok' hKW
        obtain ⟨⟨ls2, rest2⟩, hI', he⟩ := Option.map_eq_some_iff.1 hsur
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have L1 := ihO m hm N sty soff slv spath _ _ s3 x1 ls ha hagS hlvS hl hO
        have L1' := L1.mark bf (bitsOk_of hls fun k hk => by subst hk; exact lobj_int hl)
        have ha3 := ha.keep (L1.keeps hs hc ihE ha)
        obtain ⟨e2, ls3, e3, L2, U2⟩ := ihI m hm N _ off lv path _ _ false (j + 1) _ _ _ _ _ s3 s' r ls2
          rest2 ha3 hag hlv hcnt
          (by first | exact .inl ⟨rfl, .inl ⟨_, rfl⟩⟩ | exact .inl ⟨rfl, .inr rfl⟩ |
            exact .inr ⟨rfl, rfl, _, _, rfl⟩) hI' hK
        refine ⟨e2, ?_⟩
        rw [e3]
        first
          | exact finish_o' ht L1' L2 U2 (fun ⟨_, _, he⟩ => by
              cases he; exact lspan_step hls ((lpaths m).1 _ _ _ _ _ hl) (ne_obj hagS hl))
          | exact finish_u' rfl rfl rfl rfl L1' L2
      · cases hsur

theorem initListC_succ {lv0 : Expr} {n : Nat} (ihI : InitItemsC dm σ ctx env K lv0 n) :
    InitListC dm σ ctx env K lv0 (n + 1) := by
  intro m' hm' N t off lv path items braced first s s' r sls rest ha hag hlv hsur h
  obtain ⟨m, rfl⟩ : ∃ m, m' = m + 1 := ⟨m' - 1, by omega⟩
  have hm : n ≤ m := by omega
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := by
    cases N with
    | zero => simp [laggOk] at hag
    | succ N => exact ⟨N, rfl⟩
  simp only [llist] at hsur
  rcases hcnt : lcount σ.tags σ.bits t with _ | c
  · rw [hcnt] at hsur; cases hsur
  rw [hcnt] at hsur
  dsimp only at hsur
  rw [initList.eq_def] at h
  dsimp only at h
  obtain ⟨c', s1, hFC, h⟩ := bind_ok' h
  obtain ⟨hs1, hcc⟩ := fieldCount_ok hFC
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
    rcases hcc c (by rw [ha.tenv, ha.bits]; exact hcnt) with h' | h'
    · exact .inl h'
    · exact .inr h'
  obtain ⟨e1, ls, e2, L, -⟩ := ihI m hm N t off lv path items braced first 0 0 c' c false [] s s' r sls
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
theorem flat_claims (hs : PSane dm) (hc : ctx.dm = dm) (ihE : ElabBelow dm σ ctx env K) (lv0 : Expr) :
    ∀ n, n ≤ K → InitObjC dm σ ctx env K lv0 n ∧ InitListC dm σ ctx env K lv0 n ∧
      InitItemsC dm σ ctx env K lv0 n
  | 0, _ => ⟨by unfold InitObjC; intros; rename_i h; rw [initObject.eq_def] at h; exact absurd h err_ok,
    by unfold InitListC; intros; rename_i h; rw [initList.eq_def] at h; exact absurd h err_ok,
    by unfold InitItemsC; intros; rename_i h; rw [initItems.eq_def] at h; exact absurd h err_ok⟩
  | n + 1, hn =>
    have ih := flat_claims hs hc ihE lv0 n (by omega)
    ⟨initObjC_succ hs hc ihE hn ih.1 ih.2.1, initListC_succ ih.2.2,
      initItemsC_succ hs hc ihE hn ih.1 ih.2.1 ih.2.2⟩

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
        | float => exact hag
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

/-- The core assignment of zero to a scalar (§6.7.9p10). -/
def zassign (z : Nat × CType × Expr) : Expr := .assign z.2.1 z.2.2 (zeroE z.2.1)

/-- A loop of the elaborator that appends the zero stores of the scalars
`G a` for each element `a` of a list. -/
theorem forIn_flat {α : Type} {lv0 : Expr} (G : α → List (Nat × CType × List LStep))
    {f : α → List Expr → E (ForInStep (List Expr))} {s : Elab.St} :
    ∀ (l : List α) (out : List Expr) (r : List Expr) (s' : Elab.St),
    (∀ a ∈ l, ∀ out y s2, f a out s = .ok (y, s2) → s2 = s ∧
      ∃ Z, SLeaves dm σ ctx env lv0 Z (G a) ∧ y = .yield (out ++ Z.map zassign)) →
    forIn l out f s = .ok (r, s') →
    s' = s ∧ ∃ Z, SLeaves dm σ ctx env lv0 Z (l.flatMap G) ∧ r = out ++ Z.map zassign
  | [], out, r, s', _, h => by
    simp only [List.forIn_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, [], .nil, by simp⟩
  | a :: l, out, r, s', hf, h => by
    simp only [List.forIn_cons, bind, StateT.bind, Except.bind] at h
    cases h1 : f a out s with
    | error e => rw [h1] at h; cases h
    | ok x =>
      obtain ⟨y, s2⟩ := x
      rw [h1] at h
      obtain ⟨rfl, Z1, hZ1, rfl⟩ := hf a (List.mem_cons_self ..) out y s2 h1
      dsimp only at h
      obtain ⟨rfl, Z2, hZ2, rfl⟩ :=
        forIn_flat G l _ r s' (fun a' ha' => hf a' (List.mem_cons_of_mem _ ha')) h
      exact ⟨rfl, Z1 ++ Z2, hZ1.append hZ2, by simp⟩

/-- An object of a type of the fragment that has no bit-fields has no
bytes that hold them (`lruns`). -/
theorem lruns_nil {E : TypeEnv} {s : Elab.St} (hE : s.tenv = E) :
    ∀ {N F n : Nat} {t : CType} {off : Nat} {path : List LStep},
    laggOk dm E N t = true → N ≤ F → hasBitFields s F t = false → lruns dm E n t off path = []
  | 0, _, _, _, _, _, h, _, _ => by simp [laggOk] at h
  | _ + 1, _, 0, _, _, _, _, _, _ => by simp [lruns]
  | N + 1, F, n + 1, .array e len, off, path, h, hF, hb => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    simp only [laggOk, Bool.and_eq_true] at h
    simp only [hasBitFields] at hb
    simp only [lruns, List.flatMap_eq_nil_iff]
    intro i _
    exact lruns_nil hE h.2 (by omega) hb
  | N + 1, F, n + 1, .composite k tag, off, path, h, hF, hb => by
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    simp only [hasBitFields, hE] at hb
    simp only [lruns]
    split
    · rename_i ci hci
      rw [hci] at hb
      obtain ⟨-, hmem⟩ := laggOk_mem h hci
      simp only [List.any_eq_false, Bool.or_eq_true, not_or, Bool.not_eq_true] at hb
      rw [List.flatMap_eq_nil_iff]
      intro m hm
      obtain ⟨h1, h2⟩ := hb m hm
      split
      · simp only [h1]
        exact lruns_nil hE (hmem m hm) (by omega) h2
      · rfl
    · rfl
  | N + 1, F, n + 1, .int _, _, _, _, _, _ | N + 1, F, n + 1, .pointer .., _, _, _, _, _
  | N + 1, F, n + 1, .void, _, _, _, _, _ | N + 1, F, n + 1, .float _, _, _, _, _, _
  | N + 1, F, n + 1, .function .., _, _, _, _, _ => by simp [lruns]

/-- The bytes of a member of the core type that holds bit-fields, each
an `unsigned char` (§6.2.6.1p4). -/
theorem SLeaves.runBytes {s : Elab.St} (hs : PSane dm) (hc : ctx.dm = dm) (ha : PAgrees dm σ s ctx env)
    {lv0 mlv : Expr} {path : List LStep} {off o len : Nat}
    (hlv : LvAt dm σ ctx env lv0 mlv (path ++ [.mem o]))
    (hlen : (len : Int) ≤ dm.maxValue (pdKind dm)) :
    ∀ L : List Nat, (∀ i ∈ L, i < len) →
    SLeaves dm σ ctx env lv0 (L.map fun i => (off + o + i, .int .uchar, elemLv dm (.int .uchar) mlv i))
      (L.map fun i => (off + o + i, .int .uchar, path ++ [.mem o, .elem (.int .uchar) i]))
  | [], _ => .nil
  | i :: L, hL => by
    have hi := hL i (List.mem_cons_self ..)
    refine .cons rfl rfl ?_ rfl (SLeaves.runBytes hs hc ha hlv hlen L fun j hj =>
      hL j (List.mem_cons_of_mem _ hj))
    have := LvAt.elem hs hc ha.ctenv ha.pos hlv (elem := .int .uchar) rfl (j := i) (by omega)
    simpa using this

/-- A member of a structure or union of `laggOk`, at its offset
(§6.7.2.1p15, p16). -/
theorem memberOffset_mem {s : Elab.St} {N : Nat} {k : CompositeKind} {tag : String}
    {ci : CompositeInfo} {m : Member} (ha : PAgrees dm σ s ctx env)
    (hag : laggOk dm σ.tags (N + 1) (.composite k tag) = true) (hci : σ.tags.find? k tag = some ci)
    (hm : m ∈ ci.decl.members) : ∃ o, memberOffset? σ.tags k tag m.name = some (o, m.ty) := by
  have hlen : ci.offsets.length = ci.decl.members.length := by
    cases k with
    | struct => exact (ha.lay tag ci hci).1
    | union => exact (laggOk_union hag hci).1
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
  have hlt : i < ci.offsets.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.1 hi).1
  exact ⟨_, memberOffset_get ha hag hci hi (List.getElem?_eq_getElem hlt)⟩

/-- The bytes that hold bit-fields, which the elaborator zeroes
(`Elab.bitZero`), are those of the surface semantics (`lruns`). -/
theorem bitZero_ok (hs : PSane dm) (hc : ctx.dm = dm) {lv0 : Expr} :
    ∀ (n N : Nat) (t : CType) (off : Nat) (lv : Expr) (path : List LStep) (s s' : Elab.St)
      (r : List Expr),
    PAgrees dm σ s ctx env → laggOk dm σ.tags N t = true → N ≤ fuel →
    LvAt dm σ ctx env lv0 lv path → bitZero n t lv s = .ok (r, s') →
    s' = s ∧ ∃ Z, SLeaves dm σ ctx env lv0 Z (lruns dm σ.tags n t off path) ∧
      r = Z.map zassign
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, h => by rw [bitZero] at h; exact absurd h err_ok
  | n + 1, N, t, off, lv, path, s, s', r, ha, hag, hN, hlv, h => by
    rw [bitZero] at h
    have h := get_bind_ok h
    by_cases hb : hasBitFields s fuel t = false
    · simp only [hb, Bool.not_false, ↓reduceIte, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, [], by rw [lruns_nil ha.tenv hag hN hb]; exact .nil, rfl⟩
    have hb' : hasBitFields s fuel t = true := by simpa using hb
    simp only [hb', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by have := laggOk_pos hag; omega⟩
    cases t with
    | array e len =>
      simp only [laggOk, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hag
      obtain ⟨⟨-, hlen⟩, hagE⟩ := hag
      dsimp only at h
      obtain ⟨per, s1, hper, h⟩ := sbind_ok' h
      obtain ⟨rfl, -⟩ := bitZero_ok (lv0 := elemLv s.dm e lv 0) hs hc n N e off _ [] s s1 per ha
        hagE (by omega) LvAt.nil hper
      split at h
      · exact absurd h err_ok
      obtain ⟨out, s2, hF, h⟩ := sbind_ok' h
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := forIn_flat (lv0 := lv0) (fun i => lruns dm σ.tags n e (off + i * szOf dm σ.tags e)
        (path ++ [.elem e i])) (List.range len) [] out s2 (fun i hi out y s3 hf => by
          rw [List.mem_range] at hi
          obtain ⟨x, s4, hx, hf⟩ := sbind_ok' hf
          rw [ha.dm] at hx
          obtain ⟨rfl, Z, hZ, rfl⟩ := bitZero_ok hs hc n N e (off + i * szOf dm σ.tags e) _ _ _ s4
            x ha hagE (by omega) (LvAt.elem hs hc ha.ctenv ha.pos hlv (laggOk_obj hagE) (by omega))
            hx
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
          exact ⟨hf.2.symm, Z, hZ, by rw [← hf.1]⟩) hF
      obtain ⟨rfl, Z, hZ, rfl⟩ := this
      exact ⟨rfl, Z, by simpa [lruns] using hZ, by simp⟩
    | composite k tag =>
      dsimp only at h
      rw [ha.tenv] at h
      simp only [lruns]
      rcases hci : σ.tags.find? k tag with _ | ci <;> simp only [hci] at h
      · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, [], .nil, rfl⟩
      · obtain ⟨-, hmem⟩ := laggOk_mem hag hci
        obtain ⟨out, s2, hF, h⟩ := sbind_ok' h
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := forIn_flat (lv0 := lv0) (fun m =>
          match memberOffset? σ.tags k tag m.name with
          | some (o, _) =>
            match isRunMember m.name, m.ty with
            | true, .array _ len => (List.range len).map fun i =>
              (off + o + i, .int .uchar, path ++ [.mem o, .elem (.int .uchar) i])
            | _, _ => lruns dm σ.tags n m.ty (off + o) (path ++ [.mem o])
          | none => []) ci.decl.members [] out s2 (fun m hm out y s3 hf => by
            obtain ⟨o, hmo⟩ := memberOffset_mem ha hag hci hm
            have hlvm := LvAt.mem hc ha.ctenv hlv hmo
            have hagm := hmem m hm
            simp only [hmo]
            generalize hT : m.ty = T at hf ⊢
            rw [hT] at hagm
            rcases hr : isRunMember m.name with _ | _ <;> cases T <;>
              simp only [hr] at hf ⊢
            all_goals first
              | (obtain ⟨x, s4, hx, hf⟩ := sbind_ok' hf
                 obtain ⟨rfl, Z, hZ, rfl⟩ := bitZero_ok hs hc n N _ (off + o) _ _ _ s4 x ha hagm
                   (by omega) hlvm hx
                 simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
                 exact ⟨hf.2.symm, Z, hZ, by rw [← hf.1]⟩)
              | (simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
                 obtain ⟨rfl, rfl⟩ := hf
                 rename_i e len
                 cases N with
                 | zero => simp [laggOk] at hagm
                 | succ N =>
                 simp only [laggOk, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hagm
                 refine ⟨rfl, _, SLeaves.runBytes hs hc ha (off := off) hlvm hagm.1.2 (List.range len)
                   fun i hi => List.mem_range.1 hi, ?_⟩
                 rw [ha.dm]
                 simp [zassign, zeroE])) hF
        obtain ⟨rfl, Z, hZ, rfl⟩ := this
        exact ⟨rfl, Z, hZ, by simp⟩
    | _ =>
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, [], by simp [lruns]; exact .nil, rfl⟩

/-- The core store of a leaf (`Elab.autoStores`): an assignment, for a
bit-field `bfStoreExpr` through the scratch object `core`
(§6.7.2.1p10). -/
def leafStore (dm : DataModel) (core : Ident) (l : Leaf) : Expr :=
  match l.bits, l.ty with
  | some (bit, w), .int k => bfStoreExpr dm l.lv core l.val bit w k
  | _, _ => .assign l.ty l.lv l.val

/-- `leafStore` for a leaf of an object that is volatile if `vol` (`setStore`); none of a
volatile one is of a bit-field (`linitVOk`). -/
def leafStoreV (dm : DataModel) (vol : Bool) (core : Ident) (l : Leaf) : Expr :=
  if vol then setStore l.ty true l.lv l.val else leafStore dm core l

/-- The elaborator on the store of a leaf of a bit-field (`Elab.bitAssign`)
whose lvalue has no side effects: `bfStoreExpr`. -/
theorem assignEV_bits {s : Elab.St} {lv val : Expr} {bit w : Nat} {k : IntKind} {core : Ident}
    {qt : QType} {st : Bool} (hd : s.dm = dm) (hfree : fixedLv lv = true)
    (hsc : s.ids.findSome? (·.lookup scratchName) = some (.var core qt st)) :
    assignEV { e := lv, t := .int k, lv := true, volatile := false, bits := some (bit, w) } val .none placeName s =
      .ok ({ e := bfStoreExpr dm lv core val bit w k, t := .int (bitKind dm k w) }, s) := by
  unfold assignEV bitPlace
  simp only [Option.isSome_some, ↓reduceIte, show (LvWay.none == LvWay.after || LvWay.none == LvWay.before) = false from rfl,
    Bool.false_and, Bool.false_eq_true]
  unfold bitAssign
  simp [hfree, hd, scratchVar, lookupId, hsc, bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
    Except.bind, bfStoreExpr, bfStored, bfScratch, bitStores_eq]

theorem foldl_cons_if {α β : Type} (p : α → Bool) (f : α → β) : ∀ (l : List α) (acc : List β),
    l.foldl (fun b a => if p a = true then f a :: b else b) acc = ((l.filter p).map f).reverse ++ acc
  | [], acc => by simp
  | a :: l, acc => by cases h : p a <;> simp [h, foldl_cons_if p f l]

/-- The stores of an automatic object that a list initializes
(§6.7.9p10, p17, p19, p21): zero for the bytes that hold bit-fields, and
for each scalar no leaf initializes, then the leaves in order. -/
theorem autoStores_gen (hs : PSane dm) (hc : ctx.dm = dm) {lv0 : Expr} {N : Nat} {t : CType}
    {c' : Qual} {used : Nat} {leaves : List Leaf} {sls : List LLeaf} {s s' : Elab.St}
    {r : List Expr × CType} {pk : Nat → CType → Nat} {core : Ident} (ha : PAgrees dm σ s ctx env)
    (hag : laggOk dm σ.tags N t = true) (hN : N ≤ fuel)
    (hagg : (∃ e len, t = .array e len) ∨ (∃ k tag, t = .composite k tag))
    (hbit : ∀ l ∈ leaves, ∀ bit w, l.bits = some (bit, w) → l.pick = none ∧
      (∃ k, l.ty = .int k ∧ bit % 8 + w ≤ dm.width .ullong) ∧
      fixedLv l.lv = true ∧ ∃ qt st, s.ids.findSome? (·.lookup scratchName) = some (.var core qt st))
    (hcons : ∀ l ∈ leaves, ∀ l' ∈ leaves, ∀ j j', l.pick = some j → l'.pick = some j' →
      l.off = l'.off → l.ty = l'.ty → j = j')
    (hpk : ∀ o u j, (∃ l ∈ leaves, l.pick = some j ∧ l.off = o ∧ l.ty = u) → pk o u = j)
    (hpk0 : ∀ o u, (∀ l ∈ leaves, ∀ j, l.pick = some j → l.off = o → l.ty = u → False) →
      pk o u = 0)
    (hvals3 : (leaves.filter fun l => l.pick.isNone).map (fun l => (l.off, l.ty, l.bits)) =
      (sls.filter fun l => l.pk.isNone).map fun l => (l.off, l.ty, l.bf))
    (hsa : ∀ l ∈ leaves, l.pick = none → (sizeAlign dm σ.tags l.ty).isSome = true)
    (hwh : ∀ l ∈ leaves, l.pick = none → l.ty ≠ t)
    (hvl : c'.volatile = true → ∀ l ∈ leaves, l.pick = none → l.bits = none ∧ volSet l.ty = true)
    (hvz : c'.volatile = true → ∀ z ∈ (lscalars dm σ.tags pk lfuel t 0 []).filter
      (fun z => !lcovers dm σ.tags sls z.1 z.2.1), volSet z.2.1 = true)
    (h : autoStores { ty := t, const := c'.const, volatile := c'.volatile } lv0 leaves used s = .ok (r, s')) :
    s' = s ∧ r.2 = t ∧ ∃ zb zs, SLeaves dm σ ctx env lv0 zb (lruns dm σ.tags lfuel t 0 []) ∧
      SLeaves dm σ ctx env lv0 zs ((lscalars dm σ.tags pk lfuel t 0 []).filter
      fun z => !lcovers dm σ.tags sls z.1 z.2.1) ∧
      r.1 = zb.map (fun z => Expr.assign z.2.1 z.2.2 (zeroE z.2.1)) ++
        zs.map (fun z => setStore z.2.1 c'.volatile z.2.2 (zeroE z.2.1)) ++
        (leaves.filter fun l => l.pick.isNone).map (leafStoreV dm c'.volatile core) := by
  have hvals : (leaves.filter fun l => l.pick.isNone).map (fun l => (l.off, l.ty)) =
      (sls.filter fun l => l.pk.isNone).map fun l => (l.off, l.ty) := by
    have := congrArg (List.map fun p : Nat × CType × Option (Nat × Nat) => (p.1, p.2.1)) hvals3
    simpa [List.map_map, Function.comp_def] using this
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
    obtain ⟨hl1, hl2⟩ := List.mem_filter.1 hl'
    have := hwh l hl1 (by simpa using hl2)
    simp [this]
  rcases hagg with ⟨e, len, rfl⟩ | ⟨k, tag, rfl⟩ <;>
    simp only [hct, hw, Bool.not_false, Bool.and_true, ↓reduceIte] at h
  all_goals
    obtain ⟨zb, sB, hB, h⟩ := bind_ok' h
    obtain ⟨rfl, Zb, hZb, rfl⟩ := bitZero_ok hs hc fuel N _ 0 lv0 [] s1 sB zb ha hag hN LvAt.nil hB
    rw [bind_of (forIn_eq (leaves.filter fun l => l.pick.isNone) []
      (g := fun l cov => if l.bits.isNone = true then (l.off, szOf dm σ.tags l.ty) :: cov else cov)
      ?hc)] at h
    case hc =>
      intro l hl cov
      cases hlb : l.bits with
      | none =>
        simp only [Option.isNone_none, ↓reduceIte, bind, StateT.bind, Except.bind]
        obtain ⟨hl1, hl2⟩ := List.mem_filter.1 hl
        obtain ⟨⟨sz, al⟩, hsal⟩ := Option.isSome_iff_exists.1 (hsa l hl1 (by simpa using hl2))
        rw [sizeOf_eq (n := sz) (a := al) (by rw [ha.dm, ha.tenv]; exact hsal)]
        simp [szOf, hsal, pure, StateT.pure, Except.pure]
      | some b =>
        simp [pure, StateT.pure, Except.pure]
    obtain ⟨zs, s2, hZ, h⟩ := bind_ok' h
    obtain ⟨hs2, hSL⟩ := scalarLeaves_ok hs hc hp fuel N _ 0 lv0 [] sB s2 zs ha hag LvAt.nil hZ
    subst s2
    generalize hcov : List.foldl (fun b a => if a.bits.isNone = true then
      (a.off, szOf dm σ.tags a.ty) :: b else b) [] (leaves.filter fun l => l.pick.isNone) = cov at h
    have hcv : ∀ (o : Nat) (u : CType), (cov.any fun c =>
        decide (c.1 < o + szOf dm σ.tags u) && decide (o < c.1 + c.2)) =
        lcovers dm σ.tags sls o u := by
      intro o u
      rw [← hcov, foldl_cons_if, List.append_nil, List.any_reverse, List.any_map]
      have h4 := congrArg (fun L => (L.filter fun p : Nat × CType × Option (Nat × Nat) =>
        p.2.2.isNone).map fun p => (p.1, szOf dm σ.tags p.2.1)) hvals3
      simp only [List.filter_map, List.map_map, Function.comp_def] at h4
      unfold lcovers
      rw [← List.any_map (f := fun l : Leaf => (l.off, szOf dm σ.tags l.ty))
        (p := fun c => decide (c.1 < o + szOf dm σ.tags u) && decide (o < c.1 + c.2)), h4,
        List.any_map, List.any_filter, List.any_filter]
      simp only [Function.comp_def, Bool.and_assoc]
    rw [bind_of (forIn_eq _ _ (g := fun x out =>
      if (!cov.any fun c => decide (c.1 < x.1 + szOf dm σ.tags x.2.1) && decide (x.1 < c.1 + c.2)) = true
      then out ++ [setStore x.2.1 c'.volatile x.2.2 (zeroE x.2.1)] else out) ?hz)] at h
    case hz =>
      intro x hx out
      have hxsc := hSL.scalar x hx
      rw [bind_of (sizeOf_scalar hxsc sB)]
      have hz : zeroOf x.2.1 sB = .ok (zeroE x.2.1, sB) := by
        clear h hZ hSL hx hcov
        obtain ⟨o, u, e⟩ := x
        dsimp only at hxsc ⊢
        cases u <;> simp only [scalarTy, Bool.false_eq_true] at hxsc <;>
          first | rfl | (rename_i k; cases k <;> first | rfl | cases hxsc)
      have hsz : (sizeAlign sB.dm sB.tenv x.2.1).elim 0 (·.1) = szOf dm σ.tags x.2.1 := by
        rw [ha.dm, ha.tenv]; simp only [szOf]; cases sizeAlign dm σ.tags x.2.1 <;> rfl
      rw [hsz]
      split
      · rename_i hnc
        have hvx : c'.volatile = true → volSet x.2.1 = true := fun hv => by
          have hm := List.mem_map_of_mem (f := fun z : Nat × CType × Expr => (z.1, z.2.1)) hx
          rw [hSL.map_eq] at hm
          obtain ⟨w, hw, e⟩ := List.mem_map.1 hm
          simp only [Prod.mk.injEq] at e
          rw [← e.2]
          refine hvz hv w (List.mem_filter.2 ⟨hw, ?_⟩)
          rw [hcv] at hnc
          rw [e.1, e.2]; exact hnc
        rw [bind_of hz, bind_of (bind_of (assignEV_init hvx sB))]
        rfl
      · rfl
    rw [bind_of (forIn_eq _ _ (g := fun l out => out ++ [leafStoreV dm c'.volatile core l]) ?hl)] at h
    case hl =>
      intro l hl out
      cases hlb : l.bits with
      | none =>
        simp only [bind, StateT.bind, Except.bind]
        obtain ⟨hl1, hl2⟩ := List.mem_filter.1 hl
        rw [assignEV_init fun hv => (hvl hv l hl1 (by simpa using hl2)).2]
        cases c'.volatile <;> simp [leafStoreV, leafStore, hlb, pure, StateT.pure, Except.pure]
      | some b =>
        obtain ⟨bit, w⟩ := b
        obtain ⟨-, ⟨k, hk, -⟩, hfree, qt, st, hscr⟩ :=
          hbit l (List.mem_filter.1 hl).1 bit w hlb
        obtain ⟨hl1, hl2⟩ := List.mem_filter.1 hl
        have hnv : c'.volatile = false := by
          rcases hv : c'.volatile with _ | _
          · rfl
          · rw [(hvl hv l hl1 (by simpa using hl2)).1] at hlb; cases hlb
        simp only [bind, StateT.bind, Except.bind, hk, hnv]
        rw [assignEV_bits ha.dm hfree hscr]
        simp [leafStoreV, leafStore, hlb, hk, pure, StateT.pure, Except.pure]
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, rfl, Zb, zs.filter fun x => !cov.any fun c =>
      decide (c.1 < x.1 + szOf dm σ.tags x.2.1) && decide (x.1 < c.1 + c.2), hZb, ?_, ?_⟩
    · have e : (fun z : Nat × CType × List LStep => !lcovers dm σ.tags sls z.1 z.2.1) =
          fun w => !cov.any fun c =>
            decide (c.1 < w.1 + szOf dm σ.tags w.2.1) && decide (w.1 < c.1 + c.2) := by
        funext w; rw [hcv]
      rw [e, show lfuel = fuel from rfl]
      exact hSL.filter fun o u => !cov.any fun c =>
        decide (c.1 < o + szOf dm σ.tags u) && decide (o < c.1 + c.2)
    · rw [foldl_append_map (leafStoreV dm c'.volatile core), foldl_filter_map]
      simp [zassign]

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
    (h : Leaves dm σ ctx env K lv0 s ls sls s') (hok : lpkOk sls = true) :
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

/-! ## Initializers that a later one overrides (§6.7.9p19) -/

/-- What `linside` reads of a leaf of the elaborator. -/
def leafKey (l : Leaf) : LLeaf := ⟨l.off, l.ty, [], .ident "", none, l.pick, l.bits⟩

/-- `lover1` on the leaves of the elaborator. -/
def eover1 (dm : DataModel) (E : TypeEnv) (acc : List Leaf) (l : Leaf) : List Leaf :=
  match l.pick with
  | some j =>
    if acc.any fun x => (leafKey x).pk.any (· != j) && decide ((leafKey x).off = l.off) && decide ((leafKey x).ty = l.ty) then
      acc.filter (fun x => !linside dm E l.off l.ty (leafKey x)) ++ [l]
    else acc ++ [l]
  | none => acc ++ [l]

/-- `lover` on the leaves of the elaborator (§6.7.9p19). -/
def eover (dm : DataModel) (E : TypeEnv) (ls : List Leaf) : List Leaf := ls.foldl (eover1 dm E) []

/-- The marks as `resolveUnions` keeps them: the member of each union, the
last first. -/
def picksOf (ls : List Leaf) (ps : Picks) : Picks :=
  ls.foldl (fun ps l => match l.pick with
    | some j => ((l.off, l.ty), j) :: ps.filter (·.1 != (l.off, l.ty))
    | none => ps) ps

theorem picksOf_append (a b : List Leaf) (ps : Picks) :
    picksOf (a ++ b) ps = picksOf b (picksOf a ps) := by simp [picksOf]

theorem picksOf_filter {Q : Leaf → Bool} {q : Nat × CType → Bool}
    (h : ∀ l : Leaf, l.pick.isSome = true → Q l = q (l.off, l.ty)) :
    ∀ (ls : List Leaf) (ps : Picks),
      picksOf (ls.filter Q) (ps.filter fun p => q p.1) = (picksOf ls ps).filter fun p => q p.1
  | [], _ => rfl
  | l :: ls, ps => by
    rcases hp : l.pick with _ | j
    · have e : picksOf (l :: ls) ps = picksOf ls ps := by simp [picksOf, hp]
      rw [e, ← picksOf_filter h ls ps]
      by_cases hQ : Q l = true
      · simp [hQ, picksOf, hp]
      · simp [hQ]
    · have hq := h l (by simp [hp])
      have e : picksOf (l :: ls) ps =
          picksOf ls (((l.off, l.ty), j) :: ps.filter (·.1 != (l.off, l.ty))) := by simp [picksOf, hp]
      rw [e, ← picksOf_filter h ls]
      by_cases hQ : Q l = true
      · rw [hq] at hQ
        have : (ls.filter Q) = ls.filter Q := rfl
        simp only [List.filter_cons, hq, hQ, ↓reduceIte]
        simp only [picksOf, List.foldl_cons, hp, List.filter_filter]
        congr 2
        apply List.filter_congr
        intro x _; exact Bool.and_comm _ _
      · rw [hq] at hQ
        simp only [List.filter_cons, hq, hQ, Bool.false_eq_true, ↓reduceIte, List.filter_filter]
        congr 1
        apply List.filter_congr
        intro x _
        by_cases hx : x.1 = (l.off, l.ty)
        · rw [hx]; simp [hQ]
        · simp [hx]

/-- The marks of the leaves initialize each union through one member. -/
def OnePick (ls : List Leaf) : Prop :=
  ∀ l ∈ ls, ∀ l' ∈ ls, ∀ j j', l.pick = some j → l'.pick = some j' → l.off = l'.off → l.ty = l'.ty →
    j = j'

theorem OnePick.sub {ls ls' : List Leaf} (h : OnePick ls) (hs : ∀ l ∈ ls', l ∈ ls) : OnePick ls' :=
  fun l hl l' hl' => h l (hs l hl) l' (hs l' hl')

theorem picksOf_lookup {o : Nat} {u : CType} {j : Nat} : ∀ (ls : List Leaf) (ps : Picks),
    (picksOf ls ps).lookup (o, u) = some j →
      (∃ l ∈ ls, l.pick = some j ∧ l.off = o ∧ l.ty = u) ∨
        ((∀ l ∈ ls, l.pick.isSome = true → ¬ (l.off = o ∧ l.ty = u)) ∧ ps.lookup (o, u) = some j)
  | [], ps, h => .inr ⟨by simp, h⟩
  | l :: ls, ps, h => by
    have h' : (picksOf ls (picksOf [l] ps)).lookup (o, u) = some j := h
    rcases picksOf_lookup ls _ h' with ⟨x, hx, e⟩ | ⟨hn, e⟩
    · exact .inl ⟨x, List.mem_cons_of_mem _ hx, e⟩
    · rcases hp : l.pick with _ | j'
      · simp only [picksOf, List.foldl_cons, List.foldl_nil, hp] at e
        refine .inr ⟨fun x hx hs => ?_, e⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · rw [hp] at hs; cases hs
        · exact hn x hx hs
      · simp only [picksOf, List.foldl_cons, List.foldl_nil, hp] at e
        rw [lookup_upd] at e
        split at e
        · rename_i hb
          simp only [beq_iff_eq, Prod.mk.injEq] at hb
          cases e
          exact .inl ⟨l, List.mem_cons_self .., hp, hb.1.symm, hb.2.symm⟩
        · rename_i hb
          simp only [beq_iff_eq, Prod.mk.injEq] at hb
          refine .inr ⟨fun x hx hs => ?_, e⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · exact fun ⟨e1, e2⟩ => hb ⟨e1.symm, e2.symm⟩
          · exact hn x hx hs

theorem picksOf_none {o : Nat} {u : CType} : ∀ (ls : List Leaf) (ps : Picks),
    (picksOf ls ps).lookup (o, u) = none →
      ∀ l ∈ ls, l.pick.isSome = true → ¬ (l.off = o ∧ l.ty = u)
  | [], _, _, _, hl, _ => by cases hl
  | l :: ls, ps, h, x, hx, hs => by
    have h' : (picksOf ls (picksOf [l] ps)).lookup (o, u) = none := h
    have ih := picksOf_none ls _ h'
    rcases List.mem_cons.1 hx with rfl | hx
    · rintro ⟨rfl, rfl⟩
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hs
      have hn : ∀ (ls : List Leaf) (ps : Picks) a, (ps.lookup a).isSome = true →
          ((picksOf ls ps).lookup a).isSome = true := by
        intro ls
        induction ls with
        | nil => intro ps a h; exact h
        | cons y ls ih2 =>
          intro ps a h
          show ((picksOf ls (picksOf [y] ps)).lookup a).isSome = true
          refine ih2 _ a ?_
          rcases hy : y.pick with _ | jy
          · simpa [picksOf, hy] using h
          · simp only [picksOf, List.foldl_cons, List.foldl_nil, hy]
            rw [lookup_upd]
            split
            · rfl
            · exact h
      have := hn ls (picksOf [x] ps) (x.off, x.ty) (by
        simp [picksOf, hj])
      rw [h'] at this; cases this
    · exact ih x hx hs

theorem forIn_arr_filter {out : Array Leaf} {sA s2 : Elab.St} {r : Array Leaf} (p : Leaf → Bool)
    {f : Leaf → Array Leaf → E (ForInStep (Array Leaf))}
    (hf : ∀ a b s y s', f a b s = .ok (y, s') → s' = s ∧ (s = sA →
      y = .yield (if p a then b.push a else b)))
    (h : forIn out #[] f sA = .ok (r, s2)) : s2 = sA ∧ r.toList = out.toList.filter p := by
  rw [← Array.forIn_toList] at h
  have := forIn_rel (fun pre (b : Array Leaf) s1 => s1 = sA ∧ b.toList = pre.filter p)
    out.toList [] #[] sA s2 r (fun a _ pre b1 s1 y s2 hR hf1 => by
      obtain ⟨rfl, h1⟩ := hR
      obtain ⟨rfl, h2⟩ := hf a b1 _ y s2 hf1
      refine ⟨_, h2 rfl, rfl, ?_⟩
      by_cases hp : p a = true <;> simp [hp, h1]) ⟨rfl, rfl⟩ h
  simpa using this

set_option maxHeartbeats 800000 in
/-- `resolveUnions` leaves the leaves that are not overridden
(§6.7.9p19), and the marks of those. -/
theorem resolveUnions_over {leaves : List Leaf} {s s' : Elab.St} {r : List Leaf × Picks}
    (h : resolveUnions leaves s = .ok (r, s')) :
    s' = s ∧ r = ((eover s.dm s.tenv leaves).filter (·.pick.isNone), picksOf (eover s.dm s.tenv leaves) []) ∧
      OnePick (eover s.dm s.tenv leaves) := by
  unfold resolveUnions at h
  obtain ⟨⟨⟨out, picks⟩, s1⟩, h1, h3⟩ := bind_ok.1 h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  have := forIn_rel (fun pre (b : Array Leaf × Picks) s1 => s1 = s ∧
      b.1.toList = (eover s.dm s.tenv pre).filter (·.pick.isNone) ∧
      b.2 = picksOf (eover s.dm s.tenv pre) [] ∧ OnePick (eover s.dm s.tenv pre))
      leaves [] _ s _ _
    (fun l hl pre b1 s1 y s2 hR hf => by
      obtain ⟨rfl, ho, h2, hC⟩ := hR
      have hsn : eover s1.dm s1.tenv (pre ++ [l]) = eover1 s1.dm s1.tenv (eover s1.dm s1.tenv pre) l := by
        simp [eover]
      rw [hsn]
      generalize eover s1.dm s1.tenv pre = acc at ho h2 hC ⊢
      rcases hpl : l.pick with _ | j
      · rw [hpl] at hf
        dsimp only at hf
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        have he : eover1 s1.dm s1.tenv acc l = acc ++ [l] := by simp [eover1, hpl]
        rw [he]
        refine ⟨_, rfl, rfl, by simp [ho, hpl], by simp [h2, picksOf, hpl], ?_⟩
        intro x hx x' hx' i i' hi hi' e1 e2
        rcases List.mem_append.1 hx with hx | hx
        · rcases List.mem_append.1 hx' with hx' | hx'
          · exact hC x hx x' hx' i i' hi hi' e1 e2
          · rw [List.mem_singleton.1 hx', hpl] at hi'; cases hi'
        · rw [List.mem_singleton.1 hx, hpl] at hi; cases hi
      · rw [hpl] at hf
        dsimp only at hf
        -- without another member before
        have same : (∀ x ∈ acc, ∀ i, x.pick = some i → x.off = l.off → x.ty = l.ty → i = j) →
            eover1 s1.dm s1.tenv acc l = acc ++ [l] ∧ OnePick (acc ++ [l]) := by
          intro hs
          refine ⟨?_, ?_⟩
          · have : (acc.any fun x => (leafKey x).pk.any (· != j) && decide ((leafKey x).off = l.off) &&
                decide ((leafKey x).ty = l.ty)) = false := by
              rw [List.any_eq_false]
              intro x hx hb
              simp only [leafKey, Bool.and_eq_true, Option.any_eq_true, bne_iff_ne,
                ne_eq] at hb
              obtain ⟨⟨⟨i, hi, hne⟩, e1⟩, e2⟩ := hb
              exact hne (hs x hx i hi (of_decide_eq_true e1) (of_decide_eq_true e2))
            simp only [eover1, hpl, this, Bool.false_eq_true, ↓reduceIte]
          · intro x hx x' hx' i i' hi hi' e1 e2
            rcases List.mem_append.1 hx with ha | ha <;> rcases List.mem_append.1 hx' with hb | hb
            · exact hC x ha x' hb i i' hi hi' e1 e2
            · obtain rfl := List.mem_singleton.1 hb
              rw [hpl] at hi'; cases hi'
              exact hs x ha i hi e1 e2
            · obtain rfl := List.mem_singleton.1 ha
              rw [hpl] at hi; cases hi
              exact (hs x' hb i' hi' e1.symm e2.symm).symm
            · obtain rfl := List.mem_singleton.1 ha
              obtain rfl := List.mem_singleton.1 hb
              rw [hi] at hi'; cases hi'; rfl
        have pk1 : ∀ a : List Leaf, picksOf (a ++ [l]) [] =
            ((l.off, l.ty), j) :: (picksOf a []).filter (·.1 != (l.off, l.ty)) := by
          intro a; simp [picksOf, hpl]
        rcases hj' : List.lookup (l.off, l.ty) b1.2 with _ | j'
        · rw [hj'] at hf
          dsimp only at hf
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl⟩ := hf
          rw [h2] at hj'
          obtain ⟨e1, e2⟩ := same fun x hx i hi o u =>
            absurd ⟨o, u⟩ (picksOf_none acc [] hj' x hx (by simp [hi]))
          rw [e1]
          exact ⟨_, rfl, rfl, by simp [ho, hpl], by rw [pk1, h2], e2⟩
        · rw [hj'] at hf
          dsimp only at hf
          rw [h2] at hj'
          obtain ⟨l0, hl0, f1, f2, f3⟩ : ∃ l0 ∈ acc, l0.pick = some j' ∧ l0.off = l.off ∧ l0.ty = l.ty := by
            rcases picksOf_lookup acc [] hj' with h | ⟨-, h⟩
            · exact h
            · cases h
          by_cases hjj : j' = j
          · subst hjj
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq] at hf
            obtain ⟨rfl, rfl⟩ := hf
            obtain ⟨e1, e2⟩ := same fun x hx i hi o u =>
              hC x hx l0 hl0 i j' hi f1 (o.trans f2.symm) (u.trans f3.symm)
            rw [e1]
            exact ⟨_, rfl, rfl, by simp [ho, hpl], by rw [pk1, h2], e2⟩
          · have hb : (j' != j) = true := by simpa using hjj
            simp only [hb, ↓reduceIte] at hf
            obtain ⟨size, s3, hz, hf⟩ := bind_ok' hf
            obtain ⟨rfl, rfl⟩ := sizeOf_ok hz
            obtain ⟨kept, s4, hk, hf⟩ := bind_ok' hf
            obtain ⟨rfl, hk'⟩ := forIn_arr_filter
              (fun x => !(decide (l.off ≤ (match x.bits with | some (bit, _) => x.off + bit / 8 | none => x.off)) &&
                decide ((match x.bits with
                  | some (bit, w) => x.off + bit / 8 + (bit % 8 + w + 7) / 8
                  | none => x.off + szOf s3.dm s3.tenv x.ty) ≤ l.off + szOf s3.dm s3.tenv l.ty)))
              (fun a b s5 y s6 h => by
                obtain ⟨⟨xo, xs⟩, s7, h5, hy⟩ := bind_ok' h
                have hx : s7 = s5 ∧ (s5 = s3 → xo = (match a.bits with
                      | some (bit, _) => a.off + bit / 8 | none => a.off) ∧
                    xo + xs = (match a.bits with
                      | some (bit, w) => a.off + bit / 8 + (bit % 8 + w + 7) / 8
                      | none => a.off + szOf s3.dm s3.tenv a.ty)) := by
                  unfold Leaf.extent at h5
                  rcases hab : a.bits with _ | ⟨bit, w⟩ <;> rw [hab] at h5 <;> dsimp only at h5
                  · obtain ⟨n, s8, h6, h5⟩ := bind_ok' h5
                    obtain ⟨rfl, rfl⟩ := sizeOf_ok h6
                    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h5
                    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h5
                    exact ⟨rfl, fun e => by subst e; exact ⟨rfl, rfl⟩⟩
                  · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h5
                    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h5
                    exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
                obtain ⟨rfl, hx⟩ := hx
                clear h
                split at hy <;> rename_i hc <;>
                  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hy <;>
                  obtain ⟨rfl, rfl⟩ := hy <;>
                  refine ⟨rfl, fun e => ?_⟩ <;>
                  obtain ⟨g1, g2⟩ := hx e <;>
                  rw [← g1, ← g2]
                · simp only [hc, ↓reduceIte]
                · simp only [hc, Bool.false_eq_true, ↓reduceIte]) hk
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
            obtain ⟨rfl, rfl⟩ := hf
            have he : eover1 s4.dm s4.tenv acc l =
                acc.filter (fun x => !linside s4.dm s4.tenv l.off l.ty (leafKey x)) ++ [l] := by
              have : (acc.any fun x => (leafKey x).pk.any (· != j) && decide ((leafKey x).off = l.off) &&
                  decide ((leafKey x).ty = l.ty)) = true :=
                List.any_eq_true.2 ⟨l0, hl0, by simp [leafKey, f1, f2, f3, hb]⟩
              simp only [eover1, hpl, this, ↓reduceIte]
            rw [he]
            refine ⟨_, rfl, rfl, ?_, ?_, ?_⟩
            · simp only [hk', ho, List.filter_append, List.filter_filter, List.filter_cons, hpl,
                Option.isNone_some, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
              apply List.filter_congr
              intro x _
              rcases hxp : x.pick with _ | _
              · rcases hxb : x.bits with _ | ⟨bit, w⟩ <;>
                  simp [linside, leafKey, hxp, hxb]
              · simp
            · rw [pk1, h2, List.filter_filter]
              have := picksOf_filter (Q := fun x : Leaf => !linside s4.dm s4.tenv l.off l.ty (leafKey x))
                (q := fun k => !(decide (l.off ≤ k.1) && decide (k.1 < l.off + szOf s4.dm s4.tenv l.ty) ||
                  decide (k.1 = l.off) && decide (k.2 = l.ty)))
                (fun x hx => by
                  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hx
                  simp [linside, leafKey, hi]) acc []
              simp only [List.filter_nil] at this
              rw [this, List.filter_filter]
              dsimp only
              congr 1
              apply List.filter_congr
              rintro ⟨⟨o, u⟩, i⟩ _
              by_cases hk : o = l.off ∧ u = l.ty
              · simp [hk.1, hk.2]
              · have e1 : ((o, u) == (l.off, l.ty)) = false := by
                  rw [beq_eq_false_iff_ne]; intro e; cases e; exact hk ⟨rfl, rfl⟩
                have e2 : (decide (o = l.off) && decide (u = l.ty)) = false := by
                  rw [Bool.eq_false_iff]; intro e
                  simp only [Bool.and_eq_true] at e
                  exact hk ⟨of_decide_eq_true e.1, of_decide_eq_true e.2⟩
                simp only [e1, e2, Bool.or_false]
            · have hs : OnePick (acc.filter fun x => !linside s4.dm s4.tenv l.off l.ty (leafKey x)) :=
                hC.sub fun x hx => (List.mem_filter.1 hx).1
              have hn : ∀ x ∈ acc.filter (fun x => !linside s4.dm s4.tenv l.off l.ty (leafKey x)),
                  ∀ i, x.pick = some i → x.off = l.off → x.ty = l.ty → False := by
                intro x hx i hi e1 e2
                have := (List.mem_filter.1 hx).2
                simp [linside, leafKey, hi, e1, e2] at this
              intro x hx x' hx' i i' hi hi' e1 e2
              rcases List.mem_append.1 hx with ha | ha <;> rcases List.mem_append.1 hx' with hb | hb
              · exact hs x ha x' hb i i' hi hi' e1 e2
              · obtain rfl := List.mem_singleton.1 hb
                exact (hn x ha i hi e1 e2).elim
              · obtain rfl := List.mem_singleton.1 ha
                exact (hn x' hb i' hi' e1.symm e2.symm).elim
              · obtain rfl := List.mem_singleton.1 ha
                obtain rfl := List.mem_singleton.1 hb
                rw [hi] at hi'; cases hi'; rfl)
      ⟨rfl, rfl, rfl, fun l hl => by simp [eover] at hl⟩ h1
  obtain ⟨rfl, g1, g2, g3⟩ := this
  simp only [List.nil_append] at g1 g2 g3
  exact ⟨rfl, by rw [g1, g2], g3⟩

/-- A loop of the elaborator whose steps are known. -/
theorem forIn_steps {α β : Type} {f : α → β → E (ForInStep β)} (G : List α → β) (s : Elab.St) :
    ∀ (rest pre : List α), (∀ p a q, pre ++ rest = p ++ a :: q →
        f a (G p) s = .ok (.yield (G (p ++ [a])), s)) →
      forIn rest (G pre) f s = .ok (G (pre ++ rest), s)
  | [], pre, _ => by simp [pure, StateT.pure, Except.pure]
  | a :: rest, pre, h => by
    rw [List.forIn_cons, bind_of (h pre a rest rfl)]
    have := forIn_steps G s rest (pre ++ [a]) fun p b q e => h p b q (by simpa using e)
    simpa using this

/-- `resolveUnions` on leaves of which none is overridden. -/
theorem resolveUnions_one (s : Elab.St) {ls : List Leaf} (hC : OnePick ls) :
    resolveUnions ls s = .ok ((ls.filter (·.pick.isNone), picksOf ls []), s) := by
  unfold resolveUnions
  refine bind_ok.2 ⟨_, forIn_steps
    (fun pre => ((pre.filter (·.pick.isNone)).toArray, picksOf pre [])) s ls [] ?_, rfl⟩
  intro pre l q hl
  rw [List.nil_append] at hl
  rcases hp : l.pick with _ | j
  · simp [hp, picksOf, pure, StateT.pure, Except.pure]
  · have hG : picksOf (pre ++ [l]) [] =
        ((l.off, l.ty), j) :: (picksOf pre []).filter (·.1 != (l.off, l.ty)) := by
      simp [picksOf, hp]
    dsimp only
    rcases hlk : List.lookup (l.off, l.ty) (picksOf pre []) with _ | j'
    · simp [hG, hp, pure, StateT.pure, Except.pure]
    · have : j' = j := by
        rcases picksOf_lookup pre [] hlk with ⟨l0, hl0, f1, f2, f3⟩ | ⟨-, h⟩
        · exact hC l0 (by rw [hl]; exact List.mem_append_left _ hl0) l (by rw [hl]; simp) j' j f1 hp f2 f3
        · cases h
      subst this
      simp [hG, hp, pure, StateT.pure, Except.pure]

/-- The leaves and those not overridden initialize the same
(`resolveUnions`). -/
theorem resolveUnions_eover {leaves : List Leaf} {s s' : Elab.St} {r : List Leaf × Picks}
    (h : resolveUnions leaves s = .ok (r, s')) :
    resolveUnions (eover s.dm s.tenv leaves) s = .ok (r, s') := by
  obtain ⟨rfl, rfl, hC⟩ := resolveUnions_over h
  exact resolveUnions_one s' hC

theorem autoStores_eover {t : QType} {lv : Expr} {leaves : List Leaf} {used : Nat} {s : Elab.St}
    {r : (List Expr × CType) × Elab.St} (h : autoStores t lv leaves used s = .ok r) :
    autoStores t lv (eover s.dm s.tenv leaves) used s = .ok r := by
  unfold autoStores at h ⊢
  obtain ⟨⟨rl, s1⟩, h1, h2⟩ := bind_ok.1 h
  exact bind_ok.2 ⟨(rl, s1), resolveUnions_eover h1, h2⟩

theorem eover_sub {E : TypeEnv} {ls : List Leaf} {x : Leaf} (h : x ∈ eover dm E ls) : x ∈ ls := by
  have key : ∀ (ls acc : List Leaf), x ∈ ls.foldl (eover1 dm E) acc → x ∈ acc ∨ x ∈ ls := by
    intro ls
    induction ls with
    | nil => intro acc h; exact .inl h
    | cons l ls ih =>
      intro acc h
      rcases ih _ h with h | h
      · have h1 : x ∈ acc ∨ x = l := by
          unfold eover1 at h
          split at h
          · split at h
            · rcases List.mem_append.1 h with h | h
              · exact .inl (List.mem_filter.1 h).1
              · exact .inr (List.mem_singleton.1 h)
            · simpa using h
          · simpa using h
        rcases h1 with h | rfl
        · exact .inl h
        · exact .inr (List.mem_cons_self ..)
      · exact .inr (List.mem_cons_of_mem _ h)
  exact (key ls [] h).resolve_left (by simp)

theorem staticItems_eover {t : QType} {leaves : List Leaf} {used : Nat} {s : Elab.St}
    {r : (List InitItem × CType) × Elab.St} (h : staticItems t leaves used s = .ok r) :
    staticItems t (eover s.dm s.tenv leaves) used s = .ok r := by
  unfold staticItems at h ⊢
  rw [bind_of (show (get : E Elab.St) s = .ok (s, s) from rfl)] at h ⊢
  rcases hf : leaves.findSome? (fun l => addrUB s l.val) with _ | m
  · rw [hf] at h
    have : (eover s.dm s.tenv leaves).findSome? (fun l => addrUB s l.val) = none := by
      rw [List.findSome?_eq_none_iff] at hf ⊢
      exact fun x hx => hf x (eover_sub hx)
    rw [this]
    dsimp only at h ⊢
    unfold staticItemsC at h ⊢
    obtain ⟨⟨rl, s1⟩, h1, h2⟩ := bind_ok.1 h
    exact bind_ok.2 ⟨(rl, s1), resolveUnions_eover h1, h2⟩
  · rw [hf] at h
    exact absurd h err_ok

/-- Leaves with some left out, by what `linside` reads of them. -/
theorem Leaves.filter (hs : PSane dm) (hc : ctx.dm = dm) (ihE : ElabBelow dm σ ctx env K) {lv0 : Expr} {s s' : Elab.St}
    {ls : List Leaf} {sls : List LLeaf} (h : Leaves dm σ ctx env K lv0 s ls sls s')
    {P : LLeaf → Bool} (hP : ∀ x y : LLeaf, x.off = y.off → x.ty = y.ty → x.pk = y.pk → x.bf = y.bf →
      P x = P y) (ha : PAgrees dm σ s ctx env) :
    Leaves dm σ ctx env K lv0 s (ls.filter fun l => P (leafKey l)) (sls.filter P) s' := by
  induction h with
  | nil => exact .nil
  | @pick s s' l ls sl sls j e1 e2 e3 e4 e5 e6 _ ih =>
    have e := hP (leafKey l) sl e3 e4 (e1.trans e2.symm) (e5.trans e6.symm)
    simp only [List.filter_cons, e]
    split
    · exact .pick e1 e2 e3 e4 e5 e6 (ih ha)
    · exact ih ha
  | @leaf s s1 s2 s3 s' l ls sl sls n v0 v hnK e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 _ ih =>
    have k := leaf_keeps hs hc ihE ha e9 hnK e1 e2 e3
    have e := hP (leafKey l) sl e4 e5 (e6.trans e12.symm) e7
    simp only [List.filter_cons, e]
    split
    · exact .leaf hnK e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 (ih (ha.keep k))
    · exact .skip k (ih (ha.keep k))
  | @chr s s' l ls sl sls k v e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 _ ih =>
    have e := hP (leafKey l) sl e4 e5 (e6.trans e9.symm) (e7.trans e10.symm)
    simp only [List.filter_cons, e]
    split
    · exact .chr e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 (ih ha)
    · exact ih ha
  | skip k _ ih => exact .skip k (ih (ha.keep k))

theorem Leaves.any {lv0 : Expr} {s s' : Elab.St} {ls : List Leaf} {sls : List LLeaf}
    (h : Leaves dm σ ctx env K lv0 s ls sls s') {P : LLeaf → Bool}
    (hP : ∀ x y : LLeaf, x.off = y.off → x.ty = y.ty → x.pk = y.pk → x.bf = y.bf → P x = P y) :
    (ls.any fun l => P (leafKey l)) = sls.any P := by
  induction h with
  | nil => rfl
  | @pick s s' l ls sl sls j e1 e2 e3 e4 e5 e6 _ ih =>
    simp only [List.any_cons, ih, hP (leafKey l) sl e3 e4 (e1.trans e2.symm) (e5.trans e6.symm)]
  | @leaf s s1 s2 s3 s' l ls sl sls n v0 v hnK e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 _ ih =>
    simp only [List.any_cons, ih, hP (leafKey l) sl e4 e5 (e6.trans e12.symm) e7]
  | @chr s s' l ls sl sls k v e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 _ ih =>
    simp only [List.any_cons, ih, hP (leafKey l) sl e4 e5 (e6.trans e9.symm) (e7.trans e10.symm)]
  | skip _ _ ih => exact ih

theorem linside_congr {E : TypeEnv} {off : Nat} {t : CType} (x y : LLeaf) (h1 : x.off = y.off)
    (h2 : x.ty = y.ty) (h3 : x.pk = y.pk) (h4 : x.bf = y.bf) :
    linside dm E off t x = linside dm E off t y := by
  simp only [linside, h1, h2, h3, h4]

/-- One more leaf, which may override those before it (§6.7.9p19). -/
theorem Leaves.over1 (hs : PSane dm) (hc : ctx.dm = dm) (ihE : ElabBelow dm σ ctx env K) {lv0 : Expr} {s s1 s2 : Elab.St}
    {acc : List Leaf} {sacc : List LLeaf} {l : Leaf} {sl : LLeaf}
    (h : Leaves dm σ ctx env K lv0 s acc sacc s1) (h1 : Leaves dm σ ctx env K lv0 s1 [l] [sl] s2)
    (e1 : l.off = sl.off) (e2 : l.ty = sl.ty) (e3 : l.pick = sl.pk) (ha : PAgrees dm σ s ctx env)
    (E : TypeEnv) :
    Leaves dm σ ctx env K lv0 s (eover1 dm E acc l) (lover1 dm E sacc sl) s2 := by
  unfold eover1 lover1
  rw [e3]
  cases sl.pk with
  | none => exact h.append h1
  | some j =>
    dsimp only
    rw [e1, e2, h.any (P := fun x => x.pk.any (· != j) && decide (x.off = sl.off) && decide (x.ty = sl.ty))
      (fun x y h1 h2 h3 _ => by simp only [h1, h2, h3])]
    split
    · exact (h.filter hs hc ihE (P := fun x => !linside dm E sl.off sl.ty x)
        (fun x y h1 h2 h3 h4 => by rw [linside_congr x y h1 h2 h3 h4]) ha).append h1
    · exact h.append h1

/-- The leaves of the elaborator that are not overridden are those of the
surface semantics (`lover`, §6.7.9p19). -/
theorem Leaves.over (hs : PSane dm) (hc : ctx.dm = dm) (ihE : ElabBelow dm σ ctx env K) {lv0 : Expr} {s s' : Elab.St}
    {ls : List Leaf} {sls : List LLeaf} (h : Leaves dm σ ctx env K lv0 s ls sls s')
    (ha : PAgrees dm σ s ctx env) (E : TypeEnv) :
    Leaves dm σ ctx env K lv0 s (eover dm E ls) (lover dm E sls) s' := by
  have key : ∀ {s1 s' : Elab.St} {ls : List Leaf} {sls : List LLeaf},
      Leaves dm σ ctx env K lv0 s1 ls sls s' → ∀ (acc : List Leaf) (sacc : List LLeaf),
      Leaves dm σ ctx env K lv0 s acc sacc s1 →
      Leaves dm σ ctx env K lv0 s (ls.foldl (eover1 dm E) acc) (sls.foldl (lover1 dm E) sacc) s' := by
    intro s1 s' ls sls h
    induction h with
    | nil => intro acc sacc h0; exact h0
    | pick e1 e2 e3 e4 e5 e6 _ ih =>
      intro acc sacc h0
      exact ih _ _ (h0.over1 hs hc ihE (.pick e1 e2 e3 e4 e5 e6 .nil) e3 e4 (e1.trans e2.symm) ha E)
    | leaf hnK e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 _ ih =>
      intro acc sacc h0
      exact ih _ _ (h0.over1 hs hc ihE (.leaf hnK e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 .nil) e4 e5
        (e6.trans e12.symm) ha E)
    | chr e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 _ ih =>
      intro acc sacc h0
      exact ih _ _ (h0.over1 hs hc ihE (.chr e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 .nil) e4 e5
        (e6.trans e9.symm) ha E)
    | skip k _ ih =>
      intro acc sacc h0
      exact ih _ _ (by simpa using h0.append (.skip k .nil))
  exact key h [] [] .nil

end safecc.Front.Sem
