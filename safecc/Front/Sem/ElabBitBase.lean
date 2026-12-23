-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabBit
import safecc.Front.Sem.PEff
import safecc.Front.Sem.Order
import safecc.Front.Sem.ElabAssign

/-!
# The elaborator on the bit-fields of the fragment

The fragment of `qty` has a bit-field `E.f` or `E->f` where `E` is an
identifier or a member (`.`) of one (`bfBase`): an expression that
designates the same object however often it is evaluated. Here: such
an `E` is one of the pure fragment (`pty`), whose value `qrun` gives in
the memory it is evaluated in, with no access; the elaborator gives a
core lvalue for it that names an object or a member of one
(`Elab.simpleLv`), which it may evaluate more than once; and it selects
the bit-field as `bfOf` says (`selectMember_bits`).
-/
namespace safecc.Front.Sem
open safecc.C safecc.C.Interp safecc.Front.Elab
variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}

theorem qbind_ok' {α β : Type} {x : Except Err α} {f : α → Except Err β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

/-- The type of the value of a bit-field of the fragment, as the
elaborator gives it and as the surface semantics does (§6.3.1.1p2). -/
theorem bitKind_bfKind (hs : Sane dm) {k : IntKind} (hk : bfType k = true) {w : Nat}
    (_hw0 : 0 < w) (hwk : w ≤ dm.width k) :
    bitKind dm k w = bfKind dm k w := by
  unfold bfKind
  rcases bfType_kind hs hk hwk with ⟨h1, -, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  · rw [h2]; split <;> simp_all

/-- What `bfOf` gives: the one bit-field of the elaborator's of the name,
held by a member of the core type, and the bounds of the fragment. -/
theorem bfOf_some {k : CompositeKind} {tag f : String} {b : BitF}
    (h : bfOf dm σ k tag f = some b) :
    ∃ bf t, memberOffset? σ.tags k tag f = none ∧
      ((σ.bits.lookup (k, tag)).getD []).filter (·.name == f) = [bf] ∧
      memberOffset? σ.tags k tag bf.run = some (b.off, t) ∧ isRunMember bf.run = true ∧
      b.bit = bf.bit ∧ b.width = bf.width ∧ b.kind = bf.kind ∧
      bfType b.kind = true ∧ 0 < b.width ∧ b.width ≤ dm.width b.kind ∧
      b.bit % 8 + b.width ≤ dm.width .uint ∧
      ((b.bit / 8 + bfCount b.bit b.width : Nat) : Int) ≤ dm.maxValue (pdKind dm) := by
  unfold bfOf at h
  split at h
  · cases h
  · cases h
  rename_i hf _
  split at h
  · rename_i bf hl
    split at h
    · rename_i o t hr
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
        exact ⟨bf, t, hf, hl, hr, h1, rfl, rfl, rfl, h2, h3, h4, h5, h6⟩
      · cases h
    · cases h
  · cases h

theorem go_none (f : String) : ∀ (ms : List Member) (os : List Nat),
    memberOffset?.go f ms os = none → ∀ x ∈ ms.zip os, x.1.name ≠ f
  | [], _, _, x, hx => by simp at hx
  | _ :: _, [], _, x, hx => by simp at hx
  | m :: ms, o :: os, h, x, hx => by
    simp only [memberOffset?.go] at h
    split at h
    · cases h
    rename_i hm
    simp only [List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simpa using hm
    · exact go_none f ms os h x hx

/-- Where the surface semantics has an ordinary member `f`
(`PEnv.member?`), `f` is no bit-field of the type (`bfOf`). -/
theorem member_bfOf {k : CompositeKind} {tag f : String} {r : Nat × CType × Qual}
    (hm : σ.member? k tag f = some r) : bfOf dm σ k tag f = none := by
  cases hb : bfOf dm σ k tag f with
  | none => rfl
  | some b =>
    exfalso
    obtain ⟨bf, t, hf, hl, hr, hrun, -⟩ := bfOf_some hb
    obtain ⟨ci, hci⟩ : ∃ ci, σ.tags.find? k tag = some ci := by
      cases h : σ.tags.find? k tag with
      | none => simp [memberOffset?, h] at hr
      | some ci => exact ⟨ci, rfl⟩
    have hg : memberOffset?.go bf.run ci.decl.members ci.offsets = some (b.off, t) := by
      simpa [memberOffset?, hci, bind, Option.bind] using hr
    have hgf : memberOffset?.go f ci.decl.members ci.offsets = none := by
      simpa [memberOffset?, hci, bind, Option.bind] using hf
    obtain ⟨m, h1, -⟩ := go_find bf.run _ _ hg
    have hmn : m.name = bf.run := by simpa using List.find?_some h1
    have hbf : bf ∈ ((σ.bits.lookup (k, tag)).getD []).filter (·.name == f) := by rw [hl]; simp
    have hbfn : bf.name = f := by simpa using (List.mem_filter.1 hbf).2
    let fs := (ci.decl.members.zip ci.offsets).flatMap fun x =>
      if isRunMember x.1.name then
        (((σ.bits.lookup (k, tag)).getD []).filter (·.run == x.1.name)).map fun b => (b.name, none)
      else [(x.1.name, some (x.2, x.1.ty))]
    have hsf : σ.srcFields k tag = some fs := by simp [PEnv.srcFields, hci, fs]
    have hin : (f, (none : Option (Nat × CType))) ∈ fs := by
      refine List.mem_flatMap.2 ⟨(m, b.off), List.mem_of_find?_eq_some h1, ?_⟩
      simp only [hmn, hrun, ↓reduceIte]
      exact List.mem_map.2 ⟨bf, List.mem_filter.2 ⟨(List.mem_filter.1 hbf).1, by simp⟩,
        by simp [hbfn]⟩
    obtain ⟨y, hy⟩ : ∃ y, fs.find? (·.1 == f) = some y := by
      cases h : fs.find? (·.1 == f) with
      | none => simp [List.find?_eq_none] at h; exact absurd (h _ _ hin) (by simp)
      | some y => exact ⟨y, rfl⟩
    have hyn : y.1 = f := by simpa using List.find?_some hy
    have hy2 : y.2 = none := by
      obtain ⟨⟨mj, oj⟩, hz, hyz⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some hy)
      dsimp only at hyz
      split at hyz
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hyz
        rfl
      · simp only [List.mem_singleton] at hyz
        subst hyz
        exact absurd hyn (go_none f _ _ hgf (mj, oj) hz)
    obtain ⟨y1, y2⟩ := y
    simp only at hyn hy2
    subst hy2
    unfold PEnv.member? at hm
    have : σ.memberOf? fuel k tag f = some none := by
      show σ.memberOf? (99999 + 1) k tag f = some none
      simp only [PEnv.memberOf?, hsf, hy]
    rw [this] at hm
    cases hm

/-- A bit-field of the fragment is not declared `volatile`. -/
theorem bfOf_vol {k : CompositeKind} {tag f : String} {b : BitF}
    (h : bfOf dm σ k tag f = some b) : (σ.cq k tag f).volatile = false := by
  unfold bfOf at h
  split at h
  · cases h
  · cases h
  · assumption

theorem bfOf_member {k : CompositeKind} {tag f : String} {b : BitF}
    (h : bfOf dm σ k tag f = some b) : σ.member? k tag f = none := by
  cases hm : σ.member? k tag f with
  | none => rfl
  | some r => rw [member_bfOf hm] at h; cases h

/-- The type of a base of a bit-field of the fragment, as `qty` and
`bfTy` give it. -/
theorem bfTy_qty : ∀ (e : Ast.Expr), bfBase e = true → ∀ {t : CType} {q : Qual},
    qty dm σ e = some (.lv t q) ↔ bfTy σ e = some (t, q)
  | .ident x, _, t, q => by
    rcases hr : reserved x with _ | _
    rotate_left
    · simp only [bfTy, hr, ↓reduceIte, reduceCtorEq, iff_false]
      intro h
      rw [qty_ident_lv dm σ h] at hr
      cases hr
    simp only [qty, bfTy, hr, Bool.false_eq_true, ↓reduceIte]
    rcases hσ : σ.ids x with _ | ⟨t', c, p⟩ | v | _ <;> simp only [reduceCtorEq]
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq, Cl.lv.injEq, Prod.mk.injEq]
    · split <;> simp
    · split <;> simp
  | .paren e, hb, t, q => by
    simp only [qty, bfTy]
    exact bfTy_qty e hb
  | .member e false f, hb, t, q => by
    simp only [bfBase] at hb
    have ih := @bfTy_qty e hb
    constructor
    · intro h
      simp only [qty] at h
      rcases hq : qty dm σ e with _ | ce <;> simp only [hq] at h
      · cases h
      rcases hbase : ce.base false with _ | ⟨_ | _ | _ | _ | _ | _ | ⟨k, tag⟩, q'⟩ <;>
        simp only [hbase, Bool.false_eq_true, ↓reduceIte, rvMem_notlv] at h <;> try cases h
      cases ce with
      | rv _ => simp [Cl.base] at hbase
      | lv t0 q0 =>
      simp only [Cl.base, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at hbase
      obtain ⟨rfl, rfl⟩ := hbase
      rcases hm : σ.member? k tag f with _ | ⟨o, t1, c1⟩ <;> simp only [hm] at h
      · split at h
        · split at h <;> cases h
        · cases h
      simp only [bfTy, (ih.1 hq), hm]
      split at h
      · cases h; simp_all
      · cases h
    · intro h
      simp only [bfTy] at h
      rcases hq : bfTy σ e with _ | ⟨_ | _ | _ | _ | _ | _ | ⟨k, tag⟩, q'⟩ <;> simp only [hq] at h <;>
        try cases h
      rcases hm : σ.member? k tag f with _ | ⟨o, t1, c1⟩ <;> simp only [hm] at h
      · cases h
      simp only [qty, (ih.2 hq), Cl.base, Bool.false_eq_true, ↓reduceIte, hm]
      split at h
      · cases h; simp_all
      · cases h
  | .member _ true _, hb, _, _ | .const _, hb, _, _ | .string _, hb, _, _
  | .unary .., hb, _, _ | .binary .., hb, _, _ | .cond .., hb, _, _
  | .assign .., hb, _, _ | .comma .., hb, _, _ | .call .., hb, _, _
  | .index .., hb, _, _ | .postfix .., hb, _, _ | .prefix .., hb, _, _
  | .cast .., hb, _, _ | .sizeofE _, hb, _, _ | .sizeofT _, hb, _, _
  | .alignofT _, hb, _, _ | .generic .., hb, _, _ | .trailing .., hb, _, _ | .compound .., hb, _, _ => by
    simp [bfBase] at hb

/-- The base of a bit-field of the fragment, an lvalue that is not
volatile, is one of the pure fragment, whose value `qrun` gives, with no access and the memory
unchanged (§6.5.1p2, §6.5.2.3p3). -/
theorem qty_bfBase : ∀ (e : Ast.Expr), bfBase e = true → ∀ {t : CType} {q : Qual},
    qty dm σ e = some (.lv t q) → q.volatile = false →
    pty dm σ e = some (.lv t q) ∧
      ∀ m, ev dm σ m e = .ok (bfAddr dm σ e) ∧ qrun dm σ m e = .ok (bfAddr dm σ e, m, {})
  | .ident x, _, t, q, h, hv => by
    have hr := qty_ident_lv dm σ h
    simp only [qty, hr, Bool.false_eq_true, ↓reduceIte] at h
    rcases hσ : σ.ids x with _ | ⟨t', c, p⟩ | v | _ <;> simp only [hσ, reduceCtorEq] at h
    · refine ⟨?_, fun m => ?_⟩
      · simp only [Option.ite_none_right_eq_some, Option.some.injEq, Cl.lv.injEq, Bool.and_eq_true] at h
        obtain ⟨⟨ho, -⟩, rfl, rfl⟩ := h
        simp [pty, hr, hσ, ho, hv]
      exact ⟨by simp [ev, hσ, bfAddr, pure, Except.pure],
        by simp [qrun, hr, hσ, bfAddr, pure, Except.pure]⟩
    · split at h <;> cases h
    · split at h <;> cases h
  | .paren e, hb, t, q, h, hv => by
    simp only [qty] at h
    obtain ⟨h1, h2⟩ := qty_bfBase e hb h hv
    exact ⟨by simpa [pty] using h1, fun m => by simpa [ev, qrun, bfAddr] using h2 m⟩
  | .member e false f, hb, t, q, h, hv => by
    simp only [bfBase] at hb
    have hty := (bfTy_qty (dm := dm) (.member e false f) hb).1 h
    simp only [qty] at h
    rcases hq : qty dm σ e with _ | ce <;> simp only [hq] at h
    · cases h
    rcases hbase : ce.base false with _ | ⟨_ | _ | _ | _ | _ | _ | ⟨k, tag⟩, q'⟩ <;>
      simp only [hbase, Bool.false_eq_true, ↓reduceIte, rvMem_notlv] at h <;> try cases h
    cases ce with
    | rv _ => simp [Cl.base] at hbase
    | lv t0 q0 =>
    simp only [Cl.base, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbase
    obtain ⟨rfl, rfl⟩ := hbase
    have hte := (bfTy_qty e hb).1 hq
    rcases hm : σ.member? k tag f with _ | ⟨o, t1, c1⟩ <;> simp only [hm] at h
    · split at h
      · split at h <;> cases h
      · cases h
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Cl.lv.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨ho, hvt⟩, rfl, rfl⟩ := h
    have hv' := hv
    simp only [Qual.or_volatile, Bool.or_eq_false_iff] at hv'
    obtain ⟨h1, h2⟩ := qty_bfBase e hb hq hv'.1
    refine ⟨by simp [pty, h1, Cl.base, hm, ho, hv'], fun m => ?_⟩
    obtain ⟨hw1, hw2⟩ := h2 m
    have hbf : bfMem dm σ e false f = none := by
      simp [bfMem, hq, Cl.base, member_bfOf hm]
    refine ⟨by simp [ev, hw1, h1, Cl.base, hm, bind, Except.bind, pure, Except.pure, bfAddr, hte], ?_⟩
    simp only [qrun, hbf]
    simp [qmap, hw2, hq, Cl.base, hm, bind, Except.bind, pure, Except.pure, lift,
      Except.mapError, bfAddr, hte]
  | .member _ true _, hb, _, _, _, _ | .const _, hb, _, _, _, _ | .string _, hb, _, _, _, _
  | .unary .., hb, _, _, _, _ | .binary .., hb, _, _, _, _ | .cond .., hb, _, _, _, _
  | .assign .., hb, _, _, _, _ | .comma .., hb, _, _, _, _ | .call .., hb, _, _, _, _
  | .index .., hb, _, _, _, _ | .postfix .., hb, _, _, _, _ | .prefix .., hb, _, _, _, _
  | .cast .., hb, _, _, _, _ | .sizeofE _, hb, _, _, _, _ | .sizeofT _, hb, _, _, _, _
  | .alignofT _, hb, _, _, _, _ | .generic .., hb, _, _, _, _ | .trailing .., hb, _, _, _, _ | .compound .., hb, _, _, _, _ => by
    simp [bfBase] at hb

/-- The lvalue the elaborator gives for the bit-field `b` of the
structure or union `v` of type `k tag`, held by its member `rn`. -/
def bitEV (v : EV) (k : CompositeKind) (tag rn : String) (c : Bool) (b : BitF) : EV :=
  { e := .member v.e k tag rn, t := .int b.kind, lv := true, const := v.const || c,
    volatile := v.volatile, temp := v.temp, bits := some (b.bit, b.width) }

/-- The elaborator on `E.f` and `E->f` where `f` is a bit-field of the
fragment (`bfOf`): the member of the core type that holds it, with its
bits (§6.5.2.3p3, p4, §6.7.2.1p11). -/
theorem selectMember_bits {s : Elab.St} {v : EV} {k : CompositeKind} {tag f : String} {b : BitF}
    (ha : PAgrees dm σ s ctx env) (hv : v.t = .composite k tag) (hb : bfOf dm σ k tag f = some b) :
    ∃ rn tr, memberOffset? σ.tags k tag rn = some (b.off, tr) ∧
      selectMember v f s = .ok (bitEV v k tag rn (σ.cq k tag f).const b, s) := by
  obtain ⟨bf, t, hf, hl, hr, hrun, e1, e2, e3, -⟩ := bfOf_some hb
  refine ⟨bf.run, t, hr, ?_⟩
  obtain ⟨ci, hci⟩ : ∃ ci, σ.tags.find? k tag = some ci := by
    cases h : σ.tags.find? k tag with
    | none => simp [memberOffset?, h] at hr
    | some ci => exact ⟨ci, rfl⟩
  have hg : memberOffset?.go bf.run ci.decl.members ci.offsets = some (b.off, t) := by
    simpa [memberOffset?, hci, bind, Option.bind] using hr
  have hgf : memberOffset?.go f ci.decl.members ci.offsets = none := by
    simpa [memberOffset?, hci, bind, Option.bind] using hf
  obtain ⟨m, h1, -⟩ := go_find bf.run _ _ hg
  obtain ⟨i, h3⟩ := find_zip_idx (fun x : Member × Nat => x.1.name == bf.run)
    (List.range ci.decl.members.length) _ (by simp; omega) h1
  have hbf : bf ∈ (s.bitFields.lookup (k, tag)).getD [] := by
    rw [ha.bits]
    have : bf ∈ ((σ.bits.lookup (k, tag)).getD []).filter (·.name == f) := by rw [hl]; simp
    exact (List.mem_filter.1 this).1
  have hbfn : bf.name = f := by
    have : bf ∈ ((σ.bits.lookup (k, tag)).getD []).filter (·.name == f) := by rw [hl]; simp
    simpa using (List.mem_filter.1 this).2
  let L := ((List.range ci.decl.members.length).zip (ci.decl.members.zip ci.offsets)).flatMap
    fun (x : Nat × Member × Nat) =>
      if isRunMember x.2.1.name then (((s.bitFields.lookup (k, tag)).getD []).filter
        (·.run == x.2.1.name)).map (Field.bits x.1 x.2.2 ·)
      else [Field.plain x.1 x.2.2 x.2.1]
  have hfs : s.fields k tag = some L := by
    unfold St.fields; rw [ha.tenv, hci]
  have hmn : m.name = bf.run := by simpa using List.find?_some h1
  have hin : Field.bits i b.off bf ∈ L := by
    refine List.mem_flatMap.2 ⟨(i, m, b.off), List.mem_of_find?_eq_some h3, ?_⟩
    simp only [hmn, hrun, ↓reduceIte]
    exact List.mem_map.2 ⟨bf, List.mem_filter.2 ⟨hbf, by simp⟩, rfl⟩
  have hany : L.any (·.name == f) = true :=
    List.any_eq_true.2 ⟨_, hin, by simp [Field.name, hbfn]⟩
  have hpath : memberPath s fuel k tag f = some [f] := by
    show memberPath s (99999 + 1) k tag f = some [f]
    simp only [memberPath, hfs, hany, Bool.true_or, ↓reduceIte]
  obtain ⟨x, hx⟩ : ∃ x, L.find? (·.name == f) = some x := by
    cases h : L.find? (·.name == f) with
    | none => simp [List.find?_eq_none] at h; exact absurd (h _ hin) (by simp [Field.name, hbfn])
    | some x => exact ⟨x, rfl⟩
  have hxL := List.mem_of_find?_eq_some hx
  have hxn : x.name = f := by simpa using List.find?_some hx
  obtain ⟨⟨j, mj, oj⟩, hz, hxz⟩ := List.mem_flatMap.1 hxL
  dsimp only at hxz
  have hfind : ∃ j oj, L.find? (·.name == f) = some (Field.bits j oj bf) := by
    split at hxz
    · obtain ⟨bf', hbf', rfl⟩ := List.mem_map.1 hxz
      have hbf'2 : bf' ∈ ((σ.bits.lookup (k, tag)).getD []).filter (·.name == f) := by
        rw [← ha.bits]
        exact List.mem_filter.2 ⟨(List.mem_filter.1 hbf').1, by simpa [Field.name] using hxn⟩
      rw [hl] at hbf'2
      simp only [List.mem_singleton] at hbf'2
      subst hbf'2
      exact ⟨j, oj, hx⟩
    · simp only [List.mem_singleton] at hxz
      subst hxz
      exact absurd hxn (go_none f _ _ hgf (mj, oj) (List.of_mem_zip hz).2)
  obtain ⟨j, oj, hfind⟩ := hfind
  have hq := ha.quals k tag f
  rw [bfOf_vol hb] at hq
  unfold selectMember
  rcases hfx : s.flex.lookup (k, tag) with _ | ⟨x, r⟩
  · simp [hv, hpath, hfx, memberQual, hq, hfs, hfind, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind, forIn, ForIn.forIn,
      e1, e2, e3, bitEV]
  · have hxf : x ≠ f := by
      have hσ : bf ∈ (σ.bits.lookup (k, tag)).getD [] := by
        have : bf ∈ ((σ.bits.lookup (k, tag)).getD []).filter (·.name == f) := by rw [hl]; simp
        exact (List.mem_filter.1 this).1
      rw [ha.flex.1] at hfx
      obtain ⟨-, -, -, h2⟩ := ha.flex.2 k tag x r hfx
      intro e
      exact h2 bf hσ (by rw [hbfn, e])
    simp [hv, hpath, hfx, hxf, memberQual, hq, hfs, hfind, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind, forIn, ForIn.forIn,
      e1, e2, e3, bitEV]

/-- The elaborator's lvalue for the base of a bit-field of the fragment
(`bfBase`): an object, or a member of one, which may be evaluated more
than once (`Elab.simpleLv`). -/
theorem elab_simple (hs : PSane dm) (hc : ctx.dm = dm) :
    ∀ (e : Ast.Expr) (n : Nat), bfBase e = true → ∀ {s : Elab.St} {t : CType} {q : Qual} {v : EV}
      {s' : Elab.St}, PAgrees dm σ s ctx env → pty dm σ e = some (.lv t q) →
      elabExpr n e s = .ok (v, s') → simpleLv v.e = true
  | e, 0, _, s, t, q, v, s', ha, ht, he => by
    rw [elabExpr] at he
    simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Except.bind] at he
    split at he <;> cases he
  | .ident x, n + 1, _, s, t, q, v, s', ha, ht, he => by
    simp only [pty] at ht
    split at ht
    · cases ht
    rename_i hres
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
  | .paren e, n + 1, hb, s, t, q, v, s', ha, ht, he => by
    simp only [pty] at ht
    rw [elabExpr] at he
    el_simp at he
    exact elab_simple hs hc e n hb ha ht he
  | .member e false f, n + 1, hb, s, t, q, v, s', ha, ht, he => by
    simp only [bfBase] at hb
    simp only [pty] at ht
    split at ht
    · rename_i ce hpe
      split at ht
      · rename_i k tag q hbase
        split at ht
        · rename_i o t c' hm
          cases ce with
          | rv _ => simp [Cl.base] at hbase
          | lv t0 q0 =>
            simp only [Cl.base, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
              Prod.mk.injEq] at hbase
            obtain ⟨rfl, rfl⟩ := hbase
            rw [elabExpr] at he
            el_simp at he
            obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
            obtain ⟨k1, f1, b1, l1, t1, q1, vol1, ev1⟩ := elab_ptr hs hc e n ha hpe h1
            have ha1 := ha.keep k1
            dsimp only at he
            simp only [l1, t1, StateT.pure, pure, Except.pure] at he
            obtain ⟨ce1, hch, hx⟩ := selectMember_agree ha1 t1 hm he
            cases hx
            simp only [Bool.false_eq_true, ↓reduceIte] at h1
            rw [hch.simpleLv]
            exact elab_simple hs hc e n hb (v := v0) ha hpe h1
        · cases ht
      · cases ht
    · cases ht
  | .member _ true _, _ + 1, hb, _, _, _, _, _, _, _, _ | .const _, _ + 1, hb, _, _, _, _, _, _, _, _
  | .string _, _ + 1, hb, _, _, _, _, _, _, _, _ | .unary .., _ + 1, hb, _, _, _, _, _, _, _, _
  | .binary .., _ + 1, hb, _, _, _, _, _, _, _, _ | .cond .., _ + 1, hb, _, _, _, _, _, _, _, _
  | .assign .., _ + 1, hb, _, _, _, _, _, _, _, _ | .comma .., _ + 1, hb, _, _, _, _, _, _, _, _
  | .call .., _ + 1, hb, _, _, _, _, _, _, _, _ | .index .., _ + 1, hb, _, _, _, _, _, _, _, _
  | .postfix .., _ + 1, hb, _, _, _, _, _, _, _, _ | .prefix .., _ + 1, hb, _, _, _, _, _, _, _, _
  | .cast .., _ + 1, hb, _, _, _, _, _, _, _, _ | .sizeofE _, _ + 1, hb, _, _, _, _, _, _, _, _
  | .sizeofT _, _ + 1, hb, _, _, _, _, _, _, _, _ | .alignofT _, _ + 1, hb, _, _, _, _, _, _, _, _
  | .generic .., _ + 1, hb, _, _, _, _, _, _, _, _
  | .trailing .., _ + 1, hb, _, _, _, _, _, _, _, _ | .compound .., _ + 1, hb, _, _, _, _, _, _, _, _ => by
    simp [bfBase] at hb

theorem simpleLv_effectFree (e : Expr) (h : simpleLv e = true) : effectFree e = true := by
  fun_induction simpleLv e <;> simp_all [effectFree]

/-- A base of a bit-field of the fragment that is no lvalue is an
integer, an enumeration constant or a bit-field, or a function
designator, a pointer to a function (§6.3.2.1p4), or the pointer that
`va_start` gives (§7.16.1.4p3). -/
theorem qty_bfBase_rv : ∀ (e : Ast.Expr), bfBase e = true → ∀ {t : CType},
    qty dm σ e = some (.rv t) → (∃ k, t = .int k) ∨ (∃ r ps, t = .pointer {} (.function r ps false)) ∨
      t = .pointer {} (.int .ullong)
  | .ident x, _, t, h => by
    rcases hr : reserved x with _ | _
    rotate_left
    · cases (qty_reserved dm σ hr h).1
      exact .inr (.inr rfl)
    simp only [qty, hr, Bool.false_eq_true, ↓reduceIte] at h
    rcases hσ : σ.ids x with _ | ⟨t', c, p⟩ | v | _ <;> simp only [hσ, reduceCtorEq] at h
    · split at h <;> cases h
    · split at h
      · cases h; exact .inl ⟨_, rfl⟩
      · cases h
    · split at h
      · cases h; exact .inr (.inl ⟨_, _, rfl⟩)
      · cases h
  | .paren e, hb, t, h => by
    simp only [qty] at h
    exact qty_bfBase_rv e hb h
  | .member e false f, hb, t, h => by
    simp only [qty] at h
    split at h
    · rename_i ce hce
      split at h
      · repeat' split at h
        all_goals first | (cases h; done) | (cases h; exact .inl ⟨_, rfl⟩)
      · -- the member of a value: `e` is none
        simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨⟨o, t'⟩, h, -⟩ := h
        obtain ⟨k, tag, _, _, _, _, _, hc, -⟩ := rvMem_some _ _ h
        cases hc
        rcases qty_bfBase_rv e (by simpa [bfBase] using hb) hce with ⟨_, h⟩ | ⟨_, _, h⟩ | h <;> cases h
    · cases h
  | .member _ true _, hb, _, _ | .const _, hb, _, _ | .string _, hb, _, _
  | .unary .., hb, _, _ | .binary .., hb, _, _ | .cond .., hb, _, _
  | .assign .., hb, _, _ | .comma .., hb, _, _ | .call .., hb, _, _
  | .index .., hb, _, _ | .postfix .., hb, _, _ | .prefix .., hb, _, _
  | .cast .., hb, _, _ | .sizeofE _, hb, _, _ | .sizeofT _, hb, _, _
  | .alignofT _, hb, _, _ | .generic .., hb, _, _ | .trailing .., hb, _, _ | .compound .., hb, _, _ => by
    simp [bfBase] at hb

/-- The base of a bit-field of the fragment is an lvalue. -/
theorem bfBase_lv {e : Ast.Expr} {ce : Cl} {arrow : Bool} {k : CompositeKind} {tag : String}
    {q : Qual} (hb : bfBase e = true) (hq : qty dm σ e = some ce)
    (hbase : ce.base arrow = some (.composite k tag, q)) : ∃ t0 q0, ce = .lv t0 q0 := by
  cases ce with
  | lv t0 q0 => exact ⟨t0, q0, rfl⟩
  | rv t =>
    rcases qty_bfBase_rv e hb hq with ⟨k', rfl⟩ | ⟨r, ps, rfl⟩ | rfl <;>
      cases arrow <;> simp [Cl.base, Cl.vt] at hbase

/-- The object the base of a bit-field designates is one an lvalue of the
fragment may (`volTy`). -/
theorem bfBase_volTy {e : Ast.Expr} (hb : bfBase e = true) {t : CType} {q : Qual}
    (h : qty dm σ e = some (.lv t q)) : volTy t q = true := by
  replace h := (bfTy_qty e hb).1 h
  suffices H : ∀ e : Ast.Expr, bfBase e = true → ∀ {t : CType} {q : Qual}, bfTy σ e = some (t, q) →
      volTy t q = true from H e hb h
  clear h hb
  intro e
  induction e using bfBase.induct with
  | case1 x =>
    intro _ t q h
    simp only [bfTy] at h
    repeat' split at h
    all_goals first
      | cases h; done
      | (rename_i ho; cases h; simp only [Bool.and_eq_true] at ho; exact ho.2)
  | case2 e ih => intro hb t q h; exact ih hb h
  | case3 e f ih =>
    intro _ t q h
    simp only [bfTy] at h
    repeat' split at h
    all_goals first
      | cases h; done
      | (rename_i ho; cases h; simp only [Bool.and_eq_true] at ho; exact ho.2)
  | case4 => intro hb; simp_all [bfBase]

/-- Where the structure that a bit-field is a member of is not volatile,
the base of the bit-field is no volatile lvalue. -/
theorem bfBase_vol {e : Ast.Expr} (hb : bfBase e = true) {arrow : Bool} {t0 u : CType} {q0 q : Qual}
    (hq : qty dm σ e = some (.lv t0 q0)) (hbase : (Cl.lv t0 q0).base arrow = some (u, q))
    (hv : q.volatile = false) : q0.volatile = false := by
  have h := bfBase_volTy hb hq
  cases arrow with
  | false =>
    simp only [Cl.base, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbase
    rw [hbase.2]; exact hv
  | true =>
    cases t0 <;> simp only [Cl.base, ↓reduceIte, Cl.vt, reduceCtorEq, Option.some.injEq,
      Prod.mk.injEq] at hbase
    · simpa [volTy] using h
    · rw [← hbase.2] at hv; exact hv

/-- The surface value of the bit-field `b` of the structure that `e`
(`E.f`) or the pointer `e` (`E->f`) designates (§6.5.2.3p3, p4). -/
def bfVal (dm : DataModel) (σ : PEnv) (arrow : Bool) (e : Ast.Expr) (b : BitF) (m : Mem) :
    Except UB SV :=
  (if arrow then pval dm σ m e else ev dm σ m e).bind fun r => (bfRead dm m r.toPtr b).map .int

/-- The surface semantics of a bit-field of the fragment (`qrun`): the
value `bfVal` gives, in the memory it is evaluated in, which it keeps. -/
theorem qrun_bf {e : Ast.Expr} {arrow : Bool} {f : String} {b : BitF} {t0 : CType} {q0 : Qual}
    (hb : bfBase e = true) (hq : qty dm σ e = some (.lv t0 q0)) (hqv : q0.volatile = false)
    (hbm : bfMem dm σ e arrow f = some b) {m m' : Mem} {v : SV} {fp : BFoot}
    (h : qrun dm σ m (.member e arrow f) = .ok (v, m', fp)) :
    m' = m ∧ bfVal dm σ arrow e b m = .ok v := by
  obtain ⟨hpe, h2⟩ := qty_bfBase e hb hq hqv
  have hvk : vkind (some (.lv t0 q0)) = none := vkind_none hqv
  obtain ⟨hw1, hw2⟩ := h2 m
  generalize bfAddr dm σ e = w at hw1 hw2
  simp only [qrun, hbm] at h
  cases arrow with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hw2, bind, Except.bind] at h
    cases hx : bfRead dm m w.toPtr b with
    | error _ => simp [hx, lift, Except.mapError] at h
    | ok x =>
      simp only [hx, lift, Except.mapError, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      simp [bfVal, hw1, hx, Except.bind, Except.map]
  | true =>
    simp only [↓reduceIte, hw2, bind, Except.bind, hq, qconv_none dm σ hvk] at h
    cases hl : lconv dm σ m (some (.lv t0 q0)) w with
    | error _ => simp [hq, hl, lift, Except.mapError] at h
    | ok r =>
      simp only [hq, hl, lift, Except.mapError, pure, Except.pure] at h
      cases hx : bfRead dm m r.toPtr b with
      | error _ => simp [hx] at h
      | ok x =>
        simp only [hx, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        simp [bfVal, pval, hw1, hpe, hl, hx, bind, Except.bind, Except.map]

/-- The value of an lvalue of pointer type (`Elab.rval`), not volatile:
loaded (§6.3.2.1p2). -/
theorem rval_lvPtr {v : EV} {q : Quals} {t : CType} (hf : v.fn = false) (hl : v.lv = true)
    (hb : v.bits = none) (ht : v.t = .pointer q t) (hv : v.volatile = false) (s : Elab.St) :
    rval v s = .ok ({ e := .load v.t v.e, t := v.t }, s) := by
  unfold rval
  simp [hf, hl, hb, ht, hv, pure, StateT.pure, Except.pure]

/-- The pointer to the first element of the array `v` of elements of
type `t` (§6.3.2.1p3). -/
def arrEV (v : EV) (t : CType) : EV :=
  { e := .decay v.e, t := .pointer { const := v.const, volatile := v.volatile } t }

/-- The value of an lvalue of array type (`Elab.rval`): a pointer to its
first element (§6.3.2.1p3). -/
theorem rval_lvArr {v : EV} {t : CType} {n : Nat} (hf : v.fn = false) (hl : v.lv = true)
    (hb : v.bits = none) (ht : v.t = .array t n) (s : Elab.St) :
    rval v s = .ok (arrEV v t, s) := by
  unfold rval
  simp [hf, hl, hb, ht, pure, StateT.pure, Except.pure, arrEV]

/-- The elaborator's value of the bit-field `b` held by the core lvalue
`lv` (`Elab.rval`), not volatile. -/
def bitRV (dm : DataModel) (lv : Expr) (b : BitF) : EV :=
  { e := Elab.bitValue dm (bitWork dm b.bit b.width)
      (bitLoad dm (fun i => elemLv dm (.int .uchar) lv i) b.bit b.width false) b.width b.kind,
    t := .int (bfKind dm b.kind b.width) }

/-- What the elaborator gives for the base `e` of `e.f` or `e->f`, the name
of an object or a member of one (`bfBase`): a core lvalue of the
structure, which may be evaluated again. -/
theorem elab_bfBaseLv (hs : PSane dm) (hc : ctx.dm = dm) {e : Ast.Expr} {arrow : Bool} {f : String}
    {n : Nat} {s s1 : Elab.St} {v : EV} {k : CompositeKind} {tag : String} {q : Qual}
    {t0 : CType} {q0 : Qual} (ha : PAgrees dm σ s ctx env) (hb : bfBase e = true) (hpe : pty dm σ e = some (.lv t0 q0))
    (hbase : (Cl.lv t0 q0).base arrow = some (.composite k tag, q)) (hqv : q.volatile = false)
    (he : elabExpr (n + 1) (.member e arrow f) s = .ok (v, s1)) :
    ∃ vb sb, PKeeps s sb ∧ vb.t = .composite k tag ∧
      selectMember vb f sb = .ok (v, s1) ∧
      LEv dm ctx env vb.e (fun m => if arrow then pval dm σ m e else ev dm σ m e) ∧
      vb.volatile = false ∧ effectFree vb.e = true := by
  cases arrow with
  | false =>
    rw [elabExpr] at he
    el_simp at he
    obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
    simp only [Cl.base, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at hbase
    obtain ⟨rfl, rfl⟩ := hbase
    obtain ⟨k1, f1, b1, l1, t1, q1, vol1, ev1⟩ := elab_ptr hs hc e n ha hpe h1
    dsimp only at he
    simp only [l1, t1, StateT.pure, pure, Except.pure] at he
    exact ⟨v0, s0, k1, t1, he, by simpa using ev1, vol1,
      simpleLv_effectFree _ (elab_simple hs hc e n hb ha hpe h1)⟩
  | true =>
    simp only [Cl.base, ↓reduceIte, Cl.vt] at hbase
    split at hbase
    · rename_i q' t' hvt
      simp only [Option.some.injEq, Prod.mk.injEq] at hbase
      obtain ⟨rfl, rfl⟩ := hbase
      have hw := (pty_wf e hpe).vt
      unfold Cl.vt at hw
      rw [hvt] at hw
      replace hw := objTy_ptr_old hw rfl
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
      simp only [↓reduceIte] at h1
      obtain ⟨⟨va, sa⟩, h2, h1⟩ := bind_ok.1 h1
      obtain ⟨⟨vc, sc⟩, h3, h1⟩ := bind_ok.1 h1
      have Pe := elab_ptr hs hc e n ha hpe h2
      obtain ⟨kc, lc, fc, tc, evc⟩ := Pe.rval hs hc ha hpe h3
      unfold Cl.vt at tc evc
      rw [hvt] at tc evc
      obtain ⟨-, f1, b1, l1, t1, -, vol1, -⟩ := Pe
      have hfa : effectFree vc.e = true := by
        have hfr := simpleLv_effectFree _ (elab_simple hs hc e n hb ha hpe h2)
        cases t0 with
        | pointer =>
          rw [rval_lvPtr f1 l1 b1 t1 vol1] at h3
          simp only [Except.ok.injEq, Prod.mk.injEq] at h3
          obtain ⟨rfl, rfl⟩ := h3
          simpa [effectFree] using hfr
        | array =>
          rw [rval_lvArr f1 l1 b1 t1] at h3
          simp only [Except.ok.injEq, Prod.mk.injEq] at h3
          obtain ⟨rfl, rfl⟩ := h3
          simpa [effectFree, arrEV] using hfr
        | _ => simp at hvt
      have hac := ha.keep kc
      dsimp only at h1
      rw [derefEV_eq tc (σ := σ) (by simpa using hw) sc hac.guard] at h1
      cases h1
      dsimp only at he
      exact ⟨_, _, kc, rfl, he, (LEv.deref evc).mono fun m _ w hw => by simpa using hw, hqv,
        by simpa [effectFree] using hfa⟩
    · cases hbase

/-- Reading a bit-field of the fragment: the elaborator's value of it
(`Elab.rval`, which keeps its state) is the value `bfRead` gives, of the
promoted type (§6.3.2.1p2, §6.3.1.1p2). -/
theorem elab_bfRead (hs : PSane dm) (hc : ctx.dm = dm) {e : Ast.Expr} {arrow : Bool} {f : String}
    {n : Nat} {s s1 : Elab.St} {v : EV} {ce : Cl} {k : CompositeKind} {tag : String} {q : Qual}
    {b : BitF} (ha : PAgrees dm σ s ctx env) (hb : bfBase e = true) (hq : qty dm σ e = some ce)
    (hbase : ce.base arrow = some (.composite k tag, q)) (hqv : q.volatile = false)
    (hbf : bfOf dm σ k tag f = some b) (he : elabExpr (n + 1) (.member e arrow f) s = .ok (v, s1)) :
    PKeeps s s1 ∧ ∃ v', rval v s1 = .ok (v', s1) ∧ v'.lv = false ∧ v'.fn = false ∧
      v'.nullVoid = false ∧ v'.t = .int (bfKind dm b.kind b.width) ∧
      REv dm ctx env v'.e (.int (bfKind dm b.kind b.width)) (bfVal dm σ arrow e b) := by
  obtain ⟨bf, -, -, -, -, -, -, -, -, hk, hw0, hwk, hsw, hj⟩ := bfOf_some hbf
  have hkind := bitKind_bfKind hs.sane hk hw0 hwk
  -- the base, an lvalue
  obtain ⟨t0, q0, rfl⟩ := bfBase_lv hb hq hbase
  obtain ⟨hpe, -⟩ := qty_bfBase e hb hq (bfBase_vol hb hq hbase hqv)
  -- the lvalue of the structure, and the core lvalue of the base
  obtain ⟨vb, sb, kb, hvb, hsel, evb, hvol, hfree⟩ := elab_bfBaseLv hs hc ha hb hpe hbase hqv he
  have hab := ha.keep kb
  obtain ⟨rn, tr, hr, hsel'⟩ := selectMember_bits hab hvb hbf
  rw [hsel'] at hsel
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsel
  obtain ⟨rfl, rfl⟩ := hsel
  refine ⟨kb, bitRV dm (.member vb.e k tag rn) b, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · unfold rval
    simp [bitEV, hfree, effectFree, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, Except.pure, Except.bind, hab.dm, hkind, bitRV, hvol]
  · have h := REv.bitRead hs hc (LEv.member hc (memberOffset_ext ha.ctenv hr) evb) hk hw0 hwk hsw hj
    rw [hkind] at h
    refine h.mono fun m _ w hw => ?_
    unfold bfVal at hw
    obtain ⟨r, hr1, hw⟩ := bind_ok.1 hw
    simp only [hr1, Except.bind]
    simp only [bfRead] at hw
    cases hx : bfRaw dm m { r.toPtr with addr := (r.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }
        b.bit (bfCount b.bit b.width) with
    | error _ => simp [hx, bind, Except.bind, Except.map] at hw
    | ok x =>
      simp only [hx, bind, Except.bind, pure, Except.pure, Except.map] at hw
      simp only [SV.toPtr]
      simp only [SV.toPtr] at hx
      simp only [hx, Except.map, ← hw]

theorem bfTy_congr {σ σ' : PEnv} (hi : σ'.ids = σ.ids) (ht : σ'.tags = σ.tags)
    (hq : σ'.cq = σ.cq) (hb : σ'.bits = σ.bits) (hf : σ'.flex = σ.flex) : ∀ e : Ast.Expr, bfTy σ' e = bfTy σ e
  | .ident x => by simp only [bfTy, hi, ht]
  | .paren e => by simp only [bfTy]; exact bfTy_congr hi ht hq hb hf e
  | .member e false f => by simp only [bfTy, bfTy_congr hi ht hq hb hf e, ht, member_congr ht hq hb hf]
  | .member _ true _ | .const _ | .string _ | .unary .. | .binary .. | .cond .. | .assign ..
  | .comma .. | .call .. | .index .. | .postfix .. | .prefix .. | .cast .. | .sizeofE _
  | .sizeofT _ | .alignofT _ | .generic .. | .trailing .. | .compound .. => by simp [bfTy]

theorem bfAddr_congr {σ σ' : PEnv} (hi : σ'.ids = σ.ids) (ht : σ'.tags = σ.tags)
    (hq : σ'.cq = σ.cq) (hb : σ'.bits = σ.bits) (hf : σ'.flex = σ.flex) : bfAddr dm σ' = bfAddr dm σ := by
  funext e
  induction e using bfAddr.induct (σ := σ) <;>
    simp_all [bfAddr, bfTy_congr hi ht hq hb hf, member_congr ht hq hb hf]

theorem bfOf_congr {σ σ' : PEnv} (ht : σ'.tags = σ.tags) (hb : σ'.bits = σ.bits) (hq : σ'.cq = σ.cq) :
    bfOf dm σ' = bfOf dm σ := by
  funext k tag f; simp only [bfOf, ht, hb, hq]

theorem qbf_congr {σ σ' : PEnv} (hi : σ'.ids = σ.ids) (ht : σ'.tags = σ.tags)
    (hq : σ'.cq = σ.cq) (hb : σ'.bits = σ.bits) (hf : σ'.flex = σ.flex) : qbf dm σ' = qbf dm σ := by
  funext l; unfold qbf; split
  · simp only [bfTy_congr hi ht hq hb hf, hq, bfOf_congr ht hb hq]
  · rfl

theorem qbfA_congr {σ σ' : PEnv} (hi : σ'.ids = σ.ids) (ht : σ'.tags = σ.tags)
    (hq : σ'.cq = σ.cq) (hb : σ'.bits = σ.bits) (hf : σ'.flex = σ.flex) : qbfA dm σ' = qbfA dm σ := by
  funext l; unfold qbfA; split
  · simp only [bfTy_congr hi ht hq hb hf, hq, bfOf_congr ht hb hq]
  · rfl

/-- The bit-field stores of the fragment depend on the identifiers, the
structure types and their bit-fields alone. -/
theorem qbfAsg_congr {σ σ' : PEnv} (hi : σ'.ids = σ.ids) (ht : σ'.tags = σ.tags)
    (hq : σ'.cq = σ.cq) (hb : σ'.bits = σ.bits) (hf : σ'.flex = σ.flex) : qbfAsg dm σ' = qbfAsg dm σ := by
  have e3 : scratchPtr σ' = scratchPtr σ := by simp only [scratchPtr, hi]
  funext l c; simp only [qbfAsg, qbf_congr hi ht hq hb hf, qbfA_congr hi ht hq hb hf, e3]

theorem qbfAE_congr {σ σ' : PEnv} (hi : σ'.ids = σ.ids) (ht : σ'.tags = σ.tags)
    (hq : σ'.cq = σ.cq) (hb : σ'.bits = σ.bits) (hf : σ'.flex = σ.flex) : qbfAE dm σ' = qbfAE dm σ := by
  funext l; unfold qbfAE; split
  · simp only [qbfA_congr hi ht hq hb hf]
  · rfl

theorem qbfE_congr {σ σ' : PEnv} (hi : σ'.ids = σ.ids) (ht : σ'.tags = σ.tags)
    (hq : σ'.cq = σ.cq) (hb : σ'.bits = σ.bits) (hf : σ'.flex = σ.flex) : qbfE dm σ' = qbfE dm σ := by
  funext l; unfold qbfE; split
  · simp only [qbf_congr hi ht hq hb hf]
  · rfl

/-- The elaborator's lvalue for a bit-field `E.f` of the fragment: the
member of the core type that holds it, of the lvalue of `E`, which names
an object or a member of one. -/
theorem elab_bfLv (hs : PSane dm) (hc : ctx.dm = dm) {e : Ast.Expr} {f : String} {n : Nat}
    {s s1 : Elab.St} {v : EV} {k : CompositeKind} {tag : String} {q : Qual} {b : BitF}
    (ha : PAgrees dm σ s ctx env) (hb : bfBase e = true)
    (hq : qty dm σ e = some (.lv (.composite k tag) q)) (hqv : q.volatile = false)
    (hbf : bfOf dm σ k tag f = some b)
    (he : elabExpr n (.member e false f) s = .ok (v, s1)) :
    ∃ vb rn tr, PKeeps s s1 ∧ v = bitEV vb k tag rn (σ.cq k tag f).const b ∧
      memberOffset? σ.tags k tag rn = some (b.off, tr) ∧
      LEv dm ctx env vb.e (fun m => ev dm σ m e) ∧ vb.volatile = false ∧
      simpleLv vb.e = true ∧ vb.const = q.const := by
  obtain ⟨hpe, -⟩ := qty_bfBase e hb hq hqv
  cases n with
  | zero =>
    rw [elabExpr] at he
    simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Except.bind] at he
    split at he <;> cases he
  | succ n =>
  rw [elabExpr] at he
  el_simp at he
  obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
  obtain ⟨k1, f1, b1, l1, t1, q1, vol1, ev1⟩ := elab_ptr hs hc e n ha hpe h1
  dsimp only at he
  simp only [l1, t1, StateT.pure, pure, Except.pure] at he
  obtain ⟨rn, tr, hr, hsel⟩ := selectMember_bits (ha.keep k1) t1 hbf
  rw [hsel] at he
  simp only [Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨v0, rn, tr, k1, rfl, hr, ev1, vol1, elab_simple hs hc e n hb ha hpe h1, q1⟩


/-- What `qbf` gives: a bit-field `E.f`, where `E` has the shape
`bfBase`, of a structure or union that is not `const`, nor the
bit-field, nor volatile. -/
theorem qbf_some {l : Ast.Expr} {b : BitF} (h : qbf dm σ l = some b) :
    ∃ e f k tag q, l = .member e false f ∧ bfBase e = true ∧
      bfTy σ e = some (.composite k tag, q) ∧ (q.const || (σ.cq k tag f).const) = false ∧
      bfOf dm σ k tag f = some b ∧ q.volatile = false := by
  unfold qbf at h
  split at h
  · rename_i e f
    split at h
    · rename_i hb
      split at h
      · rename_i k tag q hty
        split at h
        · rename_i hq
          simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hq
          exact ⟨e, f, k, tag, q, rfl, hb, hty, by simp [hq], h, hq.1.2⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- What `qbfAsg` asks of a simple assignment to a bit-field. -/
theorem qbfAsg_some {l : Ast.Expr} {c : Option Cl} {kq : IntKind} (h : qbfAsg dm σ l c = some kq) :
    ∃ b kr ps, (qbf dm σ l = some b ∨ (qbf dm σ l = none ∧ qbfA dm σ l = some b)) ∧
      c.map Cl.vt = some (.int kr) ∧
      σ.ids scratchId = some (.obj (.int .ullong) {} ps) ∧ kq = bfKind dm b.kind b.width := by
  unfold qbfAsg at h
  split at h
  · rename_i b kr hb hc
    rcases hp : scratchPtr σ with _ | ps <;> simp only [hp, Option.isSome_none,
      Option.isSome_some, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Option.some.injEq] at h
    have hb' : qbf dm σ l = some b ∨ (qbf dm σ l = none ∧ qbfA dm σ l = some b) := by
      cases hq : qbf dm σ l <;> simp_all
    refine ⟨b, kr, ps, hb', hc, ?_, h.symm⟩
    unfold scratchPtr at hp
    split at hp <;> simp_all
  · cases h

/-- What `qbfStore` gives, step by step. -/
theorem qbfStore_ok {b : BitF} {ps : Pointer} {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    {m m' : Mem} {w : SV} {fp : BFoot} (h : qbfStore dm b ps r1 r2 m = .ok (w, m', fp)) :
    ∃ p m1 f1 v m2 f2 m3 y, r1 m = .ok (p, m1, f1) ∧ r2 m1 = .ok (v, m2, f2) ∧
      ({ p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) } : Pointer).prov
        ≠ ps.prov ∧
      writeInt dm m2 .ullong ps (dm.convert .ullong (dm.convert b.kind v.toInt)) = .ok m3 ∧
      readInt dm m3 .ullong ps = .ok y ∧
      bfStoreBytes dm { p.toPtr with addr := (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }
        b.bit b.width (bfBits b.width (dm.convert b.kind y) * 2 ^ (b.bit % 8)).toNat m3
        (bfCount b.bit b.width) = .ok m' ∧
      w = .int (bfValue dm b.kind b.width (bfBits b.width (dm.convert b.kind y))) := by
  unfold qbfStore at h
  obtain ⟨⟨p, m1, f1⟩, h1, h⟩ := qbind_ok'.1 h
  obtain ⟨⟨v, m2, f2⟩, h2, h⟩ := qbind_ok'.1 h
  dsimp only at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rename_i hne
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  obtain ⟨m3, h3, h⟩ := qbind_ok'.1 h
  obtain ⟨y, h4, h⟩ := qbind_ok'.1 h
  obtain ⟨m4, h5, h⟩ := qbind_ok'.1 h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, -⟩ := h
  exact ⟨p, m1, f1, v, m2, f2, m3, y, h1, h2, hne, lift_eq_ok.1 h3, lift_eq_ok.1 h4,
    lift_eq_ok.1 h5, rfl⟩

/-- What `qbfStore` asks of the reads of `r1` (§6.5p7): they touch
neither the bytes of the bit-field nor the implementation's object. -/
theorem qbfStore_rd {b : BitF} {ps : Pointer} {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    {m m' : Mem} {w : SV} {fp : BFoot} (h : qbfStore dm b ps r1 r2 m = .ok (w, m', fp))
    {p : SV} {m1 : Mem} {f1 : BFoot} (h1 : r1 m = .ok (p, m1, f1)) :
    hits [(⟨p.toPtr.prov, (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) + b.bit / 8⟩,
        bfCount b.bit b.width)] f1.rd = false ∧
      f1.rd.any (fun s => s.1.prov == ps.prov) = false := by
  unfold qbfStore at h
  rw [h1] at h
  obtain ⟨⟨v, m2, f2⟩, h2, h⟩ := qbind_ok'.1 (by simpa [bind, Except.bind] using h)
  dsimp only at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hh
  simpa using hh

/-! ## Storing a bit-field -/

/-- A store to one allocation leaves the bytes of the others as they
were. -/
theorem load_store_prov {m m' : Mem} {p q : Pointer} {bs : List MemByte} {al al' n : Nat}
    (h : m.storeBytes q bs al = .ok m') (hne : p.prov ≠ q.prov) :
    m'.loadBytes p n al' = m.loadBytes p n al' := by
  unfold Mem.loadBytes
  rw [check_store h]
  obtain ⟨id, off, a, hc, ha, -, rfl⟩ := storeBytes_ok h
  obtain ⟨a', ha', hq, -⟩ := Mem.check_some hc
  simp only [bind, Except.bind]
  split
  · rfl
  rename_i r hc'
  obtain ⟨j, off'⟩ := r
  obtain ⟨a2, ha2, hp, -⟩ := Mem.check_some hc'
  rw [List.getElem?_set]
  by_cases e : id = j
  · subst e
    exact absurd (hp.trans hq.symm) hne
  · simp only [e, ite_false]

theorem read_write_prov {m m' : Mem} {kp kq : IntKind} {p q : Pointer} {z : Int}
    (h : writeInt dm m kq q z = .ok m') (hne : p.prov ≠ q.prov) :
    readInt dm m' kp p = readInt dm m kp p := by
  unfold readInt
  unfold writeInt at h
  rw [load_store_prov h hne]

theorem ptrAdd_prov {m : Mem} {q p : Pointer} {n : Int} {s : Nat} (h : m.ptrAdd q n s = .ok p) :
    p.prov = q.prov := by
  unfold Mem.ptrAdd at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; rfl

/-- The bytes of a bit-field, stored (`bfStoreBytes`), leave the objects
of the other allocations as they were. -/
theorem bfStoreBytes_prov {q p : Pointer} {bit w U : Nat} {k : IntKind} (hne : p.prov ≠ q.prov) :
    ∀ (n : Nat) {m m' : Mem}, bfStoreBytes dm q bit w U m n = .ok m' →
      readInt dm m' k p = readInt dm m k p
  | 0, m, m', h => by cases h; rfl
  | n + 1, m, m', h => by
    simp only [bfStoreBytes] at h
    obtain ⟨m1, h1, h⟩ := mbind_ok.1 h
    obtain ⟨p1, hp1, h⟩ := mbind_ok.1 h
    have hp := ptrAdd_prov hp1
    split at h <;>
    · obtain ⟨o, -, h⟩ := mbind_ok.1 h
      obtain ⟨m2, h2, h⟩ := mbind_ok.1 h
      obtain ⟨-, -, h⟩ := mbind_ok.1 h
      cases h
      rw [read_write_prov h2 (by rw [hp]; exact hne), bfStoreBytes_prov hne n h1]

/-- The core simple assignment of an integer (§6.5.16.1p2): the value
stored, read again (§6.5.16p3). -/
theorem evalRv_assign_int (hc : ctx.dm = dm) {k k' : IntKind} {e1 e2 : Expr} {f : Nat}
    {m m2 m3 : Mem} {p : Pointer} {x y : Int}
    (h1 : evalLv ctx env f e1 m = .ok (p, m)) (h2 : evalRv ctx env f e2 m = .ok (.int k' x, m2))
    (h3 : writeInt dm m2 k p (dm.convert k x) = .ok m3) (h4 : readInt dm m3 k p = .ok y) :
    evalRv ctx env (f + 1) (.assign (.int k) e1 e2) m = .ok (.int k y, m3) := by
  rw [evalRv]
  unfold readInt at h4
  unfold writeInt at h3
  cases h5 : m3.loadBytes p (dm.sizeOf k) (dm.sizeOf k) with
  | error u => simp [h5, bind, Except.bind] at h4
  | ok bs =>
    simp only [h5, bind, Except.bind] at h4
    ev_simp [h1, h2, assignVal, storeVal, loadVal, Interp.sizeAlignOf, sizeAlign, hc, h3, h5, h4,
      set, StateT.set, MonadStateOf.set]

/-- The new value of byte `i` of a bit-field (`Elab.bitStores`), from the
bits `us` and, where the byte holds other bits, the byte as it is. -/
def bfByteRhs (dm : DataModel) (lv us : Expr) (bit w i : Nat) : Expr :=
  let lo := max (bit % 8) (8 * i) - 8 * i
  let hi := min (bit % 8 + w) (8 * i + 8) - 8 * i
  let lv' := elemLv dm (.int .uchar) lv (bit / 8 + i)
  let piece : Expr := if i == 0 then us else .binop .shr .uint us (.intConst .int (8 * i))
  let uc (e : Expr) : Expr := .cast (.int .uint) (.int .uchar) e
  if lo == 0 && hi == 8 then uc piece
  else
    let mask : Int := 2 ^ hi - 2 ^ lo
    let keep : Expr := .binop .band .uint
      (.cast (.int .uchar) (.int .uint) (.load (.int .uchar) lv')) (.intConst .uint (255 - mask))
    uc (.binop .bor .uint keep (.binop .band .uint piece (.intConst .uint mask)))

theorem bitStores_eq {lv us : Expr} {bit w : Nat} (hsw : bit % 8 + w ≤ dm.width .uint) :
    bitStores dm (fun i => elemLv dm (.int .uchar) lv i) bit w us =
      (List.range (bfCount bit w)).map fun i =>
        .assign (.int .uchar) (elemLv dm (.int .uchar) lv (bit / 8 + i)) (bfByteRhs dm lv us bit w i) := by
  have hwk : bitWork dm bit w = .uint := by simp [bitWork, hsw]
  simp only [bitStores, hwk, bfByteRhs, bfCount]
  congr 1
  funext i
  split <;> rfl

/-- The core lvalue of byte `j` of the bytes from the lvalue `lv`. -/
theorem LEv.elem (hc : ctx.dm = dm) {lv : Expr} {r : Mem → Except UB SV}
    (h : LEv dm ctx env lv r) {j : Nat} (hj : (j : Int) ≤ dm.maxValue (pdKind dm)) :
    LEv dm ctx env (elemLv dm (.int .uchar) lv j)
      (fun m => (r m).bind fun v => (m.ptrAdd v.toPtr j 1).map .ptr) := by
  let σ0 : PEnv := { ids := fun _ => none }
  have hsz : sizeAlign ctx.dm ctx.tenv (.int .uchar) = some (szOf dm σ0.tags (.int .uchar), 1) := by
    rw [hc]; rfl
  have hmin : dm.minValue (ptrdiffKind dm) ≤ 0 := by
    unfold DataModel.minValue
    split
    · exact Int.neg_nonpos_of_nonneg (Int.pow_nonneg (by decide))
    · exact Int.le_refl 0
  have h1 := LEv.deref (REv.ptrAdd (q := {}) (k := ptrdiffKind dm) hsz (REv.decay h)
    (REv.const hc ⟨Int.le_trans hmin (Int.natCast_nonneg j), hj⟩))
  refine h1.mono fun m _ v hv => ?_
  obtain ⟨w, hw, hv⟩ := bind_ok.1 hv
  cases hp : m.ptrAdd w.toPtr j 1 with
  | error _ => simp [hp, Except.map] at hv
  | ok p =>
    simp only [hp, Except.map, Except.ok.injEq] at hv
    subst hv
    have hsz1 : szOf dm σ0.tags (.int .uchar) = 1 := rfl
    simp [hw, Except.bind, padd, hsz1, hp, SV.toInt, Functor.map, Except.map]

/-- A store keeps the sizes of the allocations and the functions where
they are: it changes only bytes. -/
theorem Small.storeW {m m' : Mem} {k : IntKind} {p : Pointer} {z : Int} (hm : Small dm ctx m)
    (h : writeInt dm m k p z = .ok m') : Small dm ctx m' := by
  unfold writeInt at h
  have hwf := store_wf hm.2.2.1 h
  obtain ⟨id, off, a, -, ha, -, rfl⟩ := storeBytes_ok h
  refine ⟨?_, hm.2.1.keep (fun i b hb => ?_) (fun i a' ha' hl => ?_), hwf,
    hm.2.2.2.of rfl fun b hb => ?_⟩
  rotate_right
  · rcases List.mem_or_eq_of_mem_set hb with hb | rfl
    · exact ⟨b, hb, rfl, rfl⟩
    · exact ⟨a, List.mem_of_getElem? ha, rfl, rfl⟩
  · intro b hb
    rcases List.mem_or_eq_of_mem_set hb with hb | rfl
    · exact hm.1 b hb
    · exact hm.1 a (List.mem_of_getElem? ha)
  · by_cases e : id = i
    · subst e
      rw [ha] at hb
      cases hb
      exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, rfl, rfl⟩
    · exact ⟨b, by rw [List.getElem?_set_ne e]; exact hb, rfl, rfl⟩
  · have := (List.getElem?_eq_some_iff.1 ha').1
    simp only [List.length_set] at this
    omega

/-- One byte of a bit-field stored (`Elab.bitStores`), as `bfStoreBytes`
stores it, in a memory where the bits `us` are `R`. -/
theorem bfByteStep (hs : PSane dm) (hc : ctx.dm = dm) {lv : Expr} {Q : Pointer}
    {RL : Mem → Except UB SV} (hl : LEv dm ctx env lv RL) {us : Expr} {R : Mem → Except UB Int}
    (hus : REv dm ctx env us (.int .uint) (fun m => (R m).map .int))
    (hR : ∀ m U, R m = .ok U → 0 ≤ U ∧ U < 2 ^ dm.width .uint) {bit w i : Nat}
    (hi : i < bfCount bit w) (hsw : bit % 8 + w ≤ dm.width .uint)
    (hj : ((bit / 8 + bfCount bit w : Nat) : Int) ≤ dm.maxValue (pdKind dm))
    {M0 M M' : Mem} {U : Int} (hM : Small dm ctx M) (hRM : R M = .ok U)
    (hQM : RL M = .ok (.ptr Q))
    (h0 : bfStoreBytes dm Q bit w U.toNat M0 i = .ok M)
    (h1 : bfStoreBytes dm Q bit w U.toNat M0 (i + 1) = .ok M') :
    Small dm ctx M' ∧ ∃ N, ∀ f, N ≤ f → ∃ v, evalRv ctx env f
      (.assign (.int .uchar) (elemLv dm (.int .uchar) lv (bit / 8 + i)) (bfByteRhs dm lv us bit w i)) M =
        .ok (v, M') := by
  have hi' : 8 * i < bit % 8 + w := by simp only [bfCount] at hi; omega
  have hji : ((bit / 8 + i : Nat) : Int) ≤ dm.maxValue (pdKind dm) :=
    Int.le_trans (by push_cast; omega) hj
  obtain ⟨N1, hN1⟩ := LEv.elem hc hl hji
  obtain ⟨N2, hN2⟩ := REv.bitByte hs hc hl hus hR hi' hsw hji
  simp only [bfStoreBytes, h0] at h1
  obtain ⟨M1, e1, h1⟩ := mbind_ok.1 h1
  cases e1
  obtain ⟨p, hp, h1⟩ := mbind_ok.1 h1
  -- the value stored, as the core computes it
  have hval : ∃ old : Int, (if bfMask bit w i = 255 then (pure 0 : Except UB Int)
      else readInt dm M .uchar p) = .ok old ∧
      (do let m'' ← writeInt dm M .uchar p ↑(bfByte bit w i U.toNat old.toNat)
          let _ ← readInt dm m'' .uchar p
          pure m'') = .ok M' ∧
      ((R M).bind fun U => if bfMask bit w i = 255 then .ok (SV.int (bfByte bit w i U.toNat 0))
        else (RL M).bind fun v =>
          (M.ptrAdd v.toPtr ((bit / 8 + i : Nat) : Int) 1).bind fun p =>
            (readInt dm M .uchar p).map fun b => SV.int (bfByte bit w i U.toNat b.toNat)) =
        .ok (SV.int (bfByte bit w i U.toNat old.toNat)) := by
    split at h1
    · rename_i hm
      obtain ⟨o, ho, h1⟩ := mbind_ok.1 h1
      cases ho
      refine ⟨0, by simp [hm, pure, Except.pure], h1, ?_⟩
      simp [hRM, hm, Except.bind]
    · rename_i hm
      obtain ⟨o, ho, h1⟩ := mbind_ok.1 h1
      refine ⟨o, by simp [hm, ho], h1, ?_⟩
      simp only [hRM, hm, Except.bind, ↓reduceIte, hQM, SV.toPtr_ptr, hp, ho, Except.map]
  obtain ⟨old, -, h1, hv⟩ := hval
  obtain ⟨M2, hw, h1⟩ := mbind_ok.1 h1
  obtain ⟨z, hz, h1⟩ := mbind_ok.1 h1
  cases h1
  refine ⟨hM.storeW hw, max N1 N2 + 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  obtain ⟨q, hq, hlv⟩ := hN1 f (by omega) M hM (.ptr p)
    (by simp only [hQM, Except.bind, SV.toPtr_ptr, hp, Except.map])
  cases hq
  obtain ⟨-, hrv⟩ := hN2 f (by omega) M hM _ hv
  have hlt := bfByte_lt bit w i U.toNat old.toNat
  have hconv : dm.convert .uchar (bfByte bit w i U.toNat old.toNat : Int) =
      (bfByte bit w i U.toNat old.toNat : Int) := by
    rw [convert_uchar]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hrv' : evalRv ctx env f (bfByteRhs dm lv us bit w i) M =
      .ok (.int .uchar (bfByte bit w i U.toNat old.toNat : Int), M) := hrv
  exact ⟨_, evalRv_assign_int hc hlv hrv' (by rw [hconv]; exact hw) hz⟩

theorem evalRv_comma {a b : Expr} {f : Nat} {m m1 m2 : Mem} {v1 v2 : Value}
    (h1 : evalRv ctx env f a m = .ok (v1, m1)) (h2 : evalRv ctx env f b m1 = .ok (v2, m2)) :
    evalRv ctx env (f + 1) (.comma a b) m = .ok (v2, m2) := by
  rw [evalRv]; simp [bind, StateT.bind, Except.bind, h1, h2]

theorem evalRv_castInt (hc : ctx.dm = dm) {ce : Expr} {src : CType} {k k' : IntKind} {f : Nat}
    {m m2 : Mem} {x : Int} (h : evalRv ctx env f ce m = .ok (.int k' x, m2)) :
    evalRv ctx env (f + 1) (.cast src (.int k) ce) m = .ok (.int k (dm.convert k x), m2) := by
  rw [evalRv]
  ev_simp [h, Interp.castVal, hc]

theorem bfStoreBytes_prefix {q : Pointer} {bit w U : Nat} {m : Mem} :
    ∀ {n : Nat} {m' : Mem}, bfStoreBytes dm q bit w U m n = .ok m' → ∀ i, i ≤ n →
      ∃ M, bfStoreBytes dm q bit w U m i = .ok M
  | 0, m', h, i, hi => ⟨m', by rw [show i = 0 by omega]; exact h⟩
  | n + 1, m', h, i, hi => by
    by_cases e : i = n + 1
    · exact ⟨m', e ▸ h⟩
    · simp only [bfStoreBytes] at h
      obtain ⟨M1, h1, -⟩ := mbind_ok.1 h
      exact bfStoreBytes_prefix h1 i (by omega)

theorem bfStoreBytes_small {q : Pointer} {bit w U : Nat} {m : Mem} (hm : Small dm ctx m) :
    ∀ {n : Nat} {m' : Mem}, bfStoreBytes dm q bit w U m n = .ok m' → Small dm ctx m'
  | 0, m', h => by cases h; exact hm
  | n + 1, m', h => by
    simp only [bfStoreBytes] at h
    obtain ⟨M1, h1, h⟩ := mbind_ok.1 h
    obtain ⟨p, -, h⟩ := mbind_ok.1 h
    split at h <;>
    · obtain ⟨o, -, h⟩ := mbind_ok.1 h
      obtain ⟨M2, h2, h⟩ := mbind_ok.1 h
      obtain ⟨-, -, h⟩ := mbind_ok.1 h
      cases h
      exact (bfStoreBytes_small hm h1).storeW h2

/-- The value of the scratch object, converted back to `k`. -/
def bfScratch (core : Ident) (k : IntKind) : Expr :=
  .cast (.int .ullong) (.int k) (.load (.int .ullong) (.var core))

/-- The bits the elaborator stores (`Elab.bitAssign`), from the scratch
object: the value converted to `unsigned int`, masked and shifted. -/
def bfStored (dm : DataModel) (core : Ident) (bit w : Nat) (k : IntKind) : Expr :=
  let v := bfScratch core k
  let u : Expr := if k == .uint then v else .cast (.int k) (.int .uint) v
  let u := if w ≥ dm.width .uint then u else .binop .band .uint u (.intConst .uint (2 ^ w - 1))
  if bit % 8 == 0 then u else .binop .shl .uint u (.intConst .int (bit % 8 : Nat))

/-- The core expression of a simple assignment to the bit-field at bit
`bit`, of width `w` and declared type `k`, of the bytes of the lvalue
`lv`, of the value `ve` (`Elab.bitAssign`). -/
def bfStoreExpr (dm : DataModel) (lv : Expr) (core : Ident) (ve : Expr) (bit w : Nat)
    (k : IntKind) : Expr :=
  let stored := bfStored dm core bit w k
  .comma (.assign (.int .ullong) (.var core) (.cast (.int k) (.int .ullong) ve))
    (((List.range (bfCount bit w)).map fun i =>
      Expr.assign (.int .uchar) (elemLv dm (.int .uchar) lv (bit / 8 + i))
        (bfByteRhs dm lv stored bit w i)).foldr (fun a acc => Expr.comma a acc)
      (Elab.bitValue dm .uint (if bit % 8 == 0 then stored
        else .binop .shr .uint stored (.intConst .int (bit % 8 : Nat))) w k))

/-- A simple assignment to a bit-field (`Elab.bitAssign`): the core
stores the value in the scratch object, then the bytes of the bit-field,
as `bfStoreBytes` does, and gives the value of the bit-field after the
store (§6.5.16p3, §6.5.16.1p2), in the memory the surface semantics
gives. -/
theorem bfStore_core (hs : PSane dm) (hc : ctx.dm = dm) {lv : Expr} {Q : Pointer}
    {RL : Mem → Except UB SV} (hl : LEv dm ctx env lv RL)
    {core : Ident} {ps : Pointer} (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps)
    (hne : Q.prov ≠ ps.prov)
    {bit w : Nat} {k : IntKind} (hk : bfType k = true) (hw0 : 0 < w) (hwk : w ≤ dm.width k)
    (hsw : bit % 8 + w ≤ dm.width .uint)
    (hj : ((bit / 8 + bfCount bit w : Nat) : Int) ≤ dm.maxValue (pdKind dm))
    {ve : Expr} {m m2 m3 m4 : Mem} {k' : IntKind} {x y : Int} (hm : Small dm ctx m)
    (hm2 : Small dm ctx m2)
    (hv : ∃ N, ∀ f, N ≤ f → evalRv ctx env f ve m = .ok (.int k' x, m2))
    (h3 : writeInt dm m2 .ullong ps (dm.convert .ullong x) = .ok m3)
    (h3r : readInt dm m3 .ullong ps = .ok y)
    (h4 : bfStoreBytes dm Q bit w (bfBits w (dm.convert k y) * 2 ^ (bit % 8)).toNat m3
      (bfCount bit w) = .ok m4)
    (hQ : ∀ i M, i < bfCount bit w →
      bfStoreBytes dm Q bit w (bfBits w (dm.convert k y) * 2 ^ (bit % 8)).toNat m3 i = .ok M →
      RL M = .ok (.ptr Q)) :
    Small dm ctx m4 ∧ Fits dm (.int (bitKind dm k w)) (.int (bfValue dm k w (bfBits w (dm.convert k y)))) ∧
      ∃ N, ∀ f, N ≤ f → evalRv ctx env f (bfStoreExpr dm lv core ve bit w k) m =
        .ok (.int (bitKind dm k w) (bfValue dm k w (bfBits w (dm.convert k y))), m4) := by
  have hm3 : Small dm ctx m3 := hm2.storeW h3
  let X := dm.convert k y
  let U : Int := bfBits w X * 2 ^ (bit % 8)
  -- the scratch object, read in the memories after the first store
  let R0 : Mem → Except UB Int := fun m => (readInt dm m .ullong ps).map (dm.convert k)
  have hv0 : REv dm ctx env (bfScratch core k) (.int k) (fun m => (R0 m).map .int) := by
    refine (REv.cast hs.sane hc (REv.load_int (k := .ullong) hs.sane hc (LEv.var hsc))
      (.int .ullong) (k := k)).mono fun m _ v hv => ?_
    simp only [R0] at hv
    cases h : readInt dm m .ullong ps with
    | error _ => simp [h, Except.map] at hv
    | ok z =>
      simp only [h, Except.map, Except.ok.injEq] at hv
      subst hv
      simp only [Except.bind, SV.toPtr_ptr, h, Except.map, SV.toInt]
  have hr0 : ∀ m x, R0 m = .ok x → dm.inRange k x := by
    intro m x h
    simp only [R0] at h
    cases h' : readInt dm m .ullong ps with
    | error _ => simp [h', Except.map] at h
    | ok z =>
      simp only [h', Except.map, Except.ok.injEq] at h
      subst h
      exact dm.convert_inRange _ _ (hs.sane.width k)
  have hsh := REv.bitsShifted hs hc hv0 hr0 hk hw0 hsw
  have hres := REv.bitStored hs hc hsh hk hw0 hwk hsw
  let R1 : Mem → Except UB Int := fun m => (R0 m).map fun x => bfBits w x * 2 ^ (bit % 8)
  have hus : REv dm ctx env (bfStored dm core bit w k) (.int .uint) (fun m => (R1 m).map .int) := by
    refine hsh.mono fun m _ v hv => ?_
    simp only [R1] at hv
    cases h : R0 m with
    | error _ => simp [h, Except.map] at hv
    | ok z => simp only [h, Except.map] at hv ⊢; exact hv
  have hW := width_uint (dm := dm)
  have hR1 : ∀ m U, R1 m = .ok U → 0 ≤ U ∧ U < 2 ^ dm.width .uint := by
    intro m U h
    simp only [R1] at h
    cases h' : R0 m with
    | error _ => simp [h', Except.map] at h
    | ok z =>
      simp only [h', Except.map, Except.ok.injEq] at h
      subst h
      have hpw : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
      have hb0 : 0 ≤ bfBits w z := Int.emod_nonneg _ (Int.ne_of_gt hpw)
      have hb1 : bfBits w z < 2 ^ w := Int.emod_lt_of_pos _ hpw
      have hps : (0 : Int) < 2 ^ (bit % 8) := Int.pow_pos (by decide)
      refine ⟨Int.mul_nonneg hb0 (Int.le_of_lt hps), ?_⟩
      have e : (2 : Int) ^ (w + bit % 8) = 2 ^ w * 2 ^ (bit % 8) := Int.pow_add _ _ _
      have h1 : bfBits w z * 2 ^ (bit % 8) < 2 ^ (w + bit % 8) := by
        rw [e]; exact Int.mul_lt_mul_of_pos_right hb1 hps
      exact Int.lt_of_lt_of_le h1 (ipow_le (by omega))
  -- the scratch object holds `y` from the first store on
  have hRM : ∀ i M, bfStoreBytes dm Q bit w U.toNat m3 i = .ok M → R1 M = .ok U := by
    intro i M h
    simp only [R1, R0]
    rw [bfStoreBytes_prov (k := .ullong) (Ne.symm hne) i h, h3r]
    rfl
  -- the bytes, then the value
  have hchain : ∀ d j M, j + d = bfCount bit w → bfStoreBytes dm Q bit w U.toNat m3 j = .ok M →
      Small dm ctx M → ∃ N, ∀ f, N ≤ f → evalRv ctx env f
        (((List.range' j d).map fun i =>
          Expr.assign (.int .uchar) (elemLv dm (.int .uchar) lv (bit / 8 + i))
            (bfByteRhs dm lv (bfStored dm core bit w k) bit w i)).foldr (fun a acc => Expr.comma a acc)
          (Elab.bitValue dm .uint (if bit % 8 == 0 then bfStored dm core bit w k
            else .binop .shr .uint (bfStored dm core bit w k) (.intConst .int (bit % 8 : Nat))) w k))
        M = .ok (.int (bitKind dm k w) (bfValue dm k w (bfBits w X)), m4) := by
    intro d
    induction d with
    | zero =>
      intro j M hjd hM hsm
      simp only [Nat.add_zero] at hjd
      subst hjd
      rw [h4] at hM
      cases hM
      obtain ⟨N, hN⟩ := hres
      refine ⟨N, fun f hf => ?_⟩
      exact (hN f hf m4 hsm _ (by
        simp only [R0]
        rw [bfStoreBytes_prov (k := .ullong) (Ne.symm hne) _ h4, h3r]
        rfl)).2
    | succ d ih =>
      intro j M hjd hM hsm
      obtain ⟨M', hM'⟩ := bfStoreBytes_prefix h4 (j + 1) (by omega)
      obtain ⟨hsm', N1, hN1⟩ := bfByteStep hs hc hl hus hR1 (i := j) (by omega) hsw hj hsm
        (hRM j M hM) (hQ j M (by omega) hM) hM hM'
      obtain ⟨N2, hN2⟩ := ih (j + 1) M' (by omega) hM' hsm'
      refine ⟨max N1 N2 + 1, fun f hf => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      obtain ⟨v1, h1⟩ := hN1 f (by omega)
      rw [List.range'_succ, List.map_cons, List.foldr_cons]
      exact evalRv_comma h1 (hN2 f (by omega))
  obtain ⟨N3, hN3⟩ := hchain (bfCount bit w) 0 m3 (by omega) rfl hm3
  -- the first store, in the scratch object
  obtain ⟨Nv, hNv⟩ := hv
  obtain ⟨N0, hN0⟩ := LEv.var (dm := dm) (ctx := ctx) (env := env) hsc
  have hcc : dm.convert .ullong (dm.convert .ullong x) = dm.convert .ullong x :=
    convert_convert hs.sane _ _
  have hm4 := bfStoreBytes_small hm3 h4
  have hfit : Fits dm (.int (bitKind dm k w)) (.int (bfValue dm k w (bfBits w X))) := by
    obtain ⟨N, hN⟩ := hres
    exact (hN N (Nat.le_refl _) m4 hm4 _ (by
      simp only [R0]
      rw [bfStoreBytes_prov (k := .ullong) (Ne.symm hne) _ h4, h3r]
      rfl)).1
  refine ⟨hm4, hfit, max (max N0 Nv) N3 + 3, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 3 := ⟨f - 3, by omega⟩
  obtain ⟨q, hq, hlv⟩ := hN0 (g + 1) (by omega) m hm _ rfl
  cases hq
  have hcast := evalRv_castInt (src := .int k) (k := .ullong) hc (hNv g (by omega))
  have hset := evalRv_assign_int hc hlv hcast (by rw [hcc]; exact h3) h3r
  exact evalRv_comma hset (by rw [List.range_eq_range']; exact hN3 (g + 2) (by omega))


/-- The elaborator on a simple assignment of `ve` to a bit-field whose
lvalue names an object or a member of one, not volatile, where its own
object is in scope (`Elab.bitAssign`): the core expression `bfStoreExpr`,
which keeps the state. -/
theorem bitAssign_simple {s : Elab.St} {vb : EV} {k : CompositeKind} {tag rn : String} {c : Bool}
    {b : BitF} {ve : Expr} {core : Ident} {qt : QType} {st : Bool} {ag : Bool} (hd : s.dm = dm)
    (hsimple : (!simpleLv vb.e && !(ag && effectFree vb.e)) = false)
    (hvol : vb.volatile = false) (hk : bfType b.kind = true)
    (hsw : b.bit % 8 + b.width ≤ dm.width .uint)
    (hsc : s.ids.findSome? (·.lookup scratchName) = some (.var core qt st)) :
    bitAssign (bitEV vb k tag rn c b) (fun _ => pure ve) false true ag none s =
      .ok ({ e := bfStoreExpr dm (.member vb.e k tag rn) core ve b.bit b.width b.kind,
             t := .int (bitKind dm b.kind b.width) }, s) := by
  have hwk : bitWork dm b.bit b.width = .uint := by simp [bitWork, hsw]
  have hku : (b.kind == .ullong) = false := by
    cases h : b.kind <;> simp_all [bfType]
  have hcond : ¬ (simpleLv (.member vb.e k tag rn) = false ∧
      (ag = false ∨ effectFree (.member vb.e k tag rn) = false)) := by
    simp only [simpleLv, effectFree]
    revert hsimple
    cases simpleLv vb.e <;> cases ag <;> cases effectFree vb.e <;> simp
  unfold bitAssign
  simp [bitEV, hcond, hvol, hd, hwk, hku, scratchVar, lookupId, hsc, bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
    Except.bind, bfStoreExpr, bfStored, bfScratch, bitStores_eq hsw]

/-! ## Postfix increment and decrement, and frames -/

theorem find_zipIdx_set {α : Type} (P : α → Bool) (x : α) :
    ∀ (l : List α) (i k : Nat), (∀ y, l[i]? = some y → P x = P y) →
      (((l.set i x).zipIdx k).find? fun q => P q.1).map (·.2) =
        ((l.zipIdx k).find? fun q => P q.1).map (·.2)
  | [], _, _, _ => rfl
  | a :: l, 0, k, h => by
    have := h a rfl
    simp only [List.set_cons_zero, List.zipIdx_cons, List.find?_cons, this]
    split <;> rfl
  | a :: l, i + 1, k, h => by
    simp only [List.set_cons_succ, List.zipIdx_cons, List.find?_cons]
    split
    · rfl
    · exact find_zipIdx_set P x l i (k + 1) (fun y hy => h y (by simpa using hy))

/-- A store changes the bytes of one allocation only: what an integer
converts to as a pointer stays (TS 6010), and so does how bytes decode
as a pointer. -/
theorem storeBytes_decodePtr {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (h : m.storeBytes p bs al = .ok m') : m'.decodePtr = m.decodePtr := by
  obtain ⟨id, off, a, -, ha, -, rfl⟩ := storeBytes_ok h
  have hr : ∀ v, Mem.recoverProvenance { m with allocs := m.allocs.set id { a with bytes := Mem.writeAt a.bytes off bs } } v
      = m.recoverProvenance v := by
    intro v
    have e := find_zipIdx_set (fun a : Allocation =>
        a.exposed && a.live && a.kind == .object && a.base ≤ v && v ≤ a.base + a.size)
      { a with bytes := Mem.writeAt a.bytes off bs } m.allocs id 0 (fun y hy => by
        rw [ha] at hy; cases hy; rfl)
    unfold Mem.recoverProvenance
    revert e
    generalize List.find? _ _ = x
    generalize List.find? _ _ = y
    intro e
    rcases x with _ | ⟨_, i⟩ <;> rcases y with _ | ⟨_, j⟩ <;> simp_all
  funext bs'
  simp only [Mem.decodePtr, Mem.intToPtr, hr]

theorem ptrAdd_addr {m : Mem} {q p : Pointer} {n : Int} {s : Nat} (h : m.ptrAdd q n s = .ok p) :
    (p.addr : Int) = q.addr + n * s := by
  unfold Mem.ptrAdd at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        rename_i hlt
        simp only
        omega


/-- The bytes of a bit-field, stored (`bfStoreBytes`), in a well-formed
memory, leave the bytes apart from them as they were, and how bytes
decode as a pointer. -/
theorem bfStoreBytes_load {q A : Pointer} {bit w U n0 N al : Nat}
    (hap : Apart A N ⟨q.prov, q.addr + bit / 8⟩ n0) :
    ∀ (n : Nat) {m m' : Mem}, n ≤ n0 → m.WF → bfStoreBytes dm q bit w U m n = .ok m' →
      m'.loadBytes A N al = m.loadBytes A N al ∧ m'.decodePtr = m.decodePtr ∧ m'.WF
  | 0, m, m', _, hw, h => by cases h; exact ⟨rfl, rfl, hw⟩
  | n + 1, m, m', hn, hw, h => by
    simp only [bfStoreBytes] at h
    obtain ⟨m1, h1, h⟩ := mbind_ok.1 h
    obtain ⟨p1, hp1, h⟩ := mbind_ok.1 h
    obtain ⟨e1, e2, hw1⟩ := bfStoreBytes_load hap n (by omega) hw h1
    have hpp := ptrAdd_prov hp1
    have hpa := ptrAdd_addr hp1
    have hap' : ∀ z : Int, Apart A N p1 (Mem.encodeInt (dm.sizeOf .uchar) z).length := by
      intro z
      rw [encodeInt_length]
      have h1 : dm.sizeOf .uchar = 1 := rfl
      rw [h1]
      rcases hap with hap | hap | hap
      · exact .inl (by rw [hpp]; exact hap)
      · simp only at hap
        exact .inr (.inl (by omega))
      · simp only at hap
        exact .inr (.inr (by omega))
    split at h <;>
    · obtain ⟨o, -, h⟩ := mbind_ok.1 h
      obtain ⟨m2, h2, h⟩ := mbind_ok.1 h
      obtain ⟨-, -, h⟩ := mbind_ok.1 h
      cases h
      unfold writeInt at h2
      exact ⟨(load_store_apart hw1 h2 (hap' _)).trans e1, (storeBytes_decodePtr h2).trans e2,
        store_wf hw1 h2⟩


/-- The bits the elaborator stores (`Elab.bitAssign`) from the value `v`
of the declared kind `k`: converted to `unsigned int`, masked to the
width and shifted to the first bit of the bit-field in its bytes. -/
def bfStoredOf (dm : DataModel) (v : Expr) (bit w : Nat) (k : IntKind) : Expr :=
  let u : Expr := if k == .uint then v else .cast (.int k) (.int .uint) v
  let u := if w ≥ dm.width .uint then u else .binop .band .uint u (.intConst .uint (2 ^ w - 1))
  if bit % 8 == 0 then u else .binop .shl .uint u (.intConst .int (bit % 8 : Nat))

/-- The stores of the bytes of the bit-field at bit `bit`, of width `w`,
of the lvalue `lv`, of the bits `us` (`Elab.bitStores`), one after the
other, before `last`. -/
def bfBytesExpr (dm : DataModel) (lv us : Expr) (bit w : Nat) (last : Expr) : Expr :=
  ((List.range (bfCount bit w)).map fun i =>
    Expr.assign (.int .uchar) (elemLv dm (.int .uchar) lv (bit / 8 + i)) (bfByteRhs dm lv us bit w i)).foldr
    (fun a acc => Expr.comma a acc) last

/-- The core expression of `E++` or `E--` on the bit-field `b` of the
bytes of the lvalue `lv` (`Elab.bitAssign` with `post`): the value read
kept in the scratch object `core`, the bytes stored from the new value
`ve`, computed from it, and the value read as the value. -/
def bfPostExpr (dm : DataModel) (lv : Expr) (core : Ident) (b : BitF) (ve : Expr) : Expr :=
  .comma (.assign (.int .ullong) (.var core)
      (.cast (.int (bitKind dm b.kind b.width)) (.int .ullong) (bitRV dm lv b).e))
    (bfBytesExpr dm lv (bfStoredOf dm ve b.bit b.width b.kind) b.bit b.width
      (.cast (.int .ullong) (.int (bitKind dm b.kind b.width)) (.load (.int .ullong) (.var core))))

/-- The stores of the bytes of a bit-field (`bfBytesExpr`), of the bits
`us` that are `R` in each memory on the way, as `bfStoreBytes` stores
them, then `last`. -/
theorem bfBytes_core (hs : PSane dm) (hc : ctx.dm = dm) {lv : Expr} {Q : Pointer}
    {RL : Mem → Except UB SV} (hl : LEv dm ctx env lv RL) {us last : Expr}
    {R : Mem → Except UB Int}
    (hus : REv dm ctx env us (.int .uint) (fun m => (R m).map .int))
    (hR : ∀ m U, R m = .ok U → 0 ≤ U ∧ U < 2 ^ dm.width .uint) {bit w : Nat}
    (hsw : bit % 8 + w ≤ dm.width .uint)
    (hj : ((bit / 8 + bfCount bit w : Nat) : Int) ≤ dm.maxValue (pdKind dm))
    {m3 m4 : Mem} {U : Int} {v : Value}
    (h4 : bfStoreBytes dm Q bit w U.toNat m3 (bfCount bit w) = .ok m4)
    (hRM : ∀ i M, i < bfCount bit w → bfStoreBytes dm Q bit w U.toNat m3 i = .ok M → R M = .ok U)
    (hQ : ∀ i M, i < bfCount bit w → bfStoreBytes dm Q bit w U.toNat m3 i = .ok M →
      RL M = .ok (.ptr Q))
    (hlast : ∃ N, ∀ f, N ≤ f → evalRv ctx env f last m4 = .ok (v, m4)) :
    ∀ d j M, j + d = bfCount bit w → bfStoreBytes dm Q bit w U.toNat m3 j = .ok M →
      Small dm ctx M → ∃ N, ∀ f, N ≤ f → evalRv ctx env f
        (((List.range' j d).map fun i =>
          Expr.assign (.int .uchar) (elemLv dm (.int .uchar) lv (bit / 8 + i))
            (bfByteRhs dm lv us bit w i)).foldr (fun a acc => Expr.comma a acc) last) M =
          .ok (v, m4) := by
  intro d
  induction d with
  | zero =>
    intro j M hjd hM hsm
    simp only [Nat.add_zero] at hjd
    subst hjd
    rw [h4] at hM
    cases hM
    exact hlast
  | succ d ih =>
    intro j M hjd hM hsm
    obtain ⟨M', hM'⟩ := bfStoreBytes_prefix h4 (j + 1) (by omega)
    obtain ⟨hsm', N1, hN1⟩ := bfByteStep hs hc hl hus hR (i := j) (by omega) hsw hj hsm
      (hRM j M (by omega) hM) (hQ j M (by omega) hM) hM hM'
    obtain ⟨N2, hN2⟩ := ih (j + 1) M' (by omega) hM' hsm'
    refine ⟨max N1 N2 + 1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨v1, h1⟩ := hN1 f (by omega)
    rw [List.range'_succ, List.map_cons, List.foldr_cons]
    exact evalRv_comma h1 (hN2 f (by omega))


/-- `E++` or `E--` on a bit-field (`Elab.bitAssign` with `post`): the
core reads the bit-field, keeps the value in the scratch object, stores
the bytes as `bfStoreBytes` does, from the new value `ve` it computes
from the scratch object (`G` of what it holds), and gives the value
read (§6.5.2.4p2), in the memory the surface semantics gives. -/
theorem bfPost_core (hs : PSane dm) (hc : ctx.dm = dm) {lv : Expr} {Q : Pointer}
    {RL : Mem → Except UB SV} (hl : LEv dm ctx env lv RL)
    {core : Ident} {ps : Pointer} (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps)
    (hne : Q.prov ≠ ps.prov) {b : BitF} (hk : bfType b.kind = true) (hw0 : 0 < b.width)
    (hsw : b.bit % 8 + b.width ≤ dm.width .uint)
    (hj : ((b.bit / 8 + bfCount b.bit b.width : Nat) : Int) ≤ dm.maxValue (pdKind dm))
    {ve : Expr} {G : Except UB Int → Except UB SV}
    (hve : REv dm ctx env ve (.int b.kind) (fun m => G (readInt dm m .ullong ps)))
    {m m2 m3 m4 : Mem} {x y X : Int} (hm : Small dm ctx m) (hm2 : Small dm ctx m2)
    (hread : ∃ N, ∀ f, N ≤ f → evalRv ctx env f (bitRV dm lv b).e m =
      .ok (.int (bitKind dm b.kind b.width) x, m2))
    (h3 : writeInt dm m2 .ullong ps (dm.convert .ullong x) = .ok m3)
    (h3r : readInt dm m3 .ullong ps = .ok y)
    (hG : G (.ok y) = .ok (.int X))
    (h4 : bfStoreBytes dm Q b.bit b.width (bfBits b.width X * 2 ^ (b.bit % 8)).toNat m3
      (bfCount b.bit b.width) = .ok m4)
    (hQ : ∀ i M, i < bfCount b.bit b.width →
      bfStoreBytes dm Q b.bit b.width (bfBits b.width X * 2 ^ (b.bit % 8)).toNat m3 i = .ok M →
      RL M = .ok (.ptr Q)) :
    Small dm ctx m4 ∧ ∃ N, ∀ f, N ≤ f → evalRv ctx env f (bfPostExpr dm lv core b ve) m =
      .ok (.int (bitKind dm b.kind b.width) (dm.convert (bitKind dm b.kind b.width) y), m4) := by
  have hm3 : Small dm ctx m3 := hm2.storeW h3
  have hm4 := bfStoreBytes_small hm3 h4
  let rk := bitKind dm b.kind b.width
  let RV : Mem → Except UB Int := fun m => (G (readInt dm m .ullong ps)).bind fun v =>
    match v with
    | .int z => if dm.inRange b.kind z then .ok z else .error .invalidDeref
    | _ => .error .invalidDeref
  have hRV : ∀ m z, RV m = .ok z → dm.inRange b.kind z := by
    intro m z h
    simp only [RV] at h
    cases h' : G (readInt dm m .ullong ps) with
    | error _ => simp [h', Except.bind] at h
    | ok v =>
      simp only [h', Except.bind] at h
      split at h
      · split at h
        · cases h; assumption
        · cases h
      · cases h
  have hve' : REv dm ctx env ve (.int b.kind) (fun m => (RV m).map .int) := by
    refine hve.mono fun m _ v hv => ?_
    simp only [RV] at hv
    cases h' : G (readInt dm m .ullong ps) with
    | error _ => simp [h', Except.bind, Except.map] at hv
    | ok w =>
      simp only [h', Except.bind] at hv
      split at hv
      · split at hv
        · simp only [Except.map, Except.ok.injEq] at hv; subst hv; rfl
        · cases hv
      · cases hv
  have hsh := REv.bitsShifted hs hc hve' hRV hk hw0 hsw
  let R1 : Mem → Except UB Int := fun m => (RV m).map fun x => bfBits b.width x * 2 ^ (b.bit % 8)
  have hus : REv dm ctx env (bfStoredOf dm ve b.bit b.width b.kind) (.int .uint)
      (fun m => (R1 m).map .int) := by
    refine hsh.mono fun m _ v hv => ?_
    simp only [R1] at hv
    cases h : RV m with
    | error _ => simp [h, Except.map] at hv
    | ok z => simp only [h, Except.map] at hv ⊢; exact hv
  have hW := width_uint (dm := dm)
  have hR1 : ∀ m U, R1 m = .ok U → 0 ≤ U ∧ U < 2 ^ dm.width .uint := by
    intro m U h
    simp only [R1] at h
    cases h' : RV m with
    | error _ => simp [h', Except.map] at h
    | ok z =>
      simp only [h', Except.map, Except.ok.injEq] at h
      subst h
      have hpw : (0 : Int) < 2 ^ b.width := Int.pow_pos (by decide)
      have hb0 : 0 ≤ bfBits b.width z := Int.emod_nonneg _ (Int.ne_of_gt hpw)
      have hb1 : bfBits b.width z < 2 ^ b.width := Int.emod_lt_of_pos _ hpw
      have hps : (0 : Int) < 2 ^ (b.bit % 8) := Int.pow_pos (by decide)
      refine ⟨Int.mul_nonneg hb0 (Int.le_of_lt hps), ?_⟩
      have e : (2 : Int) ^ (b.width + b.bit % 8) = 2 ^ b.width * 2 ^ (b.bit % 8) := Int.pow_add _ _ _
      have h1 : bfBits b.width z * 2 ^ (b.bit % 8) < 2 ^ (b.width + b.bit % 8) := by
        rw [e]; exact Int.mul_lt_mul_of_pos_right hb1 hps
      exact Int.lt_of_lt_of_le h1 (ipow_le (by omega))
  -- the scratch object keeps the value read while the bytes are stored
  have hyM : ∀ i M, bfStoreBytes dm Q b.bit b.width (bfBits b.width X * 2 ^ (b.bit % 8)).toNat m3 i
      = .ok M → readInt dm M .ullong ps = .ok y := fun i M hM => by
    rw [bfStoreBytes_prov (k := .ullong) (Ne.symm hne) _ hM, h3r]
  have hRVM : ∀ i M, i < bfCount b.bit b.width →
      bfStoreBytes dm Q b.bit b.width (bfBits b.width X * 2 ^ (b.bit % 8)).toNat m3 i = .ok M →
      R1 M = .ok (bfBits b.width X * 2 ^ (b.bit % 8)) := by
    intro i M _ hM
    have hM' := bfStoreBytes_small hm3 hM
    obtain ⟨N, hN⟩ := hve
    have hX := (hN N (Nat.le_refl _) M hM' (.int X) (by simp only [hyM i M hM, hG])).1
    obtain ⟨z, hz, hin⟩ := hX.int
    cases hz
    simp [R1, RV, hyM i M hM, hG, hin, Except.bind, Except.map]
  -- the value read, from the scratch object, at the end
  have hlast : REv dm ctx env (.cast (.int .ullong) (.int rk) (.load (.int .ullong) (.var core)))
      (.int rk) (fun m => (readInt dm m .ullong ps).map fun z => .int (dm.convert rk z)) := by
    refine (REv.cast hs.sane hc (REv.load_int (k := .ullong) hs.sane hc (LEv.var hsc))
      (.int .ullong) (k := rk)).mono fun m _ v hv => ?_
    cases h : readInt dm m .ullong ps with
    | error _ => simp [h, Except.map] at hv
    | ok z =>
      simp only [h, Except.map, Except.ok.injEq] at hv
      subst hv
      simp only [Except.bind, SV.toPtr_ptr, h, Except.map, SV.toInt]
  have hy4 : readInt dm m4 .ullong ps = .ok y := hyM _ _ h4
  obtain ⟨NL, hNL⟩ := hlast
  have hlast' : ∃ N, ∀ f, N ≤ f → evalRv ctx env f
      (.cast (.int .ullong) (.int rk) (.load (.int .ullong) (.var core))) m4 =
        .ok (.int rk (dm.convert rk y), m4) := by
    refine ⟨NL, fun f hf => ?_⟩
    have := (hNL f hf m4 hm4 (.int (dm.convert rk y)) (by simp [hy4, Except.map])).2
    simpa [toVal, SV.toInt] using this
  obtain ⟨N3, hN3⟩ := bfBytes_core hs hc hl hus hR1 hsw hj h4 hRVM hQ hlast'
    (bfCount b.bit b.width) 0 m3 (by omega) rfl hm3
  -- the first store, in the scratch object
  obtain ⟨Nv, hNv⟩ := hread
  obtain ⟨N0, hN0⟩ := LEv.var (dm := dm) (ctx := ctx) (env := env) hsc
  have hcc : dm.convert .ullong (dm.convert .ullong x) = dm.convert .ullong x :=
    convert_convert hs.sane _ _
  refine ⟨hm4, max (max N0 Nv) N3 + 3, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 3 := ⟨f - 3, by omega⟩
  obtain ⟨q, hq, hlv⟩ := hN0 (g + 1) (by omega) m hm _ rfl
  cases hq
  have hcast := evalRv_castInt (src := .int rk) (k := .ullong) hc (hNv g (by omega))
  have hset := evalRv_assign_int hc hlv hcast (by rw [hcc]; exact h3) h3r
  exact evalRv_comma hset (by
    unfold bfBytesExpr
    rw [List.range_eq_range']
    exact hN3 (g + 2) (by omega))

theorem bitKind_ne_ullong {k : IntKind} (hk : bfType k = true) (w : Nat) :
    (bitKind dm k w == .ullong) = false := by
  unfold bitKind
  cases k <;> simp [bfType] at hk <;> split <;> (try split) <;> simp_all

/-- The value before `E++` or `E--` on a bit-field, as the elaborator
reads it back from the scratch object `core` (`Elab.bitAssign`). -/
def postCur (dm : DataModel) (core : Ident) (b : BitF) : EV :=
  ⟨.cast (.int .ullong) (.int (bitKind dm b.kind b.width)) (.load (.int .ullong) (.var core)),
    .int (bitKind dm b.kind b.width), false, false, false, false, false, false, none, none⟩

/-- The elaborator on `E++` or `E--` on a bit-field whose lvalue it
evaluates again for each byte, not volatile (`Elab.bitAssign` with
`post`): the core expression `bfPostExpr`, which keeps the state. -/
theorem bitAssign_post {s : Elab.St} {vb : EV} {k : CompositeKind} {tag rn : String} {c : Bool}
    {b : BitF} {new : EV → Elab.E Expr} {ve : Expr} {core : Ident} {qt : QType} {st : Bool}
    {ag : Bool} (hd : s.dm = dm)
    (hsimple : (!simpleLv vb.e && !(ag && effectFree vb.e)) = false)
    (hvol : vb.volatile = false) (hk : bfType b.kind = true)
    (hsw : b.bit % 8 + b.width ≤ dm.width .uint)
    (hsc : s.ids.findSome? (·.lookup scratchName) = some (.var core qt st))
    (hnew : new (postCur dm core b) s = .ok (ve, s)) :
    bitAssign (bitEV vb k tag rn c b) new true false ag none s =
      .ok ({ e := bfPostExpr dm (.member vb.e k tag rn) core b ve,
             t := .int (bitKind dm b.kind b.width) }, s) := by
  have hwk : bitWork dm b.bit b.width = .uint := by simp [bitWork, hsw]
  have hrk := bitKind_ne_ullong (dm := dm) hk b.width
  have hcond : ¬ (simpleLv (.member vb.e k tag rn) = false ∧
      (ag = false ∨ effectFree (.member vb.e k tag rn) = false)) := by
    simp only [simpleLv, effectFree]
    revert hsimple
    cases simpleLv vb.e <;> cases ag <;> cases effectFree vb.e <;> simp
  unfold bitAssign
  simp only [postCur] at hnew
  simp [bitEV, hcond, hvol, hd, hwk, hrk, scratchVar, lookupId, hsc, bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
    Except.bind, bfPostExpr, bfBytesExpr, bfStoredOf, bitRV, bitStores_eq hsw, hnew]

/-! ## Bit-fields through a pointer -/

/-- What `qbfA` gives: a bit-field `E->f`, where `E` is a pointer object
of the shape `bfBase`, of a structure or union that is not `const`, nor
the bit-field. -/
theorem qbfA_some {l : Ast.Expr} {b : BitF} (h : qbfA dm σ l = some b) :
    ∃ e f q k tag c, l = .member e true f ∧ bfBase e = true ∧
      bfTy σ e = some (.pointer q (.composite k tag), c) ∧ (q.const || (σ.cq k tag f).const) = false ∧
      bfOf dm σ k tag f = some b ∧ q.volatile = false := by
  unfold qbfA at h
  split at h
  · rename_i e f
    split at h
    · rename_i hb
      split at h
      · rename_i q k tag c hty
        split at h
        · rename_i hq
          simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hq
          exact ⟨e, f, q, k, tag, c, rfl, hb, hty, by simp [hq], h, hq.1.2⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- The pointer of `E->f` (`bfPtr`): the pointer object at `bfAddr`,
read (§6.3.2.1p2), which touches its bytes; `pval` gives the same. -/
theorem bfPtr_eq {e : Ast.Expr} (hb : bfBase e = true) {q : Quals} {t : CType} {c : Qual}
    (hq : qty dm σ e = some (.lv (.pointer q t) c)) (m : Mem) :
    bfPtr dm σ e m = (lift (readPtr dm m (bfAddr dm σ e).toPtr)).bind (fun p =>
      .ok (.ptr p, m, { rd := [((bfAddr dm σ e).toPtr, szOf dm σ.tags (.pointer q t))] })) ∧
    pval dm σ m e = .ptr <$> readPtr dm m (bfAddr dm σ e).toPtr := by
  have hcv : c.volatile = false := by simpa [volTy] using bfBase_volTy hb hq
  obtain ⟨hpe, h2⟩ := qty_bfBase e hb hq hcv
  refine ⟨?_, ?_⟩
  · unfold bfPtr
    rw [hq, qconv_none dm σ (vkind_none hcv)]
    cases h : readPtr dm m (bfAddr dm σ e).toPtr <;>
      simp [lconv, rdOf, h, lift, Except.mapError, bind, Except.bind, pure, Except.pure,
        Functor.map, Except.map]
  · unfold pval
    rw [(h2 m).1, hpe]
    simp [lconv, bind, Except.bind]

/-- A store apart from the bytes of a pointer object leaves the pointer
read from it as it was. -/
theorem readPtr_store {m m' : Mem} {p A : Pointer} {bs : List MemByte} {al : Nat}
    (h : m.storeBytes p bs al = .ok m')
    (hl : m'.loadBytes A dm.sizeofPointer dm.sizeofPointer =
      m.loadBytes A dm.sizeofPointer dm.sizeofPointer) :
    readPtr dm m' A = readPtr dm m A := by
  unfold readPtr
  rw [hl, storeBytes_decodePtr h]

theorem readPtr_bfStore {q A : Pointer} {bit w U : Nat} {m m' : Mem} {n : Nat}
    (hap : Apart A dm.sizeofPointer ⟨q.prov, q.addr + bit / 8⟩ (bfCount bit w)) (hn : n ≤ bfCount bit w)
    (hw : m.WF) (h : bfStoreBytes dm q bit w U m n = .ok m') :
    readPtr dm m' A = readPtr dm m A := by
  obtain ⟨e1, e2, -⟩ := bfStoreBytes_load (al := dm.sizeofPointer) hap n hn hw h
  unfold readPtr
  rw [e1, e2]

/-- Spans that do not overlap are apart. -/
theorem apart_of_hits {A P : Pointer} {n n' : Nat} (h : hits [(P, n')] [(A, n)] = false) :
    Apart A n P n' := by
  simp only [hits, List.any_cons, List.any_nil, Bool.or_false, Span.overlaps, Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.not_lt] at h
  rcases h with (h | h) | h
  · exact .inl (Ne.symm h)
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- The elaborator on `E->f` where `E` is a pointer object of the shape
`bfBase` and `f` a bit-field of the fragment (§6.5.2.3p4): the bit-field
of the structure that the pointer read from `E` points to, an lvalue
that is evaluated with no side effect, not a simple one, and not
volatile. -/
theorem elab_bfLvA (hs : PSane dm) (hc : ctx.dm = dm) {e : Ast.Expr} {f : String} {n : Nat}
    {s s1 : Elab.St} {v : EV} {k : CompositeKind} {tag : String} {q : Quals} {c : Qual} {b : BitF}
    (ha : PAgrees dm σ s ctx env) (hb : bfBase e = true)
    (hq : qty dm σ e = some (.lv (.pointer q (.composite k tag)) c))
    (hqv : q.volatile = false) (hbf : bfOf dm σ k tag f = some b)
    (he : elabExpr n (.member e true f) s = .ok (v, s1)) :
    ∃ vb rn tr, PKeeps s s1 ∧ v = bitEV vb k tag rn (σ.cq k tag f).const b ∧
      memberOffset? σ.tags k tag rn = some (b.off, tr) ∧
      LEv dm ctx env vb.e (fun m => pval dm σ m e) ∧ vb.volatile = false ∧
      effectFree vb.e = true ∧ simpleLv vb.e = false ∧ vb.const = q.const := by
  have hcv : c.volatile = false := by simpa [volTy] using bfBase_volTy hb hq
  obtain ⟨hpe, -⟩ := qty_bfBase e hb hq hcv
  cases n with
  | zero =>
    rw [elabExpr] at he
    simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Except.bind] at he
    split at he <;> cases he
  | succ n =>
  have hw := (pty_wf e hpe).vt
  unfold Cl.vt at hw
  replace hw := objTy_ptr_old hw rfl
  rw [elabExpr] at he
  el_simp at he
  obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
  simp only [↓reduceIte] at h1
  obtain ⟨⟨va, sa⟩, h2, h1⟩ := bind_ok.1 h1
  obtain ⟨⟨vc, sc⟩, h3, h1⟩ := bind_ok.1 h1
  have Pe := elab_ptr hs hc e n ha hpe h2
  obtain ⟨kc, lc, fc, tc, evc⟩ := Pe.rval hs hc ha hpe h3
  unfold Cl.vt at tc evc
  obtain ⟨-, f1, b1, l1, t1, -, vol1, -⟩ := Pe
  have hfr := simpleLv_effectFree _ (elab_simple hs hc e n hb ha hpe h2)
  rw [rval_lvPtr f1 l1 b1 t1 vol1] at h3
  simp only [Except.ok.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  have hac := ha.keep kc
  dsimp only at h1
  rw [derefEV_eq tc (σ := σ) (by simpa using hw) _ hac.guard] at h1
  cases h1
  dsimp only at he
  obtain ⟨rn, tr, hr, hsel⟩ := selectMember_bits (v := ⟨(Expr.load va.t va.e).deref,
    .composite k tag, true, q.const, q.volatile, false, false, false, none, none⟩) hac rfl hbf
  rw [hsel] at he
  simp only [Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨_, rn, tr, kc, rfl, hr, (LEv.deref evc).mono fun m _ w hw => by simpa using hw, hqv,
    by simpa [effectFree] using hfr, by simp [simpleLv], rfl⟩

end safecc.Front.Sem
