-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabBit
import safecc.Front.Sem.PEff
import safecc.Front.Sem.Order
import safecc.Front.Sem.ElabAssign

/-!
# The elaborator on the bit-fields of the fragment

The fragment of `qty` has a bit-field `E.f` or `E->f` where `E` shows no
side effect and has none (`pureE`, `volIn`): the implementation evaluates it
again for each byte. Here: the elaborator selects the bit-field as `bfOf`
says (`selectMember_bits`); what it gives stores and reads the bits
(`bfStore_core`, `bfPost_core`); and the memories between the stores of the
bytes read alike (`Reads`) where an evaluation of `E` reads. An identifier or
a member (`.`) of one (`bfBase`) is an expression of the pure fragment
(`pty`), whose value `qrun` gives with no access, and the elaborator gives a
core lvalue for it that names an object or a member of one
(`Elab.simpleLv`).
-/
namespace safecc.Front.Sem
open safecc.C safecc.C.Interp safecc.Front.Elab
variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}

theorem qbind_ok' {α β : Type} {x : Except Err α} {f : α → Except Err β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

/-- The type of the value of a bit-field of the fragment, as the
elaborator gives it and as the surface semantics does (§6.3.1.1p2). -/
theorem bitKind_bfKind (dm : DataModel) (k : IntKind) (w : Nat) :
    bitKind dm k w = bfKind dm k w := by
  have hWu := width_int_uint (dm := dm)
  unfold bitKind bfKind
  cases dm.isSigned k
  · by_cases h : w < dm.width .int
    · simp [h, Nat.le_of_lt h]
    · simp [h]
  · by_cases h : w ≤ dm.width .int
    · simp [h]
    · simp [h, ← hWu]

/-- What `bfOf` gives: the one bit-field of the elaborator's of the name,
held by a member of the core type, and the bounds of the fragment. -/
theorem bfOf_some {k : CompositeKind} {tag f : String} {b : BitF}
    (h : bfOf dm σ k tag f = some b) :
    ∃ bf t, memberOffset? σ.tags k tag f = none ∧
      ((σ.bits.lookup (k, tag)).getD []).filter (·.name == f) = [bf] ∧
      memberOffset? σ.tags k tag bf.run = some (b.off, t) ∧ isRunMember bf.run = true ∧
      b.bit = bf.bit ∧ b.width = bf.width ∧ b.kind = bf.kind ∧
      0 < b.width ∧ b.width ≤ dm.width b.kind ∧
      b.bit % 8 + b.width ≤ dm.width .ullong ∧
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
        obtain ⟨⟨⟨⟨h1, h3⟩, h4⟩, h5⟩, h6⟩ := hc
        exact ⟨bf, t, hf, hl, hr, h1, rfl, rfl, rfl, h3, h4, h5, h6⟩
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

/-- A flexible array member (`PEnv.flexOf?`) is no bit-field of the type (`bfOf`). -/
theorem flexOf_bfOf {k : CompositeKind} {tag f : String} {r : Nat × CType × Qual} (hf : σ.FlexOk)
    (hm : σ.flexOf? k tag f = some r) : bfOf dm σ k tag f = none := by
  cases hb : bfOf dm σ k tag f with
  | none => rfl
  | some b =>
    exfalso
    obtain ⟨bf, t, -, hl, -⟩ := bfOf_some hb
    have hbf := List.mem_filter.1 (show bf ∈ ((σ.bits.lookup (k, tag)).getD []).filter (·.name == f) by rw [hl]; simp)
    unfold PEnv.flexOf? at hm
    split at hm
    rotate_left
    · cases hm
    rename_i hfx
    split at hm
    rotate_left
    · cases hm
    rename_i hxf
    obtain ⟨-, -, -, h2⟩ := hf k tag _ _ hfx
    exact h2 bf hbf.1 (by rw [hxf]; simpa using hbf.2)

/-- Where `f` is a bit-field of the layout, the surface semantics has no ordinary member of the name
(`PEnv.member?`). -/
theorem bits_member {k : CompositeKind} {tag f : String} {bf : BitField} {o : Nat} {t : CType}
    (hf : memberOffset? σ.tags k tag f = none) (hl : ((σ.bits.lookup (k, tag)).getD []).filter (·.name == f) = [bf])
    (hr : memberOffset? σ.tags k tag bf.run = some (o, t)) (hrun : isRunMember bf.run = true) :
    σ.member? k tag f = none := by
  obtain ⟨ci, hci⟩ : ∃ ci, σ.tags.find? k tag = some ci := by
    cases h : σ.tags.find? k tag with
    | none => simp [memberOffset?, h] at hr
    | some ci => exact ⟨ci, rfl⟩
  have hg : memberOffset?.go bf.run ci.decl.members ci.offsets = some (o, t) := by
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
    refine List.mem_flatMap.2 ⟨(m, o), List.mem_of_find?_eq_some h1, ?_⟩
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
  unfold PEnv.member?
  have : σ.memberOf? fuel k tag f = some none := by
    show σ.memberOf? (99999 + 1) k tag f = some none
    simp only [PEnv.memberOf?, hsf, hy]
  rw [this]

theorem member_bfOf {k : CompositeKind} {tag f : String} {r : Nat × CType × Qual}
    (hm : σ.member? k tag f = some r) : bfOf dm σ k tag f = none := by
  cases hb : bfOf dm σ k tag f with
  | none => rfl
  | some b =>
    obtain ⟨bf, t, hf, hl, hr, hrun, -⟩ := bfOf_some hb
    rw [bits_member hf hl hr hrun] at hm
    cases hm

/-- What `bfOfV` gives: a volatile bit-field, with the member of the core type that has its run. -/
theorem bfOfV_some {k : CompositeKind} {tag f : String} {q : Qual} {b : BitF} {u : BUnit}
    (h : bfOfV dm σ k tag f q = some (b, u)) :
    ∃ bf t len, (q.volatile || (σ.cq k tag f).volatile) = true ∧ memberOffset? σ.tags k tag f = none ∧
      ((σ.bits.lookup (k, tag)).getD []).filter (·.name == f) = [bf] ∧
      memberOffset? σ.tags k tag bf.run = some (b.off, .array t len) ∧ isRunMember bf.run = true ∧
      b.bit = bf.bit ∧ b.width = bf.width ∧ b.kind = bf.kind ∧ 0 < b.width ∧ b.width ≤ dm.width b.kind ∧
      (len : Int) ≤ dm.maxValue (pdKind dm) ∧ bfUnit dm len b = some u := by
  unfold bfOfV at h
  split at h
  rotate_left
  · cases h
  rename_i hv
  split at h
  · cases h
  rename_i hf
  split at h
  rotate_left
  · cases h
  rename_i bf hl
  split at h
  rotate_left
  · cases h
  rename_i o t len hr
  dsimp only at h
  split at h
  rotate_left
  · cases h
  rename_i hc
  obtain ⟨u', hu, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨bf, t, len, hv, hf, hl, hr, hc.1.1.1.1, rfl, rfl, rfl, hc.1.1.1.2, hc.1.1.2, hc.2, hu⟩

theorem bfOfV_member {k : CompositeKind} {tag f : String} {q : Qual} {x : BitF × BUnit}
    (h : bfOfV dm σ k tag f q = some x) : σ.member? k tag f = none := by
  obtain ⟨b, u⟩ := x
  obtain ⟨_, _, _, -, hf, hl, hr, hrun, -⟩ := bfOfV_some h
  exact bits_member hf hl hr hrun

theorem member_bfOfV {k : CompositeKind} {tag f : String} {r : Nat × CType × Qual}
    (hm : σ.member? k tag f = some r) (q : Qual) : bfOfV dm σ k tag f q = none := by
  cases h : bfOfV dm σ k tag f q with
  | none => rfl
  | some x => rw [bfOfV_member h] at hm; cases hm

/-- Nor is a flexible array member one. -/
theorem flexOf_bfOfV {k : CompositeKind} {tag f : String} {r : Nat × CType × Qual} (hf : σ.FlexOk)
    (hm : σ.flexOf? k tag f = some r) (q : Qual) : bfOfV dm σ k tag f q = none := by
  cases hb : bfOfV dm σ k tag f q with
  | none => rfl
  | some x =>
    exfalso
    obtain ⟨b, u⟩ := x
    obtain ⟨bf, _, _, -, -, hl, -⟩ := bfOfV_some hb
    have hbf := List.mem_filter.1 (show bf ∈ ((σ.bits.lookup (k, tag)).getD []).filter (·.name == f) by rw [hl]; simp)
    unfold PEnv.flexOf? at hm
    split at hm
    rotate_left
    · cases hm
    rename_i hfx
    split at hm
    rotate_left
    · cases hm
    rename_i hxf
    obtain ⟨-, -, -, h2⟩ := hf k tag _ _ hfx
    exact h2 bf hbf.1 (by rw [hxf]; simpa using hbf.2)

/-- A bit-field that is not volatile (`bfOf`), in a structure that is not, is none of `bfOfV`. -/
theorem bfOfV_none {k : CompositeKind} {tag f : String} {q : Qual} {b : BitF} (h : bfOf dm σ k tag f = some b)
    (hq : q.volatile = false) : bfOfV dm σ k tag f q = none := by
  have : (σ.cq k tag f).volatile = false := by
    unfold bfOf at h
    split at h
    · cases h
    · cases h
    · assumption
  simp [bfOfV, hq, this]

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

section
variable (dm : DataModel) (σ : PEnv)

/-- The type of the object that an expression of the shape `bfBase`
designates, an lvalue of the fragment (as `qty` says), and its
qualifiers. -/
def bfTy : Ast.Expr → Option (CType × Qual)
  | .ident x =>
    if reserved x then none
    else match σ.ids x with
      | some (.obj t c _) => if objTy σ.tags t && volTy t c then some (t, c) else none
      | _ => none
  | .paren e => bfTy e
  | .member e false f =>
    match bfTy e with
    | some (.composite k tag, q) =>
      match σ.member? k tag f with
      | some (_, t, c) => if objTy σ.tags t && volTy t (q.or c) then some (t, q.or c) else none
      | none => none
    | _ => none
  | _ => none

/-- Where the object is that an expression of the shape `bfBase`
designates (§6.5.1p2, §6.5.2.3p3): it does not depend on the memory. -/
def bfAddr : Ast.Expr → SV
  | .ident x =>
    match σ.ids x with
    | some (.obj _ _ p) => .ptr p
    | _ => .int 0
  | .paren e => bfAddr e
  | .member e false f =>
    match bfTy σ e with
    | some (.composite k tag, _) =>
      match σ.member? k tag f with
      | some (o, _) =>
        .ptr { (bfAddr e).toPtr with addr := ((bfAddr e).toPtr.addr + o) % 2 ^ (8 * dm.sizeofPointer) }
      | none => .int 0
    | _ => .int 0
  | _ => .int 0

end

/-- A volatile bit-field is a value. -/
theorem qty_memV {e : Ast.Expr} {arrow : Bool} {f : String} {x : BitF × BUnit} (h : bfMemV dm σ e arrow f = some x) :
    qty dm σ (.member e arrow f) = some (.rv (.int (bfKind dm x.1.kind x.1.width))) := by
  unfold bfMemV at h
  split at h
  · rename_i k tag q hb
    obtain ⟨ce, hq, hb⟩ := Option.bind_eq_some_iff.1 hb
    simp [qty, hq, hb, bfOfV_member h, h]
  · cases h

/-- What `volIn` says of a member that is no volatile bit-field. -/
theorem volIn_memV {e : Ast.Expr} {arrow : Bool} {f : String} (h : bfMemV dm σ e arrow f = none) :
    volIn dm σ (.member e arrow f) = volBase arrow (volIn dm σ e) (qty dm σ e) := by
  unfold bfMemV at h
  simp only [volIn]
  split at h
  · rename_i k tag q hb
    simp [hb, h]
  · rfl

/-- The base of a bit-field has no volatile access. -/
theorem volIn_bfBase : ∀ {e : Ast.Expr}, bfBase e = true → ∀ {t : CType} {q : Qual},
    qty dm σ e = some (.lv t q) → volIn dm σ e = some false
  | .ident _, _, _, _, _ => by simp [volIn]
  | .paren e, h, _, _, hq => by simp only [volIn]; exact volIn_bfBase (e := e) h (by simpa [qty] using hq)
  | .member e false f, h, t, q, hq => by
    have hbv : bfMemV dm σ e false f = none := by
      cases hv : bfMemV dm σ e false f with
      | none => rfl
      | some x => rw [qty_memV hv] at hq; cases hq
    rw [volIn_memV hbv]
    obtain ⟨t0, q0, h0⟩ : ∃ t0 q0, qty dm σ e = some (.lv t0 q0) := by
      simp only [qty] at hq
      split at hq
      rotate_left
      · cases hq
      rename_i c hc
      cases c with
      | lv t0 q0 => exact ⟨t0, q0, hc⟩
      | rv t0 => simp [Cl.base, rvCl_notlv] at hq
    simpa [volBase] using volIn_bfBase (e := e) h h0
  | .member _ true _, h, _, _, _ | .const _, h, _, _, _ | .string _, h, _, _, _
  | .unary .., h, _, _, _ | .binary .., h, _, _, _ | .cond .., h, _, _, _
  | .assign .., h, _, _, _ | .comma .., h, _, _, _ | .call .., h, _, _, _
  | .index .., h, _, _, _ | .postfix .., h, _, _, _ | .prefix .., h, _, _, _
  | .cast .., h, _, _, _ | .sizeofE _, h, _, _, _ | .sizeofT _, h, _, _, _
  | .alignofT _, h, _, _, _ | .generic .., h, _, _, _ | .trailing .., h, _, _, _ | .compound .., h, _, _, _ => by simp [bfBase] at h

/-- An object that the program names, or a member of one, is designated without
side effects. -/
theorem bfBase_pureE : ∀ e : Ast.Expr, bfBase e = true → pureE e = true
  | .ident _, _ => rfl
  | .paren e, h => bfBase_pureE e h
  | .member e false _, h => bfBase_pureE e h

/-- The type of a base of a bit-field of the fragment, as `qty` and
`bfTy` give it. -/
theorem bfTy_qty : ∀ (e : Ast.Expr), bfBase e = true → ∀ {t : CType} {q : Qual}, flexTy σ.tags t = false →
    (qty dm σ e = some (.lv t q) ↔ bfTy σ e = some (t, q))
  | .ident x, _, t, q, hfx => by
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
  | .paren e, hb, t, q, hfx => by
    simp only [qty, bfTy]
    exact bfTy_qty e hb hfx
  | .member e false f, hb, t, q, hfx => by
    simp only [bfBase] at hb
    have ih : ∀ {k tag} {q : Qual}, qty dm σ e = some (.lv (.composite k tag) q) ↔
        bfTy σ e = some (.composite k tag, q) := bfTy_qty e hb rfl
    constructor
    · intro h
      simp only [qty] at h
      rcases hq : qty dm σ e with _ | ce <;> simp only [hq] at h
      · cases h
      rcases hbase : ce.base false with _ | ⟨_ | _ | _ | _ | _ | _ | ⟨k, tag⟩, q'⟩ <;>
        simp only [hbase, Bool.false_eq_true, ↓reduceIte, rvCl_notlv] at h <;> try cases h
      cases ce with
      | rv _ => simp [Cl.base] at hbase
      | lv t0 q0 =>
      simp only [Cl.base, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at hbase
      obtain ⟨rfl, rfl⟩ := hbase
      rcases hm : σ.member? k tag f with _ | ⟨o, t1, c1⟩ <;> simp only [hm] at h
      · split at h
        · cases h
        split at h
        · (repeat' split at h) <;> cases h
        · split at h
          · split at h
            · rename_i ho
              cases h
              simp [flexTy, (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ho).1).1] at hfx
            · cases h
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
      have hv : bfDir e (volBase false (volIn dm σ e) (some (.lv (.composite k tag) q'))) = true := by
        simp [bfDir, volBase, bfBase_pureE e hb, volIn_bfBase hb (ih.2 hq)]
      simp only [qty, (ih.2 hq), Cl.base, Bool.false_eq_true, ↓reduceIte, hm, hv, ldFree, Bool.or_true, Bool.and_true]
      split at h
      · cases h; simp_all
      · cases h
  | .member _ true _, hb, _, _, _ | .const _, hb, _, _, _ | .string _, hb, _, _, _
  | .unary .., hb, _, _, _ | .binary .., hb, _, _, _ | .cond .., hb, _, _, _
  | .assign .., hb, _, _, _ | .comma .., hb, _, _, _ | .call .., hb, _, _, _
  | .index .., hb, _, _, _ | .postfix .., hb, _, _, _ | .prefix .., hb, _, _, _
  | .cast .., hb, _, _, _ | .sizeofE _, hb, _, _, _ | .sizeofT _, hb, _, _, _
  | .alignofT _, hb, _, _, _ | .generic .., hb, _, _, _ | .trailing .., hb, _, _, _ | .compound .., hb, _, _, _ => by
    simp [bfBase] at hb

/-- The base of a bit-field of the fragment, an lvalue that is not
volatile, is one of the pure fragment, whose value `qrun` gives, with no access and the memory
unchanged (§6.5.1p2, §6.5.2.3p3). -/
theorem qty_bfBase : ∀ (e : Ast.Expr), bfBase e = true → ∀ {t : CType} {q : Qual},
    qty dm σ e = some (.lv t q) → q.volatile = false → flexTy σ.tags t = false →
    pty dm σ e = some (.lv t q) ∧
      ∀ m, ev dm σ m e = .ok (bfAddr dm σ e) ∧ qrun dm σ m e = .ok (bfAddr dm σ e, m, {})
  | .ident x, _, t, q, h, hv, hfx => by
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
  | .paren e, hb, t, q, h, hv, hfx => by
    simp only [qty] at h
    obtain ⟨h1, h2⟩ := qty_bfBase e hb h hv hfx
    exact ⟨by simpa [pty] using h1, fun m => by simpa [ev, qrun, bfAddr] using h2 m⟩
  | .member e false f, hb, t, q, h, hv, hfx => by
    simp only [bfBase] at hb
    have hty := (bfTy_qty (dm := dm) (.member e false f) hb hfx).1 h
    simp only [qty] at h
    rcases hq : qty dm σ e with _ | ce <;> simp only [hq] at h
    · cases h
    rcases hbase : ce.base false with _ | ⟨_ | _ | _ | _ | _ | _ | ⟨k, tag⟩, q'⟩ <;>
      simp only [hbase, Bool.false_eq_true, ↓reduceIte, rvCl_notlv] at h <;> try cases h
    cases ce with
    | rv _ => simp [Cl.base] at hbase
    | lv t0 q0 =>
    simp only [Cl.base, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbase
    obtain ⟨rfl, rfl⟩ := hbase
    have hte := (bfTy_qty e hb rfl).1 hq
    rcases hm : σ.member? k tag f with _ | ⟨o, t1, c1⟩ <;> simp only [hm] at h
    · split at h
      · cases h
      split at h
      · (repeat' split at h) <;> cases h
      · split at h
        · split at h
          · rename_i ho
            cases h
            simp [flexTy, (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ho).1).1] at hfx
          · cases h
        · cases h
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Cl.lv.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨ho, hvt⟩, rfl, rfl⟩ := h
    have hv' := hv
    simp only [Qual.or_volatile, Bool.or_eq_false_iff] at hv'
    obtain ⟨h1, h2⟩ := qty_bfBase e hb hq hv'.1 rfl
    refine ⟨by simp [pty, h1, Cl.base, hm, ho, hv'], fun m => ?_⟩
    obtain ⟨hw1, hw2⟩ := h2 m
    have hbf : bfMem dm σ e false f = none := by
      simp [bfMem, hq, Cl.base, member_bfOf hm]
    have hbv : bfMemV dm σ e false f = none := by
      simp [bfMemV, hq, Cl.base, member_bfOfV hm]
    refine ⟨by simp [ev, hw1, h1, Cl.base, hm, bind, Except.bind, pure, Except.pure, bfAddr, hte], ?_⟩
    simp only [qrun, hbf, hbv]
    simp [qmap, hw2, hq, Cl.base, hm, bind, Except.bind, pure, Except.pure, lift,
      Except.mapError, bfAddr, hte]
  | .member _ true _, hb, _, _, _, _, _ | .const _, hb, _, _, _, _, _ | .string _, hb, _, _, _, _, _
  | .unary .., hb, _, _, _, _, _ | .binary .., hb, _, _, _, _, _ | .cond .., hb, _, _, _, _, _
  | .assign .., hb, _, _, _, _, _ | .comma .., hb, _, _, _, _, _ | .call .., hb, _, _, _, _, _
  | .index .., hb, _, _, _, _, _ | .postfix .., hb, _, _, _, _, _ | .prefix .., hb, _, _, _, _, _
  | .cast .., hb, _, _, _, _, _ | .sizeofE _, hb, _, _, _, _, _ | .sizeofT _, hb, _, _, _, _, _
  | .alignofT _, hb, _, _, _, _, _ | .generic .., hb, _, _, _, _, _ | .trailing .., hb, _, _, _, _, _ | .compound .., hb, _, _, _, _, _ => by
    simp [bfBase] at hb

/-- The lvalue the elaborator gives for the bit-field `b` of the
structure or union `v` of type `k tag`, held by its member `rn`; `o` is the
expression of `v`, if it has side effects by its form. -/
def bitEV (v : EV) (k : CompositeKind) (tag rn : String) (c : Bool) (b : BitF) (o : Option Ast.Expr := none) : EV :=
  { e := .member v.e k tag rn, t := .int b.kind, lv := true, const := v.const || c,
    volatile := v.volatile, temp := v.temp, bits := some (b.bit, b.width), src := o }

/-- The elaborator on `E.f` and `E->f` where `f` is a bit-field of the
fragment (`bfOf`): the member of the core type that holds it, with its
bits (§6.5.2.3p3, p4, §6.7.2.1p11). -/
theorem selectMember_bitsG {s : Elab.St} {v : EV} {k : CompositeKind} {tag f : String} {bf : BitField} {o : Nat} {t : CType}
    (ha : PAgrees dm σ s ctx env) (hv : v.t = .composite k tag) (hf : memberOffset? σ.tags k tag f = none)
    (hl : ((σ.bits.lookup (k, tag)).getD []).filter (·.name == f) = [bf])
    (hr : memberOffset? σ.tags k tag bf.run = some (o, t)) (hrun : isRunMember bf.run = true) :
    selectMember v f s = .ok ({
      e := .member v.e k tag bf.run, t := .int bf.kind, lv := true,
      const := v.const || (σ.cq k tag f).const, volatile := v.volatile || (σ.cq k tag f).volatile, temp := v.temp,
      bits := some (bf.bit, bf.width),
      unit := if v.volatile || (σ.cq k tag f).volatile then
        (match t with
          | .array _ len => bitUnit dm o len bf.bit bf.width bf.kind
          | _ => none) else none }, s) := by
  obtain ⟨ci, hci⟩ : ∃ ci, σ.tags.find? k tag = some ci := by
    cases h : σ.tags.find? k tag with
    | none => simp [memberOffset?, h] at hr
    | some ci => exact ⟨ci, rfl⟩
  have hg : memberOffset?.go bf.run ci.decl.members ci.offsets = some (o, t) := by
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
  have hin : Field.bits i o bf ∈ L := by
    refine List.mem_flatMap.2 ⟨(i, m, o), List.mem_of_find?_eq_some h3, ?_⟩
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
  have hmr : memberOffset? s.tenv k tag bf.run = some (o, t) := by rw [ha.tenv]; exact hr
  unfold selectMember
  rcases hfx : s.flex.lookup (k, tag) with _ | ⟨x, r⟩
  · simp [hv, hpath, hfx, memberQual, hq, hfs, hfind, hmr, ha.dm, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind, forIn, ForIn.forIn]
    cases t <;> rfl
  · have hxf : x ≠ f := by
      have hσ : bf ∈ (σ.bits.lookup (k, tag)).getD [] := by
        have : bf ∈ ((σ.bits.lookup (k, tag)).getD []).filter (·.name == f) := by rw [hl]; simp
        exact (List.mem_filter.1 this).1
      rw [ha.flex.1] at hfx
      obtain ⟨-, -, -, h2⟩ := ha.flex.2 k tag x r hfx
      intro e
      exact h2 bf hσ (by rw [hbfn, e])
    simp [hv, hpath, hfx, hxf, memberQual, hq, hfs, hfind, hmr, ha.dm, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind, forIn, ForIn.forIn]
    cases t <;> rfl

theorem selectMember_bits {s : Elab.St} {v : EV} {k : CompositeKind} {tag f : String} {b : BitF}
    (ha : PAgrees dm σ s ctx env) (hv : v.t = .composite k tag) (hvv : v.volatile = false)
    (hb : bfOf dm σ k tag f = some b) :
    ∃ rn tr, memberOffset? σ.tags k tag rn = some (b.off, tr) ∧
      selectMember v f s = .ok (bitEV v k tag rn (σ.cq k tag f).const b, s) := by
  obtain ⟨bf, t, hf, hl, hr, hrun, e1, e2, e3, -⟩ := bfOf_some hb
  refine ⟨bf.run, t, hr, ?_⟩
  rw [selectMember_bitsG ha hv hf hl hr hrun]
  simp [bitEV, hvv, bfOf_vol hb, e1, e2, e3]

/-- What the elaborator selects for a bit-field of the structure or union that `e`
gives: marked, if it is not evaluated twice (`Elab.markSrc`). -/
theorem selectMarked_bits {e : Ast.Expr} {s : Elab.St} {v : EV} {k : CompositeKind} {tag f : String} {b : BitF}
    {x : EV × Elab.St} (ha : PAgrees dm σ s ctx env) (hv : v.t = .composite k tag) (hvv : v.volatile = false)
    (hb : bfOf dm σ k tag f = some b)
    (h : (selectMember v f >>= fun m => markSrc e v.e m) s = .ok x) :
    ∃ rn tr, memberOffset? σ.tags k tag rn = some (b.off, tr) ∧
      x = (bitEV v k tag rn (σ.cq k tag f).const b (if pureE e && effectFree v.e then none else some e), s) := by
  obtain ⟨rn, tr, hr, hsel⟩ := selectMember_bits ha hv hvv hb
  refine ⟨rn, tr, hr, ?_⟩
  obtain ⟨⟨m, s1⟩, h1, h⟩ := bind_ok.1 h
  rw [hsel] at h1
  cases h1
  simp only [markSrc, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
    Except.bind, ha.guard, Bool.false_and, Bool.or_false, Except.ok.injEq] at h
  rw [← h]
  cases hp : pureE e && effectFree v.e <;> simp [bitEV, hp]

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
            obtain ⟨ce1, hch, hx⟩ := selectMarked_agree ha1 t1 hm he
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

/-- The elaborator's value of the bit-field `b` held by the core lvalue
`lv` (`Elab.rval`), not volatile. -/
def bitRV (dm : DataModel) (lv : Expr) (b : BitF) : EV :=
  { e := Elab.bitValue dm (bitWork dm b.bit b.width)
      (bitLoad dm (fun i => elemLv dm (.int .uchar) lv i) b.bit b.width false) b.width b.kind,
    t := .int (bfKind dm b.kind b.width) }

theorem bfOf_congr {σ σ' : PEnv} (ht : σ'.tags = σ.tags) (hb : σ'.bits = σ.bits) (hq : σ'.cq = σ.cq) :
    bfOf dm σ' = bfOf dm σ := by
  funext k tag f; simp only [bfOf, ht, hb, hq]

theorem bfOfV_congr {σ σ' : PEnv} (ht : σ'.tags = σ.tags) (hb : σ'.bits = σ.bits) (hq : σ'.cq = σ.cq) :
    bfOfV dm σ' = bfOfV dm σ := by
  funext k tag f q
  simp only [bfOfV, ht, hb, hq]

theorem scratchPtr_congr {σ σ' : PEnv} (hi : σ'.ids = σ.ids) : scratchPtr σ' = scratchPtr σ := by
  simp only [scratchPtr, hi]

theorem bfLhs_congr {σ σ' : PEnv} (ht : σ'.tags = σ.tags) (hq : σ'.cq = σ.cq) (hb : σ'.bits = σ.bits) :
    bfLhs dm σ' = bfLhs dm σ := by
  funext e a f c v
  simp only [bfLhs, hq, bfOf_congr ht hb hq]

theorem bfAsg_congr {σ σ' : PEnv} (hi : σ'.ids = σ.ids) : bfAsg dm σ' = bfAsg dm σ := by
  funext b c
  simp only [bfAsg, scratchPtr_congr hi]

/-- What `bfLhs` gives: a bit-field of a structure or union that is not
`const`, nor the bit-field, nor volatile, which an expression without side
effects designates. -/
theorem bfLhs_some {e : Ast.Expr} {arrow : Bool} {f : String} {c : Option Cl} {vl : Option Bool} {b : BitF}
    (h : bfLhs dm σ e arrow f c vl = some b) :
    ∃ ce k tag q, c = some ce ∧ (pureE e = true → ∃ b, vl = some b) ∧
      ce.base arrow = some (.composite k tag, q) ∧ (q.const || (σ.cq k tag f).const) = false ∧
      q.volatile = false ∧ bfOf dm σ k tag f = some b := by
  unfold bfLhs at h
  split at h
  · rename_i hp
    simp only [Bool.or_eq_true, Bool.not_eq_true', Option.isSome_iff_exists] at hp
    split at h
    · rename_i k tag q hb
      split at h
      · cases h
      rename_i hq
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hq
      obtain ⟨ce, rfl, hb⟩ := Option.bind_eq_some_iff.1 hb
      exact ⟨ce, k, tag, q, rfl, fun hpe => hp.resolve_left (by simp [hpe]), hb, by simp [hq], hq.1.2, h⟩
    · cases h
  · cases h

/-- What `bfL` gives. -/
theorem bfL_some {l : Ast.Expr} {b : BitF} (h : bfL dm σ l = some b) :
    ∃ e arrow f ce k tag q, l = .member e arrow f ∧ qty dm σ e = some ce ∧
      (pureE e = true → ∃ b, volBase arrow (volIn dm σ e) (some ce) = some b) ∧
      ce.base arrow = some (.composite k tag, q) ∧ (q.const || (σ.cq k tag f).const) = false ∧
      q.volatile = false ∧ bfOf dm σ k tag f = some b ∧ (bfBase l = true ∨ (placePtr σ).isSome = true) := by
  cases l with
  | member e arrow f =>
    simp only [bfL] at h
    split at h
    · rename_i hp
      obtain ⟨ce, k, tag, q, h1, h2, h4, h5, h6, h7⟩ := bfLhs_some h
      exact ⟨e, arrow, f, ce, k, tag, q, rfl, h1, h1 ▸ h2, h4, h5, h6, h7, by simpa using hp⟩
    · cases h
  | _ => simp [bfL] at h

/-- A bit-field that `bfL` gives is not a volatile one. -/
theorem bfL_bfLV {l : Ast.Expr} {b : BitF} (h : bfL dm σ l = some b) : bfLV dm σ l = none := by
  obtain ⟨e, arrow, f, ce, k, tag, q, rfl, hq, -, hbase, -, hqv, hbf, -⟩ := bfL_some h
  simp [bfLV, hq, hbase, bfOfV_none hbf hqv]

/-- What `bfAsg` asks of an assignment to a bit-field. -/
theorem bfAsg_some {o : Option BitF} {c : Option Cl} {kq : IntKind} (h : bfAsg dm σ o c = some kq) :
    ∃ b kr ps, o = some b ∧ c.map Cl.vt = some (.int kr) ∧
      σ.ids scratchId = some (.obj (.int .ullong) {} ps) ∧ kq = bfKind dm b.kind b.width := by
  unfold bfAsg at h
  split at h
  · rename_i b kr hc
    rcases hp : scratchPtr σ with _ | ps <;> simp only [hp, Option.isSome_none,
      Option.isSome_some, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Option.some.injEq] at h
    refine ⟨b, kr, ps, rfl, hc, ?_, h.symm⟩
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
    hits [⟨⟨p.toPtr.prov, (p.toPtr.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) + b.bit / 8⟩,
        bfCount b.bit b.width, some (b.bit % 8, b.width)⟩] f1.rd = false ∧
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
    {m m2 m3 : Mem} {p : Pointer} {x y : Int} (hwf : m2.WF)
    (h1 : evalLv ctx env f e1 m = .ok (p, m)) (h2 : evalRv ctx env f e2 m = .ok (.int k' x, m2))
    (h3 : writeInt dm m2 k p (dm.convert k x) = .ok m3) (h4 : readInt dm m3 k p = .ok y) :
    evalRv ctx env (f + 1) (.assign (.int k) e1 e2) m = .ok (.int k y, m3) := by
  rw [evalRv]
  unfold readInt at h4
  unfold writeInt at h3
  have h5 := Mem.load_store_same hwf h3
  rw [show (Mem.encodeInt (dm.sizeOf k) (dm.convert k x)).length = dm.sizeOf k by
    simp [Mem.encodeInt, Mem.leBytes_length]] at h5
  simp only [h5, bind, Except.bind] at h4
  have hd : decodeIntVal dm k (Mem.encodeInt (dm.sizeOf k) (dm.convert k x)) = .ok (.int k y) := by
    rw [Compiler.Kit.decodeIntVal_encodeInt, h4]; rfl
  ev_simp [h1, h2, assignVal, storeVal, loadVal, Interp.sizeAlignOf, sizeAlign, hc, h3, h5, hd,
    set, StateT.set, MonadStateOf.set]

/-- The new value of byte `i` of a bit-field (`Elab.bitStores`), from the
bits `us` and, where the byte holds other bits, the byte as it is. -/
def bfByteRhs (dm : DataModel) (lv us : Expr) (bit w i : Nat) : Expr :=
  let lo := max (bit % 8) (8 * i) - 8 * i
  let hi := min (bit % 8 + w) (8 * i + 8) - 8 * i
  let lv' := elemLv dm (.int .uchar) lv (bit / 8 + i)
  let piece : Expr := if i == 0 then us else .binop .shr (bitWork dm bit w) us (.intConst .int (8 * i))
  let uc (e : Expr) : Expr := .cast (.int (bitWork dm bit w)) (.int .uchar) e
  if lo == 0 && hi == 8 then uc piece
  else
    let mask : Int := 2 ^ hi - 2 ^ lo
    let keep : Expr := .binop .band (bitWork dm bit w)
      (.cast (.int .uchar) (.int (bitWork dm bit w)) (.load (.int .uchar) lv')) (.intConst (bitWork dm bit w) (255 - mask))
    uc (.binop .bor (bitWork dm bit w) keep (.binop .band (bitWork dm bit w) piece (.intConst (bitWork dm bit w) mask)))

theorem bitStores_eq {lv us : Expr} {bit w : Nat} :
    bitStores dm (fun i => elemLv dm (.int .uchar) lv i) bit w us =
      (List.range (bfCount bit w)).map fun i =>
        .assign (.int .uchar) (elemLv dm (.int .uchar) lv (bit / 8 + i)) (bfByteRhs dm lv us bit w i) := by
  simp only [bitStores, bfByteRhs, bfCount]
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
  have h1 := LEv.deref (REv.ptrAdd (q := {}) (k := ptrdiffKind dm) hc hsz (REv.decay h)
    (REv.const hc ⟨Int.le_trans hmin (Int.natCast_nonneg j), hj⟩))
  refine h1.mono fun m _ v hv => ?_
  obtain ⟨w, hw, hv⟩ := bind_ok.1 hv
  cases hp : m.ptrAdd w.toPtr j 1 with
  | error _ => simp [hp, Except.map] at hv
  | ok p =>
    simp only [hp, Except.map, Except.ok.injEq] at hv
    subst hv
    have hsz1 : szOf dm σ0.tags (.int .uchar) = 1 := rfl
    have hp := Mem.move_of (w := 8 * dm.sizeofPointer) hp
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
    {bit w i : Nat}
    (hus : REv dm ctx env us (.int (bitWork dm bit w)) (fun m => (R m).map .int))
    (hR : ∀ m U, R m = .ok U → 0 ≤ U ∧ U < 2 ^ dm.width (bitWork dm bit w))
    (hi : i < bfCount bit w) (hsw : bit % 8 + w ≤ dm.width .ullong)
    (hj : ((bit / 8 + bfCount bit w : Nat) : Int) ≤ dm.maxValue (pdKind dm))
    {M0 M M' : Mem} {U : Int} (hM : Small dm ctx M) (hRM : R M = .ok U)
    (hQM : RL M = .ok (.ptr Q))
    (h0 : bfStoreBytes dm Q bit w U.toNat M0 i = .ok M)
    (h1 : bfStoreBytes dm Q bit w U.toNat M0 (i + 1) = .ok M') :
    Small dm ctx M' ∧ ∃ N, ∀ f, N ≤ f → ∃ v, evalRv ctx env f
      (.assign (.int .uchar) (elemLv dm (.int .uchar) lv (bit / 8 + i)) (bfByteRhs dm lv us bit w i)) M =
        .ok (v, M') := by
  obtain ⟨uw, hsw'⟩ := bitWork_work hs hsw
  have hi' : 8 * i < bit % 8 + w := by simp only [bfCount] at hi; omega
  have hji : ((bit / 8 + i : Nat) : Int) ≤ dm.maxValue (pdKind dm) :=
    Int.le_trans (by push_cast; omega) hj
  obtain ⟨N1, hN1⟩ := LEv.elem hc hl hji
  obtain ⟨N2, hN2⟩ := REv.bitByte uw hs hc hl hus hR hi' hsw' hji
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
  exact ⟨_, evalRv_assign_int hc hM.2.2.1 hlv hrv' (by rw [hconv]; exact hw) hz⟩

theorem evalRv_comma {a b : Expr} {f : Nat} {m m1 m2 : Mem} {v1 v2 : Value}
    (h1 : evalRv ctx env f a m = .ok (v1, m1)) (h2 : evalRv ctx env f b m1 = .ok (v2, m2)) :
    evalRv ctx env (f + 1) (.comma a b) m = .ok (v2, m2) := by
  rw [evalRv]; simp [bind, StateT.bind, Except.bind, h1, h2]

theorem evalRv_castInt (hc : ctx.dm = dm) {ce : Expr} {src : CType} {k k' : IntKind} {f : Nat}
    {m m2 : Mem} {x : Int} (h : evalRv ctx env f ce m = .ok (.int k' x, m2)) :
    evalRv ctx env (f + 1) (.cast src (.int k) ce) m = .ok (.int k (dm.convert k x), m2) := by
  rw [evalRv]
  ev_simp [h, Interp.castVal, hc]

/-- `evalRv_castInt`, where the value may carry a byte. -/
theorem evalRv_castNum (hc : ctx.dm = dm) {ce : Expr} {src : CType} {k : IntKind} (hk : k.isChar = false) {f : Nat}
    {m m2 : Mem} {w : Value} {x : Int} (hw : w.num? = some x) (h : evalRv ctx env f ce m = .ok (w, m2)) :
    evalRv ctx env (f + 1) (.cast src (.int k) ce) m = .ok (.int k (dm.convert k x), m2) := by
  rw [evalRv]
  simp only [bind, StateT.bind, h, Except.bind, act, Compiler.Kit.castVal_num hk hw, hc]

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
object: the value converted to the kind `bitWork`, masked and shifted. -/
def bfStored (dm : DataModel) (core : Ident) (bit w : Nat) (k : IntKind) : Expr :=
  let v := bfScratch core k
  let u : Expr := if k == (bitWork dm bit w) then v else .cast (.int k) (.int (bitWork dm bit w)) v
  let u := if w ≥ dm.width (bitWork dm bit w) then u else .binop .band (bitWork dm bit w) u (.intConst (bitWork dm bit w) (2 ^ w - 1))
  if bit % 8 == 0 then u else .binop .shl (bitWork dm bit w) u (.intConst .int (bit % 8 : Nat))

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
      (Elab.bitValue dm (bitWork dm bit w) (if bit % 8 == 0 then stored
        else .binop .shr (bitWork dm bit w) stored (.intConst .int (bit % 8 : Nat))) w k))

/-- A simple assignment to a bit-field (`Elab.bitAssign`): the core
stores the value in the scratch object, then the bytes of the bit-field,
as `bfStoreBytes` does, and gives the value of the bit-field after the
store (§6.5.16p3, §6.5.16.1p2), in the memory the surface semantics
gives. -/
theorem bfStore_core (hs : PSane dm) (hc : ctx.dm = dm) {lv : Expr} {Q : Pointer}
    {RL : Mem → Except UB SV} (hl : LEv dm ctx env lv RL)
    {core : Ident} {ps : Pointer} (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps)
    (hne : Q.prov ≠ ps.prov)
    {bit w : Nat} {k : IntKind} (hw0 : 0 < w) (hwk : w ≤ dm.width k)
    (hsw : bit % 8 + w ≤ dm.width .ullong)
    (hj : ((bit / 8 + bfCount bit w : Nat) : Int) ≤ dm.maxValue (pdKind dm))
    {ve : Expr} {m m2 m3 m4 : Mem} {w0 : Value} {x y : Int} (hw : w0.num? = some x) (hm : Small dm ctx m)
    (hm2 : Small dm ctx m2)
    (hv : ∃ N, ∀ f, N ≤ f → evalRv ctx env f ve m = .ok (w0, m2))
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
  obtain ⟨uw, hsw'⟩ := bitWork_work hs hsw
  obtain ⟨us, ub, uc, uW⟩ := workS_bitWork (dm := dm) bit w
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
      simp only [Except.bind, SV.toPtr_ptr, readSV_plain (show IntKind.isChar .ullong = false from rfl), h,
        Except.map, SV.convTo_int]
  have hr0 : ∀ m x, R0 m = .ok x → dm.inRange k x := by
    intro m x h
    simp only [R0] at h
    cases h' : readInt dm m .ullong ps with
    | error _ => simp [h', Except.map] at h
    | ok z =>
      simp only [h', Except.map, Except.ok.injEq] at h
      subst h
      exact dm.convert_inRange _ _ (hs.sane.width k)
  have hsh := REv.bitsShifted (sh := bit % 8) uw hs hc hv0 hr0 hw0 hsw'
  have hres := REv.bitStored uw us ub uc uW hs hc hsh hw0 hwk hsw'
  let R1 : Mem → Except UB Int := fun m => (R0 m).map fun x => bfBits w x * 2 ^ (bit % 8)
  have hus : REv dm ctx env (bfStored dm core bit w k) (.int (bitWork dm bit w)) (fun m => (R1 m).map .int) := by
    refine hsh.mono fun m _ v hv => ?_
    simp only [R1] at hv
    cases h : R0 m with
    | error _ => simp [h, Except.map] at hv
    | ok z => simp only [h, Except.map] at hv ⊢; exact hv
  have hR1 : ∀ m U, R1 m = .ok U → 0 ≤ U ∧ U < 2 ^ dm.width (bitWork dm bit w) := by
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
          (Elab.bitValue dm (bitWork dm bit w) (if bit % 8 == 0 then bfStored dm core bit w k
            else .binop .shr (bitWork dm bit w) (bfStored dm core bit w k) (.intConst .int (bit % 8 : Nat))) w k))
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
  have hcast := evalRv_castNum (src := .int k) (k := .ullong) hc rfl hw (hNv g (by omega))
  have hset := evalRv_assign_int hc hm2.2.2.1 hlv hcast (by rw [hcc]; exact h3) h3r
  exact evalRv_comma hset (by rw [List.range_eq_range']; exact hN3 (g + 2) (by omega))


/-- The elaborator on a simple assignment of `ve` to a bit-field whose
lvalue names an object or a member of one, not volatile, where its own
object is in scope (`Elab.bitAssign`): the core expression `bfStoreExpr`,
which keeps the state. -/
theorem bitAssign_simple {s : Elab.St} {vb : EV} {k : CompositeKind} {tag rn : String} {c : Bool}
    {o : Option Ast.Expr} {first : Bool}
    {b : BitF} {ve : Expr} {core : Ident} {qt : QType} {st : Bool} (hd : s.dm = dm)
    (hfix : fixedLv vb.e = true)
    (hvol : vb.volatile = false)
    (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
    (hsc : s.ids.findSome? (·.lookup scratchName) = some (.var core qt st)) :
    bitAssign (bitEV vb k tag rn c b o) (fun _ => pure ve) false true none none first s =
      .ok ({ e := bfStoreExpr dm (.member vb.e k tag rn) core ve b.bit b.width b.kind,
             t := .int (bitKind dm b.kind b.width) }, s) := by
  have hcond : fixedLv (.member vb.e k tag rn) = true := by simpa only [fixedLv] using hfix
  unfold bitAssign
  simp [bitEV, hcond, hvol, hd, scratchVar, lookupId, hsc, bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
    Except.bind, bfStoreExpr, bfStored, bfScratch, bitStores_eq]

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
        a.exposed && a.live && a.base ≤ v && v ≤ a.base + a.size)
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
of the declared kind `k`: converted to the kind `bitWork`, masked to the
width and shifted to the first bit of the bit-field in its bytes. -/
def bfStoredOf (dm : DataModel) (v : Expr) (bit w : Nat) (k : IntKind) : Expr :=
  let u : Expr := if k == (bitWork dm bit w) then v else .cast (.int k) (.int (bitWork dm bit w)) v
  let u := if w ≥ dm.width (bitWork dm bit w) then u else .binop .band (bitWork dm bit w) u (.intConst (bitWork dm bit w) (2 ^ w - 1))
  if bit % 8 == 0 then u else .binop .shl (bitWork dm bit w) u (.intConst .int (bit % 8 : Nat))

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
    {R : Mem → Except UB Int} {bit w : Nat}
    (hus : REv dm ctx env us (.int (bitWork dm bit w)) (fun m => (R m).map .int))
    (hR : ∀ m U, R m = .ok U → 0 ≤ U ∧ U < 2 ^ dm.width (bitWork dm bit w))
    (hsw : bit % 8 + w ≤ dm.width .ullong)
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
    (hne : Q.prov ≠ ps.prov) {b : BitF} (hw0 : 0 < b.width)
    (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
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
  obtain ⟨uw, hsw'⟩ := bitWork_work hs hsw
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
  have hsh := REv.bitsShifted (sh := b.bit % 8) uw hs hc hve' hRV hw0 hsw'
  let R1 : Mem → Except UB Int := fun m => (RV m).map fun x => bfBits b.width x * 2 ^ (b.bit % 8)
  have hus : REv dm ctx env (bfStoredOf dm ve b.bit b.width b.kind) (.int (bitWork dm b.bit b.width))
      (fun m => (R1 m).map .int) := by
    refine hsh.mono fun m _ v hv => ?_
    simp only [R1] at hv
    cases h : RV m with
    | error _ => simp [h, Except.map] at hv
    | ok z => simp only [h, Except.map] at hv ⊢; exact hv
  have hR1 : ∀ m U, R1 m = .ok U → 0 ≤ U ∧ U < 2 ^ dm.width (bitWork dm b.bit b.width) := by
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
    have hin : dm.inRange b.kind X := hX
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
      simp only [Except.bind, SV.toPtr_ptr, readSV_plain (show IntKind.isChar .ullong = false from rfl), h,
        Except.map, SV.convTo_int]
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
  have hset := evalRv_assign_int hc hm2.2.2.1 hlv hcast (by rw [hcc]; exact h3) h3r
  exact evalRv_comma hset (by
    unfold bfBytesExpr
    rw [List.range_eq_range']
    exact hN3 (g + 2) (by omega))

/-- The value before `E++` or `E--` on a bit-field, as the elaborator
reads it back from the scratch object `core` (`Elab.bitAssign`). -/
def postCur (dm : DataModel) (core : Ident) (b : BitF) : EV :=
  ⟨.cast (.int .ullong) (.int (bitKind dm b.kind b.width)) (.load (.int .ullong) (.var core)),
    .int (bitKind dm b.kind b.width), false, false, false, false, false, false, none, none, none⟩

/-- The lvalue through which the elaborator reads and stores the bytes of a
bit-field that `lv` designates (`Elab.bitAssign`): through the address that the
object `pl` keeps, if there is one. -/
def bfVia (pl : Option Ident) (lv : Expr) : Expr :=
  match pl with
  | some c => .deref (.load (.pointer {} (.int .uchar)) (.var c))
  | none => lv

/-- The store of the address of `lv` in the object `pl` (`Elab.bitAssign`). -/
def placeExpr (pl : Option Ident) (lv : Expr) : Option Expr :=
  pl.map fun c => .assign (.pointer {} (.int .uchar)) (.var c) (.decay lv)

/-- The elaborator on `E++` or `E--` on a bit-field, not volatile, whose
address is fixed or kept in the object `pl` (`Elab.bitAssign` with `post`):
the core expression `bfPostExpr`, which keeps the state. -/
theorem bitAssign_post {s : Elab.St} {vb : EV} {k : CompositeKind} {tag rn : String} {c : Bool}
    {o : Option Ast.Expr} {first : Bool}
    {b : BitF} {new : EV → Elab.E Expr} {ve : Expr} {core : Ident} {qt : QType} {st : Bool}
    {pl : Option Ident} (hd : s.dm = dm) (hfix : pl = none → fixedLv vb.e = true)
    (hvol : vb.volatile = false)
    (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
    (hsc : s.ids.findSome? (·.lookup scratchName) = some (.var core qt st))
    (hnew : new (postCur dm core b) s = .ok (ve, s)) :
    bitAssign (bitEV vb k tag rn c b o) new true false pl none first s =
      .ok ({ e := afterPre (placeExpr pl (.member vb.e k tag rn))
               (bfPostExpr dm (bfVia pl (.member vb.e k tag rn)) core b ve),
             t := .int (bitKind dm b.kind b.width) }, s) := by
  unfold bitAssign
  simp only [postCur] at hnew
  cases pl with
  | none =>
    have hcond : fixedLv (.member vb.e k tag rn) = true := by simpa only [fixedLv] using hfix rfl
    simp [bitEV, hcond, hvol, hd, scratchVar, lookupId, hsc, bind,
      StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
      Except.bind, bfPostExpr, bfBytesExpr, bfStoredOf, bitRV, bitStores_eq, hnew, afterPre, placeExpr, bfVia]
  | some c =>
    cases first <;>
    simp [bitEV, hvol, hd, scratchVar, lookupId, hsc, bind,
      StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
      Except.bind, bfPostExpr, bfBytesExpr, bfStoredOf, bitRV, bitStores_eq, hnew, afterPre, placeExpr, bfVia]

/-! ## Memories that read alike

The implementation evaluates the lvalue of a bit-field again for each byte that
it stores. Between two of the evaluations it stores bytes, but none that an
evaluation reads (`qbfStore` leaves that undefined), so each gives the same. -/

/-- The allocation `a` but for its bytes. -/
def shape (a : Allocation) : Allocation := { a with bytes := [] }

/-- The memory `M` has the allocations that `m` has, but for their bytes, and
at the accesses `rd` the bytes too. -/
structure Reads (m M : Mem) (rd : List Span) : Prop where
  shape : M.allocs.map Sem.shape = m.allocs.map Sem.shape
  regions : M.regions = m.regions
  load : ∀ s ∈ rd, ∀ (p : Pointer) (n al : Nat), p.prov = s.1.prov → s.1.addr ≤ p.addr →
    p.addr + n ≤ s.1.addr + s.2 → M.loadBytes p n al = m.loadBytes p n al

/-- What the shapes of two allocations have. -/
theorem shape_eq {a b : Allocation} (h : Sem.shape a = Sem.shape b) :
    a.base = b.base ∧ a.size = b.size ∧ a.live = b.live ∧ a.kind = b.kind ∧ a.exposed = b.exposed := by
  cases a; cases b
  simp only [Sem.shape, Allocation.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, -, h5, -⟩ := h
  exact ⟨h2, h3, h4, h1, h5⟩

theorem Reads.refl (m : Mem) (rd : List Span) : Reads m m rd := ⟨rfl, rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem Reads.trans {m m1 m2 : Mem} {rd : List Span} (h1 : Reads m m1 rd) (h2 : Reads m1 m2 rd) :
    Reads m m2 rd :=
  ⟨h2.shape.trans h1.shape, h2.regions.trans h1.regions,
    fun s hs p n al a b c => (h2.load s hs p n al a b c).trans (h1.load s hs p n al a b c)⟩

theorem Reads.mono {m M : Mem} {rd rd' : List Span} (h : Reads m M rd) (hs : ∀ s ∈ rd', s ∈ rd) :
    Reads m M rd' := ⟨h.shape, h.regions, fun s hs' => h.load s (hs s hs')⟩

/-- An access to a volatile object is recorded in the memory, which reads as
before. -/
theorem Reads.emit (m : Mem) (ev : List Event) (rd : List Span) : Reads m (emitEv m ev) rd :=
  ⟨rfl, rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem Reads.get {m M : Mem} {rd : List Span} (h : Reads m M rd) (id : Nat) :
    (M.allocs[id]?).map Sem.shape = (m.allocs[id]?).map Sem.shape := by
  have := congrArg (fun l => l[id]?) h.shape
  simpa only [List.getElem?_map] using this

/-- What an integer converts to as a pointer (§6.3.2.3p5) does not depend on
the bytes of the allocations. -/
theorem Reads.intToPtr {m M : Mem} {rd : List Span} (h : Reads m M rd) : M.intToPtr = m.intToPtr := by
  have key : ∀ (v : Nat) (as bs : List Allocation) (n : Nat), as.map Sem.shape = bs.map Sem.shape →
      ((as.zipIdx n).find? fun (a, _) => a.exposed && a.live && a.base ≤ v &&
          v ≤ a.base + a.size).map (·.2) =
        ((bs.zipIdx n).find? fun (a, _) => a.exposed && a.live && a.base ≤ v &&
          v ≤ a.base + a.size).map (·.2) := by
    intro v as
    induction as with
    | nil => intro bs n h; cases bs with
      | nil => rfl
      | cons => cases h
    | cons a as ih =>
      intro bs n h
      cases bs with
      | nil => cases h
      | cons b bs =>
        simp only [List.map_cons, List.cons.injEq] at h
        obtain ⟨e1, e2, e3, e4, e5⟩ := shape_eq h.1
        simp only [List.zipIdx_cons, List.find?_cons, e1, e2, e3, e4, e5]
        generalize (b.exposed && b.live && decide (b.base ≤ v) &&
          decide (v ≤ b.base + b.size)) = c
        cases c
        · exact ih bs (n + 1) h.2
        · rfl
  funext v
  have hr : M.recoverProvenance v = m.recoverProvenance v := by
    have := key v _ _ 0 h.shape
    unfold Mem.recoverProvenance
    revert this
    generalize List.find? _ _ = x
    generalize List.find? _ _ = y
    intro e
    rcases x with _ | ⟨_, i⟩ <;> rcases y with _ | ⟨_, j⟩ <;> simp_all
  simp only [Mem.intToPtr, hr]

theorem Reads.decode {m M : Mem} {rd : List Span} (h : Reads m M rd) : M.decodePtr = m.decodePtr := by
  funext bs
  simp only [Mem.decodePtr, h.intToPtr]

theorem Reads.objectOf {m M : Mem} {rd : List Span} (h : Reads m M rd) (p : Pointer) :
    (∃ u, M.objectOf p = .error u ∧ m.objectOf p = .error u) ∨
      ∃ i a b, M.objectOf p = .ok (i, a) ∧ m.objectOf p = .ok (i, b) ∧ a.base = b.base ∧ a.size = b.size := by
  unfold Mem.objectOf
  split
  · exact .inl ⟨_, rfl, rfl⟩
  · rename_i id _
    have hg := h.get id
    rcases h1 : M.allocs[id]? with _ | a <;> rcases h2 : m.allocs[id]? with _ | b
    · exact .inl ⟨_, rfl, rfl⟩
    · simp [h1, h2] at hg
    · simp [h1, h2] at hg
    · simp only [h1, h2, Option.map_some, Option.some.injEq] at hg
      obtain ⟨e1, e2, e3, e4, -⟩ := shape_eq hg
      simp only [e3, e4]
      split
      · exact .inl ⟨_, rfl, rfl⟩
      · split
        · exact .inl ⟨_, rfl, rfl⟩
        · exact .inr ⟨_, _, _, rfl, rfl, e1, e2⟩

theorem Reads.ptrAdd {m M : Mem} {rd : List Span} (h : Reads m M rd) (p : Pointer) (n : Int) (s : Nat) :
    M.ptrAdd p n s = m.ptrAdd p n s := by
  unfold Mem.ptrAdd
  rcases h.objectOf p with ⟨u, h1, h2⟩ | ⟨i, a, b, h1, h2, e1, e2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    simp only [bind, Except.bind, e1, e2]

theorem Reads.ptrDiff {m M : Mem} {rd : List Span} (h : Reads m M rd) (p q : Pointer) (s : Nat) :
    M.ptrDiff p q s = m.ptrDiff p q s := by
  unfold Mem.ptrDiff
  rcases h.objectOf p with ⟨u, h1, h2⟩ | ⟨i, a, b, h1, h2, -, -⟩
  · rw [h1, h2]; rfl
  · rcases h.objectOf q with ⟨u, h3, h4⟩ | ⟨j, a', b', h3, h4, -, -⟩ <;> rw [h1, h2, h3, h4] <;> rfl

theorem Reads.move {m M : Mem} {rd : List Span} (h : Reads m M rd) (w : Nat) (p : Pointer) (n : Int) (s : Nat) :
    M.move w p n s = m.move w p n s := by
  unfold Mem.move; rw [h.ptrAdd, h.regions]

theorem Reads.dist {m M : Mem} {rd : List Span} (h : Reads m M rd) (p q : Pointer) (s : Nat) :
    M.dist p q s = m.dist p q s := by
  unfold Mem.dist; rw [h.ptrDiff, h.regions]

theorem Reads.fnAt {m M : Mem} {rd : List Span} (h : Reads m M rd) (g : String) : fnAt M g = fnAt m g := by
  have key : ∀ (as bs : List Allocation) (i : Nat), as.map Sem.shape = bs.map Sem.shape →
      fnAtFrom g as i = fnAtFrom g bs i := by
    intro as
    induction as with
    | nil => intro bs i h; cases bs with
      | nil => rfl
      | cons => cases h
    | cons a as ih =>
      intro bs i h
      cases bs with
      | nil => cases h
      | cons b bs =>
        simp only [List.map_cons, List.cons.injEq] at h
        obtain ⟨e2, -, -, e1, -⟩ := shape_eq h.1
        simp only [fnAtFrom, e1, e2, ih bs (i + 1) h.2]
  exact key _ _ 0 h.shape

theorem Reads.fnOfPtr {m M : Mem} {rd : List Span} (h : Reads m M rd) (p : Pointer) :
    fnOfPtr M p = fnOfPtr m p := by
  unfold Sem.fnOfPtr
  split
  · rename_i id _
    have hg := h.get id
    rcases h1 : M.allocs[id]? with _ | a <;> rcases h2 : m.allocs[id]? with _ | b
    · rfl
    · simp [h1, h2] at hg
    · simp [h1, h2] at hg
    · simp only [h1, h2, Option.map_some, Option.some.injEq] at hg
      obtain ⟨e2, -, -, e1, -⟩ := shape_eq hg
      simp only [e1, e2]
  · rfl

/-- The lvalue conversion of an object that is not volatile. (What a register of a device
gives depends on the events before, too.) -/
theorem Reads.lconv {m M : Mem} {rd : List Span} {c : Option Cl} {v : SV} (h : Reads m M rd) (hv : vty c = none)
    (hs : ∀ s ∈ rdOf dm σ c v, s ∈ rd) : lconv dm σ M c v = lconv dm σ m c v := by
  rcases c with _ | ⟨t, q⟩ | t
  · rfl
  rotate_left
  · rfl
  cases t with
  | int k =>
    have hl := h.load ⟨v.toPtr, szOf dm σ.tags (.int k), none⟩ (hs _ (by simp [rdOf])) v.toPtr (dm.sizeOf k)
      (dm.sizeOf k) rfl (Nat.le_refl _) (by simp [szOf, sizeAlign])
    have hq : q.volatile = false := by
      obtain ⟨a, b⟩ := q
      cases b with
      | false => rfl
      | true => cases hv
    simp only [Sem.lconv, hq, Bool.false_eq_true, ↓reduceIte, readSV, hl]
  | pointer q' t' =>
    have hl := h.load ⟨v.toPtr, szOf dm σ.tags (.pointer q' t'), none⟩ (hs _ (by simp [rdOf])) v.toPtr
      dm.sizeofPointer dm.sizeofPointer rfl (Nat.le_refl _) (by simp [szOf, sizeAlign])
    simp only [Sem.lconv, readPtr, hl, h.decode]
  | float k =>
    have hl := h.load ⟨v.toPtr, szOf dm σ.tags (.float k), none⟩ (hs _ (by simp [rdOf])) v.toPtr (fltSize k)
      (fltSize k) rfl (Nat.le_refl _) (by cases k <;> simp [szOf, sizeAlign, fltSize])
    simp only [Sem.lconv, readFlt, hl]
  | composite k tag =>
    simp only [Sem.lconv]
    split
    · rename_i n a hsa
      rw [h.load ⟨v.toPtr, szOf dm σ.tags (.composite k tag), none⟩ (hs _ (by simp [rdOf])) v.toPtr n a rfl
        (Nat.le_refl _) (by simp [szOf, hsa])]
    · rfl
  | _ => rfl

/-- The bytes that hold a bit-field, read. -/
theorem Reads.bfRead {m M : Mem} {rd : List Span} {p : Pointer} {b : BitF} (h : Reads m M rd)
    (hs : bfSpan dm b p ∈ rd) : bfRead dm M p b = bfRead dm m p b := by
  have key : ∀ n, n ≤ bfCount b.bit b.width →
      bfRaw dm M { p with addr := (p.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) } b.bit n =
        bfRaw dm m { p with addr := (p.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) } b.bit n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      simp only [bfRaw, ih (by omega), h.ptrAdd]
      congr 1; funext a
      rcases hp : m.ptrAdd { p with addr := (p.addr + b.off) % 2 ^ (8 * dm.sizeofPointer) }
          ((b.bit / 8 + n : Nat) : Int) 1 with e | p1
      · rfl
      have h1 := ptrAdd_prov hp
      have h2 := ptrAdd_addr hp
      simp only at h1 h2
      have hl := h.load _ hs p1 (dm.sizeOf .uchar) (dm.sizeOf .uchar) h1 (by simp only [bfSpan]; omega)
        (by simp only [bfSpan, show dm.sizeOf .uchar = 1 from rfl]; omega)
      simp only [bind, Except.bind, readInt, hl]
  simp only [Sem.bfRead, key _ (Nat.le_refl _)]

/-- A store of an object of another allocation. -/
theorem Reads.write {m m' : Mem} {k : IntKind} {ps : Pointer} {z : Int} {rd : List Span}
    (h : writeInt dm m k ps z = .ok m') (hne : rd.any (fun s => s.1.prov == ps.prov) = false) :
    Reads m m' rd := by
  refine ⟨?_, by obtain ⟨_, _, _, -, -, -, rfl⟩ := storeBytes_ok h; rfl, fun s hs p n al hp _ _ => load_store_prov h ?_⟩
  · obtain ⟨id, off, a, -, ha, -, rfl⟩ := storeBytes_ok h
    refine List.ext_getElem? fun i => ?_
    simp only [List.getElem?_map, List.getElem?_set]
    split
    · subst_vars
      split
      · rw [ha]; rfl
      · rename_i hlt; rw [List.getElem?_eq_none (by omega)]
    · rfl
  · rw [hp]
    simpa using List.any_eq_false.1 hne s hs

/-- The bytes of a bit-field, stored, where the accesses do not touch them. -/
theorem Reads.bfStore {q : Pointer} {bit w U : Nat} {rd : List Span}
    {bs : Option (Nat × Nat)} (hh : hits [⟨⟨q.prov, q.addr + bit / 8⟩, bfCount bit w, bs⟩] rd = false) :
    ∀ (n : Nat) {m m' : Mem}, n ≤ bfCount bit w → m.WF → bfStoreBytes dm q bit w U m n = .ok m' →
      Reads m m' rd := by
  intro n m m' hn hw h
  have hd : ∀ (n : Nat) {m m' : Mem}, bfStoreBytes dm q bit w U m n = .ok m' →
      m'.allocs.map Sem.shape = m.allocs.map Sem.shape ∧ m'.regions = m.regions := by
    intro n
    induction n with
    | zero => intro m m' h; cases h; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro m m' h
      simp only [bfStoreBytes] at h
      obtain ⟨m1, h1, h⟩ := mbind_ok.1 h
      obtain ⟨p1, hp1, h⟩ := mbind_ok.1 h
      split at h <;>
      · obtain ⟨o, -, h⟩ := mbind_ok.1 h
        obtain ⟨m2, h2, h⟩ := mbind_ok.1 h
        obtain ⟨-, -, h⟩ := mbind_ok.1 h
        cases h
        have h3 := Reads.write (rd := []) h2 rfl
        exact ⟨h3.shape.trans (ih h1).1, h3.regions.trans (ih h1).2⟩
  refine ⟨(hd n h).1, (hd n h).2, fun s hs p k al hp h1 h2 => ?_⟩
  have ha : Apart p k ⟨q.prov, q.addr + bit / 8⟩ (bfCount bit w) := by
    have hh' := hh
    simp only [hits, List.any_cons, List.any_nil, Bool.or_false] at hh'
    have := List.any_eq_false.1 hh' s hs
    simp only [Span.overlaps, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and, Nat.not_lt] at this
    by_cases e : q.prov = s.1.prov
    · have h3 := this
      by_cases h4 : q.addr + bit / 8 < s.1.addr + s.2
      · have := h3 ⟨e, h4⟩
        exact .inr (.inr (by simp only; omega))
      · exact .inr (.inl (by simp only; omega))
    · exact .inl (by rw [hp]; exact Ne.symm e)
  exact (bfStoreBytes_load ha n hn hw h).1

end safecc.Front.Sem
