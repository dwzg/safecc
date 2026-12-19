-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabProto
import safecc.Front.Sem.LUnit
import safecc.Front.Sem.ElabTagBase
import Std.Data.String.ToNat

/-!
# The elaborator on definitions of structure and union types

A definition of a structure or union type of the fragment at file scope
(`ldefine`, §6.7.2.1, §6.7.2.3p6), whose members may define structure
and union types themselves (§6.2.1p4), gives the elaborator the types
the surface semantics has, with the same tags and the same layouts
(`ldefine_elab`, `TypeEnv.define`), and records which members are
`const` (§6.7.3). `FileTags` says that the structure and union types in
scope at file scope agree with the elaborator's state, and with the
core program's types (`defineAll`); `FileTagsP` says so inside member
lists, and a definition keeps it.
-/

namespace safecc.Front.Sem

open safecc.C safecc.Front.Elab

/-- The structure and union types of the identifiers `σ` at file scope
agree with the elaborator's state `s`, for the data model `dm`: they are
the elaborator's types (`tenv`) and the core program's (`defineAll` of
the composites), with the layout `StructLayout` says, of members of
complete types (§6.7.2.1p3) of positive sizes, none a name of the
implementation but the members that hold the bit-fields, which are the
elaborator's (§6.7.2.1p9, p11), none a flexible array member or
`volatile`; the tags at
file scope are those of `σ`, each the tag of its type in the core
(§6.7.2.3p4), or tags of enumerations, which `σ` does not keep
(`PEnv.enumTag`, §6.7.2.2p4); the `const` members are those of `σ` (§6.7.3); a tag
`σ` does not declare names no type of the elaborator or the core, if it
has no `.`, as no identifier has (§6.4.2.1p1): the types declared in
blocks have tags with one (`Elab.blockTag`), and there are as many of
them as the elaborator counts. -/
structure FileTags (dm : DataModel) (σ : PEnv) (s : Elab.St) : Prop where
  tenv : s.tenv = σ.tags
  flex : s.flex = []
  pos : ∀ ci ∈ σ.tags, 0 < ci.size
  /-- The bit-fields of the structure types are the elaborator's (§6.7.2.1p9, p11). -/
  bits : s.bitFields = σ.bits
  /-- No bit-field has the name of a member of the core type. -/
  bitsOk : ∀ k tag ci, σ.tags.find? k tag = some ci → ∀ b ∈ (σ.bits.lookup (k, tag)).getD [],
    ∀ m ∈ ci.decl.members, m.name ≠ b.name
  /-- The types with bit-fields are types of `σ`. -/
  bitsIn : ∀ k tag, (σ.bits.lookup (k, tag)).isSome = true → (σ.tags.find? k tag).isSome = true
  quals : ∀ k tag f, (s.memberQuals.lookup (k, tag, f)).getD (false, false) = (σ.cq k tag f, false)
  scope : ∃ f0, s.tags = [f0] ∧ ∀ y, f0.lookup y = (σ.stags y).map tagInfoOf ∨
    (σ.stags y = none ∧ f0.lookup y = some (enumInfo y))
  undef : ∀ y, '.' ∉ y.toList → σ.stags y = none → (∀ k, σ.tags.find? k y = none) ∧
    (∀ k f, s.memberQuals.lookup (k, y, f) = none ∧ σ.cq k y f = false) ∧
    y ∉ s.coreTags ∧ s.tagNext.lookup y = none
  lay : ∀ tag ci, σ.tags.find? .struct tag = some ci → StructLayout dm σ.tags ci
  complete : ∀ ci ∈ σ.tags, ∀ m ∈ ci.decl.members, (sizeAlign dm σ.tags m.ty).isSome = true
  comps : defineAll dm s.composites.toList [] = some σ.tags
  impl : ∀ d ∈ s.composites.toList, implTag d.tag = false
  /-- A tag in scope declares a complete type (§6.7.2.1p8). -/
  stagsIn : ∀ y k c, σ.stags y = some (k, c) → (σ.tags.find? k c).isSome = true
  cnt : s.tagCount = σ.ntag
  qdef : ∀ k tg f, σ.cq k tg f = true → (σ.tags.find? k tg).isSome = true

/-- At the start of a translation unit no structure or union type is
declared (§6.2.1p4). -/
theorem FileTags.init {dm : DataModel} {s : Elab.St} (ht : s.tenv = []) (hf : s.flex = [])
    (hq : s.memberQuals = []) (hs : s.tags = [[]]) (hc : s.coreTags = [])
    (hn : s.tagNext = []) (hco : s.composites = #[]) (hcnt : s.tagCount = 0)
    (hb : s.bitFields = []) :
    FileTags dm { ids := fun _ => none } s := by
  refine ⟨ht, hf, fun _ h => (by cases h), hb, fun _ _ _ h => (by cases h),
    fun _ _ h => (by cases h), fun k tag f => (by simp [hq]),
    ⟨[], hs, fun y => .inl rfl⟩, fun y _ _ => ⟨fun k => rfl, fun k f => (by simp [hq]), (by simp [hc]),
      (by simp [hn])⟩, fun tag ci h => (by cases h), fun _ h => (by cases h),
    (by simp [hco, defineAll]), (by simp [hco]), fun _ _ _ h => (by cases h), hcnt,
    fun _ _ _ h => (by cases h)⟩

/-- The tags in scope at file scope name their types in the elaborator. -/
theorem FileTags.tagsOk {dm : DataModel} {σ : PEnv} {s : Elab.St} (h : FileTags dm σ s) :
    TagsOk σ.stags s := fun tg k c h' => by
  obtain ⟨f0, hf, hl⟩ := h.scope
  rw [hf]
  rcases hl tg with e | ⟨e, -⟩
  · simp [e, h', tagInfoOf]
  · rw [h'] at e; cases e

/-- A state that keeps the types, the tags and what the elaborator has
of the program's types keeps `FileTags`; so do identifiers in scope of
the same types. -/
theorem FileTags.keep {dm : DataModel} {σ σ' : PEnv} {s s' : Elab.St} (h : FileTags dm σ s)
    (htg : σ'.tags = σ.tags) (hst : σ'.stags = σ.stags) (hcq : σ'.cq = σ.cq)
    (ht : s'.tenv = s.tenv) (hf : s'.flex = s.flex) (hq : s'.memberQuals = s.memberQuals)
    (hs : s'.tags = s.tags) (hc : s'.coreTags = s.coreTags) (hn : s'.tagNext = s.tagNext)
    (hco : s'.composites = s.composites) (hcn : s'.tagCount = s.tagCount) (hnt : σ'.ntag = σ.ntag)
    (hb : s'.bitFields = s.bitFields) (hσb : σ'.bits = σ.bits) :
    FileTags dm σ' s' := by
  obtain ⟨h1, h2, h3, h4a, h4b, h4c, h5, ⟨f0, h6, h6'⟩, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  refine ⟨by rw [ht, htg, h1], by rw [hf, h2], by rw [htg]; exact h3,
    by rw [hb, hσb]; exact h4a, by rw [htg, hσb]; exact h4b, by rw [htg, hσb]; exact h4c,
    by rw [hq, hcq]; exact h5, ⟨f0, by rw [hs, h6], by rw [hst]; exact h6'⟩, fun y hd hy => ?_,
    by rw [htg]; exact h8, by rw [htg]; exact h9, by rw [hco, htg]; exact h10,
    by rw [hco]; exact h11, by rw [hst, htg]; exact h12, by rw [hcn, hnt]; exact h13,
    by rw [hcq, htg]; exact h14⟩
  rw [hst] at hy
  obtain ⟨e1, e2, e3, e4⟩ := h7 y hd hy
  exact ⟨by rw [htg]; exact e1, by rw [hq, hcq]; exact e2, by rw [hc]; exact e3, by rw [hn]; exact e4⟩

/-- After a function definition, whose blocks may declare structure and
union types (§6.7.2.3p5), of tags with a `.` (`Elab.blockTag`) that
are not in scope at file scope (§6.2.1p4): `FileTags` holds of the
types after it if the elaborator's types are those (`TyAg`), they extend
those before, the tags in scope stay, and the types, `const` members and
core names of tags without a `.` stay. -/
theorem FileTags.block {dm : DataModel} {σ σ' : PEnv} {s s' : Elab.St} (h : FileTags dm σ s)
    (hty : TyAg σ' s') (hdm : s'.dm = dm) (hx : TExt σ.tags σ'.tags) (hst : σ'.stags = σ.stags)
    (hs : s'.tags = s.tags) (hn : s'.tagNext = s.tagNext)
    (hu : ∀ y, '.' ∉ y.toList → (∀ k, σ'.tags.find? k y = σ.tags.find? k y) ∧
      (∀ k f, s'.memberQuals.lookup (k, y, f) = s.memberQuals.lookup (k, y, f)) ∧
      (∀ k f, σ'.cq k y f = σ.cq k y f) ∧ (y ∈ s'.coreTags ↔ y ∈ s.coreTags)) :
    FileTags dm σ' s' := by
  obtain ⟨f0, h6, h6'⟩ := h.scope
  refine ⟨hty.tenv, hty.flex, hty.pos, hty.bits, hty.bitsOk, hty.bitsIn, hty.quals,
    ⟨f0, by rw [hs, h6], by rw [hst]; exact h6'⟩, fun y hd hy => ?_, by rw [← hdm]; exact hty.lay,
    by rw [← hdm]; exact hty.complete, by rw [← hdm]; exact hty.comps, hty.impl,
    fun y k c hy => ?_, hty.cnt, hty.qdef⟩
  · rw [hst] at hy
    obtain ⟨e1, e2, e3, e4⟩ := h.undef y hd hy
    obtain ⟨u1, u2, u3, u4⟩ := hu y hd
    exact ⟨fun k => (u1 k).trans (e1 k), fun k f => ⟨(u2 k f).trans (e2 k f).1,
      (u3 k f).trans (e2 k f).2⟩, fun hm => e3 (u4.1 hm), by rw [hn]; exact e4⟩
  · rw [hst] at hy
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 (h.stagsIn y k c hy)
    rw [hx k c ci hci]; rfl

theorem isRunMember_bf (n : Nat) : isRunMember s!".bf{n}" = true := by
  simp [isRunMember]
  show ['.', 'b', 'f'] <+: ['.', 'b', 'f'] ++ Nat.toDigits 10 n
  exact List.prefix_append _ _

/-- Two elements of a list whose images by `f` have no duplicates are
the same where they have the same image. -/
theorem nodup_filterMap_eq {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (l.filterMap f).Nodup → ∀ a ∈ l, ∀ b ∈ l, ∀ x, f a = some x → f b = some x → a = b
  | [], _, a, ha, _, _, _, _, _ => by cases ha
  | c :: l, hnd, a, ha, b, hb, x, hfa, hfb => by
    have key : ∀ d ∈ l, f c = some x → f d = some x → False := by
      intro d hd h1 h2
      simp only [List.filterMap_cons, h1, List.nodup_cons, List.mem_filterMap] at hnd
      exact hnd.1 ⟨d, hd, h2⟩
    have hnd' : (l.filterMap f).Nodup := by
      simp only [List.filterMap_cons] at hnd
      split at hnd
      · exact hnd
      · exact (List.nodup_cons.1 hnd).2
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact (key b hb' hfa hfb).elim
    · exact (key a ha' hfb hfa).elim
    · exact nodup_filterMap_eq f l hnd' a ha' b hb' x hfa hfb

theorem plainsOf_nodup : ∀ (ms : List LMem), (ms.filterMap LMem.name?).Nodup →
    ((plainsOf ms).map (·.1)).Nodup
  | [], _ => by simp [plainsOf]
  | .plain x t c :: ms, h => by
    simp only [List.filterMap_cons, LMem.name?, List.nodup_cons, List.mem_filterMap] at h
    simp only [plainsOf, List.filterMap_cons, List.map_cons, List.nodup_cons, List.mem_map,
      List.mem_filterMap] at h ⊢
    refine ⟨?_, plainsOf_nodup ms h.2⟩
    rintro ⟨⟨y, t', c'⟩, ⟨m, hm, hm'⟩, rfl⟩
    apply h.1
    refine ⟨m, hm, ?_⟩
    cases m <;> simp_all
  | .bits x k w :: ms, h => by
    have h' : (ms.filterMap LMem.name?).Nodup := by
      simp only [List.filterMap_cons, LMem.name?] at h
      split at h
      · exact h
      · exact (List.nodup_cons.1 h).2
    simpa [plainsOf] using plainsOf_nodup ms h'
  | .anon t :: ms, h => by
    simp only [List.filterMap_cons, LMem.name?] at h
    simpa [plainsOf] using plainsOf_nodup ms h

theorem startsWith_dot (n : Nat) : (s!".{n}").startsWith "." = true := by
  simp
  exact List.prefix_append _ _

/-- What the members of the core type and the bit-fields of a layout
are: an ordinary member of the source, or a run of bit-fields, an array
of `unsigned char` of positive length, which no member of the source is
called; a named bit-field of the source. -/
def LPInv (l0 : List LMem) (p : LPack) : Prop :=
  (∀ m ∈ p.ms, (∃ c, LMem.plain m.name m.ty c ∈ l0) ∨
    (isRunMember m.name = true ∧ ∃ len, 0 < len ∧ m.ty = .array (.int .uchar) len) ∨
    (LMem.anon m.ty ∈ l0 ∧ m.name.startsWith "." = true)) ∧
  ∀ b ∈ p.bfs, ∃ k w, LMem.bits (some b.name) k w ∈ l0

theorem LPInv.close {l0 : List LMem} {p : LPack} (h : LPInv l0 p) : LPInv l0 p.close := by
  unfold LPack.close
  split
  · split
    · exact h
    · refine ⟨fun m hm => ?_, h.2⟩
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact h.1 m hm
      · exact .inr (.inl ⟨isRunMember_bf _, _, by omega, rfl⟩)
  · exact h

theorem lpack_inv {dm : DataModel} {E : TypeEnv} {u : Bool} {l0 : List LMem} :
    ∀ (l : List LMem) (p q : LPack), lpack dm E u p l = some q → (∀ m ∈ l, m ∈ l0) →
      LPInv l0 p → LPInv l0 q
  | [], p, q, h, _, hI => by simp only [lpack, Option.some.injEq] at h; subst h; exact hI
  | .plain x t c :: l, p, q, h, hl, hI => by
    simp only [lpack] at h
    split at h
    · refine lpack_inv l _ q h (fun m hm => hl m (List.mem_cons_of_mem _ hm)) ⟨fun m hm => ?_, hI.close.2⟩
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact hI.close.1 m hm
      · exact .inl ⟨c, hl _ List.mem_cons_self⟩
    · cases h
  | .anon t :: l, p, q, h, hl, hI => by
    simp only [lpack] at h
    split at h
    · refine lpack_inv l _ q h (fun m hm => hl m (List.mem_cons_of_mem _ hm)) ⟨fun m hm => ?_, hI.close.2⟩
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact hI.close.1 m hm
      · exact .inr (.inr ⟨hl _ List.mem_cons_self, startsWith_dot _⟩)
    · cases h
  | .bits x k w :: l, p, q, h, hl, hI => by
    simp only [lpack] at h
    have hl' : ∀ m ∈ l, m ∈ l0 := fun m hm => hl m (List.mem_cons_of_mem _ hm)
    split at h
    · cases h
    split at h
    · exact lpack_inv l _ q h hl' ⟨hI.1, hI.2⟩
    · refine lpack_inv l _ q h hl' ⟨?_, ?_⟩
      · rcases x with _ | y <;> exact hI.1
      · rcases x with _ | y
        · exact hI.2
        · intro b hb
          simp only [List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl
          · exact hI.2 b hb
          · exact ⟨k, w, hl _ List.mem_cons_self⟩

theorem LPInv.final {l0 : List LMem} {p : LPack} (h : LPInv l0 p) :
    ∀ m ∈ p.final, (∃ c, LMem.plain m.name m.ty c ∈ l0) ∨
      (isRunMember m.name = true ∧ ∃ len, 0 < len ∧ m.ty = .array (.int .uchar) len) ∨
    (LMem.anon m.ty ∈ l0 ∧ m.name.startsWith "." = true) := by
  intro m hm
  unfold LPack.final at hm
  split at hm
  · split at hm
    · simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact h.1 m hm
      · exact .inr (.inl ⟨isRunMember_bf _, _, by omega, rfl⟩)
    · exact h.1 m hm
  · exact h.1 m hm

/-- A structure or union specifier with a member list and the tag `x`
is not accepted where `x` is the tag of an enumeration in the current
scope (§6.7.2.3p2). -/
theorem structCore_notEnum {K : CompositeKind} {x : String} {s S0 : Elab.St} {c : String}
    {ti : TagInfo} (h : structCore K (some x) s = .ok (c, S0))
    (hx : s.tags.head?.bind (·.lookup x) = some ti) : ti.isEnum = false := by
  simp only [structCore, bind, StateT.bind, Except.bind, lookupTagHere, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure] at h
  simp only [hx] at h
  split at h
  · exact absurd h err_bind_ok
  · rename_i hc
    simp only [Bool.or_eq_true, not_or] at hc
    simpa using hc.1

/-! ## Definitions in member lists

A member declaration may define a structure or union type
(§6.7.2.1p1), whose tag is then in scope in the scope that encloses the
member list (§6.2.1p4, §6.7.2.3). The elaborator elaborates such a
definition inside its loop over the members of the type whose member
list has it. `FileTagsP` is `FileTags` there: the types whose member
lists enclose it are pending, not complete yet (§6.7.2.1p8). -/

/-- The state `s'` differs from `s` at most in what the elaborator has
of the structure, union and enumeration tags and types. -/
def TagFrame (s s' : Elab.St) : Prop :=
  s' = { s with coreTags := s'.coreTags, tagSrc := s'.tagSrc, tagNext := s'.tagNext,
                tagCount := s'.tagCount, tags := s'.tags, memberQuals := s'.memberQuals,
                tenv := s'.tenv, composites := s'.composites, bitFields := s'.bitFields }

theorem TagFrame.refl (s : Elab.St) : TagFrame s s := rfl

theorem TagFrame.trans {s1 s2 s3 : Elab.St} (h1 : TagFrame s1 s2) (h2 : TagFrame s2 s3) :
    TagFrame s1 s3 := by
  unfold TagFrame at *
  rw [h2]
  conv => lhs; rw [h1]

theorem TagFrame.dm {s s' : Elab.St} (h : TagFrame s s') : s'.dm = s.dm := by rw [h]
theorem TagFrame.ids {s s' : Elab.St} (h : TagFrame s s') : s'.ids = s.ids := by rw [h]

theorem blockTag_inj {x : String} {i j : Nat} (h : blockTag x i = blockTag x j) : i = j := by
  unfold blockTag at h
  have h2 := congrArg String.toList h
  simp only [String.toList_append] at h2
  have h3 : (toString i).toList = (toString j).toList := by simpa using h2
  exact Nat.repr_injective (String.ext h3)

/-- `FileTags` inside the member lists of the definitions at file scope
of the types `P`, each a kind and a core tag (§6.7.2.1p1): their names
are in scope (§6.2.1p7), in `σ` as in the elaborator, for types that are
not complete yet (§6.7.2.1p8), and the elaborator records the `const`
members of their types as it reads them (§6.7.3). A pending type with a
tag has that tag as its core tag, which the tag names; one without a tag
has a numbered one (`Elab.blockTag`). As in `FileTags`, the elaborator's
scope also has the tags of enumerations, which `σ` does not keep
(`PEnv.enumTag`, §6.7.2.2p4). -/
structure FileTagsP (dm : DataModel) (P : List (CompositeKind × String)) (σ : PEnv)
    (s : Elab.St) : Prop where
  tenv : s.tenv = σ.tags
  flex : s.flex = []
  pos : ∀ ci ∈ σ.tags, 0 < ci.size
  bits : s.bitFields = σ.bits
  bitsOk : ∀ k tag ci, σ.tags.find? k tag = some ci → ∀ b ∈ (σ.bits.lookup (k, tag)).getD [],
    ∀ m ∈ ci.decl.members, m.name ≠ b.name
  bitsIn : ∀ k tag, (σ.bits.lookup (k, tag)).isSome = true → (σ.tags.find? k tag).isSome = true
  quals : ∀ k tag f, tag ∉ P.map (·.2) →
    (s.memberQuals.lookup (k, tag, f)).getD (false, false) = (σ.cq k tag f, false)
  scope : ∃ f0, s.tags = [f0] ∧ ∀ y, f0.lookup y = (σ.stags y).map tagInfoOf ∨
    (σ.stags y = none ∧ f0.lookup y = some (enumInfo y))
  undef : ∀ y, '.' ∉ y.toList → σ.stags y = none →
    (∀ k, σ.tags.find? k y = none) ∧
    (∀ k f, s.memberQuals.lookup (k, y, f) = none ∧ σ.cq k y f = false) ∧
    y ∉ s.coreTags ∧ s.tagNext.lookup y = none
  lay : ∀ tag ci, σ.tags.find? .struct tag = some ci → StructLayout dm σ.tags ci
  complete : ∀ ci ∈ σ.tags, ∀ m ∈ ci.decl.members, (sizeAlign dm σ.tags m.ty).isSome = true
  comps : defineAll dm s.composites.toList [] = some σ.tags
  impl : ∀ d ∈ s.composites.toList, implTag d.tag = false
  stagsIn : ∀ y k c, σ.stags y = some (k, c) → (σ.tags.find? k c).isSome = true ∨ (k, c) ∈ P
  cnt : s.tagCount = σ.ntag
  qdef : ∀ k tg f, σ.cq k tg f = true → (σ.tags.find? k tg).isSome = true
  pshape : ∀ p ∈ P, ('.' ∉ p.2.toList ∧ σ.stags p.2 = some p) ∨
    ∃ j, j < σ.ntag ∧ p.2 = blockTag anonTag j
  nodup : (P.map (·.2)).Nodup

theorem FileTags.toP {dm : DataModel} {σ : PEnv} {s : Elab.St} (h : FileTags dm σ s) :
    FileTagsP dm [] σ s :=
  ⟨h.tenv, h.flex, h.pos, h.bits, h.bitsOk, h.bitsIn,
    fun k tag f _ => h.quals k tag f, h.scope, h.undef, h.lay, h.complete, h.comps, h.impl,
    fun y k c hy => .inl (h.stagsIn y k c hy), h.cnt, h.qdef, fun p hp => (by cases hp), List.nodup_nil⟩

theorem FileTagsP.toF {dm : DataModel} {σ : PEnv} {s : Elab.St} (h : FileTagsP dm [] σ s) :
    FileTags dm σ s :=
  ⟨h.tenv, h.flex, h.pos, h.bits, h.bitsOk, h.bitsIn,
    fun k tag f => h.quals k tag f (by simp), h.scope, h.undef, h.lay, h.complete, h.comps, h.impl,
    fun y k c hy => (h.stagsIn y k c hy).resolve_right (by simp), h.cnt, h.qdef⟩

/-- The tags in scope in a member list at file scope name their types in
the elaborator. -/
theorem FileTagsP.tagsOk {dm : DataModel} {P : List (CompositeKind × String)} {σ : PEnv}
    {s : Elab.St} (h : FileTagsP dm P σ s) : TagsOk σ.stags s := by
  intro tg k c h'
  obtain ⟨f0, hf, hl⟩ := h.scope
  rw [hf]
  rcases hl tg with e | ⟨e, -⟩
  · simp [e, h', tagInfoOf]
  · rw [h'] at e; cases e

/-- A new core tag, of the tag `x` that names no type or of the next
number, is none of a pending type. -/
theorem FileTagsP.fresh {dm : DataModel} {P : List (CompositeKind × String)} {σ : PEnv}
    {s : Elab.St} (h : FileTagsP dm P σ s) {c : String}
    (hc : ('.' ∉ c.toList ∧ σ.stags c = none) ∨ c = blockTag anonTag σ.ntag) :
    ∀ q ∈ P, q.2 ≠ c := by
  intro q hq e
  rcases h.pshape q hq with ⟨h1, h2⟩ | ⟨j, hj, h2⟩ <;> rcases hc with ⟨h3, h4⟩ | h3
  · rw [e, h4] at h2; cases h2
  · exact h1 (e ▸ h3 ▸ blockTag_dot anonTag σ.ntag)
  · exact h3 (e ▸ h2 ▸ blockTag_dot anonTag j)
  · rw [e, h3] at h2
    have := blockTag_inj h2
    omega

/-- The elaborator records the `const` members of a pending type: `FileTagsP` stays. -/
theorem FileTagsP.mq {dm : DataModel} {P : List (CompositeKind × String)} {σ : PEnv}
    {s : Elab.St} (h : FileTagsP dm P σ s)
    {l : List ((CompositeKind × String × String) × Bool × Bool)}
    (hl : ∀ e ∈ l, e.1.2.1 ∈ P.map (·.2)) :
    FileTagsP dm P σ { s with memberQuals := l ++ s.memberQuals } := by
  have key : ∀ k tg f, tg ∉ P.map (·.2) → (l ++ s.memberQuals).lookup (k, tg, f) =
      s.memberQuals.lookup (k, tg, f) := by
    intro k tg f htg
    rw [lookup_append']
    have : l.lookup (k, tg, f) = none := by
      cases e : l.lookup (k, tg, f) with
      | none => rfl
      | some v =>
        exfalso
        obtain ⟨e', he', hk⟩ : ∃ e' ∈ l, e'.1 = (k, tg, f) := by
          clear hl
          induction l with
          | nil => simp at e
          | cons a l ih =>
            obtain ⟨ka, va⟩ := a
            simp only [List.lookup_cons] at e
            split at e
            · rename_i hb
              exact ⟨(ka, va), List.mem_cons_self, by simp at hb; exact hb.symm⟩
            · obtain ⟨e', h1, h2⟩ := ih e
              exact ⟨e', List.mem_cons_of_mem _ h1, h2⟩
        have := hl e' he'
        rw [hk] at this
        exact htg this
    rw [this]; rfl
  refine ⟨h.tenv, h.flex, h.pos, h.bits, h.bitsOk, h.bitsIn,
    fun k tg f htg => by simp only; rw [key k tg f htg]; exact h.quals k tg f htg, h.scope,
    fun y hd hy => ?_, h.lay, h.complete, h.comps, h.impl, h.stagsIn, h.cnt, h.qdef, h.pshape,
    h.nodup⟩
  obtain ⟨e1, e2, e3, e4⟩ := h.undef y hd hy
  refine ⟨e1, fun k f => ⟨?_, (e2 k f).2⟩, e3, e4⟩
  simp only
  rw [key k y f (fun hm => by
    obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
    exact h.fresh (.inl ⟨hd, hy⟩) q hq e)]
  exact (e2 k f).1

/-- The member list of a definition with the tag `x` at file scope
begins (§6.2.1p7): the tag declares a new type, pending. -/
theorem FileTagsP.openTag {dm : DataModel} {P : List (CompositeKind × String)} {σ : PEnv}
    {s S0 : Elab.St} {K : CompositeKind} {x c : String} (h : FileTagsP dm P σ s)
    (hfile : s.ids.length ≤ 1) (hx : σ.stags x = none) (hdot : '.' ∉ x.toList)
    (hc : structCore K (some x) s = .ok (c, S0)) :
    c = x ∧ TagFrame s S0 ∧ FileTagsP dm ((K, x) :: P) (σ.openTag x K x) S0 ∧
      S0.memberQuals = s.memberQuals ∧
      (∀ k' f, s.memberQuals.lookup (k', x, f) = none) ∧ (∀ k' f, σ.cq k' x f = false) ∧
      (∀ k', σ.tags.find? k' x = none) := by
  obtain ⟨f0, hf0, hl0⟩ := h.scope
  obtain ⟨e1, e2, e3, e4⟩ := h.undef x hdot hx
  have hlx : f0.lookup x = none := by
    rcases hl0 x with e | ⟨-, e⟩
    · rw [e, hx]; rfl
    · have := structCore_notEnum (ti := enumInfo x) hc (by simp [hf0, e])
      simp [enumInfo] at this
  have hd : lookupTagHere x s = .ok (none, s) := by
    simp only [lookupTagHere, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.pure, Except.bind, hf0, List.head?_cons, Option.bind_some, hlx]
  have hfs : atFileScope s = .ok (true, s) := by
    simp [atFileScope, hfile, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.pure, Except.bind]
  have hc' := hc
  simp only [structCore, bind, StateT.bind, hd, Except.bind, newTag, hfs, ↓reduceIte] at hc'
  rcases h2 : newCoreTag x K s with _ | ⟨c2, s2⟩ <;> rw [h2] at hc'
  · cases hc'
  obtain ⟨hc2, rfl⟩ := newCoreTag_fresh e3 e4 h2
  rw [hc2] at hc'
  simp only [bindTag, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure,
    hf0, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hc'
  obtain ⟨rfl, rfl⟩ := hc'
  refine ⟨rfl, rfl, ?_, rfl, fun k f => (e2 k f).1, fun k f => (e2 k f).2, e1⟩
  have hfr := h.fresh (.inl ⟨hdot, hx⟩)
  refine ⟨h.tenv, h.flex, h.pos, h.bits, h.bitsOk, h.bitsIn, fun k tg f htg => ?_,
    ⟨_, rfl, fun y => ?_⟩, fun y hd' hy => ?_, h.lay, h.complete, h.comps,
    h.impl, fun y k c hy => ?_, h.cnt, h.qdef, fun p hp => ?_, ?_⟩
  · exact h.quals k tg f (fun hm => htg (List.mem_cons_of_mem _ hm))
  · by_cases e : y = x
    · subst e; simp [PEnv.openTag, tagInfoOf]
    · have : (y == x) = false := by simpa using e
      simp only [List.lookup_cons, this, PEnv.openTag, e, ↓reduceIte]
      exact hl0 y
  · have hyx : y ≠ x := fun e => by subst e; simp [PEnv.openTag] at hy
    simp only [PEnv.openTag, hyx, ↓reduceIte] at hy
    obtain ⟨u1, u2, u3, u4⟩ := h.undef y hd' hy
    refine ⟨u1, u2, ?_, ?_⟩
    · simp only [List.mem_cons, not_or]; exact ⟨hyx, u3⟩
    · simp only [List.lookup_cons]
      have : (y == x) = false := by simpa using hyx
      simp only [this, lookup_filter_ne x y hyx]
      exact u4
  · by_cases e : y = x
    · simp only [PEnv.openTag, e, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      exact .inr List.mem_cons_self
    · simp only [PEnv.openTag, e, ↓reduceIte] at hy
      rcases h.stagsIn y k c hy with h1 | h1
      · exact .inl h1
      · exact .inr (List.mem_cons_of_mem _ h1)
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact .inl ⟨hdot, by simp [PEnv.openTag]⟩
    · rcases h.pshape p hp with ⟨h1, h2⟩ | h1
      · refine .inl ⟨h1, ?_⟩
        have : p.2 ≠ x := hfr p hp
        simp only [PEnv.openTag, this, ↓reduceIte]
        exact h2
      · exact .inr h1
  · refine List.nodup_cons.2 ⟨fun hm => ?_, h.nodup⟩
    obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
    exact hfr q hq e

/-- The member list of a definition without a tag at file scope begins
(§6.7.2.3p6): a new type, of the next numbered core tag, pending, which
`anonTag` names. -/
theorem FileTagsP.openAnon {dm : DataModel} {P : List (CompositeKind × String)} {σ : PEnv}
    {s S0 : Elab.St} {K : CompositeKind} {c : String} (h : FileTagsP dm P σ s)
    (hc : structCore K none s = .ok (c, S0)) :
    c = blockTag anonTag σ.ntag ∧ TagFrame s S0 ∧
      FileTagsP dm ((K, c) :: P) ({ σ with ntag := σ.ntag + 1 }.openTag anonTag K c) S0 ∧
      S0.memberQuals = s.memberQuals ∧
      (∀ k' f, s.memberQuals.lookup (k', c, f) = none) ∧ (∀ k' f, σ.cq k' c f = false) ∧
      (∀ k', σ.tags.find? k' c = none) := by
  obtain ⟨f0, hf0, hl0⟩ := h.scope
  obtain ⟨S1, h1, h2⟩ := structCore_none hc
  obtain ⟨hc0, hfr1, hfr2, hS1⟩ := newBlockTag_ok h1
  have hcc : c = blockTag anonTag σ.ntag := by rw [hc0, h.cnt]
  subst hS1
  have e2 := bindTag_ok h2
  simp only [hf0] at e2
  subst e2
  have hfr1' : ∀ k', σ.tags.find? k' c = none := fun k' => by rw [← h.tenv]; exact hfr1 k'
  have hcq : ∀ k' f, σ.cq k' c f = false := fun k' f => by
    cases e : σ.cq k' c f
    · rfl
    · have := h.qdef k' c f e; rw [hfr1' k'] at this; cases this
  refine ⟨hcc, rfl, ?_, rfl, hfr2, hcq, hfr1'⟩
  have hdc : '.' ∈ c.toList := hcc ▸ blockTag_dot anonTag σ.ntag
  have hda : '.' ∈ anonTag.toList := by decide
  have hfr := h.fresh (.inr hcc)
  refine ⟨h.tenv, h.flex, h.pos, h.bits, h.bitsOk, h.bitsIn, fun k tg f htg => ?_,
    ⟨_, rfl, fun y => ?_⟩, fun y hd hy => ?_, h.lay, h.complete, h.comps,
    h.impl, fun y k c' hy => ?_, by simp [h.cnt, PEnv.openTag], h.qdef, fun p hp => ?_, ?_⟩
  · exact h.quals k tg f (fun hm => htg (List.mem_cons_of_mem _ hm))
  · by_cases e : y = anonTag
    · subst e; simp [PEnv.openTag, tagInfoOf]
    · have : (y == anonTag) = false := by simpa using e
      simp only [List.lookup_cons, this, PEnv.openTag, e, ↓reduceIte]
      exact hl0 y
  · have hya : y ≠ anonTag := fun e => hd (e ▸ hda)
    simp only [PEnv.openTag, hya, ↓reduceIte] at hy
    obtain ⟨u1, u2, u3, u4⟩ := h.undef y hd hy
    refine ⟨u1, u2, ?_, u4⟩
    simp only [List.mem_cons, not_or]
    exact ⟨fun e => hd (e ▸ hdc), u3⟩
  · by_cases e : y = anonTag
    · simp only [PEnv.openTag, e, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      exact .inr List.mem_cons_self
    · simp only [PEnv.openTag, e, ↓reduceIte] at hy
      rcases h.stagsIn y k c' hy with h1 | h1
      · exact .inl h1
      · exact .inr (List.mem_cons_of_mem _ h1)
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact .inr ⟨σ.ntag, Nat.lt_succ_self _, hcc⟩
    · rcases h.pshape p hp with ⟨h1, h2⟩ | ⟨j, hj, h2⟩
      · refine .inl ⟨h1, ?_⟩
        have : p.2 ≠ anonTag := fun e => h1 (e ▸ hda)
        simp only [PEnv.openTag, this, ↓reduceIte]
        exact h2
      · exact .inr ⟨j, Nat.lt_succ_of_lt hj, h2⟩
  · refine List.nodup_cons.2 ⟨fun hm => ?_, h.nodup⟩
    obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
    exact hfr q hq e

set_option maxHeartbeats 1000000 in
/-- **The member list of a definition at file scope ends** (§6.7.2.1p8):
the elaborator defines the type the surface semantics has
(`PEnv.defCore`), of the same core tag and the same layout, the name of
the definition names it, and `FileTagsP` holds without it pending. -/
theorem FileTagsP.close {dm : DataModel} (hs : PSane dm) {P : List (CompositeKind × String)}
    {y : String} {K : CompositeKind} {c : String} {σL : PEnv} {sL s' : Elab.St} {ms : List LMem}
    (h : FileTagsP dm ((K, c) :: P) σL sL)
    (hyc : (y = c ∧ '.' ∉ y.toList) ∨ (y = anonTag ∧ '.' ∈ c.toList))
    (hq : ∀ k' f, (sL.memberQuals.lookup (k', c, f)).getD (false, false) =
      (if k' = K then (((plainsOf ms).lookup f).map (·.2)).getD false else false, false))
    (hcq : ∀ k' f, σL.cq k' c f = false) (hfc : ∀ k', σL.tags.find? k' c = none)
    (himpl : implTag c = false) (hms : ∀ m ∈ ms, lmemOk dm σL.tags m = true)
    (hnd : (ms.filterMap LMem.name?).Nodup)
    {p : LPack} (hp : lpack dm σL.tags (K == .union) {} ms = some p) {E : TypeEnv}
    (hE : TypeEnv.define dm σL.tags { kind := K, tag := c, members := p.final, align := p.align } =
      some E)
    (ht : s'.tenv = E)
    (hco : s'.composites =
      sL.composites.push { kind := K, tag := c, members := p.final, align := p.align })
    (hbf : s'.bitFields = if p.bfs.isEmpty then sL.bitFields else ((K, c), p.bfs) :: sL.bitFields)
    (hmq : s'.memberQuals = sL.memberQuals) (hfl : s'.flex = sL.flex)
    (hct : s'.coreTags = sL.coreTags) (htn : s'.tagNext = sL.tagNext)
    (hcnt : s'.tagCount = sL.tagCount)
    (htags : ∃ f0 f1, sL.tags = [f0] ∧ s'.tags = [f1] ∧ f1.lookup y = some (tagInfoOf (K, c)) ∧
      ∀ z, z ≠ y → f1.lookup z = f0.lookup z) :
    FileTagsP dm P { σL with
        tags := E
        stags := fun z => if z = y then some (K, c) else σL.stags z
        cq := fun k' tg f =>
          if k' = K ∧ tg = c then (((plainsOf ms).lookup f).map (·.2)).getD false
          else σL.cq k' tg f
        bits := if p.bfs.isEmpty then σL.bits else ((K, c), p.bfs) :: σL.bits } s' := by
  have hx : TExt σL.tags E := define_ext hE
  obtain ⟨hnd0, hne⟩ := define_nodup hE
  obtain ⟨ci, rfl, hci, hfind, hlay⟩ := define_cons hE
  have hcm : ci.decl.members = p.final := by rw [hci]
  simp only at hlay
  have hinv := (lpack_inv ms {} p hp (fun _ h => h)
    ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩).final
  -- the members have complete types, of positive sizes
  have hsz : ∀ m ∈ ci.decl.members, ∃ a, sizeAlign dm σL.tags m.ty = some (szOf dm σL.tags m.ty, a) ∧
      0 < szOf dm σL.tags m.ty := by
    intro m hm'
    rw [hcm] at hm'
    rcases hinv m hm' with ⟨c, hc⟩ | ⟨-, len, hlen, e⟩ | ⟨hc, -⟩
    · have := hms _ hc
      simp only [lmemOk, Bool.and_eq_true] at this
      exact objTy_size hs σL.tags h.pos _ this.1.1
    · rw [e]
      exact objTy_size hs σL.tags h.pos _ (by simp [objTy]; omega)
    · have := hms _ hc
      simp only [lmemOk] at this
      split at this
      · exact objTy_size hs σL.tags h.pos _ this
      · cases this
  have hszE : ∀ m ∈ ci.decl.members, szE dm (ci :: σL.tags) m.ty = szE dm σL.tags m.ty := by
    intro m hm'
    obtain ⟨a, ha, -⟩ := hsz m hm'
    simp [szE, ha, sizeAlign_ext hx _ ha]
  have hpos' : 0 < ci.size := by
    obtain ⟨m0, ms0, hm0⟩ : ∃ m0 ms0, ci.decl.members = m0 :: ms0 := by
      rw [hcm]
      cases hfm : p.final with
      | nil => exact absurd hfm hne
      | cons m ms => exact ⟨_, _, rfl⟩
    obtain ⟨a0, ha0, hp0⟩ := hsz m0 (by rw [hm0]; exact List.mem_cons_self)
    rw [← hcm, hm0] at hlay
    rcases hlay with ⟨-, e, hso, hsize⟩ | ⟨-, sz, al, hu, hsize⟩
    · obtain ⟨h1, -, h3, -⟩ := structOffsets_lay _ _ _ _ _ _ hso
      obtain ⟨o0, ho0⟩ : ∃ o0, ((m0 :: ms0).zip ci.offsets)[0]? = some (m0, o0) := by
        cases hoff : ci.offsets with
        | nil => rw [hoff] at h1; simp at h1
        | cons o0 os => exact ⟨o0, by simp⟩
      have := (h3 0 _ ho0).2
      simp only [szE, ha0, Option.elim_some] at this
      rw [hsize]
      exact Nat.lt_of_lt_of_le (by omega) (le_alignUp e ci.align)
    · have := unionSizeAlign_le hu ha0
      rw [hsize]
      exact Nat.lt_of_lt_of_le (by omega) (le_alignUp sz ci.align)
  have hkind : ci.decl.kind = K := by rw [hci]
  have htag : ci.decl.tag = c := by rw [hci]
  have hbk : ∀ k' tg, (k', tg) ≠ (K, c) →
      ((if p.bfs.isEmpty then σL.bits else ((K, c), p.bfs) :: σL.bits).lookup
        (k', tg)) = σL.bits.lookup (k', tg) := by
    intro k' tg hne'
    split
    · rfl
    · have : ((k', tg) == (K, c)) = false := by simpa using hne'
      simp [List.lookup_cons, this]
  have hbnone : ∀ k', σL.bits.lookup (k', c) = none := by
    intro k'
    cases e : σL.bits.lookup (k', c) with
    | none => rfl
    | some _ =>
      have := h.bitsIn k' c (by simp [e])
      rw [hfc k'] at this
      cases this
  have hndp : ((plainsOf ms).map (·.1)).Nodup := plainsOf_nodup ms hnd
  -- the name of the definition and the identifiers
  have hny : ∀ z, '.' ∉ z.toList → z ≠ y → z ≠ c := by
    intro z hz hzy e
    rcases hyc with ⟨rfl, -⟩ | ⟨-, hdc⟩
    · exact hzy e
    · exact hz (e ▸ hdc)
  obtain ⟨f0, f1, hf0, hf1, hl1y, hl1⟩ := htags
  obtain ⟨f0', hf0', hl0⟩ := h.scope
  rw [hf0] at hf0'
  simp only [List.cons.injEq, and_true] at hf0'
  subst hf0'
  refine ⟨ht, hfl.trans h.flex, fun c' hc => ?_, ?_,
    fun k' tg c' hc b hb m hm' => ?_, fun k' tg hb => ?_, fun k' tg f htg => ?_,
    ⟨f1, hf1, fun z => ?_⟩, fun z hzd hz => ?_, fun tg c' hc => ?_,
    fun c' hc m hm' => ?_, ?_, fun d hd' => ?_, fun z k' c' hz => ?_, by rw [hcnt]; exact h.cnt,
    fun k' tg f hq' => ?_, fun q hq' => ?_, (List.nodup_cons.1 h.nodup).2⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact hpos'
    · exact h.pos c' hc
  · rw [hbf, h.bits]
  · simp only [TypeEnv.find?, List.find?_cons] at hc
    split at hc
    · rename_i hkt
      cases hc
      simp only [Bool.and_eq_true, beq_iff_eq, hci] at hkt
      obtain ⟨rfl, rfl⟩ := hkt
      have hb' : b ∈ p.bfs := by
        simp only at hb
        by_cases hbe : p.bfs.isEmpty = true
        · simp only [hbe, ↓reduceIte, hbnone, Option.getD_none] at hb
          cases hb
        · simp only [hbe, Bool.false_eq_true, ↓reduceIte, List.lookup_cons, beq_self_eq_true,
            Option.getD_some] at hb
          exact hb
      obtain ⟨kb, wb, hbm⟩ := (lpack_inv ms {} p hp (fun _ h => h)
        ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩).2 b hb'
      have hbr : isRunMember b.name = false ∧ b.name.startsWith "." = false := by
        have := hms _ hbm
        simp only [lmemOk, Bool.and_eq_true, Option.all_some, Bool.not_eq_true',
          decide_eq_true_eq] at this
        exact ⟨this.2.1.2, this.2.2⟩
      rw [hcm] at hm'
      rcases hinv m hm' with ⟨c, hc⟩ | ⟨hr, -⟩ | ⟨-, hd⟩
      · intro e
        have := nodup_filterMap_eq LMem.name? ms hnd _ hc _ hbm m.name rfl (by simp [LMem.name?, e])
        cases this
      · intro e
        rw [e, hbr.1] at hr
        cases hr
      · intro e
        rw [e, hbr.2] at hd
        cases hd
    · rename_i hkt
      have hne' : (k', tg) ≠ (K, c) := by
        intro e
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simp [hci] at hkt
      simp only [hbk k' tg hne'] at hb
      exact h.bitsOk k' tg c' hc b hb m hm'
  · simp only at hb
    by_cases e : k' = K ∧ tg = c
    · obtain ⟨rfl, rfl⟩ := e
      simp [TypeEnv.find?, hkind, htag]
    · have hne' : (k', tg) ≠ (K, c) := by
        intro e'; simp only [Prod.mk.injEq] at e'; exact e e'
      rw [hbk k' tg hne'] at hb
      obtain ⟨ci', hci'⟩ := Option.isSome_iff_exists.1 (h.bitsIn k' tg hb)
      rw [hx k' tg ci' hci']; rfl
  · rw [hmq]
    simp only
    by_cases hkt : tg = c
    · subst hkt
      rw [hq k' f]
      by_cases hk : k' = K
      · simp [hk]
      · simp [hk, hcq k' f]
    · have : ¬(k' = K ∧ tg = c) := fun h' => hkt h'.2
      simp only [this, ↓reduceIte]
      refine h.quals k' tg f ?_
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨hkt, htg⟩
  · simp only
    by_cases e : z = y
    · subst e; simp [hl1y]
    · simp only [e, ↓reduceIte]
      rw [hl1 z e]
      exact hl0 z
  · simp only at hz
    have hzy : z ≠ y := fun e => by subst e; simp at hz
    simp only [hzy, ↓reduceIte] at hz
    have hzc : z ≠ c := hny z hzd hzy
    obtain ⟨e1, e2, e3, e4⟩ := h.undef z hzd hz
    refine ⟨fun k' => ?_, fun k' f => ⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [TypeEnv.find?, List.find?_cons, htag]
      simp only [show (c == z) = false by simpa using Ne.symm hzc, Bool.and_false]
      exact e1 k'
    · rw [hmq]; exact (e2 k' f).1
    · simp [hzc, (e2 k' f).2]
    · rw [hct]; exact e3
    · rw [htn]; exact e4
  · simp only [TypeEnv.find?, List.find?_cons] at hc
    split at hc
    · rename_i hm'
      cases hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hm'
      rcases hlay with ⟨-, e, hso, -⟩ | ⟨hu, -⟩
      · rw [← hcm] at hso
        obtain ⟨h1, -, -, h4⟩ := structOffsets_lay _ _ _ _ _ _ hso
        refine ⟨h1, by rw [hcm]; exact hnd0, fun i j a b ha hb hij => ?_⟩
        have hma : a.1 ∈ ci.decl.members := (List.of_mem_zip (List.mem_of_getElem? ha)).1
        have := h4 i j a b ha hb hij
        rw [← hszE a.1 hma] at this
        exact this
      · rw [hm'.1] at hkind
        rw [← hkind] at hu
        cases hu
    · exact (h.lay tg c' hc).ext (fun m hm => h.complete c' (List.mem_of_find?_eq_some hc) m hm) hx
  · rcases List.mem_cons.1 hc with rfl | hc
    · obtain ⟨a, ha, -⟩ := hsz m hm'
      simp [sizeAlign_ext hx _ ha]
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (h.complete c' hc m hm')
      simp [sizeAlign_ext hx _ hr]
  · rw [hco]
    simp only [Array.toList_push, defineAll_append, h.comps, Option.bind_some]
    exact hE
  · rw [hco] at hd'
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd'
    rcases hd' with hd' | rfl
    · exact h.impl d hd'
    · exact himpl
  · simp only at hz
    by_cases e : z = y
    · simp only [e, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      exact .inl (by simp [TypeEnv.find?, hkind, htag])
    · simp only [e, ↓reduceIte] at hz
      rcases h.stagsIn z k' c' hz with h1 | h1
      · obtain ⟨ci', hci'⟩ := Option.isSome_iff_exists.1 h1
        exact .inl (by rw [hx k' c' ci' hci']; rfl)
      · rcases List.mem_cons.1 h1 with e1 | h1
        · simp only [Prod.mk.injEq] at e1
          obtain ⟨rfl, rfl⟩ := e1
          exact .inl (by simp [TypeEnv.find?, hkind, htag])
        · exact .inr h1
  · simp only at hq'
    by_cases hkt : k' = K ∧ tg = c
    · obtain ⟨rfl, rfl⟩ := hkt
      simp [TypeEnv.find?, hkind, htag]
    · simp only [hkt, ↓reduceIte] at hq'
      obtain ⟨ci', hci'⟩ := Option.isSome_iff_exists.1 (h.qdef k' tg f hq')
      rw [hx k' tg ci' hci']; rfl
  · have hqc : q.2 ≠ c := fun e =>
      (List.nodup_cons.1 h.nodup).1 (e ▸ List.mem_map_of_mem (f := (·.2)) hq')
    rcases h.pshape q (List.mem_cons_of_mem _ hq') with ⟨h1, h2⟩ | h1
    · refine .inl ⟨h1, ?_⟩
      have hqy : q.2 ≠ y := by
        rcases hyc with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact hqc
        · exact fun e => h1 (e ▸ (by decide : '.' ∈ anonTag.toList))
      simp only [hqy, ↓reduceIte]
      exact h2
    · exact .inr h1



mutual
/-- A definition only adds types, and counts on. -/
theorem ldefine_ext {dm : DataModel} : ∀ {σ σ1 : PEnv} {u : Bool}
    {tag : Option String} {members : List Ast.StructDecl},
    ldefine dm σ u tag members = some σ1 → TExt σ.tags σ1.tags ∧ σ.ntag ≤ σ1.ntag
  | σ, σ1, u, some x, members, h => by
    unfold ldefine at h
    split at h
    · split at h
      · rename_i σ' ms hf
        obtain ⟨_, _, _, p, E, _, hE, rfl⟩ := defCore_some h
        have := lfields_ext (σ := σ.openTag x _ x) (σ2 := σ') hf
        exact ⟨this.1.trans (define_ext hE), this.2⟩
      · cases h
    · cases h
  | σ, σ1, u, none, members, h => by
    unfold ldefine at h
    split at h
    · rename_i σ' ms hf
      obtain ⟨_, _, _, p, E, _, hE, rfl⟩ := defCore_some h
      have := lfields_ext (σ := ({ σ with ntag := σ.ntag + 1 } : PEnv).openTag _ _ _) (σ2 := σ') hf
      exact ⟨this.1.trans (define_ext hE), by
        have := this.2; simp only [PEnv.openTag] at this ⊢; omega⟩
    · cases h

theorem lfields_ext {dm : DataModel} : ∀ {σ σ2 : PEnv}
    {members : List Ast.StructDecl} {ms : List LMem},
    lfields dm σ members = some (σ2, ms) → TExt σ.tags σ2.tags ∧ σ.ntag ≤ σ2.ntag
  | σ, σ2, [], ms, h => by
    simp only [lfields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨TExt.refl _, Nat.le_refl _⟩
  | σ, σ2, d :: rest, ms, h => by
    obtain ⟨σ1, m, ms', hs, hr, -⟩ := lfields_cons h
    obtain ⟨d', -, -, hd⟩ := lfstep_some hs
    have h2 := lfields_ext hr
    rcases hd with ⟨rfl, -⟩ | ⟨u, x, members, ds, rfl, h1, -⟩
    · exact h2
    · have h1' := ldefine_ext h1
      exact ⟨h1'.1.trans h2.1, Nat.le_trans h1'.2 h2.2⟩
end

theorem lfields_split {dm : DataModel} {σ0 σk σL : PEnv}
    {pre rest : List Ast.StructDecl} {x : Ast.StructDecl} {pms ms : List LMem}
    (h : lfields dm σ0 (pre ++ x :: rest) = some (σL, ms))
    (hp : lfields dm σ0 pre = some (σk, pms)) :
    ∃ σk1 m rms, lfstep dm σk x = some (σk1, m) ∧ lfields dm σk1 rest = some (σL, rms) ∧
      ms = pms ++ m :: rms := by
  rw [lfields_append, hp, Option.bind_some, lfields_cons_eq] at h
  obtain ⟨⟨σ2, ms2⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨⟨σk1, m⟩, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨⟨σ3, rms⟩, h5, h6⟩ := Option.map_eq_some_iff.1 h4
  simp only [Prod.mk.injEq] at h6
  obtain ⟨rfl, rfl⟩ := h6
  exact ⟨σk1, m, rms, h3, h5, rfl⟩

theorem lfields_snoc {dm : DataModel} {σ0 σk σk1 : PEnv}
    {pre : List Ast.StructDecl} {x : Ast.StructDecl} {pms : List LMem} {m : LMem}
    (hp : lfields dm σ0 pre = some (σk, pms)) (hx : lfstep dm σk x = some (σk1, m)) :
    lfields dm σ0 (pre ++ [x]) = some (σk1, pms ++ [m]) := by
  rw [lfields_append, hp, Option.bind_some, lfields_cons_eq, hx]
  simp [lfields]

theorem lfield_lbase {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {d : Ast.StructDecl} {m : LMem}
    (h : lfield st td d = some m) :
    ∃ specs ds t0 c0, d = .field specs ds ∧ lbase st td specs = some (t0, c0) := by
  cases m with
  | plain x t c =>
    obtain ⟨specs, ptrs, dd, t0, c0, rfl, hb, -⟩ := lfield_plain h
    exact ⟨_, _, _, _, rfl, hb⟩
  | bits x k w =>
    obtain ⟨specs, dd, we, wi, rfl, hb, -⟩ := lfield_bits h
    exact ⟨_, _, _, _, rfl, hb⟩
  | anon t =>
    obtain ⟨u, k, c, rfl, hb, -⟩ := lfield_anon h
    exact ⟨_, _, _, _, rfl, hb⟩

theorem ldefine_tag {dm : DataModel} {σ σ1 : PEnv} {u : Bool} {x : String}
    {members : List Ast.StructDecl} (h : ldefine dm σ u (some x) members = some σ1) :
    σ.stags x = none ∧ '.' ∉ x.toList ∧
      ∃ σ' ms, lfields dm (σ.openTag x (if u then .union else .struct) x) members = some (σ', ms) ∧
        σ'.defCore dm (if u then .union else .struct) x x ms = some σ1 := by
  unfold ldefine at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not] at hc
    obtain ⟨h1, h2⟩ := hc
    split at h
    · rename_i σ' ms hf
      exact ⟨h1, by simpa using h2, σ', ms, hf, h⟩
    · cases h
  · cases h

theorem ldefine_anon {dm : DataModel} {σ σ1 : PEnv} {u : Bool}
    {members : List Ast.StructDecl} (h : ldefine dm σ u none members = some σ1) :
    ∃ σ' ms, lfields dm (({ σ with ntag := σ.ntag + 1 } : PEnv).openTag anonTag
        (if u then .union else .struct) (blockTag anonTag σ.ntag)) members = some (σ', ms) ∧
      σ'.defCore dm (if u then .union else .struct) anonTag (blockTag anonTag σ.ntag) ms = some σ1 := by
  unfold ldefine at h
  split at h
  · rename_i σ' ms hf
    exact ⟨σ', ms, hf, h⟩
  · cases h

theorem plainsOf_lookup_none {pms : List LMem} {y : String}
    (h : ((pms.filterMap LMem.name?).reverse.contains y) = false) : (plainsOf pms).lookup y = none := by
  simp only [List.contains_eq_mem, List.mem_reverse, decide_eq_false_iff_not] at h
  induction pms with
  | nil => rfl
  | cons a pms ih =>
    cases a with
    | plain x t c =>
      have hxy : x ≠ y := fun e => h (by simp [LMem.name?, e])
      have : (y == x) = false := by simpa using Ne.symm hxy
      simp only [plainsOf, List.filterMap_cons, List.lookup_cons, this] at ih ⊢
      exact ih (fun h' => h (by simp only [List.filterMap_cons, LMem.name?]; exact List.mem_cons_of_mem _ h'))
    | bits x k w =>
      simp only [plainsOf, List.filterMap_cons] at ih ⊢
      refine ih (fun h' => h ?_)
      simp only [List.filterMap_cons, LMem.name?]
      cases x <;> simp [h']
    | anon t =>
      simp only [plainsOf, List.filterMap_cons] at ih ⊢
      exact ih (fun h' => h (by simpa [LMem.name?] using h'))

/-- The `const` members the elaborator has recorded for the type of core
tag `c` it is defining are those of the members so far. -/
def OwnQ (mq : List ((CompositeKind × String × String) × Bool × Bool)) (K : CompositeKind) (c : String)
    (pms : List LMem) : Prop :=
  ∀ k' f, (mq.lookup (k', c, f)).getD (false, false) =
    (if k' = K then (((plainsOf pms).lookup f).map (·.2)).getD false else false, false)

theorem OwnQ.plain {mq : List ((CompositeKind × String × String) × Bool × Bool)} {K : CompositeKind}
    {c : String} {pms : List LMem} (h : OwnQ mq K c pms) {y : String} {ty : CType} (cq : Bool)
    (hy : (plainsOf pms).lookup y = none) :
    OwnQ (if cq then ((K, c, y), true, false) :: mq else mq) K c (pms ++ [.plain y ty cq]) := by
  intro k' f
  rw [plainsOf_snoc_plain, lookup_append']
  by_cases e : k' = K ∧ f = y
  · obtain ⟨rfl, rfl⟩ := e
    cases cq
    · simp only [Bool.false_eq_true, ↓reduceIte, h k' f, hy]; simp
    · simp [hy]
  · have h2 : (k' = K → ([(y, ty, cq)] : List (String × CType × Bool)).lookup f = none) := by
      intro hk
      have : (f == y) = false := by simpa using fun e' => e ⟨hk, e'⟩
      simp [List.lookup_cons, this]
    have h3 : ((k', c, f) == (K, c, y)) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, true_and]
      exact e
    cases cq
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h k' f]
      by_cases hk : k' = K
      · rw [h2 hk, Option.or_none]
      · simp [hk]
    · have hl : List.lookup (k', c, f) (((K, c, y), true, false) :: mq) = mq.lookup (k', c, f) := by
        simp only [List.lookup_cons, h3]
      simp only [↓reduceIte]
      rw [hl, h k' f]
      by_cases hk : k' = K
      · rw [h2 hk, Option.or_none]
      · simp [hk]

theorem OwnQ.bits {mq : List ((CompositeKind × String × String) × Bool × Bool)} {K : CompositeKind}
    {c : String} {pms : List LMem} (h : OwnQ mq K c pms) (y : Option String) (k : IntKind) (w : Nat) :
    OwnQ mq K c (pms ++ [.bits y k w]) := by
  intro k' f
  rw [plainsOf_snoc_bits]
  exact h k' f

theorem OwnQ.anon {mq : List ((CompositeKind × String × String) × Bool × Bool)} {K : CompositeKind}
    {c : String} {pms : List LMem} (h : OwnQ mq K c pms) (t : CType) :
    OwnQ mq K c (pms ++ [.anon t]) := by
  intro k' f
  rw [show plainsOf (pms ++ [.anon t]) = plainsOf pms by simp [plainsOf]]
  exact h k' f

theorem elabSpecs_zero {specs : List Ast.Spec} {s : Elab.St} {r : SpecInfo × Elab.St} :
    elabSpecs 0 specs s ≠ .ok r := by
  rw [elabSpecs]; exact err_ok

theorem elabStruct_zero {u : Bool} {tag : Option String} {members : List Ast.StructDecl}
    {s : Elab.St} {r : CType × Elab.St} : elabStruct 0 u tag members s ≠ .ok r := by
  rw [elabStruct]; exact err_ok

/-- What the elaborator gives for a definition of the fragment at file
scope (`ldefine`) inside the member lists of the definitions `P`: the type
the name of the definition now names, `FileTagsP` after it, nothing
changed of the state but the tags and the types, and the pending types,
their names and their `const` members as they were. -/
def NestOk (dm : DataModel) (P : List (CompositeKind × String)) (σ σ1 : PEnv)
    (s s' : Elab.St) (u : Bool) (tag : Option String) (t : CType) : Prop :=
  ∃ c, t = .composite (if u then .union else .struct) c ∧
    σ1.stags (tagOf tag) = some ((if u then .union else .struct), c) ∧
    FileTagsP dm P σ1 s' ∧ TagFrame s s' ∧ TExt σ.tags σ1.tags ∧ σ.ntag ≤ σ1.ntag ∧
    ∀ q ∈ P, (∀ k, σ1.tags.find? k q.2 = σ.tags.find? k q.2) ∧
      (∀ k f, σ1.cq k q.2 f = σ.cq k q.2 f) ∧
      (∀ k f, s'.memberQuals.lookup (k, q.2, f) = s.memberQuals.lookup (k, q.2, f))


theorem stget_bind {α : Type} {f : Elab.St → E α} {s : Elab.St} :
    StateT.bind (get : E Elab.St) f s = f s s := rfl

theorem tuple_names {α β γ : Type} {a a' : α} {L : β} {r r' : γ} (h1 : a = a') (h2 : r = r') :
    (a, L, r) = (a', L, r') := by rw [h1, h2]

set_option maxHeartbeats 8000000 in
/-- **A definition of a structure or union type at file scope**
(§6.7.2.1, §6.7.2.3p6), whose members may define types themselves
(§6.2.1p4), inside the member lists of the definitions `P`: the
elaborator gives the types the surface semantics has (`ldefine`), of
the same core tags and layouts, as `NestOk` says. -/
theorem ldefine_elab {dm : DataModel} (hs : PSane dm) (n : Nat) :
    ∀ {P : List (CompositeKind × String)} {σ σ1 : PEnv} {s s' : Elab.St} {u : Bool}
      {tag : Option String} {members : List Ast.StructDecl} {t : CType},
    FileTagsP dm P σ s → s.dm = dm → s.ids.length ≤ 1 → TdOk σ.tds s.ids →
    ldefine dm σ u tag members = some σ1 →
    elabStruct (n + 1) u tag members s = .ok (t, s') → NestOk dm P σ σ1 s s' u tag t := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro P σ σ1 s s' u tag members t h hdm hfile htd0 hd he
  have key : ∀ (y c : String) (σ0 : PEnv) (S0 : Elab.St) (σL : PEnv) (ms : List LMem),
      structCore (if u then .union else .struct) tag s = .ok (c, S0) →
      FileTagsP dm (((if u then CompositeKind.union else .struct), c) :: P) σ0 S0 → TagFrame s S0 →
      σ.ntag ≤ σ0.ntag → S0.memberQuals = s.memberQuals →
      σ0.tags = σ.tags → σ0.cq = σ.cq →
      (∀ k' f, S0.memberQuals.lookup (k', c, f) = none) → (∀ k' f, σ0.cq k' c f = false) →
      (∀ k', σ0.tags.find? k' c = none) →
      ((y = c ∧ '.' ∉ y.toList ∧ tag = some y) ∨
        (y = anonTag ∧ '.' ∈ c.toList ∧ tag = none)) →
      lfields dm σ0 members = some (σL, ms) →
      σL.defCore dm (if u then .union else .struct) y c ms = some σ1 → σ0.ids = σ.ids →
      NestOk dm P σ σ1 s s' u tag t := by
    intro y c σ0 S0 σL ms hc h0 hf0 hn0 hq0 ht0 hcq0 hqc hcqc hfc hyc hl hdc hi0
    have hpc : ∀ q ∈ P, q.2 ≠ c := fun q hq e =>
      (List.nodup_cons.1 h0.nodup).1 (e ▸ List.mem_map_of_mem (f := (·.2)) hq)
    obtain ⟨himpl, hms, hnd, p, E, hp, hE, rfl⟩ := defCore_some hdc
    have hku : ((if u then CompositeKind.union else .struct) == .union) = u := by cases u <;> rfl
    rw [hku] at hp
    rw [elabStruct] at he
    simp only [bind] at he
    obtain ⟨c', S0', h1, he⟩ := stbind_ok he
    rw [hc] at h1
    simp only [Except.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨r, sL, hL, he⟩ := stbind_ok he
    have := forIn_pre members (fun pre (b : List Member × List String × Nat × Nat × Option Nat × Nat ×
        List BitField × List Member × Nat × Option (String × CType × Bool × Bool) × Nat) sx =>
        ∃ σk pms q L, lfields dm σ0 pre = some (σk, pms) ∧
          lpack dm σL.tags u {} pms = some q ∧
          b = (q.ms, L, q.cur, q.bitpos, q.start, q.runs, q.bfs, [], q.align, none, 1) ∧
          FileTagsP dm (((if u then CompositeKind.union else .struct), c) :: P) σk sx ∧ TagFrame s sx ∧
          TExt σ0.tags σk.tags ∧ σ0.ntag ≤ σk.ntag ∧
          (∀ q ∈ ((if u then CompositeKind.union else .struct), c) :: P, ∀ k,
            σk.tags.find? k q.2 = σ0.tags.find? k q.2) ∧
          (∀ q ∈ ((if u then CompositeKind.union else .struct), c) :: P, ∀ k f,
            σk.cq k q.2 f = σ0.cq k q.2 f) ∧
          (∀ q ∈ P, ∀ k f, sx.memberQuals.lookup (k, q.2, f) = S0.memberQuals.lookup (k, q.2, f)) ∧
          OwnQ sx.memberQuals (if u then .union else .struct) c pms)
        _ ?step members [] _ _ _ _ rfl ?init hL
    case init =>
      refine ⟨σ0, [], {}, [], by simp [lfields], rfl, rfl, h0, hf0, TExt.refl _, Nat.le_refl _, fun _ _ _ => rfl,
        fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun k' f => ?_⟩
      rw [hqc k' f]
      split <;> simp [plainsOf]
    case step =>
      intro pre x rest b sx r s'' hpre hI hf
      obtain ⟨σk, pms, q, L, hpf, hq, rfl, hF, hT, hX, hN, F1, F2, F4, OQ⟩ := hI
      obtain ⟨σk1, m, rms, hstep, hrest, hms⟩ := lfields_split (by rw [hpre]; exact hl) hpf
      obtain ⟨d', hd', hmok, hcase⟩ := lfstep_some hstep
      have hik : σk.ids = σ.ids := (lfields_ids hpf).1.trans hi0
      have hik1 : σk1.ids = σ.ids := by
        rcases id hcase with ⟨rfl, -⟩ | ⟨_, _, _, _, -, hdef, -⟩
        · exact hik
        · exact (ldefine_ids hdef).1.trans hik
      have htdk : TdOk σk1.tds sx.ids := by
        rw [PEnv.tds_of_ids hik1, hT.ids]; exact htd0
      have hXL : TExt σk1.tags σL.tags := (lfields_ext hrest).1
      obtain ⟨q', hq1, hq'⟩ := lpack_snoc hq (by rw [← hms]; exact hp)
      obtain ⟨specs', ds', t0, c0, rfl, hb⟩ := lfield_lbase hd'
      dsimp only at hf
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hf
      have hxd : ∃ ss, x = .field ss ds' := by
        rcases hcase with ⟨-, e⟩ | ⟨u', x', mem', ds0, rfl, -, e⟩
        · exact ⟨specs', e.symm⟩
        · simp only [Ast.StructDecl.field.injEq] at e
          obtain ⟨-, rfl⟩ := e
          exact ⟨_, rfl⟩
      obtain ⟨ss, rfl⟩ := hxd
      obtain ⟨info, s5, h5, hf⟩ := stbind_ok hf
      have U : info = { ty := { ty := t0, const := c0 } } ∧
          FileTagsP dm (((if u then CompositeKind.union else .struct), c) :: P) σk1 s5 ∧
          TagFrame sx s5 ∧ TExt σk.tags σk1.tags ∧ σk.ntag ≤ σk1.ntag ∧
          (∀ q ∈ ((if u then CompositeKind.union else .struct), c) :: P, ∀ k,
            σk1.tags.find? k q.2 = σk.tags.find? k q.2) ∧
          (∀ q ∈ ((if u then CompositeKind.union else .struct), c) :: P, ∀ k f,
            σk1.cq k q.2 f = σk.cq k q.2 f) ∧
          (∀ q ∈ ((if u then CompositeKind.union else .struct), c) :: P, ∀ k f,
            s5.memberQuals.lookup (k, q.2, f) = sx.memberQuals.lookup (k, q.2, f)) := by
        rcases hcase with ⟨rfl, e⟩ | ⟨u', x', mem', ds0, e, hdef, e'⟩
        · simp only [Ast.StructDecl.field.injEq] at e
          obtain ⟨rfl, -⟩ := e
          obtain ⟨rfl, rfl⟩ := elabSpecs_lbase hb hF.tagsOk htdk h5
          exact ⟨rfl, hF, TagFrame.refl _, TExt.refl _, Nat.le_refl _, fun _ _ _ => rfl,
            fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
        · simp only [Ast.StructDecl.field.injEq] at e e'
          obtain ⟨rfl, -⟩ := e
          obtain ⟨rfl, -⟩ := e'
          rcases n with _ | n1
          · exact absurd h5 elabSpecs_zero
          obtain ⟨t5, s2, h2⟩ := elabSpecs_su_ok h5
          rcases n1 with _ | m1
          · exact absurd h2 elabStruct_zero
          obtain ⟨c', rfl, hsx, hF', hfr, hX', hN', hP'⟩ :=
            ih m1 (by omega) hF (by rw [hT.dm, hdm]) (by rw [hT.ids]; exact hfile)
              (by rw [PEnv.tds_of_ids hik, hT.ids]; exact htd0) hdef h2
          obtain ⟨rfl, rfl⟩ := elabSpecs_def h2 h5
          have : lbase σk1.stags σk1.tds [.suRef u' (tagOf x')] =
              some (.composite (if u' then .union else .struct) c', false) := by
            simp [lbase, primSpecs, suSpecs, constSpecs, hsx]
          rw [this] at hb
          cases hb
          exact ⟨rfl, hF', hfr, hX', hN', fun q hq k => (hP' q hq).1 k,
            fun q hq k f => (hP' q hq).2.1 k f, fun q hq k f => (hP' q hq).2.2 k f⟩
      obtain ⟨rfl, hF5, hT5, hX5, hN5, G1, G2, G4⟩ := U
      have hO5 : OwnQ s5.memberQuals (if u then .union else .struct) c pms := fun k f => by
        rw [G4 _ List.mem_cons_self k f]; exact OQ k f
      have fin : ∀ (s6 : Elab.St) (m' : LMem), FileTagsP dm (((if u then CompositeKind.union else .struct), c) :: P) σk1 s6 ∧
          TagFrame s5 s6 ∧
          (∀ q ∈ P, ∀ k f, s6.memberQuals.lookup (k, q.2, f) = s5.memberQuals.lookup (k, q.2, f)) ∧
          OwnQ s6.memberQuals (if u then .union else .struct) c (pms ++ [m']) →
          FileTagsP dm (((if u then CompositeKind.union else .struct), c) :: P) σk1 s6 ∧
          TagFrame s s6 ∧ TExt σ0.tags σk1.tags ∧ σ0.ntag ≤ σk1.ntag ∧
          (∀ q ∈ ((if u then CompositeKind.union else .struct), c) :: P, ∀ k,
            σk1.tags.find? k q.2 = σ0.tags.find? k q.2) ∧
          (∀ q ∈ ((if u then CompositeKind.union else .struct), c) :: P, ∀ k f,
            σk1.cq k q.2 f = σ0.cq k q.2 f) ∧
          (∀ q ∈ P, ∀ k f, s6.memberQuals.lookup (k, q.2, f) = S0.memberQuals.lookup (k, q.2, f)) ∧
          OwnQ s6.memberQuals (if u then .union else .struct) c (pms ++ [m']) :=
        fun s6 m' ⟨hF6, hT6, hP6, hO6⟩ =>
          ⟨hF6, (hT.trans hT5).trans hT6, hX.trans hX5, Nat.le_trans hN hN5,
            fun q hq k => (G1 q hq k).trans (F1 q hq k), fun q hq k f => (G2 q hq k f).trans (F2 q hq k f),
            fun q hq k f => (hP6 q hq k f).trans ((G4 q (List.mem_cons_of_mem _ hq) k f).trans (F4 q hq k f)),
            hO6⟩
      have hd5 : s5.dm = dm := by rw [hT5.dm, hT.dm, hdm]
      have ht5 : s5.tenv = σk1.tags := hF5.tenv
      have hfl5 : s5.flex = [] := hF5.flex
      cases m with
      | plain y' ty cq =>
        obtain ⟨specs, ptrs, dd, t0', c0', e, hb', hqc, hdd, hc⟩ := lfield_plain hd'
        simp only [Ast.StructDecl.field.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        rw [hb] at hb'
        cases hb'
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hf
        obtain ⟨r2, s6, h6, hf⟩ := stbind_ok hf
        simp only [List.forIn_cons, List.forIn_nil] at h6
        obtain ⟨r3, s7, h7, h6⟩ := stbind_ok h6
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h7
        obtain ⟨di, s8, h8, h7⟩ := stbind_ok h7
        obtain ⟨hs8, rfl⟩ := elabDeclarator_ldirect (sizeOk_lit _) hqc
          (by rw [ptrQ_fold _ _ _ hqc]; exact hdd) h8
        rw [hs8] at h7
        rw [ptrQ_fold _ _ _ hqc] at h7
        simp only at h7
        have hny := names_rev_contains (by rw [← hms]; exact hnd) (y := y') rfl
        cases hLy : L.contains y'
        case true =>
          simp only [hLy, ↓reduceIte] at h7
          exact absurd h7 err_bind_ok
        simp only [hLy, Bool.false_eq_true, ↓reduceIte] at h7
        have hot : objTy σk1.tags ty = true := by
          simp only [lmemOk, Bool.and_eq_true] at hmok; exact hmok.1.1
        obtain ⟨al, hsa, hsz⟩ := objTy_size hs _ hF5.pos ty hot
        have hsaL := sizeAlign_ext hXL _ hsa
        split at h7
        · simp [objTy] at hot
        obtain ⟨b4, s9, h9, h7⟩ := stbind_ok h7
        rw [isComplete_eq] at h9
        simp only [Except.ok.injEq, Prod.mk.injEq] at h9
        obtain ⟨rfl, rfl⟩ := h9
        simp only [hd5, ht5, hsa, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h7
        have hal : ∀ sx : Elab.St, sx.dm = dm → sx.tenv = σk1.tags → alignOf ty sx = .ok (al, sx) :=
          fun sx h1 h2 => alignOf_eq (by rw [h1, h2]; exact hsa)
        have hso : ∀ sx : Elab.St, sx.dm = dm → sx.tenv = σk1.tags →
            Elab.sizeOf ty sx = .ok (szOf dm σk1.tags ty, sx) :=
          fun sx h1 h2 => sizeOf_eq (by rw [h1, h2]; exact hsa)
        have hfx : ∀ sx : Elab.St, sx.flex = [] → hasFlex sx fuel ty = false := fun sx h => hasFlex_nil h _ _
        simp only [lpack, hsaL] at hq1
        cases hq1
        rw [hc] at h7
        have hlk := plainsOf_lookup_none hny
        have finT : ∀ s6 : Elab.St, s6 = { s5 with memberQuals :=
            (((if u then CompositeKind.union else .struct), c, y'), true, false) :: s5.memberQuals } →
            FileTagsP dm (((if u then CompositeKind.union else .struct), c) :: P) σk1 s6 ∧
            TagFrame s5 s6 ∧
            (∀ q ∈ P, ∀ k f, s6.memberQuals.lookup (k, q.2, f) = s5.memberQuals.lookup (k, q.2, f)) ∧
            OwnQ s6.memberQuals (if u then .union else .struct) c (pms ++ [.plain y' ty true]) := by
          rintro s6 rfl
          refine ⟨hF5.mq (l := [(((if u then CompositeKind.union else .struct), c, y'), true, false)])
            (by simp), rfl, fun q hq k f => ?_, hO5.plain true hlk⟩
          have : ((k, q.2, f) == ((if u then CompositeKind.union else .struct), c, y')) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, not_and]
            exact fun _ e _ => hpc q hq e
          simp only [List.lookup_cons, this]
        have finF : ∀ s6 : Elab.St, s6 = s5 →
            FileTagsP dm (((if u then CompositeKind.union else .struct), c) :: P) σk1 s6 ∧
            TagFrame s5 s6 ∧
            (∀ q ∈ P, ∀ k f, s6.memberQuals.lookup (k, q.2, f) = s5.memberQuals.lookup (k, q.2, f)) ∧
            OwnQ s6.memberQuals (if u then .union else .struct) c (pms ++ [.plain y' ty false]) := by
          rintro s6 rfl
          exact ⟨hF5, rfl, fun _ _ _ _ => rfl, hO5.plain false hlk⟩
        cases cq
        · cases u <;>
          simp only [StateT.bind, get, getThe, MonadStateOf.get, StateT.get, bind, Except.bind, pure,
            StateT.pure, Except.pure, 
            checkAlignas_zero, hal, hso, hfx, hfl5, hd5, ht5, Bool.and_false, Bool.or_false,
            Nat.max_zero, Nat.lt_irrefl, Nat.not_lt_zero, gt_iff_lt, ↓reduceIte, Bool.false_eq_true,
            Bool.not_false] at h7 <;>
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h7
            obtain ⟨rfl, rfl⟩ := h7
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h6 hf
            obtain ⟨rfl, rfl⟩ := h6
            obtain ⟨rfl, rfl⟩ := hf
            refine ⟨_, rfl, σk1, _, _, _, lfields_snoc hpf hstep, hq', tuple_names ?_ ?_,
              fin _ _ (finF _ ?_)⟩
            all_goals first
              | rfl
              | (rcases hst : q.start with _ | st <;> simp only [LPack.close, hst] <;>
                  (try (by_cases hl : (q.bitpos + 7) / 8 - st = 0 <;> simp [hl])) <;> simp; done)
              | simp [hfl5, hd5, ht5]
        · cases u <;>
          simp only [StateT.bind, get, getThe, MonadStateOf.get, StateT.get, bind, Except.bind, pure,
            StateT.pure, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
            checkAlignas_zero, hal, hso, hfx, hfl5, hd5, ht5, Bool.and_false, Bool.or_false,
            Nat.max_zero, Nat.lt_irrefl, Nat.not_lt_zero, gt_iff_lt, ↓reduceIte, Bool.false_eq_true,
            Bool.not_false] at h7 <;>
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h7
            obtain ⟨rfl, rfl⟩ := h7
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h6 hf
            obtain ⟨rfl, rfl⟩ := h6
            obtain ⟨rfl, rfl⟩ := hf
            refine ⟨_, rfl, σk1, _, _, _, lfields_snoc hpf hstep, hq', tuple_names ?_ ?_,
              fin _ _ (finT _ ?_)⟩
            all_goals first
              | rfl
              | (rcases hst : q.start with _ | st <;> simp only [LPack.close, hst] <;>
                  (try (by_cases hl : (q.bitpos + 7) / 8 - st = 0 <;> simp [hl])) <;> simp; done)
              | simp [hfl5, hd5, ht5]
      | bits y' k w =>
        obtain ⟨specs, dd, we, wi, e, hb', hw, h0, rfl, hdd⟩ := lfield_bits hd'
        simp only [Ast.StructDecl.field.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        rw [hb] at hb'
        simp only [Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        cases u
        case true => simp [lpack] at hq1
        simp only [lmemOk, Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true] at hmok
        obtain ⟨⟨hk, hwle⟩, hy⟩ := hmok
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hf
        obtain ⟨r2, s6, h6, hf⟩ := stbind_ok hf
        simp only [List.forIn_cons, List.forIn_nil] at h6
        obtain ⟨r3, s7, h7, h6⟩ := stbind_ok h6
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false] at h7
        obtain ⟨di, s8, h8, h7⟩ := stbind_ok h7
        have hdi : s8 = s5 ∧ di = { name := y', ty := { ty := .int k, const := false } } := by
          rcases hdd with ⟨y'', rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have := elabDeclarator_ldirect (sz := litSize) (sizeOk_lit _) (ptrs := []) rfl rfl h8
            simpa using this
          · have := elabDeclarator_none (ptrs := []) rfl h8
            simpa using this
        obtain ⟨hs8, rfl⟩ := hdi
        rw [hs8] at h7
        simp only at h7
        obtain ⟨⟨kw, wv⟩, s9, h9, h7⟩ := stbind_ok h7
        obtain ⟨hs9, hwv⟩ := elabICE_litSize hw h9
        rw [hs9] at h7
        simp only at hwv
        subst hwv
        simp only [StateT.bind, get, getThe, MonadStateOf.get, StateT.get, bind, Except.bind, pure,
          Except.pure, hd5] at h7
        have hbits : ((if (k == IntKind.bool) = true then 1 else dm.width k : Nat)) =
            (if k = .bool then 1 else dm.width k) := by
          by_cases e : k = .bool <;> simp [e]
        have hc1 : (decide (wv < 0) ||
            decide (wv > (((if (k == IntKind.bool) = true then 1 else dm.width k : Nat)) : Int))) = false := by
          rw [hbits]
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.not_lt, gt_iff_lt]
          exact ⟨h0, by omega⟩
        have hc2 : (wv.toNat == 0 && y'.isSome) = false := by
          rcases y' with _ | x
          · simp
          · have := (hy x rfl).1; simp; omega
        simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte, Bool.or_false] at h7
        simp only [lpack, Bool.false_eq_true, ↓reduceIte] at hq1
        have finB : FileTagsP dm ((CompositeKind.struct, c) :: P) σk1 s5 ∧ TagFrame s5 s5 ∧
            (∀ q ∈ P, ∀ k f, s5.memberQuals.lookup (k, q.2, f) = s5.memberQuals.lookup (k, q.2, f)) ∧
            OwnQ s5.memberQuals .struct c (pms ++ [.bits y' k wv.toNat]) :=
          ⟨hF5, rfl, fun _ _ _ _ => rfl, hO5.bits _ _ _⟩
        by_cases hcr : (if q.start.isNone then 8 * q.cur else q.bitpos) / (8 * dm.sizeOf k) =
            ((if q.start.isNone then 8 * q.cur else q.bitpos) + wv.toNat - 1) / (8 * dm.sizeOf k) <;>
        by_cases hw0 : wv.toNat = 0 <;>
        rcases hst : q.start with _ | st <;>
        rcases y' with _ | x <;>
        (first | (cases hLx : L.contains x) | have hLx : True := trivial) <;>
        simp only [hst, Option.isNone_none, Option.isNone_some, ↓reduceIte, Bool.false_eq_true] at hcr <;>
        simp only [hst, hw0, hcr, Option.isNone_none, Option.isNone_some, Option.getD_none, Option.getD_some,
          beq_self_eq_true, beq_iff_eq, ↓reduceIte, Bool.false_eq_true, bne_self_eq_false, bne_iff_ne, ne_eq,
          not_false_eq_true, not_true_eq_false, hLx] at h7 hq1 <;>
        first
        | (have := (hy _ rfl).1; omega)
        | (exact absurd h7 err_bind_ok)
        | (simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
              Option.some.injEq] at h7 hq1
           obtain ⟨rfl, hs7⟩ := h7
           subst hq1
           simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h6 hf
           obtain ⟨rfl, hs6⟩ := h6
           obtain ⟨rfl, hs''⟩ := hf
           rw [← hs'', ← hs6, ← hs7]
           refine ⟨_, rfl, σk1, _, _, _, lfields_snoc hpf hstep, hq', tuple_names ?_ ?_, fin _ _ finB⟩
           all_goals first | rfl | simp)
      | anon ta =>
        obtain ⟨ua, ka, ca, e, hba, rfl⟩ := lfield_anon hd'
        simp only [Ast.StructDecl.field.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        rw [hb] at hba
        simp only [Option.some.injEq, Prod.mk.injEq] at hba
        obtain ⟨rfl, rfl⟩ := hba
        simp only [List.isEmpty_nil, ↓reduceIte] at hf
        have hss : ∃ u' mem', ss = [.su u' none mem'] := by
          rcases hcase with ⟨-, e⟩ | ⟨u', x', mem', ds0, e, -, -⟩
          · simp only [Ast.StructDecl.field.injEq] at e
            obtain ⟨rfl, -⟩ := e
            simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.not_false, ↓reduceIte] at hf
            exact absurd hf err_bind_ok
          · simp only [Ast.StructDecl.field.injEq] at e
            obtain ⟨rfl, -⟩ := e
            rcases x' with _ | x'
            · exact ⟨u', mem', rfl⟩
            · simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.not_false, ↓reduceIte] at hf
              exact absurd hf err_bind_ok
        obtain ⟨u', mem', rfl⟩ := hss
        simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte] at hf
        rw [stget_bind] at hf
        simp only [hasFlex_nil hfl5, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hf
        rw [stget_bind] at hf
        obtain ⟨L', s7, h7, hf⟩ := stbind_ok hf
        have hs7 : s7 = s5 := by
          refine forIn_pre _ (fun _ _ sx => sx = s5) _ ?_ _ [] _ _ _ _ rfl rfl h7
          intro _ _ _ _ _ r' s'' _ hI hb'
          subst hI
          split at hb'
          · exact absurd hb' err_bind_ok
          · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hb'
            obtain ⟨rfl, rfl⟩ := hb'
            exact ⟨_, rfl, rfl⟩
        subst hs7
        have hot : objTy σk1.tags (.composite ka ca) = true := by
          simpa [lmemOk] using hmok
        obtain ⟨al, hsa, hsz⟩ := objTy_size hs _ hF5.pos _ hot
        have hsaL := sizeAlign_ext hXL _ hsa
        have hal : ∀ sx : Elab.St, sx.dm = dm → sx.tenv = σk1.tags →
            alignOf (.composite ka ca) sx = .ok (al, sx) :=
          fun sx h1 h2 => alignOf_eq (by rw [h1, h2]; exact hsa)
        have hso : ∀ sx : Elab.St, sx.dm = dm → sx.tenv = σk1.tags →
            Elab.sizeOf (.composite ka ca) sx = .ok (szOf dm σk1.tags (.composite ka ca), sx) :=
          fun sx h1 h2 => sizeOf_eq (by rw [h1, h2]; exact hsa)
        simp only [lpack, hsaL] at hq1
        cases hq1
        have finA : FileTagsP dm (((if u then CompositeKind.union else .struct), c) :: P) σk1 s7 ∧
            TagFrame s7 s7 ∧
            (∀ q ∈ P, ∀ k f, s7.memberQuals.lookup (k, q.2, f) = s7.memberQuals.lookup (k, q.2, f)) ∧
            OwnQ s7.memberQuals (if u then .union else .struct) c (pms ++ [.anon (.composite ka ca)]) :=
          ⟨hF5, rfl, fun _ _ _ _ => rfl, hO5.anon _⟩
        cases u <;>
        simp only [StateT.bind, bind, Except.bind, pure, StateT.pure, Except.pure,
          checkAlignas_zero, Bool.false_eq_true,
          Nat.max_zero, Nat.lt_irrefl, gt_iff_lt, ↓reduceIte, List.forIn_nil] at h7 hf <;>
        simp only [h7, hal _ hd5 ht5, hso _ hd5 ht5
          ] at hf <;>
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl⟩ := hf
          refine ⟨_, rfl, σk1, _, _, _, lfields_snoc hpf hstep, hq', tuple_names ?_ ?_, fin _ _ finA⟩
          all_goals first
            | rfl
            | (rcases hst : q.start with _ | st <;> simp only [LPack.close, hst] <;>
                (try (by_cases hl : (q.bitpos + 7) / 8 - st = 0 <;> simp [hl])) <;> simp; done)
    obtain ⟨σk, pms, q, L, hpf, hq, hb, hFL, hTL, hXL, hNL, F1, F2, F4, OQ⟩ := this
    rw [hl] at hpf
    simp only [Option.some.injEq, Prod.mk.injEq] at hpf
    obtain ⟨rfl, rfl⟩ := hpf
    rw [hp] at hq
    cases hq
    subst hb
    dsimp only at he
    have hdL : sL.dm = dm := by rw [hTL.dm, hdm]
    have htL : sL.tenv = σL.tags := hFL.tenv
    have hne : L.isEmpty = false := by
      cases h : L.isEmpty
      · rfl
      · exfalso
        rcases hst : p.start with _ | st <;> simp only [hst, h, ↓reduceIte] at he
        · exact absurd he err_bind_ok
        · split at he <;> exact absurd he err_bind_ok
    have hdef : TypeEnv.define sL.dm sL.tenv
        ⟨(if u then .union else .struct), c, p.final, p.align⟩ = some E := by
      rw [hdL, htL]; exact hE
    obtain ⟨f0, hf0L, hl0⟩ := hFL.scope
    have hy0 : '.' ∉ y.toList → y = c →
        f0.lookup y = some (tagInfoOf ((if u then .union else .struct), c)) := by
      intro hyd hyc0
      rcases hFL.pshape _ List.mem_cons_self with ⟨-, h2⟩ | ⟨j, -, h2⟩
      · simp only at h2
        rcases hl0 y with e | ⟨e, -⟩
        · rw [e, hyc0, h2]; rfl
        · rw [hyc0, h2] at e; cases e
      · simp only at h2
        exact absurd (by rw [hyc0, h2]; exact blockTag_dot anonTag j) hyd
    have FINAL : ∀ s2 : Elab.St, s2.tenv = E →
        s2.composites = sL.composites.push ⟨(if u then .union else .struct), c, p.final, p.align⟩ →
        s2.bitFields = (if p.bfs.isEmpty then sL.bitFields
          else (((if u then .union else .struct : CompositeKind), c), p.bfs) :: sL.bitFields) →
        s2.memberQuals = sL.memberQuals → s2.flex = sL.flex → s2.coreTags = sL.coreTags →
        s2.tagNext = sL.tagNext → s2.tagCount = sL.tagCount → TagFrame sL s2 →
        (∃ f1, s2.tags = [f1] ∧ f1.lookup y = some (tagInfoOf ((if u then .union else .struct), c)) ∧
          ∀ z, z ≠ y → f1.lookup z = f0.lookup z) →
        NestOk dm P σ { σL with
          tags := E
          stags := fun z => if z = y then some ((if u then .union else .struct), c) else σL.stags z
          cq := fun k' tg f =>
            if k' = (if u then .union else .struct) ∧ tg = c then
              (((plainsOf ms).lookup f).map (·.2)).getD false
            else σL.cq k' tg f
          bits := if p.bfs.isEmpty then σL.bits
            else (((if u then .union else .struct), c), p.bfs) :: σL.bits }
          s s2 u tag (.composite (if u then .union else .struct) c) := by
      intro s2 hte hco hbf hmq hfl hct htn hcnt hTf ⟨f1, hf1, hl1y, hl1⟩
      have hyc' : (y = c ∧ '.' ∉ y.toList) ∨ (y = anonTag ∧ '.' ∈ c.toList) := by
        rcases hyc with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
        · exact .inl ⟨h1, h2⟩
        · exact .inr ⟨h1, h2⟩
      have hcqL : ∀ k' f, σL.cq k' c f = false := fun k' f => by
        rw [F2 _ List.mem_cons_self k' f]; exact hcqc k' f
      have hfcL : ∀ k', σL.tags.find? k' c = none := fun k' => by
        rw [F1 _ List.mem_cons_self k']; exact hfc k'
      have hcl := hFL.close hs hyc' OQ hcqL hfcL himpl hms hnd (by rw [hku]; exact hp) hE hte hco hbf hmq hfl hct htn hcnt
        ⟨f0, f1, hf0L, hf1, hl1y, hl1⟩
      obtain ⟨ci, rfl, hci, -, -⟩ := define_cons hE
      have htg : tagOf tag = y := by
        rcases hyc with ⟨-, -, rfl⟩ | ⟨rfl, -, rfl⟩ <;> rfl
      have hX0 : TExt σ.tags σL.tags := ht0 ▸ hXL
      refine ⟨c, rfl, by simp [htg], hcl, hTL.trans hTf, hX0.trans (define_ext hE),
        Nat.le_trans hn0 hNL, fun q hq => ⟨fun k => ?_, fun k f => ?_, fun k f => ?_⟩⟩
      · have hqc' : q.2 ≠ c := hpc q hq
        simp only [TypeEnv.find?, List.find?_cons, hci]
        simp only [show (c == q.2) = false by simpa using Ne.symm hqc', Bool.and_false]
        have := F1 q (List.mem_cons_of_mem _ hq) k
        simp only [TypeEnv.find?] at this
        rw [this, ht0]
      · have hqc' : q.2 ≠ c := hpc q hq
        simp only [hqc', and_false, ↓reduceIte]
        rw [F2 q (List.mem_cons_of_mem _ hq) k f, hcq0]
      · rw [hmq, F4 q hq k f, hq0]
    rcases hst : p.start with _ | st
    simp only [hst, hne, Bool.false_eq_true, ↓reduceIte, List.append_nil, bind, StateT.bind, get,
      getThe, MonadStateOf.get, StateT.get, Except.bind, pure, Except.pure] at he
    rw [show p.ms = p.final by simp [LPack.final, hst], hdef] at he
    rotate_left
    by_cases hl : (p.bitpos + 7) / 8 - st > 0
    simp only [hst, hl, hne, Bool.false_eq_true, ↓reduceIte, List.append_nil, bind, StateT.bind, get,
      getThe, MonadStateOf.get, StateT.get, Except.bind, pure, Except.pure] at he
    rw [show p.ms ++
        [({ name := s!".bf{p.runs}", ty := .array (.int .uchar) ((p.bitpos + 7) / 8 - st) } : Member)] =
        p.final by simp [LPack.final, hst, hl], hdef] at he
    rotate_left
    simp only [hst, hl, hne, Bool.false_eq_true, ↓reduceIte, List.append_nil, bind, StateT.bind, get,
      getThe, MonadStateOf.get, StateT.get, Except.bind, pure, Except.pure] at he
    rw [show p.ms = p.final by simp [LPack.final, hst, hl], hdef] at he
    all_goals
      simp only [set, StateT.set, MonadStateOf.set, StateT.bind, pure, Except.pure,
        bind, Except.bind] at he
      rcases hyc with ⟨hyc0, hyd, rfl⟩ | ⟨rfl, hdc, rfl⟩
      · simp only [] at he
        obtain ⟨rfl, rfl⟩ := he
        exact FINAL _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
          ⟨f0, hf0L, hy0 hyd hyc0, fun _ _ => rfl⟩
      · simp only at he
        obtain ⟨r1, s1, h1, he⟩ := stbind_ok he
        simp only [lookupTagHere, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
          StateT.pure, Except.pure, Except.bind, hf0L, List.head?_cons, Option.bind_some,
          Except.ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        by_cases hq : f0.lookup anonTag =
            some { isEnum := false, kind := if u then .union else .struct, core := c }
        · simp only [hq, ne_eq, not_true_eq_false, ↓reduceIte, StateT.pure, pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact FINAL _ rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨f0, rfl, hq, fun _ _ => rfl⟩
        · simp only [hq, ne_eq, not_false_eq_true, ↓reduceIte] at he
          obtain ⟨r3, s3, h3, he⟩ := stbind_ok he
          have e3 := bindTag_ok h3
          simp only [] at e3
          subst e3
          simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine FINAL _ rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨_, rfl, ?_, fun z hz => ?_⟩
          · simp [tagInfoOf]
          · have : (z == anonTag) = false := by simpa using hz
            simp only [List.lookup_cons, this]
  obtain ⟨c, S0, hc⟩ : ∃ c S0, structCore (if u then .union else .struct) tag s = .ok (c, S0) := by
    have he' := he
    rw [elabStruct] at he'
    obtain ⟨c, s1, h1, -⟩ := stbind_ok he'
    exact ⟨c, s1, h1⟩
  cases tag with
  | some x =>
    obtain ⟨hx, hdot, σ', ms, hf, hdc⟩ := ldefine_tag hd
    obtain ⟨hcx, hfr, hF0, hmq, hq1, hcq1, hf1⟩ := h.openTag hfile hx hdot hc
    rw [hcx] at hc
    exact key x x _ S0 σ' ms hc hF0 hfr (Nat.le_refl _) hmq rfl rfl (by rw [hmq]; exact hq1) hcq1
      hf1 (.inl ⟨rfl, hdot, rfl⟩) hf hdc rfl
  | none =>
    obtain ⟨σ', ms, hf, hdc⟩ := ldefine_anon hd
    obtain ⟨hcc, hfr, hF0, hmq, hq1, hcq1, hf1⟩ := h.openAnon hc
    subst hcc
    exact key anonTag _ _ S0 σ' ms hc hF0 hfr (by simp [PEnv.openTag]) hmq rfl rfl
      (by rw [hmq]; exact hq1) hcq1 hf1 (.inr ⟨rfl, blockTag_dot _ _, rfl⟩) hf hdc rfl

-- MAIN

end safecc.Front.Sem
