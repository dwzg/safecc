-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabProto
import safecc.Front.Sem.LUnit
import safecc.Front.Sem.ElabTagBase

/-!
# The elaborator on definitions of structure and union types

A definition of a structure or union type of the fragment at file scope
(`ltagDecl`, §6.7.2.1, §6.7.2.3p6) gives the elaborator the type the
surface semantics has, with the same tag and the same layout
(`elabStruct_ok`, `TypeEnv.define`), and records which members are
`const` (§6.7.3). `FileTags` says that the structure and union types in
scope at file scope agree with the elaborator's state, and with the
core program's types (`defineAll`); a definition keeps it
(`FileTags.define`).
-/

namespace safecc.Front.Sem

open safecc.C safecc.Front.Elab

/-- The structure and union types of the identifiers `σ` at file scope
agree with the elaborator's state `s`, for the data model `dm`: they are
the elaborator's types (`tenv`) and the core program's (`defineAll` of
the composites), with the layout `StructLayout` says, of members of
complete types (§6.7.2.1p3) of positive sizes, none a name of the
implementation, none a flexible array member or `volatile`; the tags at
file scope are those of `σ`, each the tag of its type in the core
(§6.7.2.3p4); the `const` members are those of `σ` (§6.7.3); a tag
`σ` does not declare names no type of the elaborator or the core, if it
has no `.`, as no identifier has (§6.4.2.1p1): the types declared in
blocks have tags with one (`Elab.blockTag`), and there are as many of
them as the elaborator counts. -/
structure FileTags (dm : DataModel) (σ : PEnv) (s : Elab.St) : Prop where
  tenv : s.tenv = σ.tags
  flex : s.flex = []
  pos : ∀ ci ∈ σ.tags, 0 < ci.size
  noRun : ∀ ci ∈ σ.tags, ∀ m ∈ ci.decl.members, isRunMember m.name = false
  quals : ∀ k tag f, (s.memberQuals.lookup (k, tag, f)).getD (false, false) = (σ.cq k tag f, false)
  scope : ∃ f0, s.tags = [f0] ∧ ∀ y, f0.lookup y = (σ.stags y).map tagInfoOf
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
    (hn : s.tagNext = []) (hco : s.composites = #[]) (hcnt : s.tagCount = 0) :
    FileTags dm { ids := fun _ => none } s := by
  refine ⟨ht, hf, fun _ h => (by cases h), fun _ h => (by cases h), fun k tag f => (by simp [hq]),
    ⟨[], hs, fun y => rfl⟩, fun y _ _ => ⟨fun k => rfl, fun k f => (by simp [hq]), (by simp [hc]),
      (by simp [hn])⟩, fun tag ci h => (by cases h), fun _ h => (by cases h),
    (by simp [hco, defineAll]), (by simp [hco]), fun _ _ _ h => (by cases h), hcnt,
    fun _ _ _ h => (by cases h)⟩

/-- The tags in scope at file scope name their types in the elaborator. -/
theorem FileTags.tagsOk {dm : DataModel} {σ : PEnv} {s : Elab.St} (h : FileTags dm σ s) :
    TagsOk σ.stags s := fun tg k c h' => by
  obtain ⟨f0, hf, hl⟩ := h.scope
  rw [hf]
  simp [hl, h', tagInfoOf]

/-- A state that keeps the types, the tags and what the elaborator has
of the program's types keeps `FileTags`; so do identifiers in scope of
the same types. -/
theorem FileTags.keep {dm : DataModel} {σ σ' : PEnv} {s s' : Elab.St} (h : FileTags dm σ s)
    (htg : σ'.tags = σ.tags) (hst : σ'.stags = σ.stags) (hcq : σ'.cq = σ.cq)
    (ht : s'.tenv = s.tenv) (hf : s'.flex = s.flex) (hq : s'.memberQuals = s.memberQuals)
    (hs : s'.tags = s.tags) (hc : s'.coreTags = s.coreTags) (hn : s'.tagNext = s.tagNext)
    (hco : s'.composites = s.composites) (hcn : s'.tagCount = s.tagCount) (hnt : σ'.ntag = σ.ntag) :
    FileTags dm σ' s' := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨f0, h6, h6'⟩, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  refine ⟨by rw [ht, htg, h1], by rw [hf, h2], by rw [htg]; exact h3, by rw [htg]; exact h4,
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
  refine ⟨hty.tenv, hty.flex, hty.pos, hty.noRun, hty.quals,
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

/-- **A definition of a structure or union type at file scope** (§6.7.2.1,
§6.7.2.3p6): the elaborator gives the type the surface semantics has,
of the same tag, and keeps `FileTags` for the identifiers after the
definition; it changes nothing of the state but the tags and the types. -/
theorem FileTags.define {dm : DataModel} (hs : PSane dm) {σ σ1 : PEnv} {s s' : Elab.St} {n : Nat}
    {u : Bool} {tag : String} {members : List Ast.StructDecl} {ms : List (String × CType × Bool)}
    {t : CType} (h : FileTags dm σ s) (hdm : s.dm = dm) (hfile : s.ids.length ≤ 1)
    (hm : members.mapM (lmember σ.stags) = some ms)
    (hd : σ.defTag dm (if u then .union else .struct) tag ms = some σ1)
    (he : elabStruct (n + 1) u (some tag) members s = .ok (t, s')) :
    t = .composite (if u then .union else .struct) tag ∧ FileTags dm σ1 s' ∧
    ∃ ct tsrc tn tg mq te co, s' = { s with
      coreTags := ct
      tagSrc := tsrc
      tagNext := tn
      tags := tg
      memberQuals := mq
      tenv := te
      composites := co } := by
  obtain ⟨hst, himpl, hdot, hms, E, hE, rfl⟩ := defTag_some hd
  obtain ⟨f0, hf0, hl0⟩ := h.scope
  generalize hk : (if u then CompositeKind.union else .struct) = k at hE he ⊢
  have hdef : TypeEnv.define s.dm s.tenv { kind := k, tag := tag, members := coreMembers ms } =
      some E := by rw [hdm, h.tenv]; exact hE
  have hok : ∀ m ∈ ms, objTy s.tenv m.2.1 = true := fun m hm' => by rw [h.tenv]; exact (hms m hm').1
  have hpos : ∀ ci ∈ s.tenv, 0 < ci.size := by rw [h.tenv]; exact h.pos
  have hhere : s.tags.head?.bind (·.lookup tag) = none := by simp [hf0, hl0, hst]
  have hdt : '.' ∉ tag.toList := by simpa using hdot
  obtain ⟨hct, hnx⟩ := (h.undef tag hdt hst).2.2
  have hT : ∀ (s1 : Elab.St), s1.tags = ((tag, ({ isEnum := false, kind := k, core := tag } : TagInfo)) :: f0) :: [] → TagsOk σ.stags s1 := by
    intro s1 h1 tg k' c h'
    rw [h1]
    by_cases e : tg = tag
    · subst e; rw [hst] at h'; cases h'
    · have : (tg == tag) = false := by simpa using e
      simp [List.lookup_cons, this, hl0, h', tagInfoOf]
  subst hk
  obtain ⟨rfl, rfl⟩ := elabStruct_ok n u tag members s s' t σ.stags ms hm hok hdef hpos
    (by rw [hdm]; exact hs) h.flex f0 [] hf0 hT hhere hfile hct hnx he
  refine ⟨rfl, ?_, _, _, _, _, _, _, _, rfl⟩
  have hx : TExt σ.tags E := define_ext hE
  obtain ⟨hnd0, hne⟩ := define_nodup hE
  have hnd : (ms.map (·.1)).Nodup := by simpa [Function.comp_def] using hnd0
  obtain ⟨ci, rfl, hci, hfind, hlay⟩ := define_cons hE
  have hcm : ci.decl.members = ms.map fun m => { name := m.1, ty := m.2.1 } := by rw [hci]
  simp only at hlay
  -- the members have complete types, of positive sizes
  have hsz : ∀ m ∈ ci.decl.members, ∃ a, sizeAlign dm σ.tags m.ty = some (szOf dm σ.tags m.ty, a) ∧
      0 < szOf dm σ.tags m.ty := by
    intro m hm'
    rw [hcm] at hm'
    obtain ⟨m', hm2, rfl⟩ := List.mem_map.1 hm'
    exact objTy_size hs σ.tags h.pos _ (hms m' hm2).1
  have hszE : ∀ m ∈ ci.decl.members, szE dm (ci :: σ.tags) m.ty = szE dm σ.tags m.ty := by
    intro m hm'
    obtain ⟨a, ha, -⟩ := hsz m hm'
    simp [szE, ha, sizeAlign_ext hx _ ha]
  have hpos' : 0 < ci.size := by
    obtain ⟨m0, ms0, hm0⟩ : ∃ m0 ms0, ci.decl.members = m0 :: ms0 := by
      rw [hcm]
      cases ms with
      | nil => exact absurd rfl hne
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
  have hkind : ci.decl.kind = (if u then .union else .struct) := by rw [hci]
  have htag : ci.decl.tag = tag := by rw [hci]
  refine ⟨rfl, h.flex, fun c hc => ?_, fun c hc m hm' => ?_, fun k' tg f => ?_,
    ⟨(tag, tagInfoOf ((if u then .union else .struct), tag)) :: f0, rfl, fun y => ?_⟩,
    fun y hyd hy => ?_, fun tg c hc => ?_, fun c hc m hm' => ?_, ?_, fun d hd' => ?_,
    fun y k' c hy => ?_, h.cnt, fun k' tg f hq => ?_⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact hpos'
    · exact h.pos c hc
  · rcases List.mem_cons.1 hc with rfl | hc
    · rw [hcm] at hm'
      obtain ⟨m', hm2, rfl⟩ := List.mem_map.1 hm'
      exact (hms m' hm2).2
    · exact h.noRun c hc m hm'
  · simp only
    rw [lookup_append', memberQs_lookup _ _ _ hnd]
    by_cases hkt : k' = (if u then .union else .struct) ∧ tg = tag
    · obtain ⟨rfl, rfl⟩ := hkt
      simp only [true_and, and_self, ↓reduceIte]
      split
      · rename_i hc; simp [hc]
      · rename_i hc
        simp only [Bool.not_eq_true] at hc
        simp [hc, ((h.undef tg hdt hst).2.1 _ f).1]
    · have : ¬(k' = (if u then .union else .struct) ∧ tg = tag ∧
          ((ms.lookup f).map (·.2)).getD false = true) := fun h' => hkt ⟨h'.1, h'.2.1⟩
      simp only [this, hkt, ↓reduceIte, Option.none_or]
      exact h.quals k' tg f
  · simp only [List.lookup_cons]
    by_cases e : y = tag
    · subst e; simp
    · have : (y == tag) = false := by simpa using e
      simp [this, e, hl0]
  · simp only at hy
    have hyt : y ≠ tag := fun e => by subst e; simp at hy
    simp only [hyt, ↓reduceIte] at hy
    obtain ⟨e1, e2, e3, e4⟩ := h.undef y hyd hy
    refine ⟨fun k' => ?_, fun k' f => ⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [TypeEnv.find?, List.find?_cons, htag]
      simp only [show (tag == y) = false by simpa using Ne.symm hyt, Bool.and_false]
      exact e1 k'
    · simp only
      rw [lookup_append', memberQs_lookup _ _ _ hnd]
      simp [hyt, (e2 k' f).1]
    · simp [hyt, (e2 k' f).2]
    · simp only [List.mem_cons, not_or]; exact ⟨hyt, e3⟩
    · simp only [List.lookup_cons]
      have : (y == tag) = false := by simpa using hyt
      simp only [this, lookup_filter_ne tag y hyt]
      exact e4
  · simp only [TypeEnv.find?, List.find?_cons] at hc
    split at hc
    · rename_i hm'
      cases hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hm'
      rcases hlay with ⟨-, e, hso, -⟩ | ⟨hu, -⟩
      · rw [← hcm] at hso
        obtain ⟨h1, -, -, h4⟩ := structOffsets_lay _ _ _ _ _ _ hso
        refine ⟨h1, by rw [hcm]; simpa [Function.comp_def] using hnd, fun i j a b ha hb hij => ?_⟩
        have hma : a.1 ∈ ci.decl.members := (List.of_mem_zip (List.mem_of_getElem? ha)).1
        have := h4 i j a b ha hb hij
        rw [← hszE a.1 hma] at this
        exact this
      · rw [hm'.1] at hkind
        rw [← hkind] at hu
        cases hu
    · exact (h.lay tg c hc).ext (fun m hm => h.complete c (List.mem_of_find?_eq_some hc) m hm) hx
  · rcases List.mem_cons.1 hc with rfl | hc
    · obtain ⟨a, ha, -⟩ := hsz m hm'
      simp [sizeAlign_ext hx _ ha]
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (h.complete c hc m hm')
      simp [sizeAlign_ext hx _ hr]
  · simp only [Array.toList_push, defineAll_append, h.comps, Option.bind_some]
    exact hE
  · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd'
    rcases hd' with hd' | rfl
    · exact h.impl d hd'
    · exact himpl
  · simp only at hy
    by_cases e : y = tag
    · simp only [e, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      simp [TypeEnv.find?, hkind, htag]
    · simp only [e, ↓reduceIte] at hy
      obtain ⟨ci', hci'⟩ := Option.isSome_iff_exists.1 (h.stagsIn y k' c hy)
      rw [hx k' c ci' hci']; rfl
  · simp only at hq
    by_cases hkt : k' = (if u then .union else .struct) ∧ tg = tag
    · obtain ⟨rfl, rfl⟩ := hkt
      simp [TypeEnv.find?, hkind, htag]
    · simp only [hkt, ↓reduceIte] at hq
      obtain ⟨ci', hci'⟩ := Option.isSome_iff_exists.1 (h.qdef k' tg f hq)
      rw [hx k' tg ci' hci']; rfl
end safecc.Front.Sem
