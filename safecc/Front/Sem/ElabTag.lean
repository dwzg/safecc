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
implementation but the members that hold the bit-fields, which are the
elaborator's (§6.7.2.1p9, p11), none a flexible array member or
`volatile`; the tags at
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
  /-- No member is one the elaborator gives an anonymous structure or
  union (§6.7.2.1p13). -/
  noAnon : ∀ ci ∈ σ.tags, ∀ m ∈ ci.decl.members, isAnonMember m.name = false
  /-- The bit-fields of the structure types are the elaborator's (§6.7.2.1p9, p11). -/
  bits : s.bitFields = σ.bits
  /-- No bit-field has the name of a member of the core type. -/
  bitsOk : ∀ k tag ci, σ.tags.find? k tag = some ci → ∀ b ∈ (σ.bits.lookup (k, tag)).getD [],
    ∀ m ∈ ci.decl.members, m.name ≠ b.name
  /-- The types with bit-fields are types of `σ`. -/
  bitsIn : ∀ k tag, (σ.bits.lookup (k, tag)).isSome = true → (σ.tags.find? k tag).isSome = true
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
    (hn : s.tagNext = []) (hco : s.composites = #[]) (hcnt : s.tagCount = 0)
    (hb : s.bitFields = []) :
    FileTags dm { ids := fun _ => none } s := by
  refine ⟨ht, hf, fun _ h => (by cases h), fun _ h => (by cases h), hb, fun _ _ _ h => (by cases h),
    fun _ _ h => (by cases h), fun k tag f => (by simp [hq]),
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
    (hco : s'.composites = s.composites) (hcn : s'.tagCount = s.tagCount) (hnt : σ'.ntag = σ.ntag)
    (hb : s'.bitFields = s.bitFields) (hσb : σ'.bits = σ.bits) :
    FileTags dm σ' s' := by
  obtain ⟨h1, h2, h3, h4, h4a, h4b, h4c, h5, ⟨f0, h6, h6'⟩, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  refine ⟨by rw [ht, htg, h1], by rw [hf, h2], by rw [htg]; exact h3, by rw [htg]; exact h4,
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
  refine ⟨hty.tenv, hty.flex, hty.pos, hty.noAnon, hty.bits, hty.bitsOk, hty.bitsIn, hty.quals,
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

/-- What the members of the core type and the bit-fields of a layout
are: an ordinary member of the source, or a run of bit-fields, an array
of `unsigned char` of positive length, which no member of the source is
called; a named bit-field of the source. -/
def LPInv (l0 : List LMem) (p : LPack) : Prop :=
  (∀ m ∈ p.ms, (∃ c, LMem.plain m.name m.ty c ∈ l0) ∨
    (isRunMember m.name = true ∧ ∃ len, 0 < len ∧ m.ty = .array (.int .uchar) len)) ∧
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
      · exact .inr ⟨isRunMember_bf _, _, by omega, rfl⟩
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
      (isRunMember m.name = true ∧ ∃ len, 0 < len ∧ m.ty = .array (.int .uchar) len) := by
  intro m hm
  unfold LPack.final at hm
  split at hm
  · split at hm
    · simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact h.1 m hm
      · exact .inr ⟨isRunMember_bf _, _, by omega, rfl⟩
    · exact h.1 m hm
  · exact h.1 m hm

/-- **A definition of a structure or union type at file scope** (§6.7.2.1,
§6.7.2.3p6): the elaborator gives the type the surface semantics has,
of the same tag, and keeps `FileTags` for the identifiers after the
definition; it changes nothing of the state but the tags and the types. -/
theorem FileTags.define {dm : DataModel} (hs : PSane dm) {σ σ1 : PEnv} {s s' : Elab.St} {n : Nat}
    {u : Bool} {tag : String} {members : List Ast.StructDecl} {ms : List LMem}
    {t : CType} (h : FileTags dm σ s) (hdm : s.dm = dm) (hfile : s.ids.length ≤ 1)
    (hm : members.mapM (lfield σ.stags fun _ => none) = some ms)
    (hd : σ.defTag dm (if u then .union else .struct) tag ms = some σ1)
    (he : elabStruct (n + 1) u (some tag) members s = .ok (t, s')) :
    t = .composite (if u then .union else .struct) tag ∧ FileTags dm σ1 s' ∧
    ∃ ct tsrc tn tg mq te co bf, s' = { s with
      coreTags := ct
      tagSrc := tsrc
      tagNext := tn
      tags := tg
      memberQuals := mq
      tenv := te
      composites := co
      bitFields := bf } := by
  obtain ⟨hst, himpl, hdot, hms, hnd, p, E, hp, hE, rfl⟩ := defTag_some hd
  obtain ⟨f0, hf0, hl0⟩ := h.scope
  have hku : ((if u then CompositeKind.union else .struct) == .union) = u := by cases u <;> rfl
  rw [hku] at hp
  generalize hk : (if u then CompositeKind.union else .struct) = k at hE he ⊢
  have hdef : TypeEnv.define s.dm s.tenv { kind := k, tag := tag, members := p.final, align := p.align } =
      some E := by rw [hdm, h.tenv]; exact hE
  have hok : ∀ m ∈ ms, lmemOk s.dm s.tenv m = true := fun m hm' => by rw [h.tenv, hdm]; exact hms m hm'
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
  obtain ⟨rfl, rfl⟩ := elabStruct_ok n u tag members s s' t σ.stags ms hm hok hnd
    (by rw [hdm, h.tenv]; exact hp) hdef hpos
    (by rw [hdm]; exact hs) h.flex f0 [] hf0 hT hhere hfile hct hnx he
  refine ⟨rfl, ?_, _, _, _, _, _, _, _, _, rfl⟩
  have hx : TExt σ.tags E := define_ext hE
  obtain ⟨hnd0, hne⟩ := define_nodup hE
  have hndp : ((plainsOf ms).map (·.1)).Nodup := plainsOf_nodup ms hnd
  obtain ⟨ci, rfl, hci, hfind, hlay⟩ := define_cons hE
  have hcm : ci.decl.members = p.final := by rw [hci]
  simp only at hlay
  have hinv := (lpack_inv ms {} p hp (fun _ h => h) ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩).final
  -- the members have complete types, of positive sizes
  have hsz : ∀ m ∈ ci.decl.members, ∃ a, sizeAlign dm σ.tags m.ty = some (szOf dm σ.tags m.ty, a) ∧
      0 < szOf dm σ.tags m.ty := by
    intro m hm'
    rw [hcm] at hm'
    rcases hinv m hm' with ⟨c, hc⟩ | ⟨-, len, hlen, e⟩
    · have := hms _ hc
      simp only [lmemOk, Bool.and_eq_true] at this
      exact objTy_size hs σ.tags h.pos _ this.1.1
    · rw [e]
      exact objTy_size hs σ.tags h.pos _ (by simp [objTy]; omega)
  have hszE : ∀ m ∈ ci.decl.members, szE dm (ci :: σ.tags) m.ty = szE dm σ.tags m.ty := by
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
  have hkind : ci.decl.kind = (if u then .union else .struct) := by rw [hci]
  have htag : ci.decl.tag = tag := by rw [hci]
  have hbk : ∀ k' tg, (k', tg) ≠ ((if u then .union else .struct), tag) →
      ((if p.bfs.isEmpty then σ.bits else (((if u then .union else .struct), tag), p.bfs) :: σ.bits).lookup
        (k', tg)) = σ.bits.lookup (k', tg) := by
    intro k' tg hne'
    split
    · rfl
    · have : ((k', tg) == ((if u then CompositeKind.union else .struct), tag)) = false := by
        simpa using hne'
      simp [List.lookup_cons, this]
  have hbnone : ∀ k', σ.bits.lookup (k', tag) = none := by
    intro k'
    cases e : σ.bits.lookup (k', tag) with
    | none => rfl
    | some _ =>
      have := h.bitsIn k' tag (by simp [e])
      rw [(h.undef tag hdt hst).1 k'] at this
      cases this
  refine ⟨rfl, h.flex, fun c hc => ?_, fun c hc m hm' => ?_, ?_, fun k' tg c hc b hb m hm' => ?_,
    fun k' tg hb => ?_, fun k' tg f => ?_,
    ⟨(tag, tagInfoOf ((if u then .union else .struct), tag)) :: f0, rfl, fun y => ?_⟩,
    fun y hyd hy => ?_, fun tg c hc => ?_, fun c hc m hm' => ?_, ?_, fun d hd' => ?_,
    fun y k' c hy => ?_, h.cnt, fun k' tg f hq => ?_⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact hpos'
    · exact h.pos c hc
  · rcases List.mem_cons.1 hc with rfl | hc
    · rw [hcm] at hm'
      rcases hinv m hm' with ⟨c, hc⟩ | ⟨hr, -⟩
      · have := hms _ hc
        simp only [lmemOk, Bool.and_eq_true, Bool.not_eq_true'] at this
        simp [isAnonMember, this.1.2, this.2]
      · simp [isAnonMember, hr]
    · exact h.noAnon c hc m hm'
  · simp only [h.bits]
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
      have hbr : isRunMember b.name = false := by
        have := hms _ hbm
        simp [lmemOk] at this
        exact this.2.2
      rw [hcm] at hm'
      rcases hinv m hm' with ⟨c, hc⟩ | ⟨hr, -⟩
      · intro e
        have := nodup_filterMap_eq LMem.name? ms hnd _ hc _ hbm m.name rfl (by simp [LMem.name?, e])
        cases this
      · intro e
        rw [e, hbr] at hr
        cases hr
    · rename_i hkt
      have hne' : (k', tg) ≠ ((if u then .union else .struct), tag) := by
        intro e
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simp [hci] at hkt
      simp only [hbk k' tg hne'] at hb
      exact h.bitsOk k' tg c hc b hb m hm'
  · simp only at hb
    by_cases e : k' = (if u then .union else .struct) ∧ tg = tag
    · obtain ⟨rfl, rfl⟩ := e
      simp [TypeEnv.find?, hkind, htag]
    · have hne' : (k', tg) ≠ ((if u then .union else .struct), tag) := by
        intro e'; simp only [Prod.mk.injEq] at e'; exact e e'
      rw [hbk k' tg hne'] at hb
      obtain ⟨ci', hci'⟩ := Option.isSome_iff_exists.1 (h.bitsIn k' tg hb)
      rw [hx k' tg ci' hci']; rfl
  · simp only
    rw [lookup_append', memberQs_lookup _ _ _ hndp]
    by_cases hkt : k' = (if u then .union else .struct) ∧ tg = tag
    · obtain ⟨rfl, rfl⟩ := hkt
      simp only [true_and, and_self, ↓reduceIte]
      split
      · rename_i hc; simp [hc]
      · rename_i hc
        simp only [Bool.not_eq_true] at hc
        simp [hc, ((h.undef tg hdt hst).2.1 _ f).1]
    · have : ¬(k' = (if u then .union else .struct) ∧ tg = tag ∧
          (((plainsOf ms).lookup f).map (·.2)).getD false = true) := fun h' => hkt ⟨h'.1, h'.2.1⟩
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
      rw [lookup_append', memberQs_lookup _ _ _ hndp]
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
        refine ⟨h1, by rw [hcm]; exact hnd0, fun i j a b ha hb hij => ?_⟩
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
/-- **A definition of a structure or union type without a tag at file
scope** (§6.7.2.1, §6.7.2.3p6): the elaborator gives the type the
surface semantics has, a new one, of the next numbered core tag
(`Elab.blockTag`), and keeps `FileTags` for the identifiers after the
definition; it changes nothing of the state but the tags and the
types. -/
theorem FileTags.defineAnon {dm : DataModel} (hs : PSane dm) {σ σ1 : PEnv} {s s' : Elab.St}
    {n : Nat} {u : Bool} {members : List Ast.StructDecl} {ms : List LMem}
    {t : CType} (h : FileTags dm σ s) (hdm : s.dm = dm)
    (hm : members.mapM (lfield (lscopeIn σ.stags none) fun _ => none) = some ms)
    (hd : σ.defAnon dm (if u then .union else .struct) ms = some σ1)
    (he : elabStruct (n + 1) u none members s = .ok (t, s')) :
    t = .composite (if u then .union else .struct) (blockTag anonTag σ.ntag) ∧
    FileTags dm σ1 s' ∧
    ∃ ct tsrc tc tg mq te co bf, s' = { s with
      coreTags := ct
      tagSrc := tsrc
      tagCount := tc
      tags := tg
      memberQuals := mq
      tenv := te
      composites := co
      bitFields := bf } := by
  obtain ⟨himpl, hms, hnd, p, E, hp, hE, rfl⟩ := defAnon_some hd
  obtain ⟨f0, hf0, hl0⟩ := h.scope
  have hku : ((if u then CompositeKind.union else .struct) == .union) = u := by cases u <;> rfl
  rw [hku] at hp
  obtain ⟨c0, S0, hc⟩ : ∃ c0 S0, structCore (if u then .union else .struct) none s =
      .ok (c0, S0) := by
    rw [elabStruct] at he
    obtain ⟨c, s1, h1, -⟩ := stbind_ok he
    exact ⟨c, s1, h1⟩
  obtain ⟨S1, h1, h2⟩ := structCore_none hc
  obtain ⟨hc0, hfr1, hfr2, hS1⟩ := newBlockTag_ok h1
  have hcc : c0 = blockTag anonTag σ.ntag := by rw [hc0, h.cnt]
  subst hcc hS1
  have e2 := bindTag_ok h2
  simp only [hf0] at e2
  subst e2
  generalize hcg : blockTag anonTag σ.ntag = tag at *
  have hdot : '.' ∈ tag.toList := by rw [← hcg]; exact blockTag_dot _ _
  have hdef : TypeEnv.define s.dm s.tenv
      { kind := (if u then .union else .struct), tag := tag, members := p.final,
        align := p.align } = some E := by rw [hdm, h.tenv]; exact hE
  have hok : ∀ m ∈ ms, lmemOk s.dm s.tenv m = true := fun m hm' => by rw [h.tenv, hdm]; exact hms m hm'
  have hpos : ∀ ci ∈ s.tenv, 0 < ci.size := by rw [h.tenv]; exact h.pos
  have hT : TagsOk (lscopeIn σ.stags none) { s with
      coreTags := tag :: s.coreTags
      tagSrc := (tag, (if u then .union else .struct), anonTag, s.unit) :: s.tagSrc
      tagCount := s.tagCount + 1
      tags := [(anonTag, { isEnum := false, kind := (if u then .union else .struct),
                           core := tag }) :: f0] } := by
    intro tg k' c h'
    simp only [lscopeIn] at h'
    by_cases e : tg = anonTag
    · simp [e] at h'
    · simp only [e, ↓reduceIte] at h'
      have : (tg == anonTag) = false := by simpa using e
      simp [List.lookup_cons, this, hl0, h', tagInfoOf]
  obtain ⟨rfl, rfl⟩ := elabStruct_coreF n u none members s s' t _ ms hm hok hnd
    (by rw [hdm, h.tenv]; exact hp) hdef hpos (by rw [hdm]; exact hs) h.flex hc rfl rfl rfl hT he
  refine ⟨rfl, ?_, _, _, _, _, _, _, _, _, rfl⟩
  have hx : TExt σ.tags E := define_ext hE
  obtain ⟨hnd0, hne⟩ := define_nodup hE
  have hndp : ((plainsOf ms).map (·.1)).Nodup := plainsOf_nodup ms hnd
  obtain ⟨ci, rfl, hci, hfind, hlay⟩ := define_cons hE
  have hcm : ci.decl.members = p.final := by rw [hci]
  simp only at hlay
  have hinv := (lpack_inv ms {} p hp (fun _ h => h) ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩).final
  -- the members have complete types, of positive sizes
  have hsz : ∀ m ∈ ci.decl.members, ∃ a, sizeAlign dm σ.tags m.ty = some (szOf dm σ.tags m.ty, a) ∧
      0 < szOf dm σ.tags m.ty := by
    intro m hm'
    rw [hcm] at hm'
    rcases hinv m hm' with ⟨c, hc⟩ | ⟨-, len, hlen, e⟩
    · have := hms _ hc
      simp only [lmemOk, Bool.and_eq_true] at this
      exact objTy_size hs σ.tags h.pos _ this.1.1
    · rw [e]
      exact objTy_size hs σ.tags h.pos _ (by simp [objTy]; omega)
  have hszE : ∀ m ∈ ci.decl.members, szE dm (ci :: σ.tags) m.ty = szE dm σ.tags m.ty := by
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
  have hkind : ci.decl.kind = (if u then .union else .struct) := by rw [hci]
  have htag : ci.decl.tag = tag := by rw [hci]
  have hbk : ∀ k' tg, (k', tg) ≠ ((if u then .union else .struct), tag) →
      ((if p.bfs.isEmpty then σ.bits else (((if u then .union else .struct), tag), p.bfs) :: σ.bits).lookup
        (k', tg)) = σ.bits.lookup (k', tg) := by
    intro k' tg hne'
    split
    · rfl
    · have : ((k', tg) == ((if u then CompositeKind.union else .struct), tag)) = false := by
        simpa using hne'
      simp [List.lookup_cons, this]
  have hbnone : ∀ k', σ.bits.lookup (k', tag) = none := by
    intro k'
    cases e : σ.bits.lookup (k', tag) with
    | none => rfl
    | some _ =>
      have := h.bitsIn k' tag (by simp [e])
      rw [← h.tenv, hfr1 k'] at this
      cases this
  refine ⟨rfl, h.flex, fun c hc => ?_, fun c hc m hm' => ?_, ?_, fun k' tg c hc b hb m hm' => ?_,
    fun k' tg hb => ?_, fun k' tg f => ?_,
    ⟨(anonTag, tagInfoOf ((if u then .union else .struct), tag)) :: f0, rfl, fun y => ?_⟩,
    fun y hyd hy => ?_, fun tg c hc => ?_, fun c hc m hm' => ?_, ?_, fun d hd' => ?_,
    fun y k' c hy => ?_, by simp [h.cnt], fun k' tg f hq => ?_⟩
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact hpos'
    · exact h.pos c hc
  · rcases List.mem_cons.1 hc with rfl | hc
    · rw [hcm] at hm'
      rcases hinv m hm' with ⟨c, hc⟩ | ⟨hr, -⟩
      · have := hms _ hc
        simp only [lmemOk, Bool.and_eq_true, Bool.not_eq_true'] at this
        simp [isAnonMember, this.1.2, this.2]
      · simp [isAnonMember, hr]
    · exact h.noAnon c hc m hm'
  · simp only [h.bits]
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
      have hbr : isRunMember b.name = false := by
        have := hms _ hbm
        simp [lmemOk] at this
        exact this.2.2
      rw [hcm] at hm'
      rcases hinv m hm' with ⟨c, hc⟩ | ⟨hr, -⟩
      · intro e
        have := nodup_filterMap_eq LMem.name? ms hnd _ hc _ hbm m.name rfl (by simp [LMem.name?, e])
        cases this
      · intro e
        rw [e, hbr] at hr
        cases hr
    · rename_i hkt
      have hne' : (k', tg) ≠ ((if u then .union else .struct), tag) := by
        intro e
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simp [hci] at hkt
      simp only [hbk k' tg hne'] at hb
      exact h.bitsOk k' tg c hc b hb m hm'
  · simp only at hb
    by_cases e : k' = (if u then .union else .struct) ∧ tg = tag
    · obtain ⟨rfl, rfl⟩ := e
      simp [TypeEnv.find?, hkind, htag]
    · have hne' : (k', tg) ≠ ((if u then .union else .struct), tag) := by
        intro e'; simp only [Prod.mk.injEq] at e'; exact e e'
      rw [hbk k' tg hne'] at hb
      obtain ⟨ci', hci'⟩ := Option.isSome_iff_exists.1 (h.bitsIn k' tg hb)
      rw [hx k' tg ci' hci']; rfl
  · simp only
    rw [lookup_append', memberQs_lookup _ _ _ hndp]
    by_cases hkt : k' = (if u then .union else .struct) ∧ tg = tag
    · obtain ⟨rfl, rfl⟩ := hkt
      simp only [true_and, and_self, ↓reduceIte]
      split
      · rename_i hc; simp [hc]
      · rename_i hc
        simp only [Bool.not_eq_true] at hc
        simp [hc, hfr2 _ f]
    · have : ¬(k' = (if u then .union else .struct) ∧ tg = tag ∧
          (((plainsOf ms).lookup f).map (·.2)).getD false = true) := fun h' => hkt ⟨h'.1, h'.2.1⟩
      simp only [this, hkt, ↓reduceIte, Option.none_or]
      exact h.quals k' tg f
  · simp only [List.lookup_cons]
    by_cases e : y = anonTag
    · subst e; simp [tagInfoOf]
    · have : (y == anonTag) = false := by simpa using e
      simp [this, e, hl0]
  · simp only at hy
    have hya : y ≠ anonTag := fun e => by subst e; simp at hy
    have hyt : y ≠ tag := fun e => hyd (e ▸ hdot)
    simp only [hya, ↓reduceIte] at hy
    obtain ⟨e1, e2, e3, e4⟩ := h.undef y hyd hy
    refine ⟨fun k' => ?_, fun k' f => ⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [TypeEnv.find?, List.find?_cons, htag]
      simp only [show (tag == y) = false by simpa using Ne.symm hyt, Bool.and_false]
      exact e1 k'
    · simp only
      rw [lookup_append', memberQs_lookup _ _ _ hndp]
      simp [hyt, (e2 k' f).1]
    · simp [hyt, (e2 k' f).2]
    · simp only [List.mem_cons, not_or]; exact ⟨hyt, e3⟩
    · exact e4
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
    by_cases e : y = anonTag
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
