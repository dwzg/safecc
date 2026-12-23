-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Interp
import safecc.Front.Sem.Qual

/-!
# Extensions of the structure and union types

The types of a translation unit are defined one after the other
(§6.7.2.1, §6.2.1p4): the type environment at a point of the unit has
those before it, with their layouts, and those defined after it come
later (`TExt`). What the core semantics computes of a type of the
environment (its size and alignment, the offsets of its members) is
the same in any environment that extends it (`sizeAlign_ext`,
`memberOffset_ext`).
-/

namespace safecc.Front.Sem

open safecc.C

/-- The structure and union types `E'` have those of `E`, with the same
layout: `E'` defines more types after them (§6.7.2.1, §6.2.1p4). -/
def TExt (E E' : TypeEnv) : Prop :=
  ∀ k tag ci, E.find? k tag = some ci → E'.find? k tag = some ci

theorem TExt.refl (E : TypeEnv) : TExt E E := fun _ _ _ h => h

theorem TExt.trans {E1 E2 E3 : TypeEnv} (h1 : TExt E1 E2) (h2 : TExt E2 E3) : TExt E1 E3 :=
  fun k tag ci h => h2 k tag ci (h1 k tag ci h)

theorem TExt.nil (E : TypeEnv) : TExt [] E := fun _ _ _ h => by simp [TypeEnv.find?] at h

theorem TExt.of_eq {E E' : TypeEnv} (h : E = E') : TExt E E' := h ▸ TExt.refl E

theorem sizeAlign_ext {dm : DataModel} {E E' : TypeEnv} (hx : TExt E E') :
    ∀ (t : CType) {r : Nat × Nat}, sizeAlign dm E t = some r → sizeAlign dm E' t = some r
  | .void, _, h | .int _, _, h | .pointer .., _, h | .function .., _, h => h
  | .float k, _, h => by cases k <;> exact h
  | .array t n, r, h => by
    rw [sizeAlign] at h ⊢
    split at h
    · cases h
    rename_i hn
    rcases ht : sizeAlign dm E t with _ | ⟨s, a⟩ <;> rw [ht] at h
    · cases h
    rw [sizeAlign_ext hx t ht]
    simp only [hn, ↓reduceIte]
    exact h
  | .composite k tag, r, h => by
    simp only [sizeAlign] at h ⊢
    obtain ⟨ci, hci, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [hx k tag ci hci]
    rfl

theorem memberOffset_ext {E E' : TypeEnv} (hx : TExt E E') {k : CompositeKind} {tag f : String}
    {r : Nat × CType} (h : memberOffset? E k tag f = some r) : memberOffset? E' k tag f = some r := by
  simp only [memberOffset?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨ci, hci, h⟩ := h
  exact ⟨ci, hx k tag ci hci, h⟩

/-- The structure and union types of the core program of the
definitions `ds`, in order, after the types `E`, as start-up lays them
out (`startup`, §6.7.2.1). -/
def defineAll (dm : DataModel) : List CompositeDef → TypeEnv → Option TypeEnv
  | [], E => some E
  | d :: ds, E => (TypeEnv.define dm E d).bind (defineAll dm ds)

/-- The tags the implementation gives its own structure types: those
which stand for types of several translation units (`Elab.renameTag`),
and `.ld`, that of the structure that holds a `long double` in the core
program (`Elab.Fp.ldTag`), which the program gets if it names the type
(§6.2.5p10). No identifier is one (§6.4.2.1p1). -/
def implTag (tag : String) : Bool := tag.startsWith ".args(" || tag == ".ld"

theorem eraseDups_length_le {α : Type} [BEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.length ≤ l.length
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have h1 := List.length_filter_le (fun b => !b == a) as
    have := eraseDups_length_le n (as.filter fun b => !b == a) (by simp at h; omega)
    omega

theorem nodup_of_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n →
    l.eraseDups.length = l.length → l.Nodup
  | _, [], _, _ => List.nodup_nil
  | 0, _ :: _, h, _ => by simp at h
  | n + 1, a :: as, h, he => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons] at he
    have h1 := List.length_filter_le (fun b => !b == a) as
    have h2 := eraseDups_length_le (n+1) (as.filter fun b => !b == a) (by simp at h; omega)
    have h3 : (as.filter fun b => !b == a).length = as.length := by omega
    have h4 : (as.filter fun b => !b == a) = as :=
      List.filter_eq_self.2 (List.length_filter_eq_length_iff.1 h3)
    rw [h4] at he
    refine List.nodup_cons.2 ⟨?_, nodup_of_eraseDups n as (by simp at h; omega) (by omega)⟩
    intro ha
    have := List.length_filter_eq_length_iff.1 h3 a ha
    simp at this

/-- The members of the fragment as the core has them: the names and
types of the members (§6.7.2.1p6, p7). -/
def coreMembers (ms : List (String × CType × Qual)) : List Member :=
  ms.map fun m => { name := m.1, ty := m.2.1 }

/-- The qualifiers the elaborator records of the members `ms` of the type
`(k, tag)`, the last first: the qualified members (§6.7.3). -/
def memberQs (k : CompositeKind) (tag : String) (ms : List (String × CType × Qual)) :
    List ((CompositeKind × String × String) × Bool × Bool) :=
  (ms.filterMap fun m => if m.2.2.const || m.2.2.volatile then
    some ((k, tag, m.1), m.2.2.const, m.2.2.volatile) else none).reverse

theorem memberQs_snoc (k : CompositeKind) (tag : String) (pms : List (String × CType × Qual))
    (y : String) (ty : CType) (cq : Qual) :
    memberQs k tag (pms ++ [(y, ty, cq)]) =
      (if cq.const || cq.volatile then [((k, tag, y), cq.const, cq.volatile)] else []) ++
        memberQs k tag pms := by
  rcases cq with ⟨_ | _, _ | _⟩ <;> simp [memberQs]

theorem define_nodup {dm : DataModel} {env E : TypeEnv} {d : CompositeDef}
    (h : TypeEnv.define dm env d = some E) : (d.members.map (·.name)).Nodup ∧ d.members ≠ [] := by
  unfold TypeEnv.define at h
  split at h
  · cases h
  rename_i h0
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  split at h
  · cases h
  rename_i h4
  refine ⟨nodup_of_eraseDups _ _ (Nat.le_refl _) ?_, by simpa using h1⟩
  simpa using h4

/-- The member names of a type that `defineAll` defines are distinct, as
`TypeEnv.define` checks (§6.7.2.1p1, §6.2.3p1). -/
theorem defineAll_nodup {dm : DataModel} : ∀ (ds : List CompositeDef) (E0 E : TypeEnv),
    defineAll dm ds E0 = some E → (∀ ci ∈ E0, (ci.decl.members.map (·.name)).Nodup) →
    ∀ ci ∈ E, (ci.decl.members.map (·.name)).Nodup
  | [], E0, E, h, h0 => by cases h; exact h0
  | d :: ds, E0, E, h, h0 => by
    simp only [defineAll, Option.bind_eq_some_iff] at h
    obtain ⟨E1, h1, h2⟩ := h
    refine defineAll_nodup ds E1 E h2 fun ci hci => ?_
    have hn := (define_nodup h1).1
    unfold TypeEnv.define at h1
    split at h1
    · cases h1
    split at h1
    · cases h1
    split at h1
    · cases h1
    split at h1
    · cases h1
    split at h1
    · split at h1
      · cases h1
      cases h1
      rcases List.mem_cons.1 hci with rfl | hci
      · exact hn
      · exact h0 ci hci
    · split at h1
      · cases h1
      cases h1
      rcases List.mem_cons.1 hci with rfl | hci
      · exact hn
      · exact h0 ci hci

theorem structOffsets_ext {dm : DataModel} {E E' : TypeEnv} (hx : TExt E E') :
    ∀ (ms : List Member) (cur al : Nat) {r : List Nat × Nat × Nat},
      structOffsets dm E ms cur al = some r → structOffsets dm E' ms cur al = some r
  | [], _, _, _, h => h
  | m :: ms, cur, al, r, h => by
    simp only [structOffsets] at h ⊢
    rcases hm : sizeAlign dm E m.ty with _ | ⟨s, a⟩ <;> rw [hm] at h
    · cases h
    rw [sizeAlign_ext hx _ hm]
    simp only at h ⊢
    rcases hr : structOffsets dm E ms (alignUp cur a + s) (max al a) with _ | r' <;> rw [hr] at h
    · cases h
    rw [structOffsets_ext hx ms _ _ hr]
    exact h

theorem unionSizeAlign_ext {dm : DataModel} {E E' : TypeEnv} (hx : TExt E E') :
    ∀ (ms : List Member) {r : Nat × Nat},
      unionSizeAlign dm E ms = some r → unionSizeAlign dm E' ms = some r
  | [], _, h => h
  | m :: ms, r, h => by
    simp only [unionSizeAlign] at h ⊢
    rcases hm : sizeAlign dm E m.ty with _ | ⟨s, a⟩ <;> rw [hm] at h
    · cases h
    rcases hr : unionSizeAlign dm E ms with _ | ⟨s', a'⟩ <;> rw [hr] at h
    · cases h
    rw [sizeAlign_ext hx _ hm, unionSizeAlign_ext hx ms hr]
    exact h

theorem find?_append (E X : TypeEnv) (k : CompositeKind) (tag : String) :
    (E ++ X).find? k tag = (E.find? k tag).or (X.find? k tag) := by
  simp only [TypeEnv.find?, List.find?_append]

theorem TExt.append (E X : TypeEnv) : TExt E (E ++ X) := fun k tag ci h => by
  rw [find?_append, h]; rfl

/-- A definition of a type after the types `E` defines it after more
types `X`, below them, of other tags, with the same layout. -/
theorem define_append {dm : DataModel} {E X E1 : TypeEnv} {d : CompositeDef}
    (h : TypeEnv.define dm E d = some E1) (hn : X.find? d.kind d.tag = none) :
    TypeEnv.define dm (E ++ X) d = some (E1 ++ X) := by
  unfold TypeEnv.define at h ⊢
  split at h
  · cases h
  rename_i h0
  have h0' : ((E ++ X).find? d.kind d.tag).isSome = false := by
    rw [find?_append]; simp only [Bool.not_eq_true] at h0
    rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h0
    rw [h0, hn]; rfl
  simp only [h0', Bool.false_eq_true, ↓reduceIte]
  split at h
  · cases h
  rename_i h1
  simp only [h1]
  split at h
  · cases h
  rename_i h2
  simp only [h2]
  split at h
  · cases h
  rename_i h3
  simp only [h3]
  split at h
  · split at h
    · cases h
    rename_i r hr
    rw [structOffsets_ext (TExt.append E X) _ _ _ hr]
    cases h
    rfl
  · split at h
    · cases h
    rename_i r hr
    rw [unionSizeAlign_ext (TExt.append E X) _ hr]
    cases h
    rfl

/-- Definitions after the types `E0` define the same types after more
types `X`, below them, of other tags. -/
theorem defineAll_append_base {dm : DataModel} (X : TypeEnv) :
    ∀ (ds : List CompositeDef) (E0 E : TypeEnv), defineAll dm ds E0 = some E →
      (∀ d ∈ ds, X.find? d.kind d.tag = none) → defineAll dm ds (E0 ++ X) = some (E ++ X)
  | [], E0, E, h, _ => by cases h; rfl
  | d :: ds, E0, E, h, hX => by
    simp only [defineAll, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨E1, h1, h2⟩ := h
    exact ⟨E1 ++ X, define_append h1 (hX d List.mem_cons_self),
      defineAll_append_base X ds E1 E h2 (fun d' hd' => hX d' (List.mem_cons_of_mem _ hd'))⟩

end safecc.Front.Sem
