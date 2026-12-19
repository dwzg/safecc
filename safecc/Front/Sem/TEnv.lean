-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Interp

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

/-- The tags the implementation gives its own structure types, which
stand for types of several translation units (`Elab.renameTag`). No
identifier is one (§6.4.2.1p1). -/
def implTag (tag : String) : Bool := tag.startsWith ".args("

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
def coreMembers (ms : List (String × CType × Bool)) : List Member :=
  ms.map fun m => { name := m.1, ty := m.2.1 }

/-- The qualifiers the elaborator records of the members `ms` of the type
`(k, tag)`, the last first: the `const` members (§6.7.3). -/
def memberQs (k : CompositeKind) (tag : String) (ms : List (String × CType × Bool)) :
    List ((CompositeKind × String × String) × Bool × Bool) :=
  (ms.filterMap fun m => if m.2.2 then some ((k, tag, m.1), true, false) else none).reverse

theorem memberQs_snoc (k : CompositeKind) (tag : String) (pms : List (String × CType × Bool))
    (y : String) (ty : CType) (cq : Bool) :
    memberQs k tag (pms ++ [(y, ty, cq)]) =
      (if cq then [((k, tag, y), true, false)] else []) ++ memberQs k tag pms := by
  cases cq <;> simp [memberQs]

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

end safecc.Front.Sem
