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

end safecc.Front.Sem
