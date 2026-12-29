-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabConst
import safecc.Front.Sem.ElabPtr

/-!
# The generic association that the elaborator takes (§6.5.1.1p2, p3)

The elaborator reads the type names of the associations of a generic selection
(`Elab.genTypes`) and takes the one that fits the type of the controlling expression
(`Elab.genSel`). Here: that is the one that the surface semantics takes (`genIx`).
`safecc.Front.Sem.ElabSize` uses it for generic selections in constant expressions, and
`safecc.Front.Sem.ElabGeneric` for the others.
-/

namespace safecc.Front.Sem

open safecc.C safecc.Front.Elab

variable {dm : DataModel} {σ : PEnv}

theorem genOk_names {as : List Ast.GenericAssoc} (h : genOk σ as = true) : genNames σ as = true := by
  simp only [genOk, Bool.and_eq_true] at h
  exact h.1

mutual
/-- Two types of which each is `void`, an object type or a function type of the
fragment are compatible only if they are the same (§6.2.7p1). -/
theorem compatible_eq {E : TypeEnv} : ∀ {t u : CType}, (t = .void ∨ objTy E t = true ∨ fnTy E t = true) →
    (u = .void ∨ objTy E u = true ∨ fnTy E u = true) → (compatible t u = true ↔ t = u)
  | .array a n, u, ht, hu => by
    have ha : n ≠ 0 ∧ objTy E a = true := by simpa [objTy, fnTy] using ht
    cases u with
    | array b m =>
      have hb : m ≠ 0 ∧ objTy E b = true := by simpa [objTy, fnTy] using hu
      have := compatible_eq (.inr (.inl ha.2)) (.inr (.inl hb.2))
      simp [compatible, this, ha.1, hb.1, and_comm]
    | _ => simp [compatible]
  | .pointer q a, u, ht, hu => by
    have key : ∀ {q : Quals} {a : CType}, (.pointer q a = CType.void ∨ objTy E (.pointer q a) = true ∨
        fnTy E (.pointer q a) = true) → (a = .void ∨ objTy E a = true ∨ fnTy E a = true) := by
      intro q a h
      simp only [reduceCtorEq, objTy, fnTy, false_or, Bool.false_eq_true, or_false, Bool.or_eq_true, beq_iff_eq,
        Bool.and_eq_true] at h
      rcases h with (h | h) | ⟨-, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    cases u with
    | pointer r b => simp [compatible, compatible_eq (key ht) (key hu)]
    | _ => simp [compatible]
  | .function r ps v, u, ht, hu => by
    have key : ∀ {r : CType} {ps : List CType} {v : Bool}, (.function r ps v = CType.void ∨
        objTy E (.function r ps v) = true ∨ fnTy E (.function r ps v) = true) →
        v = false ∧ (r = .void ∨ objTy E r = true ∨ fnTy E r = true) ∧ parTys E ps = true := by
      intro r ps v h
      simp only [reduceCtorEq, objTy, Bool.false_eq_true, false_or] at h
      obtain ⟨r', ps', e, -, hr, hp⟩ := fnTy_fun h
      cases e
      exact ⟨rfl, hr.imp id fun h => .inl h.2, hp⟩
    obtain ⟨rfl, hr, hp⟩ := key ht
    cases u with
    | function r' ps' v' =>
      obtain ⟨rfl, hr', hp'⟩ := key hu
      simp [compatible, compatible_eq hr hr', compatibles_eq hp hp']
    | _ => simp [compatible]
  | .void, u, _, _ | .int _, u, _, _ | .float _, u, _, _ | .composite .., u, _, _ => by
    cases u <;> simp [compatible]

theorem compatibles_eq {E : TypeEnv} : ∀ {ts us : List CType}, parTys E ts = true → parTys E us = true →
    (compatibles ts us = true ↔ ts = us)
  | [], [], _, _ => by simp [compatibles]
  | t :: ts, u :: us, ht, hu => by
    simp only [parTys, Bool.and_eq_true] at ht hu
    simp [compatibles, compatible_eq (.inr (.inl ht.1.2)) (.inr (.inl hu.1.2)), compatibles_eq ht.2 hu.2]
  | [], _ :: _, _, _ | _ :: _, [], _, _ => by simp [compatibles]
end

/-- The type that the elaborator has for a generic association, one of those that
`genNames` takes. -/
def genTy (σ : PEnv) : Ast.GenericAssoc → Option QType
  | .mk (some tn) _ =>
    match ltyNameQ σ.stags σ.tds tn with
    | some (t, c) => some { ty := t, const := c.const, volatile := c.volatile }
    | none => some { ty := .void }
  | .mk none _ => none

theorem genTypes_ok {n : Nat} {s s' : Elab.St}
    (hst : ∀ tg k c, σ.stags tg = some (k, c) →
      s.tags.findSome? (·.lookup tg) = some { isEnum := false, kind := k, core := c })
    (htd : TdOk σ.tds s.ids) :
    ∀ {as : List Ast.GenericAssoc} {ts r : List (Option QType)}, genNames σ as = true →
      genTypes (elabTypeName n) as ts s = .ok (r, s') → s' = s ∧ r = ts ++ as.map (genTy σ)
  | [], ts, r, _, h => by
    unfold genTypes at h
    cases h; simp
  | .mk (some tn) e :: as, ts, r, ho, h => by
    simp only [genNames, List.all_cons, Bool.and_eq_true] at ho
    obtain ⟨h1, ho⟩ := ho
    rcases hq : ltyNameQ σ.stags σ.tds tn with _ | ⟨t, c⟩ <;> simp only [hq, Bool.false_eq_true] at h1
    unfold genTypes at h
    el_simp at h
    rcases h2 : elabTypeName n tn s with _ | ⟨qt, s1⟩ <;> simp only [h2, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := elabTypeName_ltyNameQ hst htd hq h2
    simp only [isComplete] at h
    el_simp at h
    obtain ⟨-, h⟩ := ite_err_ok h
    obtain ⟨-, h⟩ := ite_err_ok h
    obtain ⟨rfl, rfl⟩ := genTypes_ok hst htd ho h
    simp [genTy, hq]
  | .mk none e :: as, ts, r, ho, h => by
    simp only [genNames, List.all_cons, Bool.and_eq_true] at ho
    unfold genTypes at h
    obtain ⟨-, h⟩ := ite_err_ok h
    obtain ⟨rfl, rfl⟩ := genTypes_ok hst htd ho.2 h
    simp [genTy]

/-- The elaborator takes the association that the surface semantics takes
(§6.5.1.1p3). -/
theorem genSel_eq {ct : CType} (hc : objTy σ.tags ct = true) {as : List Ast.GenericAssoc} (ho : genNames σ as = true) :
    genSel ct (as.map (genTy σ)) = genIx σ ct as := by
  have h1 : ∀ a ∈ as, (match genTy σ a with
      | some t => !t.const && !t.volatile && compatible t.ty ct
      | none => false) = (match a with
      | .mk (some tn) _ => ltyNameQ σ.stags σ.tds tn == some (ct, ({} : Qual))
      | .mk none _ => false) := by
    intro a ha
    have hk := List.all_eq_true.1 ho a ha
    obtain ⟨tn, e⟩ := a
    cases tn with
    | none => rfl
    | some tn =>
      simp only at hk ⊢
      rcases hq : ltyNameQ σ.stags σ.tds tn with _ | ⟨t, qc, qv⟩ <;> simp only [hq, Bool.false_eq_true] at hk
      have := compatible_eq (.inr (.inl hk)) (.inr (.inl hc))
      simp only [genTy, hq]
      rw [Bool.eq_iff_iff]
      cases qc <;> cases qv <;> simp [this]
  have h2 : ∀ a ∈ as, (genTy σ a).isNone = (match a with
      | .mk (some _) _ => false
      | .mk none _ => true) := by
    intro a _
    obtain ⟨tn, e⟩ := a
    cases tn with
    | none => rfl
    | some tn => simp only [genTy]; split <;> rfl
  have key : ∀ {p : Option QType → Bool} {q : Ast.GenericAssoc → Bool} {l : List Ast.GenericAssoc},
      (∀ a ∈ l, p (genTy σ a) = q a) → (l.map (genTy σ)).findIdx? p = l.findIdx? q := by
    intro p q l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.findIdx?_cons, h a List.mem_cons_self,
        ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
  unfold genSel genIx
  rw [key h1, key h2]
  split
  · rename_i h; exact (congrArg (fun o => Option.or o _) h).symm
  · rename_i h; exact ((congrArg (fun o => Option.or o _) h).trans (Option.none_or ..)).symm

/-- The expressions of associations that are not taken, if the elaborator leaves its
state as it is for each. -/
theorem genDrop_same {ex : Ast.Expr → E EV} :
    ∀ {as : List Ast.GenericAssoc} {s s' : Elab.St} {u : Unit},
      (∀ tn e, Ast.GenericAssoc.mk tn e ∈ as → ∀ v s1, ex e s = .ok (v, s1) → s1 = s) →
      genDrop ex as s = .ok (u, s') → s' = s
  | [], s, s', _, _, h => by unfold genDrop at h; cases h; rfl
  | .mk tn e :: as, s, s', _, H, h => by
    unfold genDrop at h
    el_simp at h
    rcases h2 : ex e s with _ | ⟨v, s2⟩ <;> simp only [h2, reduceCtorEq] at h
    obtain rfl := H tn e List.mem_cons_self v s2 h2
    simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at h
    el_simp at h
    exact genDrop_same (fun tn e he => H tn e (List.mem_cons_of_mem _ he)) h

/-- The expression of the association that is taken, if the elaborator leaves its state
as it is for each. -/
theorem genValue_same {ex : Ast.Expr → E EV} {e : Ast.Expr} {tn : Option Ast.TypeName} :
    ∀ {as : List Ast.GenericAssoc} {i : Nat} {s s' : Elab.St} {v : EV},
      (∀ tn e, Ast.GenericAssoc.mk tn e ∈ as → ∀ v s1, ex e s = .ok (v, s1) → s1 = s) →
      as[i]? = some (.mk tn e) → genValue ex as i s = .ok (v, s') → s' = s ∧ ex e s = .ok (v, s)
  | [], _, _, _, _, _, hi, _ => by simp at hi
  | .mk tn' e' :: as, 0, s, s', v, H, hi, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Ast.GenericAssoc.mk.injEq] at hi
    obtain ⟨-, rfl⟩ := hi
    unfold genValue at h
    obtain ⟨⟨v1, s1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨⟨_, s2⟩, h2, h⟩ := bind_ok.1 h
    cases h
    obtain rfl := H tn' e' List.mem_cons_self _ _ h1
    exact ⟨genDrop_same (fun tn e he => H tn e (List.mem_cons_of_mem _ he)) h2, h1⟩
  | .mk tn' e' :: as, i + 1, s, s', v, H, hi, h => by
    simp only [List.getElem?_cons_succ] at hi
    unfold genValue at h
    obtain ⟨⟨_, s1⟩, h1, h2⟩ := bind_ok.1 h
    obtain rfl := genDrop_same (fun tn e he => H tn e (by simp at he; simp [he])) h1
    exact genValue_same (fun tn e he => H tn e (List.mem_cons_of_mem _ he)) hi h2

end safecc.Front.Sem
