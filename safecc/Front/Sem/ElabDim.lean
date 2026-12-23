-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabPEff
import safecc.Front.Sem.ElabPStmt

/-!
# The elaborator on arrays of unknown size

An array of unknown size is completed by its initializer (§6.7.9p22).
The elaborator reads the initializer of the incomplete array type,
taking as many elements as the list has (`Elab.initList`), and gives
the array the number of elements up to the last one it initializes
(`Elab.completeArray`). The surface semantics gives it the size of
`ldim`. They agree (`initObject_unknown`): the elaborator's leaves are
the surface semantics' for the completed type, and its number of
elements is the size `ldim` gives.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env} {K : Nat}

/-- The leaves of a string literal for an array of unknown size are
those for an array of its length and its null character (§6.7.9p14). -/
theorem stringLeaves_unknown (e : IntKind) (off : Nat) (lv : Expr) (vs : List Nat) :
    stringLeaves e 0 off lv vs = stringLeaves e (vs.length + 1) off lv vs := by
  unfold stringLeaves
  funext s
  simp [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind, pure,
    StateT.pure, Except.pure, show ¬ (vs.length + 1 < vs.length) by omega]

theorem stringLeaves_used {e : IntKind} {n off : Nat} {lv : Expr} {vs : List Nat}
    {s s' : Elab.St} {r : List Leaf × Nat} (h : stringLeaves e n off lv vs s = .ok (r, s')) :
    r.2 = (if n == 0 || vs.length < n then vs ++ [0] else vs).length := by
  unfold stringLeaves at h
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind, pure,
    Except.pure] at h
  split at h
  · exact absurd h err_bind_ok
  · simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]

/-- The elaborator reads the list for an array of unknown size as the
surface semantics reads it for the array that `ldim` completes, of `N`
elements, with as many elements as the list has (§6.7.9p22). -/
theorem initList_unknown (hs : PSane dm) (hc : ctx.dm = dm) {lv0 : Expr} {e : CType}
    {n M N : Nat} (hK : n ≤ K) {items : List Ast.InitItem} {s s' : Elab.St}
    {q : List Leaf × List Ast.InitItem × Nat} {sls : List LLeaf} (ha : PAgrees dm σ s ctx env)
    (hag : laggOk dm σ.tags (M + 1) (.array e N) = true)
    (hsl : llist dm σ.ecs σ.tags σ.bits (lok dm σ) (n + 1) (.array e N) 0 [] items true true = some (sls, []))
    (hN : lspan 0 sls = N)
    (h : initList (n + 1) (.array e 0) 0 lv0 items true true s = .ok (q, s')) :
    q.2.1 = [] ∧ Leaves dm σ ctx env K lv0 s q.1 sls s' ∧ q.2.2 = N := by
  simp only [llist, lcount] at hsl
  rw [initList.eq_def] at h
  simp only [fieldCount, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind,
    isIncompleteArray] at h
  rw [initItems_len 0 N] at h
  obtain ⟨e1, ls, e2, L, U⟩ := (flat_claims (σ := σ) hs hc (elabBelow hs hc K) lv0 n hK).2.2 n (Nat.le_refl n) M (.array e N) 0 lv0
    [] items true true 0 0 0 N true [] s s' q sls [] ha hag LvAt.nil (by simp [lcount])
    (.inr ⟨rfl, rfl, e, N, rfl⟩) hsl h
  refine ⟨e1, by rw [e2, List.nil_append]; exact L, ?_⟩
  rw [U ⟨e, N, rfl⟩]
  simpa using hN

/-- What the elaborator reads from the initializer of an array of unknown
size, a list or a string literal in braces (§6.7.9p14, p16, `unbraceAt`):
the leaves of the surface semantics for the array of `N` elements, and
that number of elements, when the leaves span `N` (§6.7.9p22). -/
theorem initObject_unknown (hs : PSane dm) (hc : ctx.dm = dm) {lv0 : Expr} {e : CType}
    {n M N : Nat} (hK : n ≤ K) {items : List Ast.InitItem} {b : Bool} {s s' : Elab.St} {r : List Leaf × Nat}
    {sls : List LLeaf} (ha : PAgrees dm σ s ctx env)
    (hag : laggOk dm σ.tags (M + 1) (.array e N) = true)
    (hsl : lobj dm σ.ecs σ.tags σ.bits (lok dm σ) (n + 1) (.array e N) 0 [] (.list items b) = some sls)
    (hN : lspan 0 sls = N)
    (hstr : ∀ k len x k' vs, lstrOf (.array e N) (.list items b) = some (k, len, x, k', vs) →
      vs.length < N)
    (h : initObject (n + 1) (.array e 0) 0 lv0 (.list items b) s = .ok (r, s')) :
    r.2 = N ∧ Leaves dm σ ctx env K lv0 s r.1 sls s' := by
  rcases hso : lstrOf (.array e N) (.list items b) with _ | ⟨k, len, x, k', vs⟩
  case some =>
    -- a string literal in braces (§6.7.9p14)
    have hlt := hstr _ _ _ _ _ hso
    obtain ⟨he, hi, hx⟩ := lstrOf_some hso
    injection he with he1 he2
    subst he1 he2
    rcases hi with hi | ⟨b', hi⟩
    · cases hi
    injection hi with hi1 hi2
    subst hi1 hi2
    simp only [lobj, hso] at hsl
    split at hsl
    · rename_i hfit
      have hN2 := lspan_chars hsl
      simp only [List.length_nil] at hN2
      have hle : vs.length ≤ N := by
        unfold lchars at hsl; split at hsl
        · cases hsl
        · omega
      rw [initObject.eq_def] at h
      dsimp only at h
      rw [asString_eq, hx] at h
      have h := get_bind_ok h
      split at h
      · have : N = vs.length + 1 := by
          rw [hN2, ite_eq_left hlt] at hN; simp at hN; omega
        subst this
        rw [stringLeaves_unknown] at h
        refine ⟨by rw [stringLeaves_used h]; simp,
          stringLeaves_ok (k := k') (x := x) hs hc ha hag LvAt.nil ?_ h⟩
        rw [ite_eq_left hfit]
        exact hsl
      · exact absurd h err_ok
    · cases hsl
  -- a list (§6.7.9p16, p17)
  simp only [lobj, hso] at hsl
  split at hsl
  · cases hsl
  split at hsl
  rotate_left
  · cases hsl
  rename_i ls' hl
  simp only [Option.some.injEq] at hsl
  subst hsl
  have key : ∀ q s1, initList n (.array e 0) 0 lv0 items true true s = .ok (q, s1) →
      q.2.1 = [] ∧ Leaves dm σ ctx env K lv0 s q.1 ls' s1 ∧ q.2.2 = N := by
    intro q s1 hq
    cases n with
    | zero => rw [initList.eq_def] at hq; exact absurd hq err_ok
    | succ n => exact initList_unknown hs hc (by omega) ha hag hl hN hq
  have hso0 : lstrOf (.array e 0) (.list items b) = none := lstrOf_len hso
  rw [initObject.eq_def] at h
  generalize ht0 : CType.array e 0 = t0 at h hso0
  generalize hi0 : Ast.Init.list items b = i0 at h hso0
  dsimp only at h
  split at h
  all_goals first
    | (cases hi0; done)
    | (cases ht0; done)
    | (simp at hi0; done)
    | skip
  case h_2 =>
    injection ht0 with he1 he2
    subst he1 he2
    injection hi0 with hi1 hi2
    subst hi1 hi2
    rename_i x' b'
    have hx : asString x' = none := by
      rw [asString_eq]; simpa [lstrOf] using hso0
    simp only [hx, bind, StateT.bind, Except.bind] at h
    split at h
    · cases h
    rename_i a ha'
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, k2, k3⟩ := key _ _ ha'
    exact ⟨k3, k2⟩
  case h_5 =>
    injection ht0 with he1 he2
    subst he1 he2
    injection hi0 with hi1 hi2
    subst hi1 hi2
    simp only [bind, StateT.bind, Except.bind] at h
    split at h
    · cases h
    rename_i a ha'
    obtain ⟨k1, k2, k3⟩ := key _ _ ha'
    simp only [k1, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure,
      StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨k3, k2⟩
  all_goals subst ht0
  all_goals exfalso
  all_goals rename_i hn _
  all_goals exact hn _ _ rfl

/-- The stores of an initializer depend on the declared type only through
the type it completes (§6.7.9p22). -/
theorem autoStores_arr {e : CType} {c' : Qual} {lv : Expr} {leaves : List Leaf} {N : Nat}
    (hN : N ≠ 0) :
    autoStores { ty := .array e 0, const := c'.const, volatile := c'.volatile } lv leaves N =
      autoStores { ty := .array e N, const := c'.const, volatile := c'.volatile } lv leaves N := by
  have : completeArray (.array e N) N = .array e N := by
    unfold completeArray; split
    · rename_i h; cases h; exact absurd rfl hN
    · rfl
  unfold autoStores
  rw [show completeArray (.array e 0) N = .array e N from rfl, this]

/-- `isFunc` of a declared type of the fragment. -/
theorem isFunc_ldirect {ec : String → Option Int} {t0 t : CType} {c0 : Qual} {ptrs : List (List String)}
    {dd : Ast.DirectDecl} {x : String} (h0 : isFunc t0 = false)
    (h : ldirect (lsize dm ec) (ptrDecl (t0, c0) ptrs).1 dd = some (x, t)) : isFunc t = false := by
  rcases ldirect_cases dd h with ⟨-, rfl⟩ | ⟨e, n, rfl⟩
  · cases ptrs with
    | nil => exact h0
    | cons q qs =>
      have : ∀ (qs : List (List String)) (u : CType) (c b : Qual),
          isFunc (ptrDecl (.pointer { const := c.const, volatile := c.volatile } u, b) qs).1 = false := by
        intro qs
        induction qs with
        | nil => intro _ _ _; rfl
        | cons q' qs ih => intro u c b; exact ih _ _ _
      exact this qs t0 c0 _
  · rfl

/-- What the elaborator reads from the initializer list of an object of
the declared type `t`, which the initializer completes to the type `T`
(`ldim`, §6.7.9p22; `T` is `t` unless `t` is an array of unknown size,
§6.7.6.2p4): the leaves of the surface semantics for `T`, and the type
`completeArray` completes `t` to is `T`. -/
theorem initObject_ldim (hs : PSane dm) (hc : ctx.dm = dm) {lv0 : Expr} {t T : CType}
    {items : List Ast.InitItem} {b : Bool} {i0 : Ast.Init} {s s' : Elab.St}
    {r : List Leaf × Nat} {sls : List LLeaf} (ha : PAgrees dm σ s ctx env)
    (hT : ldim dm σ.ecs σ.tags σ.bits t (some (.list items b)) = T)
    (hag : laggOk dm σ.tags lfuel T = true)
    (hagg : (∃ e len, T = .array e len) ∨ (∃ k tag, T = .composite k tag))
    (hsl : lobj dm σ.ecs σ.tags σ.bits (lok dm σ) lfuel T 0 [] (.list items b) = some sls)
    (hw : lwholeOk T sls = true) (hi : unbraceAt t i0 = .list items b)
    (h : initObject fuel t 0 lv0 i0 s = .ok (r, s')) :
    Leaves dm σ ctx env fuel lv0 s r.1 sls s' ∧ completeArray t r.2 = T := by
  have hTt := ldim_ne (dm := dm) (ec := σ.ecs) (E := σ.tags) (B := σ.bits) (some (.list items b)) (t := t)
  -- the declared type: as `T`, or an array of unknown size (§6.7.6.2p4)
  have hcase : (t = T ∧ ∀ e, t ≠ .array e 0) ∨ ∃ e N, t = .array e 0 ∧ T = .array e N := by
    by_cases ht : ∀ e, t ≠ .array e 0
    · exact .inl ⟨hT ▸ (hTt ht).symm, ht⟩
    · obtain ⟨e, rfl⟩ : ∃ e, t = .array e 0 :=
        Classical.byContradiction fun hc' => ht fun e he => hc' ⟨e, he⟩
      rcases hagg with ⟨e', N, rfl⟩ | ⟨k, tag, rfl⟩
      · refine .inr ⟨e, N, rfl, ?_⟩
        simp only [ldim] at hT
        split at hT <;> (injection hT with h1 _; rw [h1])
      · exfalso
        simp only [ldim] at hT
        split at hT <;> cases hT
  have hagt : (∃ e len, t = .array e len) ∨ (∃ k tag, t = .composite k tag) := by
    rcases hcase with ⟨rfl, -⟩ | ⟨e, N, rfl, -⟩
    · exact hagg
    · exact .inl ⟨_, _, rfl⟩
  replace h := initObject_ub hagt hi h
  rcases hcase with ⟨rfl, hne'⟩ | ⟨e, N, rfl, rfl⟩
  · refine ⟨(flat_claims hs hc (elabBelow hs hc fuel) lv0 fuel (Nat.le_refl _)).1 lfuel (Nat.le_refl _) lfuel t 0 lv0 [] _ _ _ _ sls ha hag LvAt.nil hsl h,
      ?_⟩
    cases t with
    | array e n =>
      cases n with
      | zero => exact absurd rfl (hne' e)
      | succ n => rfl
    | _ => rfl
  · obtain ⟨hN0, hNl⟩ := laggOk_arr (M := 99999) hag
    obtain ⟨hsp, hstr⟩ := ldim_span hN0 hNl hsl hw hT
    obtain ⟨hu, hL⟩ := initObject_unknown (K := fuel) (n := 99999) (M := 99999) hs hc (by decide) ha hag hsl hsp hstr h
    exact ⟨hL, by rw [hu]; rfl⟩

end safecc.Front.Sem
