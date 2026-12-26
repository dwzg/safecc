-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabPure
import safecc.Front.Sem.ElabGenTy

/-!
# The elaborator on generic selections (§6.5.1.1)

The elaborator reads the type names of the associations (`Elab.genTypes`), takes
the association that fits the type of the controlling expression (`Elab.genSel`),
and elaborates the expressions of all of them, of which it keeps one
(`Elab.genValue`). Here: that is the association that the surface semantics takes
(`genIx`), and what the elaborator gives for its expression is what it gives for
the selection. `elab_peff` (`safecc.Front.Sem.ElabPEff`) uses `elab_generic`.
-/

namespace safecc.Front.Sem

open safecc.C safecc.Front.Elab

variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}

/-- What the elaborator gives for every expression, for the fuel `n`
(`elab_peff`). -/
abbrev ElabAt (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (n : Nat) : Prop :=
  ∀ (e : Ast.Expr) {s : Elab.St} {c : Cl} {v : EV} {s' : Elab.St}, PAgrees dm σ s ctx env →
    qty dm σ e = some c → elabExpr n e s = .ok (v, s') → QResB dm σ ctx env e s v s' c

theorem genDrop_ok {n : Nat} (ih : ElabAt dm σ ctx env n) :
    ∀ {as : List Ast.GenericAssoc} {s s' : Elab.St} {u : Unit}, PAgrees dm σ s ctx env →
      (qtyGen dm σ as).all (·.2.isSome) = true → genDrop (elabExpr n) as s = .ok (u, s') → PKeeps s s'
  | [], s, s', _, _, _, h => by unfold genDrop at h; cases h; exact PKeeps.refl _
  | .mk tn e :: as, s, s', _, ha, hq, h => by
    simp only [qtyGen, List.all_cons, Bool.and_eq_true] at hq
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hq.1
    unfold genDrop at h
    el_simp at h
    rcases h2 : elabExpr n e s with _ | ⟨v, s2⟩ <;> simp only [h2, reduceCtorEq] at h
    simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at h
    el_simp at h
    have k := (ih e ha hc h2).pkeeps.restore
    exact k.trans (genDrop_ok ih (ha.keep k) hq.2 h)

theorem genValue_ok {n : Nat} (ih : ElabAt dm σ ctx env n) {e : Ast.Expr} {c : Cl} :
    ∀ {as : List Ast.GenericAssoc} {i : Nat} {s s' : Elab.St} {v : EV}, PAgrees dm σ s ctx env →
      (qtyGen dm σ as).all (·.2.isSome) = true → (qtyGen dm σ as)[i]? = some (e, some c) →
      genValue (elabExpr n) as i s = .ok (v, s') →
      (∀ m, qrunGen dm σ m as i = qrun dm σ m e) ∧
        ∃ s1 s2, PKeeps s s1 ∧ QResB dm σ ctx env e s1 v s2 c ∧ PKeeps s2 s'
  | [], _, _, _, _, _, _, hi, _ => by simp [qtyGen] at hi
  | .mk tn e' :: as, 0, s, s', v, ha, hq, hi, h => by
    simp only [qtyGen, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, hc⟩ := hi
    simp only [qtyGen, List.all_cons, Bool.and_eq_true] at hq
    unfold genValue at h
    obtain ⟨⟨v1, s1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨⟨_, s2⟩, h2, h⟩ := bind_ok.1 h
    cases h
    have hr := ih e' ha hc h1
    exact ⟨fun m => by rw [qrunGen], s, s1, PKeeps.refl _, hr, genDrop_ok ih (ha.keep hr.pkeeps) hq.2 h2⟩
  | .mk tn e' :: as, i + 1, s, s', v, ha, hq, hi, h => by
    simp only [qtyGen, List.getElem?_cons_succ] at hi
    simp only [qtyGen, List.all_cons, Bool.and_eq_true] at hq
    unfold genValue at h
    obtain ⟨⟨_, s1⟩, h1, h⟩ := bind_ok.1 h
    have k1 := genDrop_ok ih ha (by simpa [qtyGen] using hq.1) h1
    obtain ⟨hm, s2, s3, k2, hr, k3⟩ := genValue_ok ih (ha.keep k1) hq.2 hi h
    exact ⟨fun m => by rw [qrunGen]; exact hm m, s2, s3, k1.trans k2, hr, k3⟩

/-- What the elaborator gives for the expression of the association that is taken
is what it gives for the generic selection (§6.5.1.1p4). -/
theorem QResB.generic {e c0 : Ast.Expr} {as : List Ast.GenericAssoc} {c : Cl} {v : EV} {s s1 s2 s' : Elab.St}
    (h : QResB dm σ ctx env e s1 v s2 c) (hv : genVal e c = true) (k1 : PKeeps s s1) (k2 : PKeeps s2 s')
    (hq : ∀ m, qrun dm σ m (.generic c0 as) = qrun dm σ m e) :
    QResB dm σ ctx env (.generic c0 as) s v s' c := by
  have hq' : (fun m => qrun dm σ m (.generic c0 as)) = fun m => qrun dm σ m e := funext hq
  rcases h with h | ⟨hb, k, rfl, -⟩ | ⟨-, t, rfl, k, h1, h2, h3⟩
  · cases c with
    | lv t q =>
      obtain ⟨k, h⟩ := h
      exact .inl ⟨k1.trans (k.trans k2), by rw [hq']; exact h⟩
    | rv t =>
      obtain ⟨k, h1, h2, h3, h4, h5⟩ := h
      refine .inl ⟨k1.trans (k.trans k2), h1, h2, ?_, h4, by rw [hq']; exact h5⟩
      simp only [NVOk, Bool.and_eq_true] at h3 ⊢
      refine ⟨?_, ?_⟩
      · cases hn : v.nullVoid with
        | false => rfl
        | true =>
          rw [hn, h4] at h3
          simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h3
          obtain ⟨⟨⟨rfl, -⟩, hc⟩, -⟩ := h3
          simp [genVal, hc] at hv
      · unfold aggOk
        rw [h4]
        cases t <;> first | rfl | simp [genVal] at hv
  · simp [genVal, genBit, hb] at hv
  · exact .inr (.inr ⟨by simp [derefE], t, rfl, k1.trans (k.trans k2), h1, h2, by rw [hq']; exact h3⟩)

/-- **The elaborator on a generic selection** (§6.5.1.1). -/
theorem elab_generic {n : Nat} (ih : ElabAt dm σ ctx env n) {c0 : Ast.Expr}
    {as : List Ast.GenericAssoc} {s : Elab.St} {c : Cl} {v : EV} {s' : Elab.St} (ha : PAgrees dm σ s ctx env)
    (ht : qty dm σ (.generic c0 as) = some c) (he : elabExpr (n + 1) (.generic c0 as) s = .ok (v, s')) :
    QResB dm σ ctx env (.generic c0 as) s v s' c := by
  simp only [qty] at ht
  split at ht
  rotate_left
  · cases ht
  rename_i cc hcc
  split at ht
  rotate_left
  · cases ht
  rename_i hok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨hbit, hok⟩, hall⟩ := hok
  replace hok := genOk_names hok
  split at ht
  rotate_left
  · cases ht
  rename_i e ce hsel
  split at ht
  rotate_left
  · cases ht
  rename_i hval
  cases ht
  obtain ⟨i, hi, hsel⟩ := Option.bind_eq_some_iff.1 hsel
  rw [elabExpr] at he
  obtain ⟨⟨cv, sc⟩, h1, he⟩ := bind_ok.1 he
  have hr := ih c0 ha hcc h1
  have k := hr.pkeeps.restore
  have hwf := qty_wf c0 hcc
  -- the type of the controlling expression
  have hct : genCtl cv = cc.vt := by
    unfold genCtl
    rcases hr with hr | ⟨hb, k, rfl, -⟩ | ⟨-, t, rfl, -, h1, h2, -⟩
    · cases cc with
      | lv t q =>
        obtain ⟨-, h1, -, h3, h4, h5, h6, -⟩ := hr
        rw [h1, h3, h4, h5, h6]
        cases t <;> rfl
      | rv t =>
        obtain ⟨-, h1, h2, -, h4, -⟩ := hr
        rw [h1, h2, h4]
        rfl
    · simp [genBit, hb] at hbit
    · rw [h1, h2]; rfl
  have hot : objTy σ.tags cc.vt = true := hwf.vt
  dsimp only at he
  rw [hct] at he
  obtain ⟨⟨ts, s3⟩, h3, he⟩ := bind_ok.1 he
  have ha2 := ha.keep k
  obtain ⟨rfl, rfl⟩ := genTypes_ok ha2.stag ha2.tdef hok h3
  dsimp only at he
  rw [List.nil_append, genSel_eq hot hok, hi] at he
  obtain ⟨hm, s4, s5, k4, hr4, k5⟩ := genValue_ok ih ha2 hall hsel he
  refine hr4.generic hval (k.trans k4) k5 fun m => ?_
  simp only [qrun, hcc, Option.bind_some, hi]
  exact hm m

end safecc.Front.Sem
