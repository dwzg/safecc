-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabPEff

/-!
# Integer constant expressions: the surface semantics and the elaborator

The surface semantics takes the integer constant expressions of the
fragment (§6.6p6) with `iceVal`, which gives their type and value, and
takes those with the value 0 for null pointer constants (`nullConst`,
§6.3.2.3p3). The elaborator folds constant expressions with
`Elab.constVal`: it takes an integer constant expression (`Elab.iceExpr`)
that it folds to 0 for a null pointer constant (`Elab.isNullConst`), and
the size of an array, a `case` label and the expression of
`_Static_assert` are what `Elab.elabICE` folds them to.

The theorems:
- `iceVal_run`: an integer constant expression of the surface semantics is
  a value of its type, which the evaluation (`qrun`) gives in every memory
  without changing it or modifying an object (§6.6p2, p11).
- `elab_iceVal`: the elaborator's core expression for it evaluates to that
  value (`elab_peff`).
- `elab_iceVal_const`: where the core expression designates no object and
  calls nothing (`closedConst`), the elaborator folds it to that value
  (`closed_const`).
- `ice_fold`: the elaborator folds every core integer constant expression
  that the core evaluates, to its value.
- `isNullConst_iceVal`: the elaborator's null pointer constants among the
  integer constant expressions are the surface semantics', and, where the
  core expression is an integer constant expression of the elaborator,
  the converse.
- `elabICE_iceVal`: `elabICE` gives the type and the value of `iceVal`.

All are refinements: they say nothing where the elaborator fails.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : PEnv}

/-- An evaluation that gives the integer `x`, leaves memory as it is and
modifies nothing: that of a constant expression (§6.6p2, p11). -/
def IceRun (r : Mem → Except Err (SV × Mem × BFoot)) (x : Int) : Prop :=
  ∀ m, ∃ fp : BFoot, fp.wr = [] ∧ r m = .ok (.int x, m, fp)

/-- The value of an integer constant expression is not converted (§6.3.2.1p2
converts only lvalues). -/
theorem IceRun.conv {e : Ast.Expr} (k : IntKind) {x : Int}
    (h : IceRun (fun m => qrun dm σ m e) x) :
    IceRun (fun m => qrun dm σ m e >>= qconv dm σ (some (.rv (.int k)))) x := by
  intro m
  obtain ⟨fp, hw, hr⟩ := h m
  refine ⟨{ fp with rd := [] ++ fp.rd }, hw, ?_⟩
  simp [hr, qconv, vjoin, lconv, rdOf, vrdOf, vrdMem, bind, Except.bind, pure, Except.pure, lift, Except.mapError]

/-- Nor does its use as a number change it. -/
theorem IceRun.num {r : Mem → Except Err (SV × Mem × BFoot)} {x : Int} (h : IceRun r x) : IceRun (qnum r) x := by
  intro m
  obtain ⟨fp, hw, hr⟩ := h m
  exact ⟨fp, hw, qnum_of hr rfl⟩

theorem IceRun.numFor {r : Mem → Except Err (SV × Mem × BFoot)} {x : Int} (h : IceRun r x) (k : IntKind) :
    IceRun (qnumFor k r) x := by
  unfold qnumFor
  split
  · exact h
  · exact h.num

theorem IceRun.convN {e : Ast.Expr} (k : IntKind) {x : Int}
    (h : IceRun (fun m => qrun dm σ m e) x) :
    IceRun (fun m => qrun dm σ m e >>= qconvN dm σ (some (.rv (.int k)))) x := by
  simpa only [qrun_qconvN] using (IceRun.conv k h).num

/-- An operator of one operand on a constant (`qmap`). -/
theorem IceRun.map {r : Mem → Except Err (SV × Mem × BFoot)} {g : Mem → SV → Except UB SV}
    {x y : Int} (h : IceRun r x) (hg : ∀ m, g m (.int x) = .ok (.int y)) :
    IceRun (qmap r g) y := by
  intro m
  obtain ⟨fp, hw, hr⟩ := h m
  refine ⟨fp, hw, ?_⟩
  unfold Sem.qmap
  rw [hr]
  simp [hg, bind, Except.bind, pure, Except.pure, lift, Except.mapError]

/-- An operator of two operands on constants (`qbin`): they modify
nothing, so they do not clash (§6.5p2). -/
theorem IceRun.bin {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} {g : Mem → SV → SV → Except UB SV}
    {x y z : Int} (h1 : IceRun r1 x) (h2 : IceRun r2 y)
    (hg : ∀ m, g m (.int x) (.int y) = .ok (.int z)) : IceRun (qbin r1 r2 g) z := by
  intro m
  obtain ⟨fp1, hw1, hr1⟩ := h1 m
  obtain ⟨fp2, hw2, hr2⟩ := h2 m
  refine ⟨fp1.union fp2, by simp [BFoot.union, hw1, hw2], ?_⟩
  unfold qbin
  rw [hr1]
  simp [hr2, hg, BFoot.clash, hw1, hw2, meets, bind, Except.bind, pure, Except.pure, lift,
    Except.mapError]

theorem toOption_map_some {α β : Type} {e : Except UB α} {f : α → β} {p : β} :
    Option.map f e.toOption = some p ↔ ∃ z, e = .ok z ∧ f z = p := by
  cases e <;> simp [Except.toOption]

/-- **The integer constant expressions of the surface semantics**
(§6.6p6, p11): an expression to which `iceVal` gives the type `k` and the
value `x` is a value of type `k` (`qty`) that evaluates (`qrun`), in every
memory, to `x`, without changing the memory or modifying an object
(§6.6p2). -/
theorem iceVal_run (hs : PSane dm) : ∀ (e : Ast.Expr) {k : IntKind} {x : Int}, iceVal dm σ e = some (k, x) →
    qty dm σ e = some (.rv (.int k)) ∧ IceRun (fun m => qrun dm σ m e) x
  | .const (.int v k'), k, x, h => by
    simp only [iceVal, iceValS] at h
    split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp [qty, *], fun m => ⟨{}, rfl, by simp [qrun, pure, Except.pure]⟩⟩
  | .const (.char v k'), k, x, h => by
    simp only [iceVal, iceValS] at h
    split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp [qty, *], fun m => ⟨{}, rfl, by simp [qrun, pure, Except.pure]⟩⟩
  | .ident y, k, x, h => by
    simp only [iceVal, iceValS] at h
    split at h
    · cases h
    rename_i hr
    cases hσ : σ.ids y with
    | none => simp [hσ, enumOf] at h
    | some d =>
      cases d <;> simp only [hσ, enumOf, reduceCtorEq] at h
      rename_i v
      split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp [qty, *], fun m => ⟨{}, rfl, by simp [qrun, hr, hσ, pure, Except.pure]⟩⟩
  | .paren e, k, x, h => by
    simp only [iceVal, iceValS] at h
    obtain ⟨h1, h2⟩ := iceVal_run hs e h
    exact ⟨by simp [qty, h1], fun m => by simpa [qrun] using h2 m⟩
  | .unary op e, k, x, h => by
    simp only [iceVal, iceValS] at h
    rcases he : iceValS dm σ (fun _ => none) (fun _ => none) (fun _ => none) e with _ | ⟨k0, x0⟩ <;> rw [he] at h
    · cases h
    obtain ⟨q1, r1⟩ := iceVal_run hs e he
    have r1' := IceRun.convN k0 r1
    have hamp : op ≠ "&" := by rintro rfl; simp at h
    have hst : op ≠ "*" := by rintro rfl; simp at h
    by_cases h1 : op = "+"
    · subst h1
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp [qty, q1, Cl.vt], ?_⟩
      simp only [qrun, hamp, hst, ↓reduceIte, q1, fltOf, Option.map_some, Cl.vt, Option.isSome_none,
        Bool.false_eq_true, and_false, String.reduceEq, qtest]
      exact r1'.map (fun m => by simp [kindOfCl, Cl.vt, SV.toInt, pure, Except.pure])
    by_cases h2 : op = "-"
    · subst h2
      simp only [↓reduceIte, h1, toOption_map_some] at h
      obtain ⟨z, hn, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp [qty, q1, Cl.vt], ?_⟩
      simp only [qrun, hamp, hst, ↓reduceIte, q1, fltOf, Option.map_some, Cl.vt, Option.isSome_none,
        Bool.false_eq_true, and_false, String.reduceEq, qtest]
      exact r1'.map (fun m => by simp [kindOfCl, Cl.vt, SV.toInt, hn, Functor.map, Except.map])
    by_cases h3 : op = "~"
    · subst h3
      simp only [↓reduceIte, h1, h2, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp [qty, q1, Cl.vt], ?_⟩
      simp only [qrun, hamp, hst, ↓reduceIte, q1, fltOf, Option.map_some, Cl.vt, Option.isSome_none,
        Bool.false_eq_true, and_false, String.reduceEq, qtest]
      exact r1'.map (fun m => by simp [kindOfCl, Cl.vt, SV.toInt, pure, Except.pure])
    by_cases h4 : op = "!"
    · subst h4
      simp only [↓reduceIte, h1, h2, h3, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp [qty, q1, Cl.vt], ?_⟩
      simp only [qrun, hamp, hst, ↓reduceIte, q1, fltOf, Option.map_some, Cl.vt, Option.isSome_none,
        Bool.false_eq_true, and_false, String.reduceEq, qtest]
      exact r1'.map (fun m => by simp [SV.toInt, pure, Except.pure])
    simp [h1, h2, h3, h4] at h
  | .cast tn e, k, x, h => by
    simp only [iceVal, iceValS] at h
    by_cases hfi : iceValS dm σ (fun _ => none) (fun _ => none) (fun _ => none) e = none ∧ (fltImm dm e).isSome
    · -- a floating constant
      obtain ⟨hie, hc⟩ := hfi
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hc
      rcases ht0 : ltyName σ.stags (fun _ => none) tn with _ | t <;> rw [hie, ht0, hc] at h
      · simp at h
      cases t <;> simp only [Option.map_none, reduceCtorEq] at h
      rename_i k1
      split at h
      rotate_left
      · cases h
      rename_i k2 x1 hcv
      cases h
      obtain ⟨sp, fk, b, rfl, -, hnl⟩ := fltImm_flt hc
      obtain ⟨rfl, hr⟩ := conv_flt_int hs.sane hcv
      have hf := fltImm_fcVal hc
      have ht : ltyName σ.stags σ.tds tn = some (.int k2) := ltyName_noTd ht0
      obtain ⟨h1, -, -, h4, -⟩ := fcVal_run (σ := σ) hs e hf
      refine ⟨by simp [qty, castCl, ht, h1, Cl.vt, CstV.ty], ?_⟩
      intro m
      refine ⟨{}, rfl, ?_⟩
      show qrun dm σ m (.cast tn e) = _
      rw [qrun_cast, castRun_flt ht (by rw [h1]; rfl) rfl]
      exact (fpConv_const hs (noStore_fpAt (.ofRun σ) hf) (fun _ => by simp) rfl
        (qnum_of (qval_rv h1 (h4 m)) (CstV.sv_num _)) hcv).1
    replace hfi : iceValS dm σ (fun _ => none) (fun _ => none) (fun _ => none) e = none → fltImm dm e = none := by
      intro hn
      cases hc : fltImm dm e with
      | none => rfl
      | some c => exact absurd ⟨hn, by rw [hc]; rfl⟩ hfi
    rcases he : iceValS dm σ (fun _ => none) (fun _ => none) (fun _ => none) e with _ | ⟨k0, x0⟩ <;>
      rcases ht0 : ltyName σ.stags (fun _ => none) tn with _ | t <;>
      (try rw [hfi he] at h) <;> rw [he, ht0] at h <;> try simp at h
    cases t <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    rename_i k1
    obtain ⟨rfl, rfl⟩ := h
    have ht : ltyName σ.stags σ.tds tn = some (.int k1) := ltyName_noTd ht0
    obtain ⟨q1, r1⟩ := iceVal_run hs e he
    refine ⟨by simp [qty, castCl, ht, q1, Cl.vt], ?_⟩
    have ht' : ltyName (σ.fpAt dm e).stags (σ.fpAt dm e).tds tn = some (.int k1) := ht
    simp only [qrun, castRun, ht', q1, Option.map_some, Cl.vt]
    exact ((IceRun.conv k0 r1).numFor k1).map (fun m => by simp [SV.conv, SV.toInt, pure, Except.pure])
  | .binary op a b, k, x, h => by
    simp only [iceVal, iceValS] at h
    rcases hea : iceValS dm σ (fun _ => none) (fun _ => none) (fun _ => none) a with _ | ⟨ka, xa⟩ <;> rcases heb : iceValS dm σ (fun _ => none) (fun _ => none) (fun _ => none) b with _ | ⟨kb, xb⟩ <;>
      rw [hea, heb] at h <;> simp only [reduceCtorEq] at h
    obtain ⟨qa, ra⟩ := iceVal_run hs a hea
    obtain ⟨qb, rb⟩ := iceVal_run hs b heb
    have ra' := IceRun.convN ka ra
    have rb' := IceRun.convN kb rb
    cases op
    case land =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp [qty, qa, qb, Cl.vt], fun m => ?_⟩
      obtain ⟨fa, hwa, hra⟩ := ra' m
      simp only [qrun, qa, qb, qtest, Option.map_some, Cl.vt]
      simp only at hra
      rw [hra]
      by_cases hx : xa = 0
      · subst hx
        refine ⟨fa.settle, by simp [BFoot.settle, hwa], ?_⟩
        simp [SV.toInt, bind, Except.bind, pure, Except.pure, bit]
      · obtain ⟨fb, hwb, hrb⟩ := (rb'.map (g := fun _ vb => pure (.int (bit (vb.toInt != 0))))
          (y := bit (xb != 0)) (fun m => rfl)) m
        refine ⟨fa.seq fb, by simp [BFoot.seq, hwa, hwb], ?_⟩
        have hq : qseq fa (qmap (fun m => qrun dm σ m b >>= qconvN dm σ (some (Cl.rv (CType.int kb))))
            (fun _ vb => pure (.int (bit (vb.toInt != 0))))) m =
            .ok (.int (bit (xb != 0)), m, fa.seq fb) := by
          unfold qseq; rw [hrb]; rfl
        have hx' : (xa != 0) = true := by simpa using hx
        simp [↓hq, SV.toInt, hx, hx', bind, Except.bind]
    case lor =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp [qty, qa, qb, Cl.vt], fun m => ?_⟩
      obtain ⟨fa, hwa, hra⟩ := ra' m
      simp only [qrun, qa, qb, qtest, Option.map_some, Cl.vt]
      simp only at hra
      rw [hra]
      by_cases hx : xa = 0
      · subst hx
        obtain ⟨fb, hwb, hrb⟩ := (rb'.map (g := fun _ vb => pure (.int (bit (vb.toInt != 0))))
          (y := bit (xb != 0)) (fun m => rfl)) m
        refine ⟨fa.seq fb, by simp [BFoot.seq, hwa, hwb], ?_⟩
        have hq : qseq fa (qmap (fun m => qrun dm σ m b >>= qconvN dm σ (some (Cl.rv (CType.int kb))))
            (fun _ vb => pure (.int (bit (vb.toInt != 0))))) m =
            .ok (.int (bit (xb != 0)), m, fa.seq fb) := by
          unfold qseq; rw [hrb]; rfl
        simp [↓hq, SV.toInt, bind, Except.bind]
      · refine ⟨fa.settle, by simp [BFoot.settle, hwa], ?_⟩
        simp [SV.toInt, hx, bind, Except.bind, pure, Except.pure, bit]
    all_goals
      simp only [arithOf, cmpOf, DataModel.ArithOp.isShift, Bool.false_eq_true, ↓reduceIte,
        toOption_map_some, Option.some.injEq, Prod.mk.injEq] at h
    case lt | gt | le | ge | eq | ne =>
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp [qty, qa, qb, Cl.vt], ?_⟩
      simp only [qrun, qa, qb, Option.map_some, Option.getD_some, Cl.vt, cmpOf, fltConv, Bool.false_eq_true, ↓reduceIte]
      exact IceRun.bin ra' rb' (fun m => by
        simp [kindOfCl, Cl.vt, SV.toInt, arithOf, pure, Except.pure])
    all_goals
      obtain ⟨z, hz, rfl, rfl⟩ := h
      refine ⟨by simp [qty, qa, qb, Cl.vt], ?_⟩
      simp only [qrun, qa, qb, Option.map_some, Option.getD_some, Cl.vt, cmpOf, fltConv, Bool.false_eq_true, ↓reduceIte]
      exact IceRun.bin ra' rb' (fun m => by
        simp [kindOfCl, Cl.vt, SV.toInt, arithOf, DataModel.ArithOp.isShift, hz,
          Functor.map, Except.map])
  | .cond c a b, k, x, h => by
    simp only [iceVal, iceValS] at h
    rcases hec : iceValS dm σ (fun _ => none) (fun _ => none) (fun _ => none) c with _ | ⟨kc, xc⟩ <;> rcases hea : iceValS dm σ (fun _ => none) (fun _ => none) (fun _ => none) a with _ | ⟨ka, xa⟩ <;>
      rcases heb : iceValS dm σ (fun _ => none) (fun _ => none) (fun _ => none) b with _ | ⟨kb, xb⟩ <;>
      rw [hec, hea, heb] at h <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨qc, rc⟩ := iceVal_run hs c hec
    obtain ⟨qa, ra⟩ := iceVal_run hs a hea
    obtain ⟨qb, rb⟩ := iceVal_run hs b heb
    have hq : qty dm σ (.cond c a b) = some (.rv (.int (dm.commonKind ka kb))) := by
      simp [qty, qa, qb, qc, Cl.vt, condTy]
    refine ⟨hq, fun m => ?_⟩
    obtain ⟨fc, hwc, hrc⟩ := IceRun.convN kc rc m
    simp only at hrc
    simp only [qrun, qa, qb, qc, hq, qtest, Option.map_some, Cl.vt, kindOfCl]
    rw [hrc]
    by_cases hx : xc = 0
    · subst hx
      obtain ⟨fb, hwb, hrb⟩ := ((IceRun.convN kb rb).map
        (g := fun _ vb => pure (.int (dm.convert (dm.commonKind ka kb) vb.toInt)))
        (y := dm.convert (dm.commonKind ka kb) xb) (fun m => rfl)) m
      have hs : qseq fc (qmap (fun m => qrun dm σ m b >>= qconvN dm σ (some (Cl.rv (CType.int kb))))
          (fun _ vb => pure (.int (dm.convert (dm.commonKind ka kb) vb.toInt)))) m =
          .ok (.int (dm.convert (dm.commonKind ka kb) xb), m, fc.seq fb) := by
        unfold qseq; rw [hrb]; rfl
      exact ⟨fc.seq fb, by simp [BFoot.seq, hwc, hwb], by simp [↓hs, SV.toInt, bind, Except.bind]⟩
    · obtain ⟨fa, hwa, hra⟩ := ((IceRun.convN ka ra).map
        (g := fun _ va => pure (.int (dm.convert (dm.commonKind ka kb) va.toInt)))
        (y := dm.convert (dm.commonKind ka kb) xa) (fun m => rfl)) m
      have hs : qseq fc (qmap (fun m => qrun dm σ m a >>= qconvN dm σ (some (Cl.rv (CType.int ka))))
          (fun _ va => pure (.int (dm.convert (dm.commonKind ka kb) va.toInt)))) m =
          .ok (.int (dm.convert (dm.commonKind ka kb) xa), m, fc.seq fa) := by
        unfold qseq; rw [hra]; rfl
      have hx' : (xc != 0) = true := by simpa using hx
      exact ⟨fc.seq fa, by simp [BFoot.seq, hwc, hwa],
        by simp [↓hs, SV.toInt, hx', bind, Except.bind]⟩
  | .const (.kw _), _, _, h | .const (.ident _), _, _, h | .const (.float _), _, _, h
  | .const (.str ..), _, _, h | .const (.punct _), _, _, h | .string _, _, _, h
  | .generic .., _, _, h | .index .., _, _, h | .call .., _, _, h | .member .., _, _, h
  | .postfix .., _, _, h | .trailing .., _, _, h | .compound .., _, _, h | .prefix .., _, _, h
  | .assign .., _, _, h | .comma .., _, _, h => by
    simp [iceVal, iceValS] at h
  | .sizeofE e, k, x, h => by
    simp only [iceVal, iceValS] at h
    rcases he : iceValS dm σ (fun _ => none) (fun _ => none) (fun _ => none) e with _ | ⟨k0, x0⟩ <;> rw [he] at h
    · cases h
    obtain ⟨z, hz, hz'⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at hz'
    obtain ⟨rfl, rfl⟩ := hz'
    obtain ⟨q1, -⟩ := iceVal_run hs e he
    have hz2 : szVal dm σ.tags false (.int k0) = some z := szVal_ext (TExt.nil _) hz
    have hb : bfExpr e = false := by
      cases hb : bfExpr e
      · rfl
      · exact absurd (iceVal_bfExpr hb) (by rw [show iceVal dm σ e = _ from he]; simp)
    have hf : fnDes σ e = none := by
      cases hf : fnDes σ e
      · rfl
      · exact absurd (iceVal_fnDes (by rw [hf]; rfl)) (by rw [show iceVal dm σ e = _ from he]; simp)
    have hd : derefE e = false := by
      cases hd : derefE e
      · rfl
      · exact absurd (iceVal_derefE hd) (by rw [show iceVal dm σ e = _ from he]; simp)
    refine ⟨by simp [qty, q1, hb, hf, hd, szCl, hz2], fun m => ⟨{}, rfl, ?_⟩⟩
    simp [qrun, q1, Cl.ty, szNum, hz2, pure, Except.pure]
  | .sizeofT tn, k, x, h | .alignofT tn, k, x, h => by
    simp only [iceVal, iceValS] at h
    rcases ht0 : ltyName (fun _ => none) (fun _ => none) tn with _ | t <;> rw [ht0] at h
    · cases h
    obtain ⟨z, hz, hz'⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at hz'
    obtain ⟨rfl, rfl⟩ := hz'
    have ht : ltyName σ.stags σ.tds tn = some t := ltyName_noSt (ltyName_noTd ht0)
    have hz2 := szVal_ext (dm := dm) (TExt.nil σ.tags) hz
    refine ⟨by simp [qty, ht, szCl, hz2], fun m => ⟨{}, rfl, ?_⟩⟩
    simp [qrun, ht, szNum, hz2, pure, Except.pure]

/-! ### The elaborator -/

variable {ctx : Ctx Stmt} {env : C.Env}

/-- A core expression with no object, no function and no call is not
folded to a `long double`: only a call of a floating operation is. -/
theorem closed_noQuad {tenv : TypeEnv} {static : Ident → Bool} :
    ∀ (e : Expr), closedConst e = true → ∀ b, Elab.constVal dm tenv static e ≠ some (.quad b)
  | .cond c a b, h, q => by
    simp only [closedConst, Bool.and_eq_true] at h
    have ha := closed_noQuad (tenv := tenv) (static := static) a h.1.2 q
    have hb := closed_noQuad (tenv := tenv) (static := static) b h.2 q
    simp only [Elab.constVal]
    split <;> simp_all
  | .intConst .., _, _ | .nullPtr _, _, _ | .addrOf _, _, _ | .decay _, _, _ | .unop .., _, _
  | .lnot _, _, _ | .binop .., _, _ | .cmp .., _, _ | .ptrAdd .., _, _ | .cast .., _, _
  | .logAnd .., _, _ | .logOr .., _, _ | .deref _, _, _ | .member .., _, _ => by
    simp only [Elab.constVal]
    repeat' split
    all_goals simp [Option.bind_eq_some_iff, Option.map_eq_some_iff]
  | .var _, h, _ | .load .., h, _ | .funcAddr _, h, _ | .ptrCmp .., h, _ | .ptrDiff .., h, _
  | .assign .., h, _ | .assignOp .., h, _ | .ptrAssignAdd .., h, _ | .vload .., h, _
  | .vstore .., h, _ | .comma .., h, _ | .call .., h, _ => by simp [closedConst] at h

/-- **What the elaborator gives for an integer constant expression**
(§6.6p6): for an expression `e` of the fragment whose value as an integer
constant expression is `x`, of type `k` (`iceVal`), the elaborator's core
expression is a value of type `k` that the core evaluates, in a small
memory, to `x` without changing it (`elab_peff`, `iceVal_run`). -/
theorem elab_iceVal (hs : PSane dm) (hc : ctx.dm = dm) {m0 : Mem} (hm : Small dm ctx m0)
    {e : Ast.Expr} {n : Nat} {s s' : Elab.St} {v : EV} {k : IntKind} {x : Int}
    (ha : PAgrees dm σ s ctx env) (hi : iceVal dm σ e = some (k, x))
    (he : elabExpr n e s = .ok (v, s')) :
    PKeeps s s' ∧ v.t = .int k ∧ v.lv = false ∧ v.fn = false ∧ v.nullVoid = false ∧
      ∃ N, ∀ f, N ≤ f → evalRv ctx env f v.e m0 = .ok (.int k x, m0) := by
  obtain ⟨hq, hr⟩ := iceVal_run hs e hi
  obtain ⟨hk, hf, hl, hnv, ht, hQ⟩ := (elab_peff hs hc e n ha hq he).resolve_right
    fun h => by
      rcases h with h | h
      · rw [iceVal_bfExpr h.1] at hi; cases hi
      · rcases Bool.or_eq_true_iff.1 h.1 with h | h
        · rw [iceVal_fnDes h] at hi; cases hi
        · rw [iceVal_derefE h] at hi; cases hi
  obtain ⟨fp, -, hrun⟩ := hr m0
  obtain ⟨-, -, N, hN⟩ := hQ m0 hm _ _ _ hrun
  exact ⟨hk, ht, hl, hf, NVOk.int hnv ht, N, fun f hf => by simpa [toVal, SV.toInt] using hN f hf⟩

/-- **The elaborator folds an integer constant expression to its value**
(§6.6p6, p11): where the elaborator's core expression for `e` designates no
object and no function and calls nothing (`closedConst`, which an integer
constant expression of the elaborator is, `iceExpr_closed`), what it folds
it to (`Elab.constVal`) is the integer `x` of the type `k` that `iceVal`
gives. -/
theorem elab_iceVal_const (hs : PSane dm) (hc : ctx.dm = dm) {m0 : Mem} (hm : Small dm ctx m0)
    {e : Ast.Expr} {n : Nat} {s s' : Elab.St} {v : EV} {k : IntKind} {x : Int}
    (ha : PAgrees dm σ s ctx env) (hi : iceVal dm σ e = some (k, x))
    (he : elabExpr n e s = .ok (v, s')) (hcl : closedConst v.e = true)
    {static : Ident → Bool} {c : CVal} (hv : Elab.constVal s'.dm s'.tenv static v.e = some c) :
    c = .int k x := by
  obtain ⟨hk, -, -, -, -, N, hN⟩ := elab_iceVal hs hc hm ha hi he
  have ha' := ha.keep hk
  rw [ha'.dm, ha'.tenv] at hv
  obtain ⟨-, hci, -⟩ := closed_const hc ha.ctenv hs.size hcl hv (hN N (Nat.le_refl _))
  cases c with
  | int k' x' => simp only [CValIs, Value.int.injEq] at hci; obtain ⟨rfl, rfl⟩ := hci; rfl
  | addr b off => cases b <;> simp [CValIs] at hci
  | quad b => exact absurd hv (closed_noQuad _ hcl b)

/-- **The elaborator folds every integer constant expression the core
evaluates** (§6.6p6, p11): a core integer constant expression (`iceExpr`)
that the core evaluates to a value is an integer that `Elab.constVal`
folds it to. With `constVal_eval`, the converse, the folding of such an
expression is exactly its evaluation. -/
theorem ice_fold (hc : ctx.dm = dm) {tenv : TypeEnv} {static : Ident → Bool} :
    ∀ (fuel : Nat) (e : Expr) {w : Value} {m m' : Mem}, iceExpr e = true →
      evalRv ctx env fuel e m = .ok (w, m') →
      ∃ k y, w = .int k y ∧ Elab.constVal dm tenv static e = some (.int k y)
  | 0, _, _, _, _, _, he => by simp [evalRv, throw_ok] at he
  | n + 1, e, w, m, m', hi, he => by
    have ih := ice_fold hc (tenv := tenv) (static := static) n
    cases e with
    | intConst k v =>
      simp only [evalRv, act_ok, Interp.constVal, hc] at he
      split at he
      · rename_i hr
        simp only [st_pure_ok] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨k, v, rfl, by simp [Elab.constVal, hr]⟩
      · simp [stuck_ok] at he
    | unop op k e =>
      simp only [iceExpr] at hi
      simp only [evalRv, st_bind_ok, act_ok] at he
      obtain ⟨v1, m1, h1, h2⟩ := he
      obtain ⟨k1, y1, rfl, hv⟩ := ih e hi h1
      unfold unopVal at h2
      simp only [st_bind_ok] at h2
      obtain ⟨x, m2, hx, h3⟩ := h2
      obtain ⟨hk, rfl⟩ := asIntOf_ok hx
      simp only [Value.int.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      cases op with
      | neg =>
        simp only [st_bind_ok, liftUB_ok, st_pure_ok] at h3
        obtain ⟨y, m3, ⟨hy, rfl⟩, rfl, rfl⟩ := h3
        rw [hc] at hy
        exact ⟨k1, y, rfl, by simp [Elab.constVal, hv, hy, okVal]⟩
      | bnot =>
        simp only [st_pure_ok] at h3
        obtain ⟨rfl, rfl⟩ := h3
        exact ⟨k1, _, rfl, by simp [Elab.constVal, hv, hc]⟩
    | lnot e =>
      simp only [iceExpr] at hi
      simp only [evalRv, st_bind_ok, act_ok] at he
      obtain ⟨v1, m1, h1, h2⟩ := he
      obtain ⟨k1, y1, rfl, hv⟩ := ih e hi h1
      unfold lnotVal at h2
      simp only [st_bind_ok, st_pure_ok] at h2
      obtain ⟨b, m2, hb, rfl, rfl⟩ := h2
      obtain ⟨rfl, rfl⟩ := truth_int_ok hb
      refine ⟨.int, _, rfl, ?_⟩
      simp only [Elab.constVal, hv, Option.bind_some, CVal.truth]
      by_cases hy : y1 = 0 <;> simp [hy]
    | cast src dst e =>
      cases src <;> cases dst <;> simp only [iceExpr, reduceCtorEq] at hi
      rename_i k0 k
      simp only [evalRv, st_bind_ok, act_ok] at he
      obtain ⟨v1, m1, h1, h2⟩ := he
      obtain ⟨k1, y1, rfl, hv⟩ := ih e hi h1
      obtain ⟨rfl, rfl⟩ := castVal_int_int h2
      exact ⟨k, _, rfl, by simp [Elab.constVal, hv, hc]⟩
    | binop op k a b =>
      simp only [iceExpr, Bool.and_eq_true] at hi
      simp only [evalRv, st_bind_ok, act_ok] at he
      obtain ⟨v1, m1, h1, x', m2, hx, v2, m3, h2, h3⟩ := he
      obtain ⟨k1, y1, rfl, hv1⟩ := ih a hi.1 h1
      obtain ⟨k2, y2, rfl, hv2⟩ := ih b hi.2 h2
      obtain ⟨hk, rfl⟩ := asIntOf_ok hx
      simp only [Value.int.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      unfold binopVal at h3
      simp only [st_bind_ok, liftUB_ok, st_pure_ok] at h3
      obtain ⟨y, m4, hy, z, m5, ⟨hz, rfl⟩, rfl, rfl⟩ := h3
      have hy' : y = y2 := by
        split at hy
        · obtain ⟨⟨_, h⟩, -⟩ := asPromInt_ok hy
          simp only [Value.int.injEq] at h; exact h.2.symm
        · obtain ⟨h, -⟩ := asIntOf_ok hy
          simp only [Value.int.injEq] at h; exact h.2.symm
      subst hy'
      rw [hc] at hz
      exact ⟨k1, z, rfl, by simp [Elab.constVal, hv1, hv2, hz, okVal]⟩
    | cmp op k a b =>
      simp only [iceExpr, Bool.and_eq_true] at hi
      simp only [evalRv, st_bind_ok, act_ok] at he
      obtain ⟨v1, m1, h1, x', m2, hx, v2, m3, h2, h3⟩ := he
      obtain ⟨k1, y1, rfl, hv1⟩ := ih a hi.1 h1
      obtain ⟨k2, y2, rfl, hv2⟩ := ih b hi.2 h2
      obtain ⟨hk, rfl⟩ := asIntOf_ok hx
      simp only [Value.int.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      unfold cmpVal at h3
      simp only [st_bind_ok, st_pure_ok] at h3
      obtain ⟨y, m4, hy, rfl, rfl⟩ := h3
      obtain ⟨hk, rfl⟩ := asIntOf_ok hy
      simp only [Value.int.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact ⟨.int, _, rfl, by simp [Elab.constVal, hv1, hv2]⟩
    | logAnd a b =>
      simp only [iceExpr, Bool.and_eq_true] at hi
      simp only [evalRv, st_bind_ok, act_ok] at he
      obtain ⟨v1, m1, h1, t, m2, ht, h3⟩ := he
      obtain ⟨k1, y1, rfl, hv1⟩ := ih a hi.1 h1
      obtain ⟨rfl, rfl⟩ := truth_int_ok ht
      by_cases hy : y1 = 0
      · subst hy
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, st_pure_ok] at h3
        obtain ⟨rfl, rfl⟩ := h3
        exact ⟨.int, 0, rfl, by simp [Elab.constVal, hv1, CVal.truth]⟩
      · have hy' : (y1 != 0) = true := by simpa using hy
        simp only [hy', ↓reduceIte, st_bind_ok, act_ok] at h3
        obtain ⟨v2, m3, h2, h4⟩ := h3
        obtain ⟨k2, y2, rfl, hv2⟩ := ih b hi.2 h2
        unfold truthVal at h4
        simp only [st_bind_ok, st_pure_ok] at h4
        obtain ⟨b', m4, hb, rfl, rfl⟩ := h4
        obtain ⟨rfl, rfl⟩ := truth_int_ok hb
        exact ⟨.int, _, rfl, by simp [Elab.constVal, hv1, hv2, CVal.truth, hy']⟩
    | logOr a b =>
      simp only [iceExpr, Bool.and_eq_true] at hi
      simp only [evalRv, st_bind_ok, act_ok] at he
      obtain ⟨v1, m1, h1, t, m2, ht, h3⟩ := he
      obtain ⟨k1, y1, rfl, hv1⟩ := ih a hi.1 h1
      obtain ⟨rfl, rfl⟩ := truth_int_ok ht
      by_cases hy : y1 = 0
      · subst hy
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, st_bind_ok, act_ok] at h3
        obtain ⟨v2, m3, h2, h4⟩ := h3
        obtain ⟨k2, y2, rfl, hv2⟩ := ih b hi.2 h2
        unfold truthVal at h4
        simp only [st_bind_ok, st_pure_ok] at h4
        obtain ⟨b', m4, hb, rfl, rfl⟩ := h4
        obtain ⟨rfl, rfl⟩ := truth_int_ok hb
        exact ⟨.int, _, rfl, by simp [Elab.constVal, hv1, hv2, CVal.truth]⟩
      · have hy' : (y1 != 0) = true := by simpa using hy
        simp only [hy', ↓reduceIte, st_pure_ok] at h3
        obtain ⟨rfl, rfl⟩ := h3
        exact ⟨.int, 1, rfl, by simp [Elab.constVal, hv1, CVal.truth, hy']⟩
    | cond c a b =>
      simp only [iceExpr, Bool.and_eq_true] at hi
      simp only [evalRv, st_bind_ok, act_ok] at he
      obtain ⟨v1, m1, h1, t, m2, ht, h3⟩ := he
      obtain ⟨k1, y1, rfl, hv1⟩ := ih c hi.1.1 h1
      obtain ⟨rfl, rfl⟩ := truth_int_ok ht
      by_cases hy : y1 = 0
      · subst hy
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h3
        obtain ⟨k2, y2, rfl, hv2⟩ := ih b hi.2 h3
        exact ⟨k2, y2, rfl, by simp [Elab.constVal, hv1, hv2, CVal.truth]⟩
      · have hy' : (y1 != 0) = true := by simpa using hy
        simp only [hy', ↓reduceIte] at h3
        obtain ⟨k2, y2, rfl, hv2⟩ := ih a hi.1.2 h3
        exact ⟨k2, y2, rfl, by simp [Elab.constVal, hv1, hv2, CVal.truth, hy']⟩
    | _ => simp [iceExpr] at hi

/-- **The null pointer constants of the surface semantics and of the
elaborator agree** (§6.3.2.3p3, §6.6p6): for an integer constant
expression `e` of the fragment (`iceVal`), what the elaborator's test
(`isNullConst`) says of its value is what the surface semantics' test
(`nullConst`) says, wherever the elaborator takes the core expression for
an integer constant expression (`iceExpr`); and the elaborator takes no
expression for a null pointer constant that the surface semantics does
not. -/
theorem isNullConst_iceVal (hs : PSane dm) (hc : ctx.dm = dm) {m0 : Mem} (hm : Small dm ctx m0)
    {e : Ast.Expr} {n : Nat} {s s' s'' : Elab.St} {v : EV} {k : IntKind} {x : Int} {b : Bool}
    (ha : PAgrees dm σ s ctx env) (hi : iceVal dm σ e = some (k, x))
    (he : elabExpr n e s = .ok (v, s')) (hn : isNullConst v s' = .ok (b, s'')) :
    s'' = s' ∧ (b = true → nullConst dm σ e = true) ∧
      (iceExpr v.e = true → b = nullConst dm σ e) := by
  obtain ⟨hk, ht, hl, hf, hnv, N, hN⟩ := elab_iceVal hs hc hm ha hi he
  have ha' := ha.keep hk
  have hnull : nullConst dm σ e = (x == 0) := by
    simp only [nullConst, hi]
    by_cases hx : x = 0 <;> simp [hx]
  have hb := isNullConst_int ht hl hf hnv hn
  refine ⟨hb.1, fun h => ?_, fun hice => ?_⟩
  · obtain ⟨hice, k0, hcv⟩ := hb.2 h
    have := elab_iceVal_const hs hc hm ha hi he (iceExpr_closed _ hice) hcv
    simp only [CVal.int.injEq] at this
    rw [hnull, ← this.2]; rfl
  · obtain ⟨k1, y, hw, hcv⟩ := ice_fold hc (tenv := s'.tenv)
      (static := fun x => s'.isGlobalName x) N v.e hice (hN N (Nat.le_refl _))
    simp only [Value.int.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    rw [← ha'.dm] at hcv
    obtain ⟨rfl, -⟩ := hb
    simp only [isNullConst, hnv, intConstOf, hl, hf, ht, isInt, Elab.cval, bind, StateT.bind, get,
      getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind,
      Bool.false_eq_true, ↓reduceIte, Bool.or_self, Bool.not_true, hcv, hice] at hn
    simp only [Except.ok.injEq, Prod.mk.injEq] at hn
    rw [hnull, ← hn.1]
    by_cases hx : x = 0 <;> simp [hx]

/-- **The elaborator's integer constant expressions** (`elabICE`: the size
of an array, a `case` label, `_Static_assert`, §6.6p6, §6.7.6.2p1,
§6.8.4.2p3, §6.7.10) have the type and the value `iceVal` gives, for an
expression of the fragment. The hypotheses on the context are those of
`constVal_eval`: the identifiers the elaborator takes to have static
storage duration are not local variables, no function is also an object
with static storage duration, and the floating operations the elaborator
folds are not functions of the program. -/
theorem elabICE_iceVal (hs : PSane dm) (hc : ctx.dm = dm) {m0 : Mem} (hm : Small dm ctx m0)
    {e : Ast.Expr} {n : Nat} {what : String} {s s' : Elab.St} {k k' : IntKind} {x x' : Int}
    (ha : PAgrees dm σ s ctx env) (hi : iceVal dm σ e = some (k, x))
    (hst : ∀ y, s'.isGlobalName y = true → env.lookup y = none)
    (hgf : ∀ y p, ctx.funPtrs.lookup y = some p → ctx.globals.lookup y = none)
    (hfp : ∀ f, f.startsWith Fp.pre = true → ctx.funPtrs.lookup f = none)
    (he : elabICE (n + 1) e what s = .ok ((k', x'), s')) : k' = k ∧ x' = x := by
  rw [elabICE] at he
  simp only [st_bind_ok] at he
  obtain ⟨v0, s1, h1, v, s2, h2, he⟩ := he
  obtain ⟨hk, ht, hl, hf, -, N, hN⟩ := elab_iceVal hs hc hm ha hi h1
  rw [rval_plain hf hl] at h2
  simp only [Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  simp only [Elab.cval, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
    st_bind_ok] at he
  obtain ⟨c, m1, ⟨a1, m2, h3, h4⟩, h5⟩ := he
  simp only [Except.ok.injEq, Prod.mk.injEq] at h3 h4
  obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨rfl, rfl⟩ := h4
  rw [ht] at h5
  rcases hcv : Elab.constVal s1.dm s1.tenv (fun x => s1.isGlobalName x) v0.e with _ | c <;>
    rw [hcv] at h5
  · simp [err, throw, throwThe, MonadExceptOf.throw] at h5
    all_goals cases h5
  rcases c with ⟨k1, y⟩ | ⟨b, off⟩ | q
  · simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h5
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h5
    have ha' := ha.keep hk
    rw [ha'.dm, ha'.tenv] at hcv
    obtain ⟨-, hci⟩ := constVal_eval hc ha.ctenv hs.size hst hgf hfp hcv (hN N (Nat.le_refl _))
    simp only [CValIs, Value.int.injEq] at hci
    exact ⟨rfl, hci.2.symm⟩
  all_goals simp [err, throw, throwThe, MonadExceptOf.throw] at h5
  all_goals cases h5
