-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabPure
import safecc.Front.Sem.ElabBitFlt
import safecc.Front.Sem.ElabVol
import safecc.Front.Sem.ElabVolAsg
import safecc.Front.Sem.ElabValMem
import safecc.Front.Sem.ElabTrailing
import safecc.Front.Sem.ElabGeneric
import safecc.Front.Sem.ElabSize

/-!
# The elaborator on pointers and arrays with side effects

The theorem (`elab_peff`): for an expression of the fragment of
`safecc.Front.Sem.PEff`, where the surface semantics gives a value, a
memory and the accesses of the evaluation, the core expression the
elaborator gives evaluates, in the core interpreter, to that value and
that memory. As `elab_ptr` and `elab_pasg`, it is a refinement, for the
elaborator without the checks of the safe profile, in memories whose
objects are no larger than the largest value of `ptrdiff_t`: the checks
of the accesses (§6.5p2) only add evaluations the surface semantics
rejects, and nothing here depends on them.

The operators are proved in `safecc.Front.Sem.ElabPEffBase`, compound
literals in `safecc.Front.Sem.ElabLit`.

The relations `QR` and `QL` are those of `elab_ptr` with the memory
passed from one operand to the next: an operand is evaluated in the
memory the operands before it have left. A store keeps the sizes of the
allocations, so the memories stay small (`Small.store`). Unlike those of
`elab_ptr`, they bound the fuel per run, not once for all memories: a
function call needs fuel that depends on the run (the depth of the calls,
the number of iterations of its loops). Where two runs are combined, the
larger of their bounds does for both.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}

/-- What `qrun` does for `l op= r`, `++l` and `--l` on a bit-field, `p` being the
implementation's object for the address. -/
def bitUpdRun (dm : DataModel) (σ : PEnv) (w : LvWay) (p : Option Pointer) (ps : Pointer) (b : BitF) (aop : DataModel.ArithOp)
    (kr : IntKind) (l : Ast.Expr) (R : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  match w, p with
  | .after, some pp => qbfUpdP dm b ps pp aop kr (fun m => qbase dm σ m l) R
  | .before, some pp => qbfUpdL dm b ps pp aop kr (fun m => qbase dm σ m l) R
  | _, _ => qbfUpdR dm b ps aop kr (fun m => qbase dm σ m l) (fun m => qrun dm σ m l) R

theorem qrun_bitUpd {op : String} {l r : Ast.Expr} {b : BitF} {ps : Pointer} {w : LvWay} {aop : DataModel.ArithOp}
    (hq : ∀ t q, qty dm σ l ≠ some (.lv t q)) (hb : bfL dm σ l = some b) (hp : scratchPtr σ = some ps)
    (hop : ¬ op = "=") (ho : compoundOf op = some aop) (hk : fltOf (qty dm σ r) = none)
    (hw : bfWay (nfId σ) l r = w) (m : Mem) :
    qrun dm σ m (.assign op l r) = bitUpdRun dm σ w (placeFor σ l r) ps b aop (kindOfCl (qty dm σ r)) l
      (fun m => qrun dm σ m r >>= qconvN dm σ (qty dm σ r)) m := by
  subst hw
  conv => lhs; unfold qrun
  split
  · rename_i h; exact absurd h (hq _ _)
  · simp only [hb, bfL_bfLV hb, hp, hop, ho, hk, ↓reduceIte, bitUpdRun]
    cases bfWay (nfId σ) l r <;> cases placeFor σ l r <;> rfl

theorem qrun_bitPre {dec : Bool} {l : Ast.Expr} {b : BitF} {ps : Pointer} {w : LvWay}
    (hq : ∀ t q, qty dm σ l ≠ some (.lv t q)) (hb : bfL dm σ l = some b) (hp : scratchPtr σ = some ps)
    (hw : bfWay (nfId σ) l oneE = w) (m : Mem) :
    qrun dm σ m (.prefix dec l) = bitUpdRun dm σ w (placePtr σ) ps b (if dec then .sub else .add) .int l
      (fun m => pure (.int 1, m, {})) m := by
  subst hw
  conv => lhs; unfold qrun
  split
  · rename_i h; exact absurd h (hq _ _)
  · simp only [hb, bfL_bfLV hb, hp, bitUpdRun]
    cases bfWay (nfId σ) l oneE <;> cases placePtr σ <;> rfl

theorem qrun_bitPost {dec : Bool} {l : Ast.Expr} {b : BitF} {ps : Pointer}
    (hq : ∀ t q, qty dm σ l ≠ some (.lv t q)) (hb : bfL dm σ l = some b) (hp : scratchPtr σ = some ps) (m : Mem) :
    qrun dm σ m (.postfix dec l) = (match bfBase l, placePtr σ with
      | false, some pp => qbfPostP dm b ps pp (if dec then .sub else .add) (fun m => qbase dm σ m l)
      | _, _ => qbfPost dm b ps (if dec then .sub else .add) (fun m => qbase dm σ m l) (fun m => qrun dm σ m l)) m := by
  conv => lhs; unfold qrun
  split
  · rename_i h; exact absurd h (hq _ _)
  · simp only [hb, bfL_bfLV hb, hp]
    cases bfBase l <;> cases placePtr σ <;> rfl

set_option maxHeartbeats 1000000 in
/-- The elaborator is correct on the fragment: what it gives for an
expression of classification `c` refines `qrun` (`QRes`). -/
theorem elab_peff (hs : PSane dm) (hc : ctx.dm = dm) :
    ∀ (e : Ast.Expr) (n : Nat) {s : Elab.St} {c : Cl} {v : EV} {s' : Elab.St},
      PAgrees dm σ s ctx env → qty dm σ e = some c →
      elabExpr n e s = .ok (v, s') → QResB dm σ ctx env e s v s' c
  | e, 0, s, c, v, s', ha, ht, he => by
    rw [elabExpr] at he
    simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Except.bind] at he
    split at he <;> cases he
  | .const (.int x k'), n + 1, s, c, v, s', ha, ht, he => by
    refine Or.inl ?_
    simp only [qty] at ht
    split at ht
    · rename_i hin
      cases ht
      rw [elabExpr] at he
      el_simp at he
      cases he
      exact ⟨PKeeps.refl _, rfl, rfl, rfl, rfl, (QR.const hc hin).mono fun m _ w m' fp hw => by
        simp [qrun, pure, Except.pure] at hw ⊢; exact ⟨hw.1, hw.2.1⟩⟩
    · cases ht
  | .const (.char x k'), n + 1, s, c, v, s', ha, ht, he => by
    refine Or.inl ?_
    simp only [qty] at ht
    split at ht
    · rename_i hin
      cases ht
      rw [elabExpr] at he
      el_simp at he
      cases he
      exact ⟨PKeeps.refl _, rfl, rfl, rfl, rfl, (QR.const hc hin).mono fun m _ w m' fp hw => by
        simp [qrun, pure, Except.pure] at hw ⊢; exact ⟨hw.1, hw.2.1⟩⟩
    · cases ht
  | .const (.float sp), n + 1, s, c, v, s', ha, ht, he => by
    refine Or.inl ?_
    simp only [qty] at ht
    split at ht
    · rename_i k b hf
      cases ht
      obtain ⟨hl, hk, hb⟩ := fltConst_ok hf
      rw [elabExpr] at he
      rcases hrep : Elab.Fp.repr k with _ | rk
      · obtain rfl : k = .longDouble := by cases k <;> first | rfl | cases hrep
        simp only [hl, hrep] at he
        cases he
        have q1 := QR.ldConst (env := env) (ctx := ctx) hs hc hb
        refine ⟨PKeeps.refl _, rfl, rfl, rfl, rfl, q1.mono fun m _ w m' fp hw => ⟨fp, ?_⟩⟩
        simp only [qrun, hf] at hw
        obtain ⟨⟨w', m1⟩, h2, hw⟩ := qbind_ok.1 hw
        exact qbind_ok.2 ⟨_, runOp_le ha.fst h2, hw⟩
      simp only [hl, hrep] at he
      el_simp at he
      cases he
      exact ⟨PKeeps.refl _, rfl, rfl, rfl, rfl, (QR.fltConst hs hc hrep hb).mono fun m _ w m' fp hw => by
        cases k <;> first
          | cases hrep; done
          | (simp [qrun, hf, pure, Except.pure] at hw ⊢; exact ⟨hw.1, hw.2.1⟩)⟩
    · cases ht
  | .paren e, n + 1, s, c, v, s', ha, ht, he => by
    simp only [qty] at ht
    rw [elabExpr] at he
    el_simp at he
    rcases elab_peff hs hc e n ha ht he with h | ⟨hbe, k, hck, hk, v', h1, h2, h3, h4, h5, h6⟩ |
      ⟨hfd, t, hct, hk, hf, htt, h6⟩
    · refine Or.inl ?_
      cases c with
      | lv t q =>
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8.mono fun m _ w m' fp hw => ⟨fp, by simpa [qrun] using hw⟩, by
          simpa only [qrun] using h9⟩
      | rv t =>
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
        exact ⟨h1, h2, h3, h4, h5, h6.mono fun m _ w m' fp hw => ⟨fp, by simpa [qrun] using hw⟩⟩
    · exact Or.inr (Or.inl ⟨hbe, k, hck, hk, v', h1, h2, h3, h4, h5,
        h6.mono fun m _ w m' fp hw => ⟨fp, by simpa [qrun] using hw⟩⟩)
    · exact Or.inr (Or.inr ⟨by simpa [fnDes, derefE] using hfd, t, hct, hk, hf, htt,
        h6.mono fun m _ w m' fp hw => ⟨fp, by simpa [qrun] using hw⟩⟩)
  | .ident x, n + 1, s, c, v, s', ha, ht, he => by
    rcases hres : reserved x with _ | _
    rotate_left
    · -- the value that `va_start` gives (§7.16.1.4p3)
      obtain ⟨rfl, q, p, hi⟩ := qty_reserved dm σ hres ht
      obtain ⟨rfl, core, hl, rfl⟩ := elabExpr_vaStart ha hres hi he
      exact Or.inl ⟨PKeeps.refl _, rfl, rfl, NVOk.of rfl rfl, rfl, (QR.vaStart hc hl).mono
        fun m _ w m' fp hw => ⟨fp, by simpa only [qrun, hres, ↓reduceIte, hi] using hw⟩⟩
    simp only [qty, hres, Bool.false_eq_true, ↓reduceIte] at ht
    rw [elabExpr] at he
    split at he <;> try contradiction
    · rename_i hx; cases hx; simp [reserved] at hres
    rename_i hx
    cases hx
    simp only [lookupId] at he
    el_simp at he
    cases hσ : σ.ids x with
    | none => simp [hσ] at ht
    | some d =>
      cases d with
      | obj t q p =>
        simp only [hσ] at ht
        split at ht
        · rename_i hot
          cases ht
          refine Or.inl ?_
          obtain ⟨core, qt, st, hf, hq, hcq, hv, hl⟩ := ha.obj x t q p hσ
          rw [hf] at he
          have hv0 : (v.e = .var core ∧ v.t = t ∧ v.lv = true ∧ v.volatile = q.volatile ∧
              v.fn = false ∧ v.bits = none ∧ v.const = q.const) ∧ PKeeps s s' := by
            cases st
            · simp only [Bool.false_eq_true, ↓reduceIte, StateT.pure, pure, Except.pure] at he
              cases he
              exact ⟨⟨rfl, hq, rfl, hv, rfl, rfl, hcq⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, rfl, rfl⟩⟩
            · simp only [↓reduceIte, noteRef, StateT.bind, modify, modifyGet,
                MonadStateOf.modifyGet, StateT.modifyGet, StateT.pure, pure, Except.pure, bind,
                Except.bind] at he
              cases he
              exact ⟨⟨rfl, hq, rfl, hv, rfl, rfl, hcq⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, rfl, rfl⟩⟩
          obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hk⟩ := hv0
          refine ⟨hk, h5, h6, h3, h2, h7, h4, ?_, .of (c := .lv t q) (by simp [qty, hres, hσ, hot]) fun _ => ⟨rfl, rfl, by rw [h1]; rfl⟩⟩
          rw [h1]
          exact (QL.var hl).mono fun m _ w m' fp hw => by
            simp [qrun, hres, hσ, pure, Except.pure] at hw ⊢; exact ⟨hw.1, hw.2.1⟩
        · cases ht
      | enumC w =>
        simp only [hσ] at ht
        split at ht
        · rename_i hin
          cases ht
          rw [ha.enum x w hσ] at he
          simp only [StateT.pure, pure, Except.pure] at he
          cases he
          refine Or.inl ?_
          exact ⟨PKeeps.refl _, rfl, rfl, rfl, rfl, (QR.const hc hin).mono fun m _ u m' fp hu => by
            simp [qrun, hres, hσ, pure, Except.pure] at hu ⊢; exact ⟨hu.1, hu.2.1⟩⟩
        · cases ht
      | fn g r ps w =>
        -- a function designator (§6.3.2.1p4)
        simp only [hσ] at ht
        split at ht
        · cases ht
          obtain ⟨p, hx, -, -, -⟩ := ha.fn x g r ps w hσ
          rw [hx] at he
          simp only [noteRef, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
            StateT.modifyGet, StateT.pure, pure, Except.pure, bind, Except.bind] at he
          cases he
          refine Or.inr (Or.inr ⟨by simp [fnDes, hres, hσ], _, rfl,
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, rfl, rfl⟩,
            rfl, rfl, QR.funcAddr fun m w m' fp hw => ?_⟩)
          simp only [qrun, hres, Bool.false_eq_true, ↓reduceIte, hσ] at hw
          split at hw
          · rename_i p' hp'
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
            exact ⟨p', hp', hw.1.symm, hw.2.1.symm⟩
          · simp [throw, throwThe, MonadExceptOf.throw] at hw
        · cases ht
      | tdef _ _ => simp [hσ] at ht
  | .string tk, n + 1, s, c, v, s', ha, ht, he => by
    obtain ⟨k, vs, rfl⟩ := qty_string dm σ ht
    refine Or.inl ?_
    simp only [qty] at ht
    rw [elabExpr] at he
    simp only [lookupId] at he
    el_simp at he
    cases hσ : σ.ids (Elab.strName k vs) with
    | none => simp [hσ] at ht
    | some d =>
      cases d with
      | obj t q p =>
        simp only [hσ] at ht
        split at ht
        · cases ht
          obtain ⟨core, qt, st, hf, hq, -, hv, hl⟩ := ha.obj _ t q p hσ
          rw [hf] at he
          simp only [noteRef, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
            StateT.modifyGet, StateT.pure, pure, Except.pure, bind, Except.bind] at he
          cases he
          refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, rfl, rfl⟩,
            rfl, rfl, rfl, hq, rfl, rfl, ?_, .nld ldVol_nv⟩
          exact (QL.var hl).mono fun m _ w m' fp hw => by
            simp [qrun, hσ, pure, Except.pure] at hw ⊢; exact ⟨hw.1, hw.2.1⟩
        · cases ht
      | enumC w | fn _ _ _ | tdef _ _ => simp [hσ] at ht
  | .unary op e, n + 1, s, c, v, s', ha, ht, he => by
    by_cases hfp : op = "*" ∧ fnPtrCl (qty dm σ e) = true
    · -- `*` of a pointer to a function (§6.5.3.2p4)
      obtain ⟨rfl, hfp⟩ := hfp
      refine Or.inr (Or.inr ?_)
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨v1, s1⟩, h2, he⟩ := bind_ok.1 he
      rcases hpe : qty dm σ e with _ | ce
      · rw [hpe] at hfp; cases hfp
      · exact elab_derefFn hs hc ha hpe hfp ht (elab_peff hs hc e n ha hpe h1) h2 he
    refine Or.inl ?_
    simp only [qty] at ht
    cases hpe : qty dm σ e with
    | none => simp [hpe] at ht
    | some ce =>
    rw [hpe] at hfp
    simp only [hpe] at ht
    rw [elabExpr] at he
    split at he <;> try contradiction
    all_goals (rename_i hx; cases hx)
    · -- `&e`
      simp only [ite_true] at ht
      cases ce with
      | rv t' =>
        -- `&` of a function designator (§6.5.3.2p3)
        by_cases hfd : (fnDes σ e).isSome = true
        · simp only [hfd, ite_true, Option.some.injEq] at ht
          subst ht
          el_simp at he
          obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
          rcases elab_peff hs hc e n ha hpe h1 with hq | hb | ⟨-, t, ht0, k1, f1, tt, ev1⟩
          · exact absurd (elabExpr_fnDes ha hfd h1) (by rw [hq.2.1]; decide)
          · exact absurd hb.1 (by rw [fnDes_bfExpr hfd]; decide)
          · cases ht0
            simp only [f1, ite_true, pure, StateT.pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            refine ⟨k1, rfl, rfl, rfl, by simp [tt], ev1.mono fun m _ w m' fp hw => ?_⟩
            exact ⟨fp, by simpa [qrun] using hw⟩
        · simp [hfd] at ht
      | lv t q =>
      dsimp only at ht
      split at ht
      · cases ht
      cases ht
      el_simp at he
      obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨k1, f1, b1, l1, t1, q1, vol1, ev1, -⟩ := (elab_peff hs hc e n ha hpe h1).lv
      simp only [f1, b1, l1, Bool.false_eq_true, ite_false, Option.isSome_none] at he
      split at he
      · exact absurd he err_bind_ok
      simp only [StateT.get, StateT.bind, bind, pure, Except.bind, Except.pure] at he
      split at he
      · exact absurd he err_bind_ok
      simp only [StateT.get, StateT.bind, bind, StateT.pure, pure, Except.bind, Except.pure,
        (ha.keep k1).guard, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨k1, rfl, rfl, rfl, by simp [t1, q1, vol1], (QR.addrOf ev1).mono fun m _ w m' fp hw => ?_⟩
      exact ⟨fp, by simpa [qrun] using hw⟩
    · -- `*e`
      simp only [show ("*" : String) ≠ "&" by decide, ite_false, ite_true] at ht
      el_simp at he
      obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨v1, s1⟩, h2, he⟩ := bind_ok.1 he
      obtain ⟨k1, l1, f1, t1, ev1⟩ := (elab_peff hs hc e n ha hpe h1).rval hs hc ha hpe h2
      have hw := (qty_wf e hpe).vt
      have hg : s1.guard = false := k1.guard.trans ha.guard
      split at ht
      · rename_i q t hvt
        have hnp : fnTy σ.tags t = false := by
          cases hf : fnTy σ.tags t
          · rfl
          · obtain ⟨r, ps, v, rfl, -⟩ := fnTy_fun hf
            exact absurd ⟨rfl, by simp [fnPtrCl, hvt, funTy]⟩ hfp
        simp only [hnp, Bool.false_eq_true, ite_false, Option.ite_none_right_eq_some,
          Option.some.injEq] at ht
        obtain ⟨hot, rfl⟩ := ht
        have hot0 := hot
        obtain ⟨hot, hgate⟩ := Bool.and_eq_true_iff.1 hot
        replace hot := (Bool.and_eq_true_iff.1 hot).1
        have hnd : fnPtrCl (some ce) = false := by simp [fnPtrCl, hvt, opTy_funTy hot]
        rw [hvt] at t1 ev1 hw
        have hnf : isFunc t = false := by cases t <;> first | rfl | simp [opTy, objTy, flexTy] at hot
        have hnv : (t == .void) = false := by cases t <;> first | rfl | simp [opTy, objTy, flexTy] at hot
        unfold derefEV at he
        simp only [t1, hnf, hnv, Bool.false_eq_true, ite_false, bind, StateT.bind, get, getThe,
          MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind, hg, Bool.false_and] at he
        cases he
        have hl : QL dm ctx env (.deref v1.e) (fun m => qrun dm σ m (.unary "*" e)) :=
          (QL.deref ev1.numP).mono fun m _ w m' fp hw' =>
            ⟨fp, by simpa [qrun, qval, qrun_qconvN, qmap_pure, hpe, hnd] using hw'⟩
        refine ⟨k1, rfl, rfl, rfl, rfl, rfl, rfl, hl, .of (c := .lv t (.of q)) (by simp [qty, hpe, hvt]; simpa [and_assoc] using hot0) fun hld => ?_⟩
        have ih : ElabBelow dm σ ctx env (n + 1) := fun e n' _ => elab_peff hs hc e n'
        obtain ⟨hpu, hvc⟩ := ldFree_dir hgate hld
        exact ⟨by simpa [quietE] using pureE_quietE hpu, by simp [volIn, hpe, hvc], by
          simp only [effectFree]
          exact volBase_free (elab_vol hs hc ih e n (by omega) (pureE_quietE hpu) ha hpe · h1) hpe (by rw [hpe]; exact hvc) _ _ h2⟩
      · cases ht
    · -- `!e`
      simp only [show ("!" : String) ≠ "&" by decide, show ("!" : String) ≠ "*" by decide,
        ite_false] at ht
      split at ht
      · rename_i k hvt
        simp only [show ("!" : String) ≠ "+" by decide, show ("!" : String) ≠ "-" by decide,
          show ("!" : String) ≠ "~" by decide, or_self, ite_false, ite_true,
          Option.some.injEq] at ht
        subst ht
        el_simp at he
        obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
        obtain ⟨⟨v1, s1⟩, h2, he⟩ := bind_ok.1 he
        obtain ⟨k1, l1, f1, t1, ev1⟩ := (elab_peff hs hc e n ha hpe h1).rval hs hc ha hpe h2
        rw [hvt] at t1 ev1
        simp only [requireScalar_int t1, truth_int t1] at he
        cases he
        have hmap : (qty dm σ e).map Cl.vt = some (.int k) := by rw [hpe, ← hvt]; rfl
        refine ⟨k1, rfl, rfl, rfl, rfl, (QR.lnot hs.sane (QR.test_int ev1)).mono
          fun m _ w m' fp hw => ?_⟩
        refine ⟨fp, ?_⟩
        simpa [qrun, qval, qrun_qconvN, qmap_qmap, kindOfCl, fltOf, hpe, hvt, SV.toInt_int, Functor.map, qtest, show ("!" : String) ≠ "&" by decide, show ("!" : String) ≠ "*" by decide, show ("!" : String) ≠ "-" by decide, show ("!" : String) ≠ "~" by decide, ite_false, ite_true, pure, Except.pure] using hw
      · -- `!` of a floating value, compared with 0 (§6.5.3.3p5)
        rename_i k hvt
        simp only [show ("!" : String) ≠ "+" by decide, show ("!" : String) ≠ "-" by decide,
          or_self, ite_false, ite_true, Option.some.injEq] at ht
        subst ht
        el_simp at he
        obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
        obtain ⟨⟨v1, s1⟩, h2, he⟩ := bind_ok.1 he
        obtain ⟨k1, l1, f1, t1, ev1⟩ := (elab_peff hs hc e n ha hpe h1).rval hs hc ha hpe h2
        have hw := (qty_wf e hpe).vt
        rw [hvt] at t1 ev1 hw
        have hg : s1.guard = false := k1.guard.trans ha.guard
        simp only [requireScalar_test t1 rfl] at he
        obtain ⟨⟨e2, s2⟩, h3, he⟩ := bind_ok.1 he
        cases he
        have hmap : (qty dm σ e).map Cl.vt = some (.float k) := by rw [hpe, ← hvt]; rfl
        obtain ⟨k2, q2⟩ := truth_ok hs hc ha.fst t1 rfl (fun k' h => by cases h; exact hw) hg hmap ev1 h3
        refine ⟨k1.trans k2, rfl, rfl, rfl, rfl, (QR.lnot hs.sane q2).mono
          fun m _ w m' fp hw => ⟨fp, ?_⟩⟩
        simpa [qrun, qval, qrun_qconvN, qmap_qmap, kindOfCl, fltOf, hpe, hvt, Functor.map, show ("!" : String) ≠ "&" by decide, show ("!" : String) ≠ "*" by decide, show ("!" : String) ≠ "-" by decide, show ("!" : String) ≠ "+" by decide, show ("!" : String) ≠ "~" by decide, ite_false, ite_true, pure, Except.pure] using hw
      · -- `!` of a pointer, compared with a null pointer (§6.5.3.3p5)
        rename_i q t hvt
        simp only [ite_true, Option.some.injEq] at ht
        subst ht
        el_simp at he
        obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
        obtain ⟨⟨v1, s1⟩, h2, he⟩ := bind_ok.1 he
        obtain ⟨k1, l1, f1, t1, ev1⟩ := (elab_peff hs hc e n ha hpe h1).rval hs hc ha hpe h2
        rw [hvt] at t1 ev1
        have hg : s1.guard = false := k1.guard.trans ha.guard
        simp only [requireScalar_test t1 rfl, truth_test t1 rfl (by simp) hg] at he
        cases he
        have hmap : (qty dm σ e).map Cl.vt = some (.pointer q t) := by rw [hpe, ← hvt]; rfl
        refine ⟨k1, rfl, rfl, rfl, rfl, (QR.lnot hs.sane (QR.test (st := σ.fst) hmap rfl (by simp) ev1)).mono
          fun m _ w m' fp hw => ?_⟩
        refine ⟨fp, ?_⟩
        simpa [qrun, qval, qrun_qconvN, qmap_qmap, kindOfCl, fltOf, hpe, hvt, Functor.map, show ("!" : String) ≠ "&" by decide, show ("!" : String) ≠ "*" by decide, show ("!" : String) ≠ "-" by decide, show ("!" : String) ≠ "~" by decide, ite_false, ite_true, pure, Except.pure] using hw
      · cases ht
    · -- `+e`, `-e`, `~e`
      rename_i hn1 hn2 hn3
      have e1 : (op = "&") = False := eq_false hn1
      have e2 : (op = "*") = False := eq_false hn2
      simp only [e1, e2, ↓reduceIte] at ht
      split at ht
      · rename_i k hvt
        have hop : op = "+" ∨ op = "-" ∨ op = "~" := by
          by_cases hc' : op = "+" ∨ op = "-" ∨ op = "~"
          · exact hc'
          · simp only [hc', ↓reduceIte] at ht
            split at ht
            · exact absurd ‹_› hn3
            · cases ht
        simp only [hop, ↓reduceIte, Option.some.injEq] at ht
        subst ht
        el_simp at he
        obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
        obtain ⟨⟨v1, s1⟩, h2, he⟩ := bind_ok.1 he
        obtain ⟨k1, l1, f1, t1, ev1⟩ := (elab_peff hs hc e n ha hpe h1).rval hs hc ha hpe h2
        rw [hvt] at t1 ev1
        have hf : isFloat v1.t = false := by rw [t1]; rfl
        simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, kindOf_int t1,
          StateT.bind] at he
        have hd : s.dm = dm := ha.dm
        have evk := QR.toKind hs.sane hc t1 ev1 (k := dm.promote k) (promote_notChar ..)
        rcases hop with rfl | rfl | rfl
        · simp only [↓reduceIte, beq_self_eq_true, hd] at he
          cases he
          refine ⟨k1, rfl, rfl, rfl, rfl, evk.mono fun m _ w m' fp hw => ?_⟩
          refine ⟨fp, ?_⟩
          simpa [qrun, qval, qrun_qconvN, qmap_qmap, kindOfCl, fltOf, hpe, hvt, SV.toInt_int, Functor.map, show ("+" : String) ≠ "&" by decide, show ("+" : String) ≠ "*" by decide, show ("+" : String) ≠ "-" by decide, show ("+" : String) ≠ "~" by decide, show ("+" : String) ≠ "!" by decide, ite_false, pure, Except.pure] using hw
        · simp only [↓reduceIte, beq_self_eq_true, hd, show ("-" == "+") = false by decide,
            Bool.false_eq_true] at he
          cases he
          refine ⟨k1, rfl, rfl, rfl, rfl, (QR.neg hs.sane hc evk (promote_notChar ..)).mono fun m _ w m' fp hw => ?_⟩
          refine ⟨fp, ?_⟩
          simpa [qrun, qval, qrun_qconvN, qmap_qmap, kindOfCl, fltOf, hpe, hvt, SV.toInt_int, Functor.map, show ("-" : String) ≠ "&" by decide, show ("-" : String) ≠ "*" by decide, ite_false, ite_true, pure, Except.pure] using hw
        · simp only [↓reduceIte, beq_self_eq_true, hd, show ("~" == "+") = false by decide,
            show ("~" == "-") = false by decide, Bool.false_eq_true] at he
          cases he
          refine ⟨k1, rfl, rfl, rfl, rfl, (QR.bnot hs.sane hc evk (promote_notChar ..)).mono fun m _ w m' fp hw => ?_⟩
          refine ⟨fp, ?_⟩
          simpa [qrun, qval, qrun_qconvN, qmap_qmap, kindOfCl, fltOf, hpe, hvt, SV.toInt_int, Functor.map, show ("~" : String) ≠ "&" by decide, show ("~" : String) ≠ "*" by decide, show ("~" : String) ≠ "-" by decide, ite_false, ite_true, pure, Except.pure] using hw
      · -- `+e` and `-e` of a floating type (§6.5.3.3p2, p3)
        rename_i k hvt
        have hop : op = "+" ∨ op = "-" := by
          by_cases hc' : op = "+" ∨ op = "-"
          · exact hc'
          · simp only [hc', ↓reduceIte] at ht
            split at ht
            · exact absurd ‹_› hn3
            · cases ht
        simp only [hop, ↓reduceIte, Option.some.injEq] at ht
        subst ht
        el_simp at he
        obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
        obtain ⟨⟨v1, s1⟩, h2, he⟩ := bind_ok.1 he
        have hq1 := elab_peff hs hc e n ha hpe h1
        obtain ⟨k1, l1, f1, t1, ev1⟩ := hq1.rval hs hc ha hpe h2
        rw [hvt] at t1 ev1
        have hf : isFloat v1.t = true := by rw [t1]; rfl
        have hfl : fltOf (qty dm σ e) = some k := by simp [fltOf, hpe, hvt]
        rcases hop with rfl | rfl
        · simp only [hf, Bool.true_and, beq_self_eq_true, ↓reduceIte] at he
          have hnv : v1.nullVoid = false := by
            cases h : v1.nullVoid
            · rfl
            · have := (NVOk.null (hq1.rval_nv hs hc ha hpe h2) h).1
              rw [t1] at this; cases this
          cases he
          refine ⟨k1, f1, l1, NVOk.ofT hnv t1 rfl, t1, ev1.numF.mono fun m _ w m' fp hw => ⟨fp, ?_⟩⟩
          simpa [qrun, qval, qrun_qconvN, hfl, show ("+" : String) ≠ "&" by decide, show ("+" : String) ≠ "-" by decide] using hw
        · simp only [hf, Bool.true_and, beq_self_eq_true, show ("-" == "+") = false by decide,
            Bool.false_eq_true, ↓reduceIte] at he
          have he : fpNegC v1 (fcVal dm e) s1 = .ok (v, s') := by rw [← ha.dm]; exact he
          obtain ⟨k2, e2, q2⟩ := fpNeg_ok hs hc (ha.keep k1) hpe hvt t1 ev1 he
          rw [e2]
          exact ⟨k1.trans k2, rfl, rfl, rfl, rfl, q2⟩
      · simp at ht; exact absurd ht.1 hn3
      · cases ht
  | .comma a b, n + 1, s, c, v, s', ha, ht, he => by
    refine Or.inl ?_
    rw [qty_comma] at ht
    split at ht
    · rename_i cb hpa hpb
      cases ht
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨a0, sa0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨a1, sa1⟩, h2, he⟩ := bind_ok.1 he
      have ih : ElabBelow dm σ ctx env n := fun e n' _ => elab_peff hs hc e n'
      -- an operand evaluated as a void expression (§6.3.2.2p1)
      have dk : ∀ (x : Ast.Expr) {s0 s2 s3 : Elab.St} {w0 w : EV}, PAgrees dm σ s0 ctx env →
          discOk dm σ x = true → elabExpr n x s0 = .ok (w0, s2) → rval w0 s2 = .ok (w, s3) →
          PKeeps s0 s3 ∧ QD dm ctx env w.e (fun m => qdisc dm σ m x) := by
        intro x s0 s2 s3 w0 w ha0 hx h3 h4
        by_cases hk : ∃ f args, x = .call f args
        · obtain ⟨f, args, rfl⟩ := hk
          exact elab_callD hs hc ih ha0 hx h3 h4
        have hn : ∀ f args, x ≠ .call f args := fun f args h => hk ⟨f, args, h⟩
        simp only [discOk, vcallOk_not dm σ hn, Bool.or_false, Bool.and_eq_true] at hx
        obtain ⟨cx, hqx⟩ := Option.isSome_iff_exists.1 hx
        obtain ⟨k, -, -, -, ev⟩ := (elab_peff hs hc x n ha0 hqx h3).rval hs hc ha0 hqx h4
        refine ⟨k, ?_⟩
        simpa only [qdisc_qval dm σ hn, qval] using ev.qd
      -- the left operand, or the operand of a cast of it to `void` (§6.5.17p2)
      have key : ∃ e1, PKeeps s sa1 ∧
          QD dm ctx env e1 (fun m => qdisc dm σ m (voidArg a)) ∧
          (a1.e = e1 ∨ ∃ src, a1.e = .cast src .void e1) := by
        by_cases hv : ∃ tn x, a = .cast tn x ∧ voidName tn = true
        · obtain ⟨tn, x, rfl, hv⟩ := hv
          simp only [voidArg, hv, ↓reduceIte] at hpa ⊢
          cases n with
          | zero => rw [elabExpr] at h1; exact absurd h1 err_ok
          | succ n =>
          rw [elabExpr] at h1
          simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
            Except.pure, Except.bind] at h1
          rcases h0 : elabTypeName n tn s with _ | ⟨qt, s0⟩ <;>
            simp only [h0, reduceCtorEq] at h1
          obtain ⟨e0, hqt⟩ := elabTypeName_void hv h0
          subst s0
          rcases h3 : elabExpr n x s with _ | ⟨w0, s3⟩ <;> simp only [h3, reduceCtorEq] at h1
          rcases h4 : rval w0 s3 with _ | ⟨w, s4⟩ <;> simp only [h4, reduceCtorEq] at h1
          rw [hqt] at h1
          simp only [] at h1
          obtain ⟨rfl, rfl⟩ := h1
          rw [rval_plain rfl rfl, Except.ok.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          by_cases hk : ∃ f args, x = .call f args
          · obtain ⟨f, args, rfl⟩ := hk
            obtain ⟨k, ev⟩ := elab_callD hs hc (fun e n' h => ih e n' (by omega)) ha hpa h3 h4
            exact ⟨_, k, ev, .inr ⟨_, rfl⟩⟩
          have hn : ∀ f args, x ≠ .call f args := fun f args h => hk ⟨f, args, h⟩
          simp only [discOk, vcallOk_not dm σ hn, Bool.or_false, Bool.and_eq_true] at hpa
          obtain ⟨cx, hqx⟩ := Option.isSome_iff_exists.1 hpa
          obtain ⟨k, -, -, -, ev⟩ := (elab_peff hs hc x n ha hqx h3).rval hs hc ha hqx h4
          exact ⟨_, k, by simpa only [qdisc_qval dm σ hn, qval] using ev.qd, .inr ⟨_, rfl⟩⟩
        · have hva : voidArg a = a := by
            cases a with
            | cast tn x =>
              have : voidName tn = false := by
                cases h : voidName tn
                · rfl
                · exact absurd ⟨tn, x, rfl, h⟩ hv
              simp [voidArg, this]
            | _ => rfl
          rw [hva] at hpa ⊢
          obtain ⟨ka, eva⟩ := dk a ha hpa h1 h2
          exact ⟨_, ka, eva, .inl rfl⟩
      obtain ⟨e1, ka, eva, hae⟩ := key
      obtain ⟨⟨b0, sb0⟩, h3, he⟩ := bind_ok.1 he
      obtain ⟨⟨b1, sb1⟩, h4, he⟩ := bind_ok.1 he
      obtain ⟨kb, -, -, tb, evb⟩ :=
        (elab_peff hs hc b n (ha.keep ka) hpb h3).rval hs hc (ha.keep ka) hpb h4
      have nvb := (elab_peff hs hc b n (ha.keep ka) hpb h3).rval_nv hs hc (ha.keep ka) hpb h4
      cases he
      refine ⟨ka.trans kb, rfl, rfl, NVOk.of rfl (aggOk_comma nvb), tb, ?_⟩
      dsimp only
      rcases hae with hae | ⟨src, hae⟩ <;> rw [hae]
      · exact (QR.comma eva evb).mono fun m _ w m' fp hw =>
          ⟨fp, by simpa [qrun_comma, qval] using hw⟩
      · exact (QR.commaVoid eva evb).mono fun m _ w m' fp hw =>
          ⟨fp, by simpa [qrun_comma, qval] using hw⟩
    · cases ht
  | .cond c0 a b, n + 1, s, c, v, s', ha, ht, he => by
    refine Or.inl ?_
    have ht0 := ht
    simp only [qty] at ht
    split at ht
    · rename_i cc ca cb hpc hpa hpb
      obtain ⟨kc, hvc⟩ : ∃ kc, condTy cc.vt = .int kc := by
        split at ht <;> first | exact ⟨_, by assumption⟩ | cases ht
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨c1, sc1⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨c2, sc2⟩, h2, he⟩ := bind_ok.1 he
      obtain ⟨kc', -, -, tc, evc0⟩ := (elab_peff hs hc c0 n ha hpc h1).rval hs hc ha hpc h2
      -- the first operand, of a scalar type, compared with 0 (§6.5.15p2, p4)
      have htt : testTy cc.vt = true := by
        revert hvc; cases cc.vt <;> simp [condTy, testTy]
      have hmc : (qty dm σ c0).map Cl.vt = some cc.vt := by rw [hpc]; rfl
      have hg : sc2.guard = false := kc'.guard.trans ha.guard
      have wc := (qty_wf c0 hpc).vt
      simp only [requireScalar_test tc htt] at he
      obtain ⟨⟨ec, sc3⟩, htr, he⟩ := bind_ok.1 he
      obtain ⟨kt, evc⟩ := truth_ok hs hc ha.fst tc htt (fun k h => by rw [h] at wc; exact wc) hg hmc evc0 htr
      replace kc' := kc'.trans kt
      obtain ⟨⟨a0, sa0⟩, h3, he⟩ := bind_ok.1 he
      obtain ⟨⟨a1, sa1⟩, h4, he⟩ := bind_ok.1 he
      have ha1 := ha.keep kc'
      have nvA := (elab_peff hs hc a n ha1 hpa h3).rval_nv hs hc ha1 hpa h4
      obtain ⟨ka', lA, fA, tA, evA⟩ := (elab_peff hs hc a n ha1 hpa h3).rval hs hc ha1 hpa h4
      obtain ⟨⟨b0, sb0⟩, h5, he⟩ := bind_ok.1 he
      obtain ⟨⟨b1, sb1⟩, h6, he⟩ := bind_ok.1 he
      have nvB := (elab_peff hs hc b n (ha1.keep ka') hpb h5).rval_nv hs hc (ha1.keep ka') hpb h6
      obtain ⟨kb', lB, fB, tB, evB⟩ :=
        (elab_peff hs hc b n (ha1.keep ka') hpb h5).rval hs hc (ha1.keep ka') hpb h6
      have hk := kc'.trans (ka'.trans kb')
      have wa := (qty_wf a hpa).vt
      have wb := (qty_wf b hpb).vt
      split at ht
      · -- two integers (§6.5.15p5)
        rename_i ka kb _ hva hvb
        cases ht
        rw [hva] at tA evA
        rw [hvb] at tB evB
        simp only [tA, tB, isFloat, isArith, Bool.or_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, ha.dm, StateT.pure, pure, Except.pure] at he
        cases he
        refine ⟨hk, rfl, rfl, rfl, rfl, ?_⟩
        refine (QR.cond evc (QR.toKind hs.sane hc tA evA (commonKind_notChar ..)) (QR.toKind hs.sane hc tB evB (commonKind_notChar ..))).mono
          fun m _ w m' fp hw => ?_
        have hq : (qty dm σ (.cond c0 a b)).map Cl.vt = some (.int (dm.commonKind ka kb)) := by
          rw [ht0]; rfl
        exact ⟨fp, by simpa [qrun, qval, qrun_qconvN, kindOfCl, hpa, hpb, hva, hvb, hq, pure, Except.pure]
          using hw⟩
      · -- two pointers (§6.5.15p3, p6)
        rename_i qa ta qb tb _ hva hvb
        rw [hva] at tA evA wa
        rw [hvb] at tB evB wb
        split at ht
        rotate_left
        · -- a pointer to a function and a null pointer constant `(void *)0`
          have hpf : ∀ {q : Quals} {t : CType}, objTy σ.tags (.pointer q t) = true →
              funTy t = true → q = {} := by
            intro q t h hf
            rcases objTy_ptr.1 h with (rfl | h) | ⟨h, -⟩
            · cases hf
            · rw [opTy_funTy h] at hf; cases hf
            · exact h
          simp only [tA, tB, isFloat, isArith, Bool.or_false, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte] at he
          split at ht
          · rename_i hff hna
            cases ht
            have na := nv_voidNull hs.sane ha1.ice h3 h4 nvA hna
            obtain ⟨na1, na2⟩ := NVOk.null nvA na
            rw [tA] at na1
            cases na1
            obtain rfl := hpf wb (by simp [funTy] at hff ⊢; exact hff.1)
            have hq : (qty dm σ (.cond c0 a b)).map Cl.vt = some (.pointer {} tb) := by
              rw [ht0]; rfl
            simp only [na, ↓reduceIte, Bool.false_or, StateT.bind, StateT.pure, bind, Except.bind, pure,
              Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            refine ⟨hk, rfl, rfl, rfl, rfl, ?_⟩
            have h1 := QR.condPtrArm hc hpa ha nvA hva tA evA (q := {}) (u := tb) (.inl na)
            have h2 := QR.condPtrArm hc hpb ha nvB hvb tB evB (.inr (.inl rfl))
            simp only [na, ↓reduceIte] at h1
            exact (QR.cond evc h1 h2).mono fun m _ w m' fp hw =>
              ⟨fp, by simpa [qrun, qvalN, qval, qrun_qconvN, qnum_idem, hq] using hw⟩
          · split at ht
            · rename_i hff hna hnb
              cases ht
              have nb := nv_voidNull hs.sane (ha1.keep ka').ice h5 h6 nvB hnb
              obtain ⟨nb1, nb2⟩ := NVOk.null nvB nb
              rw [tB] at nb1
              cases nb1
              obtain rfl := hpf wa (by simp [funTy] at hff ⊢; exact hff.1)
              have na : a1.nullVoid = false := by
                cases hn : a1.nullVoid
                · rfl
                · obtain ⟨na1, -⟩ := NVOk.null nvA hn
                  rw [tA] at na1
                  cases na1
                  exact absurd rfl hff
              have hq : (qty dm σ (.cond c0 a b)).map Cl.vt = some (.pointer {} ta) := by
                rw [ht0]; rfl
              simp only [na, nb, ↓reduceIte, Bool.or_false, Bool.false_eq_true, StateT.bind,
                StateT.pure, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              refine ⟨hk, rfl, rfl, rfl, rfl, ?_⟩
              have h1 := QR.condPtrArm hc hpa ha nvA hva tA evA (.inr (.inl rfl))
              have h2 := QR.condPtrArm hc hpb ha nvB hvb tB evB (q := {}) (u := ta) (.inl nb)
              simp only [na, Bool.false_eq_true, ↓reduceIte] at h1
              simp only [nb, ↓reduceIte] at h2
              exact (QR.cond evc h1 h2).mono fun m _ w m' fp hw =>
                ⟨fp, by simpa [qrun, qvalN, qval, qrun_qconvN, qnum_idem, hq] using hw⟩
            · cases ht
        rename_i hff
        by_cases hfn : funTy ta = true ∧ ta = tb
        · -- two pointers to functions of the same type
          obtain ⟨hfa, rfl⟩ := hfn
          have hpq : ∀ {q : Quals}, objTy σ.tags (.pointer q ta) = true → q = {} := by
            intro q h
            rcases objTy_ptr.1 h with (rfl | h) | ⟨h, -⟩
            · cases hfa
            · rw [opTy_funTy h] at hfa; cases hfa
            · exact h
          obtain rfl := hpq wa
          obtain rfl := hpq wb
          simp only [condPtr, ↓reduceIte, Option.map_some, Option.some.injEq] at ht
          subst ht
          have hq : (qty dm σ (.cond c0 a b)).map Cl.vt = some (.pointer {} ta) := by
            rw [ht0]; rfl
          have hnv : ∀ {x : Ast.Expr} {v : EV}, NVOk x v = true → v.t = .pointer {} ta →
              v.nullVoid = false := by
            intro x v nv tv
            cases hn : v.nullVoid
            · rfl
            · have := (NVOk.null nv hn).1
              rw [tv] at this
              cases this
              cases hfa
          simp only [tA, tB, isFloat, isArith, Bool.or_false, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, compatible_ptr wa, compositeTy_self, hnv nvA tA, hnv nvB tB, StateT.bind, StateT.pure, bind, Except.bind,
            pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, beq_self_eq_true] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨hk, rfl, rfl, rfl, rfl, (QR.cond evc evA.numP evB.numP).mono fun m _ w m' fp hw => ?_⟩
          exact ⟨fp, by simpa [qrun, qval, qrun_qconvN, hq, condArm, ptrConvRun, hpa, hpb, hva, hvb] using hw⟩
        replace hff : funTy ta = false ∧ funTy tb = false := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hff
          rcases hff with h | rfl
          · exact h
          · cases h : funTy ta
            · exact ⟨rfl, rfl⟩
            · exact absurd ⟨h, rfl⟩ hfn
        replace wa := objTy_ptr_old wa hff.1
        replace wb := objTy_ptr_old wb hff.2
        simp only [tA, tB, isFloat, isArith, Bool.or_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte] at he
        obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.1 ht
        obtain ⟨q, u, rfl, hsel⟩ := condPtr_sel
          (fun _ hn => nv_voidNull hs.sane ha1.ice h3 h4 nvA hn)
          (fun _ hn => nv_voidNull hs.sane (ha1.keep ka').ice h5 h6 nvB hn) wa wb hT
        rw [hsel] at he
        simp only [StateT.bind, StateT.pure, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨hk, rfl, rfl, rfl, rfl, ?_⟩
        have hq : (qty dm σ (.cond c0 a b)).map Cl.vt = some (.pointer q u) := by
          rw [ht0]; rfl
        have hfu : funTy u = false := by
          have : u = ta ∨ u = tb ∨ u = .void := by
            simp only [condPtr] at hT
            split at hT
            · cases hT; exact .inl rfl
            · split at hT <;> (try split at hT) <;> cases hT <;> simp
          rcases this with rfl | rfl | rfl
          · exact hff.1
          · exact hff.2
          · rfl
        have hu := objTy_ptee (E := σ.tags) (q := q) (u := u) (by
          have := qty_wf _ ht0
          exact this) hfu
        refine (QR.cond evc (QR.condPtrArm hc hpa ha nvA hva tA evA (.inr (.inr hu)))
          (QR.condPtrArm hc hpb ha nvB hvb tB evB (.inr (.inr hu)))).mono fun m _ w m' fp hw => ?_
        exact ⟨fp, by simpa [qrun, qvalN, qval, qrun_qconvN, qnum_idem, hq] using hw⟩
      · -- a pointer and a null pointer constant (§6.5.15p3, p6)
        rename_i qa ta kb _ hva hvb
        split at ht
        · cases ht
          rw [hva] at tA evA
          rw [hvb] at tB evB
          simp only [tA, tB, isFloat, isArith, Bool.or_false, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte] at he
          obtain ⟨⟨z, s7⟩, h7, he⟩ := bind_ok.1 he
          obtain ⟨rfl, hz⟩ := isNullConst_int tB lB fB (NVOk.int nvB tB) h7
          cases z
          · simp [err, throw, throwThe, MonadExceptOf.throw] at he
            all_goals cases he
          obtain ⟨hice, k0, hcv⟩ := hz rfl
          have hb := ha.keep hk
          rw [hb.dm, hb.tenv] at hcv
          simp only [↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨hk, rfl, rfl, rfl, rfl, ?_⟩
          have hq : (qty dm σ (.cond c0 a b)).map Cl.vt = some (.pointer qa ta) := by
            rw [ht0]; rfl
          refine (QR.cond evc evA.numP (QR.nullConvN hs hc ha.ctenv evB (iceExpr_closed _ hice)
            hcv)).mono fun m _ w m' fp hw => ?_
          exact ⟨fp, by simpa [qrun, qval, qrun_qconvN, hq, condArm, ptrConvRun, hpa, hpb, hva, hvb] using hw⟩
        · cases ht
      · -- a null pointer constant and a pointer (§6.5.15p3, p6)
        rename_i ka qb tb _ hva hvb
        split at ht
        · cases ht
          rw [hva] at tA evA
          rw [hvb] at tB evB
          simp only [tA, tB, isFloat, isArith, Bool.or_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte] at he
          obtain ⟨⟨z, s7⟩, h7, he⟩ := bind_ok.1 he
          obtain ⟨rfl, hz⟩ := isNullConst_int tA lA fA (NVOk.int nvA tA) h7
          cases z
          · simp [err, throw, throwThe, MonadExceptOf.throw] at he
            all_goals cases he
          obtain ⟨hice, k0, hcv⟩ := hz rfl
          have hb := ha.keep hk
          rw [hb.dm, hb.tenv] at hcv
          simp only [↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨hk, rfl, rfl, rfl, rfl, ?_⟩
          have hq : (qty dm σ (.cond c0 a b)).map Cl.vt = some (.pointer qb tb) := by
            rw [ht0]; rfl
          refine (QR.cond evc (QR.nullConvN hs hc ha.ctenv evA (iceExpr_closed _ hice) hcv)
            evB.numP).mono fun m _ w m' fp hw => ?_
          exact ⟨fp, by simpa [qrun, qval, qrun_qconvN, hq, condArm, ptrConvRun, hpa, hpb, hva, hvb] using hw⟩
        · cases ht
      · -- two structures or two unions of the same type (§6.5.15p3, p5)
        rename_i ka ta kb tb _ hva hvb
        split at ht
        · rename_i hkt
          obtain ⟨rfl, rfl⟩ := hkt
          cases ht
          rw [hva] at tA evA
          rw [hvb] at tB evB
          simp only [tA, tB, isFloat, isArith, Bool.or_false, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, beq_self_eq_true, StateT.pure, pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have hq : (qty dm σ (.cond c0 a b)).map Cl.vt = some (.composite ka ta) := by
            rw [ht0]; rfl
          refine ⟨hk, rfl, rfl, NVOk.of rfl (aggOk_cond nvA tA nvB tB), rfl,
            (QR.cond evc (evA.num fun k e => by cases e) (evB.num fun k e => by cases e)).mono fun m _ w m' fp hw => ?_⟩
          exact ⟨fp, by simpa [qrun, qvalN, qval, qrun_qconvN, qnum_idem, hq] using hw⟩
        · cases ht
      all_goals try (cases ht; done)
      -- arithmetic operands, one of them of a floating type (§6.5.15p3, p5)
      all_goals
        rename_i hva hvb
        obtain ⟨K, hK, hft, hfa, hfb, rfl⟩ : ∃ K, K = fcomTy ca.vt cb.vt ∧ fltConv ca.vt cb.vt = true ∧
            fltConv (.float K) ca.vt = true ∧ fltConv (.float K) cb.vt = true ∧ c = .rv (.float K) := by
          cases ht
          exact ⟨_, rfl, by rw [hva, hvb]; rfl, by rw [hva]; rfl, by rw [hvb]; rfl, by rw [hva, hvb]; rfl⟩
        have hq : (qty dm σ (.cond c0 a b)).map Cl.vt = some (.float K) := by rw [ht0]; rfl
        obtain ⟨z1, z2, z3⟩ := arithTy_flt hft wa wb
        have hif : ((isFloat a1.t || isFloat b1.t) && isArith a1.t && isArith b1.t) = true := by
          rw [tA, tB, hva, hvb]; rfl
        simp only [hif, ↓reduceIte] at he
        obtain ⟨⟨T, s7⟩, h7, he⟩ := bind_ok.1 he
        rw [tA, tB, commonType_flt z1 z2 z3] at h7
        cases h7
        obtain ⟨⟨x, s8⟩, h8, he⟩ := bind_ok.1 he
        obtain ⟨⟨y, s9⟩, h9, he⟩ := bind_ok.1 he
        cases he
        rw [← hK] at h8 h9
        have hoK : objTy σ.tags (.float K) = true := by rw [hK]; exact fcomTy_frag z1 z2 z3
        obtain ⟨k8, q8⟩ := arithConv_ok hs hc (ha.keep hk) hpa hfa hoK tA evA h8
        obtain ⟨k9, q9⟩ := arithConv_ok hs hc (ha.keep (hk.trans k8)) hpb hfb hoK tB evB h9
        rw [← ptrConvRun_fltN _ (by rw [hpa]; rfl) hfa] at q8
        rw [← ptrConvRun_fltN _ (by rw [hpb]; rfl) hfb] at q9
        rw [← hK]
        refine ⟨(hk.trans k8).trans k9, rfl, rfl, rfl, rfl, (QR.cond evc q8 q9).mono fun m _ w m' fp hw => ?_⟩
        exact ⟨fp, by simpa [qrun, qvalN, qval, qrun_qconvN, qnum_idem, hq] using hw⟩
    · cases ht
  | .member e arrow f, n + 1, s, c, v, s', ha, ht, he => by
    simp only [qty] at ht
    split at ht
    · rename_i ce hpe
      split at ht
      · rename_i k tag q hb
        split at ht
        · rename_i o t c' hm
          refine Or.inl ?_
          have hbm0 : bfMem dm σ e arrow f = none := by simp [bfMem, hpe, hb, member_bfOf hm]
          have hbmV : bfMemV dm σ e arrow f = none := by simp [bfMemV, hpe, hb, member_bfOfV hm]
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
          obtain ⟨hot, rfl⟩ := ht
          have hqE : qty dm σ (.member e arrow f) = some (.lv t (q.or c')) := by
            have hot' := hot
            rw [hpe] at hot'
            simp only [qty, hpe, hb, hm]; rw [if_pos hot']
          have hgate := (Bool.and_eq_true_iff.1 hot).2
          have ih : ElabBelow dm σ ctx env (n + 1) := fun e n' _ => elab_peff hs hc e n'
          cases arrow with
          | false =>
            cases ce with
            | rv _ => simp [Cl.base] at hb
            | lv t0 q0 =>
              simp only [Cl.base, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                Prod.mk.injEq] at hb
              obtain ⟨rfl, rfl⟩ := hb
              rw [elabExpr] at he
              el_simp at he
              obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
              obtain ⟨k1, f1, b1, l1, t1, q1, vol1, ev1, -⟩ := (elab_peff hs hc e n ha hpe h1).lv
              have ha1 := ha.keep k1
              dsimp only at he
              simp only [l1, t1] at he
              obtain ⟨ce1, hch, hx⟩ := selectMarked_agree ha1 t1 hm he
              cases hx
              refine ⟨k1, rfl, rfl, rfl, rfl, by simp [q1], by simp [vol1], ?_, .of hqE fun hld => ?_⟩
              rotate_left
              · obtain ⟨hpu, hvc⟩ := ldFree_dir hgate hld
                exact ⟨by simpa [quietE] using pureE_quietE hpu, by rw [volIn_memV hbmV]; exact hvc,
                  by rw [hch.free]; exact (elab_vol hs hc ih e n (by omega) (pureE_quietE hpu) ha hpe (by simpa [volBase] using hvc) h1).1⟩
              refine (QL.chain hc hch ev1).mono fun m _ w m' fp hw => ?_
              refine ⟨fp, ?_⟩
              simp only [qrun, hbmV, hbm0, Bool.false_eq_true, ↓reduceIte] at hw
              simp only [hpe, Option.bind_some, Cl.base, Bool.false_eq_true, ↓reduceIte, hm] at hw
              exact hw
          | true =>
            simp only [Cl.base, ↓reduceIte] at hb
            split at hb
            · rename_i q' t' hvt
              simp only [Option.some.injEq, Prod.mk.injEq] at hb
              obtain ⟨rfl, rfl⟩ := hb
              have hw := (qty_wf e hpe).vt
              rw [hvt] at hw
              replace hw := objTy_ptr_comp hw
              rw [elabExpr] at he
              el_simp at he
              obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
              simp only [↓reduceIte] at h1
              obtain ⟨⟨va, sa⟩, h2, h1⟩ := bind_ok.1 h1
              obtain ⟨⟨vb, sb⟩, h3, h1⟩ := bind_ok.1 h1
              obtain ⟨kb, lb, fb, tb, evb⟩ := (elab_peff hs hc e n ha hpe h2).rval hs hc ha hpe h3
              have hab := ha.keep kb
              rw [hvt] at tb evb
              dsimp only at h1
              rw [derefEV_eq tb (σ := σ) (by simpa using hw) sb hab.guard] at h1
              cases h1
              dsimp only at he
              obtain ⟨ce1, hch, hx⟩ := selectMarked_agree hab rfl hm he
              cases hx
              refine ⟨kb, rfl, rfl, rfl, rfl, rfl, rfl, ?_, .of hqE fun hld => ?_⟩
              rotate_left
              · obtain ⟨hpu, hvc⟩ := ldFree_dir hgate hld
                have hf := volBase_free (elab_vol hs hc ih e n (by omega) (pureE_quietE hpu) ha hpe · h2) hpe
                  (by simpa [volBase] using hvc) _ _ h3
                exact ⟨by simpa [quietE] using pureE_quietE hpu, by rw [volIn_memV hbmV]; exact hvc,
                  by rw [hch.free]; simpa [effectFree] using hf⟩
              refine (QL.chain hc hch (QL.deref evb)).mono
                fun m _ w m' fp hw => ?_
              refine ⟨fp, ?_⟩
              simp only [qrun, hbmV, hbm0, ↓reduceIte, qval_def] at hw
              simp only [hpe, Option.bind_some, Cl.base, ↓reduceIte, hvt, hm] at hw
              exact hw
            · cases hb
        · split at ht
          · -- a volatile bit-field, read by its unit (§6.7.3p7)
            rename_i b u hbf
            cases ht
            exact Or.inr (Or.inl (elab_vbRead hs hc (fun e n' _ => elab_peff hs hc e n') ha hpe hb hbf he))
          -- a bit-field (§6.5.2.3p3, p4), read (§6.3.2.1p2)
          split at ht
          · rename_i b hbf
            by_cases hbb : ((bfDir e (volBase arrow (volIn dm σ e) (qty dm σ e)) || (!pureE e || (volBase arrow (volIn dm σ e) (qty dm σ e)).isSome) && (placePtr σ).isSome) && !q.volatile) = true
            · rw [ite_eq_left hbb] at ht
              cases ht
              rw [Bool.and_eq_true, Bool.not_eq_true'] at hbb
              obtain ⟨hok, hqv⟩ := hbb
              have ih : ElabBelow dm σ ctx env (n + 1) := fun e n' _ => elab_peff hs hc e n'
              exact Or.inr (Or.inl (elab_bfRead hs hc ih ha hpe (hpe ▸ hok) hb hqv hbf he))
            · rw [ite_eq_right hbb] at ht
              cases ht
          · split at ht
            · -- a flexible array member (§6.7.2.1p18)
              rename_i hm _ _ _ _ _ o t c' hfm
              refine Or.inl ?_
              simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at ht
              obtain ⟨⟨⟨hot, hvt⟩, hor⟩, rfl⟩ := ht
              have hbm0 : bfMem dm σ e arrow f = none := by
                have := flexOf_bfOf (dm := dm) ha.flex.2 hfm
                simp [bfMem, hpe, hb, this]
              have hbmV : bfMemV dm σ e arrow f = none := by
                simp [bfMemV, hpe, hb, flexOf_bfOfV (dm := dm) ha.flex.2 hfm]
              have hE : sizeAlign dm ctx.tenv t = sizeAlign dm σ.tags t := by
                obtain ⟨a, h, -⟩ := objTy_size hs _ ha.pos _ hot
                rw [h]; exact sizeAlign_ext ha.ctenv _ h
              cases arrow with
              | false =>
                cases ce with
                | rv _ => simp [Cl.base] at hb
                | lv t0 q0 =>
                  simp only [Cl.base, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
                  obtain ⟨rfl, rfl⟩ := hb
                  rw [elabExpr] at he
                  el_simp at he
                  obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
                  obtain ⟨k1, f1, b1, l1, t1, q1, vol1, ev1, -⟩ := (elab_peff hs hc e n ha hpe h1).lv
                  have ha1 := ha.keep k1
                  dsimp only at he
                  simp only [l1, t1] at he
                  have hx := selectMember_flex ha1.mem t1 hfm (selectMarked_flex ha1.mem t1 hfm he)
                  cases hx
                  refine ⟨k1, rfl, rfl, rfl, rfl, by simp [q1], by simp [vol1], ?_, .nld ldVol_arr⟩
                  rw [ha1.dm, pdKind_eq]
                  refine (QL.flexMember (σ := σ) hs.sane hc hE (by simpa using hor) ev1).mono fun m _ w m' fp hw => ⟨fp, ?_⟩
                  simp only [qrun, hbmV, hbm0, Bool.false_eq_true, ↓reduceIte] at hw
                  simp only [hpe, Option.bind_some, Cl.base, Bool.false_eq_true, ↓reduceIte, hm, hfm] at hw
                  exact hw
              | true =>
                simp only [Cl.base, ↓reduceIte] at hb
                split at hb
                · rename_i q' t' hvt'
                  simp only [Option.some.injEq, Prod.mk.injEq] at hb
                  obtain ⟨rfl, rfl⟩ := hb
                  have hw := (qty_wf e hpe).vt
                  rw [hvt'] at hw
                  replace hw := objTy_ptr_comp hw
                  rw [elabExpr] at he
                  el_simp at he
                  obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
                  simp only [↓reduceIte] at h1
                  obtain ⟨⟨va, sa⟩, h2, h1⟩ := bind_ok.1 h1
                  obtain ⟨⟨vb, sb⟩, h3, h1⟩ := bind_ok.1 h1
                  obtain ⟨kb, lb, fb, tb, evb⟩ := (elab_peff hs hc e n ha hpe h2).rval hs hc ha hpe h3
                  have hab := ha.keep kb
                  rw [hvt'] at tb evb
                  dsimp only at h1
                  rw [derefEV_eq tb (σ := σ) (by simpa using hw) sb hab.guard] at h1
                  cases h1
                  dsimp only at he
                  have hx := selectMember_flex hab.mem rfl hfm (selectMarked_flex hab.mem rfl hfm he)
                  cases hx
                  refine ⟨kb, rfl, rfl, rfl, rfl, rfl, rfl, ?_, .nld ldVol_arr⟩
                  rw [hab.dm, pdKind_eq]
                  refine (QL.flexMember (σ := σ) hs.sane hc hE (by simpa using hor) (QL.deref evb)).mono fun m _ w m' fp hw => ⟨fp, ?_⟩
                  simp only [qrun, hbmV, hbm0, ↓reduceIte, qval_def] at hw
                  simp only [hpe, Option.bind_some, Cl.base, ↓reduceIte, hvt', hm, hfm] at hw
                  exact hw
                · cases hb
            · cases ht
      · -- a member of a value that is no lvalue (§6.5.2.3p3)
        cases arrow with
        | true => simp at ht
        | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ht
        rcases rvCl_some _ _ ht with ⟨o, t, hrm, rfl⟩ | ⟨hrm, b, hrb, rfl⟩
        rotate_left
        · exact Or.inl (elab_valBit hs hc (fun e n' _ => elab_peff hs hc e n') ha hpe hrm hrb he)
        obtain ⟨k, tag, c0, n1, al, sz, al', hce, hm, hsz, hst, hag, hsc, hob, ho, -, hal, hd, hoa⟩ :=
          rvMem_some _ _ hrm
        cases hce
        refine Or.inl ?_
        have hbm0 : bfMem dm σ e false f = none := by simp [bfMem, hpe, Cl.base]
        have hbmV : bfMemV dm σ e false f = none := by simp [bfMemV, hpe, Cl.base]
        rw [elabExpr] at he
        el_simp at he
        obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
        rcases elab_peff hs hc e n ha hpe h1 with hR | ⟨-, k', hk', -⟩ | ⟨-, t', hk', -⟩
        rotate_left
        · cases hk'
        · cases hk'
        obtain ⟨k1, f1, l1, nv1, t1, ev1⟩ := hR
        obtain ⟨a, haa⟩ := NVOk.agg nv1 t1 hag
        have ha1 := ha.keep k1
        dsimp only at he
        simp only [l1, t1, valMember, haa, bind, StateT.bind, get, getThe, MonadStateOf.get,
          StateT.get, pure, Except.pure] at he
        obtain ⟨⟨m0, s1⟩, hsel, he⟩ := mbind_ok.1 he
        obtain ⟨ce1, hch, hx⟩ := selectMember_agree ha1 rfl hm hsel
        cases hx
        simp only [Bool.false_or, Bool.or_self] at he
        have hrv : v = { e := .load t ce1, t := t } ∧ s' = s0 := by
          cases t with
          | int k0 =>
            simp only [rval, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind,
              Bool.false_eq_true, Bool.not_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at he
            exact ⟨he.1.symm, he.2.symm⟩
          | pointer q0 t0 =>
            simp only [rval, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind,
              Bool.false_eq_true, Bool.not_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at he
            exact ⟨he.1.symm, he.2.symm⟩
          | composite k0 tag0 =>
            simp only [rval, isComplete, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
              Except.bind, ha1.dm, ha1.tenv, hst, pure, StateT.pure, Except.pure, Option.isSome_some,
              Bool.false_eq_true, Bool.not_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at he
            exact ⟨he.1.symm, he.2.symm⟩
          | float k0 =>
            cases k0 <;>
              simp only [rval, Elab.Fp.repr, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind,
                Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at he <;>
              exact ⟨he.1.symm, he.2.symm⟩
          | _ => simp [scalarTy, compTy] at hsc
        obtain ⟨rfl, rfl⟩ := hrv
        have hs0 : 0 < sz := by
          obtain ⟨_, h2, h3⟩ := objTy_size hs σ.tags ha.pos t hob
          rw [hst] at h2; cases h2; exact h3
        refine ⟨k1, rfl, rfl, ?_, rfl, ?_⟩
        · refine NVOk.of rfl ?_
          cases t with
          | composite k0 tag0 =>
            simp only [aggOk, valAddr, and_self, ↓reduceIte, Option.isSome_some, Bool.or_true, Bool.true_and,
              Option.bind_some, adRead, asgE]
            cases hag' : asgE e with
            | false => rfl
            | true =>
              obtain ⟨a', haa', hx⟩ := NVOk.asg nv1 t1 hag'
              rw [haa] at haa'
              cases haa'
              simpa using hch.lvRead (by simpa only [lvRead] using hx) id
          | _ => rfl
        refine (QR.valMember hs hc ha.ctenv ev1 haa hsz hch hsc hst hs0 ho hal hd hoa).mono
          fun m _ w m' fp hw => ⟨fp, ?_⟩
        simpa only [qrun, hbmV, hbm0, hpe, Option.bind_some, Cl.base, Bool.false_eq_true, ↓reduceIte,
          hrm] using hw
    · cases ht
  | .call f args, 1, s, c, v, s', ha, ht, he => by
    rw [elabExpr] at he
    el_simp at he
    cases h0 : elabExpr 0 (Ast.oldFn f).2 s with
    | error => simp [h0] at he
    | ok x => rw [elabExpr] at h0; exact absurd h0 err_ok
  | .call f args, n + 2, s, c, v, s', ha, ht, he => by
    refine Or.inl ?_
    have ih : ElabBelow dm σ ctx env (n + 2) := fun e n' _ => elab_peff hs hc e n'
    simp only [qty_callId, callCl] at ht
    split at ht
    · rename_i g r ps hf
      split at ht
      · rename_i hb
        cases ht
        simp only [Bool.and_eq_true] at hb
        obtain ⟨⟨-, hpt⟩, hqa⟩ := hb
        obtain ⟨x, _, hfx, hr, hσ⟩ := fnId_some hf
        obtain ⟨p, hx, ⟨h8, hw⟩, hp, hcall⟩ := ha.fn x g r ps _ hσ
        generalize hcore : g = core at hx hp
        rw [ha.dm] at hcall
        obtain ⟨named, hargs, rfl⟩ :=
          elabExpr_call hx hw hr ha.guard (qtyArgs_length args ps hqa) h8 (qtyArgs_callForm hqa h8) hfx he
        have k0 : PKeeps s { s with refs := core :: s.refs } :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, rfl, rfl⟩
        obtain ⟨k1, hes, hQ⟩ := argsOf_qargsB hs hc ih args ps 1 _ s' named (ha.keep k0) hqa
          (List.all_eq_true.1 hpt) hargs
        rw [hes, ite_self]
        refine ⟨k0.trans k1, rfl, rfl, NVOk.of rfl (by cases r <;> rfl), rfl, (QR.call hp hQ hcall).mono
          fun m _ x m' fp hx => ⟨fp, ?_⟩⟩
        simpa only [qrun_callId, callRun, hf, Bool.false_eq_true, ↓reduceIte] using hx
      · cases ht
    · rename_i hf
      rcases hq : qty dm σ f with _ | cf0
      · simp [hq, callTy] at ht
      rw [hq] at ht
      rcases hct : callTy (some cf0) (fun _ => qtyProm dm σ args) with _ | cf
      · simp [hct] at ht
      simp only [hct, Option.map_some] at ht
      split at ht
      · rename_i pq r ps w hvt
        simp only [Option.some.injEq] at hvt
        split at ht
        · rename_i hb
          cases ht
          simp only [Bool.and_eq_true] at hb
          obtain ⟨⟨⟨hobj, -⟩, -⟩, hqa⟩ := hb
          obtain ⟨fe, ces, t, k, rfl, hF, hQ⟩ := elab_callP hs hc ih ha hq hct hvt hobj hqa he
          refine ⟨k, rfl, rfl, NVOk.of rfl (by cases r <;> rfl), rfl, (QR.callP (σ := σ) hF hQ (objTy_fnPtr hobj).1 fun g r ps hg => ?_).mono
            fun m _ x m' fp hx => ⟨fp, ?_⟩⟩
          · have := ha.sigs g r ps hg; rwa [ha.dm] at this
          · simpa only [qrun_callId, callRun, hf, hq, hct, hvt, Option.map_some, Bool.false_eq_true,
              ↓reduceIte, qval] using hx
        · cases ht
      · cases ht
  | .cast tn e, n + 1, s, c, v, s', ha, ht, he => by
    refine Or.inl ?_
    simp only [qty, castCl] at ht
    cases hpe : qty dm σ e with
    | none =>
      rcases htn : ltyName σ.stags σ.tds tn with _ | t
      · simp [hpe, htn] at ht
      · cases t <;> simp [hpe, htn] at ht
    | some ce =>
    rcases htn : ltyName σ.stags σ.tds tn with _ | t
    · simp [hpe, htn] at ht
    simp only [hpe, htn] at ht
    rw [elabExpr] at he
    el_simp at he
    rcases h0 : elabTypeName n tn s with _ | ⟨qt, s0⟩ <;> simp only [h0, reduceCtorEq] at he
    obtain ⟨e0, hqt⟩ := elabTypeName_ltyName ha.stag ha.tdef htn h0
    rw [e0] at he
    rcases h1 : elabExpr n e s with _ | ⟨v0, s1⟩ <;> simp only [h1, reduceCtorEq] at he
    rcases h2 : rval v0 s1 with _ | ⟨v1, s2⟩ <;> simp only [h2, reduceCtorEq] at he
    have hq := elab_peff hs hc e n ha hpe h1
    have nv := hq.rval_nv hs hc ha hpe h2
    obtain ⟨k1, l1, f1, t1, ev1⟩ := hq.rval hs hc ha hpe h2
    rw [hqt] at he
    have ha2 := ha.keep k1
    cases t with
    | int k =>
      rcases hvt : ce.vt with _ | ka | _ | ⟨q', t'⟩ | _ | _ | _ <;> simp only [hvt, reduceCtorEq] at ht
      · simp only [Option.some.injEq] at ht
        subst ht
        rw [hvt] at t1 ev1
        simp only [t1, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨k1, rfl, rfl, rfl, rfl, (QR.toKindC hs.sane hc t1 ev1).mono fun m _ w m' fp hw => ?_⟩
        rw [qrun_cast, castRun_nf htn (vt := .int ka) (by rw [hpe, ← hvt]; rfl) rfl] at hw
        simp only [castRun, htn, qval_def] at hw
        exact ⟨fp, by simpa [hpe, hvt, pure, Except.pure] using hw⟩
      · -- a floating value to an integer type (§6.3.1.4p1, §6.3.1.2)
        simp only [Option.some.injEq] at ht
        subst ht
        have hot : objTy σ.tags (.int k) = true := rfl
        have hf : fltConv (.int k) ce.vt = true := by rw [hvt]; rfl
        have he : ∃ x, Elab.arithConv (.int k) { v1 with src := some e } s2 = .ok (x, s') ∧ v = { e := x, t := .int k } := by
          simp only [t1, hvt] at he
          obtain ⟨x, s3, h3, he⟩ := st_bind_ok.1 he
          cases he
          exact ⟨x, by rw [← h3, ← hvt, ← t1], rfl⟩
        obtain ⟨x, h3, rfl⟩ := he
        obtain ⟨k3, q3⟩ := arithConv_ok hs hc ha2 hpe hf hot t1 ev1 h3
        refine ⟨k1.trans k3, rfl, rfl, rfl, rfl, q3.mono fun m _ w m' fp hw => ⟨fp, ?_⟩⟩
        rw [qrun_cast, castRun_flt htn (by rw [hpe]; rfl) hf] at hw
        rw [ptrConvRun_flt _ (by rw [hpe]; rfl) hf]
        exact hw
      · simp only [Option.some.injEq] at ht
        subst ht
        rw [hvt] at t1 ev1
        rcases hoff : offCast dm σ tn e with _ | o
        rotate_left
        · -- `offsetof` (§7.19p3): the elaborator folds the address
          obtain ⟨ho1, ho2⟩ := offCast_some dm σ hoff
          rw [htn] at ho1
          cases ho1
          obtain ⟨rfl, -, h4, h5, h6, h7, h8⟩ := elab_offAddr hs.sane e n ha.sz ho2 h1
          rw [rval_plain h5 h4] at h2
          cases h2
          simp only [t1, Elab.cval, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
            pure, StateT.pure, Except.pure, Except.bind, ha.dm, ha.tenv, h6, h7, ↓reduceIte,
            Except.ok.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨k1, rfl, rfl, rfl, rfl, ?_⟩
          rw [dm.convert_of_inRange _ _ (hs.sane.width _) h8]
          refine (QR.const hc h8).mono fun m _ w m' fp hw => ?_
          rw [qrun_cast, castRun_nf htn (vt := .pointer q' t') (by rw [hpe, ← hvt]; rfl) rfl] at hw
          simp only [castRun, htn, hpe, hvt, Option.map_some, hoff, pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl, rfl⟩ := hw
          exact ⟨_, rfl⟩
        have hr : ∀ m w m' fp, qrun dm σ m (.cast tn e) = .ok (w, m', fp) →
            qmapM (fun m => qval dm σ m e) (fun m1 v => pToInt dm k m1 v.toPtr) m =
              .ok (w, m', fp) := by
          intro m w m' fp hw
          rw [qrun_cast, castRun_nf htn (vt := .pointer q' t') (by rw [hpe, ← hvt]; rfl) rfl] at hw
          simp only [castRun, htn, qval_def, hoff] at hw
          simpa [hpe, hvt] using hw
        simp only [t1, Elab.cval, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
          pure,
          StateT.pure, Except.pure, Except.bind] at he
        have hcast : v = { e := .cast (.pointer q' t') (.int k) v1.e, t := .int k } → s' = s2 →
            QRes dm σ ctx env (.cast tn e) s v s' (.rv (.int k)) := by
          rintro rfl rfl
          exact ⟨k1, rfl, rfl, rfl, rfl, (QR.ptrToInt hs.sane hc ev1 _).mono
            fun m _ w m' fp hw => ⟨fp, hr m w m' fp hw⟩⟩
        rcases hcv : Elab.constVal s2.dm s2.tenv (fun x => s2.isGlobalName x) v1.e with
          _ | ⟨k0, x0⟩ | ⟨_ | b, a⟩ | qb <;>
          simp only [hcv, StateT.pure] at he
        all_goals try (obtain ⟨rfl, rfl⟩ := he; exact hcast rfl rfl)
        by_cases hcl : closedConst v1.e = true
        · simp only [hcl, ↓reduceIte, StateT.get, StateT.bind, StateT.pure, bind, pure,
            Except.pure] at he
          obtain ⟨rfl, rfl⟩ := he
          rw [ha2.dm, ha2.tenv] at hcv
          rw [ha2.dm]
          refine ⟨k1, rfl, rfl, rfl, rfl, ?_⟩
          exact (QR.ptrToIntConst hs hc ha.ctenv ev1 hcl hcv).mono
            fun m _ w m' fp hw => ⟨fp, hr m w m' fp hw⟩
        · simp only [hcl, Bool.false_eq_true, ↓reduceIte, StateT.pure
            ] at he
          obtain ⟨rfl, rfl⟩ := he
          exact hcast rfl rfl
    | float k =>
      -- to a floating type (§6.3.1.4p2, §6.3.1.5)
      have hx : fragFlt k = true ∧ c = .rv (.float k) ∧ fltConv (.float k) ce.vt = true := by
        rcases hvt : ce.vt with _ | _ | _ | _ | _ | _ | _ <;> simp only [hvt, reduceCtorEq] at ht <;>
          (simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht; exact ⟨ht.1, ht.2.symm, rfl⟩)
      obtain ⟨hot, rfl, hf⟩ := hx
      have he : ∃ x, Elab.arithConv (.float k) { v1 with src := some e } s2 = .ok (x, s') ∧
          v = { e := x, t := .float k } := by
        obtain ⟨z1, z2, -⟩ := arithTy_flt hf (show objTy σ.tags (.float k) = true from hot) (qty_wf e hpe).vt
        rcases z2 with ⟨j, hj⟩ | ⟨j, hj, -⟩
        all_goals
          rw [hj] at t1
          simp only [t1] at he
          obtain ⟨x, s3, h3, he⟩ := st_bind_ok.1 he
          cases he
          exact ⟨x, by rw [← h3, ← t1], rfl⟩
      obtain ⟨x, h3, rfl⟩ := he
      obtain ⟨k3, q3⟩ := arithConv_ok hs hc ha2 hpe hf (show objTy σ.tags (.float k) = true from hot) t1 ev1 h3
      refine ⟨k1.trans k3, rfl, rfl, rfl, rfl, q3.mono fun m _ w m' fp hw => ⟨fp, ?_⟩⟩
      rw [qrun_cast, castRun_flt htn (by rw [hpe]; rfl) hf] at hw
      rw [ptrConvRun_flt _ (by rw [hpe]; rfl) hf]
      exact hw
    | pointer q u =>
      by_cases hot : objTy σ.tags (.pointer q u) = true
      · simp only [hot, ↓reduceIte] at ht
        have hr : ∀ m w m' fp, qrun dm σ m (.cast tn e) = .ok (w, m', fp) →
            qmap (qnum fun m => qval dm σ m e) (fun m1 v => pconv dm σ.tags u m1 v) m =
              .ok (w, m', fp) := by
          intro m w m' fp hw
          rw [qrun_cast, castRun_nf htn (vt := ce.vt) (by rw [hpe]; rfl) rfl] at hw
          simp only [castRun, htn, qval_def] at hw
          simpa [hpe] using hw
        rcases hvt : ce.vt with _ | ka | _ | ⟨q', t'⟩ | _ | _ | _ <;>
          simp only [hvt, reduceCtorEq] at ht
        rotate_left
        · simp only [Option.some.injEq] at ht
          subst ht
          rw [hvt] at t1 ev1
          simp only [t1, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨k1, rfl, rfl, rfl, rfl, ?_⟩
          by_cases heq : (CType.pointer q' t' == .pointer q u || namesFn (.pointer q u) v1.e) = true
          · simp only [heq, ↓reduceIte]
            refine fun m hm w m' fp hw => ?_
            obtain ⟨x, hx, hpc⟩ := qmap_ok (hr m w m' fp hw)
            obtain ⟨hf, hm', hN⟩ := ev1.numP m hm x m' fp hx
            obtain ⟨p, rfl⟩ := hf.ptr
            rw [pconv_ptr hpc]
            exact ⟨trivial, hm', hN⟩
          · simp only [heq, Bool.false_eq_true, ↓reduceIte]
            exact (QR.ptrCast hc (sizeAlign_ptee_ext ha.ctenv hot) ev1.numP _).mono
              fun m _ w m' fp hw => ⟨fp, hr m w m' fp hw⟩
        · simp only [Option.some.injEq] at ht
          subst ht
          rw [hvt] at t1 ev1
          simp only [t1, isNullConst, NVOk.int nv t1, intConstOf, l1, f1, isInt, Elab.cval, bind,
            StateT.bind, get,
            getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind,
            Bool.false_eq_true, ↓reduceIte, Bool.or_self, Bool.not_true] at he
          have hcast : v = { e := .cast (.int ka) (.pointer q u) v1.e, t := .pointer q u } →
              s' = s2 → QRes dm σ ctx env (.cast tn e) s v s' (.rv (.pointer q u)) := by
            rintro rfl rfl
            exact ⟨k1, rfl, rfl, rfl, rfl, (QR.intToPtr hc ev1 _).mono
              fun m _ w m' fp hw => ⟨fp, hr m w m' fp hw⟩⟩
          rcases hcv : Elab.constVal s2.dm s2.tenv (fun x => s2.isGlobalName x) v1.e with
            _ | ⟨k0, x0⟩ | ⟨b, a⟩ | qb <;> rw [hcv] at he <;>
            simp [StateT.pure, pure, Except.pure] at he
          all_goals try (obtain ⟨rfl, rfl⟩ := he; exact hcast rfl rfl)
          by_cases hnc : iceExpr v1.e = true ∧ x0 = 0
          · simp only [hnc, and_self, ↓reduceIte, StateT.pure, pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            refine ⟨k1, rfl, rfl, by cases u <;> simp [NVOk, aggOk, isNullVoidE, isVoidPtr, castE] <;> exact (Classical.em _).symm, rfl, ?_⟩
            obtain ⟨hice, rfl⟩ := hnc
            rw [ha2.dm, ha2.tenv] at hcv
            exact (QR.nullCast hs hc ha.ctenv ev1 (iceExpr_closed _ hice) hcv).mono
              fun m _ w m' fp hw => ⟨fp, hr m w m' fp hw⟩
          · simp only [hnc, ↓reduceIte, StateT.pure, pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            exact hcast rfl rfl
      · simp [hot] at ht
    | _ => cases ht
  | .generic c0 as, n + 1, s, c, v, s', ha, ht, he =>
    elab_generic (fun e {_ _ _ _} ha ht he => elab_peff hs hc e n ha ht he) ha ht he
  | .const (.kw _), _ + 1, _, _, _, _, _, ht, _
  | .const (.ident _), _ + 1, _, _, _, _, _, ht, _
  | .const (.str ..), _ + 1, _, _, _, _, _, ht, _
  | .const (.punct _), _ + 1, _, _, _, _, _, ht, _ => by simp [qty] at ht
  | .compound (.mk specs d) items b, n + 1, s, c, v, s', ha, ht, he =>
    Or.inl (elab_lit hs hc (fun e n' _ => elab_peff hs hc e n') ha ht he)
  | .trailing x as, n + 1, s, c, v, s', ha, ht, he =>
    Or.inl (elab_trailing hs hc (fun e n' _ => elab_peff hs hc e n') ha ht he)
  | .sizeofT tn, n + 1, s, c, v, s', ha, ht, he => by
    refine Or.inl ?_
    simp only [qty] at ht
    rcases hlt : ltyName σ.stags σ.tds tn with _ | t <;> rw [hlt] at ht
    · cases ht
    obtain ⟨rfl, z, hz, hzn⟩ := szCl_some dm ht
    rw [elabExpr] at he
    el_simp at he
    rcases h0 : elabTypeName n tn s with _ | ⟨qt, s0⟩ <;> simp only [h0, reduceCtorEq] at he
    obtain ⟨rfl, hqt⟩ := elabTypeName_ltyName ha.stag ha.tdef hlt h0
    have hz' : szVal s0.dm s0.tenv false t = some z := by rw [ha.dm, ha.tenv]; exact hz
    rw [hqt, elab_sizeOf hz'] at he
    simp only [Except.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨PKeeps.refl _, rfl, rfl, rfl, by rw [ha.dm]; rfl, ?_⟩
    rw [ha.dm]
    exact (QR.const hc (szVal_inRange hz)).mono fun m _ w m' fp hw => by
      simp only [qrun, hlt, Option.map_some, Option.getD_some, hzn, pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl, rfl⟩ := hw
      exact ⟨_, rfl⟩
  | .alignofT tn, n + 1, s, c, v, s', ha, ht, he => by
    refine Or.inl ?_
    simp only [qty] at ht
    rcases hlt : ltyName σ.stags σ.tds tn with _ | t <;> rw [hlt] at ht
    · cases ht
    obtain ⟨rfl, z, hz, hzn⟩ := szCl_some dm ht
    rw [elabExpr] at he
    el_simp at he
    rcases h0 : elabTypeName n tn s with _ | ⟨qt, s0⟩ <;> simp only [h0, reduceCtorEq] at he
    obtain ⟨rfl, hqt⟩ := elabTypeName_ltyName ha.stag ha.tdef hlt h0
    have hz' : szVal s0.dm s0.tenv true t = some z := by rw [ha.dm, ha.tenv]; exact hz
    rw [hqt, elab_alignOf hz'] at he
    simp only [Except.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨PKeeps.refl _, rfl, rfl, rfl, by rw [ha.dm]; rfl, ?_⟩
    rw [ha.dm]
    exact (QR.const hc (szVal_inRange hz)).mono fun m _ w m' fp hw => by
      simp only [qrun, hlt, Option.map_some, Option.getD_some, hzn, pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl, rfl⟩ := hw
      exact ⟨_, rfl⟩
  | .sizeofE e, n + 1, s, c, v, s', ha, ht, he => by
    refine Or.inl ?_
    simp only [qty] at ht
    rcases hq : qty dm σ e with _ | ce <;> rw [hq] at ht
    · cases ht
    have hsz : szCl dm σ.tags false ce.ty = some c ∧
        (∀ t, ce = .rv t → (bfExpr e && intCl (some (.rv t))) = false ∧ fnDes σ e = none ∧ derefE e = false) := by
      cases ce with
      | lv t q =>
        simp only at ht
        split at ht
        · cases ht
        · exact ⟨ht, fun _ h => by cases h⟩
      | rv t =>
        simp only at ht
        split at ht
        · cases ht
        · rename_i hb; exact ⟨ht, fun _ h => by cases h; simpa [and_assoc] using hb⟩
    obtain ⟨rfl, z, hz, hzn⟩ := szCl_some dm hsz.1
    rw [elabExpr] at he
    el_simp at he
    rcases h1 : elabExpr n e s with _ | ⟨a0, sa0⟩ <;> simp only [h1, reduceCtorEq] at he
    have key : PKeeps s sa0 ∧ a0.t = ce.ty ∧ a0.fn = false := by
      rcases elab_peff hs hc e n ha hq h1 with hr | hr
      · cases ce with
        | lv t q => obtain ⟨h1, h2, -, -, h5, -⟩ := hr; exact ⟨h1, h5, h2⟩
        | rv t => obtain ⟨h1, h2, -, -, h5, -⟩ := hr; exact ⟨h1, h5, h2⟩
      · rcases hr with ⟨hbe, k, rfl, -⟩ | ⟨hfd, t, rfl, -⟩
        · have := (hsz.2 _ rfl).1; rw [hbe] at this; cases this
        · simp [(hsz.2 _ rfl).2.1, (hsz.2 _ rfl).2.2] at hfd
    obtain ⟨hk, hty, hfn⟩ := key
    simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, hfn, Bool.false_eq_true,
      ↓reduceIte, pure, Except.pure] at he
    split at he
    · exact absurd he errBind_ok
    · have hz' : szVal sa0.dm sa0.tenv false a0.t = some z := by
        rw [hty, hk.dm, hk.tenv, ha.dm, ha.tenv]; exact hz
      simp only [StateT.bind, StateT.pure] at he
      rw [elab_sizeOf (s := { sa0 with objs := s.objs, refs := s.refs, blocks := s.blocks }) hz']
        at he
      cases he
      refine ⟨hk.restore, rfl, rfl, rfl, by rw [hk.dm, ha.dm]; rfl, ?_⟩
      rw [hk.dm, ha.dm]
      exact (QR.const hc (szVal_inRange hz)).mono fun m _ w m' fp hw => by
        simp only [qrun, hq, Option.map_some, Option.getD_some, hzn, pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl, rfl⟩ := hw
        exact ⟨_, rfl⟩
  | .assign op l r, n + 1, s, c, v, s', ha, ht, he => by
    refine Or.inl ?_
    by_cases hop : op = "="
    · subst hop
      have he0 := he
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨u2, s2⟩, h2, he⟩ := bind_ok.1 he
      obtain ⟨⟨r0, s3⟩, h3, he⟩ := bind_ok.1 he
      obtain ⟨⟨r1, s4⟩, h4, he⟩ := bind_ok.1 he
      obtain ⟨⟨x5, s5⟩, h5, he⟩ := bind_ok.1 he
      dsimp only at h2 h3 h4 h5 he
      have e2 := requireModifiableE_st h2
      subst e2
      simp only [qty, ↓reduceIte] at ht
      split at ht
      · -- a bit-field (§6.5.16.1p2)
        rename_i kq hq
        cases ht
        rcases Option.or_eq_some_iff.1 hq with hq | ⟨-, hq⟩
        rotate_left
        · -- a volatile one (§6.7.3p7)
          exact elab_vbSet hs hc (fun e n' _ => elab_peff hs hc e n') ha hq he0
        obtain ⟨b, cr, ps, hbt, hpr, hcr, hpsσ, rfl⟩ : ∃ b cr ps, bfTo σ l r (bfL dm σ l) = some b ∧
            qty dm σ r = some cr ∧ ((∃ kr, cr.vt = .int kr) ∨ ∃ k, cr.vt = .float k) ∧ scratchPtr σ = some ps ∧
            kq = bfKind dm b.kind b.width := by
          rcases Option.or_eq_some_iff.1 hq with hq | ⟨-, hq⟩
          · obtain ⟨b, kr, ps, hbt, hvr, hσs, rfl⟩ := bfAsg_some hq
            obtain ⟨cr, hpr, hcr⟩ : ∃ cr, qty dm σ r = some cr ∧ cr.vt = .int kr := by
              cases h : qty dm σ r <;> simp only [h, Option.map_none, Option.map_some,
                reduceCtorEq, Option.some.injEq] at hvr
              exact ⟨_, rfl, hvr⟩
            exact ⟨b, cr, ps, hbt, hpr, .inl ⟨kr, hcr⟩, by simp [scratchPtr, hσs], rfl⟩
          · obtain ⟨b, k, cr, ps, hbt, hpr, hcr, hpsσ, rfl, -⟩ := bfAsgF_some hq
            exact ⟨b, cr, ps, hbt, hpr, .inr ⟨k, hcr⟩, hpsσ, rfl⟩
        obtain ⟨hbl, hway, hpl'⟩ := bfTo_some hbt
        have ih : ElabBelow dm σ ctx env (n + 1) := fun e n' _ => elab_peff hs hc e n'
        obtain ⟨vb, k, tag, rn, tr, c0, o0, k1, rfl, hrn, evb, volb, htw, hpl, hqty, hw0, hwk,
          hsw, hj⟩ := elab_bfL hs hc ih ha hbl h1
        have hkind := bitKind_bfKind dm b.kind b.width
        have ha1 := ha.keep k1
        obtain ⟨k2, -, -, t2, ev2⟩ := (elab_peff hs hc r n ha1 hpr h3).rval hs hc ha1 hpr h4
        have ha2 := ha1.keep k2
        have e : (fun m => qrun dm σ m r >>= qconvN dm σ (qty dm σ r)) = qnum fun m => qval dm σ m r := by
          funext m; rw [qrun_qconvN]; rfl
        -- the value, converted to the declared type
        obtain ⟨k3, hv⟩ : PKeeps s4 s5 ∧ QN dm ctx env x5 b.kind
            (qmap (bfRhs dm σ b r (qty dm σ r) fun m => qrun dm σ m r >>= qconvN dm σ (qty dm σ r))
              fun _ w => .ok (.int (dm.convert b.kind w.toInt))) := by
          rcases hcr with ⟨kr, hcr⟩ | ⟨kf, hcr⟩
          · rw [hcr] at t2 ev2
            rw [convertTo_src (by rw [t2]; rfl)] at h5
            simp only [bitEV, convertTo, t2, pure, StateT.pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at h5
            obtain ⟨rfl, rfl⟩ := h5
            refine ⟨PKeeps.refl _, (QR.toKindN (k := b.kind) hs.sane hc t2 ev2).mono fun m _ x m' fp hx => ⟨fp, ?_⟩⟩
            rw [e] at hx
            simpa only [bfRhs, show fltOf (qty dm σ r) = none from hpr ▸ fltOf_int hcr] using hx
          · have hft : fltConv (.int b.kind) cr.vt = true := by rw [hcr]; rfl
            obtain ⟨k5, q5⟩ := convertTo_fp hs hc ha2 hpr hft (show objTy σ.tags (.int b.kind) = true from rfl) t2 ev2 h5
            have hvt : (qty dm σ r).map Cl.vt = some (.float kf) := by rw [hpr]; exact congrArg some hcr
            rw [ptrConvRun_flt _ hvt rfl] at q5
            refine ⟨k5, (QR.fltN hs.sane q5).mono fun m _ x m' fp hx => ⟨fp, ?_⟩⟩
            rw [e] at hx
            simp only [bfRhs, show fltOf (qty dm σ r) = some kf from hpr ▸ fltOf_vt hcr] at hx
            rwa [ptrConvRun_fltN _ hvt rfl, ptrConvRun_flt _ hvt rfl] at hx
        have ha3 := ha2.keep k3
        have hae : assignEV (bitEV vb k tag rn c0 b o0) x5 (bfWay (nfVar s5) l r) (placeNm (formWay (nfVar s5) l r) r) s5 =
          .ok (v, s') := by assumption
        rw [placeNm_of ha3 (formWay_of_bfWay hway)] at hae
        obtain ⟨rfl, hve, hq⟩ := bitAsg_ok hs hc ha3 hbl hpsσ hway (nfVar_of ha3) evb volb
          (fun h => ⟨(htw h).1, (htw h).2.1, (htw h).2.2.2.1⟩) hpl' hw0 hwk hsw hj hv hae
        rw [hve]
        refine ⟨(k1.trans k2).trans k3, rfl, rfl, rfl, by rw [hkind], ?_⟩
        rw [← hkind]
        exact hq.mono fun m _ x m' fp hx => ⟨fp, by rwa [qrun_bitAsg hqty hbl hpsσ rfl] at hx⟩
      split at ht
      · rename_i k vq cr hpl hpr
        split at ht
        · rename_i kr hvt
          cases ht
          obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1, -⟩ := (elab_peff hs hc l n ha hpl h1).lv
          have ha1 := ha.keep k1
          obtain ⟨k2, -, -, t2, ev2⟩ := (elab_peff hs hc r n ha1 hpr h3).rval hs hc ha1 hpr h4
          rw [hvt] at t2 ev2
          rw [t1] at h5
          rw [convertTo_src (by rw [t2]; rfl)] at h5
          simp only [convertTo, t2, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at h5
          obtain ⟨rfl, rfl⟩ := h5
          cases vq with
          | true =>
            -- a volatile object: one access (§6.7.3p7)
            obtain ⟨rfl, rfl⟩ := assignEV_vol t1 b1 vol1 he
            refine ⟨k1.trans k2, rfl, rfl, rfl, rfl, ?_⟩
            refine (QR.vstore (σ := σ) hs.sane hc ha.dev ev1 (QR.toKindC (k := k) hs.sane hc t2 ev2)).mono
              fun m _ x m' fp hx => ?_
            obtain ⟨fp', hx⟩ := vasgn_conv (R := qnumFor k fun m => qval dm σ m r) hs.sane
              (by simpa [qrun, qval, hpl, ptrConvRun, hpr, hvt] using hx)
            exact ⟨fp', hx⟩
          | false =>
          unfold assignEV at he
          simp only [b1, vol1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
            pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨k1.trans k2, rfl, rfl, NVOk.ofT rfl t1 rfl, t1, ?_⟩
          rw [t1]
          refine (QR.assign_int (σ := σ) hs.sane hc ev1 (QR.toKindC hs.sane hc t2 ev2)).mono
            fun m _ x m' fp hx => ⟨fp, ?_⟩
          simpa [qrun, qval, qrun_qconvN, qstore_qmap, hpl, SV.toInt_int, ptrConvRun, hpr, hvt] using hx
        · -- a floating value (§6.3.1.4p1, §6.3.1.2)
          rename_i kr hvt
          cases ht
          have hft : fltConv (.int k) cr.vt = true := by rw [hvt]; rfl
          obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1, -⟩ := (elab_peff hs hc l n ha hpl h1).lv
          have ha1 := ha.keep k1
          obtain ⟨k2, -, -, t2, ev2⟩ := (elab_peff hs hc r n ha1 hpr h3).rval hs hc ha1 hpr h4
          rw [t1] at h5
          obtain ⟨k5, q5⟩ := convertTo_fp hs hc (ha1.keep k2) hpr hft (show objTy σ.tags (.int k) = true from rfl) t2 ev2 h5
          have hae : assignEV l1 x5 (bfWay (nfVar s5) l r) (placeNm (formWay (nfVar s5) l r) r) s5 = .ok (v, s') := by assumption
          cases vq with
          | true =>
            obtain ⟨rfl, rfl⟩ := assignEV_vol t1 b1 vol1 hae
            refine ⟨(k1.trans k2).trans k5, rfl, rfl, rfl, rfl, ?_⟩
            refine (QR.vstore (σ := σ) (k := k) hs.sane hc ha.dev ev1 q5).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
            simpa [qrun, qval, qrun_qconvN, hpl] using hx
          | false =>
          unfold assignEV at hae
          simp only [b1, vol1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
            pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hae
          obtain ⟨rfl, rfl⟩ := hae
          refine ⟨(k1.trans k2).trans k5, rfl, rfl, NVOk.ofT rfl t1 rfl, t1, ?_⟩
          rw [t1]
          refine (QR.assign_int (σ := σ) hs.sane hc ev1 (q5.argConv hs)).mono
            fun m _ x m' fp hx => ⟨fp, ?_⟩
          simpa [qrun, qval, qrun_qconvN, qstore_qmap, hpl, argConv, SV.toInt_int] using hx
        · -- a pointer, to `_Bool` (§6.3.1.2p1)
          rename_i q1 u1 hvt
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
          obtain ⟨hkb, rfl⟩ := ht
          have hft : cnv (.int k) cr.vt = true := by rw [hvt]; exact cnv_bool (beq_iff_eq.2 hkb)
          obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1, -⟩ := (elab_peff hs hc l n ha hpl h1).lv
          have ha1 := ha.keep k1
          obtain ⟨k2, -, -, t2, ev2⟩ := (elab_peff hs hc r n ha1 hpr h3).rval hs hc ha1 hpr h4
          rw [t1] at h5
          obtain ⟨k5, q5⟩ := convertTo_cnv hs hc (ha1.keep k2) hpr hft (show objTy σ.tags (.int k) = true from rfl) t2 ev2 h5
          have hae : assignEV l1 x5 (bfWay (nfVar s5) l r) (placeNm (formWay (nfVar s5) l r) r) s5 = .ok (v, s') := by assumption
          cases vq with
          | true =>
            obtain ⟨rfl, rfl⟩ := assignEV_vol t1 b1 vol1 hae
            refine ⟨(k1.trans k2).trans k5, rfl, rfl, rfl, rfl, ?_⟩
            refine (QR.vstore (σ := σ) (k := k) hs.sane hc ha.dev ev1 q5).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
            simpa [qrun, qval, qrun_qconvN, hpl] using hx
          | false =>
          unfold assignEV at hae
          simp only [b1, vol1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
            pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hae
          obtain ⟨rfl, rfl⟩ := hae
          refine ⟨(k1.trans k2).trans k5, rfl, rfl, NVOk.ofT rfl t1 rfl, t1, ?_⟩
          rw [t1]
          refine (QR.assign_int (σ := σ) hs.sane hc ev1 (q5.argConv hs)).mono
            fun m _ x m' fp hx => ⟨fp, ?_⟩
          simpa [qrun, qval, qrun_qconvN, qstore_qmap, hpl, argConv, SV.toInt_int] using hx
        · cases ht
      · rename_i q t' vq cr hpl hpr
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
        obtain ⟨hvt, rfl⟩ := ht
        have hw : objTy σ.tags (.pointer q t') = true := (qty_wf l hpl).1
        obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1, -⟩ := (elab_peff hs hc l n ha hpl h1).lv
        have ha1 := ha.keep k1
        have nv := (elab_peff hs hc r n ha1 hpr h3).rval_nv hs hc ha1 hpr h4
        obtain ⟨k2, l2, f2', t2, ev2⟩ := (elab_peff hs hc r n ha1 hpr h3).rval hs hc ha1 hpr h4
        have hmapR : (qty dm σ r).map Cl.vt = some cr.vt := by rw [hpr]; rfl
        rcases hct : cr.vt with _ | ka | _ | ⟨r', b⟩ | _ | _ | _ <;> rw [hct] at hvt hmapR
        case pointer =>
          -- a pointer, converted (§6.5.16.1p1, p2)
          rw [hct] at t2 ev2
          rw [t1] at h5
          rw [convertTo_src (by rw [t2]; rfl)] at h5
          obtain ⟨rfl, ev⟩ := QR.ptrConvert hc hpr (ha1.keep k2) nv hct t2 ev2 hvt
            (fun h => nv_voidNull hs.sane ha1.ice h3 h4 nv (by simpa using h))
            (objTy_ptee' (qty_wf l hpl).1) h5
          have hae : assignEV l1 x5 (bfWay (nfVar s5) l r) (placeNm (formWay (nfVar s5) l r) r) s5 = .ok (v, s') := by assumption
          cases vq with
          | true =>
            -- a volatile object: one access (§6.7.3p7)
            obtain ⟨rfl, rfl⟩ := assignEV_volP t1 b1 vol1 hae
            refine ⟨k1.trans k2, rfl, rfl, rfl, rfl, ?_⟩
            refine (QR.vstoreP (σ := σ) hc ev1 ev).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
            simpa [qrun, qval, qrun_qconvN, hpl] using hx
          | false =>
          unfold assignEV at hae
          simp only [b1, vol1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
            pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hae
          obtain ⟨rfl, rfl⟩ := hae
          refine ⟨k1.trans k2, rfl, rfl, NVOk.ofT rfl t1 rfl, t1, ?_⟩
          rw [t1]
          refine (QR.assign_ptr (σ := σ) hc ev1 ev).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
          simpa [qrun, qval, qrun_qconvN, hpl] using hx
        case int =>
          -- a null pointer constant (§6.3.2.3p3)
          simp only [ptrAsg, Bool.or_eq_true, beq_iff_eq, reduceCtorEq, false_or] at hvt
          rw [hct] at t2 ev2
          rw [t1] at h5
          rw [convertTo_src (by rw [t2]; rfl)] at h5
          obtain ⟨rfl, ev⟩ := QR.nullConvert hs hc (ha1.keep k2) t2 l2 f2' (NVOk.int nv t2) ev2 h5
          have hae : assignEV l1 x5 (bfWay (nfVar s5) l r) (placeNm (formWay (nfVar s5) l r) r) s5 = .ok (v, s') := by assumption
          cases vq with
          | true =>
            -- a volatile object: one access (§6.7.3p7)
            obtain ⟨rfl, rfl⟩ := assignEV_volP t1 b1 vol1 hae
            refine ⟨k1.trans k2, rfl, rfl, rfl, rfl, ?_⟩
            refine (QR.vstoreP (σ := σ) hc ev1 ev).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
            simpa [qrun, qval, qrun_qconvN, hpl, qstore_qmap, vasgnP, vseen, pstore, SV.toPtr, ptrConvRun_nullc _ hmapR] using hx
          | false =>
          unfold assignEV at hae
          simp only [b1, vol1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
            pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hae
          obtain ⟨rfl, rfl⟩ := hae
          refine ⟨k1.trans k2, rfl, rfl, NVOk.ofT rfl t1 rfl, t1, ?_⟩
          rw [t1]
          refine (QR.assign_ptr (σ := σ) hc ev1 ev).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
          simpa [qrun, qval, qrun_qconvN, hpl, qstore_qmap, pstore, SV.toPtr, ptrConvRun_nullc _ hmapR] using hx
        all_goals simp [ptrAsg] at hvt
      · rename_i k tag _ cr hpl hpr
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
        obtain ⟨⟨hvt, -⟩, rfl⟩ := ht
        have hw : objTy σ.tags (.composite k tag) = true := (qty_wf l hpl).1
        simp only [Cl.WF, objTy, Option.isSome_iff_exists] at hw
        obtain ⟨ci, hci⟩ := hw
        have hsa : sizeAlign dm σ.tags (.composite k tag) = some (ci.size, ci.align) := by
          simp [sizeAlign, hci]
        obtain ⟨k1, f1, b1, -, t1, -, -, ev1, -⟩ := (elab_peff hs hc l n ha hpl h1).lv
        have ha1 := ha.keep k1
        obtain ⟨k2, -, -, t2, ev2⟩ := (elab_peff hs hc r n ha1 hpr h3).rval hs hc ha1 hpr h4
        rw [hvt] at t2 ev2
        rw [t1] at h5
        rw [convertTo_src (by rw [t2]; rfl)] at h5
        simp only [convertTo, t2, beq_self_eq_true, Bool.and_self, ↓reduceIte,
          pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h5
        obtain ⟨rfl, rfl⟩ := h5
        obtain ⟨rfl, rfl⟩ := assignEV_agg t1 b1 he
        refine ⟨k1.trans k2, rfl, rfl, NVOk.of rfl (aggOk_assign t1 fun hb =>
          elab_simpleQ (N := n + 1) (fun e n' _ => elab_peff hs hc e n') l n (by omega) hb ha rfl hpl h1), t1, ?_⟩
        rw [t1]
        refine (QR.assign_agg (σ := σ) hc hsa ha.ctenv ev1 ev2).mono
          fun m _ x m' fp hx => ⟨fp, ?_⟩
        simpa [qrun, qval, qrun_qconvN, hpl, ptrConvRun] using hx
      · -- a floating object, assigned an integer or a floating value
        rename_i k vq cr hpl hpr
        have hw : fragFlt k = true := (qty_wf l hpl).1
        have hft : fltConv (.float k) cr.vt = true ∧ c = .rv (.float k) ∧
            (ldVol (.float k) vq = true → (widePtr σ).isSome = true ∧ (placePtr σ).isSome = true) := by
          split at ht
          · rename_i hv
            obtain ⟨h1, h2⟩ := Option.ite_none_left_eq_some.1 ht
            cases h2; exact ⟨by rw [hv]; rfl, rfl, fun h => by simpa [h, Option.isSome_iff_ne_none] using h1⟩
          · rename_i hv
            obtain ⟨h1, h2⟩ := Option.ite_none_left_eq_some.1 ht
            cases h2; exact ⟨by rw [hv]; rfl, rfl, fun h => by simpa [h, Option.isSome_iff_ne_none] using h1⟩
          · cases ht
        obtain ⟨hft, rfl, hobj⟩ := hft
        obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1, htw⟩ := (elab_peff hs hc l n ha hpl h1).lv
        have ha1 := ha.keep k1
        obtain ⟨k2, -, -, t2, ev2⟩ := (elab_peff hs hc r n ha1 hpr h3).rval hs hc ha1 hpr h4
        rw [t1] at h5
        obtain ⟨k5, q5⟩ := convertTo_fp hs hc (ha1.keep k2) hpr hft (show objTy σ.tags (.float k) = true from hw) t2 ev2 h5
        have hae : assignEV l1 x5 (bfWay (nfVar s5) l r) (placeNm (formWay (nfVar s5) l r) r) s5 = .ok (v, s') := by assumption
        cases hld : ldVol (.float k) vq with
        | true =>
          -- a volatile `long double`: one access for each half (§6.7.3p7)
          obtain ⟨hk, rfl⟩ := ldVol_some hld
          cases hk
          obtain ⟨hws, hpp⟩ := hobj rfl
          obtain ⟨ws, hws⟩ := Option.isSome_iff_exists.1 hws
          obtain ⟨pp, hpp⟩ := Option.isSome_iff_exists.1 hpp
          obtain ⟨rfl, c0, place, rfl, hcw, hcp⟩ := assignEV_ld ((ha1.keep k2).keep k5) hws hpp t1 b1 vol1 (htw rfl).1 hae
          refine ⟨(k1.trans k2).trans k5, rfl, rfl, rfl, rfl, ?_⟩
          refine (QR.ldAssign (σ := σ) hs hc ha.dev hcw hcp ev1 q5).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
          simpa [qrun, qval, qrun_qconvN, hpl, hld, hws, hpp] using hx
        | false =>
        cases vq with
        | true =>
          -- a volatile object: one access (§6.7.3p7)
          obtain ⟨rk, hrk⟩ : ∃ rk, Elab.Fp.repr k = some rk := by
            cases k with
            | longDouble => cases hld
            | _ => exact ⟨_, rfl⟩
          have hvs : (vty (some (.lv (.float k) ⟨false, true⟩))).isSome = true := by
            cases k <;> first | rfl | cases hrk
          obtain ⟨rfl, rfl⟩ := assignEV_volF hrk t1 b1 vol1 hae
          refine ⟨(k1.trans k2).trans k5, rfl, rfl, rfl, rfl, ?_⟩
          refine (QR.vstoreF (σ := σ) hs hc hrk ev1 q5).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
          simpa [qrun, qval, qrun_qconvN, hpl, hvs, hld] using hx
        | false =>
        unfold assignEV at hae
        simp only [b1, vol1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hae
        obtain ⟨rfl, rfl⟩ := hae
        refine ⟨(k1.trans k2).trans k5, rfl, rfl, NVOk.ofT rfl t1 rfl, t1, ?_⟩
        rw [t1]
        refine (QR.assign_flt (σ := σ) hs hc hw ev1 q5).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
        simpa [qrun, qval, qrun_qconvN, hpl] using hx
      · cases ht
    · -- `op=`
      simp only [qty, hop, ↓reduceIte] at ht
      split at ht
      · -- a bit-field (§6.5.16.2p3)
        rename_i aop kq haop hq
        cases ht
        rcases Option.or_eq_some_iff.1 hq with hq | ⟨-, hq⟩
        rotate_left
        · -- a volatile one (§6.7.3p7)
          obtain ⟨hpu, hq⟩ := Option.ite_none_right_eq_some.1 hq
          obtain ⟨pu, hpu⟩ := Option.isSome_iff_exists.1 hpu
          exact elab_vbOp hs hc (fun e n' _ => elab_peff hs hc e n') ha hop haop hq hpu he
        rcases Option.or_eq_some_iff.1 hq with hq | ⟨-, hq⟩
        rotate_left
        · rw [haop] at hq
          exact elab_bfUpdF hs hc (fun e n' _ => elab_peff hs hc e n') ha hop haop hq he
        obtain ⟨b, kr, ps, hbt, hvr, hσs, rfl⟩ := bfAsg_some hq
        obtain ⟨hbl, hway, hpl'⟩ := bfTo_some hbt
        rw [elabExpr] at he
        split at he <;> try contradiction
        all_goals (rename_i hx; cases hx)
        all_goals try exact absurd rfl hop
        el_simp at he
        obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
        obtain ⟨⟨r0, s3⟩, h3, he⟩ := bind_ok.1 he
        obtain ⟨⟨r1, s4⟩, h4, he⟩ := bind_ok.1 he
        simp only [assignArith_eq, haop] at he
        have ih : ElabBelow dm σ ctx env (n + 1) := fun e n' _ => elab_peff hs hc e n'
        obtain ⟨vb, k, tag, rn, tr, c0, o0, k1, rfl, hrn, evb, volb, htw, hpl, hqty, hw0, hwk,
          hsw, hj⟩ := elab_bfL hs hc ih ha hbl h1
        have hkind := bitKind_bfKind dm b.kind b.width
        have ha1 := ha.keep k1
        obtain ⟨cr, hpr, hcr⟩ : ∃ cr, qty dm σ r = some cr ∧ cr.vt = .int kr := by
          cases h : qty dm σ r <;> simp only [h, Option.map_none, Option.map_some,
            reduceCtorEq, Option.some.injEq] at hvr
          exact ⟨_, rfl, hvr⟩
        obtain ⟨k2, -, -, t2, ev2⟩ := (elab_peff hs hc r n ha1 hpr h3).rval hs hc ha1 hpr h4
        rw [hcr] at t2 ev2
        have ha2 := ha1.keep k2
        obtain ⟨core, qt, st, hfind, -, -, -, hcore⟩ := ha2.obj _ _ _ _ hσs
        obtain ⟨r2, hr2, t2, ev2⟩ := QR.src (some r) t2 ev2
        rw [← hr2] at he
        have hpsσ : scratchPtr σ = some ps := by simp [scratchPtr, hσs]
        replace he : assignOpEV aop false (bitEV vb k tag rn c0 b o0) r2 (formWay (nfVar s4) l r)
          (bfWay (nfVar s4) l r) (placeNm (formWay (nfVar s4) l r) r) s4 = .ok (v, s') := by
          rw [placeNm_nv (b := vb.volatile && false) (by simp)]; exact he
        rw [bfWay_mono (nfVar_of ha2) hway, placeNm_of ha2 (formWay_of_bfWay hway)] at he
        rcases bfWay_cases hway with ⟨hbb, hW⟩ | ⟨hbb, hW⟩
        · obtain ⟨rfl, hfix, freeb, qu, hty, hR1⟩ := htw hbb
          rw [hW] at he
          obtain ⟨rfl, rfl⟩ := assignOpEV_bit ha2.dm (fun _ => hfix) volb hsw hfind t2 rfl he
          have hcur := bfCur_qr hs hc ha freeb volb hkind (elab_peff hs hc _ n ha hty h1)
          refine ⟨k1.trans k2, rfl, rfl, rfl, by rw [hkind], ?_⟩
          rw [← hkind]
          refine (QR.bfUpd hs hc qu evb hcore hw0 hwk hsw hj hR1 hcur (bfL_int hbl hbb) ev2.toQN).mono
            fun m _ x m' fp hx => ⟨fp, ?_⟩
          rw [qrun_bitUpd hqty hbl hpsσ hop haop (hpr ▸ fltOf_int hcr) hW] at hx
          simpa [bitUpdRun, hpr, hcr, kindOfCl, qval, qrun_qconvN] using hx
        · obtain ⟨c1, pp, hpp, hbp, hplace⟩ := bitPlace_place ha2 (hpl'.resolve_left (by simp [hbb]))
            (l := bitEV vb k tag rn c0 b o0) volb
          replace hpp : placeFor σ l r = some pp := hpp
          obtain ⟨rfl, rfl⟩ := assignOpEV_bit (pl := some c1) ha2.dm nofun volb hsw hfind t2 (hbp _ hW) he
          refine ⟨k1.trans k2, rfl, rfl, rfl, by rw [hkind], ?_⟩
          rw [← hkind]
          rcases hW with hW | hW <;> rw [hW]
          · refine (QR.bfUpdP hs hc hplace hcore evb hw0 hwk hsw hj ev2.toQN).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
            rw [qrun_bitUpd hqty hbl hpsσ hop haop (hpr ▸ fltOf_int hcr) hW] at hx
            simpa [bitUpdRun, hpp, hpr, hcr, kindOfCl, qval, qrun_qconvN] using hx
          · refine (QR.bfUpdL hs hc hplace hcore evb hw0 hwk hsw hj ev2.toQN).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
            rw [qrun_bitUpd hqty hbl hpsσ hop haop (hpr ▸ fltOf_int hcr) hW] at hx
            simpa [bitUpdRun, hpp, hpr, hcr, kindOfCl, qval, qrun_qconvN] using hx
      rename_i hnb
      split at ht
      · rename_i aop k vq cr haop hpl hpr
        split at ht
        · rename_i kr hvt
          split at ht
          rotate_left
          · cases ht
          rename_i hok
          cases ht
          cases vq with
          | true =>
            -- a volatile object: read once and written once (§6.7.3p7)
            exact elab_volAsg hs hc (fun e n' _ => elab_peff hs hc e n') ha hop haop (.inl ⟨_, rfl⟩) hpl hpr hvt (by simpa using hok) he
          | false =>
          rw [elabExpr] at he
          split at he <;> try contradiction
          all_goals (rename_i hx; cases hx)
          all_goals try exact absurd rfl hop
          el_simp at he
          obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
          obtain ⟨⟨r0, s3⟩, h3, he⟩ := bind_ok.1 he
          obtain ⟨⟨r1, s4⟩, h4, he⟩ := bind_ok.1 he
          simp only [assignArith_eq, haop] at he
          obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1, -⟩ := (elab_peff hs hc l n ha hpl h1).lv
          have ha1 := ha.keep k1
          obtain ⟨k2, -, -, t2, ev2⟩ := (elab_peff hs hc r n ha1 hpr h3).rval hs hc ha1 hpr h4
          rw [hvt] at t2 ev2
          obtain ⟨r2, hr2, t2, ev2⟩ := QR.src (some r) t2 ev2
          rw [← hr2] at he
          obtain ⟨rfl, rfl⟩ := assignOpEV_int' t1 b1 vol1 t2 he
          have hd : s'.dm = dm := (ha1.keep k2).dm
          cases hsh : aop.isShift
          · simp only [Bool.false_eq_true, ↓reduceIte, hd]
            refine ⟨k1.trans k2, rfl, rfl, rfl, rfl,
              (QR.assignOp (σ := σ) hs.sane hc ev1 (QR.toKind hs.sane hc t2 ev2)
              (fun _ => rfl)).mono fun m _ x m' fp hx => ⟨fp, ?_⟩⟩
            simpa [qrun, qval, qrun_qconvN, qstore_qmap, hop, haop, hpl, hpr, hvt, kindOfCl, qupd, arithE, hsh, fltConv,
              SV.toInt_int] using hx
          · simp only [↓reduceIte, hd]
            refine ⟨k1.trans k2, rfl, rfl, rfl, rfl,
              (QR.assignOp (σ := σ) hs.sane hc ev1 (QR.toKind hs.sane hc t2 ev2)
              (fun h => by rw [hsh] at h; cases h)).mono fun m _ x m' fp hx => ⟨fp, ?_⟩⟩
            simpa [qrun, qval, qrun_qconvN, qstore_qmap, hop, haop, hpl, hpr, hvt, kindOfCl, qupd, arithE, hsh, fltConv,
              SV.toInt_int] using hx
        · -- a floating right operand (§6.3.1.4p1, §6.3.1.8)
          rename_i kr hvt
          split at ht
          rotate_left
          · cases ht
          rename_i hfa
          cases ht
          rw [← hvt] at hfa
          exact elab_fltAsg hs hc (fun e n' _ => elab_peff hs hc e n') ha hop haop hpl hpr (by simpa [ldIn] using hfa) he
        · cases ht
      · -- an object of a floating type (§6.5.16.2p2, p3)
        rename_i aop k _ cr haop hpl hpr
        split at ht
        rotate_left
        · cases ht
        rename_i hfa
        cases ht
        exact elab_fltAsg hs hc (fun e n' _ => elab_peff hs hc e n') ha hop haop hpl hpr hfa he
      · rename_i aop q t' vq cr haop hpl hpr
        split at ht
        · rename_i has
          split at ht
          rotate_left
          · cases ht
          rename_i hot
          split at ht
          · rename_i kr hvt
            split at ht
            rotate_left
            · cases ht
            rename_i hok
            cases ht
            cases vq with
            | true =>
              -- a volatile pointer: read once and written once (§6.7.3p7)
              exact elab_volAsg hs hc (fun e n' _ => elab_peff hs hc e n') ha hop haop (.inr ⟨_, _, rfl, hot, has⟩) hpl hpr hvt
                (by simpa using hok) he
            | false =>
            rw [elabExpr] at he
            split at he <;> try contradiction
            all_goals (rename_i hx; cases hx)
            all_goals try exact absurd rfl hop
            el_simp at he
            obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
            obtain ⟨⟨r0, s3⟩, h3, he⟩ := bind_ok.1 he
            obtain ⟨⟨r1, s4⟩, h4, he⟩ := bind_ok.1 he
            simp only [assignArith_eq, haop] at he
            have hw : objTy σ.tags (.pointer q t') = true := (qty_wf l hpl).1
            simp only [Cl.WF, objTy, Bool.and_eq_true, Bool.not_eq_true'] at hw
            obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1, -⟩ := (elab_peff hs hc l n ha hpl h1).lv
            have ha1 := ha.keep k1
            obtain ⟨k2, -, -, t2, ev2⟩ := (elab_peff hs hc r n ha1 hpr h3).rval hs hc ha1 hpr h4
            rw [hvt] at t2 ev2
            obtain ⟨r2, hr2, t2, ev2⟩ := QR.src (some r) t2 ev2
            rw [← hr2] at he
            obtain ⟨rfl, rfl⟩ := assignOpEV_ptr hs (ha1.keep k2) t1 hot vol1 t2 has he
            obtain ⟨sz, hsz, hpos⟩ := objTy_size hs σ.tags ha.pos t' hot
            have hsz' : sizeAlign ctx.dm ctx.tenv t' = some (szOf dm σ.tags t', sz) := by
              rw [hc]; exact sizeAlign_ext ha.ctenv _ hsz
            refine ⟨k1.trans k2, rfl, rfl, NVOk.ofT rfl t1 rfl, t1, ?_⟩
            rw [t1]
            rcases has with rfl | rfl
            · simp only [reduceCtorEq, ↓reduceIte]
              refine (QR.ptrAssignAdd (q := q) hc hsz' ev1 ev2).mono
                fun m _ x m' fp hx => ⟨fp, ?_⟩
              simpa [qrun, qval, qrun_qconvN, hop, haop, hpl, hpr, hvt, fltConv, qupd] using hx
            · simp only [↓reduceIte]
              refine (QR.ptrAssignSub (q := q) hs hc hsz' hpos t2 ev1 ev2).mono
                fun m _ x m' fp hx => ⟨fp, ?_⟩
              simpa [qrun, qval, qrun_qconvN, hop, haop, hpl, hpr, hvt, fltConv, qupd] using hx
          · cases ht
        · cases ht
      · cases ht
  | .prefix dec l, n + 1, s, c, v, s', ha, ht, he => by
    refine Or.inl ?_
    simp only [qty] at ht
    split at ht
    · rename_i k vq hpl
      split at ht
      rotate_left
      · cases ht
      rename_i hok
      cases ht
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
      cases vq with
      | true =>
        -- a volatile object: read once and written once (§6.7.3p7)
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨hk, e3, q3⟩ := elab_volInc hs hc (n := n) (fun e n' _ => elab_peff hs hc e n') ha (.inl ⟨_, rfl⟩) hpl hok
          (by simp) h1 he
        obtain ⟨E, rfl⟩ : ∃ E, v = { e := E, t := .int k } := ⟨_, e3⟩
        refine ⟨hk, rfl, rfl, rfl, rfl, q3.mono fun m _ x m' fp hx => ⟨fp, ?_⟩⟩
        simpa [qrun, hpl, pure, Except.pure] using hx
      | false =>
      obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1, -⟩ := (elab_peff hs hc l n ha hpl h1).lv
      obtain ⟨rfl, rfl⟩ := assignOpEV_int' (rk := .int) t1 b1 vol1 rfl he
      have hd : s'.dm = dm := (ha.keep k1).dm
      have h1i : dm.inRange .int 1 := by simpa [bit] using inRange_bit hs.sane true
      have evk := fun K hK => QR.toKind (hk := hK) (v := { e := .intConst .int 1, t := tInt }) (k := K) hs.sane hc
        rfl (QR.const (env := env) hc h1i)
      cases dec <;>
      · simp only [DataModel.ArithOp.isShift, Bool.false_eq_true, ↓reduceIte, hd]
        refine ⟨k1, rfl, rfl, rfl, rfl, (QR.assignOp (σ := σ) hs.sane hc ev1 (evk _ (commonKind_notChar ..)) (fun _ => rfl) (commonKind_notChar ..) (commonKind_notChar ..)).mono
          fun m _ x m' fp hx => ⟨fp, ?_⟩⟩
        simpa [qrun, qstore_qmap, hpl, fltTyp, qupd, arithE, DataModel.ArithOp.isShift, SV.toInt_int, pure, Except.pure]
          using hx
    · -- an object of a floating type: `E += 1` or `E -= 1` (§6.5.3.1p2)
      rename_i k _ hpl
      split at ht
      rotate_left
      · cases ht
      rename_i hpu
      cases ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpu
      exact elab_fltPre hs hc (fun e n' _ => elab_peff hs hc e n') ha hpl hpu.1 hpu.2 he
    · rename_i q t' vq hpl
      simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at ht
      obtain ⟨⟨hot, hok⟩, rfl⟩ := ht
      have hw : objTy σ.tags (.pointer q t') = true := (qty_wf l hpl).1
      simp only [Cl.WF, objTy, Bool.and_eq_true, Bool.not_eq_true'] at hw
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
      cases vq with
      | true =>
        -- a volatile pointer: read once and written once (§6.7.3p7)
        simp only [Bool.not_true, Bool.false_or] at hok
        obtain ⟨hk, e3, q3⟩ := elab_volInc hs hc (n := n) (fun e n' _ => elab_peff hs hc e n') ha
          (.inr ⟨_, _, rfl, hot, by cases dec <;> simp⟩) hpl hok (by simp) h1 he
        obtain ⟨E, rfl⟩ : ∃ E, v = { e := E, t := .pointer q t' } := ⟨_, e3⟩
        refine ⟨hk, rfl, rfl, rfl, rfl, q3.mono fun m _ x m' fp hx => ⟨fp, ?_⟩⟩
        simpa [qrun, hpl, vptr, vkind, fltTyp, pure, Except.pure] using hx
      | false =>
      obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1, -⟩ := (elab_peff hs hc l n ha hpl h1).lv
      have h1i : dm.inRange .int 1 := by simpa [bit] using inRange_bit hs.sane true
      have evc := QR.const (env := env) hc h1i
      obtain ⟨sz, hsz, hpos⟩ := objTy_size hs σ.tags ha.pos t' hot
      have hsz' : sizeAlign ctx.dm ctx.tenv t' = some (szOf dm σ.tags t', sz) := by
        rw [hc]; exact sizeAlign_ext ha.ctenv _ hsz
      cases dec
      · obtain ⟨rfl, rfl⟩ := assignOpEV_ptr (rk := .int) hs (ha.keep k1) t1 hot vol1 rfl
          (Or.inl rfl) he
        refine ⟨k1, rfl, rfl, NVOk.ofT rfl t1 rfl, t1, ?_⟩
        rw [t1]
        simp only [reduceCtorEq, ↓reduceIte]
        refine (QR.ptrAssignAdd (q := q) hc hsz' ev1 evc).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
        simpa [qrun, hpl, fltTyp, qupd, SV.toInt_int, pure, Except.pure] using hx
      · obtain ⟨rfl, rfl⟩ := assignOpEV_ptr (rk := .int) hs (ha.keep k1) t1 hot vol1 rfl
          (Or.inr rfl) he
        refine ⟨k1, rfl, rfl, NVOk.ofT rfl t1 rfl, t1, ?_⟩
        rw [t1]
        simp only [↓reduceIte]
        refine (QR.ptrAssignSub (q := q) (v2 := { e := .intConst .int 1, t := tInt }) hs hc hsz'
          hpos rfl ev1 evc).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
        simpa [qrun, hpl, fltTyp, qupd, SV.toInt_int, pure, Except.pure] using hx
    · -- a bit-field: `E += 1` or `E -= 1` (§6.5.3.1p2)
      rename_i hnl
      split at ht
      · rename_i kq hq
        cases ht
        rcases Option.or_eq_some_iff.1 hq with hq | ⟨-, hq⟩
        rotate_left
        · -- a volatile one (§6.7.3p7)
          obtain ⟨hpu, hq⟩ := Option.ite_none_right_eq_some.1 hq
          obtain ⟨pu, hpu⟩ := Option.isSome_iff_exists.1 hpu
          exact elab_vbPre hs hc (fun e n' _ => elab_peff hs hc e n') ha hq hpu he
        obtain ⟨b, kr, ps, hbt, hvr, hσs, rfl⟩ := bfAsg_some hq
        obtain ⟨hbl, hway, hpl'⟩ := bfTo_some hbt
        simp only [Option.map_some, Cl.vt, Option.some.injEq, CType.int.injEq] at hvr
        subst hvr
        rw [elabExpr] at he
        el_simp at he
        obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
        have ih : ElabBelow dm σ ctx env (n + 1) := fun e n' _ => elab_peff hs hc e n'
        obtain ⟨vb, k, tag, rn, tr, c0, o0, k1, rfl, hrn, evb, volb, htw, hpl, hqty, hw0, hwk,
          hsw, hj⟩ := elab_bfL hs hc ih ha hbl h1
        have hkind := bitKind_bfKind dm b.kind b.width
        have ha1 := ha.keep k1
        obtain ⟨core, qt, st, hfind, -, -, -, hcore⟩ := ha1.obj _ _ _ _ hσs
        have h1i : dm.inRange .int 1 := by simpa [bit] using inRange_bit hs.sane true
        have evc := QR.const (env := env) hc h1i
        have hpsσ : scratchPtr σ = some ps := by simp [scratchPtr, hσs]
        rw [show bfWay (nfVar s1) l (.const (.int 1 .int)) = _ from bfWay_mono (nfVar_of ha1) hway] at he
        rcases bfWay_cases hway with ⟨hbb, hW⟩ | ⟨hbb, hW⟩
        · obtain ⟨rfl, hfix, freeb, qu, hty, hR1⟩ := htw hbb
          rw [show bfWay (nfId σ) l (.const (.int 1 .int)) = _ from hW] at he
          obtain ⟨rfl, rfl⟩ := assignOpEV_bit (r := { e := .intConst .int 1, t := tInt }) (kr := .int)
            ha1.dm (fun _ => hfix) volb hsw hfind rfl rfl he
          have hcur := bfCur_qr hs hc ha freeb volb hkind (elab_peff hs hc _ n ha hty h1)
          refine ⟨k1, rfl, rfl, rfl, by rw [hkind], ?_⟩
          rw [← hkind]
          refine (QR.bfUpd hs hc qu evb hcore hw0 hwk hsw hj hR1 hcur (bfL_int hbl hbb) evc.toQN).mono
            fun m _ x m' fp hx => ⟨fp, ?_⟩
          rw [qrun_bitPre hqty hbl hpsσ hW] at hx
          exact hx
        · obtain ⟨c1, pp, hpp, hbp, hplace⟩ := bitPlace_place ha1 (pn := placeName) (hpl.resolve_left (by simp [hbb]))
            (l := bitEV vb k tag rn c0 b o0) volb
          replace hpp : placePtr σ = some pp := hpp
          obtain ⟨rfl, rfl⟩ := assignOpEV_bit (r := { e := .intConst .int 1, t := tInt }) (kr := .int)
            (pl := some c1) ha1.dm nofun volb hsw hfind rfl (hbp _ hW) he
          refine ⟨k1, rfl, rfl, rfl, by rw [hkind], ?_⟩
          rw [← hkind]
          rcases hW with hW | hW <;> rw [hW]
          · refine (QR.bfUpdP hs hc hplace hcore evb hw0 hwk hsw hj evc.toQN).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
            rw [qrun_bitPre hqty hbl hpsσ hW] at hx
            simp only [bitUpdRun, hpp] at hx
            exact hx
          · refine (QR.bfUpdL hs hc hplace hcore evb hw0 hwk hsw hj evc.toQN).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
            rw [qrun_bitPre hqty hbl hpsσ hW] at hx
            simp only [bitUpdRun, hpp] at hx
            exact hx
      · cases ht
  | .postfix dec l, n + 1, s, c, v, s', ha, ht, he => by
    refine Or.inl ?_
    simp only [qty] at ht
    split at ht
    · rename_i k vq hpl
      split at ht
      rotate_left
      · cases ht
      rename_i hok
      cases ht
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
      cases vq with
      | true =>
        -- a volatile object: read once and written once (§6.7.3p7)
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hok
        obtain ⟨hk, e3, q3⟩ := elab_volInc hs hc (n := n) (fun e n' _ => elab_peff hs hc e n') ha (.inl ⟨_, rfl⟩) hpl hok.1
          (fun _ => by simpa using hok.2) h1 he
        obtain ⟨E, rfl⟩ : ∃ E, v = { e := E, t := .int k } := ⟨_, e3⟩
        refine ⟨hk, rfl, rfl, rfl, rfl, q3.mono fun m _ x m' fp hx => ⟨fp, ?_⟩⟩
        simpa [qrun, hpl, pure, Except.pure] using hx
      | false =>
      obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1, -⟩ := (elab_peff hs hc l n ha hpl h1).lv
      obtain ⟨rfl, rfl⟩ := assignOpEV_int' (rk := .int) t1 b1 vol1 rfl he
      have hd : s'.dm = dm := (ha.keep k1).dm
      have h1i : dm.inRange .int 1 := by simpa [bit] using inRange_bit hs.sane true
      have evk := fun K hK => QR.toKind (hk := hK) (v := { e := .intConst .int 1, t := tInt }) (k := K) hs.sane hc
        rfl (QR.const (env := env) hc h1i)
      cases dec <;>
      · simp only [DataModel.ArithOp.isShift, Bool.false_eq_true, ↓reduceIte, hd]
        refine ⟨k1, rfl, rfl, rfl, rfl, (QR.assignOp (σ := σ) hs.sane hc ev1 (evk _ (commonKind_notChar ..)) (fun _ => rfl) (commonKind_notChar ..) (commonKind_notChar ..)).mono
          fun m _ x m' fp hx => ⟨fp, ?_⟩⟩
        simpa [qrun, qstore_qmap, hpl, qupd, arithE, DataModel.ArithOp.isShift, SV.toInt_int, pure, Except.pure]
          using hx
    · -- an object of a floating type: its old value, and `E += 1` or
      -- `E -= 1` (§6.5.2.4p2)
      rename_i k _ hpl
      split at ht
      rotate_left
      · cases ht
      rename_i hpu
      cases ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpu
      exact elab_fltPost hs hc (fun e n' _ => elab_peff hs hc e n') ha
        (fltRepr_vol (.inr ⟨_, rfl, (qty_wf l hpl).1⟩) (by simpa using hpu.1.1)) hpl hpu.1.2 hpu.2 he
    · rename_i q t' vq hpl
      simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at ht
      obtain ⟨⟨hot, hok⟩, rfl⟩ := ht
      have hw : objTy σ.tags (.pointer q t') = true := (qty_wf l hpl).1
      simp only [Cl.WF, objTy, Bool.and_eq_true, Bool.not_eq_true'] at hw
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
      cases vq with
      | true =>
        -- a volatile pointer: read once and written once (§6.7.3p7)
        simp only [Bool.not_true, Bool.false_or] at hok
        obtain ⟨hk, e3, q3⟩ := elab_volInc hs hc (n := n) (fun e n' _ => elab_peff hs hc e n') ha
          (.inr ⟨_, _, rfl, hot, by cases dec <;> simp⟩) hpl hok (by simp) h1 he
        obtain ⟨E, rfl⟩ : ∃ E, v = { e := E, t := .pointer q t' } := ⟨_, e3⟩
        refine ⟨hk, rfl, rfl, rfl, rfl, q3.mono fun m _ x m' fp hx => ⟨fp, ?_⟩⟩
        simpa [qrun, hpl, vptr, vkind, fltTyp, pure, Except.pure] using hx
      | false =>
      obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1, -⟩ := (elab_peff hs hc l n ha hpl h1).lv
      have h1i : dm.inRange .int 1 := by simpa [bit] using inRange_bit hs.sane true
      have evc := QR.const (env := env) hc h1i
      obtain ⟨sz, hsz, hpos⟩ := objTy_size hs σ.tags ha.pos t' hot
      have hsz' : sizeAlign ctx.dm ctx.tenv t' = some (szOf dm σ.tags t', sz) := by
        rw [hc]; exact sizeAlign_ext ha.ctenv _ hsz
      cases dec
      · obtain ⟨rfl, rfl⟩ := assignOpEV_ptr (rk := .int) hs (ha.keep k1) t1 hot vol1 rfl
          (Or.inl rfl) he
        refine ⟨k1, rfl, rfl, NVOk.ofT rfl t1 rfl, t1, ?_⟩
        rw [t1]
        simp only [reduceCtorEq, ↓reduceIte]
        refine (QR.ptrAssignAdd (q := q) hc hsz' ev1 evc).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
        simpa [qrun, hpl, fltTyp, qupd, SV.toInt_int, pure, Except.pure] using hx
      · obtain ⟨rfl, rfl⟩ := assignOpEV_ptr (rk := .int) hs (ha.keep k1) t1 hot vol1 rfl
          (Or.inr rfl) he
        refine ⟨k1, rfl, rfl, NVOk.ofT rfl t1 rfl, t1, ?_⟩
        rw [t1]
        simp only [↓reduceIte]
        refine (QR.ptrAssignSub (q := q) (v2 := { e := .intConst .int 1, t := tInt }) hs hc hsz'
          hpos rfl ev1 evc).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
        simpa [qrun, hpl, fltTyp, qupd, SV.toInt_int, pure, Except.pure] using hx
    · -- a bit-field (§6.5.2.4p2)
      split at ht
      · rename_i kq hq
        cases ht
        rcases Option.or_eq_some_iff.1 hq with hq | ⟨-, hq⟩
        rotate_left
        · -- a volatile one (§6.7.3p7)
          obtain ⟨hpu, hq⟩ := Option.ite_none_right_eq_some.1 hq
          obtain ⟨pu, hpu⟩ := Option.isSome_iff_exists.1 hpu
          exact elab_vbPost hs hc (fun e n' _ => elab_peff hs hc e n') ha hq hpu he
        obtain ⟨b, kr, ps, hbt, hvr, hσs, rfl⟩ := bfAsg_some hq
        obtain ⟨hbl, hway, hpl'⟩ := bfTo_some hbt
        simp only [Option.map_some, Cl.vt, Option.some.injEq, CType.int.injEq] at hvr
        subst hvr
        rw [elabExpr] at he
        el_simp at he
        obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
        have ih : ElabBelow dm σ ctx env (n + 1) := fun e n' _ => elab_peff hs hc e n'
        obtain ⟨vb, k, tag, rn, tr, c0, o0, k1, rfl, hrn, evb, volb, htw, hpl, hqty, hw0, hwk,
          hsw, hj⟩ := elab_bfL hs hc ih ha hbl h1
        have hkind := bitKind_bfKind dm b.kind b.width
        have ha1 := ha.keep k1
        obtain ⟨core, qt, st, hfind, -, -, -, hcore⟩ := ha1.obj _ _ _ _ hσs
        have hpsσ : scratchPtr σ = some ps := by simp [scratchPtr, hσs]
        rw [show bfWay (nfVar s1) l (.const (.int 1 .int)) = _ from bfWay_mono (nfVar_of ha1) hway] at he
        rcases bfWay_cases hway with ⟨hbb, hW⟩ | ⟨hbb, hW⟩
        · obtain ⟨rfl, hfix, freeb, qu, hty, hR1⟩ := htw hbb
          rw [show bfWay (nfId σ) l (.const (.int 1 .int)) = _ from hW] at he
          obtain ⟨rfl, rfl⟩ := assignOpEV_post ha1.dm (fun _ => hfix) volb hsw hfind rfl he
          have hcur := bfCur_qr hs hc ha freeb volb hkind (elab_peff hs hc _ n ha hty h1)
          refine ⟨k1, rfl, rfl, rfl, by rw [hkind], ?_⟩
          rw [← hkind]
          refine (QR.bfPost hs hc qu evb hcore hw0 hwk hsw hj
            (aop := if dec then .sub else .add) (by cases dec <;> rfl) hR1 hcur).mono
            fun m _ x m' fp hx => ⟨fp, ?_⟩
          rw [qrun_bitPost hqty hbl hpsσ] at hx
          simpa only [hbb] using hx
        · obtain ⟨c1, pp, hpp, hbp, hplace⟩ := bitPlace_place ha1 (pn := placeName) (hpl.resolve_left (by simp [hbb]))
            (l := bitEV vb k tag rn c0 b o0) volb
          replace hpp : placePtr σ = some pp := hpp
          obtain ⟨rfl, rfl⟩ := assignOpEV_post (pl := some c1) ha1.dm nofun volb hsw hfind (hbp _ hW) he
          refine ⟨k1, rfl, rfl, rfl, by rw [hkind], ?_⟩
          rw [← hkind]
          refine (QR.bfPostP hs hc hplace hcore evb hw0 hwk hsw hj
            (aop := if dec then .sub else .add) (by cases dec <;> rfl)).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
          rw [qrun_bitPost hqty hbl hpsσ] at hx
          simpa only [hbb, hpp] using hx
      · cases ht
  | .index a i, n + 1, s, c, v, s', ha, ht, he => by
    refine Or.inl ?_
    simp only [qty] at ht
    split at ht
    · rename_i ca ci hpa hpi
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨a0, sa0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨a1, sa1⟩, h2, he⟩ := bind_ok.1 he
      have Ra := elab_peff hs hc a n ha hpa h1
      obtain ⟨ka, -, -, tA, evA⟩ := Ra.rval hs hc ha hpa h2
      obtain ⟨⟨i0, si0⟩, h3, he⟩ := bind_ok.1 he
      obtain ⟨⟨i1, si1⟩, h4, he⟩ := bind_ok.1 he
      obtain ⟨ki, -, -, tI, evI⟩ := (elab_peff hs hc i n (ha.keep ka) hpi h3).rval hs hc (ha.keep ka) hpi h4
      have hk := ka.trans ki
      have hg : si1.guard = false := hk.guard.trans ha.guard
      have hd : si1.dm = dm := hk.dm.trans ha.dm
      obtain ⟨⟨i2, si2⟩, h5, he5⟩ := bind_ok.1 he
      clear he
      have hi : i2 = i1 ∧ si2 = si1 := by
        revert h5
        dsimp only
        generalize a0.t = T
        generalize a1.e = E
        intro h5
        split at h5
        · simp [StateT.get, bind, StateT.bind, hg, pure,
            StateT.pure, Except.pure, Except.bind] at h5
          exact ⟨h5.1.symm, h5.2.symm⟩
        · rename_i p
          simp only [StateT.get, bind, StateT.bind, pure,
            Except.pure, Except.bind] at h5
          cases hL : List.lookup p si1.counts with
          | none =>
            simp only [hL, StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h5
            exact ⟨h5.1.symm, h5.2.symm⟩
          | some ck =>
            simp only [hL, hg, Bool.false_eq_true, ite_false, StateT.pure, pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq] at h5
            exact ⟨h5.1.symm, h5.2.symm⟩
        · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h5
          exact ⟨h5.1.symm, h5.2.symm⟩
      obtain ⟨hi1, hi2⟩ := hi
      subst i2 si2
      obtain ⟨⟨p1, sp1⟩, h6, he⟩ := bind_ok.1 he5
      have ih : ElabBelow dm σ ctx env (n + 1) := fun e n' _ => elab_peff hs hc e n'
      -- a volatile `long double`: neither operand has an effect
      have hfree : ∀ {t : CType} {vq : Bool}, ldFree t vq (pureE a && bfDir i (volOr (volConv (volIn dm σ a) (some ca))
          (volConv (volIn dm σ i) (some ci)))) = true → ldVol t vq = true →
          quietE (.index a i) = true ∧ volIn dm σ (.index a i) = some false ∧ (effectFree a1.e && effectFree i1.e) = true := by
        intro t vq hg hld
        simp only [ldFree, hld, bfDir, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hg
        obtain ⟨hpa', hpi', hvo⟩ := hg
        obtain ⟨x, y, hx, hy, hxy⟩ := volOr_some hvo
        simp only [Eq.comm (a := false), Bool.or_eq_false_iff] at hxy
        obtain ⟨rfl, rfl⟩ := hxy
        have fa := volBase_free (elab_vol hs hc ih a n (by omega) (pureE_quietE hpa') ha hpa · h1) hpa (by rw [hpa]; exact hx) _ _ h2
        have fi := volBase_free (elab_vol hs hc ih i n (by omega) (pureE_quietE hpi') (ha.keep ka) hpi · h3) hpi (by rw [hpi]; exact hy) _ _ h4
        exact ⟨by simp [quietE, pureE_quietE hpa', pureE_quietE hpi'], by simp only [volIn, hpa, hpi]; exact hvo, by rw [fa, fi]; rfl⟩
      split at ht
      · rename_i q t ki' hva hvi
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
        obtain ⟨hot, rfl⟩ := ht
        rw [hpa, hpi] at hot
        have hqE : qty dm σ (.index a i) = some (.lv t (.of q)) := by simp only [qty, hpa, hpi, hva, hvi]; rw [if_pos hot]
        obtain ⟨hot, hgate⟩ := Bool.and_eq_true_iff.1 hot
        replace hot := (Bool.and_eq_true_iff.1 hot).1
        rw [hva] at tA evA
        rw [hvi] at tI evI
        rw [addEV_pi tA tI, ptrPlus_eq hs tA tI hot false si1 (ha.keep hk)] at h6
        cases h6
        simp only [Bool.false_eq_true, ite_false] at he
        rw [derefEV_eq (p := { e := .ptrAdd t a1.e i1.e, t := a1.t }) tA hot si1 hg] at he
        cases he
        obtain ⟨sz, hsz, -⟩ := objTy_size hs σ.tags ha.pos t hot
        refine ⟨hk, rfl, rfl, rfl, rfl, rfl, rfl, ?_, .of hqE (hfree (t := t) (vq := (Qual.of q).volatile) hgate)⟩
        refine (QL.deref (QR.ptrAdd hc (by rw [hc]; exact sizeAlign_ext ha.ctenv _ hsz) evA.numP evI)).mono fun m _ w m' fp hw => ?_
        refine ⟨fp, ?_⟩
        simpa [qrun, qval, qrun_qconvN, hpa, hpi, hva, hvi, Functor.map, SV.toInt_int,
          pure, Except.pure] using hw
      · rename_i ki' q t hva hvi
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
        obtain ⟨hot, rfl⟩ := ht
        rw [hpa, hpi] at hot
        have hqE : qty dm σ (.index a i) = some (.lv t (.of q)) := by simp only [qty, hpa, hpi, hva, hvi]; rw [if_pos hot]
        obtain ⟨hot, hgate⟩ := Bool.and_eq_true_iff.1 hot
        replace hot := (Bool.and_eq_true_iff.1 hot).1
        rw [hva] at tA evA
        rw [hvi] at tI evI
        rw [addEV_ip tA tI, ptrPlus_eq hs tI tA hot false si1 (ha.keep hk)] at h6
        cases h6
        simp only [Bool.false_eq_true, ite_false] at he
        rw [derefEV_eq (p := { e := .ptrAdd t i1.e a1.e, t := i1.t }) tI hot si1 hg] at he
        cases he
        obtain ⟨sz, hsz, -⟩ := objTy_size hs σ.tags ha.pos t hot
        refine ⟨hk, rfl, rfl, rfl, rfl, rfl, rfl, ?_, .of hqE fun h => ?_⟩
        rotate_left
        · obtain ⟨h1, h2, h3⟩ := hfree hgate h
          exact ⟨h1, h2, by simp only [effectFree]; rw [Bool.and_comm]; exact h3⟩
        refine (QL.deref (QR.ptrAdd hc (by rw [hc]; exact sizeAlign_ext ha.ctenv _ hsz) evI.numP evA)).mono fun m _ w m' fp hw => ?_
        refine ⟨fp, ?_⟩
        simpa [qrun, qval, qrun_qconvN, hpa, hpi, hva, hvi, Functor.map, SV.toInt_int,
          pure, Except.pure] using hw
      · cases ht
    · cases ht
  | .binary op a b, n + 1, s, c, v, s', ha, ht, he => by
    refine Or.inl ?_
    have ht0 := ht
    simp only [qty] at ht
    split at ht
    · rename_i ca cb hpa hpb
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨a0, sa0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨a1, sa1⟩, h2, he⟩ := bind_ok.1 he
      have nvA := (elab_peff hs hc a n ha hpa h1).rval_nv hs hc ha hpa h2
      obtain ⟨kpa, lA, fA, tA, evA⟩ := (elab_peff hs hc a n ha hpa h1).rval hs hc ha hpa h2
      obtain ⟨⟨b0, sb0⟩, h3, he⟩ := bind_ok.1 he
      obtain ⟨⟨b1, sb1⟩, h4, he⟩ := bind_ok.1 he
      have nvB := (elab_peff hs hc b n (ha.keep kpa) hpb h3).rval_nv hs hc (ha.keep kpa) hpb h4
      obtain ⟨kpb, lB, fB, tB, evB⟩ := (elab_peff hs hc b n (ha.keep kpa) hpb h3).rval hs hc (ha.keep kpa) hpb h4
      have hk := kpa.trans kpb
      have hg : sb1.guard = false := hk.guard.trans ha.guard
      have hd : sb1.dm = dm := hk.dm.trans ha.dm
      have hwa := (qty_wf a hpa).vt
      have hwb := (qty_wf b hpb).vt
      clear h1 h2 h3 h4
      -- a floating type (§6.3.1.8p1)
      by_cases hfo : fltOps op a1 b1 = true
      · simp only [hfo, ↓reduceIte] at he
        obtain ⟨t, rfl, hat, k3, e3, q3⟩ := fpBinary_ok hs hc (ha.keep hk) hpa hpb tA tB evA evB hfo ht0 he
        rw [e3]
        exact ⟨hk.trans k3, rfl, rfl, NVOk.of rfl (by rcases hat with ⟨_, rfl⟩ | ⟨_, rfl, -⟩ <;> rfl), rfl, q3⟩
      replace hfo : fltOps op a1 b1 = false := by simpa using hfo
      simp only [hfo, Bool.false_eq_true, ↓reduceIte] at he
      -- `+`: whatever the operands, without the checks of the safe profile, `addEV`
      have hadd : op = .add → addEV a1 b1 sb1 = .ok (v, s') := by
        rintro rfl
        dsimp only at he
        simp only [StateT.get, bind, StateT.bind, pure,
          Except.pure, Except.bind] at he
        revert he
        generalize a1.t = TA
        generalize a1.e = EA
        generalize b1.e = EB
        intro he
        split at he
        · rename_i q pt t p k x
          cases hL : List.lookup p sb1.counts with
          | none => simpa [hL] using he
          | some ck => simpa [hL, hg] using he
        · exact he
      split at ht
      · -- `&&` and `||` (§6.5.13p2, p3, §6.5.14p2, p3): operands of scalar types, each
        -- compared with 0
        rename_i hl
        obtain ⟨hop, hta, htb⟩ := hl
        cases ht
        have hma : (qty dm σ a).map Cl.vt = some ca.vt := by rw [hpa]; rfl
        have hmb : (qty dm σ b).map Cl.vt = some cb.vt := by rw [hpb]; rfl
        have he : ∃ x y s5, Elab.truth a1 sb1 = .ok (x, s5) ∧ Elab.truth b1 s5 = .ok (y, s') ∧
            v = { e := if op == .land then .logAnd x y else .logOr x y, t := tInt } := by
          rcases hop with rfl | rfl
          all_goals
            dsimp only at he
            simp only [requireScalar_test tA hta, requireScalar_test tB htb, StateT.bind, StateT.pure, pure,
              Except.pure, bind, Except.bind] at he
            obtain ⟨⟨x, s5⟩, h5, he⟩ := bind_ok.1 he
            obtain ⟨⟨y, s6⟩, h6, he⟩ := bind_ok.1 he
            cases he
            exact ⟨x, y, s5, h5, h6, rfl⟩
        obtain ⟨x, y, s5, h5, h6, rfl⟩ := he
        obtain ⟨k5, qa⟩ := truth_ok hs hc ha.fst tA hta (fun k h => by rw [h] at hwa; exact hwa) hg hma evA h5
        obtain ⟨k6, qb⟩ := truth_ok hs hc ha.fst tB htb (fun k h => by rw [h] at hwb; exact hwb)
          (k5.guard.trans hg) hmb evB h6
        replace hk := (hk.trans k5).trans k6
        rcases hop with rfl | rfl
        · refine ⟨hk, rfl, rfl, rfl, rfl, (QR.logAnd hs.sane qa qb).mono
            fun m _ w m' fp hw => ⟨fp, ?_⟩⟩
          simpa [qrun, qval, qrun_qconvN] using hw
        · refine ⟨hk, rfl, rfl, rfl, rfl, (QR.logOr hs.sane qa qb).mono
            fun m _ w m' fp hw => ⟨fp, ?_⟩⟩
          simpa [qrun, qval, qrun_qconvN] using hw
      split at ht
      · -- two integers
        rename_i _ _ ka kb hva hvb
        rw [hva] at tA evA
        rw [hvb] at tB evB
        cases op
        all_goals simp only [Option.some.injEq] at ht
        all_goals subst ht
        all_goals try (have he := hadd rfl; simp only [addEV] at he)
        all_goals try dsimp only at he
        all_goals simp only [arithOp, cmpOp, tA, tB, isArith, isInt, isFloat, Bool.true_and,
          Bool.or_false, ↓reduceIte, arithBinop_int tA tB, intBinop_eq tA tB, cmpEV_int tA tB,
          requireScalar_int tA, requireScalar_int tB, truth_int tA, truth_int tB, hd,
          DataModel.ArithOp.isShift, Bool.false_eq_true, StateT.bind, StateT.pure, pure,
          Except.pure, bind, Except.bind, beq_self_eq_true, reduceCtorEq, beq_iff_eq] at he
        all_goals (cases he)
        all_goals refine ⟨hk, rfl, rfl, rfl, rfl, ?_⟩
        all_goals first
          | refine (QR.binop hs.sane hc (QR.toKind hs.sane hc tA evA (commonKind_notChar ..))
              (QR.toKind hs.sane hc tB evB (commonKind_notChar ..)) (fun _ => rfl) (commonKind_notChar ..) (commonKind_notChar ..)).mono fun m _ w m' fp hw => ?_
          | refine (QR.binop hs.sane hc (QR.toKind hs.sane hc tA evA (promote_notChar ..))
              (QR.toKind hs.sane hc tB evB (promote_notChar ..))
              (fun h => by simp [DataModel.ArithOp.isShift] at h) (promote_notChar ..) (promote_notChar ..)).mono fun m _ w m' fp hw => ?_
          | refine (QR.cmp hs.sane (QR.toKind hs.sane hc tA evA (commonKind_notChar ..))
              (QR.toKind hs.sane hc tB evB (commonKind_notChar ..)) (commonKind_notChar ..)).mono fun m _ w m' fp hw => ?_
          | refine (QR.logAnd hs.sane (QR.test_int evA) (QR.test_int evB)).mono
              fun m _ w m' fp hw => ?_
          | refine (QR.logOr hs.sane (QR.test_int evA) (QR.test_int evB)).mono
              fun m _ w m' fp hw => ?_
        all_goals refine ⟨fp, ?_⟩
        all_goals simpa [qrun, qval, qrun_qconvN, qbin_qmap, hpa, hpb, hva, hvb, kindOfCl, fltConv, arithOf, cmpOf, qtest,
          DataModel.ArithOp.isShift, Functor.map, SV.toInt_int, pure, Except.pure] using hw
      -- a floating type: not here (`fltOps`)
      iterate 3
        · rename_i hl _ _ _ _ hva hvb
          rw [hva, hvb] at hl
          exact (fltOps_no hfo (tA.trans hva) (tB.trans hvb) rfl hl).elim
      · -- a pointer and an integer
        rename_i _ _ q t kb' hva hvb
        rw [hva] at tA evA hwa
        rw [hvb] at tB evB
        split at ht
        rotate_left
        · -- a comparison with a null pointer constant (§6.5.9p2)
          split at ht
          · rename_i hop
            cases ht
            obtain ⟨hop, -⟩ := hop
            rcases hop with rfl | rfl
            all_goals dsimp only at he
            all_goals simp only [arithOp, cmpOp] at he
            all_goals obtain ⟨rfl, rfl, hice, k0, hcv⟩ := cmpEV_pnull tA tB lB fB (NVOk.int nvB tB) he
            all_goals rw [hd, (ha.keep hk).tenv] at hcv
            all_goals refine ⟨hk, rfl, rfl, rfl, rfl, (QR.ptrCmp hs.sane evA.numP
              (QR.nullConvN (q := q) (t := t) hs hc ha.ctenv evB (iceExpr_closed _ hice) hcv)).mono
                fun m _ w m' fp hw => ⟨fp, ?_⟩⟩
            all_goals simpa [qrun, qval, qrun_qconvN, hpa, hpb, hva, hvb, fltConv, cmpOf, qbin_qmap2, SV.toPtr_ptr]
              using hw
          · cases ht
        rename_i hop
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
        obtain ⟨hot, rfl⟩ := ht
        obtain ⟨sz, hsz, hpos⟩ := objTy_size hs σ.tags ha.pos t hot
        rcases hop with rfl | rfl
        · have he := hadd rfl
          rw [addEV_pi tA tB, ptrPlus_eq hs tA tB hot false sb1 (ha.keep hk)] at he
          simp only [Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨hk, rfl, rfl, NVOk.ofT rfl tA rfl, tA,
            (QR.ptrAdd hc (by rw [hc]; exact sizeAlign_ext ha.ctenv _ hsz) evA.numP evB).mono fun m _ w m' fp hw => ?_⟩
          refine ⟨fp, ?_⟩
          simpa [qrun, qval, qrun_qconvN, hpa, hpb, hva, hvb, fltConv, cmpOf, Functor.map, SV.toInt_int,
            pure, Except.pure] using hw
        · dsimp only at he
          simp only [tA, tB, ptrPlus_eq hs tA tB hot true sb1 (ha.keep hk), ite_true,
            Except.ok.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨hk, rfl, rfl, rfl, rfl,
            (QR.ptrSub hs hc (by rw [hc]; exact sizeAlign_ext ha.ctenv _ hsz) hpos tB evA.numP evB).mono fun m _ w m' fp hw => ?_⟩
          refine ⟨fp, ?_⟩
          simpa [qrun, qval, qrun_qconvN, hpa, hpb, hva, hvb, fltConv, cmpOf, Functor.map, SV.toInt_int,
            pure, Except.pure] using hw
      · -- an integer and a pointer
        rename_i _ _ ka' q t hva hvb
        rw [hva] at tA evA
        rw [hvb] at tB evB hwb
        split at ht
        rotate_left
        · -- a comparison with a null pointer constant (§6.5.9p2)
          split at ht
          · rename_i hop
            cases ht
            obtain ⟨hop, -⟩ := hop
            rcases hop with rfl | rfl
            all_goals dsimp only at he
            all_goals simp only [arithOp, cmpOp] at he
            all_goals obtain ⟨rfl, rfl, hice, k0, hcv⟩ := cmpEV_nullp tA tB lA fA (NVOk.int nvA tA) he
            all_goals rw [hd, (ha.keep hk).tenv] at hcv
            all_goals refine ⟨hk, rfl, rfl, rfl, rfl, (QR.ptrCmp hs.sane
              (QR.nullConvN (q := q) (t := t) hs hc ha.ctenv evA (iceExpr_closed _ hice) hcv) evB.numP).mono
                fun m _ w m' fp hw => ⟨fp, ?_⟩⟩
            all_goals simpa [qrun, qval, qrun_qconvN, hpa, hpb, hva, hvb, fltConv, cmpOf, qbin_qmap1, SV.toPtr_ptr]
              using hw
          · cases ht
        rename_i hop
        subst hop
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
        obtain ⟨hot, rfl⟩ := ht
        obtain ⟨sz, hsz, -⟩ := objTy_size hs σ.tags ha.pos t hot
        have he := hadd rfl
        rw [addEV_ip tA tB, ptrPlus_eq hs tB tA hot false sb1 (ha.keep hk)] at he
        simp only [Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨hk, rfl, rfl, NVOk.ofT rfl tB rfl, tB,
          (QR.ptrAdd hc (by rw [hc]; exact sizeAlign_ext ha.ctenv _ hsz) evB.numP evA).mono fun m _ w m' fp hw => ?_⟩
        refine ⟨fp, ?_⟩
        simpa [qrun, qval, qrun_qconvN, hpa, hpb, hva, hvb, fltConv, cmpOf, Functor.map, SV.toInt_int,
          pure, Except.pure] using hw
      · -- two pointers
        rename_i _ _ qa ta qb tb hva hvb
        rw [hva] at tA evA hwa
        rw [hvb] at tB evB hwb
        split at ht
        · -- pointers to an object type and to `void`, compared by `==` or `!=` (§6.5.9p2)
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
          obtain ⟨⟨hop, -⟩, rfl⟩ := ht
          rcases hop with rfl | rfl
          all_goals dsimp only at he
          all_goals simp only [arithOp, cmpOp] at he
          all_goals obtain ⟨rfl, rfl⟩ := cmpEV_ptrs tA tB he
          all_goals refine ⟨hk, rfl, rfl, rfl, rfl,
            (QR.ptrCmp hs.sane evA.numP evB.numP).mono fun m _ w m' fp hw => ?_⟩
          all_goals refine ⟨fp, ?_⟩
          all_goals simpa [qrun, qval, qrun_qconvN, hpa, hpb, hva, hvb, fltConv, cmpOf, Functor.map, SV.toInt_int,
            pure, Except.pure] using hw
        rename_i hne
        have hte : ta = tb := Decidable.not_not.1 hne
        subst hte
        split at ht
        · rename_i hop
          subst hop
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
          obtain ⟨hot, rfl⟩ := ht
          obtain ⟨sz, hsz, -⟩ := objTy_size hs σ.tags ha.pos ta hot
          dsimp only at he
          simp only [tA, tB, compatible_refl ta, Bool.not_true, Bool.false_eq_true, ite_false,
            elemOf, objTy_isComplete hs hot sb1 (ha.keep hk), bind, StateT.bind, Except.bind, pure,
            StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, ha.dm, pdKind_eq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨hk, rfl, rfl, rfl, rfl,
            (QR.ptrDiff hs hc (by rw [hc]; exact sizeAlign_ext ha.ctenv _ hsz) evA.numP evB.numP).mono fun m _ w m' fp hw => ?_⟩
          refine ⟨fp, ?_⟩
          simpa [qrun, qval, qrun_qconvN, hpa, hpb, hva, hvb, fltConv, cmpOf, Functor.map, SV.toInt_int,
            pure, Except.pure] using hw
        · split at ht
          · rename_i hop' hop
            cases ht
            cases op <;> simp [cmpOf] at hop
            all_goals dsimp only at he
            all_goals simp only [arithOp, cmpOp] at he
            all_goals obtain ⟨rfl, rfl⟩ := cmpEV_ptrs tA tB he
            all_goals refine ⟨hk, rfl, rfl, rfl, rfl,
              (QR.ptrCmp hs.sane evA.numP evB.numP).mono fun m _ w m' fp hw => ?_⟩
            all_goals refine ⟨fp, ?_⟩
            all_goals simpa [qrun, qval, qrun_qconvN, hpa, hpb, hva, hvb, fltConv, cmpOf, Functor.map, SV.toInt_int,
              pure, Except.pure] using hw
          · cases ht
      · cases ht
    · cases ht
termination_by _ n => n

/-- `elab_peff` with its earlier conclusion, `QRes`, for every expression
that classifies as an lvalue: `BfRes` is for values only. -/
theorem elab_peff_lv (hs : PSane dm) (hc : ctx.dm = dm) (e : Ast.Expr) (n : Nat)
    {s : Elab.St} {t : CType} {q : Qual} {v : EV} {s' : Elab.St}
    (ha : PAgrees dm σ s ctx env) (ht : qty dm σ e = some (.lv t q))
    (he : elabExpr n e s = .ok (v, s')) : QRes dm σ ctx env e s v s' (.lv t q) :=
  (elab_peff hs hc e n ha ht he).resolve_right fun h => by
    rcases h with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> cases h

/-- `elab_peff` with its earlier conclusion, `QRes`, for every expression
that is neither a member nor a parenthesized one nor a function
designator (`fnDes`, `derefE`), as were all those the fragment had before bit-fields. -/
theorem elab_peff_nonBf (hs : PSane dm) (hc : ctx.dm = dm) (e : Ast.Expr) (n : Nat)
    {s : Elab.St} {c : Cl} {v : EV} {s' : Elab.St}
    (ha : PAgrees dm σ s ctx env) (ht : qty dm σ e = some c) (hb : bfExpr e = false)
    (hf : ((fnDes σ e).isSome || derefE e) = false)
    (he : elabExpr n e s = .ok (v, s')) : QRes dm σ ctx env e s v s' c :=
  (elab_peff hs hc e n ha ht he).resolve_right fun h => by
    rcases h with h | h
    · have := h.1; rw [hb] at this; cases this
    · have := h.1; rw [hf] at this; cases this

/-- `elab_peff` for every fuel below `N`. -/
theorem elabBelow (hs : PSane dm) (hc : ctx.dm = dm) (N : Nat) : ElabBelow dm σ ctx env N :=
  fun e n _ => elab_peff hs hc e n

end safecc.Front.Sem
