-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabPEffBase

/-!
# An expression without side effects gives a core expression without

What the elaborator gives for an expression that its form shows to have no
side effect (`pureE`) is a core expression that may be evaluated again
(`Elab.effectFree`). So the elaborator evaluates the lvalue of a compound
assignment of a floating type twice, and needs no object to keep its
address in (`Elab.fpAssignOp`, §6.5.16.2p3).
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}

/-- An expression of the form `pureE` that is no lvalue has no structure
or union type: those are of objects (§6.5.2.3p3). -/
theorem pureE_noAgg : ∀ (e : Ast.Expr), pureE e = true → ∀ k tag, qty dm σ e ≠ some (.rv (.composite k tag))
  | .paren e, h, k, tag, hq => pureE_noAgg e h k tag (by simpa [qty] using hq)
  | .ident x, _, k, tag, hq => by
    simp only [qty] at hq
    repeat' split at hq
    all_goals cases hq
  | .const (.int ..), _, k, tag, hq | .const (.char ..), _, k, tag, hq => by
    simp only [qty] at hq
    split at hq <;> cases hq
  | .member e arrow f, h, k, tag, hq => by
    simp only [qty] at hq
    split at hq
    · rename_i c hc
      split at hq
      · repeat' split at hq
        all_goals cases hq
      · split at hq
        · cases hq
        · obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.1 hq
          obtain ⟨k', tag', -, -, -, -, -, h1, -⟩ := rvMem_some dm σ (o := r.1) (t := r.2) hr
          cases h1
          exact pureE_noAgg e h k' tag' hc
    · cases hq
  | .unary op e, h, k, tag, hq => by
    simp only [pureE, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, -⟩ := h
    simp only [qty, show ("*" : String) ≠ "&" by decide, ↓reduceIte] at hq
    repeat' split at hq
    all_goals cases hq
  | .index a i, _, k, tag, hq => by
    simp only [qty] at hq
    repeat' split at hq
    all_goals cases hq
  | .binary op a b, _, k, tag, hq => by
    simp only [qty, fbinCl] at hq
    repeat' split at hq
    all_goals cases hq
  | .string _, h, _, _, _ | .sizeofE _, h, _, _, _ | .sizeofT _, h, _, _, _ | .alignofT _, h, _, _, _
  | .call .., h, _, _, _ | .postfix .., h, _, _, _ | .prefix .., h, _, _, _ | .assign .., h, _, _, _
  | .cond .., h, _, _, _ | .comma .., h, _, _, _ | .compound .., h, _, _, _ | .generic .., h, _, _, _
  | .cast .., h, _, _, _ | .const (.kw _), h, _, _, _ | .const (.ident _), h, _, _, _
  | .const (.float _), h, _, _, _ | .const (.str ..), h, _, _, _ | .const (.punct _), h, _, _, _ => by
    simp [pureE] at h

/-- Reading a bit-field through an lvalue without side effects has none. -/
theorem bitRV_free {lv : Expr} (h : effectFree lv = true) (b : BitF) : effectFree (bitRV dm lv b).e = true := by
  have hpart : ∀ (wk : IntKind) (i j : Nat), effectFree (if i == 0 then
      .cast (.int .uchar) (.int wk) (.load (.int .uchar) (elemLv dm (.int .uchar) lv j)) else
      .binop .shl wk (.cast (.int .uchar) (.int wk) (.load (.int .uchar) (elemLv dm (.int .uchar) lv j)))
        (.intConst .int (8 * i))) = true := by
    intro wk i j
    split <;> simp [effectFree, elemLv, h]
  have hfold : ∀ (wk : IntKind) (f : Nat → Expr), (∀ i, effectFree (f i) = true) → ∀ (l : List Nat) (a : Expr),
      effectFree a = true → effectFree (l.foldl (fun acc j => .binop .bor wk acc (f j)) a) = true := by
    intro wk f hf l
    induction l with
    | nil => exact fun _ h => h
    | cons x l ih => exact fun a ha => ih _ (by simp [effectFree, ha, hf])
  have hbytes : ∀ is, effectFree (bitBytes dm (fun i => elemLv dm (.int .uchar) lv i) b.bit b.width false is) =
      true := by
    intro is
    unfold bitBytes
    cases is with
    | nil => rfl
    | cons i rest => exact hfold _ _ (fun i => hpart _ _ _) _ _ (hpart _ _ _)
  have hload : effectFree (bitLoad dm (fun i => elemLv dm (.int .uchar) lv i) b.bit b.width false) = true := by
    unfold bitLoad bitField
    dsimp only
    split <;> split <;> simp [effectFree, hbytes]
  have hto : ∀ (a b : IntKind) (x : Expr), effectFree x = true →
      effectFree (if a == b then x else .cast (.int a) (.int b) x) = true := by
    intro a b x hx
    split <;> simpa [effectFree] using hx
  unfold bitRV bitValue
  dsimp only
  split
  · exact hto _ _ _ hload
  · split
    · exact hto _ _ _ (by simpa [effectFree] using hload)
    · exact hto _ _ _ (by simpa [effectFree] using hload)

/-- The value of an lvalue without side effects has none. -/
theorem rval_free {v v1 : EV} {s s1 : Elab.St} (h : effectFree v.e = true) (hv : v.volatile = false)
    (hb : v.bits = none) (hr : rval v s = .ok (v1, s1)) : effectFree v1.e = true := by
  unfold rval at hr
  cases hf : v.fn
  rotate_left
  · simp only [hf, ↓reduceIte] at hr; cases hr; exact h
  cases hl : v.lv
  · simp only [hf, hl, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hr; cases hr; exact h
  simp only [hf, hl, hb, hv, Bool.false_eq_true, ↓reduceIte, Bool.not_true, bind, StateT.bind, pure, StateT.pure,
    Except.pure, Except.bind] at hr
  cases ht : v.t <;> simp only [ht] at hr
  case array => cases hr; simpa [effectFree] using h
  case int => cases hr; simpa [effectFree] using h
  case pointer => cases hr; simpa [effectFree] using h
  case composite =>
    obtain ⟨b, s2, -, hr⟩ := st_bind_ok.1 hr
    split at hr
    · exact absurd hr err_bind_ok
    · cases hr; simpa [effectFree] using h
  case float k => cases k <;> (cases hr; simpa [effectFree] using h)
  all_goals exact absurd hr err_ok

theorem toKind_free {v : EV} (h : effectFree v.e = true) (k : IntKind) : effectFree (toKind k v) = true := by
  unfold toKind; split <;> simpa [effectFree] using h

/-- `effectFree` of what the elaborator gives, and of its value (`rval`). -/
def FreeRes (v : EV) (s : Elab.St) : Prop :=
  effectFree v.e = true ∧ ∀ v1 s1, rval v s = .ok (v1, s1) → effectFree v1.e = true

theorem FreeRes.of {v : EV} {s : Elab.St} (h : effectFree v.e = true) (hv : v.volatile = false)
    (hb : v.bits = none) : FreeRes v s := ⟨h, fun _ _ => rval_free h hv hb⟩

theorem FreeRes.fn {v : EV} {s : Elab.St} (h : effectFree v.e = true) (hf : v.fn = true) : FreeRes v s :=
  ⟨h, fun v1 s1 hr => by rw [rval_fn hf] at hr; cases hr; exact h⟩

theorem FreeRes.value {v : EV} {s : Elab.St} (h : effectFree v.e = true) (hf : v.fn = false) (hl : v.lv = false) :
    FreeRes v s := ⟨h, fun v1 s1 hr => by
  unfold rval at hr
  simp only [hf, hl, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hr
  cases hr; exact h⟩

/-- `*p` for a pointer value without side effects. -/
theorem derefEV_free {p v : EV} {q : Quals} {t : CType} {s s' : Elab.St} (hp : p.t = .pointer q t)
    (h : effectFree p.e = true) (hg : s.guard = false) (hq : isFunc t = false → q.volatile = false)
    (he : derefEV p s = .ok (v, s')) : FreeRes v s' := by
  unfold derefEV at he
  simp only [hp] at he
  cases hf : isFunc t
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at he
    cases hv : t == .void
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, get, getThe, MonadStateOf.get,
        StateT.get, pure, StateT.pure, Except.pure, Except.bind, hg] at he
      cases he
      refine .of ?_ (hq hf) rfl
      simp only [effectFree]
      split <;> exact h
    · simp only [hv, ↓reduceIte] at he
      exact absurd he err_bind_ok
  · simp only [hf, ↓reduceIte] at he
    cases he
    exact .fn h rfl

theorem MChain.free {E : TypeEnv} {e0 e : Expr} {o : Nat} (h : MChain E e0 e o) :
    effectFree e = effectFree e0 := by
  induction h with
  | one => rfl
  | step _ _ ih => exact ih

/-- **The elaborator gives a core expression without side effects for an
expression without** (`pureE`). -/
theorem elab_free (hs : PSane dm) (hc : ctx.dm = dm) {N : Nat} (ih : ElabBelow dm σ ctx env N) :
    ∀ (e : Ast.Expr) (n : Nat), n < N → pureE e = true → ∀ {s : Elab.St} {c : Cl} {v : EV} {s' : Elab.St},
      PAgrees dm σ s ctx env → qty dm σ e = some c → (∀ k, c ≠ .rv (.float k)) →
      elabExpr n e s = .ok (v, s') → FreeRes v s'
  | e, 0, _, _, s, c, v, s', ha, ht, _, he => by
    rw [elabExpr] at he
    exact absurd he err_ok
  | .const (.int x k), n + 1, _, _, s, c, v, s', ha, ht, hnf, he
  | .const (.char x k), n + 1, _, _, s, c, v, s', ha, ht, hnf, he => by
    rw [elabExpr] at he
    el_simp at he
    cases he
    exact .value rfl rfl rfl
  | .ident x, n + 1, hn, _, s, c, v, s', ha, ht, hnf, he => by
    have hR := ih (.ident x) (n + 1) hn ha ht he
    have hsh : effectFree v.e = true := by
      simp only [qty] at ht
      split at ht
      · cases ht
      rename_i hres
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
          obtain ⟨core, qt, st, hf, -⟩ := ha.obj x t q p hσ
          rw [hf] at he
          cases st
          · simp only [Bool.false_eq_true, ↓reduceIte, StateT.pure, pure, Except.pure] at he
            cases he; rfl
          · simp only [↓reduceIte, noteRef, StateT.bind, modify, modifyGet,
              MonadStateOf.modifyGet, StateT.modifyGet, StateT.pure, pure, Except.pure, bind,
              Except.bind] at he
            cases he; rfl
        | enumC w =>
          rw [ha.enum x w hσ] at he
          simp only [StateT.pure, pure, Except.pure] at he
          cases he; rfl
        | fn g r ps =>
          obtain ⟨p, hx, -, -, -⟩ := ha.fn x g r ps hσ
          rw [hx] at he
          simp only [noteRef, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
            StateT.modifyGet, StateT.pure, pure, Except.pure, bind, Except.bind] at he
          cases he; rfl
        | tdef => simp [hσ] at ht
    rcases hR with hR | ⟨hb, -⟩ | ⟨-, -, -, -, hf, -⟩
    · cases c with
      | lv t q => exact .of hsh hR.2.2.2.2.2.2.1 hR.2.2.1
      | rv t => exact .value hsh hR.2.1 hR.2.2.1
    · cases hb
    · exact .fn hsh hf
  | .paren e, n + 1, hn, hp, s, c, v, s', ha, ht, hnf, he => by
    rw [elabExpr] at he
    el_simp at he
    exact elab_free hs hc ih e n (by omega) hp ha (by simpa [qty] using ht) hnf he
  | .member e arrow f, n + 1, hn, hp, s, c, v, s', ha, ht, hnf, he => by
    have hR := ih (.member e arrow f) (n + 1) hn ha ht he
    simp only [pureE] at hp
    have ht0 := ht
    simp only [qty] at ht
    split at ht
    rotate_left
    · cases ht
    rename_i ce hpe
    split at ht
    · rename_i k tag q hb
      split at ht
      · -- a member that is no bit-field
        rename_i o t c' hm
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
        obtain ⟨hot, rfl⟩ := ht
        rcases hR with hR | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
        rotate_left
        · cases h
        · cases h
        refine .of ?_ hR.2.2.2.2.2.2.1 hR.2.2.1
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
            obtain ⟨k1, f1, b1, l1, t1, q1, vol1, ev1⟩ := (ih e n (by omega) ha hpe h1).lv
            have hf0 := (elab_free hs hc ih e n (by omega) hp ha hpe (by simp) h1).1
            dsimp only at he
            simp only [l1, t1] at he
            obtain ⟨ce1, hch, hx⟩ := selectMember_agree (ha.keep k1) t1 hm he
            cases hx
            rw [hch.free]; exact hf0
        | true =>
          simp only [Cl.base, ↓reduceIte] at hb
          split at hb
          · rename_i q' t' hvt
            simp only [Option.some.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, rfl⟩ := hb
            have hw := (qty_wf e hpe).vt
            rw [hvt] at hw
            replace hw := objTy_ptr_old hw rfl
            rw [elabExpr] at he
            el_simp at he
            obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
            simp only [↓reduceIte] at h1
            obtain ⟨⟨va, sa⟩, h2, h1⟩ := bind_ok.1 h1
            obtain ⟨⟨vb, sb⟩, h3, h1⟩ := bind_ok.1 h1
            obtain ⟨kb, lb, fb, tb, evb⟩ := (ih e n (by omega) ha hpe h2).rval hs hc ha hpe h3
            have hf0 := (elab_free hs hc ih e n (by omega) hp ha hpe
              (fun k h => by rw [h] at hvt; cases hvt) h2).2 _ _ h3
            have hab := ha.keep kb
            rw [hvt] at tb
            dsimp only at h1
            rw [derefEV_eq tb (σ := σ) hw.2 sb hab.guard] at h1
            cases h1
            dsimp only at he
            obtain ⟨ce1, hch, hx⟩ := selectMember_agree hab rfl hm he
            cases hx
            rw [hch.free]; simpa [effectFree] using hf0
          · cases hb
      · -- a bit-field
        split at ht
        rotate_left
        · cases ht
        rename_i b hbf
        split at ht
        rotate_left
        · cases ht
        rename_i hbb
        obtain ⟨t0, q0, rfl⟩ := bfBase_lv hbb hpe hb
        have hw0 := bfOf_some hbf
        obtain ⟨bf, tb, -, -, -, -, -, -, -, hk, hw0, hwk, hsw, hj⟩ := hw0
        have hkind := bitKind_bfKind hs.sane hk hw0 hwk
        have key : ∃ vb rn, PKeeps s s' ∧ v = bitEV vb k tag rn (σ.cq k tag f) b ∧ vb.volatile = false ∧
            effectFree vb.e = true := by
          obtain ⟨hpe', -⟩ := qty_bfBase e hbb hpe
          obtain ⟨vb, sb, kb, hvb, hsel, -, hvol, hfree⟩ := elab_bfBaseLv hs hc ha hbb hpe' hb he
          obtain ⟨rn, tr, -, hsel'⟩ := selectMember_bits (ha.keep kb) hvb hbf
          rw [hsel'] at hsel
          simp only [Except.ok.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          exact ⟨vb, rn, kb, rfl, hvol, hfree⟩
        obtain ⟨vb, rn, k1, rfl, h2, h3⟩ := key
        refine ⟨by simpa [bitEV, effectFree] using h3, fun v1 s1 hr => ?_⟩
        rw [rval_bitEV (ha.keep k1).dm h3 h2 hkind] at hr
        cases hr
        exact bitRV_free (by simpa [effectFree] using h3) b
    · -- a member of a value that is no lvalue: not of this form
      exfalso
      split at ht
      · cases ht
      · obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.1 ht
        obtain ⟨k', tag', -, -, -, -, -, h1, -⟩ := rvMem_some dm σ (o := r.1) (t := r.2) hr
        cases h1
        exact pureE_noAgg e hp k' tag' hpe
  | .unary op e, n + 1, hn, hp, s, c, v, s', ha, ht, hnf, he => by
    simp only [pureE, Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨rfl, hp⟩ := hp
    simp only [qty, show ("*" : String) ≠ "&" by decide, ↓reduceIte] at ht
    split at ht
    rotate_left
    · cases ht
    rename_i ce hpe
    rw [elabExpr] at he
    el_simp at he
    obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
    obtain ⟨⟨v1, s1⟩, h2, he⟩ := bind_ok.1 he
    obtain ⟨k1, l1, f1, t1, ev1⟩ := (ih e n (by omega) ha hpe h1).rval hs hc ha hpe h2
    have hw := (qty_wf e hpe).vt
    split at ht
    rotate_left
    · cases ht
    rename_i q t hvt
    have hf0 := (elab_free hs hc ih e n (by omega) hp ha hpe
      (fun k h => by rw [h] at hvt; cases hvt) h1).2 _ _ h2
    rw [hvt] at t1 hw
    exact derefEV_free t1 hf0 (ha.keep k1).guard (fun hnf => (objTy_ptr_old hw (by
      cases t <;> first | rfl | simp [isFunc] at hnf)).1) he
  | .index a i, n + 1, hn, hp, s, c, v, s', ha, ht, hnf, he => by
    simp only [pureE, Bool.and_eq_true] at hp
    simp only [qty] at ht
    split at ht
    rotate_left
    · cases ht
    · rename_i ca ci hpa hpi
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨a0, sa0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨a1, sa1⟩, h2, he⟩ := bind_ok.1 he
      obtain ⟨ka, -, -, tA, evA⟩ := (ih a n (by omega) ha hpa h1).rval hs hc ha hpa h2
      have hna : (∀ k, ca ≠ .rv (.float k)) ∧ ∀ k, ci ≠ .rv (.float k) :=
        ⟨fun k h => by rw [h] at ht; simp [Cl.vt] at ht, fun k h => by
          rw [h] at ht; simp only [Cl.vt] at ht; split at ht <;> first | cases ht | contradiction⟩
      have fA := (elab_free hs hc ih a n (by omega) hp.1 ha hpa hna.1 h1).2 _ _ h2
      obtain ⟨⟨i0, si0⟩, h3, he⟩ := bind_ok.1 he
      obtain ⟨⟨i1, si1⟩, h4, he⟩ := bind_ok.1 he
      obtain ⟨ki, -, -, tI, evI⟩ := (ih i n (by omega) (ha.keep ka) hpi h3).rval hs hc (ha.keep ka) hpi h4
      have fI := (elab_free hs hc ih i n (by omega) hp.2 (ha.keep ka) hpi hna.2 h3).2 _ _ h4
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
      have hwa := (qty_wf a hpa).vt
      have hwi := (qty_wf i hpi).vt
      split at ht
      · rename_i q t ki' hva hvi
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
        obtain ⟨hot, rfl⟩ := ht
        rw [hva] at tA
        rw [hvi] at tI
        rw [addEV_pi tA tI, ptrPlus_eq hs tA tI hot false si1 (ha.keep hk)] at h6
        cases h6
        rw [hva] at hwa
        exact derefEV_free (p := { e := .ptrAdd t a1.e i1.e, t := a1.t }) tA (by simp [effectFree, fA, fI]) hg
          (fun _ => (objTy_ptr_old hwa (objTy_funTy hot)).1) he
      · rename_i ki' q t hva hvi
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
        obtain ⟨hot, rfl⟩ := ht
        rw [hva] at tA
        rw [hvi] at tI
        rw [addEV_ip tA tI, ptrPlus_eq hs tI tA hot false si1 (ha.keep hk)] at h6
        cases h6
        rw [hvi] at hwi
        exact derefEV_free (p := { e := .ptrAdd t i1.e a1.e, t := i1.t }) tI (by simp [effectFree, fA, fI]) hg
          (fun _ => (objTy_ptr_old hwi (objTy_funTy hot)).1) he
      · cases ht
  | .binary op a b, n + 1, hn, hp, s, c, v, s', ha, ht, hnf, he => by
    simp only [pureE, Bool.and_eq_true] at hp
    obtain ⟨⟨hop, hpa'⟩, hpb'⟩ := hp
    have hnc : cmpOf op = none := by cases op <;> first | rfl | cases hop
    simp only [qty] at ht
    split at ht
    rotate_left
    · cases ht
    rename_i ca cb hpa hpb
    rw [elabExpr] at he
    el_simp at he
    obtain ⟨⟨a0, sa0⟩, h1, he⟩ := bind_ok.1 he
    obtain ⟨⟨a1, sa1⟩, h2, he⟩ := bind_ok.1 he
    obtain ⟨ka, -, -, tA, evA⟩ := (ih a n (by omega) ha hpa h1).rval hs hc ha hpa h2
    obtain ⟨⟨b0, sb0⟩, h3, he⟩ := bind_ok.1 he
    obtain ⟨⟨b1, sb1⟩, h4, he⟩ := bind_ok.1 he
    obtain ⟨kb, -, -, tB, evB⟩ := (ih b n (by omega) (ha.keep ka) hpb h3).rval hs hc (ha.keep ka) hpb h4
    have hk := ka.trans kb
    have hg : sb1.guard = false := hk.guard.trans ha.guard
    have hd : sb1.dm = dm := hk.dm.trans ha.dm
    have hnl : ¬ (op = .land ∨ op = .lor) := by rintro (rfl | rfl) <;> cases hop
    simp only [hnl, false_and, ↓reduceIte] at ht
    -- a floating type would be the type of the result
    have hfl : ∀ k, fbinCl op k = some c → False := by
      intro k h
      cases op <;> first | (cases hop; done) | (cases h; done) | (cases h; exact hnf k rfl)
    have hna : (∀ k, ca.vt ≠ .float k) ∧ ∀ k, cb.vt ≠ .float k := by
      constructor <;> intro k h <;> rw [h] at ht <;> split at ht <;>
        first | (exact hfl _ ht) | (cases ht; done) | contradiction
    have fA := (elab_free hs hc ih a n (by omega) hpa' ha hpa (fun k h => hna.1 k (by rw [h]; rfl)) h1).2 _ _ h2
    have fB := (elab_free hs hc ih b n (by omega) hpb' (ha.keep ka) hpb
      (fun k h => hna.2 k (by rw [h]; rfl)) h3).2 _ _ h4
    have hfo : fltOps op a1 b1 = false := by
      have h1 : isFloat a1.t = false := by
        rw [tA]; cases h : ca.vt <;> first | rfl | exact absurd h (hna.1 _)
      have h2 : isFloat b1.t = false := by
        rw [tB]; cases h : cb.vt <;> first | rfl | exact absurd h (hna.2 _)
      simp [fltOps, h1, h2]
    simp only [hfo, Bool.false_eq_true, ↓reduceIte] at he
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
    · -- two integers
      rename_i _ _ ka' kb' hva hvb
      rw [hva] at tA
      rw [hvb] at tB
      cases op
      all_goals first | (cases hop; done) | skip
      all_goals try (have he := hadd rfl; simp only [addEV] at he)
      all_goals try dsimp only at he
      all_goals simp only [arithOp, tA, tB, isArith, isInt, isFloat, Bool.true_and, Bool.or_false,
        arithBinop_int tA tB, intBinop_eq tA tB, hd,
        DataModel.ArithOp.isShift, Bool.false_eq_true, ↓reduceIte] at he
      all_goals (cases he; exact .value (by simp [effectFree, toKind_free fA, toKind_free fB]) rfl rfl)
    · rename_i hva hvb; exact absurd hva (hna.1 _)
    · rename_i hva hvb; exact absurd hva (hna.1 _)
    · rename_i hva hvb; exact absurd hvb (hna.2 _)
    · -- a pointer and an integer
      rename_i _ _ q t kb' hva hvb
      rw [hva] at tA
      rw [hvb] at tB
      split at ht
      rotate_left
      · cases op <;> first | (cases hop; done) | simp_all
      rename_i hop'
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
      obtain ⟨hot, rfl⟩ := ht
      rcases hop' with rfl | rfl
      · have he := hadd rfl
        rw [addEV_pi tA tB, ptrPlus_eq hs tA tB hot false sb1 (ha.keep hk)] at he
        cases he
        exact .value (by simp [effectFree, fA, fB]) rfl rfl
      · dsimp only at he
        simp only [tA, tB, ptrPlus_eq hs tA tB hot true sb1 (ha.keep hk), ite_true] at he
        cases he
        exact .value (by simp [effectFree, fA, toKind_free fB]) rfl rfl
    · -- an integer and a pointer
      rename_i _ _ ka' q t hva hvb
      rw [hva] at tA
      rw [hvb] at tB
      split at ht
      rotate_left
      · cases op <;> first | (cases hop; done) | simp_all
      rename_i hop'
      subst hop'
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
      obtain ⟨hot, rfl⟩ := ht
      have he := hadd rfl
      rw [addEV_ip tA tB, ptrPlus_eq hs tB tA hot false sb1 (ha.keep hk)] at he
      cases he
      exact .value (by simp [effectFree, fA, fB]) rfl rfl
    · -- two pointers
      rename_i _ _ qa ta qb tb hva hvb
      rw [hva] at tA
      rw [hvb] at tB
      split at ht
      · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
        obtain ⟨⟨hop', -⟩, rfl⟩ := ht
        rcases hop' with rfl | rfl <;> cases hop
      rename_i hne
      have hte : ta = tb := Decidable.not_not.1 hne
      subst hte
      split at ht
      · rename_i hop'
        subst hop'
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
        obtain ⟨hot, rfl⟩ := ht
        dsimp only at he
        simp only [tA, tB, compatible_refl ta hot, Bool.not_true, Bool.false_eq_true, ite_false,
          elemOf, objTy_isComplete hs hot sb1 (ha.keep hk), bind, StateT.bind, Except.bind, pure,
          StateT.pure, Except.pure] at he
        cases he
        exact .value (toKind_free (by simp [effectFree, fA, fB]) _) rfl rfl
      · cases op <;> first | (cases hop; done) | simp_all [cmpOf]
    · cases ht
  | .string _, _ + 1, _, h, _, _, _, _, _, _, _, _ | .sizeofE _, _ + 1, _, h, _, _, _, _, _, _, _, _
  | .sizeofT _, _ + 1, _, h, _, _, _, _, _, _, _, _ | .alignofT _, _ + 1, _, h, _, _, _, _, _, _, _, _
  | .call .., _ + 1, _, h, _, _, _, _, _, _, _, _ | .postfix .., _ + 1, _, h, _, _, _, _, _, _, _, _
  | .prefix .., _ + 1, _, h, _, _, _, _, _, _, _, _ | .assign .., _ + 1, _, h, _, _, _, _, _, _, _, _
  | .cond .., _ + 1, _, h, _, _, _, _, _, _, _, _ | .comma .., _ + 1, _, h, _, _, _, _, _, _, _, _
  | .compound .., _ + 1, _, h, _, _, _, _, _, _, _, _ | .generic .., _ + 1, _, h, _, _, _, _, _, _, _, _
  | .cast .., _ + 1, _, h, _, _, _, _, _, _, _, _ | .const (.kw _), _ + 1, _, h, _, _, _, _, _, _, _, _
  | .const (.ident _), _ + 1, _, h, _, _, _, _, _, _, _, _ | .const (.float _), _ + 1, _, h, _, _, _, _, _, _, _, _
  | .const (.str ..), _ + 1, _, h, _, _, _, _, _, _, _, _ | .const (.punct _), _ + 1, _, h, _, _, _, _, _, _, _, _ => by
    simp [pureE] at h
termination_by _ n => n

/-! ### The compound assignment of a floating type -/

/-- An lvalue is no constant that is computed at translation. -/
theorem fcVal_lv (hs : PSane dm) {e : Ast.Expr} {t : CType} {q : Bool} (h : qty dm σ e = some (.lv t q)) :
    fcVal dm e = none := by
  cases hf : fcVal dm e with
  | none => rfl
  | some c =>
    have := (fcVal_run (σ := σ) hs e hf).1
    rw [h] at this; cases this

/-- The lvalue conversion of a value is the value (§6.3.2.1p2). -/
theorem qval_rvE {e : Ast.Expr} {t : CType} (h : qty dm σ e = some (.rv t)) (m : Mem) :
    qval dm σ m e = qrun dm σ m e := by
  unfold qval
  rw [h]
  cases qrun dm σ m e with
  | error x => rfl
  | ok r =>
    obtain ⟨v, m1, f⟩ := r
    simp [qconv, lconv, rdOf, lift, Except.mapError, bind, Except.bind, pure, Except.pure]

theorem fasgOk_some {l : Ast.Expr} {aop : DataModel.ArithOp} {t tr : CType} (h : fasgOk l aop t tr = true) :
    fltConv t tr = true ∧ pureE l = true ∧ ∃ f, FArith.of aop = some f := by
  simp only [fasgOk, Bool.and_eq_true, Option.isSome_iff_exists] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem qval_mem {e : Ast.Expr} {m m' : Mem} {v : SV} {fp : BFoot} (h : qval dm σ m e = .ok (v, m', fp)) :
    ∃ v' fp', qrun dm σ m e = .ok (v', m', fp') := by
  unfold qval at h
  obtain ⟨⟨v', m1, f1⟩, h1, h⟩ := qbind_ok'.1 h
  obtain ⟨w, -, h⟩ := qbind_ok'.1 h
  cases h
  exact ⟨v', f1, h1⟩

/-- **An expression whose form shows that it has no side effect**
(`pureE`) **leaves the memory as it is** (§5.1.2.3p2), unless it is an
operation on a floating type, which may leave dead objects of the
implementation (`FpStore`). -/
theorem qrun_pure : ∀ (e : Ast.Expr), pureE e = true → ∀ {c : Cl}, qty dm σ e = some c →
    (∀ k, c ≠ .rv (.float k)) → ∀ {m m' : Mem} {v : SV} {fp : BFoot}, qrun dm σ m e = .ok (v, m', fp) → m' = m
  | .ident x, _, _, _, _, m, m', v, fp, h => by
    simp only [qrun] at h
    split at h
    · cases h; rfl
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h
    · cases h; rfl
  | .const (.int ..), _, _, _, _, _, _, _, _, h | .const (.char ..), _, _, _, _, _, _, _, _, h => by
    simp only [qrun] at h; cases h; rfl
  | .paren e, hp, _, ht, hnf, _, _, _, _, h =>
    qrun_pure e hp (by simpa [qty] using ht) hnf (by simpa [qrun] using h)
  | .member e arrow f, hp, c, ht, hnf, m, m', v, fp, h => by
    simp only [pureE] at hp
    simp only [qty] at ht
    split at ht
    rotate_left
    · cases ht
    rename_i ce hpe
    have hne : ∀ k, ce ≠ .rv (.float k) := by
      rintro k rfl
      cases arrow <;> simp [Cl.base, Cl.vt, rvMem] at ht
    have key : ∀ {m1 v1 f1}, (if arrow then fun m => qrun dm σ m e >>= qconv dm σ (qty dm σ e)
        else fun m => qrun dm σ m e) m = .ok (v1, m1, f1) → m1 = m := by
      intro m1 v1 f1 h
      cases arrow
      · exact qrun_pure e hp hpe hne h
      · obtain ⟨v', f', h'⟩ := qval_mem (e := e) h
        exact qrun_pure e hp hpe hne h'
    simp only [qrun] at h
    split at h
    · obtain ⟨⟨r, m1, f1⟩, h1, h⟩ := qbind_ok'.1 h
      obtain ⟨x, -, h⟩ := qbind_ok'.1 h
      cases h
      exact key h1
    · obtain ⟨v1, h1, -⟩ := qmap_ok h
      exact key h1
  | .unary op e, hp, c, ht, hnf, m, m', v, fp, h => by
    simp only [pureE, Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨rfl, hp⟩ := hp
    simp only [qty, show ("*" : String) ≠ "&" by decide, ↓reduceIte] at ht
    split at ht
    rotate_left
    · cases ht
    rename_i ce hpe
    have hne : ∀ k, ce ≠ .rv (.float k) := by rintro k rfl; simp [Cl.vt] at ht
    simp only [qrun, show ("*" : String) ≠ "&" by decide, show ("*" : String) ≠ "-" by decide,
      show ("*" : String) ≠ "+" by decide, show ("*" : String) ≠ "!" by decide, false_and, ↓reduceIte] at h
    obtain ⟨v1, h1, -⟩ := qmap_ok h
    obtain ⟨v', f', h'⟩ := qval_mem (e := e) h1
    exact qrun_pure e hp hpe hne h'
  | .index a i, hp, c, ht, hnf, m, m', v, fp, h => by
    simp only [pureE, Bool.and_eq_true] at hp
    simp only [qty] at ht
    split at ht
    rotate_left
    · cases ht
    rename_i ca ci hpa hpi
    have hna : (∀ k, ca ≠ .rv (.float k)) ∧ ∀ k, ci ≠ .rv (.float k) :=
      ⟨fun k h => by rw [h] at ht; simp [Cl.vt] at ht, fun k h => by
        rw [h] at ht; simp only [Cl.vt] at ht; split at ht <;> first | cases ht | contradiction⟩
    have ka : ∀ {m m1 v1 f1}, qval dm σ m a = .ok (v1, m1, f1) → m1 = m := fun h => by
      obtain ⟨v', f', h'⟩ := qval_mem h; exact qrun_pure a hp.1 hpa hna.1 h'
    have ki : ∀ {m m1 v1 f1}, qval dm σ m i = .ok (v1, m1, f1) → m1 = m := fun h => by
      obtain ⟨v', f', h'⟩ := qval_mem h; exact qrun_pure i hp.2 hpi hna.2 h'
    simp only [qrun] at h
    split at h
    · obtain ⟨v1, m1, f1, v2, f2, h1, h2, -⟩ := qbin_ok h
      rw [ki h2, ka h1]
    · obtain ⟨v1, m1, f1, v2, f2, h1, h2, -⟩ := qbin_ok h
      rw [ka h2, ki h1]
    · cases h; rfl
  | .binary op a b, hp, c, ht, hnf, m, m', v, fp, h => by
    simp only [pureE, Bool.and_eq_true] at hp
    obtain ⟨⟨hop, hpa'⟩, hpb'⟩ := hp
    simp only [qty] at ht
    split at ht
    rotate_left
    · cases ht
    rename_i ca cb hpa hpb
    have hnl : ¬ (op = .land ∨ op = .lor) := by rintro (rfl | rfl) <;> cases hop
    simp only [hnl, false_and, ↓reduceIte] at ht
    have hfl : ∀ k, fbinCl op k = some c → False := by
      intro k h
      cases op <;> first | (cases hop; done) | (cases h; done) | (cases h; exact hnf k rfl)
    have hna : (∀ k, ca.vt ≠ .float k) ∧ ∀ k, cb.vt ≠ .float k := by
      constructor <;> intro k h <;> rw [h] at ht <;> split at ht <;>
        first | (exact hfl _ ht) | (cases ht; done) | contradiction
    have ka : ∀ {m m1 v1 f1}, (qrun dm σ m a >>= qconv dm σ (some ca)) = .ok (v1, m1, f1) → m1 = m := fun h => by
      obtain ⟨v', f', h'⟩ := qval_mem (by unfold qval; rw [hpa]; exact h)
      exact qrun_pure a hpa' hpa (fun k h => hna.1 k (by rw [h]; rfl)) h'
    have kb : ∀ {m m1 v1 f1}, (qrun dm σ m b >>= qconv dm σ (some cb)) = .ok (v1, m1, f1) → m1 = m := fun h => by
      obtain ⟨v', f', h'⟩ := qval_mem (by unfold qval; rw [hpb]; exact h)
      exact qrun_pure b hpb' hpb (fun k h => hna.2 k (by rw [h]; rfl)) h'
    have hfc : fltConv ca.vt cb.vt = false := by
      cases h1 : ca.vt <;> cases h2 : cb.vt <;> first
        | rfl | exact absurd h1 (hna.1 _) | exact absurd h2 (hna.2 _)
    have k1 : ∀ {g}, qbin (fun m => qrun dm σ m a >>= qconv dm σ (some ca)) (fun m => qrun dm σ m b >>= qconv dm σ (some cb)) g m = .ok (v, m', fp) → m' = m := by
      intro g h
      obtain ⟨v1, m1, f1, v2, f2, h1, h2, -⟩ := qbin_ok h
      rw [kb h2, ka h1]
    have k2 : ∀ {g}, qbin (fun m => qrun dm σ m b >>= qconv dm σ (some cb)) (fun m => qrun dm σ m a >>= qconv dm σ (some ca)) g m = .ok (v, m', fp) → m' = m := by
      intro g h
      obtain ⟨v1, m1, f1, v2, f2, h1, h2, -⟩ := qbin_ok h
      rw [ka h2, kb h1]
    simp only [qrun, hpa, hpb, Option.map_some, Option.getD_some, hfc, Bool.false_eq_true, ↓reduceIte] at h
    cases op <;> first
      | (cases hop; done)
      | (dsimp only at h
         split at h
         · exact k2 h
         · exact k1 h)
  | .string _, h, _, _, _, _, _, _, _, _ | .sizeofE _, h, _, _, _, _, _, _, _, _ | .sizeofT _, h, _, _, _, _, _, _, _, _
  | .alignofT _, h, _, _, _, _, _, _, _, _ | .call .., h, _, _, _, _, _, _, _, _ | .postfix .., h, _, _, _, _, _, _, _, _
  | .prefix .., h, _, _, _, _, _, _, _, _ | .assign .., h, _, _, _, _, _, _, _, _ | .cond .., h, _, _, _, _, _, _, _, _
  | .comma .., h, _, _, _, _, _, _, _, _ | .compound .., h, _, _, _, _, _, _, _, _ | .generic .., h, _, _, _, _, _, _, _, _
  | .cast .., h, _, _, _, _, _, _, _, _ | .const (.kw _), h, _, _, _, _, _, _, _, _
  | .const (.ident _), h, _, _, _, _, _, _, _, _ | .const (.float _), h, _, _, _, _, _, _, _, _
  | .const (.str ..), h, _, _, _, _, _, _, _, _ | .const (.punct _), h, _, _, _, _, _, _, _, _ => by
    simp [pureE] at h

/-- The memory after the conversion of an operand reads as the one before,
at an object that was there: only dead objects are new (`fpRun_mem`). -/
theorem fpConv_read {st : FpStore} {t vt : CType} {r : Mem → Except Err (SV × Mem × BFoot)} {m m' : Mem}
    {w : SV} {fp : BFoot} (hr : ∀ v m1 f, r m = .ok (v, m1, f) → m1 = m)
    (h : fpConv dm st t vt r m = .ok (w, m', fp))
    {p : Pointer} {k : IntKind} (hp : ∀ id, p.prov = .alloc id → id < m.allocs.length) :
    readInt dm m' k p = readInt dm m k p := by
  obtain ⟨v1, m1, h1, h2⟩ := fpConv_ok h
  obtain rfl := hr _ _ _ h1
  rcases h2 with ⟨-, -, rfl⟩ | ⟨o, x, -, h2, -⟩
  · rfl
  · unfold readInt; rw [(fpRun_check h2 hp _ _).2]

theorem fpConv_sub {st : FpStore} {t vt : CType} {r r' : Mem → Except Err (SV × Mem × BFoot)} {m : Mem}
    {x : SV × Mem × BFoot} (hr : ∀ y, r m = .ok y → r' m = .ok y) (h : fpConv dm st t vt r m = .ok x) :
    fpConv dm st t vt r' m = .ok x := by
  obtain ⟨y, h1, h⟩ := qbind_ok.1 h
  exact qbind_ok.2 ⟨y, hr _ h1, h⟩

/-- A store is into an object of the memory. -/
theorem writeInt_alloc {m m' : Mem} {k : IntKind} {p : Pointer} {z : Int} (h : writeInt dm m k p z = .ok m') :
    ∀ id, p.prov = .alloc id → id < m'.allocs.length := by
  intro id hid
  unfold writeInt at h
  obtain ⟨id', off, a, hc, ha, -, rfl⟩ := storeBytes_ok h
  obtain ⟨-, -, hp, -⟩ := Mem.check_some hc
  rw [hid] at hp
  cases hp
  simpa using (List.getElem?_eq_some_iff.1 ha).1

/-- What an evaluation of an operation on two operands takes from them. -/
theorem fpBin_congr {st s1 s2 : FpStore} {k : FloatKind} {op : Nat → Nat → FOp} {t1 t2 : CType}
    {r1 r2 r1' r2' : Mem → Except Err (SV × Mem × BFoot)} {m : Mem} {x : SV × Mem × BFoot}
    (h1 : r1' m = r1 m) (h2 : ∀ v m1 f, fpConv dm s1 (.float k) t1 r1 m = .ok (v, m1, f) → r2' m1 = r2 m1)
    (h : fpBin dm st s1 s2 k op t1 t2 r1 r2 m = .ok x) : fpBin dm st s1 s2 k op t1 t2 r1' r2' m = .ok x := by
  have e1 : fpConv dm s1 (.float k) t1 r1' m = fpConv dm s1 (.float k) t1 r1 m := by
    unfold fpConv; rw [h1]
  unfold fpBin at h ⊢
  rw [e1]
  cases hc : fpConv dm s1 (.float k) t1 r1 m with
  | error e => rw [hc] at h; cases h
  | ok y =>
    obtain ⟨v1, m1, f1⟩ := y
    rw [hc] at h
    have e2 : fpConv dm s2 (.float k) t2 r2' m1 = fpConv dm s2 (.float k) t2 r2 m1 := by
      unfold fpConv; rw [h2 _ _ _ hc]
    simp only [bind, Except.bind] at h ⊢
    rw [e2]; exact h

/-- **The elaborator on `E1 op= E2` where one operand has a floating type**
(§6.5.16.2p3), and `E1` has no side effect: the core expression keeps the
value of `E2` in the elaborator's own object and then evaluates `E1` twice.
Both times `E1` designates the object that `fpAsg` determines once, as it
leaves the memory as it is (`qrun_pure`). -/
theorem fpAssignOp_ok (hs : PSane dm) (hc : ctx.dm = dm) {l r : Ast.Expr} {aop : DataModel.ArithOp} {t : CType}
    {cr : Cl} {ps : Pointer} {l0 r1 v : EV} {s s1 s2 s' : Elab.St} (ha : PAgrees dm σ s ctx env) (ha2 : PAgrees dm σ s2 ctx env)
    (hpl : qty dm σ l = some (.lv t false)) (hl : QRes dm σ ctx env l s l0 s1 (.lv t false))
    (hfree : effectFree l0.e = true) (hpr : qty dm σ r = some cr) (t2 : r1.t = cr.vt)
    (ev2 : QR dm ctx env r1.e cr.vt fun m => qval dm σ m r) (hps : scratchPtr σ = some ps)
    (hok : fasgOk l aop t cr.vt = true)
    (he : fpAssignOp aop false l0 { r1 with src := some r } s2 = .ok (v, s')) :
    PKeeps s2 s' ∧ v = { e := v.e, t := t } ∧
      QR dm ctx env v.e t (fpAsg dm σ ps l r (binOf aop) t cr.vt (fun m => qrun dm σ m l)
        (fun m => qval dm σ m r)) := by
  obtain ⟨hfc, hpu, f, hf⟩ := fasgOk_some hok
  have hot : objTy σ.tags t = true := qty_wf l hpl
  obtain ⟨k1, f1, b1, l1, t1, q1, vol1, ev1⟩ := hl
  -- the value of the object
  have hcur : ∀ (x : EV) s, x.e = l0.e → x.t = t → x.lv = true → x.fn = false → x.bits = none →
      x.volatile = false → rval x s = .ok ({ e := .load t l0.e, t := t }, s) := by
    intro x s h1 h2 h3 h4 h5 h6
    unfold rval
    simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte, Bool.not_true, bind, StateT.bind, pure,
      StateT.pure, Except.pure, Except.bind]
    cases t with
    | int k => rfl
    | float k => cases k <;> first | rfl | (simp [objTy, fragFlt] at hot; done)
    | _ => cases hfc
  have qv := (QResB.rval hs hc ha hpl (.inl ⟨k1, f1, b1, l1, t1, q1, vol1, ev1⟩)
    (hcur l0 s1 rfl t1 l1 f1 b1 vol1)).2.2.2.2
  have hfl := fcVal_lv hs hpl
  have hvt : (Cl.lv t false).vt = t := by cases t <;> first | rfl | cases hfc
  rw [hvt] at qv
  have hfb : fcVal dm (.binary (binOf aop) l r) = none := by
    simp only [fcVal, hfl]
    split <;> simp_all
  obtain ⟨a1, a2, a3⟩ := arithTy_obj hfc hot (qty_wf r hpr).vt
  -- the elaborator
  unfold fpAssignOp at he
  simp only [b1, vol1, hfree, t1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, afterPre] at he
  obtain ⟨u0, s3, h3, he⟩ := st_bind_ok.1 he
  cases h3
  dsimp only at he
  obtain ⟨cur, s3, h3, he⟩ := st_bind_ok.1 he
  rw [hcur { e := l0.e, t := t, lv := true } s2 rfl rfl rfl rfl rfl rfl] at h3
  cases h3
  obtain ⟨body, s4, h4, he⟩ := st_bind_ok.1 he
  cases he
  obtain ⟨dm', s5, h5, h4⟩ := st_bind_ok.1 h4
  cases h5
  simp only [Option.bind_some, ha2.dm] at h4
  obtain ⟨T, s5, h5, h4⟩ := st_bind_ok.1 h4
  rw [show r1.t = cr.vt from t2, commonType_flt a1 a2 a3] at h5
  cases h5
  have hkf := fcomTy_frag a1 a2 a3
  have hK : fltConv t (.float (fcomTy t cr.vt)) = true := by cases t <;> first | rfl | cases hfc
  have hKK : fcomTy t (.float (fcomTy t cr.vt)) = fcomTy t cr.vt := by
    cases t with
    | int k =>
      cases h : cr.vt with
      | float _ => rfl
      | _ => rw [h] at hfc; cases hfc
    | float k =>
      cases h : cr.vt with
      | int _ => cases k <;> rfl
      | float k2 => cases k <;> cases k2 <;> rfl
      | _ => rw [h] at hfc; cases hfc
    | _ => cases hfc
  have hop : fbinOp (binOf aop) (fcomTy t cr.vt) = .arith f (fcomTy t cr.vt) := by
    simp [fbinOp, cmpOf_binOf, arithOf_binOf, hf]
  have hst := fpAt_le (dm := dm) ha2.fst (.binary (binOf aop) l r)
  have hstl := fpAt_le (dm := dm) ha2.fst l
  rw [hfb] at hst
  rw [hfl] at hstl
  unfold fpAsg
  generalize hKe : fcomTy t cr.vt = K at *
  obtain ⟨ik, hik⟩ : ∃ ik, Elab.Fp.repr K = some ik := by
    cases K <;> first | exact ⟨_, rfl⟩ | cases hkf
  dsimp only at h4
  rw [hik] at h4
  dsimp only at h4
  obtain ⟨y0, s5, h5, h4⟩ := st_bind_ok.1 h4
  -- the right operand, converted (§6.3.1.8p1)
  obtain ⟨k5, qy⟩ := QR.arithConv hs hc ha2.dm (show ({ r1 with src := some r } : EV).t = cr.vt from t2) a2
    (.inr ⟨_, rfl, hkf⟩) (.inl ⟨_, rfl⟩) ev2 (cstOf hs hpr) h5
  have ha5 := ha2.keep k5
  obtain ⟨core, qt, st, hfind, -, -, -, hcore⟩ := ha5.obj _ _ _ _ (scratchPtr_ids hps)
  obtain ⟨tmp, s6, h6, h9⟩ := st_bind_ok.1 h4
  clear h4
  have h6' : tmp = core ∧ s6 = s5 := by
    unfold scratchVar at h6
    simp only [lookupId, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      Except.pure, Except.bind, scratchName] at h6
    rw [show s5.ids.findSome? (·.lookup ".scratch") = some (.var core qt st) from hfind] at h6
    cases h6; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := h6'
  obtain ⟨b, s7, h7, h9⟩ := st_bind_ok.1 h9
  obtain ⟨x, s8, h8, h9⟩ := st_bind_ok.1 h9
  cases h9
  -- for the value `y` kept: the operation and its value converted to the type of `E1` (§6.5.16.1p2)
  have hbK : ∀ {b : Nat}, b < 2 ^ (8 * fltSize K) → b < 2 ^ 64 := by
    intro b hb
    cases K <;> first | (cases hkf; done) | (simp only [fltSize] at hb; omega)
  have hopK : ∀ (fr : BFoot) (y : Nat), y < 2 ^ (8 * fltSize K) →
      PKeeps s6 s' ∧ QR dm ctx env x t (ptrConvRun dm (σ.fpAt dm (.binary (binOf aop) l r)) t
        (some (.rv (.float K))) (fpBin dm (σ.fpAt dm (.binary (binOf aop) l r)).fst (σ.fpAt dm l).fst (σ.fpAt dm l).fst K
          (fbinOp (binOf aop) K) t (.float K) (fun m => qval dm σ m l) (fun m => do
            let z ← lift (readInt dm m .ullong ps)
            if z = (y : Int) then pure (.flt K y, m, fr) else throw .unseq))) := by
    intro fr y hy
    obtain ⟨k6, eb, qb⟩ := QR.fpArith (env := env) hs hc ha5.dm (a := { e := .load t l0.e, t := t })
      (b := { e := (stashedEV tmp ik).e, t := .float K }) (ta := t) (tb := .float K) (ca := none) (cb := none)
      rfl rfl a1 (.inr ⟨_, rfl, hkf⟩) (.inr ⟨_, rfl⟩) hf qv (QR.stashedF hs hc hcore hik fr hy)
      (fun _ h => by cases h) (fun _ h => by cases h) h7
    rw [hKK] at eb qb
    have h8' : arithConvC t b none s7 = .ok (x, s') := by
      rw [eb] at h8 ⊢
      cases t <;> first | exact h8 | cases hfc
    obtain ⟨k7, q7⟩ := QR.arithConv hs hc (ha5.keep k6).dm (by rw [eb]) (.inr ⟨_, rfl, hkf⟩) a1
      (.inr ⟨_, rfl⟩) (qb.mono (r' := fpBin dm (σ.fpAt dm (.binary (binOf aop) l r)).fst (σ.fpAt dm l).fst (σ.fpAt dm l).fst K
          (fbinOp (binOf aop) K) t (.float K) _ _) fun m _ w m' fp hw => ⟨fp, by
        rw [hop] at hw
        exact fpBin_le hst hstl hstl hw⟩) (fun _ h => by cases h) h8'
    exact ⟨k6.trans k7, q7.mono fun m _ w m' fp hw => ⟨fp, by
      rw [ptrConvRun_flt _ rfl hK] at hw; exact fpConv_le hst hw⟩⟩
  refine ⟨k5.trans (hopK {} 0 (Nat.two_pow_pos _)).1, rfl, ?_⟩
  intro m hm w m' fp h
  obtain ⟨⟨y, m1, fr⟩, h0, h⟩ := qbind_ok'.1 h
  obtain ⟨m2, hw2, h⟩ := qbind_ok'.1 h
  obtain ⟨⟨p, m3, fl⟩, h1, h'⟩ := qbind_ok'.1 h
  clear h
  replace hw2 := lift_eq_ok.1 hw2
  dsimp only at hw2 h1 h'
  -- `E1` leaves the memory as it is
  obtain rfl := qrun_pure l hpu hpl (by simp) h1
  obtain ⟨hfy, hm1, N0, hN0⟩ := qy m hm y m1 fr (fpConv_le (fpAt_le ha2.fst r) h0)
  obtain ⟨b', rfl, hb'⟩ := hfy.flt
  have hz := readInt_kept hs hm1.2.2.1 (hbK hb') hw2
  have hm2 := hm1.storeW hw2
  -- so what the core evaluates twice is what `fpAsg` evaluates once
  obtain ⟨p', m4, f1', v, m5, f2', e1, e2, e3, e4, -⟩ := qstore_ok h'
  cases e1
  have hqv : qval dm σ m3 l = qconv dm σ (some (.lv t false)) (p, m3, fl) := by
    unfold qval; rw [h1, hpl]; rfl
  have e2' : ptrConvRun dm (σ.fpAt dm (.binary (binOf aop) l r)) t
        (some (.rv (.float K))) (fpBin dm (σ.fpAt dm (.binary (binOf aop) l r)).fst (σ.fpAt dm l).fst
          (σ.fpAt dm l).fst K (fbinOp (binOf aop) K) t (.float K) (fun m => qval dm σ m l) (fun m => do
            let z ← lift (readInt dm m .ullong ps)
            if z = (b' : Int) then pure (.flt K b', m, fr) else throw .unseq)) m3 = .ok (v, m5, f2') := by
    rw [ptrConvRun_flt _ rfl hK] at e2 ⊢
    refine fpConv_sub (fun x hx => fpBin_congr hqv (fun v1 m6 f6 hc1 => ?_) hx) e2
    have hr := fpConv_read (p := ps) (k := .ullong) (fun v2 m7 f7 h7 => by
      obtain ⟨_, -, h7⟩ := qbind_ok'.1 (show qconv dm σ _ _ = _ from h7)
      cases h7; rfl) hc1 (writeInt_alloc hw2)
    simp only [hr, hz, lift, Except.mapError, bind, Except.bind, ↓reduceIte]
  have hq := (hopK fr b' hb').2
  have hQA : ∃ fp', (∃ N, ∀ f, N ≤ f → evalRv ctx env f (.assign t l0.e x) m3 = .ok (toVal t w, m')) ∧
      Fits dm t w ∧ Small dm ctx m' ∧ fp' = fp := by
    cases t with
    | int k =>
      obtain ⟨g1, g2, g3⟩ := (QR.assign_int (σ := σ) hs.sane hc ev1 (hq.argConv hs)) m3 hm2 w m' _
        (by simpa [qstore_qmap, argConv, SV.toInt_int] using (qstore_of h1 e2' e3 e4).choose_spec)
      exact ⟨fp, g3, g1, g2, rfl⟩
    | float k =>
      obtain ⟨g1, g2, g3⟩ := (QR.assign_flt (σ := σ) hs hc hot ev1 hq) m3 hm2 w m' _
        (qstore_of h1 e2' e3 e4).choose_spec
      exact ⟨fp, g3, g1, g2, rfl⟩
    | _ => cases hfc
  obtain ⟨-, ⟨N', hN'⟩, hfit, hm', -⟩ := hQA
  have hNy : ∀ f, N0 ≤ f → evalRv ctx env f y0 m = .ok (.int ik (b' : Int), m1) := fun f hf => by
    rw [hN0 f hf]; cases K <;> cases hik <;> rfl
  have hwy : writeInt dm m1 .ullong ps (dm.convert .ullong (b' : Int)) = .ok m3 := by
    rw [dm.convert_of_inRange _ _ (hs.sane.width _) (readInt_inRange hs.sane hz)]; exact hw2
  obtain ⟨N, hN⟩ := evalRv_stash hs.sane hc hcore hm hNy hwy hz hN'
  exact ⟨hfit, hm', N, fun f hf => hN f hf⟩

/-- The elaborator on a compound assignment, or `++` or `--`, where one
operand has a floating type: `Elab.fpAssignOp`, with the constant 1 for
`++` and `--` (§6.5.3.1p2). -/
theorem assignOpEV_flt {aop : DataModel.ArithOp} {post : Bool} {l r v : EV} {s s' : Elab.St} {tr : CType}
    (hf : fltConv l.t tr = true) (hr : r.t = tr) (he : assignOpEV aop post l r s = .ok (v, s')) :
    fpAssignOp aop post l { r with src := r.src.or (some oneE) } s = .ok (v, s') := by
  have hc : (isFloat l.t || (isInt l.t && isFloat r.t)) = true := by
    rw [hr]
    cases h : l.t <;> cases h' : tr <;> rw [h, h'] at hf <;> first | (cases hf; done) | rfl
  unfold assignOpEV at he
  simp only [bind, StateT.bind, Except.bind] at he
  cases hR : requireModifiable l s with
  | error e => rw [hR] at he; cases he
  | ok us =>
    obtain ⟨u, s2⟩ := us
    have := requireModifiable_st hR
    subst this
    rw [hR] at he
    simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, hc, ↓reduceIte] at he
    cases hx : fpAssignOp aop post l { r with src := r.src.or (some oneE) } s2 with
    | error e => rw [show (some (Ast.Expr.const (.int 1 .int))) = some oneE from rfl, hx] at he; cases he
    | ok x => rw [show (some (Ast.Expr.const (.int 1 .int))) = some oneE from rfl, hx] at he; exact he

/-- What the elaborator gives for a compound assignment where one operand
has a floating type (§6.5.16.2p2, p3), if it is right for the operands. -/
theorem elab_fltAsg (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} (ih : ElabBelow dm σ ctx env (n + 1))
    {op : String} {l r : Ast.Expr} {aop : DataModel.ArithOp} {t : CType} {cr : Cl} {v : EV} {s s' : Elab.St}
    (ha : PAgrees dm σ s ctx env) (hop : ¬ op = "=") (haop : compoundOf op = some aop)
    (hpl : qty dm σ l = some (.lv t false)) (hpr : qty dm σ r = some cr)
    (hsc : (scratchPtr σ).isSome = true) (hfa : fasgOk l aop t cr.vt = true)
    (he : elabExpr (n + 1) (.assign op l r) s = .ok (v, s')) :
    QRes dm σ ctx env (.assign op l r) s v s' (.rv t) := by
  have htc : compTy t = false := by
    have := (fasgOk_some hfa).1
    cases t <;> first | rfl | cases this
  rw [elabExpr] at he
  split at he <;> try contradiction
  all_goals (rename_i hx; cases hx)
  all_goals try exact absurd rfl hop
  el_simp at he
  obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
  obtain ⟨⟨r0, s3⟩, h3, he⟩ := bind_ok.1 he
  obtain ⟨⟨r1, s4⟩, h4, he⟩ := bind_ok.1 he
  simp only [assignArith_eq, haop] at he
  have hl := (ih l n (by omega) ha hpl h1).lv
  have hl' := hl
  obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1⟩ := hl'
  have ha1 := ha.keep k1
  obtain ⟨k2, -, -, t2, ev2⟩ := (ih r n (by omega) ha1 hpr h3).rval hs hc ha1 hpr h4
  have hfree := (elab_free hs hc ih l n (by omega) (fasgOk_some hfa).2.1 ha hpl (by simp) h1).1
  obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.1 hsc
  have he := assignOpEV_flt (r := { r1 with src := some r }) (tr := cr.vt) (by rw [t1]; exact (fasgOk_some hfa).1) t2 he
  simp only [Option.some_or] at he
  obtain ⟨k3, e3, q3⟩ := fpAssignOp_ok hs hc ha (ha1.keep k2) hpl hl hfree hpr t2 ev2 hps hfa he
  obtain ⟨E, rfl⟩ : ∃ E, v = { e := E, t := t } := ⟨_, e3⟩
  have hnv : NVOk (.assign op l r) { e := E, t := t } = true := NVOk.ofT (t := t) rfl rfl htc
  have hk := (k1.trans k2).trans k3
  refine ⟨hk, rfl, rfl, hnv, rfl, ?_⟩
  refine q3.mono fun m _ x m' fp hx => ⟨fp, ?_⟩
  simpa [qrun, qval, hop, haop, hpl, hpr, (fasgOk_some hfa).1, hps] using hx

/-- What it gives for `++E` and `--E` of a floating type (§6.5.3.1p2). -/
theorem elab_fltPre (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} (ih : ElabBelow dm σ ctx env (n + 1))
    {dec : Bool} {l : Ast.Expr} {k : FloatKind} {v : EV} {s s' : Elab.St}
    (ha : PAgrees dm σ s ctx env) (hpl : qty dm σ l = some (.lv (.float k) false))
    (hsc : (scratchPtr σ).isSome = true) (hpu : pureE l = true)
    (he : elabExpr (n + 1) (.prefix dec l) s = .ok (v, s')) :
    QRes dm σ ctx env (.prefix dec l) s v s' (.rv (.float k)) := by
  rw [elabExpr] at he
  el_simp at he
  obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
  have hl := (ih l n (by omega) ha hpl h1).lv
  have hl' := hl
  obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1⟩ := hl'
  have ha1 := ha.keep k1
  have hfree := (elab_free hs hc ih l n (by omega) hpu ha hpl (by simp) h1).1
  obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.1 hsc
  have h1i : dm.inRange .int 1 := by simpa [bit] using inRange_bit hs.sane true
  have hq1 : qty dm σ oneE = some (.rv (.int .int)) := by simp [oneE, qty, h1i]
  have hv1 : (fun m => qval dm σ m oneE) = fun m => .ok (.int 1, m, {}) := by
    funext m
    rw [qval_rvE hq1]
    simp [oneE, qrun, pure, Except.pure]
  have hfa : fasgOk l (if dec then .sub else .add) (.float k) (Cl.rv (.int .int)).vt = true := by
    cases dec <;> simp [fasgOk, hpu, fltConv, Cl.vt, FArith.of]
  have he := assignOpEV_flt (r := { e := .intConst .int 1, t := tInt }) (tr := .int .int) (by rw [t1]; rfl) rfl he
  simp only [Option.none_or] at he
  obtain ⟨k3, e3, q3⟩ := fpAssignOp_ok (r1 := { e := .intConst .int 1, t := tInt }) hs hc ha ha1 hpl hl hfree
    hq1 rfl (by rw [hv1]; exact QR.const hc h1i) hps hfa he
  obtain ⟨E, rfl⟩ : ∃ E, v = { e := E, t := .float k } := ⟨_, e3⟩
  have hnv : NVOk (.prefix dec l) { e := E, t := .float k } = true := NVOk.ofT (t := .float k) rfl rfl rfl
  have hk := k1.trans k3
  refine ⟨hk, rfl, rfl, hnv, rfl, ?_⟩
  refine q3.mono fun m _ x m' fp hx => ⟨fp, ?_⟩
  rw [hv1]
  simpa [qrun, qval, hpl, fltTyp, Cl.vt, pure, Except.pure, hps] using hx

end safecc.Front.Sem
