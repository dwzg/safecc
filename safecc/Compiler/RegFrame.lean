-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.RegStep

/-!
# Pass 3: the steps that leave a frame

An outcome (`Flat.State.out`) meets the innermost continuation frame. The
target's frame is the translation of the source's (`RegSim.MatchK`), so the
target takes the same step.
-/

namespace safecc.Compiler.RegFrame

open safecc.C (Ident Label CType Value Pointer Env Ctx Act Mem AllocId Outcome)
open safecc.C.Interp
open Flat (Instr Code Stmt Temp Temps Frame Cont State)
open Registerise
open RegMem RegAct RegProof RegSim RegStep
open Kit (bind_ok bind_ok_of pure_ok)

variable {R : AllocId → Bool} {ctx : Ctx Stmt}

/-! ## Parts of statements -/

theorem not_hides_nil (t : Temp) : ¬ Hides [] t := fun ⟨_, h, _⟩ => nomatch h

theorem not_mem_nil_fst (t : Temp) : t ∉ ([] : List Pend).map Prod.fst := nofun

/-- Code inside a statement may run with no pattern under way. -/
theorem _root_.safecc.Compiler.RegSim.SOK.code {fd : Flat.FunDef} {σ : Subst} {s : Stmt} {c : Code} (h : SOK fd σ s)
    (hb : c.bound ≤ s.bound) (hok : ∀ x t, okStmt x t s = true → okCode x t c = true) :
    COK fd σ [] c :=
  ⟨Nat.le_trans hb h.1, fun t _ => not_hides_nil t, fun x r t hx => hok x t (h.2 x r t hx)⟩

/-- A statement inside a statement. -/
theorem _root_.safecc.Compiler.RegSim.SOK.sub {fd : Flat.FunDef} {σ : Subst} {s s' : Stmt} (h : SOK fd σ s)
    (hb : s'.bound ≤ s.bound) (hok : ∀ x t, okStmt x t s = true → okStmt x t s' = true) :
    SOK fd σ s' :=
  ⟨Nat.le_trans hb h.1, fun x r t hx => hok x t (h.2 x r t hx)⟩

theorem _root_.safecc.Compiler.RegSim.SOK.temp {fd : Flat.FunDef} {σ : Subst} {s : Stmt} {t : Temp} (h : SOK fd σ s)
    (ht : t + 1 ≤ s.bound) : t < fd.body.bound :=
  Nat.lt_of_lt_of_le (Nat.lt_of_succ_le ht) h.1

theorem _root_.safecc.Compiler.RegSim.SOK.while_body {fd : Flat.FunDef} {σ : Subst} {c : Code} {t : Temp} {b : Stmt}
    (h : SOK fd σ (.while c t b)) : SOK fd σ b :=
  h.sub (Nat.le_max_right _ _) fun x t' h => by
    simp only [okStmt, Bool.and_eq_true] at h; exact h.2

theorem _root_.safecc.Compiler.RegSim.SOK.while_temp {fd : Flat.FunDef} {σ : Subst} {c : Code} {t : Temp} {b : Stmt}
    (h : SOK fd σ (.while c t b)) : t < fd.body.bound :=
  h.temp (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))

theorem _root_.safecc.Compiler.RegSim.SOK.doWhile_code {fd : Flat.FunDef} {σ : Subst} {c : Code} {t : Temp} {b : Stmt}
    (h : SOK fd σ (.doWhile b c t)) : COK fd σ [] c :=
  h.code (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) fun x t' h => by
    simp only [okStmt, Bool.and_eq_true] at h; exact h.1

theorem _root_.safecc.Compiler.RegSim.SOK.doWhile_temp {fd : Flat.FunDef} {σ : Subst} {c : Code} {t : Temp} {b : Stmt}
    (h : SOK fd σ (.doWhile b c t)) : t < fd.body.bound :=
  h.temp (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))

theorem _root_.safecc.Compiler.RegSim.SOK.for_body {fd : Flat.FunDef} {σ : Subst} {cond : Option (Code × Temp)}
    {st : Option Code} {b : Stmt} (h : SOK fd σ (.for cond st b)) : SOK fd σ b :=
  h.sub (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) fun x t' h => by
    simp only [okStmt, Bool.and_eq_true] at h; exact h.2

theorem _root_.safecc.Compiler.RegSim.SOK.for_step {fd : Flat.FunDef} {σ : Subst} {cond : Option (Code × Temp)}
    {c : Code} {b : Stmt} (h : SOK fd σ (.for cond (some c) b)) : COK fd σ [] c :=
  h.code (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) fun x t' h => by
    simp only [okStmt, Bool.and_eq_true, Option.map_some, Option.getD_some] at h; exact h.1.2

theorem _root_.safecc.Compiler.RegSim.SOK.for_temp {fd : Flat.FunDef} {σ : Subst} {c : Code} {t : Temp}
    {st : Option Code} {b : Stmt} (h : SOK fd σ (.for (some (c, t)) st b)) : t < fd.body.bound :=
  h.temp (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))

theorem _root_.safecc.Compiler.RegAct.OutG.mono {m m1 : Mem} {o : Outcome} (h : OutG R m o)
    (hl : m.allocs.length ≤ m1.allocs.length) : OutG R m1 o := by
  cases o with
  | ret v =>
    cases v with
    | some v => exact VG.mono (m := m) h hl
    | none => trivial
  | _ => trivial

theorem step_catch (c : Ctx Stmt) (env : Env) (s : Stmt) (l : Ident) (tmp : Temps) (k : Cont)
    (M : Mem) : Flat.step c (.out (.goto l) tmp (.catchF env s :: k)) M =
      .ok (if s.catches l then .stmt env s (some (.named l)) tmp k else .out (.goto l) tmp k, M) :=
  rfl

theorem switchTarget_tr (dm : safecc.C.DataModel) (σ : Subst) (n : Nat) (body : Stmt) :
    Flat.switchTarget dm (trStmt σ n body) = Flat.switchTarget dm body := by
  funext v
  unfold Flat.switchTarget
  simp only [hasLabel_trStmt, caseLabels_trStmt]

theorem switchTarget_ok {dm : safecc.C.DataModel} {body : Stmt} {v : Value} {l : Option Label}
    {m m1 : Mem} (h : Flat.switchTarget dm body v m = .ok (l, m1)) :
    m1 = m ∧ ∀ M, Flat.switchTarget dm body v M = .ok (l, M) := by
  unfold Flat.switchTarget at h ⊢
  obtain ⟨x, m2, hx, h1⟩ := bind_ok h
  obtain ⟨⟨k, rfl⟩, rfl⟩ := asInt_ok hx
  obtain ⟨u, m3, hc, h0⟩ := bind_ok h1
  obtain ⟨rfl, hcall⟩ := caseCheck_ok hc
  refine ⟨?_, fun M => bind_ok_of rfl (bind_ok_of (hcall M) ?_)⟩
  · by_cases h1 : body.hasLabel (.caseOf x) = true
    · simp only [h1, ↓reduceIte] at h0; exact (pure_ok h0).2.symm
    · by_cases h2 : body.hasLabel .defaultCase = true
      · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at h0; exact (pure_ok h0).2.symm
      · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at h0; exact (pure_ok h0).2.symm
  · by_cases h1 : body.hasLabel (.caseOf x) = true
    · simp only [h1, ↓reduceIte] at h0 ⊢; obtain ⟨rfl, rfl⟩ := pure_ok h0; rfl
    · by_cases h2 : body.hasLabel .defaultCase = true
      · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at h0 ⊢
        obtain ⟨rfl, rfl⟩ := pure_ok h0; rfl
      · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at h0 ⊢
        obtain ⟨rfl, rfl⟩ := pure_ok h0; rfl

/-! ## Leaving a frame -/

/-- A test frame: the target reads the same truth value. -/
theorem truth_step {m m1 : Mem} {v : Value} {b : Bool} (ho : Ok R m)
    (h : truth v m = .ok (b, m1)) :
    truth v (erase R m) = .ok (b, erase R m1) ∧ Ok R m1 ∧ Keep R m m1 ∧
      m.allocs.length ≤ m1.allocs.length := by
  have hT := (commQ_truth (R := R) (P := fun _ => True) (v := v)) m ho trivial
  obtain ⟨ho1, hk1, hl1, -⟩ := hT.2 b m1 h
  exact ⟨hT.1.trans (by rw [h]; rfl), ho1, hk1, hl1⟩

theorem sim_out {m : Mem} {fd : Flat.FunDef} {L : Nat} {σ : Subst} {env : Env} {n : Nat}
    {H : List Pend} {o : Outcome} {tmp tmp' : Temps} {k k' : Cont} {s' : State} {m' : Mem}
    (ho : Ok R m) (hc : CtxG R ctx m) (hcur : Cur R ctx m fd L σ env n H H tmp tmp' k k')
    (hH : H = [] ∨ o = .normal) (hog : OutG R m o)
    (hs : Flat.step ctx (.out o tmp k) m = .ok (s', m')) :
    Next ctx (.out o tmp k) (.out o tmp' k', erase R m) s' m' := by
  obtain ⟨hk, hl, hL⟩ := hcur
  cases hk with
  | @retF _ _ _ ids k0 k0' hst =>
    obtain ⟨v, m1, hv, hs1⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs1
    have hQ := (commQ_leaveFun (R := R) (ctx := ctx) fd ids o) m ho hog
    obtain ⟨ho1, hk1, hl1, hvg⟩ := hQ.2 v m1 hv
    refine .step (.one (b' := (.ret v k0', erase R m1)) ?_ rfl)
      ⟨R, ho1, rfl, stable_CtxG ctx m m1 hc ho1 hl1,
        .ret (MatchStack.transfer (Trans.of_len hl1) (Kept.of_keep hk1 _) hst)
          (Nat.le_trans hL hl1) hvg⟩
    show (leaveFun ctx fd ids o >>= fun v => pure (State.ret v k0')) (erase R m) = _
    exact bind_ok_of (hQ.1.trans (by rw [hv]; rfl)) rfl
  | @blockF _ _ σ0 env0 n0 _ _ _ ids k0 k0' σn en hk0 e1 e2 e3 e4 e5 =>
    subst e1 e2
    obtain ⟨u, m1, hu, hs1⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs1
    have hQ := (commQ_killAll (R := R) (P := fun _ => True) ids) m ho trivial
    obtain ⟨ho1, hk1, hl1, -⟩ := hQ.2 u m1 hu
    have hl0 : LevelOK R ctx m fd (L ≤ ·) σ0 env0 n0 [] tmp tmp' :=
      { temps := hl.temps
        good := hl.good
        pend := nofun
        align := Align.drop σn en e3 hl.align
        below := e4
        base := e5 }
    refine .step (.one (b' := (.out o tmp' k0', erase R m1)) ?_ rfl)
      ⟨R, ho1, rfl, stable_CtxG ctx m m1 hc ho1 hl1,
        .out ⟨hk0.transfer (Trans.of_len hl1) (Kept.of_keep hk1 _),
          hl0.transfer (Trans.of_len hl1) (Kept.of_keep hk1 _), Nat.le_trans hL hl1⟩
          (.inl rfl) (RegAct.OutG.mono hog hl1)⟩
    exact bind_ok_of (hQ.1.trans (by rw [hu]; rfl)) rfl
  | @catchF _ _ _ _ _ s k0 k0' hsok hk0 =>
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    cases o with
    | goto l =>
      by_cases hcat : s.catches l = true
      · simp only [hcat, ↓reduceIte]
        exact .step (.one (b' := (.stmt env (trStmt σ n s) (some (.named l)) tmp' k0', erase R m))
          (by rw [step_catch, catches_trStmt]; simp only [hcat, ↓reduceIte]) rfl)
          ⟨R, ho, rfl, hc, .stmt hsok ⟨hk0, hl, hL⟩⟩
      · have hcat' : s.catches l = false := by simpa using hcat
        simp only [hcat', Bool.false_eq_true, ↓reduceIte]
        exact .step (.one (b' := (.out (.goto l) tmp' k0', erase R m))
          (by rw [step_catch, catches_trStmt]; simp only [hcat', Bool.false_eq_true, ↓reduceIte])
          rfl)
          ⟨R, ho, rfl, hc, .out ⟨hk0, hl, hL⟩ (.inl rfl) hog⟩
    | _ => exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .out ⟨hk0, hl, hL⟩ (.inl rfl) hog⟩
  | @seqF _ _ _ _ _ s2 k0 k0' hsok hk0 =>
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    cases o with
    | normal => exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .stmt hsok ⟨hk0, hl, hL⟩⟩
    | _ => exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .out ⟨hk0, hl, hL⟩ (.inl rfl) hog⟩
  | @whileF _ _ _ _ _ c t body k0 k0' hsok hk0 =>
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    cases o with
    | normal => exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .stmt hsok ⟨hk0, hl, hL⟩⟩
    | cont => exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .stmt hsok ⟨hk0, hl, hL⟩⟩
    | brk => exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .out ⟨hk0, hl, hL⟩ (.inl rfl) trivial⟩
    | _ => exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .out ⟨hk0, hl, hL⟩ (.inl rfl) hog⟩
  | @doWhileF _ _ _ _ _ body c t k0 k0' hsok hk0 =>
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    cases o with
    | normal =>
      exact .step (.one rfl rfl)
        ⟨R, ho, rfl, hc, .code hsok.doWhile_code ⟨.doWhileCondF hsok hk0, hl, hL⟩⟩
    | cont =>
      exact .step (.one rfl rfl)
        ⟨R, ho, rfl, hc, .code hsok.doWhile_code ⟨.doWhileCondF hsok hk0, hl, hL⟩⟩
    | brk => exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .out ⟨hk0, hl, hL⟩ (.inl rfl) trivial⟩
    | _ => exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .out ⟨hk0, hl, hL⟩ (.inl rfl) hog⟩
  | @forF _ _ _ _ _ cond st body k0 k0' hsok hk0 =>
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    cases o with
    | normal =>
      cases st with
      | some c =>
        exact .step (.one rfl rfl)
          ⟨R, ho, rfl, hc, .code hsok.for_step ⟨.forStepF hsok hk0, hl, hL⟩⟩
      | none => exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .stmt hsok ⟨hk0, hl, hL⟩⟩
    | cont =>
      cases st with
      | some c =>
        exact .step (.one rfl rfl)
          ⟨R, ho, rfl, hc, .code hsok.for_step ⟨.forStepF hsok hk0, hl, hL⟩⟩
      | none => exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .stmt hsok ⟨hk0, hl, hL⟩⟩
    | brk => exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .out ⟨hk0, hl, hL⟩ (.inl rfl) trivial⟩
    | _ => exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .out ⟨hk0, hl, hL⟩ (.inl rfl) hog⟩
  | @switchBodyF _ _ _ _ _ k0 k0' hk0 =>
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    cases o with
    | brk => exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .out ⟨hk0, hl, hL⟩ (.inl rfl) trivial⟩
    | _ => exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .out ⟨hk0, hl, hL⟩ (.inl rfl) hog⟩
  | @codeSeqF _ _ _ _ _ _ c k0 k0' hcok hk0 =>
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    cases o with
    | normal => exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .code hcok ⟨hk0, hl, hL⟩⟩
    | _ =>
      obtain rfl : H = [] := hH.elim id nofun
      exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .out ⟨hk0, hl, hL⟩ (.inl rfl) hog⟩
  | @iteF _ _ _ _ _ t s1 s2 k0 k0' h1 h2 ht hk0 =>
    obtain ⟨b, m1, hb, hs1⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs1
    obtain ⟨e1, ho1, hk1, hl1⟩ := truth_step ho hb
    have ht' : tmp' t = tmp t := hl.temps t ht (not_mem_nil_fst t)
    have hcur1 := Cur.keep (L := L) ⟨hk0, hl, hL⟩ hk1 hl1
    refine .step (.one (b' := (.stmt env (trStmt σ n (if b then s1 else s2)) none tmp' k0',
      erase R m1)) ?_ rfl) ⟨R, ho1, rfl, stable_CtxG ctx m m1 hc ho1 hl1, ?_⟩
    · show (do let b ← truth (tmp' t); pure _) (erase R m) = _
      rw [ht']
      refine bind_ok_of e1 ?_
      cases b <;> rfl
    · cases b
      · exact .stmt h2 hcur1
      · exact .stmt h1 hcur1
  | @whileCondF _ _ _ _ _ c t body k0 k0' hsok hk0 =>
    obtain ⟨b, m1, hb, hs1⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs1
    obtain ⟨e1, ho1, hk1, hl1⟩ := truth_step ho hb
    have ht' : tmp' t = tmp t := hl.temps t hsok.while_temp (not_mem_nil_fst t)
    have hcur1 := Cur.keep (L := L) ⟨hk0, hl, hL⟩ hk1 hl1
    refine .step (.one (b' := (if b then .stmt env (trStmt σ n body) none tmp'
      (.whileF env (trCode σ c) t (trStmt σ n body) :: k0') else .out .normal tmp' k0',
      erase R m1)) ?_ rfl) ⟨R, ho1, rfl, stable_CtxG ctx m m1 hc ho1 hl1, ?_⟩
    · show (do let b ← truth (tmp' t); pure _) (erase R m) = _
      rw [ht']
      refine bind_ok_of e1 ?_
      cases b <;> rfl
    · cases b
      · exact .out hcur1 (.inl rfl) trivial
      · exact .stmt hsok.while_body ⟨.whileF hsok hcur1.1, hcur1.2⟩
  | @doWhileCondF _ _ _ _ _ body c t k0 k0' hsok hk0 =>
    obtain ⟨b, m1, hb, hs1⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs1
    obtain ⟨e1, ho1, hk1, hl1⟩ := truth_step ho hb
    have ht' : tmp' t = tmp t := hl.temps t hsok.doWhile_temp (not_mem_nil_fst t)
    have hcur1 := Cur.keep (L := L) ⟨hk0, hl, hL⟩ hk1 hl1
    refine .step (.one (b' := (if b then .stmt env (trStmt σ n (.doWhile body c t)) none tmp' k0'
      else .out .normal tmp' k0', erase R m1)) ?_ rfl)
      ⟨R, ho1, rfl, stable_CtxG ctx m m1 hc ho1 hl1, ?_⟩
    · show (do let b ← truth (tmp' t); pure _) (erase R m) = _
      rw [ht']
      refine bind_ok_of e1 ?_
      cases b <;> rfl
    · cases b
      · exact .out hcur1 (.inl rfl) trivial
      · exact .stmt hsok hcur1
  | @forCondF _ _ _ _ _ c t st body k0 k0' hsok hk0 =>
    obtain ⟨b, m1, hb, hs1⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs1
    obtain ⟨e1, ho1, hk1, hl1⟩ := truth_step ho hb
    have ht' : tmp' t = tmp t := hl.temps t hsok.for_temp (not_mem_nil_fst t)
    have hcur1 := Cur.keep (L := L) ⟨hk0, hl, hL⟩ hk1 hl1
    refine .step (.one (b' := (if b then .stmt env (trStmt σ n body) none tmp'
      (.forF env (trTest σ (some (c, t))) (st.map (trCode σ)) (trStmt σ n body) :: k0')
      else .out .normal tmp' k0', erase R m1)) ?_ rfl)
      ⟨R, ho1, rfl, stable_CtxG ctx m m1 hc ho1 hl1, ?_⟩
    · show (do let b ← truth (tmp' t); pure _) (erase R m) = _
      rw [ht']
      refine bind_ok_of e1 ?_
      cases b <;> rfl
    · cases b
      · exact .out hcur1 (.inl rfl) trivial
      · exact .stmt hsok.for_body ⟨.forF hsok hcur1.1, hcur1.2⟩
  | @forStepF _ _ _ _ _ cond st body k0 k0' hsok hk0 =>
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .stmt hsok ⟨hk0, hl, hL⟩⟩
  | @switchF _ _ _ _ _ t body k0 k0' hsok ht hk0 =>
    obtain ⟨l, m1, hlab, hs1⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs1
    obtain ⟨e, hall⟩ := switchTarget_ok hlab
    subst m1
    have ht' : tmp' t = tmp t := hl.temps t ht (not_mem_nil_fst t)
    refine .step (.one (b' := (match l with
      | some l => .stmt env (trStmt σ n body) (some l) tmp' (.switchBodyF :: k0')
      | none => .out .normal tmp' k0', erase R m)) ?_ rfl) ⟨R, ho, rfl, hc, ?_⟩
    · show (do let l ← Flat.switchTarget ctx.dm (trStmt σ n body) (tmp' t); pure _) (erase R m) = _
      rw [ht', switchTarget_tr]
      refine bind_ok_of (hall _) ?_
      cases l <;> rfl
    · cases l with
      | some l => exact .stmt hsok ⟨.switchBodyF hk0, hl, hL⟩
      | none => exact .out ⟨hk0, hl, hL⟩ (.inl rfl) trivial
  | @returnF _ _ _ _ _ t k0 k0' ht hk0 =>
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    have ht' : tmp' t = tmp t := hl.temps t ht (not_mem_nil_fst t)
    refine .step (.one (b' := (.out (.ret (some (tmp t))) tmp' k0', erase R m))
      (by rw [← ht']; rfl) rfl)
      ⟨R, ho, rfl, hc, .out ⟨hk0, hl, hL⟩ (.inl rfl) (hl.good t (not_mem_nil_fst t))⟩
  | @patF _ _ _ _ _ H0 p c c' k0 k0' ht hcok hk0 =>
    obtain rfl : o = .normal := hH.resolve_left nofun
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .tail ht hcok ⟨hk0, hl, hL⟩⟩
  | @midF _ _ _ _ _ H0 p c c' e k0 k0' ht hcok hcoke hk0 =>
    obtain rfl : o = .normal := hH.resolve_left nofun
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .mid ht hcok hcoke ⟨hk0, hl, hL⟩⟩

end safecc.Compiler.RegFrame
