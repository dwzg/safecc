-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.RegBlock

/-!
# Pass 3: the steps of statements

A statement is translated part by part (`Registerise.trStmt`), so the target
takes the same step as the source. Two steps differ: block entry, where
the objects of the registerised variables join `R` (`RegBlock`), and
`uninit` of a registerised variable, which the target skips: the object
becomes indeterminate (§6.2.4p6, §6.8p3) but its temporary may keep any
value, since every value is a valid reading of an indeterminate object of
an integer or pointer type in this model (`RegProof.uninitAt_reg`).
-/

namespace safecc.Compiler.RegStmt

open safecc.C (Ident Label CType Value Pointer Env Ctx Act Mem AllocId Outcome)
open safecc.C.Interp
open Flat (Instr Code Stmt Temp Temps Frame Cont State)
open Registerise
open RegMem RegAct RegProof RegSim RegStep RegFrame RegBlock
open Kit (bind_ok bind_ok_of pure_ok)

variable {R : AllocId → Bool} {ctx : Ctx Stmt}

theorem stuck_ne {α : Type} {s : String} {m m' : Mem} {a : α}
    (h : (stuck s : Act α) m = .ok (a, m')) : False := by
  simp [stuck, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h
  cases h

theorem step_seq_lab (c : Ctx Stmt) (env : Env) (s1 s2 : Stmt) (l : Label) (tmp : Temps)
    (k : Cont) (M : Mem) : Flat.step c (.stmt env (.seq s1 s2) (some l) tmp k) M =
      .ok (if s1.hasLabel l then
          .stmt env s1 (some l) tmp (.seqF env s2 :: .catchF env (.seq s1 s2) :: k)
        else .stmt env s2 (some l) tmp (.catchF env (.seq s1 s2) :: k), M) := rfl

theorem step_ite_lab (c : Ctx Stmt) (env : Env) (cc : Code) (t : Temp) (s1 s2 : Stmt) (l : Label)
    (tmp : Temps) (k : Cont) (M : Mem) : Flat.step c (.stmt env (.ite cc t s1 s2) (some l) tmp k) M =
      .ok (.stmt env (if s1.hasLabel l then s1 else s2) (some l) tmp
        (.catchF env (.ite cc t s1 s2) :: k), M) := rfl

theorem trStmt_block (σ : Subst) (n : Nat) (decls : List (Ident × CType)) (b : Stmt) :
    trStmt σ n (.block decls b) =
      .block decls (trStmt (enter b decls σ n).1 (enter b decls σ n).2 b) := rfl

theorem allocObjects_tctx (env : Env) (decls : List (Ident × CType)) :
    allocObjects (tctx ctx) env decls = decls.foldlM (allocStep ctx) (env, []) := rfl

/-- Writing a registerised object in place, keeping the value of its
temporary. -/
theorem cur_upd {m m1 : Mem} {fd : Flat.FunDef} {L : Nat} {σ : Subst} {env : Env} {n : Nat}
    {HK HL : List Pend} {tmp tmp' : Temps} {k k' : Cont} {x : Ident} {r : Temp} {t : CType}
    {j : AllocId} {a : safecc.C.Allocation} {bs : List safecc.C.MemByte}
    (hcur : Cur R ctx m fd L σ env n HK HL tmp tmp' k k') (hx : σ.find x = some (r, t))
    (hq : env.lookup x = some ⟨.alloc j, a.base⟩) (hown : L ≤ j)
    (hlen : m1.allocs.length = m.allocs.length)
    (hoth : ∀ j', j' ≠ j → m1.allocs[j']? = m.allocs[j']?)
    (ha1 : m1.allocs[j]? = some {a with bytes := bs})
    (hobj : RegObj ctx t (tmp' r) {a with bytes := bs}) :
    Cur R ctx m1 fd L σ env n HK HL tmp tmp' k k' := by
  have hl : m.allocs.length ≤ m1.allocs.length := Nat.le_of_eq hlen.symm
  have hkept : Kept R (· < L) m m1 := fun i _ hi => by
    rw [hoth i (fun e => by subst e; exact absurd hown (Nat.not_le.mpr hi))]
  refine ⟨hcur.1.transfer (Trans.of_len hl) hkept, ?_, Nat.le_trans hcur.2.2 hl⟩
  exact
    { temps := hcur.2.1.temps
      good := fun t' hH => VG.mono (hcur.2.1.good t' hH) hl
      pend := hcur.2.1.pend
      align := hcur.2.1.align.update (a1 := {a with bytes := bs}) hx hq hoth hl ha1
        (fun _ _ => rfl) hobj
      below := hcur.2.1.below
      base := hcur.2.1.base }

/-- A statement state. -/
theorem sim_stmt {m : Mem} {fd : Flat.FunDef} {L : Nat} {σ : Subst} {env : Env} {n : Nat}
    {s : Stmt} {tgt : Option Label} {tmp tmp' : Temps} {k k' : Cont} {s' : State} {m' : Mem}
    (hdm : DMPos ctx.dm) (ho : Ok R m) (hc : CtxG R ctx m) (hsok : SOK fd σ s)
    (hcur : Cur R ctx m fd L σ env n [] [] tmp tmp' k k')
    (hs : Flat.step ctx (.stmt env s tgt tmp k) m = .ok (s', m')) :
    Next ctx (.stmt env s tgt tmp k) (.stmt env (trStmt σ n s) tgt tmp' k', erase R m) s' m' := by
  obtain ⟨hk, hl, hL⟩ := hcur
  cases s with
  | skip =>
    cases tgt with
    | none =>
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .out ⟨hk, hl, hL⟩ (.inl rfl) trivial⟩
    | some _ => exact (stuck_ne hs).elim
  | code c =>
    cases tgt with
    | none =>
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      exact .step (.one rfl rfl)
        ⟨R, ho, rfl, hc, .code (hsok.code (Nat.le_refl _) fun _ _ h => h) ⟨hk, hl, hL⟩⟩
    | some _ => exact (stuck_ne hs).elim
  | seq s1 s2 =>
    have h1 : SOK fd σ s1 := hsok.sub (by simp only [Stmt.bound]; omega)
      fun _ _ h => by simp only [okStmt, Bool.and_eq_true] at h; exact h.1
    have h2 : SOK fd σ s2 := hsok.sub (by simp only [Stmt.bound]; omega)
      fun _ _ h => by simp only [okStmt, Bool.and_eq_true] at h; exact h.2
    cases tgt with
    | none =>
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      exact .step (.one rfl rfl)
        ⟨R, ho, rfl, hc, .stmt h1 ⟨.seqF h2 (.catchF hsok hk), hl, hL⟩⟩
    | some l =>
      rw [step_seq_lab] at hs
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      by_cases hlab : s1.hasLabel l = true
      · simp only [hlab, ↓reduceIte]
        exact .step (.one (b' := (.stmt env (trStmt σ n s1) (some l) tmp'
          (.seqF env (trStmt σ n s2) :: .catchF env (trStmt σ n (.seq s1 s2)) :: k'), erase R m))
          (by rw [trStmt, step_seq_lab, hasLabel_trStmt]; simp only [hlab, ↓reduceIte]) rfl)
          ⟨R, ho, rfl, hc, .stmt h1 ⟨.seqF h2 (.catchF hsok hk), hl, hL⟩⟩
      · have hlab' : s1.hasLabel l = false := by simpa using hlab
        simp only [hlab', Bool.false_eq_true, ↓reduceIte]
        exact .step (.one (b' := (.stmt env (trStmt σ n s2) (some l) tmp'
          (.catchF env (trStmt σ n (.seq s1 s2)) :: k'), erase R m))
          (by
            rw [trStmt, step_seq_lab, hasLabel_trStmt]
            simp only [hlab', Bool.false_eq_true, ↓reduceIte]) rfl)
          ⟨R, ho, rfl, hc, .stmt h2 ⟨.catchF hsok hk, hl, hL⟩⟩
  | ite c t s1 s2 =>
    have h1 : SOK fd σ s1 := hsok.sub (by simp only [Stmt.bound]; omega)
      fun _ _ h => by simp only [okStmt, Bool.and_eq_true] at h; exact h.1.2
    have h2 : SOK fd σ s2 := hsok.sub (by simp only [Stmt.bound]; omega)
      fun _ _ h => by simp only [okStmt, Bool.and_eq_true] at h; exact h.2
    cases tgt with
    | none =>
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      have hcc : COK fd σ [] c := hsok.code (by simp only [Stmt.bound]; omega)
        fun _ _ h => by simp only [okStmt, Bool.and_eq_true] at h; exact h.1.1
      have ht : t < fd.body.bound := hsok.temp (t := t) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      exact .step (.one rfl rfl)
        ⟨R, ho, rfl, hc, .code hcc ⟨.iteF h1 h2 ht (.catchF hsok hk), hl, hL⟩⟩
    | some l =>
      rw [step_ite_lab] at hs
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      by_cases hlab : s1.hasLabel l = true
      · simp only [hlab, ↓reduceIte]
        exact .step (.one (b' := (.stmt env (trStmt σ n s1) (some l) tmp'
          (.catchF env (trStmt σ n (.ite c t s1 s2)) :: k'), erase R m))
          (by rw [trStmt, step_ite_lab, hasLabel_trStmt]; simp only [hlab, ↓reduceIte]) rfl)
          ⟨R, ho, rfl, hc, .stmt h1 ⟨.catchF hsok hk, hl, hL⟩⟩
      · have hlab' : s1.hasLabel l = false := by simpa using hlab
        simp only [hlab', Bool.false_eq_true, ↓reduceIte]
        exact .step (.one (b' := (.stmt env (trStmt σ n s2) (some l) tmp'
          (.catchF env (trStmt σ n (.ite c t s1 s2)) :: k'), erase R m))
          (by
            rw [trStmt, step_ite_lab, hasLabel_trStmt]
            simp only [hlab', Bool.false_eq_true, ↓reduceIte]) rfl)
          ⟨R, ho, rfl, hc, .stmt h2 ⟨.catchF hsok hk, hl, hL⟩⟩
  | «while» c t body =>
    cases tgt with
    | none =>
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      have hcc : COK fd σ [] c := hsok.code (by simp only [Stmt.bound]; omega)
        fun _ _ h => by simp only [okStmt, Bool.and_eq_true] at h; exact h.1
      exact .step (.one rfl rfl)
        ⟨R, ho, rfl, hc, .code hcc ⟨.whileCondF hsok hk, hl, hL⟩⟩
    | some l =>
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      exact .step (.one rfl rfl)
        ⟨R, ho, rfl, hc, .stmt hsok.while_body ⟨.whileF hsok hk, hl, hL⟩⟩
  | doWhile body c t =>
    have hb : SOK fd σ body := hsok.sub (by simp only [Stmt.bound]; omega)
      fun _ _ h => by simp only [okStmt, Bool.and_eq_true] at h; exact h.2
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .stmt hb ⟨.doWhileF hsok hk, hl, hL⟩⟩
  | «for» cond st body =>
    cases cond with
    | none =>
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      exact .step (.one rfl rfl)
        ⟨R, ho, rfl, hc, .stmt hsok.for_body ⟨.forF hsok hk, hl, hL⟩⟩
    | some ct =>
      obtain ⟨c, t⟩ := ct
      cases tgt with
      | none =>
        obtain ⟨rfl, rfl⟩ := pure_ok hs
        have hcc : COK fd σ [] c := hsok.code (by simp only [Stmt.bound, testBound]; omega)
          fun _ _ h => by simp only [okStmt, okTest, Bool.and_eq_true] at h; exact h.1.1
        exact .step (.one rfl rfl)
          ⟨R, ho, rfl, hc, .code hcc ⟨.forCondF hsok hk, hl, hL⟩⟩
      | some l =>
        obtain ⟨rfl, rfl⟩ := pure_ok hs
        exact .step (.one rfl rfl)
          ⟨R, ho, rfl, hc, .stmt hsok.for_body ⟨.forF hsok hk, hl, hL⟩⟩
  | «break» =>
    cases tgt with
    | none =>
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .out ⟨hk, hl, hL⟩ (.inl rfl) trivial⟩
    | some _ => exact (stuck_ne hs).elim
  | «continue» =>
    cases tgt with
    | none =>
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .out ⟨hk, hl, hL⟩ (.inl rfl) trivial⟩
    | some _ => exact (stuck_ne hs).elim
  | «return» e =>
    cases tgt with
    | none =>
      cases e with
      | none =>
        obtain ⟨rfl, rfl⟩ := pure_ok hs
        exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .out ⟨hk, hl, hL⟩ (.inl rfl) trivial⟩
      | some ct =>
        obtain ⟨c, t⟩ := ct
        obtain ⟨rfl, rfl⟩ := pure_ok hs
        have hcc : COK fd σ [] c := hsok.code (by simp only [Stmt.bound, testBound]; omega)
          fun _ _ h => by simpa only [okStmt, okTest] using h
        have ht : t < fd.body.bound := hsok.temp (t := t) (Nat.le_max_right _ _)
        exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .code hcc ⟨.returnF ht hk, hl, hL⟩⟩
    | some _ => cases e <;> exact (stuck_ne hs).elim
  | block decls body =>
    obtain ⟨r, m1, hr, hs1⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs1
    rw [allocObjects_eq] at hr
    have binit : BInv R ctx m L tmp' fd σ env n decls body R m σ n env [] :=
      { ok := ho
        tr := Trans.refl R m
        old := fun _ _ => rfl
        align := hl.align
        split := ⟨[], [], rfl, rfl, rfl⟩
        below := hl.below
        mono := Nat.le_refl _
        sok := fun _ _ _ hx => .inr ⟨hx, fun _ h => nomatch h⟩ }
    obtain ⟨RF, e, hF⟩ := block_fold hdm hL hl.base decls [] R m σ n env [] r m1 binit hr
    obtain ⟨σn, en, e1, e2, e3⟩ := hF.split
    have hkept : Kept R (· < L) m m1 := fun i hi _ => by rw [hF.old i (ho.bounded i hi)]
    have hsok' : SOK fd (enter body decls σ n).1 body := by
      refine ⟨hsok.1, fun x r' t hx => ?_⟩
      rw [enter_eq] at hx
      rcases hF.sok x r' t hx with h1 | ⟨h1, h2⟩
      · exact h1
      · have := hsok.2 x r' t h1
        simp only [okStmt, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at this
        rcases this with ⟨⟨y, t'⟩, hy, rfl⟩ | h3
        · exact absurd hy (h2 t')
        · exact h3
    refine .step (.one (b' := (.stmt r.1 (trStmt (enter body decls σ n).1 (enter body decls σ n).2
      body) tgt tmp' (.blockF r.2 :: k'), erase RF m1)) ?_ rfl)
      ⟨RF, hF.ok, rfl, ⟨fun x q hq => PG.transfer (hc.1 x q hq) hF.tr.old hF.tr.len,
        fun x q hq => PG.transfer (hc.2 x q hq) hF.tr.old hF.tr.len⟩, .stmt (L := L) hsok' ⟨?_, ?_, ?_⟩⟩
    · show (allocObjects (tctx ctx) env decls >>= fun r => pure _) (erase R m) = _
      rw [allocObjects_tctx]
      exact bind_ok_of e rfl
    · rw [enter_eq]
      exact .blockF σn en (hk.transfer hF.tr hkept) e1 e2 e3 hl.below hl.base
    · rw [enter_eq]
      exact
        { temps := hl.temps
          good := fun t h => VG.transfer (hl.good t h) hF.tr.old hF.tr.len
          pend := nofun
          align := hF.align
          below := hF.below
          base := Nat.le_trans hl.base hF.mono }
    · exact Nat.le_trans hL hF.tr.len
  | labeled l body =>
    have hb : SOK fd σ body := hsok.sub (by simp only [Stmt.bound]; omega)
      fun _ _ h => by simpa only [okStmt] using h
    cases tgt with
    | none =>
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .stmt hb ⟨.catchF hsok hk, hl, hL⟩⟩
    | some l' =>
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .stmt hb ⟨.catchF hsok hk, hl, hL⟩⟩
  | switch kd c t body =>
    have hb : SOK fd σ body := hsok.sub (by simp only [Stmt.bound]; omega)
      fun _ _ h => by simp only [okStmt, Bool.and_eq_true] at h; exact h.2
    cases tgt with
    | none =>
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      have hcc : COK fd σ [] c := hsok.code (by simp only [Stmt.bound]; omega)
        fun _ _ h => by simp only [okStmt, Bool.and_eq_true] at h; exact h.1
      have ht : t < fd.body.bound := hsok.temp (t := t) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      exact .step (.one rfl rfl)
        ⟨R, ho, rfl, hc, .code hcc ⟨.switchF hb ht hk, hl, hL⟩⟩
    | some l =>
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .stmt hb ⟨.switchBodyF hk, hl, hL⟩⟩
  | goto l =>
    cases tgt with
    | none =>
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .out ⟨hk, hl, hL⟩ (.inl rfl) trivial⟩
    | some _ => exact (stuck_ne hs).elim
  | uninit x t =>
    cases tgt with
    | some _ => exact (stuck_ne hs).elim
    | none =>
      obtain ⟨u, m1, hu, hs1⟩ := bind_ok hs
      obtain ⟨rfl, rfl⟩ := pure_ok hs1
      cases hx : σ.find x with
      | some rt =>
        obtain ⟨r, t0⟩ := rt
        have htt : t = t0 := by
          have := hsok.2 x r t0 hx
          simpa [okStmt] using this
        subst htt
        obtain ⟨j, a, hlook, hR, hown, ha, -, ht, -⟩ := hl.align.find_some hx
        unfold uninitVar at hu
        obtain ⟨q, m2, hq, hu'⟩ := bind_ok hu
        rw [lookupVar_some hlook] at hq
        cases hq
        cases u
        obtain ⟨he, ho1, hlen, hoth, bs, ha1, hobj⟩ := uninitAt_reg hdm ht ha hR ho hu'
        have hl1 : m.allocs.length ≤ m1.allocs.length := Nat.le_of_eq hlen.symm
        refine .step (.one (b' := (.out .normal tmp' k', erase R m)) ?_ rfl)
          ⟨R, ho1, he.symm, stable_CtxG ctx m m1 hc ho1 hl1,
            .out (cur_upd ⟨hk, hl, hL⟩ hx hlook hown hlen hoth ha1 (hobj _)) (.inl rfl) trivial⟩
        simp only [trStmt, hx]; rfl
      | none =>
        have hout : ∀ q, (env.lookup x <|> ctx.globals.lookup x) = some q → Outside R q := by
          intro q hq
          cases hq' : env.lookup x with
          | some q' =>
            rw [hq'] at hq; cases hq
            exact PG.outside (hl.align.find_none hx hq')
          | none =>
            rw [hq'] at hq
            exact PG.outside (hc.2 x q (mem_of_lookup hq))
        have hQ := (commQ_uninitVar (R := R) (ctx := ctx) (P := fun _ => True) env x t hout)
          m ho trivial
        obtain ⟨ho1, hk1, hl1, -⟩ := hQ.2 u m1 hu
        refine .step (.one (b' := (.out .normal tmp' k', erase R m1)) ?_ rfl)
          ⟨R, ho1, rfl, stable_CtxG ctx m m1 hc ho1 hl1,
            .out (Cur.keep ⟨hk, hl, hL⟩ hk1 hl1) (.inl rfl) trivial⟩
        simp only [trStmt, hx]
        show (uninitVar ctx env x t >>= fun _ => pure _) (erase R m) = _
        exact bind_ok_of (hQ.1.trans (by rw [hu]; rfl)) rfl

end safecc.Compiler.RegStmt
