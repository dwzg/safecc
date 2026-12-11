-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.RegSim

/-!
# Pass 3: the steps of the simulation

Each step of a flat program is matched by steps of its registerised form
(`RegSim.RSt`), or is a step inside an access pattern that the target
takes later.
-/

namespace safecc.Compiler.RegStep

open safecc.C (Ident Label CType Value Pointer Env Ctx Act Mem AllocId Outcome)
open safecc.C.Interp
open Flat (Instr Code Stmt Temp Temps Frame Cont State)
open Registerise
open RegMem RegAct RegProof RegSim
open Kit (bind_ok bind_ok_of pure_ok)

/-! ## Syntax -/

theorem boundList_lt {l : List Temp} {t : Temp} (h : t ∈ l) : t < boundList l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [boundList, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right _ _)

theorem mentions_lt {c : Code} {t : Temp} (h : c.mentions t = true) : t < c.bound := by
  induction c with
  | skip => cases h
  | instr i =>
    simp only [Code.mentions, List.contains_iff_mem] at h
    exact boundList_lt h
  | seq c1 c2 ih1 ih2 =>
    simp only [Code.mentions, Bool.or_eq_true] at h
    simp only [Code.bound]
    rcases h with h | h
    · exact Nat.lt_of_lt_of_le (ih1 h) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih2 h) (Nat.le_max_right _ _)
  | ite u c1 c2 ih1 ih2 =>
    simp only [Code.mentions, Bool.or_eq_true, beq_iff_eq] at h
    simp only [Code.bound]
    rcases h with (rfl | h) | h
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih1 h)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    · exact Nat.lt_of_lt_of_le (ih2 h)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

/-- The first part of code, not a registerised variable's address. -/
def NotReg (σ : Subst) (c : Code) : Prop := ∀ d x, c = .instr (.addrOf d x) → σ.find x = none

theorem okCode_seq {x : Ident} {t : CType} {c1 c2 : Code} (h : okCode x t (.seq c1 c2) = true)
    (hc : ∀ d, c1 ≠ .instr (.addrOf d x)) : okCode x t c1 = true ∧ okCode x t c2 = true := by
  cases c1 with
  | instr i =>
    cases i with
    | addrOf d y =>
      have hy : y ≠ x := fun e => hc d (by rw [e])
      have e : okCode x t (.seq (.instr (.addrOf d y)) c2) = okCode x t c2 := by
        rw [okCode.eq_def]; simp only [hy, ↓reduceIte]
      exact ⟨by simp [okCode, hy], e ▸ h⟩
    | _ => simpa [okCode] using h
  | _ => simpa [okCode] using h

theorem _root_.safecc.Compiler.RegSim.COK.seq {fd : Flat.FunDef} {σ : Subst} {H : List Pend} {c1 c2 : Code}
    (h : COK fd σ H (.seq c1 c2)) (hn : NotReg σ c1) : COK fd σ H c1 ∧ COK fd σ H c2 := by
  obtain ⟨hb, hm, ho⟩ := h
  simp only [Code.bound] at hb
  refine ⟨⟨Nat.le_trans (Nat.le_max_left _ _) hb, fun t ht => hm t (by simp [Code.mentions, ht]),
    fun x r t hx => ?_⟩, ⟨Nat.le_trans (Nat.le_max_right _ _) hb,
      fun t ht => hm t (by simp [Code.mentions, ht]), fun x r t hx => ?_⟩⟩
  · refine (okCode_seq (ho x r t hx) fun d e => ?_).1
    rw [hn d x e] at hx; cases hx
  · refine (okCode_seq (ho x r t hx) fun d e => ?_).2
    rw [hn d x e] at hx; cases hx

theorem _root_.safecc.Compiler.RegSim.COK.ite {fd : Flat.FunDef} {σ : Subst} {H : List Pend} {u : Temp} {c1 c2 : Code}
    (h : COK fd σ H (.ite u c1 c2)) :
    COK fd σ H c1 ∧ COK fd σ H c2 ∧ u < fd.body.bound ∧ ¬ Hides H u := by
  obtain ⟨hb, hm, ho⟩ := h
  simp only [Code.bound] at hb
  refine ⟨⟨Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hb,
    fun t ht => hm t (by simp [Code.mentions, ht]), fun x r t hx => ?_⟩,
    ⟨Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hb,
      fun t ht => hm t (by simp [Code.mentions, ht]), fun x r t hx => ?_⟩,
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_left _ _) hb),
    hm u (by simp [Code.mentions])⟩
  · have := ho x r t hx; simp only [okCode, Bool.and_eq_true] at this; exact this.1
  · have := ho x r t hx; simp only [okCode, Bool.and_eq_true] at this; exact this.2

/-- A temporary an instruction mentions. -/
theorem _root_.safecc.Compiler.RegSim.COK.temp {fd : Flat.FunDef} {σ : Subst} {H : List Pend} {i : Instr} {t : Temp}
    (h : COK fd σ H (.instr i)) (ht : t ∈ i.temps) : t < fd.body.bound ∧ ¬ Hides H t := by
  have hm : (Code.instr i).mentions t = true := by simp [Code.mentions, ht]
  exact ⟨Nat.lt_of_lt_of_le (mentions_lt hm) h.1, h.2.1 t hm⟩

theorem not_mem_fst {H : List Pend} {t : Temp} (h : ¬ Hides H t) : t ∉ H.map Prod.fst := by
  intro hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  exact h ⟨p, hp, .inl rfl⟩

theorem dest_mem_temps (i : Instr) : i.dest ∈ i.temps := by
  cases i <;> simp [Instr.dest, Instr.temps]

/-! ## Patterns -/

theorem okCode_pat {x : Ident} {t : CType} {d : Temp} {rest : Code}
    (h : okCode x t (.seq (.instr (.addrOf d x)) rest) = true) :
    rest = .instr (.load d t d) ∨
    (∃ e b, rest = .seq e (.instr (.store d t d b)) ∧ b ≠ d ∧ e.mentions d = false ∧
      okCode x t e = true) ∨
    (∃ o lk e op ck post b, t = .int lk ∧
      rest = .seq (.instr (.loadInt o lk d)) (.seq e (.instr (.assignOp d lk op ck post d o b))) ∧
      o ≠ d ∧ b ≠ d ∧ e.mentions d = false ∧ e.mentions o = false ∧ okCode x t e = true) ∨
    (∃ o elem e post b, t = .pointer {} elem ∧
      rest = .seq (.instr (.loadPtr o elem d)) (.seq e (.instr (.ptrAssignAdd d elem post d o b))) ∧
      o ≠ d ∧ b ≠ d ∧ e.mentions d = false ∧ e.mentions o = false ∧ okCode x t e = true) := by
  rw [okCode.eq_def] at h
  simp only [↓reduceIte] at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact .inl rfl
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hb⟩, he⟩, hok⟩ := h
    exact .inr (.inl ⟨_, _, rfl, hb, he, hok⟩)
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ho⟩, hb⟩, he⟩, heo⟩, hok⟩ := h
    exact .inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl, rfl, ho, hb, he, heo, hok⟩))
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ho⟩, hb⟩, he⟩, heo⟩, hok⟩ := h
    exact .inr (.inr (.inr ⟨_, _, _, _, _, rfl, rfl, ho, hb, he, heo, hok⟩))
  · cases h

theorem okCode_addrOf_ne {x y : Ident} {t : CType} {d : Temp} {rest : Code} (hy : y ≠ x)
    (h : okCode x t (.seq (.instr (.addrOf d y)) rest) = true) : okCode x t rest = true := by
  rw [okCode.eq_def] at h; simpa [hy] using h

theorem okCode_seq_instr {x : Ident} {t : CType} {e : Code} {i : Instr}
    (h : okCode x t (.seq e (.instr i)) = true) (hi : ∀ d t' a, i ≠ .load d t' a) :
    okCode x t e = true := by
  by_cases he : ∃ d z, e = .instr (.addrOf d z)
  · obtain ⟨d, z, rfl⟩ := he
    by_cases hz : z = x
    · subst hz
      rw [okCode.eq_def] at h
      simp only [↓reduceIte] at h
      split at h
      · rename_i heq; cases heq; exact absurd rfl (hi _ _ _)
      all_goals first | cases h | (rename_i heq; cases heq)
    · simp [okCode, hz]
  · exact (okCode_seq h fun d e' => he ⟨d, x, e'⟩).1

theorem _root_.safecc.Compiler.RegSim.COK.of_sub {fd : Flat.FunDef} {σ : Subst} {H : List Pend} {c c' : Code}
    (h : COK fd σ H c) (hb : c'.bound ≤ c.bound)
    (hm : ∀ t, c'.mentions t = true → c.mentions t = true)
    (ho : ∀ x r t, σ.find x = some (r, t) → okCode x t c' = true) : COK fd σ H c' :=
  ⟨Nat.le_trans hb h.1, fun t ht => h.2.1 t (hm t ht), ho⟩

theorem _root_.safecc.Compiler.RegSim.COK.push {fd : Flat.FunDef} {σ : Subst} {H : List Pend} {c : Code} {d : Temp}
    {x : Ident} {opt : Option (Temp × safecc.C.IntKind)}
    (h : COK fd σ H c) (hd : c.mentions d = false)
    (ho : ∀ o lk, opt = some (o, lk) → c.mentions o = false) :
    COK fd σ ((d, x, opt) :: H) c := by
  refine ⟨h.1, fun t ht hH => ?_, h.2.2⟩
  obtain ⟨p, hp, hpt⟩ := hH
  rcases List.mem_cons.mp hp with rfl | hp
  · rcases hpt with e | e
    · simp only at e; subst e; rw [hd] at ht; cases ht
    · cases opt with
      | none => cases e
      | some ol =>
        obtain ⟨o, lk⟩ := ol
        simp only [Option.map_some, Option.some.injEq] at e
        subst e
        rw [ho o lk rfl] at ht; cases ht
  · exact h.2.1 t ht ⟨p, hp, hpt⟩

theorem _root_.safecc.Compiler.RegSim.COK.instr_of {fd : Flat.FunDef} {σ : Subst} {H : List Pend} {c : Code} {i : Instr}
    (h : COK fd σ H c) (hb : (Code.instr i).bound ≤ c.bound)
    (hm : ∀ t, (Code.instr i).mentions t = true → c.mentions t = true)
    (hi : ∀ d y, i ≠ .addrOf d y) : COK fd σ H (.instr i) := by
  refine h.of_sub hb hm fun y r t _ => ?_
  cases i with
  | addrOf d y' => exact absurd rfl (hi d y')
  | _ => rfl

theorem mentions_seq {c1 c2 : Code} {t : Temp} :
    (Code.seq c1 c2).mentions t = (c1.mentions t || c2.mentions t) := rfl

theorem bound_seq (c1 c2 : Code) : (Code.seq c1 c2).bound = max c1.bound c2.bound := rfl

/-- The parts of a pattern of the registerised variable `x`, and its
translation. -/
theorem pattern_parts {fd : Flat.FunDef} {σ : Subst} {H : List Pend} {d : Temp} {x : Ident}
    {rest : Code} {r : Temp} {t : CType} (h : COK fd σ H (.seq (.instr (.addrOf d x)) rest))
    (hx : σ.find x = some (r, t)) :
    d < fd.body.bound ∧ ¬ Hides H d ∧ (
    (rest = .instr (.load d t d) ∧
      trCode σ (.seq (.instr (.addrOf d x)) rest) = .instr (.copy d r)) ∨
    (∃ e b, rest = .seq e (.instr (.store d t d b)) ∧
      Tail σ (d, x, none) (.instr (.store d t d b))
        (.seq (.instr (.norm r t b)) (.instr (.copy d r))) ∧
      COK fd σ H (.instr (.store d t d b)) ∧ COK fd σ ((d, x, none) :: H) e ∧
      e.mentions d = false ∧
      trCode σ (.seq (.instr (.addrOf d x)) rest) =
        .seq (trCode σ e) (.seq (.instr (.norm r t b)) (.instr (.copy d r)))) ∨
    (∃ o lk e op ck post b,
      rest = .seq (.instr (.loadInt o lk d)) (.seq e (.instr (.assignOp d lk op ck post d o b))) ∧
      Tail σ (d, x, some (o, lk)) (.instr (.assignOp d lk op ck post d o b))
        (tailA d r lk op ck post o b) ∧
      COK fd σ H (.instr (.assignOp d lk op ck post d o b)) ∧
      COK fd σ ((d, x, some (o, lk)) :: H) e ∧
      o < fd.body.bound ∧ ¬ Hides H o ∧ o ≠ d ∧ t = .int lk ∧
      trCode σ (.seq (.instr (.addrOf d x)) rest) =
        .seq (.instr (.copy o r)) (.seq (trCode σ e) (tailA d r lk op ck post o b))) ∨
    (∃ o elem e post b,
      rest = .seq (.instr (.loadPtr o elem d)) (.seq e (.instr (.ptrAssignAdd d elem post d o b))) ∧
      Tail σ (d, x, none) (.instr (.ptrAssignAdd d elem post d o b)) (tailP d r elem post o b) ∧
      COK fd σ H (.instr (.ptrAssignAdd d elem post d o b)) ∧ COK fd σ ((d, x, none) :: H) e ∧
      o < fd.body.bound ∧ ¬ Hides H o ∧ o ≠ d ∧ t = .pointer {} elem ∧
      trCode σ (.seq (.instr (.addrOf d x)) rest) =
        .seq (.instr (.copy o r)) (.seq (trCode σ e) (tailP d r elem post o b)))) := by
  have hP : ∀ t', rest.mentions t' = true →
      (Code.seq (.instr (.addrOf d x)) rest).mentions t' = true := fun t' ht => by
    rw [mentions_seq, ht, Bool.or_true]
  have hbP : rest.bound ≤ (Code.seq (.instr (.addrOf d x)) rest).bound := Nat.le_max_right _ _
  have hmd : (Code.seq (.instr (.addrOf d x)) rest).mentions d = true := by
    simp [Code.mentions, Instr.temps]
  have hd : d < fd.body.bound := Nat.lt_of_lt_of_le (mentions_lt hmd) h.1
  have hhd : ¬ Hides H d := h.2.1 d hmd
  have hrest : ∀ y r' t', σ.find y = some (r', t') → y ≠ x → okCode y t' rest = true :=
    fun y r' t' hy hyx => okCode_addrOf_ne (Ne.symm hyx) (h.2.2 y r' t' hy)
  have hpat := okCode_pat (h.2.2 x r t hx)
  refine ⟨hd, hhd, ?_⟩
  rcases hpat with rfl | ⟨e, b, rfl, hb, hed, hoke⟩ |
    ⟨o, lk, e, op, ck, post, b, rfl, rfl, ho, hb, hed, heo, hoke⟩ |
    ⟨o, elem, e, post, b, rfl, rfl, ho, hb, hed, heo, hoke⟩
  · exact .inl ⟨rfl, trCode_load hx⟩
  · refine .inr (.inl ⟨e, b, rfl, .store hx hb, ?_, ?_, hed, trCode_store hx⟩)
    · exact h.instr_of (Nat.le_trans (Nat.le_max_right _ _) hbP)
        (fun t' ht => hP t' (by rw [mentions_seq, ht, Bool.or_true])) fun _ _ => nofun
    · refine (h.of_sub (Nat.le_trans (Nat.le_max_left _ _) hbP)
        (fun t' ht => hP t' (by rw [mentions_seq, ht, Bool.true_or])) fun y r' t' hy => ?_).push
        hed nofun
      by_cases hyx : y = x
      · subst hyx; rw [hx] at hy; cases hy; exact hoke
      · exact okCode_seq_instr (hrest y r' t' hy hyx) nofun
  · have hLm : ∀ t', (Code.instr (.loadInt o lk d)).mentions t' = true →
        (Code.seq (.instr (.addrOf d x)) (.seq (.instr (.loadInt o lk d))
          (.seq e (.instr (.assignOp d lk op ck post d o b))))).mentions t' = true :=
      fun t' ht => hP t' (by rw [mentions_seq, ht, Bool.true_or])
    have hom : (Code.instr (.loadInt o lk d)).mentions o = true := by
      simp [Code.mentions, Instr.temps]
    refine .inr (.inr (.inl ⟨o, lk, e, op, ck, post, b, rfl, .assign hx hb ho, ?_, ?_,
      Nat.lt_of_lt_of_le (mentions_lt (hLm o hom)) h.1, h.2.1 o (hLm o hom), ho, rfl,
      trCode_assignOp hx⟩))
    · exact h.instr_of (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        hbP) (fun t' ht => hP t' (by simp [mentions_seq, ht])) fun _ _ => nofun
    · refine (h.of_sub (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        hbP) (fun t' ht => hP t' (by simp [mentions_seq, ht])) fun y r' t' hy => ?_).push
        hed fun o' lk' e' => by cases e'; exact heo
      by_cases hyx : y = x
      · subst hyx; rw [hx] at hy; cases hy; exact hoke
      · exact okCode_seq_instr (okCode_seq (hrest y r' t' hy hyx) nofun).2 nofun
  · have hLm : ∀ t', (Code.instr (.loadPtr o elem d)).mentions t' = true →
        (Code.seq (.instr (.addrOf d x)) (.seq (.instr (.loadPtr o elem d))
          (.seq e (.instr (.ptrAssignAdd d elem post d o b))))).mentions t' = true :=
      fun t' ht => hP t' (by rw [mentions_seq, ht, Bool.true_or])
    have hom : (Code.instr (.loadPtr o elem d)).mentions o = true := by
      simp [Code.mentions, Instr.temps]
    refine .inr (.inr (.inr ⟨o, elem, e, post, b, rfl, .ptr hx hb ho, ?_, ?_,
      Nat.lt_of_lt_of_le (mentions_lt (hLm o hom)) h.1, h.2.1 o (hLm o hom), ho, rfl,
      trCode_ptrAssignAdd hx⟩))
    · exact h.instr_of (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        hbP) (fun t' ht => hP t' (by simp [mentions_seq, ht])) fun _ _ => nofun
    · refine (h.of_sub (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        hbP) (fun t' ht => hP t' (by simp [mentions_seq, ht])) fun y r' t' hy => ?_).push
        hed nofun
      by_cases hyx : y = x
      · subst hyx; rw [hx] at hy; cases hy; exact hoke
      · exact okCode_seq_instr (okCode_seq (hrest y r' t' hy hyx) nofun).2 nofun

/-! ## Evaluation -/

theorem eval_congr {B : Type} (ctx : Ctx B) (env : Env) {tmp tmp' : Temps} (i : Instr)
    (h : ∀ t ∈ i.temps, tmp' t = tmp t) : i.eval ctx env tmp' = i.eval ctx env tmp := by
  cases i <;> simp only [Instr.temps, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at h <;> simp only [Instr.eval, h]

theorem eval_tctx {B A : Type} (g : A → B) (ctx : Ctx A) (env : Env) (tmp : Temps) (i : Instr) :
    i.eval (Kit.mapCtx g ctx) env tmp = i.eval ctx env tmp := by
  cases i <;> rfl

/-! ## Temporaries -/

variable {R : AllocId → Bool} {ctx : Ctx Stmt}

theorem _root_.safecc.Compiler.RegSim.LevelOK.set {m m1 : Mem} {fd : Flat.FunDef} {own : AllocId → Prop} {σ : Subst}
    {env : Env} {n : Nat} {H : List Pend} {tmp tmp' : Temps} {d : Temp} {v : Value}
    (h : LevelOK R ctx m fd own σ env n H tmp tmp') (hk : Keep R m m1)
    (hl : m.allocs.length ≤ m1.allocs.length) (hd : d < fd.body.bound) (hh : ¬ Hides H d)
    (hv : VG R m1 v) : LevelOK R ctx m1 fd own σ env n H (tmp.set d v) (tmp'.set d v) where
  temps t ht hH := by
    simp only [Temps.set]; split
    · rfl
    · exact h.temps t ht hH
  good t hH := by
    simp only [Temps.set]; split
    · exact hv
    · exact VG.mono (h.good t hH) hl
  pend p hp := by
    obtain ⟨h1, ⟨q, hq, hd'⟩, ho⟩ := h.pend p hp
    have hne : p.1 ≠ d := fun e => hh ⟨p, hp, .inl e⟩
    refine ⟨h1, ⟨q, hq, by simp only [Temps.set, hne, ↓reduceIte]; exact hd'⟩, fun o lk e => ?_⟩
    have hne' : o ≠ d := fun e' => hh ⟨p, hp, .inr (by rw [e]; simp [e'])⟩
    simp only [Temps.set, hne', ↓reduceIte]
    exact ho o lk e
  align := h.align.frame (fun _ h => h) (fun _ _ => rfl) hl (fun _ j _ _ hR _ => hk j hR)
    fun r hr => by
      have := h.align.base_le r hr
      simp only [Temps.set]; split
      · rename_i e; subst e; exact absurd hd (Nat.not_lt.mpr this)
      · rfl
  below := h.below
  base := h.base

theorem _root_.safecc.Compiler.RegSim.Cur.keep {m m1 : Mem} {fd : Flat.FunDef} {L : Nat} {σ : Subst} {env : Env} {n : Nat}
    {HK HL : List Pend} {tmp tmp' : Temps} {k k' : Cont}
    (h : Cur R ctx m fd L σ env n HK HL tmp tmp' k k') (hk : Keep R m m1)
    (hl : m.allocs.length ≤ m1.allocs.length) :
    Cur R ctx m1 fd L σ env n HK HL tmp tmp' k k' :=
  ⟨h.1.transfer (Trans.of_len hl) (Kept.of_keep hk _),
    h.2.1.transfer (Trans.of_len hl) (Kept.of_keep hk _), Nat.le_trans h.2.2 hl⟩

theorem _root_.safecc.Compiler.RegSim.Cur.set {m m1 : Mem} {fd : Flat.FunDef} {L : Nat} {σ : Subst} {env : Env} {n : Nat}
    {HK HL : List Pend} {tmp tmp' : Temps} {k k' : Cont} {d : Temp} {v : Value}
    (h : Cur R ctx m fd L σ env n HK HL tmp tmp' k k') (hk : Keep R m m1)
    (hl : m.allocs.length ≤ m1.allocs.length) (hd : d < fd.body.bound) (hh : ¬ Hides HL d)
    (hv : VG R m1 v) :
    Cur R ctx m1 fd L σ env n HK HL (tmp.set d v) (tmp'.set d v) k k' :=
  ⟨h.1.transfer (Trans.of_len hl) (Kept.of_keep hk _), h.2.1.set hk hl hd hh hv,
    Nat.le_trans h.2.2 hl⟩

/-- Running an instruction other than a call, on the target. -/
theorem eval_comm {m m1 : Mem} {fd : Flat.FunDef} {own : AllocId → Prop} {σ : Subst}
    {env : Env} {n : Nat} {H : List Pend} {tmp tmp' : Temps} {i : Instr} {v : Value}
    (ho : Ok R m) (hc : CtxG R ctx m) (hl : LevelOK R ctx m fd own σ env n H tmp tmp')
    (hok : COK fd σ H (.instr i)) (hn : NotReg σ (.instr i))
    (hcall : ∀ d fty f args, i ≠ .call d fty f args)
    (h : i.eval ctx env tmp m = .ok (v, m1)) :
    i.eval ctx env tmp' (erase R m) = .ok (v, erase R m1) ∧ Ok R m1 ∧ Keep R m m1 ∧
      m.allocs.length ≤ m1.allocs.length ∧ VG R m1 v := by
  have hg : InstrG R ctx env tmp i m := by
    refine ⟨hc, fun a ha => hl.good a (not_mem_fst (hok.temp ha).2), fun d x e q hq => ?_⟩
    have hx := hn d x (by rw [e])
    cases he : env.lookup x with
    | some q' =>
      rw [he] at hq; cases hq
      exact hl.align.find_none hx he
    | none =>
      rw [he] at hq
      exact hc.2 x q (mem_of_lookup hq)
  obtain ⟨h1, h2⟩ := commQ_eval ctx env tmp i hcall m ho hg
  rw [eval_congr ctx env i fun t ht => hl.temps t (hok.temp ht).1 (not_mem_fst (hok.temp ht).2),
    h1, h]
  exact ⟨rfl, h2 v m1 h⟩

/-! ## Simulation steps -/

section
variable (ctx : Ctx Stmt)

/-- How the target program translates a function body. -/
def tb (b : Stmt) : Stmt := trStmt [] b.bound b

/-- The context of the target program. -/
abbrev tctx : Ctx Stmt := Kit.mapCtx tb ctx

/-- The relation of the simulation: the target's memory is the source's,
erased (`RegMem.erase`). -/
def RS (a b : State × Mem) : Prop :=
  ∃ R, Ok R a.2 ∧ b.2 = erase R a.2 ∧ CtxG R ctx a.2 ∧ RSt R ctx a.2 a.1 b.1

/-- The target reaches `b'` from `b` in at least one step. -/
def Reach (b b' : State × Mem) : Prop := ∃ n, (Flat.lts (tctx ctx)).run (n + 1) b = .ok b'

/-- What a source step from `s` to `(s', m')` needs: the target follows
from `b`, or the measure decreases. -/
def Next (s : State) (b : State × Mem) (s' : State) (m' : Mem) : Prop :=
  (∃ b', Reach ctx b b' ∧ RS ctx (s', m') b') ∨ (measure s' < measure s ∧ RS ctx (s', m') b)

end

theorem Reach.one {b b' : State × Mem} (h : Flat.step (tctx ctx) b.1 b.2 = .ok b')
    (hf : (Flat.lts (tctx ctx)).final b = none) : Reach ctx b b' :=
  ⟨0, by rw [LTS.run_succ hf h]; rfl⟩

theorem Reach.cons {b b1 b' : State × Mem} (h : Flat.step (tctx ctx) b.1 b.2 = .ok b1)
    (hf : (Flat.lts (tctx ctx)).final b = none) (hr : Reach ctx b1 b') : Reach ctx b b' := by
  obtain ⟨n, hn⟩ := hr
  exact ⟨n + 1, by rw [LTS.run_succ hf h]; exact hn⟩

theorem Next.step {s s' : State} {b b' : State × Mem} {m' : Mem} (hr : Reach ctx b b')
    (h : RS ctx (s', m') b') : Next ctx s b s' m' := .inl ⟨b', hr, h⟩

theorem Next.stutter {s s' : State} {b : State × Mem} {m' : Mem}
    (hlt : measure s' < measure s) (h : RS ctx (s', m') b) : Next ctx s b s' m' := .inr ⟨hlt, h⟩

theorem trCode_instr (σ : Subst) (i : Instr) : trCode σ (.instr i) = .instr i := rfl

theorem trCode_seq' {σ : Subst} {c1 c2 : Code} (hn : NotReg σ c1) :
    trCode σ (.seq c1 c2) = .seq (trCode σ c1) (trCode σ c2) := by
  by_cases h : ∃ d x, c1 = .instr (.addrOf d x)
  · obtain ⟨d, x, rfl⟩ := h
    rw [trCode_addrOf_none _ (hn d x rfl)]; rfl
  · exact trCode_seq fun d x e => h ⟨d, x, e⟩

theorem step_instr (c : Ctx Stmt) (env : Env) (tmp : Temps) (k : Cont) {i : Instr}
    (hcall : ∀ d fty f args, i ≠ .call d fty f args) :
    Flat.step c (.code env (.instr i) tmp k) =
      (do let v ← i.eval c env tmp; pure (.out .normal (tmp.set i.dest v) k)) := by
  cases i with
  | call d fty f args => exact absurd rfl (hcall d fty f args)
  | _ => rfl

theorem not_reg_addrOf {fd : Flat.FunDef} {σ : Subst} {H : List Pend} {d : Temp} {x : Ident}
    (h : COK fd σ H (.instr (.addrOf d x))) : σ.find x = none := by
  cases hx : σ.find x with
  | none => rfl
  | some rt =>
    have := h.2.2 x rt.1 rt.2 hx
    simp [okCode] at this

/-- A code state. -/
theorem sim_code {m : Mem} {fd : Flat.FunDef} {L : Nat} {σ : Subst} {env : Env} {n : Nat}
    {H : List Pend} {c : Code} {tmp tmp' : Temps} {k k' : Cont} {s' : State} {m' : Mem}
    (ho : Ok R m) (hc : CtxG R ctx m) (hok : COK fd σ H c)
    (hcur : Cur R ctx m fd L σ env n H H tmp tmp' k k')
    (hs : Flat.step ctx (.code env c tmp k) m = .ok (s', m')) :
    Next ctx (.code env c tmp k) (.code env (trCode σ c) tmp' k', erase R m) s' m' := by
  cases c with
  | skip =>
    cases hs
    exact .step (.one rfl rfl) ⟨R, ho, rfl, hc, .out hcur (.inr rfl) trivial⟩
  | seq c1 c2 =>
    cases hs
    by_cases hreg : ∃ d x, c1 = .instr (.addrOf d x) ∧ (σ.find x).isSome
    · obtain ⟨d, x, rfl, hx⟩ := hreg
      refine .stutter ?_ ⟨R, ho, rfl, hc, .pre1 hx hok hcur⟩
      simp only [RegSim.measure, csz, kw]; omega
    · have hn : NotReg σ c1 := by
        intro d x e
        cases hx : σ.find x with
        | none => rfl
        | some _ => exact absurd ⟨d, x, e, by simp [hx]⟩ hreg
      obtain ⟨h1, h2⟩ := hok.seq hn
      rw [trCode_seq' hn]
      exact .step (.one rfl rfl)
        ⟨R, ho, rfl, hc, .code h1 ⟨.codeSeqF h2 hcur.1, hcur.2⟩⟩
  | ite u c1 c2 =>
    obtain ⟨h1, h2, hu, hh⟩ := hok.ite
    obtain ⟨b, m1, hb, hs⟩ := bind_ok hs
    obtain ⟨rfl, rfl⟩ := pure_ok hs
    have hT := (commQ_truth (R := R) (P := fun _ => True) (v := tmp u)) m ho trivial
    have e1 := hT.1
    obtain ⟨ho1, hk1, hl1, -⟩ := hT.2 b m1 hb
    have hu' : tmp' u = tmp u := hcur.2.1.temps u hu (not_mem_fst hh)
    refine .step (.one (b' := (.code env (trCode σ (if b then c1 else c2)) tmp' k',
      erase R m1)) ?_ rfl) ⟨R, ho1, rfl, stable_CtxG ctx m m1 hc ho1 hl1, ?_⟩
    · show (do let b ← truth (tmp' u); pure _) (erase R m) = _
      rw [hu']
      refine bind_ok_of (e1.trans (by rw [hb]; rfl)) ?_
      cases b <;> rfl
    · have hcur1 := hcur.keep hk1 hl1
      cases b
      · exact .code h2 hcur1
      · exact .code h1 hcur1
  | instr i =>
    by_cases hcall : ∃ d fty f args, i = .call d fty f args
    · obtain ⟨d, fty, f, args, rfl⟩ := hcall
      cases hs
      have htf := hok.temp (t := f) (by simp [Instr.temps])
      have hd := hok.temp (t := d) (by simp [Instr.temps])
      have hargs : ∀ a ∈ args, a < fd.body.bound ∧ ¬ Hides H a :=
        fun a ha => hok.temp (by simp [Instr.temps, ha])
      have hl := hcur.2.1
      have e1 : tmp' f = tmp f := hl.temps f htf.1 (not_mem_fst htf.2)
      have e2 : args.map tmp' = args.map tmp :=
        List.map_congr_left fun a ha => hl.temps a (hargs a ha).1 (not_mem_fst (hargs a ha).2)
      refine .step (.one (b' := (.call fty (tmp f) (args.map tmp) (.resumeF d tmp' :: k'),
        erase R m)) (by simp only [trCode_instr, Flat.step, e1, e2]; rfl) rfl)
        ⟨R, ho, rfl, hc, .call (U := m.allocs.length)
          (.resumeF hcur.1 (hl.mono_own fun i hi ho' => ⟨ho', ho.bounded i hi⟩) hd.1 hd.2
            hcur.2.2) (Nat.le_refl _) (hl.good f (not_mem_fst htf.2)) ?_⟩
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      exact hl.good a (not_mem_fst (hargs a ha).2)
    · have hcall' : ∀ d fty f args, i ≠ .call d fty f args := fun d fty f args e =>
        hcall ⟨d, fty, f, args, e⟩
      have hn : NotReg σ (.instr i) := by
        intro d x e
        cases e
        exact not_reg_addrOf hok
      rw [step_instr ctx env tmp k hcall'] at hs
      obtain ⟨v, m1, hv, hs⟩ := bind_ok hs
      obtain ⟨rfl, rfl⟩ := pure_ok hs
      obtain ⟨e1, ho1, hk1, hl1, hv1⟩ := eval_comm ho hc hcur.2.1 hok hn hcall' hv
      have hd := hok.temp (dest_mem_temps i)
      refine .step (.one (b' := (.out .normal (tmp'.set i.dest v) k', erase R m1)) ?_ rfl)
        ⟨R, ho1, rfl, stable_CtxG ctx m m1 hc ho1 hl1,
          .out (hcur.set hk1 hl1 hd.1 hd.2 hv1) (.inr rfl) trivial⟩
      rw [trCode_instr, step_instr _ env tmp' k' hcall', eval_tctx]
      exact bind_ok_of e1 rfl

/-! ## Patterns -/

theorem _root_.safecc.Compiler.RegSim.LevelOK.push {m : Mem} {fd : Flat.FunDef}
    {own : AllocId → Prop} {σ : Subst} {env : Env} {n : Nat} {H : List Pend} {tmp tmp' : Temps}
    {d : Temp} {x : Ident} {q : Pointer} (h : LevelOK R ctx m fd own σ env n H tmp tmp')
    (hh : ¬ Hides H d) (hx : (σ.find x).isSome) (hq : env.lookup x = some q) :
    LevelOK R ctx m fd own σ env n ((d, x, none) :: H) (tmp.set d (.ptr q)) tmp' where
  temps t ht hH := by
    simp only [List.map_cons, List.mem_cons, not_or] at hH
    simp only [Temps.set, hH.1, ↓reduceIte]; exact h.temps t ht hH.2
  good t hH := by
    simp only [List.map_cons, List.mem_cons, not_or] at hH
    simp only [Temps.set, hH.1, ↓reduceIte]; exact h.good t hH.2
  pend p hp := by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hx, ⟨q, hq, by simp [Temps.set]⟩, fun o lk e => by cases e⟩
    · obtain ⟨h1, ⟨q', hq', hd'⟩, ho⟩ := h.pend p hp
      have hne : p.1 ≠ d := fun e => hh ⟨p, hp, .inl e⟩
      refine ⟨h1, ⟨q', hq', by simp only [Temps.set, hne, ↓reduceIte]; exact hd'⟩,
        fun o lk e => ?_⟩
      have hne' : o ≠ d := fun e' => hh ⟨p, hp, .inr (by rw [e]; simp [e'])⟩
      simp only [Temps.set, hne', ↓reduceIte]
      exact ho o lk e
  align := h.align
  below := h.below
  base := h.base

theorem _root_.safecc.Compiler.RegSim.LevelOK.old {m : Mem} {fd : Flat.FunDef}
    {own : AllocId → Prop} {σ : Subst} {env : Env} {n : Nat} {H : List Pend} {tmp tmp' : Temps}
    {d o : Temp} {x : Ident} {lk : safecc.C.IntKind}
    (h : LevelOK R ctx m fd own σ env n ((d, x, none) :: H) tmp tmp')
    (ho : ∃ v, tmp o = .int lk v) :
    LevelOK R ctx m fd own σ env n ((d, x, some (o, lk)) :: H) tmp tmp' where
  temps := h.temps
  good := h.good
  pend p hp := by
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨h1, h2, -⟩ := h.pend _ List.mem_cons_self
      exact ⟨h1, h2, fun o' lk' e => by cases e; exact ho⟩
    · exact h.pend p (List.mem_cons_of_mem _ hp)
  align := h.align
  below := h.below
  base := h.base

/-- The registerised variable of a pattern under way. -/
theorem reg_ptr {m : Mem} {fd : Flat.FunDef} {own : AllocId → Prop} {σ : Subst} {env : Env}
    {n : Nat} {H : List Pend} {tmp tmp' : Temps} {d : Temp} {x : Ident}
    {opt : Option (Temp × safecc.C.IntKind)} {r : Temp} {t : CType}
    (h : LevelOK R ctx m fd own σ env n ((d, x, opt) :: H) tmp tmp') (hx : σ.find x = some (r, t)) :
    ∃ i a, tmp d = .ptr ⟨.alloc i, a.base⟩ ∧ env.lookup x = some ⟨.alloc i, a.base⟩ ∧
      R i = true ∧ own i ∧ m.allocs[i]? = some a ∧ RegObj ctx t (tmp' r) a ∧ regType t = true ∧
      r ∈ regTemps σ := by
  obtain ⟨i, a, hq, hR, ho, ha, hobj, ht, hr⟩ := h.align.find_some hx
  obtain ⟨-, ⟨q, hq', hd⟩, -⟩ := h.pend _ List.mem_cons_self
  simp only at hq' hd
  rw [hq] at hq'; cases hq'
  exact ⟨i, a, hd, hq, hR, ho, ha, hobj, ht, hr⟩

theorem lookupVar_some {B : Type} {c : Ctx B} {env : Env} {x : Ident} {q : Pointer} {m : Mem}
    (h : env.lookup x = some q) : lookupVar c env x m = .ok (q, m) := by
  simp [lookupVar, h]; rfl

theorem sim_pre1 {m : Mem} {fd : Flat.FunDef} {L : Nat} {σ : Subst} {env : Env} {n : Nat}
    {H : List Pend} {d : Temp} {x : Ident} {rest : Code} {tmp tmp' : Temps} {k k' : Cont}
    {s' : State} {m' : Mem} {b : State × Mem} (ho : Ok R m) (hc : CtxG R ctx m)
    (hx : (σ.find x).isSome) (hok : COK fd σ H (.seq (.instr (.addrOf d x)) rest))
    (hcur : Cur R ctx m fd L σ env n H H tmp tmp' k k') (hb : b.2 = erase R m)
    (hb1 : b.1 = .code env (trCode σ (.seq (.instr (.addrOf d x)) rest)) tmp' k')
    (hs : Flat.step ctx (.code env (.instr (.addrOf d x)) tmp (.codeSeqF env rest :: k)) m =
      .ok (s', m')) :
    Next ctx (.code env (.instr (.addrOf d x)) tmp (.codeSeqF env rest :: k)) b s' m' := by
  obtain ⟨⟨r, t⟩, hrt⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨hd, hhd, -⟩ := pattern_parts hok hrt
  obtain ⟨i, a, hq, -⟩ := hcur.2.1.align.find_some hrt
  have hev : (Instr.addrOf d x).eval ctx env tmp m = .ok (.ptr ⟨.alloc i, a.base⟩, m) := by
    simp only [Instr.eval]
    exact bind_ok_of (lookupVar_some hq) rfl
  rw [step_instr ctx env tmp _ (fun _ _ _ _ h => by cases h)] at hs
  obtain ⟨v, m1, hv, hs⟩ := bind_ok hs
  rw [hev] at hv; cases hv
  obtain ⟨rfl, rfl⟩ := pure_ok hs
  obtain ⟨b1, b2⟩ := b
  simp only at hb hb1; subst hb hb1
  refine .stutter ?_ ⟨R, ho, rfl, hc, .pre2 hx hok
    ⟨hcur.1, hcur.2.1.push hhd hx hq, hcur.2.2⟩⟩
  simp only [RegSim.measure, csz, kw]; omega

theorem sim_pre2 {m : Mem} {fd : Flat.FunDef} {L : Nat} {σ : Subst} {env : Env} {n : Nat}
    {H : List Pend} {d : Temp} {x : Ident} {rest : Code} {tmp tmp' : Temps} {k k' : Cont}
    {s' : State} {m' : Mem} (ho : Ok R m) (hc : CtxG R ctx m)
    (hx : (σ.find x).isSome) (hok : COK fd σ H (.seq (.instr (.addrOf d x)) rest))
    (hcur : Cur R ctx m fd L σ env n H ((d, x, none) :: H) tmp tmp' k k')
    (hs : Flat.step ctx (.out .normal tmp (.codeSeqF env rest :: k)) m = .ok (s', m')) :
    Next ctx (.out .normal tmp (.codeSeqF env rest :: k))
      (.code env (trCode σ (.seq (.instr (.addrOf d x)) rest)) tmp' k', erase R m) s' m' := by
  cases hs
  refine .stutter ?_ ⟨R, ho, rfl, hc, .pre3 hx hok hcur⟩
  simp only [RegSim.measure, kw]; omega

end safecc.Compiler.RegStep
