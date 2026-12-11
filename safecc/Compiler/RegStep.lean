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

end safecc.Compiler.RegStep
