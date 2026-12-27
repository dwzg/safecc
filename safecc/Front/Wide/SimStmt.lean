-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.SimExpr

/-!
# The simulation: calls and statements

The step of `safecc.Front.Wide.SimExpr` for calls and for statements, with
their labels, and the induction (`sim`).
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

variable {chk : Bool}

variable {L : Prop}
open safecc.Compiler.Kit (bind_ok pure_ok)
open Fp (callees calleesL calleesS)

/-! ## Labels -/

theorem lab_cn (a : Int) (l : Ident) : (Label.caseOf a == .named l) = false := beq_eq_false_iff_ne.2 nofun
theorem lab_nc (a : Int) (l : Ident) : (Label.named l == .caseOf a) = false := beq_eq_false_iff_ne.2 nofun
theorem lab_cd (a : Int) : (Label.caseOf a == .defaultCase) = false := beq_eq_false_iff_ne.2 nofun
theorem lab_dc (a : Int) : (Label.defaultCase == .caseOf a) = false := beq_eq_false_iff_ne.2 nofun

theorem idxOf_inj {cs : List Int} {c x : Int} (hx : x ∈ cs) (h : cs.idxOf c = cs.idxOf x) : c = x := by
  have h1 := List.idxOf_lt_length_iff.2 hx
  have h2 : cs.idxOf c < cs.length := by omega
  have e1 := List.getElem_idxOf h1
  have e2 := List.getElem_idxOf h2
  rw [← e1, ← e2]
  simp only [h]

theorem relabel_named (cs : List Int) (l : Ident) : ∀ s : Stmt,
    (relabel cs s).hasLabel (.named l) = s.hasLabel (.named l)
  | .labeled l' s => by
    cases l' <;> simp only [relabel, Stmt.hasLabel, relabel_named cs l s, lab_cn]
  | .seq a b | .ite _ a b => by simp only [relabel, Stmt.hasLabel, relabel_named cs l a, relabel_named cs l b]
  | .while _ b | .doWhile b _ | .for _ _ b | .block _ b => by
    simp only [relabel, Stmt.hasLabel, relabel_named cs l b]
  | .switch .. | .skip | .expr _ | .break | .continue | .return _ | .goto _ | .uninit .. => by simp only [relabel]

theorem relabel_default (cs : List Int) : ∀ s : Stmt,
    (relabel cs s).hasLabel .defaultCase = s.hasLabel .defaultCase
  | .labeled l' s => by
    cases l' <;> simp only [relabel, Stmt.hasLabel, relabel_default cs s, lab_cd]
  | .seq a b | .ite _ a b => by simp only [relabel, Stmt.hasLabel, relabel_default cs a, relabel_default cs b]
  | .while _ b | .doWhile b _ | .for _ _ b | .block _ b => by
    simp only [relabel, Stmt.hasLabel, relabel_default cs b]
  | .switch .. | .skip | .expr _ | .break | .continue | .return _ | .goto _ | .uninit .. => by simp only [relabel]

/-- The number of a constant is a label where the constant was one. -/
theorem relabel_case {cs : List Int} {x : Int} (hx : x ∈ cs) : ∀ s : Stmt,
    (relabel cs s).hasLabel (.caseOf (cs.idxOf x + 1 : Nat)) = s.hasLabel (.caseOf x)
  | .labeled l' s => by
    cases l' with
    | caseOf c =>
      simp only [relabel, Stmt.hasLabel, relabel_case hx s]
      congr 1
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Label.caseOf.injEq, Label.caseOf.injEq]
      constructor
      · intro h
        exact idxOf_inj hx (by omega)
      · rintro rfl; rfl
    | _ => simp only [relabel, Stmt.hasLabel, relabel_case hx s, lab_nc, lab_dc]
  | .seq a b | .ite _ a b => by simp only [relabel, Stmt.hasLabel, relabel_case hx a, relabel_case hx b]
  | .while _ b | .doWhile b _ | .for _ _ b | .block _ b => by simp only [relabel, Stmt.hasLabel, relabel_case hx b]
  | .switch .. | .skip | .expr _ | .break | .continue | .return _ | .goto _ | .uninit .. => by
    simp only [relabel, Stmt.hasLabel]

theorem relabel_zero (cs : List Int) : ∀ s : Stmt, (relabel cs s).hasLabel (.caseOf 0) = false
  | .labeled l' s => by
    cases l' with
    | caseOf c =>
      simp only [relabel, Stmt.hasLabel, relabel_zero cs s, Bool.or_false]
      rw [beq_eq_false_iff_ne, ne_eq, Label.caseOf.injEq]; omega
    | _ => simp only [relabel, Stmt.hasLabel, relabel_zero cs s, lab_nc, lab_dc, Bool.or_false]
  | .seq a b | .ite _ a b => by
    simp only [relabel, Stmt.hasLabel, relabel_zero cs a, relabel_zero cs b, Bool.or_false]
  | .while _ b | .doWhile b _ | .for _ _ b | .block _ b => by simp only [relabel, Stmt.hasLabel, relabel_zero cs b]
  | .switch .. | .skip | .expr _ | .break | .continue | .return _ | .goto _ | .uninit .. => by
    simp only [relabel, Stmt.hasLabel]

/-- The translation keeps the labels that a jump can reach. -/
theorem stmt_hasLabel (l : Label) : ∀ s : Stmt, (stmt .ilp32 chk s).hasLabel l = s.hasLabel l
  | .labeled l' s => by simp [stmt, Stmt.hasLabel, stmt_hasLabel l s]
  | .seq a b | .ite _ a b => by simp [stmt, Stmt.hasLabel, stmt_hasLabel l a, stmt_hasLabel l b]
  | .while _ b | .doWhile b _ | .for _ _ b | .block _ b => by simp [stmt, Stmt.hasLabel, stmt_hasLabel l b]
  | .switch k e b => by
    simp only [stmt]
    split
    · simp only [Stmt.hasLabel]
      split
      · rw [relabel_named, stmt_hasLabel _ b]
      · rfl
    · simp only [Stmt.hasLabel]
      split
      · rw [stmt_hasLabel _ b]
      · rfl
  | .skip | .expr _ | .break | .continue | .return _ | .goto _ | .uninit .. => by simp [stmt, Stmt.hasLabel]

theorem stmt_catches (l : Ident) (s : Stmt) : (stmt .ilp32 chk s).catches l = s.catches l := by
  cases s with
  | seq a b => simp [stmt, Stmt.catches, Stmt.hasLabel, stmt_hasLabel]
  | ite c a b => simp [stmt, Stmt.catches, Stmt.hasLabel, stmt_hasLabel]
  | labeled l' s => simp [stmt, Stmt.catches]
  | switch k e b => simp only [stmt]; split <;> rfl
  | _ => simp [stmt, Stmt.catches]

theorem relabel_catches (cs : List Int) (l : Ident) (s : Stmt) : (relabel cs s).catches l = s.catches l := by
  cases s with
  | seq a b => simp only [relabel, Stmt.catches, Stmt.hasLabel, relabel_named]
  | ite c a b => simp only [relabel, Stmt.catches, Stmt.hasLabel, relabel_named]
  | labeled l' s => cases l' <;> simp only [relabel, Stmt.catches, lab_cn]
  | _ => simp [relabel, Stmt.catches]

theorem stmt_caseLabels : ∀ s : Stmt, (stmt .ilp32 chk s).caseLabels = s.caseLabels
  | .labeled l' s => by simp [stmt, Stmt.caseLabels, stmt_caseLabels s]
  | .seq a b | .ite _ a b => by simp [stmt, Stmt.caseLabels, stmt_caseLabels a, stmt_caseLabels b]
  | .while _ b | .doWhile b _ | .for _ _ b | .block _ b => by simp [stmt, Stmt.caseLabels, stmt_caseLabels b]
  | .switch k e b => by simp only [stmt]; split <;> simp [Stmt.caseLabels]
  | .skip | .expr _ | .break | .continue | .return _ | .goto _ | .uninit .. => by simp [stmt, Stmt.caseLabels]

/-- The label that a jump to `l` seeks after the constants have become
numbers. -/
def reLab (cs : List Int) : Label → Label
  | .caseOf c => .caseOf (cs.idxOf c + 1 : Nat)
  | l => l

theorem relabel_hasLabel {cs : List Int} {l : Label} (hl : ∀ c, l = .caseOf c → c ∈ cs) (s : Stmt) :
    (relabel cs s).hasLabel (reLab cs l) = s.hasLabel l := by
  cases l with
  | named l => exact relabel_named cs l s
  | caseOf c => exact relabel_case (hl c rfl) s
  | defaultCase => exact relabel_default cs s

theorem catches_hasLabel {s : Stmt} {l : Ident} (h : s.catches l = true) : s.hasLabel (.named l) = true := by
  cases s <;> simp only [Stmt.catches, Bool.false_eq_true] at h <;> first
    | exact h
    | (simp only [Stmt.hasLabel, h, Bool.true_or])

theorem reLab_beq {cs : List Int} {a b : Label} (ha : ∀ c, a = .caseOf c → c ∈ cs)
    (hb : ∀ c, b = .caseOf c → c ∈ cs) : (reLab cs a == reLab cs b) = (a == b) := by
  cases a with
  | caseOf c =>
    cases b with
    | caseOf d =>
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      simp only [reLab, Label.caseOf.injEq]
      constructor
      · intro h; exact idxOf_inj (hb d rfl) (by omega)
      · rintro rfl; rfl
    | named l => simp only [reLab, lab_cn]
    | defaultCase => simp only [reLab, lab_cd]
  | named l => cases b <;> simp only [reLab, lab_nc]
  | defaultCase => cases b <;> simp only [reLab, lab_dc]

/-- **The body with numbers for the constants runs as the body does**, from
its start or from a label in it. -/
theorem exec_relabel (ctx : Ctx Stmt) (cs : List Int) : ∀ (n : Nat) (env : Env) (s : Stmt) (tgt : Option Label),
    (∀ l, tgt = some l → s.hasLabel l = true ∧ ∀ c, l = .caseOf c → c ∈ cs) → (∀ c ∈ s.caseLabels, c ∈ cs) →
    execStmt ctx env n (relabel cs s) (tgt.map (reLab cs)) = execStmt ctx env n s tgt := by
  intro n
  induction n with
  | zero => intros; rw [execStmt, execStmt]
  | succ n ih =>
    intro env s tgt hl hcs
    have ihn := fun env s h => ih env s none nofun h
    have ihs := fun env s l (hh : s.hasLabel l = true) (hc : ∀ c, l = .caseOf c → c ∈ cs) h =>
      ih env s (some l) (fun l' e => by cases e; exact ⟨hh, hc⟩) h
    simp only [Option.map_none, Option.map_some] at ihn ihs
    -- the handler of `goto`
    have wrap : ∀ {d d' : M Outcome}, d = d' →
        (d >>= fun o => match o with
          | .goto l => if (relabel cs s).catches l then execStmt ctx env n (relabel cs s) (some (.named l)) else pure o
          | o => pure o) =
        (d' >>= fun o => match o with
          | .goto l => if s.catches l then execStmt ctx env n s (some (.named l)) else pure o
          | o => pure o) := by
      rintro d _ rfl
      congr 1; funext o
      cases o with
      | goto l =>
        simp only [relabel_catches]
        split
        · rename_i hcl
          exact ihs env s (.named l) (catches_hasLabel hcl) nofun hcs
        · rfl
      | _ => rfl
    rw [execStmt.eq_def, execStmt.eq_def]
    refine wrap ?_
    cases s with
    | skip | expr e | «break» | «continue» | goto l | uninit x t =>
      cases tgt with
      | none => rfl
      | some l => have := (hl l rfl).1; simp [Stmt.hasLabel] at this
    | «return» e =>
      cases tgt with
      | none => rfl
      | some l => have := (hl l rfl).1; simp [Stmt.hasLabel] at this
    | switch k e b =>
      cases tgt with
      | none => rfl
      | some l =>
        obtain ⟨h1, -⟩ := hl l rfl
        cases l with
        | named l => rfl
        | _ => simp [Stmt.hasLabel] at h1
    | seq a b =>
      simp only [Stmt.caseLabels, List.mem_append] at hcs
      have ha := fun c h => hcs c (.inl h)
      have hb := fun c h => hcs c (.inr h)
      cases tgt with
      | none => simp only [relabel, Option.map_none, ihn env a ha, ihn env b hb]
      | some l =>
        obtain ⟨h1, h2⟩ := hl l rfl
        simp only [relabel, Option.map_some, relabel_hasLabel h2]
        by_cases hal : a.hasLabel l = true
        · simp only [hal, ite_true, ihs env a l hal h2 ha, ihn env b hb]
        · have hbl : b.hasLabel l = true := by simpa [Stmt.hasLabel, hal] using h1
          simp only [hal, Bool.false_eq_true, ite_false, ihs env b l hbl h2 hb]
    | ite c a b =>
      simp only [Stmt.caseLabels, List.mem_append] at hcs
      have ha := fun c h => hcs c (.inl h)
      have hb := fun c h => hcs c (.inr h)
      cases tgt with
      | none =>
        simp only [relabel, Option.map_none]
        congr 1; funext v; congr 1; funext t
        cases t
        · exact ihn env b hb
        · exact ihn env a ha
      | some l =>
        obtain ⟨h1, h2⟩ := hl l rfl
        simp only [relabel, Option.map_some, relabel_hasLabel h2]
        by_cases hal : a.hasLabel l = true
        · simp only [hal, ite_true, ihs env a l hal h2 ha]
        · have hbl : b.hasLabel l = true := by simpa [Stmt.hasLabel, hal] using h1
          simp only [hal, Bool.false_eq_true, ite_false, ihs env b l hbl h2 hb]
    | «while» c b =>
      have hloop := ihn env (.while c b) hcs
      simp only [Stmt.caseLabels] at hcs
      simp only [relabel] at hloop
      cases tgt with
      | none => simp only [relabel, Option.map_none, ihn env b hcs, hloop]
      | some l =>
        obtain ⟨h1, h2⟩ := hl l rfl
        simp only [relabel, Option.map_some, ihs env b l (by simpa [Stmt.hasLabel] using h1) h2 hcs, hloop]
    | doWhile b c =>
      have hloop := ihn env (.doWhile b c) hcs
      simp only [Stmt.caseLabels] at hcs
      simp only [relabel] at hloop
      cases tgt with
      | none => simp only [relabel, Option.map_none, ihn env b hcs, hloop]
      | some l =>
        obtain ⟨h1, h2⟩ := hl l rfl
        simp only [relabel, Option.map_some, ihs env b l (by simpa [Stmt.hasLabel] using h1) h2 hcs, hloop]
    | «for» c st b =>
      have hloop := ihn env (.for c st b) hcs
      simp only [Stmt.caseLabels] at hcs
      simp only [relabel] at hloop
      cases tgt with
      | none => cases c <;> simp only [relabel, Option.map_none, ihn env b hcs, hloop]
      | some l =>
        obtain ⟨h1, h2⟩ := hl l rfl
        cases c <;>
          simp only [relabel, Option.map_some, ihs env b l (by simpa [Stmt.hasLabel] using h1) h2 hcs, hloop]
    | block ds b =>
      simp only [Stmt.caseLabels] at hcs
      cases tgt with
      | none => simp only [relabel, Option.map_none]; congr 1; funext r; rw [ihn r.1 b hcs]
      | some l =>
        obtain ⟨h1, h2⟩ := hl l rfl
        simp only [relabel, Option.map_some]
        congr 1; funext r; rw [ihs r.1 b l (by simpa [Stmt.hasLabel] using h1) h2 hcs]
    | labeled l0 s =>
      simp only [Stmt.caseLabels, List.mem_append] at hcs
      have hs := fun c h => hcs c (.inr h)
      have h0 : ∀ c, l0 = .caseOf c → c ∈ cs := by rintro c rfl; exact hcs c (.inl (by simp))
      have e : relabel cs (.labeled l0 s) = .labeled (reLab cs l0) (relabel cs s) := by
        cases l0 <;> simp only [relabel, reLab]
      rw [e]
      cases tgt with
      | none => exact ihn env s hs
      | some l =>
        obtain ⟨h1, h2⟩ := hl l rfl
        simp only [Option.map_some, reLab_beq h0 h2]
        by_cases hll : (l0 == l) = true
        · simp only [hll, ite_true]; exact ihn env s hs
        · simp only [hll, Bool.false_eq_true, ite_false]
          exact ihs env s l (by simpa [Stmt.hasLabel, hll] using h1) h2 hs

/-- Without a label to seek. -/
theorem noLab {s : Stmt} : ∀ l, (none : Option Label) = some l → s.hasLabel l = true := nofun

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt} [hL : Spare L {} used gs ctx ctx']

local notation "RR" => R (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PM" => PostM (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PQ" => PostQ (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PV" => PostV (ctx := ctx) (ctx' := ctx') ({} : Loc)

/-! ## Calls -/

omit hL in
/-- The step for calls (§6.5.2.2). -/
theorem sim_call (hc : CtxR chk used gs ctx ctx') {n : Nat} (ih : Sim chk L used gs ctx ctx' n) {fty : CType} {fv fw : Value}
    {vs ws : List Value} {f : AllocId → AllocId} {m m' m1 : Mem} {v : Value} (hty : tyOk fty = true)
    (hfv : VR f m.allocs.length fv fw) (hvs : VRs f m.allocs.length vs ws)
    (hfit : ∀ r ps va, fty = .function r ps va → Fits ps vs) (hr : RR f m m')
    (h : callFun ctx (n + 1) fty fv vs m = .ok (v, m1)) :
    Run L (fun k => callFun ctx' k (ty .ilp32 fty) fw ws) m' (PV f m m1 v) := by
  rw [callFun] at h
  obtain ⟨r, m2, h1, h3⟩ := bindM_ok h
  obtain ⟨o, m3, h2, h4⟩ := bindM_ok h3
  obtain ⟨-, hok, hu, hg, g1⟩ := enterFun_rel hc hty hfit hr hfv hvs (act_ok h1)
  have hs : okS .ilp32 ctx.tenv (r.1.ret != .void) r.1.body = true := by
    simp only [okFn, Bool.and_eq_true] at hok; exact hok.1.2
  have hrv : ∀ v, o = .ret (some v) → r.1.ret ≠ .void := fun v hv => by
    simpa using (hc.src n).exec hs h2 v hv
  refine Run.succ (d := fun f => act (enterFun ctx' (ty .ilp32 fty) fw ws) >>= fun r =>
    execStmt ctx' r.2.1 f r.1.body none >>= fun out => act (leaveFun ctx' r.1 r.2.2 out))
    (fun f => by rw [callFun]) ?_
  refine Run.bind (Run.act g1) ?_
  rintro ⟨fd', env', ids'⟩ m2' ⟨hfd, ha⟩
  simp only at hfd
  subst hfd
  obtain ⟨f1, hr1, hx1, hi1, henv⟩ := ha.pm
  refine Run.andThen (ih.exec hs hu hg noLab henv hr1 h2) ?_
  rintro o' m3' ⟨f2, ho, hpm⟩
  exact (leaveFun_rel hc hok ha hrv hx1 hi1 hpm ho (act_ok h4)).2

/-! ## Statements -/

omit hL in
/-- What follows a statement that may end by a jump. -/
theorem exec_wrap {n : Nat} (ih : Sim chk L used gs ctx ctx' n) {rv : Bool} {env env' : Env}
    {s : Stmt} (hok : okS .ilp32 ctx.tenv rv s = true) (hu : ∀ g ∈ calleesS (stmt .ilp32 chk s), g ∈ used)
    (hg : ∀ g ∈ gensS .ilp32 s, g ∈ gs) {tgt : Option Label} {f : AllocId → AllocId}
    {m m' m1 : Mem} (he : EnvR f m.allocs.length env env') {o : Outcome} {d : M Outcome} {d' : Nat → M Outcome}
    (h : (d >>= fun o =>
      match o with
      | .goto l => if s.catches l then execStmt ctx env n s (some (.named l)) else pure o
      | o => pure o) m = .ok (o, m1))
    (hd' : ∀ k, execStmt ctx' env' (k + 1) (stmt .ilp32 chk s) tgt = d' k >>= fun o =>
      match o with
      | .goto l => if (stmt .ilp32 chk s).catches l then execStmt ctx' env' k (stmt .ilp32 chk s) (some (.named l)) else pure o
      | o => pure o)
    (hd : ∀ {o1 m2}, d m = .ok (o1, m2) → Run L d' m' fun o' => PQ f m m2 fun f1 => OutR f1 m2.allocs.length o1 o') :
    Run L (fun k => execStmt ctx' env' k (stmt .ilp32 chk s) tgt) m' fun o' => PQ f m m1 fun f1 => OutR f1 m1.allocs.length o o' := by
  obtain ⟨o1, m2, h1, h2⟩ := bindM_ok h
  refine Run.succ (d := fun k => d' k >>= fun o =>
      match o with
      | .goto l => if (stmt .ilp32 chk s).catches l then execStmt ctx' env' k (stmt .ilp32 chk s) (some (.named l)) else pure o
      | o => pure o) hd' ?_
  refine Run.bind (hd h1) ?_
  rintro o' m1' ⟨f1, ho, k1, k2⟩
  cases o1 with
  | goto l =>
    obtain rfl := ho
    simp only [stmt_catches]
    simp only at h2
    by_cases hcl : s.catches l = true
    · simp only [hcl, ite_true] at h2 ⊢
      exact (ih.exec hok hu hg (fun _ e => by cases e; exact catches_hasLabel hcl) (he.at k2) k1 h2).mono
        fun _ _ h => .trans k2 h
    · simp only [hcl, Bool.false_eq_true, ite_false] at h2 ⊢
      cases h2
      exact Run.pure ⟨f1, rfl, k1, k2⟩
  | normal => cases h2; obtain rfl := ho; exact Run.pure ⟨f1, rfl, k1, k2⟩
  | brk => cases h2; obtain rfl := ho; exact Run.pure ⟨f1, rfl, k1, k2⟩
  | cont => cases h2; obtain rfl := ho; exact Run.pure ⟨f1, rfl, k1, k2⟩
  | ret o1 =>
    cases h2
    cases o1 with
    | none => obtain rfl := ho; exact Run.pure ⟨f1, rfl, k1, k2⟩
    | some v => obtain ⟨w, rfl, hv⟩ := ho; exact Run.pure ⟨f1, ⟨w, rfl, hv⟩, k1, k2⟩

theorem relabel_caseLabels (cs : List Int) : ∀ s : Stmt,
    (relabel cs s).caseLabels = s.caseLabels.map fun c => ((cs.idxOf c + 1 : Nat) : Int)
  | .labeled l' s => by
    cases l' <;> simp only [relabel, Stmt.caseLabels, relabel_caseLabels cs s, List.map_append, List.map_cons,
      List.map_nil]
  | .seq a b | .ite _ a b => by
    simp only [relabel, Stmt.caseLabels, relabel_caseLabels cs a, relabel_caseLabels cs b, List.map_append]
  | .while _ b | .doWhile b _ | .for _ _ b | .block _ b => by
    simp only [relabel, Stmt.caseLabels, relabel_caseLabels cs b]
  | .switch .. | .skip | .expr _ | .break | .continue | .return _ | .goto _ | .uninit .. => by
    simp only [relabel, Stmt.caseLabels, List.map_nil]

/-- Which label a `switch` on `x` jumps to. -/
def target (b : Stmt) (x : Int) : Option Label :=
  if b.hasLabel (.caseOf x) then some (.caseOf x)
  else if b.hasLabel .defaultCase then some .defaultCase
  else none

theorem switchTarget_int (b : Stmt) (k : IntKind) (x : Int) (m : Mem) :
    switchTarget .ilp32 b (.int k x) m =
      if (b.caseLabels.all fun c => decide (DataModel.ilp32.inRange k c)) = true then .ok (target b x, m)
      else .error (.stuck "case constant outside the controlling type (§6.8.4.2p5)") := by
  unfold switchTarget caseCheck target
  simp only [asPromInt, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
  by_cases hr : (b.caseLabels.all fun c => decide (DataModel.ilp32.inRange k c)) = true
  · simp only [hr, ite_true, StateT.pure, pure, Except.pure]
    split
    · rfl
    · split <;> rfl
  · simp only [hr]; rfl

theorem target_mem {b : Stmt} {x : Int} : ∀ l, target b x = some l →
    b.hasLabel l = true ∧ ∀ c, l = .caseOf c → c ∈ b.caseLabels := by
  intro l h
  unfold target at h
  split at h
  · rename_i hl
    cases h
    exact ⟨hl, by rintro c ⟨⟩; exact (Stmt.mem_caseLabels x b).2 hl⟩
  · split at h
    · rename_i hl; cases h; exact ⟨hl, nofun⟩
    · cases h

/-- The target of a `switch` (§6.8.4.2p5) on a wide integer: the number of
the constant is the label where the constant was one. -/
theorem target_relabel (b : Stmt) (x : Int) :
    target (relabel b.caseLabels (stmt .ilp32 chk b))
      (if x ∈ b.caseLabels then ((b.caseLabels.idxOf x + 1 : Nat) : Int) else 0) =
    (target b x).map (reLab b.caseLabels) := by
  unfold target
  by_cases hx : x ∈ b.caseLabels
  · have h1 := (Stmt.mem_caseLabels x b).1 hx
    rw [ite_eq_left hx, relabel_case hx, stmt_hasLabel, ite_eq_left h1, ite_eq_left h1]
    rfl
  · have h1 : ¬ b.hasLabel (.caseOf x) = true := fun h => hx ((Stmt.mem_caseLabels x b).2 h)
    rw [ite_eq_right hx, relabel_zero, ite_eq_right (by simp), ite_eq_right h1, relabel_default, stmt_hasLabel]
    split <;> rfl

theorem unused_okE {e : Expr} (h : okE .ilp32 e = true) : okE .ilp32 (unused .ilp32 e) = true := by
  unfold unused
  split
  · split <;> simpa [okE] using h
  · exact h

/-- An expression whose value is not used does the same as `unused`
(§6.8.3p2). -/
theorem unused_ok {env : Env} {e : Expr} {n : Nat} {m m1 : Mem} {v : Value} (_ : okE .ilp32 e = true)
    (h : evalRv ctx env n e m = .ok (v, m1)) : ∃ v', evalRv ctx env n (unused .ilp32 e) m = .ok (v', m1) := by
  cases e with
  | assignOp lk op ck post l r =>
    simp only [unused]
    split
    · cases n with
      | zero => rw [evalRv] at h; cases h
      | succ n =>
        rw [evalRv] at h ⊢
        obtain ⟨p, m2, h1, h2⟩ := bindM_ok h
        obtain ⟨v2, m3, h3, h4⟩ := bindM_ok h2
        obtain ⟨old, m4, h5, h6⟩ := bindM_ok h4
        have h6 := act_ok h6
        have : ∃ v', assignOpVal ctx lk op ck false p old v2 m4 = .ok (v', m1) := by
          unfold assignOpVal at h6 ⊢
          obtain ⟨o, m0, g0, h6⟩ := bind_ok h6
          obtain ⟨a, m5, g1, h6⟩ := bind_ok h6
          obtain ⟨b, m6, g2, h6⟩ := bind_ok h6
          obtain ⟨u, m7, g3, h6⟩ := bind_ok h6
          obtain ⟨-, rfl⟩ := pure_ok h6
          exact ⟨_, Compiler.Kit.bind_ok_of g0 (Compiler.Kit.bind_ok_of g1 (Compiler.Kit.bind_ok_of g2 (Compiler.Kit.bind_ok_of g3 rfl)))⟩
        obtain ⟨v', h7⟩ := this
        refine ⟨v', ?_⟩
        simp only [bind, StateT.bind, Except.bind, h1, h3, act_ok h5, act, h7]
    · exact ⟨v, h⟩
  | _ => exact ⟨v, h⟩

theorem relabel_callees (cs : List Int) : ∀ s : Stmt, calleesS (relabel cs s) = calleesS s
  | .labeled l' s => by cases l' <;> simp only [relabel, calleesS, relabel_callees cs s]
  | .seq a b | .ite _ a b => by simp only [relabel, calleesS, relabel_callees cs a, relabel_callees cs b]
  | .while _ b | .doWhile b _ | .for _ _ b | .block _ b => by simp only [relabel, calleesS, relabel_callees cs b]
  | .switch .. | .skip | .expr _ | .break | .continue | .return _ | .goto _ | .uninit .. => by simp only [relabel]

/-- What `for` does after its body: the step, then the loop. -/
def forNext (c : Ctx Stmt) (env : Env) (n : Nat) (loop : Stmt) : Option Expr → M Outcome
  | some e => do
    let _ ← evalRv c env n e
    execStmt c env n loop none
  | none => execStmt c env n loop none

/-- The step for statements (§6.8). -/
theorem sim_exec (hc : CtxR chk used gs ctx ctx') {n : Nat} (ih : Sim chk L used gs ctx ctx' n) {rv : Bool} {env env' : Env}
    {s : Stmt} {tgt : Option Label} {f : AllocId → AllocId} {m m' m1 : Mem} {o : Outcome}
    (hok : okS .ilp32 ctx.tenv rv s = true) (hu : ∀ g ∈ calleesS (stmt .ilp32 chk s), g ∈ used)
    (hg : ∀ g ∈ gensS .ilp32 s, g ∈ gs) (htl : ∀ l, tgt = some l → s.hasLabel l = true) (he : EnvR f m.allocs.length env env')
    (hr : RR f m m') (h : execStmt ctx env (n + 1) s tgt m = .ok (o, m1)) :
    Run L (fun k => execStmt ctx' env' k (stmt .ilp32 chk s) tgt) m' fun o' => PQ f m m1 fun f1 => OutR f1 m1.allocs.length o o' := by
  have hsrc := hc.src n
  have hok0 := hok
  have hu0 := hu
  have hg0 := hg
  rw [execStmt.eq_def] at h
  -- a controlling expression
  have htest : ∀ {c : Expr} {f : AllocId → AllocId} {m m' m2 m3 : Mem} {v : Value} {b : Bool}, okE .ilp32 c = true →
      (∀ g ∈ callees (testE .ilp32 chk c), g ∈ used) → (∀ g ∈ gensE .ilp32 c, g ∈ gs) →
      EnvR f m.allocs.length env env' → RR f m m' →
      evalRv ctx env n c m = .ok (v, m2) → truth v m2 = .ok (b, m3) →
      m3 = m2 ∧ Run L (fun k => evalRv ctx' env' k (testE .ilp32 chk c) >>= fun w => act (truth w)) m'
        fun b' m1' => b' = b ∧ PM f m m2 m1' := fun h1 h2 h3 he hr h4 h5 =>
    run_scalar hc (hsrc.rv h1 h4) h5 h2 (ih.rv h1 (callees_scalarE h2) h3 he hr h4)
  -- a loop after its body
  have hafter : ∀ {b : Stmt} {t : Option Label} {f : AllocId → AllocId} {m m' m2 : Mem} {o : Outcome}
      {k : M Outcome} {k' : Nat → M Outcome}, okS .ilp32 ctx.tenv rv b = true → (∀ g ∈ calleesS (stmt .ilp32 chk b), g ∈ used) →
      (∀ g ∈ gensS .ilp32 b, g ∈ gs) → (∀ l, t = some l → b.hasLabel l = true) →
      EnvR f m.allocs.length env env' → RR f m m' →
      (execStmt ctx env n b t >>= fun o =>
        match o with
        | .normal | .cont => k
        | .brk => pure .normal
        | o => pure o) m = .ok (o, m2) →
      (∀ {f1 m3 m3'}, EnvR f1 m3.allocs.length env env' → RR f1 m3 m3' → k m3 = .ok (o, m2) → Run L k' m3' fun o' => PQ f1 m3 m2 fun f1 => OutR f1 m2.allocs.length o o') →
      Run L (fun f => execStmt ctx' env' f (stmt .ilp32 chk b) t >>= fun o =>
        match o with
        | .normal | .cont => k' f
        | .brk => pure .normal
        | o => pure o) m' fun o' => PQ f m m2 fun f1 => OutR f1 m2.allocs.length o o' := by
    intro b t f m m' m2 o k k' h1 h2 h3 hl he hr h hk
    obtain ⟨o1, m3, h4, h5⟩ := bindM_ok h
    refine Run.bind (ih.exec h1 h2 h3 hl he hr h4) ?_
    rintro o' m3' ⟨f1, ho, k1, k2⟩
    cases o1 with
    | normal => obtain rfl := ho; exact (hk (he.at k2) k1 h5).mono fun _ _ h => .trans k2 h
    | cont => obtain rfl := ho; exact (hk (he.at k2) k1 h5).mono fun _ _ h => .trans k2 h
    | brk => obtain rfl := ho; cases h5; exact Run.pure ⟨f1, rfl, k1, k2⟩
    | ret v =>
      cases h5
      cases v with
      | none => obtain rfl := ho; exact Run.pure ⟨f1, rfl, k1, k2⟩
      | some v => obtain ⟨w, rfl, hv⟩ := ho; exact Run.pure ⟨f1, ⟨w, rfl, hv⟩, k1, k2⟩
    | goto l => obtain rfl := ho; cases h5; exact Run.pure ⟨f1, rfl, k1, k2⟩
  -- `for`, after its body: the step, then the loop
  have hstep : ∀ {c st : Option Expr} {b : Stmt} {f : AllocId → AllocId} {m m' m2 : Mem} {o : Outcome},
      okS .ilp32 ctx.tenv rv (.for c st b) = true → (∀ g ∈ calleesS (stmt .ilp32 chk (.for c st b)), g ∈ used) →
      (∀ g ∈ gensS .ilp32 (.for c st b), g ∈ gs) → EnvR f m.allocs.length env env' → RR f m m' →
      forNext ctx env n (.for c st b) st m = .ok (o, m2) →
      Run L (fun k => forNext ctx' env' k (stmt .ilp32 chk (.for c st b)) (st.map fun e => expr .ilp32 chk (unused .ilp32 e))) m'
        fun o' => PQ f m m2 fun f1 => OutR f1 m2.allocs.length o o' := by
    intro c st b f m m' m2 o h1 h2 h3 he hr h
    cases st with
    | none => exact ih.exec h1 h2 h3 noLab he hr h
    | some e =>
      obtain ⟨v, m3, h4, h5⟩ := bindM_ok h
      have hoe : okE .ilp32 e = true := by
        simp only [okS, Bool.and_eq_true, Option.all_some] at h1; exact h1.1.2
      obtain ⟨v', h4'⟩ := unused_ok hoe h4
      refine Run.bind (ih.rv (unused_okE hoe) (fun g h => h2 g (by simp [stmt, calleesS, h]))
        (fun g h => h3 g (by simp [gensS, h])) he hr h4') ?_
      rintro w m3' ⟨f1, -, k1, k2⟩
      exact (ih.exec h1 h2 h3 noLab (he.at k2) k1 h5).mono fun _ _ h => .trans k2 h
  cases s with
  | skip =>
    cases tgt with
    | none =>
      refine exec_wrap ih hok0 hu0 hg0 he h (d' := fun _ => pure .normal) (fun k => by rw [execStmt.eq_def]; rfl) ?_
      intro o1 m2 h; cases h; exact Run.pure ⟨f, rfl, hr, .refl f _⟩
    | some l => obtain ⟨_, _, h, -⟩ := bindM_ok h; cases h
  | «break» =>
    cases tgt with
    | none =>
      refine exec_wrap ih hok0 hu0 hg0 he h (d' := fun _ => pure .brk) (fun k => by rw [execStmt.eq_def]; rfl) ?_
      intro o1 m2 h; cases h; exact Run.pure ⟨f, rfl, hr, .refl f _⟩
    | some l => obtain ⟨_, _, h, -⟩ := bindM_ok h; cases h
  | «continue» =>
    cases tgt with
    | none =>
      refine exec_wrap ih hok0 hu0 hg0 he h (d' := fun _ => pure .cont) (fun k => by rw [execStmt.eq_def]; rfl) ?_
      intro o1 m2 h; cases h; exact Run.pure ⟨f, rfl, hr, .refl f _⟩
    | some l => obtain ⟨_, _, h, -⟩ := bindM_ok h; cases h
  | goto l =>
    cases tgt with
    | none =>
      refine exec_wrap ih hok0 hu0 hg0 he h (d' := fun _ => pure (.goto l))
        (fun k => by rw [execStmt.eq_def]; rfl) ?_
      intro o1 m2 h; cases h; exact Run.pure ⟨f, rfl, hr, .refl f _⟩
    | some l => obtain ⟨_, _, h, -⟩ := bindM_ok h; cases h
  | uninit x t =>
    cases tgt with
    | none =>
      refine exec_wrap ih hok0 hu0 hg0 he h (d' := fun _ => act (uninitVar ctx' env' x (ty .ilp32 t)) >>=
        fun _ => pure .normal) (fun k => by rw [execStmt.eq_def]; rfl) ?_
      intro o1 m2 h
      obtain ⟨u, m3, h1, h2⟩ := bindM_ok h
      cases h2
      exact Run.bind (Run.act (uninitVar_rel hc hok he hr (act_ok h1))) fun _ _ ⟨f1, k1, k2⟩ => Run.pure ⟨f1, rfl, k1, k2⟩
    | some l => obtain ⟨_, _, h, -⟩ := bindM_ok h; cases h
  | expr e =>
    cases tgt with
    | none =>
      refine exec_wrap ih hok0 hu0 hg0 he h (d' := fun k => evalRv ctx' env' k (expr .ilp32 chk (unused .ilp32 e)) >>=
        fun _ => pure .normal) (fun k => by rw [execStmt.eq_def]; rfl) ?_
      intro o1 m2 h
      obtain ⟨v, m3, h1, h2⟩ := bindM_ok h
      cases h2
      obtain ⟨v', h1'⟩ := unused_ok hok h1
      exact Run.bind (ih.rv (unused_okE hok) (by simpa only [stmt, calleesS] using hu) hg he hr h1')
        fun _ _ ⟨f1, _, k1, k2⟩ => Run.pure ⟨f1, rfl, k1, k2⟩
    | some l => obtain ⟨_, _, h, -⟩ := bindM_ok h; cases h
  | «return» e =>
    cases tgt with
    | none =>
      cases e with
      | none =>
        refine exec_wrap ih hok0 hu0 hg0 he h (d' := fun _ => pure (.ret none))
          (fun k => by rw [execStmt.eq_def]; rfl) ?_
        intro o1 m2 h; cases h; exact Run.pure ⟨f, rfl, hr, .refl f _⟩
      | some e =>
        refine exec_wrap ih hok0 hu0 hg0 he h (d' := fun k => evalRv ctx' env' k (expr .ilp32 chk e) >>=
          fun v => pure (.ret (some v))) (fun k => by rw [execStmt.eq_def]; rfl) ?_
        intro o1 m2 h
        obtain ⟨v, m3, h1, h2⟩ := bindM_ok h
        cases h2
        simp only [okS, Bool.and_eq_true] at hok
        exact Run.bind (ih.rv hok.2 (by simpa only [stmt, Option.map_some, calleesS] using hu) hg he hr h1)
          fun w _ ⟨f1, hv, k1, k2⟩ => Run.pure ⟨f1, ⟨w, rfl, hv⟩, k1, k2⟩
    | some l => obtain ⟨_, _, h, -⟩ := bindM_ok h; cases e <;> cases h
  | seq a b =>
    simp only [okS, Bool.and_eq_true] at hok
    simp only [stmt, calleesS, List.mem_append] at hu
    simp only [gensS, List.mem_append] at hg
    have hseq : ∀ {t : Option Label} {m2 : Mem} {o : Outcome}, (∀ l, t = some l → a.hasLabel l = true) → (execStmt ctx env n a t >>= fun o =>
        match o with
        | .normal => execStmt ctx env n b none
        | o => pure o) m = .ok (o, m2) →
        Run L (fun k => execStmt ctx' env' k (stmt .ilp32 chk a) t >>= fun o =>
          match o with
          | .normal => execStmt ctx' env' k (stmt .ilp32 chk b) none
          | o => pure o) m' fun o' => PQ f m m2 fun f1 => OutR f1 m2.allocs.length o o' := by
      intro t m2 o hl h
      obtain ⟨o1, m3, h4, h5⟩ := bindM_ok h
      refine Run.bind (ih.exec hok.1 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) hl he hr h4) ?_
      rintro o' m3' ⟨f1, ho, k1, k2⟩
      cases o1 with
      | normal =>
        obtain rfl := ho
        exact (ih.exec hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) noLab (he.at k2) k1 h5).mono
          fun _ _ h => .trans k2 h
      | cont => obtain rfl := ho; cases h5; exact Run.pure ⟨f1, rfl, k1, k2⟩
      | brk => obtain rfl := ho; cases h5; exact Run.pure ⟨f1, rfl, k1, k2⟩
      | ret v =>
        cases h5
        cases v with
        | none => obtain rfl := ho; exact Run.pure ⟨f1, rfl, k1, k2⟩
        | some v => obtain ⟨w, rfl, hv⟩ := ho; exact Run.pure ⟨f1, ⟨w, rfl, hv⟩, k1, k2⟩
      | goto l => obtain rfl := ho; cases h5; exact Run.pure ⟨f1, rfl, k1, k2⟩
    cases tgt with
    | none => exact exec_wrap ih hok0 hu0 hg0 he h (d' := _) (fun k => by rw [execStmt.eq_def]; rfl) (hseq noLab)
    | some l =>
      refine exec_wrap ih hok0 hu0 hg0 he h (d' := fun k => if (stmt .ilp32 chk a).hasLabel l then
          execStmt ctx' env' k (stmt .ilp32 chk a) (some l) >>= fun o =>
            match o with
            | .normal => execStmt ctx' env' k (stmt .ilp32 chk b) none
            | o => pure o
        else execStmt ctx' env' k (stmt .ilp32 chk b) (some l)) (fun k => by rw [execStmt.eq_def]; rfl) ?_
      intro o1 m2 h
      simp only [stmt_hasLabel]
      simp only at h
      by_cases hl : a.hasLabel l = true
      · simp only [hl, ite_true] at h ⊢; exact hseq (fun _ e => by cases e; exact hl) h
      · simp only [hl, Bool.false_eq_true, ite_false] at h ⊢
        have hbl : b.hasLabel l = true := by simpa [Stmt.hasLabel, hl] using htl l rfl
        exact ih.exec hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) (fun _ e => by cases e; exact hbl)
          he hr h
  | ite c a b =>
    simp only [okS, Bool.and_eq_true] at hok
    simp only [stmt, calleesS, List.mem_append] at hu
    simp only [gensS, List.mem_append] at hg
    have ha := fun {t f m m' m2 o} hl => ih.exec (tgt := t) (f := f) (m := m) (m' := m') (m1 := m2) (o := o)
      (env := env) (env' := env') hok.1.2 (fun g h => hu g (.inl (.inr h))) (fun g h => hg g (.inl (.inr h))) hl
    have hb := fun {t f m m' m2 o} hl => ih.exec (tgt := t) (f := f) (m := m) (m' := m') (m1 := m2) (o := o)
      (env := env) (env' := env') hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) hl
    cases tgt with
    | none =>
      refine exec_wrap ih hok0 hu0 hg0 he h (d' := fun k => evalRv ctx' env' k (testE .ilp32 chk c) >>= fun w =>
        act (truth w) >>= fun t => execStmt ctx' env' k (if t then stmt .ilp32 chk a else stmt .ilp32 chk b) none)
        (fun k => by rw [execStmt.eq_def]; rfl) ?_
      intro o1 m2 h
      obtain ⟨v, m3, h1, h2⟩ := bindM_ok h
      obtain ⟨t, m4, h3, h4⟩ := bindM_ok h2
      obtain ⟨rfl, h5⟩ := htest hok.1.1 (fun g h => hu g (.inl (.inl h))) (fun g h => hg g (.inl (.inl h))) he hr h1
        (act_ok h3)
      refine run_assoc (d := fun _ w => act (truth w)) (e := fun k t => execStmt ctx' env' k
        (if t then stmt .ilp32 chk a else stmt .ilp32 chk b) none) (Run.bind h5 ?_)
      rintro _ m1' ⟨rfl, f1, k1, k2⟩
      rename_i t
      cases t with
      | true => exact (ha noLab (he.at k2) k1 h4).mono fun _ _ h => .trans k2 h
      | false => exact (hb noLab (he.at k2) k1 h4).mono fun _ _ h => .trans k2 h
    | some l =>
      refine exec_wrap ih hok0 hu0 hg0 he h (d' := fun k => execStmt ctx' env' k (if (stmt .ilp32 chk a).hasLabel l then
        stmt .ilp32 chk a else stmt .ilp32 chk b) (some l)) (fun k => by rw [execStmt.eq_def]; rfl) ?_
      intro o1 m2 h
      simp only [stmt_hasLabel]
      simp only at h
      by_cases hl : a.hasLabel l = true
      · simp only [hl, ite_true] at h ⊢; exact ha (fun _ e => by cases e; exact hl) he hr h
      · simp only [hl, Bool.false_eq_true, ite_false] at h ⊢
        have hbl : b.hasLabel l = true := by simpa [Stmt.hasLabel, hl] using htl l rfl
        exact hb (fun _ e => by cases e; exact hbl) he hr h
  | «while» c b =>
    simp only [okS, Bool.and_eq_true] at hok
    simp only [stmt, calleesS, List.mem_append] at hu
    simp only [gensS, List.mem_append] at hg
    have hloop := fun {t : Option Label} {o1 : Outcome} {m2 : Mem} {m m' : Mem} {f : AllocId → AllocId}
      (hl : ∀ l, t = some l → b.hasLabel l = true) (he : EnvR f m.allocs.length env env') (hr : RR f m m')
      (h : (execStmt ctx env n b t >>= fun o =>
        match o with
        | .normal | .cont => execStmt ctx env n (.while c b) none
        | .brk => pure .normal
        | o => pure o) m = .ok (o1, m2)) =>
      hafter (k' := fun k => execStmt ctx' env' k (stmt .ilp32 chk (.while c b)) none) hok.2 (fun g h => hu g (.inr h))
        (fun g h => hg g (.inr h)) hl he hr h fun he1 hr1 h1 => ih.exec hok0 hu0 hg0 noLab he1 hr1 h1
    cases tgt with
    | none =>
      refine exec_wrap ih hok0 hu0 hg0 he h (d' := fun k => evalRv ctx' env' k (testE .ilp32 chk c) >>= fun w =>
        act (truth w) >>= fun t => if t then execStmt ctx' env' k (stmt .ilp32 chk b) none >>= fun o =>
          match o with
          | .normal | .cont => execStmt ctx' env' k (stmt .ilp32 chk (.while c b)) none
          | .brk => pure .normal
          | o => pure o
        else pure .normal) (fun k => by rw [execStmt.eq_def]; rfl) ?_
      intro o1 m2 h
      obtain ⟨v, m3, h1, h2⟩ := bindM_ok h
      obtain ⟨t, m4, h3, h4⟩ := bindM_ok h2
      obtain ⟨rfl, h5⟩ := htest hok.1 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1 (act_ok h3)
      refine run_assoc (d := fun _ w => act (truth w)) (e := fun k t => if t then
        execStmt ctx' env' k (stmt .ilp32 chk b) none >>= fun o =>
          match o with
          | .normal | .cont => execStmt ctx' env' k (stmt .ilp32 chk (.while c b)) none
          | .brk => pure .normal
          | o => pure o
        else pure .normal) (Run.bind h5 ?_)
      rintro _ m1' ⟨rfl, f1, k1, k2⟩
      rename_i t
      cases t with
      | true => exact (hloop noLab (he.at k2) k1 h4).mono fun _ _ h => .trans k2 h
      | false => cases h4; exact Run.pure ⟨f1, rfl, k1, k2⟩
    | some l =>
      exact exec_wrap ih hok0 hu0 hg0 he h (d' := _) (fun k => by rw [execStmt.eq_def]; rfl) fun h =>
        hloop (by simpa [Stmt.hasLabel] using htl) he hr h
  | doWhile b c =>
    simp only [okS, Bool.and_eq_true] at hok
    simp only [stmt, calleesS, List.mem_append] at hu
    simp only [gensS, List.mem_append] at hg
    refine exec_wrap ih hok0 hu0 hg0 he h (d' := fun k => execStmt ctx' env' k (stmt .ilp32 chk b) tgt >>= fun o =>
      match o with
      | .normal | .cont => evalRv ctx' env' k (testE .ilp32 chk c) >>= fun w =>
        act (truth w) >>= fun t => if t then execStmt ctx' env' k (stmt .ilp32 chk (.doWhile b c)) none else pure .normal
      | .brk => pure .normal
      | o => pure o) (fun k => by rw [execStmt.eq_def]; cases tgt <;> rfl) ?_
    intro o1 m2 h
    have h : (execStmt ctx env n b tgt >>= fun o =>
      match o with
      | .normal | .cont => evalRv ctx env n c >>= fun w =>
        act (truth w) >>= fun t => if t then execStmt ctx env n (.doWhile b c) none else pure .normal
      | .brk => pure .normal
      | o => pure o) m = .ok (o1, m2) := by cases tgt <;> exact h
    refine hafter (k' := fun k => evalRv ctx' env' k (testE .ilp32 chk c) >>= fun w =>
        act (truth w) >>= fun t => if t then execStmt ctx' env' k (stmt .ilp32 chk (.doWhile b c)) none else pure .normal)
      hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) (by simpa [Stmt.hasLabel] using htl) he hr h ?_
    intro f1 m3 m3' he1 hr1 h
    obtain ⟨v, m4, h1, h2⟩ := bindM_ok h
    obtain ⟨t, m5, h3, h4⟩ := bindM_ok h2
    obtain ⟨rfl, h5⟩ := htest hok.1 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he1 hr1 h1 (act_ok h3)
    refine run_assoc (d := fun _ w => act (truth w)) (e := fun k t => if t then
      execStmt ctx' env' k (stmt .ilp32 chk (.doWhile b c)) none else pure .normal) (Run.bind h5 ?_)
    rintro _ m1' ⟨rfl, f2, k1, k2⟩
    rename_i t
    cases t with
    | true => exact (ih.exec hok0 hu0 hg0 noLab (he1.at k2) k1 h4).mono fun _ _ h => .trans k2 h
    | false => cases h4; exact Run.pure ⟨f2, rfl, k1, k2⟩
  | «for» c st b =>
    have hokb : okS .ilp32 ctx.tenv rv b = true := by simp only [okS, Bool.and_eq_true] at hok; exact hok.2
    have hub : ∀ g ∈ calleesS (stmt .ilp32 chk b), g ∈ used := fun g h => hu g (by simp [stmt, calleesS, h])
    have hgb : ∀ g ∈ gensS .ilp32 b, g ∈ gs := fun g h => hg g (by simp [gensS, h])
    -- the loop after its body
    have hloop := fun {t : Option Label} {o1 : Outcome} {m2 : Mem} {m m' : Mem} {f : AllocId → AllocId}
      (hl : ∀ l, t = some l → b.hasLabel l = true) (he : EnvR f m.allocs.length env env') (hr : RR f m m')
      (h : (execStmt ctx env n b t >>= fun o =>
        match o with
        | .normal | .cont => forNext ctx env n (.for c st b) st
        | .brk => pure .normal
        | o => pure o) m = .ok (o1, m2)) =>
      hafter (k' := fun k => forNext ctx' env' k (stmt .ilp32 chk (.for c st b)) (st.map fun e => expr .ilp32 chk (unused .ilp32 e))) hokb hub hgb hl he hr h
        fun he1 hr1 h1 => hstep hok0 hu0 hg0 he1 hr1 h1
    have hjump : ∀ {t : Option Label} {o1 : Outcome} {m2 : Mem}, (c = none ∨ ∃ l, t = some l) → tgt = t →
        Run L (fun k => execStmt ctx' env' k (stmt .ilp32 chk (.for c st b)) tgt) m' fun o' => PQ f m m1 fun f1 => OutR f1 m1.allocs.length o o' := by
      intro t o1 m2 hcase htgt
      refine exec_wrap ih hok0 hu0 hg0 he h (d' := fun k => execStmt ctx' env' k (stmt .ilp32 chk b) tgt >>= fun o =>
        match o with
        | .normal | .cont => forNext ctx' env' k (stmt .ilp32 chk (.for c st b)) (st.map fun e => expr .ilp32 chk (unused .ilp32 e))
        | .brk => pure .normal
        | o => pure o) (fun k => ?_) fun {o1 m2} h =>
          hloop (by simpa [Stmt.hasLabel] using htl) he hr ?_
      · rw [execStmt.eq_def]
        rcases hcase with rfl | ⟨l, rfl⟩
        · cases st <;> cases tgt <;> rfl
        · subst htgt; cases c <;> cases st <;> rfl
      · rcases hcase with rfl | ⟨l, rfl⟩
        · cases st <;> cases tgt <;> exact h
        · subst htgt; cases c <;> cases st <;> exact h
    cases c with
    | none => exact hjump (t := tgt) (o1 := .normal) (m2 := m) (.inl rfl) rfl
    | some c =>
      cases tgt with
      | some l => exact hjump (t := some l) (o1 := .normal) (m2 := m) (.inr ⟨l, rfl⟩) rfl
      | none =>
        have hokc : okE .ilp32 c = true := by simp only [okS, Bool.and_eq_true, Option.all_some] at hok; exact hok.1.1
        refine exec_wrap ih hok0 hu0 hg0 he h (d' := fun k => evalRv ctx' env' k (testE .ilp32 chk c) >>= fun w =>
          act (truth w) >>= fun t => if t then execStmt ctx' env' k (stmt .ilp32 chk b) none >>= fun o =>
            match o with
            | .normal | .cont => forNext ctx' env' k (stmt .ilp32 chk (.for (some c) st b))
              (st.map fun e => expr .ilp32 chk (unused .ilp32 e))
            | .brk => pure .normal
            | o => pure o
          else pure .normal) (fun k => by rw [execStmt.eq_def]; cases st <;> rfl) ?_
        intro o1 m2 h
        obtain ⟨v, m3, h1, h2⟩ := bindM_ok h
        obtain ⟨t, m4, h3, h4⟩ := bindM_ok h2
        obtain ⟨rfl, h5⟩ := htest hokc (fun g h => hu g (by simp [stmt, calleesS, h]))
          (fun g h => hg g (by simp [gensS, h])) he hr h1 (act_ok h3)
        refine run_assoc (d := fun _ w => act (truth w)) (e := fun k t => if t then
          execStmt ctx' env' k (stmt .ilp32 chk b) none >>= fun o =>
            match o with
            | .normal | .cont => forNext ctx' env' k (stmt .ilp32 chk (.for (some c) st b))
              (st.map fun e => expr .ilp32 chk (unused .ilp32 e))
            | .brk => pure .normal
            | o => pure o
          else pure .normal) (Run.bind h5 ?_)
        rintro _ m1' ⟨rfl, f1, k1, k2⟩
        rename_i t
        cases t with
        | true => exact (hloop noLab (he.at k2) k1 (by cases st <;> exact h4)).mono fun _ _ h => .trans k2 h
        | false => cases h4; exact Run.pure ⟨f1, rfl, k1, k2⟩
  | block ds b =>
    simp only [okS, Bool.and_eq_true] at hok
    refine exec_wrap ih hok0 hu0 hg0 he h (d' := fun k =>
      act (allocObjects ctx' env' (ds.map fun d => (d.1, ty .ilp32 d.2))) >>= fun r =>
        execStmt ctx' r.1 k (stmt .ilp32 chk b) tgt >>= fun o => act (killAll r.2) >>= fun _ => pure o)
      (fun k => by rw [execStmt.eq_def]; cases tgt <;> rfl) ?_
    intro o1 m2 h
    have h : (act (allocObjects ctx env ds) >>= fun r => execStmt ctx r.1 n b tgt >>= fun o =>
      act (killAll r.2) >>= fun _ => pure o) m = .ok (o1, m2) := by cases tgt <;> exact h
    obtain ⟨r, m3, h1, h2⟩ := bindM_ok h
    obtain ⟨o2, m4, h3, h4⟩ := bindM_ok h2
    obtain ⟨u, m5, h5, h6⟩ := bindM_ok h4
    cases h6
    have h5 := act_ok h5
    cases h5
    have g1 := allocObjects_rel (L := L) hc ds (env, []) (env', []) hr hok.1 he rfl (by simp) (act_ok h1)
    refine Run.bind (Run.act g1) ?_
    rintro ⟨env1', ids'⟩ m3' ha
    obtain ⟨f1, k1, k2, k3, k4⟩ := ha.pm
    refine Run.bind (ih.exec hok.2 hu hg (by simpa [Stmt.hasLabel] using htl) k4 k1 h3) ?_
    rintro o' m4' ⟨f2, ho, hr2, hx2⟩
    refine Run.bind (P := fun _ m5' => m5' = ids'.foldl Mem.kill m4') (Run.act (.ok (x := killAll ids') (a := ()) rfl rfl)) ?_
    rintro _ _ rfl
    exact Run.pure (ha.killO k2 k3 hr2 hx2 ho)
  | labeled l0 s =>
    simp only [okS] at hok
    cases tgt with
    | none =>
      exact exec_wrap ih hok0 hu0 hg0 he h (d' := fun k => execStmt ctx' env' k (stmt .ilp32 chk s) none)
        (fun k => by rw [execStmt.eq_def]; rfl) fun h => ih.exec hok hu hg noLab he hr h
    | some l =>
      exact exec_wrap ih hok0 hu0 hg0 he h (d' := fun k => execStmt ctx' env' k (stmt .ilp32 chk s)
        (if l0 == l then none else some l)) (fun k => by rw [execStmt.eq_def]; rfl) fun h =>
        ih.exec hok hu hg (fun l' e => by
          by_cases hll : (l0 == l) = true
          · simp [hll] at e
          · simp only [hll, Bool.false_eq_true, ite_false, Option.some.injEq] at e
            subst e; simpa [Stmt.hasLabel, hll] using htl l rfl) he hr h
  | switch k e b =>
    simp only [okS, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hch, hke⟩, hlen⟩, hoe⟩, hob⟩ := hok
    have hgb : ∀ g ∈ gensS .ilp32 b, g ∈ gs := fun g h => hg g (by simp [gensS, h])
    have hge : ∀ g ∈ gensE .ilp32 e, g ∈ gs := fun g h => hg g (by simp [gensS, h])
    -- the body, from a label: what it does and what the `switch` makes of it
    have hbody : ∀ {l : Label} {o1 : Outcome} {m2 : Mem} {m m' : Mem} {f : AllocId → AllocId}, b.hasLabel l = true →
        (∀ g ∈ calleesS (stmt .ilp32 chk b), g ∈ used) → EnvR f m.allocs.length env env' → RR f m m' →
        (execStmt ctx env n b (some l) >>= fun o =>
          match o with
          | .brk => pure .normal
          | o => pure o) m = .ok (o1, m2) →
        Run L (fun k => execStmt ctx' env' k (stmt .ilp32 chk b) (some l) >>= fun o =>
          match o with
          | .brk => pure .normal
          | o => pure o) m' fun o' => PQ f m m2 fun f1 => OutR f1 m2.allocs.length o1 o' := by
      intro l o1 m2 m m' f hl hub he hr h
      obtain ⟨o2, m3, h1, h2⟩ := bindM_ok h
      refine Run.bind (ih.exec hob hub hgb (fun _ e => by cases e; exact hl) he hr h1) ?_
      rintro o' m3' ⟨f1, ho, k1, k2⟩
      cases o2 with
      | brk => obtain rfl := ho; cases h2; exact Run.pure ⟨f1, rfl, k1, k2⟩
      | normal => obtain rfl := ho; cases h2; exact Run.pure ⟨f1, rfl, k1, k2⟩
      | cont => obtain rfl := ho; cases h2; exact Run.pure ⟨f1, rfl, k1, k2⟩
      | goto l => obtain rfl := ho; cases h2; exact Run.pure ⟨f1, rfl, k1, k2⟩
      | ret v =>
        cases h2
        cases v with
        | none => obtain rfl := ho; exact Run.pure ⟨f1, rfl, k1, k2⟩
        | some v => obtain ⟨w, rfl, hv⟩ := ho; exact Run.pure ⟨f1, ⟨w, rfl, hv⟩, k1, k2⟩
    have hswitch : ∀ {v : Value} {t : Option Label} {m m1 : Mem}, KR e v →
        switchTarget ctx.dm b v m = .ok (t, m1) → m1 = m ∧ ∃ x, v = .int k x ∧ t = target b x ∧
          (b.caseLabels.all fun c => decide (DataModel.ilp32.inRange k c)) = true := by
      intro v t m m1 hkr hsw
      cases v with
      | int k' x =>
        obtain rfl : k = k' := by have := hkr.kind; rw [hke] at this; cases this; rfl
        rw [hc.dm, switchTarget_int] at hsw
        split at hsw
        · rename_i hr; cases hsw; exact ⟨rfl, x, rfl, rfl, hr⟩
        · cases hsw
      | _ => cases hsw
    by_cases hk : wide .ilp32 k = true
    · -- the number of the label
      have hst : stmt .ilp32 chk (.switch k e b) = .switch .int ((Gen.sel b.caseLabels).call .ilp32 [expr .ilp32 chk e])
          (relabel b.caseLabels (stmt .ilp32 chk b)) := by simp only [stmt, hk, ite_true]
      have hcalls : ∀ (cs : List Int) (s : Stmt), calleesS (relabel cs s) = calleesS s := relabel_callees
      have hub : ∀ g ∈ calleesS (stmt .ilp32 chk b), g ∈ used := fun g h => hu g (by
        rw [hst]; simp [calleesS, hcalls, h])
      have hue : ∀ g ∈ callees (expr .ilp32 chk e), g ∈ used := fun g h => hu g (by
        rw [hst]; simp [calleesS, Gen.call, callees, calleesL, h])
      have hsel : Gen.sel b.caseLabels ∈ gs := hg _ (by simp [gensS, hk])
      have hbl : ∀ c ∈ (stmt .ilp32 chk b).caseLabels, c ∈ b.caseLabels := fun c h => by rwa [stmt_caseLabels] at h
      cases tgt with
      | none =>
        refine exec_wrap ih hok0 hu0 hg0 he h (d' := fun j => evalRv ctx' env' j ((Gen.sel b.caseLabels).call .ilp32
          [expr .ilp32 chk e]) >>= fun v => act (switchTarget ctx'.dm (relabel b.caseLabels (stmt .ilp32 chk b)) v) >>= fun t =>
            match t with
            | some l => execStmt ctx' env' j (relabel b.caseLabels (stmt .ilp32 chk b)) (some l) >>= fun o =>
              match o with
              | .brk => pure .normal
              | o => pure o
            | none => pure .normal) (fun j => by rw [hst, execStmt.eq_def]; rfl) ?_
        intro o1 m2 h
        obtain ⟨v, m3, h1, h2⟩ := bindM_ok h
        obtain ⟨t, m4, h3, h4⟩ := bindM_ok h2
        obtain ⟨rfl, x, rfl, rfl, hcr⟩ := hswitch (hsrc.rv hoe h1) (act_ok h3)
        have hcr' : ∀ c ∈ b.caseLabels, DataModel.ilp32.inRange k c := fun c hc => by
          simpa using List.all_eq_true.1 hcr c hc
        refine Run.bind (Ev_sel hc hlen hsel hk hcr' ((ih.rv hoe hue hge he hr h1).mono fun _ _ h => PostV.ir h)) ?_
        rintro _ m1' ⟨rfl, f1, k1, k2⟩
        refine Run.bind (Run.act (P := fun t m2' => t = (target b x).map (reLab b.caseLabels) ∧ m2' = m1')
          (.ok (m' := m1') ?_ ⟨rfl, rfl⟩)) ?_
        · rw [hc.tc.dm, switchTarget_int, target_relabel, ite_eq_left]
          rw [List.all_eq_true, relabel_caseLabels, stmt_caseLabels]
          intro c hc
          obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
          have := List.idxOf_lt_length_iff.2 hd
          rw [decide_eq_true_eq, inRange_int]; unfold inI32; omega
        rintro _ _ ⟨rfl, rfl⟩
        cases ht : target b x with
        | none =>
          rw [ht] at h4; cases h4
          exact Run.pure ⟨f1, rfl, k1, k2⟩
        | some l =>
          rw [ht] at h4
          obtain ⟨hl1, hl2⟩ := target_mem l ht
          have he0 := he
          have he : ∀ j, execStmt ctx' env' j (relabel b.caseLabels (stmt .ilp32 chk b)) (some (reLab b.caseLabels l)) =
              execStmt ctx' env' j (stmt .ilp32 chk b) (some l) := fun j =>
            exec_relabel ctx' b.caseLabels j env' (stmt .ilp32 chk b) (some l)
              (fun l' e => by cases e; exact ⟨by rw [stmt_hasLabel]; exact hl1, hl2⟩) hbl
          simp only [Option.map_some, he]
          exact (hbody hl1 hub (he0.at k2) k1 h4).mono fun _ _ h => .trans k2 h
      | some l =>
        -- only an ordinary label can be sought from outside (§6.8.4.2p3)
        have hl0 := htl l rfl
        obtain ⟨l', rfl⟩ : ∃ l', l = .named l' := by cases l <;> first | exact ⟨_, rfl⟩ | simp [Stmt.hasLabel] at hl0
        have hl1 : b.hasLabel (.named l') = true := by simpa [Stmt.hasLabel] using hl0
        refine exec_wrap ih hok0 hu0 hg0 he h (d' := fun j =>
          execStmt ctx' env' j (relabel b.caseLabels (stmt .ilp32 chk b)) (some (.named l')) >>= fun o =>
              match o with
              | .brk => pure .normal
              | o => pure o) (fun j => by rw [hst, execStmt.eq_def]; rfl) ?_
        intro o1 m2 h
        have he0 := he
        have he : ∀ j, execStmt ctx' env' j (relabel b.caseLabels (stmt .ilp32 chk b)) (some (.named l')) =
            execStmt ctx' env' j (stmt .ilp32 chk b) (some (.named l')) := fun j =>
          exec_relabel ctx' b.caseLabels j env' (stmt .ilp32 chk b) (some (.named l'))
            (fun l' e => by cases e; exact ⟨by rw [stmt_hasLabel]; exact hl1, nofun⟩) hbl
        simp only [he]
        exact hbody hl1 hub he0 hr h
    · have hst : stmt .ilp32 chk (.switch k e b) = .switch k (expr .ilp32 chk e) (stmt .ilp32 chk b) := by
        simp only [stmt, hk]; rfl
      have hk : wide .ilp32 k = false := by simpa using hk
      have hub : ∀ g ∈ calleesS (stmt .ilp32 chk b), g ∈ used := fun g h => hu g (by rw [hst]; simp [calleesS, h])
      have hue : ∀ g ∈ callees (expr .ilp32 chk e), g ∈ used := fun g h => hu g (by rw [hst]; simp [calleesS, h])
      cases tgt with
      | none =>
        refine exec_wrap ih hok0 hu0 hg0 he h (d' := fun j => evalRv ctx' env' j (expr .ilp32 chk e) >>= fun v =>
          act (switchTarget ctx'.dm (stmt .ilp32 chk b) v) >>= fun t =>
            match t with
            | some l => execStmt ctx' env' j (stmt .ilp32 chk b) (some l) >>= fun o =>
              match o with
              | .brk => pure .normal
              | o => pure o
            | none => pure .normal) (fun j => by rw [hst, execStmt.eq_def]; rfl) ?_
        intro o1 m2 h
        obtain ⟨v, m3, h1, h2⟩ := bindM_ok h
        obtain ⟨t, m4, h3, h4⟩ := bindM_ok h2
        obtain ⟨rfl, x, rfl, rfl, hcr⟩ := hswitch (hsrc.rv hoe h1) (act_ok h3)
        refine Run.bind (ih.rv hoe hue hge he hr h1) ?_
        rintro w m1' ⟨f1, hw, k1, k2⟩
        obtain ⟨rfl, -⟩ := hw.slim hk (by simpa using hch)
        have htt : target (stmt .ilp32 chk b) x = target b x := by unfold target; rw [stmt_hasLabel, stmt_hasLabel]
        refine Run.bind (Run.act (P := fun t m2' => t = target b x ∧ m2' = m1')
          (.ok (m' := m1') (by
            rw [hc.tc.dm, switchTarget_int, htt, stmt_caseLabels, ite_eq_left hcr]) ⟨rfl, rfl⟩)) ?_
        rintro _ _ ⟨rfl, rfl⟩
        cases ht : target b x with
        | none =>
          rw [ht] at h4; cases h4
          exact Run.pure ⟨f1, rfl, k1, k2⟩
        | some l =>
          rw [ht] at h4
          exact (hbody (target_mem l ht).1 hub (he.at k2) k1 h4).mono fun _ _ h => .trans k2 h
      | some l =>
        have hl1 : b.hasLabel l = true := by
          have := htl l rfl
          cases l <;> first | simpa [Stmt.hasLabel] using this | simp [Stmt.hasLabel] at this
        refine exec_wrap ih hok0 hu0 hg0 he h (d' := fun j =>
          execStmt ctx' env' j (stmt .ilp32 chk b) (some l) >>= fun o =>
              match o with
              | .brk => pure .normal
              | o => pure o) (fun j => by rw [hst, execStmt.eq_def]; rfl) fun h => hbody hl1 hub he hr h

/-- **The simulation**: for any fuel of the core program. -/
theorem sim (hc : CtxR chk used gs ctx ctx') : ∀ n, Sim chk L used gs ctx ctx' n
  | 0 => sim_zero
  | n + 1 =>
    have ih := sim hc n
    { lv := fun h1 h2 h3 h4 h5 h6 => sim_lv hc ih h1 h2 h3 h4 h5 h6
      rv := fun h1 h2 h3 h4 h5 h6 => sim_rv hc ih h1 h2 h3 h4 h5 h6
      args := fun h1 h2 h3 h4 h5 h6 => sim_args ih h1 h2 h3 h4 h5 h6
      call := fun h1 h2 h3 h4 h5 h6 => sim_call hc ih h1 h2 h3 h4 h5 h6
      exec := fun h1 h2 h3 h4 h5 h6 h7 => sim_exec hc ih h1 h2 h3 h4 h5 h6 h7 }

end

end safecc.Front.Wide
