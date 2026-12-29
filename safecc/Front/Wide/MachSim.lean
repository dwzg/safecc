-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.MachStmt

/-!
# The simulation on the C machine

**A step of the core program is matched by the lowered one** (`machSim`): from
related states the lowered program gets to related states again, by one step or
more, or by none in a conversion between kinds of 64 bits, where the measure of
the core program decreases. So it terminates exactly when the core program does,
with the same status and events, and runs forever exactly when it does
(`safecc.Compiler.FwdSim.preserves`). The same holds with the checks at run time
(`checkedSim`): where the core program traps, the lowered one does.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp safecc.Compiler
open safecc.C.Machine (State Frame Cont step)
open safecc.Compiler.Kit (bind_ok pure_ok)
open Fp (callees calleesL calleesS)

variable {chk : Bool}

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt} [hL : Spare False {} used gs ctx ctx']

local notation "RR" => R (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "SR" => StmtR chk used gs ctx
local notation "KK" => CR chk used gs ctx ctx'
local notation "ST" => StR chk used gs ctx ctx'

/-- The two programs are in related states after a step from `a` to `a1`. -/
def Moved (chk : Bool) (used : List Ident) (gs : List Gen) (ctx ctx' : Ctx Stmt) (f : AllocId → AllocId)
    (a a1 b : State × Mem) : Prop :=
  ∃ t1 m1' f1, Adv ctx' a a1 b (t1, m1') ∧ R (ctx := ctx) (ctx' := ctx') {} f1 a1.2 m1' ∧ Ext f a.2 f1 a1.2 ∧
    StR chk used gs ctx ctx' f1 a1.2 m1' a1.1 t1

omit hL in
theorem WK.isRet {κ : Option IntKind} {W : Wait} (h : WK κ W) : W.Ret := by cases h <;> trivial

omit hL in
theorem LvW.isRet {c : Ctx Stmt} {env : Env} {W : Wait} {e : Expr} (h : LvW chk c env W e) : W.Ret := by cases h
    <;> trivial

omit hL in
theorem ExpR.valK {κ : Option IntKind} {e : Expr} (hk : kindOf e = κ) (h : EOk chk used gs e) :
    ExpR chk used gs (.val κ) e (expr .ilp32 chk e) := by subst hk; exact .val h

omit hL in
theorem Pushed.moved {f : AllocId → AllocId} {W : Wait} {k k' : Cont} {a a1 b : State × Mem}
    (h : Pushed chk used gs ctx ctx' f W k k' a a1 b) (hW : W.Ret) (hk : KK f a.2 W k k') : Moved chk used gs ctx ctx'
        f a a1 b := by
  obtain ⟨t1, m1', f1, h1, h2, h3, h4⟩ := h
  exact ⟨t1, m1', f1, h1, h2, h3, .next hW (hk.ext h3) h4⟩

omit hL in
/-- A step that leaves the memories as they are. -/
theorem Moved.same {f : AllocId → AllocId} {m m' : Mem} (hr : RR f m m') {s s1 t t1 : State} (hg : Go ctx' (t, m')
    (t1, m'))
    (h : ST f m m' s1 t1) : Moved chk used gs ctx ctx' f (s, m) (s1, m) (t, m') := ⟨t1, m', f, .inl hg, hr, .refl f m,
        h⟩

omit hL in
theorem okE_call {t : CType} {g : Expr} {as : List Expr} (h : EOk chk used gs (.call t g as)) :
    ∃ ps, ArgsOk chk used gs ps as ∧ EOk chk used gs g ∧ tyOk t = true ∧ ∀ r ps' va, t = .function r ps' va → ps' = ps
        := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [okE, Bool.and_eq_true] at h1
  simp only [expr, callees, List.mem_append] at h2
  simp only [gensE, List.mem_append] at h3
  obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := h1
  refine ⟨match t with | .function _ ps _ => ps | _ => [], ⟨h7, ?_, fun g h => h2 g (.inr h), fun g h => h3 g (.inr h)⟩,
    ⟨h6, fun g h => h2 g (.inl h), fun g h => h3 g (.inl h)⟩, h4, ?_⟩
  · cases t <;> first | exact h5 | (cases as <;> rfl)
  · rintro r ps' va rfl; rfl

omit hL in
theorem kindOf_call {r : CType} {ps : List CType} {va : Bool} {g : Expr} {as : List Expr} :
    kindOf (.call (.function r ps va) g as) = kt r := by cases r <;> rfl

/-- The first step of a value whose continuation waits for `W`. -/
theorem rv_moved (hc : CtxR chk used gs ctx ctx') {f : AllocId → AllocId} {m m' m1 : Mem} (hr : RR f m m') {env env' :
    Env}
    (he : EnvR f m.allocs.length env env') {W : Wait} {k k' : Cont} {e e' : Expr} (h : ExpR chk used gs W e e') (hk :
        KK f m W k k')
    {s1 : State} (hs : step ctx (.rv env e k) m = .ok (s1, m1)) :
    Moved chk used gs ctx ctx' f (.rv env e k, m) (s1, m1) (.rv env' e' k', m') := by
  have key : EOk chk used gs e → WK (kindOf e) W → Moved chk used gs ctx ctx' f (.rv env e k, m) (s1, m1) (.rv env'
      (expr .ilp32 chk e) k', m') := by
    intro h hW
    by_cases hcall : ∃ t g as, e = .call t g as
    · obtain ⟨t, g, as, rfl⟩ := hcall
      cases hs
      obtain ⟨ps, h1, h2, h3, h4⟩ := okE_call h
      simp only [expr]
      refine .same hr (.one rfl) (.next (by exact trivial) (.call1 (κ := kindOf g) (W := W) (ps := ps) ⟨h3, ?_⟩ he h1
          hk) (.rv0 he (.val h2)))
      rintro r ps' va rfl
      refine ⟨?_, h4 _ _ _ rfl⟩
      cases hW with
      | val => exact fun v hv => by rw [kindOf_call]; exact hv.ko
      | tst hkc => exact fun v hv => by rw [← hkc, kindOf_call]; exact hv.ko
      | drop => trivial
    · exact (rv_push hc hr he h hW (fun t g as e => hcall ⟨t, g, as, e⟩) hs).moved hW.isRet hk
  cases h with
  | val h => exact key h .val
  | drop h => exact key h .drop
  | tstN hk h => exact key h (.tst hk)
  | tst h hf hu hg => exact (push_tst hc hr he h hf hu hg hs).moved trivial hk
  | unused h h0 =>
    by_cases hu : ∃ lk op ck post l r, e = .assignOp lk op ck post l r ∧ (wide .ilp32 lk || wide .ilp32 ck) = true
    · obtain ⟨lk, op, ck, post, l, r, rfl, hw⟩ := hu
      cases hs
      simp only [unused, hw, ite_true] at h ⊢
      exact (push_asg hc hr he h .drop (.inr ⟨rfl, rfl, hw⟩)).moved trivial hk
    · have e0 : unused .ilp32 e = e := by
        cases e with
        | assignOp lk op ck post l r =>
          unfold unused
          exact ite_eq_right fun h => hu ⟨lk, op, ck, post, l, r, rfl, h⟩
        | _ => rfl
      rw [e0] at h ⊢
      exact key h .drop

/-! ## A value arrives -/

omit hL in
theorem truth_step {m m1 : Mem} {v : Value} {g : Bool → State} {s1 : State}
    (h : (do let b ← truth v; pure (g b) : Act State) m = .ok (s1, m1)) : m1 = m ∧ ∃ b, truth v m = .ok (b, m) ∧ s1 =
        g b := by
  obtain ⟨b, m2, h1, h2⟩ := bind_ok h
  cases h2
  obtain rfl := truth_mem h1
  exact ⟨rfl, b, h1, rfl⟩

omit hL in
theorem tstW_ret {c : Expr} : (tstW chk c).Ret := trivial

/-- A frame that waits for a condition (§6.8.4.1p2, §6.8.5p4). -/
theorem cond_moved (hc : CtxR chk used gs ctx ctx') {f : AllocId → AllocId} {m m' m1 : Mem} (hr : RR f m m') {env' :
    Env} {c : Expr}
    (hu : ∀ g ∈ callees (testE .ilp32 chk c), g ∈ used) {v w : Value} (hv : TV chk c f m.allocs.length v w)
    {φ φ' : Frame} {k k' : Cont} {g g' : Bool → State} {s1 : State}
    (hs : step ctx (.retRv v (φ :: k)) = (do let b ← truth v; pure (g b)))
    (hs' : ∀ w, step ctx' (.retRv w (φ' :: k')) = (do let b ← truth w; pure (g' b)))
    (hn : ∀ f1 m1' b, RR f1 m m1' → Ext f m f1 m → ST f1 m m1' (g b) (g' b))
    (h : step ctx (.retRv v (φ :: k)) m = .ok (s1, m1)) :
    Moved chk used gs ctx ctx' f (.retRv v (φ :: k), m) (s1, m1) (.retRv w (tstFr chk ctx' env' c ++ φ' :: k'), m') := by
  rw [hs] at h
  obtain ⟨rfl, b, h1, rfl⟩ := truth_step h
  obtain ⟨-, h2⟩ := thru_test (env := env') hc hv hr h1 hu
  obtain ⟨w', m1', h3, h4, f1, h5, h6⟩ := h2 (φ' :: k')
  refine ⟨g' b, m1', f1, .inl (h3.then (.one ?_)), h5, h6, hn f1 m1' b h5 h6⟩
  rw [hs']; simp only [bind, StateT.bind, Except.bind, h4]; rfl

omit hL in
theorem switch_ok (hd : ctx.dm = .ilp32) {b : Stmt} {kd : IntKind} {v : Value} {t : Option Label} {m m1 : Mem} (hko :
    KO (some kd) v)
    (h : switchTarget ctx.dm b v m = .ok (t, m1)) : m1 = m ∧ ∃ x, v = .int kd x ∧ t = target b x ∧
      (b.caseLabels.all fun c => decide (DataModel.ilp32.inRange kd c)) = true := by
  cases v with
  | int k' x =>
    cases hko
    rw [hd, switchTarget_int] at h
    split at h
    · rename_i hr; cases h; exact ⟨rfl, x, rfl, rfl, hr⟩
    · cases h
  | _ => cases h

omit hL in
theorem none_lab {o : Option (List Int)} {s : Stmt} : ∀ l, (none : Option Label) = some l → s.hasLabel l = true ∧
    ∀ cs, o = some cs → ∀ c, l = .caseOf c → c ∈ cs := nofun

/-- A value or a place arrives at the first frame. -/
theorem ret_moved (hc : CtxR chk used gs ctx ctx') {f : AllocId → AllocId} {m m' m1 : Mem} (hr : RR f m m') {W : Wait}
    {k k' : Cont}
    {s s1 t : State} (h : RetR f m.allocs.length k k' W s t) (hk : KK f m W k k') (hs : step ctx s m = .ok (s1, m1)) :
    Moved chk used gs ctx ctx' f (s, m) (s1, m1) (t, m') := by
  cases hk with
  | nil => cases h
  | fr _ hw' hf hk =>
    obtain ⟨t1, m1', f1, h1, h2, h3, h4⟩ := (hf f m m' _ _ s t (.refl f m) hr h).1 s1 m1 hs
    exact ⟨t1, m1', f1, h1, h2, h3, .next hw' (hk.ext h3) (h4.mono fun h => h.one)⟩
  | call1 hw he ha hk =>
    cases h with
    | val hko hv => cases hs; exact .same hr (.one rfl) (.args he ha (.call2 hw hv hk))
  | call2 | arg2 => cases h
  | arg1 he ha hk =>
    cases h with
    | val hko hv =>
      cases hs
      obtain ⟨h1, h2, h3, h4⟩ := ha
      simp only [okEs, Bool.and_eq_true] at h1
      simp only [exprs, calleesL, List.mem_append] at h3
      simp only [gensEs, List.mem_append] at h4
      rename_i ps _ _ _ _
      refine .same hr (.one rfl) (.args (ps := ps.tail) he ⟨h1.2, ?_, fun g h => h3 g (.inr h), fun g h => h4 g (.inr
          h)⟩
        (.arg2 hv (fun vs hvs => ?_) hk))
      · cases ps with
        | nil => rfl
        | cons t ts => simp only [fitsAll, Bool.and_eq_true] at h2; exact h2.2
      · cases ps with
        | nil => trivial
        | cons t ts =>
          simp only [fitsAll, Bool.and_eq_true] at h2
          exact ⟨(ko_iff.1 hko).fit h2.1, hvs⟩
  | exprF hk => cases h; cases hs; exact .same hr (.one rfl) (.out rfl nofun hk)
  | returnF hk =>
    cases h with
    | val hko hv => cases hs; exact .same hr (.one rfl) (.out ⟨_, rfl, hv⟩ (fun _ _ => rfl) hk)
  | iteF he hu ha hb hk =>
    obtain ⟨_, _, rfl, rfl, hv⟩ := tst_ret h
    · refine cond_moved hc hr hu hv (g := fun b => .stmt _ (if b then _ else _) none _)
        (g' := fun b => .stmt _ (if b then _ else _) none _) rfl (fun _ => rfl) (fun f1 m1' b _ hx => ?_) hs
      cases b
      · exact .stmt (tgt := none) (he.at hx) hb none_lab (hk.ext hx)
      · exact .stmt (tgt := none) (he.at hx) ha none_lab (hk.ext hx)
  | whileCondF he hst hk =>
    obtain ⟨_, _, rfl, rfl, hv⟩ := tst_ret h
    · obtain ⟨b1, e1, hcd, hb⟩ := hst.while
      cases e1
      refine cond_moved hc hr hcd.use hv (g := fun b => if b then .stmt _ _ none _ else .out .normal _)
        (g' := fun b => if b then .stmt _ _ none _ else .out .normal _) rfl (fun _ => rfl) (fun f1 m1' b _ hx => ?_) hs
      cases b
      · exact .out rfl nofun (hk.ext hx)
      · exact .stmt (tgt := none) (he.at hx) hb none_lab (.whileF (he.at hx) hst (hk.ext hx))
  | doWhileCondF he hst hk =>
    obtain ⟨_, _, rfl, rfl, hv⟩ := tst_ret h
    · obtain ⟨b1, e1, hcd, hb⟩ := hst.doWhile
      cases e1
      refine cond_moved hc hr hcd.use hv (g := fun b => if b then .stmt _ _ none _ else .out .normal _)
        (g' := fun b => if b then .stmt _ _ none _ else .out .normal _) rfl (fun _ => rfl) (fun f1 m1' b _ hx => ?_) hs
      cases b
      · exact .out rfl nofun (hk.ext hx)
      · exact .stmt (tgt := none) (he.at hx) hst none_lab (hk.ext hx)
  | forCondF he hst hk =>
    obtain ⟨_, _, rfl, rfl, hv⟩ := tst_ret h
    · obtain ⟨b1, e1, hcd, -, hb⟩ := hst.for
      cases e1
      refine cond_moved hc hr (hcd _ rfl).use hv (g := fun b => if b then .stmt _ _ none _ else .out .normal _)
        (g' := fun b => if b then .stmt _ _ none _ else .out .normal _) rfl (fun _ => rfl) (fun f1 m1' b _ hx => ?_) hs
      cases b
      · exact .out rfl nofun (hk.ext hx)
      · exact .stmt (tgt := none) (he.at hx) hb none_lab (.forF (he.at hx) hst (hk.ext hx))
  | forStepF he hst hk => cases h; cases hs; exact .same hr (.one rfl) (.stmt (tgt := none) he hst none_lab hk)
  | switchF he hkd hn hch hb hk =>
    cases h with
    | val hko hv =>
      rename_i env env' kd e b k0 k1 v w
      have hs : (do let t ← switchTarget ctx.dm b v
                    pure (match t with
                      | some l => .stmt env b (some l) (.switchBodyF :: k0)
                      | none => .out .normal k0) : Act State) m = .ok (s1, m1) := hs
      obtain ⟨t, m2, h1, h2⟩ := bind_ok hs
      cases h2
      obtain ⟨rfl, x, rfl, rfl, hcr⟩ := switch_ok hc.dm hko h1
      obtain ⟨rfl, -⟩ := hv.slim hn hch
      have htt : target (stmt .ilp32 chk b) x = target b x := by unfold target; rw [stmt_hasLabel, stmt_hasLabel]
      refine .same hr (t1 := match target b x with
          | some l => .stmt env' (stmt .ilp32 chk b) (some l) (.switchBodyF :: k1)
          | none => .out .normal k1) (.one ?_) ?_
      · show (do let t ← switchTarget ctx'.dm (stmt .ilp32 chk b) (.int kd x); pure _ : Act State) m' = _
        simp only [bind, StateT.bind, Except.bind]
        rw [hc.tc.dm, switchTarget_int, htt, stmt_caseLabels, ite_eq_left hcr]; rfl
      · cases ht : target b x with
        | none => exact .out rfl nofun hk
        | some l => exact .stmt (o := none) (tgt := some l) he ⟨hb, nofun, rfl⟩ (fun l' e => by
            cases e; exact ⟨(target_mem l ht).1, nofun⟩) (.switchBodyF hk)
  | switchW he hn hl hg hb hk =>
    cases h with
    | val hko hv =>
      rename_i env env' kd b k0 k1 v w
      have hs : (do let t ← switchTarget ctx.dm b v
                    pure (match t with
                      | some l => .stmt env b (some l) (.switchBodyF :: k0)
                      | none => .out .normal k0) : Act State) m = .ok (s1, m1) := hs
      obtain ⟨t, m2, h1, h2⟩ := bind_ok hs
      cases h2
      obtain ⟨rfl, x, rfl, rfl, hcr⟩ := switch_ok hc.dm hko h1
      have hcr' : ∀ c ∈ b.caseLabels, DataModel.ilp32.inRange kd c := fun c hc => by
        simpa using List.all_eq_true.1 hcr c hc
      obtain ⟨p, hp, hrun⟩ := sel_run (L := False) hc hl hg hn hcr' (IR.of hv) ⟨f, hr, .refl f _⟩
      rw [hp]
      obtain ⟨w1, m1', h3, rfl, f1, h4, h5⟩ := Thru.arg1 (env := env') hrun (.switchF env' (relabel b.caseLabels (stmt
          .ilp32 chk b)) :: k1)
      refine ⟨match (target b x).map (reLab b.caseLabels) with
          | some l => .stmt env' (relabel b.caseLabels (stmt .ilp32 chk b)) (some l) (.switchBodyF :: k1)
          | none => .out .normal k1, m1', f1, .inl (h3.then (.one ?_)), h4, h5, ?_⟩
      · show (do let t ← switchTarget ctx'.dm (relabel b.caseLabels (stmt .ilp32 chk b)) (.int .int _); pure _ : Act
            State) m1' = _
        simp only [bind, StateT.bind, Except.bind]
        rw [hc.tc.dm, switchTarget_int, target_relabel, ite_eq_left]
        · rfl
        rw [List.all_eq_true, relabel_caseLabels, stmt_caseLabels]
        intro c hc
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
        have := List.idxOf_lt_length_iff.2 hd
        rw [decide_eq_true_eq, inRange_int]; unfold inI32; omega
      · cases ht : target b x with
        | none => exact .out rfl nofun (hk.ext h5)
        | some l =>
          obtain ⟨h6, h7⟩ := target_mem l ht
          exact .stmt (o := some b.caseLabels) (tgt := some l) (he.at h5) ⟨hb, fun cs e c hc => by cases e; exact hc,
              rfl⟩ (fun l' e => by
            cases e; exact ⟨h6, fun cs e c hc => by cases e; exact h7 c hc⟩) (.switchBodyF (hk.ext h5))
  | catchF | seqF | whileF | doWhileF | forF | switchBodyF | blockF | retF => cases h

/-! ## A statement ends -/

omit hL in
theorem OutR.at {f f1 : AllocId → AllocId} {m m1 : Mem} (h : Ext f m f1 m1) {o o' : Outcome} (ho : OutR f
    m.allocs.length o o') :
    OutR f1 m1.allocs.length o o' := by
  cases o with
  | ret v =>
    cases v with
    | none => exact ho
    | some v => obtain ⟨w, rfl, hv⟩ := ho; exact ⟨w, rfl, hv.at h⟩
  | _ => exact ho

omit hL in
theorem unit_step {x : Act Unit} {t s1 : State} {m m1 : Mem} (h : (do x; pure t : Act State) m = .ok (s1, m1)) :
    x m = .ok ((), m1) ∧ s1 = t := by
  obtain ⟨u, m2, h1, h2⟩ := bind_ok h
  cases h2; exact ⟨h1, rfl⟩

omit hL in
/-- The end of a statement arrives at the first frame (§6.8). -/
theorem out_moved (hc : CtxR chk used gs ctx ctx') {f : AllocId → AllocId} {m m' m1 : Mem} (hr : RR f m m') {rv :
    Bool} {k k' : Cont}
    {o o' : Outcome} {s1 : State} (h : OutR f m.allocs.length o o') (hrv : ∀ v, o = .ret (some v) → rv = true) (hk :
        KK f m (.out rv) k k')
    (hs : step ctx (.out o k) m = .ok (s1, m1)) : Moved chk used gs ctx ctx' f (.out o k, m) (s1, m1) (.out o' k', m')
        := by
  cases hk with
  | fr hw => exact hw.elim
  | catchF he hst hk =>
    rename_i env env' s s' k0 k1
    cases o with
    | goto l =>
      obtain rfl := h
      have hs : (pure (if s.catches l then .stmt env s (some (.named l)) k0 else .out (.goto l) k0) : Act State) m =
          .ok (s1, m1) := hs
      cases hs
      refine .same hr (t1 := if s'.catches l then .stmt env' s' (some (.named l)) k1 else .out (.goto l) k1) (.one
          rfl) ?_
      rw [hst.eq, rl_catches]
      by_cases hl : s.catches l = true
      · simp only [hl, ite_true]
        have := StR.stmt (chk := chk) (used := used) (gs := gs) (ctx := ctx) (ctx' := ctx') (m' := m') (tgt := some
            (.named l)) he hst (fun l' e => by
          cases e; exact ⟨catches_hasLabel hl, nofun⟩) hk
        rw [Option.map_some, rlLab_named, hst.eq] at this
        exact this
      · simp only [hl, Bool.false_eq_true, ite_false]
        exact .out rfl nofun hk
    | ret v => cases v <;> (first | obtain rfl := h | obtain ⟨w, rfl, hv⟩ := h) <;> cases hs <;>
        first | exact .same hr (.one rfl) (.out rfl hrv hk) | exact .same hr (.one rfl) (.out ⟨w, rfl, hv⟩ hrv hk)
    | _ => obtain rfl := h; cases hs; exact .same hr (.one rfl) (.out rfl nofun hk)
  | seqF he hst hk =>
    cases o with
    | normal => obtain rfl := h; cases hs; exact .same hr (.one rfl) (.stmt (tgt := none) he hst none_lab hk)
    | ret v => cases v <;> (first | obtain rfl := h | obtain ⟨w, rfl, hv⟩ := h) <;> cases hs <;>
        first | exact .same hr (.one rfl) (.out rfl hrv hk) | exact .same hr (.one rfl) (.out ⟨w, rfl, hv⟩ hrv hk)
    | _ => obtain rfl := h; cases hs; exact .same hr (.one rfl) (.out rfl nofun hk)
  | whileF he hst hk =>
    cases o with
    | normal | cont => obtain rfl := h; cases hs; exact .same hr (.one rfl) (.stmt (tgt := none) he hst none_lab hk)
    | ret v => cases v <;> (first | obtain rfl := h | obtain ⟨w, rfl, hv⟩ := h) <;> cases hs <;>
        first | exact .same hr (.one rfl) (.out rfl hrv hk) | exact .same hr (.one rfl) (.out ⟨w, rfl, hv⟩ hrv hk)
    | _ => obtain rfl := h; cases hs; exact .same hr (.one rfl) (.out rfl nofun hk)
  | doWhileF he hst hk =>
    cases o with
    | normal | cont =>
      obtain rfl := h
      cases hs
      obtain ⟨b1, e1, hcd, hb⟩ := hst.doWhile
      cases e1
      refine .same hr ((Go.one rfl).trans (push_test hc hcd.use)) (.next tstW_ret (.doWhileCondF he hst
          hk) (.rv0 he hcd.exp))
    | ret v => cases v <;> (first | obtain rfl := h | obtain ⟨w, rfl, hv⟩ := h) <;> cases hs <;>
        first | exact .same hr (.one rfl) (.out rfl hrv hk) | exact .same hr (.one rfl) (.out ⟨w, rfl, hv⟩ hrv hk)
    | _ => obtain rfl := h; cases hs; exact .same hr (.one rfl) (.out rfl nofun hk)
  | forF he hst hk =>
    rename_i c st c' st' b b' k0 k1
    cases o with
    | normal | cont =>
      obtain rfl := h
      obtain ⟨b1, e1, -, hstp, hb⟩ := hst.for
      cases e1
      cases st with
      | none => cases hs; exact .same hr (.one rfl) (.stmt (tgt := none) he hst none_lab hk)
      | some e =>
        cases hs
        obtain ⟨h1, h2⟩ := hstp e rfl
        exact .same hr (.one rfl) (.next (by exact trivial) (.forStepF he hst hk) (.rv0 he (.unused h1 h2)))
    | ret v => cases v <;> (first | obtain rfl := h | obtain ⟨w, rfl, hv⟩ := h) <;> cases hs <;>
        first | exact .same hr (.one rfl) (.out rfl hrv hk) | exact .same hr (.one rfl) (.out ⟨w, rfl, hv⟩ hrv hk)
    | _ => obtain rfl := h; cases hs; exact .same hr (.one rfl) (.out rfl nofun hk)
  | switchBodyF hk =>
    cases o with
    | ret v => cases v <;> (first | obtain rfl := h | obtain ⟨w, rfl, hv⟩ := h) <;> cases hs <;>
        first | exact .same hr (.one rfl) (.out rfl hrv hk) | exact .same hr (.one rfl) (.out ⟨w, rfl, hv⟩ hrv hk)
    | _ => obtain rfl := h; cases hs; exact .same hr (.one rfl) (.out rfl nofun hk)
  | blockF hi hk =>
    obtain ⟨h1, rfl⟩ := unit_step hs
    cases h1
    obtain ⟨g1, g2⟩ := killAll_rel _ hr hi
    exact ⟨.out o' _, _, f, .inl (.one rfl), g1, g2, .out (h.at g2) hrv (hk.ext g2)⟩
  | retF hok hi hw hk =>
    rename_i fd ids W k0 k1
    obtain ⟨v, h1, rfl⟩ := act_step (x := leaveFun ctx fd ids o) (g := fun v => .retRv v k0) hs
    have ha : Allocs (ctx := ctx) (ctx' := ctx') f m ([], ids) m ([], ids.map f) m' :=
      ⟨⟨f, hr, .refl f m, rfl, trivial⟩, hi⟩
    obtain ⟨h2, h3⟩ := leaveFun_rel (L := False) hc hok ha (fun v e => by simpa using hrv v e) (.refl f m) rfl ⟨hr,
        .refl f m⟩ h h1
    obtain ⟨w, m1', h4, f1, h5, h6, h7⟩ := h3.out
    refine ⟨.retRv w k1, m1', f1, .inl (.one ?_), h6, h7, ?_⟩
    · simp only [step, bind, StateT.bind, Except.bind, h4]; rfl
    · cases W with
      | val κ => exact .next (by exact trivial) (hk.ext h7) (.ret (.val (hw v h2) h5))
      | drop => exact .next (by exact trivial) (hk.ext h7) (.ret .drop)
      | tst b c =>
        cases b with
        | false => exact .next (by exact trivial) (hk.ext h7) (.ret (.tstN (hw v h2) h5))
        | true => exact hw.elim
      | main =>
        cases hk with
        | nil =>
          have hw : fd.ret = I := hw
          rw [hw] at h2
          exact .fin h2.ko h5
        | fr hwm => exact hwm.elim
      | _ => exact hw.elim

/-! ## A statement starts -/

omit hL in
/-- A label is sought in a part of the statement. -/
theorem lab_part {o : Option (List Int)} {s a : Stmt} {l : Label}
    (ht : ∀ l', some l = some l' → s.hasLabel l' = true ∧ ∀ cs, o = some cs → ∀ c, l' = .caseOf c → c ∈ cs) (h :
        a.hasLabel l = true) :
    ∀ l', some l = some l' → a.hasLabel l' = true ∧ ∀ cs, o = some cs → ∀ c, l' = .caseOf c → c ∈ cs := by
  intro l' e; cases e; exact ⟨h, (ht l rfl).2⟩

omit hL in
/-- **The first step of a statement** (§6.8). -/
theorem stmt_moved (hc : CtxR chk used gs ctx ctx') {f : AllocId → AllocId} {m m' m1 : Mem} (hr : RR f m m') {rv : Bool}
    {o : Option (List Int)} {env env' : Env} {k k' : Cont} {s s' : Stmt} {tgt : Option Label} {s1 : State}
    (he : EnvR f m.allocs.length env env') (h : SR rv o s s')
    (ht : ∀ l, tgt = some l → s.hasLabel l = true ∧ ∀ cs, o = some cs → ∀ c, l = .caseOf c → c ∈ cs) (hk : KK f m
        (.out rv) k k')
    (hs : step ctx (.stmt env s tgt k) m = .ok (s1, m1)) :
    Moved chk used gs ctx ctx' f (.stmt env s tgt k, m) (s1, m1) (.stmt env' s' (tgt.map (rlLab o)) k', m') := by
  have h0 := h
  cases s with
  | skip | «break» | «continue» | goto l =>
    cases tgt with
    | some l => simpa [Stmt.hasLabel] using (ht l rfl).1
    | none =>
      cases hs
      obtain rfl := h.leaf fun cs => by simp [stmt, relabel]
      simp only [stmt]
      exact .same hr (.one rfl) (.out rfl nofun hk)
  | expr e =>
    cases tgt with
    | some l => simpa [Stmt.hasLabel] using (ht l rfl).1
    | none =>
      cases hs
      obtain rfl := h.leaf fun cs => by simp [stmt, relabel]
      obtain ⟨⟨h1, h2, h3⟩, -, -⟩ := h
      simp only [okS] at h1
      simp only [stmt, calleesS] at h2 ⊢
      simp only [gensS] at h3
      exact .same hr (.one rfl) (.next (by exact trivial) (.exprF hk) (.rv0 he (.unused ⟨unused_okE h1, h2, h3⟩ h1)))
  | «return» e =>
    cases tgt with
    | some l => simpa [Stmt.hasLabel] using (ht l rfl).1
    | none =>
      obtain rfl := h.leaf fun cs => by simp [stmt, relabel]
      cases e with
      | none =>
        cases hs
        simp only [stmt, Option.map_none]
        exact .same hr (.one rfl) (.out rfl nofun hk)
      | some e =>
        cases hs
        obtain ⟨⟨h1, h2, h3⟩, -, -⟩ := h
        simp only [okS, Bool.and_eq_true] at h1
        simp only [stmt, calleesS, Option.map_some] at h2 ⊢
        simp only [gensS] at h3
        obtain ⟨rfl, h1⟩ := h1
        exact .same hr (.one rfl) (.next (by exact trivial) (.returnF hk) (.rv0 he (.val ⟨h1, h2, h3⟩)))
  | uninit x t =>
    cases tgt with
    | some l => simpa [Stmt.hasLabel] using (ht l rfl).1
    | none =>
      obtain ⟨h1, rfl⟩ := unit_step hs
      obtain rfl := h.leaf fun cs => by simp [stmt, relabel]
      obtain ⟨u, m1', h2, f1, h3, h4⟩ := (uninitVar_rel (L := False) hc (by simpa [okS] using h.ok.ok) he hr h1).out
      refine ⟨.out .normal k', m1', f1, .inl (.one ?_), h3, h4, .out rfl nofun (hk.ext h4)⟩
      simp only [stmt, Option.map_none, step, bind, StateT.bind, Except.bind, h2]; rfl
  | seq a b =>
    obtain ⟨a', b', rfl, ha, hb⟩ := h.seq
    cases tgt with
    | none => cases hs; exact .same hr (.one rfl) (.stmt (tgt := none) he ha none_lab (.seqF he hb (.catchF he h0 hk)))
    | some l =>
      cases hs
      have hl2 := (ht l rfl).2
      have e : a'.hasLabel (rlLab o l) = a.hasLabel l := by rw [ha.eq]; exact rl_hasLabel hl2 a
      refine .same hr (t1 := if a'.hasLabel (rlLab o l) then .stmt env' a' (some (rlLab o l)) (.seqF env' b' ::
          .catchF env' (.seq a' b') :: k')
        else .stmt env' b' (some (rlLab o l)) (.catchF env' (.seq a' b') :: k')) (.one rfl) ?_
      rw [e]
      by_cases hl : a.hasLabel l = true
      · simp only [hl, ite_true]
        exact .stmt (tgt := some l) he ha (lab_part ht hl) (.seqF he hb (.catchF he h0 hk))
      · simp only [hl, Bool.false_eq_true, ite_false]
        exact .stmt (tgt := some l) he hb (lab_part ht (by simpa [Stmt.hasLabel, hl] using (ht l rfl).1)) (.catchF he
            h0 hk)
  | ite c a b =>
    obtain ⟨a', b', rfl, hcd, ha, hb⟩ := h.ite
    cases tgt with
    | none =>
      cases hs
      exact .same hr ((Go.one rfl).trans (push_test hc hcd.use)) (.next tstW_ret (.iteF he hcd.use ha hb
          (.catchF he h0 hk)) (.rv0 he hcd.exp))
    | some l =>
      cases hs
      have hl2 := (ht l rfl).2
      have e : a'.hasLabel (rlLab o l) = a.hasLabel l := by rw [ha.eq]; exact rl_hasLabel hl2 a
      refine .same hr (t1 := .stmt env' (if a'.hasLabel (rlLab o l) then a' else b') (some (rlLab o l))
        (.catchF env' (.ite (testE .ilp32 chk c) a' b') :: k')) (.one rfl) ?_
      rw [e]
      by_cases hl : a.hasLabel l = true
      · simp only [hl, ite_true]
        exact .stmt (tgt := some l) he ha (lab_part ht hl) (.catchF he h0 hk)
      · simp only [hl, Bool.false_eq_true, ite_false]
        exact .stmt (tgt := some l) he hb (lab_part ht (by simpa [Stmt.hasLabel, hl] using (ht l rfl).1)) (.catchF he
            h0 hk)
  | «while» c b =>
    obtain ⟨b', rfl, hcd, hb⟩ := h.while
    cases tgt with
    | none =>
      cases hs
      exact .same hr ((Go.one rfl).trans (push_test hc hcd.use)) (.next tstW_ret (.whileCondF he h0 hk)
          (.rv0 he hcd.exp))
    | some l =>
      cases hs
      exact .same hr (.one rfl) (.stmt (tgt := some l) he hb (lab_part ht (by simpa [Stmt.hasLabel] using (ht l
          rfl).1)) (.whileF he h0 hk))
  | doWhile b c =>
    obtain ⟨b', rfl, hcd, hb⟩ := h.doWhile
    have hs : (pure (.stmt env b tgt (.doWhileF env b c :: k)) : Act State) m = .ok (s1, m1) := by cases tgt
        <;> exact hs
    cases hs
    refine .same hr (.one (by cases tgt <;> rfl)) (.stmt he hb (fun l e => ?_) (.doWhileF he h0 hk))
    subst e
    exact lab_part ht (by simpa [Stmt.hasLabel] using (ht l rfl).1) l rfl
  | «for» c st b =>
    obtain ⟨b', rfl, hcd, hst, hb⟩ := h.for
    by_cases hcase : tgt = none ∧ ∃ c', c = some c'
    · obtain ⟨rfl, c', rfl⟩ := hcase
      cases hs
      exact .same hr ((Go.one rfl).trans (push_test hc (hcd _ rfl).use)) (.next tstW_ret (.forCondF he h0
          hk) (.rv0 he (hcd _ rfl).exp))
    · have hs : (pure (.stmt env b tgt (.forF env c st b :: k)) : Act State) m = .ok (s1, m1) := by
        cases tgt with
        | some l => cases c <;> exact hs
        | none => cases c with
          | none => exact hs
          | some c' => exact absurd ⟨rfl, c', rfl⟩ hcase
      cases hs
      refine .same hr (t1 := .stmt env' b' (tgt.map (rlLab o)) (.forF env' (c.map (testE .ilp32 chk)) (st.map fun e =>
          expr .ilp32 chk (unused .ilp32 e)) b' :: k'))
        (.one ?_) (.stmt he hb (fun l e => ?_) (.forF he h0 hk))
      · cases tgt with
        | some l => cases c <;> rfl
        | none => cases c with
          | none => rfl
          | some c' => exact absurd ⟨rfl, c', rfl⟩ hcase
      · subst e
        exact lab_part ht (by simpa [Stmt.hasLabel] using (ht l rfl).1) l rfl
  | block ds b =>
    obtain ⟨b', rfl, hds, hb⟩ := h.block
    have hs : (do let r ← allocObjects ctx env ds; pure (.stmt r.1 b tgt (.blockF r.2 :: k)) : Act State) m = .ok (s1,
        m1) := by
      cases tgt <;> exact hs
    obtain ⟨r, h1, rfl⟩ := act_step (x := allocObjects ctx env ds) (g := fun r => .stmt r.1 b tgt (.blockF r.2 :: k)) hs
    obtain ⟨r', m1', h2, h3⟩ := (allocObjects_rel (L := False) hc ds (env, []) (env', []) hr hds he rfl nofun h1).out
    obtain ⟨⟨f1, h4, h5, h6, h7⟩, h8⟩ := h3
    refine ⟨.stmt r'.1 b' (tgt.map (rlLab o)) (.blockF r'.2 :: k'), m1', f1, .inl (.one ?_), h4, h5, .stmt h7 hb
        (fun l e => ?_) ?_⟩
    · have e : ∀ t, step ctx' (.stmt env' (.block (ds.map fun d => (d.1, ty .ilp32 d.2)) b') t k') =
          (do let r ← allocObjects ctx' env' (ds.map fun d => (d.1, ty .ilp32 d.2)); pure (.stmt r.1 b' t (.blockF r.2
              :: k'))) := fun t => by
        cases t <;> rfl
      rw [e]
      have h2 : allocObjects ctx' env' (ds.map fun d => (d.1, ty .ilp32 d.2)) m' = .ok (r', m1') := h2
      simp only [bind, StateT.bind, Except.bind, h2]; rfl
    · subst e
      exact lab_part ht (by simpa [Stmt.hasLabel] using (ht l rfl).1) l rfl
    · rw [h6]; exact .blockF h8 (hk.ext h5)
  | labeled l b =>
    obtain ⟨b', rfl, hl, hb⟩ := h.labeled
    cases tgt with
    | none => cases hs; exact .same hr (.one rfl) (.stmt (tgt := none) he hb none_lab (.catchF he h0 hk))
    | some l' =>
      cases hs
      have hl2 := (ht l' rfl).2
      refine .same hr (t1 := .stmt env' b' (if rlLab o l == rlLab o l' then none else some (rlLab o l')) (.catchF env'
          (.labeled (rlLab o l) b') :: k'))
        (.one rfl) ?_
      rw [rlLab_beq hl hl2]
      by_cases hll : (l == l') = true
      · simp only [hll, ite_true]
        exact .stmt (tgt := none) he hb none_lab (.catchF he h0 hk)
      · simp only [hll, Bool.false_eq_true, ite_false]
        exact .stmt (tgt := some l') he hb (lab_part ht (by simpa [Stmt.hasLabel, hll] using (ht l' rfl).1)) (.catchF
            he h0 hk)
  | switch kd e b =>
    have hs' : s' = stmt .ilp32 chk (.switch kd e b) := h.leaf fun cs => by simp only [stmt]; split <;> simp only
        [relabel]
    subst hs'
    obtain ⟨⟨h1, h2, h3⟩, -, -⟩ := h
    simp only [okS, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨⟨hch, hke⟩, hlen⟩, hoe⟩, hob⟩ := h1
    simp only [gensS, List.mem_append] at h3
    by_cases hw : wide .ilp32 kd = true
    · simp only [stmt, hw, ite_true, calleesS, Gen.call, callees, calleesL, List.mem_append, relabel_callees] at h2 ⊢
      have hsel : Gen.sel b.caseLabels ∈ gs := h3 _ (.inl (.inl (by simp [hw])))
      have hbo : SOk chk used gs ctx rv b := ⟨hob, fun g h => h2 g (.inr h), fun g h => h3 g (.inr h)⟩
      cases tgt with
      | none =>
        cases hs
        obtain ⟨p, -, hp, -⟩ := (hc.gens _ hsel).1.ptr
        have hp : ctx'.funPtrs.lookup (Gen.sel b.caseLabels).name = some p := hp
        refine .same hr ?_ (.next (by exact trivial) (.switchW he hw hlen hsel hbo hk) (.rv0 he (.valK hke ⟨hoe, fun g
            h => h2 g (by simp [h]), fun g h => h3 g (.inl (.inr h))⟩)))
        rw [hp]
        exact (Go.one rfl).trans <| (Go.one rfl).go0.trans <| (Go.one (funcVal_step hp _ _ _)).go0.trans <| (Go.one
            rfl).go0.trans (Go.one rfl).go0
      | some l =>
        cases hs
        have hl0 := (ht l rfl).1
        obtain ⟨l', rfl⟩ : ∃ l', l = .named l' := by cases l <;> first | exact ⟨_, rfl⟩ | simp [Stmt.hasLabel] at hl0
        rw [Option.map_some, rlLab_named]
        have hl1 : b.hasLabel (.named l') = true := by simpa [Stmt.hasLabel] using hl0
        exact .same hr (.one rfl) (.stmt (o := some b.caseLabels) (tgt := some (.named l')) he ⟨hbo, fun cs e c hc =>
            by cases e; exact hc, rfl⟩
          (fun l e => by cases e; exact ⟨hl1, nofun⟩) (.switchBodyF hk))
    · have hw : wide .ilp32 kd = false := by simpa using hw
      simp only [stmt, hw, Bool.false_eq_true, ite_false, calleesS, List.mem_append] at h2 ⊢
      have hbo : SOk chk used gs ctx rv b := ⟨hob, fun g h => h2 g (.inr h), fun g h => h3 g (.inr h)⟩
      cases tgt with
      | none =>
        cases hs
        exact .same hr (.one rfl) (.next (by exact trivial) (.switchF he hke hw hch hbo hk) (.rv0 he (.valK hke ⟨hoe,
            fun g h => h2 g (.inl h), fun g h => h3 g (.inl (.inr h))⟩)))
      | some l =>
        cases hs
        have hl0 := (ht l rfl).1
        obtain ⟨l', rfl⟩ : ∃ l', l = .named l' := by cases l <;> first | exact ⟨_, rfl⟩ | simp [Stmt.hasLabel] at hl0
        rw [Option.map_some, rlLab_named]
        have hl1 : b.hasLabel (.named l') = true := by simpa [Stmt.hasLabel] using hl0
        exact .same hr (.one rfl) (.stmt (o := none) (tgt := some (.named l')) he ⟨hbo, nofun, rfl⟩
          (fun l e => by cases e; exact ⟨hl1, nofun⟩) (.switchBodyF hk))

/-! ## The simulation -/

/-- **A step of the core program is matched by the lowered one.** -/
theorem all_moved (hc : CtxR chk used gs ctx ctx') {f : AllocId → AllocId} {m m' m1 : Mem} (hr : RR f m m') {s t s1 :
    State}
    (h : ST f m m' s t) (hs : step ctx s m = .ok (s1, m1)) : Moved chk used gs ctx ctx' f (s, m) (s1, m1) (t, m') := by
  cases h with
  | fin => cases hs
  | next hw hk h =>
    cases h with
    | ret h => exact ret_moved hc hr h hk hs
    | mid _ h =>
      obtain ⟨t1, m1', f1, h1, h2, h3, h4⟩ := h.1 s1 m1 hs
      exact ⟨t1, m1', f1, .inl h1, h2, h3, .next hw (hk.ext h3) (.ret h4)⟩
    | hold h => exact (h.pushed hr hs).moved hw hk
    | rv0 he h => exact rv_moved hc hr he h hk hs
    | rv he h hf => exact rv_moved hc hr he h (.fr (by cases h <;> trivial) hw hf hk) hs
    | lv he h hlw hf =>
      exact (lv_push hc hr he h hlw hs).moved hlw.isRet (.fr hlw.isRet hw hf hk)
  | args he ha hk =>
    rename_i es ps k0 k1
    cases es with
    | nil => cases hs; exact .same hr (.one rfl) (.retArgs trivial (by cases ps <;> trivial) hk)
    | cons e es =>
      cases hs
      have h1 := ha.ok
      have h2 := ha.use
      have h3 := ha.gen
      simp only [okEs, Bool.and_eq_true] at h1
      simp only [exprs, calleesL, List.mem_append] at h2 ⊢
      simp only [gensEs, List.mem_append] at h3
      exact .same hr (.one rfl) (.next (by exact trivial) (.arg1 he ha hk) (.rv0 he (.val ⟨h1.1, fun g h => h2 g (.inl
          h), fun g h => h3 g (.inl h)⟩)))
  | retArgs hv hf hk =>
    cases hk with
    | fr hw => exact hw.elim
    | call2 hw hfv hk => cases hs; exact .same hr (.one rfl) (.call hw hfv hv hf hk)
    | arg2 hv1 hf1 hk => cases hs; exact .same hr (.one rfl) (.retArgs ⟨hv1, hv⟩ (hf1 _ hf) hk)
  | call hw hfv hv hf hk =>
    rename_i fty ps fv fw vs ws W k0 k1
    obtain ⟨r, h1, rfl⟩ := act_step (x := enterFun ctx fty fv vs) (g := fun r => .stmt r.2.1 r.1.body none (.retF r.1 r.2.2 :: k0)) hs
    obtain ⟨h2, hok, hu, hg, h3⟩ := enterFun_rel (L := False) hc hw.ty (fun r ps' va e => by rw [(hw.ret r ps' va e).2]; exact hf)
      hr hfv hv h1
    obtain ⟨⟨fd', env', ids'⟩, m1', h4, h5, h6⟩ := h3.out
    simp only at h5
    subst h5
    obtain ⟨⟨f1, h7, h8, h9, h10⟩, h11⟩ := h6
    simp only at h9 h10
    subst h9
    have hrw : RetW r.1.ret W := by
      cases hfe : fty with
      | function r' ps' va =>
        rw [hfe] at h2
        exact .same (callable_ret h2) (hw.ret _ _ _ hfe).1
      | _ => rw [hfe] at h2; simp [Fun.type, callable] at h2
    have hs : okS .ilp32 ctx.tenv (r.1.ret != .void) r.1.body = true := by
      simp only [okFn, Bool.and_eq_true] at hok; exact hok.1.2
    refine ⟨.stmt env' (stmt .ilp32 chk r.1.body) none (.retF (fn .ilp32 chk r.1) (r.2.2.map f1) :: k1), m1', f1, .inl
        (.one ?_), h7, h8,
      .stmt (o := none) (tgt := none) h10 ⟨⟨hs, hu, hg⟩, nofun, rfl⟩ none_lab (.retF hok h11 hrw
          (hk.ext h8))⟩
    simp only [step, bind, StateT.bind, Except.bind, h4]; rfl
  | stmt he h ht hk => exact stmt_moved hc hr he h ht hk hs
  | out h hrv hk => exact out_moved hc hr h hrv hk hs

omit hL in
/-- **Where the core program traps, the lowered one does**, with the same events. -/
theorem all_traps {f : AllocId → AllocId} {m m' : Mem} (hr : RR f m m') {s t : State} (h : ST f m m' s t) (hchk : chk
    = true)
    (hs : TrapSt ctx.dm s) : Traps ctx' (t, m') m.events := by
  obtain ⟨v, φ, k, rfl, ht⟩ := hs
  cases h with
  | next hw hk h =>
    generalize hs : State.retRv v (φ :: k) = s at h
    cases h with
    | ret h =>
      cases h with
      | val hko hv =>
        cases hs
        cases hk with
        | fr _ _ hf hk => exact (hf f m m' k _ _ _ (.refl f m) hr (.val hko hv)).2 hchk ⟨_, _, _, rfl, ht⟩
        | _ => revert ht; exact noTrap (by cases v <;> rfl)
      | drop =>
        cases hs
        cases hk with
        | fr _ _ hf hk => exact (hf f m m' k _ _ _ (.refl f m) hr .drop).2 hchk ⟨_, _, _, rfl, ht⟩
        | _ => revert ht; exact noTrap (by cases v <;> rfl)
      | @tst c _ _ _ h =>
        cases hs
        generalize hW : Wait.tst true c = W0 at hk
        cases hk with
        | fr _ _ hf hk => subst hW; exact (hf f m m' k _ _ _ (.refl f m) hr (.tst h)).2 hchk ⟨_, _, _, rfl, ht⟩
        | _ => revert ht; exact noTrap rfl
      | @tstN c _ _ hko hv =>
        cases hs
        generalize hW : Wait.tst false c = W0 at hk
        cases hk with
        | fr _ _ hf hk => subst hW; exact (hf f m m' k _ _ _ (.refl f m) hr (.tstN hko hv)).2 hchk ⟨_, _, _, rfl, ht⟩
        | _ => revert ht; exact noTrap (by cases v <;> rfl)
      | _ => cases hs
    | mid _ h => subst hs; exact h.2 hchk ⟨_, _, _, rfl, ht⟩
    | hold h => subst hs; cases h with | mk _ h _ _ => exact absurd ⟨_, _, _, rfl, ht⟩ (h hchk)
    | _ => cases hs

omit hL in
/-- The continuation of the lowered program is empty only at the end. -/
theorem CR.ne {f : AllocId → AllocId} {m : Mem} {W : Wait} {k k' : Cont} (h : KK f m W k k') (hW : W ≠ .main) : k ≠ []
    ∧ k' ≠ [] := by
  induction h with
  | nil => exact absurd rfl hW
  | fr _ hw' _ _ ih =>
    obtain ⟨-, h2⟩ := ih (by rintro rfl; exact hw')
    exact ⟨nofun, fun e => h2 (List.append_eq_nil_iff.1 e).2⟩
  | _ => exact ⟨nofun, by simp⟩

omit hL in
theorem final_none {c : Ctx Stmt} {s : State} {m : Mem} (h : ∀ v, s ≠ .retRv v []) : (cLTS c).final (s, m) = none := by
  cases s with
  | retRv v k => cases k with
    | nil => exact absurd rfl (h v)
    | cons f k => rfl
  | _ => rfl

omit hL in
theorem ret_inj {v w : Value} {k k' : Cont} (h : State.retRv v k = .retRv w k') : k = k' := by cases h; rfl

omit hL in
/-- At its end the machine goes nowhere. -/
theorem go_end {c : Ctx Stmt} {w : Value} {m : Mem} {b : State × Mem} (h : Go c (.retRv w [], m) b) : b = (.retRv w
    [], m) := by
  obtain ⟨n, h⟩ := h
  cases hf : (cLTS c).final (.retRv w [], m) with
  | some x => rw [LTS.run_final hf] at h; exact (Except.ok.inj h).symm
  | none =>
    have hs : ∃ e, (cLTS c).step (.retRv w [], m) = .error e := ⟨_, rfl⟩
    obtain ⟨e, hs⟩ := hs
    have h' : (cLTS c).run (n + 1) (.retRv w [], m) = .error e := by simp [LTS.run, hf, hs]
    rw [h'] at h; cases h

omit hL in
/-- Before the end neither program is at an end. -/
theorem next_ne {f : AllocId → AllocId} {m m' : Mem} {s t : State} (h : ST f m m' s t) :
    (∃ v w, s = .retRv v [] ∧ t = .retRv w [] ∧ KO (some .int) v ∧ VR f m.allocs.length v w) ∨
      ((∀ v, s ≠ .retRv v []) ∧ ((∃ s1 m1, step ctx s m = .ok (s1, m1)) → ∀ w, t ≠ .retRv w [])) := by
  cases h with
  | fin h hv => exact .inl ⟨_, _, rfl, rfl, h, hv⟩
  | next hw hk h =>
    obtain ⟨h1, h2⟩ := hk.ne (by rintro rfl; exact hw)
    cases h with
    | ret h =>
      cases h with
      | val | drop | tst | tstN => exact .inr ⟨fun v e => h1 (ret_inj e), fun _ w e => h2 (ret_inj e)⟩
      | _ => exact .inr ⟨nofun, fun _ => nofun⟩
    | mid hs h =>
      obtain ⟨v, φ, rfl⟩ := hs
      refine .inr ⟨nofun, fun ⟨s1, m1, hs⟩ w e => ?_⟩
      -- from there the lowered program goes on
      obtain ⟨t1, m1', f1, h3, -, -, h4⟩ := h.1 s1 m1 hs
      subst e
      cases go_end h3
      cases h4 <;> exact h2 rfl
    | hold h => cases h with | mk h _ _ _ => exact .inr ⟨h, fun _ => nofun⟩
    | _ => exact .inr ⟨nofun, fun _ => nofun⟩
  | _ => exact .inr ⟨nofun, fun _ => nofun⟩

/-- **The simulation on the C machine** (§5.1.2.3p6): of the core program by the lowered one, with checks or without. -/
def machSim (hc : CtxR chk used gs ctx ctx') : FwdSim (cLTS ctx) (cLTS ctx') where
  R := Rel chk used gs ctx ctx'
  measure := msr
  final := by
    rintro ⟨s, m⟩ ⟨t, m'⟩ (⟨f, hr, h⟩ | ⟨x, h1, h2, -⟩) hfin
    · rcases next_ne h with ⟨v, w, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
      · simp only at h1 h2
        subst h1 h2
        cases v with
        | int k x => cases h3; rw [(h4.slim rfl rfl).1]; rfl
        | _ => rcases hfin with h | ⟨_, h⟩ <;> cases h
      · rw [final_none h1] at hfin
        obtain ⟨a', h3⟩ := hfin.resolve_left nofun
        rw [final_none h1, final_none (h2 ⟨a'.1, a'.2, h3⟩)]
    · simp only at h1 h2; subst h1 h2; rfl
  events := by
    rintro ⟨s, m⟩ ⟨t, m'⟩ (⟨f, hr, -⟩ | ⟨x, -, -, h⟩)
    · exact congrArg List.reverse hr.mr.events
    · exact congrArg List.reverse h
  step := by
    rintro ⟨s, m⟩ ⟨t, m'⟩ ⟨s1, m1⟩ (⟨f, hr, h⟩ | ⟨x, h1, -, -⟩) hf hs
    · obtain ⟨t1, m1', f1, h1, h2, -, h3⟩ := all_moved hc hr h hs
      rcases h1 with ⟨n, h1⟩ | ⟨h1, h4⟩
      · exact .inl ⟨n, _, h1, .inl ⟨f1, h2, h3⟩⟩
      · cases h1; exact .inr ⟨h4, .inl ⟨f1, h2, h3⟩⟩
    · simp only at h1; subst h1; cases hf

/-! ## With checks at run time -/

omit hL in
/-- Where the machine traps, its step fails: the operator is undefined. -/
theorem trap_fails {c : Ctx Stmt} (hd : c.dm = .ilp32) {s : State} (h : TrapSt c.dm s) (m : Mem) :
    ∃ e, step c s m = .error e ∧ cTrap c (s, m) e = some (cTrapped m) := by
  obtain ⟨v, φ, k, rfl, ht⟩ := h
  cases hs : step c (.retRv v (φ :: k)) m with
  | error e => exact ⟨e, rfl, by unfold cTrap; simp only [ht, ite_true]⟩
  | ok r =>
    exfalso
    cases φ with
    | unopF op ik =>
      cases op with
      | bnot => cases ht
      | neg =>
        obtain ⟨a, h1, -⟩ := act_step (x := unopVal c .neg ik v) (g := fun v => .retRv v k) (s1 := r.1) (m1 := r.2) hs
        unfold unopVal at h1
        obtain ⟨x, m2, h2, h3⟩ := bind_ok h1
        obtain ⟨rfl, rfl⟩ := asIntOf_ok h2
        have ht : (decide (ik = ik) && !(c.dm.neg ik x).isOk) = true := ht
        cases hn : c.dm.neg ik x with
        | ok z => rw [hn] at ht; simp [Except.isOk, Except.toBool] at ht
        | error e => simp only [hn, liftUB, bind, StateT.bind, Except.bind] at h3; cases h3
    | binop2F op ik x =>
      obtain ⟨a, h1, -⟩ := act_step (x := binopVal c op ik x v) (g := fun v => .retRv v k) (s1 := r.1) (m1 := r.2) hs
      obtain ⟨-, k', b, z, rfl, -, h2, -⟩ := binopVal_ok h1
      have ht : ((op.isShift || decide (k' = ik)) && !(c.dm.arith op ik x b).isOk) = true := ht
      rw [h2] at ht; simp [Except.isOk, Except.toBool] at ht
    | assignOp3F lk op ck post p old =>
      obtain ⟨a, h1, -⟩ := act_step (x := assignOpVal c lk op ck post p old v) (g := fun v => .retRv v k) (s1 := r.1)
          (m1 := r.2) hs
      obtain ⟨k0, y, o, z, h2, h3, h4⟩ := asg_int hd h1
      obtain ⟨o', _, _, h5, h6, -, h7⟩ := asg_trap.1 ht
      rw [h2] at h6; cases h6
      rw [hd, h3] at h5; cases h5
      rw [hd, h4] at h7; exact h7 rfl
    | _ => cases v <;> cases ht

/-- **The simulation with checks at run time** (`safecc.Compiler.cChecked`): where the core program ends because an
operator is undefined on its operands, the lowered one ends too, with the same status and events. -/
def checkedSim [hL : Spare False {} used gs ctx ctx'] (hc : CtxR true used gs ctx ctx') : FwdSim (cChecked ctx)
    (cChecked ctx') :=
  (machSim hc).withTraps (cTrap ctx) (cTrap ctx') (by
    rintro ⟨s, m⟩ ⟨t, m'⟩ e a' hab hf hs ht
    have hts : TrapSt ctx.dm s ∧ a' = cTrapped m := by
      cases s with
      | retRv v k =>
        cases k with
        | nil => cases ht
        | cons φ k =>
          have ht : (if frameTraps ctx.dm v φ = true then some (cTrapped m) else none) = some a' := ht
          split at ht
          · rename_i h; cases ht; exact ⟨⟨_, _, _, rfl, h⟩, rfl⟩
          · cases ht
      | _ => cases ht
    obtain ⟨hts, rfl⟩ := hts
    rcases hab with ⟨f, hr, h⟩ | ⟨x, h1, -, -⟩
    · obtain ⟨⟨t1, m1⟩, ⟨n, h1⟩, h2, h3⟩ := all_traps hr h rfl hts
      obtain ⟨e', h4, h5⟩ := trap_fails hc.tc.dm h2 m1
      refine ⟨n, (t1, m1), e', cTrapped m1, h1, final_none fun v => ?_, h4, h5, .inr ⟨trapStatus, rfl, rfl, h3⟩⟩
      obtain ⟨v', φ, k, h6, -⟩ := h2
      simp only at h6
      rw [h6]; nofun
    · simp only at h1
      obtain ⟨v, φ, k, h2, -⟩ := hts
      rw [h1] at h2; cases h2)

end

end safecc.Front.Wide
