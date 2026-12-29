-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.MachTrap

/-!
# The simulation on the C machine: expressions

What each frame that waits for a value or a place does in the two programs
(`Ok0`, `Ok1`), and the first step of each expression (`rv_push`, `lv_push`).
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
local notation "PM" => PostM (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PV" => PostV (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "O0" => Ok0 chk used gs ctx ctx'
local notation "O1" => Ok1 chk used gs ctx ctx'

/-! ## Monotonicity -/

omit hL in
theorem FOk.mono {Nx Nx' : (AllocId → AllocId) → Mem → Mem → Cont → Cont → Wait → State → State → Prop}
    (h : ∀ {f m m' k k' W s t}, Nx f m m' k k' W s t → Nx' f m m' k k' W s t) {f0 : AllocId → AllocId} {m0 : Mem}
    {φ : Frame} {fs : List Frame} {W1 W : Wait} (hf : FOk chk ctx ctx' Nx f0 m0 φ fs W1 W) :
    FOk chk ctx ctx' Nx' f0 m0 φ fs W1 W := fun f m m' k k' s t h1 h2 h3 =>
  ⟨fun s1 m1 h4 => let ⟨t1, m1', f1, h5, h6, h7, h8⟩ := (hf f m m' k k' s t h1 h2 h3).1 s1 m1 h4
    ⟨t1, m1', f1, h5, h6, h7, h h8⟩, (hf f m m' k k' s t h1 h2 h3).2⟩

omit hL in
theorem Next.mono {Ok Ok' : FrameP} (h : ∀ {f m φ fs W1 W}, Ok f m φ fs W1 W → Ok' f m φ fs W1 W)
    {f : AllocId → AllocId} {m m' : Mem} {k k' : Cont} {W : Wait} {s t : State}
    (hn : Next chk used gs ctx ctx' Ok f m m' k k' W s t) : Next chk used gs ctx ctx' Ok' f m m' k k' W s t := by
  cases hn with
  | ret h => exact .ret h
  | mid hs h => exact .mid hs h
  | hold h => exact .hold h
  | rv0 he h => exact .rv0 he h
  | rv he h1 hf => exact .rv he h1 (h hf)
  | lv he h1 hw hf => exact .lv he h1 hw (h hf)

omit hL in
theorem Ok0.one {f : AllocId → AllocId} {m : Mem} {φ : Frame} {fs : List Frame} {W1 W : Wait}
    (h : O0 f m φ fs W1 W) : O1 f m φ fs W1 W := FOk.mono (fun h => h.mono fun h => h.elim) h

omit hL in
theorem FOk.ext {Nx : (AllocId → AllocId) → Mem → Mem → Cont → Cont → Wait → State → State → Prop}
    {f0 f1 : AllocId → AllocId} {m0 m1 : Mem} {φ : Frame} {fs : List Frame} {W1 W : Wait}
    (hf : FOk chk ctx ctx' Nx f0 m0 φ fs W1 W) (h : Ext f0 m0 f1 m1) : FOk chk ctx ctx' Nx f1 m1 φ fs W1 W :=
  fun f m m' k k' s t h1 => hf f m m' k k' s t (h.trans h1)

/-! ## Frames after which there is a value -/

/-- The wait of the continuation below an expression of the kind `κ`. -/
inductive WK (κ : Option IntKind) : Wait → Prop where
  | val : WK κ (.val κ)
  | drop : WK κ .drop
  | tst {c : Expr} (h : κ = kindOf c) : WK κ (.tst false c)

omit hL in
theorem WK.ret {κ : Option IntKind} {W : Wait} (h : WK κ W) {f : AllocId → AllocId} {n : Nat} {k k' : Cont} {v w :
    Value}
    (hk : KO κ v) (hv : VR f n v w) : RetR f n k k' W (.retRv v k) (.retRv w k') := by
  cases h with
  | val => exact .val hk hv
  | drop => exact .drop
  | tst h => subst h; exact .tstN hk hv

omit hL in
/-- An action gives the next state. -/
theorem act_step {α : Type} {x : Act α} {g : α → State} {m m1 : Mem} {s1 : State}
    (h : (do return g (← x) : Act State) m = .ok (s1, m1)) : ∃ a, x m = .ok (a, m1) ∧ s1 = g a := by
  obtain ⟨a, m2, h1, h2⟩ := bind_ok h
  cases h2
  exact ⟨a, h1, rfl⟩

omit hL in
theorem Go0.go {c : Ctx Stmt} {a b : State × Mem} (h : Go0 c a b) (hne : a ≠ b) : Go c a b := by
  obtain ⟨n, h⟩ := h
  cases n with
  | zero => cases h; exact absurd rfl hne
  | succ n => exact ⟨n, h⟩

omit hL in
theorem Thru.go {c : Ctx Stmt} {fs : List Frame} (hne : fs ≠ []) {w : Value} {m : Mem} {P : Value → Mem → Prop}
    (h : Thru c fs w m P) (k : Cont) : ∃ w' m', Go c (.retRv w (fs ++ k), m) (.retRv w' k, m') ∧ P w' m' := by
  obtain ⟨w', m', h1, h2⟩ := h k
  refine ⟨w', m', h1.go fun e => ?_, h2⟩
  injection e with e _
  injection e with _ e
  have := congrArg List.length e
  rw [List.length_append] at this
  exact hne (List.eq_nil_of_length_eq_zero (by omega))

omit hL in
/-- A frame that turns a value into another one, by the action `x`. -/
theorem ok0_act {f0 : AllocId → AllocId} {m0 : Mem} {φ : Frame} {fs : List Frame} {κ κ2 : Option IntKind} {W : Wait}
    (hW : WK κ2 W) (hne : fs ≠ []) {x : Value → Act Value}
    (hs : ∀ v k, step ctx (.retRv v (φ :: k)) = (do return .retRv (← x v) k))
    (h : ∀ {f m m' v w r m1}, Ext f0 m0 f m → RR f m m' → VR f m.allocs.length v w → KO κ v → x v m = .ok (r, m1) →
      KO κ2 r ∧ Thru ctx' fs w m' (PV f m m1 r))
    (ht : ∀ {f m m' v w}, Ext f0 m0 f m → RR f m m' → VR f m.allocs.length v w → KO κ v → chk = true →
      frameTraps ctx.dm v φ = true → ∀ k', Traps ctx' (.retRv w (fs ++ k'), m') m.events) :
    O0 f0 m0 φ fs (.val κ) W := by
  intro f m m' k k' s t h1 h2 h3
  cases h3 with
  | val hk hv =>
    refine ⟨fun s1 m1 h4 => ?_, fun hc ⟨v', φ', k2, e, hf⟩ => ?_⟩
    · rw [hs] at h4
      obtain ⟨r, h5, rfl⟩ := act_step h4
      obtain ⟨h6, h7⟩ := h h1 h2 hv hk h5
      obtain ⟨w', m1', h8, f1, h9, h10, h11⟩ := h7.go hne k'
      exact ⟨_, m1', f1, .inl h8, h10, h11, .ret (hW.ret h6 h9)⟩
    · cases e
      exact ht h1 h2 hv hk hc hf k'

omit hL in
/-- No trap at a frame that applies no arithmetic operator. -/
theorem noTrap {P : Prop} {b : Bool} (h : b = false) : b = true → P := fun h' => by rw [h] at h'; cases h'

/-- A condition and what it is in the lowered program: its value, or the word of `tstE`. -/
def TV (chk : Bool) (c : Expr) (f : AllocId → AllocId) (n : Nat) (v w : Value) : Prop :=
  if fastE .ilp32 chk c then ∃ (κ : IntKind) (x : Int) (y : Nat), v = .int κ x ∧ w = .int .uint y ∧ (y = 0 ↔ x = 0)
  else KO (kindOf c) v ∧ VR f n v w

omit hL in
theorem tst_ret {c : Expr} {f : AllocId → AllocId} {n : Nat} {k k' : Cont} {s t : State}
    (h : RetR f n k k' (tstW chk c) s t) : ∃ v w, s = .retRv v k ∧ t = .retRv w k' ∧ TV chk c f n v w := by
  unfold tstW at h
  unfold TV
  cases hf : fastE .ilp32 chk c with
  | true =>
    rw [hf] at h
    cases h with
    | tst h => exact ⟨_, _, rfl, rfl, _, _, _, rfl, rfl, h⟩
  | false =>
    rw [hf] at h
    cases h with
    | tstN hk hv => exact ⟨_, _, rfl, rfl, hk, hv⟩

/-- The frames of a condition give a value that is 0 if the condition is. -/
theorem thru_test (hc : CtxR chk used gs ctx ctx') {env : Env} {c : Expr} {v w : Value} {b : Bool} {f : AllocId → AllocId}
    {m m' m2 : Mem} (h : TV chk c f m.allocs.length v w) (hr : RR f m m') (ht : truth v m = .ok (b, m2))
    (hu : ∀ g ∈ callees (testE .ilp32 chk c), g ∈ used) :
    m2 = m ∧ Thru ctx' (tstFr chk ctx' env c) w m' fun w' m1' => truth w' m1' = .ok (b, m1') ∧ PM f m m m1' := by
  unfold testE tstE at hu
  unfold TV at h
  unfold tstFr
  by_cases hf : fastE .ilp32 chk c = true
  · rw [ite_eq_left hf] at h ⊢
    obtain ⟨κ, x, y, rfl, rfl, h⟩ := h
    cases ht
    refine ⟨rfl, .nil ⟨?_, .refl hr⟩⟩
    show (.ok (((y : Int) != 0), m') : Except Fault (Bool × Mem)) = _
    congr 2
    by_cases h0 : x = 0
    · rw [h.2 h0, h0]; rfl
    · have := mt h.1 h0
      rw [bne_iff_ne.2 h0]; exact bne_iff_ne.2 (by omega)
  · rw [ite_eq_right hf] at h ⊢ hu
    exact thru_scalar hc (ko_iff.1 h.1) ht hu ⟨f, h.2, hr, .refl f _⟩

/-- A frame that turns a condition into a value, by the action `x`. -/
theorem ok0_tst {f0 : AllocId → AllocId} {m0 : Mem} {φ : Frame} {fs : List Frame} {c : Expr} {κ2 : Option IntKind} {W : Wait}
    (hW : WK κ2 W) (hne : fs ≠ []) {x : Value → Act Value}
    (hs : ∀ v k, step ctx (.retRv v (φ :: k)) = (do return .retRv (← x v) k))
    (h : ∀ {f m m' v w r m1}, RR f m m' → TV chk c f m.allocs.length v w → x v m = .ok (r, m1) →
      KO κ2 r ∧ Thru ctx' fs w m' (PV f m m1 r))
    (ht : ∀ v, frameTraps ctx.dm v φ = false) : O0 f0 m0 φ fs (tstW chk c) W := by
  intro f m m' k k' s t h1 h2 h3
  obtain ⟨v, w, rfl, rfl, htv⟩ := tst_ret h3
  refine ⟨fun s1 m1 h4 => ?_, fun hc ⟨v', φ', k2, e, hf⟩ => by cases e; rw [ht] at hf; cases hf⟩
  rw [hs] at h4
  obtain ⟨r, h5, rfl⟩ := act_step h4
  obtain ⟨h6, h7⟩ := h h2 htv h5
  obtain ⟨w', m1', h8, f1, h9, h10, h11⟩ := h7.go hne k'
  exact ⟨_, m1', f1, .inl h8, h10, h11, .ret (hW.ret h6 h9)⟩

/-- `!` (§6.5.3.3p5). -/
theorem ok_lnot (hc : CtxR chk used gs ctx ctx') {f : AllocId → AllocId} {m : Mem} {env : Env} {e : Expr} {W : Wait}
    (hW : WK (some .int) W) (hu : ∀ g ∈ callees (testE .ilp32 chk e), g ∈ used) :
    O0 f m .lnotF (tstFr chk ctx' env e ++ [.lnotF]) (tstW chk e) W :=
  ok0_tst hW (by simp) (x := lnotVal) (fun _ _ => rfl) (fun {f m m' v w r m1} h2 h3 h5 => by
    unfold lnotVal at h5
    obtain ⟨b, m2, h6, h7⟩ := bind_ok h5
    cases h7
    obtain ⟨rfl, h8⟩ := thru_test (env := env) hc h3 h2 h6 hu
    refine ⟨rfl, h8.append fun w' m1' ⟨k1, f1, k2, k3⟩ => .act (fun _ => rfl) (.ok (a := intVal (!b)) (m' := m1') ?_
      ⟨f1, intVal_VR _, k2, k3⟩)⟩
    unfold lnotVal
    simp only [bind, StateT.bind, Except.bind, k1]; rfl) fun v => by cases v <;> rfl

/-- The conversion of the right operand of `&&` and `||` to 0 or 1 (§6.5.13p3, §6.5.14p3). -/
theorem ok_truth (hc : CtxR chk used gs ctx ctx') {f : AllocId → AllocId} {m : Mem} {env : Env} {e : Expr} {W : Wait}
    (hW : WK (some .int) W) (hu : ∀ g ∈ callees (testE .ilp32 chk e), g ∈ used) :
    O0 f m .truthF (tstFr chk ctx' env e ++ [.truthF]) (tstW chk e) W :=
  ok0_tst hW (by simp) (x := truthVal) (fun _ _ => rfl) (fun {f m m' v w r m1} h2 h3 h5 => by
    obtain ⟨b, h6, rfl⟩ := truthVal_ok h5
    obtain ⟨rfl, h8⟩ := thru_test (env := env) hc h3 h2 h6 hu
    refine ⟨rfl, h8.append fun w' m1' ⟨k1, f1, k2, k3⟩ => .act (fun _ => rfl) (.ok (a := intVal b) (m' := m1') ?_
      ⟨f1, intVal_VR _, k2, k3⟩)⟩
    unfold truthVal
    simp only [bind, StateT.bind, Except.bind, k1]; rfl) fun v => by cases v <;> rfl

/-! ## Conversions -/

omit hL in
theorem castFr_nil {env : Env} {s d : CType} (h : castFr ctx' env s d = []) :
    ∃ ks kd, s = .int ks ∧ d = .int kd ∧ wide .ilp32 ks = true ∧ wide .ilp32 kd = true := by
  unfold castFr at h
  split at h
  · cases h
  · rename_i ks kd
    by_cases h1 : wide .ilp32 ks = true <;> by_cases h2 : wide .ilp32 kd = true
    · exact ⟨ks, kd, rfl, rfl, h1, h2⟩
    all_goals
      simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true] at h
      repeat' split at h
      all_goals simp [cf1, arg1] at h
  · split at h <;> simp [cf1, arg1] at h
  · repeat' split at h
    all_goals simp at h
  · cases h

/-- **A conversion** (§6.3.1.2, §6.3.1.3, §6.3.2.2, §6.3.2.3). Between kinds of 64 bits the lowered program does
    nothing. -/
theorem ok_cast (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {env : Env} {s d : CType} {e e' :
    Expr}
    {W : Wait} (hs : srcOk s d e = true) (hd : tyOk d = true) (hW : WK (kindOf (.cast s d e)) W)
    (hu : ∀ g ∈ callees (castE .ilp32 s d e'), g ∈ used) :
    O0 f0 m0 (.castF d) (castFr ctx' env s d) (.val (kindOf e)) W := by
  by_cases hne : castFr ctx' env s d = []
  · obtain ⟨ks, kd, rfl, rfl, hks, hkd⟩ := castFr_nil hne
    rw [hne]
    intro f m m' k k' s t h1 h2 h3
    cases h3 with
    | val hk hv =>
      refine ⟨fun s1 m1 h4 => ?_, fun _ ⟨v', φ', k2, e, hf⟩ => by cases e; cases hf⟩
      obtain ⟨r, h5, rfl⟩ := act_step (x := castVal ctx (.int kd) _) (g := fun r => .retRv r k) h4
      have hse : kindOf e = some ks := by simpa [srcOk] using hs
      rename_i v w
      rw [hse] at hk
      cases v with
      | int k0 x =>
        cases hk
        rw [castVal_int, hc.dm] at h5; cases h5
        refine ⟨_, m', f, .inr ⟨rfl, Nat.lt_succ_self _⟩, h2, .refl f _, .ret (hW.ret rfl ?_)⟩
        refine .ofWide hkd (conv_range kd x) ?_
        rw [rep_convert (wide_iff.1 hkd)]; exact (hv.wide hks).1
      | byte k0 x tg =>
        obtain ⟨h6, h7⟩ := hk
        cases h6
        rw [isChar_wide h7] at hks; cases hks
      | missing => cases kd <;> cases h5
      | _ => cases hk
  · refine ok0_act hW hne (x := castVal ctx d) (fun _ _ => rfl) (fun {f m m' v w r m1} _ h2 h3 h4 h5 => ?_)
      fun _ _ _ _ _ => noTrap (by cases ‹Value› <;> rfl)
    obtain ⟨h6, h7⟩ := thru_castE (env := env) hc hs hd (ko_iff.1 h4) h5 hu ⟨f, h3, h2, .refl f _⟩
    exact ⟨ko_iff.2 h6, h7⟩

/-! ## Operators -/

omit hL in
theorem not_ok_iff {α : Type} {x : Except UB α} : (!x.isOk) = true ↔ ¬ x.isOk = true := by cases x <;> simp
    [Except.isOk, Except.toBool]

omit hL in
theorem Thru.toTraps {c : Ctx Stmt} {fs fs' : List Frame} {w : Value} {m : Mem} {P : Value → Mem → Prop} {evs : List
    Event}
    (h : Thru c fs w m P) (k : Cont) (h' : ∀ w' m', P w' m' → Traps c (.retRv w' (fs' ++ k), m') evs) :
    Traps c (.retRv w ((fs ++ fs') ++ k), m) evs := by
  obtain ⟨w', m', h1, h2⟩ := h (fs' ++ k)
  rw [List.append_assoc]
  exact h1.traps (h' w' m' h2)

omit hL in
/-- The steps from the last argument to the call. -/
theorem arg1_traps {c : Ctx Stmt} {env : Env} {fty : CType} {p : Pointer} {w : Value} {m : Mem} {k : Cont} {evs : List
    Event}
    (h : Traps c (.call fty (.ptr p) [w] k, m) evs) : Traps c (.retRv w (arg1 env fty p ++ k), m) evs :=
  ((Go.one rfl).go0.trans <| (Go.one rfl).go0.trans <| (Go.one rfl).go0.trans (Go.one rfl).go0).traps h
omit hL in
theorem arg2_traps {c : Ctx Stmt} {env : Env} {fty : CType} {p : Pointer} {w0 w : Value} {m : Mem} {k : Cont}
    {evs : List Event} (h : Traps c (.call fty (.ptr p) [w0, w] k, m) evs) :
    Traps c (.retRv w (arg2 env fty p w0 ++ k), m) evs :=
  ((Go.one rfl).go0.trans <| (Go.one rfl).go0.trans <| (Go.one rfl).go0.trans <| (Go.one rfl).go0.trans
    (Go.one rfl).go0).traps h

omit hL in
theorem PV.evs {f : AllocId → AllocId} {m m1 m' : Mem} {v w : Value} (h : PV f m m1 v w m') : m'.events = m1.events :=
    by
  obtain ⟨f1, -, h, -⟩ := h; exact h.mr.events

/-- **`-` and `~`** (§6.5.3.3). -/
theorem ok_unop (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {env : Env} {op : UnOp} {k :
    IntKind}
    {κ : Option IntKind} {W : Wait} (hW : WK (some k) W) (hch : k.isChar = false)
    (hu : wide .ilp32 k = true → "__safecc_ll_" ++ unName chk op (DataModel.ilp32.isSigned k) ∈ used) :
    O0 f0 m0 (.unopF op k) (unFr chk ctx' env op k) (.val κ) W := by
  refine ok0_act hW (by unfold unFr; split <;> simp [cf1, arg1]) (x := unopVal ctx op k) (fun _ _ => rfl)
    (fun {f m m' v w r m1} _ h2 h3 h4 h5 => ?_) fun {f m m' v w} _ h2 h3 _ hchk hf k' => ?_
  · obtain ⟨rfl, ⟨z, rfl⟩, h7⟩ := thru_unop (env := env) hc hch h5 hu ⟨f, h3, h2, .refl f _⟩
    exact ⟨rfl, h7⟩
  · subst hchk
    cases op with
    | bnot => cases hf
    | neg =>
      cases v with
      | int k2 x =>
        have hf : (decide (k2 = k) && !(ctx.dm.neg k x).isOk) = true := hf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
        obtain ⟨rfl, hf⟩ := hf
        unfold unFr
        by_cases hk : wide .ilp32 k2 = true
        · simp only [hk, ite_true]
          rw [hc.dm, not_ok_iff, neg_ok_iff (wide_iff.1 hk) h3.1] at hf
          have hsg : DataModel.ilp32.isSigned k2 = true := by
            cases hs : DataModel.ilp32.isSigned k2 with
            | true => rfl
            | false => rw [hs] at hf; exact absurd (fun h => by cases h) hf
          rw [hsg] at hf
          have hu := hu hk
          rw [hsg] at hu ⊢
          obtain ⟨okx, h6, h7, h8⟩ := neg_bad (rep_lt x) hf
          exact arg1_traps (fn_traps (hs := [pr (rep x)]) (vs := [w]) hc (fd := Core.cnegs) (by simp [Core.funs]) (n
              := "cnegs") rfl hu h6 rfl rfl h7 h8
            ⟨(show IR k2 x w from h3).ha hk, trivial⟩ h2 k')
        · have hk : wide .ilp32 k2 = false := by simpa using hk
          simp only [hk, Bool.false_eq_true, ite_false]
          refine ⟨_, .refl, ⟨_, _, _, rfl, ?_⟩, h2.mr.events⟩
          rw [(h3.slim hk hch).1, hc.tc.dm, ← hc.dm]
          show (decide (k2 = k2) && _) = true
          simp [hf]
      | _ => cases hf

omit hL in
theorem PM.evs {f : AllocId → AllocId} {m m1 m' : Mem} (h : PM f m m1 m') : m'.events = m1.events := by
  obtain ⟨f1, h, -⟩ := h; exact h.mr.events

omit hL in
theorem PM.rr {f : AllocId → AllocId} {m m1 m' : Mem} (h : PM f m m1 m') : ∃ f1, RR f1 m1 m' ∧ Ext f m f1 m1 := h

omit hL in
/-- A count that keeps the shift of an integer of 32 bits undefined (§6.5.7p3). -/
theorem narrow_bad {op : DataModel.ArithOp} {k : IntKind} {a x x' : Int} (hs : op.isShift = true)
    (hk : wide .ilp32 k = false) (hx : -9223372036854775808 ≤ x ∧ x < 18446744073709551616)
    (har : ¬ (DataModel.ilp32.arith op k a x).isOk = true)
    (h : x' = x ∨ (true = false ∨ 0 ≤ x ∧ x < 4294967296) ∧ x' = Int.bmod x 4294967296 ∨
      true = true ∧ ¬ (0 ≤ x ∧ x < 4294967296) ∧ x' = 64) : ¬ (DataModel.ilp32.arith op k a x').isOk = true := by
  by_cases e : x' = x
  · rw [e]; exact har
  have hw : DataModel.ilp32.width k ≤ 32 := by unfold wide at hk; simpa using hk
  have hb := Int.bmod_emod (x := x) (m := 4294967296)
  have hx' : x' < 0 ∨ ((DataModel.ilp32.width k : Nat) : Int) ≤ x' := by
    rcases h with h | ⟨h | h, h'⟩ | ⟨-, h, h'⟩
    · exact absurd h e
    · cases h
    · omega
    · omega
  cases op <;> first | cases hs; done | skip
  all_goals
    simp only [DataModel.arith]
    rw [ite_eq_left hx']; simp [Except.isOk, Except.toBool]

/-- **A binary operator** whose left operand has the value `x` (§6.5.5 to §6.5.7, §6.5.10 to §6.5.12). -/
theorem ok_binop2 (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {env : Env} {op :
    DataModel.ArithOp}
    {k : IntKind} {e2 a' b' : Expr} {W : Wait} (hW : WK (some k) W) (hch : k.isChar = false) (hpr : promoted e2 = true)
    (hu : ∀ g ∈ callees (arithE .ilp32 chk op k a' b' e2), g ∈ used) {x : Int} {w1 : Value} (h1 : IR k x w1) :
    O0 f0 m0 (.binop2F op k x) (binFr chk ctx' env op k e2 x w1) (.val (kindOf e2)) W := by
  refine ok0_act hW (by unfold binFr; repeat' split
                        all_goals simp [arg2]) (x := binopVal ctx op k x) (fun _ _ => rfl)
    (fun {f m m' v w r m1} _ h2 h3 h4 h5 => ?_) fun {f m m' v w} _ h2 h3 h4 hchk hf k' => ?_
  · obtain ⟨rfl, ⟨z, rfl⟩, h7⟩ := thru_binop (env := env) hc (ko_iff.1 h4) hch hpr h5 hu h1 ⟨f, h3, h2, .refl f _⟩
    exact ⟨rfl, h7⟩
  · subst hchk
    have hkr := ko_iff.1 h4
    cases v with
    | int k2 y =>
      have hf : ((op.isShift || decide (k2 = k)) && !(ctx.dm.arith op k x y).isOk) = true := hf
      rw [Bool.and_eq_true, hc.dm, not_ok_iff] at hf
      obtain ⟨hkk, hf⟩ := hf
      have hpr : k2.isChar = false := by unfold promoted at hpr; rw [hkr.kind] at hpr; simpa using hpr
      have h0 : PV f m m (.int k2 y) w m' := ⟨f, h3, h2, .refl f _⟩
      have h3 : IR k2 y w := h3
      unfold arithE at hu
      unfold binFr
      by_cases hk : wide .ilp32 k = true
      · simp only [hk, ite_true] at hu ⊢
        cases hs : op.isShift with
        | true =>
          simp only [hs, ite_true] at hu ⊢
          refine (thru_count hc (env := env) (e' := b') hkr hpr (fun g hg => hu g (by simp [callF, callees, calleesL,
              hg])) h0).toTraps
            k' ?_
          rintro w' m1' ⟨⟨n, hn, h6⟩, h7⟩
          have hA : ArgR op k y n := by
            unfold ArgR; rw [hs]; simp only [ite_true]
            obtain ⟨-, h8, h9⟩ := h6
            exact ⟨⟨h9 rfl, fun h => by rw [h8 h]; omega⟩, fun h => by rw [h8 (h9 rfl h)]; have := h9 rfl h; omega⟩
          rw [arith_ok_iff (wide_iff.1 hk) h1.1 hA] at hf
          obtain ⟨fd, g1, g2, g3, okx, g4, g5, g6, g7⟩ := op_bad (rep_lt x) (by rw [hs]; exact h6.1) hf
          rw [hs] at g3 g5 g6 g7
          simp only [ite_true] at g3 g5 g6 g7
          obtain ⟨f1, h8, -⟩ := h7
          exact arg2_traps (fn_traps (hs := [pr (rep x), .u n]) (vs := [w1, w']) hc g1 g2 (hu _ (by simp [callF,
              callees])) g4 g3 g5 g6 g7
            ⟨h1.ha hk, hn, trivial⟩ h8 k')
        | false =>
          rw [hs, Bool.false_or, decide_eq_true_eq] at hkk
          subst hkk
          simp only [hs, Bool.false_eq_true, ite_false] at hu ⊢
          rw [arith_ok_iff (y := rep y) (wide_iff.1 hk) h1.1 (by unfold ArgR; rw [hs]; exact ⟨h3.1, rfl⟩)] at hf
          obtain ⟨fd, g1, g2, g3, okx, g4, g5, g6, g7⟩ := op_bad (rep_lt x) (by rw [hs]; exact rep_lt y) hf
          rw [hs] at g3 g5 g6 g7
          simp only [Bool.false_eq_true, ite_false] at g3 g5 g6 g7
          exact arg2_traps (fn_traps (hs := [pr (rep x), pr (rep y)]) (vs := [w1, w]) hc g1 g2 (hu _ (by simp [callF,
              callees])) g4 g3 g5 g6 g7
            ⟨h1.ha hk, h3.ha hk, trivial⟩ h2 k')
      · have hk : wide .ilp32 k = false := by simpa using hk
        simp only [hk, Bool.false_eq_true, ite_false] at hu ⊢
        cases hs : op.isShift with
        | true =>
          simp only [hs, ite_true] at hu ⊢
          refine (thru_narrow hc (env := env) (e' := b') hkr rfl (fun g hg => hu g (by simp [callees, hg]))
              h0).toTraps k' ?_
          rintro w' m1' ⟨⟨y', -, hform, hy⟩, h7⟩
          obtain ⟨k3, rfl⟩ := hform _ _ rfl hpr
          refine ⟨_, .refl, ⟨_, _, _, rfl, ?_⟩, PM.evs h7⟩
          show ((op.isShift || _) && _) = true
          rw [hs, hc.tc.dm]
          simp [narrow_bad hs hk (inRange_i64 h3.1) hf hy]
        | false =>
          rw [hs, Bool.false_or, decide_eq_true_eq] at hkk
          subst hkk
          simp only [Bool.false_eq_true, ite_false, List.nil_append]
          refine ⟨_, .refl, ⟨_, _, _, rfl, ?_⟩, h2.mr.events⟩
          rw [(h3.slim hk hch).1]
          show ((op.isShift || decide (k2 = k2)) && _) = true
          rw [hc.tc.dm]
          simp [hf]
    | _ => cases hf

/-- **A comparison** whose left operand has the value `x` (§6.5.8, §6.5.9). -/
theorem ok_cmp2 (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {env : Env} {op : DataModel.CmpOp}
    {k : IntKind} {κ : Option IntKind} {W : Wait} (hW : WK (some .int) W) (hch : k.isChar = false)
    (hu : wide .ilp32 k = true → "__safecc_ll_" ++ cmpName op (DataModel.ilp32.isSigned k) ∈ used) {x : Int} {w1 :
        Value}
    (h1 : IR k x w1) : O0 f0 m0 (.cmp2F op k x) (cmpFr ctx' env op k x w1) (.val κ) W :=
  ok0_act hW (by unfold cmpFr; split <;> simp [arg2]) (x := cmpVal op k x) (fun _ _ => rfl)
    (fun {f m m' v w r m1} _ h2 h3 h4 h5 => by
      obtain ⟨rfl, ⟨z, rfl⟩, h7⟩ := thru_cmp (env := env) hc hch h5 hu h1 ⟨f, h3, h2, .refl f _⟩
      exact ⟨rfl, h7⟩) fun _ _ _ _ _ => noTrap (by cases ‹Value› <;> rfl)

end

end safecc.Front.Wide
