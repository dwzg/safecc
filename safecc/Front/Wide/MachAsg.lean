-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.MachLv

/-!
# The simulation on the C machine: compound assignments

Compound assignment (§6.5.16.2) to a pointer and to an integer. The one to or
with an integer of 64 bits is a simple assignment in the lowered program
(`twice`) or the call of a function (`Gen.upd`).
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

/-! ## Two steps after the right operand -/

omit hL in
/-- A frame that reads the object after the right operand: the value stays, and the frame `φ3 old` waits for it. -/
theorem ok0_mid {α : Type} {f0 : AllocId → AllocId} {m0 : Mem} {φ : Frame} {fs : List Frame} {κ : Option IntKind} {W :
    Wait}
    {x : Act α} {φ3 : α → Frame} (hs : ∀ v k, step ctx (.retRv v (φ :: k)) = (do return .retRv v (φ3 (← x) :: k)))
    (h : ∀ {f m m' v w old m1}, Ext f0 m0 f m → RR f m m' → VR f m.allocs.length v w → KO κ v → x m = .ok (old, m1) →
      m1 = m ∧ ∀ k k', ∃ t m1' f1, Adv ctx' (.retRv v (φ :: k), m) (.retRv v (φ3 old :: k), m) (.retRv w (fs ++ k'), m')
        (t, m1') ∧ RR f1 m m1' ∧ Ext f m f1 m ∧
        Mid chk ctx ctx' f1 m m1' (.retRv v (φ3 old :: k)) k k' t W)
    (ht : ∀ v, frameTraps ctx.dm v φ = false) : O0 f0 m0 φ fs (.val κ) W := by
  intro f m m' k k' s t h1 h2 h3
  cases h3 with
  | val hk hv =>
    refine ⟨fun s1 m1 h4 => ?_, fun _ ⟨v', φ', k2, e, hf⟩ => by cases e; rw [ht] at hf; cases hf⟩
    rw [hs] at h4
    obtain ⟨old, h5, rfl⟩ := act_step (g := fun old => .retRv _ (φ3 old :: k)) h4
    obtain ⟨rfl, h6⟩ := h h1 h2 hv hk h5
    obtain ⟨t, m1', f1, h7, h8, h9, h10⟩ := h6 k k'
    exact ⟨t, m1', f1, h7, h8, h9, .mid ⟨_, _, rfl⟩ h10⟩

omit hL in
/-- A state from which the core program does not go on and does not trap. -/
theorem mid_stuck {f : AllocId → AllocId} {m m' : Mem} {s t : State} {k k' : Cont} {W : Wait}
    (h1 : ∀ r, step ctx s m ≠ .ok r) (h2 : ¬ TrapSt ctx.dm s) : Mid chk ctx ctx' f m m' s k k' t W :=
  ⟨fun _ _ h => absurd h (h1 _), fun _ h => absurd h h2⟩

omit hL in
theorem narrow_go {c2 : Bool} {env : Env} {e : Expr} {φ : Frame} {w : Value} {k : Cont} {m : Mem}
    (h : ∃ t, Go ctx' (.retRv w (φ :: k), m) (t, m)) : ∃ t, Go ctx' (.retRv w ((narrowFr c2 ctx' env e ++ [φ]) ++ k),
        m) (t, m) := by
  unfold narrowFr
  by_cases hw : wideE .ilp32 e = true
  · simp only [hw, ite_true]
    cases c2 <;> exact ⟨_, .one rfl⟩
  · simp only [hw, ite_false, Bool.false_eq_true]
    exact h

/-! ## Pointers -/

omit hL in
theorem loadPtr_rel (hc : CtxR chk used gs ctx ctx') {t : CType} (ht : tyOk t = true) {f : AllocId → AllocId} {m m' m1
    : Mem}
    (hr : RR f m m') {p q old : Pointer} (hq : PtrR f m.allocs.length p q) (h : loadPtr ctx t p m = .ok (old, m1)) :
    m1 = m ∧ ∃ o, loadPtr ctx' (ty .ilp32 t) q m' = .ok (o, m') ∧ PtrR f m.allocs.length old o := by
  unfold loadPtr at h
  obtain ⟨v3, m5, h7, h8⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := asPtr_ok h8
  obtain ⟨rfl, -, -, k6⟩ := loadVal_rel (L := False) hc (t := .pointer {} t) (by simpa [tyOk] using ht) hr hq h7
  obtain ⟨w, _, k7, rfl, o, rfl, ho⟩ := k6.out
  refine ⟨rfl, o, ?_, ho⟩
  rw [ty_ptr] at k7
  unfold loadPtr
  simp only [bind, StateT.bind, Except.bind, k7]; rfl

omit hL in
theorem ptrAssign_num {c : Ctx Stmt} {t : CType} {post : Bool} {p old : Pointer} {v r : Value} {m m1 : Mem}
    (h : ptrAssignAddVal c t post p old v m = .ok (r, m1)) : ∃ x, v.num? = some x := by
  unfold ptrAssignAddVal at h
  obtain ⟨x, m2, h1, -⟩ := bind_ok h
  exact ⟨x, (asInt_num h1).1⟩

/-- **Compound assignment to a pointer** (§6.5.16.2p2, §6.5.6p8). -/
theorem ok_ptrAssign (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {env env' : Env} {t : CType}
    (ht : tyOk t = true) {post : Bool} {n : Expr} {W : Wait} (hW : WK none W) (h2 : EOk chk used gs n)
    (hu : ∀ g ∈ callees (narrowE .ilp32 false n (expr .ilp32 chk n)), g ∈ used) (he : EnvR f0 m0.allocs.length env
        env') :
    O1 f0 m0 (.ptrAssign1F t post env n) [.ptrAssign1F (ty .ilp32 t) post env' (narrowE .ilp32 false n (expr .ilp32
        chk n))]
      .lval W := by
  refine ok1_place (P := Obj) (.inl rfl) (φ2 := fun p => .ptrAssign2F t post p) (fun _ _ => rfl) he (.val h2) fun {f m
      m' p q} h3 h4 hq _ k' =>
    ⟨m', f, narrowFr false ctx' env' n ++ [.ptrAssign2F (ty .ilp32 t) post q], (Go.one rfl).trans (by
      rw [List.append_assoc]; exact push_narrow hc hu), h4, .refl f _, ?_⟩
  refine ok0_mid (x := loadPtr ctx t p) (φ3 := fun old => .ptrAssign3F t post p old) (fun _ _ => rfl)
    (fun {f m m' v w old m1} g1 h2 h3 h4 h5 => ?_) fun v => by cases v <;> rfl
  obtain ⟨rfl, o, h6, ho⟩ := loadPtr_rel hc ht h2 (hq.at g1) h5
  refine ⟨rfl, fun k k' => ?_⟩
  have hload : ∀ {m1' : Mem} {o : Pointer} (w : Value), loadPtr ctx' (ty .ilp32 t) q m1' = .ok (o, m1') →
      Go ctx' (.retRv w (.ptrAssign2F (ty .ilp32 t) post q :: k'), m1') (.retRv w (.ptrAssign3F (ty .ilp32 t) post q o
          :: k'), m1') :=
    fun w h => .one (by simp only [step, bind, StateT.bind, Except.bind, h]; rfl)
  cases hnum : v.num? with
  | none =>
    obtain ⟨t1, h7⟩ := narrow_go (ctx' := ctx') (c2 := false) (env := env') (e := n) ⟨_, hload w h6⟩
    refine ⟨t1, m', f, .inl h7, h2, .refl f _, mid_stuck (fun r h => ?_) fun ⟨v', φ', k2, e, hf⟩ => ?_⟩
    · obtain ⟨r1, h8, -⟩ := act_step (x := ptrAssignAddVal ctx t post p old v) (g := fun r => .retRv r k) (s1 := r.1)
          (m1 := r.2) h
      obtain ⟨x, hx⟩ := ptrAssign_num h8
      rw [hnum] at hx; cases hx
    · cases e; revert hf; exact noTrap (by cases v <;> rfl)
  | some y =>
    obtain ⟨w', m1', h7, ⟨y', hw, -, hy⟩, f2, k4, k5⟩ :=
      thru_narrow (env := env') hc (ko_iff.1 h4) hnum hu ⟨f, h3, h2, .refl f _⟩ (.ptrAssign2F (ty .ilp32 t) post q ::
          k')
    obtain ⟨-, o', h6', ho'⟩ := loadPtr_rel hc ht k4 ((hq.at g1).at k5) h5
    refine ⟨.retRv w' (.ptrAssign3F (ty .ilp32 t) post q o' :: k'), m1', f2, ?_, k4, k5, fun s1 m1 h => ?_, fun _ ⟨v',
        φ', k2, e, hf⟩ => ?_⟩
    · rw [List.append_assoc]; exact .inl (h7.then (hload w' h6'))
    · obtain ⟨r1, h8, rfl⟩ := act_step (x := ptrAssignAddVal ctx t post p old v) (g := fun r => .retRv r k) h
      obtain ⟨⟨p1, rfl⟩, k7⟩ := ptrAssignAddVal_rel (L := False) hc ht k4 ((hq.at g1).at k5) ho' hw (narrow_plain hy)
        (fun _ e => by rw [hnum] at e; cases e; rfl) h8
      obtain ⟨w2, m2', h9, f3, k8, k9, k10⟩ := k7.out
      refine ⟨.retRv w2 k', m2', f3, .one ?_, k9, k10, hW.ret rfl k8⟩
      simp only [step, bind, StateT.bind, Except.bind, h9]; rfl
    · cases e; revert hf; exact noTrap (by cases v <;> rfl)

/-! ## Integers of 32 bits or less -/

omit hL in
theorem asg_int (hd : ctx.dm = .ilp32) {lk ck : IntKind} {op : DataModel.ArithOp} {post : Bool} {p : Pointer}
    {old v r : Value} {m m1 : Mem} (h : assignOpVal ctx lk op ck post p old v m = .ok (r, m1)) :
    ∃ k y o z, v = .int k y ∧ opLeft? .ilp32 ck old = some o ∧ DataModel.ilp32.arith op ck o y = .ok z := by
  obtain ⟨o, z, ho, hz, -, -⟩ := assignOpVal_ok hd h
  obtain ⟨-, k', y, z', rfl, -, har, -⟩ := binopVal_ok hz
  rw [hd] at har
  exact ⟨k', y, o, z', rfl, ho, har⟩

omit hL in
theorem asg_trap {dm : DataModel} {lk ck : IntKind} {op : DataModel.ArithOp} {post : Bool} {p : Pointer} {old v :
    Value} :
    frameTraps dm v (.assignOp3F lk op ck post p old) = true ↔
      ∃ o k y, opLeft? dm ck old = some o ∧ v = .int k y ∧ (op.isShift = false → k = ck) ∧ ¬ (dm.arith op ck o y).isOk
          = true := by
  have e : frameTraps dm v (.assignOp3F lk op ck post p old) = (match opLeft? dm ck old, v with
      | some o, .int kb y => (op.isShift || decide (kb = ck)) && !(dm.arith op ck o y).isOk
      | _, _ => false) := rfl
  rw [e]
  cases ho : opLeft? dm ck old with
  | none => simp
  | some o =>
    cases v with
    | int k y =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, not_ok_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨o, k, y, rfl, rfl, fun h => h1.resolve_left (by rw [h]; decide), h2⟩
      · rintro ⟨o', k', y', h1, h2, h3, h4⟩
        cases h1; cases h2
        refine ⟨?_, h4⟩
        cases hs : op.isShift with
        | true => exact .inl rfl
        | false => exact .inr (h3 hs)
    | _ => simp

omit hL in
/-- Without an integer as the right operand the core program does not go on. -/
theorem asg_stuck (hd : ctx.dm = .ilp32) {lk ck : IntKind} {op : DataModel.ArithOp} {post : Bool} {p : Pointer} {old v
    : Value}
    (hv : ∀ k y, v ≠ .int k y) {f : AllocId → AllocId} {m m' : Mem} {t : State} {k k' : Cont} {W : Wait} :
    Mid chk ctx ctx' f m m' (.retRv v (.assignOp3F lk op ck post p old :: k)) k k' t W := by
  refine mid_stuck (fun r h => ?_) fun ⟨v', φ', k2, e, hf⟩ => ?_
  · obtain ⟨r1, h8, -⟩ := act_step (x := assignOpVal ctx lk op ck post p old v) (g := fun r => .retRv r k) (s1 := r.1)
        (m1 := r.2) h
    obtain ⟨k0, y, _, _, h9, -⟩ := asg_int hd h8
    exact hv _ _ h9
  · cases e
    obtain ⟨_, k0, y, _, h9, -⟩ := asg_trap.1 hf
    exact hv _ _ h9

omit hL in
theorem load_step {c : Ctx Stmt} {t : CType} {q : Pointer} {w o : Value} {k : Cont} {m : Mem}
    {φ : Frame} {φ3 : Value → Frame} (hs : ∀ v k, step c (.retRv v (φ :: k)) = (do return .retRv v (φ3 (← loadVal c t
        q) :: k)))
    (h : loadVal c t q m = .ok (o, m)) : Go c (.retRv w (φ :: k), m) (.retRv w (φ3 o :: k), m) :=
  .one (by rw [hs]; simp only [bind, StateT.bind, Except.bind, h]; rfl)

/-- **Compound assignment where both kinds fit a register** (§6.5.16.2p3). -/
theorem ok_asgN (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {env env' : Env} {lk ck : IntKind}
    (hl : wide .ilp32 lk = false) (hk : wide .ilp32 ck = false) (hch : ck.isChar = false) {op : DataModel.ArithOp}
        {post : Bool}
    {r : Expr} (hpr : promoted r = true) {W : Wait} (hW : WK (some lk) W) (h2 : EOk chk used gs r)
    (hu : ∀ g ∈ callees (if op.isShift then narrowE .ilp32 chk r (expr .ilp32 chk r) else expr .ilp32 chk r), g ∈ used)
    (he : EnvR f0 m0.allocs.length env env') :
    O1 f0 m0 (.assignOp1F lk op ck post env r) [.assignOp1F lk op ck post env' (if op.isShift then
      narrowE .ilp32 chk r (expr .ilp32 chk r) else expr .ilp32 chk r)] .lval W := by
  refine ok1_place (P := Obj) (.inl rfl) (φ2 := fun p => .assignOp2F lk op ck post p) (fun _ _ => rfl) he (.val h2)
      fun {f m m' p q} h3 h4 hq _ k' =>
    ⟨m', f, (if op.isShift then narrowFr chk ctx' env' r else []) ++ [.assignOp2F lk op ck post q], (Go.one rfl).trans
        (by
      rw [List.append_assoc]
      cases hs : op.isShift with
      | true => rw [hs] at hu; simp only [ite_true] at hu ⊢; exact push_narrow hc hu
      | false => simp only [Bool.false_eq_true, ite_false]; exact .refl), h4, .refl f _, ?_⟩
  refine ok0_mid (x := loadVal ctx (.int lk) p) (φ3 := fun old => .assignOp3F lk op ck post p old) (fun _ _ => rfl)
    (fun {f m m' v w old m1} g1 h2 h3 h4 h5 => ?_) fun v => by cases v <;> rfl
  have hty : ty .ilp32 (.int lk) = .int lk := by rw [ty_int, hl]; rfl
  obtain ⟨e1, hko, -, h6⟩ := loadVal_rel (L := False) hc (t := .int lk) rfl h2 (hq.at g1) h5
  obtain rfl := e1.symm
  rw [hty] at h6
  obtain ⟨o, _, h6, e1, ho⟩ := h6.out
  obtain rfl := e1.symm
  refine ⟨rfl, fun k k' => ?_⟩
  have hstep : ∀ {m1' : Mem} {o : Value} (w : Value), loadVal ctx' (.int lk) q m1' = .ok (o, m1') →
      Go ctx' (.retRv w (.assignOp2F lk op ck post q :: k'), m1') (.retRv w (.assignOp3F lk op ck post q o :: k'),
          m1') :=
    fun w h => load_step (φ3 := fun o => .assignOp3F lk op ck post q o) (fun _ _ => rfl) h
  by_cases hint : ∀ k y, v ≠ .int k y
  · -- no integer: nothing is to be shown but that the lowered program goes on
    have : ∃ t, Go ctx' (.retRv w (((if op.isShift then narrowFr chk ctx' env' r else []) ++ [.assignOp2F lk op ck
        post q]) ++ k'), m') (t, m') := by
      cases hs : op.isShift with
      | true => simp only [ite_true]; exact narrow_go ⟨_, hstep w h6⟩
      | false => simp only [Bool.false_eq_true, ite_false]; exact ⟨_, hstep w h6⟩
    obtain ⟨t1, h7⟩ := this
    exact ⟨t1, m', f, .inl h7, h2, .refl f _, asg_stuck hc.dm hint⟩
  obtain ⟨k2, y, rfl⟩ : ∃ k y, v = .int k y := by
    simp only [Classical.not_forall, Classical.not_not] at hint; exact hint
  have hkr := ko_iff.1 h4
  have hpr2 : k2.isChar = false := by unfold promoted at hpr; rw [hkr.kind] at hpr; simpa using hpr
  -- the right operand, as an `int` or the value itself
  have hthru : Thru ctx' (if op.isShift then narrowFr chk ctx' env' r else []) w m' fun w' m1' =>
      (if op.isShift then (∃ k3 y', w' = .int k3 y' ∧ (y' = y ∨ (chk = false ∨ 0 ≤ y ∧ y < 4294967296) ∧ y' = Int.bmod
          y 4294967296 ∨
          chk = true ∧ ¬ (0 ≤ y ∧ y < 4294967296) ∧ y' = 64)) else IR k2 y w') ∧ PM f m m m1' := by
    cases hs : op.isShift with
    | true =>
      rw [hs] at hu
      simp only [ite_true] at hu ⊢
      refine (thru_narrow (env := env') hc hkr rfl hu ⟨f, h3, h2, .refl f _⟩).mono fun w' m1' ⟨⟨y', h7, h8, h9⟩, h10⟩
          => ?_
      obtain ⟨k3, rfl⟩ := h8 _ _ rfl hpr2
      exact ⟨⟨k3, y', rfl, h9⟩, h10⟩
    | false => simp only [Bool.false_eq_true, ite_false]; exact .nil ⟨h3, f, h2, .refl f _⟩
  obtain ⟨w', m1', h7, h8, f2, k4, k5⟩ := hthru (.assignOp2F lk op ck post q :: k')
  obtain ⟨-, -, -, h9⟩ := loadVal_rel (L := False) hc (t := .int lk) rfl k4 ((hq.at g1).at k5) h5
  rw [hty] at h9
  obtain ⟨o', _, h9, e1, ho'⟩ := h9.out
  obtain rfl := e1.symm
  refine ⟨.retRv w' (.assignOp3F lk op ck post q o' :: k'), _, f2, ?_, k4, k5, fun s1 m1 h => ?_, fun hchk ⟨v', φ',
      k0, e, hf⟩ => ?_⟩
  · rw [List.append_assoc]; exact .inl (h7.then (hstep w' h9))
  · obtain ⟨r1, h10, rfl⟩ := act_step (x := assignOpVal ctx lk op ck post p old (.int k2 y)) (g := fun r => .retRv r
        k) h
    obtain ⟨_, _, o1, z, e, ho1, har⟩ := asg_int hc.dm h10
    cases e
    obtain ⟨h11, h12⟩ := assignOpVal_rel (L := False) hc hl hk hch k4 ((hq.at g1).at k5) (w := w') (by
      cases hs : op.isShift with
      | true =>
        rw [hs] at h8
        obtain ⟨k3, y', rfl, h9⟩ := h8
        simp only [ite_true]
        rintro k0 x e
        cases e
        exact ⟨k3, by rw [narrow_count hs hk har h9]⟩
      | false => rw [hs] at h8; exact h8) h5 h10
    obtain ⟨w2, m2', h13, f3, k8, k9, k10⟩ := h12.out
    simp only [bind, StateT.bind, Except.bind, h9] at h13
    refine ⟨.retRv w2 k', m2', f3, .one ?_, k9, k10, hW.ret h11.ko k8⟩
    simp only [step, bind, StateT.bind, Except.bind, h13]; rfl
  · subst hchk
    cases e
    obtain ⟨o1, _, _, ho1, e, hkk, har⟩ := asg_trap.1 hf
    cases e
    rw [hc.dm] at ho1 har
    refine ⟨_, .refl, ⟨_, _, _, rfl, ?_⟩, k4.mr.events⟩
    rw [hc.tc.dm, asg_trap]
    have ho2 := opLeft_rel hl hch hko ho' ho1
    cases hs : op.isShift with
    | true =>
      rw [hs] at h8
      obtain ⟨k3, y', rfl, h9⟩ := h8
      exact ⟨o1, k3, y', ho2, rfl, nofun, narrow_bad hs hk (inRange_i64 (IR.of h3).1) har h9⟩
    | false =>
      rw [hs] at h8
      obtain rfl := hkk hs
      exact ⟨o1, k2, y, ho2, ((show IR k2 y w' from h8).slim hk hch).1, fun _ => rfl, har⟩

/-! ## Integers of 64 bits: a simple assignment -/

omit hL in
theorem castVal_wideback {c : Ctx Stmt} (hd : c.dm = .ilp32) (lk ck : IntKind) (z : Int) (m : Mem) :
    castVal c (.int lk) (.int ck z) m = .ok (.int lk (DataModel.ilp32.convert lk z), m) := by rw [castVal_int, hd]

omit hL in
/-- What the core program does at the end of a compound assignment: the store and the result (§6.5.16.2p3). -/
theorem asg_store {lk ck : IntKind} (hd : ctx.dm = .ilp32) {op : DataModel.ArithOp} {post : Bool} {p : Pointer} {old r
    : Value}
    {k2 : IntKind} {y : Int} {m m1 : Mem} (hwf : m.WF) (h : assignOpVal ctx lk op ck post p old (.int k2 y) m = .ok
        (r, m1)) :
    ∃ o z, opLeft? .ilp32 ck old = some o ∧ (op.isShift = false → k2 = ck) ∧ DataModel.ilp32.arith op ck o y = .ok z ∧
      assignVal ctx (.int lk) p (.int lk (DataModel.ilp32.convert lk z)) m = .ok (.int lk (DataModel.ilp32.convert lk
          z), m1) ∧
      r = if post then old else .int lk (DataModel.ilp32.convert lk z) := by
  obtain ⟨o, z, ho, hz, hst, hr⟩ := assignOpVal_ok hd h
  obtain ⟨-, k3, y', z', e, hkk, har, e2⟩ := binopVal_ok hz
  cases e; cases e2
  rw [hd] at har
  exact ⟨o, z, ho, hkk, har, assign_of_store hd (conv_range lk z) hwf hst, hr⟩

/-- The frames of `swapArg`. -/
def swapFr (chk : Bool) (c : Ctx Stmt) (env : Env) (op : DataModel.ArithOp) (r : Expr) : List Frame :=
  if op.isShift then countFr chk c env r else []

omit hL in
theorem push_swap (hc : CtxR chk used gs ctx ctx') {env : Env} {op : DataModel.ArithOp} {r a : Expr}
    (hu : ∀ g ∈ callees (swapArg .ilp32 chk op r a), g ∈ used) {k : Cont} {m : Mem} :
    Go0 ctx' (.rv env (swapArg .ilp32 chk op r a) k, m) (.rv env a (swapFr chk ctx' env op r ++ k), m) := by
  unfold swapArg at hu ⊢
  unfold swapFr
  cases hs : op.isShift with
  | true => simp only [hs, ite_true] at hu ⊢; exact push_count hc hu
  | false => exact .refl

/-- The first argument of the function of `swapName`: the right operand, or the count of a shift. -/
theorem thru_swap (hc : CtxR chk used gs ctx ctx') {env : Env} {op : DataModel.ArithOp} {r a : Expr} {ck k : IntKind}
    (hk : wide .ilp32 ck = true) (hkk : op.isShift = false → k = ck) {y : Int} (hkr : KR r (.int k y))
    (hpr : k.isChar = false) (hu : ∀ g ∈ callees (swapArg .ilp32 chk op r a), g ∈ used) {w : Value} {m m1 m' : Mem}
    {f : AllocId → AllocId} (h : PV f m m1 (.int k y) w m') :
    Thru ctx' (swapFr chk ctx' env op r) w m' fun w' m1' => (∃ v, SwR chk op y v ∧ HA v w') ∧ PM f m m1 m1' := by
  unfold swapArg at hu
  unfold swapFr SwR
  cases hs : op.isShift with
  | true =>
    simp only [hs, ite_true] at hu ⊢
    exact (thru_count hc hkr hpr hu h).mono fun w' m1' ⟨⟨n, h1, h2⟩, h3⟩ => ⟨⟨_, ⟨n, rfl, h2⟩, h1⟩, h3⟩
  | false =>
    obtain rfl := hkk hs
    obtain ⟨h1, h2⟩ := h.ir
    exact .nil ⟨⟨_, rfl, h1.ha hk⟩, h2⟩

omit hL in
/-- Without a right operand of the kind of the operation the core program does not go on. -/
theorem asg_stuck2 (hd : ctx.dm = .ilp32) {lk ck : IntKind} {op : DataModel.ArithOp} {post : Bool} {p : Pointer}
    {old v : Value} (hv : ¬ ∃ k y, v = .int k y ∧ (op.isShift = false → k = ck)) {f : AllocId → AllocId} {m m' : Mem}
    {t : State} {k k' : Cont} {W : Wait} :
    Mid chk ctx ctx' f m m' (.retRv v (.assignOp3F lk op ck post p old :: k)) k k' t W := by
  refine mid_stuck (fun r h => ?_) fun ⟨v', φ', k2, e, hf⟩ => ?_
  · obtain ⟨r1, h8, -⟩ := act_step (x := assignOpVal ctx lk op ck post p old v) (g := fun r => .retRv r k) (s1 := r.1)
        (m1 := r.2) h
    obtain ⟨o, z, -, hz, -, -⟩ := assignOpVal_ok hd h8
    obtain ⟨-, k0, y, -, h9, hkk, -⟩ := binopVal_ok hz
    exact hv ⟨k0, y, h9, hkk⟩
  · cases e
    obtain ⟨_, k0, y, _, h9, hkk, -⟩ := asg_trap.1 hf
    exact hv ⟨k0, y, h9, hkk⟩

/-- **Compound assignment as `l = r op l`** (`twice`), to a place that is the same at any time. -/
theorem ok_asgS (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {env env' : Env} {lk ck : IntKind}
    (hk : wide .ilp32 ck = true) {op : DataModel.ArithOp} {post : Bool} {g : String}
    (hg : swapName chk op (DataModel.ilp32.isSigned ck) = some g) {l r : Expr} (hpr : promoted r = true) {W : Wait}
    (hW : WK (some lk) W) (hpost : post = false ∨ W = .drop) (h2 : EOk chk used gs r)
    (hu : ∀ h ∈ callees (castE .ilp32 (.int ck) (.int lk) (callF g S [swapTy op, S] [swapArg .ilp32 chk op r
      (expr .ilp32 chk r), castE .ilp32 (.int lk) (.int ck) (.load (ty .ilp32 (.int lk)) (expr .ilp32 chk l))])), h ∈
          used)
    (he : EnvR f0 m0.allocs.length env env') :
    O1 f0 m0 (.assignOp1F lk op ck post env r) [.assign1F (ty .ilp32 (.int lk)) env' (castE .ilp32 (.int ck) (.int lk)
      (callF g S [swapTy op, S] [swapArg .ilp32 chk op r (expr .ilp32 chk r), castE .ilp32 (.int lk) (.int ck)
        (.load (ty .ilp32 (.int lk)) (expr .ilp32 chk l))]))]
      (.lvp (Fix ctx' env' (expr .ilp32 chk l))) W := by
  have hF := swapName_some hg
  have huc := callees_castE hu
  have hug : "__safecc_ll_" ++ g ∈ used := huc _ (by simp [callF, callees])
  have huq : ∀ h ∈ callees (swapArg .ilp32 chk op r (expr .ilp32 chk r)), h ∈ used :=
    fun h h' => huc h (by simp [callF, callees, calleesL, h'])
  have hu1 : ∀ h ∈ callees (castE .ilp32 (.int lk) (.int ck) (.load (ty .ilp32 (.int lk)) (expr .ilp32 chk l))), h ∈
      used :=
    fun h h' => huc h (by simp [callF, callees, calleesL, h'])
  refine ok1_place (.inr rfl) (φ2 := fun p => .assignOp2F lk op ck post p) (fun _ _ => rfl) he (.val h2) fun {f m m' p
      q} h3 h4 hq hfix k' =>
    ⟨m', f, swapFr chk ctx' env' op r ++
      ((.arg1F env' [castE .ilp32 (.int lk) (.int ck) (.load (ty .ilp32 (.int lk)) (expr .ilp32 chk l))] ::
        .call2F (.function S [swapTy op, S] false) (.ptr (fp ctx' g)) :: castFr ctx' env' (.int ck) (.int lk)) ++
          [.assign2F (ty .ilp32 (.int lk)) q]),
      (Go.one rfl).trans ((push_castE hc hu).trans (by
        have := push_call hc hug hF (env := env') (t := S) (ps := [swapTy op, S])
          (a := swapArg .ilp32 chk op r (expr .ilp32 chk r))
          (as := [castE .ilp32 (.int lk) (.int ck) (.load (ty .ilp32 (.int lk)) (expr .ilp32 chk l))])
          (k := castFr ctx' env' (.int ck) (.int lk) ++ .assign2F (ty .ilp32 (.int lk)) q :: k') (m := m')
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        exact this.go0.trans (push_swap hc huq))), h4, .refl f _, ?_⟩
  have hfix := hfix rfl
  refine ok0_mid (x := loadVal ctx (.int lk) p) (φ3 := fun old => .assignOp3F lk op ck post p old) (fun _ _ => rfl)
    (fun {f m m' v w old m1} g1 h2 h3 h4 h5 => ?_) fun v => by cases v <;> rfl
  obtain ⟨e1, hko, -, -⟩ := loadVal_rel (L := False) hc (t := .int lk) rfl h2 (hq.at g1) h5
  obtain rfl := e1.symm
  refine ⟨rfl, fun k k' => ?_⟩
  by_cases hint : ∃ k y, v = .int k y ∧ (op.isShift = false → k = ck)
  case neg =>
    -- the lowered program waits
    exact ⟨_, m', f, .inr ⟨rfl, Nat.lt_succ_self _⟩, h2, .refl f _, asg_stuck2 hc.dm hint⟩
  obtain ⟨k2, y, rfl, hkk⟩ := hint
  have hkr := ko_iff.1 h4
  have hpr2 : k2.isChar = false := by unfold promoted at hpr; rw [hkr.kind] at hpr; simpa using hpr
  have hy : op.isShift = false → DataModel.ilp32.inRange ck y := fun hs => by
    obtain rfl := hkk hs; exact (IR.of h3).1
  -- the first argument
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨w', m1', h7, ⟨v, hv, hha⟩, f2, k4, k5⟩ := thru_swap (env := env') hc hk hkk hkr hpr2 huq
    ⟨f, h3, h2, .refl f m⟩ (.arg1F env' [castE .ilp32 (.int lk) (.int ck) (.load (ty .ilp32 (.int lk))
      (expr .ilp32 chk l))] :: .call2F (.function S [swapTy op, S] false) (.ptr (fp ctx' g)) ::
        (castFr ctx' env' (.int ck) (.int lk) ++ .assign2F (ty .ilp32 (.int lk)) q :: k'))
  have hq2 := (hq.at g1).at k5
  obtain ⟨-, -, -, h6⟩ := loadVal_rel (L := False) hc (t := .int lk) rfl k4 hq2 h5
  obtain ⟨wo, _, h6, e1, ho⟩ := h6.out
  obtain rfl := e1.symm
  refine ⟨.retRv wo (castFr ctx' env' (.int lk) (.int ck) ++ (arg2 env' (.function S [swapTy op, S] false)
      (fp ctx' g) w' ++
    (castFr ctx' env' (.int ck) (.int lk) ++ .assign2F (ty .ilp32 (.int lk)) q :: k'))), m1', f2, .inl ?_, k4, k5, ?_⟩
  · -- the left operand once more, and the old value
    refine h7.then <| (Go.one rfl).trans <| (Go.one rfl).go0.trans <| ?_
    have := push_castE hc hu1 (env := env') (k := arg2 env' (.function S [swapTy op, S] false) (fp ctx' g) w' ++
      (castFr ctx' env' (.int ck) (.int lk) ++ .assign2F (ty .ilp32 (.int lk)) q :: k')) (m := m1')
    simp only [arg2, List.cons_append, List.nil_append] at this ⊢
    refine this.trans <| (Go.one rfl).go0.trans <| (hfix _ _).trans (Go.one ?_).go0
    simp only [step, bind, StateT.bind, Except.bind, h6]; rfl
  -- the old value converted, for the operation (§6.5.16.2p3)
  have hcast : ∀ {o : Int}, opLeft? .ilp32 ck old = some o → Thru ctx' (castFr ctx' env' (.int lk) (.int ck)) wo m1'
      (PV f2 m m (.int ck o)) :=
    fun {o} ho1 => (thru_castE hc (e := .load (.int lk) l) (s := .int lk) (d := .int ck) (by simp [srcOk, kindOf]) rfl
      (kr_of (t := .int lk) rfl hko) (Compiler.Kit.castVal_opLeft ctx (by rw [hc.dm]; exact ho1) m) hu1 ⟨f2, ho, k4,
          .refl f2 _⟩).2
  refine ⟨fun s1 m1 h => ?_, fun hchk ⟨v', φ', k0, e, hf⟩ => ?_⟩
  · obtain ⟨r1, h10, rfl⟩ := act_step (x := assignOpVal ctx lk op ck post p old (.int k2 y)) (g := fun r => .retRv r
        k) h
    obtain ⟨o, z, ho1, -, har, hst, rfl⟩ := asg_store hc.dm h2.mr.wf h10
    obtain ⟨w1, m2', g2, g3⟩ := hcast ho1 (arg2 env' (.function S [swapTy op, S] false) (fp ctx' g) w' ++
      (castFr ctx' env' (.int ck) (.int lk) ++ .assign2F (ty .ilp32 (.int lk)) q :: k'))
    obtain ⟨g4, g5⟩ := g3.ir
    have hz := DataModel.arith_inRange' _ op ck o y z (width_pos ck) g4.1 hy har
    obtain ⟨w2, m3', g6, g7, g8⟩ := Thru.arg2 (env := env') (run_callF hc hug g5
      (swap_good (wide_iff.1 hk) hg g4.1 hy har hv) (vs := [w', w1]) ⟨hha, g4.ha hk, trivial⟩)
      (castFr ctx' env' (.int ck) (.int lk) ++ .assign2F (ty .ilp32 (.int lk)) q :: k')
    obtain ⟨-, g9⟩ := thru_castE (env := env') hc (e := .intConst ck z) (s := .int ck) (d := .int lk) (by simp [srcOk,
        kindOf]) rfl
      (show KR (.intConst ck z) (.int ck z) from rfl) (castVal_wideback hc.dm lk ck z m) hu (g8.ir (.ofWide hk hz g7))
    obtain ⟨w3, m4', g10, f3, g11, g12, g13⟩ := g9 (.assign2F (ty .ilp32 (.int lk)) q :: k')
    obtain ⟨h11, -, h12⟩ := assignVal_rel (L := False) hc (t := .int lk) rfl g12 (hq2.at g13) g11
      (fun k k' x e1 e2 => by cases e1; cases e2; exact ⟨rfl, id⟩) hst
    obtain ⟨w4, m5', g14, f4, g15, g16, g17⟩ := h12.out
    refine ⟨.retRv w4 k', m5', f4, (g2.trans (g6.trans g10)).then (.one ?_), g16, g13.trans g17, ?_⟩
    · simp only [step, bind, StateT.bind, Except.bind, g14]; rfl
    · rcases hpost with rfl | rfl
      · exact hW.ret rfl g15
      · exact .drop
  · subst hchk
    cases e
    obtain ⟨o, _, _, ho1, e, -, har⟩ := asg_trap.1 hf
    cases e
    rw [hc.dm] at ho1 har
    obtain ⟨w1, m2', g2, g3⟩ := hcast ho1 (arg2 env' (.function S [swapTy op, S] false) (fp ctx' g) w' ++
      (castFr ctx' env' (.int ck) (.int lk) ++ .assign2F (ty .ilp32 (.int lk)) q :: k'))
    obtain ⟨g4, f3, g5, -⟩ := g3.ir
    obtain ⟨fd, k1, k3, k6, okx, k7, k8, k9, k10⟩ := swap_bad (wide_iff.1 hk) hg g4.1 hy har hv
    exact g2.traps (arg2_traps (fn_traps (hs := [v, pr (rep o)]) (vs := [w', w1]) hc k1 k3 hug k7 k6 k8 k9 k10
      ⟨hha, g4.ha hk, trivial⟩ g5 _))

end

end safecc.Front.Wide
