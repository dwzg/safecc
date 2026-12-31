-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.MachAsg

/-!
# The trap of a compound assignment inside its function

A compound assignment to or with an integer of 64 bits is a call of a function
that the lowering made (`Gen.upd`). If its operator is undefined on its operands,
the function gets to the call that divides by zero (`upd_traps`), or to the
operator itself.

A run of the function might stop where there is no memory left. It does not, since
its call does not: `Rch` is a run from the call for any continuation, and with
`NoOOM` each evaluation in it ends.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp safecc.Compiler
open safecc.C.Machine (State Frame Cont step)
open safecc.Compiler.Kit (bind_ok pure_ok)
open Fp (callees calleesL calleesS)

variable {chk : Bool}

/-! ## Runs with any continuation -/

/-- The state `a` is reached from `a0`, whatever the continuation. -/
def Rch (c : Ctx Stmt) (a0 : Cont → State) (m0 : Mem) (a : Cont → State) (m : Mem) : Prop :=
  ∀ k, Go0 c (a0 k, m0) (a k, m)

/-- The machine does not run out of memory from `a0`. -/
def NoOOM (c : Ctx Stmt) (a0 : Cont → State) (m0 : Mem) : Prop :=
  ∀ n, Machine.run c n (a0 []) m0 ≠ .error .outOfMemory

section
variable {c : Ctx Stmt} {a0 : Cont → State} {m0 : Mem}

theorem Go0.toRun : ∀ {n : Nat} {a b : State × Mem}, (cLTS c).run n a = .ok b → Machine.run c n a.1 a.2 = .ok b
  | 0, _, _, h => by cases h; rfl
  | n + 1, (s, m), b, h => by
    rw [Machine.run]
    by_cases hf : s.isFinal = true
    · rw [ite_eq_left hf]
      obtain ⟨v, rfl⟩ := Machine.State.isFinal_iff.1 hf
      cases hv : (cLTS c).final (.retRv v [], m) with
      | some x => rw [LTS.run_final hv] at h; exact h
      | none =>
        have h : (match (cLTS c).final (.retRv v [], m) with
          | some _ => .ok (.retRv v [], m)
          | none => match (cLTS c).step (.retRv v [], m) with
            | .ok s' => (cLTS c).run n s'
            | .error f => .error f : Except Fault (cLTS c).S) = .ok b := h
        rw [hv] at h
        cases h
    · rw [ite_eq_right hf]
      have hn : (cLTS c).final (s, m) = none := by
        cases s with
        | retRv v k => cases k with
          | nil => exact absurd rfl hf
          | cons => rfl
        | _ => rfl
      cases hs : step c s m with
      | ok r => rw [LTS.run_succ hn (show (cLTS c).step (s, m) = .ok r from hs)] at h; exact Go0.toRun h
      | error e =>
        simp only [LTS.run, hn, show (cLTS c).step (s, m) = .error e from hs] at h; cases h

/-- A call that does not run out of memory in the interpreter does not on the machine. -/
theorem noOOM_call {fty : CType} {fv : Value} {vs : List Value} {m : Mem}
    (h : ∀ f, callFun c f fty fv vs m ≠ .error .outOfMemory) : NoOOM c (.call fty fv vs) m := by
  intro n hn
  obtain ⟨h1, h2, h3⟩ := (Machine.simAll (ctx := c) (n + 1)).call fty fv vs [] m
  cases hr : callFun c (n + 1) fty fv vs m with
  | ok r =>
    obtain ⟨k, hk⟩ := h1 r.1 r.2 hr
    exact Machine.run_final_error (F := .retRv r.1 []) rfl hk hn
  | error e =>
    by_cases he : e = .outOfFuel
    · subst he
      obtain ⟨k, s', m', hle, hk, -⟩ := h3 hr
      rw [Machine.run_mono_error c hn (show n ≤ k by omega)] at hk; cases hk
    · obtain ⟨f, rfl⟩ : ∃ f : Fault, e = f.toStop := by
        cases e with
        | outOfFuel => exact absurd rfl he
        | outOfMemory => exact ⟨.outOfMemory, rfl⟩
        | ub u => exact ⟨.ub u, rfl⟩
        | stuck s => exact ⟨.stuck s, rfl⟩
      obtain ⟨k, hk⟩ := h2 f hr
      have := Machine.run_error_unique hk hn
      subst this
      exact h _ hr

theorem Rch.refl {a : Cont → State} {m : Mem} : Rch c a m a m := fun _ => .refl
theorem Rch.go {a b : Cont → State} {m m1 : Mem} (h : Rch c a0 m0 a m) (h1 : ∀ k, Go0 c (a k, m) (b k, m1)) :
    Rch c a0 m0 b m1 := fun k => (h k).trans (h1 k)

theorem Rch.no_error {a : Cont → State} {m : Mem} (h : Rch c a0 m0 a m) (hno : NoOOM c a0 m0) : NoOOM c a m := by
  intro n hn
  obtain ⟨j, hj⟩ := h []
  have := Go0.toRun hj
  exact hno (j + n) (by rw [Machine.run_add_ok c this]; exact hn)

/-- An evaluation in such a run ends. -/
theorem Rch.eval {α : Type} {a : Cont → State} {post : α → Cont → State} {d : Nat → M α} {m : Mem} {P : α → Mem → Prop}
    (h : Rch c a0 m0 a m) (hno : NoOOM c a0 m0) (hs : ∀ n k, Machine.Sim c n (d n) (a k) (fun v => post v k))
    (hr : Run True d m P) : ∃ v m1, Rch c a0 m0 (post v) m1 ∧ P v m1 := by
  obtain ⟨N, ⟨-, e, he, h1⟩ | ⟨v, m1, h1, hp⟩⟩ := hr
  · have e0 : e = Fault.toStop .outOfMemory := by cases e <;> first | rfl | exact he.elim
    subst e0
    obtain ⟨n, hn⟩ := (hs N [] m).2.1 .outOfMemory (h1 N (Nat.le_refl N))
    exact absurd hn (h.no_error hno n)
  · refine ⟨v, m1, fun k => (h k).trans ?_, hp⟩
    obtain ⟨n, hn⟩ := (hs N k m).1 v m1 (h1 N (Nat.le_refl N))
    exact Go0.ofRun hn

theorem Rch.rv {env : Env} {e : Expr} {K : Cont} {m : Mem} {P : Value → Mem → Prop}
    (h : Rch c a0 m0 (fun k => .rv env e (K ++ k)) m) (hno : NoOOM c a0 m0) (hr : Ev True c env e m P) :
    ∃ v m1, Rch c a0 m0 (fun k => .retRv v (K ++ k)) m1 ∧ P v m1 :=
  h.eval hno (post := fun v k => .retRv v (K ++ k)) (fun n _ => (Machine.simAll n).rv env e _) hr
theorem Rch.lv {env : Env} {e : Expr} {K : Cont} {m : Mem} {P : Pointer → Mem → Prop}
    (h : Rch c a0 m0 (fun k => .lv env e (K ++ k)) m) (hno : NoOOM c a0 m0) (hr : Run True (fun f => evalLv c env f e)
        m P) :
    ∃ v m1, Rch c a0 m0 (fun k => .retLv v (K ++ k)) m1 ∧ P v m1 :=
  h.eval hno (post := fun v k => .retLv v (K ++ k)) (fun n _ => (Machine.simAll n).lv env e _) hr

/-- An action in such a run succeeds. -/
theorem Rch.act {α : Type} {a : Cont → State} {x : Act α} {g : α → Cont → State} {m : Mem} {P : α → Mem → Prop}
    (h : Rch c a0 m0 a m) (hno : NoOOM c a0 m0) (hs : ∀ k, step c (a k) = (do return g (← x) k))
    (hf : ∀ k, (a k).isFinal = false) (hx : Does True x m P) : ∃ r m1, Rch c a0 m0 (g r) m1 ∧ P r m1 := by
  rcases hx with ⟨-, e, h1, he⟩ | ⟨r, m1, h1, hp⟩
  · have e0 : e = .outOfMemory := by cases e <;> first | rfl | exact he.elim
    subst e0
    refine absurd ?_ (h.no_error hno 1)
    exact Machine.run_step_error c (hf _) (by rw [hs]; simp only [bind, StateT.bind, Except.bind, h1]) 0
  · exact ⟨r, m1, fun k => (h k).trans (Go.one (by rw [hs]; simp only [bind, StateT.bind, Except.bind, h1]; rfl) (hf
        k)).go0, hp⟩

end

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt}

local notation "RX" => R (ctx := ctx) (ctx' := ctx')
local notation "PV" => PostV (ctx := ctx) (ctx' := ctx')

/-- A call that is reached does not run out of memory. -/
theorem Rch.call_ok {c : Ctx Stmt} {a0 : Cont → State} {m0 : Mem} {fty : CType} {fv : Value} {vs : List Value} {K :
    Cont}
    {m : Mem} (h : Rch c a0 m0 (fun k => .call fty fv vs (K ++ k)) m) (hno : NoOOM c a0 m0) :
    ∀ f, callFun c f fty fv vs m ≠ .error .outOfMemory := by
  intro f hf
  obtain ⟨n, hn⟩ := ((Machine.simAll (ctx := c) f).call fty fv vs (K ++ []) m).2.1 .outOfMemory hf
  exact h.no_error hno n hn

theorem opName_isSome (op : DataModel.ArithOp) (sg : Bool) : (F ("__safecc_ll_" ++ opName chk op sg)).isSome = true :=
  opName_some op sg

/-- **An operator inside a function traps** if it is undefined on its operands: the values `o` of `A` and `y` of `B`. -/
theorem arith_traps (hc : CtxR true used gs ctx ctx') {X : Loc} {f : AllocId → AllocId} {m m2 : Mem} {a0 : Cont →
    State} {m0 : Mem}
    {env : Env} {op : DataModel.ArithOp} {ck rk : IntKind} (hch : ck.isChar = false) (hrk : rk.isChar = false) {A B er
        : Expr}
    {K : Cont} {o y : Int} (hno : NoOOM ctx' a0 m0)
    (h : Rch ctx' a0 m0 (fun k => .rv env (arithE .ilp32 true op ck A B er) (K ++ k)) m2)
    (hu : ∀ g ∈ callees (arithE .ilp32 true op ck A B er), g ∈ used) (hkr : KR er (.int rk y))
    (hA : Ev True ctx' env A m2 (PV X f m m (.int ck o)))
    (hB : ∀ f1 m1', RX X f1 m m1' → Ev True ctx' env B m1' (PV X f1 m m (.int rk y)))
    (hir : DataModel.ilp32.inRange rk y) (hkk : op.isShift = false → rk = ck)
    (har : ¬ (DataModel.ilp32.arith op ck o y).isOk = true) (k : Cont) :
    Traps ctx' (a0 k, m0) m.events := by
  unfold arithE at hu h
  by_cases hk : wide .ilp32 ck = true
  · simp only [hk, ite_true] at hu h
    -- the operands of the function, the second one as the count of a shift or itself
    have key : ∀ {t2 : CType} {B' : Expr} {P : Value → Prop}, "__safecc_ll_" ++ opName true op
        (DataModel.ilp32.isSigned ck) ∈ used →
        Rch ctx' a0 m0 (fun k => .rv env (callF (opName true op (DataModel.ilp32.isSigned ck)) S [S, t2] [A, B']) (K
            ++ k)) m2 →
        (∀ f1 m1', RX X f1 m m1' → Ev True ctx' env B' m1' fun w m2' => P w ∧ PostM (ctx := ctx) (ctx' := ctx') X f1 m
            m m2') →
        (∀ w1 w2 m3, IR ck o w1 → P w2 → Fp.Base ctx' m3 →
          (∀ f, callFun ctx' f (.function S [S, t2] false) (.ptr (fp ctx' (opName true op (DataModel.ilp32.isSigned
              ck)))) [w1, w2] m3 ≠
            .error .outOfMemory) →
          Traps ctx' (.call (.function S [S, t2] false) (.ptr (fp ctx' (opName true op (DataModel.ilp32.isSigned
              ck)))) [w1, w2] (K ++ k), m3) m3.events) →
        Traps ctx' (a0 k, m0) m.events := by
      intro t2 B' P hun h1 h2 h3
      have h4 : Rch ctx' a0 m0 (fun k => .rv env A ((.arg1F env [B'] :: .call2F (.function S [S, t2] false)
          (.ptr (fp ctx' (opName true op (DataModel.ilp32.isSigned ck)))) :: K) ++ k)) m2 :=
        h1.go fun k => (push_call hc hun (opName_isSome ..)).go0
      obtain ⟨w1, m3, h5, h6⟩ := h4.rv hno hA
      obtain ⟨h7, f1, h8, -⟩ := h6.ir
      have h9 : Rch ctx' a0 m0 (fun k => .rv env B' ((.arg1F env [] :: .arg2F w1 :: .call2F (.function S [S, t2] false)
          (.ptr (fp ctx' (opName true op (DataModel.ilp32.isSigned ck)))) :: K) ++ k)) m3 :=
        h5.go fun k => (Go.one rfl).go0.trans (Go.one rfl).go0
      obtain ⟨w2, m4, h10, h11, f2, h12, -⟩ := h9.rv hno (h2 f1 m3 h8)
      have h13 : Rch ctx' a0 m0 (fun k => .call (.function S [S, t2] false)
          (.ptr (fp ctx' (opName true op (DataModel.ilp32.isSigned ck)))) [w1, w2] (K ++ k)) m4 :=
        h10.go fun k => (Go.one rfl).go0.trans <| (Go.one rfl).go0.trans <| (Go.one rfl).go0.trans <| (Go.one
            rfl).go0.trans (Go.one rfl).go0
      rw [← h12.mr.events]
      exact (h13 k).traps (h3 w1 w2 m4 h7 h11 h12.base (h13.call_ok hno))
    cases hs : op.isShift with
    | true =>
      simp only [hs, ite_true] at hu h
      refine key (P := fun w => ∃ n, HA (.u n) w ∧ CntR true y n) (hu _ (by simp [callF, callees])) h (fun f1 m1' h1 =>
        ev_count (L := True) hc hkr hrk (fun g hg => hu g (by simp [callF, callees, calleesL, hg])) (hB f1 m1' h1)) ?_
      rintro w1 w2 m3 h1 ⟨n, h2, h3⟩ hb hno'
      have hA' : ArgR op ck y n := by
        unfold ArgR; rw [hs]; simp only [ite_true]
        obtain ⟨-, h8, h9⟩ := h3
        exact ⟨⟨h9 rfl, fun h => by rw [h8 h]; omega⟩, fun h => by rw [h8 (h9 rfl h)]; have := h9 rfl h; omega⟩
      rw [arith_ok_iff (wide_iff.1 hk) h1.1 hA'] at har
      obtain ⟨fd, g1, g2, g3, okx, g4, g5, g6, g7⟩ := op_bad (rep_lt o) (by rw [hs]; exact h3.1) har
      rw [hs] at g3 g5 g6 g7
      simp only [ite_true] at g3 g5 g6 g7
      exact fn_traps0 (hs := [pr (rep o), .u n]) (vs := [w1, w2]) hc g1 g2 (hu _ (by simp [callF, callees])) g4 g3 g5
          g6 g7
        ⟨h1.ha hk, h2, trivial⟩ hb hno' _
    | false =>
      simp only [hs, Bool.false_eq_true, ite_false] at hu h
      obtain rfl := hkk hs
      refine key (P := fun w => IR rk y w) (hu _ (by simp [callF, callees])) h (fun f1 m1' h1 =>
        (hB f1 m1' h1).mono fun _ _ h => PostV.ir h) ?_
      rintro w1 w2 m3 h1 h2 hb hno'
      rw [arith_ok_iff (y := rep y) (wide_iff.1 hk) h1.1 (by unfold ArgR; rw [hs]; exact ⟨h2.1, rfl⟩)] at har
      obtain ⟨fd, g1, g2, g3, okx, g4, g5, g6, g7⟩ := op_bad (rep_lt o) (by rw [hs]; exact rep_lt y) har
      rw [hs] at g3 g5 g6 g7
      simp only [Bool.false_eq_true, ite_false] at g3 g5 g6 g7
      exact fn_traps0 (hs := [pr (rep o), pr (rep y)]) (vs := [w1, w2]) hc g1 g2 (hu _ (by simp [callF, callees])) g4
          g3 g5 g6 g7
        ⟨h1.ha hk, h2.ha hk, trivial⟩ hb hno' _
  · have hk : wide .ilp32 ck = false := by simpa using hk
    simp only [hk, Bool.false_eq_true, ite_false] at hu h
    generalize hB' : (if op.isShift = true then narrowE .ilp32 true er B else B) = B' at hu h
    have h4 : Rch ctx' a0 m0 (fun k => .rv env A ((.binop1F op ck env B' :: K) ++ k)) m2 := h.go fun k => (Go.one
        rfl).go0
    obtain ⟨w1, m3, h5, h6⟩ := h4.rv hno hA
    obtain ⟨h7, f1, h8, -⟩ := h6.ir
    obtain ⟨rfl, -⟩ := h7.slim hk hch
    have h9 : Rch ctx' a0 m0 (fun k => .rv env B' ((.binop2F op ck o :: K) ++ k)) m3 := h5.go fun k => (Go.one (by
      show (do let a ← asIntOf ck (.int ck o); pure _ : Act State) m3 = _
      simp only [bind, StateT.bind, Except.bind, asIntOf_self]; rfl)).go0
    obtain ⟨w2, m4, h10, ⟨k3, y', rfl, hkb, har'⟩, f2, h12, -⟩ := h9.rv (P := fun w m4 => (∃ k3 y', w = .int k3 y' ∧
        (op.isShift = false → k3 = ck) ∧ ¬ (DataModel.ilp32.arith op ck o y').isOk = true) ∧
        PostM (ctx := ctx) (ctx' := ctx') X f1 m m m4) hno (by
      cases hs : op.isShift with
      | true =>
        rw [hs] at hB'
        simp only [ite_true] at hB'
        subst hB'
        refine (ev_narrow (L := True) hc hkr rfl (fun g hg => hu g (by simp [callees, hg])) (hB f1 m3 h8)).mono ?_
        rintro w m4 ⟨⟨y', -, hform, hy⟩, h7⟩
        obtain ⟨k3, rfl⟩ := hform _ _ rfl hrk
        obtain ⟨f2, h7, h8⟩ := h7
        exact ⟨⟨k3, y', rfl, nofun, narrow_bad hs hk (inRange_i64 hir) har hy⟩, f2, h7, h8⟩
      | false =>
        rw [hs] at hB'
        simp only [Bool.false_eq_true, ite_false] at hB'
        subst hB'
        obtain rfl := hkk hs
        exact (hB f1 m3 h8).mono fun w m4 h => ⟨⟨rk, y, ((PostV.ir h).1.slim hk hrk).1, fun _ => rfl, har⟩, (PostV.ir
            h).2⟩)
    rw [← h12.mr.events]
    refine (h10 k).traps ⟨_, .refl, ⟨_, _, _, rfl, ?_⟩, rfl⟩
    show ((op.isShift || decide (k3 = ck)) && _) = true
    rw [hc.tc.dm]
    cases hs : op.isShift with
    | true => simp [har']
    | false => simp [hkb hs, har']

/-- The assignment in the function traps, if the operator is undefined on the old value and the right operand. -/
theorem updAssign_traps (hc : CtxR true used gs ctx ctx') {lk ck rk : IntKind} {op : DataModel.ArithOp} {X : Loc}
    {f : AllocId → AllocId} {m m2 : Mem} {a0 : Cont → State} {m0 : Mem} {env : Env} {old : Value} {o y : Int} {oldE :
        Expr}
    {K : Cont} (hno : NoOOM ctx' a0 m0)
    (h : Rch ctx' a0 m0 (fun k => .rv env (.assign (ty .ilp32 (.int lk)) (.deref (.load (.pointer {} (ty .ilp32 (.int
        lk)))
      (.var "p"))) (updNew .ilp32 true lk op ck rk oldE)) (K ++ k)) m2)
    (hko : KT (.int lk) old) (hch : ck.isChar = false) (hrk : rk.isChar = false) (ho : opLeft? .ilp32 ck old = some o)
    (hr0 : RX X f m m2) {ip : AllocId} {ap : Allocation} (hx : (ip, ap) ∈ X.objs)
    (he : env.lookup "p" = some ⟨.alloc ip, ap.base⟩) (hl : IsLoc 4 ap) {q : Pointer}
    (hh : Holds ctx' (.pointer {} (.int lk)) (.ptr q) 4 ap.bytes) (hold : Ev True ctx' env oldE m2 (PV X f m m old))
    (hr : ∀ f1 m1', RX X f1 m m1' → Ev True ctx' env (.load (ty .ilp32 (.int rk)) (.var "r")) m1' (PV X f1 m m (.int
        rk y)))
    (hu : ∀ g ∈ callees (updNew .ilp32 true lk op ck rk oldE), g ∈ used)
    (hir : DataModel.ilp32.inRange rk y) (hkk : op.isShift = false → rk = ck)
    (har : ¬ (DataModel.ilp32.arith op ck o y).isOk = true) (k : Cont) : Traps ctx' (a0 k, m0) m.events := by
  have h1 : Rch ctx' a0 m0 (fun k => .lv env (.deref (.load (.pointer {} (ty .ilp32 (.int lk))) (.var "p")))
      ((.assign1F (ty .ilp32 (.int lk)) env (updNew .ilp32 true lk op ck rk oldE) :: K) ++ k)) m2 := h.go fun k =>
          (Go.one rfl).go0
  obtain ⟨q', m3, h2, e1, e2⟩ := h1.lv hno (lv_obj hc hr0 hx he hl hh)
  rw [e1, e2] at h2
  clear e1 e2
  unfold updNew at hu h2
  have hu1 := callees_castE (s := .int ck) (d := .int lk) hu
  let e0 : Expr := .load (.int lk) (.var "p")
  have g1 := (ev_castE (L := True) hc (e := e0) (s := .int lk) (d := .int ck) (by simp [srcOk, e0, kindOf]) rfl
    (kr_of (t := .int lk) rfl hko : KR e0 old) (Compiler.Kit.castVal_opLeft ctx (by rw [hc.dm]; exact ho) m)
    (callees_arithE hu1).1 hold).2
  have h3 : Rch ctx' a0 m0 (fun k => .rv env (arithE .ilp32 true op ck (castE .ilp32 (.int lk) (.int ck) oldE)
      (.load (ty .ilp32 (.int rk)) (.var "r")) (.load (.int rk) (.var "r")))
      ((castFr ctx' env (.int ck) (.int lk) ++ .assign2F (ty .ilp32 (.int lk)) q :: K) ++ k)) m2 := h2.go fun k => by
    rw [List.append_assoc]
    exact (Go.one rfl).go0.trans (push_castE hc hu)
  exact arith_traps hc hch hrk hno h3 hu1 (show KR (.load (.int rk) (.var "r")) (.int rk y) from rfl) g1 hr hir hkk
      har k

/-- An operator that is computed on the words with checks too is defined on all operands. -/
theorem onWords_ok {op : DataModel.ArithOp} {k : IntKind} (h : onWords true op (DataModel.ilp32.isSigned k) = true)
    (a b : Int) : (DataModel.ilp32.arith op k a b).isOk = true := by
  cases op <;> first | (cases h; done) | skip
  case add | sub =>
    simp only [DataModel.arith]
    rw [isOk_wrap]
    intro hs
    rw [hs] at h; cases h
  all_goals simp [DataModel.arith, Except.isOk, Except.toBool]

/-- **A compound assignment traps in its function.** -/
theorem upd_traps (hc : CtxR true used gs ctx ctx') {lk ck rk : IntKind} {op : DataModel.ArithOp} {post : Bool}
    (hch : ck.isChar = false) (hrk : rk.isChar = false) (hg : Linked ctx' ((Gen.upd lk op ck post rk).fn .ilp32 true))
    (hu : ∀ h ∈ calleesS ((Gen.upd lk op ck post rk).fn .ilp32 true).body, h ∈ used)
    {f : AllocId → AllocId} {m m' m0 : Mem} (hr : RX {} f m m') {p q : Pointer}
    (hq : PtrR f m.allocs.length p q) {y o : Int} {old w : Value} (hw : IR rk y w)
    (h0 : loadVal ctx (.int lk) p m = .ok (old, m0)) (ho : opLeft? .ilp32 ck old = some o)
    (hkk : op.isShift = false → rk = ck) (har : ¬ (DataModel.ilp32.arith op ck o y).isOk = true) {pf : Pointer}
    (hpf : ctx'.funPtrs.lookup (Gen.upd lk op ck post rk).name = some pf)
    (hno : ∀ j, callFun ctx' j ((Gen.upd lk op ck post rk).ty .ilp32) (.ptr pf) [.ptr q, w] m' ≠ .error .outOfMemory)
        (k : Cont) :
    Traps ctx' (.call ((Gen.upd lk op ck post rk).ty .ilp32) (.ptr pf) [.ptr q, w] k, m') m.events := by
  obtain ⟨hm0, hko, hmo, -⟩ := loadVal_src hc.dm rfl hr.mr.wf h0
  obtain rfl := hm0.symm
  have hxo : Exact (.int lk) old := by
    cases old with
    | int k x => cases hko; rfl
    | byte k x tg => cases hko.1; rfl
    | missing => exact absurd rfl hmo
    | ptr | agg | void => exact absurd rfl ((show ∀ k, CType.int lk ≠ .int k from hko) lk)
  obtain ⟨pf', idf, hpf', hidf, hfn⟩ := hg.ptr
  obtain rfl : pf = pf' := by
    have : ctx'.funPtrs.lookup (Gen.upd lk op ck post rk).name = some pf' := hpf'
    rw [hpf] at this; cases this; rfl
  generalize hfd : (Gen.upd lk op ck post rk).fn .ilp32 true = fd at *
  have htyp : (Gen.upd lk op ck post rk).ty .ilp32 = fd.type := by rw [← hfd]; rfl
  rw [htyp] at hno ⊢
  have hno := noOOM_call hno
  have hsr : sizeAlign ctx.dm ctx.tenv (.int rk) = some (DataModel.ilp32.sizeOf rk, DataModel.ilp32.sizeOf rk) :=
      by rw [hc.dm]; rfl
  have hsl : sizeAlign ctx.dm ctx.tenv (.int lk) = some (DataModel.ilp32.sizeOf lk, DataModel.ilp32.sizeOf lk) :=
      by rw [hc.dm]; rfl
  obtain ⟨_, m2, h1, ip, ap, ir, ar, k1, k2, k3, k4, k5, rfl, k6⟩ := Rch.act (c := ctx') (a0 := .call fd.type (.ptr
      pf) [.ptr q, w])
    (m0 := m') .refl hno (x := enterFun ctx' fd.type (.ptr pf) [.ptr q, w])
    (g := fun r k => .stmt r.2.1 r.1.body none (.retF r.1 r.2.2 :: k)) (fun _ => rfl) (fun _ => rfl)
    (upd_enter hc (by rw [← hfd, ty_ptr]; rfl) hpf' hidf hfn hr hq hw)
  simp only at h1
  cases post with
  | false =>
    have hin : onWords true op (DataModel.ilp32.isSigned ck) = false := by
      cases h : onWords true op (DataModel.ilp32.isSigned ck) with
      | false => rfl
      | true => exact absurd (onWords_ok h o y) har
    have hb : fd.body = .return (some (.assign (ty .ilp32 (.int lk)) (.deref (.load (.pointer {}
        (ty .ilp32 (.int lk))) (.var "p"))) (updNew .ilp32 true lk op ck rk (.load (ty .ilp32 (.int lk))
        (.deref (.load (.pointer {} (ty .ilp32 (.int lk))) (.var "p"))))))) := by
      rw [← hfd]; simp only [Gen.fn, hin, Bool.and_false, Bool.false_eq_true, ite_false]
    rw [hb] at hu h1
    refine updAssign_traps hc hno (K := [.returnF, .retF fd [ir, ip]]) (h1.go fun k => (Go.one rfl).go0) hko hch hrk
        ho k6 (by simp) rfl k1 k4
      (ev_loadObj hc k6 (by simp) rfl k1 hq k4 h0) ?_ (fun g hg => hu g (by simp [calleesS, callees, hg])) hw.1 hkk
          har k
    intro f1 m1' h1
    exact (ev_loc hc h1 (id := ir) (a := ar) (by simp) rfl (t := .int rk) rfl hsr k2 k5).mono
      fun _ _ ⟨g1, g2⟩ => ⟨f1, g1 ▸ hw, g2 ▸ h1, .refl f1 _⟩
  | true =>
    have hb : fd.body = .block [("o", ty .ilp32 (.int lk))] (.seq (.expr (.assign (ty .ilp32 (.int lk)) (.var "o")
        (.load (ty .ilp32 (.int lk)) (.deref (.load (.pointer {} (ty .ilp32 (.int lk))) (.var "p"))))))
        (.seq (.expr (.assign (ty .ilp32 (.int lk)) (.deref (.load (.pointer {}
        (ty .ilp32 (.int lk))) (.var "p"))) (updNew .ilp32 true lk op ck rk (.load (ty .ilp32 (.int lk)) (.var "o")))))
        (.return (some (.load (ty .ilp32 (.int lk)) (.var "o")))))) := by rw [← hfd]; rfl
    rw [hb] at hu h1
    have e0 : ∀ env, allocObjects ctx' env [("o", ty .ilp32 (.int lk))] =
        allocStep ctx' (env, []) ("o", ty .ilp32 (.int lk)) := fun env => by
      show List.foldlM (allocStep ctx') _ _ = _
      simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
    obtain ⟨_, m3, h2, io, ao, l1, l2, rfl, l3⟩ := h1.act hno (x := allocObjects ctx' _ [("o", ty .ilp32 (.int lk))])
      (g := fun r k => .stmt r.1 _ none (.blockF r.2 :: .retF fd [ir, ip] :: k)) (fun _ => rfl) (fun _ => rfl)
      (by rw [e0]; exact allocStep_loc hc k6 rfl (sizeOf_pos lk) hsl)
    simp only at h2
    -- the old value is kept
    let E2 : Env := [("o", ⟨.alloc io, ao.base⟩), ("r", ⟨.alloc ir, ar.base⟩), ("p", ⟨.alloc ip, ap.base⟩)]
    let e1 : Expr := .assign (ty .ilp32 (.int lk)) (.var "o")
      (.load (ty .ilp32 (.int lk)) (.deref (.load (.pointer {} (ty .ilp32 (.int lk))) (.var "p"))))
    let e2 : Expr := .assign (ty .ilp32 (.int lk)) (.deref (.load (.pointer {} (ty .ilp32 (.int lk))) (.var "p")))
      (updNew .ilp32 true lk op ck rk (.load (ty .ilp32 (.int lk)) (.var "o")))
    let s3 : Stmt := .return (some (.load (ty .ilp32 (.int lk)) (.var "o")))
    have h2 : Rch ctx' (.call fd.type (.ptr pf) [.ptr q, w]) m' (fun k => .rv E2 e1 ([.exprF, .seqF E2 (.seq (.expr
        e2) s3),
        .catchF E2 (.seq (.expr e1) (.seq (.expr e2) s3)), .blockF [io], .retF fd [ir, ip]] ++ k)) m3 :=
      h2.go fun k => (Go.one rfl).go0.trans (Go.one rfl).go0
    obtain ⟨_, m4, h3, co, vo, n0, n1, n2, n3⟩ := h2.rv hno
      (ev_updOld hc hxo l3 l2 (ip := ip) (ap := ap) (by simp) l1 (env := [("r", ⟨.alloc ir, ar.base⟩), ("p", ⟨.alloc
          ip, ap.base⟩)])
        rfl k1 hq k4 h0)
    have hold : ∀ {f1 m1 m1'}, RX ⟨[(io, { ao with bytes := co }), (ir, ar), (ip, ap)], ctx'.platform.frame fd.name⟩
        f1 m1 m1' →
        Ext f m f1 m1 → Ev True ctx' _ (.load (ty .ilp32 (.int lk)) (.var "o")) m1'
          (PV ⟨[(io, { ao with bytes := co }), (ir, ar), (ip, ap)], ctx'.platform.frame fd.name⟩ f1 m1 m1 old) :=
              fun {f1 m1 m1'} h1 hx1 =>
      (ev_loc hc h1 (id := io) (a := { ao with bytes := co }) (by simp) (env :=
        ("o", ⟨.alloc io, ao.base⟩) :: [("r", ⟨.alloc ir, ar.base⟩), ("p", ⟨.alloc ip, ap.base⟩)]) rfl
        (t := .int lk) rfl hsl n1 n2).mono fun _ _ ⟨g1, g2⟩ => ⟨f1, g1 ▸ n0.at hx1, g2 ▸ h1, .refl f1 m1⟩
    refine updAssign_traps hc hno (env := E2) (K := [.exprF, .seqF E2 s3, .catchF E2 (.seq (.expr e2) s3),
      .catchF E2 (.seq (.expr e1) (.seq (.expr e2) s3)), .blockF [io], .retF fd [ir, ip]]) (h3.go fun k =>
      (Go.one rfl).go0.trans <| (Go.one rfl).go0.trans <| (Go.one rfl).go0.trans (Go.one rfl).go0) hko hch hrk ho n3
      (ip := ip) (ap := ap) (by simp) rfl k1 k4 (hold n3 (.refl f m)) ?_ (fun g hg => hu g (by simp [calleesS,
          callees, hg])) hw.1 hkk har k
    intro f1 m1' h1
    exact (ev_loc hc h1 (id := ir) (a := ar) (by simp) rfl (t := .int rk) rfl hsr k2 k5).mono
      fun _ _ ⟨g1, g2⟩ => ⟨f1, g1 ▸ hw, g2 ▸ h1, .refl f1 _⟩

end

/-! ## The frames of the call -/

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt} [hL : Spare False {} used gs ctx ctx']

local notation "RR" => R (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "O0" => Ok0 chk used gs ctx ctx'
local notation "O1" => Ok1 chk used gs ctx ctx'

omit hL in
/-- A compound assignment that gives the old value does the same as one that gives the new one (§6.5.2.4p2). -/
theorem asg_post {lk ck : IntKind} {op : DataModel.ArithOp} {post : Bool} {p : Pointer} {old v r : Value} {m m1 : Mem}
    (h : assignOpVal ctx lk op ck post p old v m = .ok (r, m1)) (post' : Bool) :
    ∃ r', assignOpVal ctx lk op ck post' p old v m = .ok (r', m1) := by
  unfold assignOpVal at h ⊢
  simp only [bind, StateT.bind, Except.bind] at h ⊢
  cases h1 : opLeft ctx.dm ck old m with
  | error e => rw [h1] at h; cases h
  | ok a =>
    simp only [h1] at h ⊢
    cases h2 : (if op.isShift = true then asPromInt v else asIntOf ck v : Act Int) a.2 with
    | error e => rw [h2] at h; cases h
    | ok b =>
      simp only [h2] at h ⊢
      cases h3 : (liftUB (ctx.dm.arith op ck a.1 b.1) : Act Int) b.2 with
      | error e => rw [h3] at h; cases h
      | ok d =>
        simp only [h3] at h ⊢
        cases h4 : storeVal ctx (.int lk) p (.int lk (ctx.dm.convert lk d.1)) d.2 with
        | error e => rw [h4] at h; cases h
        | ok e => simp only [h4] at h ⊢; cases h; exact ⟨_, rfl⟩

/-- **Compound assignment as the call of a function** that gets the address of the object and the right operand. -/
theorem ok_asgF (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {env env' : Env} {lk ck : IntKind}
    (hch : ck.isChar = false) {op : DataModel.ArithOp} {post post' : Bool} {r : Expr} (hpr : promoted r = true) {W :
        Wait}
    (hW : WK (some lk) W) (hpost : post' = post ∨ W = .drop) (h2 : EOk chk used gs r)
    (hg : Gen.upd lk op ck post' (rkOf r ck) ∈ gs) {pf : Pointer}
    (hpf : ctx'.funPtrs.lookup (Gen.upd lk op ck post' (rkOf r ck)).name = some pf) (he : EnvR f0 m0.allocs.length env
        env') :
    O1 f0 m0 (.assignOp1F lk op ck post env r) [.addrF, .arg1F env' [expr .ilp32 chk r],
      .call2F ((Gen.upd lk op ck post' (rkOf r ck)).ty .ilp32) (.ptr pf)] .lval W := by
  refine ok1_place (P := Obj) (.inl rfl) (φ2 := fun p => .assignOp2F lk op ck post p) (fun _ _ => rfl) he (.val h2)
      fun {f m m' p q} h3 h4 hq _ k' =>
    ⟨m', f, arg2 env' ((Gen.upd lk op ck post' (rkOf r ck)).ty .ilp32) pf (.ptr q),
      (Go.one rfl).trans <| (Go.one rfl).go0.trans (Go.one rfl).go0, h4, .refl f _, ?_⟩
  refine ok0_mid (x := loadVal ctx (.int lk) p) (φ3 := fun old => .assignOp3F lk op ck post p old) (fun _ _ => rfl)
    (fun {f m m' v w old m1} g1 hrr h3 h4 h5 => ?_) fun v => by cases v <;> rfl
  obtain ⟨e1, hko, -⟩ := loadVal_src hc.dm rfl hrr.mr.wf h5
  obtain rfl := e1.symm
  refine ⟨rfl, fun k k' => ⟨.args env' [] (.arg2F w :: .arg2F (.ptr q) :: .call2F ((Gen.upd lk op ck post' (rkOf r
      ck)).ty .ilp32)
    (.ptr pf) :: k'), m', f, .inl (.one rfl), hrr, .refl f _, ?_⟩⟩
  have hcall : Go ctx' (.args env' [] (.arg2F w :: .arg2F (.ptr q) :: .call2F ((Gen.upd lk op ck post' (rkOf r ck)).ty
      .ilp32)
      (.ptr pf) :: k'), m') (.call ((Gen.upd lk op ck post' (rkOf r ck)).ty .ilp32) (.ptr pf) [.ptr q, w] k', m') :=
    (Go.one rfl).trans <| (Go.one rfl).go0.trans <| (Go.one rfl).go0.trans (Go.one rfl).go0
  by_cases hint : ∀ k y, v ≠ .int k y
  · exact asg_stuck hc.dm hint
  obtain ⟨k2, y, rfl⟩ : ∃ k y, v = .int k y := by
    simp only [Classical.not_forall, Classical.not_not] at hint; exact hint
  have hkr := ko_iff.1 h4
  have hpr2 : k2.isChar = false := by unfold promoted at hpr; rw [hkr.kind] at hpr; simpa using hpr
  have hrk : rkOf r ck = k2 := by unfold rkOf; rw [hkr.kind]; rfl
  rw [hrk] at hg hpf hcall ⊢
  obtain ⟨hlink, hbody⟩ := hc.gens _ hg
  have hfine : ∀ j, callFun ctx' j ((Gen.upd lk op ck post' k2).ty .ilp32) (.ptr pf) [.ptr q, w] m' ≠ .error
      .outOfMemory :=
    (hrr.fine (L := False) (used := used) (gs := gs) (.inr (List.mem_map_of_mem hg)) hpf _ _).resolve_left id
  refine ⟨fun s1 m1 h => ?_, fun hchk ⟨v', φ', k0, e, hf⟩ => ?_⟩
  · obtain ⟨r1, h10, rfl⟩ := act_step (x := assignOpVal ctx lk op ck post p old (.int k2 y)) (g := fun r => .retRv r
        k) h
    obtain ⟨r2, h11⟩ := asg_post h10 post'
    obtain ⟨pf', hpf', hkt, hrun⟩ := upd_call hc hch hpr2 hlink hbody hrr (hq.at g1) (IR.of h3) h5 h11
    rw [hpf] at hpf'; cases hpf'
    obtain ⟨w2, m2', h12, f3, h13, h14, h15⟩ := Go.call (hrun.strong (L := False) (.inr hfine)) k'
    refine ⟨.retRv w2 k', m2', f3, hcall.trans h12.go0, h14, h15, ?_⟩
    rcases hpost with rfl | rfl
    · rw [h10] at h11; cases h11
      exact hW.ret hkt.ko h13
    · exact .drop
  · subst hchk
    cases e
    obtain ⟨o, _, _, ho1, e, hkk, har⟩ := asg_trap.1 hf
    cases e
    rw [hc.dm] at ho1 har
    exact hcall.go0.traps (upd_traps hc hch hpr2 hlink hbody hrr (hq.at g1) (IR.of h3) h5 ho1 hkk har hpf hfine k')

/-- **A volatile read of a wide integer** (§6.7.3p7), as the call of the function that gets the address. -/
theorem ok_vloadW (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {env' : Env} {lk : IntKind}
    (hw : wide .ilp32 lk = true) {W : Wait} (hW : WK (some lk) W) (hg : Gen.vld ∈ gs) {pf : Pointer}
    (hpf : ctx'.funPtrs.lookup Gen.vld.name = some pf) :
    O0 f0 m0 (.vloadF (.int lk)) [.addrF, .arg1F env' [], .call2F (Gen.vld.ty .ilp32) (.ptr pf)] .lval W := by
  intro f m m' k k' s t' h1 h2 h3
  cases h3 with
  | lval hq =>
  rename_i p q
  refine ⟨fun s1 m1 h4 => ?_, fun _ ⟨v', φ', k2, e, hf⟩ => by cases e⟩
  obtain ⟨r, h5, rfl⟩ := act_step (x := volatileRead ctx (.int lk) p) (g := fun r => .retRv r k) h4
  obtain ⟨hlink, hbody⟩ := hc.gens _ hg
  obtain ⟨pf', hpf', hkt, hrun⟩ := vld_call hc hw hlink hbody h2 hq h5
  rw [hpf] at hpf'; cases hpf'
  have hfine : ∀ j, callFun ctx' j (Gen.vld.ty .ilp32) (.ptr pf) [.ptr q] m' ≠ .error .outOfMemory :=
    (h2.fine (L := False) (used := used) (gs := gs) (.inr (List.mem_map_of_mem hg)) hpf _ _).resolve_left id
  obtain ⟨w, m1', h6, f1, h7, h8, h9⟩ := Go.call (hrun.strong (L := False) (.inr hfine)) k'
  refine ⟨.retRv w k', m1', f1, .inl ?_, h8, h9, .ret (hW.ret hkt.ko h7)⟩
  exact (Go.one rfl).trans <| (Go.one rfl).go0.trans <| (Go.one rfl).go0.trans <| (Go.one rfl).go0.trans <|
    (Go.one rfl).go0.trans h6.go0

/-- **A volatile write of a wide integer** (§6.7.3p7), as the call of the function that gets the address and the
value. -/
theorem ok_vstoreW (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {env env' : Env} {lk : IntKind}
    (hw : wide .ilp32 lk = true) {r : Expr} {W : Wait} (hW : WK (some lk) W) (h2 : EOk chk used gs r)
    (hf : fits .ilp32 (.int lk) r = true) (hg : Gen.vst ∈ gs) {pf : Pointer}
    (hpf : ctx'.funPtrs.lookup Gen.vst.name = some pf) (he : EnvR f0 m0.allocs.length env env') :
    O1 f0 m0 (.vstore1F (.int lk) env r) [.addrF, .arg1F env' [expr .ilp32 chk r],
      .call2F (Gen.vst.ty .ilp32) (.ptr pf)] .lval W := by
  refine ok1_place (P := Obj) (.inl rfl) (φ2 := fun p => .vstore2F (.int lk) p) (fun _ _ => rfl) he (.val h2)
      fun {f m m' p q} h3 h4 hq _ k' =>
    ⟨m', f, arg2 env' (Gen.vst.ty .ilp32) pf (.ptr q),
      (Go.one rfl).trans <| (Go.one rfl).go0.trans (Go.one rfl).go0, h4, .refl f _, ?_⟩
  refine ok0_act hW (by simp [arg2]) (x := volatileWrite ctx (.int lk) p) (fun _ _ => rfl)
    (fun {f1 m1 m1' v w r1 m2} k6 h2 h3 h4 h5 => ?_) fun _ _ _ _ _ => noTrap (by cases ‹Value› <;> rfl)
  obtain ⟨rk, y, rfl, hrk⟩ := vstore_operand hc.dm hw ((ko_iff.1 h4).fit hf) h5
  obtain ⟨hlink, -⟩ := hc.gens _ hg
  obtain ⟨pf', hpf', hkt, hrun⟩ := vst_call hc hw hrk hlink h2 (hq.at k6) (IR.of h3) h5
  rw [hpf] at hpf'; cases hpf'
  have hfine : ∀ j, callFun ctx' j (Gen.vst.ty .ilp32) (.ptr pf) [.ptr q, w] m1' ≠ .error .outOfMemory :=
    (h2.fine (L := False) (used := used) (gs := gs) (.inr (List.mem_map_of_mem hg)) hpf _ _).resolve_left id
  refine ⟨hkt.ko, fun k => ?_⟩
  obtain ⟨w1, m3, h6, h7⟩ := Go.call (hrun.strong (L := False) (.inr hfine)) k
  exact ⟨w1, m3, (Go.one rfl).go0.trans <| (Go.one rfl).go0.trans <| (Go.one rfl).go0.trans <|
    (Go.one rfl).go0.trans <| (Go.one rfl).go0.trans h6.go0, h7⟩

end

end safecc.Front.Wide
