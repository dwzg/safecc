-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Kinds

/-!
# The simulation: the step for expressions

One unit of fuel more for the evaluation of lvalues, values and arguments
(`Sim`, `sim_lv`, `sim_rv`, `sim_args`), given all evaluations with less.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp
open safecc.Compiler.Kit (bind_ok pure_ok)
open Fp (callees calleesL calleesS)

section
variable (used : List Ident) (gs : List Gen) (ctx ctx' : Ctx Stmt)

local notation "RR" => R (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PM" => PostM (ctx := ctx) (ctx' := ctx') ({} : Loc)

/-- **The simulation** for evaluations of the core program with the fuel
`n`: where one succeeds, the lowered program does the same, from a related
memory, or stops at a limit. -/
structure Sim (n : Nat) : Prop where
  lv : ∀ {env env' : Env} {e : Expr} {f : AllocId → AllocId} {m m' m1 : Mem} {p : Pointer},
    okE .ilp32 e = true → (∀ g ∈ callees (expr .ilp32 e), g ∈ used) → (∀ g ∈ gensE .ilp32 e, g ∈ gs) →
    EnvR env env' → RR f m m' → evalLv ctx env n e m = .ok (p, m1) →
    Run (fun k => evalLv ctx' env' k (expr .ilp32 e)) m' fun q m1' =>
      (q.addr = p.addr ∧ p.addr < 4294967296) ∧ PM f m m1 m1'
  rv : ∀ {env env' : Env} {e : Expr} {f : AllocId → AllocId} {m m' m1 : Mem} {v : Value},
    okE .ilp32 e = true → (∀ g ∈ callees (expr .ilp32 e), g ∈ used) → (∀ g ∈ gensE .ilp32 e, g ∈ gs) →
    EnvR env env' → RR f m m' → evalRv ctx env n e m = .ok (v, m1) →
    Ev ctx' env' (expr .ilp32 e) m' fun w m1' => VR v w ∧ PM f m m1 m1'
  args : ∀ {env env' : Env} {es : List Expr} {f : AllocId → AllocId} {m m' m1 : Mem} {vs : List Value},
    okEs .ilp32 es = true → (∀ g ∈ calleesL (exprs .ilp32 es), g ∈ used) → (∀ g ∈ gensEs .ilp32 es, g ∈ gs) →
    EnvR env env' → RR f m m' → evalArgs ctx env n es m = .ok (vs, m1) →
    Run (fun k => evalArgs ctx' env' k (exprs .ilp32 es)) m' fun ws m1' => VRs vs ws ∧ PM f m m1 m1'
  call : ∀ {fty : CType} {fv fw : Value} {vs ws : List Value} {f : AllocId → AllocId} {m m' m1 : Mem} {v : Value},
    tyOk fty = true → VR fv fw → VRs vs ws → (∀ r ps va, fty = .function r ps va → Fits ps vs) → RR f m m' →
    callFun ctx n fty fv vs m = .ok (v, m1) →
    Run (fun k => callFun ctx' k (ty .ilp32 fty) fw ws) m' fun w m1' => VR v w ∧ PM f m m1 m1'
  exec : ∀ {rv : Bool} {env env' : Env} {s : Stmt} {tgt : Option Label} {f : AllocId → AllocId} {m m' m1 : Mem}
    {o : Outcome}, okS .ilp32 rv s = true → (∀ g ∈ calleesS (stmt .ilp32 s), g ∈ used) →
    (∀ g ∈ gensS .ilp32 s, g ∈ gs) → (∀ l, tgt = some l → s.hasLabel l = true) → EnvR env env' → RR f m m' →
    execStmt ctx env n s tgt m = .ok (o, m1) →
    Run (fun k => execStmt ctx' env' k (stmt .ilp32 s) tgt) m' fun o' m1' => OutR o o' ∧ PM f m m1 m1'

end

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt}

local notation "RR" => R (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PM" => PostM (ctx := ctx) (ctx' := ctx') ({} : Loc)

theorem sim_zero : Sim used gs ctx ctx' 0 where
  lv := fun _ _ _ _ _ h => by rw [evalLv] at h; cases h
  rv := fun _ _ _ _ _ h => by rw [evalRv] at h; cases h
  args := fun _ _ _ _ _ h => by rw [evalArgs] at h; cases h
  call := fun _ _ _ _ _ h => by rw [callFun] at h; cases h
  exec := fun _ _ _ _ _ _ h => by rw [execStmt] at h; cases h

/-- The step for lvalues (§6.3.2.1p1). -/
theorem sim_lv (hc : CtxR used gs ctx ctx') {n : Nat} (ih : Sim used gs ctx ctx' n) {env env' : Env} {e : Expr}
    {f : AllocId → AllocId} {m m' m1 : Mem} {p : Pointer} (hok : okE .ilp32 e = true)
    (hu : ∀ g ∈ callees (expr .ilp32 e), g ∈ used) (hg : ∀ g ∈ gensE .ilp32 e, g ∈ gs) (he : EnvR env env')
    (hr : RR f m m') (h : evalLv ctx env (n + 1) e m = .ok (p, m1)) :
    Run (fun k => evalLv ctx' env' k (expr .ilp32 e)) m' fun q m1' =>
      (q.addr = p.addr ∧ p.addr < 4294967296) ∧ PM f m m1 m1' := by
  cases e with
  | var x =>
    rw [evalLv] at h
    obtain ⟨rfl, q, h1, h2, h3⟩ := lookupVar_rel hc he (act_ok h) m'
    simp only [expr]
    exact Run.succ (d := fun _ => act (lookupVar ctx' env' x)) (fun f => by rw [evalLv])
      (Run.act (.ok h1 ⟨⟨h2, h3⟩, .refl hr⟩))
  | deref e =>
    rw [evalLv] at h
    simp only [expr, callees, okE, gensE] at hu hok hg ⊢
    obtain ⟨v, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨rfl, rfl⟩ := asPtr_ok (act_ok h2)
    refine Run.succ (d := fun f => evalRv ctx' env' f (expr .ilp32 e) >>= fun v => act (asPtr v))
      (fun f => by rw [evalLv]) ?_
    refine Run.andThen (ih.rv hok hu hg he hr h1) ?_
    rintro w m1' ⟨⟨k1, q, rfl, k2⟩, k3⟩
    exact .ok rfl ⟨⟨k2, k1⟩, k3⟩
  | member e k tg fd =>
    rw [evalLv] at h
    simp only [expr, callees, okE, gensE, Bool.and_eq_true, bne_iff_ne, ne_eq] at hu hok hg ⊢
    obtain ⟨q, m2, h1, h2⟩ := bindM_ok h
    refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 e) >>= fun p => act (memberPtr ctx' p k tg fd))
      (fun f => by rw [evalLv]) ?_
    refine Run.andThen (ih.lv hok.2 hu hg he hr h1) ?_
    rintro q' m1' ⟨⟨k1, -⟩, k3⟩
    obtain ⟨rfl, r', k4, k5, k6⟩ := memberPtr_rel hc hok.1 k1 (act_ok h2) m1'
    exact .ok k4 ⟨⟨k5, k6⟩, k3⟩
  | _ => simp only [evalLv] at h; cases h

/-- The step for arguments (§6.5.2.2p4). -/
theorem sim_args {n : Nat} (ih : Sim used gs ctx ctx' n) {env env' : Env} {es : List Expr}
    {f : AllocId → AllocId} {m m' m1 : Mem} {vs : List Value} (hok : okEs .ilp32 es = true)
    (hu : ∀ g ∈ calleesL (exprs .ilp32 es), g ∈ used) (hg : ∀ g ∈ gensEs .ilp32 es, g ∈ gs) (he : EnvR env env')
    (hr : RR f m m') (h : evalArgs ctx env (n + 1) es m = .ok (vs, m1)) :
    Run (fun k => evalArgs ctx' env' k (exprs .ilp32 es)) m' fun ws m1' => VRs vs ws ∧ PM f m m1 m1' := by
  cases es with
  | nil =>
    rw [evalArgs] at h
    cases h
    simp only [exprs]
    exact Run.succ (d := fun _ => pure []) (fun f => by rw [evalArgs]) (Run.pure ⟨trivial, .refl hr⟩)
  | cons e es =>
    rw [evalArgs] at h
    simp only [exprs, calleesL, okEs, gensEs, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨v, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨vs', m3, h3, h4⟩ := bindM_ok h2
    cases h4
    refine Run.succ (d := fun f => evalRv ctx' env' f (expr .ilp32 e) >>= fun v =>
      evalArgs ctx' env' f (exprs .ilp32 es) >>= fun vs => pure (v :: vs)) (fun f => by rw [evalArgs]) ?_
    refine Run.bind (ih.rv hok.1 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1) ?_
    rintro w m1' ⟨k1, f1, k2, k3⟩
    refine Run.bind (ih.args hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) he k2 h3) ?_
    rintro ws m2' ⟨k4, k5⟩
    exact Run.pure ⟨⟨k1, k4⟩, .trans k3 k5⟩

theorem CtxR.src (hc : CtxR used gs ctx ctx') (n : Nat) : Src ctx n :=
  Wide.src (fun id fd h => (hc.funcs id fd h).imp_right (·.1)) n

/-- The conversion of a value to a truth value of type `int`. -/
theorem truthVal_ok {v r : Value} {m m1 : Mem} (h : truthVal v m = .ok (r, m1)) :
    ∃ b, truth v m = .ok (b, m1) ∧ r = intVal b := by
  unfold truthVal at h
  obtain ⟨b, m2, h1, h2⟩ := bind_ok h
  cases h2
  exact ⟨b, h1, rfl⟩

theorem run_assoc {α β γ : Type} {c : Nat → M α} {d : Nat → α → M β} {e : Nat → β → M γ} {m : Mem}
    {P : γ → Mem → Prop} (h : Run (fun f => (c f >>= d f) >>= e f) m P) :
    Run (fun f => c f >>= fun a => d f a >>= e f) m P := by
  have : (fun f => c f >>= fun a => d f a >>= e f) = fun f => (c f >>= d f) >>= e f := by
    funext f; rw [bind_assoc]
  rw [this]; exact h

theorem act_bind {α β : Type} (x : Act α) (y : α → Act β) :
    (act x >>= fun a => act (y a)) = act (x >>= y) := by
  funext m
  simp only [bind, StateT.bind, Except.bind, act]
  cases x m <;> rfl

/-- The step for values (§6.5). -/
theorem sim_rv (hc : CtxR used gs ctx ctx') {n : Nat} (ih : Sim used gs ctx ctx' n) {env env' : Env} {e : Expr}
    {f : AllocId → AllocId} {m m' m1 : Mem} {v : Value} (hok : okE .ilp32 e = true)
    (hu : ∀ g ∈ callees (expr .ilp32 e), g ∈ used) (hg : ∀ g ∈ gensE .ilp32 e, g ∈ gs) (he : EnvR env env')
    (hr : RR f m m') (h : evalRv ctx env (n + 1) e m = .ok (v, m1)) :
    Ev ctx' env' (expr .ilp32 e) m' fun w m1' => VR v w ∧ PM f m m1 m1' := by
  have hsrc := hc.src n
  cases e with
  | intConst k x =>
    rw [evalRv] at h
    obtain ⟨rfl, rfl, hx⟩ := constVal_ok (act_ok h)
    rw [hc.dm] at hx
    simp only [expr] at hu ⊢
    by_cases hk : wide .ilp32 k = true
    · rw [ite_eq_left hk] at hu ⊢; exact ev_constW hc hk hx hu hr
    · rw [ite_eq_right hk]; exact Ev.const hc hx ⟨.int (by simpa using hk) hx, .refl hr⟩
  | nullPtr t =>
    rw [evalRv] at h; cases h
    simp only [expr]
    exact Run.succ (d := fun _ => pure (.ptr .null)) (fun f => by rw [evalRv])
      (Run.pure ⟨⟨by decide, .null, rfl, rfl⟩, .refl hr⟩)
  | funcAddr g =>
    rw [evalRv] at h
    obtain ⟨rfl, -, w, h1, h2⟩ := funcVal_rel hc (act_ok h) m'
    simp only [expr]
    exact Run.succ (d := fun _ => act (funcVal ctx' g)) (fun f => by rw [evalRv]) (Run.act (.ok h1 ⟨h2, .refl hr⟩))
  | load t e =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE, Bool.and_eq_true] at hu hok hg ⊢
    obtain ⟨p, m2, h1, h2⟩ := bindM_ok h
    refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 e) >>= fun p => act (loadVal ctx' (ty .ilp32 t) p))
      (fun f => by rw [evalRv]) ?_
    refine Run.andThen (ih.lv hok.2 hu hg he hr h1) ?_
    rintro q m1' ⟨⟨k1, -⟩, f1, k2, k3⟩
    obtain ⟨rfl, -, -, -, k4⟩ := loadVal_rel hc hok.1 k2 k1 (act_ok h2)
    exact k4.mono fun _ _ ⟨l1, l2⟩ => ⟨l2, l1 ▸ ⟨f1, k2, k3⟩⟩
  | addrOf e =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE] at hu hok hg ⊢
    obtain ⟨p, m2, h1, h2⟩ := bindM_ok h
    cases h2
    refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 e) >>= fun p => pure (.ptr p))
      (fun f => by rw [evalRv]) ?_
    refine Run.bind (ih.lv hok hu hg he hr h1) ?_
    rintro q m1' ⟨⟨k1, k2⟩, k3⟩
    exact Run.pure ⟨⟨k2, q, rfl, k1⟩, k3⟩
  | decay e =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE] at hu hok hg ⊢
    obtain ⟨p, m2, h1, h2⟩ := bindM_ok h
    cases h2
    refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 e) >>= fun p => pure (.ptr p))
      (fun f => by rw [evalRv]) ?_
    refine Run.bind (ih.lv hok hu hg he hr h1) ?_
    rintro q m1' ⟨⟨k1, k2⟩, k3⟩
    exact Run.pure ⟨⟨k2, q, rfl, k1⟩, k3⟩
  | unop op k e =>
    rw [evalRv] at h
    simp only [expr, okE, gensE] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    have h2 := act_ok h2
    by_cases hk : wide .ilp32 k = true
    · rw [ite_eq_left hk] at hu ⊢
      have h3 := ih.rv hok (fun g h => hu g (by simp only [callF, callees, calleesL, List.mem_append]; simp [h])) hg he hr h1
      obtain ⟨rfl, -, h4⟩ := ev_unopW hc hk h2 hu h3
      cases op <;> exact h4
    · rw [ite_eq_right hk] at hu ⊢
      refine Run.succ (d := fun f => evalRv ctx' env' f (expr .ilp32 e) >>= fun v => act (unopVal ctx' op k v))
        (fun f => by rw [evalRv]) ?_
      refine Run.andThen (ih.rv hok (by simpa only [callees] using hu) hg he hr h1) ?_
      rintro w m1' ⟨k1, k2⟩
      obtain ⟨rfl, -, k3, k4⟩ := unopVal_rel hc (by simpa using hk) k1 h2 m1'
      exact .ok k3 ⟨k4, k2⟩
  | lnot e =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    have h2 := act_ok h2
    unfold lnotVal at h2
    obtain ⟨b, m3, h3, h4⟩ := bind_ok h2
    cases h4
    have h5 := ih.rv hok (callees_scalarE hu) hg he hr h1
    obtain ⟨rfl, h6⟩ := run_scalar hc (hsrc.rv hok h1) h3 hu h5
    refine Run.succ (d := fun f => (evalRv ctx' env' f (scalarE .ilp32 e (expr .ilp32 e)) >>= fun v => act (truth v)) >>=
      fun b => pure (intVal !b)) (fun f => by
        rw [evalRv, bind_assoc]; congr 1; funext v
        unfold lnotVal; exact (act_bind _ _).symm) ?_
    refine Run.bind h6 ?_
    rintro _ m1' ⟨rfl, k1⟩
    exact Run.pure ⟨intVal_VR _, k1⟩
  | binop op k a b =>
    rw [evalRv] at h
    simp only [expr, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨x, m3, h3, h4⟩ := bindM_ok h2
    obtain ⟨rfl, rfl⟩ := asIntOf_ok (act_ok h3)
    obtain ⟨v2, m4, h5, h6⟩ := bindM_ok h4
    obtain ⟨c1, c2⟩ := callees_arithE hu
    obtain ⟨rfl, -, h7⟩ := ev_arithE hc (hsrc.rv hok.2 h5) (act_ok h6) hu
      (ih.rv hok.1 c1 (fun g h => hg g (.inl h)) he hr h1)
      (fun f1 m1' hr1 => ih.rv hok.2 c2 (fun g h => hg g (.inr h)) he hr1 h5)
    exact h7
  | cmp op k a b =>
    rw [evalRv] at h
    simp only [expr, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨x, m3, h3, h4⟩ := bindM_ok h2
    obtain ⟨rfl, rfl⟩ := asIntOf_ok (act_ok h3)
    obtain ⟨v2, m4, h5, h6⟩ := bindM_ok h4
    have h6 := act_ok h6
    by_cases hk : wide .ilp32 k = true
    · rw [ite_eq_left hk] at hu ⊢
      obtain ⟨rfl, y, rfl, rfl⟩ := cmpVal_ok h6
      exact ev_cmpW hc hk hu
        (ih.rv hok.1 (fun g h => hu g (by simp [callF, callees, calleesL, h])) (fun g h => hg g (.inl h)) he hr h1)
        (fun f1 m1' hr1 => ih.rv hok.2 (fun g h => hu g (by simp [callF, callees, calleesL, h]))
          (fun g h => hg g (.inr h)) he hr1 h5)
    · rw [ite_eq_right hk] at hu ⊢
      simp only [callees, List.mem_append] at hu
      have hk : wide .ilp32 k = false := by simpa using hk
      refine Run.succ (d := fun f => evalRv ctx' env' f (expr .ilp32 a) >>= fun v1 => act (asIntOf k v1) >>= fun x =>
        evalRv ctx' env' f (expr .ilp32 b) >>= fun v2 => act (cmpVal op k x v2)) (fun f => by rw [evalRv]) ?_
      refine Run.bind (ih.rv hok.1 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1) ?_
      rintro w m1' ⟨k1, f1, k2, k3⟩
      obtain ⟨rfl, -⟩ := k1.slim hk
      refine Run.bind (Run.act (P := fun y m' => y = x ∧ m' = m1') (.ok (asIntOf_self ..) ⟨rfl, rfl⟩)) ?_
      rintro _ m1' ⟨rfl, rfl⟩
      refine Run.andThen (ih.rv hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) he k2 h5) ?_
      rintro w m2' ⟨k4, k5⟩
      obtain ⟨rfl, -, k6, k7⟩ := cmpVal_rel hk k4 h6 m2'
      exact .ok k6 ⟨k7, .trans k3 k5⟩
  | ptrCmp op a b =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨x, m3, h3, h4⟩ := bindM_ok h2
    obtain ⟨rfl, rfl⟩ := asPtr_ok (act_ok h3)
    obtain ⟨v2, m4, h5, h6⟩ := bindM_ok h4
    have h6 := act_ok h6
    refine Run.succ (d := fun f => evalRv ctx' env' f (expr .ilp32 a) >>= fun v1 => act (asPtr v1) >>= fun x =>
      evalRv ctx' env' f (expr .ilp32 b) >>= fun v2 => act (ptrCmpVal op x v2)) (fun f => by rw [evalRv]) ?_
    refine Run.bind (ih.rv hok.1 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1) ?_
    rintro w m1' ⟨⟨-, q, rfl, hq⟩, f1, k2, k3⟩
    refine Run.bind (Run.act (P := fun y m' => y = q ∧ m' = m1') (.ok rfl ⟨rfl, rfl⟩)) ?_
    rintro _ m1' ⟨rfl, rfl⟩
    refine Run.andThen (ih.rv hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) he k2 h5) ?_
    rintro w m2' ⟨k4, k5⟩
    obtain ⟨rfl, -, k6⟩ := ptrCmpVal_rel hq k4 h6 m2'
    exact k6.mono fun _ _ ⟨l1, l2⟩ => ⟨l1, l2 ▸ .trans k3 k5⟩
  | ptrDiff t a b =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨x, m3, h3, h4⟩ := bindM_ok h2
    obtain ⟨rfl, rfl⟩ := asPtr_ok (act_ok h3)
    obtain ⟨v2, m4, h5, h6⟩ := bindM_ok h4
    have h6 := act_ok h6
    refine Run.succ (d := fun f => evalRv ctx' env' f (expr .ilp32 a) >>= fun v1 => act (asPtr v1) >>= fun x =>
      evalRv ctx' env' f (expr .ilp32 b) >>= fun v2 => act (ptrDiffVal ctx' (ty .ilp32 t) x v2))
      (fun f => by rw [evalRv]) ?_
    refine Run.bind (ih.rv hok.1.2 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1) ?_
    rintro w m1' ⟨⟨-, q, rfl, hq⟩, f1, k2, k3⟩
    refine Run.bind (Run.act (P := fun y m' => y = q ∧ m' = m1') (.ok rfl ⟨rfl, rfl⟩)) ?_
    rintro _ m1' ⟨rfl, rfl⟩
    refine Run.andThen (ih.rv hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) he k2 h5) ?_
    rintro w m2' ⟨k4, k5⟩
    obtain ⟨rfl, -, k6⟩ := ptrDiffVal_rel hc hok.1.1 hq k4 h6 m2'
    exact k6.mono fun _ _ ⟨l1, l2⟩ => ⟨l1, l2 ▸ .trans k3 k5⟩
  | ptrAdd t a b =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨x, m3, h3, h4⟩ := bindM_ok h2
    obtain ⟨rfl, rfl⟩ := asPtr_ok (act_ok h3)
    obtain ⟨v2, m4, h5, h6⟩ := bindM_ok h4
    have h6 := act_ok h6
    -- the integer
    obtain ⟨k, y, rfl⟩ : ∃ k y, v2 = .int k y := by
      unfold ptrAddVal at h6
      obtain ⟨_, _, h7, -⟩ := bind_ok h6
      obtain ⟨⟨k, e⟩, -⟩ := Compiler.Kit.asInt_ok h7
      exact ⟨k, _, e⟩
    refine Run.succ (d := fun f => evalRv ctx' env' f (expr .ilp32 a) >>= fun v1 => act (asPtr v1) >>= fun x =>
      evalRv ctx' env' f (narrowE .ilp32 b (expr .ilp32 b)) >>= fun v2 => act (ptrAddVal ctx' (ty .ilp32 t) x v2))
      (fun f => by rw [evalRv]) ?_
    refine Run.bind (ih.rv hok.1.2 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1) ?_
    rintro w m1' ⟨⟨-, q, rfl, hq⟩, f1, k2, k3⟩
    refine Run.bind (Run.act (P := fun y m' => y = q ∧ m' = m1') (.ok rfl ⟨rfl, rfl⟩)) ?_
    rintro _ m1' ⟨rfl, rfl⟩
    have hub : ∀ g ∈ callees (narrowE .ilp32 b (expr .ilp32 b)), g ∈ used := fun g h => hu g (.inr h)
    refine Run.andThen (ev_narrow hc (hsrc.rv hok.2 h5) hub
      (ih.rv hok.2 (callees_narrowE hub) (fun g h => hg g (.inr h)) he k2 h5)) ?_
    rintro _ m2' ⟨⟨k', y', rfl, hy⟩, f2, k4, k5⟩
    obtain ⟨rfl, -, k6⟩ := ptrAddVal_rel hc hok.1.1 (k' := k') hq hy k4 (fun _ _ e => by cases e; rfl) h6
    exact k6.mono fun _ _ ⟨l1, l2⟩ => ⟨l1, l2 ▸ ⟨f2, k4, k3.trans k5⟩⟩
  | cast s d e =>
    rw [evalRv] at h
    simp only [expr, okE, gensE, Bool.and_eq_true] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    exact (ev_castE hc hok.1.1 hok.1.2 (hsrc.rv hok.2 h1) (act_ok h2) hu
      (ih.rv hok.2 (callees_castE hu) hg he hr h1)).2
  | logAnd a b =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨c, m3, h3, h4⟩ := bindM_ok h2
    have hua : ∀ g ∈ callees (scalarE .ilp32 a (expr .ilp32 a)), g ∈ used := fun g h => hu g (.inl h)
    have hub : ∀ g ∈ callees (scalarE .ilp32 b (expr .ilp32 b)), g ∈ used := fun g h => hu g (.inr h)
    obtain ⟨rfl, h5⟩ := run_scalar hc (hsrc.rv hok.1 h1) (act_ok h3) hua
      (ih.rv hok.1 (callees_scalarE hua) (fun g h => hg g (.inl h)) he hr h1)
    refine Run.succ (d := fun f => (evalRv ctx' env' f (scalarE .ilp32 a (expr .ilp32 a)) >>= fun v => act (truth v)) >>=
      fun b1 => if b1 then (evalRv ctx' env' f (scalarE .ilp32 b (expr .ilp32 b)) >>= fun v => act (truth v)) >>=
        fun b2 => pure (intVal b2) else pure (intVal false)) (fun f => by
        rw [evalRv, bind_assoc]; congr 1; funext v; congr 1; funext t
        cases t
        · rfl
        · simp only [ite_true, bind_assoc]; congr 1; funext v; exact (act_bind _ _).symm) ?_
    refine Run.bind h5 ?_
    rintro _ m1' ⟨rfl, f1, k2, k3⟩
    rename_i c
    cases c with
    | false => cases h4; exact Run.pure ⟨intVal_VR false, f1, k2, k3⟩
    | true =>
      obtain ⟨v2, m4, h6, h7⟩ := bindM_ok h4
      obtain ⟨t, h8, rfl⟩ := truthVal_ok (act_ok h7)
      obtain ⟨rfl, h9⟩ := run_scalar hc (hsrc.rv hok.2 h6) h8 hub
        (ih.rv hok.2 (callees_scalarE hub) (fun g h => hg g (.inr h)) he k2 h6)
      refine Run.bind h9 ?_
      rintro _ m2' ⟨rfl, k5⟩
      exact Run.pure ⟨intVal_VR _, .trans k3 k5⟩
  | logOr a b =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨c, m3, h3, h4⟩ := bindM_ok h2
    have hua : ∀ g ∈ callees (scalarE .ilp32 a (expr .ilp32 a)), g ∈ used := fun g h => hu g (.inl h)
    have hub : ∀ g ∈ callees (scalarE .ilp32 b (expr .ilp32 b)), g ∈ used := fun g h => hu g (.inr h)
    obtain ⟨rfl, h5⟩ := run_scalar hc (hsrc.rv hok.1 h1) (act_ok h3) hua
      (ih.rv hok.1 (callees_scalarE hua) (fun g h => hg g (.inl h)) he hr h1)
    refine Run.succ (d := fun f => (evalRv ctx' env' f (scalarE .ilp32 a (expr .ilp32 a)) >>= fun v => act (truth v)) >>=
      fun b1 => if b1 then pure (intVal true) else
        (evalRv ctx' env' f (scalarE .ilp32 b (expr .ilp32 b)) >>= fun v => act (truth v)) >>=
        fun b2 => pure (intVal b2)) (fun f => by
        rw [evalRv, bind_assoc]; congr 1; funext v; congr 1; funext t
        cases t
        · simp only [Bool.false_eq_true, ite_false, bind_assoc]; congr 1; funext v; exact (act_bind _ _).symm
        · rfl) ?_
    refine Run.bind h5 ?_
    rintro _ m1' ⟨rfl, f1, k2, k3⟩
    rename_i c
    cases c with
    | true => cases h4; exact Run.pure ⟨intVal_VR true, f1, k2, k3⟩
    | false =>
      obtain ⟨v2, m4, h6, h7⟩ := bindM_ok h4
      obtain ⟨t, h8, rfl⟩ := truthVal_ok (act_ok h7)
      obtain ⟨rfl, h9⟩ := run_scalar hc (hsrc.rv hok.2 h6) h8 hub
        (ih.rv hok.2 (callees_scalarE hub) (fun g h => hg g (.inr h)) he k2 h6)
      refine Run.bind h9 ?_
      rintro _ m2' ⟨rfl, k5⟩
      exact Run.pure ⟨intVal_VR _, .trans k3 k5⟩
  | cond c a b =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨t, m3, h3, h4⟩ := bindM_ok h2
    have huc : ∀ g ∈ callees (scalarE .ilp32 c (expr .ilp32 c)), g ∈ used := fun g h => hu g (.inl (.inl h))
    obtain ⟨rfl, h5⟩ := run_scalar hc (hsrc.rv hok.1.1.2 h1) (act_ok h3) huc
      (ih.rv hok.1.1.2 (callees_scalarE huc) (fun g h => hg g (.inl (.inl h))) he hr h1)
    refine Run.succ (d := fun f => (evalRv ctx' env' f (scalarE .ilp32 c (expr .ilp32 c)) >>= fun v => act (truth v)) >>=
      fun t => evalRv ctx' env' f (if t then expr .ilp32 a else expr .ilp32 b)) (fun f => by
        rw [evalRv, bind_assoc]) ?_
    refine Run.bind h5 ?_
    rintro _ m1' ⟨rfl, f1, k2, k3⟩
    rename_i t
    cases t with
    | true => exact (ih.rv hok.1.2 (fun g h => hu g (.inl (.inr h))) (fun g h => hg g (.inl (.inr h))) he k2 h4).mono
                fun _ _ ⟨l1, l2⟩ => ⟨l1, .trans k3 l2⟩
    | false => exact (ih.rv hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) he k2 h4).mono
                 fun _ _ ⟨l1, l2⟩ => ⟨l1, .trans k3 l2⟩
  | assign t l r =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨p, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨v2, m3, h3, h4⟩ := bindM_ok h2
    refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 l) >>= fun p => evalRv ctx' env' f (expr .ilp32 r) >>=
      fun v => act (assignVal ctx' (ty .ilp32 t) p v)) (fun f => by rw [evalRv]) ?_
    refine Run.bind (ih.lv hok.1.2 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1) ?_
    rintro q m1' ⟨⟨hq, -⟩, f1, k2, k3⟩
    refine Run.andThen (ih.rv hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) he k2 h3) ?_
    rintro w m2' ⟨k4, f2, k5, k6⟩
    obtain ⟨-, -, -, k7⟩ := assignVal_rel hc hok.1.1.1 k5 hq k4 ((hsrc.rv hok.2 h3).fit hok.1.1.2) (act_ok h4)
    exact k7.mono fun _ _ ⟨l1, l2⟩ => ⟨l1, .trans (k3.trans k6) l2⟩
  | comma a b =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    refine Run.succ (d := fun f => evalRv ctx' env' f (expr .ilp32 a) >>= fun _ => evalRv ctx' env' f (expr .ilp32 b))
      (fun f => by rw [evalRv]) ?_
    refine Run.bind (ih.rv hok.1 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1) ?_
    rintro w m1' ⟨-, f1, k2, k3⟩
    exact (ih.rv hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) he k2 h2).mono
      fun _ _ ⟨l1, l2⟩ => ⟨l1, .trans k3 l2⟩
  | call t g args =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨fv, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨vs, m3, h3, h4⟩ := bindM_ok h2
    refine Run.succ (d := fun f => evalRv ctx' env' f (expr .ilp32 g) >>= fun fv =>
      evalArgs ctx' env' f (exprs .ilp32 args) >>= fun vs => callFun ctx' f (ty .ilp32 t) fv vs)
      (fun f => by rw [evalRv]) ?_
    refine Run.bind (ih.rv hok.1.2 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1) ?_
    rintro fw m1' ⟨k1, f1, k2, k3⟩
    refine Run.bind (ih.args hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) he k2 h3) ?_
    rintro ws m2' ⟨k4, f2, k5, k6⟩
    refine (ih.call hok.1.1.1 k1 k4 ?_ k5 h4).mono fun _ _ ⟨l1, l2⟩ => ⟨l1, .trans (k3.trans k6) l2⟩
    rintro r ps va rfl
    exact hsrc.args hok.2 h3 ps hok.1.1.2
  | ptrAssignAdd t post l r =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨p, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨v2, m3, h3, h4⟩ := bindM_ok h2
    obtain ⟨old, m4, h5, h6⟩ := bindM_ok h4
    have h6 := act_ok h6
    obtain ⟨k, y, rfl⟩ : ∃ k y, v2 = .int k y := by
      unfold ptrAssignAddVal at h6
      obtain ⟨_, _, h7, -⟩ := bind_ok h6
      obtain ⟨⟨k, e⟩, -⟩ := Compiler.Kit.asInt_ok h7
      exact ⟨k, _, e⟩
    have hub : ∀ g ∈ callees (narrowE .ilp32 r (expr .ilp32 r)), g ∈ used := fun g h => hu g (.inr h)
    refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 l) >>= fun p =>
      evalRv ctx' env' f (narrowE .ilp32 r (expr .ilp32 r)) >>= fun v => act (loadPtr ctx' (ty .ilp32 t) p) >>=
        fun old => act (ptrAssignAddVal ctx' (ty .ilp32 t) post p old v)) (fun f => by rw [evalRv]) ?_
    refine Run.bind (ih.lv hok.1.2 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1) ?_
    rintro q m1' ⟨⟨hq, -⟩, f1, k2, k3⟩
    refine Run.bind (ev_narrow hc (hsrc.rv hok.2 h3) hub
      (ih.rv hok.2 (callees_narrowE hub) (fun g h => hg g (.inr h)) he k2 h3)) ?_
    rintro _ m2' ⟨⟨k', y', rfl, hy⟩, f2, k4, k5⟩
    -- the old pointer
    have h5 := act_ok h5
    unfold loadPtr at h5
    obtain ⟨v3, m5, h7, h8⟩ := bind_ok h5
    obtain ⟨rfl, rfl⟩ := asPtr_ok h8
    have ht' : tyOk (.pointer {} t) = true := by simpa [tyOk] using hok.1.1
    obtain ⟨rfl, -, -, -, k6⟩ := loadVal_rel hc ht' k4 hq h7
    rw [ty_ptr] at k6
    refine Run.bind (P := fun o m' => (o.addr = old.addr ∧ old.addr < 4294967296) ∧ m' = m2') (Run.act ?_) ?_
    · unfold loadPtr
      refine k6.bind ?_
      rintro w _ ⟨rfl, hlt, o, rfl, ho⟩
      exact .ok rfl ⟨⟨ho, hlt⟩, rfl⟩
    rintro o _ ⟨⟨ho, hol⟩, rfl⟩
    obtain ⟨-, k7⟩ := ptrAssignAddVal_rel hc hok.1.1 k4 hq ho hol (k' := k') hy (fun _ _ e => by cases e; rfl) h6
    exact Run.act (k7.mono fun _ _ ⟨l1, l2⟩ => ⟨l1, .trans (k3.trans k5) l2⟩)
  | vload k e =>
    rw [evalRv] at h
    simp only [okE, Bool.and_eq_true, Bool.not_eq_true'] at hok
    simp only [expr, gensE, hok.1, Bool.false_eq_true, ite_false, callees, List.nil_append] at hu hg ⊢
    obtain ⟨p, m2, h1, h2⟩ := bindM_ok h
    refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 e) >>= fun p => act (volatileLoad ctx' k p))
      (fun f => by rw [evalRv]) ?_
    refine Run.andThen (ih.lv hok.2 hu hg he hr h1) ?_
    rintro q m1' ⟨⟨hq, -⟩, f1, k2, k3⟩
    exact (volatileLoad_rel hc hok.1 k2 hq (act_ok h2)).2.mono fun _ _ ⟨l1, l2⟩ => ⟨l1, .trans k3 l2⟩
  | vstore k l r =>
    rw [evalRv] at h
    simp only [okE, Bool.and_eq_true, Bool.not_eq_true'] at hok
    simp only [expr, gensE, hok.1.1.1, Bool.false_eq_true, ite_false, callees, List.nil_append,
      List.mem_append] at hu hg ⊢
    obtain ⟨p, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨v2, m3, h3, h4⟩ := bindM_ok h2
    refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 l) >>= fun p => evalRv ctx' env' f (expr .ilp32 r) >>=
      fun v => act (volatileStore ctx' k p v)) (fun f => by rw [evalRv]) ?_
    refine Run.bind (ih.lv hok.1.2 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1) ?_
    rintro q m1' ⟨⟨hq, -⟩, f1, k2, k3⟩
    refine Run.andThen (ih.rv hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) he k2 h3) ?_
    rintro w m2' ⟨k4, f2, k5, k6⟩
    exact (volatileStore_rel hc hok.1.1.1 k5 hq k4 (slim_of (hsrc.rv hok.2 h3) hok.1.1.2) (act_ok h4)).2.mono
      fun _ _ ⟨l1, l2⟩ => ⟨l1, .trans (k3.trans k6) l2⟩
  | assignOp lk op ck post l r =>
    rw [evalRv] at h
    simp only [okE, Bool.and_eq_true] at hok
    obtain ⟨p, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨v2, m3, h3, h4⟩ := bindM_ok h2
    obtain ⟨old, m4, h5, h6⟩ := bindM_ok h4
    have h5 := act_ok h5
    have h6 := act_ok h6
    have hkr := hsrc.rv hok.2 h3
    -- the right operand
    obtain ⟨z, hz, -, -⟩ := assignOpVal_ok hc.dm h6
    obtain ⟨-, k', y, z', rfl, hkk, har, -⟩ := binopVal_ok hz
    rw [hc.dm] at har
    by_cases hnn : wide .ilp32 lk = false ∧ wide .ilp32 ck = false
    · -- both kinds fit a register
      obtain ⟨hl, hk⟩ := hnn
      simp only [expr, hl, hk, Bool.not_false, Bool.and_self, ite_true, callees, List.mem_append] at hu ⊢
      simp only [gensE, hl, hk, Bool.or_self, Bool.false_and, Bool.false_eq_true, ite_false, List.nil_append,
        List.mem_append] at hg
      have hur : ∀ g ∈ callees (expr .ilp32 r), g ∈ used := by
        intro g hg'
        cases hs : op.isShift with
        | true => rw [hs] at hu; exact callees_narrowE (e := r) (fun g h => hu g (.inr h)) g hg'
        | false => rw [hs] at hu; exact hu g (.inr hg')
      refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 l) >>= fun p =>
        evalRv ctx' env' f (if op.isShift then narrowE .ilp32 r (expr .ilp32 r) else expr .ilp32 r) >>= fun v =>
          act (do let o ← loadInt ctx' lk p; assignOpVal ctx' lk op ck post p o v)) (fun f => by
          rw [evalRv]; congr 1; funext p; congr 1; funext v; exact act_bind _ _) ?_
      refine Run.bind (ih.lv hok.1 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1) ?_
      rintro q m1' ⟨⟨hq, -⟩, f1, k2, k3⟩
      have hrv := ih.rv hok.2 hur (fun g h => hg g (.inr h)) he k2 h3
      refine Run.andThen (P := fun w m2' => (if op.isShift then ∀ k3 x, Value.int k' y = .int k3 x → ∃ k'', w = .int k'' x
        else VR (.int k' y) w) ∧ PM f1 m2 m3 m2') ?_ ?_
      · cases hs : op.isShift with
        | true =>
          rw [hs] at hu
          simp only [ite_true] at hu ⊢
          refine (ev_narrow hc hkr (fun g h => hu g (.inr h)) hrv).mono ?_
          rintro w m2' ⟨⟨k2, b', rfl, hb'⟩, h5⟩
          refine ⟨?_, h5⟩
          rintro k3 x e
          cases e
          have hcnt : b' = y := by
            rcases hb' with h | h
            · exact h
            · have hw : DataModel.ilp32.width ck ≤ 32 := by unfold wide at hk; simpa using hk
              have : 0 ≤ y ∧ y < 32 := by
                cases op <;> first | cases hs; done | skip
                all_goals
                  simp only [DataModel.arith] at har
                  split at har
                  · cases har
                  · omega
              rw [h]; exact bmod_id (by unfold inI32; omega)
          exact ⟨k2, by rw [hcnt]⟩
        | false => simp only [Bool.false_eq_true, ite_false]; exact hrv
      rintro w m2' ⟨hv, f2, k5, k6⟩
      exact (assignOpVal_rel hc hl hk k5 hq hv h5 h6).2.mono fun _ _ ⟨l1, l2⟩ => ⟨l1, .trans (k3.trans k6) l2⟩
    · have hnn' : (!wide .ilp32 lk && !wide .ilp32 ck) = false := by
        cases hl : wide .ilp32 lk <;> cases hk : wide .ilp32 ck <;> simp_all
      have hor : (wide .ilp32 lk || wide .ilp32 ck) = true := by
        cases hl : wide .ilp32 lk <;> cases hk : wide .ilp32 ck <;> simp_all
      cases htw : twice post l r with
      | true =>
        -- the left operand is evaluated twice
        simp only [expr, hnn', htw, Bool.false_eq_true, ite_false, ite_true, callees, List.mem_append] at hu ⊢
        simp only [gensE, htw, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, List.nil_append,
          List.mem_append] at hg
        unfold twice at htw
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at htw
        obtain ⟨⟨rfl, hsl⟩, hpr⟩ := htw
        have hul : ∀ g ∈ callees (expr .ilp32 l), g ∈ used := fun g h => hu g (.inl h)
        -- neither operand changes the memory
        obtain rfl := (pure_mem hc.dm n env l m hr.mr.wf (simple_pure l hsl) hok.1).1 p m2 h1
        obtain ⟨rfl, -⟩ := (pure_mem hc.dm n env r _ hr.mr.wf hpr hok.2).2 _ m3 h3
        obtain ⟨hm4, hload⟩ := loadInt_ok hc.dm hr.mr.wf h5
        obtain rfl := hm4.symm
        obtain ⟨z, hz, hst, rfl⟩ := assignOpVal_ok hc.dm h6
        have hur := fun g h => hu g (.inr h)
        have huc := callees_castE hur
        obtain ⟨hu1, hu2⟩ := callees_arithE huc
        let e0 : Expr := .load (.int lk) l
        let e1 : Expr := .binop op ck (.cast (.int lk) (.int ck) e0) r
        have hc1 : castVal ctx (.int ck) (.int lk old) m3 = .ok (.int ck (DataModel.ilp32.convert ck old), m3) := by
          rw [castVal_int, hc.dm]
        have hc2 : castVal ctx (.int lk) (.int ck z) m3 = .ok (.int lk (DataModel.ilp32.convert lk z), m3) := by
          rw [castVal_int, hc.dm]
        refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 l) >>= fun p => evalRv ctx' env' f
          (castE .ilp32 (.int ck) (.int lk) (arithE .ilp32 op ck (castE .ilp32 (.int lk) (.int ck)
            (.load (ty .ilp32 (.int lk)) (expr .ilp32 l))) (expr .ilp32 r) r)) >>=
          fun v => act (assignVal ctx' (ty .ilp32 (.int lk)) p v)) (fun f => by rw [evalRv]) ?_
        refine Run.bind (ih.lv hok.1 hul (fun g h => hg g (.inl h)) he hr h1) ?_
        rintro q m1' ⟨⟨hq, -⟩, f1, k2, k3⟩
        -- the old value: the left operand once more
        have hold : Ev ctx' env' (.load (ty .ilp32 (.int lk)) (expr .ilp32 l)) m1' fun w m2' =>
            VR (.int lk old) w ∧ PM f1 m3 m3 m2' := by
          refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 l) >>=
            fun p => act (loadVal ctx' (ty .ilp32 (.int lk)) p)) (fun f => by rw [evalRv]) ?_
          refine Run.andThen (ih.lv hok.1 hul (fun g h => hg g (.inl h)) he k2 h1) ?_
          rintro q m2' ⟨⟨hq, -⟩, f2, l2, l3⟩
          exact (loadVal_rel hc rfl l2 hq hload).2.2.2.2.mono fun _ _ ⟨n1, n2⟩ => ⟨n2, n1 ▸ ⟨f2, l2, l3⟩⟩
        have g1 := (ev_castE hc (e := e0) (s := .int lk) (d := .int ck) (by simp [srcOk, e0, kindOf]) rfl
          (show KR e0 (.int lk old) from rfl) hc1 hu1 hold).2
        have g2 := (ev_arithE hc hkr hz huc g1
          (fun f2 m2' hr2 => ih.rv hok.2 hu2 (fun g h => hg g (.inr h)) he hr2 h3)).2.2
        have g3 := (ev_castE hc (e := e1) (s := .int ck) (d := .int lk) (by simp [srcOk, e1, kindOf]) rfl
          (show KR e1 (.int ck z) from rfl) hc2 hur g2).2
        refine Run.andThen g3 ?_
        rintro w m2' ⟨hv, f2, l2, l3⟩
        have ha := assign_of_store hc.dm (conv_range lk z) l2.mr.wf hst
        obtain ⟨-, -, -, l4⟩ := assignVal_rel hc rfl l2 hq hv (fun k k' x e1 e2 => by cases e1; cases e2; rfl) ha
        exact l4.mono fun _ _ ⟨n1, n2⟩ => ⟨n1, .trans (k3.trans l3) n2⟩
      | false =>
        -- a function gets the address and the right operand
        have hrk : rkOf r ck = k' := by unfold rkOf; rw [hkr.kind]; rfl
        simp only [expr, hnn', htw, Bool.false_eq_true, ite_false, hrk] at hu ⊢
        simp only [gensE, hor, htw, Bool.not_false, Bool.and_self, ite_true, hrk, List.mem_append, List.mem_singleton]
          at hg
        obtain ⟨hlink, hbody⟩ := hc.gens _ (hg _ (.inl (.inl rfl)))
        refine Run.succ (d := fun f => evalRv ctx' env' f (.funcAddr (Gen.upd lk op ck post k').name) >>= fun fv =>
          evalArgs ctx' env' f [.addrOf (expr .ilp32 l), expr .ilp32 r] >>= fun vs =>
            callFun ctx' f ((Gen.upd lk op ck post k').ty .ilp32) fv vs) (fun f => by unfold Gen.call; rw [evalRv]) ?_
        obtain ⟨pf, idf, hpf, -⟩ := hlink.ptr
        refine Run.bind (P := fun v m1 => v = .ptr pf ∧ m1 = m') (Run.succ (d := fun _ => act (funcVal ctx' _))
          (fun f => by rw [evalRv]) (Run.act (.ok (by
            have hpf : ctx'.funPtrs.lookup (Gen.upd lk op ck post k').name = some pf := hpf
            simp only [funcVal, hpf]; rfl) ⟨rfl, rfl⟩))) ?_
        rintro _ m' ⟨rfl, rfl⟩
        have hul : ∀ g ∈ callees (expr .ilp32 l), g ∈ used := fun g h =>
          hu g (by simp [Gen.call, callees, calleesL, h])
        have hur : ∀ g ∈ callees (expr .ilp32 r), g ∈ used := fun g h =>
          hu g (by simp [Gen.call, callees, calleesL, h])
        have hav : Ev ctx' env' (.addrOf (expr .ilp32 l)) m' fun w m1' =>
            (∃ q, w = .ptr q ∧ q.addr = p.addr ∧ p.addr < 4294967296) ∧ PM f m m2 m1' := by
          refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 l) >>= fun p => pure (.ptr p))
            (fun f => by rw [evalRv]) ?_
          refine Run.bind (ih.lv hok.1 hul (fun g h => hg g (.inl (.inr h))) he hr h1) ?_
          rintro q m1' ⟨k1, k3⟩
          exact Run.pure ⟨⟨q, rfl, k1⟩, k3⟩
        refine Run.bind (args2 (Q := fun v w m2' => (∃ q, v = .ptr q ∧ q.addr = p.addr ∧ p.addr < 4294967296) ∧
          VR (.int k' y) w ∧ PM f m m3 m2') hav ?_) ?_
        · rintro v m1' ⟨k1, f1, k2, k3⟩
          exact (ih.rv hok.2 hur (fun g h => hg g (.inr h)) he k2 h3).mono fun w m2' ⟨l1, l2⟩ => ⟨k1, l1, .trans k3 l2⟩
        · rintro _ m2' ⟨_, w, rfl, ⟨q, rfl, hq, hp⟩, hw, f2, l2, l3⟩
          obtain ⟨pf', hpf', -, hrun⟩ := upd_call hc hlink hbody l2 hq hp hw h5 h6
          have : pf' = pf := by
            have hpf : ctx'.funPtrs.lookup (Gen.upd lk op ck post k').name = some pf := hpf
            rw [hpf] at hpf'; cases hpf'; rfl
          subst this
          exact hrun.mono fun _ _ ⟨n1, n2⟩ => ⟨n1, .trans l3 n2⟩
  | var x | deref e | member e k tg fd => rw [evalRv] at h; cases h

end

end safecc.Front.Wide
