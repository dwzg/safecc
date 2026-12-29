-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.MachUpd

/-!
# The simulation on the C machine: expressions that the lowered program evaluates at once

An expression that is computed on words has other operands in the lowered
program than in the core program, so there are no frames that correspond.
While the core program evaluates it, which changes nothing and does not end
the program (`pureE`), the lowered one waits (`Hold`); when the value is
there, it makes all its steps. That they give the same value is the
simulation of evaluations (`safecc.Front.Wide.sim`).
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp safecc.Compiler
open safecc.C.Machine (State Frame Cont step)
open safecc.Compiler.Kit (bind_ok pure_ok)
open Fp (callees calleesL calleesS)

variable {chk : Bool}

section
variable {ctx : Ctx Stmt} {D : State → Mem → Prop} {m : Mem}

/-- The state is one of those waited for, or the core program goes on to one. -/
def Goal (chk : Bool) (ctx : Ctx Stmt) (D : State → Mem → Prop) (m : Mem) (s : State) : Prop := D s m ∨ Hold chk ctx D m s

local notation "HOLD" => Hold chk ctx D m
local notation "GOAL" => Goal chk ctx D m

/-- A step that is an action. -/
theorem Hold.act {α : Type} {s : State} {x : Act α} {g : α → State} (hs : step ctx s = (do return g (← x)))
    (hne : ∀ v, s ≠ .retRv v []) (ht : chk = true → ¬ TrapSt ctx.dm s)
    (h : ∀ a m1, x m = .ok (a, m1) → D (g a) m1 ∨ (m1 = m ∧ msr (g a, m) < msr (s, m) ∧ GOAL (g a))) : HOLD s := by
  refine .mk hne ht (fun s1 m1 h1 hd => ?_) fun s1 m1 h1 hd => ?_
  all_goals
    rw [hs] at h1
    obtain ⟨a, h2, rfl⟩ := act_step h1
    rcases h a m1 h2 with h3 | ⟨rfl, h3, h4⟩
    · exact absurd h3 hd
  · exact ⟨rfl, h3⟩
  · exact h4.resolve_left hd

/-- A step to the evaluation of an operand. -/
theorem Hold.next {s s1 : State} (hs : step ctx s m = .ok (s1, m)) (hne : ∀ v, s ≠ .retRv v [])
    (ht : chk = true → ¬ TrapSt ctx.dm s) (hm : msr (s1, m) < msr (s, m)) (h : GOAL s1) : HOLD s := by
  refine .mk hne ht (fun s2 m1 h1 hd => ?_) fun s2 m1 h1 hd => ?_
  all_goals
    rw [hs] at h1
    cases h1
  · exact ⟨rfl, hm⟩
  · exact h.resolve_left hd

/-- The expression has the value `v`. -/
def Val (ctx : Ctx Stmt) (env : Env) (m : Mem) (e : Expr) (v : Value) (m1 : Mem) : Prop := ∃ n, evalRv ctx env n e m = .ok (v, m1)
/-- The lvalue designates `p`. -/
def Des (ctx : Ctx Stmt) (env : Env) (m : Mem) (e : Expr) (p : Pointer) : Prop := ∃ n, evalLv ctx env n e m = .ok (p, m)

variable {env : Env}

/-- With enough fuel for both. -/
theorem Val.both {a b : Expr} {v w : Value} {m1 m2 m3 : Mem} (h1 : Val ctx env m a v m1) (h2 : Val ctx env m2 b w m3) :
    ∃ n, evalRv ctx env n a m = .ok (v, m1) ∧ evalRv ctx env n b m2 = .ok (w, m3) := by
  obtain ⟨n, h1⟩ := h1
  obtain ⟨k, h2⟩ := h2
  exact ⟨max n k, rv_up (Nat.le_max_left ..) h1, rv_up (Nat.le_max_right ..) h2⟩

/-- No trap where no arithmetic operator is applied. -/
theorem no_trap {v : Value} {φ : Frame} {k : Cont} (h : frameTraps ctx.dm v φ = false) :
    chk = true → ¬ TrapSt ctx.dm (.retRv v (φ :: k)) := by
  rintro _ ⟨_, _, _, e, h1⟩
  cases e; rw [h] at h1; cases h1
theorem no_trap_lv {p : Pointer} {k : Cont} : chk = true → ¬ TrapSt ctx.dm (.retLv p k) := by
  rintro _ ⟨_, _, _, e, _⟩; cases e
theorem no_trap_rv {e : Expr} {k : Cont} : chk = true → ¬ TrapSt ctx.dm (.rv env e k) := by
  rintro _ ⟨_, _, _, e, _⟩; cases e
theorem no_trap_lvE {e : Expr} {k : Cont} : chk = true → ¬ TrapSt ctx.dm (.lv env e k) := by
  rintro _ ⟨_, _, _, e, _⟩; cases e

/-- An operator with `safeOp` is defined on its operands (§6.5p5). -/
theorem safeOp_ok {op : DataModel.ArithOp} {k kb : IntKind} {b : Expr} {x y : Int} {m1 : Mem}
    (h : safeOp .ilp32 true op k b = true) (hb : Val ctx env m b (.int kb y) m1) : (DataModel.ilp32.arith op k x y).isOk = true := by
  have hc : ∀ w, (constCount w b).isSome = true → 0 ≤ y ∧ y < w := fun w h => by
    obtain ⟨n, h⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨kc, xc, rfl, h1, h2, -⟩ := constCount_ok h
    obtain ⟨n, hb⟩ := hb
    cases n with
    | zero => rw [evalRv] at hb; cases hb
    | succ n => rw [evalRv] at hb; have := (constVal_ok (act_ok hb)).2.1; cases this; exact ⟨h1, h2⟩
  have hu : ∀ z, DataModel.ilp32.isSigned k = false → (DataModel.ilp32.wrapOrOverflow k z).isOk = true := fun z h =>
    (isOk_wrap z).2 fun h' => by rw [h] at h'; cases h'
  cases op <;> simp only [safeOp, Bool.not_true, Bool.false_or, Bool.not_eq_true', Bool.and_eq_true, Bool.false_eq_true] at h <;>
    simp only [DataModel.arith]
  · exact hu _ h
  · exact hu _ h
  · exact hu _ h
  · have h1 := hc _ h.2
    rw [ite_eq_right (by omega), h.1]; rfl
  · have h1 := hc _ h
    rw [ite_eq_right (by omega)]; rfl
  all_goals rfl

/-- **The core program evaluates an expression without side effects**, with the continuation `K`: it does not end or
change the memory before it has the value. -/
theorem hold_pure (hd : ctx.dm = .ilp32) (hsrc : ∀ n, Src ctx n) (hwf : m.WF) (e : Expr) :
    (pureE .ilp32 chk e = true → okE .ilp32 e = true → ∀ K, (∀ v, Val ctx env m e v m → GOAL (.retRv v K)) →
      HOLD (.rv env e K)) ∧
    (pureLv .ilp32 chk e = true → okE .ilp32 e = true → ∀ K, (∀ p, Des ctx env m e p → GOAL (.retLv p K)) →
      HOLD (.lv env e K)) := by
  have pm := fun j => pure_mem (chk := chk) hd hsrc (env := env) hwf j
  match e with
  | .var x =>
    refine ⟨fun h => by simp [pureE] at h, fun _ _ K h => ?_⟩
    refine .act (x := lookupVar ctx env x) (g := fun p => .retLv p K) rfl nofun no_trap_lvE fun p m1 h1 => .inr ?_
    obtain rfl := lookupVar_mem h1
    exact ⟨rfl, by simp only [msr, sz]; omega, h p ⟨1, by rw [evalLv]; unfold act; rw [h1]⟩⟩
  | .member l kd tg fd =>
    have il := (hold_pure hd hsrc hwf l).2
    refine ⟨fun h => by simp [pureE] at h, fun hp hok K h => ?_⟩
    simp only [pureLv, okE, Bool.and_eq_true] at hp hok
    refine .next (s1 := .lv env l (.memberF kd tg fd :: K)) rfl nofun no_trap_lvE (by simp only [msr, sz, wt]; omega) (.inr ?_)
    refine il hp hok.2 _ fun p ⟨n, h1⟩ => .inr ?_
    refine .act (x := memberPtr ctx p kd tg fd) (g := fun p => .retLv p K) rfl nofun no_trap_lv fun q m1 h2 => .inr ?_
    obtain rfl := memberPtr_mem h2
    refine ⟨rfl, by simp only [msr, wt]; omega, h q ⟨n + 1, ?_⟩⟩
    rw [evalLv]; simp only [bind, StateT.bind, Except.bind, h1]; unfold act; rw [h2]
  | .deref a =>
    have ia := (hold_pure hd hsrc hwf a).1
    refine ⟨fun h => by simp [pureE] at h, fun hp hok K h => ?_⟩
    simp only [pureLv, okE] at hp hok
    refine .next (s1 := .rv env a (.derefF :: K)) rfl nofun no_trap_lvE (by simp only [msr, sz, wt]; omega) (.inr ?_)
    refine ia hp hok _ fun v ⟨n, h1⟩ => .inr ?_
    refine .act (x := asPtr v) (g := fun p => .retLv p K) rfl nofun (no_trap (by cases v <;> rfl)) fun q m1 h2 => .inr ?_
    obtain ⟨rfl, rfl⟩ := asPtr_ok h2
    refine ⟨rfl, by simp only [msr, wt]; omega, h q ⟨n + 1, ?_⟩⟩
    rw [evalLv]; simp only [bind, StateT.bind, Except.bind, h1]; rfl
  | .intConst k x =>
    refine ⟨fun _ _ K h => ?_, fun h => by simp [pureLv] at h⟩
    refine .act (x := constVal ctx k x) (g := fun v => .retRv v K) rfl nofun no_trap_rv fun v m1 h1 => .inr ?_
    obtain ⟨rfl, -, -⟩ := constVal_ok h1
    exact ⟨rfl, by simp only [msr, sz]; omega, h v ⟨1, by rw [evalRv]; unfold act; rw [h1]⟩⟩
  | .load t l =>
    have il := (hold_pure hd hsrc hwf l).2
    refine ⟨fun hp hok K h => ?_, fun h => by simp [pureLv] at h⟩
    simp only [pureE, okE, Bool.and_eq_true] at hp hok
    refine .next (s1 := .lv env l (.loadF t :: K)) rfl nofun no_trap_rv (by simp only [msr, sz, wt]; omega) (.inr ?_)
    refine il hp hok.2 _ fun p ⟨n, h1⟩ => .inr ?_
    refine .act (x := loadVal ctx t p) (g := fun v => .retRv v K) rfl nofun no_trap_lv fun v m1 h2 => .inr ?_
    obtain ⟨rfl, -⟩ := loadVal_src hd hok.1 hwf h2
    refine ⟨rfl, by simp only [msr, wt]; omega, h v ⟨n + 1, ?_⟩⟩
    rw [evalRv]; simp only [bind, StateT.bind, Except.bind, h1]; unfold act; rw [h2]
  | .addrOf l =>
    have il := (hold_pure hd hsrc hwf l).2
    refine ⟨fun hp hok K h => ?_, fun h => by simp [pureLv] at h⟩
    simp only [pureE, okE] at hp hok
    refine .next (s1 := .lv env l (.addrF :: K)) rfl nofun no_trap_rv (by simp only [msr, sz, wt]; omega) (.inr ?_)
    refine il hp hok _ fun p ⟨n, h1⟩ => .inr ?_
    refine .next (s1 := .retRv (.ptr p) K) rfl nofun no_trap_lv (by simp only [msr, wt]; omega) (h _ ⟨n + 1, ?_⟩)
    rw [evalRv]; simp only [bind, StateT.bind, Except.bind, h1]; rfl
  | .decay l =>
    have il := (hold_pure hd hsrc hwf l).2
    refine ⟨fun hp hok K h => ?_, fun h => by simp [pureLv] at h⟩
    simp only [pureE, okE] at hp hok
    refine .next (s1 := .lv env l (.addrF :: K)) rfl nofun no_trap_rv (by simp only [msr, sz, wt]; omega) (.inr ?_)
    refine il hp hok _ fun p ⟨n, h1⟩ => .inr ?_
    refine .next (s1 := .retRv (.ptr p) K) rfl nofun no_trap_lv (by simp only [msr, wt]; omega) (h _ ⟨n + 1, ?_⟩)
    rw [evalRv]; simp only [bind, StateT.bind, Except.bind, h1]; rfl
  | .lnot a =>
    have ia := (hold_pure hd hsrc hwf a).1
    refine ⟨fun hp hok K h => ?_, fun h => by simp [pureLv] at h⟩
    simp only [pureE, okE] at hp hok
    refine .next (s1 := .rv env a (.lnotF :: K)) rfl nofun no_trap_rv (by simp only [msr, sz, wt]; omega) (.inr ?_)
    refine ia hp hok _ fun v ⟨n, h1⟩ => .inr ?_
    refine .act (x := lnotVal v) (g := fun v => .retRv v K) rfl nofun (no_trap (by cases v <;> rfl)) fun r m1 h2 => .inr ?_
    obtain rfl := lnotVal_mem h2
    refine ⟨rfl, by simp only [msr, wt]; omega, h r ⟨n + 1, ?_⟩⟩
    rw [evalRv]; simp only [bind, StateT.bind, Except.bind, h1]; unfold act; rw [h2]
  | .cast s d a =>
    have ia := (hold_pure hd hsrc hwf a).1
    refine ⟨fun hp hok K h => ?_, fun h => by simp [pureLv] at h⟩
    have hv : ∀ v m1, Val ctx env m (.cast s d a) v m1 → m1 = m := fun v m1 ⟨n, h⟩ => ((pm n).2 _ v m1 hp hok h).1
    cases s <;> cases d <;> first | (simp [pureE] at hp; done) | skip
    rename_i ks kd
    simp only [pureE, okE, Bool.and_eq_true] at hp hok
    refine .next (s1 := .rv env a (.castF (.int kd) :: K)) rfl nofun no_trap_rv (by simp only [msr, sz, wt]; omega) (.inr ?_)
    refine ia hp hok.2 _ fun v ⟨n, h1⟩ => .inr ?_
    refine .act (x := castVal ctx (.int kd) v) (g := fun v => .retRv v K) rfl nofun (no_trap (by cases v <;> rfl))
      fun r m1 h2 => .inr ?_
    have h3 : Val ctx env m (.cast (.int ks) (.int kd) a) r m1 := ⟨n + 1, by
      rw [evalRv]; simp only [bind, StateT.bind, Except.bind, h1]; unfold act; rw [h2]⟩
    obtain rfl := hv _ _ h3
    exact ⟨rfl, by simp only [msr, wt]; omega, h r h3⟩
  | .binop op k a b =>
    have ia := (hold_pure hd hsrc hwf a).1
    have ib := (hold_pure hd hsrc hwf b).1
    refine ⟨fun hp hok K h => ?_, fun h => by simp [pureLv] at h⟩
    simp only [pureE, okE, Bool.and_eq_true] at hp hok
    refine .next (s1 := .rv env a (.binop1F op k env b :: K)) rfl nofun no_trap_rv (by simp only [msr, sz, wt]; omega) (.inr ?_)
    refine ia hp.1.2 hok.1.2 _ fun v h1 => .inr ?_
    refine .act (x := asIntOf k v) (g := fun a => .rv env b (.binop2F op k a :: K)) rfl nofun (no_trap (by cases v <;> rfl))
      fun x m1 h2 => .inr ?_
    obtain ⟨rfl, rfl⟩ := asIntOf_ok h2
    refine ⟨rfl, by simp only [msr, wt]; omega, .inr ?_⟩
    refine ib hp.2 hok.2 _ fun w h3 => .inr ?_
    refine .act (x := binopVal ctx op k x w) (g := fun v => .retRv v K) rfl nofun ?_ fun r m1 h4 => .inr ?_
    · rintro rfl ⟨_, _, _, e, ht⟩
      cases e
      cases w with
      | int kb y =>
        have ht : ((op.isShift || decide (kb = k)) && !(ctx.dm.arith op k x y).isOk) = true := ht
        rw [hd, safeOp_ok hp.1.1 h3] at ht; simp at ht
      | _ => cases ht
    · obtain ⟨rfl, -⟩ := binopVal_ok h4
      obtain ⟨n, h1, h3⟩ := h1.both h3
      refine ⟨rfl, by simp only [msr, wt]; omega, h r ⟨n + 1, ?_⟩⟩
      rw [evalRv]; simp only [bind, StateT.bind, Except.bind, h1, h3, act, h2, h4]
  | .cmp op k a b =>
    have ia := (hold_pure hd hsrc hwf a).1
    have ib := (hold_pure hd hsrc hwf b).1
    refine ⟨fun hp hok K h => ?_, fun h => by simp [pureLv] at h⟩
    simp only [pureE, okE, Bool.and_eq_true] at hp hok
    refine .next (s1 := .rv env a (.cmp1F op k env b :: K)) rfl nofun no_trap_rv (by simp only [msr, sz, wt]; omega) (.inr ?_)
    refine ia hp.1 hok.1.2 _ fun v h1 => .inr ?_
    refine .act (x := asIntOf k v) (g := fun a => .rv env b (.cmp2F op k a :: K)) rfl nofun (no_trap (by cases v <;> rfl))
      fun x m1 h2 => .inr ?_
    obtain ⟨rfl, rfl⟩ := asIntOf_ok h2
    refine ⟨rfl, by simp only [msr, wt]; omega, .inr ?_⟩
    refine ib hp.2 hok.2 _ fun w h3 => .inr ?_
    refine .act (x := cmpVal op k x w) (g := fun v => .retRv v K) rfl nofun (no_trap (by cases w <;> rfl)) fun r m1 h4 => .inr ?_
    obtain ⟨rfl, -⟩ := cmpVal_ok h4
    obtain ⟨n, h1, h3⟩ := h1.both h3
    refine ⟨rfl, by simp only [msr, wt]; omega, h r ⟨n + 1, ?_⟩⟩
    rw [evalRv]; simp only [bind, StateT.bind, Except.bind, h1, h3, act, h2, h4]
  | .ptrAdd t a b =>
    have ia := (hold_pure hd hsrc hwf a).1
    have ib := (hold_pure hd hsrc hwf b).1
    refine ⟨fun hp hok K h => ?_, fun h => by simp [pureLv] at h⟩
    simp only [pureE, okE, Bool.and_eq_true] at hp hok
    refine .next (s1 := .rv env a (.ptrAdd1F t env b :: K)) rfl nofun no_trap_rv (by simp only [msr, sz, wt]; omega) (.inr ?_)
    refine ia hp.1 hok.1.2 _ fun v h1 => .inr ?_
    refine .act (x := asPtr v) (g := fun a => .rv env b (.ptrAdd2F t a :: K)) rfl nofun (no_trap (by cases v <;> rfl))
      fun x m1 h2 => .inr ?_
    obtain ⟨rfl, rfl⟩ := asPtr_ok h2
    refine ⟨rfl, by simp only [msr, wt]; omega, .inr ?_⟩
    refine ib hp.2 hok.2 _ fun w h3 => .inr ?_
    refine .act (x := ptrAddVal ctx t x w) (g := fun v => .retRv v K) rfl nofun (no_trap (by cases w <;> rfl)) fun r m1 h4 => .inr ?_
    obtain rfl := ptrAddVal_mem h4
    obtain ⟨n, h1, h3⟩ := h1.both h3
    refine ⟨rfl, by simp only [msr, wt]; omega, h r ⟨n + 1, ?_⟩⟩
    rw [evalRv]; simp only [bind, StateT.bind, Except.bind, h1, h3, act, h2, h4]
  | .nullPtr _ | .funcAddr _ | .unop .. | .ptrCmp .. | .ptrDiff .. | .logAnd .. | .logOr .. | .cond .. | .assign ..
  | .assignOp .. | .ptrAssignAdd .. | .vload .. | .vstore .. | .comma .. | .call .. =>
    exact ⟨fun h => by simp [pureE] at h, fun h => by simp [pureLv] at h⟩

/-- A compound assignment, of which only the last step changes the memory (§6.5.16.2p3). -/
theorem hold_asg (hd : ctx.dm = .ilp32) (hsrc : ∀ n, Src ctx n) (hwf : m.WF) {lk ck : IntKind} {op : DataModel.ArithOp}
    {post : Bool} {l r : Expr} (hpl : pureLv .ilp32 chk l = true) (hpr : pureE .ilp32 chk r = true)
    (hop : safeOp .ilp32 chk op ck r = true) (hol : okE .ilp32 l = true) (hor : okE .ilp32 r = true) {K : Cont}
    (h : ∀ v m1, Val ctx env m (.assignOp lk op ck post l r) v m1 → D (.retRv v K) m1) :
    HOLD (.rv env (.assignOp lk op ck post l r) K) := by
  refine .next (s1 := .lv env l (.assignOp1F lk op ck post env r :: K)) rfl nofun no_trap_rv (by simp only [msr, sz, wt]; omega) (.inr ?_)
  refine (hold_pure hd hsrc hwf l).2 hpl hol _ fun p ⟨n, h1⟩ => .inr ?_
  refine .next (s1 := .rv env r (.assignOp2F lk op ck post p :: K)) rfl nofun no_trap_lv (by simp only [msr, wt]; omega) (.inr ?_)
  refine (hold_pure hd hsrc hwf r).1 hpr hor _ fun v h2 => .inr ?_
  refine .act (x := loadVal ctx (.int lk) p) (g := fun old => .retRv v (.assignOp3F lk op ck post p old :: K)) rfl nofun
    (no_trap (by cases v <;> rfl)) fun old m1 h3 => .inr ?_
  obtain ⟨rfl, -⟩ := loadVal_src hd rfl hwf h3
  refine ⟨rfl, by simp only [msr, wt]; omega, .inr ?_⟩
  refine .act (x := assignOpVal ctx lk op ck post p old v) (g := fun v => .retRv v K) rfl nofun ?_ fun w m2 h4 => .inl ?_
  · rintro rfl ⟨_, _, _, e, ht⟩
    cases e
    obtain ⟨o, kb, y, h5, rfl, -, h6⟩ := asg_trap.1 ht
    rw [hd] at h6
    exact h6 (safeOp_ok hop h2)
  · obtain ⟨k, h2⟩ := h2
    refine h w m2 ⟨max n k + 1, ?_⟩
    rw [evalRv]
    simp only [bind, StateT.bind, Except.bind, lv_up (Nat.le_max_left n k) h1, rv_up (Nat.le_max_right n k) h2, act, h3, h4]

theorem assignOpVal_post {lk ck : IntKind} {op : DataModel.ArithOp} {post : Bool} {p : Pointer} {old v r : Value} {m m1 : Mem}
    (h : assignOpVal ctx lk op ck post p old v m = .ok (r, m1)) :
    ∃ r', assignOpVal ctx lk op ck false p old v m = .ok (r', m1) := by
  unfold assignOpVal at h ⊢
  obtain ⟨o, m2, h1, h⟩ := bind_ok h
  obtain ⟨y, m3, h2, h⟩ := bind_ok h
  obtain ⟨z, m4, h3, h⟩ := bind_ok h
  obtain ⟨u, m5, h4, h⟩ := bind_ok h
  cases h
  exact ⟨_, by simp only [bind, StateT.bind, Except.bind, h1, h2, h3, h4]; rfl⟩

/-- What is stored does not depend on which value the assignment has. -/
theorem val_post {lk ck : IntKind} {op : DataModel.ArithOp} {post : Bool} {l r : Expr} {v : Value}
    {m1 : Mem} (h : Val ctx env m (.assignOp lk op ck post l r) v m1) :
    ∃ w, Val ctx env m (.assignOp lk op ck false l r) w m1 := by
  obtain ⟨n, h⟩ := h
  cases n with
  | zero => rw [evalRv] at h; cases h
  | succ n =>
    rw [evalRv] at h
    obtain ⟨p, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨v2, m3, h3, h4⟩ := bindM_ok h2
    obtain ⟨old, m4, h5, h6⟩ := bindM_ok h4
    obtain ⟨w, h7⟩ := assignOpVal_post (act_ok h6)
    exact ⟨w, n + 1, by rw [evalRv]; simp only [bind, StateT.bind, Except.bind, h1, h3, act, act_ok h5, h7]⟩

end

end safecc.Front.Wide
