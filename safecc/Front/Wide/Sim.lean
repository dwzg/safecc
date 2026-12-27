-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Expr

/-!
# The simulation: expressions

If the evaluation of an expression of the core program succeeds, that of
its translation, from a related memory and with enough fuel, gives a
related value and a related memory, or stops at a limit. By induction on
the fuel of the core program, for lvalues, values, arguments, calls and
statements at once (`Sim`). The step for expressions is here, the one for
statements in `safecc.Front.Wide.SimStmt`.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

open safecc.Compiler.Kit (bind_ok pure_ok)
open Fp (callees calleesL calleesS)

theorem bindM_ok {α β : Type} {x : M α} {f : α → M β} {m m' : Mem} {b : β}
    (h : (x >>= f) m = .ok (b, m')) : ∃ a m1, x m = .ok (a, m1) ∧ f a m1 = .ok (b, m') := by
  have e : (x >>= f) m = (match x m with | .ok (a, m') => f a m' | .error e => .error e) := by
    show (do let (a, m') ← x m; f a m') = _
    cases x m <;> rfl
  rw [e] at h
  revert h
  cases x m with
  | error e => intro h; cases h
  | ok p => intro h; exact ⟨p.1, p.2, rfl, h⟩

theorem act_ok {α : Type} {x : Act α} {m : Mem} {r : α × Mem} (h : act x m = .ok r) : x m = .ok r := by
  unfold act at h
  cases hx : x m with
  | ok y => rw [hx] at h; cases h; rfl
  | error e => rw [hx] at h; cases h

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt} {X : Loc}

local notation "RR" => R (ctx := ctx) (ctx' := ctx') X
local notation "PM" => PostM (ctx := ctx) (ctx' := ctx') X

/-! ## Actions that change nothing -/

theorem lookupVar_mem {c : Ctx Stmt} {env : Env} {x : Ident} {m m1 : Mem} {p : Pointer}
    (h : lookupVar c env x m = .ok (p, m1)) : m1 = m := by
  unfold lookupVar at h
  cases hl : (env.lookup x <|> c.globals.lookup x) with
  | none => rw [hl] at h; cases h
  | some q => rw [hl] at h; cases h; rfl

theorem memberPtr_mem {c : Ctx Stmt} {p r : Pointer} {k : CompositeKind} {tg fd : String} {m m1 : Mem}
    (h : memberPtr c p k tg fd m = .ok (r, m1)) : m1 = m := by
  unfold memberPtr at h
  cases hl : memberOffset? c.tenv k tg fd with
  | none => rw [hl] at h; cases h
  | some q => rw [hl] at h; cases h; rfl

theorem constVal_ok {c : Ctx Stmt} {k : IntKind} {x : Int} {v : Value} {m m1 : Mem}
    (h : constVal c k x m = .ok (v, m1)) : m1 = m ∧ v = .int k x ∧ c.dm.inRange k x := by
  unfold constVal at h
  by_cases hr : c.dm.inRange k x
  · rw [ite_eq_left (by simpa using hr)] at h; cases h; exact ⟨rfl, rfl, hr⟩
  · rw [ite_eq_right (by simpa using hr)] at h; cases h

theorem funcVal_ok {c : Ctx Stmt} {g : Ident} {v : Value} {m m1 : Mem}
    (h : funcVal c g m = .ok (v, m1)) : m1 = m ∧ ∃ p, v = .ptr p := by
  unfold funcVal at h
  cases hl : c.funPtrs.lookup g with
  | none => rw [hl] at h; cases h
  | some q => rw [hl] at h; cases h; exact ⟨rfl, q, rfl⟩

theorem sizeAlignOf_ok {c : Ctx Stmt} {t : CType} {r : Nat × Nat} {m m1 : Mem}
    (h : sizeAlignOf c t m = .ok (r, m1)) : m1 = m ∧ sizeAlign c.dm c.tenv t = some r := by
  unfold sizeAlignOf at h
  cases hl : sizeAlign c.dm c.tenv t with
  | none => rw [hl] at h; cases h
  | some q => rw [hl] at h; cases h; exact ⟨rfl, rfl⟩

theorem ptrCmpVal_ok {op : DataModel.CmpOp} {p : Pointer} {v r : Value} {m m1 : Mem}
    (h : ptrCmpVal op p v m = .ok (r, m1)) : m1 = m ∧ ∃ x, r = .int .int x := by
  unfold ptrCmpVal at h
  obtain ⟨q, m5, h7, h8⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := asPtr_ok h7
  obtain ⟨m6, m7, h9, h10⟩ := bind_ok h8
  cases h9
  have key : ∀ {α : Type} (z : Except UB α) (g : α → Value) {m m1 : Mem} {r : Value},
      (liftUB z >>= fun a => pure (g a) : Act Value) m = .ok (r, m1) →
      (∀ a, ∃ x, g a = .int .int x) → m1 = m ∧ ∃ x, r = .int .int x := fun {α} z g {m m1 r} h hg => by
    cases z with
    | error e => cases h
    | ok a => cases h; exact ⟨rfl, hg a⟩
  cases op with
  | eq => exact key _ _ h10 fun _ => ⟨_, rfl⟩
  | ne => exact key _ _ h10 fun _ => ⟨_, rfl⟩
  | lt => exact key _ (fun x : Nat × Nat => .int .int (DataModel.cmp .lt x.1 x.2)) h10 fun _ => ⟨_, rfl⟩
  | le => exact key _ (fun x : Nat × Nat => .int .int (DataModel.cmp .le x.1 x.2)) h10 fun _ => ⟨_, rfl⟩
  | gt => exact key _ (fun x : Nat × Nat => .int .int (DataModel.cmp .gt x.1 x.2)) h10 fun _ => ⟨_, rfl⟩
  | ge => exact key _ (fun x : Nat × Nat => .int .int (DataModel.cmp .ge x.1 x.2)) h10 fun _ => ⟨_, rfl⟩

/-! ## Lvalues that are evaluated twice -/

/-- An lvalue with `fixedLv` designates the same object at any time, and evaluating it changes nothing. -/
theorem fixed_lv {c : Ctx Stmt} {env : Env} {m m1 : Mem} : ∀ (n : Nat) (l : Expr) (p : Pointer), fixedLv l = true →
    evalLv c env n l m = .ok (p, m1) → m1 = m ∧ ∀ m2, evalLv c env n l m2 = .ok (p, m2) := by
  intro n
  induction n generalizing m m1 with
  | zero => intro l p _ h; rw [evalLv] at h; cases h
  | succ n ih =>
    intro l p hf h
    cases l with
    | var x =>
      rw [evalLv] at h
      have h := act_ok h
      unfold lookupVar at h
      cases hl : (env.lookup x <|> c.globals.lookup x) with
      | none => rw [hl] at h; cases h
      | some q =>
        rw [hl] at h; cases h
        exact ⟨rfl, fun m2 => by rw [evalLv]; unfold lookupVar; rw [hl]; rfl⟩
    | member e k tg fd =>
      rw [evalLv] at h
      obtain ⟨q, m2, h1, h2⟩ := bindM_ok h
      obtain ⟨rfl, h3⟩ := ih e q (by simpa [fixedLv] using hf) h1
      have h2 := act_ok h2
      unfold memberPtr at h2
      cases hl : memberOffset? c.tenv k tg fd with
      | none => rw [hl] at h2; cases h2
      | some r =>
        rw [hl] at h2; cases h2
        refine ⟨rfl, fun m3 => ?_⟩
        rw [evalLv]
        simp only [bind, StateT.bind, h3 m3, Except.bind]
        unfold memberPtr; rw [hl]; rfl
    | _ => simp [fixedLv] at hf

end

end safecc.Front.Wide
