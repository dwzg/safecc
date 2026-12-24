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

variable {st : Bool}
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

local notation "RR" => R (st := st) (ctx := ctx) (ctx' := ctx') X
local notation "PM" => PostM (st := st) (ctx := ctx) (ctx' := ctx') X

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

/-! ## Expressions that change nothing -/

/-- Evaluating such an expression leaves the memory as it is. -/
theorem pure_mem (hd : ctx.dm = .ilp32) : ∀ (n : Nat) (env : Env) (e : Expr) (m : Mem), m.WF → pureE e = true →
    okE .ilp32 ctx.tenv st e = true → (∀ p m1, evalLv ctx env n e m = .ok (p, m1) → m1 = m) ∧
      ∀ v m1, evalRv ctx env n e m = .ok (v, m1) → m1 = m ∧ KR e v := by
  intro n
  induction n with
  | zero => intro env e m _ _ _; exact ⟨fun _ _ h => (by rw [evalLv] at h; cases h), fun _ _ h => (by rw [evalRv] at h; cases h)⟩
  | succ n ih =>
    intro env e m hwf hp hok
    have ihl := fun e hp hok p m1 => (ih env e m hwf hp hok).1 p m1
    have ihr := fun e hp hok v m1 => (ih env e m hwf hp hok).2 v m1
    constructor
    · intro p m1 h
      cases e with
      | var x =>
        rw [evalLv] at h
        exact lookupVar_mem (act_ok h)
      | deref e =>
        rw [evalLv] at h
        obtain ⟨v, m2, h1, h2⟩ := bindM_ok h
        obtain ⟨-, rfl⟩ := asPtr_ok (act_ok h2)
        exact (ihr e (by simpa [pureE] using hp) (by simpa [okE] using hok) v _ h1).1
      | member e k tg fd =>
        rw [evalLv] at h
        obtain ⟨q, m2, h1, h2⟩ := bindM_ok h
        obtain rfl := memberPtr_mem (act_ok h2)
        simp only [okE, Bool.and_eq_true] at hok
        exact ihl e (by simpa [pureE] using hp) hok.2 q _ h1
      | _ => simp only [evalLv] at h; cases h
    · intro v m1 h
      have two : ∀ {a b : Expr}, pureE a = true → pureE b = true → okE .ilp32 ctx.tenv st a = true → okE .ilp32 ctx.tenv st b = true →
          ∀ {v1 v2 : Value} {m2 m3 : Mem}, evalRv ctx env n a m = .ok (v1, m2) → evalRv ctx env n b m2 = .ok (v2, m3) →
            m2 = m ∧ m3 = m := fun {a b} h1 h2 h3 h4 {v1 v2 m2 m3} h5 h6 => by
        obtain ⟨rfl, -⟩ := ihr a h1 h3 _ _ h5
        exact ⟨rfl, (ihr b h2 h4 _ _ h6).1⟩
      have htv : ∀ {v r : Value} {m m1 : Mem}, truthVal v m = .ok (r, m1) → m1 = m ∧ ∃ x, r = .int .int x := by
        intro v r m m1 h
        unfold truthVal at h
        obtain ⟨b, m2, h1, h2⟩ := bind_ok h
        cases h2
        exact ⟨truth_mem h1, by unfold intVal; exact ⟨_, rfl⟩⟩
      cases e with
      | intConst k x =>
        rw [evalRv] at h
        obtain ⟨rfl, rfl, -⟩ := constVal_ok (act_ok h)
        exact ⟨rfl, rfl⟩
      | nullPtr t => rw [evalRv] at h; cases h; exact ⟨rfl, rfl⟩
      | funcAddr g =>
        rw [evalRv] at h
        obtain ⟨rfl, p, rfl⟩ := funcVal_ok (act_ok h)
        exact ⟨rfl, rfl⟩
      | load t e =>
        rw [evalRv] at h
        simp only [okE, Bool.and_eq_true] at hok
        obtain ⟨q, m2, h1, h2⟩ := bindM_ok h
        obtain rfl := ihl e (by simpa [pureE] using hp) hok.2 q _ h1
        obtain ⟨rfl, h3, -⟩ := loadVal_src hd hok.1.1 hwf (act_ok h2)
        exact ⟨rfl, kr_of (by cases t <;> rfl) h3⟩
      | addrOf e | decay e =>
        rw [evalRv] at h
        obtain ⟨q, m2, h1, h2⟩ := bindM_ok h
        cases h2
        exact ⟨ihl e (by simpa [pureE] using hp) (by simpa [okE] using hok) q _ h1, rfl⟩
      | unop op k e =>
        rw [evalRv] at h
        obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
        obtain ⟨rfl, -⟩ := ihr e (by simpa [pureE] using hp) (by simp only [okE, Bool.and_eq_true] at hok; exact hok.2) _ _ h1
        have h2 := act_ok h2
        unfold unopVal at h2
        obtain ⟨x, m3, h3, h4⟩ := bind_ok h2
        obtain ⟨-, rfl⟩ := asIntOf_ok h3
        cases op with
        | neg => cases hn : ctx.dm.neg k x <;>
            simp only [hn, liftUB, bind, StateT.bind, Except.bind] at h4 <;> cases h4
                 exact ⟨rfl, rfl⟩
        | bnot => cases h4; exact ⟨rfl, rfl⟩
      | lnot e =>
        rw [evalRv] at h
        obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
        obtain ⟨rfl, -⟩ := ihr e (by simpa [pureE] using hp) (by simpa [okE] using hok) _ _ h1
        have h2 := act_ok h2
        unfold lnotVal at h2
        obtain ⟨b, m3, h3, h4⟩ := bind_ok h2
        cases h4
        exact ⟨truth_mem h3, rfl⟩
      | binop op k a b =>
        rw [evalRv] at h
        simp only [pureE, okE, Bool.and_eq_true] at hp hok
        obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
        obtain ⟨x, m3, h3, h4⟩ := bindM_ok h2
        obtain ⟨-, rfl⟩ := asIntOf_ok (act_ok h3)
        obtain ⟨v2, m4, h5, h6⟩ := bindM_ok h4
        obtain ⟨rfl, rfl⟩ := two hp.1 hp.2 hok.1.2 hok.2 h1 h5
        obtain ⟨rfl, _, _, _, -, -, -, rfl⟩ := binopVal_ok (act_ok h6)
        exact ⟨rfl, rfl⟩
      | cmp op k a b =>
        rw [evalRv] at h
        simp only [pureE, okE, Bool.and_eq_true] at hp hok
        obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
        obtain ⟨x, m3, h3, h4⟩ := bindM_ok h2
        obtain ⟨-, rfl⟩ := asIntOf_ok (act_ok h3)
        obtain ⟨v2, m4, h5, h6⟩ := bindM_ok h4
        obtain ⟨rfl, rfl⟩ := two hp.1 hp.2 hok.1.2 hok.2 h1 h5
        obtain ⟨rfl, _, -, rfl⟩ := cmpVal_ok (act_ok h6)
        exact ⟨rfl, rfl⟩
      | ptrCmp op a b =>
        rw [evalRv] at h
        simp only [pureE, okE, Bool.and_eq_true] at hp hok
        obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
        obtain ⟨x, m3, h3, h4⟩ := bindM_ok h2
        obtain ⟨-, rfl⟩ := asPtr_ok (act_ok h3)
        obtain ⟨v2, m4, h5, h6⟩ := bindM_ok h4
        obtain ⟨rfl, rfl⟩ := two hp.1 hp.2 hok.1 hok.2 h1 h5
        obtain ⟨rfl, x, rfl⟩ := ptrCmpVal_ok (act_ok h6)
        exact ⟨rfl, rfl⟩
      | ptrAdd t a b =>
        rw [evalRv] at h
        simp only [pureE, okE, Bool.and_eq_true] at hp hok
        obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
        obtain ⟨x, m3, h3, h4⟩ := bindM_ok h2
        obtain ⟨-, rfl⟩ := asPtr_ok (act_ok h3)
        obtain ⟨v2, m4, h5, h6⟩ := bindM_ok h4
        obtain ⟨rfl, rfl⟩ := two hp.1 hp.2 hok.1.2 hok.2 h1 h5
        have h6 := act_ok h6
        unfold ptrAddVal at h6
        obtain ⟨q, m5, h7, h8⟩ := bind_ok h6
        obtain ⟨-, rfl⟩ := Compiler.Kit.asInt_ok h7
        obtain ⟨y, m6, h9, h10⟩ := bind_ok h8
        obtain ⟨rfl, -⟩ := sizeAlignOf_ok h9
        obtain ⟨m7, m8, h11, h12⟩ := bind_ok h10
        cases h11
        cases hz : m6.ptrAdd x q y.1 with
        | error e => simp only [hz, liftUB, bind, StateT.bind, Except.bind] at h12; cases h12
        | ok z => simp only [hz, liftUB, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h12
                  cases h12; exact ⟨rfl, rfl⟩
      | ptrDiff t a b =>
        rw [evalRv] at h
        simp only [pureE, okE, Bool.and_eq_true] at hp hok
        obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
        obtain ⟨x, m3, h3, h4⟩ := bindM_ok h2
        obtain ⟨-, rfl⟩ := asPtr_ok (act_ok h3)
        obtain ⟨v2, m4, h5, h6⟩ := bindM_ok h4
        obtain ⟨rfl, rfl⟩ := two hp.1 hp.2 hok.1.2 hok.2 h1 h5
        have h6 := act_ok h6
        unfold ptrDiffVal at h6
        obtain ⟨q, m5, h7, h8⟩ := bind_ok h6
        obtain ⟨-, rfl⟩ := asPtr_ok h7
        obtain ⟨y, m6, h9, h10⟩ := bind_ok h8
        obtain ⟨rfl, -⟩ := sizeAlignOf_ok h9
        simp only at h10
        split at h10
        · cases h10
        · obtain ⟨m7, m8, h11, h12⟩ := bind_ok h10
          cases h11
          cases hz : m6.ptrDiff x q y.1 with
          | error e => simp only [hz, liftUB, bind, StateT.bind, Except.bind] at h12; cases h12
          | ok z =>
            simp only [hz, liftUB, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h12
            split at h12 <;> cases h12
            exact ⟨rfl, rfl⟩
      | cast s d e =>
        rw [evalRv] at h
        simp only [okE, Bool.and_eq_true] at hok
        obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
        cases s with
        | int ks =>
          obtain ⟨rfl, hk⟩ := ihr e (by simpa [pureE] using hp) hok.2 _ _ h1
          have hks : kindOf e = some ks := by simpa [srcOk] using hok.1.1.1
          have h2 := act_ok h2
          cases v1 with
          | int k x =>
            cases d with
            | int kd => rw [castVal_int] at h2; cases h2; exact ⟨rfl, rfl⟩
            | void => cases h2; exact ⟨rfl, rfl⟩
            | pointer q t => cases h2; exact ⟨rfl, rfl⟩
            | _ => cases h2
          | missing =>
            cases d with
            | int kd => cases kd <;> cases h2
            | void => cases h2; exact ⟨rfl, rfl⟩
            | _ => cases h2
          | byte k x tg =>
            cases d with
            | int kd =>
              rw [Compiler.Kit.castVal_int_byte] at h2
              split at h2
              · rename_i hch; cases h2; exact ⟨rfl, rfl, hch⟩
              · cases tg <;> cases h2; exact ⟨rfl, rfl⟩
            | void => cases h2; exact ⟨rfl, rfl⟩
            | pointer q t => cases tg <;> cases h2; exact ⟨rfl, rfl⟩
            | _ => cases h2
          | _ => have hk : kindOf e = none := hk; rw [hks] at hk; cases hk
        | _ => simp [pureE] at hp
      | logAnd a b =>
        rw [evalRv] at h
        simp only [pureE, okE, Bool.and_eq_true] at hp hok
        obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
        obtain ⟨rfl, -⟩ := ihr a hp.1 hok.1 _ _ h1
        obtain ⟨c, m3, h3, h4⟩ := bindM_ok h2
        obtain rfl := truth_mem (act_ok h3)
        cases c with
        | true =>
          obtain ⟨v2, m4, h5, h6⟩ := bindM_ok h4
          obtain ⟨rfl, -⟩ := ihr b hp.2 hok.2 _ _ h5
          obtain ⟨rfl, x, rfl⟩ := htv (act_ok h6)
          exact ⟨rfl, rfl⟩
        | false => cases h4; exact ⟨rfl, rfl⟩
      | logOr a b =>
        rw [evalRv] at h
        simp only [pureE, okE, Bool.and_eq_true] at hp hok
        obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
        obtain ⟨rfl, -⟩ := ihr a hp.1 hok.1 _ _ h1
        obtain ⟨c, m3, h3, h4⟩ := bindM_ok h2
        obtain rfl := truth_mem (act_ok h3)
        cases c with
        | false =>
          obtain ⟨v2, m4, h5, h6⟩ := bindM_ok h4
          obtain ⟨rfl, -⟩ := ihr b hp.2 hok.2 _ _ h5
          obtain ⟨rfl, x, rfl⟩ := htv (act_ok h6)
          exact ⟨rfl, rfl⟩
        | true => cases h4; exact ⟨rfl, rfl⟩
      | cond c a b =>
        rw [evalRv] at h
        simp only [pureE, okE, Bool.and_eq_true, beq_iff_eq] at hp hok
        obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
        obtain ⟨rfl, -⟩ := ihr c hp.1.1 hok.1.1.2 _ _ h1
        obtain ⟨t, m3, h3, h4⟩ := bindM_ok h2
        obtain rfl := truth_mem (act_ok h3)
        have hkc : kindOf (.cond c a b) = kindOf a := by rw [kindOf]
        cases t with
        | true =>
          obtain ⟨rfl, hk⟩ := ihr a hp.1.2 hok.1.2 _ _ h4
          refine ⟨rfl, ?_⟩
          exact hk.eq hkc
        | false =>
          obtain ⟨rfl, hk⟩ := ihr b hp.2 hok.2 _ _ h4
          refine ⟨rfl, ?_⟩
          exact hk.eq (hkc.trans hok.1.1.1)
      | comma a b =>
        rw [evalRv] at h
        simp only [pureE, okE, Bool.and_eq_true] at hp hok
        obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
        obtain ⟨rfl, -⟩ := ihr a hp.1 hok.1 _ _ h1
        obtain ⟨rfl, hk⟩ := ihr b hp.2 hok.2 _ _ h2
        have hkc : kindOf (.comma a b) = kindOf b := by rw [kindOf]
        refine ⟨rfl, ?_⟩
        exact hk.eq hkc
      | var x | deref e | member e k tg fd => rw [evalRv] at h; cases h
      | _ => simp [pureE] at hp

theorem simple_pure : ∀ (e : Expr), simpleLv e = true → pureE e = true
  | .var _, _ | .intConst .., _ => rfl
  | .member e _ _ _, h | .deref e, h | .load _ e, h | .decay e, h | .unop _ _ e, h => by
    rw [pureE]; rw [simpleLv] at h; exact simple_pure e h
  | .ptrAdd _ a b, h | .binop _ _ a b, h => by
    rw [simpleLv, Bool.and_eq_true] at h
    rw [pureE, simple_pure a h.1, simple_pure b h.2]; rfl
  | .cast (.int _) (.int _) e, h => by rw [simpleLv] at h; rw [pureE]; exact simple_pure e h

end

end safecc.Front.Wide
