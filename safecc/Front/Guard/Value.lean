-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Events
import safecc.Front.Sem.ElabInt
import safecc.Front.Guard.Rel

/-!
# What an evaluation gives, whatever the program

Every evaluation of the interpreter only extends the memory
(`Mem.Extends`), and every integer value that it gives is a value of its
kind (§6.2.5p4): `postAll`, by one induction on the fuel. The proof
that a program with checks does what the program without them does
(`safecc.Front.Guard.Sim`) uses both.
-/

namespace safecc.Front.Guard

open safecc.C safecc.C.Interp safecc.Front.Sem

/-- An integer value is one of its kind (§6.2.5p4). -/
def InKind (dm : DataModel) : Value → Prop
  | .int k x | .byte k x _ => dm.inRange k x
  | _ => True

/-- A value that a statement returns is one of its kind. -/
def OutInKind (dm : DataModel) : Outcome → Prop
  | .ret (some v) => InKind dm v
  | _ => True

theorem inKind_ptr {dm : DataModel} {p : Pointer} : InKind dm (.ptr p) := trivial

/-! ## Primitive actions -/

/-- What the action `x` gives has the property `P`. -/
structure Gives {α : Type} (P : α → Prop) (x : Act α) : Prop where
  val : ∀ m a m', x m = .ok (a, m') → P a

section

variable {α β : Type} {P : α → Prop} {Q : β → Prop}

theorem Gives.pure {a : α} (h : P a) : Gives P (pure a : Act α) := by
  constructor; intro m b m' e; cases e; exact h

theorem Gives.throw (f : Fault) : Gives P (throw f : Act α) := by
  constructor; intro m b m' e; cases e

theorem Gives.stuck (s : String) : Gives P (stuck s : Act α) := .throw _

theorem Gives.bind {x : Act α} {f : α → Act β} (h : Gives P x) (hf : ∀ a, P a → Gives Q (f a)) :
    Gives Q (x >>= f) := by
  constructor; intro m b m' e
  have e : (do let (a, m1) ← x m; f a m1) = .ok (b, m') := e
  cases hv : x m with
  | error f => rw [hv] at e; cases e
  | ok r => rw [hv] at e; exact (hf _ (h.val _ _ _ hv)).val _ _ _ e

theorem Gives.any {x : Act α} : Gives (fun _ => True) x := ⟨fun _ _ _ _ => trivial⟩

theorem Gives.liftUB {x : Except UB α} (h : ∀ a, x = .ok a → P a) : Gives P (liftUB x) := by
  cases x with
  | error e => exact .throw _
  | ok a => exact .pure (h a rfl)

/-- Only what the last action gives matters. -/
theorem Gives.then {x : Act α} {f : α → Act β} (hf : ∀ a, Gives Q (f a)) : Gives Q (x >>= f) :=
  .bind .any fun a _ => hf a

end

variable {dm : DataModel} {B : Type} {ctx : Ctx B}

theorem inKind_decode (hs : Sane dm) {k : IntKind} {bs : List MemByte} {v : Value}
    (h : decodeIntVal dm k bs = .ok v) : InKind dm v := by
  unfold decodeIntVal at h
  split at h
  · rename_i x t hb
    cases h
    split at hb
    · rename_i hc
      unfold Mem.byteTag at hb
      split at hb <;> cases hb
      · exact dm.convert_inRange _ _ (hs.width _)
      · exact inRange_zero hs _
    · cases hb
  · cases hd : Mem.decodeInt dm k bs with
    | error e => rw [hd] at h; cases h
    | ok x => rw [hd] at h; cases h; exact decodeInt_inRange hs hd

theorem gives_loadVal (hs : Sane ctx.dm) (t : CType) (p : Pointer) :
    Gives (InKind ctx.dm) (loadVal ctx t p) := by
  unfold loadVal
  refine .then fun r => .then fun m => .then fun bs => ?_
  split
  · exact .liftUB fun v h => inKind_decode hs h
  · exact .then fun _ => .pure trivial
  · exact .pure trivial
  · exact .bind (P := ctx.dm.inRange .uint) (.liftUB fun v h => decodeInt_inRange hs h) fun _ h => .pure h
  · exact .bind (P := ctx.dm.inRange .ullong) (.liftUB fun v h => decodeInt_inRange hs h) fun _ h => .pure h
  · exact .pure trivial
  · exact .stuck _

theorem inKind_bool (hs : Sane dm) (b : Bool) : InKind dm (intVal b) := inRange_bit hs b

theorem gives_constVal {k : IntKind} {v : Int} : Gives (InKind ctx.dm) (Interp.constVal ctx k v) := by
  unfold Interp.constVal
  split
  · rename_i h; exact .pure (show ctx.dm.inRange k v from of_decide_eq_true h)
  · exact .stuck _

theorem gives_funcVal {f : Ident} : Gives (InKind ctx.dm) (funcVal ctx f) := by
  unfold funcVal; split
  · exact .pure trivial
  · exact .stuck _

theorem gives_unopVal (hs : Sane ctx.dm) {op : UnOp} {k : IntKind} {v : Value} :
    Gives (InKind ctx.dm) (unopVal ctx op k v) := by
  unfold unopVal
  refine .then fun x => ?_
  split
  · exact .bind (P := ctx.dm.inRange k) (.liftUB fun v h => ctx.dm.neg_inRange k _ _ (hs.width _) h) fun _ h => .pure h
  · exact .pure (ctx.dm.bnot_inRange k _ (hs.width _))

theorem gives_lnotVal (hs : Sane dm) {v : Value} : Gives (InKind dm) (lnotVal v) := by
  unfold lnotVal; exact .then fun _ => .pure (inKind_bool hs _)

theorem gives_truthVal (hs : Sane dm) {v : Value} : Gives (InKind dm) (truthVal v) := by
  unfold truthVal; exact .then fun _ => .pure (inKind_bool hs _)

theorem gives_asIntOf {k : IntKind} {v : Value} (h : InKind dm v) : Gives (dm.inRange k) (asIntOf k v) := by
  unfold asIntOf
  split
  · split
    · rename_i e; subst e; exact .pure h
    · exact .stuck _
  · exact .stuck _
  · exact .throw _
  · exact .stuck _

theorem gives_binopVal (hs : Sane ctx.dm) {op : DataModel.ArithOp} {k : IntKind} {a : Int} {v : Value}
    (ha : ctx.dm.inRange k a) (hv : InKind ctx.dm v) : Gives (InKind ctx.dm) (binopVal ctx op k a v) := by
  unfold binopVal
  refine .bind (P := fun b => op.isShift = false → ctx.dm.inRange k b) ?_ fun b hb => ?_
  · split
    · rename_i h; exact ⟨fun _ _ _ _ e => by rw [h] at e; cases e⟩
    · exact ⟨fun _ _ _ h _ => (gives_asIntOf hv).val _ _ _ h⟩
  · exact .bind (P := ctx.dm.inRange k) (.liftUB fun x h => ctx.dm.arith_inRange' op k a b x (hs.width _) ha hb h)
      fun _ h => .pure h

theorem gives_cmpVal (hs : Sane dm) {op : DataModel.CmpOp} {k : IntKind} {a : Int} {v : Value} :
    Gives (InKind dm) (cmpVal op k a v) := by
  unfold cmpVal; exact .then fun _ => .pure (inRange_cmp hs _ _ _)

theorem gives_ptrCmpVal (hs : Sane dm) {op : DataModel.CmpOp} {p : Pointer} {v : Value} :
    Gives (InKind dm) (ptrCmpVal op p v) := by
  unfold ptrCmpVal
  refine .then fun _ => .then fun _ => ?_
  split
  · exact .then fun _ => .pure (inKind_bool hs _)
  · exact .then fun _ => .pure (inKind_bool hs _)
  · exact .then fun _ => .pure (inRange_cmp hs _ _ _)

theorem gives_ptrAddVal {t : CType} {p : Pointer} {v : Value} : Gives (InKind ctx.dm) (ptrAddVal ctx t p v) := by
  unfold ptrAddVal
  exact .then fun _ => .then fun _ => .then fun _ => .then fun _ => .pure trivial

theorem gives_ptrDiffVal {t : CType} {p : Pointer} {v : Value} : Gives (InKind ctx.dm) (ptrDiffVal ctx t p v) := by
  have h : ∀ d : Int, Gives (InKind ctx.dm) (if decide (ctx.dm.inRange .long d) then pure (.int .long d) else
      throw (.ub .ptrDiffOverflow) : Act Value) := fun d => by
    split
    · rename_i h; exact .pure (show ctx.dm.inRange .long d from of_decide_eq_true h)
    · exact .throw _
  unfold ptrDiffVal
  refine .then fun _ => .then fun r => ?_
  dsimp only
  split
  · exact .bind (P := fun _ => True) (.throw _) fun _ _ => .then fun _ => .then fun d => h d
  · exact .then fun _ => .then fun d => h d

theorem gives_castVal (hs : Sane ctx.dm) {t : CType} {v : Value} : Gives (InKind ctx.dm) (castVal ctx t v) := by
  unfold castVal
  split
  · exact .pure trivial
  · exact .throw _
  · refine .then fun b => .pure ?_
    have := ctx.dm.convert_inRange .bool (if b then 1 else 0) (hs.width _)
    cases b <;> simpa [DataModel.convert, InKind] using this
  · exact .pure (ctx.dm.convert_inRange _ _ (hs.width _))
  · split
    · exact .pure (ctx.dm.convert_inRange _ _ (hs.width _))
    · exact .then fun _ => .pure (ctx.dm.convert_inRange _ _ (hs.width _))
  · refine .then fun a => ?_
    split
    · rename_i h; exact .pure (show ctx.dm.inRange _ a from of_decide_eq_true h)
    · exact .throw _
  · exact .then fun _ => .pure trivial
  · exact .then fun _ => .then fun _ => .pure trivial
  · split
    · split
      · exact .throw _
      · exact .pure trivial
    · exact .pure trivial
  · exact .stuck _

theorem gives_assignVal (hs : Sane ctx.dm) {t : CType} {p : Pointer} {v : Value} :
    Gives (InKind ctx.dm) (assignVal ctx t p v) := by
  unfold assignVal; exact .then fun _ => gives_loadVal hs _ _

theorem gives_assignOpVal (hs : Sane ctx.dm) {lk ck : IntKind} {op : DataModel.ArithOp} {post : Bool}
    {p : Pointer} {old v : Value} (h : InKind ctx.dm old) :
    Gives (InKind ctx.dm) (assignOpVal ctx lk op ck post p old v) := by
  unfold assignOpVal
  refine .then fun _ => .then fun _ => .then fun _ => .then fun _ => .pure ?_
  split
  · exact h
  · exact ctx.dm.convert_inRange _ _ (hs.width _)

theorem gives_ptrAssignAddVal {t : CType} {post : Bool} {p old : Pointer} {v : Value} :
    Gives (InKind ctx.dm) (ptrAssignAddVal ctx t post p old v) := by
  unfold ptrAssignAddVal
  exact .then fun _ => .then fun _ => .then fun _ => .then fun _ => .then fun _ => .pure trivial

theorem gives_volatileLoad (hs : Sane ctx.dm) {k : IntKind} {p : Pointer} :
    Gives (InKind ctx.dm) (volatileLoad ctx k p) := by
  unfold volatileLoad
  refine .then fun r => ?_
  dsimp only
  split
  · have hb : ∀ n : Nat, Gives (ctx.dm.inRange .bool) (if n ≤ 1 then pure (n : Int) else
        throw (.ub .uninitialized) : Act Int) := by
      intro n
      split
      · rename_i hn
        refine .pure ?_
        have := ctx.dm.convert_inRange .bool n (hs.width _)
        have hc : ctx.dm.convert .bool n = n := by
          simp only [DataModel.convert, ↓reduceIte]; split <;> omega
        rwa [hc] at this
      · exact .throw _
    have h : ∀ n : Nat, Gives (InKind ctx.dm) (if k = .bool then (do
          let x ← (if n ≤ 1 then pure (n : Int) else throw (.ub .uninitialized) : Act Int)
          emit (.vread p.addr r.1 x)
          pure (.int k x)) else (do
          let x ← (pure (ctx.dm.convert k n) : Act Int)
          emit (.vread p.addr r.1 x)
          pure (.int k x)) : Act Value) := by
      intro n
      split
      · rename_i e; subst e
        exact .bind (hb n) fun _ hx => .then fun _ => .pure hx
      · exact .bind (P := ctx.dm.inRange k) (.pure (ctx.dm.convert_inRange _ _ (hs.width _)))
          fun _ hx => .then fun _ => .pure hx
    split
    · exact .bind (P := fun _ => True) (.throw _) fun _ _ => .then fun _ => h _
    · exact .then fun _ => h _
  · exact .bind (gives_loadVal hs _ _) fun _ h => .then fun _ => .then fun _ => .pure h

theorem gives_volatileStore (hs : Sane ctx.dm) {k : IntKind} {p : Pointer} {v : Value} :
    Gives (InKind ctx.dm) (volatileStore ctx k p v) := by
  have h : ∀ x, InKind ctx.dm (convTag k (ctx.dm.convert k x) v) := by
    intro x; unfold convTag; split <;> exact ctx.dm.convert_inRange _ _ (hs.width _)
  unfold volatileStore
  refine .then fun r => .then fun x => ?_
  dsimp only
  split
  · split
    · exact .then fun _ => .then fun _ => .pure (h _)
    · exact .then fun _ => .pure (h _)
  · exact .then fun _ => .then fun _ => .pure (h _)

theorem gives_volatileRead (hs : Sane ctx.dm) {t : CType} {p : Pointer} :
    Gives (InKind ctx.dm) (volatileRead ctx t p) := by
  unfold volatileRead
  split
  · exact gives_volatileLoad hs
  · unfold volatilePtrLoad
    exact .then fun _ => .then fun _ => .then fun _ => .then fun _ => .pure trivial
  · exact .throw _

theorem gives_volatileWrite (hs : Sane ctx.dm) {t : CType} {p : Pointer} {v : Value} :
    Gives (InKind ctx.dm) (volatileWrite ctx t p v) := by
  unfold volatileWrite
  split
  · exact gives_volatileStore hs
  · unfold volatilePtrStore
    exact .then fun _ => .then fun _ => .then fun _ => .then fun _ => .pure trivial
  · exact .throw _

theorem gives_leaveFun (hs : Sane ctx.dm) {f : Fun B} {ids : List AllocId} {o : Outcome} (h : OutInKind ctx.dm o) :
    Gives (InKind ctx.dm) (leaveFun ctx f ids o) := by
  unfold leaveFun
  refine .then fun _ => .then fun _ => ?_
  split
  · exact .then fun _ => .pure h
  · split
    · exact .pure trivial
    · split
      · exact .pure (inRange_zero hs _)
      · exact .pure trivial
  · split
    · exact .pure trivial
    · split
      · exact .pure (inRange_zero hs _)
      · exact .pure trivial
  · exact .stuck _
  · exact .stuck _
  · exact .stuck _

/-! ## Evaluation -/

/-- `c` extends the memory, and what it gives has the property `P`. -/
def Post {α : Type} (P : α → Prop) (c : M α) : Prop :=
  ∀ m a m', c m = .ok (a, m') → Mem.Extends m m' ∧ P a

section

variable {α β : Type} {P : α → Prop} {Q : β → Prop}

theorem Post.pure {a : α} (h : P a) : Post P (pure a : M α) := by
  intro m b m' e; cases e; exact ⟨.refl _, h⟩

theorem Post.throw (e : Stop) : Post P (throw e : M α) := by intro m b m' h; cases h

theorem Post.act {x : Act α} (h : Grows x) (hg : Gives P x) : Post P (act x) := by
  intro m a m' e
  unfold C.act at e
  cases hv : x m with
  | error f => rw [hv] at e; cases e
  | ok r => rw [hv] at e; cases e; exact ⟨h.ext _ _ _ hv, hg.val _ _ _ hv⟩

theorem Post.bind {c : M α} {d : α → M β} (h : Post P c) (hd : ∀ a, P a → Post Q (d a)) : Post Q (c >>= d) := by
  intro m b m2 e
  have e : (do let (a, m') ← c m; d a m') = .ok (b, m2) := e
  cases hc : c m with
  | error e' => rw [hc] at e; cases e
  | ok r =>
    obtain ⟨a, m1⟩ := r
    rw [hc] at e
    obtain ⟨h1, h2⟩ := h m a m1 hc
    obtain ⟨h3, h4⟩ := hd a h2 m1 b m2 e
    exact ⟨h1.trans h3, h4⟩

end

variable (ctx : Ctx Stmt)

theorem outInKind_ret {dm : DataModel} : OutInKind dm .normal := trivial

/-- `Post` for all the evaluation functions. -/
structure PostAll (fuel : Nat) : Prop where
  lv : ∀ env e, Post (fun _ => True) (evalLv ctx env fuel e)
  rv : ∀ env e, Post (InKind ctx.dm) (evalRv ctx env fuel e)
  args : ∀ env es, Post (fun _ => True) (evalArgs ctx env fuel es)
  call : ∀ fty fv vs, Post (InKind ctx.dm) (callFun ctx fuel fty fv vs)
  stmt : ∀ env s tgt, Post (OutInKind ctx.dm) (execStmt ctx env fuel s tgt)

variable {ctx}

set_option hygiene false in
macro "post" : tactic => `(tactic| repeat' (first
  | with_reducible exact .pure trivial | with_reducible exact .throw _
  | with_reducible exact .pure inKind_ptr | with_reducible exact .pure outInKind_ret
  | with_reducible exact .pure (inKind_bool hs _)
  | with_reducible exact ih.lv _ _ | with_reducible exact ih.rv _ _ | with_reducible exact ih.args _ _
  | with_reducible exact ih.call _ _ _ | with_reducible exact ih.stmt _ _ _
  | with_reducible exact .act (grows_stuck _) (.stuck _)
  | with_reducible exact .act (grows_constVal _ _ _) gives_constVal
  | with_reducible exact .act (grows_loadVal _ _ _) (gives_loadVal hs _ _)
  | with_reducible exact .act (grows_funcVal _ _) gives_funcVal
  | with_reducible exact .act (grows_unopVal _ _ _ _) (gives_unopVal hs)
  | with_reducible exact .act (grows_lnotVal _) (gives_lnotVal hs)
  | with_reducible exact .act (grows_truthVal _) (gives_truthVal hs)
  | with_reducible exact .act (grows_binopVal _ _ _ _ _) (gives_binopVal hs (by assumption) (by assumption))
  | with_reducible exact .act (grows_cmpVal _ _ _ _) (gives_cmpVal hs)
  | with_reducible exact .act (grows_ptrCmpVal _ _ _) (gives_ptrCmpVal hs)
  | with_reducible exact .act (grows_ptrAddVal _ _ _ _) gives_ptrAddVal
  | with_reducible exact .act (grows_ptrDiffVal _ _ _ _) gives_ptrDiffVal
  | with_reducible exact .act (grows_castVal _ _ _) (gives_castVal hs)
  | with_reducible exact .act (grows_assignVal _ _ _ _) (gives_assignVal hs)
  | with_reducible exact .act (grows_assignOpVal _ _ _ _ _ _ _ _) (gives_assignOpVal hs (by assumption))
  | with_reducible exact .act (grows_ptrAssignAddVal _ _ _ _ _ _) gives_ptrAssignAddVal
  | with_reducible exact .act (grows_volatileRead _ _ _) (gives_volatileRead hs)
  | with_reducible exact .act (grows_volatileWrite _ _ _ _) (gives_volatileWrite hs)
  | with_reducible exact .act (grows_leaveFun _ _ _ _) (gives_leaveFun hs (by assumption))
  | with_reducible exact .act (grows_lookupVar _ _ _) .any
  | with_reducible exact .act (grows_memberPtr _ _ _ _ _) .any
  | with_reducible exact .act (grows_asPtr _) .any
  | with_reducible refine .bind (ih.lv _ _) (fun _ _ => ?_)
  | with_reducible refine .bind (ih.rv _ _) (fun _ _ => ?_)
  | with_reducible refine .bind (ih.args _ _) (fun _ _ => ?_)
  | with_reducible refine .bind (ih.stmt _ _ _) (fun _ _ => ?_)
  | with_reducible refine .bind (.act (grows_asPtr _) .any) (fun _ _ => ?_)
  | with_reducible refine .bind (.act (grows_truth _) .any) (fun _ _ => ?_)
  | with_reducible refine .bind (.act (grows_asIntOf _ _) (gives_asIntOf (by assumption))) (fun _ _ => ?_)
  | with_reducible refine .bind (.act (grows_loadVal _ _ _) (gives_loadVal hs _ _)) (fun _ _ => ?_)
  | with_reducible refine .bind (.act (grows_loadPtr _ _ _) .any) (fun _ _ => ?_)
  | with_reducible refine .bind (.act (grows_enterFun _ _ _ _) .any) (fun _ _ => ?_)
  | with_reducible refine .bind (.act (grows_allocObjects _ _ _) .any) (fun _ _ => ?_)
  | with_reducible refine .bind (.act (grows_killAll _) .any) (fun _ _ => ?_)
  | with_reducible refine .bind (.act (grows_uninitVar _ _ _ _) .any) (fun _ _ => ?_)
  | with_reducible refine .bind (.act (grows_switchTarget _ _ _) .any) (fun _ _ => ?_)
  | with_reducible exact .pure (by assumption)
  | exact .pure (show OutInKind _ (.ret (some _)) by assumption) | exact .pure (show OutInKind _ _ from trivial)
  | split))

theorem postAll (hs : Sane ctx.dm) : ∀ fuel, PostAll ctx fuel
  | 0 => by
    constructor <;> intros
    · rw [evalLv]; exact .throw _
    · rw [evalRv]; exact .throw _
    · rw [evalArgs]; exact .throw _
    · rw [callFun]; exact .throw _
    · rw [execStmt]; exact .throw _
  | fuel + 1 => by
    have ih := postAll hs fuel
    refine ⟨fun env e => ?_, fun env e => ?_, fun env es => ?_, fun fty fv vs => ?_, fun env s tgt => ?_⟩
    · rw [evalLv.eq_def]; dsimp only; post
    · rw [evalRv.eq_def]; dsimp only; post
    · rw [evalArgs.eq_def]; dsimp only; post
    · rw [callFun.eq_def]; dsimp only; post
    · rw [execStmt.eq_def]; dsimp only
      refine .bind (P := OutInKind ctx.dm) ?_ fun o ho => ?_
      · post
      · post

/-! ## What the form of an expression says about its value -/

/-- `v` is an integer value of kind `k`, or the missing value of a function
that ended without a `return` (§6.9.1p12). -/
def IsKind (k : IntKind) (v : Value) : Prop :=
  (∃ x, v = .int k x) ∨ (k.isChar = true ∧ ∃ x t, v = .byte k x t) ∨ v = .missing

/-- What `c` gives has the property `P`. -/
def GivesM {α : Type} (P : α → Prop) (c : M α) : Prop := ∀ m a m', c m = .ok (a, m') → P a

section

variable {α β : Type} {P : α → Prop} {Q : β → Prop}

theorem GivesM.act {x : Act α} (h : Gives P x) : GivesM P (act x) := by
  intro m a m' e
  unfold C.act at e
  cases hv : x m with
  | error f => rw [hv] at e; cases e
  | ok r => rw [hv] at e; cases e; exact h.val _ _ _ hv

theorem GivesM.pure {a : α} (h : P a) : GivesM P (pure a : M α) := by
  intro m b m' e; cases e; exact h

theorem GivesM.any {c : M α} : GivesM (fun _ => True) c := fun _ _ _ _ => trivial

theorem GivesM.bind {c : M α} {d : α → M β} (h : GivesM P c) (hd : ∀ a, P a → GivesM Q (d a)) :
    GivesM Q (c >>= d) := by
  intro m b m2 e
  have e : (do let (a, m') ← c m; d a m') = .ok (b, m2) := e
  cases hc : c m with
  | error e' => rw [hc] at e; cases e
  | ok r => rw [hc] at e; exact hd _ (h _ _ _ hc) _ _ _ e

theorem GivesM.then {c : M α} {d : α → M β} (hd : ∀ a, GivesM Q (d a)) : GivesM Q (c >>= d) :=
  .bind .any fun a _ => hd a

end

theorem kind_loadVal {k : IntKind} {p : Pointer} :
    Gives (IsKind k) (loadVal ctx (.int k) p) := by
  unfold loadVal
  refine .then fun r => .then fun m => .then fun bs => .liftUB fun v h => ?_
  unfold decodeIntVal at h
  split at h
  · rename_i hb
    cases h
    split at hb
    · rename_i hc; exact .inr (.inl ⟨hc, _, _, rfl⟩)
    · cases hb
  · cases hd : Mem.decodeInt ctx.dm k bs with
    | error e => rw [hd] at h; cases h
    | ok x => rw [hd] at h; cases h; exact .inl ⟨_, rfl⟩

theorem kind_castVal {k : IntKind} {v : Value} : Gives (IsKind k) (castVal ctx (.int k) v) := by
  unfold castVal
  split
  · rename_i h; cases h
  · exact .throw _
  · rename_i h; cases h; exact .then fun b => .pure (.inl ⟨_, rfl⟩)
  · rename_i h; cases h; exact .pure (.inl ⟨_, rfl⟩)
  · rename_i h; cases h
    split
    · rename_i hc; exact .pure (.inr (.inl ⟨hc, _, _, rfl⟩))
    · exact .then fun _ => .pure (.inl ⟨_, rfl⟩)
  · rename_i h; cases h
    refine .then fun a => ?_
    split
    · exact .pure (.inl ⟨_, rfl⟩)
    · exact .throw _
  · rename_i h; cases h
  · rename_i h; cases h
  · rename_i h; cases h
  · exact .stuck _

theorem kind_int {k : IntKind} {x : Int} : IsKind k (.int k x) := .inl ⟨_, rfl⟩

/-- A function called `main` returns an `int` (§5.1.2.2.1). -/
def MainInt (ctx : Ctx Stmt) : Prop := ∀ r ∈ ctx.funcs, r.2.name = ctx.mainName → r.2.ret = .int .int

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} : ∀ {l : List (α × β)},
    l.lookup a = some b → (a, b) ∈ l
  | (a', b') :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i e; cases h; rw [beq_iff_eq] at e; subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem gives_enterFun {t : CType} {fv : Value} {vs : List Value} :
    Gives (fun r => (∃ id, (id, r.1) ∈ ctx.funcs) ∧ callable r.1.type t = true) (enterFun ctx t fv vs) := by
  unfold enterFun
  refine .then fun p => .bind (P := fun f => ∃ id, (id, f) ∈ ctx.funcs) ?_ fun f hf => ?_
  · unfold lookupFun
    split
    · refine .then fun m => ?_
      split
      · rename_i h _
        split
        · exact .then fun _ => .pure ⟨_, lookup_mem h⟩
        · exact .throw _
      · exact .throw _
    · exact .throw _
  · refine .bind (P := fun _ => callable f.type t = true) ?_ fun r hr => .pure ⟨hf, hr⟩
    unfold bindParams
    dsimp only
    split
    · exact .bind (P := fun _ => False) (.throw _) fun _ h => h.elim
    · rename_i h
      have h : callable f.type t = true := by
        by_cases e : callable f.type t = true
        · exact e
        · exact absurd (.inl (by simpa using e)) h
      exact ⟨fun _ _ _ _ => h⟩

theorem kind_leaveFun {k : IntKind} {f : FunDef} {ids : List AllocId} {o : Outcome}
    (hk : f.ret = .int k) (hm : f.name = ctx.mainName → f.ret = .int .int) :
    Gives (IsKind k) (leaveFun ctx f ids o) := by
  have hmiss : IsKind k .missing := .inr (.inr rfl)
  have hend : Gives (IsKind k) (if (f.ret == .void) = true then pure .void
      else if (f.name == ctx.mainName) = true then pure (.int .int 0) else pure .missing : Act Value) := by
    rw [hk]
    split
    · rename_i h; simp at h
    · split
      · rename_i h
        have := hm (by simpa using h)
        rw [hk] at this
        cases this
        exact .pure kind_int
      · exact .pure hmiss
  unfold leaveFun
  refine .then fun _ => .then fun _ => ?_
  split
  · rename_i v
    refine .bind (P := fun _ => IsKind k v) ?_ fun _ h => .pure h
    rw [hk]
    cases v with
    | int k' x =>
      simp only [retCheck]
      split
      · rename_i e; subst e; exact .pure kind_int
      · exact .stuck _
    | byte k' x t =>
      simp only [retCheck]
      split
      · rename_i e; obtain ⟨rfl, e⟩ := e; exact .pure (.inr (.inl ⟨e, _, _, rfl⟩))
      · exact .stuck _
    | missing => exact .throw _
    | _ => exact .stuck _
  · exact hend
  · exact hend
  · exact .stuck _
  · exact .stuck _
  · exact .stuck _

/-- **The kind of a value is the one that the form of the expression says**
(§6.5p1). -/
theorem kindOf_val (hm : MainInt ctx) : ∀ (n : Nat) (env : C.Env) (e : Expr) (k : IntKind),
    kindOf e = some k → GivesM (IsKind k) (evalRv ctx env n e)
  | 0, env, e, k, _ => by rw [evalRv]; intro m a m' h; cases h
  | n + 1, env, e, k, h => by
    have ih := kindOf_val  hm n env
    unfold kindOf at h
    split at h
    · cases h; rw [evalRv]; refine .act ?_; unfold Interp.constVal; split
      · exact .pure kind_int
      · exact .stuck _
    · cases h; rw [evalRv]; exact .then fun _ => .act kind_loadVal
    · cases h; rw [evalRv]; refine .then fun _ => .act ?_
      unfold unopVal; refine .then fun _ => ?_
      split
      · exact .then fun _ => .pure kind_int
      · exact .pure kind_int
    · cases h; rw [evalRv]; exact .then fun _ => .act kind_castVal
    · cases h; rw [evalRv]; refine .then fun _ => .then fun _ => .then fun _ => .act ?_
      unfold binopVal; exact .then fun _ => .then fun _ => .pure kind_int
    · cases h; rw [evalRv]; refine .then fun _ => .then fun _ => .act ?_
      unfold assignVal; exact .then fun _ => kind_loadVal
    · cases h; rw [evalRv]
      refine .then fun _ => .then fun _ => .bind (.act (kind_loadVal )) fun old ho => .act ?_
      unfold assignOpVal
      refine .then fun _ => .then fun _ => .then fun _ => .then fun _ => .pure ?_
      split
      · exact ho
      · exact kind_int
    · cases h; rw [evalRv]; refine .then fun _ => .act ?_
      unfold volatileRead volatileLoad
      refine .then fun r => ?_
      dsimp only
      split
      · split
        · exact .bind (P := fun _ => False) (.throw _) fun _ h => h.elim
        · refine .then fun _ => ?_
          split
          · exact .then fun _ => .then fun _ => .pure kind_int
          · exact .then fun _ => .then fun _ => .pure kind_int
      · exact .bind (kind_loadVal ) fun _ h => .then fun _ => .then fun _ => .pure h
    · cases h
      rw [evalRv]
      refine .then fun _ => .then fun vs => ?_
      cases n with
      | zero => rw [callFun]; intro m a m' h; cases h
      | succ n =>
        rw [callFun]
        refine .bind (.act gives_enterFun) fun r hr => .then fun o => .act ?_
        obtain ⟨⟨id, h1⟩, h2⟩ := hr
        refine kind_leaveFun ?_ (hm _ h1)
        exact callable_int h2
    all_goals try (cases h; rw [evalRv])
    · refine .then fun _ => .act ?_
      unfold lnotVal; exact .then fun _ => .pure kind_int
    · refine .then fun _ => .then fun _ => .then fun _ => .act ?_
      unfold cmpVal; exact .then fun _ => .pure kind_int
    · refine .then fun _ => .then fun _ => .then fun _ => .act ?_
      unfold ptrCmpVal; refine .then fun _ => .then fun _ => ?_
      split <;> exact .then fun _ => .pure kind_int
    · refine .then fun _ => .then fun b => ?_
      split
      · refine .then fun _ => .act ?_
        unfold truthVal; exact .then fun _ => .pure kind_int
      · exact .pure kind_int
    · refine .then fun _ => .then fun b => ?_
      split
      · exact .pure kind_int
      · refine .then fun _ => .act ?_
        unfold truthVal; exact .then fun _ => .pure kind_int
    · rename_i c a b
      split at h
      · rename_i ka kb ha hb
        split at h
        · rename_i e; subst e; cases h
          rw [evalRv]
          refine .then fun _ => .then fun t => ?_
          split
          · exact ih _ _ ha
          · exact ih _ _ hb
        · cases h
      · cases h
    · rw [evalRv]; exact .then fun _ => ih _ _ h
    · cases h

/-- A value that `isNum` says is a number is one. -/
theorem isNum_val (hm : MainInt ctx) {n : Nat} {env : C.Env} {e : Expr} (h : isNum e = true) :
    GivesM (fun v => (∃ k x, v = .int k x)) (evalRv ctx env n e) := by
  cases n with
  | zero => rw [evalRv]; intro m a m' h; cases h
  | succ n =>
    unfold isNum at h
    split at h
    · rw [evalRv]; refine .act ?_; unfold Interp.constVal; split
      · exact .pure ⟨_, _, rfl⟩
      · exact .stuck _
    · rename_i s k a
      rw [Option.any_eq_true] at h
      obtain ⟨k', h1, h2⟩ := h
      rw [evalRv]
      refine .bind (kindOf_val hm n env a k' h1) fun v hv => .act ?_
      rcases hv with ⟨x, rfl⟩ | ⟨h3, -⟩ | rfl
      · unfold castVal; exact .pure ⟨_, _, rfl⟩
      · simp [h3] at h2
      · unfold castVal; exact .throw _
    · cases h

/-- What a number is as a condition (§6.8.4.1p2). -/
theorem act_truth_int {k : IntKind} {x : Int} {m : Mem} : act (truth (.int k x)) m = .ok (x != 0, m) := rfl

theorem act_truthVal_int {k : IntKind} {x : Int} {m : Mem} :
    act (truthVal (.int k x)) m = .ok (.int .int (if x = 0 then 0 else 1), m) := by
  by_cases h : x = 0 <;>
    simp [truthVal, truth, intVal, h, act, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

theorem act_lnotVal_int {k : IntKind} {x : Int} {m : Mem} :
    act (lnotVal (.int k x)) m = .ok (.int .int (if x = 0 then 1 else 0), m) := by
  by_cases h : x = 0 <;>
    simp [lnotVal, truth, intVal, h, act, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

/-- The value of an expression that has the form of an integer constant expression (§6.6p6). -/
theorem constVal?_val {e : Expr} : ∀ {n : Nat} {env : C.Env} {k : IntKind} {x : Int},
    constVal? ctx.dm e = some (k, x) → ∀ {m m' : Mem} {v : Value}, evalRv ctx env n e m = .ok (v, m') →
      v = .int k x ∧ m' = m := by
  fun_induction constVal? ctx.dm e with
  | case1 k v h =>
    intro n env k1 x hc m m' w hw
    cases hc
    cases n with
    | zero => rw [evalRv] at hw; cases hw
    | succ n =>
      rw [evalRv] at hw
      simp only [Interp.constVal, h, decide_true, ↓reduceIte] at hw
      cases hw; exact ⟨rfl, rfl⟩
  | case2 k v h => intro n env k1 x hc; cases hc
  | case3 s k a ih =>
    intro n env k1 x hc m m' w hw
    simp only [Option.map_eq_some_iff] at hc
    obtain ⟨⟨k2, y⟩, h1, h2⟩ := hc
    cases h2
    cases n with
    | zero => rw [evalRv] at hw; cases hw
    | succ n =>
      rw [evalRv] at hw
      have h2 : (do let (a, m1) ← evalRv ctx env n a m; act (castVal ctx (.int k) a) m1) = .ok (w, m') := hw
      clear hw
      cases ha : evalRv ctx env n a m with
      | error e => rw [ha] at h2; cases h2
      | ok r =>
        obtain ⟨v, m1⟩ := r
        rw [ha] at h2
        obtain ⟨rfl, rfl⟩ := ih h1 ha
        have hw : act (castVal ctx (.int k) (.int k2 y)) m1 = .ok (w, m') := h2
        have hc : castVal ctx (.int k) (.int k2 y) = pure (.int k (ctx.dm.convert k y)) := by
          cases k <;> rfl
        rw [hc] at hw
        cases hw; exact ⟨rfl, rfl⟩
  | case4 op k a b x y hy hx hk r hr iha ihb =>
    intro n env k1 z hc m m' w hw
    cases hc
    obtain ⟨kx, x⟩ := x
    obtain ⟨ky, y⟩ := y
    dsimp only at hk hr
    obtain ⟨rfl, hk⟩ := hk
    cases n with
    | zero => rw [evalRv] at hw; cases hw
    | succ n =>
      rw [evalRv] at hw
      simp only [bind, StateT.bind, Except.bind] at hw
      cases ha : evalRv ctx env n a m with
      | error e => simp only [ha] at hw; cases hw
      | ok r1 =>
        obtain ⟨v1, m1⟩ := r1
        obtain ⟨rfl, rfl⟩ := iha hx ha
        have ho : act (asIntOf kx (.int kx x)) m1 = .ok (x, m1) := by
          simp [asIntOf, act, pure, StateT.pure, Except.pure]
        simp only [ha, ho] at hw
        cases hb : evalRv ctx env n b m1 with
        | error e => simp only [hb] at hw; cases hw
        | ok r2 =>
          obtain ⟨v2, m2⟩ := r2
          obtain ⟨rfl, rfl⟩ := ihb hy hb
          simp only [hb] at hw
          have hc : act (binopVal ctx op kx x (.int ky y)) m2 = .ok (.int kx r, m2) := by
            have h : (if op.isShift then asPromInt (.int ky y) else asIntOf kx (.int ky y)) = pure y := by
              split
              · rfl
              · rename_i hs
                have e : ky = kx := hk.resolve_right hs
                simp [asIntOf, e]
            unfold binopVal
            rw [h]
            simp [hr, liftUB, act, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
          rw [hc] at hw
          cases hw; exact ⟨rfl, rfl⟩
  | case8 a x hx r hr ih =>
    intro n env k1 z hc m m' w hw
    cases hc
    obtain ⟨kx, x⟩ := x
    dsimp only at hr ⊢
    cases n with
    | zero => rw [evalRv] at hw; cases hw
    | succ n =>
      rw [evalRv] at hw
      simp only [bind, StateT.bind, Except.bind] at hw
      cases ha : evalRv ctx env n a m with
      | error e => simp only [ha] at hw; cases hw
      | ok r1 =>
        obtain ⟨v1, m1⟩ := r1
        obtain ⟨rfl, rfl⟩ := ih hx ha
        simp only [ha] at hw
        have hc : act (unopVal ctx .neg kx (.int kx x)) m1 = .ok (.int kx r, m1) := by
          simp [unopVal, asIntOf, hr, liftUB, act, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
        rw [hc] at hw
        cases hw; exact ⟨rfl, rfl⟩
  | case12 a x hx ih =>
    intro n env k1 z hc m m' w hw
    cases hc
    obtain ⟨kx, x⟩ := x
    dsimp only at ⊢
    cases n with
    | zero => rw [evalRv] at hw; cases hw
    | succ n =>
      rw [evalRv] at hw
      simp only [bind, StateT.bind, Except.bind] at hw
      cases ha : evalRv ctx env n a m with
      | error e => simp only [ha] at hw; cases hw
      | ok r1 =>
        obtain ⟨v1, m1⟩ := r1
        obtain ⟨rfl, rfl⟩ := ih hx ha
        simp only [ha] at hw
        have hc : act (unopVal ctx .bnot kx (.int kx x)) m1 = .ok (.int kx (ctx.dm.bnot kx x), m1) := by
          simp [unopVal, asIntOf, act, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
        rw [hc] at hw
        cases hw; exact ⟨rfl, rfl⟩
  | case15 a x hx ih =>
    intro n env k1 z hc m m' w hw
    cases hc
    obtain ⟨kx, x⟩ := x
    cases n with
    | zero => rw [evalRv] at hw; cases hw
    | succ n =>
      rw [evalRv] at hw
      simp only [bind, StateT.bind, Except.bind] at hw
      cases ha : evalRv ctx env n a m with
      | error e => simp only [ha] at hw; cases hw
      | ok r1 =>
        obtain ⟨v1, m1⟩ := r1
        obtain ⟨rfl, rfl⟩ := ih hx ha
        simp only [ha, act_lnotVal_int] at hw
        cases hw; exact ⟨rfl, rfl⟩
  | case17 op k a b x y hy hx hk iha ihb =>
    intro n env k1 z hc m m' w hw
    cases hc
    obtain ⟨kx, x⟩ := x
    obtain ⟨ky, y⟩ := y
    dsimp only at hk ⊢
    obtain ⟨rfl, rfl⟩ := hk
    cases n with
    | zero => rw [evalRv] at hw; cases hw
    | succ n =>
      rw [evalRv] at hw
      simp only [bind, StateT.bind, Except.bind] at hw
      cases ha : evalRv ctx env n a m with
      | error e => simp only [ha] at hw; cases hw
      | ok r1 =>
        obtain ⟨v1, m1⟩ := r1
        obtain ⟨rfl, rfl⟩ := iha hx ha
        have ho : act (asIntOf ky (.int ky x)) m1 = .ok (x, m1) := by
          simp [asIntOf, act, pure, StateT.pure, Except.pure]
        simp only [ha, ho] at hw
        cases hb : evalRv ctx env n b m1 with
        | error e => simp only [hb] at hw; cases hw
        | ok r2 =>
          obtain ⟨v2, m2⟩ := r2
          obtain ⟨rfl, rfl⟩ := ihb hy hb
          have hc : act (cmpVal op ky x (.int ky y)) m2 = .ok (.int .int (DataModel.cmp op x y), m2) := by
            simp [cmpVal, asIntOf, act, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
          simp only [hb, hc] at hw
          cases hw; exact ⟨rfl, rfl⟩
  | case20 a b x hx h0 iha =>
    intro n env k1 z hc m m' w hw
    cases hc
    obtain ⟨kx, x⟩ := x
    dsimp only at h0
    subst h0
    cases n with
    | zero => rw [evalRv] at hw; cases hw
    | succ n =>
      rw [evalRv] at hw
      simp only [bind, StateT.bind, Except.bind] at hw
      cases ha : evalRv ctx env n a m with
      | error e => simp only [ha] at hw; cases hw
      | ok r1 =>
        obtain ⟨v1, m1⟩ := r1
        obtain ⟨rfl, rfl⟩ := iha hx ha
        simp only [ha, act_truth_int] at hw
        cases hw; exact ⟨rfl, rfl⟩
  | case21 a b x hx h0 y hy iha ihb =>
    intro n env k1 z hc m m' w hw
    cases hc
    obtain ⟨kx, x⟩ := x
    obtain ⟨ky, y⟩ := y
    dsimp only at h0
    cases n with
    | zero => rw [evalRv] at hw; cases hw
    | succ n =>
      rw [evalRv] at hw
      simp only [bind, StateT.bind, Except.bind] at hw
      cases ha : evalRv ctx env n a m with
      | error e => simp only [ha] at hw; cases hw
      | ok r1 =>
        obtain ⟨v1, m1⟩ := r1
        obtain ⟨rfl, rfl⟩ := iha hx ha
        simp only [ha, act_truth_int, bne_iff_ne, ne_eq, h0, not_false_eq_true, ↓reduceIte] at hw
        simp only [bind, StateT.bind, Except.bind] at hw
        cases hb : evalRv ctx env n b m1 with
        | error e => simp only [hb] at hw; cases hw
        | ok r2 =>
          obtain ⟨v2, m2⟩ := r2
          obtain ⟨rfl, rfl⟩ := ihb hy hb
          simp only [hb, act_truthVal_int] at hw
          cases hw; exact ⟨rfl, rfl⟩
  | case24 a b x hx h0 y hy iha ihb =>
    intro n env k1 z hc m m' w hw
    cases hc
    obtain ⟨kx, x⟩ := x
    obtain ⟨ky, y⟩ := y
    dsimp only at h0
    subst h0
    cases n with
    | zero => rw [evalRv] at hw; cases hw
    | succ n =>
      rw [evalRv] at hw
      simp only [bind, StateT.bind, Except.bind] at hw
      cases ha : evalRv ctx env n a m with
      | error e => simp only [ha] at hw; cases hw
      | ok r1 =>
        obtain ⟨v1, m1⟩ := r1
        obtain ⟨rfl, rfl⟩ := iha hx ha
        simp only [ha, act_truth_int, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hw
        simp only [bind, StateT.bind, Except.bind] at hw
        cases hb : evalRv ctx env n b m1 with
        | error e => simp only [hb] at hw; cases hw
        | ok r2 =>
          obtain ⟨v2, m2⟩ := r2
          obtain ⟨rfl, rfl⟩ := ihb hy hb
          simp only [hb, act_truthVal_int] at hw
          cases hw; exact ⟨rfl, rfl⟩
  | case26 a b x hx h0 iha =>
    intro n env k1 z hc m m' w hw
    cases hc
    obtain ⟨kx, x⟩ := x
    dsimp only at h0
    cases n with
    | zero => rw [evalRv] at hw; cases hw
    | succ n =>
      rw [evalRv] at hw
      simp only [bind, StateT.bind, Except.bind] at hw
      cases ha : evalRv ctx env n a m with
      | error e => simp only [ha] at hw; cases hw
      | ok r1 =>
        obtain ⟨v1, m1⟩ := r1
        obtain ⟨rfl, rfl⟩ := iha hx ha
        simp only [ha, act_truth_int, bne_iff_ne, ne_eq, h0, not_false_eq_true, ↓reduceIte] at hw
        cases hw; exact ⟨rfl, rfl⟩
  | case28 c a b x hx h0 ihc ihb =>
    intro n env k1 z hc m m' w hw
    obtain ⟨kx, x⟩ := x
    dsimp only at h0
    subst h0
    cases n with
    | zero => rw [evalRv] at hw; cases hw
    | succ n =>
      rw [evalRv] at hw
      simp only [bind, StateT.bind, Except.bind] at hw
      cases ha : evalRv ctx env n c m with
      | error e => simp only [ha] at hw; cases hw
      | ok r1 =>
        obtain ⟨v1, m1⟩ := r1
        obtain ⟨rfl, rfl⟩ := ihc hx ha
        simp only [ha, act_truth_int, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hw
        exact ihb hc hw
  | case29 c a b x hx h0 ihc iha =>
    intro n env k1 z hc m m' w hw
    obtain ⟨kx, x⟩ := x
    dsimp only at h0
    cases n with
    | zero => rw [evalRv] at hw; cases hw
    | succ n =>
      rw [evalRv] at hw
      simp only [bind, StateT.bind, Except.bind] at hw
      cases ha : evalRv ctx env n c m with
      | error e => simp only [ha] at hw; cases hw
      | ok r1 =>
        obtain ⟨v1, m1⟩ := r1
        obtain ⟨rfl, rfl⟩ := ihc hx ha
        simp only [ha, act_truth_int, bne_iff_ne, ne_eq, h0, not_false_eq_true, ↓reduceIte] at hw
        exact iha hc hw
  | _ => intro n env k x hc; cases hc

end safecc.Front.Guard
