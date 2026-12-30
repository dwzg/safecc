-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabNest
import safecc.Front.Sem.ElabAlign
import safecc.Front.Sem.ElabDeclr
import safecc.Front.Sem.ElabEnum
import safecc.Front.Sem.Turns
import safecc.C.MachineLoop

/-!
# The elaborator on `switch`, labels, `goto` and `return`

The theorem (`elab_lstmt`): for a statement of the fragment of
`safecc.Front.Sem.LStmt`, the core statement the elaborator gives
refines the statement's execution (`LRun`) as `elab_pstmt` does: every
execution that ends without a failure from a small memory, the core
statement gives for some fuel, ending in the same way with the same
memory.

A `goto` runs again the smallest statement around it that contains its
label, in the semantics; the core interpreter runs again the smallest
`seq`, `ite` or labeled statement around it that contains the label
(`Stmt.catches`). They are the same statement: two statements of the
core that contain the `goto` and the label, the one inside the other,
are such a statement, or the label is the label of the statement
around the `goto`. A `goto` that ends the execution of a statement has
its label outside it (`LRun.esc`).

A block's declarations give core objects with names no object in scope
has (`localName`), so the core environment of the block, with its
objects, agrees with the identifiers in scope (`PAgrees.fresh`,
`PAgrees.bindObj`). The claim of the induction holds for all
identifiers and core environments, since the items after a declaration
run with its identifier bound and a block's items with its objects
allocated.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : PEnv} {ps : List Pointer} {ctx : Ctx Stmt} {env : C.Env}

/-! ## The core statements -/

/-- The core label of a label of the surface semantics. -/
def Tgt.core : Tgt → Label
  | .case _ v => .caseOf v
  | .dflt => .defaultCase
  | .named l => .named l

/-- The result of the core interpreter for a result of `LExec` other
than unsequenced accesses and an overwritten object of the implementation, for
which nothing is claimed. -/
def lcoreOut : LRes → Except Stop (Outcome × Mem)
  | .ok .normal m => .ok (.normal, m)
  | .ok .brk m => .ok (.brk, m)
  | .ok .cont m => .ok (.cont, m)
  | .jump (.ret none) m => .ok (.ret none, m)
  | .jump (.ret (some (t, v))) m => .ok (.ret (some (toVal t v)), m)
  | .jump (.goto l) m => .ok (.goto l, m)
  | .ub u => .error (.ub u)
  | .unseq | .clobbered => .error .outOfFuel
  | .oom => .error .outOfMemory

theorem lcoreOut_ne {r : LRes} (hr : r.bad = false) : lcoreOut r ≠ .error .outOfFuel := by
  rcases r with ⟨o, m⟩ | ⟨j, m⟩ | u | _ | _ | _
  · cases o <;> simp [lcoreOut]
  · rcases j with (_ | ⟨_, _⟩) | _ <;> simp [lcoreOut]
  · simp [lcoreOut]
  · cases hr
  · cases hr
  · cases hr

theorem lofErr_bad (x : Err) : (lofErr x).bad = true := by cases x <;> rfl

/-- What the core interpreter does after an execution of `s` ends with
`x`: a `goto` to a label that `s` catches (`Stmt.catches`) runs `s`
again from the label. -/
def postG (ctx : Ctx Stmt) (env : C.Env) (f : Nat) (s : Stmt) :
    Except Stop (Outcome × Mem) → Except Stop (Outcome × Mem)
  | .ok (.goto l, m) =>
    (if s.catches l then execStmt ctx env f s (some (.named l)) else pure (.goto l)) m
  | x => x

theorem bind_postG (f : Nat) (s : Stmt) (x : Except Stop (Outcome × Mem)) :
    (x.bind fun p => (match p.fst with
        | .goto l => (fun l o => if s.catches l then
            execStmt ctx env f s (some (.named l)) else pure o) l p.fst
        | o => pure o) p.snd) = postG ctx env f s x := by
  rcases x with e | ⟨o, m'⟩
  · rfl
  · cases o <;> rfl

theorem bind_nc (G : Ident → Outcome → M Outcome) (hG : ∀ l, G l (.goto l) = pure (.goto l))
    (x : Except Stop (Outcome × Mem)) :
    (x.bind fun p => (match p.fst with
        | .goto l => G l p.fst
        | o => pure o) p.snd) = x := by
  rcases x with e | ⟨o, m'⟩
  · rfl
  · cases o with
    | goto l => exact congrFun (hG l) m'
    | _ => rfl

theorem postG_nc {f : Nat} {s : Stmt} {x : Except Stop (Outcome × Mem)}
    (h : ∀ l m, x = .ok (.goto l, m) → s.catches l = false) : postG ctx env f s x = x := by
  rcases x with e | ⟨o, m'⟩
  · rfl
  · cases o with
    | goto l => simp only [postG, h l m' rfl, Bool.false_eq_true, ↓reduceIte]; rfl
    | _ => rfl

theorem exec_seqG (f : Nat) (s1 s2 : Stmt) (m : Mem) :
    execStmt ctx env (f + 1) (.seq s1 s2) none m = postG ctx env f (.seq s1 s2)
      (match execStmt ctx env f s1 none m with
       | .ok (.normal, m') => execStmt ctx env f s2 none m'
       | r => r) := by
  rw [execStmt]
  simp only [bind, StateT.bind]
  rcases execStmt ctx env f s1 none m with e | ⟨o, m1⟩
  · rfl
  · cases o with
    | normal => exact bind_postG f _ _
    | _ => rfl

theorem exec_seqLG (f : Nat) (s1 s2 : Stmt) (l : Label) (m : Mem) :
    execStmt ctx env (f + 1) (.seq s1 s2) (some l) m = postG ctx env f (.seq s1 s2)
      (if s1.hasLabel l then
        match execStmt ctx env f s1 (some l) m with
        | .ok (.normal, m') => execStmt ctx env f s2 none m'
        | r => r
      else execStmt ctx env f s2 (some l) m) := by
  rw [execStmt]
  simp only [bind, StateT.bind]
  cases s1.hasLabel l
  · exact bind_postG f _ _
  · simp only [↓reduceIte, StateT.bind]
    rcases execStmt ctx env f s1 (some l) m with e | ⟨o, m1⟩
    · rfl
    · cases o with
      | normal => exact bind_postG f _ _
      | _ => rfl

theorem exec_iteG (f : Nat) (c : Expr) (s1 s2 : Stmt) (m : Mem) :
    execStmt ctx env (f + 1) (.ite c s1 s2) none m = postG ctx env f (.ite c s1 s2)
      (match ccond ctx env f (some c) m with
       | .error e => .error e
       | .ok (b, m1) => execStmt ctx env f (if b then s1 else s2) none m1) := by
  rw [execStmt]
  simp only [ccond, bind, StateT.bind, act]
  rcases evalRv ctx env f c m with e | ⟨v, m1⟩
  · rfl
  · simp only [Except.bind]
    rcases Interp.truth v m1 with e | ⟨b, m2⟩
    · rfl
    · exact bind_postG f _ _

theorem exec_iteLG (f : Nat) (c : Expr) (s1 s2 : Stmt) (l : Label) (m : Mem) :
    execStmt ctx env (f + 1) (.ite c s1 s2) (some l) m = postG ctx env f (.ite c s1 s2)
      (execStmt ctx env f (if s1.hasLabel l then s1 else s2) (some l) m) := by
  rw [execStmt]
  exact bind_postG f _ _

theorem exec_labeledG (f : Nat) (l : Label) (s : Stmt) (t : Option Label) (m : Mem) :
    execStmt ctx env (f + 1) (.labeled l s) t m = postG ctx env f (.labeled l s)
      (execStmt ctx env f s (match t with
        | none => none
        | some l' => if l == l' then none else some l') m) := by
  cases t <;> (rw [execStmt]; exact bind_postG f _ _)

theorem exec_whileN (f : Nat) (c : Expr) (b : Stmt) (m : Mem) :
    execStmt ctx env (f + 1) (.while c b) none m =
      match ccond ctx env f (some c) m with
      | .error e => .error e
      | .ok (false, m1) => .ok (.normal, m1)
      | .ok (true, m1) =>
        match execStmt ctx env f b none m1 with
        | .ok (.brk, m2) => .ok (.normal, m2)
        | .ok (.normal, m2) => execStmt ctx env f (.while c b) none m2
        | .ok (.cont, m2) => execStmt ctx env f (.while c b) none m2
        | r => r := by
  rw [execStmt]
  simp only [ccond, bind, StateT.bind, act]
  rcases evalRv ctx env f c m with e | ⟨v, m1⟩
  · rfl
  · simp only [Except.bind]
    rcases Interp.truth v m1 with e | ⟨bb, m2⟩
    · rfl
    · cases bb
      · rfl
      · simp only [↓reduceIte, StateT.bind]
        rcases execStmt ctx env f b none m2 with e | ⟨o, m3⟩
        · rfl
        · cases o with
          | normal | cont => exact bind_nc _ (fun _ => rfl) _
          | _ => rfl


theorem exec_whileLG (f : Nat) (c : Expr) (b : Stmt) (l : Label) (m : Mem) :
    execStmt ctx env (f + 1) (.while c b) (some l) m =
      match execStmt ctx env f b (some l) m with
      | .ok (.brk, m2) => .ok (.normal, m2)
      | .ok (.normal, m2) => execStmt ctx env f (.while c b) none m2
      | .ok (.cont, m2) => execStmt ctx env f (.while c b) none m2
      | r => r := by
  rw [execStmt]
  simp only [bind, StateT.bind]
  rcases execStmt ctx env f b (some l) m with e | ⟨o, m2⟩
  · rfl
  · cases o with
    | normal | cont => exact bind_nc _ (fun _ => rfl) _
    | _ => rfl

theorem exec_doG (f : Nat) (b : Stmt) (c : Expr) (t : Option Label) (m : Mem) :
    execStmt ctx env (f + 1) (.doWhile b c) t m =
      match execStmt ctx env f b t m with
      | .ok (.brk, m2) => .ok (.normal, m2)
      | .ok (.normal, m2) => doNext ctx env f b c m2
      | .ok (.cont, m2) => doNext ctx env f b c m2
      | r => r := by
  rw [execStmt]
  simp only [bind, StateT.bind]
  rcases execStmt ctx env f b t m with e | ⟨o, m2⟩
  · rfl
  · cases o with
    | normal | cont =>
      simp only [Except.bind, doNext, ccond, act, StateT.bind]
      rcases evalRv ctx env f c m2 with e | ⟨v, m3⟩
      · rfl
      · simp only [bind, Except.bind]
        rcases Interp.truth v m3 with e | ⟨bb, m4⟩
        · rfl
        · cases bb
          · rfl
          · exact bind_nc _ (fun _ => rfl) _
    | _ => rfl

theorem exec_forG (f : Nat) (oc st : Option Expr) (b : Stmt) (m : Mem) :
    execStmt ctx env (f + 1) (.for oc st b) none m =
      match ccond ctx env f oc m with
      | .error e => .error e
      | .ok (false, m1) => .ok (.normal, m1)
      | .ok (true, m1) =>
        match execStmt ctx env f b none m1 with
        | .ok (.brk, m2) => .ok (.normal, m2)
        | .ok (.normal, m2) => forNext ctx env f oc st b m2
        | .ok (.cont, m2) => forNext ctx env f oc st b m2
        | r => r := by
  cases oc with
  | none =>
    rw [execStmt.eq_def]
    dsimp only
    simp only [ccond, bind, StateT.bind]
    rcases execStmt ctx env f b none m with e | ⟨o, m2⟩
    · rfl
    · cases o with
      | normal | cont =>
        simp only [Except.bind, forNext, cstep]
        cases st with
        | none => exact bind_nc _ (fun _ => rfl) _
        | some e =>
          simp only [StateT.bind, effOf]
          rcases evalRv ctx env f e m2 with e' | ⟨v, m3⟩
          · rfl
          · simp only [bind, Except.bind]
            exact bind_nc _ (fun _ => rfl) _
      | _ => rfl
  | some c =>
    rw [execStmt.eq_def]
    dsimp only
    simp only [ccond, bind, StateT.bind, act]
    rcases evalRv ctx env f c m with e | ⟨v, m1⟩
    · rfl
    · simp only [Except.bind]
      rcases Interp.truth v m1 with e | ⟨bb, m1'⟩
      · rfl
      · cases bb
        · rfl
        · simp only [↓reduceIte, StateT.bind]
          rcases execStmt ctx env f b none m1' with e | ⟨o, m2⟩
          · rfl
          · cases o with
            | normal | cont =>
              simp only [bind, Except.bind, forNext, cstep]
              cases st with
              | none => exact bind_nc _ (fun _ => rfl) _
              | some e =>
                simp only [StateT.bind, effOf]
                rcases evalRv ctx env f e m2 with e' | ⟨v, m3⟩
                · rfl
                · simp only [bind, Except.bind]
                  exact bind_nc _ (fun _ => rfl) _
            | _ => rfl

theorem exec_forLG (f : Nat) (oc st : Option Expr) (b : Stmt) (l : Label) (m : Mem) :
    execStmt ctx env (f + 1) (.for oc st b) (some l) m =
      match execStmt ctx env f b (some l) m with
      | .ok (.brk, m2) => .ok (.normal, m2)
      | .ok (.normal, m2) => forNext ctx env f oc st b m2
      | .ok (.cont, m2) => forNext ctx env f oc st b m2
      | r => r := by
  rw [execStmt.eq_def]
  cases oc with
  | none =>
    dsimp only
    simp only [bind, StateT.bind]
    rcases execStmt ctx env f b (some l) m with e | ⟨o, m2⟩
    · rfl
    · cases o with
      | normal | cont =>
        simp only [Except.bind, forNext, cstep]
        cases st with
        | none => exact bind_nc _ (fun _ => rfl) _
        | some e =>
          simp only [StateT.bind, effOf]
          rcases evalRv ctx env f e m2 with e' | ⟨v, m3⟩
          · rfl
          · simp only [bind, Except.bind]
            exact bind_nc _ (fun _ => rfl) _
      | _ => rfl
  | some c =>
    dsimp only
    simp only [bind, StateT.bind]
    rcases execStmt ctx env f b (some l) m with e | ⟨o, m2⟩
    · rfl
    · cases o with
      | normal | cont =>
        simp only [Except.bind, forNext, cstep]
        cases st with
        | none => exact bind_nc _ (fun _ => rfl) _
        | some e =>
          simp only [StateT.bind, effOf]
          rcases evalRv ctx env f e m2 with e' | ⟨v, m3⟩
          · rfl
          · simp only [bind, Except.bind]
            exact bind_nc _ (fun _ => rfl) _
      | _ => rfl

theorem exec_switchG (f : Nat) (k : IntKind) (e : Expr) (b : Stmt) (m : Mem) :
    execStmt ctx env (f + 1) (.switch k e b) none m =
      match evalRv ctx env f e m with
      | .error x => .error x
      | .ok (v, m1) =>
        match switchTarget ctx.dm b v m1 with
        | .error x => .error x.toStop
        | .ok (none, m2) => .ok (.normal, m2)
        | .ok (some l, m2) =>
          match execStmt ctx env f b (some l) m2 with
          | .ok (.brk, m3) => .ok (.normal, m3)
          | r => r := by
  rw [execStmt]
  simp only [bind, StateT.bind]
  rcases evalRv ctx env f e m with x | ⟨v, m1⟩
  · rfl
  · simp only [Except.bind, act]
    rcases switchTarget ctx.dm b v m1 with x | ⟨tl, m2⟩
    · rfl
    · cases tl with
      | none => rfl
      | some l =>
        simp only [StateT.bind]
        rcases execStmt ctx env f b (some l) m2 with x | ⟨o, m3⟩
        · rfl
        · cases o <;> rfl

theorem exec_switchLG (f : Nat) (k : IntKind) (e : Expr) (b : Stmt) (l : Label) (m : Mem) :
    execStmt ctx env (f + 1) (.switch k e b) (some l) m =
      match execStmt ctx env f b (some l) m with
      | .ok (.brk, m3) => .ok (.normal, m3)
      | r => r := by
  rw [execStmt]
  simp only [bind, StateT.bind]
  rcases execStmt ctx env f b (some l) m with x | ⟨o, m3⟩
  · rfl
  · cases o <;> rfl

theorem exec_goto (f : Nat) (l : Ident) (m : Mem) :
    execStmt ctx env (f + 1) (.goto l) none m = .ok (.goto l, m) := by
  rw [execStmt]; rfl

theorem exec_ret (f : Nat) (m : Mem) :
    execStmt ctx env (f + 1) (.return none) none m = .ok (.ret none, m) := by
  rw [execStmt]; rfl

theorem exec_retv (f : Nat) (e : Expr) (m : Mem) :
    execStmt ctx env (f + 1) (.return (some e)) none m =
      match evalRv ctx env f e m with
      | .error x => .error x
      | .ok (v, m') => .ok (.ret (some v), m') := by
  rw [execStmt]
  simp only [bind, StateT.bind]
  rcases evalRv ctx env f e m with x | ⟨v, m'⟩ <;> rfl

theorem exec_upL {cs : Stmt} {f g : Nat} {t : Option Label} {m : Mem} {r : LRes}
    (h : execStmt ctx env f cs t m = lcoreOut r) (hr : r.bad = false) (hfg : f ≤ g) :
    execStmt ctx env g cs t m = lcoreOut r := by
  rw [execStmt_mono env cs t hfg m (by rw [h]; exact lcoreOut_ne hr), h]

/-! ## A `goto` out of a statement -/

/-- A `goto` that ends an execution of `st` with `r` has its label
outside `st`. -/
def Esc (dm : DataModel) (st : Ast.Stmt) (r : LRes) : Prop :=
  ∀ l m, r = .jump (.goto l) m → ∀ ec, hasL dm ec (.named l) st = false

/-- `Esc` for block items. -/
def EscI (dm : DataModel) (items : List Ast.BlockItem) (r : LRes) : Prop :=
  ∀ l m, r = .jump (.goto l) m → ∀ ec, hasLI dm ec (.named l) items = false

mutual
theorem LRun.esc : ∀ {m st t r}, LRun dm σ m st t r → Esc dm st r
  | _, _, _, _, .run _ hc => LCatch.esc hc

theorem LCatch.esc : ∀ {st r0 r}, LCatch dm σ st r0 r → Esc dm st r
  | _, _, _, .pass h => fun l m e ec => (hasL_named dm ec _ l _).trans (h l m e)
  | _, _, _, .again _ hr => LRun.esc hr
end

mutual
theorem LItemsRun.esc : ∀ {m items t r}, LItemsRun dm σ ps m items t r → EscI dm items r
  | _, _, _, _, .run _ hc => LCatchI.esc hc

theorem LCatchI.esc : ∀ {items r0 r}, LCatchI dm σ ps items r0 r → EscI dm items r
  | _, _, _, .pass h => fun l m e ec => (hasLI_named dm ec _ l _).trans (h l m e)
  | _, _, _, .again _ hr => LItemsRun.esc hr
end

theorem esc_ret {st : Ast.Stmt} {v : Option (CType × SV)} {m : Mem} :
    Esc dm st (.jump (.ret v) m) := by
  intro _ _ h; cases h

theorem esc_ok {st : Ast.Stmt} {o : Out} {m : Mem} : Esc dm st (.ok o m) := by
  intro _ _ h; cases h

theorem escI_ok {items : List Ast.BlockItem} {o : Out} {m : Mem} : EscI dm items (.ok o m) := by
  intro _ _ h; cases h

/-! ## Agreement -/

/-- A target of the `switch` whose promoted type is `k`, or an ordinary
label. -/
def TgtOk (k : IntKind) : Option Tgt → Prop
  | some (.case k' _) => k' = k
  | _ => True

/-- The memory an execution ends with is small. -/
def SmallL (dm : DataModel) (ctx : Ctx Stmt) : LRes → Prop
  | .ok _ m | .jump _ m => Small dm ctx m
  | _ => True

theorem brkN_bad {r : LRes} (h : (brkN r).bad = false) : r.bad = false := by
  rcases r with ⟨o, m⟩ | ⟨j, m⟩ | u | _ | _ | _ <;> first | rfl | (cases o <;> rfl) | cases h

theorem brkN_small {r : LRes} (h : SmallL dm ctx r) : SmallL dm ctx (brkN r) := by
  rcases r with ⟨o, m⟩ | ⟨j, m⟩ | u | _ | _ | _
  · cases o <;> exact h
  · exact h
  · trivial
  · trivial
  · trivial
  · trivial

theorem lcoreOut_brkN (r : LRes) :
    (match lcoreOut r with
      | .ok (.brk, m3) => .ok (.normal, m3)
      | r => r) = lcoreOut (brkN r) := by
  rcases r with ⟨o, m⟩ | ⟨j, m⟩ | u | _ | _ | _
  · cases o <;> rfl
  · rcases j with (_ | ⟨_, _⟩) | _ <;> rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem esc_brkN {st : Ast.Stmt} {r : LRes} (h : ∀ l m, brkN r = .jump (.goto l) m → r = brkN r)
    (he : Esc dm st r) : Esc dm st (brkN r) := by
  intro l m hr; exact he l m ((h l m hr).trans hr)

theorem brkN_goto {r : LRes} {l : String} {m : Mem} (h : brkN r = .jump (.goto l) m) :
    r = .jump (.goto l) m := by
  rcases r with ⟨o, m'⟩ | ⟨j, m'⟩ | u | _ | _ | _
  · cases o <;> cases h
  · exact h
  · cases h
  · cases h
  · cases h
  · cases h

theorem lcoreOut_goto {r : LRes} {l : String} {m : Mem} (h : lcoreOut r = .ok (.goto l, m)) :
    r = .jump (.goto l) m := by
  rcases r with ⟨o, m'⟩ | ⟨j, m'⟩ | u | _ | _ | _
  · cases o <;> cases h
  · cases j with
    | ret v => cases v <;> cases h
    | goto l' => simp only [lcoreOut, Except.ok.injEq, Prod.mk.injEq, Outcome.goto.injEq] at h
                 obtain ⟨rfl, rfl⟩ := h; rfl
  · cases h
  · cases h
  · cases h
  · cases h

/-- A failed execution that is not a failure is a jump. -/
theorem failed_jump {r : LRes} (h1 : r.failed = true) (h2 : r.bad = false) :
    ∃ j m, r = .jump j m := by
  rcases r with ⟨o, m⟩ | ⟨j, m⟩ | u | _ | _ | _
  · cases h1
  · exact ⟨j, m, rfl⟩
  · cases h2
  · cases h2
  · cases h2
  · cases h2

/-- A loop passes a jump out of its body on. -/
theorem loop_jump {r : LRes} (h1 : r.failed = true) (h2 : r.bad = false)
    (A B C : Mem → Except Stop (Outcome × Mem)) :
    (match lcoreOut r with
      | .ok (.brk, m2) => A m2
      | .ok (.normal, m2) => B m2
      | .ok (.cont, m2) => C m2
      | x => x) = lcoreOut r := by
  obtain ⟨j, m, rfl⟩ := failed_jump h1 h2
  rcases j with (_ | ⟨_, _⟩) | _ <;> rfl

/-- Where a call comes to a loop, as `K` says, the core function of that name does: it is entered with the values of the arguments
(§6.9.1p10), and its body makes as many turns of the loop, to the same memory. -/
def KOk (dm : DataModel) (ctx : Ctx Stmt) (K : CallLoops) : Prop :=
  ∀ g r ps vs m n m', Small dm ctx m → FitsAll dm ps vs → K g r ps vs m n m' → ∀ p, ctx.funPtrs.lookup g = some p →
    ∃ fd env ids m1, act (enterFun ctx (Elab.coreFunType r ps false) (.ptr p) (List.zipWith toVal ps vs)) m = .ok ((fd, env, ids), m1) ∧
      Machine.LoopAt ctx env fd.body m1 n m'

/-- The core statement `cs` and the statement `st`, in the body of a
`switch` of promoted type `k`: the core gives each result of `st` that
is not a failure, from a small memory, from its beginning or from a label
of the `switch` or an ordinary label; it has the labels `st` has; its
`case` labels are values of type `k`; and if `st` comes to a loop and makes some turns
of it, the core does. -/
structure AgreeL (dm : DataModel) (σ : PEnv) (k : IntKind) (ctx : Ctx Stmt) (env : C.Env)
    (cs : Stmt) (st : Ast.Stmt) : Prop where
  fwd : ∀ m t r, Small dm ctx m → LRun dm σ m st t r → TgtOk k t → r.bad = false →
    SmallL dm ctx r ∧ ∃ f, execStmt ctx env f cs (t.map Tgt.core) m = lcoreOut r
  lab : ∀ t, TgtOk k (some t) → cs.hasLabel t.core = hasL dm σ t st
  caseIn : ∀ v, cs.hasLabel (.caseOf v) = true → dm.inRange k v
  loop : ∀ {K}, KOk dm ctx K → ∀ m n m', Small dm ctx m → StmtTurns dm K σ m st n m' → Machine.LoopAt ctx env cs m n m'

/-- `AgreeL` for block items. -/
structure AgreeLI (dm : DataModel) (σ : PEnv) (ps : List Pointer) (k : IntKind) (ctx : Ctx Stmt) (env : C.Env)
    (cs : Stmt) (items : List Ast.BlockItem) : Prop where
  fwd : ∀ m t r, Small dm ctx m → LItemsRun dm σ ps m items t r → TgtOk k t → r.bad = false →
    SmallL dm ctx r ∧ ∃ f, execStmt ctx env f cs (t.map Tgt.core) m = lcoreOut r
  lab : ∀ t, TgtOk k (some t) → cs.hasLabel t.core = hasLI dm σ t items
  caseIn : ∀ v, cs.hasLabel (.caseOf v) = true → dm.inRange k v
  loop : ∀ {K}, KOk dm ctx K → ∀ m n m', Small dm ctx m → LoopTurns dm K σ ps m items n m' → Machine.LoopAt ctx env cs m n m'

theorem AgreeL.fwdN {k : IntKind} {cs : Stmt} {st : Ast.Stmt} (h : AgreeL dm σ k ctx env cs st)
    {m : Mem} {r : LRes} (hm : Small dm ctx m) (hr : LRun dm σ m st none r) (hf : r.bad = false) :
    SmallL dm ctx r ∧ ∃ f, execStmt ctx env f cs none m = lcoreOut r :=
  h.fwd m none r hm hr trivial hf

theorem AgreeL.fwdS {k : IntKind} {cs : Stmt} {st : Ast.Stmt} (h : AgreeL dm σ k ctx env cs st)
    {m : Mem} {g : Tgt} {r : LRes} (hm : Small dm ctx m) (hr : LRun dm σ m st (some g) r)
    (hk : TgtOk k (some g)) (hf : r.bad = false) :
    SmallL dm ctx r ∧ ∃ f, execStmt ctx env f cs (some g.core) m = lcoreOut r :=
  h.fwd m (some g) r hm hr hk hf

/-- What a statement whose core statement catches no `goto` its
execution passes on needs: the core gives each result of an execution
(`LExec`), and a `goto` that ends it has its label outside the
statement. -/
def RawN (dm : DataModel) (σ : PEnv) (k : IntKind) (ctx : Ctx Stmt) (env : C.Env)
    (cs : Stmt) (st : Ast.Stmt) : Prop :=
  ∀ m t r, Small dm ctx m → LExec dm σ m st t r → TgtOk k t → r.bad = false →
    SmallL dm ctx r ∧ Esc dm st r ∧ ∃ f, execStmt ctx env f cs (t.map Tgt.core) m = lcoreOut r

/-- `RawN` for block items. -/
def RawNI (dm : DataModel) (σ : PEnv) (ps : List Pointer) (k : IntKind) (ctx : Ctx Stmt) (env : C.Env)
    (cs : Stmt) (items : List Ast.BlockItem) : Prop :=
  ∀ m t r, Small dm ctx m → LItems dm σ ps m items t r → TgtOk k t → r.bad = false →
    SmallL dm ctx r ∧ EscI dm items r ∧ ∃ f, execStmt ctx env f cs (t.map Tgt.core) m = lcoreOut r

theorem AgreeL.ofN {k : IntKind} {cs : Stmt} {st : Ast.Stmt} (h : RawN dm σ k ctx env cs st)
    (hl : ∀ t, TgtOk k (some t) → cs.hasLabel t.core = hasL dm σ t st)
    (hc : ∀ v, cs.hasLabel (.caseOf v) = true → dm.inRange k v)
    (hlp : ∀ {K}, KOk dm ctx K → ∀ m n m', Small dm ctx m → StmtTurns dm K σ m st n m' → Machine.LoopAt ctx env cs m n m' := by
      intro _ _ _ _ _ _ h; cases h) : AgreeL dm σ k ctx env cs st where
  fwd m t r hm hr hk hf := by
    cases hr with
    | run h0 hcat =>
      cases hcat with
      | pass _ => obtain ⟨a, -, b⟩ := h m t r hm h0 hk hf; exact ⟨a, b⟩
      | again hl' _ =>
        obtain ⟨-, he, -⟩ := h m t _ hm h0 hk rfl
        rw [he _ _ rfl] at hl'; cases hl'
  lab := hl
  caseIn := hc
  loop := hlp

theorem AgreeLI.ofN {k : IntKind} {cs : Stmt} {items : List Ast.BlockItem}
    (h : RawNI dm σ ps k ctx env cs items)
    (hl : ∀ t, TgtOk k (some t) → cs.hasLabel t.core = hasLI dm σ t items)
    (hc : ∀ v, cs.hasLabel (.caseOf v) = true → dm.inRange k v)
    (hlp : ∀ {K}, KOk dm ctx K → ∀ m n m', Small dm ctx m → LoopTurns dm K σ ps m items n m' → Machine.LoopAt ctx env cs m n m' := by
      intro _ _ _ _ _ _ h; cases h) :
    AgreeLI dm σ ps k ctx env cs items where
  fwd m t r hm hr hk hf := by
    cases hr with
    | run h0 hcat =>
      cases hcat with
      | pass _ => obtain ⟨a, -, b⟩ := h m t r hm h0 hk hf; exact ⟨a, b⟩
      | again hl' _ =>
        obtain ⟨-, he, -⟩ := h m t _ hm h0 hk rfl
        rw [he _ _ rfl] at hl'; cases hl'
  lab := hl
  caseIn := hc
  loop := hlp

/-- What a statement whose core statement catches a `goto` to a label
in it needs: the core runs the statement and then catches a `goto` to
a label in it (`postG`). -/
def RawC (dm : DataModel) (σ : PEnv) (k : IntKind) (ctx : Ctx Stmt) (env : C.Env)
    (cs : Stmt) (st : Ast.Stmt) : Prop :=
  ∀ m t r, Small dm ctx m → LExec dm σ m st t r → TgtOk k t → r.bad = false →
    SmallL dm ctx r ∧
    (∀ l m1, r = .jump (.goto l) m1 → hasL dm σ (.named l) st = true → cs.catches l = true) ∧
    ∃ g, ∀ f, g ≤ f → execStmt ctx env (f + 1) cs (t.map Tgt.core) m =
      postG ctx env f cs (lcoreOut r)

/-- `RawC` for block items. -/
def RawCI (dm : DataModel) (σ : PEnv) (ps : List Pointer) (k : IntKind) (ctx : Ctx Stmt) (env : C.Env)
    (cs : Stmt) (items : List Ast.BlockItem) : Prop :=
  ∀ m t r, Small dm ctx m → LItems dm σ ps m items t r → TgtOk k t → r.bad = false →
    SmallL dm ctx r ∧
    (∀ l m1, r = .jump (.goto l) m1 → hasLI dm σ (.named l) items = true → cs.catches l = true) ∧
    ∃ g, ∀ f, g ≤ f → execStmt ctx env (f + 1) cs (t.map Tgt.core) m =
      postG ctx env f cs (lcoreOut r)

theorem postG_pass {f : Nat} {cs : Stmt} {r : LRes} {P : String → Bool}
    (hp : ∀ l, cs.catches l = true → P l = true)
    (hpass : ∀ l m, r = .jump (.goto l) m → P l = false) :
    postG ctx env f cs (lcoreOut r) = lcoreOut r := by
  refine postG_nc fun l m he => ?_
  cases hcs : cs.catches l
  · rfl
  · have := hp l hcs
    rw [hpass l m (lcoreOut_goto he)] at this
    cases this

mutual
theorem runC_fwd {k : IntKind} {cs : Stmt} {st : Ast.Stmt} (hraw : RawC dm σ k ctx env cs st)
    (hp : ∀ l, cs.catches l = true → hasL dm σ (.named l) st = true) :
    ∀ {m s t r}, LRun dm σ m s t r → s = st → Small dm ctx m → TgtOk k t → r.bad = false →
      SmallL dm ctx r ∧ ∃ f, execStmt ctx env f cs (t.map Tgt.core) m = lcoreOut r
  | _, _, _, _, .run h0 hc, rfl => fun hm hk hf => catchC_fwd hraw hp hc rfl hm hk h0 hf

theorem catchC_fwd {k : IntKind} {cs : Stmt} {st : Ast.Stmt} (hraw : RawC dm σ k ctx env cs st)
    (hp : ∀ l, cs.catches l = true → hasL dm σ (.named l) st = true) :
    ∀ {s r0 r}, LCatch dm σ s r0 r → s = st → ∀ {m t}, Small dm ctx m → TgtOk k t →
      LExec dm σ m st t r0 → r.bad = false →
      SmallL dm ctx r ∧ ∃ f, execStmt ctx env f cs (t.map Tgt.core) m = lcoreOut r
  | _, _, _, .pass hpass, rfl => fun hm hk h0 hf => by
    obtain ⟨hs, -, g, hg⟩ := hraw _ _ _ hm h0 hk hf
    refine ⟨hs, g + 1, ?_⟩
    rw [hg g (Nat.le_refl _)]
    exact postG_pass hp hpass
  | _, _, _, .again (l := l) (m := m1) hl hrun, rfl => fun hm hk h0 hf => by
    obtain ⟨hs, hcat, g, hg⟩ := hraw _ _ _ hm h0 hk rfl
    obtain ⟨hr, g2, hg2⟩ := runC_fwd hraw hp hrun rfl hs trivial hf
    refine ⟨hr, max g g2 + 1, ?_⟩
    rw [hg _ (Nat.le_max_left _ _)]
    simp only [lcoreOut, postG, hcat l m1 rfl hl, ↓reduceIte]
    exact exec_upL hg2 hf (Nat.le_max_right _ _)
end

mutual
theorem runCI_fwd {k : IntKind} {cs : Stmt} {items : List Ast.BlockItem}
    (hraw : RawCI dm σ ps k ctx env cs items)
    (hp : ∀ l, cs.catches l = true → hasLI dm σ (.named l) items = true) :
    ∀ {m s t r}, LItemsRun dm σ ps m s t r → s = items → Small dm ctx m → TgtOk k t → r.bad = false →
      SmallL dm ctx r ∧ ∃ f, execStmt ctx env f cs (t.map Tgt.core) m = lcoreOut r
  | _, _, _, _, .run h0 hc, rfl => fun hm hk hf => catchCI_fwd hraw hp hc rfl hm hk h0 hf

theorem catchCI_fwd {k : IntKind} {cs : Stmt} {items : List Ast.BlockItem}
    (hraw : RawCI dm σ ps k ctx env cs items)
    (hp : ∀ l, cs.catches l = true → hasLI dm σ (.named l) items = true) :
    ∀ {s r0 r}, LCatchI dm σ ps s r0 r → s = items → ∀ {m t}, Small dm ctx m → TgtOk k t →
      LItems dm σ ps m items t r0 → r.bad = false →
      SmallL dm ctx r ∧ ∃ f, execStmt ctx env f cs (t.map Tgt.core) m = lcoreOut r
  | _, _, _, .pass hpass, rfl => fun hm hk h0 hf => by
    obtain ⟨hs, -, g, hg⟩ := hraw _ _ _ hm h0 hk hf
    refine ⟨hs, g + 1, ?_⟩
    rw [hg g (Nat.le_refl _)]
    exact postG_pass hp hpass
  | _, _, _, .again (l := l) (m := m1) hl hrun, rfl => fun hm hk h0 hf => by
    obtain ⟨hs, hcat, g, hg⟩ := hraw _ _ _ hm h0 hk rfl
    obtain ⟨hr, g2, hg2⟩ := runCI_fwd hraw hp hrun rfl hs trivial hf
    refine ⟨hr, max g g2 + 1, ?_⟩
    rw [hg _ (Nat.le_max_left _ _)]
    simp only [lcoreOut, postG, hcat l m1 rfl hl, ↓reduceIte]
    exact exec_upL hg2 hf (Nat.le_max_right _ _)
end

theorem AgreeL.ofC {k : IntKind} {cs : Stmt} {st : Ast.Stmt} (h : RawC dm σ k ctx env cs st)
    (hp : ∀ l, cs.catches l = true → hasL dm σ (.named l) st = true)
    (hl : ∀ t, TgtOk k (some t) → cs.hasLabel t.core = hasL dm σ t st)
    (hc : ∀ v, cs.hasLabel (.caseOf v) = true → dm.inRange k v)
    (hlp : ∀ {K}, KOk dm ctx K → ∀ m n m', Small dm ctx m → StmtTurns dm K σ m st n m' → Machine.LoopAt ctx env cs m n m' := by
      intro _ _ _ _ _ _ h; cases h) : AgreeL dm σ k ctx env cs st where
  fwd _ _ _ hm hr hk hf := runC_fwd h hp hr rfl hm hk hf
  lab := hl
  caseIn := hc
  loop := hlp

theorem AgreeLI.ofC {k : IntKind} {cs : Stmt} {items : List Ast.BlockItem}
    (h : RawCI dm σ ps k ctx env cs items)
    (hp : ∀ l, cs.catches l = true → hasLI dm σ (.named l) items = true)
    (hl : ∀ t, TgtOk k (some t) → cs.hasLabel t.core = hasLI dm σ t items)
    (hc : ∀ v, cs.hasLabel (.caseOf v) = true → dm.inRange k v)
    (hlp : ∀ {K}, KOk dm ctx K → ∀ m n m', Small dm ctx m → LoopTurns dm K σ ps m items n m' → Machine.LoopAt ctx env cs m n m' := by
      intro _ _ _ _ _ _ h; cases h) :
    AgreeLI dm σ ps k ctx env cs items where
  fwd _ _ _ hm hr hk hf := runCI_fwd h hp hr rfl hm hk hf
  lab := hl
  caseIn := hc
  loop := hlp

/-! ## Turns of a loop -/

theorem goes_of {oc : Option Expr} {f : Nat} {x : Int} {m m1 : Mem} (h : ccond ctx env f oc m = .ok (x != 0, m1)) (hx : x ≠ 0) :
    Machine.Goes ctx env oc m m1 := by
  rw [show (x != 0) = true by simpa using hx] at h
  cases oc with
  | none => simp only [ccond, Except.ok.injEq, Prod.mk.injEq, true_and] at h; exact h.symm
  | some e =>
    simp only [ccond] at h
    cases hv : evalRv ctx env f e m with
    | error _ => simp only [hv] at h; cases h
    | ok p =>
      obtain ⟨v, m0⟩ := p
      simp only [hv] at h
      cases ht : Interp.truth v m0 with
      | error _ => simp only [ht] at h; cases h
      | ok q => simp only [ht] at h; cases h; exact ⟨f, v, m0, hv, by unfold act; rw [ht]⟩

theorem steps_of {os : Option Expr} {f : Nat} {m m1 : Mem} (h : cstep ctx env f os m = .ok m1) :
    Machine.Steps ctx env os m m1 := by
  cases os with
  | none => simp only [cstep, Except.ok.injEq] at h; exact h.symm
  | some e =>
    simp only [cstep] at h
    cases hv : evalRv ctx env f e m with
    | error _ => simp only [hv, effOf] at h; cases h
    | ok p => simp only [hv, effOf] at h; cases h; exact ⟨f, p.1, hv⟩

/-- The turns of a loop of the source are turns of the loop of its core. -/
theorem Turns.core {k : IntKind} {oc cs : Option Expr} {c st : Option Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondP dm σ ctx env oc c) (hs : StepP dm σ ctx env cs st) (hb : AgreeL dm σ k ctx env cb b) {n : Nat} {m m' : Mem}
    (h : Turns dm σ c st b n m m') : Small dm ctx m → Machine.Turns ctx env oc cs cb n m m' := by
  induction h with
  | zero => exact fun _ => .zero
  | @next n m x m1 o m2 m3 m' h1 hx h2 ho h3 _ ih =>
    intro hm
    obtain ⟨hs1, N, hN⟩ := hc m hm x m1 h1
    obtain ⟨hs2, f, hf⟩ := hb.fwdN hs1 h2 rfl
    obtain ⟨hs3, N3, hN3⟩ := hs m2 hs2 m3 h3
    refine .next (o := (match o with | .cont => .cont | _ => .normal)) (goes_of (hN N (Nat.le_refl _)) hx) (hf.trans ?_) ?_
      (steps_of (hN3 N3 (Nat.le_refl _))) (ih hs3)
    · cases o <;> first | rfl | exact absurd rfl ho
    · cases o <;> simp

/-! ## Statements -/

theorem agreeL_null {k : IntKind} : AgreeL dm σ k ctx env .skip (.expr none) :=
  AgreeL.ofN (fun m t r hm hr _ _ => by cases hr; exact ⟨hm, esc_ok, 1, exec_skip 0 m⟩)
    (fun _ _ => rfl) (fun _ h => by cases h)

theorem agreeL_break {k : IntKind} : AgreeL dm σ k ctx env .break .break :=
  AgreeL.ofN (fun m t r hm hr _ _ => by cases hr; exact ⟨hm, esc_ok, 1, exec_break 0 m⟩)
    (fun _ _ => rfl) (fun _ h => by cases h)

theorem agreeL_continue {k : IntKind} : AgreeL dm σ k ctx env .continue .continue :=
  AgreeL.ofN (fun m t r hm hr _ _ => by cases hr; exact ⟨hm, esc_ok, 1, exec_continue 0 m⟩)
    (fun _ _ => rfl) (fun _ h => by cases h)

theorem agreeL_goto {k : IntKind} {l : Ident} : AgreeL dm σ k ctx env (.goto l) (.goto l) :=
  AgreeL.ofN (fun m t r hm hr _ _ => by
      cases hr; exact ⟨hm, fun _ _ _ _ => rfl, 1, exec_goto 0 l m⟩)
    (fun _ _ => rfl) (fun _ h => by cases h)

theorem agreeL_ret {k : IntKind} : AgreeL dm σ k ctx env (.return none) (.return none) :=
  AgreeL.ofN (fun m t r hm hr _ _ => by cases hr; exact ⟨hm, esc_ret, 1, exec_ret 0 m⟩)
    (fun _ _ => rfl) (fun _ h => by cases h)

/-- The core expression of a `return` statement and its expression `e`:
the core gives the value of `e`, converted to the return type, with
enough fuel for the run. -/
def RetE (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (ce : Expr)
    (e : Ast.Expr) : Prop :=
  ∀ m, Small dm ctx m → ∀ v m' fp,
    ptrConvRun dm (σ.fpAt dm e) σ.ret (qty dm σ e) (fun m => qval dm σ m e) m = .ok (v, m', fp) →
    Small dm ctx m' ∧ ∃ N, ∀ f, N ≤ f →
      evalRv ctx env f ce m = .ok (toVal σ.ret (retConv dm σ.ret v), m')

theorem agreeL_retv {k : IntKind} {ce : Expr} {e : Ast.Expr} (h : RetE dm σ ctx env ce e) :
    AgreeL dm σ k ctx env (.return (some ce)) (.return (some e)) :=
  AgreeL.ofN (fun m t r hm hr _ hf => by
      cases hr with
      | retv hv =>
        obtain ⟨hsm, N, hN⟩ := h m hm _ _ _ hv
        exact ⟨hsm, esc_ret, N + 1, by rw [Option.map_none, exec_retv, hN N (Nat.le_refl _)]; rfl⟩
      | retvErr he => rw [lofErr_bad] at hf; cases hf)
    (fun _ _ => rfl) (fun _ h => by cases h)

theorem agreeL_expr {k : IntKind} {ce : Expr} {e : Ast.Expr}
    (hs : StepP dm σ ctx env (some ce) (some e))
    (hlp : ∀ {K}, KOk dm ctx K → ∀ m n m', Small dm ctx m → StmtTurns dm K σ m (.expr (some e)) n m' →
      Machine.LoopAt ctx env (.expr ce) m n m') :
    AgreeL dm σ k ctx env (.expr ce) (.expr (some e)) :=
  AgreeL.ofN (fun m t r hm hr _ hf => by
      cases hr with
      | expr he =>
        obtain ⟨hsm, N, hN⟩ := hs m hm _ he
        exact ⟨hsm, esc_ok, N + 1, by rw [Option.map_none, exec_expr', hN N (Nat.le_refl _)]; rfl⟩
      | exprErr he => rw [lofErr_bad] at hf; cases hf)
    (fun _ _ => rfl) (fun _ h => by cases h) hlp

/-- The controlling expression of an `if` statement, as the machine evaluates it. -/
theorem tests_of {e : Expr} {f : Nat} {t : Bool} {m m1 : Mem} (h : ccond ctx env f (some e) m = .ok (t, m1)) :
    Machine.Tests ctx env e t m m1 := by
  simp only [ccond] at h
  cases hv : evalRv ctx env f e m with
  | error _ => simp only [hv] at h; cases h
  | ok p =>
    obtain ⟨v, m0⟩ := p
    simp only [hv] at h
    cases ht : Interp.truth v m0 with
    | error _ => simp only [ht] at h; cases h
    | ok q => simp only [ht] at h; cases h; exact ⟨f, v, m0, hv, by unfold act; rw [ht]⟩

theorem agreeL_ifElse {k : IntKind} {ce : Expr} {c : Ast.Expr} {ct cf : Stmt} {t e : Ast.Stmt}
    (hc : CondP dm σ ctx env (some ce) (some c))
    (ht : AgreeL dm σ k ctx env ct t) (he : AgreeL dm (tagsS dm σ t) k ctx env cf e) :
    AgreeL dm σ k ctx env (.ite ce ct cf) (.ifElse c t e) := by
  have hcat : ∀ l, (Stmt.ite ce ct cf).catches l = hasL dm σ (.named l) (.ifElse c t e) := by
    intro l
    have h1 := ht.lab (.named l) trivial
    have h2 := he.lab (.named l) trivial
    simp only [Tgt.core, tagsS_ecs] at h1 h2
    simp only [Stmt.catches, Stmt.hasLabel, hasL, h1, h2]
  refine AgreeL.ofC (fun m g r hm hr hk hf => ?_) (fun l h => (hcat l) ▸ h)
    (fun g hk => by simp [Stmt.hasLabel, hasL, ht.lab g hk, he.lab g hk]) ?_ (fun hK m n m' hm h => by
      cases h with
      | ifElseT hv hx h =>
        obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
        have hcc := hN N (Nat.le_refl _)
        rw [show (_ != (0 : Int)) = true by simpa using hx] at hcc
        exact .ite (t := true) (tests_of hcc) (ht.loop hK _ _ _ hsm h)
      | ifElseF hv h =>
        obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
        exact .ite (t := false) (tests_of (hN N (Nat.le_refl _))) (he.loop hK _ _ _ hsm h))
  · refine (fun h => ?_) (hr : LExec dm σ m (.ifElse c t e) g r)
    have hc' : ∀ l m1, r = .jump (.goto l) m1 → hasL dm σ (.named l) (.ifElse c t e) = true →
        (Stmt.ite ce ct cf).catches l = true := fun l _ _ h => (hcat l).trans h
    cases h with
    | ifElseT hv hx h =>
      obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
      obtain ⟨hr, g, hg⟩ := ht.fwdN hsm h hf
      refine ⟨hr, hc', max N g, fun f hfg => ?_⟩
      have hcc := hN f (by omega)
      rw [Option.map_none, exec_iteG, hcc]
      simp only [show (_ != (0 : Int)) = true by simpa using hx, ↓reduceIte]
      rw [exec_upL hg hf (by omega)]
    | ifElseF hv h =>
      obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
      obtain ⟨hr, g, hg⟩ := he.fwdN hsm h hf
      refine ⟨hr, hc', max N g, fun f hfg => ?_⟩
      have hcc := hN f (by omega)
      rw [Option.map_none, exec_iteG, hcc]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [exec_upL hg hf (by omega)]
    | ifElseErr hv => rw [lofErr_bad] at hf; cases hf
    | @ifElseL1 _ _ _ _ _ g' _ hl h =>
      obtain ⟨hr, g, hg⟩ := ht.fwdS hm h hk hf
      refine ⟨hr, hc', g, fun f hfg => ?_⟩
      have hl' : ct.hasLabel g'.core = true := (ht.lab g' hk).trans hl
      rw [Option.map_some, exec_iteLG, hl']
      simp only [↓reduceIte]
      rw [exec_upL hg hf hfg]
    | @ifElseL2 _ _ _ _ _ g' _ hl h =>
      obtain ⟨hr, g, hg⟩ := he.fwdS hm h hk hf
      refine ⟨hr, hc', g, fun f hfg => ?_⟩
      have hl' : ct.hasLabel g'.core = false := (ht.lab g' hk).trans hl
      rw [Option.map_some, exec_iteLG, hl']
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [exec_upL hg hf hfg]
  · intro v h
    simp only [Stmt.hasLabel, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ht.caseIn v h
    · exact he.caseIn v h

theorem agreeL_ifThen {k : IntKind} {ce : Expr} {c : Ast.Expr} {ct : Stmt} {t : Ast.Stmt}
    (hc : CondP dm σ ctx env (some ce) (some c)) (ht : AgreeL dm σ k ctx env ct t) :
    AgreeL dm σ k ctx env (.ite ce ct .skip) (.ifThen c t) := by
  have hcat : ∀ l, (Stmt.ite ce ct .skip).catches l = hasL dm σ (.named l) (.ifThen c t) := by
    intro l
    have h1 := ht.lab (.named l) trivial
    simp only [Tgt.core] at h1
    simp only [Stmt.catches, Stmt.hasLabel, hasL, h1, Bool.or_false]
  refine AgreeL.ofC (fun m g r hm hr hk hf => ?_) (fun l h => (hcat l) ▸ h)
    (fun g hk => by simp [Stmt.hasLabel, hasL, ht.lab g hk]) ?_ (fun hK m n m' hm h => by
      cases h with
      | ifThen hv hx h =>
        obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
        have hcc := hN N (Nat.le_refl _)
        rw [show (_ != (0 : Int)) = true by simpa using hx] at hcc
        exact .ite (t := true) (tests_of hcc) (ht.loop hK _ _ _ hsm h))
  · have hc' : ∀ l m1, r = .jump (.goto l) m1 → hasL dm σ (.named l) (.ifThen c t) = true →
        (Stmt.ite ce ct .skip).catches l = true := fun l _ _ h => (hcat l).trans h
    cases hr with
    | ifThenT hv hx h =>
      obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
      obtain ⟨hr, g, hg⟩ := ht.fwdN hsm h hf
      refine ⟨hr, hc', max N g, fun f hfg => ?_⟩
      have hcc := hN f (by omega)
      rw [Option.map_none, exec_iteG, hcc]
      simp only [show (_ != (0 : Int)) = true by simpa using hx, ↓reduceIte]
      rw [exec_upL hg hf (by omega)]
    | ifThenF hv =>
      obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
      refine ⟨hsm, hc', N + 1, fun f hfg => ?_⟩
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hcc := hN (f' + 1) (by omega)
      rw [Option.map_none, exec_iteG, hcc]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [exec_skip]
      rfl
    | ifThenErr hv => rw [lofErr_bad] at hf; cases hf
    | @ifThenL _ _ _ _ g' _ hl h =>
      obtain ⟨hr, g, hg⟩ := ht.fwdS hm h hk hf
      refine ⟨hr, hc', g, fun f hfg => ?_⟩
      have hl' : ct.hasLabel g'.core = true := (ht.lab g' hk).trans hl
      rw [Option.map_some, exec_iteLG, hl']
      simp only [↓reduceIte]
      rw [exec_upL hg hf hfg]
  · intro v h
    simp only [Stmt.hasLabel, Bool.or_false] at h
    exact ht.caseIn v h

theorem lkill_nil (r : LRes) : lkill [] r = r := by
  rcases r with ⟨o, m⟩ | ⟨j, m⟩ | u | _ | _ | _ <;> rfl

/-- A block without objects. -/
theorem agreeL_block {k : IntKind} {cs : Stmt} {items : List Ast.BlockItem}
    (hb : blockTys dm σ.enter items = []) (h : AgreeLI dm σ.enter [] k ctx env cs items) :
    AgreeL dm σ k ctx env cs (.compound items) :=
  AgreeL.ofN (fun m t r hm hr hk hf => by
      cases hr with
      | block ha h' =>
        rw [hb] at ha
        simp only [lalloc, Option.some.injEq, Prod.mk.injEq] at ha
        obtain ⟨rfl, rfl⟩ := ha
        rw [lkill_nil] at hf ⊢
        obtain ⟨a, b⟩ := h.fwd _ none _ hm h' hk hf
        exact ⟨a, fun l m e ec => h'.esc l m e ec.enter, b⟩
      | blockOom ha => rw [hb] at ha; cases ha
      | blockL ha h' =>
        rw [hb] at ha
        simp only [lalloc, Option.some.injEq, Prod.mk.injEq] at ha
        obtain ⟨rfl, rfl⟩ := ha
        rw [lkill_nil] at hf ⊢
        obtain ⟨a, b⟩ := h.fwd _ _ _ hm h' hk hf
        exact ⟨a, fun l m e ec => h'.esc l m e ec.enter, b⟩)
    h.lab h.caseIn (fun hK m n m' hm hh => by
      cases hh with
      | block ha h' =>
        rw [hb] at ha
        simp only [lalloc, Option.some.injEq, Prod.mk.injEq] at ha
        obtain ⟨rfl, rfl⟩ := ha
        exact h.loop hK _ _ _ hm h')

theorem agreeL_items_nil {k : IntKind} : AgreeLI dm σ ps k ctx env .skip [] :=
  AgreeLI.ofN (fun m t r hm hr _ _ => by cases hr; exact ⟨hm, escI_ok, 1, exec_skip 0 m⟩)
    (fun _ _ => rfl) (fun _ h => by cases h)

theorem itemsRun_nil {m : Mem} {t : Option Tgt} {r : LRes} (h : LItemsRun dm σ ps m [] t r) :
    t = none ∧ r = .ok .normal m := by
  cases h with
  | run h0 hc =>
    cases h0
    cases hc with
    | pass _ => exact ⟨rfl, rfl⟩

theorem agreeL_items_one {k : IntKind} {cs : Stmt} {l : Nat} {st : Ast.Stmt}
    (h : AgreeL dm σ k ctx env cs st) :
    AgreeLI dm σ ps k ctx env cs [.stmt l st] := by
  have he : ∀ {m t r}, LRun dm σ m st t r → EscI dm [.stmt l st] r := fun hr l' m' e ec => by
    simp only [hasLI, (hr.esc) l' m' e ec, Bool.false_or]
  refine AgreeLI.ofN (fun m t r hm hr hk hf => ?_) (fun t hk => by simp [hasLI, h.lab t hk])
    h.caseIn (fun hK m n m' hm hh => by
      cases hh with
      | loop h' => exact h.loop hK _ _ _ hm h'
      | stmt _ h' => cases h')
  cases hr with
  | next h1 h2 =>
    obtain ⟨-, rfl⟩ := itemsRun_nil h2
    obtain ⟨a, b⟩ := h.fwd m _ _ hm h1 hk hf
    exact ⟨a, escI_ok, b⟩
  | stop h1 _ =>
    obtain ⟨a, b⟩ := h.fwd m _ r hm h1 hk hf
    exact ⟨a, he h1, b⟩
  | nextL _ h1 h2 =>
    obtain ⟨-, rfl⟩ := itemsRun_nil h2
    obtain ⟨a, b⟩ := h.fwd m _ _ hm h1 hk hf
    exact ⟨a, escI_ok, b⟩
  | stopL _ h1 _ =>
    obtain ⟨a, b⟩ := h.fwd m _ r hm h1 hk hf
    exact ⟨a, he h1, b⟩
  | skipL _ h2 => cases (itemsRun_nil h2).1

/-- The result of a core `seq` whose first statement does not complete
normally. -/
theorem seq_stop {r : LRes} (hne : ∀ m', r ≠ .ok .normal m') (hf : r.bad = false)
    (A : Mem → Except Stop (Outcome × Mem)) :
    (match lcoreOut r with
      | .ok (.normal, m') => A m'
      | x => x) = lcoreOut r := by
  rcases r with ⟨o, m'⟩ | ⟨j, m'⟩ | u | _ | _ | _
  · cases o with
    | normal => exact absurd rfl (hne m')
    | _ => rfl
  · rcases j with (_ | ⟨_, _⟩) | _ <;> rfl
  · rfl
  · cases hf
  · cases hf
  · cases hf

theorem agreeL_items_cons {k : IntKind} {cs cr : Stmt} {l : Nat} {st : Ast.Stmt}
    {rest : List Ast.BlockItem}
    (h1 : AgreeL dm σ k ctx env cs st) (h2 : AgreeLI dm (tagsS dm σ st) ps k ctx env cr rest) :
    AgreeLI dm σ ps k ctx env (.seq cs cr) (.stmt l st :: rest) := by
  have hcat : ∀ l', (Stmt.seq cs cr).catches l' = hasLI dm σ (.named l') (.stmt l st :: rest) := by
    intro l'
    have e1 := h1.lab (.named l') trivial
    have e2 := h2.lab (.named l') trivial
    simp only [Tgt.core, tagsS_ecs] at e1 e2
    simp only [Stmt.catches, Stmt.hasLabel, hasLI, e1, e2]
  refine AgreeLI.ofC (fun m t r hm hr hk hf => ?_) (fun l h => (hcat l) ▸ h)
    (fun t hk => by simp [Stmt.hasLabel, hasLI, h1.lab t hk, h2.lab t hk]) ?_
    (fun hK m n m' hm hh => by
      cases hh with
      | loop h' => exact .left (h1.loop hK _ _ _ hm h')
      | stmt h3 h' =>
        obtain ⟨hs1, g1, e1⟩ := h1.fwdN hm h3 rfl
        exact .right e1 (h2.loop hK _ _ _ hs1 h'))
  · have hc' : ∀ l' m1, r = .jump (.goto l') m1 → hasLI dm σ (.named l') (.stmt l st :: rest) = true →
        (Stmt.seq cs cr).catches l' = true := fun l' _ _ h => (hcat l').trans h
    cases hr with
    | @next _ _ _ _ _ _ m1 _ ha hb =>
      obtain ⟨hs1, g1, e1⟩ := h1.fwdN hm ha rfl
      obtain ⟨hr, g2, e2⟩ := h2.fwd _ none r hs1 hb trivial hf
      refine ⟨hr, hc', max g1 g2, fun f hfg => ?_⟩
      rw [Option.map_none, exec_seqG, exec_upL e1 rfl (by omega),
        show lcoreOut (.ok .normal m1) = .ok (.normal, m1) from rfl]
      simp only [Option.map_none] at e2
      dsimp only
      rw [exec_upL e2 hf (by omega)]
    | stop ha hne =>
      obtain ⟨hr, g1, e1⟩ := h1.fwdN hm ha hf
      refine ⟨hr, hc', g1, fun f hfg => ?_⟩
      rw [Option.map_none, exec_seqG, exec_upL e1 hf hfg, seq_stop hne hf]
    | @nextL _ _ _ _ _ _ g m1 _ hl ha hb =>
      obtain ⟨hs1, g1, e1⟩ := h1.fwdS hm ha hk rfl
      obtain ⟨hr, g2, e2⟩ := h2.fwd _ none r hs1 hb trivial hf
      refine ⟨hr, hc', max g1 g2, fun f hfg => ?_⟩
      have hl' : cs.hasLabel g.core = true := (h1.lab g hk).trans hl
      rw [Option.map_some, exec_seqLG, hl']
      simp only [↓reduceIte]
      rw [exec_upL e1 rfl (by omega), show lcoreOut (.ok .normal m1) = .ok (.normal, m1) from rfl]
      simp only [Option.map_none] at e2
      dsimp only
      rw [exec_upL e2 hf (by omega)]
    | @stopL _ _ _ _ _ _ g _ hl ha hne =>
      obtain ⟨hr, g1, e1⟩ := h1.fwdS hm ha hk hf
      refine ⟨hr, hc', g1, fun f hfg => ?_⟩
      have hl' : cs.hasLabel g.core = true := (h1.lab g hk).trans hl
      rw [Option.map_some, exec_seqLG, hl']
      simp only [↓reduceIte]
      rw [exec_upL e1 hf hfg, seq_stop hne hf]
    | @skipL _ _ _ _ _ _ g _ hl hb =>
      obtain ⟨hr, g2, e2⟩ := h2.fwd _ _ r hm hb hk hf
      refine ⟨hr, hc', g2, fun f hfg => ?_⟩
      have hl' : cs.hasLabel g.core = false := (h1.lab g hk).trans hl
      rw [Option.map_some, exec_seqLG, hl']
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [Option.map_some] at e2
      rw [exec_upL e2 hf hfg]
  · intro v h
    simp only [Stmt.hasLabel, Bool.or_eq_true] at h
    rcases h with h | h
    · exact h1.caseIn v h
    · exact h2.caseIn v h

mutual
/-- Block items are executed from a label only if it is in them. -/
theorem LItems.hasTgt : ∀ {σ ps m items t r}, LItems dm σ ps m items t r → ∀ g, t = some g →
    hasLI dm σ g items = true
  | _, _, _, _, _, _, .nil, _, e | _, _, _, _, _, _, .next .., _, e
  | _, _, _, _, _, _, .stop .., _, e | _, _, _, _, _, _, .decl .., _, e
  | _, _, _, _, _, _, .declErr .., _, e | _, _, _, _, _, _, .declI .., _, e
  | _, _, _, _, _, _, .declIErr .., _, e => by cases e
  | _, _, _, _, _, _, .nextL hl _ _, _, e | _, _, _, _, _, _, .stopL hl _ _, _, e => by
    cases e; simp [hasLI, hl]
  | _, _, _, _, _, _, .skipL _ h, _, e => by
    have := LItemsRun.hasTgt h _ e; simp [hasLI, this]
  | _, _, _, _, _, _, .declL hd h, _, e => by
    have := LItemsRun.hasTgt h _ e; rw [← hasLI_ldecl hd] at this; simp [hasLI, this]
  | _, _, _, _, _, _, .fwd h, _, e => by
    have := LItemsRun.hasTgt h _ e
    simp only [hasLI, scopeD_suRef, this]
  | _, _, _, _, _, _, .tagDef hd h, _, e => by
    have := LItems.hasTgt h _ e
    simp only [hasLI, ← scopeD_su hd] at this
    exact this
  | _, _, _, _, _, _, .alignD hd h, _, e => by
    have := LItems.hasTgt h _ e
    simp only [hasLI, ← scopeD_align hd] at this
    exact this
  | _, _, _, _, _, _, .enumD he h, _, e => by
    simp only [hasLI]; rw [scopeD_enum dm he]; exact LItemsRun.hasTgt h _ e
  | _, _, _, _, _, _, .tdefD hd h, _, e => by
    simp only [hasLI]; rw [scopeD_tdef dm hd]; exact LItemsRun.hasTgt h _ e
  | _, _, _, _, _, _, .assertD h, _, e => by
    simp only [hasLI]; rw [scopeD_assert]; exact LItemsRun.hasTgt h _ e
  | _, _, _, _, _, _, .statD hd h, _, e => by
    simp only [hasLI]; rw [hasLI_sim _ (scopeD_stat_sim hd)]; exact LItemsRun.hasTgt h _ e
  | _, _, _, _, _, _, .extD hd h, _, e => by
    simp only [hasLI]; rw [hasLI_sim _ (scopeD_extern_sim hd)]; exact LItemsRun.hasTgt h _ e

theorem LItemsRun.hasTgt : ∀ {σ ps m items t r}, LItemsRun dm σ ps m items t r → ∀ g, t = some g →
    hasLI dm σ g items = true
  | _, _, _, _, _, _, .run h0 _, g, e => LItems.hasTgt h0 g e
end

/-- Block items whose core statement is `.skip`: they do nothing. -/
theorem AgreeLI.skipRun {k : IntKind} {items : List Ast.BlockItem}
    (h : AgreeLI dm σ ps k ctx env .skip items) {m : Mem} {t : Option Tgt} {r : LRes}
    (hm : Small dm ctx m) (hr : LItemsRun dm σ ps m items t r) (hk : TgtOk k t)
    (hf : r.bad = false) : t = none ∧ r = .ok .normal m := by
  cases t with
  | some g =>
    have h1 := hr.hasTgt g rfl
    have h2 := h.lab g hk
    rw [h1] at h2
    simp [Stmt.hasLabel] at h2
  | none =>
    obtain ⟨-, f, e⟩ := h.fwd m none r hm hr trivial hf
    refine ⟨rfl, ?_⟩
    cases f with
    | zero =>
      rw [execStmt] at e
      rcases r with ⟨o, m'⟩ | ⟨j, m'⟩ | u | _ | _ | _ <;> try (cases hf)
      all_goals (try rcases o with _ | _ | _) <;> (try rcases j with (_ | ⟨_, _⟩) | _) <;>
        simp [lcoreOut, throw, throwThe, MonadExceptOf.throw, StateT.lift, bind, Except.bind] at e
    | succ f =>
      rw [Option.map_none, exec_skip] at e
      rcases r with ⟨o, m'⟩ | ⟨j, m'⟩ | u | _ | _ | _ <;> try (cases hf)
      all_goals (try rcases o with _ | _ | _) <;> (try rcases j with (_ | ⟨_, _⟩) | _) <;>
        simp_all [lcoreOut]

theorem AgreeLI.skipLab {k : IntKind} {items : List Ast.BlockItem}
    (h : AgreeLI dm σ ps k ctx env .skip items) (t : Tgt) (hk : TgtOk k (some t)) :
    hasLI dm σ t items = false := by
  rw [← h.lab t hk]; rfl

/-- A statement, then block items whose core statement is `.skip`. -/
theorem agreeL_items_one' {k : IntKind} {cs : Stmt} {l : Nat} {st : Ast.Stmt}
    {rest : List Ast.BlockItem} (h : AgreeL dm σ k ctx env cs st)
    (h2 : AgreeLI dm (tagsS dm σ st) ps k ctx env .skip rest) :
    AgreeLI dm σ ps k ctx env cs (.stmt l st :: rest) := by
  have he : ∀ {m t r}, LRun dm σ m st t r → EscI dm (.stmt l st :: rest) r := fun hr l' m' e ec => by
    simp only [hasLI, (hr.esc) l' m' e ec, Bool.false_or]
    rw [hasLI_named dm (tagsS dm ec st) (tagsS dm σ st)]
    exact h2.skipLab _ trivial
  refine AgreeLI.ofN (fun m t r hm hr hk hf => ?_)
    (fun t hk => by
      have := h2.skipLab t hk
      simp [hasLI, h.lab t hk, this]) h.caseIn (fun hK m n m' hm hh => by
      cases hh with
      | loop h' => exact h.loop hK _ _ _ hm h'
      | stmt h1 h' => cases h2.loop hK _ _ _ (h.fwd _ _ _ hm h1 trivial rfl).1 h')
  cases hr with
  | next h1 h3 =>
    obtain ⟨a, b⟩ := h.fwd m _ _ hm h1 hk rfl
    obtain ⟨-, rfl⟩ := h2.skipRun a h3 trivial hf
    exact ⟨a, escI_ok, b⟩
  | stop h1 _ =>
    obtain ⟨a, b⟩ := h.fwd m _ r hm h1 hk hf
    exact ⟨a, he h1, b⟩
  | nextL _ h1 h3 =>
    obtain ⟨a, b⟩ := h.fwd m _ _ hm h1 hk rfl
    obtain ⟨-, rfl⟩ := h2.skipRun a h3 trivial hf
    exact ⟨a, escI_ok, b⟩
  | stopL _ h1 _ =>
    obtain ⟨a, b⟩ := h.fwd m _ r hm h1 hk hf
    exact ⟨a, he h1, b⟩
  | skipL _ h3 => cases (h2.skipRun hm h3 hk hf).1

/-! ## Declarations of tags -/

/-- An execution of block items that begin with a declaration of a tag
(`fwd`, `tagDef`) is one of the rest, with the identifiers `σ'` after
the declaration: the declaration has no label, and the rest catches the
`goto`s to its labels. -/
theorem itemsRun_tag {σ' : PEnv} {d : Ast.Decl} {l : Nat} {rest : List Ast.BlockItem}
    (H : ∀ {m t r}, LItems dm σ ps m (.decl l d :: rest) t r → LItemsRun dm σ' ps m rest t r)
    {m : Mem} {t : Option Tgt} {r : LRes} (h : LItemsRun dm σ ps m (.decl l d :: rest) t r) :
    LItemsRun dm σ' ps m rest t r := by
  cases h with
  | run h0 hc =>
    have h1 := H h0
    cases hc with
    | pass _ => exact h1
    | again hl _ =>
      have := h1.esc _ _ rfl (scopeD dm σ d)
      simp only [hasLI] at hl
      rw [hl] at this
      cases this

/-- `struct x;` or `union x;` in a block (§6.7.2.3p7), then the block
items `rest`: the core statement of `rest`, in which the tag declares
the type `PEnv.fwdTag` says. -/
theorem agreeL_items_fwd {k : IntKind} {cr : Stmt} {l : Nat} {u : Bool} {x : String}
    {rest : List Ast.BlockItem}
    (h : AgreeLI dm (σ.fwdTag (if u then .union else .struct) x) ps k ctx env cr rest) :
    AgreeLI dm σ ps k ctx env cr (.decl l (.decl [.suRef u x] []) :: rest) := by
  have H : ∀ {m t r}, LItems dm σ ps m (.decl l (.decl [.suRef u x] []) :: rest) t r →
      LItemsRun dm (σ.fwdTag (if u then .union else .struct) x) ps m rest t r := by
    intro m t r h0
    cases h0 with
    | fwd h1 => exact h1
    | decl hd _ _ | declErr hd _ | declI hd _ _ | declIErr hd _ | declL hd _ =>
      simp [ldecl_nil] at hd
    | tdefD ht _ => simp [ltdef] at ht
    | statD ht _ => simpa using lstatItem_storage ht
    | alignD ha _ => first | (rw [lalignD_none rfl] at ha; cases ha) | cases ha
    | extD ht _ => simpa using lextItem_storage ht
  exact ⟨fun m t r hm hr hk hf => h.fwd m t r hm (itemsRun_tag H hr) hk hf,
    fun t hk => by rw [h.lab t hk]; simp only [hasLI, scopeD_suRef], h.caseIn, fun hK m n m' hm hh => by
    cases hh with
    | fwd h' => exact h.loop hK _ _ _ hm h'
    | decl hd _ _ | declI hd _ _ => simp [ldecl_nil] at hd
    | tdefD ht _ => simp [ltdef] at ht
    | statD ht _ => simpa using lstatItem_storage ht
    | alignD ha _ => first | (rw [lalignD_none rfl] at ha; cases ha) | cases ha
    | extD ht _ => simpa using lextItem_storage ht⟩

mutual
/-- Executions of the block items `I` with `σ` are executions of `J`
with `σ1`, where each execution of `I` is one of `J`, which has the
same labels. -/
theorem LItemsRun.map {σ σ1 : PEnv} {ps : List Pointer} {I J : List Ast.BlockItem}
    (H : ∀ {m t r}, LItems dm σ ps m I t r → LItems dm σ1 ps m J t r)
    (hl : ∀ t, hasLI dm σ1 t J = hasLI dm σ t I) :
    ∀ {m t r}, LItemsRun dm σ ps m I t r → LItemsRun dm σ1 ps m J t r
  | _, _, _, .run h0 hc => .run (H h0) (LCatchI.map H hl hc)

theorem LCatchI.map {σ σ1 : PEnv} {ps : List Pointer} {I J : List Ast.BlockItem}
    (H : ∀ {m t r}, LItems dm σ ps m I t r → LItems dm σ1 ps m J t r)
    (hl : ∀ t, hasLI dm σ1 t J = hasLI dm σ t I) :
    ∀ {r0 r}, LCatchI dm σ ps I r0 r → LCatchI dm σ1 ps J r0 r
  | _, _, .pass hp => .pass fun l' m' e => by
    rw [hl]; exact hp l' m' e
  | _, _, .again h hr => .again (by rw [hl]; exact h)
    (LItemsRun.map H hl hr)
end

section
variable {u : Bool} {x : Option String} {members : List Ast.StructDecl} {ds : List Ast.InitDeclarator}
  {σ1 : PEnv} (hd : σ.defBlock dm u x members = some σ1)
include hd

theorem LItems.tagDef' {ps : List Pointer} {m : Mem} {l : Nat} {rest : List Ast.BlockItem} {t : Option Tgt} {r : LRes}
    (h0 : LItems dm σ ps m (.decl l (.decl [.su u x members] ds) :: rest) t r) :
    LItems dm σ1 ps m (.decl l (.decl [.suRef u (tagOf x)] ds) :: rest) t r := by
  cases h0 with
  | tagDef hd' h1 => rw [hd] at hd'; cases hd'; exact h1
  | decl hd _ _ | declErr hd _ | declI hd _ _ | declIErr hd _ | declL hd _ =>
    simp [ldecl_su] at hd
  | tdefD ht _ => simp [ltdef] at ht
  | statD ht _ => simpa using lstatItem_storage ht
  | alignD ha _ => first | (rw [lalignD_none rfl] at ha; cases ha) | cases ha
  | extD ht _ => simpa using lextItem_storage ht

/-- The definition of a structure or union type in a block (§6.7.2.1,
§6.7.2.3p6), with the declarators `ds`, then the block items `rest`: as
the declaration of `ds` with the type by its tag, with the identifiers
after the definition. -/
theorem agreeL_items_tagDef {k : IntKind} {cr : Stmt} {l : Nat} {rest : List Ast.BlockItem}
    (h : AgreeLI dm σ1 ps k ctx env cr (.decl l (.decl [.suRef u (tagOf x)] ds) :: rest)) :
    AgreeLI dm σ ps k ctx env cr (.decl l (.decl [.su u x members] ds) :: rest) :=
  ⟨fun m t r hm hr hk hf => h.fwd m t r hm (LItemsRun.map (LItems.tagDef' hd)
      (fun _ => by simp only [hasLI, scopeD_su hd]) hr) hk hf,
    fun t hk => by rw [h.lab t hk]; simp only [hasLI, scopeD_su hd], h.caseIn, fun hK m n m' hm hh => by
    cases hh with
    | tagDef hd' h' => rw [hd] at hd'; cases hd'; exact h.loop hK _ _ _ hm h'
    | decl hd' _ _ | declI hd' _ _ => simp [ldecl_su] at hd'
    | tdefD ht _ => simp [ltdef] at ht
    | statD ht _ => simpa using lstatItem_storage ht
    | alignD ha _ => first | (rw [lalignD_none rfl] at ha; cases ha) | cases ha
    | extD ht _ => simpa using lextItem_storage ht⟩

end

/-- Block items after a declaration with alignment specifiers run as those after it
without them, with its storage among the types (`lalignD`, §6.7.5). -/
theorem LItems.alignD' {ps : List Pointer} {m : Mem} {l : Nat} {rest : List Ast.BlockItem} {t : Option Tgt}
    {r : LRes} {σ1 : PEnv} {d d' : Ast.Decl} (hd : lalignD dm σ d = some (σ1, d'))
    (h : LItems dm σ ps m (.decl l d :: rest) t r) : LItems dm σ1 ps m (.decl l d' :: rest) t r := by
  have hl := lalignD_ldecl hd
  obtain ⟨h1, h2, h3⟩ := lalignD_others hd
  cases h with
  | alignD hd' h' => rw [hd] at hd'; cases hd'; exact h'
  | decl h' _ _ | declErr h' _ | declI h' _ _ | declIErr h' _ | declL h' _ => rw [hl] at h'; cases h'
  | fwd _ | tagDef _ _ => rw [lalignD_none rfl] at hd; cases hd
  | enumD _ _ => rw [lalignD_enum] at hd; cases hd
  | assertD _ => cases hd
  | tdefD h' _ => rw [h1] at h'; cases h'
  | statD h' _ => rw [h2] at h'; cases h'
  | extD h' _ => rw [h3] at h'; cases h'

theorem agreeL_items_align {k : IntKind} {cr : Stmt} {l : Nat} {rest : List Ast.BlockItem} {σ1 : PEnv}
    {d d' : Ast.Decl} (hd : lalignD dm σ d = some (σ1, d'))
    (h : AgreeLI dm σ1 ps k ctx env cr (.decl l d' :: rest)) :
    AgreeLI dm σ ps k ctx env cr (.decl l d :: rest) :=
  ⟨fun m t r hm hr hk hf => h.fwd m t r hm (LItemsRun.map (LItems.alignD' hd)
      (fun _ => by simp only [hasLI, scopeD_align hd]) hr) hk hf,
    fun t hk => by rw [h.lab t hk]; simp only [hasLI, scopeD_align hd], h.caseIn, fun hK m n m' hm hh => by
    have hl := lalignD_ldecl hd
    obtain ⟨h1, h2, h3⟩ := lalignD_others hd
    cases hh with
    | alignD hd' h' => rw [hd] at hd'; cases hd'; exact h.loop hK _ _ _ hm h'
    | decl h' _ _ | declI h' _ _ => rw [hl] at h'; cases h'
    | fwd _ | tagDef _ _ => rw [lalignD_none rfl] at hd; cases hd
    | enumD _ _ => rw [lalignD_enum] at hd; cases hd
    | assertD _ => cases hd
    | tdefD h' _ => rw [h1] at h'; cases h'
    | statD h' _ => rw [h2] at h'; cases h'
    | extD h' _ => rw [h3] at h'; cases h'⟩

/-- A declaration of enumeration constants in a block (§6.7.2.2), then
the block items `rest`: the core statement of `rest`, in which the
enumerators denote their constants (§6.2.1p7). -/
theorem agreeL_items_enum {k : IntKind} {cr : Stmt} {l : Nat} {o : Option String}
    {items : List Ast.Enumerator}
    {c : Bool} {rest : List Ast.BlockItem} {σ1 : PEnv}
    (he : lenumerators dm (σ.enumTag o) items 0 = some σ1)
    (h : AgreeLI dm σ1 ps k ctx env cr rest) :
    AgreeLI dm σ ps k ctx env cr (.decl l (.decl [.enum o items c] []) :: rest) := by
  have H : ∀ {m t r}, LItems dm σ ps m (.decl l (.decl [.enum o items c] []) :: rest) t r →
      LItemsRun dm σ1 ps m rest t r := by
    intro m t r h0
    cases h0 with
    | enumD he' h1 => rw [he] at he'; cases he'; exact h1
    | decl hd _ _ | declErr hd _ | declI hd _ _ | declIErr hd _ | declL hd _ =>
      simp [ldecl_nil] at hd
    | tdefD ht _ => simp [ltdef] at ht
    | statD ht _ => simpa using lstatItem_storage ht
    | alignD ha _ => first | (rw [lalignD_none rfl] at ha; cases ha) | cases ha
    | extD ht _ => simpa using lextItem_storage ht
  exact ⟨fun m t r hm hr hk hf => h.fwd m t r hm (itemsRun_tag H hr) hk hf,
    fun t hk => by
      rw [h.lab t hk]; simp only [hasLI]; rw [scopeD_enum dm he], h.caseIn, fun hK m n m' hm hh => by
    cases hh with
    | enumD he' h' => rw [he] at he'; cases he'; exact h.loop hK _ _ _ hm h'
    | decl hd _ _ | declI hd _ _ => simp [ldecl_nil] at hd
    | tdefD ht _ => simp [ltdef] at ht
    | statD ht _ => simpa using lstatItem_storage ht
    | alignD ha _ => first | (rw [lalignD_none rfl] at ha; cases ha) | cases ha
    | extD ht _ => simpa using lextItem_storage ht⟩

/-- A static assertion in a block (§6.7.10), then the block items `rest`: the
core statement of `rest`, as nothing is done where it is reached. -/
theorem agreeL_items_assert {k : IntKind} {cr : Stmt} {l : Nat} {e : Ast.Expr} {msg : Token}
    {rest : List Ast.BlockItem} (h : AgreeLI dm σ ps k ctx env cr rest) :
    AgreeLI dm σ ps k ctx env cr (.decl l (.assert e msg) :: rest) := by
  have H : ∀ {m t' r}, LItems dm σ ps m (.decl l (.assert e msg) :: rest) t' r →
      LItemsRun dm σ ps m rest t' r := by
    intro m t' r h0
    cases h0 with
    | assertD h1 => exact h1
    | decl hd _ _ | declErr hd _ | declI hd _ _ | declIErr hd _ | declL hd _ => simp [ldecl] at hd
    | tdefD ht _ => simp [ltdef] at ht
    | statD ht _ => simpa using lstatItem_storage ht
    | alignD ha _ => first | (rw [lalignD_none rfl] at ha; cases ha) | cases ha
    | extD ht _ => simpa using lextItem_storage ht
  exact ⟨fun m t r hm hr hk hf => h.fwd m t r hm (itemsRun_tag H hr) hk hf,
    fun t hk => by rw [h.lab t hk]; simp only [hasLI, scopeD_assert], h.caseIn, fun hK m n m' hm hh => by
    cases hh with
    | assertD h' => exact h.loop hK _ _ _ hm h'
    | decl hd _ _ | declI hd _ _ => simp [ldecl] at hd
    | tdefD ht _ => simp [ltdef] at ht
    | statD ht _ => simpa using lstatItem_storage ht
    | alignD ha _ => first | (rw [lalignD_none rfl] at ha; cases ha) | cases ha
    | extD ht _ => simpa using lextItem_storage ht⟩

/-- A typedef declaration in a block (§6.7.8), then the block items
`rest`: the core statement of `rest`, in which the identifier is a
typedef name (§6.2.1p7). -/
theorem agreeL_items_tdef {k : IntKind} {cr : Stmt} {l : Nat} {d : Ast.Decl} {x : String}
    {t : CType} {c : Qual} {rest : List Ast.BlockItem} (htd : ltdef dm σ d = some (x, t, c))
    (h : AgreeLI dm (σ.bind x (.tdef t c)) ps k ctx env cr rest) :
    AgreeLI dm σ ps k ctx env cr (.decl l d :: rest) := by
  have H : ∀ {m t' r}, LItems dm σ ps m (.decl l d :: rest) t' r →
      LItemsRun dm (σ.bind x (.tdef t c)) ps m rest t' r := by
    intro m t' r h0
    cases h0 with
    | tdefD ht h1 => rw [htd] at ht; cases ht; exact h1
    | decl hd _ _ | declErr hd _ | declI hd _ _ | declIErr hd _ | declL hd _ =>
      simp [ldecl_ltdef htd] at hd
    | fwd _ | tagDef _ _ | enumD _ _ | assertD _ => simp [ltdef] at htd
    | alignD ha _ => rw [(lalignD_others ha).1] at htd; cases htd
    | statD ht _ =>
      obtain ⟨specs, ds, rfl⟩ := lstatItem_storage ht
      obtain ⟨_, _, e, -⟩ := ltdef_some htd
      simp at e
    | extD ht _ =>
      obtain ⟨specs, ds, rfl⟩ := lextItem_storage ht
      obtain ⟨_, _, e, -⟩ := ltdef_some htd
      simp at e
  exact ⟨fun m t r hm hr hk hf => h.fwd m t r hm (itemsRun_tag H hr) hk hf,
    fun t hk => by rw [h.lab t hk]; simp only [hasLI, scopeD_tdef dm htd], h.caseIn, fun hK m n m' hm hh => by
    cases hh with
    | tdefD ht h' => rw [htd] at ht; cases ht; exact h.loop hK _ _ _ hm h'
    | decl hd _ _ | declI hd _ _ => simp [ldecl_ltdef htd] at hd
    | fwd _ | tagDef _ _ | enumD _ _ | assertD _ => simp [ltdef] at htd
    | alignD ha _ => rw [(lalignD_others ha).1] at htd; cases htd
    | statD ht _ =>
      obtain ⟨specs, ds, rfl⟩ := lstatItem_storage ht
      obtain ⟨_, _, e, -⟩ := ltdef_some htd
      simp at e
    | extD ht _ =>
      obtain ⟨specs, ds, rfl⟩ := lextItem_storage ht
      obtain ⟨_, _, e, -⟩ := ltdef_some htd
      simp at e⟩

/-- A declaration of an object with static storage duration in a block
(§6.2.4p3), then the block items `rest`: the core statement of `rest`,
in which the identifier denotes the object (§6.2.1p7), as nothing is done
where the declaration is reached (§5.1.2p1, §6.8p3). -/
theorem agreeL_items_stat {k : IntKind} {cr : Stmt} {l : Nat} {d : Ast.Decl} {σ1 : PEnv}
    {rest : List Ast.BlockItem} (htd : lstatItem dm σ d = some σ1)
    (h : AgreeLI dm σ1 ps k ctx env cr rest) :
    AgreeLI dm σ ps k ctx env cr (.decl l d :: rest) := by
  have H : ∀ {m t' r}, LItems dm σ ps m (.decl l d :: rest) t' r →
      LItemsRun dm σ1 ps m rest t' r := by
    intro m t' r h0
    cases h0 with
    | statD ht h1 => rw [htd] at ht; cases ht; exact h1
    | decl hd _ _ | declErr hd _ | declI hd _ _ | declIErr hd _ | declL hd _ =>
      simp [ldecl_lstatItem htd] at hd
    | fwd _ | tagDef _ _ | enumD _ _ | assertD _ => simpa using lstatItem_storage htd
    | alignD ha _ => rw [(lalignD_others ha).2.1] at htd; cases htd
    | tdefD ht _ =>
      obtain ⟨specs, ds, rfl⟩ := lstatItem_storage htd
      obtain ⟨_, _, e, -⟩ := ltdef_some ht
      simp at e
    | extD ht _ =>
      obtain ⟨specs, ds, rfl⟩ := lstatItem_storage htd
      simpa using lextItem_storage ht
  exact ⟨fun m t r hm hr hk hf => h.fwd m t r hm (itemsRun_tag H hr) hk hf,
    fun t hk => by rw [h.lab t hk]; simp only [hasLI]; rw [hasLI_sim _ (scopeD_stat_sim htd)], h.caseIn, fun hK m n m' hm hh => by
    cases hh with
    | statD ht h' => rw [htd] at ht; cases ht; exact h.loop hK _ _ _ hm h'
    | decl hd _ _ | declI hd _ _ => simp [ldecl_lstatItem htd] at hd
    | fwd _ | tagDef _ _ | enumD _ _ | assertD _ => simpa using lstatItem_storage htd
    | alignD ha _ => rw [(lalignD_others ha).2.1] at htd; cases htd
    | tdefD ht _ =>
      obtain ⟨specs, ds, rfl⟩ := lstatItem_storage htd
      obtain ⟨_, _, e, -⟩ := ltdef_some ht
      simp at e
    | extD ht _ =>
      obtain ⟨specs, ds, rfl⟩ := lstatItem_storage htd
      simpa using lextItem_storage ht⟩

/-- `agreeL_items_stat` for a declaration of an object with `extern` (§6.2.2p4). -/
theorem agreeL_items_ext {k : IntKind} {cr : Stmt} {l : Nat} {d : Ast.Decl} {σ1 : PEnv}
    {rest : List Ast.BlockItem} (htd : lextItem dm σ d = some σ1)
    (h : AgreeLI dm σ1 ps k ctx env cr rest) :
    AgreeLI dm σ ps k ctx env cr (.decl l d :: rest) := by
  have H : ∀ {m t' r}, LItems dm σ ps m (.decl l d :: rest) t' r →
      LItemsRun dm σ1 ps m rest t' r := by
    intro m t' r h0
    cases h0 with
    | extD ht h1 => rw [htd] at ht; cases ht; exact h1
    | decl hd _ _ | declErr hd _ | declI hd _ _ | declIErr hd _ | declL hd _ =>
      simp [ldecl_lextItem htd] at hd
    | fwd _ | tagDef _ _ | enumD _ _ | assertD _ => simpa using lextItem_storage htd
    | alignD ha _ => rw [(lalignD_others ha).2.2] at htd; cases htd
    | tdefD ht _ =>
      obtain ⟨specs, ds, rfl⟩ := lextItem_storage htd
      obtain ⟨_, _, e, -⟩ := ltdef_some ht
      simp at e
    | statD ht _ =>
      obtain ⟨specs, ds, rfl⟩ := lextItem_storage htd
      simpa using lstatItem_storage ht
  exact ⟨fun m t r hm hr hk hf => h.fwd m t r hm (itemsRun_tag H hr) hk hf,
    fun t hk => by rw [h.lab t hk]; simp only [hasLI]; rw [hasLI_sim _ (scopeD_extern_sim htd)], h.caseIn, fun hK m n m' hm hh => by
    cases hh with
    | extD ht h' => rw [htd] at ht; cases ht; exact h.loop hK _ _ _ hm h'
    | decl hd _ _ | declI hd _ _ => simp [ldecl_lextItem htd] at hd
    | fwd _ | tagDef _ _ | enumD _ _ | assertD _ => simpa using lextItem_storage htd
    | alignD ha _ => rw [(lalignD_others ha).2.2] at htd; cases htd
    | tdefD ht _ =>
      obtain ⟨specs, ds, rfl⟩ := lextItem_storage htd
      obtain ⟨_, _, e, -⟩ := ltdef_some ht
      simp at e
    | statD ht _ =>
      obtain ⟨specs, ds, rfl⟩ := lextItem_storage htd
      simpa using lstatItem_storage ht⟩

/-! ## Initializers -/

/-- The core statement `cs` runs from a small memory as `F` says, with
enough fuel for the run: it ends normally with the memory `F` gives,
which is small. -/
def RunP (dm : DataModel) (ctx : Ctx Stmt) (env : C.Env) (cs : Stmt) (F : Mem → Except Err Mem) :
    Prop :=
  ∀ m, Small dm ctx m → ∀ m', F m = .ok m' →
    Small dm ctx m' ∧ ∃ N, ∀ f, N ≤ f → execStmt ctx env (f + 1) cs none m = .ok (.normal, m')

theorem RunP.congr {cs : Stmt} {F G : Mem → Except Err Mem} (h : RunP dm ctx env cs F)
    (e : ∀ m, G m = F m) : RunP dm ctx env cs G :=
  fun m hm m' hg => h m hm m' (by rw [← e]; exact hg)

/-- `a`, then `b` (§6.8.3p2). -/
theorem RunP.seq {a b : Stmt} {F G : Mem → Except Err Mem} (ha : RunP dm ctx env a F)
    (hb : RunP dm ctx env b G) : RunP dm ctx env (.seq a b) fun m => (F m).bind G := by
  refine fun m hm m' hF => ?_
  obtain ⟨m1, h1, h2⟩ := bind_ok.1 hF
  obtain ⟨hs1, Na, hNa⟩ := ha m hm m1 h1
  obtain ⟨hs2, Nb, hNb⟩ := hb m1 hs1 m' h2
  refine ⟨hs2, max Na Nb + 1, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have e1 := hNa g (by omega)
  have e2 := hNb g (by omega)
  rw [exec_seqG, e1]
  simp only [e2]
  rfl

/-- `seqs` of a statement and others. -/
theorem RunP.seqs_cons {a : Stmt} {l : List Stmt} {F G : Mem → Except Err Mem} (hl : l ≠ [])
    (ha : RunP dm ctx env a F) (hb : RunP dm ctx env (seqs l) G) :
    RunP dm ctx env (seqs (a :: l)) fun m => (F m).bind G := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => exact ha.seq hb

/-- The core statement of an expression evaluated as a void expression
(§6.8.3p2). -/
theorem EffP.runP {ce : Expr} {F : Mem → Except Err Mem} (h : EffP dm ctx env ce F) :
    RunP dm ctx env (.expr ce) F := by
  refine fun m hm m' hx => ?_
  obtain ⟨hsm, N, hN⟩ := h m hm m' hx
  refine ⟨hsm, N, fun f hf => ?_⟩
  obtain ⟨x, hx⟩ := hN f hf
  rw [exec_expr']; simp [cstep, effOf, hx]

/-- The core of the initialization of a volatile object of integer type
that the core lvalue `lv` designates at `p` (§6.7.9p11, §6.7.3p7): one
store, as `linitV` says. -/
theorem elabStoreV_ok {K : Nat} (hs : PSane dm) (hc : ctx.dm = dm)
    (ihE : ElabBelow dm σ ctx env K) {k : IntKind} {e : Ast.Expr} {lv : Expr} {p : Pointer}
    {s1 s2 s3 s4 : Elab.St} {v0 v : EV} {val : Expr}
    (ha : PAgrees dm σ s1 ctx env) (hok : linitOk dm σ (.int k) e = true)
    (hl : QL dm ctx env lv fun m => .ok (.ptr p, m, {}))
    {n : Nat} (hn : n < K) (h1 : elabExpr n e s1 = .ok (v0, s2)) (h2 : rval v0 s2 = .ok (v, s3))
    (h3 : convertTo (.int k) { v with src := some e } "initialization" s3 = .ok (val, s4)) :
    PKeeps s1 s4 ∧ EffP dm ctx env (.vstore (.int k) lv val) fun m => linitV dm σ m k p e := by
  unfold linitOk at hok
  rcases hq : qty dm σ e with _ | cl <;> simp only [hq] at hok
  · cases hok
  have ev := ihE e n hn ha hq h1
  obtain ⟨k2, l2, f2, t2, ev2⟩ := ev.rval hs hc ha hq h2
  have hmap : (some cl).map Cl.vt = some cl.vt := rfl
  by_cases hfl : cnv (.int k) cl.vt = true
  · obtain ⟨k5, q5⟩ := convertTo_cnv hs hc (ha.keep k2) hq hfl (by rfl) t2 ev2 h3
    rw [hq] at q5
    refine ⟨k2.trans k5, (exprP_of (QR.vstore (σ := σ) hs.sane hc ha.dev hl (q5.same Same.settled))).congr fun m => ?_⟩
    simp only [linitV, hq]
  replace hfl : cnv (.int k) cl.vt = false := by simpa using hfl
  rw [convertTo_src (by rw [t2]; exact cnv_flt hfl)] at h3
  rcases hvt : cl.vt <;> simp only [hvt] at hok hfl <;> (try cases hok) <;> (try cases hfl) <;> (try exact (cnv_no hok hfl).elim)
  rw [hvt] at t2 ev2
  simp only [convertTo, t2, pure, StateT.pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  refine ⟨k2, exprP_of ((QR.vstore (σ := σ) hs.sane hc ha.dev hl ((QR.toKindC hs.sane hc t2 ev2).sameMap Same.settled)).mono
    (r' := qstore dm σ (.int k) false (fun m => .ok (.ptr p, m, {}))
      (settled (ptrConvRun dm (σ.fpAt dm e) (.int k) (some cl) fun m => qval dm σ m e)) (vasgn dm σ k))
    fun m _ x m' fp hx => ?_) |>.congr fun m => ?_⟩
  · rw [ptrConvRun_int _ (by rw [Option.map_some, hvt])] at hx
    exact vasgn_conv hs.sane hx
  · simp only [linitV, hq]

/-- `elabStoreV_ok` for a volatile object of pointer type, as `linitVP` says. -/
theorem elabStoreVP_ok {K : Nat} (hs : PSane dm) (hc : ctx.dm = dm)
    (ihE : ElabBelow dm σ ctx env K) {q : Quals} {u : CType} {e : Ast.Expr} {lv : Expr} {p : Pointer}
    {s1 s2 s3 s4 : Elab.St} {v0 v : EV} {val : Expr}
    (ha : PAgrees dm σ s1 ctx env) (hok : linitOk dm σ (.pointer q u) e = true)
    (hot : objTy σ.tags (.pointer q u) = true)
    (hl : QL dm ctx env lv fun m => .ok (.ptr p, m, {}))
    {n : Nat} (hn : n < K) (h1 : elabExpr n e s1 = .ok (v0, s2)) (h2 : rval v0 s2 = .ok (v, s3))
    (h3 : convertTo (.pointer q u) { v with src := some e } "initialization" s3 = .ok (val, s4)) :
    PKeeps s1 s4 ∧ EffP dm ctx env (.vstore (.pointer q u) lv val) fun m => linitVP dm σ m (.pointer q u) p e := by
  unfold linitOk at hok
  rcases hq : qty dm σ e with _ | cl <;> simp only [hq] at hok
  · cases hok
  have ev := ihE e n hn ha hq h1
  have nv := ev.rval_nv hs hc ha hq h2
  obtain ⟨k2, l2, f2, t2, ev2⟩ := ev.rval hs hc ha hq h2
  have hmap : (some cl).map Cl.vt = some cl.vt := rfl
  rcases hvt : cl.vt with _ | ka | _ | ⟨r', b⟩ | _ | _ | _ <;> simp only [hvt] at hok <;> (try cases hok) <;>
    rw [convertTo_src (by rw [t2, hvt]; rfl)] at h3
  · -- a null pointer constant (§6.3.2.3p3)
    rw [hvt] at t2 ev2 hmap
    obtain ⟨rfl, ev3⟩ := QR.nullConvert hs hc (ha.keep k2) t2 l2 f2 (NVOk.int nv t2) ev2 h3
    refine ⟨k2, exprP_of ((QR.vstoreP (σ := σ) hc hl (ev3.sameMap Same.settled)).mono
      (r' := qstore dm σ (.pointer q u) false (fun m => .ok (.ptr p, m, {}))
        (settled (ptrConvRun dm (σ.fpAt dm e) (.pointer q u) (some cl) fun m => qval dm σ m e))
        (vasgnP dm σ (.pointer q u)))
      fun m _ x m' fp hx => ⟨fp, ?_⟩) |>.congr fun m => ?_⟩
    · rw [ptrConvRun_nullc _ hmap] at hx
      have hv : ∀ m2 p2 v2, vasgnP dm σ (.pointer q u) m2 p2 (.ptr v2.toPtr) =
          vasgnP dm σ (.pointer q u) m2 p2 v2 := fun _ _ _ => by simp only [vasgnP, vseen, pstore, SV.toPtr_ptr]
      simpa [qstore_qmap, hv] using hx
    · simp only [linitVP, hq]
  · -- a pointer, converted as if by assignment (§6.5.16.1p1)
    rw [hvt] at t2 ev2
    obtain ⟨rfl, ev3⟩ := QR.ptrConvert hc hq (ha.keep k2) nv hvt t2 ev2 hok
      (fun h => nv_voidNull hs.sane ha.ice h1 h2 nv (by simpa using h)) (objTy_ptee' hot) h3
    refine ⟨k2, (exprP_of (QR.vstoreP (σ := σ) hc hl (ev3.same Same.settled))).congr fun m => ?_⟩
    simp only [linitVP, hq]

/-- `elabStoreV_ok` for a volatile object of floating type, as `linitVP` says. -/
theorem elabStoreVF_ok {K : Nat} (hs : PSane dm) (hc : ctx.dm = dm)
    (ihE : ElabBelow dm σ ctx env K) {k : FloatKind} {rk : IntKind} (hk : Elab.Fp.repr k = some rk) {e : Ast.Expr}
    {lv : Expr} {p : Pointer} {s1 s2 s3 s4 : Elab.St} {v0 v : EV} {val : Expr}
    (ha : PAgrees dm σ s1 ctx env) (hok : linitOk dm σ (.float k) e = true)
    (hl : QL dm ctx env lv fun m => .ok (.ptr p, m, {}))
    {n : Nat} (hn : n < K) (h1 : elabExpr n e s1 = .ok (v0, s2)) (h2 : rval v0 s2 = .ok (v, s3))
    (h3 : convertTo (.float k) { v with src := some e } "initialization" s3 = .ok (val, s4)) :
    PKeeps s1 s4 ∧ EffP dm ctx env (.vstore (.int rk) lv val) fun m => linitVP dm σ m (.float k) p e := by
  unfold linitOk at hok
  rcases hq : qty dm σ e with _ | cl <;> simp only [hq] at hok
  · cases hok
  have ev := ihE e n hn ha hq h1
  obtain ⟨k2, l2, f2, t2, ev2⟩ := ev.rval hs hc ha hq h2
  have hft : fltConv (.float k) cl.vt = true := by
    rcases hvt : cl.vt <;> simp only [hvt] at hok <;> first | rfl | cases hok
  obtain ⟨k5, q5⟩ := convertTo_fp hs hc (ha.keep k2) hq hft
    (show objTy σ.tags (.float k) = true by cases k <;> first | rfl | cases hk) t2 ev2 h3
  rw [hq] at q5
  refine ⟨k2.trans k5, (exprP_of (QR.vstoreF (σ := σ) hs hc hk hl (q5.same Same.settled))).congr fun m => ?_⟩
  simp only [linitVP, hq]

/-- The core statement `cs`, which has no label, does to the object `x`
of type `t` at `p` what reaching its declaration with the initializer
`i` does, as `linitD` says. -/
def InitP (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (cs : Stmt) (x : String)
    (t : CType) (p : Pointer) (i : Ast.Init) : Prop :=
  (∀ l, cs.hasLabel l = false) ∧ RunP dm ctx env cs fun m => linitD dm σ m x t p i

/-- The statement the elaborator gives for a declaration (`litSel`):
the initialization of the object, or nothing for that of a compound
literal (§6.2.4p6). -/
theorem InitP.selD {cs : Stmt} {x : String} {t : CType} {p : Pointer} {i : Ast.Init}
    (hl : ∀ l, cs.hasLabel l = false)
    (h : RunP dm ctx env cs fun m => if σ.volId x then
      match t, i with
      | .int k, .expr e => linitV dm σ m k p e
      | .pointer q u, .expr e => linitVP dm σ m (.pointer q u) p e
      | .float k, .expr e => linitVP dm σ m (.float k) p e
      | _, _ => .ok m
    else linitI dm σ m t p i) :
    InitP dm σ ctx env (litSel x cs .skip) x t p i := by
  unfold InitP litSel
  by_cases hx : isLitName x = true
  · simp only [hx, ↓reduceIte, linitD]
    refine ⟨fun _ => rfl, fun m hm m' h => ?_⟩
    cases h
    exact ⟨hm, 0, fun f _ => by rw [execStmt]; rfl⟩
  · simp only [hx, Bool.false_eq_true, ↓reduceIte, linitD]
    exact ⟨hl, h⟩

/-- `InitP.selD` for an object that is not volatile. -/
theorem InitP.sel {cs : Stmt} {x : String} {t : CType} {p : Pointer} {i : Ast.Init}
    (hv : σ.volId x = false) (hl : ∀ l, cs.hasLabel l = false)
    (h : RunP dm ctx env cs fun m => linitI dm σ m t p i) :
    InitP dm σ ctx env (litSel x cs .skip) x t p i :=
  InitP.selD hl (h.congr fun m => by simp [hv])

@[simp] theorem volId_bind {x : String} {t : CType} {c : Qual} {p : Pointer} :
    (σ.bind x (.obj t c p)).volId x = c.volatile := by simp [PEnv.volId, PEnv.bind]

theorem PKeeps.sel {x : String} {s s' : Elab.St} (h : PKeeps s s') : PKeeps s (litSel x s' s) := by
  unfold litSel; split
  · exact PKeeps.refl _
  · exact h

/-- A declaration without an initializer, then the block items `rest`:
the core makes the object indeterminate (§6.2.4p6), and runs the core
statement of `rest`, in which the identifier denotes the object
(§6.2.1p4). -/
theorem agreeL_items_decl {k : IntKind} {cu cr : Stmt} {l : Nat} {d : Ast.Decl} {x : String} {t : CType} {c : Qual} {p : Pointer}
    {rest : List Ast.BlockItem} (hd : ldecl (lsizeT dm σ) σ.stags σ.tds d = some (x, t, c, none))
    (hnl : ∀ l, cu.hasLabel l = false)
    (hi : RunP dm ctx env cu fun m => lundefB dm (σ.bind x (.obj t c p)) m p t)
    (h2 : AgreeLI dm (σ.bind x (.obj t c p)) ps k ctx env cr rest) :
    AgreeLI dm σ (p :: ps) k ctx env (.seq cu cr) (.decl l d :: rest) := by
  have hcat : ∀ l', (Stmt.seq cu cr).catches l' = hasLI dm σ (.named l') (.decl l d :: rest) := by
    intro l'
    have e2 := h2.lab (.named l') trivial
    simp only [Tgt.core] at e2
    simp only [Stmt.catches, Stmt.hasLabel, hasLI, e2, hnl, Bool.false_or, hasLI_ldecl hd p]; rfl
  refine AgreeLI.ofC (fun m tg r hm hr hk hf => ?_) (fun l h => (hcat l) ▸ h)
    (fun tg hk => by
      simp [Stmt.hasLabel, hasLI, h2.lab tg hk, hnl, hasLI_ldecl hd p]; rfl) ?_
    (fun hK m n m' hm hh => by
      cases hh with
      | fwd _ => simp [ldecl_nil] at hd
      | assertD _ => simp [ldecl] at hd
      | tagDef _ _ => simp [ldecl_su] at hd
      | alignD ha _ => rw [lalignD_ldecl ha] at hd; cases hd
      | enumD _ _ => simp [ldecl_nil] at hd
      | tdefD ht _ => simp [ldecl_ltdef ht] at hd
      | statD ht _ => simp [ldecl_lstatItem ht] at hd
      | extD ht _ => simp [ldecl_lextItem ht] at hd
      | declI hd' _ _ => simp [hd] at hd'
      | decl hd' hu hb =>
        rw [hd] at hd'
        simp only [Option.some.injEq, Prod.mk.injEq] at hd'
        obtain ⟨rfl, rfl, rfl, -⟩ := hd'
        obtain ⟨hs1, N, hN⟩ := hi m hm _ hu
        exact .right (hN N (Nat.le_refl _)) (h2.loop hK _ _ _ hs1 hb))
  · have hc' : ∀ l' m1, r = .jump (.goto l') m1 → hasLI dm σ (.named l') (.decl l d :: rest) = true →
        (Stmt.seq cu cr).catches l' = true := fun l' _ _ h => (hcat l').trans h
    cases hr with
    | fwd _ => simp [ldecl_nil] at hd
    | assertD _ => simp [ldecl] at hd
    | tagDef _ _ => simp [ldecl_su] at hd
    | alignD ha _ => rw [lalignD_ldecl ha] at hd; cases hd
    | enumD _ _ => simp [ldecl_nil] at hd
    | tdefD ht _ => simp [ldecl_ltdef ht] at hd
    | statD ht _ => simp [ldecl_lstatItem ht] at hd
    | extD ht _ => simp [ldecl_lextItem ht] at hd
    | decl hd' hu hb =>
      rw [hd] at hd'
      simp only [Option.some.injEq, Prod.mk.injEq] at hd'
      obtain ⟨rfl, rfl, rfl, -⟩ := hd'
      obtain ⟨hs1, N, hN⟩ := hi m hm _ hu
      obtain ⟨hr, g2, e2⟩ := h2.fwd _ none r hs1 hb trivial hf
      refine ⟨hr, hc', N + g2 + 1, fun f hfg => ?_⟩
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rw [Option.map_none, exec_seqG, hN f' (by omega)]
      simp only [Option.map_none] at e2
      dsimp only
      rw [exec_upL e2 hf (by omega)]
    | declErr _ _ => rw [lofErr_bad] at hf; cases hf
    | declI hd' _ _ => simp [hd] at hd'
    | declIErr hd' _ => simp [hd] at hd'
    | declL hd' hb =>
      rw [hd] at hd'
      simp only [Option.some.injEq, Prod.mk.injEq] at hd'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hd'
      obtain ⟨hr, g2, e2⟩ := h2.fwd _ _ r hm hb hk hf
      refine ⟨hr, hc', g2, fun f hfg => ?_⟩
      rw [Option.map_some, exec_seqLG]
      simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      simp only [Option.map_some] at e2
      rw [exec_upL e2 hf hfg]
  · intro v h
    simp only [Stmt.hasLabel, hnl, Bool.false_or] at h
    exact h2.caseIn v h

/-- A declaration without an initializer, then block items whose core
statement is `.skip`. -/
theorem agreeL_items_decl1 {k : IntKind} {cu : Stmt} {l : Nat} {d : Ast.Decl} {x : String} {t : CType} {c : Qual} {p : Pointer}
    {rest : List Ast.BlockItem} (hd : ldecl (lsizeT dm σ) σ.stags σ.tds d = some (x, t, c, none))
    (hnl : ∀ l, cu.hasLabel l = false)
    (hi : RunP dm ctx env cu fun m => lundefB dm (σ.bind x (.obj t c p)) m p t)
    (h2 : AgreeLI dm (σ.bind x (.obj t c p)) ps k ctx env .skip rest) :
    AgreeLI dm σ (p :: ps) k ctx env cu (.decl l d :: rest) := by
  refine AgreeLI.ofN (fun m tg r hm hr hk hf => ?_)
    (fun tg hk => by
      simp only [hnl, hasLI, hasLI_ldecl hd p]; exact (h2.skipLab tg hk).symm)
    (fun _ h => by simp [hnl] at h)
    (fun hK m n m' hm hh => by
      cases hh with
      | fwd _ => simp [ldecl_nil] at hd
      | assertD _ => simp [ldecl] at hd
      | tagDef _ _ => simp [ldecl_su] at hd
      | alignD ha _ => rw [lalignD_ldecl ha] at hd; cases hd
      | enumD _ _ => simp [ldecl_nil] at hd
      | tdefD ht _ => simp [ldecl_ltdef ht] at hd
      | statD ht _ => simp [ldecl_lstatItem ht] at hd
      | extD ht _ => simp [ldecl_lextItem ht] at hd
      | declI hd' _ _ => simp [hd] at hd'
      | decl hd' hu hb =>
        rw [hd] at hd'
        simp only [Option.some.injEq, Prod.mk.injEq] at hd'
        obtain ⟨rfl, rfl, rfl, -⟩ := hd'
        obtain ⟨hs1, N, hN⟩ := hi m hm _ hu
        cases h2.loop hK _ _ _ hs1 hb)
  cases hr with
  | fwd _ => simp [ldecl_nil] at hd
  | assertD _ => simp [ldecl] at hd
  | tagDef _ _ => simp [ldecl_su] at hd
  | alignD ha _ => rw [lalignD_ldecl ha] at hd; cases hd
  | enumD _ _ => simp [ldecl_nil] at hd
  | tdefD ht _ => simp [ldecl_ltdef ht] at hd
  | statD ht _ => simp [ldecl_lstatItem ht] at hd
  | extD ht _ => simp [ldecl_lextItem ht] at hd
  | decl hd' hu hb =>
    rw [hd] at hd'
    simp only [Option.some.injEq, Prod.mk.injEq] at hd'
    obtain ⟨rfl, rfl, rfl, -⟩ := hd'
    obtain ⟨hs1, N, hN⟩ := hi m hm _ hu
    obtain ⟨-, rfl⟩ := h2.skipRun hs1 hb trivial hf
    exact ⟨hs1, escI_ok, N + 1, by rw [Option.map_none, hN N (Nat.le_refl _)]; rfl⟩
  | declErr _ _ => rw [lofErr_bad] at hf; cases hf
  | declI hd' _ _ => simp [hd] at hd'
  | declIErr hd' _ => simp [hd] at hd'
  | declL hd' hb =>
    rw [hd] at hd'
    simp only [Option.some.injEq, Prod.mk.injEq] at hd'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hd'
    cases (h2.skipRun hm hb hk hf).1

/-- A declaration with an initializer, then the block items `rest`: the
core initializes the object (§6.2.4p6, §6.7.9p11), and runs the core
statement of `rest`. -/
theorem agreeL_items_init {k : IntKind} {cr : Stmt} {cs : Stmt}
    {l : Nat} {d : Ast.Decl} {x : String} {t : CType} {c : Qual} {i : Ast.Init} {p : Pointer}
    {rest : List Ast.BlockItem} (hd : ldecl (lsizeT dm σ) σ.stags σ.tds d = some (x, t, c, some i))
    (hi : InitP dm (σ.bind x (.obj t c p)) ctx env cs x (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) p i)
    (h2 : AgreeLI dm (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) c p)) ps k ctx env cr rest) :
    AgreeLI dm σ (p :: ps) k ctx env (.seq cs cr) (.decl l d :: rest) := by
  obtain ⟨hnl, hi⟩ := hi
  have hcat : ∀ l', (Stmt.seq cs cr).catches l' = hasLI dm σ (.named l') (.decl l d :: rest) := by
    intro l'
    have e2 := h2.lab (.named l') trivial
    simp only [Tgt.core] at e2
    simp only [Stmt.catches, Stmt.hasLabel, hasLI, e2, hnl, Bool.false_or, hasLI_ldecl hd p]
  refine AgreeLI.ofC (fun m tg r hm hr hk hf => ?_) (fun l h => (hcat l) ▸ h)
    (fun tg hk => by
      simp [Stmt.hasLabel, hasLI, h2.lab tg hk, hnl, hasLI_ldecl hd p]) ?_
    (fun hK m n m' hm hh => by
      cases hh with
      | fwd _ => simp [ldecl_nil] at hd
      | assertD _ => simp [ldecl] at hd
      | tagDef _ _ => simp [ldecl_su] at hd
      | alignD ha _ => rw [lalignD_ldecl ha] at hd; cases hd
      | enumD _ _ => simp [ldecl_nil] at hd
      | tdefD ht _ => simp [ldecl_ltdef ht] at hd
      | statD ht _ => simp [ldecl_lstatItem ht] at hd
      | extD ht _ => simp [ldecl_lextItem ht] at hd
      | decl hd' _ _ => simp [hd] at hd'
      | declI hd' hu hb =>
        rw [hd] at hd'
        simp only [Option.some.injEq, Prod.mk.injEq] at hd'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hd'
        obtain ⟨hs1, N, hN⟩ := hi m hm _ hu
        exact .right (hN N (Nat.le_refl _)) (h2.loop hK _ _ _ hs1 hb))
  · have hc' : ∀ l' m1, r = .jump (.goto l') m1 → hasLI dm σ (.named l') (.decl l d :: rest) = true →
        (Stmt.seq cs cr).catches l' = true := fun l' _ _ h => (hcat l').trans h
    cases hr with
    | fwd _ => simp [ldecl_nil] at hd
    | assertD _ => simp [ldecl] at hd
    | tagDef _ _ => simp [ldecl_su] at hd
    | alignD ha _ => rw [lalignD_ldecl ha] at hd; cases hd
    | enumD _ _ => simp [ldecl_nil] at hd
    | tdefD ht _ => simp [ldecl_ltdef ht] at hd
    | statD ht _ => simp [ldecl_lstatItem ht] at hd
    | extD ht _ => simp [ldecl_lextItem ht] at hd
    | decl hd' _ _ => simp [hd] at hd'
    | declErr hd' _ => simp [hd] at hd'
    | declI hd' hu hb =>
      rw [hd] at hd'
      simp only [Option.some.injEq, Prod.mk.injEq] at hd'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hd'
      obtain ⟨hs1, N, hN⟩ := hi m hm _ hu
      obtain ⟨hr, g2, e2⟩ := h2.fwd _ none r hs1 hb trivial hf
      refine ⟨hr, hc', N + g2 + 1, fun f hfg => ?_⟩
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rw [Option.map_none, exec_seqG, hN f' (by omega)]
      simp only [Option.map_none] at e2
      dsimp only
      rw [exec_upL e2 hf (by omega)]
    | declIErr _ _ => rw [lofErr_bad] at hf; cases hf
    | declL hd' hb =>
      rw [hd] at hd'
      simp only [Option.some.injEq, Prod.mk.injEq] at hd'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hd'
      obtain ⟨hr, g2, e2⟩ := h2.fwd _ _ r hm hb hk hf
      refine ⟨hr, hc', g2, fun f hfg => ?_⟩
      rw [Option.map_some, exec_seqLG]
      simp only [hnl, Bool.false_eq_true, ↓reduceIte]
      simp only [Option.map_some] at e2
      rw [exec_upL e2 hf hfg]
  · intro v h
    simp only [Stmt.hasLabel, hnl, Bool.false_or] at h
    exact h2.caseIn v h

/-- A declaration with an initializer, the last block item. -/
theorem agreeL_items_init1 {k : IntKind} {cs : Stmt}
    {l : Nat} {d : Ast.Decl} {x : String} {t : CType} {c : Qual} {i : Ast.Init} {p : Pointer}
    {rest : List Ast.BlockItem}
    (hd : ldecl (lsizeT dm σ) σ.stags σ.tds d = some (x, t, c, some i))
    (hi : InitP dm (σ.bind x (.obj t c p)) ctx env cs x (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) p i)
    (h2 : AgreeLI dm (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) c p)) ps k ctx env .skip rest) :
    AgreeLI dm σ (p :: ps) k ctx env cs (.decl l d :: rest) := by
  obtain ⟨hnl, hi⟩ := hi
  refine AgreeLI.ofN (fun m tg r hm hr hk hf => ?_)
    (fun tg hk => by
      simp [hnl, hasLI, h2.skipLab tg hk, hasLI_ldecl hd p])
    (fun _ h => by simp [hnl] at h)
    (fun hK m n m' hm hh => by
      cases hh with
      | fwd _ => simp [ldecl_nil] at hd
      | assertD _ => simp [ldecl] at hd
      | tagDef _ _ => simp [ldecl_su] at hd
      | alignD ha _ => rw [lalignD_ldecl ha] at hd; cases hd
      | enumD _ _ => simp [ldecl_nil] at hd
      | tdefD ht _ => simp [ldecl_ltdef ht] at hd
      | statD ht _ => simp [ldecl_lstatItem ht] at hd
      | extD ht _ => simp [ldecl_lextItem ht] at hd
      | decl hd' _ _ => simp [hd] at hd'
      | declI hd' hu hb =>
        rw [hd] at hd'
        simp only [Option.some.injEq, Prod.mk.injEq] at hd'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hd'
        obtain ⟨hs1, N, hN⟩ := hi m hm _ hu
        cases h2.loop hK _ _ _ hs1 hb)
  cases hr with
  | fwd _ => simp [ldecl_nil] at hd
  | assertD _ => simp [ldecl] at hd
  | tagDef _ _ => simp [ldecl_su] at hd
  | alignD ha _ => rw [lalignD_ldecl ha] at hd; cases hd
  | enumD _ _ => simp [ldecl_nil] at hd
  | tdefD ht _ => simp [ldecl_ltdef ht] at hd
  | statD ht _ => simp [ldecl_lstatItem ht] at hd
  | extD ht _ => simp [ldecl_lextItem ht] at hd
  | decl hd' _ _ => simp [hd] at hd'
  | declErr hd' _ => simp [hd] at hd'
  | declI hd' hu hb =>
    rw [hd] at hd'
    simp only [Option.some.injEq, Prod.mk.injEq] at hd'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hd'
    obtain ⟨hs1, N, hN⟩ := hi m hm _ hu
    obtain ⟨-, rfl⟩ := h2.skipRun hs1 hb trivial hf
    exact ⟨hs1, escI_ok, N + 1, by rw [Option.map_none, hN N (Nat.le_refl _)]; rfl⟩
  | declIErr _ _ => rw [lofErr_bad] at hf; cases hf
  | declL hd' hb =>
    rw [hd] at hd'
    simp only [Option.some.injEq, Prod.mk.injEq] at hd'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hd'
    cases (h2.skipRun hm hb hk hf).1

theorem lkill_bad {ps : List Pointer} {r : LRes} (h : (lkill ps r).bad = false) : r.bad = false := by
  rcases r with ⟨o, m⟩ | ⟨j, m⟩ | u | _ | _ | _ <;> first | rfl | exact h

theorem smallL_lkill {ps : List Pointer} {r : LRes} (h : SmallL dm ctx r) : SmallL dm ctx (lkill ps r) := by
  rcases r with ⟨o, m⟩ | ⟨j, m⟩ | u | _ | _ | _
  · exact Small.killAll h ps
  · exact Small.killAll h ps
  all_goals trivial

theorem esc_lkill {items : List Ast.BlockItem} {ps : List Pointer} {r : LRes} (h : EscI dm items r) :
    Esc dm (.compound items) (lkill ps r) := by
  intro l m he ec
  rcases r with ⟨o, m'⟩ | ⟨j, m'⟩ | u | _ | _ | _ <;> simp only [lkill, reduceCtorEq] at he
  simp only [LRes.jump.injEq] at he
  obtain ⟨rfl, -⟩ := he
  exact h l m' rfl ec.enter

/-- The result of the core interpreter for a block, after the lifetimes
of its objects end (§6.2.4p6). -/
theorem lcoreOut_lkill {ids : List AllocId} {ps : List Pointer} (hk : KillsAs ids ps) {r : LRes}
    (hr : r.bad = false) :
    (match lcoreOut r with
      | .error e => .error e
      | .ok (o, m2) => .ok (o, ids.foldl Mem.kill m2)) = lcoreOut (lkill ps r) := by
  rcases r with ⟨o, m⟩ | ⟨j, m⟩ | u | _ | _ | _
  · cases o <;> simp [lcoreOut, lkill, hk m]
  · rcases j with (_ | ⟨_, _⟩) | _ <;> simp [lcoreOut, lkill, hk m]
  · rfl
  · cases hr
  · cases hr
  · cases hr

/-- A block with objects: the core allocates them, runs the core
statement of its block items with the identifiers of the declarations
denoting them, and ends their lifetimes (§6.2.4p2, p6). -/
theorem agreeL_blockD (hcd : ctx.dm = dm) {k : IntKind}
    {D : List (Ident × CType)} {body : Stmt} {items : List Ast.BlockItem}
    (hct : TExt (tagsI dm σ.enter items).tags ctx.tenv)
    (hD : D.map (·.2) = blockTys dm σ.enter items)
    (hsz : ∀ t ∈ blockTys dm σ.enter items, ∀ sz a,
      sizeAlign dm (tagsI dm σ.enter items).tags t = some (sz, a) →
      0 < sz ∧ (sz : Int) ≤ dm.maxValue (pdKind dm))
    (h : ∀ ps : List Pointer, ps.length = D.length →
      AgreeLI dm σ.enter ps k ctx (benv D ps env) body items) :
    AgreeL dm σ k ctx env (.block D body) (.compound items) := by
  have h0 := h (D.map fun _ => default) (by simp)
  refine AgreeL.ofN (fun m tg r hm hr hk hf => ?_) (fun tg hk => by
      simp only [Stmt.hasLabel, hasL]; exact h0.lab tg hk) (fun v hv => h0.caseIn v hv)
    (fun hK m n m' hm hh => by
      cases hh with
      | block ha h' =>
        rw [← hD] at ha
        obtain ⟨ids, h1, -, hl⟩ := allocFold_some hcd hct D env [] m _ _ ha
        have hm1 := Small.ofLalloc _ hm (by rw [hD]; exact hsz) ha
        refine .block (env1 := benv D _ env) (ids := ids ++ []) ?_ ((h _ hl).loop hK _ _ _ hm1 h')
        rw [allocObjects_eq]
        unfold act
        rw [h1])
  have go : ∀ {m1 ps r}, lalloc dm (tagsI dm σ.enter items).tags m (blockTys dm σ.enter items) = some (m1, ps) →
      LItemsRun dm σ.enter ps m1 items tg r → (lkill ps r).bad = false →
      SmallL dm ctx (lkill ps r) ∧ Esc dm (.compound items) (lkill ps r) ∧
        ∃ f, execStmt ctx env f (.block D body) (tg.map Tgt.core) m = lcoreOut (lkill ps r) := by
    intro m1 ps r ha h' hf
    have hf' := lkill_bad hf
    rw [← hD] at ha
    obtain ⟨ids, h1, hk', hl⟩ := allocFold_some hcd hct D env [] m _ _ ha
    have hm1 := Small.ofLalloc _ hm (by rw [hD]; exact hsz) ha
    obtain ⟨a, g, e⟩ := (h ps hl).fwd _ _ _ hm1 h' hk hf'
    refine ⟨smallL_lkill a, esc_lkill h'.esc, g + 1, ?_⟩
    rw [exec_block, allocObjects_eq, h1]
    simp only [List.append_nil]
    rw [e]; exact lcoreOut_lkill hk' hf'
  cases hr with
  | block ha h' => exact go ha h' hf
  | blockOom _ => cases hf
  | blockL ha h' => exact go ha h' hf

/-! ## Labels -/

theorem named_eq (l : Ident) (t : Tgt) : (Label.named l == t.core) = (t == .named l) := by
  cases t with
  | named l' =>
    simp only [Tgt.core]
    by_cases h : l = l'
    · subst h; simp
    · have h' : l' ≠ l := fun e => h e.symm
      rw [beq_eq_false_iff_ne.2 (by simpa using h), beq_eq_false_iff_ne.2 (by simpa using h')]
  | _ => rfl

theorem agreeL_labeled {k : IntKind} {l : Ident} {cs : Stmt} {st : Ast.Stmt}
    (h : AgreeL dm σ k ctx env cs st) :
    AgreeL dm σ k ctx env (.labeled (.named l) cs) (.labeled l st) := by
  have hcat : ∀ {r : LRes}, Esc dm st r → ∀ l' m1, r = .jump (.goto l') m1 →
      hasL dm σ (.named l') (.labeled l st) = true →
      (Stmt.labeled (.named l) cs).catches l' = true := by
    intro r he l' m1 hr hl
    simp only [hasL, he l' m1 hr, Bool.or_false] at hl
    simp only [Stmt.catches]
    simp only [beq_iff_eq, Tgt.named.injEq] at hl
    subst hl; simp
  refine AgreeL.ofC (fun m g r hm hr hk hf => ?_) ?_
    (fun t hk => by simp only [Stmt.hasLabel, hasL, h.lab t hk, named_eq]) ?_
    (fun hK m n m' hm hh => by cases hh with | labeled h' => exact .labeled (h.loop hK _ _ _ hm h'))
  · cases hr with
    | labeled h' =>
      obtain ⟨hr, g, hg⟩ := h.fwdN hm h' hf
      refine ⟨hr, hcat h'.esc, g, fun f hfg => ?_⟩
      rw [Option.map_none, exec_labeledG]
      dsimp only
      rw [exec_upL hg hf hfg]
    | labeledHit h' =>
      obtain ⟨hr, g, hg⟩ := h.fwdN hm h' hf
      refine ⟨hr, hcat h'.esc, g, fun f hfg => ?_⟩
      rw [Option.map_some, exec_labeledG]
      simp only [Tgt.core, beq_self_eq_true, ↓reduceIte]
      rw [exec_upL hg hf hfg]
    | @labeledL _ _ _ _ g' _ hne h' =>
      obtain ⟨hr, g, hg⟩ := h.fwdS hm h' hk hf
      refine ⟨hr, hcat h'.esc, g, fun f hfg => ?_⟩
      rw [Option.map_some, exec_labeledG]
      simp only [named_eq, beq_iff_eq, hne, ↓reduceIte]
      rw [exec_upL hg hf hfg]
  · intro l' hl
    simp only [Stmt.catches, beq_iff_eq, Label.named.injEq] at hl
    subst hl
    simp [hasL]
  · intro v hv
    simp only [Stmt.hasLabel, Bool.or_eq_true] at hv
    rcases hv with hv | hv
    · simp at hv
    · exact h.caseIn v hv

theorem hit_eq {k : IntKind} {e : Ast.Expr} {w : Int} (hw : caseVal dm σ.ecs e = some w) {g : Tgt}
    (hk : TgtOk k (some g)) : (Label.caseOf (dm.convert k w) == g.core) = hitCase dm σ.ecs e g := by
  cases g with
  | case k' v =>
    simp only [TgtOk] at hk
    subst hk
    simp only [hitCase, hw, Tgt.core, Option.any_some]
    cases h : (dm.convert k' w == v)
    · simp only [beq_eq_false_iff_ne, ne_eq, Label.caseOf.injEq] at h ⊢; exact h
    · simp only [beq_iff_eq, Label.caseOf.injEq] at h ⊢; exact h
  | dflt => rfl
  | named _ => rfl

/-- A `case` or `default` label catches no `goto`. -/
theorem labeled_nc {f : Nat} {l : Label} {cs : Stmt} (hl : ∀ l', l ≠ .named l')
    (x : Except Stop (Outcome × Mem)) : postG ctx env f (.labeled l cs) x = x :=
  postG_nc fun l' _ _ => by
    simp only [Stmt.catches, beq_eq_false_iff_ne, ne_eq]
    exact hl l'

theorem agreeL_case {k : IntKind} {e : Ast.Expr} {w : Int} {cs : Stmt} {st : Ast.Stmt}
    (hw : caseVal dm σ.ecs e = some w) (hin : dm.inRange k (dm.convert k w))
    (h : AgreeL dm σ k ctx env cs st) :
    AgreeL dm σ k ctx env (.labeled (.caseOf (dm.convert k w)) cs) (.case e st) := by
  have hesc : ∀ {r : LRes}, Esc dm st r → Esc dm (.case e st) r := fun he l' m1 hr ec => by
    simp only [hasL, hitCase, he l' m1 hr ec, Bool.or_false]
  have hnc : ∀ f x, postG ctx env f (.labeled (.caseOf (dm.convert k w)) cs) x = x :=
    fun _ x => labeled_nc (fun _ h => by cases h) x
  refine AgreeL.ofN (fun m t r hm hr hk hf => ?_)
    (fun t hk => by simp only [Stmt.hasLabel, hasL, hit_eq hw hk, h.lab t hk]) ?_
  · cases hr with
    | case h' =>
      obtain ⟨hr, g, hg⟩ := h.fwdN hm h' hf
      refine ⟨hr, hesc h'.esc, g + 1, ?_⟩
      rw [Option.map_none, exec_labeledG, hnc]
      exact hg
    | @caseHit _ _ _ _ g _ hh h' =>
      obtain ⟨hr, f, hg⟩ := h.fwdN hm h' hf
      refine ⟨hr, hesc h'.esc, f + 1, ?_⟩
      rw [Option.map_some, exec_labeledG, hnc]
      simp only [hit_eq hw hk, hh, ↓reduceIte]
      exact hg
    | @caseL _ _ _ _ g _ hh h' =>
      obtain ⟨hr, f, hg⟩ := h.fwdS hm h' hk hf
      refine ⟨hr, hesc h'.esc, f + 1, ?_⟩
      rw [Option.map_some, exec_labeledG, hnc]
      simp only [hit_eq hw hk, hh, Bool.false_eq_true, ↓reduceIte]
      exact hg
  · intro v hv
    simp only [Stmt.hasLabel, Bool.or_eq_true, beq_iff_eq, Label.caseOf.injEq] at hv
    rcases hv with rfl | hv
    · exact hin
    · exact h.caseIn v hv

theorem dflt_eq (g : Tgt) : (Label.defaultCase == g.core) = (g == .dflt) := by
  cases g <;> rfl

theorem agreeL_default {k : IntKind} {cs : Stmt} {st : Ast.Stmt}
    (h : AgreeL dm σ k ctx env cs st) :
    AgreeL dm σ k ctx env (.labeled .defaultCase cs) (.default st) := by
  have hesc : ∀ {r : LRes}, Esc dm st r → Esc dm (.default st) r := fun he l' m1 hr ec => by
    simp only [hasL, he l' m1 hr ec, Bool.or_false]; rfl
  have hnc : ∀ f x, postG ctx env f (.labeled .defaultCase cs) x = x :=
    fun _ x => labeled_nc (fun _ h => by cases h) x
  refine AgreeL.ofN (fun m t r hm hr hk hf => ?_)
    (fun t hk => by simp only [Stmt.hasLabel, hasL, dflt_eq, h.lab t hk]) ?_
  · cases hr with
    | default h' =>
      obtain ⟨hr, g, hg⟩ := h.fwdN hm h' hf
      refine ⟨hr, hesc h'.esc, g + 1, ?_⟩
      rw [Option.map_none, exec_labeledG, hnc]
      exact hg
    | defaultHit h' =>
      obtain ⟨hr, f, hg⟩ := h.fwdN hm h' hf
      refine ⟨hr, hesc h'.esc, f + 1, ?_⟩
      rw [Option.map_some, exec_labeledG, hnc]
      exact hg
    | @defaultL _ _ _ g _ hne h' =>
      obtain ⟨hr, f, hg⟩ := h.fwdS hm h' hk hf
      refine ⟨hr, hesc h'.esc, f + 1, ?_⟩
      rw [Option.map_some, exec_labeledG, hnc]
      simp only [dflt_eq, beq_iff_eq, hne, ↓reduceIte]
      exact hg
  · intro v hv
    simp only [Stmt.hasLabel, Bool.or_eq_true] at hv
    rcases hv with hv | hv
    · simp at hv
    · exact h.caseIn v hv

/-! ## Loops -/

set_option maxHeartbeats 1000000 in
theorem while_fwdL {k : IntKind} {ce : Expr} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondP dm σ ctx env (some ce) (some c)) (hb : AgreeL dm σ k ctx env cb b) :
    ∀ {m st t r}, LExec dm σ m st t r → st = .while c b → t = none → Small dm ctx m →
      r.bad = false → SmallL dm ctx r ∧ Esc dm (.while c b) r ∧
        ∃ f, execStmt ctx env f (.while ce cb) none m = lcoreOut r
  | m, _, _, _, .whileF hv, rfl, rfl => fun hm _ => by
    obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
    have hcc := hN N (Nat.le_refl _)
    refine ⟨hsm, esc_ok, N + 1, ?_⟩
    rw [exec_whileN, hcc]
    rfl
  | m, _, _, _, .whileErr hv, rfl, rfl => fun _ hf => by rw [lofErr_bad] at hf; cases hf
  | m, _, _, _, .whileBrk (x := x) hv hx hbody, rfl, rfl => fun hm _ => by
    obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
    obtain ⟨hr, g, hg⟩ := hb.fwdN hsm hbody rfl
    have hcc := hN (max N g) (Nat.le_max_left _ _)
    refine ⟨hr, esc_ok, max N g + 1, ?_⟩
    rw [exec_whileN, hcc]
    simp only [show (x != 0) = true by simpa using hx]
    rw [exec_upL hg rfl (Nat.le_max_right _ _)]
    rfl
  | m, _, _, r, .whileBodyErr (x := x) hv hx hbody hfl, rfl, rfl => fun hm hf => by
    obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
    obtain ⟨hr, g, hg⟩ := hb.fwdN hsm hbody hf
    have hcc := hN (max N g) (Nat.le_max_left _ _)
    refine ⟨hr, fun l m' e ec => by simp only [hasL]; exact hbody.esc l m' e ec, max N g + 1, ?_⟩
    rw [exec_whileN, hcc]
    simp only [show (x != 0) = true by simpa using hx]
    rw [exec_upL hg hf (Nat.le_max_right _ _)]
    exact loop_jump hfl hf _ _ _
  | m, _, _, r, .whileNext (x := x) (o := o) hv hx hbody ho hrest, rfl, rfl => fun hm hf => by
    obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
    obtain ⟨hs2, g, hg⟩ := hb.fwdN hsm hbody rfl
    obtain ⟨hr, hes, w, hw⟩ := while_fwdL hc hb hrest rfl rfl hs2 hf
    have hcc := hN (max N (max g w)) (by omega)
    refine ⟨hr, hes, max N (max g w) + 1, ?_⟩
    rw [exec_whileN, hcc]
    simp only [show (x != 0) = true by simpa using hx]
    rw [exec_upL hg rfl (by omega)]
    cases o with
    | normal => exact exec_upL hw hf (by omega)
    | cont => exact exec_upL hw hf (by omega)
    | brk => exact absurd rfl ho
  | _, _, _, _, .null, h1, h2
  | _, _, _, _, .expr _, h1, h2
  | _, _, _, _, .exprErr _, h1, h2
  | _, _, _, _, .ifThenT _ _ _, h1, h2
  | _, _, _, _, .ifThenF _, h1, h2
  | _, _, _, _, .ifThenErr _, h1, h2
  | _, _, _, _, .ifElseT _ _ _, h1, h2
  | _, _, _, _, .ifElseF _ _, h1, h2
  | _, _, _, _, .ifElseErr _, h1, h2
  | _, _, _, _, .doBrk _, h1, h2
  | _, _, _, _, .doBodyErr _ _, h1, h2
  | _, _, _, _, .doF _ _ _, h1, h2
  | _, _, _, _, .doCondErr _ _ _, h1, h2
  | _, _, _, _, .doNext _ _ _ _ _, h1, h2
  | _, _, _, _, .forInit _ _, h1, h2
  | _, _, _, _, .forInitErr _, h1, h2
  | _, _, _, _, .forF _, h1, h2
  | _, _, _, _, .forCondErr _, h1, h2
  | _, _, _, _, .forBrk _ _ _, h1, h2
  | _, _, _, _, .forBodyErr _ _ _ _, h1, h2
  | _, _, _, _, .forStepErr _ _ _ _ _, h1, h2
  | _, _, _, _, .forNext _ _ _ _ _ _, h1, h2
  | _, _, _, _, .brk, h1, h2
  | _, _, _, _, .cont, h1, h2
  | _, _, _, _, .goto, h1, h2
  | _, _, _, _, .ret, h1, h2
  | _, _, _, _, .block _ _, h1, h2
  | _, _, _, _, .blockOom _, h1, h2
  | _, _, _, _, .forDecl _, h1, h2
  | _, _, _, _, .labeled _, h1, h2
  | _, _, _, _, .case _, h1, h2
  | _, _, _, _, .default _, h1, h2
  | _, _, _, _, .switchErr _, h1, h2
  | _, _, _, _, .switchNone _ _ _ _, h1, h2
  | _, _, _, _, .switchCase _ _ _ _, h1, h2
  | _, _, _, _, .switchDflt _ _ _ _ _, h1, h2
  | _, _, _, _, .labeledHit _, h1, h2
  | _, _, _, _, .labeledL _ _, h1, h2
  | _, _, _, _, .switchL _, h1, h2
  | _, _, _, _, .caseHit _ _, h1, h2
  | _, _, _, _, .caseL _ _, h1, h2
  | _, _, _, _, .defaultHit _, h1, h2
  | _, _, _, _, .defaultL _ _, h1, h2
  | _, _, _, _, .blockL _ _, h1, h2
  | _, _, _, _, .ifThenL _ _, h1, h2
  | _, _, _, _, .ifElseL1 _ _, h1, h2
  | _, _, _, _, .ifElseL2 _ _, h1, h2
  | _, _, _, _, .whileLBrk _, h1, h2
  | _, _, _, _, .whileLErr _ _, h1, h2
  | _, _, _, _, .whileLNext _ _ _, h1, h2
  | _, _, _, _, .doLBrk _, h1, h2
  | _, _, _, _, .doLErr _ _, h1, h2
  | _, _, _, _, .doLF _ _ _, h1, h2
  | _, _, _, _, .doLCondErr _ _ _, h1, h2
  | _, _, _, _, .doLNext _ _ _ _ _, h1, h2
  | _, _, _, _, .forInitL _, h1, h2
  | _, _, _, _, .forLBrk _, h1, h2
  | _, _, _, _, .forLErr _ _, h1, h2
  | _, _, _, _, .forLStepErr _ _ _, h1, h2
  | _, _, _, _, .forLNext _ _ _ _, h1, h2 => by first | (cases h1 <;> done) | cases h2

theorem agreeL_while {k : IntKind} {ce : Expr} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondP dm σ ctx env (some ce) (some c)) (hb : AgreeL dm σ k ctx env cb b) :
    AgreeL dm σ k ctx env (.while ce cb) (.while c b) := by
  refine AgreeL.ofN (fun m t r hm hr hk hf => ?_)
    (fun t hk => by simp only [Stmt.hasLabel, hasL, hb.lab t hk])
    (fun v hv => by simp only [Stmt.hasLabel] at hv; exact hb.caseIn v hv)
    (fun hK m n m' hm h => by cases h with | «while» h => exact .while (h.core hc (fun m hm m' h => by
      cases h; exact ⟨hm, 0, fun _ _ => rfl⟩) hb hm))
  cases t with
  | none => exact while_fwdL hc hb hr rfl rfl hm hf
  | some g =>
    cases hr with
    | whileLBrk h =>
      obtain ⟨hr, f, hg⟩ := hb.fwdS hm h hk rfl
      refine ⟨hr, esc_ok, f + 1, ?_⟩
      simp only [Option.map_some]
      rw [exec_whileLG, hg]
      rfl
    | whileLErr h hfl =>
      obtain ⟨hr, f, hg⟩ := hb.fwdS hm h hk hf
      refine ⟨hr, fun l m' e ec => by simp only [hasL]; exact h.esc l m' e ec, f + 1, ?_⟩
      simp only [Option.map_some]
      rw [exec_whileLG, hg]
      exact loop_jump hfl hf _ _ _
    | @whileLNext _ _ _ _ _ o _ _ h ho hrest =>
      obtain ⟨hs2, g1, hg⟩ := hb.fwdS hm h hk rfl
      obtain ⟨hr, hes, w, hw'⟩ := while_fwdL hc hb hrest rfl rfl hs2 hf
      refine ⟨hr, hes, max g1 w + 1, ?_⟩
      simp only [Option.map_some]
      rw [exec_whileLG, exec_upL hg rfl (Nat.le_max_left _ _)]
      cases o with
      | normal => exact exec_upL hw' hf (Nat.le_max_right _ _)
      | cont => exact exec_upL hw' hf (Nat.le_max_right _ _)
      | brk => exact absurd rfl ho

set_option maxHeartbeats 1000000 in
theorem do_fwdL {k : IntKind} {ce : Expr} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondP dm (tagsS dm σ b) ctx env (some ce) (some c)) (hb : AgreeL dm σ k ctx env cb b) :
    ∀ {m st t r}, LExec dm σ m st t r → st = .doWhile b c → t = none → Small dm ctx m →
      r.bad = false → SmallL dm ctx r ∧ Esc dm (.doWhile b c) r ∧
        ∃ f, execStmt ctx env f (.doWhile cb ce) none m = lcoreOut r
  | m, _, _, _, .doBrk hbody, rfl, rfl => fun hm _ => by
    obtain ⟨hr, g, hg⟩ := hb.fwdN hm hbody rfl
    refine ⟨hr, esc_ok, g + 1, ?_⟩
    rw [exec_doG, hg]
    rfl
  | m, _, _, r, .doBodyErr hbody hfl, rfl, rfl => fun hm hf => by
    obtain ⟨hr, g, hg⟩ := hb.fwdN hm hbody hf
    refine ⟨hr, fun l m' e ec => by simp only [hasL]; exact hbody.esc l m' e ec, g + 1, ?_⟩
    rw [exec_doG, hg]
    exact loop_jump hfl hf _ _ _
  | m, _, _, _, .doF (o := o) (m' := m') hbody ho hv, rfl, rfl => fun hm _ => by
    obtain ⟨hs1, g, hg⟩ := hb.fwdN hm hbody rfl
    obtain ⟨hsm, N, hN⟩ := hc m' hs1 _ _ hv
    have hcc := hN (max g N) (Nat.le_max_right _ _)
    refine ⟨hsm, esc_ok, max g N + 1, ?_⟩
    rw [exec_doG, exec_upL hg rfl (Nat.le_max_left _ _)]
    cases o with
    | normal | cont =>
      simp only [lcoreOut, doNext]
      rw [hcc]
      rfl
    | brk => exact absurd rfl ho
  | m, _, _, _, .doCondErr _ _ _, rfl, rfl => fun _ hf => by rw [lofErr_bad] at hf; cases hf
  | m, _, _, r, .doNext (o := o) (m' := m') (x := x) hbody ho hv hx hrest, rfl, rfl => fun hm hf => by
    obtain ⟨hs1, g, hg⟩ := hb.fwdN hm hbody rfl
    obtain ⟨hs2, N, hN⟩ := hc m' hs1 _ _ hv
    obtain ⟨hr, hes, w, hw⟩ := do_fwdL hc hb hrest rfl rfl hs2 hf
    have hcc := hN (max g (max N w)) (by omega)
    refine ⟨hr, hes, max g (max N w) + 1, ?_⟩
    rw [exec_doG, exec_upL hg rfl (by omega)]
    cases o with
    | normal | cont =>
      simp only [lcoreOut, doNext]
      rw [hcc]
      simp only [show (x != 0) = true by simpa using hx]
      exact exec_upL hw hf (by omega)
    | brk => exact absurd rfl ho
  | _, _, _, _, .null, h1, h2
  | _, _, _, _, .expr _, h1, h2
  | _, _, _, _, .exprErr _, h1, h2
  | _, _, _, _, .ifThenT _ _ _, h1, h2
  | _, _, _, _, .ifThenF _, h1, h2
  | _, _, _, _, .ifThenErr _, h1, h2
  | _, _, _, _, .ifElseT _ _ _, h1, h2
  | _, _, _, _, .ifElseF _ _, h1, h2
  | _, _, _, _, .ifElseErr _, h1, h2
  | _, _, _, _, .whileF _, h1, h2
  | _, _, _, _, .whileErr _, h1, h2
  | _, _, _, _, .whileBrk _ _ _, h1, h2
  | _, _, _, _, .whileBodyErr _ _ _ _, h1, h2
  | _, _, _, _, .whileNext _ _ _ _ _, h1, h2
  | _, _, _, _, .forInit _ _, h1, h2
  | _, _, _, _, .forInitErr _, h1, h2
  | _, _, _, _, .forF _, h1, h2
  | _, _, _, _, .forCondErr _, h1, h2
  | _, _, _, _, .forBrk _ _ _, h1, h2
  | _, _, _, _, .forBodyErr _ _ _ _, h1, h2
  | _, _, _, _, .forStepErr _ _ _ _ _, h1, h2
  | _, _, _, _, .forNext _ _ _ _ _ _, h1, h2
  | _, _, _, _, .brk, h1, h2
  | _, _, _, _, .cont, h1, h2
  | _, _, _, _, .goto, h1, h2
  | _, _, _, _, .ret, h1, h2
  | _, _, _, _, .block _ _, h1, h2
  | _, _, _, _, .blockOom _, h1, h2
  | _, _, _, _, .forDecl _, h1, h2
  | _, _, _, _, .labeled _, h1, h2
  | _, _, _, _, .case _, h1, h2
  | _, _, _, _, .default _, h1, h2
  | _, _, _, _, .switchErr _, h1, h2
  | _, _, _, _, .switchNone _ _ _ _, h1, h2
  | _, _, _, _, .switchCase _ _ _ _, h1, h2
  | _, _, _, _, .switchDflt _ _ _ _ _, h1, h2
  | _, _, _, _, .labeledHit _, h1, h2
  | _, _, _, _, .labeledL _ _, h1, h2
  | _, _, _, _, .switchL _, h1, h2
  | _, _, _, _, .caseHit _ _, h1, h2
  | _, _, _, _, .caseL _ _, h1, h2
  | _, _, _, _, .defaultHit _, h1, h2
  | _, _, _, _, .defaultL _ _, h1, h2
  | _, _, _, _, .blockL _ _, h1, h2
  | _, _, _, _, .ifThenL _ _, h1, h2
  | _, _, _, _, .ifElseL1 _ _, h1, h2
  | _, _, _, _, .ifElseL2 _ _, h1, h2
  | _, _, _, _, .whileLBrk _, h1, h2
  | _, _, _, _, .whileLErr _ _, h1, h2
  | _, _, _, _, .whileLNext _ _ _, h1, h2
  | _, _, _, _, .doLBrk _, h1, h2
  | _, _, _, _, .doLErr _ _, h1, h2
  | _, _, _, _, .doLF _ _ _, h1, h2
  | _, _, _, _, .doLCondErr _ _ _, h1, h2
  | _, _, _, _, .doLNext _ _ _ _ _, h1, h2
  | _, _, _, _, .forInitL _, h1, h2
  | _, _, _, _, .forLBrk _, h1, h2
  | _, _, _, _, .forLErr _ _, h1, h2
  | _, _, _, _, .forLStepErr _ _ _, h1, h2
  | _, _, _, _, .forLNext _ _ _ _, h1, h2 => by first | (cases h1 <;> done) | cases h2

/-- The turns of the loop of a `do` statement of the source are turns of the loop of its core. -/
theorem DoTurns.core {k : IntKind} {ce : Expr} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondP dm (tagsS dm σ b) ctx env (some ce) (some c)) (hb : AgreeL dm σ k ctx env cb b) {n : Nat} {m m' : Mem}
    (h : DoTurns dm σ c b n m m') : Small dm ctx m → Machine.Turns ctx env (some ce) none cb n m m' := by
  induction h with
  | zero => exact fun _ => .zero
  | @next n m x m1 o m2 m' h1 hx h2 ho _ ih =>
    intro hm
    obtain ⟨hs1, N, hN⟩ := hc m hm x m1 h1
    obtain ⟨hs2, f, hf⟩ := hb.fwdN hs1 h2 rfl
    refine .next (o := (match o with | .cont => .cont | _ => .normal)) (goes_of (hN N (Nat.le_refl _)) hx) (hf.trans ?_) ?_ rfl (ih hs2)
    · cases o <;> first | rfl | exact absurd rfl ho
    · cases o <;> simp

theorem agreeL_do {k : IntKind} {ce : Expr} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondP dm (tagsS dm σ b) ctx env (some ce) (some c)) (hb : AgreeL dm σ k ctx env cb b) :
    AgreeL dm σ k ctx env (.doWhile cb ce) (.doWhile b c) := by
  refine AgreeL.ofN (fun m t r hm hr hk hf => ?_)
    (fun t hk => by simp only [Stmt.hasLabel, hasL, hb.lab t hk])
    (fun v hv => by simp only [Stmt.hasLabel] at hv; exact hb.caseIn v hv)
    (fun hK m n m' hm h => by
      cases h with
      | @doWhile _ _ _ _ o m1 _ _ h1 ho ht =>
        obtain ⟨hs1, f, hf⟩ := hb.fwdN hm h1 rfl
        refine .doWhile (o := (match o with | .cont => .cont | _ => .normal)) (hf.trans ?_) ?_ (ht.core hc hb hs1)
        · cases o <;> first | rfl | exact absurd rfl ho
        · cases o <;> simp)
  cases t with
  | none => exact do_fwdL hc hb hr rfl rfl hm hf
  | some g =>
    cases hr with
    | doLBrk h =>
      obtain ⟨hr, f, hg⟩ := hb.fwdS hm h hk rfl
      refine ⟨hr, esc_ok, f + 1, ?_⟩
      simp only [Option.map_some]
      rw [exec_doG, hg]
      rfl
    | doLErr h hfl =>
      obtain ⟨hr, f, hg⟩ := hb.fwdS hm h hk hf
      refine ⟨hr, fun l m' e ec => by simp only [hasL]; exact h.esc l m' e ec, f + 1, ?_⟩
      simp only [Option.map_some]
      rw [exec_doG, hg]
      exact loop_jump hfl hf _ _ _
    | @doLF _ _ _ _ _ o m' _ h ho hv =>
      obtain ⟨hs1, g1, hg⟩ := hb.fwdS hm h hk rfl
      obtain ⟨hsm, N, hN⟩ := hc m' hs1 _ _ hv
      have hcc := hN (max g1 N) (Nat.le_max_right _ _)
      refine ⟨hsm, esc_ok, max g1 N + 1, ?_⟩
      simp only [Option.map_some]
      rw [exec_doG, exec_upL hg rfl (Nat.le_max_left _ _)]
      cases o with
      | normal | cont =>
        simp only [lcoreOut, doNext]
        rw [hcc]
        rfl
      | brk => exact absurd rfl ho
    | doLCondErr _ _ _ => rw [lofErr_bad] at hf; cases hf
    | @doLNext _ _ _ _ _ o m' x _ _ h ho hv hx hrest =>
      obtain ⟨hs1, g1, hg⟩ := hb.fwdS hm h hk rfl
      obtain ⟨hs2, N, hN⟩ := hc m' hs1 _ _ hv
      obtain ⟨hr, hes, w, hw⟩ := do_fwdL hc hb hrest rfl rfl hs2 hf
      have hcc := hN (max g1 (max N w)) (by omega)
      refine ⟨hr, hes, max g1 (max N w) + 1, ?_⟩
      simp only [Option.map_some]
      rw [exec_doG, exec_upL hg rfl (by omega)]
      cases o with
      | normal | cont =>
        simp only [lcoreOut, doNext]
        rw [hcc]
        simp only [show (x != 0) = true by simpa using hx]
        exact exec_upL hw hf (by omega)
      | brk => exact absurd rfl ho

set_option maxHeartbeats 1000000 in
theorem for_fwdL {k : IntKind} {oc cs : Option Expr} {c st : Option Ast.Expr} {cb : Stmt}
    {b : Ast.Stmt} (hc : CondP dm σ ctx env oc c) (hs : StepP dm σ ctx env cs st)
    (hb : AgreeL dm σ k ctx env cb b) :
    ∀ {m s t r}, LExec dm σ m s t r → s = .for none c st b → t = none → Small dm ctx m →
      r.bad = false → SmallL dm ctx r ∧ Esc dm (.for none c st b) r ∧
        ∃ f, execStmt ctx env f (.for oc cs cb) none m = lcoreOut r
  | m, _, _, _, .forF hv, rfl, rfl => fun hm _ => by
    obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
    have hcc := hN N (Nat.le_refl _)
    refine ⟨hsm, esc_ok, N + 1, ?_⟩
    rw [exec_forG, hcc]
    rfl
  | m, _, _, _, .forCondErr hv, rfl, rfl => fun _ hf => by rw [lofErr_bad] at hf; cases hf
  | m, _, _, _, .forBrk (x := x) hv hx hbody, rfl, rfl => fun hm _ => by
    obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
    obtain ⟨hr, g, hg⟩ := hb.fwdN hsm hbody rfl
    have hcc := hN (max N g) (Nat.le_max_left _ _)
    refine ⟨hr, esc_ok, max N g + 1, ?_⟩
    rw [exec_forG, hcc]
    simp only [show (x != 0) = true by simpa using hx]
    rw [exec_upL hg rfl (Nat.le_max_right _ _)]
    rfl
  | m, _, _, r, .forBodyErr (x := x) hv hx hbody hfl, rfl, rfl => fun hm hf => by
    obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
    obtain ⟨hr, g, hg⟩ := hb.fwdN hsm hbody hf
    have hcc := hN (max N g) (Nat.le_max_left _ _)
    refine ⟨hr, fun l m' e ec => by simp only [hasL]; exact hbody.esc l m' e ec, max N g + 1, ?_⟩
    rw [exec_forG, hcc]
    simp only [show (x != 0) = true by simpa using hx]
    rw [exec_upL hg hf (Nat.le_max_right _ _)]
    exact loop_jump hfl hf _ _ _
  | m, _, _, _, .forStepErr _ _ _ _ _, rfl, rfl => fun _ hf => by
    rw [lofErr_bad] at hf; cases hf
  | m, _, _, r, .forNext (x := x) (o := o) (m' := m') hv hx hbody ho hst hrest, rfl, rfl =>
    fun hm hf => by
    obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
    obtain ⟨hs2, g, hg⟩ := hb.fwdN hsm hbody rfl
    obtain ⟨hs3, S, hS⟩ := hs m' hs2 _ hst
    obtain ⟨hr, hes, w, hw⟩ := for_fwdL hc hs hb hrest rfl rfl hs3 hf
    have hcc := hN (max N (max g (max S w))) (by omega)
    have hm2 := hS (max N (max g (max S w))) (by omega)
    refine ⟨hr, hes, max N (max g (max S w)) + 1, ?_⟩
    rw [exec_forG, hcc]
    simp only [show (x != 0) = true by simpa using hx]
    rw [exec_upL hg rfl (by omega)]
    cases o with
    | normal | cont =>
      simp only [lcoreOut, forNext]
      rw [hm2]
      dsimp only
      rw [exec_upL hw hf (by omega)]
      rfl
    | brk => exact absurd rfl ho
  | _, _, _, _, .null, h1, h2
  | _, _, _, _, .expr _, h1, h2
  | _, _, _, _, .exprErr _, h1, h2
  | _, _, _, _, .ifThenT _ _ _, h1, h2
  | _, _, _, _, .ifThenF _, h1, h2
  | _, _, _, _, .ifThenErr _, h1, h2
  | _, _, _, _, .ifElseT _ _ _, h1, h2
  | _, _, _, _, .ifElseF _ _, h1, h2
  | _, _, _, _, .ifElseErr _, h1, h2
  | _, _, _, _, .whileF _, h1, h2
  | _, _, _, _, .whileErr _, h1, h2
  | _, _, _, _, .whileBrk _ _ _, h1, h2
  | _, _, _, _, .whileBodyErr _ _ _ _, h1, h2
  | _, _, _, _, .whileNext _ _ _ _ _, h1, h2
  | _, _, _, _, .doBrk _, h1, h2
  | _, _, _, _, .doBodyErr _ _, h1, h2
  | _, _, _, _, .doF _ _ _, h1, h2
  | _, _, _, _, .doCondErr _ _ _, h1, h2
  | _, _, _, _, .doNext _ _ _ _ _, h1, h2
  | _, _, _, _, .forInit _ _, h1, h2
  | _, _, _, _, .forInitErr _, h1, h2
  | _, _, _, _, .brk, h1, h2
  | _, _, _, _, .cont, h1, h2
  | _, _, _, _, .goto, h1, h2
  | _, _, _, _, .ret, h1, h2
  | _, _, _, _, .block _ _, h1, h2
  | _, _, _, _, .blockOom _, h1, h2
  | _, _, _, _, .forDecl _, h1, h2
  | _, _, _, _, .labeled _, h1, h2
  | _, _, _, _, .case _, h1, h2
  | _, _, _, _, .default _, h1, h2
  | _, _, _, _, .switchErr _, h1, h2
  | _, _, _, _, .switchNone _ _ _ _, h1, h2
  | _, _, _, _, .switchCase _ _ _ _, h1, h2
  | _, _, _, _, .switchDflt _ _ _ _ _, h1, h2
  | _, _, _, _, .labeledHit _, h1, h2
  | _, _, _, _, .labeledL _ _, h1, h2
  | _, _, _, _, .switchL _, h1, h2
  | _, _, _, _, .caseHit _ _, h1, h2
  | _, _, _, _, .caseL _ _, h1, h2
  | _, _, _, _, .defaultHit _, h1, h2
  | _, _, _, _, .defaultL _ _, h1, h2
  | _, _, _, _, .blockL _ _, h1, h2
  | _, _, _, _, .ifThenL _ _, h1, h2
  | _, _, _, _, .ifElseL1 _ _, h1, h2
  | _, _, _, _, .ifElseL2 _ _, h1, h2
  | _, _, _, _, .whileLBrk _, h1, h2
  | _, _, _, _, .whileLErr _ _, h1, h2
  | _, _, _, _, .whileLNext _ _ _, h1, h2
  | _, _, _, _, .doLBrk _, h1, h2
  | _, _, _, _, .doLErr _ _, h1, h2
  | _, _, _, _, .doLF _ _ _, h1, h2
  | _, _, _, _, .doLCondErr _ _ _, h1, h2
  | _, _, _, _, .doLNext _ _ _ _ _, h1, h2
  | _, _, _, _, .forInitL _, h1, h2
  | _, _, _, _, .forLBrk _, h1, h2
  | _, _, _, _, .forLErr _ _, h1, h2
  | _, _, _, _, .forLStepErr _ _ _, h1, h2
  | _, _, _, _, .forLNext _ _ _ _, h1, h2 => by first | (cases h1 <;> done) | cases h2

theorem rawN_for_loop {k : IntKind} {oc cs : Option Expr} {c st : Option Ast.Expr} {cb : Stmt}
    {b : Ast.Stmt} (hc : CondP dm σ ctx env oc c) (hs : StepP dm σ ctx env cs st)
    (hb : AgreeL dm σ k ctx env cb b) :
    RawN dm σ k ctx env (.for oc cs cb) (.for none c st b) := by
  intro m t r hm hr hk hf
  cases t with
  | none => exact for_fwdL hc hs hb hr rfl rfl hm hf
  | some g =>
    cases hr with
    | forLBrk h =>
      obtain ⟨hr, f, hg⟩ := hb.fwdS hm h hk rfl
      refine ⟨hr, esc_ok, f + 1, ?_⟩
      simp only [Option.map_some]
      rw [exec_forLG, hg]
      rfl
    | forLErr h hfl =>
      obtain ⟨hr, f, hg⟩ := hb.fwdS hm h hk hf
      refine ⟨hr, fun l m' e ec => by simp only [hasL]; exact h.esc l m' e ec, f + 1, ?_⟩
      simp only [Option.map_some]
      rw [exec_forLG, hg]
      exact loop_jump hfl hf _ _ _
    | forLStepErr _ _ _ => rw [lofErr_bad] at hf; cases hf
    | @forLNext _ _ _ _ _ _ o m' _ _ h ho hst hrest =>
      obtain ⟨hs2, g1, hg⟩ := hb.fwdS hm h hk rfl
      obtain ⟨hs3, S, hS⟩ := hs m' hs2 _ hst
      obtain ⟨hr, hes, w, hw⟩ := for_fwdL hc hs hb hrest rfl rfl hs3 hf
      have hm2 := hS (max g1 (max S w)) (by omega)
      refine ⟨hr, hes, max g1 (max S w) + 1, ?_⟩
      simp only [Option.map_some]
      rw [exec_forLG, exec_upL hg rfl (by omega)]
      cases o with
      | normal | cont =>
        simp only [lcoreOut, forNext]
        rw [hm2]
        dsimp only
        rw [exec_upL hw hf (by omega)]
        rfl
      | brk => exact absurd rfl ho

theorem agreeL_for_loop {k : IntKind} {oc cs : Option Expr} {c st : Option Ast.Expr} {cb : Stmt}
    {b : Ast.Stmt} (hc : CondP dm σ ctx env oc c) (hs : StepP dm σ ctx env cs st)
    (hb : AgreeL dm σ k ctx env cb b) :
    AgreeL dm σ k ctx env (.for oc cs cb) (.for none c st b) :=
  AgreeL.ofN (rawN_for_loop hc hs hb)
    (fun t hk => by simp only [Stmt.hasLabel, hasL, hb.lab t hk])
    (fun v hv => by simp only [Stmt.hasLabel] at hv; exact hb.caseIn v hv)
    (fun hK m n m' hm h => by cases h with | «for» h => exact .for (h.core hc hs hb hm))

/-- A `for` with a first clause: the core gives the clause as an
expression statement before the loop, which a jump into the body skips. -/
theorem agreeL_for_init {k : IntKind} {ie : Expr} {i : Ast.Expr} {oc cs : Option Expr}
    {c st : Option Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hi : StepP dm σ ctx env (some ie) (some i)) (hc : CondP dm σ ctx env oc c)
    (hs : StepP dm σ ctx env cs st) (hb : AgreeL dm σ k ctx env cb b) :
    AgreeL dm σ k ctx env (.seq (.expr ie) (.for oc cs cb)) (.for (some i) c st b) := by
  have hraw := rawN_for_loop hc hs hb
  have hnc : ∀ {r : LRes}, Esc dm (.for none c st b) r → ∀ f,
      postG ctx env f (.seq (.expr ie) (.for oc cs cb)) (lcoreOut r) = lcoreOut r :=
    fun he f => postG_nc fun l m e => by
      have h1 := hb.lab (.named l) trivial
      simp only [Tgt.core] at h1
      have h2 := he l m (lcoreOut_goto e) σ
      simp only [hasL] at h2
      simp only [Stmt.catches, Stmt.hasLabel, h1, h2, Bool.or_false]
  refine AgreeL.ofN (fun m t r hm hr hk hf => ?_)
    (fun t hk => by simp only [Stmt.hasLabel, hasL, Bool.false_or, hb.lab t hk])
    (fun v hv => by
      simp only [Stmt.hasLabel, Bool.false_or] at hv
      exact hb.caseIn v hv)
    (fun hK m n m' hm h => by
      cases h with
      | forInit hx h =>
        obtain ⟨hs1, N, hN⟩ := hi m hm _ hx
        refine .right (f := N + 1) ?_ (.for (h.core hc hs hb hs1))
        rw [exec_expr', hN N (Nat.le_refl _)])
  cases hr with
  | forInit hx h =>
    rename_i m1
    obtain ⟨hs1, N, hN⟩ := hi m hm m1 hx
    have hcc := hN N (Nat.le_refl _)
    obtain ⟨hr, he, g, hg⟩ := hraw _ none r hs1 h trivial hf
    have e1 : execStmt ctx env (N + 1) (.expr ie) none m = lcoreOut (.ok .normal m1) := by
      rw [exec_expr', hcc]; rfl
    refine ⟨hr, fun l m' e => by simp only [hasL]; exact he l m' e, max (N + 1) g + 1, ?_⟩
    rw [Option.map_none, exec_seqG, exec_upL e1 rfl (Nat.le_max_left _ _)]
    simp only [Option.map_none] at hg
    show postG ctx env _ _ (execStmt ctx env _ _ none m1) = _
    rw [exec_upL hg hf (Nat.le_max_right _ _), hnc he]
  | forInitErr hx => rw [lofErr_bad] at hf; cases hf
  | forInitL h =>
    obtain ⟨hr, he, g, hg⟩ := hraw _ _ r hm h hk hf
    refine ⟨hr, fun l m' e => by simp only [hasL]; exact he l m' e, g + 1, ?_⟩
    rw [Option.map_some, exec_seqLG]
    simp only [Stmt.hasLabel, Bool.false_eq_true, ↓reduceIte]
    simp only [Option.map_some] at hg
    rw [hg, hnc he]

/-! ## `switch` -/

theorem pcval_int {ce : Expr} {k0 : IntKind} {c : Ast.Expr}
    (hq : QR dm ctx env ce (.int k0) (fun m => qval dm σ m c)) {m m1 : Mem} {x : Int}
    (hm : Small dm ctx m) (h : pcval dm σ m c = .ok (x, m1)) :
    ∃ fp, qvalN dm σ m c = .ok (.int x, m1, fp) := by
  unfold pcval at h
  obtain ⟨⟨v, m2, fp⟩, h1, h⟩ := qbind_ok.1 h
  obtain ⟨u, hu, hn⟩ := qnum_ok h1
  obtain ⟨hfit, -, -⟩ := hq m hm u m2 fp hu
  obtain ⟨y, rfl, -⟩ := hfit.num hn
  simp only [SV.toInt, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨fp, h1⟩

/-- The kind that `switch` converts its `case` constants to is a promoted one
(§6.8.4.2p5). -/
theorem swKind_notChar {c : Ast.Expr} {k : IntKind} (h : swKind dm σ c = some k) : k.isChar = false := by
  unfold swKind at h
  split at h
  · split at h
    · cases h; exact promote_notChar ..
    · cases h
  · cases h

theorem switchTarget_eq {k : IntKind} {b : Stmt} (h : ∀ v, b.hasLabel (.caseOf v) = true → dm.inRange k v)
    (x : Int) (m : Mem) :
    switchTarget dm b (.int k x) m = .ok (if b.hasLabel (.caseOf x) then some (.caseOf x)
      else if b.hasLabel .defaultCase then some .defaultCase else none, m) := by
  have hall : (b.caseLabels.all fun c => decide (dm.inRange k c)) = true := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro c hc
    exact h c ((Stmt.mem_caseLabels c b).1 hc)
  simp only [switchTarget, asPromInt, caseCheck, hall, ↓reduceIte, bind, StateT.bind, pure,
    StateT.pure, Except.bind, Except.pure]
  split <;> (try split) <;> rfl

theorem agreeL_switch (hs : PSane dm) (hsc : ctx.dm = dm) {k k' k0 : IntKind} {v : EV}
    {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt} (hk : swKind dm σ c = some k')
    (ht : v.t = .int k0) (hq : QR dm ctx env v.e (.int k0) (fun m => qval dm σ m c))
    (hb : AgreeL dm σ k' ctx env cb b) :
    AgreeL dm σ k ctx env (.switch k' (Elab.toKind k' v) cb) (.switch c b) := by
  have hesc : ∀ {m t r}, LRun dm σ m b t r → Esc dm (.switch c b) (brkN r) := by
    intro m t r h l m' e ec
    simp only [hasL]
    exact h.esc l m' (brkN_goto e) ec
  refine AgreeL.ofN (fun m t r hm hr hkt hf => ?_) (fun t _ => by
      cases t with
      | named l =>
        have h1 := hb.lab (.named l) trivial
        simp only [Tgt.core] at h1 ⊢
        simp only [Stmt.hasLabel, hasL, h1]
      | _ => rfl)
    (fun v hv => by cases hv)
  have hq2 := QR.toKind (k := k') hs.sane hsc ht hq (swKind_notChar hk)
  have key : ∀ {x m1}, pcval dm σ m c = .ok (x, m1) → Small dm ctx m1 ∧ ∃ N, ∀ f, N ≤ f →
      evalRv ctx env f (Elab.toKind k' v) m = .ok (.int k' (dm.convert k' x), m1) := by
    intro x m1 hx
    obtain ⟨fp, hq'⟩ := pcval_int hq hm hx
    obtain ⟨-, hsm, he⟩ := hq2 m hm _ m1 fp (qmap_of hq' rfl)
    exact ⟨hsm, he⟩
  have hst := switchTarget_eq (dm := dm) hb.caseIn
  cases hr with
  | switchErr hv => rw [lofErr_bad] at hf; cases hf
  | @switchNone _ _ _ _ _ x _ hk2 hv hn hd =>
    rw [hk] at hk2; cases hk2
    obtain ⟨hsm, N, hN⟩ := key hv
    have he := hN N (Nat.le_refl _)
    refine ⟨hsm, esc_ok, N + 1, ?_⟩
    rw [Option.map_none, exec_switchG, he, hsc]
    dsimp only
    rw [hst]
    have hn' := (hb.lab (.case k' (dm.convert k' x)) rfl).trans hn
    have hd' := (hb.lab .dflt trivial).trans hd
    simp only [Tgt.core] at hn' hd'
    simp only [hn', hd', Bool.false_eq_true, ↓reduceIte]
    rfl
  | @switchCase _ _ _ _ _ x _ _ hk2 hv hl h =>
    rw [hk] at hk2; cases hk2
    obtain ⟨hsm, N, hN⟩ := key hv
    obtain ⟨hr, g, hg⟩ := hb.fwdS hsm h rfl (brkN_bad hf)
    have he := hN (max N g) (Nat.le_max_left _ _)
    refine ⟨brkN_small hr, hesc h, max N g + 1, ?_⟩
    have hl' := (hb.lab (.case k' (dm.convert k' x)) rfl).trans hl
    simp only [Tgt.core] at hl' hg
    rw [Option.map_none, exec_switchG, he, hsc]
    dsimp only
    rw [hst]
    simp only [hl', ↓reduceIte]
    rw [exec_upL hg (brkN_bad hf) (Nat.le_max_right _ _)]
    exact lcoreOut_brkN _
  | @switchDflt _ _ _ _ _ x _ _ hk2 hv hn hd h =>
    rw [hk] at hk2; cases hk2
    obtain ⟨hsm, N, hN⟩ := key hv
    obtain ⟨hr, g, hg⟩ := hb.fwdS hsm h trivial (brkN_bad hf)
    have he := hN (max N g) (Nat.le_max_left _ _)
    refine ⟨brkN_small hr, hesc h, max N g + 1, ?_⟩
    have hn' := (hb.lab (.case k' (dm.convert k' x)) rfl).trans hn
    have hd' := (hb.lab .dflt trivial).trans hd
    simp only [Tgt.core] at hn' hd' hg
    rw [Option.map_none, exec_switchG, he, hsc]
    dsimp only
    rw [hst]
    simp only [hn', hd', Bool.false_eq_true, ↓reduceIte]
    rw [exec_upL hg (brkN_bad hf) (Nat.le_max_right _ _)]
    exact lcoreOut_brkN _
  | switchL h =>
    obtain ⟨hr, g, hg⟩ := hb.fwdS hm h trivial (brkN_bad hf)
    refine ⟨brkN_small hr, hesc h, g + 1, ?_⟩
    rw [Option.map_some, exec_switchLG, hg]
    exact lcoreOut_brkN _

/-! ## The objects with static storage duration that blocks declare -/

/-- What the elaborator has of the object `o` with static storage duration
that a block declares (`lstatObj`, §6.2.4p3): an object `g` of its name,
type and qualification, of the unit `u`, that is defined (§6.7p7), of the
alignment its declaration asks for (§6.7.5p6); without an initializer, or with the
items of its constant initializer (`staticInit`, §6.7.9p4), elaborated in
a state whose scopes agree with the identifiers in scope there
(§6.2.1p7), in a core environment where no object of the function has
the name of an object of the program (`PAgrees.envg`). -/
def StatAt (dm : DataModel) (ctx : Ctx Stmt) (u : Nat) (o : LObj) (g : GlobalObj) : Prop :=
  g.name = o.name ∧ g.ty = { ty := o.ty, const := o.const, volatile := o.volatile } ∧ g.unit = u ∧
    g.align = o.align ∧ g.tentative = true ∧
    ((o.init = none ∧ g.init = none) ∨ ∃ t i i0 s ty' s' env items, g.init = some items ∧
      o.init = some i ∧ unbraceAt t i0 = i ∧ ldim dm o.σ.ecs o.σ.tags o.σ.bits t (some i) = o.ty ∧
      staticInit { ty := t, const := o.const, volatile := o.volatile } i0 s = .ok ((items, ty'), s') ∧
      PAgrees dm o.σ s ctx env)

/-- `StatAt` for the objects `os`, in order. -/
def StatsR (dm : DataModel) (ctx : Ctx Stmt) (u : Nat) : List LObj → List GlobalObj → Prop
  | [], [] => True
  | o :: os, g :: gs => StatAt dm ctx u o g ∧ StatsR dm ctx u os gs
  | _, _ => False

theorem StatsR.append {u : Nat} : ∀ {os os' : List LObj} {gs gs' : List GlobalObj},
    StatsR dm ctx u os gs → StatsR dm ctx u os' gs' → StatsR dm ctx u (os ++ os') (gs ++ gs')
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h, h' => ⟨h.1, h.2.append h'⟩
  | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _ => h.elim

/-- From the state `s` to the state `s'` the elaborator declares, after the
objects of the program that it has, those that `os` gives for the names
of the objects that the identifiers in scope denote (`LObj.nm`), in
order (`StatsR`). -/
def NewsN (dm : DataModel) (ctx : Ctx Stmt) (os : (String → Option String) → List LObj)
    (s s' : Elab.St) : Prop :=
  ∀ nm, ∃ gs, s'.objs.toList = s.objs.toList ++ gs ∧ StatsR dm ctx s.unit (os nm) gs

theorem NewsN.nil {s s' : Elab.St} (h : s'.objs = s.objs) : NewsN dm ctx (fun _ => []) s s' :=
  fun _ => ⟨[], by rw [h]; simp, trivial⟩

theorem NewsN.congr {os os' : (String → Option String) → List LObj} {s s' : Elab.St}
    (h : NewsN dm ctx os s s') (e : ∀ nm, os' nm = os nm) : NewsN dm ctx os' s s' :=
  fun nm => by rw [e]; exact h nm

theorem NewsN.append {os os' : (String → Option String) → List LObj} {s1 s2 s3 : Elab.St}
    (h1 : NewsN dm ctx os s1 s2) (h2 : NewsN dm ctx os' s2 s3) (hu : s2.unit = s1.unit) :
    NewsN dm ctx (fun nm => os nm ++ os' nm) s1 s3 := fun nm => by
  obtain ⟨g1, e1, r1⟩ := h1 nm
  obtain ⟨g2, e2, r2⟩ := h2 nm
  rw [hu] at r2
  exact ⟨g1 ++ g2, by rw [e2, e1, List.append_assoc], r1.append r2⟩

theorem NewsN.comp {os : (String → Option String) → List LObj} {s s' : Elab.St}
    (h : NewsN dm ctx os s s') (f : (String → Option String) → String → Option String) :
    NewsN dm ctx (fun nm => os (f nm)) s s' := fun nm => h (f nm)

/-- Where the elaborator declares no object first. -/
theorem NewsN.after {os : (String → Option String) → List LObj} {s1 s2 s3 : Elab.St}
    (h : NewsN dm ctx os s2 s3) (ho : s2.objs = s1.objs) (hu : s2.unit = s1.unit) :
    NewsN dm ctx os s1 s3 := fun nm => by
  obtain ⟨g, e, r⟩ := h nm
  rw [hu] at r
  exact ⟨g, by rw [e, ho], r⟩

/-- Where the elaborator declares no object after. -/
theorem NewsN.before {os : (String → Option String) → List LObj} {s1 s2 s3 : Elab.St}
    (h : NewsN dm ctx os s1 s2) (ho : s3.objs = s2.objs) : NewsN dm ctx os s1 s3 := fun nm => by
  obtain ⟨g, e, r⟩ := h nm
  exact ⟨g, by rw [ho, e], r⟩

theorem PKeeps.objs {s s' : Elab.St} (h : PKeeps s s') : s'.objs = s.objs := congrArg (·.1) h.prog

theorem PKeeps.unit {s s' : Elab.St} (h : PKeeps s s') : s'.unit = s.unit :=
  congrArg (·.2.2.2.2.2.2.1) h.prog

theorem SKeeps.unit {σ' : PEnv} {s s' : Elab.St} (h : SKeeps σ σ' s s') : s'.unit = s.unit :=
  congrArg (·.2.2.2.2.2.1) h.prog

theorem PKeeps.news {s s' : Elab.St} (h : PKeeps s s') : NewsN dm ctx (fun _ => []) s s' :=
  NewsN.nil h.objs

/-! ## The elaborator -/

/-- The promoted type of the innermost `switch` the elaborator is in. -/
def topK (s : Elab.St) : IntKind := (s.switches.map (·.1)).headD .int

theorem PKeeps.topK {s s' : Elab.St} (h : PKeeps s s') : topK s' = topK s := by
  simp only [Front.Sem.topK, h.swk]

theorem AgreeL.retop {k k' : IntKind} {cs : Stmt} {st : Ast.Stmt} (h : AgreeL dm σ k ctx env cs st)
    (hk : k = k') : AgreeL dm σ k' ctx env cs st := hk ▸ h

theorem AgreeLI.retop {k k' : IntKind} {cs : Stmt} {items : List Ast.BlockItem}
    (h : AgreeLI dm σ ps k ctx env cs items) (hk : k = k') : AgreeLI dm σ ps k' ctx env cs items :=
  hk ▸ h

/-- The agreement of scopes holds of a state with the same scopes,
whatever its `switch` statements and loops. -/
theorem PAgrees.same {s s' : Elab.St} (h : PAgrees dm σ s ctx env) (hi : s'.ids = s.ids)
    (hd : s'.dm = s.dm) (hg : s'.guard = s.guard) (ht : s'.tenv = s.tenv)
    (hf : s'.flex = s.flex) (hq : s'.memberQuals = s.memberQuals) (hr : s'.ret = s.ret)
    (hu : s'.used = s.used) (hgl : ∀ c, s'.isGlobalName c = s.isGlobalName c)
    (htg : s'.tags = s.tags) (hcn : s'.tagCount = s.tagCount)
    (hco : s'.composites = s.composites) (hbf : s'.bitFields = s.bitFields)
    (hlk : s'.links = s.links := by rfl) (hft : fileTy s' = fileTy s := by rfl) :
    PAgrees dm σ s' ctx env :=
  ⟨hd.trans h.dm, hg.trans h.guard, fun x t c p hx => by
    rw [hi]; exact h.obj x t c p hx, fun x v hx => by rw [hi]; exact h.enum x v hx,
    ht.trans h.tenv, h.ctenv, h.dev, h.pos, hbf.trans h.bits, h.bitsOk, h.bitsIn,
    h.flex.congr hf rfl rfl rfl,
    fun k tag f => by rw [hq]; exact h.quals k tag f, hr.trans h.ret,
    fun x t c p hx => by
      obtain ⟨core, q, st, h1, h2⟩ := h.taken x t c p hx
      exact ⟨core, q, st, by rw [hi]; exact h1, by rw [hu, hgl]; exact h2⟩,
    by rw [hi]; exact h.scope, fun tg k c h' => by rw [htg]; exact h.stag tg k c h',
    by rw [hd]; exact h.lay, fun x g r ps hx => by rw [hi, hd]; exact h.fn x g r ps hx,
    hcn.trans h.cnt, by rw [hco, hd]; exact h.comps, by rw [hco]; exact h.impl,
    by rw [hd]; exact h.complete, h.qdef, by rw [hi]; exact h.tdef, by rw [hd]; exact h.sigs,
    fun c hc => h.envg c (by rwa [hgl] at hc), h.stat, h.fst, h.file.congr hlk hgl hft⟩

theorem TyAg.of {s s' : Elab.St} (h : TyAg σ s) (h1 : s'.tenv = s.tenv) (h2 : s'.flex = s.flex)
    (h3 : s'.memberQuals = s.memberQuals) (h4 : s'.dm = s.dm) (h5 : s'.tagCount = s.tagCount)
    (h6 : s'.composites = s.composites) (h7 : s'.bitFields = s.bitFields) : TyAg σ s' :=
  ⟨h1.trans h.tenv, h.pos, h7.trans h.bits, h.bitsOk, h.bitsIn, h.flex.congr h2 rfl rfl rfl, fun k tag f => by rw [h3]; exact h.quals k tag f,
    by rw [h4]; exact h.lay, h5.trans h.cnt, by rw [h4, h6]; exact h.comps, by rw [h6]; exact h.impl,
    by rw [h4]; exact h.complete, h.qdef⟩

theorem TyAg.peq {τ : PEnv} {s : Elab.St} (h : TyAg σ s) (h1 : τ.tags = σ.tags) (h2 : τ.cq = σ.cq)
    (h3 : τ.ntag = σ.ntag) (h4 : τ.bits = σ.bits) (h5 : τ.flex = σ.flex := by rfl) : TyAg τ s :=
  ⟨h.tenv.trans h1.symm, h1 ▸ h.pos, h.bits.trans h4.symm,
    by rw [h1, h4]; exact h.bitsOk, by rw [h1, h4]; exact h.bitsIn, h.flex.congr rfl h5 h1 h4, fun k tag f => by
    rw [h2]; exact h.quals k tag f, h1 ▸ h.lay, h.cnt.trans h3.symm, h1 ▸ h.comps, h.impl,
    h1 ▸ h.complete, fun k tg f hq => by rw [h1]; rw [h2] at hq; exact h.qdef k tg f hq⟩

@[simp] theorem tagsS_compound (σ : PEnv) (items : List Ast.BlockItem) :
    tagsS dm σ (.compound items) = σ.adopt (tagsI dm σ.enter items) := by simp [tagsS]

theorem inBlockL_ok {σ' : PEnv} {os : (String → Option String) → List LObj} {p : E (List Stmt)} {Q : List Stmt → Prop} {s s' : Elab.St}
    {cs : Stmt} (ha : PAgrees dm σ s ctx env)
    (hp : ∀ s1 css s2, PAgrees dm σ s1 ctx env → topK s1 = topK s → p s1 = .ok (css, s2) →
      SKeeps σ σ' s1 s2 ∧ Q css ∧ NewsN dm ctx os s1 s2)
    (h : inBlock p s = .ok (cs, s')) :
    SKeeps σ σ' s s' ∧ (∃ css, cs = seqs css ∧ Q css) ∧ NewsN dm ctx os s s' := by
  unfold inBlock inScope at h
  simp only [bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
    pure, StateT.pure, Except.pure] at h
  split at h
  · cases h
  rename_i r hr
  split at hr
  · cases hr
  rename_i v heq
  obtain ⟨css, s2⟩ := v
  cases hr
  obtain ⟨k, hq, hw⟩ :=
    hp _ css s2 (by exact ha.push rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl rfl rfl rfl)
      (by exact rfl) heq
  have b2 := k.blocks
  simp only at b2 h
  rw [b2] at h
  simp only [List.head?_cons, StateT.pure, Except.pure, pure] at h
  cases h
  exact ⟨⟨by simp [k.ids], k.dm, by simp [], k.guard, k.swk, k.ret, k.used, k.glob,
    by simp [k.tags], k.prog, k.ty.of rfl rfl rfl rfl rfl rfl rfl, k.ext, k.same, k.stags, k.here,
    k.undot⟩, ⟨css, rfl, hq⟩, hw⟩

theorem inLoopL_ok {σ' : PEnv} {os : (String → Option String) → List LObj} {α : Type} {p : E α} {Q : α → Prop} {s s' : Elab.St} {x : α}
    (ha : PAgrees dm σ s ctx env)
    (hp : ∀ s1 x s2, PAgrees dm σ s1 ctx env → topK s1 = topK s → p s1 = .ok (x, s2) →
      SKeeps σ σ' s1 s2 ∧ Q x ∧ NewsN dm ctx os s1 s2)
    (h : inLoop p s = .ok (x, s')) : SKeeps σ σ' s s' ∧ Q x ∧ NewsN dm ctx os s s' := by
  unfold inLoop at h
  simp only [bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, pure, StateT.pure, Except.pure] at h
  split at h
  · cases h
  rename_i v heq
  obtain ⟨y, s2⟩ := v
  cases h
  obtain ⟨k, hq, hw⟩ := hp _ y s2 (by exact ha.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ h => h, fun _ h => h, rfl, rfl⟩) (by exact rfl) heq
  exact ⟨⟨k.ids, k.dm, k.blocks, k.guard, k.swk, k.ret, k.used, k.glob, k.tags, k.prog,
    k.ty.of rfl rfl rfl rfl rfl rfl rfl, k.ext, k.same, k.stags, k.here, k.undot⟩, hq, hw⟩

/-- A statement in a block of its own (`Elab.oneBlock`). -/
theorem oneBlockL_ok {p : E Stmt} {σ' : PEnv} {os : (String → Option String) → List LObj} {st : Ast.Stmt}
    {s s' : Elab.St} {cs : Stmt} (ha : PAgrees dm σ s ctx env)
    (ih : ∀ s1 cs s2, PAgrees dm σ s1 ctx env → p s1 = .ok (cs, s2) →
      SKeeps σ σ' s1 s2 ∧ AgreeL dm σ (topK s1) ctx env cs st ∧ NewsN dm ctx os s1 s2)
    (h : oneBlock p s = .ok (cs, s')) :
    SKeeps σ σ' s s' ∧ AgreeL dm σ (topK s) ctx env cs st ∧ NewsN dm ctx os s s' := by
  obtain ⟨k, ⟨css, rfl, hq⟩, hw⟩ := inBlockL_ok (Q := fun css => ∃ c, css = [c] ∧
    AgreeL dm σ (topK s) ctx env c st) ha (fun s1 css s2 ha1 ht hp => by
      simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at hp
      split at hp
      · cases hp
      rename_i v heq
      obtain ⟨c, s3⟩ := v
      cases hp
      obtain ⟨k, hc, hw⟩ := ih s1 c s3 ha1 heq
      exact ⟨k, ⟨c, rfl, hc.retop ht⟩, hw⟩) h
  obtain ⟨c, rfl, hc⟩ := hq
  exact ⟨k, hc, hw⟩

/-- A body: a statement in a block of its own. -/
theorem bodyL_ok {n : Nat} {b : Ast.Stmt} {s s' : Elab.St} {cs : Stmt}
    (ha : PAgrees dm σ s ctx env)
    (ih : ∀ s1 cs s2, PAgrees dm σ s1 ctx env → elabStmt n b s1 = .ok (cs, s2) →
      SKeeps σ (tagsS dm σ b) s1 s2 ∧ AgreeL dm σ (topK s1) ctx env cs b ∧
        NewsN dm ctx (fun nm => statsS dm σ nm b) s1 s2)
    (h : oneBlock (elabStmt n b) s = .ok (cs, s')) :
    SKeeps σ (tagsS dm σ b) s s' ∧ AgreeL dm σ (topK s) ctx env cs b ∧
      NewsN dm ctx (fun nm => statsS dm σ nm b) s s' :=
  oneBlockL_ok ha ih h

/-! ## Blocks with declarations -/

/-- The elaborator's state after block items, in which the surface
semantics continues with `σ'`: as `SKeeps`, but the declarations among
them add their identifiers and tags to the innermost scope and their
objects to the innermost block. -/
structure IKeeps (σ σ' : PEnv) (s s' : Elab.St) : Prop where
  ids : s'.ids.drop 1 = s.ids.drop 1
  len : s'.ids.length = s.ids.length
  dm : s'.dm = s.dm
  guard : s'.guard = s.guard
  swk : s'.switches.map (·.1) = s.switches.map (·.1)
  ret : s'.ret = s.ret
  used : ∀ c, c ∈ s.used → c ∈ s'.used
  glob : ∀ c, s.isGlobalName c = true → s'.isGlobalName c = true
  tags : s'.tags.drop 1 = s.tags.drop 1
  tlen : s'.tags.length = s.tags.length
  prog : progOf' s' = progOf' s
  ty : TyAg σ' s'
  ext : TExt σ.tags σ'.tags
  undot : ∀ y, '.' ∉ y.toList → (∀ k, σ'.tags.find? k y = σ.tags.find? k y) ∧
    (∀ k f, s'.memberQuals.lookup (k, y, f) = s.memberQuals.lookup (k, y, f)) ∧
    (∀ k f, σ'.cq k y f = σ.cq k y f) ∧ (y ∈ s'.coreTags ↔ y ∈ s.coreTags)

theorem SKeeps.ikeeps {σ' : PEnv} {s s' : Elab.St} (h : SKeeps σ σ' s s') : IKeeps σ σ' s s' :=
  ⟨by rw [h.ids], by rw [h.ids], h.dm, h.guard, h.swk, h.ret, h.used, h.glob, by rw [h.tags],
    by rw [h.tags], h.prog, h.ty, h.ext, h.undot⟩

theorem PKeeps.ikeeps {s s' : Elab.St} (h : PKeeps s s') (ha : TyAg σ s) : IKeeps σ σ s s' :=
  (h.skeeps ha).ikeeps

theorem IKeeps.trans {σ1 σ2 σ3 : PEnv} {s1 s2 s3 : Elab.St} (h1 : IKeeps σ1 σ2 s1 s2)
    (h2 : IKeeps σ2 σ3 s2 s3) : IKeeps σ1 σ3 s1 s3 :=
  ⟨h2.ids.trans h1.ids, h2.len.trans h1.len, h2.dm.trans h1.dm, h2.guard.trans h1.guard,
    h2.swk.trans h1.swk, h2.ret.trans h1.ret, fun c h => h2.used c (h1.used c h),
    fun c h => h2.glob c (h1.glob c h), h2.tags.trans h1.tags, h2.tlen.trans h1.tlen,
    h2.prog.trans h1.prog, h2.ty, h1.ext.trans h2.ext, fun y hy =>
    ⟨fun k => ((h2.undot y hy).1 k).trans ((h1.undot y hy).1 k),
      fun k f => ((h2.undot y hy).2.1 k f).trans ((h1.undot y hy).2.1 k f),
      fun k f => ((h2.undot y hy).2.2.1 k f).trans ((h1.undot y hy).2.2.1 k f),
      (h2.undot y hy).2.2.2.trans (h1.undot y hy).2.2.2⟩⟩

/-- `IKeeps` depends on the identifiers only through their types. -/
theorem IKeeps.congr {σ1 σ2 τ1 τ2 : PEnv} {s s' : Elab.St} (h : IKeeps σ1 σ2 s s')
    (h1 : τ1.tags = σ1.tags) (h1c : τ1.cq = σ1.cq) (h2 : τ2.tags = σ2.tags) (h2c : τ2.cq = σ2.cq)
    (h2n : τ2.ntag = σ2.ntag) (h2b : τ2.bits = σ2.bits) (h2f : τ2.flex = σ2.flex := by rfl) :
    IKeeps τ1 τ2 s s' :=
  ⟨h.ids, h.len, h.dm, h.guard, h.swk, h.ret, h.used, h.glob, h.tags, h.tlen, h.prog,
    h.ty.peq h2 h2c h2n h2b h2f, by rw [h1, h2]; exact h.ext, fun y hy => by
      rw [h1, h2, h1c, h2c]; exact h.undot y hy⟩

theorem IKeeps.topK {σ' : PEnv} {s s' : Elab.St} (h : IKeeps σ σ' s s') : topK s' = topK s := by
  simp only [Sem.topK, h.swk]

theorem findSome_bindIds {ids : List (List (String × Binding))} (hne : ids ≠ []) (x y : String)
    (b : Binding) :
    (bindIds ids x b).findSome? (·.lookup y) =
      if y = x then some b else ids.findSome? (·.lookup y) := by
  obtain ⟨f, fs, rfl⟩ : ∃ f fs, ids = f :: fs := by
    cases ids with
    | nil => exact absurd rfl hne
    | cons f fs => exact ⟨f, fs, rfl⟩
  by_cases hy : y = x
  · subst hy; simp [bindIds, List.lookup]
  · simp [bindIds, List.findSome?_cons, List.lookup, beq_eq_false_iff_ne.2 hy, hy]

/-- The typedef names in scope after an identifier that is not a typedef
name is declared, where the elaborator's other identifiers stay. -/
theorem TdOk.bindNon {σ : PEnv} {ids ids' : List (List (String × Binding))} (h : TdOk σ.tds ids)
    (x : String) (d : PDen) (hd : ∀ t c, d ≠ .tdef t c)
    (hids : ∀ y, y ≠ x → ids'.findSome? (·.lookup y) = ids.findSome? (·.lookup y)) :
    TdOk (σ.bind x d).tds ids' := by
  intro y t c hy
  rw [PEnv.bind_tds] at hy
  by_cases hyx : y = x
  · subst hyx
    simp only [ite_true] at hy
    cases d with
    | tdef t' c' => exact absurd rfl (hd t' c')
    | _ => cases hy
  · simp only [hyx, ite_false] at hy
    rw [hids y hyx]
    exact h y t c hy

/-- The typedef names in scope after an identifier is bound to `d` in
the innermost scope, which the elaborator binds to `b` (§6.2.1p4). -/
theorem TdOk.bind {σ : PEnv} {ids : List (List (String × Binding))} (h : TdOk σ.tds ids)
    (hne : ids ≠ []) (x : String) (d : PDen) (b : Binding)
    (hb : ∀ t c, d = .tdef t c → b = .typedef { ty := t, const := c.const, volatile := c.volatile } ∧
      DeclShape t c) :
    TdOk (σ.bind x d).tds (bindIds ids x b) := by
  intro y t c hy
  rw [findSome_bindIds hne]
  rw [PEnv.bind_tds] at hy
  by_cases hyx : y = x
  · subst hyx
    simp only [ite_true] at hy ⊢
    cases d with
    | tdef t' c' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      obtain ⟨rfl, hf⟩ := hb _ _ rfl
      exact ⟨rfl, hf⟩
    | _ => cases hy
  · simp only [hyx, ite_false] at hy ⊢
    exact h y t c hy

/-- The agreement of scopes after a declaration of an object of the
fragment: its identifier denotes the object at `p`, as the core name
the elaborator gives it does in the core environment (§6.2.1p4). The
core environment `env'` may differ from `env` on names no object in
scope has. -/
theorem PAgrees.bindObj {s : Elab.St} {env' : C.Env} (h : PAgrees dm σ s ctx env)
    {x : String} {t : CType} {c : Qual} {core : Ident} {p : Pointer}
    (B' : List (List (Ident × CType)))
    (henv : ∀ c', (c' ∈ s.used ∨ s.isGlobalName c' = true) →
      (env'.lookup c' <|> ctx.globals.lookup c') = (env.lookup c' <|> ctx.globals.lookup c'))
    (hp : (env'.lookup core <|> ctx.globals.lookup core) = some p)
    (hE : ∀ c', s.isGlobalName c' = true → env'.lookup c' = none) :
    PAgrees dm (σ.bind x (.obj t c p))
      { s with used := core :: s.used, ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false),
               blocks := B' } ctx env' := by
  have hb : (σ.bind x (.obj t c p)).ids = fun y => if y = x then some (.obj t c p) else σ.ids y := rfl
  refine ⟨h.dm, h.guard, fun y t' c' p' hy => ?_, fun y v hy => ?_, h.tenv, h.ctenv, h.dev, h.pos,
    h.bits, h.bitsOk, h.bitsIn, h.flex, h.quals, h.ret, fun y t' c' p' hy => ?_, ?_, h.stag, h.lay,
    fun y g r ps hy => ?_, h.cnt, h.comps, h.impl, h.complete, h.qdef,
    h.tdef.bind h.scope x _ _ (fun _ _ e => by cases e), h.sigs, hE, h.stat, h.fst, h.file⟩
  · simp only [findSome_bindIds h.scope]
    rw [hb] at hy
    by_cases hyx : y = x
    · simp only [hyx, ↓reduceIte, Option.some.injEq, PDen.obj.injEq] at hy ⊢
      obtain ⟨rfl, rfl, rfl⟩ := hy
      exact ⟨core, _, _, rfl, rfl, rfl, rfl, hp⟩
    · simp only [hyx, ↓reduceIte] at hy ⊢
      obtain ⟨core', q, st, h1, h2, h3, h4, h5⟩ := h.obj y t' c' p' hy
      obtain ⟨core'', q', st', h1', h2'⟩ := h.taken y t' c' p' hy
      rw [h1] at h1'
      cases h1'
      exact ⟨core', q, st, h1, h2, h3, h4, (henv core' h2').trans h5⟩
  · simp only [findSome_bindIds h.scope]
    rw [hb] at hy
    by_cases hyx : y = x
    · simp [hyx] at hy
    · simp only [hyx, ↓reduceIte] at hy ⊢
      exact h.enum y v hy
  · simp only [findSome_bindIds h.scope]
    rw [hb] at hy
    by_cases hyx : y = x
    · simp only [hyx, ↓reduceIte]
      exact ⟨core, _, _, rfl, .inl (List.mem_cons_self ..)⟩
    · simp only [hyx, ↓reduceIte] at hy ⊢
      obtain ⟨core', q, st, h1, h2⟩ := h.taken y t' c' p' hy
      exact ⟨core', q, st, h1, h2.imp_left (List.mem_cons_of_mem _)⟩
  · cases hs : s.ids with
    | nil => exact absurd hs h.scope
    | cons f fs => simp [bindIds]
  · simp only [findSome_bindIds h.scope]
    rw [hb] at hy
    by_cases hyx : y = x
    · simp [hyx] at hy
    · simp only [hyx, ↓reduceIte] at hy ⊢
      exact h.fn y g r ps hy

/-- The agreement of scopes after an identifier is bound again to what
it denotes. -/
theorem PAgrees.rebind {s : Elab.St} (h : PAgrees dm σ s ctx env) {x : String} {b : Binding}
    (hx : s.ids.findSome? (·.lookup x) = some b) (B' : List (List (Ident × CType))) :
    PAgrees dm σ { s with ids := bindIds s.ids x b, blocks := B' } ctx env := by
  have key : ∀ y, (bindIds s.ids x b).findSome? (·.lookup y) = s.ids.findSome? (·.lookup y) := by
    intro y
    rw [findSome_bindIds h.scope]
    split
    · subst_vars; exact hx.symm
    · rfl
  refine ⟨h.dm, h.guard, fun y t c p hy => ?_, fun y v hy => ?_, h.tenv, h.ctenv, h.dev, h.pos,
    h.bits, h.bitsOk, h.bitsIn, h.flex, h.quals, h.ret, fun y t c p hy => ?_, ?_, h.stag, h.lay,
    fun y g r ps hy => ?_, h.cnt, h.comps, h.impl, h.complete, h.qdef,
    fun y t c hy => by rw [key]; exact h.tdef y t c hy, h.sigs, h.envg, h.stat, h.fst, h.file⟩
  · show ∃ core q st, (bindIds s.ids x b).findSome? (·.lookup y) = _ ∧ _
    rw [key]; exact h.obj y t c p hy
  · show (bindIds s.ids x b).findSome? (·.lookup y) = _
    rw [key]; exact h.enum y v hy
  · show ∃ core q st, (bindIds s.ids x b).findSome? (·.lookup y) = _ ∧ _
    rw [key]; exact h.taken y t c p hy
  · show bindIds s.ids x b ≠ []
    cases hs : s.ids <;> simp [bindIds]
  · show ∃ p, (bindIds s.ids x b).findSome? (·.lookup y) = _ ∧ _
    rw [key]; exact h.fn y g r ps hy

/-- The agreement of scopes after an identifier is declared an
enumeration constant of the value `v` (§6.7.2.2p3), in the innermost
scope of the elaborator (§6.2.1p4). -/
theorem PAgrees.bindEnum {s : Elab.St} (h : PAgrees dm σ s ctx env) (x : String) (v : Int) :
    PAgrees dm (σ.bind x (.enumC v)) { s with ids := bindIds s.ids x (.enumConst v) } ctx env := by
  have hb : (σ.bind x (.enumC v)).ids = fun y => if y = x then some (.enumC v) else σ.ids y := rfl
  refine ⟨h.dm, h.guard, fun y t c p hy => ?_, fun y w hy => ?_, h.tenv, h.ctenv, h.dev, h.pos,
    h.bits, h.bitsOk, h.bitsIn, h.flex, h.quals, h.ret, fun y t c p hy => ?_, ?_, h.stag,
    h.lay, fun y g r ps hy => ?_, h.cnt, h.comps, h.impl, h.complete, h.qdef,
    h.tdef.bind h.scope x _ _ (fun _ _ e => by cases e), h.sigs, h.envg, h.stat, h.fst, h.file⟩
  · simp only [findSome_bindIds h.scope]
    rw [hb] at hy
    by_cases hyx : y = x
    · simp [hyx] at hy
    · simp only [hyx, ↓reduceIte] at hy ⊢
      exact h.obj y t c p hy
  · simp only [findSome_bindIds h.scope]
    rw [hb] at hy
    by_cases hyx : y = x
    · simp only [hyx, ↓reduceIte, Option.some.injEq, PDen.enumC.injEq] at hy ⊢
      rw [hy]
    · simp only [hyx, ↓reduceIte] at hy ⊢
      exact h.enum y w hy
  · simp only [findSome_bindIds h.scope]
    rw [hb] at hy
    by_cases hyx : y = x
    · simp [hyx] at hy
    · simp only [hyx, ↓reduceIte] at hy ⊢
      exact h.taken y t c p hy
  · cases hs : s.ids with
    | nil => exact absurd hs h.scope
    | cons f fs => simp [bindIds]
  · simp only [findSome_bindIds h.scope]
    rw [hb] at hy
    by_cases hyx : y = x
    · simp [hyx] at hy
    · simp only [hyx, ↓reduceIte] at hy ⊢
      exact h.fn y g r ps hy

/-- The agreement of scopes after a typedef name is declared in a block
(§6.7.8p3), which the elaborator binds in the innermost scope. -/
theorem PAgrees.bindTdef {s : Elab.St} (h : PAgrees dm σ s ctx env) (x : String) (t : CType)
    (c : Qual) (hfn : DeclShape t c) :
    PAgrees dm (σ.bind x (.tdef t c))
      { s with ids := bindIds s.ids x (.typedef { ty := t, const := c.const, volatile := c.volatile }) } ctx env := by
  have hb : (σ.bind x (.tdef t c)).ids = fun y => if y = x then some (.tdef t c) else σ.ids y := rfl
  refine ⟨h.dm, h.guard, fun y t c p hy => ?_, fun y w hy => ?_, h.tenv, h.ctenv, h.dev, h.pos,
    h.bits, h.bitsOk, h.bitsIn, h.flex, h.quals, h.ret, fun y t c p hy => ?_, ?_, h.stag,
    h.lay, fun y g r ps hy => ?_, h.cnt, h.comps, h.impl, h.complete, h.qdef,
    h.tdef.bind h.scope x _ _ (fun t' c' e => by cases e; exact ⟨rfl, hfn⟩), h.sigs, h.envg, h.stat, h.fst, h.file⟩
  · simp only [findSome_bindIds h.scope]
    rw [hb] at hy
    by_cases hyx : y = x
    · simp [hyx] at hy
    · simp only [hyx, ↓reduceIte] at hy ⊢
      exact h.obj y t c p hy
  · simp only [findSome_bindIds h.scope]
    rw [hb] at hy
    by_cases hyx : y = x
    · simp [hyx] at hy
    · simp only [hyx, ↓reduceIte] at hy ⊢
      exact h.enum y w hy
  · simp only [findSome_bindIds h.scope]
    rw [hb] at hy
    by_cases hyx : y = x
    · simp [hyx] at hy
    · simp only [hyx, ↓reduceIte] at hy ⊢
      exact h.taken y t c p hy
  · cases hs : s.ids with
    | nil => exact absurd hs h.scope
    | cons f fs => simp [bindIds]
  · simp only [findSome_bindIds h.scope]
    rw [hb] at hy
    by_cases hyx : y = x
    · simp [hyx] at hy
    · simp only [hyx, ↓reduceIte] at hy ⊢
      exact h.fn y g r ps hy

/-- The agreement of scopes after the identifier of an object is bound
again to it, with the type its initializer completes (§6.7.9p22): it
denotes the object at `p`, as the core name does. -/
theorem PAgrees.rebindObj {s : Elab.St} {x : String} {t T : CType} {c : Qual} {core : Ident}
    {p : Pointer} (h : PAgrees dm (σ.bind x (.obj t c p)) s ctx env)
    (hp : (env.lookup core <|> ctx.globals.lookup core) = some p) (hu : core ∈ s.used)
    (B' : List (List (Ident × CType))) :
    PAgrees dm (σ.bind x (.obj T c p))
      { s with ids := bindIds s.ids x (.var core ⟨T, c.const, c.volatile⟩ false), blocks := B' } ctx env := by
  have hb : (σ.bind x (.obj T c p)).ids = fun y => if y = x then some (.obj T c p) else σ.ids y :=
    rfl
  have hb0 : (σ.bind x (.obj t c p)).ids = fun y => if y = x then some (.obj t c p) else σ.ids y :=
    rfl
  refine ⟨h.dm, h.guard, fun y t' c' p' hy => ?_, fun y v hy => ?_, h.tenv, h.ctenv, h.dev, h.pos,
    h.bits, h.bitsOk, h.bitsIn, h.flex, h.quals, h.ret, fun y t' c' p' hy => ?_, ?_, h.stag, h.lay,
    fun y g r ps hy => ?_, h.cnt, h.comps, h.impl, h.complete, h.qdef,
    fun y t' c' hy => by
      have e : (σ.bind x (.obj T c p)).tds = (σ.bind x (.obj t c p)).tds := by
        rw [PEnv.bind_tds, PEnv.bind_tds]
      rw [e] at hy
      have hyx : y ≠ x := by rintro rfl; simp [PEnv.bind_tds] at hy
      rw [findSome_bindIds h.scope]; simp only [hyx, ite_false]; exact h.tdef y t' c' hy, h.sigs, h.envg, h.stat, h.fst, h.file⟩
  · simp only [findSome_bindIds h.scope]
    rw [hb] at hy
    by_cases hyx : y = x
    · simp only [hyx, ↓reduceIte, Option.some.injEq, PDen.obj.injEq] at hy ⊢
      obtain ⟨rfl, rfl, rfl⟩ := hy
      exact ⟨core, _, _, rfl, rfl, rfl, rfl, hp⟩
    · simp only [hyx, ↓reduceIte] at hy ⊢
      exact h.obj y t' c' p' (by rw [hb0]; simpa [hyx] using hy)
  · simp only [findSome_bindIds h.scope]
    rw [hb] at hy
    by_cases hyx : y = x
    · simp [hyx] at hy
    · simp only [hyx, ↓reduceIte] at hy ⊢
      exact h.enum y v (by rw [hb0]; simpa [hyx] using hy)
  · simp only [findSome_bindIds h.scope]
    rw [hb] at hy
    by_cases hyx : y = x
    · simp only [hyx, ↓reduceIte]
      exact ⟨core, _, _, rfl, .inl hu⟩
    · simp only [hyx, ↓reduceIte] at hy ⊢
      exact h.taken y t' c' p' (by rw [hb0]; simpa [hyx] using hy)
  · cases hs : s.ids with
    | nil => exact absurd hs h.scope
    | cons f fs => simp [bindIds]
  · simp only [findSome_bindIds h.scope]
    rw [hb] at hy
    by_cases hyx : y = x
    · simp [hyx] at hy
    · simp only [hyx, ↓reduceIte] at hy ⊢
      exact h.fn y g r ps (by rw [hb0]; simpa [hyx] using hy)

/-- The agreement of scopes in a block whose objects have names no
object in scope has. -/
theorem PAgrees.fresh {s : Elab.St} (h : PAgrees dm σ s ctx env) {D : List (Ident × CType)}
    (hD : ∀ c ∈ D.map (·.1), c ∉ s.used ∧ s.isGlobalName c = false) (ps : List Pointer) :
    PAgrees dm σ s ctx (benv D ps env) := by
  refine ⟨h.dm, h.guard, fun y t c p hy => ?_, h.enum, h.tenv, h.ctenv, h.dev, h.pos, h.bits, h.bitsOk, h.bitsIn,
    h.flex, h.quals, h.ret, h.taken, h.scope, h.stag, h.lay, h.fn, h.cnt, h.comps, h.impl,
    h.complete, h.qdef, h.tdef, h.sigs, fun c hc => ?_, h.stat, h.fst, h.file⟩
  rotate_left
  · rw [benv_old D ps env fun hm => by rw [(hD c hm).2] at hc; cases hc]
    exact h.envg c hc
  obtain ⟨core, q, st, h1, h2, h3, h4, h5⟩ := h.obj y t c p hy
  obtain ⟨core', q', st', h1', h2'⟩ := h.taken y t c p hy
  rw [h1] at h1'
  cases h1'
  refine ⟨core, q, st, h1, h2, h3, h4, ?_⟩
  rw [benv_old D ps env fun hm => ?_]
  · exact h5
  · obtain ⟨hu, hg⟩ := hD core hm
    rcases h2' with h2' | h2'
    · exact hu h2'
    · rw [hg] at h2'; cases h2'

theorem PAgrees.enter {s : Elab.St} (h : PAgrees dm σ s ctx env) : PAgrees dm σ.enter s ctx env :=
  ⟨h.dm, h.guard, h.obj, h.enum, h.tenv, h.ctenv, h.dev, h.pos, h.bits, h.bitsOk, h.bitsIn, h.flex, h.quals, h.ret, h.taken,
    h.scope, h.stag, h.lay, h.fn, h.cnt, h.comps, h.impl, h.complete, h.qdef, h.tdef, h.sigs,
    h.envg, h.stat, h.fst, h.file⟩

/-- The tags declared in the innermost scope of the elaborator are those
declared in the innermost block for the surface semantics (§6.2.1p4). -/
def HereAg (σ : PEnv) (s : Elab.St) : Prop :=
  (∀ tg, (s.tags.head?.bind (·.lookup tg)).isSome = true ↔ tg ∈ σ.here) ∧
    (∀ tg ∈ σ.here, ∀ k c, σ.stags tg = some (k, c) → '.' ∈ c.toList) ∧ s.tags ≠ []

theorem HereAg.congr {σ' : PEnv} {s s' : Elab.St} (h : HereAg σ s) (ht : s'.tags = s.tags)
    (hh : σ'.here = σ.here) (hst : σ'.stags = σ.stags) : HereAg σ' s' := by
  unfold HereAg at *; rw [ht, hh, hst]; exact h

theorem inBlockD_ok {σ' : PEnv} {os : (String → Option String) → List LObj} {p : E (List Stmt)} {Q : List (Ident × CType) → List Stmt → Prop}
    {s s' : Elab.St} {cs : Stmt} (ha : PAgrees dm σ s ctx env)
    (hp : ∀ s1 css s2, (∀ env', PAgrees dm σ s ctx env' → PAgrees dm σ.enter s1 ctx env') →
      HereAg σ.enter s1 →
      topK s1 = topK s → s1.blocks = [] :: s.blocks → 2 ≤ s1.ids.length → s1.used = s.used →
      (∀ c, s1.isGlobalName c = s.isGlobalName c) → p s1 = .ok (css, s2) →
      IKeeps σ.enter σ' s1 s2 ∧ NewsN dm ctx os s1 s2 ∧ ∃ D, s2.blocks = D :: s.blocks ∧ Q D css)
    (h : inBlock p s = .ok (cs, s')) :
    SKeeps σ (σ.adopt σ') s s' ∧ NewsN dm ctx os s s' ∧ ∃ D css,
      ((D = [] ∧ cs = seqs css) ∨ (D ≠ [] ∧ cs = .block D (seqs css))) ∧ Q D css := by
  unfold inBlock inScope at h
  simp only [bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
    pure, StateT.pure, Except.pure] at h
  split at h
  · cases h
  rename_i r hr
  split at hr
  · cases hr
  rename_i v heq
  obtain ⟨css, s2⟩ := v
  cases hr
  have H := fun h1 h2 h3 h4 h5 h6 h7 => hp _ css s2 h1 h2 h3 h4 h5 h6 h7 heq
  obtain ⟨k, hw, D, hb2, hq⟩ :=
    H (fun env' h' => by
        have := h'.push (s' := { s with blocks := [] :: s.blocks, ids := [] :: s.ids, tags := [] :: s.tags }) rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl rfl rfl rfl
        exact this.enter)
      ⟨fun tg => by simp, fun tg h => by simp at h, by simp⟩ (by exact rfl)
      rfl (by have := ha.scope; simp only [List.length_cons]; cases hs : s.ids with
        | nil => exact absurd hs this
        | cons _ _ => simp) rfl (fun _ => rfl)
  have i2 := k.ids
  have tg2 := k.tags
  simp only [List.drop_succ_cons, List.drop_zero] at i2 tg2
  simp only at h
  rw [hb2] at h
  simp only [List.head?_cons] at h
  have ks : SKeeps σ (σ.adopt σ') s
      { s2 with ids := s2.ids.drop 1, tags := s2.tags.drop 1, blocks := s.blocks } :=
    ⟨by simp [i2], k.dm, rfl, k.guard, k.swk, k.ret, k.used, k.glob, by simp [tg2],
      k.prog, TyAg.of (k.ty.peq rfl rfl rfl rfl) rfl rfl rfl rfl rfl rfl rfl, k.ext, rfl, rfl, rfl, k.undot⟩
  rcases D with _ | ⟨d, D⟩ <;> simp only [StateT.pure, Except.pure, pure, Except.ok.injEq,
    Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact ⟨ks, hw, [], css, .inl ⟨rfl, rfl⟩, hq⟩
  · exact ⟨ks, hw, d :: D, css, .inr ⟨List.cons_ne_nil _ _, rfl⟩, hq⟩

/-- A `for` statement with a declaration as the block it is equivalent
to (§6.8.5.3p1), and any other statement as itself. -/
def unForDecl : Ast.Stmt → Ast.Stmt
  | .forDecl d c st b => .compound (forBlock d c st b)
  | s => s

theorem hasL_unForDecl {t : Tgt} : ∀ {s : Ast.Stmt}, hasL dm σ t (unForDecl s) = hasL dm σ t s
  | .forDecl .. => by simp [unForDecl, hasL, hasLI, forBlock]
  | .labeled .. | .case .. | .default .. | .compound .. | .expr .. | .ifThen .. | .ifElse ..
  | .switch .. | .while .. | .doWhile .. | .for .. | .goto .. | .continue | .break
  | .return .. => rfl

/-- An execution of a `for` statement with a declaration is one of its
block. -/
theorem LExec.unForDecl {m : Mem} {s : Ast.Stmt} {t : Option Tgt} {r : LRes}
    (h : LExec dm σ m s t r) : LExec dm σ m (unForDecl s) t r := by
  cases s with
  | forDecl d c st b => cases h with | forDecl h => exact h
  | _ => exact h

mutual
theorem LRun.unForDecl : ∀ {m s t r}, LRun dm σ m s t r → LRun dm σ m (unForDecl s) t r
  | _, _, _, _, .run h0 hc => .run h0.unForDecl (LCatch.unForDecl hc)

theorem LCatch.unForDecl : ∀ {s r0 r}, LCatch dm σ s r0 r → LCatch dm σ (unForDecl s) r0 r
  | _, _, _, .pass h => .pass fun l m e => by rw [hasL_unForDecl]; exact h l m e
  | _, _, _, .again hl hr => .again (by rw [hasL_unForDecl]; exact hl) (LRun.unForDecl hr)
end

/-- A `for` statement with a declaration agrees with a core statement
as the block it is equivalent to does (§6.8.5.3p1). -/
theorem agreeL_forDecl {k : IntKind} {cs : Stmt} {d : Ast.Decl} {c st : Option Ast.Expr}
    {b : Ast.Stmt} (h : AgreeL dm σ k ctx env cs (.compound (forBlock d c st b))) :
    AgreeL dm σ k ctx env cs (.forDecl d c st b) :=
  ⟨fun m t r hm hr hk hf => h.fwd m t r hm hr.unForDecl hk hf,
    fun t hk => by rw [h.lab t hk, ← hasL_unForDecl (s := .forDecl d c st b)]; rfl, h.caseIn,
    fun hK m n m' hm hh => by cases hh with | forDecl h' => exact h.loop hK m n m' hm h'⟩

/-- The elaborator on a `for` statement, but for its block (`Elab.forStmt`), with
`ih` for its body. -/
theorem forL_ok (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} {i c st : Option Ast.Expr}
    {b : Ast.Stmt} {s s' : Elab.St} {cs : Stmt}
    (hok : lstmtOk dm σ (.for i c st b) = true) (ha : PAgrees dm σ s ctx env)
    (ih : ∀ s1 cs s2, lstmtOk dm σ b = true → PAgrees dm σ s1 ctx env →
      elabStmt n b s1 = .ok (cs, s2) →
      SKeeps σ (tagsS dm σ b) s1 s2 ∧ AgreeL dm σ (topK s1) ctx env cs b ∧
        NewsN dm ctx (fun nm => statsS dm σ nm b) s1 s2)
    (he : forStmt i c st (elabStmt n b) s = .ok (cs, s')) :
    SKeeps σ (tagsS dm σ (.for i c st b)) s s' ∧ AgreeL dm σ (topK s) ctx env cs (.for i c st b) ∧
      NewsN dm ctx (fun nm => statsS dm σ nm (.for i c st b)) s s' := by
  unfold forStmt at he
  simp only [lstmtOk] at hok
  simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hoi, hoc⟩, hos⟩, hob⟩ := hok
  split at he
  · cases he
  rename_i v heq
  obtain ⟨ci, s1⟩ := v
  obtain ⟨k1, hi⟩ := mapM_effectP_ok hs hc ha hoi heq
  split at he
  · cases he
  rename_i v heq2
  obtain ⟨cc, s2⟩ := v
  obtain ⟨k2, hcc⟩ := mapM_condP_ok hs hc (ha.keep k1) hoc heq2
  split at he
  · cases he
  rename_i v heq3
  obtain ⟨cst, s3⟩ := v
  obtain ⟨k3, hst⟩ := mapM_effectP_ok hs hc ((ha.keep k1).keep k2) hos heq3
  split at he
  · cases he
  rename_i v heq4
  obtain ⟨cb, s4⟩ := v
  cases he
  obtain ⟨k4, hb, hw⟩ := inLoopL_ok (Q := fun cb => AgreeL dm σ (topK s3) ctx env cb b)
    (((ha.keep k1).keep k2).keep k3) (fun s1' x s2 ha1 ht hp =>
      let ⟨kk, hh, hw⟩ := bodyL_ok ha1 (fun s1 cs s2 ha1 hp => ih s1 cs s2 hob ha1 hp) hp
      ⟨kk, hh.retop ht, hw⟩) heq4
  refine ⟨((k1.trans k2).trans k3).sthen ha.tyAg k4, ?_, ((hw.after k3.objs k3.unit).after k2.objs k2.unit).after k1.objs k1.unit |>.congr
    fun nm => by simp [statsS]⟩
  have hb' := hb.retop ((k1.trans k2).trans k3).topK
  cases i with
  | none =>
    simp only [Option.mapM, pure, StateT.pure, Except.pure] at heq
    cases heq
    exact agreeL_for_loop hcc hst hb'
  | some i =>
    simp only [Option.mapM, Functor.map, StateT.map, bind, Except.bind, pure,
      Except.pure] at heq
    split at heq
    · cases heq
    cases heq
    exact agreeL_for_init hi hcc hst hb'

/-- Statements in sequence, each of which runs as its function says:
they run as the functions one after the other (§6.8.3p2). -/
theorem RunP.seqsF : ∀ (l : List (Stmt × (Mem → Except Err Mem))), l ≠ [] →
    (∀ x ∈ l, RunP dm ctx env x.1 x.2) →
    RunP dm ctx env (seqs (l.map (·.1))) fun m => l.foldlM (fun m x => x.2 m) m
  | [], h, _ => absurd rfl h
  | [a], _, h => (h a (List.mem_singleton_self a)).congr fun m => by
      simp only [List.foldlM_cons, List.foldlM_nil]
      cases a.2 m <;> rfl
  | a :: b :: l, _, h => by
    have := (h a (List.mem_cons_self ..)).seqs_cons (l := (b :: l).map (·.1)) (by simp)
      (RunP.seqsF (b :: l) (by simp) fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact this.congr fun m => by simp only [List.foldlM_cons]; rfl

/-- The bytes that hold the bit-fields of a new object: the elaborator's
stores (`Elab.bitZero`) are those of `lbitRuns`, and it keeps its state. -/
theorem bitZero_new (hs : PSane dm) (hc : ctx.dm = dm) {s s' : Elab.St} (ha : PAgrees dm σ s ctx env)
    {t : CType} {core : Ident} {r : List Expr} (hn : lnewOk dm σ.tags t = true)
    (h : bitZero fuel t (.var core) s = .ok (r, s')) :
    s' = s ∧ ∃ Z, SLeaves dm σ ctx env (.var core) Z (lbitRuns dm σ.tags t) ∧ r = Z.map zassign := by
  by_cases hb : lnoBits σ.tags fuel t = true
  · rw [bitZero_lnoBits hb ha.tenv] at h
    cases h
    exact ⟨rfl, [], by rw [lbitRuns, if_pos hb]; exact .nil, rfl⟩
  · have hag : laggOk dm σ.tags lfuel t = true := by
      simpa [lnewOk, hb] using hn
    rw [lbitRuns, if_neg hb]
    exact bitZero_ok hs hc fuel lfuel t 0 (.var core) [] s s' r ha hag (Nat.le_refl _) LvAt.nil h

/-- **A declaration without an initializer** (§6.2.4p6): what the elaborator
gives for it runs as `lundefB` says. -/
theorem bitZero_run (hs : PSane dm) (hc : ctx.dm = dm) {s s' : Elab.St} (ha : PAgrees dm σ s ctx env)
    {t : CType} {core : Ident} {p : Pointer} {r : List Expr} {sz a : Nat} (hn : lnewOk dm σ.tags t = true)
    (hsz : sizeAlign dm σ.tags t = some (sz, a))
    (hp : (env.lookup core <|> ctx.globals.lookup core) = some p)
    (h : bitZero fuel t (.var core) s = .ok (r, s')) :
    RunP dm ctx env (seqs (.uninit core t :: r.map Stmt.expr)) fun m => lundefB dm σ m p t := by
  obtain ⟨-, Z, hZ, rfl⟩ := bitZero_new hs hc ha hn h
  obtain ⟨L, f1, f2, f3⟩ := hZ.effP hs hc ha.fst hp
  have hu : RunP dm ctx env (.uninit core t) fun m => lift (lundef dm σ.tags m p t) := by
    intro m hm m' hx
    have hx := lift_eq_ok.1 hx
    have hx' := hx
    simp only [lundef, hsz] at hx'
    exact ⟨hm.store hx', 0, fun f _ => by rw [exec_uninit hc ha.ctenv hp hsz, hx]⟩
  have hR := RunP.seqsF ((Stmt.uninit core t, fun m => lift (lundef dm σ.tags m p t)) ::
      L.map fun x => (Stmt.expr x.1, x.2)) (by simp) fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hu
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact (f2 z hz).runP
  have hmap : (((Stmt.uninit core t, fun m => lift (lundef dm σ.tags m p t)) ::
      L.map fun x => (Stmt.expr x.1, x.2)).map (·.1)) = .uninit core t :: (Z.map zassign).map Stmt.expr := by
    have f1' : L.map (·.1) = Z.map zassign := f1
    rw [← f1']
    simp [List.map_map, Function.comp_def]
  rw [hmap] at hR
  refine hR.congr fun m => ?_
  simp only [List.foldlM_cons, lundefB]
  cases lift (lundef dm σ.tags m p t) with
  | error _ => rfl
  | ok m1 =>
    simp only [bind, Except.bind]
    rw [← f3 m1]
    clear hR hmap f1 f2 f3
    induction L generalizing m1 with
    | nil => rfl
    | cons a L ih =>
      simp only [List.map_cons, List.foldlM_cons]
      cases a.2 m1 with
      | error _ => rfl
      | ok m2 => exact ih m2

theorem seqs_noLabel : ∀ (l : List Stmt), (∀ a ∈ l, ∀ lb, a.hasLabel lb = false) →
    ∀ lb, (seqs l).hasLabel lb = false
  | [], _, _ => rfl
  | [a], h, lb => h a (List.mem_singleton_self a) lb
  | a :: b :: l, h, lb => by
    simp only [seqs, Stmt.hasLabel, h a (List.mem_cons_self ..), Bool.false_or]
    exact seqs_noLabel (b :: l) (fun x hx => h x (List.mem_cons_of_mem _ hx)) lb

theorem lok_bind {x : String} {t : CType} {c : Qual} (p : Pointer) :
    lok dm (σ.bind x (.obj t c p)) = lok dm (σ.bind x (.obj t c default)) := by
  funext t' e
  simp only [lok, linitOk_bind]

theorem autoInit_ty {t : CType} {c' : Qual} {lv : Expr} (hinc : isIncompleteArray t = false)
    {i : Ast.Init} {s s' : Elab.St} {r : List Stmt × CType}
    (h : autoInit { ty := t, const := c'.const, volatile := c'.volatile } lv i s = .ok (r, s')) : r.2 = t := by
  unfold autoInit at h
  obtain ⟨⟨⟨leaves, used⟩, s0⟩, -, h⟩ := bind_ok.1 h
  obtain ⟨⟨⟨out, ty⟩, s2⟩, h2, h⟩ := bind_ok.1 h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [autoStores_ty h2]
  simp only [completeArray]
  split
  · simp [isIncompleteArray] at hinc
  · rfl

theorem scratchPtr_bind_isSome {x : String} {t : CType} {c : Qual} (p p' : Pointer) :
    (scratchPtr (σ.bind x (.obj t c p))).isSome = (scratchPtr (σ.bind x (.obj t c p'))).isSome := by
  unfold scratchPtr PEnv.bind
  by_cases hx : scratchId = x
  · simp only [hx, ↓reduceIte]
    split <;> split <;> simp_all
  · simp [hx]

/-- A declaration of the fragment whose initializer is a list, of an
array, a structure or a union: the core initializes the object as
`linitI` says (§6.7.9p10, p17–p21). The identifier denotes the object of
the declared type `t` in its initializer (§6.2.1p7), and of the type
the initializer completes, `ldim`, after it (§6.7.9p22). -/
theorem elabDecl_list (hs : PSane dm) (hc : ctx.dm = dm) {d : Ast.Decl} {x : String}
    {t : CType} {c : Qual} {items : List Ast.InitItem} {b : Bool} {s s' : Elab.St}
    {out : List Stmt} (ha0 : PAgrees dm σ s ctx env)
    (hd : ldecl (lsizeT dm σ) σ.stags σ.tds d = some (x, t, c, some (.list items b)))
    (hio : linitDOk dm (σ.bind x (.obj t c default)) x
      (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some (.list items b))) (.list items b) = true)
    (hot : objTy σ.tags (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some (.list items b))) = true)
    (hl : 2 ≤ s.ids.length) (h : DeclRun σ.stags σ.tds d s out s') :
    ∃ core, core ∉ s.used ∧ s.isGlobalName core = false ∧ ∃ s7 cs, out = [cs] ∧
      s' = { s7 with
        ids := bindIds s7.ids x (.var core ⟨ldim dm (σ.ecsIn x) σ.tags σ.bits t (some (.list items b)), c.const, c.volatile⟩ false)
        blocks := addBlock s7.blocks core (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some (.list items b))) } ∧
      ∀ (p : Pointer) (env' : C.Env),
        PAgrees dm (σ.bind x (.obj t c p)) { s with
          used := core :: s.used
          ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false) } ctx env' →
        (env'.lookup core <|> ctx.globals.lookup core) = some p →
        PKeeps { s with
          used := core :: s.used
          ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false) } s7 ∧
        InitP dm (σ.bind x (.obj t c p)) ctx env' cs x (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some (.list items b))) p
          (.list items b) := by
  obtain ⟨hio, hcv⟩ : linitIOk dm (σ.bind x (.obj t c default))
      (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some (.list items b))) (.list items b) = true ∧
      c.volatile = false := by
    simp only [linitDOk, volId_bind, Bool.and_eq_true] at hio
    refine ⟨hio.1, ?_⟩
    have := hio.2
    revert this
    cases c.volatile
    · intro _; rfl
    · split <;> simp_all
  -- the list: the leaves of the surface semantics
  have hio' := hio
  simp only [linitIOk, Bool.and_eq_true] at hio'
  obtain ⟨⟨hag, hagg⟩, hls⟩ := hio'
  rw [PEnv.bind_obj_ecs] at hls
  have hTt := ldim_ne (dm := dm) (ec := σ.ecsIn x) (E := σ.tags) (B := σ.bits) (some (.list items b)) (t := t)
  generalize hT : ldim dm (σ.ecsIn x) σ.tags σ.bits t (some (.list items b)) = T at hag hagg hls hot hTt ⊢
  have hagg' : (∃ e len, T = .array e len) ∨ (∃ k tag, T = .composite k tag) := by
    revert hagg; cases T <;> simp
  rcases hsl : lobj dm (σ.ecsIn x) (σ.bind x (.obj t c default)).tags (σ.bind x (.obj t c default)).bits (lok dm (σ.bind x (.obj t c default)))
    lfuel T 0 [] (.list items b) with _ | sls
  · rw [hsl] at hls; cases hls
  rw [hsl] at hls
  simp only [Bool.and_eq_true] at hls
  obtain ⟨⟨⟨hne, hpkok⟩, hall⟩, hwh⟩ := hls
  -- the declared type: as `T`, or an array of unknown size (§6.7.6.2p4)
  have hcase : (t = T ∧ ∀ e, t ≠ .array e 0) ∨ ∃ e N, t = .array e 0 ∧ T = .array e N := by
    by_cases ht : ∀ e, t ≠ .array e 0
    · exact .inl ⟨(hTt ht).symm, ht⟩
    · obtain ⟨e, rfl⟩ : ∃ e, t = .array e 0 :=
        Classical.byContradiction fun hc' => ht fun e he => hc' ⟨e, he⟩
      rcases hagg' with ⟨e', N, rfl⟩ | ⟨k, tag, rfl⟩
      · refine .inr ⟨e, N, rfl, ?_⟩
        simp only [ldim] at hT
        split at hT <;> (injection hT with h1 _; rw [h1])
      · exfalso
        simp only [ldim] at hT
        split at hT <;> cases hT
  have hagt : (∃ e len, t = .array e len) ∨ (∃ k tag, t = .composite k tag) := by
    rcases hcase with ⟨rfl, -⟩ | ⟨e, N, rfl, -⟩
    · exact hagg'
    · exact .inl ⟨_, _, rfl⟩
  -- the declaration
  obtain ⟨specs, dr, i0, rfl, hi, hdr⟩ := ldecl_some hd
  obtain ⟨ps0, t0, c0, hb, hD⟩ := ldeclr_elab hdr
  obtain ⟨i1, rfl, hi1⟩ : ∃ i1, i0 = some i1 ∧ unbraceAt t i1 = .list items b := by
    cases i0 with
    | none => cases hi
    | some i1 =>
      simp only [Option.map_some, Option.some.injEq] at hi
      exact ⟨_, rfl, hi.symm⟩
  obtain ⟨core, hcu, hcg, stmts, T', s3, hauto, rfl, s4, hs4, rfl⟩ : ∃ core, core ∉ s.used ∧
      s.isGlobalName core = false ∧ ∃ stmts T' s3,
      autoInit { ty := t, const := c.const, volatile := c.volatile } (.var core)
        i1 { s with
        used := core :: s.used
        ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false) } =
        .ok ((stmts, T'), s3) ∧
      out = [litSel x (seqs stmts) .skip] ∧ ∃ s4, s4 = litSel x s3 { s with
          used := core :: s.used
          ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false) } ∧
      s' = { s4 with
        ids := bindIds s4.ids x (.var core ⟨T', c.const, c.volatile⟩ false)
        blocks := addBlock s4.blocks core T' } := by
    obtain ⟨_, _, info, he, hi', h⟩ := h
    cases he
    cases hi' _ _ _ hb
    exact elabDecl_baseAuto hl
      (hD s (sizeOk_lsizeT hs.sane ha0.sz) ha0.stag ha0.tdef)
      (by rcases hagt with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl) h
  have hsl' : ∀ p, lobj dm (σ.bind x (.obj t c p)).ecs
      (σ.bind x (.obj t c p)).tags
      (σ.bind x (.obj t c p)).bits
      (lok dm (σ.bind x (.obj t c p))) lfuel T 0 [] (.list items b) =
      some sls := by
    intro p; rw [lok_bind, PEnv.bind_obj_ecs]; exact hsl
  -- the leaves of the elaborator, and the elements they use
  have hauto' := hauto
  unfold autoInit at hauto'
  obtain ⟨⟨⟨leaves, used⟩, s0⟩, hO, hauto'⟩ := bind_ok.1 hauto'
  replace hO := initObject_ub hagt hi1 hO
  have hLv : ∀ p env', PAgrees dm (σ.bind x (.obj t c p)) { s with
        used := core :: s.used
        ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false) } ctx env' →
      Leaves dm (σ.bind x (.obj t c p)) ctx env' fuel (.var core)
        { s with
          used := core :: s.used
          ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false) }
        leaves sls s0 ∧ completeArray t used = T := by
    intro p env' ha
    clear hauto hauto'
    rcases hcase with ⟨rfl, hne'⟩ | ⟨e, N, rfl, rfl⟩
    · refine ⟨(flat_claims hs hc (elabBelow hs hc fuel) (.var core) fuel (Nat.le_refl _)).1 lfuel
        (Nat.le_refl _) lfuel t 0 (.var core) [] _ _ _ _ sls
        ha hag LvAt.nil (hsl' p) hO, ?_⟩
      clear hO hag hagg' hsl hsl' hT hTt hagt hi1
      cases t with
      | array e n =>
        cases n with
        | zero => exact absurd rfl (hne' e)
        | succ n => rfl
      | _ => rfl
    · obtain ⟨hN0, hNl⟩ := laggOk_arr (M := 99999) hag
      obtain ⟨hsp, hstr⟩ := ldim_span hN0 hNl hsl hwh hT
      obtain ⟨hu, hL⟩ := initObject_unknown (K := fuel) (n := 99999) (M := 99999) hs hc
        (by decide) ha hag (hsl' p)
        hsp hstr hO
      simp only at hu
      exact ⟨hL, by rw [hu]; rfl⟩
  obtain ⟨⟨⟨es, ty⟩, s2⟩, hAS, hauto'⟩ := bind_ok.1 hauto'
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hauto'
  obtain ⟨⟨rfl, hty⟩, rfl⟩ := hauto'
  subst ty
  have hty' := autoStores_ty hAS
  -- the type the initializer completes, in a core environment with the object
  have ha1 : PAgrees dm (σ.bind x (.obj t c default)) { s with
      used := core :: s.used
      ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false) } ctx
      ((core, default) :: env) := by
    have := ha0.bindObj (x := x) (t := t) (c := c) (core := core)
      (p := default) (env' := (core, default) :: env) s.blocks (fun c' hc' => by
        have hne' : c' ≠ core := by
          rintro rfl
          rcases hc' with hc' | hc'
          · exact hcu hc'
          · rw [hcg] at hc'; cases hc'
        simp [List.lookup, beq_eq_false_iff_ne.2 hne'])
      (by simp [List.lookup]) (fun c' hc' => by
        have hne' : c' ≠ core := by rintro rfl; rw [hcg] at hc'; cases hc'
        simp [List.lookup, beq_eq_false_iff_ne.2 hne', ha0.envg c' hc'])
    exact this
  have hTT : T' = T := hty'.trans (hLv default _ ha1).2
  subst hTT
  have hAS' : autoStores { ty := T', const := c.const, volatile := c.volatile } (.var core) leaves used
      s0 = .ok ((es, T'), s2) := by
    rcases hcase with ⟨rfl, -⟩ | ⟨e, N, rfl, rfl⟩
    · exact hAS
    · obtain ⟨hN0, -⟩ := laggOk_arr (M := 99999) hag
      simp only [completeArray] at hty'
      injection hty' with _ hu
      subst hu
      rw [← autoStores_arr hN0]
      exact hAS
  refine ⟨core, hcu, hcg, s4, _, rfl, rfl, fun p env' ha hp => ?_⟩
  have hL := (hLv p env' ha).1
  have hio2 : linitIOk dm (σ.bind x (.obj t c p)) T' (.list items b) = true := by
    rw [linitIOk_bind, ← hT]; exact hio
  obtain ⟨rfl, -, hne', L, rfl, l2, l3⟩ :=
    listStores hs hc (elabBelow hs hc fuel) ha hio2 (hsl' p) hL hp hcv hAS'
  refine ⟨hs4 ▸ (hL.keeps hs hc (elabBelow hs hc fuel) ha).sel, InitP.sel (by simpa using hcv) (seqs_noLabel _ fun a ha lb => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha; rfl) ?_⟩
  have hR := RunP.seqsF (L.map fun x => (Stmt.expr x.1, x.2)) (by
      intro h; exact hne' (by simpa using h)) fun y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact (l2 z hz).runP
  have hmap : (L.map fun x => (Stmt.expr x.1, x.2)).map (·.1) =
      (L.map (·.1)).map Stmt.expr := by
    simp only [List.map_map, Function.comp_def]
  rw [hmap] at hR
  refine hR.congr fun m => ?_
  rw [← l3 m]
  generalize L = L0
  induction L0 generalizing m with
  | nil => rfl
  | cons a L0 ih =>
    simp only [List.map_cons, List.foldlM_cons]
    cases a.2 m with
    | error _ => rfl
    | ok m1 => exact ih m1

/-- What the elaborator gives for a declaration of the fragment with an
initializer: a core object whose name no object in scope or of the
program has, and one core statement that initializes it, elaborated in
the scope of the identifier (§6.2.1p7, §6.7.9). -/
theorem elabDecl_initP (hs : PSane dm) (hc : ctx.dm = dm) {d : Ast.Decl} {x : String}
    {t : CType} {c : Qual} {i : Ast.Init} {s s' : Elab.St} {out : List Stmt}
    (ha : PAgrees dm σ s ctx env)
    (hd : ldecl (lsizeT dm σ) σ.stags σ.tds d = some (x, t, c, some i))
    (hdo : ldeclOk dm σ x (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) = true)
    (hio : linitDOk dm (σ.bind x (.obj t c default)) x (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) i = true)
    (hl : 2 ≤ s.ids.length) (h : DeclRun σ.stags σ.tds d s out s') :
    ∃ core, core ∉ s.used ∧ s.isGlobalName core = false ∧ ∃ s7 cs, out = [cs] ∧
      s' = { s7 with
        ids := bindIds s7.ids x (.var core ⟨ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i), c.const, c.volatile⟩ false)
        blocks := addBlock s7.blocks core (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) } ∧
      ∀ (p : Pointer) (env' : C.Env),
        PAgrees dm (σ.bind x (.obj t c p)) { s with
          used := core :: s.used
          ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false) } ctx env' →
        (env'.lookup core <|> ctx.globals.lookup core) = some p →
        PKeeps { s with
          used := core :: s.used
          ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false) } s7 ∧
        InitP dm (σ.bind x (.obj t c p)) ctx env' cs x (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) p i := by
  have hot : objTy σ.tags (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) = true := by
    simp only [ldeclOk, Bool.and_eq_true] at hdo
    exact hdo.1.2
  cases i with
  | expr e =>
    -- an expression initializes no array (§6.7.9p16): the type is the declared one
    have hT : ldim dm (σ.ecsIn x) σ.tags σ.bits t (some (.expr e)) = t := by
      refine ldim_ne _ fun e' he => ?_
      subst he
      have hio' : linitOk dm (σ.bind x (.obj (.array e' 0) c default))
          (ldim dm (σ.ecsIn x) σ.tags σ.bits (.array e' 0) (some (.expr e))) e = true := by
        simp only [linitDOk, linitIOk, Bool.and_eq_true] at hio; exact hio.1
      have : ∃ N, ldim dm (σ.ecsIn x) σ.tags σ.bits (.array e' 0) (some (.expr e)) = .array e' N := by
        simp only [ldim]
        split
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      obtain ⟨N, hN⟩ := this
      rw [hN] at hio'
      simp only [linitOk] at hio'
      split at hio' <;> simp_all
    rw [hT] at hot hio ⊢
    obtain ⟨hio', hvi⟩ : linitOk dm (σ.bind x (.obj t c default)) t e = true ∧
        (c.volatile = true → VolInit t) := by
      simp only [linitDOk, linitIOk, volId_bind, Bool.and_eq_true] at hio
      refine ⟨hio.1, fun hv => ?_⟩
      have := hio.2
      simp only [hv, Bool.not_true, Bool.false_or] at this
      split at this
      · exact .inl ⟨_, rfl⟩
      · exact .inr (.inl ⟨_, _, rfl⟩)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl))
      · cases this
    obtain ⟨core, hcu, hcg, nf, v0, s5, v, s6, val, s7, h5, h6, h7, rfl, s8, hs8, rfl⟩ :=
      elabDecl_init hs.sane ha hd (linitOk_cases hio') hvi hl h
    refine ⟨core, hcu, hcg, s8, _, rfl, rfl, fun p env' ha hp => ?_⟩
    have hio'' : linitOk dm (σ.bind x (.obj t c p)) t e = true := by
      rw [linitOk_bind]; exact hio'
    by_cases hv : c.volatile = true
    · obtain ⟨k, rfl⟩ | ⟨q, u, rfl⟩ | rfl | rfl := hvi hv
      · obtain ⟨k', hE⟩ := elabStoreV_ok hs hc (elabBelow hs hc (nf + 1)) ha hio'' (QL.var hp)
          (Nat.lt_succ_self nf) h5 h6 h7
        refine ⟨hs8 ▸ k'.sel, InitP.selD (fun _ => rfl) ?_⟩
        simp only [hv, initStore]
        exact hE.runP.congr fun _ => by simp [hv]
      · obtain ⟨k', hE⟩ := elabStoreVP_ok hs hc (elabBelow hs hc (nf + 1)) ha hio'' hot (QL.var hp)
          (Nat.lt_succ_self nf) h5 h6 h7
        refine ⟨hs8 ▸ k'.sel, InitP.selD (fun _ => rfl) ?_⟩
        simp only [hv, initStore]
        exact hE.runP.congr fun _ => by simp [hv]
      all_goals
        obtain ⟨k', hE⟩ := elabStoreVF_ok hs hc (elabBelow hs hc (nf + 1)) rfl ha hio'' (QL.var hp)
          (Nat.lt_succ_self nf) h5 h6 h7
        refine ⟨hs8 ▸ k'.sel, InitP.selD (fun _ => rfl) ?_⟩
        simp only [hv, initStore]
        exact hE.runP.congr fun _ => by simp [hv]
    simp only [Bool.not_eq_true] at hv
    obtain ⟨k, hE⟩ := elabStore_ok hs hc (elabBelow hs hc (nf + 1)) ha hio'' hot (QL.var hp)
      (Nat.lt_succ_self nf) h5 h6 h7
    replace hE := hE Same.settled
    refine ⟨hs8 ▸ k.sel, InitP.sel (by simpa using hv) (fun _ => rfl) ?_⟩
    simp only [hv, initStore_nv]
    exact hE.runP.congr fun _ => rfl
  | list items b => exact elabDecl_list hs hc ha hd hio hot hl h

/-! ## Structure and union types declared in blocks -/

/-- A new tag for a type declared in a block (`Elab.newBlockTag`): the
next of the numbered tags, which no type, no member and no tag before
it has. -/
theorem newBlockTag_ok {x : String} {k : CompositeKind} {s s' : Elab.St} {c : String}
    (h : newBlockTag x k s = .ok (c, s')) :
    c = blockTag x s.tagCount ∧ (∀ k', s.tenv.find? k' c = none) ∧
      (∀ k' f, s.memberQuals.lookup (k', c, f) = none) ∧
      s' = { s with coreTags := c :: s.coreTags, tagSrc := (c, k, x, s.unit) :: s.tagSrc,
                    tagCount := s.tagCount + 1 } := by
  unfold newBlockTag at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, pure, Except.pure] at h
  split at h
  · exact absurd h err_bind_ok
  rename_i hc
  simp only [StateT.bind, StateT.set, StateT.pure] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.any_eq_false, beq_iff_eq] at hc
  refine ⟨rfl, fun k' => ?_, fun k' f => ?_, rfl⟩
  · simp only [TypeEnv.find?, List.find?_eq_none, Bool.and_eq_true, beq_iff_eq, not_and]
    intro ci hci _ ht
    exact hc.1.2 ci hci ht
  · rcases hl : s.memberQuals.lookup (k', blockTag x s.tagCount, f) with _ | v
    · rfl
    · exfalso
      have key : ∀ (l : List ((CompositeKind × String × String) × Bool × Bool)),
          l.lookup (k', blockTag x s.tagCount, f) = some v → ∃ p ∈ l, p.1.2.1 = blockTag x s.tagCount := by
        intro l hl
        induction l with
        | nil => simp at hl
        | cons p l ih =>
          rw [List.lookup_cons] at hl
          split at hl
          · rename_i he
            simp only [beq_iff_eq] at he
            exact ⟨p, List.mem_cons_self .., by rw [← he]⟩
          · obtain ⟨q, hq, hq'⟩ := ih hl
            exact ⟨q, List.mem_cons_of_mem _ hq, hq'⟩
      obtain ⟨p, hp, hp'⟩ := key _ hl
      exact hc.2 p hp hp'

/-- A declaration `struct x;` or `union x;` in a block (§6.7.2.3p7): if
the tag is declared in the innermost block, nothing; otherwise a new
type, of the next numbered tag, which the tag declares there. -/
theorem elabDecl_fwd {u : Bool} {x : String} {s s' : Elab.St} {out : List Stmt}
    (hl : 2 ≤ s.ids.length) (h : elabDecl (.decl [.suRef u x] []) s = .ok (out, s')) :
    out = [] ∧ ((s.tags.head?.bind (·.lookup x) = none ∧ ∃ c s1,
        newBlockTag x (if u then .union else .struct) s = .ok (c, s1) ∧
        bindTag x { isEnum := false, kind := if u then .union else .struct, core := c } s1 =
          .ok ((), s')) ∨
      ((s.tags.head?.bind (·.lookup x)).isSome = true ∧ s' = s)) := by
  unfold elabDecl at h
  simp only [bind, StateT.bind, Except.bind, atFileScope, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.pure, lookupTagHere] at h
  have hf : decide (s.ids.length ≤ 1) = false := by simp; omega
  simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
  generalize hk : (if u then CompositeKind.union else .struct) = k at h ⊢
  rcases ht : s.tags.head?.bind (·.lookup x) with _ | ti
  · simp only [ht] at h
    obtain ⟨c, s1, hv, h⟩ := stbind_ok h
    obtain ⟨⟨⟩, s2, hb, h⟩ := stbind_ok h
    simp only [StateT.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, .inl ⟨rfl, c, s1, hv, hb⟩⟩
  · simp only [ht] at h
    split at h
    · exact absurd h err_bind_ok
    · cases h
      exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩

/-- A declaration in a block that defines a structure or union type
(§6.7.2.1), with a tag or with a declarator (§6.7p2): its declaration
specifiers, then its declarators. -/
theorem elabDecl_suDef {u : Bool} {x : Option String} {members : List Ast.StructDecl}
    {ds : List Ast.InitDeclarator} {s s' : Elab.St} {out : List Stmt} (hl : 2 ≤ s.ids.length)
    (hx : x.isSome = true ∨ ds ≠ [])
    (h : elabDecl (.decl [.su u x members] ds) s = .ok (out, s')) :
    ∃ info s1, elabSpecs fuel [.su u x members] s = .ok (info, s1) ∧
      (if info.alignas && !info.threadLocal && (info.storage.isNone || info.storage == some "auto") then
        elabAligned info ds else elabDeclarators false info ds) s1 = .ok (out, s') := by
  unfold elabDecl at h
  simp only [bind, StateT.bind, Except.bind, atFileScope, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.pure] at h
  have hf : decide (s.ids.length ≤ 1) = false := by simp; omega
  suffices H : StateT.bind (elabSpecs fuel [.su u x members])
      (fun info => if info.alignas && !info.threadLocal && (info.storage.isNone || info.storage == some "auto") then
        elabAligned info ds else elabDeclarators false info ds) s = .ok (out, s') by
    simp only [StateT.bind] at H
    obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 H
    exact ⟨info, s1, h1, h⟩
  rcases hx with hx | hx
  · obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 hx
    simp only [hf, List.any_cons, List.any_nil, Bool.or_false, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · cases ds with
    | nil => exact absurd rfl hx
    | cons _ _ =>
      simp only [hf, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      exact h

/-- A declaration in a block of objects of a structure or union type by
its tag, whose specifiers give `info` and change nothing: its
declarators. -/
theorem elabDecl_suRef {u : Bool} {x : String} {ds : List Ast.InitDeclarator} {s : Elab.St}
    {info : SpecInfo} (hl : 2 ≤ s.ids.length) (hds : ds ≠ [])
    (hal : info.alignas = false) (hsp : elabSpecs fuel [.suRef u x] s = .ok (info, s)) :
    elabDecl (.decl [.suRef u x] ds) s = elabDeclarators false info ds s := by
  unfold elabDecl
  simp only [bind, StateT.bind, Except.bind, atFileScope, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.pure]
  have hf : decide (s.ids.length ≤ 1) = false := by simp; omega
  cases ds with
  | nil => exact absurd rfl hds
  | cons d ds =>
    simp only [hf, List.any_cons, List.any_nil, Bool.or_false, Bool.not_true, Bool.and_false,
      List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    simp only [StateT.bind, hsp, bind, Except.bind, hal, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]

/-- What the elaborator gives for block items, for which the block allocates objects
of the types `L`. -/
abbrev ItemsT (dm : DataModel) (ctx : Ctx Stmt) (L : List CType) (σ : PEnv) (items : List Ast.BlockItem)
    (s : Elab.St) (css : List Stmt) (s' : Elab.St) (B : List (Ident × CType))
    (bs : List (List (Ident × CType))) : Prop :=
  IKeeps σ (tagsI dm σ items) s s' ∧ NewsN dm ctx (fun nm => statsI dm σ nm items) s s' ∧ ∃ D, s'.blocks = (B ++ D) :: bs ∧
    D.map (·.2) = L ∧ (D.map (·.1)).Nodup ∧
    (∀ c ∈ D.map (·.1), c ∉ s.used ∧ s.isGlobalName c = false) ∧
    (∀ c ∈ D.map (·.1), c ∈ s'.used) ∧
    ∀ env' ps, PAgrees dm σ s ctx env' → Pend env' D ps →
      AgreeLI dm σ ps (topK s) ctx env' (seqs css) items

/-- What the elaborator gives for block items: the claim of the
induction for them. -/
abbrev ItemsC (dm : DataModel) (ctx : Ctx Stmt) (σ : PEnv) (items : List Ast.BlockItem)
    (s : Elab.St) (css : List Stmt) (s' : Elab.St) (B : List (Ident × CType))
    (bs : List (List (Ident × CType))) : Prop :=
  ItemsT dm ctx (blockTys dm σ items) σ items s css s' B bs

/-- The types `L` of the objects of a block, with `w` for the first, if it is one. -/
def storeTys (w : Option CType) (L : List CType) : List CType :=
  match w with
  | some t => t :: L.tail
  | none => L

theorem retype_addBlock (w : Option CType) (B : List (Ident × CType)) (bs : List (List (Ident × CType)))
    (c : Ident) (t : CType) : retype w (addBlock (B :: bs) c t) = addBlock (B :: bs) c (w.getD t) := by
  cases w <;> simp [retype, addBlock]

theorem ItemsC.unline {items : List Ast.BlockItem} {s s' : Elab.St} {css : List Stmt}
    {B : List (Ident × CType)} {bs : List (List (Ident × CType))} {l : Nat}
    (h : ItemsC dm ctx σ items { s with line := l } css s' B bs) :
    ItemsC dm ctx σ items s css s' B bs := by
  obtain ⟨k, hw, D, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨⟨k.ids, k.len, k.dm, k.guard, k.swk, k.ret, k.used, k.glob, k.tags, k.tlen, k.prog, k.ty,
    k.ext, k.undot⟩, hw, D, h1, h2, h3, h4, h5, fun env' ps ha hp =>
    h6 env' ps (ha.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, rfl, rfl⟩) hp⟩

/-- `ItemsC` for one statement. -/
theorem itemsC_one {l : Nat} {st : Ast.Stmt} {s s' : Elab.St} {x : Stmt}
    {B : List (Ident × CType)} {bs : List (List (Ident × CType))}
    (hB : s.blocks = B :: bs) (k : SKeeps σ (tagsS dm σ st) s s')
    (hw : NewsN dm ctx (fun nm => statsS dm σ nm st) s s')
    (h : ∀ env', PAgrees dm σ s ctx env' → AgreeL dm σ (topK s) ctx env' x st) :
    ItemsC dm ctx σ [.stmt l st] s [x] s' B bs :=
  ⟨k.ikeeps, hw.congr fun nm => by simp [statsI], [], by rw [k.blocks]; simpa using hB, rfl, List.nodup_nil, by simp, by simp,
    fun env' ps ha hpe => by
      cases ps with
      | nil => exact agreeL_items_one (h env' ha)
      | cons _ _ => cases hpe⟩

/-- The claim of the induction for the block items `rest` after a
declaration, with the identifiers `σ'`. -/
def ItemsH (dm : DataModel) (ctx : Ctx Stmt) (rest : List Ast.BlockItem) (q : E (List Stmt))
    (bs : List (List (Ident × CType))) : Prop :=
  ∀ σ' env' s1 r s2' B', litemsOk dm σ' rest = true → PAgrees dm σ' s1 ctx env' →
    HereAg σ' s1 → TExt (tagsI dm σ' rest).tags ctx.tenv →
    s1.blocks = B' :: bs → 2 ≤ s1.ids.length → q s1 = .ok (r, s2') →
    ItemsC dm ctx σ' rest s1 r s2' B' bs

/-- The core statement of `out` and then that of `cr`, when `out` is one
statement. -/
theorem seqs_one_append {c : Stmt} {cr : List Stmt} :
    seqs ([c] ++ cr) = (match cr with | [] => c | _ => .seq c (seqs cr)) := by
  cases cr <;> rfl

/-- A declaration of block items, then the items `rest`, which the
elaborator elaborates with `q` as `hq` says: the claim of the induction
for them. -/
theorem itemsC_declW (hs : PSane dm) (hc : ctx.dm = dm) {l : Nat} {d : Ast.Decl}
    {rest : List Ast.BlockItem} {s s2' s2 s3 : Elab.St} {out cr : List Stmt}
    {B : List (Ident × CType)} {bs : List (List (Ident × CType))}
    (hd0 : (ldecl (lsizeT dm σ) σ.stags σ.tds d).isSome = true)
    (hok : litemsOk dm σ (.decl l d :: rest) = true) (ha : PAgrees dm σ s ctx env)
    (hh : HereAg σ s) (htx : TExt (tagsI dm σ (.decl l d :: rest)).tags ctx.tenv)
    (hB : s.blocks = B :: bs) (hl2 : 2 ≤ s.ids.length)
    (heq : DeclRun σ.stags σ.tds d s out s2') (w : Option CType)
    (hw : s2 = { s2' with blocks := retype w s2'.blocks }) {q : E (List Stmt)}
    (hq : ItemsH dm ctx rest q bs)
    (heq2 : q s2 = .ok (cr, s3)) :
    ItemsT dm ctx (storeTys w (blockTys dm σ (.decl l d :: rest))) σ (.decl l d :: rest) s (out ++ cr) s3 B bs := by
  simp only [litemsOk] at hok
  split at hok
  · rename_i x t c hd
    simp only [tagsI] at htx
    simp only [Bool.and_eq_true] at hok
    obtain ⟨hdo, hrest⟩ := hok
    obtain ⟨core, zs, rfl, hcu, hcg, ⟨s9, hz⟩, hs2⟩ := elabDecl_obj hs.sane ha hd
      (by simp only [ldeclOk, Bool.and_eq_true] at hdo; exact hdo.1.1.2) (fun core r s9 hcu hcg hz => by
        have hne : ∀ c', (c' ∈ s.used ∨ s.isGlobalName c' = true) → c' ≠ core := by
          rintro c' (h | h) rfl
          · exact hcu h
          · rw [hcg] at h; cases h
        have ha0 := ha.bindObj (x := x) (t := t) (c := c) (core := core) (p := default)
          (env' := (core, default) :: env) s.blocks
          (fun c' hc' => by simp [List.lookup, beq_eq_false_iff_ne.2 (hne c' hc')])
          (by simp [List.lookup]) (fun c' hc' => by simp [List.lookup, beq_eq_false_iff_ne.2 (hne c' (.inr hc')), ha.envg c' hc'])
        exact (bitZero_new hs hc ha0 hdo.2 hz).1) (by simpa using hl2) heq
    replace hw : s2 = { s with
        used := core :: s.used
        ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false)
        blocks := addBlock s.blocks core (w.getD t) } := by
      rw [hw, hs2, hB, retype_addBlock]
    clear hs2
    subst hw
    replace hcu : core ∉ s.used := hcu
    replace hcg : s.isGlobalName core = false := hcg
    obtain ⟨f, fs, hids⟩ : ∃ f fs, s.ids = f :: fs := by
      cases hi : s.ids with
      | nil => exact absurd hi ha.scope
      | cons f fs => exact ⟨f, fs, rfl⟩
    have hsz : ∃ sz a, sizeAlign dm σ.tags t = some (sz, a) := by
      have hdo1 := hdo.1
      simp only [ldeclOk, Bool.and_eq_true] at hdo1
      obtain ⟨-, h3⟩ := hdo1
      rcases h4 : sizeAlign dm σ.tags t with _ | ⟨sz, a⟩
      · rw [h4] at h3; cases h3
      · exact ⟨sz, a, rfl⟩
    obtain ⟨sz, al, hsz⟩ := hsz
    -- the state after the declaration
    have hb2 : addBlock s.blocks core (w.getD t) = (B ++ [(core, w.getD t)]) :: bs := by simp [addBlock, hB]
    have hl2' : 2 ≤ (bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false)).length := by
      simpa [bindIds, hids] using hl2
    have k1 : IKeeps σ σ s { s with
        used := core :: s.used
        ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false)
        blocks := addBlock s.blocks core (w.getD t) } :=
      ⟨by simp [bindIds, hids], by simp [bindIds, hids], rfl, rfl, rfl, rfl,
        fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, rfl, rfl, rfl,
        ha.tyAg.of rfl rfl rfl rfl rfl rfl rfl, TExt.refl _, fun _ _ =>
          ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, Iff.rfl⟩⟩
    have hne : ∀ c', (c' ∈ s.used ∨ s.isGlobalName c' = true) → c' ≠ core := by
      rintro c' (h | h) rfl
      · exact hcu h
      · rw [hcg] at h; cases h
    have ha0 := ha.bindObj (x := x) (t := t) (c := c) (core := core) (p := default)
      (env' := (core, default) :: env) (addBlock s.blocks core (w.getD t))
      (fun c' hc' => by simp [List.lookup, beq_eq_false_iff_ne.2 (hne c' hc')])
      (by simp [List.lookup]) (fun c' hc' => by simp [List.lookup, beq_eq_false_iff_ne.2 (hne c' (.inr hc')), ha.envg c' hc'])
    have hr0 : litemsOk dm (σ.bind x (.obj t c default)) rest = true := hrest
    have htx' : ∀ p, TExt (tagsI dm (σ.bind x (.obj t c p)) rest).tags ctx.tenv := fun p => by
      have e := (tagsI_sim (dm := dm) (scopeD_ldecl_sim hd p) rest).tags
      rw [show (ldim dm (σ.ecsIn x) σ.tags σ.bits t none) = t from rfl] at e
      rw [← e]; exact htx
    obtain ⟨k2, hw2, D, hb3, hD, hn, hf, hu, -⟩ :=
      hq _ _ _ cr s3 _ hr0 ha0 hh (htx' _) hb2 hl2' heq2
    have hSt := tagsI_sim (dm := dm) (scopeD_ldecl_sim hd default) rest
    have k2' := k2.congr (τ1 := σ) (τ2 := tagsI dm (scopeD dm σ d) rest) rfl rfl
      hSt.tags hSt.cq hSt.ntag hSt.bits hSt.flex
    refine ⟨by simp only [tagsI]; exact k1.trans k2',
      ((hw2.after rfl rfl).comp fun nm => nmBind nm x none).congr fun nm => by
        simp [statsI, hd, ldim], (core, w.getD t) :: D,
      by simpa using hb3, by cases w <;> simp [blockTys, hd, hD, ldim, storeTys], ?_, ?_, ?_, ?_⟩
    · refine List.nodup_cons.2 ⟨fun hm => (hf core hm).1 (List.mem_cons_self ..), hn⟩
    · intro c' hc'
      simp only [List.map_cons, List.mem_cons] at hc'
      rcases hc' with rfl | hc'
      · exact ⟨hcu, hcg⟩
      · obtain ⟨h1, h2⟩ := hf c' hc'
        exact ⟨fun h => h1 (List.mem_cons_of_mem _ h), h2⟩
    · intro c' hc'
      simp only [List.map_cons, List.mem_cons] at hc'
      rcases hc' with rfl | hc'
      · exact k2.used _ (List.mem_cons_self ..)
      · exact hu c' hc'
    · intro env' ps ha' hpe
      cases ps with
      | nil => cases hpe
      | cons p ps =>
        obtain ⟨hp1, hpe⟩ := hpe
        have hp' : (env'.lookup core <|> ctx.globals.lookup core) = some p := by
          simp [hp1]
        have ha2 := ha'.bindObj (x := x) (t := t) (c := c) (core := core) (p := p)
          (env' := env') (addBlock s.blocks core (w.getD t)) (fun _ _ => rfl) hp' ha'.envg
        have hr2 : litemsOk dm (σ.bind x (.obj t c p)) rest = true := by
          rw [litemsOk_bind]; exact hrest
        obtain ⟨-, -, D', hb3', -, -, -, -, hag⟩ :=
          hq _ _ _ cr s3 _ hr2 ha2 hh (htx' _) hb2 hl2' heq2
        rw [hb3] at hb3'
        simp only [List.cons.injEq, List.append_cancel_left_eq, and_true] at hb3'
        subst hb3'
        have h2 := (hag env' ps ha2 hpe).retop (show topK _ = topK s from rfl)
        have ha3 := ha'.bindObj (x := x) (t := t) (c := c) (core := core) (p := p)
          (env' := env') s.blocks (fun _ _ => rfl) hp' ha'.envg
        have hR := bitZero_run hs hc ha3 hdo.2 hsz hp' hz
        have hnl : ∀ l, (seqs (.uninit core t :: zs.map Stmt.expr)).hasLabel l = false :=
          seqs_noLabel _ fun a ha lb => by
            rcases List.mem_cons.1 ha with rfl | ha
            · rfl
            · obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha; rfl
        cases cr with
        | nil =>
          show AgreeLI dm σ _ _ ctx env' (seqs (.uninit core t :: zs.map Stmt.expr)) _
          exact agreeL_items_decl1 hd hnl hR h2
        | cons c2 cr =>
          show AgreeLI dm σ _ _ ctx env' (.seq (seqs (.uninit core t :: zs.map Stmt.expr)) (seqs (c2 :: cr))) _
          exact agreeL_items_decl hd hnl hR h2
  · rename_i x t c i hd
    simp only [tagsI] at htx
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨hdo, hio⟩, hrest⟩ := hok
    obtain ⟨core, hcu, hcg, s7, cs, rfl, hs2, H⟩ :=
      elabDecl_initP hs hc ha hd hdo hio (by simpa using hl2) heq
    replace hcu : core ∉ s.used := hcu
    replace hcg : s.isGlobalName core = false := hcg
    obtain ⟨f, fs, hids⟩ : ∃ f fs, s.ids = f :: fs := by
      cases hi : s.ids with
      | nil => exact absurd hi ha.scope
      | cons f fs => exact ⟨f, fs, rfl⟩
    have hne : ∀ c', (c' ∈ s.used ∨ s.isGlobalName c' = true) → c' ≠ core := by
      rintro c' (h | h) rfl
      · exact hcu h
      · rw [hcg] at h; cases h
    -- the initializer, elaborated in the scope of the identifier
    have ha0 := ha.bindObj (x := x) (t := t) (c := c) (core := core) (p := default)
      (env' := (core, default) :: env) s.blocks
      (fun c' hc' => by simp [List.lookup, beq_eq_false_iff_ne.2 (hne c' hc')])
      (by simp [List.lookup]) (fun c' hc' => by simp [List.lookup, beq_eq_false_iff_ne.2 (hne c' (.inr hc')), ha.envg c' hc'])
    obtain ⟨k5, -⟩ := H default _ ha0 (by simp [List.lookup])
    replace hw : s2 = { s7 with
        ids := bindIds s7.ids x (.var core ⟨ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i), c.const, c.volatile⟩ false)
        blocks := addBlock s7.blocks core (w.getD (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i))) } := by
      rw [hw, hs2, k5.blocks]
      simp only [hB, retype_addBlock]
    clear hs2
    subst hw
    have hi7 : s7.ids = bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false) := k5.ids
    have hx7 : s7.ids.findSome? (·.lookup x) = some (.var core ⟨t, c.const, c.volatile⟩ false) := by
      rw [hi7, findSome_bindIds ha.scope]; simp
    have hb2 : addBlock s7.blocks core (w.getD (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i))) =
        (B ++ [(core, w.getD (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)))]) :: bs := by
      simp [addBlock, k5.blocks, hB]
    have hl2' : 2 ≤ (bindIds s7.ids x
        (.var core ⟨ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i), c.const, c.volatile⟩ false)).length := by
      simpa [bindIds, hi7, hids] using hl2
    have k1 : IKeeps σ σ s { s7 with
        ids := bindIds s7.ids x (.var core ⟨ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i), c.const, c.volatile⟩ false)
        blocks := addBlock s7.blocks core (w.getD (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i))) } :=
      ⟨by simp [bindIds, hi7, hids], by simp [bindIds, hi7, hids], k5.dm, k5.guard,
        k5.swk, k5.ret,
        fun _ h => k5.used _ (List.mem_cons_of_mem _ h), fun _ h => k5.glob _ h,
        by simp [k5.tags], by simp [k5.tags], progOf'_eq k5.prog,
        ((ha0.tyAg.keep k5).peq (τ := σ) rfl rfl rfl rfl).of rfl rfl rfl rfl rfl rfl rfl, TExt.refl _, fun _ _ =>
          ⟨fun _ => rfl, fun _ _ => by simp [k5.memberQuals], fun _ _ => rfl, by
            simp [show s7.coreTags = s.coreTags from
              congrArg (·.2.2.2.2.2.2.2.2.1.1) k5.prog]⟩⟩
    have hcore : core ∈ s7.used := k5.used _ (List.mem_cons_self ..)
    have ha0' := (ha0.keep k5).rebindObj (T := ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) (by simp [List.lookup])
      hcore (addBlock s7.blocks core (w.getD (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i))))
    have hr0 : litemsOk dm (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) c default)) rest = true :=
      hrest
    have htx' : ∀ p, TExt (tagsI dm (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) c p)) rest).tags
        ctx.tenv := fun p => by
      rw [← (tagsI_sim (scopeD_ldecl_sim hd p) rest).tags]; exact htx
    obtain ⟨k2, hw2, D, hb3, hD, hn, hf, hu, -⟩ :=
      hq _ _ _ cr s3 _ hr0 ha0' (hh.congr k5.tags rfl rfl) (htx' _) hb2 hl2' heq2
    have hSt := tagsI_sim (dm := dm) (scopeD_ldecl_sim hd default) rest
    have k2' := k2.congr (τ1 := σ) (τ2 := tagsI dm (scopeD dm σ d) rest) rfl rfl
      hSt.tags hSt.cq hSt.ntag hSt.bits hSt.flex
    refine ⟨by simp only [tagsI]; exact k1.trans k2',
      ((hw2.after k5.objs k5.unit).comp fun nm => nmBind nm x none).congr fun nm => by
        simp [statsI, hd],
      (core, w.getD (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i))) :: D, by simpa using hb3,
      by cases w <;> simp [blockTys, hd, hD, storeTys], ?_, ?_, ?_, ?_⟩
    · refine List.nodup_cons.2 ⟨fun hm => (hf core hm).1 hcore, hn⟩
    · intro c' hc'
      simp only [List.map_cons, List.mem_cons] at hc'
      rcases hc' with rfl | hc'
      · exact ⟨hcu, hcg⟩
      · obtain ⟨h1, h2⟩ := hf c' hc'
        refine ⟨fun h => h1 (k1.used _ h), ?_⟩
        cases hg : s.isGlobalName c'
        · rfl
        · rw [k1.glob _ hg] at h2; cases h2
    · intro c' hc'
      simp only [List.map_cons, List.mem_cons] at hc'
      rcases hc' with rfl | hc'
      · exact k2.used _ hcore
      · exact hu c' hc'
    · intro env' ps ha' hpe
      cases ps with
      | nil => cases hpe
      | cons p ps =>
        obtain ⟨hp1, hpe⟩ := hpe
        have hp' : (env'.lookup core <|> ctx.globals.lookup core) = some p := by
          simp [hp1]
        have ha1 := ha'.bindObj (x := x) (t := t) (c := c) (core := core) (p := p)
          (env' := env') s.blocks (fun _ _ => rfl) hp' ha'.envg
        obtain ⟨k5', hI⟩ := H p env' ha1 hp'
        have ha2 := (ha1.keep k5').rebindObj (T := ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) hp' hcore
          (addBlock s7.blocks core (w.getD (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i))))
        have hr2 : litemsOk dm (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t (some i)) c p)) rest = true := by
          rw [litemsOk_bind]; exact hrest
        obtain ⟨-, -, D', hb3', -, -, -, -, hag⟩ :=
          hq _ _ _ cr s3 _ hr2 ha2 (hh.congr k5.tags rfl rfl) (htx' _) hb2 hl2' heq2
        rw [hb3] at hb3'
        simp only [List.cons.injEq, List.append_cancel_left_eq, and_true] at hb3'
        subst hb3'
        have h2 := (hag env' ps ha2 hpe).retop (show topK _ = topK s by
          simp only [topK]; rw [k5.swk])
        cases cr with
        | nil => exact agreeL_items_init1 hd hI h2
        | cons c2 cr =>
          show AgreeLI dm σ _ _ ctx env' (.seq cs (seqs (c2 :: cr))) _
          exact agreeL_items_init hd hI h2
  · rename_i hd
    rw [hd] at hd0; cases hd0

/-- `itemsC_declW` for a declaration whose object has storage of its own type. -/
theorem itemsC_decl (hs : PSane dm) (hc : ctx.dm = dm) {l : Nat} {d : Ast.Decl}
    {rest : List Ast.BlockItem} {s s2 s3 : Elab.St} {out cr : List Stmt}
    {B : List (Ident × CType)} {bs : List (List (Ident × CType))}
    (hd0 : (ldecl (lsizeT dm σ) σ.stags σ.tds d).isSome = true)
    (hok : litemsOk dm σ (.decl l d :: rest) = true) (ha : PAgrees dm σ s ctx env)
    (hh : HereAg σ s) (htx : TExt (tagsI dm σ (.decl l d :: rest)).tags ctx.tenv)
    (hB : s.blocks = B :: bs) (hl2 : 2 ≤ s.ids.length)
    (heq : elabDecl d s = .ok (out, s2)) {q : E (List Stmt)}
    (hq : ItemsH dm ctx rest q bs)
    (heq2 : q s2 = .ok (cr, s3)) :
    ItemsC dm ctx σ (.decl l d :: rest) s (out ++ cr) s3 B bs := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hd0
  exact itemsC_declW hs hc hd0 hok ha hh htx hB hl2 (DeclRun.of hr ha.stag ha.tdef hl2 heq) none
    (by simp [retype]) hq heq2

/-! ## Tags declared in blocks -/

theorem blockTag_dot (x : String) (n : Nat) : '.' ∈ (blockTag x n).toList := by
  simp [blockTag, String.toList_append]

/-- `PAgrees` after a declaration of a tag: the identifiers are the
same, the tags in scope name the same types in the elaborator, and the
types agree. -/
theorem PAgrees.retype {σ' : PEnv} {s s' : Elab.St} (h : PAgrees dm σ s ctx env)
    (hi : σ'.ids = σ.ids) (hr : σ'.ret = σ.ret) (hc : σ'.call = σ.call) (hsg : σ'.sigs = σ.sigs)
    (hxt : TExt σ.tags σ'.tags)
    (hct : TExt σ'.tags ctx.tenv) (hsi : s'.ids = s.ids) (hd : s'.dm = s.dm)
    (hg : s'.guard = s.guard) (hrt : s'.ret = s.ret) (hu : s'.used = s.used)
    (hgl : ∀ c, s'.isGlobalName c = s.isGlobalName c)
    (hst : ∀ tg k c, σ'.stags tg = some (k, c) →
      s'.tags.findSome? (·.lookup tg) = some { isEnum := false, kind := k, core := c })
    (hty : TyAg σ' s') (hsta : σ'.stats = σ.stats := by rfl)
    (hfst : σ'.fst = σ.fst := by rfl) (hpf : σ'.pf = σ.pf := by rfl)
    (hfl : σ'.file = σ.file := by rfl) (hlk : s'.links = s.links := by rfl)
    (hft : fileTy s' = fileTy s := by rfl) : PAgrees dm σ' s' ctx env :=
  ⟨hd.trans h.dm, hg.trans h.guard, fun x t c p hx => by
    rw [hsi]; rw [hi] at hx; exact h.obj x t c p hx, fun x v hx => by
    rw [hsi]; rw [hi] at hx; exact h.enum x v hx,
    hty.tenv, hct, by rw [hpf]; exact h.dev, hty.pos, hty.bits, hty.bitsOk, hty.bitsIn,
    hty.flex, hty.quals, by rw [hrt, hr]; exact h.ret,
    fun x t c p hx => by
      rw [hi] at hx
      obtain ⟨core, q, st, h1, h2⟩ := h.taken x t c p hx
      exact ⟨core, q, st, by rw [hsi]; exact h1, by rw [hu, hgl]; exact h2⟩,
    by rw [hsi]; exact h.scope, hst, hty.lay, fun x g r ps hx => by
      rw [hi] at hx; rw [hsi, hd, hc]; exact h.fn x g r ps hx,
    hty.cnt, hty.comps, hty.impl, hty.complete, hty.qdef,
    by rw [hsi, PEnv.tds_of_ids hi]; exact h.tdef, by rw [hd, hsg, hc]; exact h.sigs,
    fun c hc' => h.envg c (by rwa [hgl] at hc'), by rw [hsta]; exact h.stat, by rw [hfst]; exact h.fst,
    by rw [hfl]; exact h.file.congr hlk hgl hft⟩

/-- The elaborator's tags after `bindTag x ti` in a block. -/
theorem bindTag_ok {x : String} {ti : TagInfo} {s s' : Elab.St} (h : bindTag x ti s = .ok ((), s')) :
    s' = { s with tags := match s.tags with
      | f :: fs => ((x, ti) :: f) :: fs
      | [] => [[(x, ti)]] } := by
  simp only [bindTag, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  cases s.tags <;> rfl

/-- The tags in scope after a new tag `x` in the innermost scope. -/
theorem findSome_push {f : List (String × TagInfo)} {fs : List (List (String × TagInfo))}
    {x tg : String} {ti : TagInfo} :
    (((x, ti) :: f) :: fs).findSome? (·.lookup tg) =
      if tg = x then some ti else (f :: fs).findSome? (·.lookup tg) := by
  by_cases e : tg = x
  · subst e; simp [List.findSome?, List.lookup]
  · have : (tg == x) = false := by simpa using e
    simp [List.findSome?, List.lookup, this, e]

/-- The surface semantics and the elaborator after a new type declared in
a block by the name `x` (§6.7.2.3p6, p7), with the core tag `c`, of the
kind `k`: the elaborator has bound the name in the innermost scope. -/
theorem freshState {σ : PEnv} {s : Elab.St} {k : CompositeKind} {x : String} (ha : PAgrees dm σ s ctx env)
    (hh : HereAg σ s) {f : List (String × TagInfo)}
    {fs : List (List (String × TagInfo))} (hf : s.tags = f :: fs) :
    let c := blockTag x σ.ntag
    let s2 : Elab.St := { s with
      coreTags := c :: s.coreTags, tagSrc := (c, k, x, s.unit) :: s.tagSrc,
      tagCount := s.tagCount + 1,
      tags := ((x, { isEnum := false, kind := k, core := c }) :: f) :: fs }
    PAgrees dm (σ.freshTag k x) s2 ctx env ∧ HereAg (σ.freshTag k x) s2 ∧
      IKeeps σ (σ.freshTag k x) s s2 := by
  intro c s2
  have hfw : σ.freshTag k x = { σ with
      stags := fun y => if y = x then some (k, c) else σ.stags y
      ntag := σ.ntag + 1
      here := x :: σ.here } := rfl
  have hty : TyAg (σ.freshTag k x) s2 := by
    rw [hfw]
    have t0 := ha.tyAg
    exact ⟨t0.tenv, t0.pos, t0.bits, t0.bitsOk, t0.bitsIn, t0.flex, t0.quals, t0.lay, by simp [s2, t0.cnt], t0.comps,
      t0.impl, t0.complete, t0.qdef⟩
  refine ⟨ha.retype (by rw [hfw]) (by rw [hfw]) (by rw [hfw]) (by rw [hfw]) (by rw [hfw]; exact TExt.refl _)
    (by rw [hfw]; exact ha.ctenv) rfl rfl rfl rfl rfl (fun _ => rfl) (fun tg k' c' h' => ?_) hty,
    ⟨fun tg => ?_, fun tg htg => ?_, ?_⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h,
      by simp [s2, hf], by simp [s2, hf], rfl, hty, by rw [hfw]; exact TExt.refl _, fun y hy =>
      ⟨fun _ => by rw [hfw], fun _ _ => rfl, fun _ _ => by rw [hfw], by
        simp only [s2, List.mem_cons]
        constructor
        · rintro (rfl | h)
          · exact absurd (blockTag_dot x σ.ntag) hy
          · exact h
        · exact Or.inr⟩⟩⟩
  · rw [hfw] at h'
    simp only [s2]
    rw [findSome_push]
    simp only at h'
    split at h'
    · cases h'; simp_all
    · rename_i e
      simp only [e, ↓reduceIte]
      rw [← hf]; exact ha.stag tg k' c' h'
  · rw [hfw]
    simp only [s2, List.head?_cons, Option.bind_some, List.lookup_cons, List.mem_cons]
    have := hh.1 tg
    rw [hf] at this
    simp only [List.head?_cons, Option.bind_some] at this
    by_cases e : tg = x
    · subst e; simp
    · have e' : (tg == x) = false := by simpa using e
      simp only [e', e, false_or]
      exact this
  · rw [hfw] at htg ⊢
    simp only [List.mem_cons] at htg
    by_cases e : tg = x
    · simp only [e, ↓reduceIte]; intro k' c' h'; cases h'; exact blockTag_dot x σ.ntag
    · simp only [e, ↓reduceIte]
      exact hh.2.1 tg (htg.resolve_left e)
  · simp [s2]

/-- The surface semantics and the elaborator after a new type declared in
a block by its tag `x` (§6.7.2.3p7), with the core tag `c`, of the kind
`k`: the elaborator has bound the tag in the innermost scope. -/
theorem fwdState {σ : PEnv} {s : Elab.St} {k : CompositeKind} {x : String} (ha : PAgrees dm σ s ctx env)
    (hh : HereAg σ s) (hx : x ∉ σ.here) {f : List (String × TagInfo)}
    {fs : List (List (String × TagInfo))} (hf : s.tags = f :: fs) :
    let c := blockTag x σ.ntag
    let s2 : Elab.St := { s with
      coreTags := c :: s.coreTags, tagSrc := (c, k, x, s.unit) :: s.tagSrc,
      tagCount := s.tagCount + 1,
      tags := ((x, { isEnum := false, kind := k, core := c }) :: f) :: fs }
    PAgrees dm (σ.fwdTag k x) s2 ctx env ∧ HereAg (σ.fwdTag k x) s2 ∧
      IKeeps σ (σ.fwdTag k x) s s2 := by
  rw [PEnv.fwdTag_fresh hx]
  exact freshState ha hh hf

/-- The surface semantics and the elaborator after the tag `o`, if any,
of an enumeration declares it in a block (§6.7.2.3p6), where it is not
declared before (§6.7.2.3p1): it hides the structure or union type of
the tag in an enclosing scope, if any (§6.2.1p4). -/
theorem enumTagState {σ : PEnv} {s : Elab.St} {o : Option String} (ha : PAgrees dm σ s ctx env)
    (hh : HereAg σ s) (hx : ∀ x, o = some x → s.tags.head?.bind (·.lookup x) = none) :
    (∀ env', PAgrees dm σ s ctx env' → PAgrees dm (σ.enumTag o) (enumSt s o) ctx env') ∧
      HereAg (σ.enumTag o) (enumSt s o) ∧ IKeeps σ (σ.enumTag o) s (enumSt s o) := by
  cases o with
  | none => exact ⟨fun _ h => h, hh, (PKeeps.refl _).ikeeps ha.tyAg⟩
  | some x =>
  obtain ⟨f, fs, hf⟩ : ∃ f fs, s.tags = f :: fs := by
    rcases e : s.tags with _ | ⟨f, fs⟩
    · exact absurd e hh.2.2
    · exact ⟨f, fs, rfl⟩
  have hS : enumSt s (some x) = { s with tags := ((x, enumInfo x) :: f) :: fs } := by
    simp only [enumSt, hf]
  have hty : ∀ env', PAgrees dm σ s ctx env' → TyAg (σ.enumTag (some x)) (enumSt s (some x)) :=
    fun env' h => by
      rw [hS]
      have t0 := h.tyAg
      exact ⟨t0.tenv, t0.pos, t0.bits, t0.bitsOk, t0.bitsIn, t0.flex, t0.quals, t0.lay,
        t0.cnt, t0.comps, t0.impl, t0.complete, t0.qdef⟩
  refine ⟨fun env' h => h.retype rfl rfl rfl rfl (TExt.refl _) h.ctenv (by rw [hS]) (by rw [hS])
    (by rw [hS]) (by rw [hS]) (by rw [hS]) (fun _ => by rw [hS]; rfl) (fun tg k c h' => ?_) (hty env' h),
    ⟨fun tg => ?_, fun tg htg k c h' => ?_, by rw [hS]; simp⟩, ?_⟩
  · simp only [PEnv.enumTag] at h'
    split at h'
    · cases h'
    · rename_i e
      rw [hS]; simp only
      rw [findSome_push]
      simp only [e, ↓reduceIte]
      rw [← hf]; exact h.stag tg k c h'
  · rw [hS]
    simp only [PEnv.enumTag, List.head?_cons, Option.bind_some, List.lookup_cons, List.mem_cons]
    have := hh.1 tg
    rw [hf] at this
    simp only [List.head?_cons, Option.bind_some] at this
    by_cases e : tg = x
    · subst e; simp
    · have e' : (tg == x) = false := by simpa using e
      simp only [e', e, false_or]
      exact this
  · simp only [PEnv.enumTag, List.mem_cons] at htg h'
    split at h'
    · cases h'
    · rename_i e
      exact hh.2.1 tg (htg.resolve_left e) k c h'
  · rw [hS]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, by simp [hf], by simp [hf], rfl,
      by rw [← hS]; exact hty env ha, TExt.refl _,
      fun _ _ => ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, Iff.rfl⟩⟩

/-- The declaration specifiers `struct x` or `union x` with the tag in
scope (§6.7.2.3p9). -/
theorem elabSpecs_suRef_ok {n : Nat} {u : Bool} {tag : String} {s : Elab.St} {ti : TagInfo}
    (ht : s.tags.findSome? (·.lookup tag) = some ti) (he : ti.isEnum = false)
    (hk : ti.kind = (if u then .union else .struct)) :
    elabSpecs (n + 1) [.suRef u tag] s =
      .ok ({ ty := { ty := .composite ti.kind ti.core, const := false } }, s) := by
  rw [elabSpecs]
  simp only [bind, StateT.bind, Except.bind]
  rw [suSpecs_loop (q := { ty := .composite ti.kind ti.core }) (.of (fun b => rfl) (fun b => rfl)) (fun b hb => ?_)
    [.suRef u tag] {} (by rfl) _ rfl]
  · simp [pure, StateT.pure, Except.pure, PrimCount.total]
  · simp [hb, lookupTag, ht, he, hk, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
      Except.bind, pure, StateT.pure, Except.pure]

/-- No declarators. -/
theorem elabDeclarators_nil {info : SpecInfo} {s : Elab.St} (h1 : info.isInline = false)
    (h2 : info.noreturn = false) (file : Bool) :
    elabDeclarators file info [] s = .ok ([], s) := by
  unfold elabDeclarators
  simp [h1, h2, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
/-- The core tag of a definition of a structure or union type with the
tag `x` in a block (§6.7.2.3p6): a new one, which `x` declares in the
block, or that of the type `x` declares in the block, which is not
complete. -/
theorem structCore_block {K : CompositeKind} {x : String} {s S0 : Elab.St} {c : String}
    (hl2 : 2 ≤ s.ids.length) (h : structCore K (some x) s = .ok (c, S0)) :
    (s.tags.head?.bind (·.lookup x) = none ∧ ∃ S1, newBlockTag x K s = .ok (c, S1) ∧
      bindTag x { isEnum := false, kind := K, core := c } S1 = .ok ((), S0)) ∨
    (∃ ti, s.tags.head?.bind (·.lookup x) = some ti ∧ c = ti.core ∧ S0 = s) := by
  have hfs : atFileScope s = .ok (false, s) := by
    simp only [atFileScope, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.pure, Except.bind]
    congr; simp; omega
  simp only [structCore, bind, StateT.bind, Except.bind, lookupTagHere, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure] at h
  rcases hn : s.tags.head?.bind (·.lookup x) with _ | ti <;> simp only [hn] at h
  · left
    refine ⟨rfl, ?_⟩
    obtain ⟨c1, S1, h1, h⟩ := stbind_ok h
    simp only [newTag, bind, StateT.bind, hfs, Except.bind, Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨⟨⟩, S2, h2, h⟩ := stbind_ok h
    simp only [StateT.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨S1, h1, h2⟩
  · right
    refine ⟨ti, rfl, ?_⟩
    split at h
    · exact absurd h err_bind_ok
    simp only [StateT.bind, StateT.get, bind, Except.bind] at h
    split at h
    · cases h
    rename_i v hv
    simp only [pure, Except.pure, Except.ok.injEq] at hv
    subst hv
    split at h
    · exact absurd h err_bind_ok
    simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
/-- The core tag of a definition of a structure or union type without a
tag (§6.7.2.3p6): a new one, which `anonTag` names in the current
scope. -/
theorem structCore_none {K : CompositeKind} {s S0 : Elab.St} {c : String}
    (h : structCore K none s = .ok (c, S0)) :
    ∃ S1, newBlockTag anonTag K s = .ok (c, S1) ∧
      bindTag anonTag { isEnum := false, kind := K, core := c } S1 = .ok ((), S0) := by
  simp only [structCore, bind] at h
  obtain ⟨c1, S1, h1, h⟩ := stbind_ok h
  obtain ⟨⟨⟩, S2, h2, h⟩ := stbind_ok h
  simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨S1, h1, h2⟩

/-- The tags in scope: those of the innermost scope first. -/
theorem findSome_head {f : List (String × TagInfo)} {fs : List (List (String × TagInfo))}
    {x : String} {ti : TagInfo} (h : f.lookup x = some ti) :
    (f :: fs).findSome? (·.lookup x) = some ti := by
  simp [List.findSome?, h]

/-! ## Definitions in member lists in a block

A definition of a structure or union type in a block (`ldefine`, with
`blk`) may define types in its member list too (§6.7.2.1p1), whose tags
are then in scope in the block (§6.2.1p4). `BlockTagsP` is `PAgrees`, as
far as the types and the tags are concerned, inside the member lists of
the definitions `P` in the block: their types are pending, not complete
yet (§6.7.2.1p8). -/

/-- A new tag for a type declared in a block is no core tag before. -/
theorem newBlockTag_notIn {x : String} {k : CompositeKind} {s s' : Elab.St} {c : String}
    (h : newBlockTag x k s = .ok (c, s')) : c ∉ s.coreTags := by
  rw [(newBlockTag_ok h).1]
  unfold newBlockTag at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, set,
    MonadStateOf.set, pure, Except.pure] at h
  split at h
  · exact absurd h err_bind_ok
  rename_i hc
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.contains_eq_mem,
    decide_eq_false_iff_not] at hc
  exact hc.1.1

theorem lookup_append_notIn {l m : List ((CompositeKind × String × String) × Bool × Bool)}
    {k : CompositeKind} {tg f : String} (hl : ∀ e ∈ l, e.1.2.1 ≠ tg) :
    (l ++ m).lookup (k, tg, f) = m.lookup (k, tg, f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨⟨ka, ta, fa⟩, va⟩ := a
    have hne : ta ≠ tg := hl _ List.mem_cons_self
    have : ((k, tg, f) == (ka, ta, fa)) = false := by simp [Ne.symm hne]
    simp only [List.cons_append, List.lookup_cons, this]
    exact ih (fun e he => hl e (List.mem_cons_of_mem _ he))

/-- `TyAgP` in a block, inside the member lists of the definitions of the
types `P` there (§6.7.2.1p8): the tags in scope name the same types in
the elaborator (§6.2.3p1, §6.7.2.3p4), those declared in the block are
those of its innermost scope (`HereAg`, §6.2.1p4); the pending types
have new core tags, with a `.`; and of the identifiers `σb` and the
state `sb` before the definition the elaborator has the same enclosing
scopes, and the types, `const` members and core tags without a `.` are
the same: the types of the block have core tags with one
(`Elab.blockTag`). -/
structure BlockTagsP (dm : DataModel) (σb : PEnv) (sb : Elab.St) (P : List (CompositeKind × String))
    (σ : PEnv) (s : Elab.St) : Prop extends TyAgP dm P σ s where
  stag : ∀ tg k c, σ.stags tg = some (k, c) →
    s.tags.findSome? (·.lookup tg) = some { isEnum := false, kind := k, core := c }
  here : HereAg σ s
  pshape : ∀ p ∈ P, '.' ∈ p.2.toList ∧ p.2 ∈ s.coreTags
  nodup : (P.map (·.2)).Nodup
  tl : s.tags.drop 1 = sb.tags.drop 1
  tn : s.tagNext = sb.tagNext
  undot : ∀ y, '.' ∉ y.toList → (∀ k, σ.tags.find? k y = σb.tags.find? k y) ∧
    (∀ k f, s.memberQuals.lookup (k, y, f) = sb.memberQuals.lookup (k, y, f)) ∧
    (∀ k f, σ.cq k y f = σb.cq k y f) ∧ (y ∈ s.coreTags ↔ y ∈ sb.coreTags)
  ext : TExt σb.tags σ.tags

theorem BlockTagsP.tagsOk {dm : DataModel} {σb : PEnv} {sb : Elab.St}
    {P : List (CompositeKind × String)} {σ : PEnv} {s : Elab.St} (h : BlockTagsP dm σb sb P σ s) :
    TagsOk σ.stags s := h.stag

/-- The elaborator records the `const` members of a pending type:
`BlockTagsP` stays. -/
theorem BlockTagsP.mq {dm : DataModel} {σb : PEnv} {sb : Elab.St}
    {P : List (CompositeKind × String)} {σ : PEnv} {s : Elab.St} (h : BlockTagsP dm σb sb P σ s)
    {l : List ((CompositeKind × String × String) × Bool × Bool)}
    (hl : ∀ e ∈ l, e.1.2.1 ∈ P.map (·.2)) :
    BlockTagsP dm σb sb P σ { s with memberQuals := l ++ s.memberQuals } :=
  { toTyAgP := h.toTyAgP.mq hl, stag := h.stag, here := h.here, pshape := h.pshape,
    nodup := h.nodup, tl := h.tl, tn := h.tn, ext := h.ext,
    undot := fun y hy => by
      obtain ⟨u1, u2, u3, u4⟩ := h.undot y hy
      refine ⟨u1, fun k f => ?_, u3, u4⟩
      simp only
      rw [lookup_append_notIn (fun e he e' => ?_)]
      · exact u2 k f
      · obtain ⟨q, hq, hqe⟩ := List.mem_map.1 (hl e he)
        exact hy (e' ▸ hqe ▸ (h.pshape q hq).1) }

/-- `PAgrees` in a block gives `BlockTagsP` with no pending type. -/
theorem BlockTagsP.ofAgrees {σ : PEnv} {s : Elab.St} (ha : PAgrees dm σ s ctx env) (hh : HereAg σ s) :
    BlockTagsP dm σ s [] σ s :=
  { tenv := ha.tenv, flex := ha.tyAg.flex, pos := ha.pos, bits := ha.bits, bitsOk := ha.bitsOk,
    bitsIn := ha.bitsIn, quals := fun k tag f _ => ha.quals k tag f, lay := by rw [← ha.dm]; exact ha.lay,
    complete := by rw [← ha.dm]; exact ha.complete, comps := by rw [← ha.dm]; exact ha.comps,
    impl := ha.impl, cnt := ha.cnt, qdef := ha.qdef, stag := ha.stag, here := hh,
    pshape := fun _ h => (by cases h), nodup := List.nodup_nil, tl := rfl, tn := rfl,
    undot := fun _ _ => ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, Iff.rfl⟩, ext := TExt.refl _ }

/-- `BlockTagsP` with no pending type gives the types of `PAgrees`. -/
theorem BlockTagsP.tyAg {σb σ : PEnv} {sb s : Elab.St} (h : BlockTagsP dm σb sb [] σ s)
    (hdm : s.dm = dm) : TyAg σ s :=
  ⟨h.tenv, h.pos, h.bits, h.bitsOk, h.bitsIn, h.flex, fun k tag f => h.quals k tag f (by simp),
    by rw [hdm]; exact h.lay, h.cnt, by rw [hdm]; exact h.comps, h.impl, by rw [hdm]; exact h.complete,
    h.qdef⟩

/-- The member list of a definition with the tag `x` in a block begins
(§6.2.1p7), where the tag is not declared before: the tag declares a
new type, of the next numbered core tag, pending. -/
theorem BlockTagsP.openFresh {σb σ : PEnv} {sb s S0 : Elab.St}
    {P : List (CompositeKind × String)} {K : CompositeKind} {x c : String}
    (h : BlockTagsP dm σb sb P σ s) (hl2 : 2 ≤ s.ids.length) (hx : x ∉ σ.here)
    (hc : structCore K (some x) s = .ok (c, S0)) :
    c = blockTag x σ.ntag ∧ TagFrame s S0 ∧
      BlockTagsP dm σb sb ((K, c) :: P)
        (({ σ with ntag := σ.ntag + 1, here := x :: σ.here } : PEnv).openTag x K c) S0 ∧
      S0.memberQuals = s.memberQuals ∧
      (∀ k' f, s.memberQuals.lookup (k', c, f) = none) ∧ (∀ k' f, σ.cq k' c f = {}) ∧
      (∀ k', σ.tags.find? k' c = none) := by
  obtain ⟨f, fs, hf⟩ : ∃ f fs, s.tags = f :: fs := by
    cases e : s.tags with
    | nil => exact absurd e h.here.2.2
    | cons f fs => exact ⟨f, fs, rfl⟩
  rcases structCore_block hl2 hc with ⟨hn, S1, h1, h2⟩ | ⟨ti, hti, -, -⟩
  · obtain ⟨hc0, hfr1, hfr2, rfl⟩ := newBlockTag_ok h1
    have hnin := newBlockTag_notIn h1
    have e2 := bindTag_ok h2
    simp only [hf] at e2
    subst e2
    have hcc : c = blockTag x σ.ntag := by rw [hc0, h.cnt]
    have hdc : '.' ∈ c.toList := hcc ▸ blockTag_dot x σ.ntag
    have hfr1' : ∀ k', σ.tags.find? k' c = none := fun k' => by rw [← h.tenv]; exact hfr1 k'
    have hcq : ∀ k' f, σ.cq k' c f = {} := fun k' f => by
      by_cases e : σ.cq k' c f = {}
      · exact e
      · have := h.qdef k' c f e; rw [hfr1' k'] at this; cases this
    have hcP : ∀ q ∈ P, q.2 ≠ c := fun q hq e => hnin (e ▸ (h.pshape q hq).2)
    refine ⟨hcc, rfl, ?_, rfl, hfr2, hcq, hfr1'⟩
    refine
      { tenv := h.tenv, flex := h.flex, pos := h.pos, bits := h.bits, bitsOk := h.bitsOk,
        bitsIn := h.bitsIn, quals := fun k tg f htg => h.quals k tg f
          (fun hm => htg (List.mem_cons_of_mem _ hm)),
        lay := h.lay, complete := h.complete, comps := h.comps, impl := h.impl,
        cnt := by simp [h.cnt, PEnv.openTag], qdef := h.qdef, stag := fun tg k' c' h' => ?_,
        here := ⟨fun tg => ?_, fun tg htg => ?_, by simp⟩, pshape := fun p hp => ?_,
        nodup := ?_, tl := by simp [hf, ← h.tl], tn := h.tn, undot := fun y hy => ?_, ext := h.ext }
    · rw [findSome_push]
      simp only [PEnv.openTag] at h'
      split at h'
      · cases h'; simp_all [tagInfoOf]
      · rename_i e
        simp only [e, ↓reduceIte]
        rw [← hf]; exact h.stag tg k' c' h'
    · simp only [PEnv.openTag, List.head?_cons, Option.bind_some, List.lookup_cons, List.mem_cons]
      have := h.here.1 tg
      rw [hf] at this
      simp only [List.head?_cons, Option.bind_some] at this
      by_cases e : tg = x
      · subst e; simp
      · have e' : (tg == x) = false := by simpa using e
        simp only [e', e, false_or]
        exact this
    · simp only [PEnv.openTag, List.mem_cons] at htg ⊢
      by_cases e : tg = x
      · simp only [e, ↓reduceIte]; intro k' c' h'; cases h'; exact hdc
      · simp only [e, ↓reduceIte]
        exact h.here.2.1 tg (htg.resolve_left e)
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨hdc, List.mem_cons_self⟩
      · exact ⟨(h.pshape p hp).1, List.mem_cons_of_mem _ (h.pshape p hp).2⟩
    · refine List.nodup_cons.2 ⟨fun hm => ?_, h.nodup⟩
      obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
      exact hcP q hq e
    · obtain ⟨u1, u2, u3, u4⟩ := h.undot y hy
      refine ⟨u1, u2, u3, ?_⟩
      simp only [List.mem_cons]
      exact ⟨fun h' => u4.1 (h'.resolve_left fun e => hy (e ▸ hdc)), fun h' => .inr (u4.2 h')⟩
  · exfalso
    exact hx ((h.here.1 x).1 (by simp [hti]))

/-- The member list of a definition without a tag in a block begins
(§6.7.2.3p6): a new type, of the next numbered core tag, pending, which
`anonTag` names in the block. -/
theorem BlockTagsP.openAnon {σb σ : PEnv} {sb s S0 : Elab.St}
    {P : List (CompositeKind × String)} {K : CompositeKind} {c : String}
    (h : BlockTagsP dm σb sb P σ s) (hc : structCore K none s = .ok (c, S0)) :
    c = blockTag anonTag σ.ntag ∧ TagFrame s S0 ∧
      BlockTagsP dm σb sb ((K, c) :: P)
        (({ σ with ntag := σ.ntag + 1, here := anonTag :: σ.here } : PEnv).openTag anonTag K c) S0 ∧
      S0.memberQuals = s.memberQuals ∧
      (∀ k' f, s.memberQuals.lookup (k', c, f) = none) ∧ (∀ k' f, σ.cq k' c f = {}) ∧
      (∀ k', σ.tags.find? k' c = none) := by
  obtain ⟨f, fs, hf⟩ : ∃ f fs, s.tags = f :: fs := by
    cases e : s.tags with
    | nil => exact absurd e h.here.2.2
    | cons f fs => exact ⟨f, fs, rfl⟩
  obtain ⟨S1, h1, h2⟩ := structCore_none hc
  obtain ⟨hc0, hfr1, hfr2, rfl⟩ := newBlockTag_ok h1
  have hnin := newBlockTag_notIn h1
  have e2 := bindTag_ok h2
  simp only [hf] at e2
  subst e2
  have hcc : c = blockTag anonTag σ.ntag := by rw [hc0, h.cnt]
  have hdc : '.' ∈ c.toList := hcc ▸ blockTag_dot anonTag σ.ntag
  have hfr1' : ∀ k', σ.tags.find? k' c = none := fun k' => by rw [← h.tenv]; exact hfr1 k'
  have hcq : ∀ k' f, σ.cq k' c f = {} := fun k' f => by
    by_cases e : σ.cq k' c f = {}
    · exact e
    · have := h.qdef k' c f e; rw [hfr1' k'] at this; cases this
  have hcP : ∀ q ∈ P, q.2 ≠ c := fun q hq e => hnin (e ▸ (h.pshape q hq).2)
  refine ⟨hcc, rfl, ?_, rfl, hfr2, hcq, hfr1'⟩
  refine
    { tenv := h.tenv, flex := h.flex, pos := h.pos, bits := h.bits, bitsOk := h.bitsOk,
      bitsIn := h.bitsIn, quals := fun k tg f htg => h.quals k tg f
        (fun hm => htg (List.mem_cons_of_mem _ hm)),
      lay := h.lay, complete := h.complete, comps := h.comps, impl := h.impl,
      cnt := by simp [h.cnt, PEnv.openTag], qdef := h.qdef, stag := fun tg k' c' h' => ?_,
      here := ⟨fun tg => ?_, fun tg htg => ?_, by simp⟩, pshape := fun p hp => ?_,
      nodup := ?_, tl := by simp [hf, ← h.tl], tn := h.tn, undot := fun y hy => ?_, ext := h.ext }
  · rw [findSome_push]
    simp only [PEnv.openTag] at h'
    split at h'
    · cases h'; simp_all [tagInfoOf]
    · rename_i e
      simp only [e, ↓reduceIte]
      rw [← hf]; exact h.stag tg k' c' h'
  · simp only [PEnv.openTag, List.head?_cons, Option.bind_some, List.lookup_cons, List.mem_cons]
    have := h.here.1 tg
    rw [hf] at this
    simp only [List.head?_cons, Option.bind_some] at this
    by_cases e : tg = anonTag
    · subst e; simp
    · have e' : (tg == anonTag) = false := by simpa using e
      simp only [e', e, false_or]
      exact this
  · simp only [PEnv.openTag, List.mem_cons] at htg ⊢
    by_cases e : tg = anonTag
    · simp only [e, ↓reduceIte]; intro k' c' h'; cases h'; exact hdc
    · simp only [e, ↓reduceIte]
      exact h.here.2.1 tg (htg.resolve_left e)
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨hdc, List.mem_cons_self⟩
    · exact ⟨(h.pshape p hp).1, List.mem_cons_of_mem _ (h.pshape p hp).2⟩
  · refine List.nodup_cons.2 ⟨fun hm => ?_, h.nodup⟩
    obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
    exact hcP q hq e
  · obtain ⟨u1, u2, u3, u4⟩ := h.undot y hy
    refine ⟨u1, u2, u3, ?_⟩
    simp only [List.mem_cons]
    exact ⟨fun h' => u4.1 (h'.resolve_left fun e => hy (e ▸ hdc)), fun h' => .inr (u4.2 h')⟩

/-- **The member list of a definition in a block ends** (§6.7.2.1p8): the
elaborator defines the type the surface semantics has
(`PEnv.defCore`), of the same core tag and the same layout, the name `y`
of the definition names it, and `BlockTagsP` holds without it
pending. -/
theorem BlockTagsP.close (hs : PSane dm) {σb : PEnv} {sb : Elab.St}
    {P : List (CompositeKind × String)}
    {y : String} {K : CompositeKind} {c : String} {σL : PEnv} {sL s' : Elab.St} {ms : List LMem}
    (h : BlockTagsP dm σb sb ((K, c) :: P) σL sL) (hyh : y ∈ σL.here) (hdc : '.' ∈ c.toList)
    {p : LPack}
    (hq : ∀ k' f, (sL.memberQuals.lookup (k', c, f)).getD (false, false) =
      if k' = K then
        ((((plainsOf ms).lookup f).map (·.2.const)).getD false || p.cqs.contains f,
          (((plainsOf ms).lookup f).map (·.2.volatile)).getD false || (volBits ms).contains f)
      else (false, false))
    (hcq : ∀ k' f, σL.cq k' c f = {}) (hfc : ∀ k', σL.tags.find? k' c = none)
    (himpl : implTag c = false) (hms : ∀ m ∈ ms, lmemOk dm σL.tags m = true)
    (hnd : (ms.filterMap LMem.name?).Nodup)
    (hp : lpack dm σL.tags (K == .union) {} ms = some p) (hpf : p.flex = none)
    {E : TypeEnv}
    (hE : TypeEnv.define dm σL.tags { kind := K, tag := c, members := p.final, align := p.align } =
      some E)
    (ht : s'.tenv = E)
    (hco : s'.composites =
      sL.composites.push { kind := K, tag := c, members := p.final, align := p.align })
    (hbf : s'.bitFields = if p.bfs.isEmpty then sL.bitFields else ((K, c), p.bfs) :: sL.bitFields)
    (hmq : s'.memberQuals = sL.memberQuals) (hfl : s'.flex = sL.flex)
    (hct : s'.coreTags = sL.coreTags) (htn : s'.tagNext = sL.tagNext)
    (hcnt : s'.tagCount = sL.tagCount)
    (htags : ∃ f0 f1 fs, sL.tags = f0 :: fs ∧ s'.tags = f1 :: fs ∧
      f1.lookup y = some (tagInfoOf (K, c)) ∧ ∀ z, z ≠ y → f1.lookup z = f0.lookup z) :
    BlockTagsP dm σb sb P { σL with
        tags := E
        stags := fun z => if z = y then some (K, c) else σL.stags z
        cq := fun k' tg f =>
          if k' = K ∧ tg = c then Qual.or ((((plainsOf ms).lookup f).map (·.2)).getD {}) { const := p.cqs.contains f, volatile := (volBits ms).contains f }
          else σL.cq k' tg f
        bits := if p.bfs.isEmpty then σL.bits else ((K, c), p.bfs) :: σL.bits
        flex := flexEntry dm σL.tags K c p ++ σL.flex } s' := by
  have T := TyAgP.close hs h.toTyAgP hq hcq hfc himpl hms hnd hp hE ht hco hbf hmq
    (by simp [hfl, flexEntry, hpf]) hcnt
  obtain ⟨f0, f1, fs, hf0, hf1, hl1y, hl1⟩ := htags
  obtain ⟨ci, hEc, hci, -, -⟩ := define_cons hE
  have hfs : ∀ z, (f1 :: fs).findSome? (·.lookup z) =
      if z = y then some (tagInfoOf (K, c)) else (f0 :: fs).findSome? (·.lookup z) := by
    intro z
    by_cases e : z = y
    · subst e; simp [List.findSome?, hl1y]
    · simp only [e, ↓reduceIte, List.findSome?_cons, hl1 z e]
  refine
    { toTyAgP := T.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      stag := fun tg k' c' h' => ?_, here := ⟨fun tg => ?_, fun tg htg => ?_, by simp [hf1]⟩,
      pshape := fun q hq' => ?_, nodup := (List.nodup_cons.1 h.nodup).2,
      tl := by rw [hf1, ← h.tl, hf0]; rfl, tn := by rw [htn]; exact h.tn,
      undot := fun z hz => ?_, ext := h.ext.trans (define_ext hE) }
  · simp only at h'
    rw [hf1, hfs tg]
    by_cases e : tg = y
    · simp only [e, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h' ⊢
      obtain ⟨rfl, rfl⟩ := h'
      rfl
    · simp only [e, ↓reduceIte] at h' ⊢
      rw [← hf0]; exact h.stag tg k' c' h'
  · simp only [hf1, List.head?_cons, Option.bind_some]
    have := h.here.1 tg
    rw [hf0] at this
    simp only [List.head?_cons, Option.bind_some] at this
    by_cases e : tg = y
    · subst e; simp [hl1y, hyh]
    · rw [hl1 tg e]; exact this
  · simp only at htg ⊢
    by_cases e : tg = y
    · simp only [e, ↓reduceIte]; intro k' c' h'; cases h'; exact hdc
    · simp only [e, ↓reduceIte]
      exact h.here.2.1 tg htg
  · have := h.pshape q (List.mem_cons_of_mem _ hq')
    exact ⟨this.1, by rw [hct]; exact this.2⟩
  · obtain ⟨u1, u2, u3, u4⟩ := h.undot z hz
    have hzc : c ≠ z := fun e => hz (e ▸ hdc)
    refine ⟨fun k => ?_, fun k f => by rw [hmq]; exact u2 k f, fun k f => ?_, by rw [hct]; exact u4⟩
    · simp only
      rw [hEc]
      simp [TypeEnv.find?, hci, hzc]
      exact u1 k
    · simp [Ne.symm hzc, u3 k f]

theorem ldefine_tagB {σ σ1 : PEnv} {u : Bool} {x : String}
    {members : List Ast.StructDecl} (h : ldefine dm true σ u (some x) members = some σ1) :
    x ∉ σ.here ∧ '.' ∉ x.toList ∧
      ∃ σ' ms, lfields dm true (({ σ with ntag := σ.ntag + 1, here := x :: σ.here } : PEnv).openTag x
          (if u then .union else .struct) (blockTag x σ.ntag)) members = some (σ', ms) ∧
        σ'.defCore dm (if u then .union else .struct) x (blockTag x σ.ntag) ms = some σ1 := by
  simp only [ldefine, ↓reduceIte] at h
  split at h
  · cases h
  · rename_i hc
    simp only [not_or] at hc
    split at h
    · rename_i σ' ms hf
      exact ⟨hc.1, hc.2, σ', ms, hf, h⟩
    · cases h

theorem ldefine_anonB {σ σ1 : PEnv} {u : Bool}
    {members : List Ast.StructDecl} (h : ldefine dm true σ u none members = some σ1) :
    ∃ σ' ms, lfields dm true (({ σ with ntag := σ.ntag + 1, here := anonTag :: σ.here } : PEnv).openTag
        anonTag (if u then .union else .struct) (blockTag anonTag σ.ntag)) members = some (σ', ms) ∧
      σ'.defCore dm (if u then .union else .struct) anonTag (blockTag anonTag σ.ntag) ms = some σ1 := by
  simp only [ldefine, ↓reduceIte] at h
  split at h
  · rename_i σ' ms hf
    exact ⟨σ', ms, hf, h⟩
  · cases h

/-- What the elaborator gives for a definition in a block (`ldefine`)
inside the member lists of the definitions `P` there: the type the name
of the definition now names, declared in the block (§6.2.1p4),
`BlockTagsP` after it, nothing changed of the state but the tags and the
types, and the pending types, their names and their `const` members as
they were. -/
def NestOkB (dm : DataModel) (σb : PEnv) (sb : Elab.St) (P : List (CompositeKind × String))
    (σ σ1 : PEnv) (s s' : Elab.St) (u : Bool) (tag : Option String) (t : CType) : Prop :=
  ∃ c, t = .composite (if u then .union else .struct) c ∧
    σ1.stags (tagOf tag) = some ((if u then .union else .struct), c) ∧ tagOf tag ∈ σ1.here ∧
    BlockTagsP dm σb sb P σ1 s' ∧ TagFrame s s' ∧ TExt σ.tags σ1.tags ∧ σ.ntag ≤ σ1.ntag ∧
    ∀ q ∈ P, (∀ k, σ1.tags.find? k q.2 = σ.tags.find? k q.2) ∧
      (∀ k f, σ1.cq k q.2 f = σ.cq k q.2 f) ∧
      (∀ k f, s'.memberQuals.lookup (k, q.2, f) = s.memberQuals.lookup (k, q.2, f))

set_option maxHeartbeats 8000000 in
/-- **A definition of a structure or union type in a block**
(§6.7.2.1, §6.7.2.3p6), whose members may define types themselves
(§6.2.1p4), inside the member lists of the definitions `P` there, of
the identifiers `σb` and the state `sb` before the outermost one: the
elaborator gives the types the surface semantics has (`ldefine`), of
the same core tags and layouts, as `NestOkB` says. -/
theorem ldefine_elabB (hs : PSane dm) {σb : PEnv} {sb : Elab.St} (n : Nat) :
    ∀ {P : List (CompositeKind × String)} {σ σ1 : PEnv} {s s' : Elab.St} {u : Bool}
      {tag : Option String} {members : List Ast.StructDecl} {t : CType},
    BlockTagsP dm σb sb P σ s → s.dm = dm → 2 ≤ s.ids.length → TdOk σ.tds s.ids →
    IceAgrees dm (PEnv.ofEcs σ.ecs) s → ldefine dm true σ u tag members = some σ1 →
    elabStruct (n + 1) u tag members s = .ok (t, s') → NestOkB dm σb sb P σ σ1 s s' u tag t := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro P σ σ1 s s' u tag members t h hdm hl2 htd0 hic0 hd he
  have key : ∀ (y c : String) (σ0 : PEnv) (S0 : Elab.St) (σL : PEnv) (ms : List LMem),
      structCore (if u then .union else .struct) tag s = .ok (c, S0) →
      BlockTagsP dm σb sb (((if u then CompositeKind.union else .struct), c) :: P) σ0 S0 → TagFrame s S0 →
      σ.ntag ≤ σ0.ntag → S0.memberQuals = s.memberQuals →
      σ0.tags = σ.tags → σ0.cq = σ.cq →
      (∀ k' f, S0.memberQuals.lookup (k', c, f) = none) → (∀ k' f, σ0.cq k' c f = {}) →
      (∀ k', σ0.tags.find? k' c = none) →
      ((tag = some y ∧ '.' ∉ y.toList) ∨ (y = anonTag ∧ tag = none)) → '.' ∈ c.toList →
      y ∈ σ0.here → (y ≠ anonTag → σ0.stags y = some ((if u then .union else .struct), c)) →
      lfields dm true σ0 members = some (σL, ms) →
      σL.defCore dm (if u then .union else .struct) y c ms = some σ1 → σ0.ids = σ.ids →
      NestOkB dm σb sb P σ σ1 s s' u tag t := by
    intro y c σ0 S0 σL ms hc h0 hf0 hn0 hq0 ht0 hcq0 hqc hcqc hfc hyc hdotc hyh0 hys0 hl hdc hi0
    have hpc : ∀ q ∈ P, q.2 ≠ c := fun q hq e =>
      (List.nodup_cons.1 h0.nodup).1 (e ▸ List.mem_map_of_mem (f := (·.2)) hq)
    obtain ⟨himpl, hms, hnd, p, E, hp, hE, rfl⟩ := defCore_some hdc
    have hmsO := hms
    have hku : ((if u then CompositeKind.union else .struct) == .union) = u := by cases u <;> rfl
    rw [hku] at hp
    rw [elabStruct] at he
    simp only [bind] at he
    obtain ⟨c', S0', h1, he⟩ := stbind_ok he
    rw [hc] at h1
    simp only [Except.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨r, sL, hL, he⟩ := stbind_ok he
    have := forIn_pre members (fun pre (b : List Member × List String × Nat × Nat × Option Nat × Nat ×
        List BitField × List Member × Nat × Option (String × CType × Bool × Bool) × Nat) sx =>
        ∃ σk pms q L, lfields dm true σ0 pre = some (σk, pms) ∧
          lpack dm σL.tags u {} pms = some q ∧
          b = (q.ms, L, q.cur, q.bitpos, q.start, q.runs, q.bfs, [], q.align, none, 1) ∧
          BlockTagsP dm σb sb (((if u then CompositeKind.union else .struct), c) :: P) σk sx ∧ TagFrame s sx ∧
          TExt σ0.tags σk.tags ∧ σ0.ntag ≤ σk.ntag ∧
          (∀ q ∈ ((if u then CompositeKind.union else .struct), c) :: P, ∀ k,
            σk.tags.find? k q.2 = σ0.tags.find? k q.2) ∧
          (∀ q ∈ ((if u then CompositeKind.union else .struct), c) :: P, ∀ k f,
            σk.cq k q.2 f = σ0.cq k q.2 f) ∧
          (∀ q ∈ P, ∀ k f, sx.memberQuals.lookup (k, q.2, f) = S0.memberQuals.lookup (k, q.2, f)) ∧
          OwnQ sx.memberQuals (if u then .union else .struct) c pms q.cqs)
        _ ?step members [] _ _ _ _ rfl ?init hL
    case init =>
      refine ⟨σ0, [], {}, [], by simp [lfields], rfl, rfl, h0, hf0, TExt.refl _, Nat.le_refl _, fun _ _ _ => rfl,
        fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun k' f => ?_⟩
      rw [hqc k' f]
      split <;> simp [plainsOf, volBits]
    case step =>
      intro pre x rest b sx r s'' hpre hI hf
      obtain ⟨σk, pms, q, L, hpf, hq, rfl, hF, hT, hX, hN, F1, F2, F4, OQ⟩ := hI
      obtain ⟨σk1, m, rms, hstep, hrest, hms⟩ := lfields_split (by rw [hpre]; exact hl) hpf
      obtain ⟨d', al0, ssF, ss, dsF, hd', hmok, hib, rfl, hmal, hcase⟩ := lfstep_some hstep
      have hik : σk.ids = σ.ids := (lfields_ids hpf).1.trans hi0
      have hik1 : σk1.ids = σ.ids := by
        rcases id hcase with ⟨rfl, -⟩ | ⟨_, _, _, _, -, -, hdef, -, -⟩
        · exact hik
        · exact (ldefine_ids hdef).1.trans hik
      have htdk : TdOk σk1.tds sx.ids := by
        rw [PEnv.tds_of_ids hik1, hT.ids]; exact htd0
      have hXL : TExt σk1.tags σL.tags := (lfields_ext hrest).1
      obtain ⟨q', hq1, hq'⟩ := lpack_snoc hq (by rw [← hms]; exact hp)
      obtain ⟨specs', ds', ps0, t0, c0, rfl, hb⟩ := lfield_lbaseP hd' hmok (hib rfl)
      have hbM : MemSpecs σk1.stags σk1.tds specs' t0 c0 := .inl ⟨ps0, hb⟩
      dsimp only at hf
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hf
      have hds : ds' = dsF := by
        rcases id hcase with ⟨-, e⟩ | ⟨_, _, _, _, -, -, -, e, -⟩ <;>
        · simp only [Ast.StructDecl.field.injEq] at e
          exact e.2
      subst hds
      obtain ⟨info', s5, h5', hf⟩ := stbind_ok hf
      obtain ⟨info, h5, rfl⟩ := elabSpecs_lalign (sz := lsizeM dm σk) (E := σk.tags)
        (sizeOk_lsizeM hs.sane
          (by rw [PEnv.ecs_of_ids hik]; exact hic0.of_ids hT.ids (by rw [hT.dm, hdm]))
          hF.tagsOk (by rw [PEnv.tds_of_ids hik, hT.ids]; exact htd0) hF.tenv)
        hF.tagsOk (by rw [PEnv.tds_of_ids hik, hT.ids]; exact htd0) (by rw [hT.dm, hdm]) hF.tenv hmal h5'
      have U : info = { ty := { ty := t0, const := c0.const, volatile := c0.volatile } } ∧
          BlockTagsP dm σb sb (((if u then CompositeKind.union else .struct), c) :: P) σk1 s5 ∧
          TagFrame sx s5 ∧ TExt σk.tags σk1.tags ∧ σk.ntag ≤ σk1.ntag ∧
          (∀ q ∈ ((if u then CompositeKind.union else .struct), c) :: P, ∀ k,
            σk1.tags.find? k q.2 = σk.tags.find? k q.2) ∧
          (∀ q ∈ ((if u then CompositeKind.union else .struct), c) :: P, ∀ k f,
            σk1.cq k q.2 f = σk.cq k q.2 f) ∧
          (∀ q ∈ ((if u then CompositeKind.union else .struct), c) :: P, ∀ k f,
            s5.memberQuals.lookup (k, q.2, f) = sx.memberQuals.lookup (k, q.2, f)) := by
        rcases hcase with ⟨rfl, e⟩ | ⟨u', x', mem', pr, hpr, rfl, hdef, e', -⟩
        · simp only [Ast.StructDecl.field.injEq] at e
          obtain ⟨rfl, -⟩ := e
          obtain ⟨rfl, rfl⟩ := elabSpecs_lbaseP hb hF.tagsOk htdk h5
          exact ⟨rfl, hF, TagFrame.refl _, TExt.refl _, Nat.le_refl _, fun _ _ _ => rfl,
            fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
        · simp only [Ast.StructDecl.field.injEq] at e'
          obtain ⟨rfl, -⟩ := e'
          rcases n with _ | n1
          · exact absurd h5 elabSpecs_zero
          obtain ⟨t5, s2, h2⟩ := elabSpecs_su_okP hpr h5
          rcases n1 with _ | m1
          · exact absurd h2 elabStruct_zero
          obtain ⟨c', rfl, hsx, -, hF', hfr, hX', hN', hP'⟩ :=
            ih m1 (by omega) hF (by rw [hT.dm, hdm]) (by rw [hT.ids]; exact hl2)
              (by rw [PEnv.tds_of_ids hik, hT.ids]; exact htd0)
              (by rw [PEnv.ecs_of_ids hik]; exact hic0.of_ids hT.ids (by rw [hT.dm, hdm])) hdef h2
          obtain ⟨rfl, rfl⟩ := elabSpecs_defP hpr h2 h5
          have : lbase σk1.stags σk1.tds (pr ++ [.suRef u' (tagOf x')]) =
              some (.composite (if u' then .union else .struct) c', { const := !pr.isEmpty }) := by
            rcases hpr with rfl | rfl <;> simp [lbase, primSpecs, suSpecs, qualSpecs, qualOf, hsx]
          obtain ⟨rfl, rfl⟩ := hbM.unique (.inr this)
          exact ⟨rfl, hF', hfr, hX', hN', fun q hq k => (hP' q hq).1 k,
            fun q hq k f => (hP' q hq).2.1 k f, fun q hq k f => (hP' q hq).2.2 k f⟩
      obtain ⟨rfl, hF5, hT5, hX5, hN5, G1, G2, G4⟩ := U
      dsimp only at hf
      have hmokP : ∀ m ∈ pms, lmemOk dm σL.tags m = true :=
        fun m' hm' => hmsO m' (by rw [hms]; exact List.mem_append_left _ hm')
      have hO5 : OwnQ s5.memberQuals (if u then .union else .struct) c pms q.cqs := fun k f => by
        rw [G4 _ List.mem_cons_self k f]; exact OQ k f
      have fin : ∀ (s6 : Elab.St) (m' : LMem) (cs : List String), BlockTagsP dm σb sb (((if u then CompositeKind.union else .struct), c) :: P) σk1 s6 ∧
          TagFrame s5 s6 ∧
          (∀ q ∈ P, ∀ k f, s6.memberQuals.lookup (k, q.2, f) = s5.memberQuals.lookup (k, q.2, f)) ∧
          OwnQ s6.memberQuals (if u then .union else .struct) c (pms ++ [m']) cs →
          BlockTagsP dm σb sb (((if u then CompositeKind.union else .struct), c) :: P) σk1 s6 ∧
          TagFrame s s6 ∧ TExt σ0.tags σk1.tags ∧ σ0.ntag ≤ σk1.ntag ∧
          (∀ q ∈ ((if u then CompositeKind.union else .struct), c) :: P, ∀ k,
            σk1.tags.find? k q.2 = σ0.tags.find? k q.2) ∧
          (∀ q ∈ ((if u then CompositeKind.union else .struct), c) :: P, ∀ k f,
            σk1.cq k q.2 f = σ0.cq k q.2 f) ∧
          (∀ q ∈ P, ∀ k f, s6.memberQuals.lookup (k, q.2, f) = S0.memberQuals.lookup (k, q.2, f)) ∧
          OwnQ s6.memberQuals (if u then .union else .struct) c (pms ++ [m']) cs :=
        fun s6 m' cs ⟨hF6, hT6, hP6, hO6⟩ =>
          ⟨hF6, (hT.trans hT5).trans hT6, hX.trans hX5, Nat.le_trans hN hN5,
            fun q hq k => (G1 q hq k).trans (F1 q hq k), fun q hq k f => (G2 q hq k f).trans (F2 q hq k f),
            fun q hq k f => (hP6 q hq k f).trans ((G4 q (List.mem_cons_of_mem _ hq) k f).trans (F4 q hq k f)),
            hO6⟩
      -- a member that is no ordinary one, and the names it declares `const`
      have finN : ∀ (ns : List String) (m' : LMem), plainsOf (pms ++ [m']) = plainsOf pms → volBits [m'] = [] →
          (∀ x ∈ ns, ImplMem x ∨ ((pms.filterMap LMem.name?).reverse.contains x) = false) →
          BlockTagsP dm σb sb (((if u then CompositeKind.union else .struct), c) :: P) σk1
            { s5 with memberQuals := ns.map (fun x =>
              (((if u then CompositeKind.union else .struct), c, x), true, false)) ++ s5.memberQuals } ∧
          TagFrame s5 { s5 with memberQuals := ns.map (fun x =>
              (((if u then CompositeKind.union else .struct), c, x), true, false)) ++ s5.memberQuals } ∧
          (∀ q ∈ P, ∀ k f, (ns.map (fun x =>
              (((if u then CompositeKind.union else .struct), c, x), true, false)) ++
              s5.memberQuals).lookup (k, q.2, f) = s5.memberQuals.lookup (k, q.2, f)) ∧
          OwnQ (ns.map (fun x =>
              (((if u then CompositeKind.union else .struct), c, x), true, false)) ++ s5.memberQuals)
            (if u then .union else .struct) c (pms ++ [m']) (ns ++ q.cqs) :=
        fun ns m' hm' hv' hns => ⟨hF5.mq (by simp), rfl, fun q hq k f => lookup_names (hpc q hq) f ns,
          hO5.names hm' hv' ns fun x hx => (hns x hx).elim
            (fun h => ⟨plainsOf_impl_none hmokP h, volBits_impl hmokP h⟩) fun h => ⟨plainsOf_lookup_none h, volBits_contains h⟩⟩
      -- a `volatile` bit-field, whose bits are in the member `r` of the core type
      have finV : ∀ (x r : String) (k : IntKind) (w : Nat) (cq n : Bool), ImplMem r → ¬ ImplMem x →
          ((pms.filterMap LMem.name?).reverse.contains x) = false → q.cqs.contains x = false →
          let l := (((if u then CompositeKind.union else .struct), c, x), cq, true) ::
            (if cq then [(((if u then CompositeKind.union else .struct), c, r), true, false)] else [])
          BlockTagsP dm σb sb (((if u then CompositeKind.union else .struct), c) :: P) σk1 { s5 with memberQuals := l ++ s5.memberQuals } ∧ TagFrame s5 { s5 with memberQuals := l ++ s5.memberQuals } ∧
          (∀ q ∈ P, ∀ k f, (l ++ s5.memberQuals).lookup (k, q.2, f) = s5.memberQuals.lookup (k, q.2, f)) ∧
          OwnQ (l ++ s5.memberQuals) (if u then .union else .struct) c (pms ++ [.bits (some x) k w ⟨cq, true⟩ n])
            (if cq then x :: r :: q.cqs else q.cqs) := by
        intro x r k w cq n hr hx hxn hxc l
        have hl : ∀ e ∈ l, e.1.2.1 = c := by
          intro e he
          cases cq <;> simp only [l, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at he
          · rw [he]
          · rcases he with rfl | rfl <;> rfl
        refine ⟨hF5.mq (l := l) fun e he => by rw [hl e he]; simp, rfl, fun q hq k f => lookup_other (hpc q hq) f l hl, ?_⟩
        exact hO5.volBit (q := ⟨cq, true⟩) rfl (fun e => hx (e ▸ hr)) ⟨plainsOf_lookup_none hxn, volBits_contains hxn⟩ hxc
          ⟨plainsOf_impl_none hmokP hr, volBits_impl hmokP hr⟩
      have hd5 : s5.dm = dm := by rw [hT5.dm, hT.dm, hdm]
      have ht5 : s5.tenv = σk1.tags := hF5.tenv
      have hsz5 : SizeOk (lsizeM dm σk1) s5 :=
        sizeOk_lsizeM hs.sane
          (by rw [PEnv.ecs_of_ids hik1]; exact hic0.of_ids (by rw [hT5.ids, hT.ids]) hd5)
          hF5.tagsOk (by rw [hT5.ids]; exact htdk) ht5
      have htdk5 : TdOk σk1.tds s5.ids := by rw [hT5.ids]; exact htdk
      cases m with
      | plain y' ty cq a =>
        obtain ⟨specs, dr, e, hdr, ha⟩ := lfield_plain hd'
        obtain ⟨t0', c0', hb', hD⟩ := lmdeclr_elab hdr
        simp only [Ast.StructDecl.field.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨rfl, rfl⟩ := hbM.unique hb'
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hf
        obtain ⟨r2, s6, h6, hf⟩ := stbind_ok hf
        simp only [List.forIn_cons, List.forIn_nil] at h6
        obtain ⟨r3, s7, h7, h6⟩ := stbind_ok h6
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h7
        obtain ⟨di, s8, h8, h7⟩ := stbind_ok h7
        obtain ⟨hs8, rfl⟩ := hD _ hsz5 hF5.tagsOk htdk5 _ _ _ h8
        rw [hs8] at h7
        simp only at h7
        have hny := names_rev_contains (by rw [← hms]; exact hnd) (y := y') rfl
        cases hLy : L.contains y'
        case true =>
          simp only [hLy, ↓reduceIte] at h7
          exact absurd h7 err_bind_ok
        simp only [hLy, Bool.false_eq_true, ↓reduceIte] at h7
        have hot : memTy σk1.tags ty = true := by
          simp only [lmemOk, Bool.and_eq_true] at hmok; exact hmok.1.1.1
        obtain ⟨al, hsa, hsz⟩ := memTy_size hs _ hF5.pos ty hot
        have hsaL := sizeAlign_ext hXL _ hsa
        split at h7
        · simp [memTy, objTy, incPtr] at hot
        obtain ⟨b4, s9, h9, h7⟩ := stbind_ok h7
        rw [isComplete_eq] at h9
        simp only [Except.ok.injEq, Prod.mk.injEq] at h9
        obtain ⟨rfl, rfl⟩ := h9
        simp only [hd5, ht5, hsa, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h7
        have hal : ∀ sx : Elab.St, sx.dm = dm → sx.tenv = σk1.tags → alignOf ty sx = .ok (al, sx) :=
          fun sx h1 h2 => alignOf_eq (by rw [h1, h2]; exact hsa)
        have hso : ∀ sx : Elab.St, sx.dm = dm → sx.tenv = σk1.tags →
            Elab.sizeOf ty sx = .ok (szOf dm σk1.tags ty, sx) :=
          fun sx h1 h2 => sizeOf_eq (by rw [h1, h2]; exact hsa)
        simp only [lpack, hsaL] at hq1
        cases hq1
        have hck : ∀ (w : String) (sx : Elab.St), sx.dm = dm → sx.tenv = σk1.tags →
            checkAlignas a ty w sx = .ok ((), sx) := fun w sx h1 h2 =>
          checkAlignas_ok (by simp only [lmemOk, Bool.and_eq_true] at hmok; exact hmok.2) hsa h1 h2
        have hlk := plainsOf_lookup_none hny
        have hyc := cqs_contains hq hmok hny
        have hyv := volBits_contains hny
        have finT : (cq.const || cq.volatile) = true → ∀ s6 : Elab.St, s6 = { s5 with memberQuals :=
            (((if u then CompositeKind.union else .struct), c, y'), cq.const, cq.volatile) :: s5.memberQuals } →
            BlockTagsP dm σb sb (((if u then CompositeKind.union else .struct), c) :: P) σk1 s6 ∧
            TagFrame s5 s6 ∧
            (∀ q ∈ P, ∀ k f, s6.memberQuals.lookup (k, q.2, f) = s5.memberQuals.lookup (k, q.2, f)) ∧
            OwnQ s6.memberQuals (if u then .union else .struct) c (pms ++ [.plain y' ty cq a]) q.cqs := by
          rintro hcq s6 rfl
          refine ⟨hF5.mq (l := [(((if u then CompositeKind.union else .struct), c, y'), cq.const, cq.volatile)])
            (by simp), rfl, fun q hq k f => ?_, by
              have := hO5.plain (ty := ty) cq a hlk hyc hyv
              rwa [if_pos hcq] at this⟩
          have : ((k, q.2, f) == ((if u then CompositeKind.union else .struct), c, y')) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, not_and]
            exact fun _ e _ => hpc q hq e
          simp only [List.lookup_cons, this]
        have finF : (cq.const || cq.volatile) = false → ∀ s6 : Elab.St, s6 = s5 →
            BlockTagsP dm σb sb (((if u then CompositeKind.union else .struct), c) :: P) σk1 s6 ∧
            TagFrame s5 s6 ∧
            (∀ q ∈ P, ∀ k f, s6.memberQuals.lookup (k, q.2, f) = s5.memberQuals.lookup (k, q.2, f)) ∧
            OwnQ s6.memberQuals (if u then .union else .struct) c (pms ++ [.plain y' ty cq a]) q.cqs := by
          rintro hcq s6 rfl
          refine ⟨hF5, rfl, fun _ _ _ _ => rfl, ?_⟩
          have := hO5.plain (ty := ty) cq a hlk hyc hyv
          rwa [if_neg (by simp [hcq])] at this
        cases hcq : (cq.const || cq.volatile)
        · cases u <;>
          simp only [StateT.bind, get, getThe, MonadStateOf.get, StateT.get, bind, Except.bind, pure,
            StateT.pure, Except.pure,
            ← ha, hck, hal, hso, hd5, ht5, Bool.and_false, Bool.or_false, hcq,
            Nat.not_lt_zero, gt_iff_lt, ↓reduceIte, Bool.false_eq_true,
            Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and] at h7 <;>
          (try (split at h7; exact absurd h7 err_bind_ok)) <;>
          (try simp only [StateT.bind, get, getThe, MonadStateOf.get, StateT.get, bind, Except.bind,
            pure, StateT.pure, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
            ← ha, hck, hal, hso, hd5, ht5, Nat.not_lt_zero, gt_iff_lt,
            ↓reduceIte, Bool.false_eq_true] at h7) <;>
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h7
            obtain ⟨rfl, rfl⟩ := h7
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h6 hf
            obtain ⟨rfl, rfl⟩ := h6
            obtain ⟨rfl, rfl⟩ := hf
            refine ⟨_, rfl, σk1, _, _, _, lfields_snoc hpf hstep, hq', tuple_names ?_ ?_,
              fin _ _ _ (finF hcq _ ?_)⟩
            all_goals first
              | rfl
              | exact LPack.add_ms (LPack.close_tuple q _) _ _
              | exact LPack.add_rest (LPack.close_tuple q _) _ _ (by rfl) (by rfl)
              | exact LPack.addU_ms (LPack.close_tuple q _) _ _
              | exact LPack.addU_rest (LPack.close_tuple q _) _ _ (by rfl) (by rfl)
              | simp [hd5, ht5]
        · cases u <;>
          simp only [StateT.bind, get, getThe, MonadStateOf.get, StateT.get, bind, Except.bind, pure,
            StateT.pure, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
            ← ha, hck, hal, hso, hd5, ht5, Bool.and_false, Bool.or_false, hcq,
            Nat.not_lt_zero, gt_iff_lt, ↓reduceIte, Bool.false_eq_true,
            Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and] at h7 <;>
          (try (split at h7; exact absurd h7 err_bind_ok)) <;>
          (try simp only [StateT.bind, get, getThe, MonadStateOf.get, StateT.get, bind, Except.bind,
            pure, StateT.pure, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
            ← ha, hck, hal, hso, hd5, ht5, Nat.not_lt_zero, gt_iff_lt,
            ↓reduceIte, Bool.false_eq_true] at h7) <;>
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h7
            obtain ⟨rfl, rfl⟩ := h7
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h6 hf
            obtain ⟨rfl, rfl⟩ := h6
            obtain ⟨rfl, rfl⟩ := hf
            refine ⟨_, rfl, σk1, _, _, _, lfields_snoc hpf hstep, hq', tuple_names ?_ ?_,
              fin _ _ _ (finT hcq _ ?_)⟩
            all_goals first
              | rfl
              | exact LPack.add_ms (LPack.close_tuple q _) _ _
              | exact LPack.add_rest (LPack.close_tuple q _) _ _ (by rfl) (by rfl)
              | exact LPack.addU_ms (LPack.close_tuple q _) _ _
              | exact LPack.addU_rest (LPack.close_tuple q _) _ _ (by rfl) (by rfl)
              | simp [hd5, ht5]
      | bits y' k w cq n =>
        obtain ⟨cq, vq⟩ := cq
        obtain ⟨specs, dd, we, wi, we', e, hb', hwe, hw, h0, rfl, rfl, hdd⟩ := lfield_bits hd'
        simp only [Ast.StructDecl.field.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨rfl, rfl⟩ := hbM.unique (.inr hb')
        cases u
        case true =>
          have hnI : ∀ x, y' = some x → ¬ ImplMem x := by rintro x rfl; exact lmemOk_bits hmok
          have hnC : ∀ x, y' = some x → q.cqs.contains x = false := by
            rintro x rfl
            exact cqs_none hq (hnI _ rfl) (names_rev_contains (by rw [← hms]; exact hnd) rfl)
          simp only [lmemOk, Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true] at hmok
          obtain ⟨hwle, hy⟩ := hmok
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hf
          obtain ⟨r2, s6, h6, hf⟩ := stbind_ok hf
          simp only [List.forIn_cons, List.forIn_nil] at h6
          obtain ⟨r3, s7, h7, h6⟩ := stbind_ok h6
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false] at h7
          obtain ⟨di, s8, h8, h7⟩ := stbind_ok h7
          have hdi : s8 = s5 ∧ di = { name := y', ty := { ty := .int k, const := cq, volatile := vq } } := by
            rcases hdd with ⟨y'', rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have := elabDeclarator_ldirect (sz := litSize) (sizeOk_lit _) (ptrs := []) rfl rfl h8
              simpa using this
            · have := elabDeclarator_none (ptrs := []) rfl h8
              simpa using this
          obtain ⟨hs8, rfl⟩ := hdi
          rw [hs8] at h7
          simp only at h7
          simp only [hwe] at h7
          obtain ⟨⟨kw, wv⟩, s9, h9, h7⟩ := stbind_ok h7
          obtain ⟨hs9, hwv⟩ := hsz5 _ _ _ _ _ _ hw h9
          rw [hs9] at h7
          simp only at hwv
          subst hwv
          simp only [StateT.bind, get, getThe, MonadStateOf.get, StateT.get, bind, Except.bind, pure,
            Except.pure, hd5] at h7
          have hbits : ((if (k == IntKind.bool) = true then 1 else dm.width k : Nat)) =
              (if k = .bool then 1 else dm.width k) := by
            by_cases e : k = .bool <;> simp [e]
          have hc1 : (decide (wv < 0) ||
              decide (wv > (((if (k == IntKind.bool) = true then 1 else dm.width k : Nat)) : Int))) = false := by
            rw [hbits]
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.not_lt, gt_iff_lt]
            exact ⟨h0, by omega⟩
          have hc2 : (wv.toNat == 0 && y'.isSome) = false := by
            rcases y' with _ | x
            · simp
            · have := (hy x rfl).1; simp; omega
          simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte, Bool.or_false] at h7
          -- a bit-field of a union: at its first bit, in a member of its own (§6.7.2.1p16)
          simp only [lpack, ↓reduceIte] at hq1
          by_cases hw0 : wv.toNat = 0 <;>
          rcases y' with _ | x <;>
          (first | (cases hLx : L.contains x <;> cases cq <;> cases vq) | have hLx : True := trivial) <;>
          simp only [hw0, beq_self_eq_true, beq_iff_eq, ↓reduceIte, Bool.false_eq_true, bne_self_eq_false,
            bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false, gt_iff_lt, Nat.lt_irrefl,
            Nat.pos_iff_ne_zero, hLx, Bool.or_false, Bool.or_true] at h7 hq1 <;>
          first
          | (have := (hy _ rfl).1; omega)
          | (exact absurd h7 err_bind_ok)
          | (simp at hq1; done)
          | (simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
                Option.some.injEq, StateT.bind, bind, Except.bind, modify, modifyGet,
                MonadStateOf.modifyGet, StateT.modifyGet, List.cons_append, List.nil_append] at h7 hq1
             obtain ⟨rfl, hs7⟩ := h7
             subst hq1
             subst hs7
             simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h6 hf
             obtain ⟨rfl, rfl⟩ := h6
             obtain ⟨rfl, rfl⟩ := hf
             refine ⟨_, rfl, σk1, _, _, _, lfields_snoc hpf hstep, hq', tuple_names ?_ ?_, ?_⟩
             · first | rfl | (simp; done)
             · first | rfl | (simp; done)
             · first
               | exact fin _ _ _ (finN [] _ (plainsOf_snoc_bits _ _ _ _ _ _) (by first | rfl | exact volBits_none _ _ _ _) (by simp))
               | exact fin _ _ _ (finV _ _ _ _ _ _ (.inl (isRunMember_bf q.runs)) (hnI _ rfl)
                   (names_rev_contains (by rw [← hms]; exact hnd) rfl) (hnC _ rfl))
               | exact fin _ _ _ (finN [_, _] _ (plainsOf_snoc_bits _ _ _ _ _ _) rfl (by
                 intro z hz
                 rcases List.mem_cons.1 hz with rfl | hz
                 · exact .inr (names_rev_contains (by rw [← hms]; exact hnd) rfl)
                 · obtain rfl := List.mem_singleton.1 hz
                   exact .inl (.inl (isRunMember_bf _)))))
        have hnI : ∀ x, y' = some x → ¬ ImplMem x := by rintro x rfl; exact lmemOk_bits hmok
        have hnC : ∀ x, y' = some x → q.cqs.contains x = false := by
          rintro x rfl
          exact cqs_none hq (hnI _ rfl) (names_rev_contains (by rw [← hms]; exact hnd) rfl)
        simp only [lmemOk, Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true] at hmok
        obtain ⟨hwle, hy⟩ := hmok
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hf
        obtain ⟨r2, s6, h6, hf⟩ := stbind_ok hf
        simp only [List.forIn_cons, List.forIn_nil] at h6
        obtain ⟨r3, s7, h7, h6⟩ := stbind_ok h6
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false] at h7
        obtain ⟨di, s8, h8, h7⟩ := stbind_ok h7
        have hdi : s8 = s5 ∧ di = { name := y', ty := { ty := .int k, const := cq, volatile := vq } } := by
          rcases hdd with ⟨y'', rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have := elabDeclarator_ldirect (sz := litSize) (sizeOk_lit _) (ptrs := []) rfl rfl h8
            simpa using this
          · have := elabDeclarator_none (ptrs := []) rfl h8
            simpa using this
        obtain ⟨hs8, rfl⟩ := hdi
        rw [hs8] at h7
        simp only at h7
        simp only [hwe] at h7
        obtain ⟨⟨kw, wv⟩, s9, h9, h7⟩ := stbind_ok h7
        obtain ⟨hs9, hwv⟩ := hsz5 _ _ _ _ _ _ hw h9
        rw [hs9] at h7
        simp only at hwv
        subst hwv
        simp only [StateT.bind, get, getThe, MonadStateOf.get, StateT.get, bind, Except.bind, pure,
          Except.pure, hd5] at h7
        have hbits : ((if (k == IntKind.bool) = true then 1 else dm.width k : Nat)) =
            (if k = .bool then 1 else dm.width k) := by
          by_cases e : k = .bool <;> simp [e]
        have hc1 : (decide (wv < 0) ||
            decide (wv > (((if (k == IntKind.bool) = true then 1 else dm.width k : Nat)) : Int))) = false := by
          rw [hbits]
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.not_lt, gt_iff_lt]
          exact ⟨h0, by omega⟩
        have hc2 : (wv.toNat == 0 && y'.isSome) = false := by
          rcases y' with _ | x
          · simp
          · have := (hy x rfl).1; simp; omega
        simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte, Bool.or_false] at h7
        simp only [lpack, Bool.false_eq_true, ↓reduceIte] at hq1
        -- a bit-field of width 0 that ends the run (`n`): the run has bytes or not
        by_cases hn : wv.toNat = 0 ∧ n = true
        · obtain ⟨hw0, rfl⟩ := hn
          rcases y' with _ | x
          rotate_left
          · have := (hy _ rfl).1; omega
          rcases hst : q.start with _ | st <;>
          simp only [hst, hw0, Option.isNone_none, Option.isNone_some, Option.getD_none, Option.getD_some,
            beq_self_eq_true, ↓reduceIte, Bool.false_eq_true] at h7 hq1 <;>
          split at h7 <;> rename_i hlen <;> simp only [hlen, ↓reduceIte] at hq1 <;>
          · simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
               Option.some.injEq, StateT.bind, bind, Except.bind, modify, modifyGet,
               MonadStateOf.modifyGet, StateT.modifyGet, List.cons_append, List.nil_append] at h7 hq1
            obtain ⟨rfl, hs7⟩ := h7
            subst hq1
            subst hs7
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h6 hf
            obtain ⟨rfl, rfl⟩ := h6
            obtain ⟨rfl, rfl⟩ := hf
            refine ⟨_, rfl, σk1, _, _, _, lfields_snoc hpf hstep, hq', tuple_names ?_ ?_, ?_⟩
            · first | rfl | (simp; done)
            · first | rfl | (simp; done)
            · first
              | exact fin _ _ _ (finN [] _ (plainsOf_snoc_bits _ _ _ _ _ _) (by first | rfl | exact volBits_none _ _ _ _) (by simp))
              | exact fin _ _ _ (finV _ _ _ _ _ _ (.inl (isRunMember_bf q.runs)) (hnI _ rfl)
                  (names_rev_contains (by rw [← hms]; exact hnd) rfl) (hnC _ rfl))
              | exact fin _ _ _ (finN [_, _] _ (plainsOf_snoc_bits _ _ _ _ _ _) rfl (by
                  intro z hz
                  rcases List.mem_cons.1 hz with rfl | hz
                  · exact .inr (names_rev_contains (by rw [← hms]; exact hnd) rfl)
                  · obtain rfl := List.mem_singleton.1 hz
                    exact .inl (.inl (isRunMember_bf _))))
        have hn0 : wv.toNat = 0 → n = false := fun h => by
          cases n with
          | false => rfl
          | true => exact absurd ⟨h, rfl⟩ hn
        by_cases hcr : (if q.start.isNone then 8 * q.cur else q.bitpos) / (8 * dm.sizeOf k) =
            ((if q.start.isNone then 8 * q.cur else q.bitpos) + wv.toNat - 1) / (8 * dm.sizeOf k) <;>
        by_cases hw0 : wv.toNat = 0 <;>
        (first | cases hn0 hw0 | skip) <;>
        rcases hst : q.start with _ | st <;>
        rcases y' with _ | x <;>
        (first | (cases hLx : L.contains x <;> cases cq <;> cases vq) | have hLx : True := trivial) <;>
        simp only [hst, Option.isNone_none, Option.isNone_some, ↓reduceIte, Bool.false_eq_true] at hcr <;>
        simp only [hst, hw0, hcr, Option.isNone_none, Option.isNone_some, Option.getD_none, Option.getD_some,
          beq_self_eq_true, beq_iff_eq, ↓reduceIte, Bool.false_eq_true, bne_self_eq_false, bne_iff_ne, ne_eq,
          not_false_eq_true, not_true_eq_false, hLx, Bool.or_false, Bool.or_true] at h7 hq1 <;>
        first
        | (have := (hy _ rfl).1; omega)
        | (exact absurd h7 err_bind_ok)
        | (simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
              Option.some.injEq, StateT.bind, bind, Except.bind, modify, modifyGet,
              MonadStateOf.modifyGet, StateT.modifyGet, List.cons_append, List.nil_append] at h7 hq1
           obtain ⟨rfl, hs7⟩ := h7
           subst hq1
           subst hs7
           simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h6 hf
           obtain ⟨rfl, rfl⟩ := h6
           obtain ⟨rfl, rfl⟩ := hf
           refine ⟨_, rfl, σk1, _, _, _, lfields_snoc hpf hstep, hq', tuple_names ?_ ?_, ?_⟩
           · first | rfl | (simp; done)
           · first | rfl | (simp; done)
           · first
             | exact fin _ _ _ (finN [] _ (plainsOf_snoc_bits _ _ _ _ _ _) (by first | rfl | exact volBits_none _ _ _ _) (by simp))
             | exact fin _ _ _ (finV _ _ _ _ _ _ (.inl (isRunMember_bf q.runs)) (hnI _ rfl)
                 (names_rev_contains (by rw [← hms]; exact hnd) rfl) (hnC _ rfl))
             | exact fin _ _ _ (finN [_, _] _ (plainsOf_snoc_bits _ _ _ _ _ _) rfl (by
                 intro z hz
                 rcases List.mem_cons.1 hz with rfl | hz
                 · exact .inr (names_rev_contains (by rw [← hms]; exact hnd) rfl)
                 · obtain rfl := List.mem_singleton.1 hz
                   exact .inl (.inl (isRunMember_bf _)))))
      | flex y' k w a =>
        exact absurd (hib rfl) (by simp [LMem.inBlock])
      | anon ta cq a =>
        obtain ⟨sa, ra, ka, ca, e, hsu, hra, hba, rfl, ha⟩ := lfield_anon hd'
        simp only [Ast.StructDecl.field.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨rfl, rfl⟩ := hbM.unique (.inr hba)
        simp only [List.isEmpty_nil, ↓reduceIte] at hf
        rw [lalign_any (by intro x hx; cases x <;> first | rfl | cases hx) hmal] at hf
        have hss : ∃ pr u' mem', SuPre pr ∧ ss = pr ++ [.su u' none mem'] := by
          rcases hcase with ⟨-, e⟩ | ⟨u', x', mem', pr, hpr, rfl, -, -, -⟩
          · simp only [Ast.StructDecl.field.injEq] at e
            obtain ⟨rfl, -⟩ := e
            rw [suSpecs_noSu _ ?_ ?_ hsu] at hf
            rotate_left
            · intros; rfl
            · intros; rfl
            simp only [Bool.not_false, ↓reduceIte] at hf
            exact absurd hf err_bind_ok
          · rcases x' with _ | x'
            · exact ⟨pr, u', mem', hpr, rfl⟩
            · rcases hpr with rfl | rfl <;>
              simp only [List.nil_append, List.cons_append, List.any_cons, List.any_nil, Bool.or_false, Bool.not_false, ↓reduceIte] at hf <;>
              exact absurd hf err_bind_ok
        obtain ⟨pr, u', mem', hpr, rfl⟩ := hss
        have hany : ∀ g : Ast.Spec → Bool, g (Ast.Spec.su u' none mem') = true →
            (pr ++ [Ast.Spec.su u' none mem']).any g = true := fun g hg => by simp [hg]
        rw [hany] at hf
        rotate_left
        · rfl
        simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte] at hf
        rw [stget_bind] at hf
        replace hf := ite_err_bind' hf
        rw [stget_bind] at hf
        obtain ⟨L', s7, h7, hf⟩ := stbind_ok hf
        have hs7 : s7 = s5 := by
          refine forIn_pre _ (fun _ _ sx => sx = s5) _ ?_ _ [] _ _ _ _ rfl rfl h7
          intro _ _ _ _ _ r' s'' _ hI hb'
          subst hI
          split at hb'
          · exact absurd hb' err_bind_ok
          · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hb'
            obtain ⟨rfl, rfl⟩ := hb'
            exact ⟨_, rfl, rfl⟩
        subst hs7
        have hot : objTy σk1.tags (.composite ka ca) = true := by
          simp only [lmemOk, Bool.and_eq_true] at hmok; exact hmok.1
        obtain ⟨al, hsa, hsz⟩ := objTy_size hs _ hF5.pos _ hot
        have hsaL := sizeAlign_ext hXL _ hsa
        have hal : ∀ sx : Elab.St, sx.dm = dm → sx.tenv = σk1.tags →
            alignOf (.composite ka ca) sx = .ok (al, sx) :=
          fun sx h1 h2 => alignOf_eq (by rw [h1, h2]; exact hsa)
        have hso : ∀ sx : Elab.St, sx.dm = dm → sx.tenv = σk1.tags →
            Elab.sizeOf (.composite ka ca) sx = .ok (szOf dm σk1.tags (.composite ka ca), sx) :=
          fun sx h1 h2 => sizeOf_eq (by rw [h1, h2]; exact hsa)
        have hck : ∀ (w : String) (sx : Elab.St), sx.dm = dm → sx.tenv = σk1.tags →
            checkAlignas a (.composite ka ca) w sx = .ok ((), sx) := fun w sx h1 h2 =>
          checkAlignas_ok (by simp only [lmemOk, Bool.and_eq_true] at hmok; exact hmok.2) hsa h1 h2
        have hckm := fun w mq => hck w { s7 with memberQuals := mq } hd5 ht5
        have halm := fun mq => hal { s7 with memberQuals := mq } hd5 ht5
        have hsom := fun mq => hso { s7 with memberQuals := mq } hd5 ht5
        simp only [lpack, hsaL] at hq1
        cases hq1
        cases u <;> cases cq <;>
        simp only [StateT.bind, bind, Except.bind, pure, StateT.pure, Except.pure,
          ← ha, hck _ _ hd5 ht5, hckm, Bool.false_eq_true, Bool.or_false, modify, modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet,
          Nat.not_lt_zero, gt_iff_lt, ↓reduceIte, List.forIn_nil] at h7 hf <;>
        simp only [h7, hck _ _ hd5 ht5, hckm, hal _ hd5 ht5, hso _ hd5 ht5, halm, hsom] at hf <;>
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl⟩ := hf
          refine ⟨_, rfl, σk1, _, _, _, lfields_snoc hpf hstep, hq', tuple_names ?_ ?_, ?_⟩
          rotate_left 2
          · first
            | exact fin _ _ _ (finN [] _ (by simp [plainsOf]) rfl (by simp))
            | exact fin _ _ _ (finN [_] _ (by simp [plainsOf]) rfl (by
                intro x hx
                obtain rfl := List.mem_singleton.1 hx
                exact .inl (.inr (startsWith_dot _))))
          all_goals first
            | rfl
            | exact LPack.add_ms (LPack.close_tuple q _) _ _
              | exact LPack.add_rest (LPack.close_tuple q _) _ _ (by rfl) (by rfl)
              | exact LPack.addU_ms (LPack.close_tuple q _) _ _
              | exact LPack.addU_rest (LPack.close_tuple q _) _ _ (by rfl) (by rfl)
            | (simp; done)
    obtain ⟨σk, pms, q, L, hpf, hq, hb, hFL, hTL, hXL, hNL, F1, F2, F4, OQ⟩ := this
    rw [hl] at hpf
    simp only [Option.some.injEq, Prod.mk.injEq] at hpf
    obtain ⟨rfl, rfl⟩ := hpf
    rw [hp] at hq
    cases hq
    subst hb
    dsimp only at he
    have hdL : sL.dm = dm := by rw [hTL.dm, hdm]
    have htL : sL.tenv = σL.tags := hFL.tenv
    have hne : L.isEmpty = false := by
      cases h : L.isEmpty
      · rfl
      · exfalso
        rcases hst : p.start with _ | st <;> simp only [hst, h, ↓reduceIte] at he
        · exact absurd he err_bind_ok
        · repeat' split at he
          all_goals exact absurd he err_bind_ok
    have hdef : TypeEnv.define sL.dm sL.tenv
        ⟨(if u then .union else .struct), c, p.final, p.align⟩ = some E := by
      rw [hdL, htL]; exact hE
    obtain ⟨f0, fs, hf0L⟩ : ∃ f0 fs, sL.tags = f0 :: fs := by
      cases e : sL.tags with
      | nil => exact absurd e hFL.here.2.2
      | cons f0 fs => exact ⟨f0, fs, rfl⟩
    obtain ⟨HL, -⟩ := lfields_here hl
    have hyh : y ∈ σL.here := (HL y hyh0).1
    have hy0 : '.' ∉ y.toList →
        f0.lookup y = some (tagInfoOf ((if u then .union else .struct), c)) := by
      intro hyd
      have hya : y ≠ anonTag := fun e => hyd (e ▸ by decide)
      have hst : σL.stags y = some ((if u then .union else .struct), c) := by
        rw [(HL y hyh0).2 hya]; exact hys0 hya
      have h1 := hFL.stag y _ c hst
      have h2 := (hFL.here.1 y).2 hyh
      rw [hf0L] at h1 h2
      simp only [List.head?_cons, Option.bind_some] at h2
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h2
      simp only [List.findSome?_cons, hv] at h1
      rw [hv, h1]; rfl
    have FINAL : ∀ s2 : Elab.St, s2.tenv = E →
        s2.composites = sL.composites.push ⟨(if u then .union else .struct), c, p.final, p.align⟩ →
        s2.bitFields = (if p.bfs.isEmpty then sL.bitFields
          else (((if u then .union else .struct : CompositeKind), c), p.bfs) :: sL.bitFields) →
        s2.memberQuals = sL.memberQuals → s2.flex = sL.flex → s2.coreTags = sL.coreTags →
        s2.tagNext = sL.tagNext → s2.tagCount = sL.tagCount → TagFrame sL s2 →
        (∃ f1, s2.tags = f1 :: fs ∧ f1.lookup y = some (tagInfoOf ((if u then .union else .struct), c)) ∧
          ∀ z, z ≠ y → f1.lookup z = f0.lookup z) →
        NestOkB dm σb sb P σ { σL with
          tags := E
          stags := fun z => if z = y then some ((if u then .union else .struct), c) else σL.stags z
          cq := fun k' tg f =>
            if k' = (if u then .union else .struct) ∧ tg = c then
              Qual.or ((((plainsOf ms).lookup f).map (·.2)).getD {}) { const := p.cqs.contains f, volatile := (volBits ms).contains f }
            else σL.cq k' tg f
          bits := if p.bfs.isEmpty then σL.bits
            else (((if u then .union else .struct), c), p.bfs) :: σL.bits
          flex := flexEntry dm σL.tags (if u then .union else .struct) c p ++ σL.flex }
          s s2 u tag (.composite (if u then .union else .struct) c) := by
      intro s2 hte hco hbf hmq hfl hct htn hcnt hTf ⟨f1, hf1, hl1y, hl1⟩
      have hcqL : ∀ k' f, σL.cq k' c f = {} := fun k' f => by
        rw [F2 _ List.mem_cons_self k' f]; exact hcqc k' f
      have hfcL : ∀ k', σL.tags.find? k' c = none := fun k' => by
        rw [F1 _ List.mem_cons_self k']; exact hfc k'
      have hcl := hFL.close hs hyh hdotc OQ hcqL hfcL himpl hms hnd (by rw [hku]; exact hp)
        (by rw [lpack_noFlex dm _ _ {} ms p (fun m hm => LMem.isFlex_of_inBlock (lfields_inBlock hl m hm)) hp])
        hE hte hco hbf hmq hfl hct htn hcnt
        ⟨f0, f1, fs, hf0L, hf1, hl1y, hl1⟩
      obtain ⟨ci, rfl, hci, -, -⟩ := define_cons hE
      have htg : tagOf tag = y := by
        rcases hyc with ⟨rfl, -⟩ | ⟨rfl, rfl⟩ <;> rfl
      have hX0 : TExt σ.tags σL.tags := ht0 ▸ hXL
      refine ⟨c, rfl, by simp [htg], by rw [htg]; exact hyh, hcl, hTL.trans hTf, hX0.trans (define_ext hE),
        Nat.le_trans hn0 hNL, fun q hq => ⟨fun k => ?_, fun k f => ?_, fun k f => ?_⟩⟩
      · have hqc' : q.2 ≠ c := hpc q hq
        simp only [TypeEnv.find?, List.find?_cons, hci]
        simp only [show (c == q.2) = false by simpa using Ne.symm hqc', Bool.and_false]
        have := F1 q (List.mem_cons_of_mem _ hq) k
        simp only [TypeEnv.find?] at this
        rw [this, ht0]
      · have hqc' : q.2 ≠ c := hpc q hq
        simp only [hqc', and_false, ↓reduceIte]
        rw [F2 q (List.mem_cons_of_mem _ hq) k f, hcq0]
      · rw [hmq, F4 q hq k f, hq0]
    have hfx : p.flex = none := by
      rw [lpack_noFlex dm _ _ {} ms p (fun m hm => LMem.isFlex_of_inBlock (lfields_inBlock hl m hm)) hp]
    rcases hst : p.start with _ | st
    simp only [hst, hne, Bool.false_eq_true, ↓reduceIte, List.append_nil, bind, StateT.bind, get,
      getThe, MonadStateOf.get, StateT.get, Except.bind, pure, Except.pure] at he
    rw [show p.ms = p.final by simp [LPack.final, hst], hdef] at he
    rotate_left
    have hfin : p.final = if runLen p.bfs s!".bf{p.runs}" st p.bitpos none > 0 then
        p.ms ++ [({ name := s!".bf{p.runs}", ty := .array (.int .uchar) (runLen p.bfs s!".bf{p.runs}" st p.bitpos none) } : Member)]
        else p.ms := by
      simp only [LPack.final, hst, hfx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    simp only [hst, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at he
    by_cases hl : runLen p.bfs s!".bf{p.runs}" st p.bitpos none > 0
    simp only [hl, hne, Bool.false_eq_true, ↓reduceIte, List.append_nil, bind, StateT.bind, get,
      getThe, MonadStateOf.get, StateT.get, Except.bind, pure, Except.pure] at he
    rw [if_pos hl] at hfin
    rw [← hfin, hdef] at he
    rotate_left
    simp only [hl, hne, Bool.false_eq_true, ↓reduceIte, List.append_nil, bind, StateT.bind, get,
      getThe, MonadStateOf.get, StateT.get, Except.bind, pure, Except.pure] at he
    rw [if_neg hl] at hfin
    rw [← hfin, hdef] at he
    all_goals
      simp only [set, StateT.set, MonadStateOf.set, StateT.bind, pure, Except.pure,
        bind, Except.bind] at he
      rcases hyc with ⟨rfl, hyd⟩ | ⟨rfl, rfl⟩
      · simp only [] at he
        obtain ⟨rfl, rfl⟩ := he
        exact FINAL _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
          ⟨f0, hf0L, hy0 hyd, fun _ _ => rfl⟩
      · simp only at he
        obtain ⟨r1, s1, h1, he⟩ := stbind_ok he
        simp only [lookupTagHere, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
          StateT.pure, Except.pure, Except.bind, hf0L, List.head?_cons, Option.bind_some,
          Except.ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        by_cases hq : f0.lookup anonTag =
            some { isEnum := false, kind := if u then .union else .struct, core := c }
        · simp only [hq, ne_eq, not_true_eq_false, ↓reduceIte, StateT.pure, pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact FINAL _ rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨f0, rfl, hq, fun _ _ => rfl⟩
        · simp only [hq, ne_eq, not_false_eq_true, ↓reduceIte] at he
          obtain ⟨r3, s3, h3, he⟩ := stbind_ok he
          have e3 := bindTag_ok h3
          simp only [hf0L] at e3
          subst e3
          simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine FINAL _ rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨_, rfl, ?_, fun z hz => ?_⟩
          · simp [tagInfoOf]
          · have : (z == anonTag) = false := by simpa using hz
            simp only [List.lookup_cons, this]
  obtain ⟨c, S0, hc⟩ : ∃ c S0, structCore (if u then .union else .struct) tag s = .ok (c, S0) := by
    have he' := he
    rw [elabStruct] at he'
    obtain ⟨c, s1, h1, -⟩ := stbind_ok he'
    exact ⟨c, s1, h1⟩
  cases tag with
  | some x =>
    obtain ⟨hx, hdot, σ', ms, hf, hdc⟩ := ldefine_tagB hd
    obtain ⟨hcx, hfr, hF0, hmq, hq1, hcq1, hf1⟩ := h.openFresh hl2 hx hc
    subst hcx
    exact key x _ _ S0 σ' ms hc hF0 hfr (by simp [PEnv.openTag]) hmq rfl rfl (by rw [hmq]; exact hq1)
      hcq1 hf1 (.inl ⟨rfl, hdot⟩) (blockTag_dot _ _) (by simp [PEnv.openTag])
      (fun _ => by simp [PEnv.openTag]) hf hdc rfl
  | none =>
    obtain ⟨σ', ms, hf, hdc⟩ := ldefine_anonB hd
    obtain ⟨hcc, hfr, hF0, hmq, hq1, hcq1, hf1⟩ := h.openAnon hc
    subst hcc
    exact key anonTag _ _ S0 σ' ms hc hF0 hfr (by simp [PEnv.openTag]) hmq rfl rfl
      (by rw [hmq]; exact hq1) hcq1 hf1 (.inr ⟨rfl, rfl⟩) (blockTag_dot _ _) (by simp [PEnv.openTag])
      (fun h => absurd rfl h) hf hdc rfl

/-- The elaborator on the definition of a structure or union type with
the tag `x`, if any, in a block (§6.7.2.1, §6.7.2.3p6): the scopes agree
after it, with the identifiers `σ1` of `PEnv.defBlock`. -/
theorem elabStruct_block (hs : PSane dm) {σ1 : PEnv} {s s1 : Elab.St} {u : Bool} {x : Option String}
    {members : List Ast.StructDecl} {t : CType} {n : Nat}
    (ha : PAgrees dm σ s ctx env) (hh : HereAg σ s) (hl2 : 2 ≤ s.ids.length)
    (hdb : σ.defBlock dm u x members = some σ1)
    (hct : TExt σ1.tags ctx.tenv)
    (he : elabStruct (n + 1) u x members s = .ok (t, s1)) :
    ∃ c, t = .composite (if u then .union else .struct) c ∧
      σ1.stags (tagOf x) = some (if u then .union else .struct, c) ∧ tagOf x ∈ σ1.here ∧
      HereAg σ1 s1 ∧
      IKeeps σ σ1 s s1 ∧ s1.ids = s.ids ∧ s1.blocks = s.blocks ∧ s1.used = s.used ∧
      (∀ c, s1.isGlobalName c = s.isGlobalName c) ∧ s1.switches = s.switches ∧ s1.objs = s.objs ∧
      ∀ env', PAgrees dm σ s ctx env' → PAgrees dm σ1 s1 ctx env' := by
  have hdmS : s.dm = dm := ha.dm
  by_cases hre : ∃ y, x = some y ∧ y ∈ σ.here
  rotate_left
  · -- a new type, whose members may define types themselves
    have hd : ldefine dm true σ u x members = some σ1 := by
      unfold PEnv.defBlock at hdb
      cases x with
      | none => exact hdb
      | some y =>
        have : y ∉ σ.here := fun h => hre ⟨y, rfl, h⟩
        simpa [this] using hdb
    obtain ⟨c, rfl, hst, hxh, hB, hTF, hX, -, -⟩ :=
      ldefine_elabB hs n (BlockTagsP.ofAgrees ha hh) hdmS hl2 ha.tdef ha.ice.ofEcs hd he
    have hty := hB.tyAg (by rw [hTF.dm, hdmS])
    obtain ⟨hi1, hr1, hc1, hsg1⟩ := ldefine_ids hd
    have hlen : s1.tags.length = s.tags.length := by
      have e := hB.tl
      obtain ⟨f, fs, hf⟩ : ∃ f fs, s.tags = f :: fs := by
        cases e : s.tags with
        | nil => exact absurd e hh.2.2
        | cons f fs => exact ⟨f, fs, rfl⟩
      obtain ⟨f', fs', hf'⟩ : ∃ f fs, s1.tags = f :: fs := by
        cases e : s1.tags with
        | nil => exact absurd e hB.here.2.2
        | cons f fs => exact ⟨f, fs, rfl⟩
      rw [hf, hf'] at e ⊢
      simp only [List.drop_succ_cons, List.drop_zero] at e
      simp [e]
    have hpr : progOf' s1 = progOf' s := by
      have := hB.tn
      unfold TagFrame at hTF
      rw [hTF] at this ⊢
      simp only [progOf'] at this ⊢
      rw [this]
      rfl
    refine ⟨c, rfl, hst, hxh, hB.here, ⟨by rw [hTF.ids], by rw [hTF.ids], hTF.dm, by rw [hTF]; try rfl,
      by rw [hTF]; try rfl, by rw [hTF]; try rfl, fun _ h => by rw [hTF]; exact h, fun _ h => by rw [hTF]; exact h,
      hB.tl, hlen, hpr, hty, hB.ext, hB.undot⟩, hTF.ids, by rw [hTF]; try rfl, by rw [hTF]; try rfl,
      fun _ => by rw [hTF]; try rfl, by rw [hTF]; try rfl, congrArg (·.objs) hTF, fun env' h' => ?_⟩
    exact h'.retype hi1 hr1 hc1 hsg1 hB.ext hct hTF.ids hTF.dm (by rw [hTF]; try rfl) (by rw [hTF]; try rfl)
      (by rw [hTF]; try rfl) (fun _ => by rw [hTF]; try rfl) hB.stag hty (by rw [PEnv.defBlock_eq hdb]; rfl)
      (by rw [PEnv.defBlock_eq hdb]; rfl) (by rw [PEnv.defBlock_eq hdb]; rfl)
      (by rw [PEnv.defBlock_eq hdb]; rfl) (by rw [hTF]; try rfl)
      (fileTy_eq (congrArg (·.objs) hTF) (by rw [hTF]; try rfl))
  -- a definition that completes a type the block declares before
  obtain ⟨x, rfl, hx⟩ := hre
  have hdb' : σ.defAgain dm (if u then .union else .struct) x members = some σ1 := by
    simpa [PEnv.defBlock, hx] using hdb
  obtain ⟨ms, c, hm, hst, hdt⟩ := PEnv.defAgain_some hdb'
  have hdt' := hdt
  obtain ⟨himpl, hms, E, hE, rfl⟩ := PEnv.defineTag_some hdt'
  obtain ⟨c0, S0, hc⟩ : ∃ c0 S0, structCore (if u then .union else .struct) (some x) s =
      .ok (c0, S0) := by
    rw [elabStruct] at he
    obtain ⟨c, s1, h1, -⟩ := stbind_ok he
    exact ⟨c, s1, h1⟩
  -- the type the tag declares in the block, before its members
  have pre : c0 = c ∧ '.' ∈ c.toList ∧
      (∀ env', PAgrees dm σ s ctx env' → PAgrees dm σ S0 ctx env') ∧
      HereAg σ S0 ∧ IKeeps σ σ s S0 ∧ tagOf (some x) ∈ σ.here ∧ S0.ids = s.ids ∧
      S0.blocks = s.blocks ∧ S0.used = s.used ∧ (∀ c, S0.isGlobalName c = s.isGlobalName c) ∧
      S0.switches = s.switches ∧ S0.objs = s.objs ∧ S0.flex = s.flex ∧ S0.tenv = s.tenv ∧ S0.dm = s.dm := by
    obtain ⟨f, fs, hf⟩ : ∃ f fs, s.tags = f :: fs := by
      cases e : s.tags with
      | nil => exact absurd e hh.2.2
      | cons f fs => exact ⟨f, fs, rfl⟩
    rcases structCore_block hl2 hc with ⟨hn, -⟩ | ⟨ti, hti, rfl, rfl⟩
    · have := (hh.1 x).2 hx; rw [hn] at this; cases this
    · have h1 := ha.stag x _ c hst
      have h2 : S0.tags.findSome? (·.lookup x) = some ti := by
        rw [hf] at hti ⊢; exact findSome_head (by simpa using hti)
      rw [h1] at h2
      cases h2
      have hdot := hh.2.1 x hx _ _ hst
      exact ⟨rfl, hdot, fun _ h => h, hh, (PKeeps.refl _).ikeeps ha.tyAg, hx, rfl, rfl, rfl,
        fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, hdot, hA, hh0, k0, hx0, hi0, hb0, hu0, hg0, hsw0, hob0, hf0, ht0, hd0⟩ := pre
  have ha0 := hA env ha
  have hdef : TypeEnv.define s.dm s.tenv
      { kind := if u then .union else .struct, tag := c0, members := coreMembers ms } = some E := by
    rw [hdmS, ha.tenv]; simpa [coreMembers] using hE
  have hok : ∀ m ∈ ms, objTy s.tenv m.2.1 = true := fun m hm' => by
    rw [ha.tenv]; simpa using (hms m hm').1
  obtain ⟨rfl, hs1⟩ := elabStruct_core n u (some x) members s s1 t σ.stags ms hm hok hdef
    (by rw [ha.tenv]; exact ha.pos) (by rw [hdmS]; exact hs) hc hd0 ht0 hf0 ha0.stag ha0.tdef
    (fun q => sizeOk_lsizeM hs.sane
      (ha0.ice.ofEcs.of_ids (s' := { S0 with memberQuals := q }) rfl ha0.dm)
      ha0.stag ha0.tdef ha0.tenv)
    (fun hx => by cases hx) he
  have hty : TyAg _ s1 := TyAg.define hs ha0.tyAg (hd0.trans hdmS) hdt (by rw [hs1]) (by rw [hs1])
    (by rw [hs1]) (by rw [hs1]) (by rw [hs1]) (by rw [hs1]) (by rw [hs1])
  subst hs1
  have hne : ∀ y : String, '.' ∉ y.toList → c0 ≠ y := fun y hy e => hy (e ▸ hdot)
  have hnd : (ms.map (·.1)).Nodup := by
    have := (define_nodup hE).1
    simpa [Function.comp_def] using this
  obtain ⟨ci, hEeq, hci, -, -⟩ := define_cons hE
  refine ⟨c0, rfl, hst, hx0, hh0.congr rfl rfl rfl, k0.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ h => h, fun _ h => h, rfl, rfl, rfl, hty, define_ext hE, fun y hy => ⟨fun k => ?_,
    fun k f => ?_, fun k f => ?_, Iff.rfl⟩⟩, hi0, hb0, hu0, hg0, hsw0, hob0, fun env' h' => ?_⟩
  · simp only
    rw [hEeq]
    have : ci.decl.tag ≠ y := by rw [hci]; exact hne y hy
    simp [TypeEnv.find?, this]
  · simp only
    rw [lookup_append', memberQs_lookup _ _ _ hnd]
    simp [Ne.symm (hne y hy)]
  · simp [Ne.symm (hne y hy)]
  have h0 := hA env' h'
  exact h0.retype rfl rfl rfl rfl (define_ext hE) hct rfl rfl rfl rfl rfl (fun _ => rfl) h0.stag hty

/-- `struct x;` or `union x;` in a block (§6.7.2.3p7), then the block
items `rest`, which the elaborator elaborates with `q`. -/
theorem itemsC_fwd {l : Nat} {u : Bool} {x : String} {rest : List Ast.BlockItem}
    {s s2 s3 : Elab.St} {out cr : List Stmt} {B : List (Ident × CType)}
    {bs : List (List (Ident × CType))}
    (hok : litemsOk dm σ (.decl l (.decl [.suRef u x] []) :: rest) = true)
    (ha : PAgrees dm σ s ctx env) (hh : HereAg σ s)
    (htx : TExt (tagsI dm σ (.decl l (.decl [.suRef u x] []) :: rest)).tags ctx.tenv)
    (hB : s.blocks = B :: bs) (hl2 : 2 ≤ s.ids.length)
    (heq : elabDecl (.decl [.suRef u x] []) s = .ok (out, s2)) {q : E (List Stmt)}
    (hq : ItemsH dm ctx rest q bs) (heq2 : q s2 = .ok (cr, s3)) :
    ItemsC dm ctx σ (.decl l (.decl [.suRef u x] []) :: rest) s (out ++ cr) s3 B bs := by
  generalize hK : (if u then CompositeKind.union else .struct) = K
  have hk : litemsOk dm (σ.fwdTag K x) rest = true := by
    have h0 := hok
    simp only [litemsOk] at h0
    rw [← hK]; simpa [litemsOk, ldecl_nil, ltagItem] using h0
  have htI : tagsI dm σ (.decl l (.decl [.suRef u x] []) :: rest) = tagsI dm (σ.fwdTag K x) rest := by
    rw [← hK]; simp only [tagsI, scopeD_suRef]
  have hsT : ∀ nm, statsI dm σ nm (.decl l (.decl [.suRef u x] []) :: rest) =
      statsI dm (σ.fwdTag K x) nm rest := fun nm => by
    rw [← hK]; simp [statsI, ldecl_nil, ltagItem]
  have hbT : blockTys dm σ (.decl l (.decl [.suRef u x] []) :: rest) =
      blockTys dm (σ.fwdTag K x) rest := by
    rw [← hK]; simp [blockTys, ldecl_nil, ltagItem]
  unfold ItemsC ItemsT
  rw [htI] at htx ⊢
  rw [hbT]
  obtain ⟨rfl, hcase⟩ := elabDecl_fwd hl2 heq
  rw [hK] at hcase
  simp only [List.nil_append]
  obtain ⟨f, fs, hf⟩ : ∃ f fs, s.tags = f :: fs := by
    cases e : s.tags with
    | nil => exact absurd e hh.2.2
    | cons f fs => exact ⟨f, fs, rfl⟩
  rcases hcase with ⟨hn, c, s1, hc, hb⟩ | ⟨hs, rfl⟩
  · have hxh : x ∉ σ.here := fun h => by
      have := (hh.1 x).2 h; rw [hn] at this; cases this
    obtain ⟨rfl, -, -, rfl⟩ := newBlockTag_ok hc
    have e2 := bindTag_ok hb
    simp only [hf] at e2
    subst e2
    rw [show blockTag x s.tagCount = blockTag x σ.ntag by rw [ha.cnt]] at heq2
    have F := fun env' (ha' : PAgrees dm σ s ctx env') => fwdState (k := K) ha' hh hxh hf
    obtain ⟨ha2, hh2, k1⟩ := F env ha
    obtain ⟨k2, hw2, D, hb3, hD, hn, hfr, hu, hag⟩ := hq _ env _ cr s3 _ hk ha2 hh2 htx hB hl2 heq2
    refine ⟨k1.trans k2, (hw2.after rfl rfl).congr hsT, D, hb3, hD, hn, hfr, hu, fun env' ps ha' hpe => ?_⟩
    exact agreeL_items_fwd (by rw [hK]; exact (hag env' ps (F env' ha').1 hpe).retop rfl)
  · have hfw : σ.fwdTag K x = σ := by
      have : x ∈ σ.here := (hh.1 x).1 (by simp [hs])
      simp [PEnv.fwdTag, this]
    rw [hfw] at hk htx ⊢
    obtain ⟨k2, hw2, D, hb3, hD, hn, hfr, hu, hag⟩ := hq _ env _ cr s3 _ hk ha hh htx hB hl2 heq2
    refine ⟨k2, by rw [hfw] at hsT; exact hw2.congr hsT, D, hb3, hD, hn, hfr, hu, fun env' ps ha' hpe => ?_⟩
    have := hag env' ps ha' hpe
    exact agreeL_items_fwd (by rw [hK, hfw]; exact this)

/-- The definition of a structure or union type with the tag `x`, if
any, in a block (§6.7.2.1, §6.7.2.3p6), with the declarators `ds`, then the block
items `rest`, which the elaborator elaborates with `q`. -/
theorem itemsC_tagDef (hs : PSane dm) (hc : ctx.dm = dm) {l : Nat} {u : Bool} {x : Option String}
    {members : List Ast.StructDecl} {ds : List Ast.InitDeclarator} {rest : List Ast.BlockItem}
    {s s2 s3 : Elab.St} {out cr : List Stmt} {B : List (Ident × CType)}
    {bs : List (List (Ident × CType))}
    (hok : litemsOk dm σ (.decl l (.decl [.su u x members] ds) :: rest) = true)
    (ha : PAgrees dm σ s ctx env) (hh : HereAg σ s)
    (htx : TExt (tagsI dm σ (.decl l (.decl [.su u x members] ds) :: rest)).tags ctx.tenv)
    (hB : s.blocks = B :: bs) (hl2 : 2 ≤ s.ids.length)
    (heq : elabDecl (.decl [.su u x members] ds) s = .ok (out, s2)) {q : E (List Stmt)}
    (hq : ItemsH dm ctx rest q bs) (heq2 : q s2 = .ok (cr, s3)) :
    ItemsC dm ctx σ (.decl l (.decl [.su u x members] ds) :: rest) s (out ++ cr) s3 B bs := by
  rcases hdb : σ.defBlock dm u x members with _ | σ1
  · simp [litemsOk, lassertOk, lenumDecl, ltdefDecl, ltdef, lstatItem, lstatDecl, lstatTy, lextItem, lextDecl, ldecl_su, ltagItem, hdb] at hok
  have hxs : x.isSome = true ∨ ds ≠ [] := by
    cases ds with
    | cons _ _ => exact .inr (List.cons_ne_nil _ _)
    | nil =>
      cases x with
      | some _ => exact .inl rfl
      | none => simp [litemsOk, lassertOk, lenumDecl, ltdefDecl, ltdef, lstatItem, lstatDecl, lstatTy, lextItem, lextDecl, ldecl_su, ltagItem, hdb] at hok
  have htI : tagsI dm σ (.decl l (.decl [.su u x members] ds) :: rest) =
      tagsI dm σ1 (.decl l (.decl [.suRef u (tagOf x)] ds) :: rest) := by
    simp only [tagsI, scopeD_su hdb]
  rw [htI] at htx
  obtain ⟨info, S1, h1, h2⟩ := elabDecl_suDef hl2 hxs heq
  rw [show fuel = 99998 + 1 + 1 from rfl] at h1
  obtain ⟨t', S, hS⟩ := elabSpecs_su_ok h1
  obtain ⟨c, rfl, hst1, hx1, hh1, k1, hi1, hb1, hu1, hg1, hsw1, hob1, hA⟩ :=
    elabStruct_block hs ha hh hl2 hdb ((tagsI_ext σ1 _).trans htx) hS
  obtain ⟨rfl, rfl⟩ := elabSpecs_def hS h1
  replace h2 : elabDeclarators false _ ds S1 = .ok (out, s2) := h2
  have hfw : σ1.fwdTag (if u then .union else .struct) (tagOf x) = σ1 := by simp [PEnv.fwdTag, hx1]
  have htop : topK S1 = topK s := by simp only [topK, hsw1]
  have hfr : ∀ D : List (Ident × CType), (∀ c ∈ D.map (·.1), c ∉ S1.used ∧ S1.isGlobalName c = false) →
      ∀ c ∈ D.map (·.1), c ∉ s.used ∧ s.isGlobalName c = false := fun D h c hc' => by
    rw [← hu1, ← hg1]; exact h c hc'
  cases ds with
  | nil =>
    have hxs' : x.isSome = true := hxs.resolve_right (fun h => h rfl)
    replace htI : tagsI dm σ (.decl l (.decl [.su u x members] []) :: rest) = tagsI dm σ1 rest := by
      rw [htI]; simp only [tagsI, scopeD_suRef, hfw]
    replace htx : TExt (tagsI dm σ1 rest).tags ctx.tenv := by
      simpa only [tagsI, scopeD_suRef, hfw] using htx
    have hok' : litemsOk dm σ1 rest = true := by
      have h0 := hok
      simp only [litemsOk] at h0
      simpa [litemsOk, ldecl_su, ltagItem, hdb, hxs'] using h0
    rw [elabDeclarators_nil rfl rfl] at h2
    simp only [Except.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have hbT : blockTys dm σ (.decl l (.decl [.su u x members] []) :: rest) =
        blockTys dm σ1 rest := by simp [blockTys, ldecl_su, ltagItem, hdb, hxs']
    obtain ⟨k2, hw2, D, hb3, hD, hn, hf, hu, hag⟩ :=
      hq σ1 env S1 cr s3 B hok' (hA env ha) hh1 htx (by rw [hb1]; exact hB) (by rw [hi1]; exact hl2)
        heq2
    refine ⟨by rw [htI]; exact k1.trans k2, (hw2.after hob1 (congrArg (·.2.2.2.2.2.1) k1.prog)).congr fun nm => by
      simp [statsI, ldecl_su, ltagItem, hdb, hxs'], D, hb3, by rw [hbT]; exact hD, hn, hfr D hf, hu,
      fun env' ps ha' hpe => agreeL_items_tagDef hdb (agreeL_items_fwd ?_)⟩
    rw [hfw]
    exact (hag env' ps (hA env' ha') hpe).retop htop
  | cons d ds' =>
    have e : ltagItem dm σ (.decl [.su u x members] (d :: ds')) =
        (ldecl (lsizeT dm σ1) σ1.stags σ1.tds (.decl [.suRef u (tagOf x)] (d :: ds'))).map
          (fun r => (σ1, some r)) := by
      simp [ltagItem, hdb]
    rcases hd0 : ldecl (lsizeT dm σ1) σ1.stags σ1.tds (.decl [.suRef u (tagOf x)] (d :: ds')) with
      _ | ⟨x', t, c', i⟩
    · simp [litemsOk, lassertOk, lenumDecl, ltdefDecl, ltdef, lstatItem, lstatDecl, lstatTy, lextItem, lextDecl, ldecl_su, e, hd0] at hok
    have hd : ldecl (lsizeT dm σ1) σ1.stags σ1.tds (.decl [.suRef u (tagOf x)] (d :: ds')) = some (x', t, c', i) := hd0
    have hok' : litemsOk dm σ1 (.decl l (.decl [.suRef u (tagOf x)] (d :: ds')) :: rest) = true := by
      simp only [litemsOk, ldecl_su, e, hd0, Option.map_some] at hok
      simp only [litemsOk, hd]
      cases i <;> exact hok
    have hbT : blockTys dm σ (.decl l (.decl [.su u x members] (d :: ds')) :: rest) =
        blockTys dm σ1 (.decl l (.decl [.suRef u (tagOf x)] (d :: ds')) :: rest) := by
      simp [blockTys, ldecl_su, e, hd0, hd]
    have hsp : elabSpecs fuel [.suRef u (tagOf x)] S1 =
        .ok ({ ty := { ty := .composite (if u then .union else .struct) c } }, S1) := by
      rw [show fuel = 99999 + 1 from rfl]
      exact elabSpecs_suRef_ok ((hA env ha).stag (tagOf x) _ c hst1) rfl rfl
    have heq' : elabDecl (.decl [.suRef u (tagOf x)] (d :: ds')) S1 = .ok (out, s2) := by
      rw [elabDecl_suRef (by rw [hi1]; exact hl2) (List.cons_ne_nil _ _) rfl hsp]; exact h2
    have htx' : TExt (tagsI dm σ1 (.decl l (.decl [.suRef u (tagOf x)] (d :: ds')) :: rest)).tags
        ctx.tenv := htx
    obtain ⟨k2, hw2, D, hb3, hD, hn, hf, hu, hag⟩ :=
      itemsC_decl hs hc (by simp [hd]) hok' (hA env ha) hh1 htx' (by rw [hb1]; exact hB)
        (by rw [hi1]; exact hl2) heq' hq heq2
    refine ⟨by rw [htI]; exact k1.trans k2,
      (hw2.after hob1 (congrArg (·.2.2.2.2.2.1) k1.prog)).congr fun nm => by
        simp [statsI, ldecl_su, e, hd0, hd], D, hb3,
      by rw [hbT]; exact hD, hn, hfr D hf, hu,
      fun env' ps ha' hpe => agreeL_items_tagDef hdb ?_⟩
    exact (hag env' ps (hA env' ha') hpe).retop htop

/-- What the elaborator does with a declaration of one object with alignment
specifiers in a block (§6.7.5), whose type is complete: it defines the storage of the
object, if that is of a type of its own (`padType`), and then does what it does
without them, but that the object gets that type. -/
theorem elabAligned_one {info : SpecInfo} {d : Ast.Declarator} {i : Option Ast.Init} {s s2 : Elab.St}
    {out : List Stmt} (h : elabAligned info [⟨d, i⟩] s = .ok (out, s2)) :
    ∃ di s5, elabDeclarator fuel info.ty d s = .ok (di, s5) ∧ (isIncompleteArray di.ty.ty = false →
      ∃ w S1 s2', padType di.ty.ty info.align s = .ok (w, S1) ∧
        elabDeclarators false { info with align := 0, alignas := false } [⟨d, i⟩] S1 = .ok (out, s2') ∧
        s2 = { s2' with blocks := retype w s2'.blocks }) := by
  unfold elabAligned at h
  obtain ⟨s0, s1, h0, h⟩ := stbind_ok h
  cases h0
  obtain ⟨di, s5, h1, h⟩ := stbind_ok h
  refine ⟨di, s5, h1, fun hin => ?_⟩
  rcases hn : di.name with _ | x
  · simp only [hn] at h
    first | exact absurd h err_ok | exact absurd h err_bind_ok
  simp only [hn] at h
  split at h
  · first | exact absurd h err_ok | exact absurd h err_bind_ok
  obtain ⟨⟨⟩, s6, -, h⟩ := stbind_ok h
  obtain ⟨⟨⟩, s7, h7, h⟩ := stbind_ok h
  cases h7
  obtain ⟨w, S1, hw, h⟩ := stbind_ok h
  obtain ⟨out', s2', h8, h⟩ := stbind_ok h
  obtain ⟨⟨⟩, s9, h9, h⟩ := stbind_ok h
  cases h9
  simp only [hin, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨o2, s10, h10, h⟩ := stbind_ok h
  unfold elabAligned at h10
  split at h10
  · exact absurd h10 err_ok
  cases h10
  cases h
  exact ⟨w, S1, s2', hw, by simpa using h8, rfl⟩

/-- The storage of an object with alignment specifiers in the elaborator
(`padType`) and in the surface semantics (`PEnv.padTy`). -/
theorem padType_ok {σ1 : PEnv} {s S1 : Elab.St} {t ty : CType} {a : Nat} {w : Option CType}
    (hty : TyAg σ s) (hdm : s.dm = dm) (hp : σ.padTy dm t a = some (σ1, ty))
    (h : padType t a s = .ok (w, S1)) :
    (w = none ∧ S1 = s ∧ σ1 = σ ∧ ty = t) ∨
      ∃ E, TypeEnv.define dm σ.tags (padDef (blockTag (padTag a) σ.ntag) t a) = some E ∧
        σ1 = { σ with tags := E, ntag := σ.ntag + 1 } ∧ w = some ty ∧
        S1 = { s with
          coreTags := blockTag (padTag a) σ.ntag :: s.coreTags
          tagSrc := (blockTag (padTag a) σ.ntag, .struct, padTag a, s.unit) :: s.tagSrc
          tagCount := s.tagCount + 1, tenv := E
          composites := s.composites.push (padDef (blockTag (padTag a) σ.ntag) t a) } := by
  unfold padType at h
  obtain ⟨s0, s1, h0, h⟩ := stbind_ok h
  cases h0
  unfold PEnv.padTy at hp
  rw [hdm, hty.tenv] at h
  split at hp
  rotate_left
  · cases hp
  rename_i sz b hsa
  simp only [hsa] at h
  split at hp
  · rename_i hab
    simp only [hab, ↓reduceIte] at h
    cases h; cases hp
    exact .inl ⟨rfl, rfl, rfl, rfl⟩
  · rename_i hab
    simp only [hab, ↓reduceIte] at h
    obtain ⟨tag, s2, h1, h⟩ := stbind_ok h
    obtain ⟨rfl, -, -, rfl⟩ := newBlockTag_ok h1
    obtain ⟨s0, s1, h0, h⟩ := stbind_ok h
    cases h0
    rw [hty.cnt] at h
    simp only [hdm, hty.tenv] at h
    split at hp
    rotate_left
    · cases hp
    rename_i E hE
    split at hp
    rotate_left
    · cases hp
    cases hp
    simp only [hE] at h
    cases h
    exact .inr ⟨E, hE, rfl, rfl, by simp only [hty.cnt, hdm]⟩

/-- A declaration of an object with alignment specifiers in a block (`lalignD`,
§6.7.5), then the block items `rest`, which the elaborator elaborates with `q`. -/
theorem itemsC_align (hs : PSane dm) (hc : ctx.dm = dm) {l : Nat} {d d' : Ast.Decl} {σ1 : PEnv}
    {rest : List Ast.BlockItem} {s s2 s3 : Elab.St} {out cr : List Stmt} {B : List (Ident × CType)}
    {bs : List (List (Ident × CType))} (hal : lalignD dm σ d = some (σ1, d'))
    (hok : litemsOk dm σ (.decl l d :: rest) = true) (ha : PAgrees dm σ s ctx env) (hh : HereAg σ s)
    (htx : TExt (tagsI dm σ (.decl l d :: rest)).tags ctx.tenv) (hB : s.blocks = B :: bs)
    (hl2 : 2 ≤ s.ids.length) (heq : elabDecl d s = .ok (out, s2)) {q : E (List Stmt)}
    (hq : ItemsH dm ctx rest q bs) (heq2 : q s2 = .ok (cr, s3)) :
    ItemsC dm ctx σ (.decl l d :: rest) s (out ++ cr) s3 B bs := by
  have hnl := lalignD_ldecl hal
  obtain ⟨⟨x, t, c, i⟩, hd, hti⟩ := ltagItem_lalignD hal
  have htI : tagsI dm σ (.decl l d :: rest) = tagsI dm σ1 (.decl l d' :: rest) := by
    simp only [tagsI, scopeD_align hal]
  rw [htI] at htx
  have hok' : litemsOk dm σ1 (.decl l d' :: rest) = true := by
    simp only [litemsOk, hnl, hti] at hok
    simp only [litemsOk, hd]
    cases i <;> exact hok
  obtain ⟨specs, ds, a, ss, x', t', c', i', ty, rfl, hany, hoal, rfl, hd0, haok, hpad, hte⟩ := lalignD_some hal
  rw [hd] at hte
  cases hte
  have hsa : ∃ sz b, sizeAlign dm σ.tags t = some (sz, b) := by
    unfold PEnv.padTy at hpad
    split at hpad
    · exact ⟨_, _, ‹_›⟩
    · cases hpad
  obtain ⟨sz, b, hsa⟩ := hsa
  have hne : ∀ e, t ≠ .array e 0 := by
    rintro e rfl
    simp [sizeAlign] at hsa
  have hin : isIncompleteArray t = false := by
    unfold isIncompleteArray
    split
    · exact absurd rfl (hne _)
    · rfl
  -- the elaborator: the specifiers, the storage, the declaration without them
  obtain ⟨specs1, dr, i0, he, -, hdr⟩ := ldecl_some hd0
  cases he
  obtain ⟨ps0, t0, c0, hb, hD⟩ := ldeclr_elab hdr
  obtain ⟨info, s4, h1, h2⟩ := elabDecl_run hl2 (List.cons_ne_nil _ _) heq
  obtain ⟨info', h1', rfl⟩ := elabSpecs_lalign (sizeOk_lsizeT hs.sane ha.sz) ha.stag ha.tdef ha.dm ha.tenv hoal h1
  obtain ⟨hs4, rfl⟩ := elabSpecs_lbaseP hb ha.stag ha.tdef h1'
  obtain rfl : s = s4 := hs4.symm
  simp only [Option.isSome_some, Bool.not_false, Bool.and_self, Option.isSome_none, Option.isNone_none,
    Bool.true_or, ↓reduceIte] at h2
  obtain ⟨di, s5, h3, h4⟩ := elabAligned_one h2
  obtain ⟨-, rfl⟩ := hD s (sizeOk_lsizeT hs.sane ha.sz) ha.stag ha.tdef _ _ _ h3
  obtain ⟨w, S1, s2', h5, h6, hw⟩ := h4 hin
  simp only [Option.getD_some] at h5
  have hrun : DeclRun σ1.stags σ1.tds (.decl ss [⟨dr, i0⟩]) S1 out s2' := by
    have e1 : σ1.stags = σ.stags ∧ σ1.tds = σ.tds := by
      rcases PEnv.padTy_some hpad with ⟨rfl, -⟩ | ⟨E, _, _, -, rfl, -⟩ <;> exact ⟨rfl, rfl⟩
    rw [e1.1, e1.2]
    exact ⟨ss, _, _, rfl, fun ps' t0' c0' hb' => (elabSpecs_lbaseP hb' ha.stag ha.tdef h1').2, h6⟩
  have hst : lstoreTy dm σ (ldim dm (σ1.ecsIn x) σ1.tags σ1.bits t i) (.decl specs [⟨dr, i0⟩]) = ty := by
    rw [ldim_ne i hne]; simp [lstoreTy, hoal, hpad]
  have hbT : blockTys dm σ (.decl l (.decl specs [⟨dr, i0⟩]) :: rest) =
      ty :: (blockTys dm σ1 (.decl l (.decl ss [⟨dr, i0⟩]) :: rest)).tail := by
    simp only [blockTys, hnl, hti, hd, hst, List.tail_cons]
  have hb1 : blockTys dm σ1 (.decl l (.decl ss [⟨dr, i0⟩]) :: rest) =
      t :: (blockTys dm σ1 (.decl l (.decl ss [⟨dr, i0⟩]) :: rest)).tail := by
    simp only [blockTys, hd, ldim_ne i hne, List.tail_cons]
  have hsT : ∀ nm, statsI dm σ nm (.decl l (.decl specs [⟨dr, i0⟩]) :: rest) =
      statsI dm σ1 nm (.decl l (.decl ss [⟨dr, i0⟩]) :: rest) := fun nm => by
    simp only [statsI, hnl, hti, hd]
  have hsz : 0 < sz := by
    obtain ⟨b', h7, h8⟩ := objTy_size hs σ.tags ha.pos _ (band_left haok)
    rw [hsa] at h7
    cases h7
    exact h8
  -- the state after the storage
  have F : (∀ env', PAgrees dm σ s ctx env' → PAgrees dm σ1 S1 ctx env') ∧ HereAg σ1 S1 ∧
      IKeeps σ σ1 s S1 ∧ S1.blocks = s.blocks ∧ S1.ids = s.ids ∧ S1.used = s.used ∧
      (∀ c, S1.isGlobalName c = s.isGlobalName c) ∧ S1.switches = s.switches ∧ S1.objs = s.objs ∧
      S1.unit = s.unit ∧
      storeTys w (blockTys dm σ1 (.decl l (.decl ss [⟨dr, i0⟩]) :: rest)) =
        ty :: (blockTys dm σ1 (.decl l (.decl ss [⟨dr, i0⟩]) :: rest)).tail := by
    rcases padType_ok ha.tyAg ha.dm hpad h5 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨E, hE, rfl, rfl, rfl⟩
    · exact ⟨fun _ h => h, hh, (PKeeps.refl _).ikeeps ha.tyAg, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, hb1⟩
    · have hct : TExt E ctx.tenv := (tagsI_ext _ _).trans htx
      have hty := ha.tyAg.pad (s' := { s with
          coreTags := blockTag (padTag a) σ.ntag :: s.coreTags
          tagSrc := (blockTag (padTag a) σ.ntag, .struct, padTag a, s.unit) :: s.tagSrc
          tagCount := s.tagCount + 1, tenv := E
          composites := s.composites.push (padDef (blockTag (padTag a) σ.ntag) t a) })
        ha.dm hE hsa hsz (implTag_pad a σ.ntag) rfl rfl rfl rfl rfl rfl rfl
      have hne' : ∀ y : String, '.' ∉ y.toList → blockTag (padTag a) σ.ntag ≠ y :=
        fun y hy e => hy (e ▸ blockTag_dot _ _)
      obtain ⟨ci, hEeq, hci, -, -⟩ := define_cons hE
      refine ⟨fun env' h' => h'.retype rfl rfl rfl rfl (define_ext hE) hct rfl rfl rfl rfl rfl (fun _ => rfl)
        h'.stag hty, hh.congr rfl rfl rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, rfl, rfl, rfl,
        hty, define_ext hE, fun y hy => ⟨fun k => ?_, fun _ _ => rfl, fun _ _ => rfl, ?_⟩⟩, rfl, rfl, rfl,
        fun _ => rfl, rfl, rfl, rfl, rfl⟩
      · simp only
        rw [hEeq]
        have : ci.decl.tag ≠ y := by rw [hci]; exact hne' y hy
        simp [TypeEnv.find?, this]
      · simp [Ne.symm (hne' y hy)]
  obtain ⟨hA, hh1, k1, hb1', hi1, hu1, hg1, hsw1, hob1, hun1, hsty⟩ := F
  obtain ⟨k2, hw2, D, hb3, hD, hn, hf, hu, hag⟩ :=
    itemsC_declW hs hc (by simp [hd]) hok' (hA env ha) hh1 htx (by rw [hb1']; exact hB)
      (by rw [hi1]; exact hl2) hrun w hw hq heq2
  refine ⟨by rw [htI]; exact k1.trans k2, (hw2.after hob1 hun1).congr hsT, D, hb3,
    by rw [hbT, hD, hsty], hn, fun c' hc' => by rw [← hu1, ← hg1]; exact hf c' hc', hu,
    fun env' ps ha' hpe => agreeL_items_align hal ?_⟩
  exact (hag env' ps (hA env' ha') hpe).retop (by simp only [topK, hsw1])

/-- A declaration of enumeration constants in a block (§6.7.2.2), then
the block items `rest`, which the elaborator elaborates with `q`: the
elaborator binds the enumerators to their values in the innermost scope,
as the surface semantics does (`lenumerators`). -/
theorem itemsC_enum (hs : PSane dm) {l : Nat} {o : Option String} {items : List Ast.Enumerator}
    {c : Bool}
    {rest : List Ast.BlockItem} {s s2 s3 : Elab.St} {out cr : List Stmt}
    {B : List (Ident × CType)} {bs : List (List (Ident × CType))} {σ1 : PEnv}
    (hen : lenumerators dm (σ.enumTag o) items 0 = some σ1)
    (hok : litemsOk dm σ (.decl l (.decl [.enum o items c] []) :: rest) = true)
    (ha : PAgrees dm σ s ctx env) (hh : HereAg σ s)
    (htx : TExt (tagsI dm σ (.decl l (.decl [.enum o items c] []) :: rest)).tags ctx.tenv)
    (hB : s.blocks = B :: bs) (hl2 : 2 ≤ s.ids.length)
    (heq : elabDecl (.decl [.enum o items c] []) s = .ok (out, s2)) {q : E (List Stmt)}
    (hq : ItemsH dm ctx rest q bs) (heq2 : q s2 = .ok (cr, s3)) :
    ItemsC dm ctx σ (.decl l (.decl [.enum o items c] []) :: rest) s (out ++ cr) s3 B bs := by
  have hd : lenumDecl dm σ (.decl [.enum o items c] []) = some σ1 := hen
  have hok' : litemsOk dm σ1 rest = true := by
    have h0 := hok
    simp only [litemsOk] at h0
    simpa [litemsOk, ldecl_nil, ltagItem, hd] using h0
  have htI : tagsI dm σ (.decl l (.decl [.enum o items c] []) :: rest) =
      tagsI dm σ1 rest := by simp only [tagsI, scopeD_enum dm hen]
  have hbT : blockTys dm σ (.decl l (.decl [.enum o items c] []) :: rest) = blockTys dm σ1 rest := by
    simp [blockTys, ldecl_nil, ltagItem, hd]
  obtain ⟨rfl, hx, h2⟩ := elabDecl_enum heq
  obtain ⟨hA0, hh0, k0⟩ := enumTagState ha hh hx
  have ha0 := hA0 env ha
  have hids0 : (enumSt s o).ids = s.ids := by cases o <;> rfl
  have hbl0 : (enumSt s o).blocks = s.blocks := by cases o <;> rfl
  -- the enumerators, as the elaborator binds them in the innermost scope
  let P : PEnv → Elab.St → Prop := fun σ' s' =>
    (∃ I, s' = { enumSt s o with ids := I } ∧ I.drop 1 = s.ids.drop 1 ∧ I.length = s.ids.length) ∧
      (∃ f, σ' = { σ.enumTag o with ids := f }) ∧
      (∀ env', PAgrees dm σ s ctx env' → PAgrees dm σ' s' ctx env') ∧
      PAgrees dm σ' s' ctx env
  have hP : P σ1 s2 := by
    refine elabEnumerators_inv hs.sane P (fun _ _ h => h.2.2.2.sz) ?_ 99999 items 0 _ σ1 _ s2
      ⟨⟨s.ids, by rw [← hids0], rfl, rfl⟩, ⟨σ.ids, by rw [← PEnv.enumTag_ids σ o]⟩, hA0, ha0⟩ hen h2
    rintro σ' s' x v ⟨⟨I, rfl, hI1, hI2⟩, ⟨f, rfl⟩, hA, ha'⟩ -
    have hne : I ≠ [] := ha'.scope
    refine ⟨⟨bindIds I x (.enumConst v), rfl, ?_, ?_⟩, ⟨_, rfl⟩,
      fun env' h' => (hA env' h').bindEnum x v, ha'.bindEnum x v⟩
    · obtain ⟨g, gs, rfl⟩ : ∃ g gs, I = g :: gs := by
        cases I with
        | nil => exact absurd rfl hne
        | cons g gs => exact ⟨g, gs, rfl⟩
      simpa [bindIds] using hI1
    · obtain ⟨g, gs, rfl⟩ : ∃ g gs, I = g :: gs := by
        cases I with
        | nil => exact absurd rfl hne
        | cons g gs => exact ⟨g, gs, rfl⟩
      simpa [bindIds] using hI2
  obtain ⟨⟨I, rfl, hI1, hI2⟩, ⟨f, rfl⟩, hA, ha2⟩ := hP
  have hh2 : HereAg { σ.enumTag o with ids := f } { enumSt s o with ids := I } :=
    hh0.congr rfl rfl rfl
  have htx' : TExt (tagsI dm { σ.enumTag o with ids := f } rest).tags ctx.tenv := by
    rw [htI] at htx; exact htx
  obtain ⟨k2, hw2, D, hb3, hD, hn, hfr, hu, hag⟩ :=
    hq _ env _ cr s3 B hok' ha2 hh2 htx' (by rw [hbl0]; exact hB) (by rw [hI2]; exact hl2) heq2
  have k1 : IKeeps (σ.enumTag o) { σ.enumTag o with ids := f } (enumSt s o) { enumSt s o with ids := I } :=
    ⟨by rw [hids0]; exact hI1, by rw [hids0]; exact hI2, rfl, rfl, rfl, rfl, fun _ h => h,
      fun _ h => h, rfl, rfl, rfl, ha2.tyAg,
      TExt.refl _, fun _ _ => ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, Iff.rfl⟩⟩
  refine ⟨?_, (hw2.after (s1 := s) (by cases o <;> rfl) (by cases o <;> rfl)).congr fun nm => by
    simp [statsI, ldecl_nil, ltagItem, hd], D, hb3, by rw [hbT]; exact hD, hn, ?_, ?_, fun env' ps ha' hpe => ?_⟩
  · rw [htI]
    exact ((k0.trans k1).trans k2).congr rfl rfl rfl rfl rfl rfl
  · intro c' hc'; have := hfr c' hc'; cases o <;> exact this
  · intro c' hc'; have := hu c' hc'; cases o <;> exact this
  · simp only [List.nil_append]
    have := agreeL_items_enum (l := l) (c := c) hen (hag env' ps (hA env' ha') hpe)
    cases o <;> exact this

/-- A static assertion of the fragment (`lassertOk`, §6.7.10): the
elaborator folds its expression to the value `iceT` gives
(`elabICE_iceT`), and leaves its state as it is. -/
theorem elabDecl_assert {σ : PEnv} (hs : Sane dm) {e : Ast.Expr} {msg : Token} {k : IntKind} {v : Int}
    {s s' : Elab.St} {out : List Stmt} (ha : SzScope dm σ s) (hi : iceT dm σ e = some (k, v))
    (h : elabDecl (.assert e msg) s = .ok (out, s')) : s' = s ∧ out = [] := by
  unfold elabDecl at h
  simp only [bind, StateT.bind, Except.bind] at h
  rcases h0 : elabAssert fuel e msg s with _ | ⟨u, s1⟩ <;> rw [h0] at h
  · cases h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [show fuel = 99999 + 1 from rfl, elabAssert] at h0
  simp only [bind, StateT.bind, Except.bind] at h0
  rcases h1 : elabICE 99999 e "the expression of _Static_assert" s with _ | ⟨⟨⟨k', x'⟩, s2⟩⟩ <;>
    rw [h1] at h0
  · cases h0
  obtain ⟨rfl, -, -⟩ := elabICE_iceT hs ha hi h1
  dsimp only at h0
  split at h0
  · exact absurd h0 err_ok
  · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
    exact ⟨h0.2.symm, rfl⟩

/-- A static assertion in a block (§6.7.10), then the block items `rest`, which
the elaborator elaborates with `q`: the elaborator checks it, and keeps its
state. -/
theorem itemsC_assert (hs : PSane dm) {l : Nat} {e : Ast.Expr} {msg : Token}
    {rest : List Ast.BlockItem} {s s2 s3 : Elab.St} {out cr : List Stmt}
    {B : List (Ident × CType)} {bs : List (List (Ident × CType))}
    (hla : lassertOk dm σ (.assert e msg) = true)
    (hok : litemsOk dm σ rest = true)
    (ha : PAgrees dm σ s ctx env) (hh : HereAg σ s)
    (htx : TExt (tagsI dm σ (.decl l (.assert e msg) :: rest)).tags ctx.tenv)
    (hB : s.blocks = B :: bs) (hl2 : 2 ≤ s.ids.length)
    (heq : elabDecl (.assert e msg) s = .ok (out, s2)) {q : E (List Stmt)}
    (hq : ItemsH dm ctx rest q bs) (heq2 : q s2 = .ok (cr, s3)) :
    ItemsC dm ctx σ (.decl l (.assert e msg) :: rest) s (out ++ cr) s3 B bs := by
  have htI : tagsI dm σ (.decl l (.assert e msg) :: rest) = tagsI dm σ rest := by
    simp only [tagsI, scopeD_assert]
  have hbT : blockTys dm σ (.decl l (.assert e msg) :: rest) = blockTys dm σ rest := by
    simp [blockTys, ldecl, ltagItem, lenumDecl, ltdefDecl, ltdef, lstatDecl, lstatTy, lextDecl]
  obtain ⟨e', msg', k, v, he, hi, -⟩ := lassertOk_some hla
  cases he
  obtain ⟨rfl, rfl⟩ := elabDecl_assert hs.sane ha.sz hi heq
  rw [htI] at htx
  obtain ⟨k2, hw2, D, hb3, hD, hn, hfr, hu, hag⟩ := hq _ env _ cr s3 B hok ha hh htx hB hl2 heq2
  refine ⟨by rw [htI]; exact k2, hw2.congr fun nm => by
    simp [statsI, ldecl, ltagItem, lenumDecl, ltdefDecl, ltdef, lstatDecl, lstatTy, lextDecl], D, hb3, by rw [hbT]; exact hD,
    hn, hfr, hu, fun env' ps ha' hpe => ?_⟩
  simp only [List.nil_append]
  exact agreeL_items_assert (hag env' ps ha' hpe)

/-- A typedef declaration in a block (§6.7.8), then the block items
`rest`, which the elaborator elaborates with `q`: the elaborator binds
the typedef name in the innermost scope to the type it names, as the
surface semantics does (`ltdefDecl`). -/
theorem itemsC_tdef (hs : PSane dm) {l : Nat} {d : Ast.Decl} {x : String} {t : CType} {c : Qual}
    {rest : List Ast.BlockItem} {s s2 s3 : Elab.St} {out cr : List Stmt}
    {B : List (Ident × CType)} {bs : List (List (Ident × CType))}
    (htd : ltdef dm σ d = some (x, t, c))
    (hok : litemsOk dm σ (.decl l d :: rest) = true)
    (ha : PAgrees dm σ s ctx env) (hh : HereAg σ s)
    (htx : TExt (tagsI dm σ (.decl l d :: rest)).tags ctx.tenv)
    (hB : s.blocks = B :: bs) (hl2 : 2 ≤ s.ids.length)
    (heq : elabDecl d s = .ok (out, s2)) {q : E (List Stmt)}
    (hq : ItemsH dm ctx rest q bs) (heq2 : q s2 = .ok (cr, s3)) :
    ItemsC dm ctx σ (.decl l d :: rest) s (out ++ cr) s3 B bs := by
  obtain ⟨specs, dr, rfl, hdr, hot⟩ := ltdef_some htd
  have hok' : litemsOk dm (σ.bind x (.tdef t c)) rest = true := by
    have h0 := hok
    simp only [litemsOk] at h0
    simpa [litemsOk, ldecl_storage, ltagItem, lenumDecl, ltdefDecl, htd] using h0
  have htI : tagsI dm σ (.decl l (.decl (.storage "typedef" :: specs) [⟨dr, none⟩]) :: rest) =
      tagsI dm (σ.bind x (.tdef t c)) rest := by
    simp only [tagsI, scopeD_tdef dm htd]
  have hbT : blockTys dm σ (.decl l (.decl (.storage "typedef" :: specs) [⟨dr, none⟩]) :: rest) =
      blockTys dm (σ.bind x (.tdef t c)) rest := by
    simp [blockTys, ldecl_storage, ltagItem, lenumDecl, ltdefDecl, htd]
  -- the elaborator binds the typedef name in the innermost scope
  obtain ⟨ps0, t0, c0, hb, hD⟩ := ltdeclr_elab hdr
  obtain ⟨rfl, rfl⟩ := elabDecl_tdef
    (fun _ _ _ h1 => elabSpecs_stor (by decide) hb ha.stag ha.tdef h1)
    (hD s (sizeOk_lsizeT hs.sane ha.sz) ha.stag ha.tdef) heq
  have hA : ∀ env', PAgrees dm σ s ctx env' → PAgrees dm (σ.bind x (.tdef t c))
      { s with ids := bindIds s.ids x (.typedef { ty := t, const := c.const, volatile := c.volatile }) } ctx env' :=
    fun env' h' => h'.bindTdef x t c (tdTy_shape hot)
  obtain ⟨g, gs, hg⟩ : ∃ g gs, s.ids = g :: gs := by
    cases e : s.ids with
    | nil => exact absurd e ha.scope
    | cons g gs => exact ⟨g, gs, rfl⟩
  have hI1 : (bindIds s.ids x (.typedef { ty := t, const := c.const, volatile := c.volatile })).drop 1 = s.ids.drop 1 := by
    simp [bindIds, hg]
  have hI2 : (bindIds s.ids x (.typedef { ty := t, const := c.const, volatile := c.volatile })).length = s.ids.length := by
    simp [bindIds, hg]
  have ha2 := hA env ha
  have hh2 : HereAg (σ.bind x (.tdef t c))
      { s with ids := bindIds s.ids x (.typedef { ty := t, const := c.const, volatile := c.volatile }) } := hh.congr rfl rfl rfl
  have htx' : TExt (tagsI dm (σ.bind x (.tdef t c)) rest).tags ctx.tenv := by
    rw [htI] at htx; exact htx
  obtain ⟨k2, hw2, D, hb3, hD, hn, hfr, hu, hag⟩ :=
    hq _ env _ cr s3 B hok' ha2 hh2 htx' hB (by rw [hI2]; exact hl2) heq2
  have k1 : IKeeps σ (σ.bind x (.tdef t c)) s
      { s with ids := bindIds s.ids x (.typedef { ty := t, const := c.const, volatile := c.volatile }) } :=
    ⟨hI1, hI2, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, rfl, rfl, rfl, ha2.tyAg,
      TExt.refl _, fun _ _ => ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, Iff.rfl⟩⟩
  refine ⟨?_, (hw2.after rfl rfl).congr fun nm => by
    simp [statsI, ldecl_storage, ltagItem, lenumDecl, ltdefDecl, htd], D, hb3, by rw [hbT]; exact hD, hn, hfr, hu, fun env' ps ha' hpe => ?_⟩
  · rw [htI]
    exact k1.trans k2
  · simp only [List.nil_append]
    exact agreeL_items_tdef htd (hag env' ps (hA env' ha') hpe)

/-- A subobject of a type without bit-fields (`lnoBits`) is no bit-field,
and has none. -/
theorem lfsub_noBits {dm : DataModel} {E : TypeEnv} {B : LBits} {N : Nat} {t : CType} {off : Nat}
    {path : List LStep} {i : Nat} {r : Nat × CType × List LStep × Option (Nat × Nat) × Nat}
    (hn : lnoBits E (N + 1) t = true) (h : lfsub dm E B t off path i = some r) :
    r.2.2.2.1 = none ∧ lnoBits E N r.2.1 = true := by
  unfold lfsub at h
  split at h
  · cases h; exact ⟨rfl, by simpa [lnoBits] using hn⟩
  · rename_i k tag
    split at h
    · rename_i fs hfs
      split at h
      · rename_i j o m hj
        cases h
        obtain ⟨ci, j', m', o', hci, hm, -, hf⟩ := lflds_mem hfs (List.mem_of_getElem? hj)
        rcases hf with ⟨-, hf⟩ | ⟨b, -, -, -, hf⟩
        · cases hf
          simp only [lnoBits, hci, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hn
          exact ⟨rfl, (hn m (List.mem_of_getElem? hm)).2⟩
        · cases hf
      · rename_i j o b hj
        split at h
        · exfalso
          obtain ⟨ci, j', m', o', hci, hm, -, hf⟩ := lflds_mem hfs (List.mem_of_getElem? hj)
          rcases hf with ⟨-, hf⟩ | ⟨b', hr, -, -, hf⟩
          · cases hf
          · simp only [lnoBits, hci, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hn
            rw [(hn m' (List.mem_of_getElem? hm)).1] at hr
            cases hr
        · cases h
      · cases h
    · cases h
  · cases h

/-- The leaves of an initializer of an object without bit-fields
(`lnoBits`) are of no bit-field. -/
theorem lobj_noBits {dm : DataModel} {ec : String → Option Int} {E : TypeEnv} {B : LBits}
    {ok : CType → Ast.Expr → Bool} : ∀ n : Nat,
    (∀ N t off path i ls, n ≤ N → lnoBits E N t = true → lobj dm ec E B ok n t off path i = some ls →
      ∀ l ∈ ls, l.bf = none) ∧
    (∀ N t off path items b f r, n ≤ N → lnoBits E N t = true →
      llist dm ec E B ok n t off path items b f = some r → ∀ l ∈ r.1, l.bf = none) ∧
    (∀ N t off path items b f idx count r, n ≤ N → lnoBits E N t = true →
      litems dm ec E B ok n t off path items b f idx count = some r → ∀ l ∈ r.1, l.bf = none)
  | 0 => ⟨fun _ _ _ _ _ _ _ _ h => by simp [lobj] at h, fun _ _ _ _ _ _ _ _ _ _ h => by simp [llist] at h,
      fun _ _ _ _ _ _ _ _ _ _ _ _ h => by simp [litems] at h⟩
  | n + 1 => by
    obtain ⟨ihO, ihL, ihI⟩ := lobj_noBits (dm := dm) (ec := ec) (E := E) (B := B) (ok := ok) n
    refine ⟨fun N t off path i ls hN hn h => ?_, fun N t off path items b f r hN hn h => ?_,
      fun N t off path items b f idx count r hN hn h => ?_⟩
    · rcases hso : lstrOf t i with _ | ⟨k, len, x, k', vs⟩
      case some =>
        simp only [lobj, hso] at h
        split at h
        · simp only [lchars] at h
          split at h
          · cases h
          simp only [Option.some.injEq] at h
          subst h
          intro l hl
          obtain ⟨⟨j, v⟩, -, rfl⟩ := List.mem_map.1 hl
          rfl
        · cases h
      cases i with
      | expr x =>
        obtain ⟨rfl, -, -⟩ := lobj_expr hso h
        intro l hl; simp only [List.mem_singleton] at hl; subst hl; rfl
      | list items b2 =>
        cases t
        case array | composite =>
          simp only [lobj, hso] at h
          split at h
          · cases h
          · split at h
            · rename_i heq; cases h; exact ihL N _ _ _ _ _ _ _ (by omega) hn heq
            · cases h
        all_goals
          rcases items with _ | ⟨⟨_ | ⟨d, ds⟩, i'⟩, _ | ⟨it2, rest⟩⟩ <;> simp only [lobj, hso] at h <;>
            first | cases h | exact ihO N _ _ _ _ _ (by omega) hn h
    · simp only [llist] at h
      split at h
      · exact ihI N _ _ _ _ _ _ _ _ _ (by omega) hn h
      · cases h
    · obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      cases items with
      | nil =>
        simp only [litems, Option.some.injEq] at h; subst h; simp
      | cons it rest =>
        obtain ⟨desig, i⟩ := it
        simp only [litems] at h
        split at h
        · cases h; simp
        split at h
        · cases h
        split at h
        · split at h
          · cases h
          · cases h; simp
        split at h
        · cases h
        rename_i soff sty spath bf jj hsub
        obtain ⟨hbf, hn'⟩ := lfsub_noBits hn hsub
        simp only at hbf hn'
        subst hbf
        have hmk : ∀ l ∈ lmark t off path jj, l.bf = none := by
          intro l hl; unfold lmark at hl; split at hl
          · simp only [List.mem_singleton] at hl; subst hl; rfl
          · cases hl
        split at h
        · split at h
          · rename_i ls r1 h1
            obtain ⟨⟨ls2, r2⟩, h2, he⟩ := Option.map_eq_some_iff.1 h
            subst he
            intro l hl
            rcases List.mem_append.1 hl with hl | hl
            · rcases List.mem_append.1 hl with hl | hl
              · exact hmk l hl
              · exact ihL N _ _ _ _ _ _ _ (by omega) hn' h1 l hl
            · exact ihI (N + 1) _ _ _ _ _ _ _ _ _ (by omega) hn h2 l hl
          · cases h
        · split at h
          · split at h
            · rename_i ls r1 h1
              split at h
              · cases h
              obtain ⟨⟨ls2, r2⟩, h2, he⟩ := Option.map_eq_some_iff.1 h
              subst he
              intro l hl
              rcases List.mem_append.1 hl with hl | hl
              · rcases List.mem_append.1 hl with hl | hl
                · exact hmk l hl
                · exact ihL N _ _ _ _ _ _ _ (by omega) hn' h1 l hl
              · exact ihI (N + 1) _ _ _ _ _ _ _ _ _ (by omega) hn h2 l hl
            · cases h
          · split at h
            · rename_i ls h1
              obtain ⟨⟨ls2, r2⟩, h2, he⟩ := Option.map_eq_some_iff.1 h
              subst he
              intro l hl
              rcases List.mem_append.1 hl with hl | hl
              · rcases List.mem_append.1 hl with hl | hl
                · exact hmk l hl
                · exact ihO N _ _ _ _ _ (by omega) hn' h1 l hl
              · exact ihI (N + 1) _ _ _ _ _ _ _ _ _ (by omega) hn h2 l hl
            · cases h

/-- The leaves of the elaborator for leaves of the surface semantics of no
bit-field are of no bit-field. -/
theorem Leaves.noBits {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env} {lv0 : Expr}
    {K : Nat} {s s' : Elab.St} {ls : List Leaf} {sls : List LLeaf} (h : Leaves dm σ ctx env K lv0 s ls sls s')
    (hnb : ∀ sl ∈ sls, sl.bf = none) : ∀ l ∈ ls, l.bits = none := by
  induction h with
  | nil => simp
  | pick _ _ _ _ e5 _ _ ih =>
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact e5
    · exact ih (fun sl h => hnb sl (List.mem_cons_of_mem _ h)) l hl
  | leaf _ _ _ _ _ _ _ e7 _ _ _ _ _ _ _ _ ih =>
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact e7.trans (hnb _ (List.mem_cons_self ..))
    · exact ih (fun sl h => hnb sl (List.mem_cons_of_mem _ h)) l hl
  | chr _ _ _ _ _ _ e7 _ _ _ _ _ ih =>
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact e7
    · exact ih (fun sl h => hnb sl (List.mem_cons_of_mem _ h)) l hl
  | skip _ _ ih => exact ih hnb

end safecc.Front.Sem
