-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.MachineLoop
import safecc.Front.Fp.Map

/-!
# The turns of a loop when the floating types are replaced

`coreAt` says that every evaluation that gives a result gives the same with the floating types of the program replaced; so does
every number of turns of a loop.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Interp safecc.C.Machine safecc.Front.Elab.Fp

variable {ld : Bool} {ctx : Ctx Stmt}

theorem goes_core (C : CoreOk ld ctx) {env : Env} {c : Option Expr} (hc : ∀ e, c = some e → exprOk ld e = true) {m m1 : Mem}
    (h : Goes ctx env c m m1) : Goes (coreCtx ctx) env (c.map (mapExpr coreTy id)) m m1 := by
  cases c with
  | none => exact h
  | some e =>
    obtain ⟨f, v, m0, h1, h2⟩ := h
    exact ⟨f, v, m0, (coreAt C f).rv env e (hc e rfl) _ _ h1, h2⟩

theorem steps_core (C : CoreOk ld ctx) {env : Env} {c : Option Expr} (hc : ∀ e, c = some e → exprOk ld e = true) {m m1 : Mem}
    (h : Steps ctx env c m m1) : Steps (coreCtx ctx) env (c.map (mapExpr coreTy id)) m m1 := by
  cases c with
  | none => exact h
  | some e =>
    obtain ⟨f, v, h1⟩ := h
    exact ⟨f, v, (coreAt C f).rv env e (hc e rfl) _ _ h1⟩

theorem turns_core (C : CoreOk ld ctx) {env : Env} {c st : Option Expr} {b : Stmt} (hc : ∀ e, c = some e → exprOk ld e = true)
    (hs : ∀ e, st = some e → exprOk ld e = true) (hb : stmtOk ld b = true) {n : Nat} {m m' : Mem} (h : Turns ctx env c st b n m m') :
    Turns (coreCtx ctx) env (c.map (mapExpr coreTy id)) (st.map (mapExpr coreTy id)) (mapStmt coreTy id b) n m m' := by
  induction h with
  | zero => exact .zero
  | next h1 h2 h3 h4 _ ih =>
    exact .next (goes_core C hc h1) ((coreAt C _).exec env b none hb _ _ h2) h3 (steps_core C hs h4) ih

/-- A statement comes to the same turns of its loop with the types replaced. -/
theorem loopAt_core (C : CoreOk ld ctx) {env : Env} {s : Stmt} {m m' : Mem} {n : Nat} (h : LoopAt ctx env s m n m') :
    stmtOk ld s = true → LoopAt (coreCtx ctx) env (mapStmt coreTy id s) m n m' := by
  induction h with
  | @«while» env c b m n m' h =>
    intro hs
    simp only [stmtOk, Bool.and_eq_true] at hs
    exact .while (turns_core C (fun e he => by cases he; exact hs.1) (fun e he => by cases he) hs.2 h)
  | @«for» env c st b m n m' h =>
    intro hs
    simp only [stmtOk, Bool.and_eq_true] at hs
    exact .for (turns_core C (fun e he => by subst he; exact hs.1.1) (fun e he => by subst he; exact hs.1.2) hs.2 h)
  | left _ ih =>
    intro hs
    simp only [stmtOk, Bool.and_eq_true] at hs
    exact .left (ih hs.1)
  | right h _ ih =>
    intro hs
    simp only [stmtOk, Bool.and_eq_true] at hs
    exact .right ((coreAt C _).exec _ _ none hs.1 _ _ h) (ih hs.2)
  | block h _ ih =>
    intro hs
    simp only [stmtOk, Bool.and_eq_true] at hs
    exact .block (Le.act (allocObjects_core C _ _ hs.1) _ _ h) (ih hs.2)
  | doWhile h ho ht =>
    intro hs
    simp only [stmtOk, Bool.and_eq_true] at hs
    exact .doWhile ((coreAt C _).exec _ _ none hs.2 _ _ h) ho
      (turns_core C (fun e he => by cases he; exact hs.1) (fun e he => by cases he) hs.2 ht)
  | @ite env c s1 s2 t m m1 n m' h _ ih =>
    intro hs
    simp only [stmtOk, Bool.and_eq_true] at hs
    obtain ⟨f, v, m0, h1, h2⟩ := h
    refine .ite (t := t) ⟨f, v, m0, (coreAt C f).rv env c hs.1.1 _ _ h1, h2⟩ ?_
    cases t
    · exact ih hs.2
    · exact ih hs.1.2
  | labeled _ ih =>
    intro hs
    simp only [stmtOk] at hs
    exact .labeled (ih hs)
  | call h1 h2 h3 _ ih =>
    intro hs
    simp only [stmtOk, exprOk, Bool.and_eq_true] at hs
    obtain ⟨h4, h5⟩ := enter_core C h3
    exact .call ((coreAt C _).rv _ _ hs.1 _ _ h1) ((coreAt C _).args _ _ hs.2 _ _ h2) h4 (ih h5)

/-- `main` comes to the same turns of its loop with the types replaced. -/
theorem loopCall_core (C : CoreOk ld ctx) {p : Pointer} {m m' : Mem} {n : Nat} (h : LoopCall ctx p m n m') :
    LoopCall (coreCtx ctx) p m n m' := by
  obtain ⟨fd, env, ids, m1, h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := enter_core C h1
  exact ⟨coreFun fd, env, ids, m1, h3, loopAt_core C h2 h4⟩

end safecc.Front.Fp
