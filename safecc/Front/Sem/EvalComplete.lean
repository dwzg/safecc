-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Eval

/-!
# The evaluator finds every execution of a statement

The converse of `evalR_sound`: where the semantics has an execution of a
statement that ends with `r` (`LRun`, §6.8), the evaluator gives `r`, with
enough fuel (`evalR_complete`). The evaluator is a function, so the
semantics of statements is deterministic (`LRun.det`): no two of its rules
say different things, for any meaning of the calls in the statement. This is
about failures too: where the evaluator finds an undefined behaviour, no
execution of the semantics completes.
-/

namespace safecc.Front.Sem

open safecc.C

variable {dm : DataModel}

/-- With enough fuel, `f` gives `r`. -/
def Evt (f : Nat → Except Halt LRes) (r : LRes) : Prop := ∃ N, ∀ n, N ≤ n → f n = .ok r

theorem Evt.zero {f : Nat → Except Halt LRes} {r : LRes} (h : ∀ k, f (k + 1) = .ok r) : Evt f r :=
  ⟨1, fun n hn => by obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; exact h k⟩

theorem Evt.one {f g : Nat → Except Halt LRes} {r r1 : LRes} (h1 : Evt g r1)
    (h : ∀ k, g k = .ok r1 → f (k + 1) = .ok r) : Evt f r := by
  obtain ⟨N, h1⟩ := h1
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact h k (h1 k (by omega))

theorem Evt.two {f g g' : Nat → Except Halt LRes} {r r1 r2 : LRes} (h1 : Evt g r1) (h2 : Evt g' r2)
    (h : ∀ k, g k = .ok r1 → g' k = .ok r2 → f (k + 1) = .ok r) : Evt f r := by
  obtain ⟨N, h1⟩ := h1
  obtain ⟨M, h2⟩ := h2
  refine ⟨max N M + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact h k (h1 k (by omega)) (h2 k (by omega))

/-- What the evaluator does after an execution of `st` that ends with `r0`
(`LCatch`). -/
def catchR (dm : DataModel) (σ : PEnv) (st : Ast.Stmt) (r0 : LRes) (n : Nat) : Except Halt LRes :=
  match r0 with
  | .jump (.goto l) m => if hasL dm σ (.named l) st then evalR dm n σ m st (some (.named l)) else .ok r0
  | r => .ok r

/-- `catchR` for block items (`LCatchI`). -/
def catchI (dm : DataModel) (σ : PEnv) (ps : List Pointer) (items : List Ast.BlockItem) (r0 : LRes)
    (n : Nat) : Except Halt LRes :=
  match r0 with
  | .jump (.goto l) m =>
    if hasLI dm σ (.named l) items then evalIR dm n σ ps m items (some (.named l)) else .ok r0
  | r => .ok r

/-- A definition of a structure or union type declares no object that
`ldecl` reads. -/
theorem ldecl_su (sz : Ast.Expr → Option Int) (st : String → Option (CompositeKind × String))
    (td : String → Option (CType × Qual)) (u : Bool) (o : Option String) (ms : List Ast.StructDecl)
    (ds : List Ast.InitDeclarator) : ldecl sz st td (.decl [.su u o ms] ds) = none := by
  rcases h : ldecl sz st td (.decl [.su u o ms] ds) with _ | r
  · rfl
  · obtain ⟨ps, tc, hb⟩ := ldecl_lbaseP h
    simp [lbaseP, lbase, primSpecs, suSpecs, tdSpecs, enumSpecs] at hb

mutual
/-- Every execution by the rules of `LExec` is found, with enough fuel: one
rule applies, and the evaluator takes it. -/
theorem completeX : ∀ {σ : PEnv} {m : Mem} {s : Ast.Stmt} {t : Option Tgt} {r : LRes}, LExec dm σ m s t r →
    Evt (fun n => evalX dm n σ m s t) r
  | _, _, _, _, _, .null => .zero fun k => by simp [evalX]
  | _, _, _, _, _, .expr h0 => .zero fun k => by simp [evalX, h0]
  | _, _, _, _, _, .exprErr h0 => .zero fun k => by simp [evalX, h0]
  | _, _, _, _, _, .ifThenT h0 h1 h2 => .one (completeR h2) fun k e1 => by simp [evalX, h0, h1, e1]
  | _, _, _, _, _, .ifThenF h0 => .zero fun k => by simp [evalX, h0]
  | _, _, _, _, _, .ifThenErr h0 => .zero fun k => by simp [evalX, h0]
  | _, _, _, _, _, .ifElseT h0 h1 h2 => .one (completeR h2) fun k e1 => by simp [evalX, h0, h1, e1]
  | _, _, _, _, _, .ifElseF h0 h1 => .one (completeR h1) fun k e1 => by simp [evalX, h0, e1]
  | _, _, _, _, _, .ifElseErr h0 => .zero fun k => by simp [evalX, h0]
  | _, _, _, _, _, .whileF h0 => .zero fun k => by simp [evalX, h0]
  | _, _, _, _, _, .whileErr h0 => .zero fun k => by simp [evalX, h0]
  | _, _, _, _, _, .whileBrk h0 h1 h2 => .one (completeR h2) fun k e1 => by simp [evalX, h0, h1, e1]
  | _, _, _, _, r, .whileBodyErr h0 h1 h2 h3 =>
    .one (completeR h2) fun k e1 => by
      cases r <;> simp_all [evalX, LRes.failed]
  | _, _, _, _, _, .whileNext h0 h1 h2 h3 h4 => .two (completeR h2) (completeX h4) fun k e1 e2 => by simp [evalX, h0, h1, e1, e2]
  | _, _, _, _, _, .doBrk h0 => .one (completeR h0) fun k e1 => by simp [evalX, e1]
  | _, _, _, _, r, .doBodyErr h0 h1 =>
    .one (completeR h0) fun k e1 => by
      cases r <;> simp_all [evalX, LRes.failed]
  | _, _, _, _, _, .doF h0 h1 h2 => .one (completeR h0) fun k e1 => by simp [evalX, h2, e1]
  | _, _, _, _, _, .doCondErr h0 h1 h2 => .one (completeR h0) fun k e1 => by simp [evalX, h2, e1]
  | _, _, _, _, _, .doNext h0 h1 h2 h3 h4 => .two (completeR h0) (completeX h4) fun k e1 e2 => by simp [evalX, h2, h3, e1, e2]
  | _, _, _, _, _, .forInit h0 h1 => .one (completeX h1) fun k e1 => by simp [evalX, h0, e1]
  | _, _, _, _, _, .forInitErr h0 => .zero fun k => by simp [evalX, h0]
  | _, _, _, _, _, .forF h0 => .zero fun k => by simp [evalX, h0]
  | _, _, _, _, _, .forCondErr h0 => .zero fun k => by simp [evalX, h0]
  | _, _, _, _, _, .forBrk h0 h1 h2 => .one (completeR h2) fun k e1 => by simp [evalX, h0, h1, e1]
  | _, _, _, _, r, .forBodyErr h0 h1 h2 h3 =>
    .one (completeR h2) fun k e1 => by
      cases r <;> simp_all [evalX, LRes.failed]
  | _, _, _, _, _, .forStepErr h0 h1 h2 h3 h4 => .one (completeR h2) fun k e1 => by simp [evalX, h0, h1, h4, e1]
  | _, _, _, _, _, .forNext h0 h1 h2 h3 h4 h5 => .two (completeR h2) (completeX h5) fun k e1 e2 => by simp [evalX, h0, h1, h4, e1, e2]
  | _, _, _, _, _, .brk => .zero fun k => by simp [evalX]
  | _, _, _, _, _, .cont => .zero fun k => by simp [evalX]
  | _, _, _, _, _, .goto => .zero fun k => by simp [evalX]
  | _, _, _, _, _, .ret => .zero fun k => by simp [evalX]
  | _, _, _, _, _, .retv h0 => .zero fun k => by simp [evalX, h0]
  | _, _, _, _, _, .retvErr h0 => .zero fun k => by simp [evalX, h0]
  | _, _, _, _, _, .block h0 h1 => .one (completeIR h1) fun k e1 => by simp [evalX, h0, e1]
  | _, _, _, _, _, .blockOom h0 => .zero fun k => by simp [evalX, h0]
  | _, _, _, _, _, .forDecl h0 => .one (completeX h0) fun k e1 => by simp [evalX, e1]
  | _, _, _, _, _, .labeled h0 => .one (completeR h0) fun k e1 => by simp [evalX, e1]
  | _, _, _, _, _, .case h0 => .one (completeR h0) fun k e1 => by simp [evalX, e1]
  | _, _, _, _, _, .default h0 => .one (completeR h0) fun k e1 => by simp [evalX, e1]
  | _, _, _, _, _, .switchErr h0 => .zero fun k => by simp [evalX, h0]
  | _, _, _, _, _, .switchNone h0 h1 h2 h3 => .zero fun k => by simp [evalX, h0, h1, h2, h3]
  | _, _, _, _, _, .switchCase h0 h1 h2 h3 => .one (completeR h3) fun k e1 => by simp [evalX, h0, h1, h2, e1]
  | _, _, _, _, _, .switchDflt h0 h1 h2 h3 h4 => .one (completeR h4) fun k e1 => by simp [evalX, h0, h1, h2, h3, e1]
  | _, _, _, _, _, .labeledHit h0 => .one (completeR h0) fun k e1 => by simp [evalX, e1]
  | _, _, _, _, _, .labeledL h0 h1 => .one (completeR h1) fun k e1 => by simp [evalX, h0, e1]
  | _, _, _, _, _, .switchL h0 => .one (completeR h0) fun k e1 => by simp [evalX, e1]
  | _, _, _, _, _, .caseHit h0 h1 => .one (completeR h1) fun k e1 => by simp [evalX, h0, e1]
  | _, _, _, _, _, .caseL h0 h1 => .one (completeR h1) fun k e1 => by simp [evalX, h0, e1]
  | _, _, _, _, _, .defaultHit h0 => .one (completeR h0) fun k e1 => by simp [evalX, e1]
  | _, _, _, _, _, .defaultL h0 h1 => .one (completeR h1) fun k e1 => by simp [evalX, h0, e1]
  | _, _, _, _, _, .blockL h0 h1 => .one (completeIR h1) fun k e1 => by simp [evalX, h0, e1]
  | _, _, _, _, _, .ifThenL h0 h1 => .one (completeR h1) fun k e1 => by simp [evalX, h0, e1]
  | _, _, _, _, _, .ifElseL1 h0 h1 => .one (completeR h1) fun k e1 => by simp [evalX, h0, e1]
  | _, _, _, _, _, .ifElseL2 h0 h1 => .one (completeR h1) fun k e1 => by simp [evalX, h0, e1]
  | _, _, _, _, _, .whileLBrk h0 => .one (completeR h0) fun k e1 => by simp [evalX, e1]
  | _, _, _, _, r, .whileLErr h0 h1 =>
    .one (completeR h0) fun k e1 => by
      cases r <;> simp_all [evalX, LRes.failed]
  | _, _, _, _, _, .whileLNext h0 h1 h2 => .two (completeR h0) (completeX h2) fun k e1 e2 => by simp [evalX, e1, e2]
  | _, _, _, _, _, .doLBrk h0 => .one (completeR h0) fun k e1 => by simp [evalX, e1]
  | _, _, _, _, r, .doLErr h0 h1 =>
    .one (completeR h0) fun k e1 => by
      cases r <;> simp_all [evalX, LRes.failed]
  | _, _, _, _, _, .doLF h0 h1 h2 => .one (completeR h0) fun k e1 => by simp [evalX, h2, e1]
  | _, _, _, _, _, .doLCondErr h0 h1 h2 => .one (completeR h0) fun k e1 => by simp [evalX, h2, e1]
  | _, _, _, _, _, .doLNext h0 h1 h2 h3 h4 => .two (completeR h0) (completeX h4) fun k e1 e2 => by simp [evalX, h2, h3, e1, e2]
  | _, _, _, _, _, .forInitL h0 => .one (completeX h0) fun k e1 => by simp [evalX, e1]
  | _, _, _, _, _, .forLBrk h0 => .one (completeR h0) fun k e1 => by simp [evalX, e1]
  | _, _, _, _, r, .forLErr h0 h1 =>
    .one (completeR h0) fun k e1 => by
      cases r <;> simp_all [evalX, LRes.failed]
  | _, _, _, _, _, .forLStepErr h0 h1 h2 => .one (completeR h0) fun k e1 => by simp [evalX, h2, e1]
  | _, _, _, _, _, .forLNext h0 h1 h2 h3 => .two (completeR h0) (completeX h3) fun k e1 e2 => by simp [evalX, h2, e1, e2]

theorem completeR : ∀ {σ : PEnv} {m : Mem} {s : Ast.Stmt} {t : Option Tgt} {r : LRes}, LRun dm σ m s t r →
    Evt (fun n => evalR dm n σ m s t) r
  | _, _, _, _, _, .run h1 h2 =>
    .two (completeX h1) (completeC h2) fun k e1 e2 => by
      simp only [evalR, e1]
      unfold catchR at e2
      split at e2 <;> simp_all

theorem completeC : ∀ {σ : PEnv} {st : Ast.Stmt} {r0 r : LRes}, LCatch dm σ st r0 r → Evt (catchR dm σ st r0) r
  | _, _, _, _, .pass h1 => by
    refine ⟨0, fun n _ => ?_⟩
    unfold catchR
    split
    · simp [h1 _ _ rfl]
    · rfl
  | _, _, _, _, .again h1 h2 => by
    obtain ⟨N, h⟩ := completeR h2
    exact ⟨N, fun n hn => by simp only [catchR, h1, ite_true, h n hn]⟩

theorem completeI : ∀ {σ : PEnv} {ps : List Pointer} {m : Mem} {items : List Ast.BlockItem} {t : Option Tgt}
    {r : LRes}, LItems dm σ ps m items t r → Evt (fun n => evalI dm n σ ps m items t) r
  | _, _, _, _, _, _, .nil => .zero fun k => by simp [evalI]
  | _, _, _, _, _, _, .next h0 h1 => .two (completeR h0) (completeIR h1) fun k e1 e2 => by simp [evalI, e1, e2]
  | _, _, _, _, _, _, .stop h0 h1 => .one (completeR h0) fun k e1 => by simp [evalI, h1, e1]
  | _, _, _, _, _, _, .nextL h0 h1 h2 => .two (completeR h1) (completeIR h2) fun k e1 e2 => by simp [evalI, h0, e1, e2]
  | _, _, _, _, _, _, .stopL h0 h1 h2 => .one (completeR h1) fun k e1 => by simp [evalI, h0, h2, e1]
  | _, _, _, _, _, _, .skipL h0 h1 => .one (completeIR h1) fun k e1 => by simp [evalI, h0, e1]
  | _, _, _, _, _, _, .decl h0 h1 h2 => .one (completeIR h2) fun k e1 => by simp [evalI, h0, h1, e1]
  | _, _, _, _, _, _, .declErr h0 h1 => .zero fun k => by simp [evalI, h0, h1]
  | _, _, _, _, _, _, .declI h0 h1 h2 => .one (completeIR h2) fun k e1 => by simp [evalI, h0, h1, e1]
  | _, _, _, _, _, _, .declIErr h0 h1 => .zero fun k => by simp [evalI, h0, h1]
  | _, _, _, _, _, _, .declL h0 h1 => .one (completeIR h1) fun k e1 => by simp [evalI, h0, e1]
  | _, _, _, _, _, _, .fwd h0 => .one (completeIR h0) fun k e1 => by simp [evalI, ldecl, e1]
  | _, _, _, _, _, _, .tagDef h0 h1 => .one (completeI h1) fun k e1 => by simp [evalI, ldecl_su, h0, e1]
  | _, _, _, _, _, _, .alignD h0 h1 =>
    .one (completeI h1) fun k e1 => by
      have hl := lalignD_ldecl h0
      obtain ⟨h2, h3, h4⟩ := lalignD_others h0
      obtain ⟨specs, ds, _, _, _, _, _, _, _, rfl, hal, -⟩ := lalignD_some h0
      simp only [evalI, hl]
      split
      · rename_i he; cases he; exact absurd hal (by simp [isAl])
      · rename_i he; cases he; exact absurd hal (by simp [isAl])
      · rename_i he; cases he; exact absurd hal (by simp [isAl])
      · rename_i he; cases he
      · simp only [h2, h3, h4, h0, e1]
  | _, _, _, _, _, _, .enumD h0 h1 => .one (completeIR h1) fun k e1 => by simp [evalI, ldecl, h0, e1]
  | _, _, _, _, _, _, .assertD h0 => .one (completeIR h0) fun k e1 => by simp [evalI, ldecl, e1]
  | _, _, _, _, _, _, .tdefD h0 h1 =>
    .one (completeIR h1) fun k e1 => by
      have hl := ldecl_ltdef h0
      obtain ⟨specs, dr, rfl, -⟩ := ltdef_some h0
      simp [evalI, hl, h0, e1]
  | _, _, _, _, _, _, .statD h0 h1 =>
    .one (completeIR h1) fun k e1 => by
      have hl := ldecl_lstatItem h0
      obtain ⟨specs, ds, rfl⟩ := lstatItem_storage h0
      simp [evalI, hl, ltdef, h0, e1]
  | _, _, _, _, _, _, .extD h0 h1 =>
    .one (completeIR h1) fun k e1 => by
      have hl := ldecl_lextItem h0
      obtain ⟨specs, ds, rfl⟩ := lextItem_storage h0
      simp [evalI, hl, ltdef, lstatItem_ext, h0, e1]

theorem completeIR : ∀ {σ : PEnv} {ps : List Pointer} {m : Mem} {items : List Ast.BlockItem} {t : Option Tgt}
    {r : LRes}, LItemsRun dm σ ps m items t r → Evt (fun n => evalIR dm n σ ps m items t) r
  | _, _, _, _, _, _, .run h1 h2 =>
    .two (completeI h1) (completeCI h2) fun k e1 e2 => by
      simp only [evalIR, e1]
      unfold catchI at e2
      split at e2 <;> simp_all

theorem completeCI : ∀ {σ : PEnv} {ps : List Pointer} {items : List Ast.BlockItem} {r0 r : LRes},
    LCatchI dm σ ps items r0 r → Evt (catchI dm σ ps items r0) r
  | _, _, _, _, _, .pass h1 => by
    refine ⟨0, fun n _ => ?_⟩
    unfold catchI
    split
    · simp [h1 _ _ rfl]
    · rfl
  | _, _, _, _, _, .again h1 h2 => by
    obtain ⟨N, h⟩ := completeIR h2
    exact ⟨N, fun n hn => by simp only [catchI, h1, ite_true, h n hn]⟩
end

/-- **The evaluator finds every execution of a statement** (§6.8): where the
semantics has one that ends with `r`, the evaluator gives `r` with enough
fuel, for any meaning of the calls. -/
theorem evalR_complete {σ : PEnv} {m : Mem} {s : Ast.Stmt} {t : Option Tgt} {r : LRes}
    (h : LRun dm σ m s t r) : ∃ N, ∀ n, N ≤ n → evalR dm n σ m s t = .ok r := completeR h

/-- **The semantics of statements is deterministic** (§6.8): for one meaning
of the calls, all executions of a statement from the same memory end in the
same way. So its rules do not contradict each other, and where the evaluator
finds an undefined behaviour, no execution completes. -/
theorem LRun.det {σ : PEnv} {m : Mem} {s : Ast.Stmt} {t : Option Tgt} {r r' : LRes}
    (h : LRun dm σ m s t r) (h' : LRun dm σ m s t r') : r = r' := by
  obtain ⟨N, h⟩ := evalR_complete h
  obtain ⟨M, h'⟩ := evalR_complete h'
  have := (h (max N M) (by omega)).symm.trans (h' (max N M) (by omega))
  exact Except.ok.inj this

end safecc.Front.Sem
