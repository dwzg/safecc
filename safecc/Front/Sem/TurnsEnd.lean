-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Turns
import safecc.Front.Sem.ElabLStmt

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp

variable {dm : DataModel}

/-- How a loop ends after its last turn, in the memory `m`: its controlling expression compares equal to 0 (§6.8.5p4), or its body ends by
a `break` (§6.8.6.3p2). -/
def TurnsEnd (dm : DataModel) (σ : PEnv) (c : Option Ast.Expr) (b : Ast.Stmt) (m m' : Mem) : Prop :=
  condv (pcval dm σ) m c = .ok (0, m') ∨
    ∃ x m1, condv (pcval dm σ) m c = .ok (x, m1) ∧ x ≠ 0 ∧ LRun dm σ m1 b none (.ok .brk m')

theorem LRun.ofNormal {σ : PEnv} {m m' : Mem} {s : Ast.Stmt} (h : LExec dm σ m s none (.ok .normal m')) :
    LRun dm σ m s none (.ok .normal m') := .run h (.pass fun _ _ e => by cases e)

theorem Turns.toWhile {σ : PEnv} {c : Ast.Expr} {b : Ast.Stmt} {n : Nat} {m m1 m' : Mem}
    (h : Turns dm σ (some c) none b n m m1) (he : TurnsEnd dm σ (some c) b m1 m') :
    LExec dm σ m (.while c b) none (.ok .normal m') := by
  generalize hc : some c = oc at h he
  generalize hs : (none : Option Ast.Expr) = st at h
  induction h with
  | zero =>
    cases hc
    rcases he with he | ⟨x, m2, h1, h2, h3⟩
    · exact .whileF he
    · exact .whileBrk h1 h2 h3
  | next h1 h2 h3 h4 h5 _ ih =>
    subst hc hs
    cases h5
    exact .whileNext h1 h2 h3 h4 (ih he)

theorem Turns.toFor {σ : PEnv} {c st : Option Ast.Expr} {b : Ast.Stmt} {n : Nat} {m m1 m' : Mem}
    (h : Turns dm σ c st b n m m1) (he : TurnsEnd dm σ c b m1 m') :
    LExec dm σ m (.for none c st b) none (.ok .normal m') := by
  induction h with
  | zero =>
    rcases he with he | ⟨x, m2, h1, h2, h3⟩
    · exact .forF he
    · exact .forBrk h1 h2 h3
  | next h1 h2 h3 h4 h5 _ ih => exact .forNext h1 h2 h3 h4 h5 (ih he)

/-- A result of a loop, from its beginning: if it ends normally, it is after some turns (`TurnsEnd`); and a `goto` out of it has its label outside. -/
def LoopRes (dm : DataModel) (σ : PEnv) (c st : Option Ast.Expr) (b : Ast.Stmt) (m : Mem) (r : LRes) : Prop :=
  (∀ m', r = .ok .normal m' → ∃ n m1, Turns dm σ c st b n m m1 ∧ TurnsEnd dm σ c b m1 m') ∧
    ∀ l m', r = .jump (.goto l) m' → ∀ ec, hasL dm ec (.named l) b = false

theorem LoopRes.err {σ : PEnv} {c st : Option Ast.Expr} {b : Ast.Stmt} {m : Mem} {x : Err} : LoopRes dm σ c st b m (lofErr x) :=
  ⟨fun _ e => (by cases x <;> cases e), fun _ _ e => (by cases x <;> cases e)⟩

theorem LoopRes.body {σ : PEnv} {c st : Option Ast.Expr} {b : Ast.Stmt} {m m1 : Mem} {r : LRes} (h : LRun dm σ m1 b none r)
    (hf : r.failed = true) : LoopRes dm σ c st b m r :=
  ⟨fun _ e => (by subst e; cases hf), h.esc⟩

theorem LoopRes.done {σ : PEnv} {c st : Option Ast.Expr} {b : Ast.Stmt} {m m' : Mem} (h : TurnsEnd dm σ c b m m') :
    LoopRes dm σ c st b m (.ok .normal m') :=
  ⟨fun _ e => (by cases e; exact ⟨0, m, .zero, h⟩), fun _ _ e => (by cases e)⟩

theorem LoopRes.next {σ : PEnv} {c st : Option Ast.Expr} {b : Ast.Stmt} {m m1 m2 m3 : Mem} {x : Int} {o : Out} {r : LRes}
    (h1 : condv (pcval dm σ) m c = .ok (x, m1)) (h2 : x ≠ 0) (h3 : LRun dm σ m1 b none (.ok o m2)) (h4 : o ≠ .brk)
    (h5 : stepv (peff dm σ) m2 st = .ok m3) (h : LoopRes dm σ c st b m3 r) : LoopRes dm σ c st b m r :=
  ⟨fun m' e => (by
    obtain ⟨n, m4, ht, he⟩ := h.1 m' e
    exact ⟨n + 1, m4, .next h1 h2 h3 h4 h5 ht, he⟩), h.2⟩

theorem while_turns {σ : PEnv} {c : Ast.Expr} {b : Ast.Stmt} : ∀ {m s t r}, LExec dm σ m s t r → s = .while c b → t = none →
    LoopRes dm σ (some c) none b m r
  | _, _, _, _, .whileF h, rfl, rfl => .done (.inl h)
  | _, _, _, _, .whileErr _, rfl, rfl => .err
  | _, _, _, _, .whileBrk h1 h2 h3, rfl, rfl => .done (.inr ⟨_, _, h1, h2, h3⟩)
  | _, _, _, _, .whileBodyErr _ _ h hf, rfl, rfl => .body h hf
  | _, _, _, _, .whileNext h1 h2 h3 h4 h5, rfl, rfl => .next h1 h2 h3 h4 rfl (while_turns h5 rfl rfl)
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

theorem for_turns {σ : PEnv} {c st : Option Ast.Expr} {b : Ast.Stmt} : ∀ {m s t r}, LExec dm σ m s t r → s = .for none c st b →
    t = none → LoopRes dm σ c st b m r
  | _, _, _, _, .forF h, rfl, rfl => .done (.inl h)
  | _, _, _, _, .forCondErr _, rfl, rfl => .err
  | _, _, _, _, .forBrk h1 h2 h3, rfl, rfl => .done (.inr ⟨_, _, h1, h2, h3⟩)
  | _, _, _, _, .forBodyErr _ _ h hf, rfl, rfl => .body h hf
  | _, _, _, _, .forStepErr _ _ _ _ _, rfl, rfl => .err
  | _, _, _, _, .forNext h1 h2 h3 h4 h5 h6, rfl, rfl => .next h1 h2 h3 h4 h5 (for_turns h6 rfl rfl)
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

/-- How the loop of a `do` statement ends after its last turn, from where its controlling expression is evaluated, in the memory `m`: that compares
equal to 0 (§6.8.5p4), or the body ends by a `break` (§6.8.6.3p2). -/
def DoEnd (dm : DataModel) (σ : PEnv) (c : Ast.Expr) (b : Ast.Stmt) (m m' : Mem) : Prop :=
  pcval dm (tagsS dm σ b) m c = .ok (0, m') ∨
    ∃ x m1, pcval dm (tagsS dm σ b) m c = .ok (x, m1) ∧ x ≠ 0 ∧ LRun dm σ m1 b none (.ok .brk m')

/-- How a `do` statement ends normally: its first execution of the body ends by a `break`, or it completes otherwise, and turns follow. -/
def DoDone (dm : DataModel) (σ : PEnv) (c : Ast.Expr) (b : Ast.Stmt) (m m' : Mem) : Prop :=
  LRun dm σ m b none (.ok .brk m') ∨
    ∃ o m0 n m1, LRun dm σ m b none (.ok o m0) ∧ o ≠ .brk ∧ DoTurns dm σ c b n m0 m1 ∧ DoEnd dm σ c b m1 m'

theorem DoTurns.toDo {σ : PEnv} {c : Ast.Expr} {b : Ast.Stmt} {n : Nat} {m0 m1 m' : Mem} (h : DoTurns dm σ c b n m0 m1)
    (he : DoEnd dm σ c b m1 m') : ∀ {m : Mem} {o : Out}, LRun dm σ m b none (.ok o m0) → o ≠ .brk →
      LExec dm σ m (.doWhile b c) none (.ok .normal m') := by
  induction h with
  | zero =>
    intro m o hb ho
    rcases he with he | ⟨x, m2, h1, h2, h3⟩
    · exact .doF hb ho he
    · exact .doNext hb ho h1 h2 (.doBrk h3)
  | next h1 h2 h3 h4 _ ih => exact fun hb ho => .doNext hb ho h1 h2 (ih he h3 h4)

theorem do_turns {σ : PEnv} {c : Ast.Expr} {b : Ast.Stmt} : ∀ {m s t r}, LExec dm σ m s t r → s = .doWhile b c → t = none →
    (∀ m', r = .ok .normal m' → DoDone dm σ c b m m') ∧ ∀ l m', r = .jump (.goto l) m' → ∀ ec, hasL dm ec (.named l) b = false
  | _, _, _, _, .doBrk h, rfl, rfl => ⟨fun _ e => (by cases e; exact .inl h), fun _ _ e => (by cases e)⟩
  | _, _, _, _, .doBodyErr h hf, rfl, rfl => ⟨fun _ e => (by subst e; cases hf), h.esc⟩
  | _, _, _, _, .doF h1 h2 h3, rfl, rfl =>
    ⟨fun _ e => (by cases e; exact .inr ⟨_, _, 0, _, h1, h2, .zero, .inl h3⟩), fun _ _ e => (by cases e)⟩
  | _, _, _, _, .doCondErr (x := x) _ _ _, rfl, rfl => ⟨fun _ e => (by cases x <;> cases e), fun _ _ e => (by cases x <;> cases e)⟩
  | _, _, _, _, .doNext h1 h2 h3 h4 h5, rfl, rfl =>
    ⟨fun m' e => (by
      rcases (do_turns h5 rfl rfl).1 m' e with h | ⟨o, m0, n, m1, h6, h7, h8, h9⟩
      · exact .inr ⟨_, _, 0, _, h1, h2, .zero, .inr ⟨_, _, h3, h4, h⟩⟩
      · exact .inr ⟨_, _, n + 1, m1, h1, h2, .next h3 h4 h6 h7 h8, h9⟩), (do_turns h5 rfl rfl).2⟩
  | _, _, _, _, .null, h1, h2
  | _, _, _, _, .expr _, h1, h2
  | _, _, _, _, .exprErr _, h1, h2
  | _, _, _, _, .ifThenT _ _ _, h1, h2
  | _, _, _, _, .ifThenF _, h1, h2
  | _, _, _, _, .ifThenErr _, h1, h2
  | _, _, _, _, .ifElseT _ _ _, h1, h2
  | _, _, _, _, .ifElseF _ _, h1, h2
  | _, _, _, _, .ifElseErr _, h1, h2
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
  | _, _, _, _, .forLNext _ _ _ _, h1, h2
  | _, _, _, _, .whileF _, h1, h2
  | _, _, _, _, .whileErr _, h1, h2
  | _, _, _, _, .whileBrk _ _ _, h1, h2
  | _, _, _, _, .whileBodyErr _ _ _ _, h1, h2
  | _, _, _, _, .whileNext _ _ _ _ _, h1, h2 => by first | (cases h1 <;> done) | cases h2

/-- The turns of a loop agree with its execution (`LRun`), for `while`: the loop ends normally with the memory `m'` exactly if, after some number of
turns, its controlling expression compares equal to 0, or its body ends by a `break`, with the memory `m'` (§6.8.5p4, §6.8.6.3p2). -/
theorem while_iff {σ : PEnv} {c : Ast.Expr} {b : Ast.Stmt} {m m' : Mem} :
    LRun dm σ m (.while c b) none (.ok .normal m') ↔
      ∃ n m1, Turns dm σ (some c) none b n m m1 ∧ TurnsEnd dm σ (some c) b m1 m' := by
  refine ⟨fun h => ?_, fun ⟨n, m1, h, he⟩ => .ofNormal (h.toWhile he)⟩
  cases h with
  | run h0 hc =>
    have hr := while_turns h0 rfl rfl
    cases hc with
    | pass _ => exact hr.1 _ rfl
    | again hl _ => have := hr.2 _ _ rfl σ; simp only [hasL] at hl; rw [hl] at this; cases this

/-- `while_iff` for a `for` statement without a first clause (§6.8.5.3). -/
theorem for_iff {σ : PEnv} {c st : Option Ast.Expr} {b : Ast.Stmt} {m m' : Mem} :
    LRun dm σ m (.for none c st b) none (.ok .normal m') ↔
      ∃ n m1, Turns dm σ c st b n m m1 ∧ TurnsEnd dm σ c b m1 m' := by
  refine ⟨fun h => ?_, fun ⟨n, m1, h, he⟩ => .ofNormal (h.toFor he)⟩
  cases h with
  | run h0 hc =>
    have hr := for_turns h0 rfl rfl
    cases hc with
    | pass _ => exact hr.1 _ rfl
    | again hl _ => have := hr.2 _ _ rfl σ; simp only [hasL] at hl; rw [hl] at this; cases this

/-- `while_iff` for a `do` statement (§6.8.5.2), whose body is executed once before its first turn. -/
theorem do_iff {σ : PEnv} {c : Ast.Expr} {b : Ast.Stmt} {m m' : Mem} :
    LRun dm σ m (.doWhile b c) none (.ok .normal m') ↔ DoDone dm σ c b m m' := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases h with
    | run h0 hc =>
      have hr := do_turns h0 rfl rfl
      cases hc with
      | pass _ => exact hr.1 _ rfl
      | again hl _ => have := hr.2 _ _ rfl σ; simp only [hasL] at hl; rw [hl] at this; cases this
  · rcases h with h | ⟨o, m0, n, m1, h1, h2, h3, h4⟩
    · exact .ofNormal (.doBrk h)
    · exact .ofNormal (h3.toDo h4 h1 h2)

end safecc.Front.Sem
