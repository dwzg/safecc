-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.PStmt
import safecc.Front.Sem.ElabPEff
import safecc.Front.Sem.ElabStmt

/-!
# The elaborator on statements over pointers and side effects

The theorem (`elab_pstmt`): for a statement of the fragment of
`safecc.Front.Sem.PStmt`, the core statement the elaborator gives
refines the statement's execution (`Exec` with `peff` and `pcval`).
Every execution that completes, from a memory whose allocations fit in
`ptrdiff_t` (`Small`), normally or by `break` or `continue`, the core
statement gives for some fuel: the same way of completing and the same
memory.

This is the forward half of the statements theorem `elab_stmt`, as the
expressions' theorem `elab_peff` is a refinement for the results the
surface semantics gives: an execution with undefined behaviour, or with
unsequenced accesses (§6.5p2), constrains the implementation in nothing
(§3.4.3), and of an execution that does not end nothing is claimed.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}

/-- The execution of statements of the fragment. -/
abbrev PExec (dm : DataModel) (σ : PEnv) : Mem → Ast.Stmt → SRes → Prop :=
  Exec (peff dm σ) (pcval dm σ)

/-- The execution of block items of the fragment. -/
abbrev PExecItems (dm : DataModel) (σ : PEnv) : Mem → List Ast.BlockItem → SRes → Prop :=
  ExecItems (peff dm σ) (pcval dm σ)

/-- A result whose memory, if it completes, is small. -/
def SmallR (dm : DataModel) (ctx : Ctx Stmt) : SRes → Prop
  | .ok _ m => Small dm ctx m
  | _ => True

/-- The core statement `cs` gives, for some fuel, each result that
completes of `P` from a small memory, and passes no `goto` on. -/
structure AgreeP (dm : DataModel) (ctx : Ctx Stmt) (env : C.Env) (cs : Stmt)
    (P : Mem → SRes → Prop) : Prop where
  fwd : ∀ m r, Small dm ctx m → P m r → r.failed = false →
    SmallR dm ctx r ∧ ∃ f, execStmt ctx env f cs none m = coreOut r
  tame : ∀ f m, Tame (execStmt ctx env f cs none m)

/-- The core controlling expression `oc` and the surface one `c`: with
enough fuel for the run, the core tests as the surface semantics does,
where it gives a value. -/
def CondP (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (oc : Option Expr)
    (c : Option Ast.Expr) : Prop :=
  ∀ m, Small dm ctx m → ∀ x m', condv (pcval dm σ) m c = .ok (x, m') →
    Small dm ctx m' ∧ ∃ N, ∀ f, N ≤ f → ccond ctx env f oc m = .ok (x != 0, m')

/-- The core third clause of a `for` and the surface one, or an
expression evaluated for its side effects. -/
def StepP (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (cs : Option Expr)
    (st : Option Ast.Expr) : Prop :=
  ∀ m, Small dm ctx m → ∀ m', stepv (peff dm σ) m st = .ok m' →
    Small dm ctx m' ∧ ∃ N, ∀ f, N ≤ f → cstep ctx env f cs m = .ok m'

theorem ne_unseq {r : SRes} (h : r.failed = false) : r ≠ .unseq := by
  rintro rfl; cases h

theorem ofErr_failed (x : Err) : (ofErr x).failed = true := by cases x <;> rfl

/-! ## Expressions -/

theorem CondP.none : CondP dm σ ctx env none none :=
  fun m hm x m' h => by
    simp only [condv, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hm, 0, fun _ _ => rfl⟩

theorem StepP.none : StepP dm σ ctx env none none :=
  fun m hm m' h => by
    simp only [stepv, Except.ok.injEq] at h
    subst h
    exact ⟨hm, 0, fun _ _ => rfl⟩

/-- A controlling expression of a floating type (§6.8.4.1p2, §6.8.5p4). -/
theorem condP_flt {ce ce0 : Expr} {k : FloatKind} {c : Ast.Expr} {cl : Cl} (hq : qty dm σ c = some cl)
    (hcl : cl.vt = .float k) (h0 : QR dm ctx env ce0 (.float k) (fun m => qvalN dm σ m c))
    (h : QT dm ctx env ce (qtest dm σ.fst (qty dm σ c) fun m => qvalN dm σ m c)) :
    CondP dm σ ctx env (some ce) (some c) := by
  refine fun m hm x m' hx => ?_
  simp only [condv, pcval] at hx
  obtain ⟨⟨v, m1, fp⟩, hv, hx⟩ := qbind_ok.1 hx
  obtain ⟨b, rfl, -⟩ := (h0 m hm v m1 fp hv).1.flt
  obtain ⟨⟨w, m2⟩, hw, hx⟩ := qbind_ok.1 hx
  cases hx
  obtain ⟨-, hsm, N, hN⟩ := h m hm w m2 fp (by
    simp only [qtest, hq, Option.map_some, hcl]
    exact qbind_ok.2 ⟨_, hv, qbind_ok.2 ⟨_, hw, rfl⟩⟩)
  refine ⟨hsm, N, fun f hf => ?_⟩
  obtain ⟨u, h1, h2⟩ := hN f hf
  simp only [ccond, h1, h2]

theorem condP_some {ce : Expr} {t : CType} {c : Ast.Expr} (ht : isIntPtr t = true) (htf : ∀ k, t ≠ .float k)
    (h : QR dm ctx env ce t (fun m => qval dm σ m c)) :
    CondP dm σ ctx env (some ce) (some c) := by
  refine fun m hm x m' hx => ?_
  simp only [condv, pcval] at hx
  obtain ⟨⟨v, m1, fp⟩, hq, hx⟩ := qbind_ok.1 hx
  obtain ⟨u, hu, hn⟩ := qnum_ok hq
  obtain ⟨hfit, hsm, N, hN⟩ := h m hm u m1 fp hu
  suffices hs : ∀ f, N ≤ f → Small dm ctx m' ∧ ccond ctx env f (some ce) m = .ok (x != 0, m') from
    ⟨(hs N (Nat.le_refl _)).1, N, fun f hf => (hs f hf).2⟩
  intro f hf
  simp only [ccond, hN f hf]
  cases t with
  | int k =>
    obtain ⟨y, rfl, -, -, hnum, -⟩ := hfit.num hn
    simp only [SV.toInt_int, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨hsm, by simp only [Compiler.Kit.truth_num hnum]⟩
  | pointer q t' =>
    obtain rfl := hfit.num_eq (fun k e => by cases e) hn
    cases v with
    | ptr p =>
      simp only at hx
      cases he : m1.ptrEq p .null with
      | error u => simp [he, throw, throwThe, MonadExceptOf.throw] at hx
      | ok b =>
        simp only [he, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        refine ⟨hsm, ?_⟩
        simp only [toVal, SV.toPtr, Interp.truth, liftUB, he, bind, StateT.bind, get, getThe,
          MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind, Except.pure]
        cases b <;> rfl
    | _ => simp [Fits] at hfit
  | float k => exact absurd rfl (htf k)
  | _ => simp [isIntPtr] at ht

/-- Only a call is a call of a function that returns `void`. -/
theorem vcallOk_call {e : Ast.Expr} (h : vcallOk dm σ e = true) :
    ∃ f args, e = .call f args := by
  cases e with
  | call f args => exact ⟨f, args, rfl⟩
  | _ => simp [vcallOk] at h

/-- An expression that `peff` evaluates as `qdisc` says. -/
def QdiscP (dm : DataModel) (σ : PEnv) (e : Ast.Expr) : Prop :=
  ∀ m, peff dm σ m e = (qdisc dm σ m e).map fun p => p.2.1

theorem stepP_some {ce : Expr} {t : CType} {e : Ast.Expr}
    (h : QR dm ctx env ce t (fun m => qval dm σ m e)) (hu : QdiscP dm σ e)
    (hn : ∀ f args, e ≠ .call f args) :
    StepP dm σ ctx env (some ce) (some e) := by
  refine fun m hm m' hx => ?_
  simp only [stepv, hu m, qdisc_qval dm σ hn] at hx
  rcases hq : qval dm σ m e with x | ⟨v, m1, fp⟩ <;> rw [hq] at hx
  · cases hx
  · simp only [Except.map, Except.ok.injEq] at hx
    subst hx
    obtain ⟨-, hsm, N, hN⟩ := h m hm v m1 fp hq
    exact ⟨hsm, N, fun f hf => by simp [cstep, hN f hf, effOf]⟩

/-- What the core gives for an expression evaluated for its side effects: a
value, and the memory. -/
theorem cstep_ok {ce : Expr} {f : Nat} {m m' : Mem} (h : cstep ctx env f (some ce) m = .ok m') :
    ∃ v, evalRv ctx env f ce m = .ok (v, m') := by
  simp only [cstep] at h
  rcases he : evalRv ctx env f ce m with x | ⟨v, m1⟩ <;> rw [he] at h
  · cases h
  · cases h; exact ⟨v, rfl⟩

/-- A cast to `void` (§6.5.4p2, §6.3.2.2p1): the core evaluates the
operand, and the conversion to `void` changes nothing. -/
theorem stepP_void {ce : Expr} {src : CType} {tn : Ast.TypeName} {e : Ast.Expr}
    (h : StepP dm σ ctx env (some ce) (some e)) (hv : voidName tn = true) :
    StepP dm σ ctx env (some (.cast src .void ce)) (some (.cast tn e)) := by
  refine fun m hm m' hx => ?_
  simp only [stepv, peff, hv, ↓reduceIte] at hx
  obtain ⟨hsm, N, hN⟩ := h m hm m' (by simpa only [stepv] using hx)
  refine ⟨hsm, N + 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  obtain ⟨w, h1⟩ := cstep_ok (hN f (by omega))
  simp only [cstep]
  rw [evalRv]
  simp [h1, effOf, bind, StateT.bind, Except.bind, act, castVal, pure, StateT.pure, Except.pure]

/-- `( e )` (§6.5.1p5). -/
theorem stepP_paren {oc : Option Expr} {e : Ast.Expr} (h : StepP dm σ ctx env oc (some e)) :
    StepP dm σ ctx env oc (some (.paren e)) :=
  fun m hm m' hx => h m hm m' (by simpa only [stepv, peff] using hx)

/-- `a , b` with both operands evaluated for their side effects
(§6.5.17p2). -/
theorem stepP_comma {ca cb : Expr} {a b : Ast.Expr} (ha : StepP dm σ ctx env (some ca) (some a))
    (hb : StepP dm σ ctx env (some cb) (some b)) :
    StepP dm σ ctx env (some (.comma ca cb)) (some (.comma a b)) := by
  refine fun m hm m' hx => ?_
  simp only [stepv, peff] at hx
  obtain ⟨m1, h1, h2⟩ := qbind_ok.1 hx
  obtain ⟨hs1, N1, hN1⟩ := ha m hm m1 (by simpa only [stepv] using h1)
  obtain ⟨hs2, N2, hN2⟩ := hb m1 hs1 m' (by simpa only [stepv] using h2)
  refine ⟨hs2, max N1 N2 + 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  obtain ⟨v1, e1⟩ := cstep_ok (hN1 f (by omega))
  obtain ⟨v2, e2⟩ := cstep_ok (hN2 f (by omega))
  simp only [cstep]
  rw [evalRv]
  simp [e1, e2, effOf, bind, StateT.bind, Except.bind]

/-- `c ? a : b` with the second and the third operand evaluated for their
side effects (§6.5.15p4). -/
theorem stepP_cond {cc ca cb : Expr} {c a b : Ast.Expr} (hq : condConv dm σ c a b = false)
    (hc : CondP dm σ ctx env (some cc) (some c)) (ha : StepP dm σ ctx env (some ca) (some a))
    (hb : StepP dm σ ctx env (some cb) (some b)) :
    StepP dm σ ctx env (some (.cond cc ca cb)) (some (.cond c a b)) := by
  refine fun m hm m' hx => ?_
  simp only [stepv, peff, hq, Bool.false_eq_true, ↓reduceIte] at hx
  obtain ⟨⟨x, m1⟩, h1, h2⟩ := qbind_ok.1 hx
  obtain ⟨hs1, N1, hN1⟩ := hc m hm x m1 (by simpa only [condv] using h1)
  -- the operand that is evaluated
  have key : ∃ ce, (∀ f, evalRv ctx env (f + 1) (.cond cc ca cb) m =
        match ccond ctx env f (some cc) m with
        | .ok (b, m1) => evalRv ctx env f (if b then ca else cb) m1
        | .error e => .error e) ∧ ce = (if x != 0 then ca else cb) ∧ Small dm ctx m' ∧
      ∃ N, ∀ f, N ≤ f → cstep ctx env f (some ce) m1 = .ok m' := by
    refine ⟨_, fun f => ?_, rfl, ?_⟩
    · rw [evalRv]
      simp only [ccond, bind, StateT.bind, Except.bind]
      rcases evalRv ctx env f cc m with e | ⟨v, m2⟩
      · rfl
      · simp only [act]
        rcases Interp.truth v m2 with e | ⟨b, m3⟩
        · rfl
        · cases b <;> rfl
    · by_cases h0 : (x != 0) = true
      · simp only [h0, ↓reduceIte] at h2 ⊢
        exact ha m1 hs1 m' (by simpa only [stepv] using h2)
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
        exact hb m1 hs1 m' (by simpa only [stepv] using h2)
  obtain ⟨ce, hev, rfl, hsm, N, hN⟩ := key
  refine ⟨hsm, max N1 N + 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  obtain ⟨v, e1⟩ := cstep_ok (hN f (by omega))
  simp only [cstep, hev, hN1 f (by omega)]
  rw [e1]; rfl

/-! ## Statements -/

theorem agreeP_null : AgreeP dm ctx env .skip (PExec dm σ · (.expr none)) where
  fwd m r hm hr _ := by cases hr; exact ⟨hm, 1, exec_skip 0 m⟩
  tame := tame_skip

theorem agreeP_break : AgreeP dm ctx env .break (PExec dm σ · .break) where
  fwd m r hm hr _ := by cases hr; exact ⟨hm, 1, exec_break 0 m⟩
  tame f m := by
    cases f with
    | zero => exact tame_zero _ _
    | succ g => rw [exec_break]; intro l m' h; cases h

theorem agreeP_continue : AgreeP dm ctx env .continue (PExec dm σ · .continue) where
  fwd m r hm hr _ := by cases hr; exact ⟨hm, 1, exec_continue 0 m⟩
  tame f m := by
    cases f with
    | zero => exact tame_zero _ _
    | succ g => rw [exec_continue]; intro l m' h; cases h

theorem agreeP_expr {ce : Expr} {e : Ast.Expr} (hs : StepP dm σ ctx env (some ce) (some e)) :
    AgreeP dm ctx env (.expr ce) (PExec dm σ · (.expr (some e))) where
  fwd m r hm hr hf := by
    cases hr with
    | expr he =>
      obtain ⟨hsm, N, hN⟩ := hs m hm _ he
      exact ⟨hsm, N + 1, by rw [exec_expr', hN N (Nat.le_refl _)]; rfl⟩
    | exprErr he => rw [ofErr_failed] at hf; cases hf
  tame f m := by
    cases f with
    | zero => exact tame_zero _ _
    | succ g =>
      rw [exec_expr']
      rcases cstep ctx env g (some ce) m with e | m'
      · exact tame_error _
      · intro l m h; cases h

theorem agreeP_ifElse {ce : Expr} {c : Ast.Expr} {ct cf : Stmt} {t e : Ast.Stmt}
    (hc : CondP dm σ ctx env (some ce) (some c))
    (ht : AgreeP dm ctx env ct (PExec dm σ · t)) (he : AgreeP dm ctx env cf (PExec dm σ · e)) :
    AgreeP dm ctx env (.ite ce ct cf) (PExec dm σ · (.ifElse c t e)) where
  fwd m r hm hr hf := by
    cases hr with
    | ifElseT hv hx h =>
      obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
      obtain ⟨hr, g, hg⟩ := ht.fwd _ r hsm h hf
      have hcc := hN (max N g) (Nat.le_max_left _ _)
      refine ⟨hr, max N g + 1, ?_⟩
      rw [exec_ite' _ _ _ _ _ (ht.tame _) (he.tame _), hcc]
      simp only [show (_ != (0 : Int)) = true by simpa using hx, ↓reduceIte]
      exact exec_up hg (ne_unseq hf) (Nat.le_max_right _ _)
    | ifElseF hv h =>
      obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
      obtain ⟨hr, g, hg⟩ := he.fwd _ r hsm h hf
      have hcc := hN (max N g) (Nat.le_max_left _ _)
      refine ⟨hr, max N g + 1, ?_⟩
      rw [exec_ite' _ _ _ _ _ (ht.tame _) (he.tame _), hcc]
      exact exec_up hg (ne_unseq hf) (Nat.le_max_right _ _)
    | ifElseErr hv => rw [ofErr_failed] at hf; cases hf
  tame f m := by
    cases f with
    | zero => exact tame_zero _ _
    | succ g =>
      rw [exec_ite' _ _ _ _ _ (ht.tame _) (he.tame _)]
      rcases ccond ctx env g (some ce) m with x | ⟨b, m1⟩
      · exact tame_error _
      · cases b
        · exact he.tame g m1
        · exact ht.tame g m1

theorem agreeP_ifThen {ce : Expr} {c : Ast.Expr} {ct : Stmt} {t : Ast.Stmt}
    (hc : CondP dm σ ctx env (some ce) (some c))
    (ht : AgreeP dm ctx env ct (PExec dm σ · t)) :
    AgreeP dm ctx env (.ite ce ct .skip) (PExec dm σ · (.ifThen c t)) where
  fwd m r hm hr hf := by
    cases hr with
    | ifThenT hv hx h =>
      obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
      obtain ⟨hr, g, hg⟩ := ht.fwd _ r hsm h hf
      have hcc := hN (max N g) (Nat.le_max_left _ _)
      refine ⟨hr, max N g + 1, ?_⟩
      rw [exec_ite' _ _ _ _ _ (ht.tame _) (tame_skip _), hcc]
      simp only [show (_ != (0 : Int)) = true by simpa using hx, ↓reduceIte]
      exact exec_up hg (ne_unseq hf) (Nat.le_max_right _ _)
    | ifThenF hv =>
      obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
      refine ⟨hsm, N + 1 + 1, ?_⟩
      rw [exec_ite' _ _ _ _ _ (ht.tame _) (tame_skip _),
        hN (N + 1) (by omega)]
      exact exec_skip _ _
    | ifThenErr hv => rw [ofErr_failed] at hf; cases hf
  tame f m := by
    cases f with
    | zero => exact tame_zero _ _
    | succ g =>
      rw [exec_ite' _ _ _ _ _ (ht.tame _) (tame_skip _)]
      rcases ccond ctx env g (some ce) m with x | ⟨b, m1⟩
      · exact tame_error _
      · cases b
        · exact tame_skip g m1
        · exact ht.tame g m1

theorem agreeP_block {cs : Stmt} {items : List Ast.BlockItem}
    (h : AgreeP dm ctx env cs (PExecItems dm σ · items)) :
    AgreeP dm ctx env cs (PExec dm σ · (.compound items)) where
  fwd m r hm hr hf := by cases hr with | block h' => exact h.fwd m r hm h' hf
  tame := h.tame

theorem agreeP_items_nil : AgreeP dm ctx env .skip (PExecItems dm σ · []) where
  fwd m r hm hr _ := by cases hr; exact ⟨hm, 1, exec_skip 0 m⟩
  tame := tame_skip

theorem agreeP_items_one {cs : Stmt} {l : Nat} {st : Ast.Stmt}
    (h : AgreeP dm ctx env cs (PExec dm σ · st)) :
    AgreeP dm ctx env cs (PExecItems dm σ · [.stmt l st]) where
  fwd m r hm hr hf := by
    cases hr with
    | next h1 h2 => cases h2; exact h.fwd m _ hm h1 hf
    | stop h1 _ => exact h.fwd m r hm h1 hf
  tame := h.tame

theorem agreeP_items_cons {cs cr : Stmt} {l : Nat} {st : Ast.Stmt} {rest : List Ast.BlockItem}
    (h1 : AgreeP dm ctx env cs (PExec dm σ · st))
    (h2 : AgreeP dm ctx env cr (PExecItems dm σ · rest)) :
    AgreeP dm ctx env (.seq cs cr) (PExecItems dm σ · (.stmt l st :: rest)) where
  fwd m r hm hr hf := by
    cases hr with
    | next ha hb =>
      obtain ⟨hs1, g1, e1⟩ := h1.fwd m _ hm ha rfl
      obtain ⟨hr, g2, e2⟩ := h2.fwd _ r hs1 hb hf
      refine ⟨hr, max g1 g2 + 1, ?_⟩
      rw [exec_seq _ _ _ _ (h1.tame _ _) (h2.tame _), exec_up e1 (by intro h; cases h)
        (Nat.le_max_left _ _)]
      exact exec_up e2 (ne_unseq hf) (Nat.le_max_right _ _)
    | stop ha hne =>
      obtain ⟨hr, g1, e1⟩ := h1.fwd m _ hm ha hf
      refine ⟨hr, g1 + 1, ?_⟩
      rw [exec_seq _ _ _ _ (h1.tame _ _) (h2.tame _), e1]
      rcases r with ⟨o, m'⟩ | u | _
      · cases o with
        | normal => exact absurd rfl (hne m')
        | _ => rfl
      · rfl
      · cases hf
  tame f m := by
    cases f with
    | zero => exact tame_zero _ _
    | succ g =>
      rw [exec_seq _ _ _ _ (h1.tame _ _) (h2.tame _)]
      have t1 := h1.tame g m
      rcases hx : execStmt ctx env g cs none m with e | ⟨o, m'⟩
      · exact tame_error _
      · rw [hx] at t1
        cases o with
        | normal => exact h2.tame g m'
        | _ => exact t1

/-! ## Loops -/

theorem while_fwdP {ce : Expr} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondP dm σ ctx env (some ce) (some c)) (hb : AgreeP dm ctx env cb (PExec dm σ · b)) :
    ∀ {m st r}, PExec dm σ m st r → st = .while c b → Small dm ctx m → r.failed = false →
      SmallR dm ctx r ∧ ∃ f, execStmt ctx env f (.while ce cb) none m = coreOut r
  | m, _, _, .whileF hv, rfl => fun hm _ => by
    obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
    refine ⟨hsm, N + 1, ?_⟩
    rw [exec_while' _ _ _ _ (hb.tame _) (while_tame hb.tame _), hN N (Nat.le_refl _)]
    rfl
  | m, _, _, .whileErr hv, rfl => fun _ hf => by rw [ofErr_failed] at hf; cases hf
  | m, _, _, .whileBrk (x := x) hv hx hbody, rfl => fun hm _ => by
    obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
    obtain ⟨hr, g, hg⟩ := hb.fwd _ _ hsm hbody rfl
    have hcc := hN (max N g) (Nat.le_max_left _ _)
    refine ⟨hr, max N g + 1, ?_⟩
    rw [exec_while' _ _ _ _ (hb.tame _) (while_tame hb.tame _), hcc]
    simp only [show (x != 0) = true by simpa using hx]
    rw [exec_up hg (by intro h; cases h) (Nat.le_max_right _ _)]
    rfl
  | m, _, r, .whileBodyErr _ _ _ hfl, rfl => fun _ hf => by rw [hfl] at hf; cases hf
  | m, _, r, .whileNext (x := x) (o := o) hv hx hbody ho hrest, rfl => fun hm hf => by
    obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
    obtain ⟨hs2, g, hg⟩ := hb.fwd _ _ hsm hbody rfl
    obtain ⟨hr, w, hw⟩ := while_fwdP hc hb hrest rfl hs2 hf
    have hcc := hN (max N (max g w)) (by omega)
    refine ⟨hr, max N (max g w) + 1, ?_⟩
    rw [exec_while' _ _ _ _ (hb.tame _) (while_tame hb.tame _), hcc]
    simp only [show (x != 0) = true by simpa using hx]
    rw [exec_up hg (by intro h; cases h) (by omega)]
    cases o with
    | normal => exact exec_up hw (ne_unseq hf) (by omega)
    | cont => exact exec_up hw (ne_unseq hf) (by omega)
    | brk => exact absurd rfl ho
  | _, _, _, .null, h | _, _, _, .expr _, h | _, _, _, .exprErr _, h
  | _, _, _, .ifThenT _ _ _, h | _, _, _, .ifThenF _, h | _, _, _, .ifThenErr _, h
  | _, _, _, .ifElseT _ _ _, h | _, _, _, .ifElseF _ _, h | _, _, _, .ifElseErr _, h
  | _, _, _, .doBrk _, h | _, _, _, .doBodyErr _ _, h | _, _, _, .doF _ _ _, h
  | _, _, _, .doCondErr _ _ _, h | _, _, _, .doNext _ _ _ _ _, h | _, _, _, .forInit _ _, h
  | _, _, _, .forInitErr _, h | _, _, _, .forF _, h | _, _, _, .forCondErr _, h
  | _, _, _, .forBrk _ _ _, h | _, _, _, .forBodyErr _ _ _ _, h
  | _, _, _, .forStepErr _ _ _ _ _, h | _, _, _, .forNext _ _ _ _ _ _, h | _, _, _, .brk, h
  | _, _, _, .cont, h | _, _, _, .block _, h => by cases h

theorem agreeP_while {ce : Expr} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondP dm σ ctx env (some ce) (some c)) (hb : AgreeP dm ctx env cb (PExec dm σ · b)) :
    AgreeP dm ctx env (.while ce cb) (PExec dm σ · (.while c b)) :=
  ⟨fun _ _ hm h hf => while_fwdP hc hb h rfl hm hf, while_tame hb.tame⟩

-- Structural recursion over `Exec` with the `for` constructors' indices
-- needs more than the default heartbeats to set up (about twice).
set_option maxHeartbeats 400000 in
theorem for_fwdP {oc cs : Option Expr} {c st : Option Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondP dm σ ctx env oc c) (hs : StepP dm σ ctx env cs st)
    (hb : AgreeP dm ctx env cb (PExec dm σ · b)) :
    ∀ {m s r}, PExec dm σ m s r → s = .for none c st b → Small dm ctx m → r.failed = false →
      SmallR dm ctx r ∧ ∃ f, execStmt ctx env f (.for oc cs cb) none m = coreOut r
  | m, _, _, .forF hv, rfl => fun hm _ => by
    obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
    refine ⟨hsm, N + 1, ?_⟩
    rw [exec_for _ _ _ _ _ (hb.tame _) (for_tame hb.tame _), hN N (Nat.le_refl _)]
    rfl
  | m, _, _, .forCondErr hv, rfl => fun _ hf => by rw [ofErr_failed] at hf; cases hf
  | m, _, _, .forBrk (x := x) hv hx hbody, rfl => fun hm _ => by
    obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
    obtain ⟨hr, g, hg⟩ := hb.fwd _ _ hsm hbody rfl
    have hcc := hN (max N g) (Nat.le_max_left _ _)
    refine ⟨hr, max N g + 1, ?_⟩
    rw [exec_for _ _ _ _ _ (hb.tame _) (for_tame hb.tame _), hcc]
    simp only [show (x != 0) = true by simpa using hx]
    rw [exec_up hg (by intro h; cases h) (Nat.le_max_right _ _)]
    rfl
  | m, _, r, .forBodyErr _ _ _ hfl, rfl => fun _ hf => by rw [hfl] at hf; cases hf
  | m, _, _, .forStepErr _ _ _ _ _, rfl => fun _ hf => by rw [ofErr_failed] at hf; cases hf
  | m, _, r, .forNext (x := x) (o := o) (m' := m') (m'' := m'') hv hx hbody ho hst hrest, rfl =>
    fun hm hf => by
    obtain ⟨hsm, N, hN⟩ := hc m hm _ _ hv
    obtain ⟨hs2, g, hg⟩ := hb.fwd _ _ hsm hbody rfl
    obtain ⟨hs3, S, hS⟩ := hs m' hs2 _ hst
    obtain ⟨hr, w, hw⟩ := for_fwdP hc hs hb hrest rfl hs3 hf
    have hcc := hN (max N (max g (max S w))) (by omega)
    have hm2 := hS (max N (max g (max S w))) (by omega)
    refine ⟨hr, max N (max g (max S w)) + 1, ?_⟩
    rw [exec_for _ _ _ _ _ (hb.tame _) (for_tame hb.tame _), hcc]
    simp only [show (x != 0) = true by simpa using hx]
    rw [exec_up hg (by intro h; cases h) (by omega)]
    cases o with
    | normal | cont =>
      simp only [coreOut, forNext]
      rw [hm2]
      dsimp only
      rw [exec_up hw (ne_unseq hf) (by omega)]
      rfl
    | brk => exact absurd rfl ho
  | _, _, _, .null, h | _, _, _, .expr _, h | _, _, _, .exprErr _, h
  | _, _, _, .ifThenT _ _ _, h | _, _, _, .ifThenF _, h | _, _, _, .ifThenErr _, h
  | _, _, _, .ifElseT _ _ _, h | _, _, _, .ifElseF _ _, h | _, _, _, .ifElseErr _, h
  | _, _, _, .whileF _, h | _, _, _, .whileErr _, h | _, _, _, .whileBrk _ _ _, h
  | _, _, _, .whileBodyErr _ _ _ _, h | _, _, _, .whileNext _ _ _ _ _, h | _, _, _, .doBrk _, h
  | _, _, _, .doBodyErr _ _, h | _, _, _, .doF _ _ _, h | _, _, _, .doCondErr _ _ _, h
  | _, _, _, .doNext _ _ _ _ _, h | _, _, _, .brk, h | _, _, _, .cont, h | _, _, _, .block _, h => by cases h

theorem agreeP_for_loop {oc cs : Option Expr} {c st : Option Ast.Expr} {cb : Stmt}
    {b : Ast.Stmt} (hc : CondP dm σ ctx env oc c) (hs : StepP dm σ ctx env cs st)
    (hb : AgreeP dm ctx env cb (PExec dm σ · b)) :
    AgreeP dm ctx env (.for oc cs cb) (PExec dm σ · (.for none c st b)) :=
  ⟨fun _ _ hm h hf => for_fwdP hc hs hb h rfl hm hf, for_tame hb.tame⟩

/-- A `for` with a first clause: the core gives the clause as an
expression statement before the loop. -/
theorem agreeP_for_init {ie : Expr} {i : Ast.Expr} {cl : Stmt} {c st : Option Ast.Expr}
    {b : Ast.Stmt} (hi : StepP dm σ ctx env (some ie) (some i))
    (hl : AgreeP dm ctx env cl (PExec dm σ · (.for none c st b))) :
    AgreeP dm ctx env (.seq (.expr ie) cl) (PExec dm σ · (.for (some i) c st b)) where
  fwd m r hm hr hf := by
    have ht := (agreeP_expr (dm := dm) (σ := σ) hi).tame
    cases hr with
    | forInit he h =>
      rename_i m1
      obtain ⟨hs1, N, hN⟩ := hi m hm m1 he
      obtain ⟨hr, g, hg⟩ := hl.fwd _ r hs1 h hf
      have e1 : execStmt ctx env (N + 1) (.expr ie) none m = coreOut (.ok .normal m1) := by
        rw [exec_expr', hN N (Nat.le_refl _)]; rfl
      refine ⟨hr, max (N + 1) g + 1, ?_⟩
      rw [exec_seq _ _ _ _ (ht _ _) (hl.tame _),
        exec_up e1 (by intro h; cases h) (Nat.le_max_left _ _)]
      exact exec_up hg (ne_unseq hf) (Nat.le_max_right _ _)
    | forInitErr he => rw [ofErr_failed] at hf; cases hf
  tame f m := by
    cases f with
    | zero => exact tame_zero _ _
    | succ g =>
      have ht := (agreeP_expr (dm := dm) (σ := σ) hi).tame
      rw [exec_seq _ _ _ _ (ht _ _) (hl.tame _)]
      have t1 := ht g m
      rcases hx : execStmt ctx env g (.expr ie) none m with e | ⟨o, m'⟩
      · exact tame_error _
      · rw [hx] at t1
        cases o with
        | normal => exact hl.tame g m'
        | _ => exact t1

theorem do_fwdP {ce : Expr} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondP dm σ ctx env (some ce) (some c)) (hb : AgreeP dm ctx env cb (PExec dm σ · b)) :
    ∀ {m s r}, PExec dm σ m s r → s = .doWhile b c → Small dm ctx m → r.failed = false →
      SmallR dm ctx r ∧ ∃ f, execStmt ctx env f (.doWhile cb ce) none m = coreOut r
  | m, _, _, .doBrk hbody, rfl => fun hm _ => by
    obtain ⟨hr, g, hg⟩ := hb.fwd m _ hm hbody rfl
    refine ⟨hr, g + 1, ?_⟩
    rw [exec_do _ _ _ _ (hb.tame _ _) (do_tame hb.tame _), hg]
    rfl
  | m, _, r, .doBodyErr _ hfl, rfl => fun _ hf => by rw [hfl] at hf; cases hf
  | m, _, _, .doF (o := o) (m' := m') hbody ho hv, rfl => fun hm _ => by
    obtain ⟨hs1, g, hg⟩ := hb.fwd m _ hm hbody rfl
    obtain ⟨hsm, N, hN⟩ := hc m' hs1 _ _ hv
    have hcc := hN (max g N) (Nat.le_max_right _ _)
    refine ⟨hsm, max g N + 1, ?_⟩
    rw [exec_do _ _ _ _ (hb.tame _ _) (do_tame hb.tame _),
      exec_up hg (by intro h; cases h) (Nat.le_max_left _ _)]
    cases o with
    | normal | cont =>
      simp only [coreOut, doNext]
      rw [hcc]
      rfl
    | brk => exact absurd rfl ho
  | m, _, _, .doCondErr _ _ _, rfl => fun _ hf => by rw [ofErr_failed] at hf; cases hf
  | m, _, r, .doNext (o := o) (m' := m') (x := x) hbody ho hv hx hrest, rfl => fun hm hf => by
    obtain ⟨hs1, g, hg⟩ := hb.fwd m _ hm hbody rfl
    obtain ⟨hs2, N, hN⟩ := hc m' hs1 _ _ hv
    obtain ⟨hr, w, hw⟩ := do_fwdP hc hb hrest rfl hs2 hf
    have hcc := hN (max g (max N w)) (by omega)
    refine ⟨hr, max g (max N w) + 1, ?_⟩
    rw [exec_do _ _ _ _ (hb.tame _ _) (do_tame hb.tame _),
      exec_up hg (by intro h; cases h) (by omega)]
    cases o with
    | normal | cont =>
      simp only [coreOut, doNext]
      rw [hcc]
      simp only [show (x != 0) = true by simpa using hx]
      exact exec_up hw (ne_unseq hf) (by omega)
    | brk => exact absurd rfl ho
  | _, _, _, .null, h | _, _, _, .expr _, h | _, _, _, .exprErr _, h
  | _, _, _, .ifThenT _ _ _, h | _, _, _, .ifThenF _, h | _, _, _, .ifThenErr _, h
  | _, _, _, .ifElseT _ _ _, h | _, _, _, .ifElseF _ _, h | _, _, _, .ifElseErr _, h
  | _, _, _, .whileF _, h | _, _, _, .whileErr _, h | _, _, _, .whileBrk _ _ _, h
  | _, _, _, .whileBodyErr _ _ _ _, h | _, _, _, .whileNext _ _ _ _ _, h
  | _, _, _, .forInit _ _, h | _, _, _, .forInitErr _, h | _, _, _, .forF _, h
  | _, _, _, .forCondErr _, h | _, _, _, .forBrk _ _ _, h | _, _, _, .forBodyErr _ _ _ _, h
  | _, _, _, .forStepErr _ _ _ _ _, h | _, _, _, .forNext _ _ _ _ _ _, h | _, _, _, .brk, h
  | _, _, _, .cont, h | _, _, _, .block _, h => by cases h

theorem agreeP_do {ce : Expr} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondP dm σ ctx env (some ce) (some c)) (hb : AgreeP dm ctx env cb (PExec dm σ · b)) :
    AgreeP dm ctx env (.doWhile cb ce) (PExec dm σ · (.doWhile b c)) :=
  ⟨fun _ _ hm h hf => do_fwdP hc hb h rfl hm hf, do_tame hb.tame⟩


/-! ## The elaborator -/

/-- What the elaborator gives for an expression that is compared with 0, as
a controlling expression is (`elabCond`) and the first operand of `?:`. -/
theorem elabTestP_ok (hs : PSane dm) (hc : ctx.dm = dm) {c : Ast.Expr} {w : String} {n : Nat}
    {s s1 s2 s' : Elab.St} {v0 v : EV} {ce : Expr} (ha : PAgrees dm σ s ctx env)
    (hok : pcondOk dm σ c = true) (h1 : elabExpr n c s = .ok (v0, s1)) (h2 : rval v0 s1 = .ok (v, s2))
    (he : (match requireScalar v w s2 with
      | .ok (_, s3) => truth v s3
      | .error e => .error e) = .ok (ce, s')) :
    PKeeps s s' ∧ CondP dm σ ctx env (some ce) (some c) := by
  unfold pcondOk at hok
  rcases hq : qty dm σ c with _ | cl <;> simp only [hq] at hok
  · cases hok
  have hip := hok
  obtain ⟨k, -, -, tv, hr⟩ := QResB.rval hs hc ha hq (elab_peff hs hc c _ ha hq h1) h2
  have hg : s2.guard = false := (ha.keep k).guard
  cases hvt : cl.vt with
  | int ik =>
    rw [hvt] at tv hr
    simp only [requireScalar_int tv, truth_int tv] at he
    cases he
    exact ⟨k, condP_some (by rfl) (by simp) hr⟩
  | pointer q t =>
    rw [hvt] at tv hr
    have hsc : requireScalar v w s2 = .ok ((), s2) := by
      unfold requireScalar; rw [tv]; rfl
    simp only [hsc] at he
    unfold Elab.truth at he
    rw [tv] at he
    simp only [hg, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
      Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure] at he
    cases he
    exact ⟨k, condP_some (by rfl) (by simp) hr⟩
  | float fk =>
    have hw := (qty_wf c hq).vt
    rw [hvt] at tv hr hw
    have hsc : requireScalar v w s2 = .ok ((), s2) := by
      unfold requireScalar; rw [tv]; rfl
    simp only [hsc] at he
    obtain ⟨k2, q2⟩ := truth_ok hs hc ha.fst tv rfl (fun k' h => by cases h; exact hw) hg
      (c := qty dm σ c) (by rw [hq, ← hvt]; rfl) hr he
    exact ⟨k.trans k2, condP_flt hq hvt hr.numF q2⟩
  | _ => rw [hvt] at hip; cases hip

theorem elabCondP_ok (hs : PSane dm) (hc : ctx.dm = dm) {c : Ast.Expr} {w : String}
    {s s' : Elab.St} {ce : Expr} (ha : PAgrees dm σ s ctx env) (hok : pcondOk dm σ c = true)
    (he : elabCond c w s = .ok (ce, s')) :
    PKeeps s s' ∧ CondP dm σ ctx env (some ce) (some c) := by
  unfold elabCond at he
  simp only [bind, StateT.bind, Except.bind] at he
  obtain ⟨⟨v0, s1⟩, h1, he⟩ := bind_ok.1 he
  obtain ⟨⟨v, s2⟩, h2, he⟩ := bind_ok.1 he
  refine elabTestP_ok (w := w) hs hc ha hok h1 h2 ?_
  rcases h3 : requireScalar v w s2 with e | ⟨_, s3⟩ <;> rw [h3] at he
  · cases he
  · exact he

/-- An expression the core evaluates as a void expression as `qdisc`
says, evaluated for its side effects (§6.8.3p2). -/
theorem stepP_qd {ce : Expr} {e : Ast.Expr}
    (h : QD dm ctx env ce (fun m => qdisc dm σ m e)) (hu : QdiscP dm σ e) :
    StepP dm σ ctx env (some ce) (some e) := by
  refine fun m hm m' hx => ?_
  simp only [stepv, hu m] at hx
  rcases hq : qdisc dm σ m e with x | ⟨v, m1, fp⟩ <;> rw [hq] at hx
  · cases hx
  · simp only [Except.map, Except.ok.injEq] at hx
    subst hx
    obtain ⟨hsm, N, hN⟩ := h m hm v m1 fp hq
    refine ⟨hsm, N + 1, fun f hf => ?_⟩
    obtain ⟨x, hx⟩ := hN f (by omega)
    simp [cstep, hx, effOf]

/-- An expression of type `void` has no value of the fragment. -/
theorem voidE_qty : ∀ {e : Ast.Expr}, voidE dm σ e = true → qty dm σ e = none
  | .cast tn e, h => by
    have h : voidName tn = true := h
    unfold voidName at h
    split at h
    · rw [qty_cast]
      have : ltyName σ.stags σ.tds (.mk [.prim "void"] (.mk [] .none)) = none := by
        have : primTy ["void"] = none := by decide
        simp [ltyName, lbaseP, lbase, primSpecs, this]
      simp [castCl, this]
    · cases h
  | .call f args, h => by
    simp only [voidE, vcallOk, vcallB, vret] at h
    rw [qty_callId]
    unfold callCl
    split at h
    · rename_i ps hv
      split at hv
      · rename_i hf; rw [hf]; simp [valTy, scalarTy, compTy]
      · cases hv
      · rename_i hf
        rw [hf]
        split at hv
        · rename_i hq; rw [hq]; simp [valTy, scalarTy, compTy]
        · cases hv
    · cases h
  | .paren e, h => by
    simp only [voidE] at h
    simp only [qty]; exact voidE_qty h
  | .comma a b, h => by
    simp only [voidE] at h
    rw [qty_comma, voidE_qty h]
    split <;> first | rfl | (rename_i h' ; cases h')
  | .cond c a b, h => by
    simp only [voidE, Bool.and_eq_true] at h
    have ha := voidE_qty h.1
    simp only [qty, ha]
    split <;> first | rfl | (rename_i h' _; cases h')
  | .const _, h | .ident _, h | .unary .., h | .index .., h | .binary .., h | .member .., h
  | .assign .., h | .prefix .., h | .postfix .., h | .string _, h | .generic .., h
  | .trailing .., h | .compound .., h | .sizeofE _, h | .sizeofT _, h | .alignofT _, h => by
    simp [voidE] at h

/-- What the elaborator gives for a call evaluated for its side effects
(§6.8.3p2): its value, if any, is discarded (§6.5.2.2p5, §6.9.1p12). -/
theorem elabEffCall (hs : PSane dm) (hc : ctx.dm = dm) {f : Ast.Expr} {args : List Ast.Expr}
    {n : Nat} {s s1 s2 : Elab.St} {v0 v : EV} (ha : PAgrees dm σ s ctx env)
    (hok : discOk dm σ (.call f args) = true)
    (h1 : elabExpr n (.call f args) s = .ok (v0, s1))
    (h2 : rval v0 s1 = .ok (v, s2)) :
    PKeeps s s2 ∧ StepP dm σ ctx env (some v.e) (some (.call f args)) ∧
      (voidE dm σ (.call f args) = true → v.t = .void) := by
  obtain ⟨k, ev, ht⟩ := elab_callT hs hc (fun e n' _ => elab_peff hs hc e n') ha hok h1 h2
  exact ⟨k, stepP_qd ev fun _ => rfl, ht⟩

/-- What the elaborator gives for an expression of the fragment that `peff`
evaluates as `qdisc` says, evaluated for its side effects. -/
theorem elabEffQ (hs : PSane dm) (hc : ctx.dm = dm) {e : Ast.Expr} {n : Nat}
    {s s1 s2 : Elab.St} {v0 v : EV} (ha : PAgrees dm σ s ctx env) (hu : QdiscP dm σ e)
    (hn : ∀ f args, e ≠ .call f args)
    (hok : discOk dm σ e = true) (h1 : elabExpr n e s = .ok (v0, s1))
    (h2 : rval v0 s1 = .ok (v, s2)) :
    PKeeps s s2 ∧ StepP dm σ ctx env (some v.e) (some e) ∧ (voidE dm σ e = true → v.t = .void) := by
  have hok' : (qty dm σ e).isSome = true := by
    rcases Bool.or_eq_true_iff.1 hok with h | h
    · exact (Bool.and_eq_true_iff.1 h).1
    · obtain ⟨f, args, h⟩ := vcallOk_call h
      exact absurd h (hn f args)
  obtain ⟨cl, hq⟩ := Option.isSome_iff_exists.1 hok'
  obtain ⟨k, -, -, -, hr⟩ := QResB.rval hs hc ha hq (elab_peff hs hc e _ ha hq h1) h2
  exact ⟨k, stepP_some hr hu hn, fun h => by rw [voidE_qty h] at hq; cases hq⟩

/-- An expression of the fragment may be evaluated for its side effects. -/
theorem peffOk_disc : ∀ {e : Ast.Expr}, discOk dm σ e = true → peffOk dm σ e = true
  | .cast tn e, h => by
    by_cases hv : voidName tn = true
    · have := voidE_qty (dm := dm) (σ := σ) (e := .cast tn e) hv
      simp [discOk, this, vcallOk] at h
    · simpa only [peffOk, hv, Bool.false_eq_true, ↓reduceIte] using h
  | .paren e, h => by
    simp only [discOk, qty, vcallOk, Bool.or_false] at h
    simp only [peffOk]
    exact peffOk_disc (by simp only [discOk, h, Bool.true_or])
  | .comma a b, h => by
    simp only [discOk, qty_comma, vcallOk, Bool.or_false] at h
    simp only [peffOk, Bool.and_eq_true]
    split at h
    · rename_i cb ha hb
      refine ⟨?_, ?_⟩
      · by_cases hv : ∃ tn e, a = .cast tn e ∧ voidName tn = true
        · obtain ⟨tn, e, rfl, hv⟩ := hv
          simp only [voidArg, hv, ↓reduceIte] at ha
          simp only [peffOk, hv, ↓reduceIte]
          exact peffOk_disc ha
        · have hva : voidArg a = a := by
            cases a with
            | cast tn x =>
              have : voidName tn = false := by
                cases h : voidName tn
                · rfl
                · exact absurd ⟨tn, x, rfl, h⟩ hv
              simp [voidArg, this]
            | _ => rfl
          rw [hva] at ha
          exact peffOk_disc ha
      · refine peffOk_disc ?_
        split at h
        · rename_i hf; simp [discOk, hb, hf]
        · simp at h
    · simp at h
  | .cond c a b, h => by simp only [peffOk, h, Bool.true_or]
  | .call .., h | .const _, h | .ident _, h | .unary .., h | .index .., h | .binary .., h | .member .., h
  | .assign .., h | .prefix .., h | .postfix .., h | .string _, h | .generic .., h
  | .trailing .., h | .compound .., h | .sizeofE _, h | .sizeofT _, h | .alignofT _, h => by
    simpa only [peffOk] using h

/-- The operands of a conditional operator that converts neither of them. -/
theorem condConv_ok {c a b : Ast.Expr} {cl : Cl} (hq : qty dm σ (.cond c a b) = some cl)
    (h : condConv dm σ c a b = false) :
    pcondOk dm σ c = true ∧ discOk dm σ a = true ∧ discOk dm σ b = true ∧
      ∃ ca cb, qty dm σ a = some ca ∧ qty dm σ b = some cb ∧ ca.vt = cl.vt ∧ cb.vt = cl.vt := by
  simp only [condConv, hq, Option.map_some, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨ca, ha, e1⟩ := Option.map_eq_some_iff.1 h1
  obtain ⟨cb, hb, e2⟩ := Option.map_eq_some_iff.1 h2
  have hq0 := hq
  simp only [qty, ha, hb] at hq
  rcases hc : qty dm σ c with _ | cc <;> simp only [hc, reduceCtorEq] at hq
  have wc := (qty_wf c hc).vt
  have hf : aggFree σ (some ca) = true ∧ aggFree σ (some cb) = true := by
    split at hq
    case h_5 =>
      split at hq
      · rename_i h; exact h.2
      · cases hq
    all_goals first
      | cases hq; done
      | (rename_i h1 h2; exact ⟨by simp [aggFree, h1], by simp [aggFree, h2]⟩)
  refine ⟨?_, by simp [discOk, ha, hf.1], by simp [discOk, hb, hf.2], ca, cb, ha, hb, e1, e2⟩
  have ht : ∃ k, condTy cc.vt = .int k := by
    split at hq <;> first | exact ⟨_, by assumption⟩ | cases hq
  obtain ⟨k, ht⟩ := ht
  simp only [pcondOk, hc]
  revert ht wc
  cases cc.vt <;> simp +contextual [condTy, isIntPtr, objTy]

/-- What the elaborator gives for an expression that `peffOk` accepts,
evaluated for its side effects (`peff`): a core expression that evaluates
so, of type `void` where the expression is. -/
theorem elabEffV (hs : PSane dm) (hc : ctx.dm = dm) : ∀ (e : Ast.Expr) (n : Nat)
    {s s1 s2 : Elab.St} {v0 v : EV}, PAgrees dm σ s ctx env → peffOk dm σ e = true →
    elabExpr n e s = .ok (v0, s1) → rval v0 s1 = .ok (v, s2) →
    PKeeps s s2 ∧ StepP dm σ ctx env (some v.e) (some e) ∧ (voidE dm σ e = true → v.t = .void)
  | e, 0, _, _, _, _, _, _, _, h1, _ => by rw [elabExpr] at h1; exact absurd h1 err_ok
  | .cast tn e, n + 1, s, s1, s2, v0, v, ha, hok, h1, h2 => by
    by_cases hv : voidName tn = true
    · have hok' : peffOk dm σ e = true := by simpa only [peffOk, hv, ↓reduceIte] using hok
      rw [elabExpr] at h1
      simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        Except.pure, Except.bind] at h1
      rcases h0 : elabTypeName n tn s with _ | ⟨qt, s0⟩ <;> simp only [h0, reduceCtorEq] at h1
      obtain ⟨e0, hqt⟩ := elabTypeName_void hv h0
      subst s0
      rcases h3 : elabExpr n e s with _ | ⟨w0, s3⟩ <;> simp only [h3, reduceCtorEq] at h1
      rcases h4 : rval w0 s3 with _ | ⟨w, s4⟩ <;> simp only [h4, reduceCtorEq] at h1
      rw [hqt] at h1
      simp only [] at h1
      obtain ⟨rfl, rfl⟩ := h1
      rw [rval_plain rfl rfl, Except.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨k, hst, -⟩ := elabEffV hs hc e n ha hok' h3 h4
      exact ⟨k, stepP_void hst hv, fun _ => rfl⟩
    · exact elabEffQ hs hc ha (fun m => by simp [peff, hv]) (by simp)
        (by simpa only [peffOk, hv, Bool.false_eq_true, ↓reduceIte] using hok) h1 h2
  | .paren e, n + 1, s, s1, s2, v0, v, ha, hok, h1, h2 => by
    simp only [peffOk] at hok
    rw [elabExpr] at h1
    el_simp at h1
    obtain ⟨k, hst, ht⟩ := elabEffV hs hc e n ha hok h1 h2
    exact ⟨k, stepP_paren hst, by simpa only [voidE] using ht⟩
  | .comma a b, n + 1, s, s1, s2, v0, v, ha, hok, h1, h2 => by
    simp only [peffOk, Bool.and_eq_true] at hok
    rw [elabExpr] at h1
    el_simp at h1
    obtain ⟨⟨a0, sa0⟩, e1, h1⟩ := bind_ok.1 h1
    obtain ⟨⟨a1, sa1⟩, e2, h1⟩ := bind_ok.1 h1
    obtain ⟨⟨b0, sb0⟩, e3, h1⟩ := bind_ok.1 h1
    obtain ⟨⟨b1, sb1⟩, e4, h1⟩ := bind_ok.1 h1
    cases h1
    rw [rval_plain rfl rfl, Except.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨ka, sa, -⟩ := elabEffV hs hc a n ha hok.1 e1 e2
    obtain ⟨kb, sb, tb⟩ := elabEffV hs hc b n (ha.keep ka) hok.2 e3 e4
    exact ⟨ka.trans kb, stepP_comma sa sb, by simpa only [voidE] using tb⟩
  | .cond c a b, n + 1, s, s1, s2, v0, v, ha, hok, h1, h2 => by
    by_cases hd : discOk dm σ (.cond c a b) = true
    · by_cases hcv : condConv dm σ c a b = true
      · exact elabEffQ hs hc ha (fun m => by simp only [peff, hcv, ↓reduceIte]) (by simp) hd h1 h2
      simp only [Bool.not_eq_true] at hcv
      -- neither operand is converted: each is evaluated for its side effects
      have hq : (qty dm σ (.cond c a b)).isSome = true := by
        simp only [discOk, vcallOk, Bool.or_false, Bool.and_eq_true] at hd
        exact hd.1
      obtain ⟨cl, hq⟩ := Option.isSome_iff_exists.1 hq
      obtain ⟨hokc, hda, hdb, ca, cb, hqa, hqb, ta', tb'⟩ := condConv_ok hq hcv
      obtain ⟨-, -, -, tv, -⟩ := QResB.rval hs hc ha hq (elab_peff hs hc _ _ ha hq h1) h2
      rw [elabExpr] at h1
      simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        Except.pure, Except.bind] at h1
      rcases e1 : elabExpr n c s with _ | ⟨c0, sc0⟩ <;> simp only [e1, reduceCtorEq] at h1
      rcases e2 : rval c0 sc0 with _ | ⟨c1, sc1⟩ <;> simp only [e2, reduceCtorEq] at h1
      rcases e3 : requireScalar c1 "the first operand of ?:" sc1 with _ | ⟨_, sc2⟩ <;>
        simp only [e3, reduceCtorEq] at h1
      rcases e4 : Elab.truth c1 sc2 with _ | ⟨c2, sc3⟩ <;> simp only [e4, reduceCtorEq] at h1
      obtain ⟨kc, hcc⟩ := elabTestP_ok (w := "the first operand of ?:") hs hc ha hokc e1 e2 (by rw [e3]; exact e4)
      rcases e5 : elabExpr n a sc3 with _ | ⟨a0, sa0⟩ <;> simp only [e5, reduceCtorEq] at h1
      rcases e6 : rval a0 sa0 with _ | ⟨a1, sa1⟩ <;> simp only [e6, reduceCtorEq] at h1
      rcases e7 : elabExpr n b sa1 with _ | ⟨b0, sb0⟩ <;> simp only [e7, reduceCtorEq] at h1
      rcases e8 : rval b0 sb0 with _ | ⟨b1, sb1⟩ <;> simp only [e8, reduceCtorEq] at h1
      have hac := ha.keep kc
      obtain ⟨ka, sa, -⟩ := elabEffV hs hc a n hac (peffOk_disc hda) e5 e6
      have hab := hac.keep ka
      obtain ⟨kb, sb, -⟩ := elabEffV hs hc b n hab (peffOk_disc hdb) e7 e8
      obtain ⟨-, -, -, tA, -⟩ := QResB.rval hs hc hac hqa (elab_peff hs hc a n hac hqa e5) e6
      obtain ⟨-, -, -, tB, -⟩ := QResB.rval hs hc hab hqb (elab_peff hs hc b n hab hqb e7) e8
      have nvA := QResB.rval_nv hs hc hac hqa (elab_peff hs hc a n hac hqa e5) e6
      have nvB := QResB.rval_nv hs hc hab hqb (elab_peff hs hc b n hab hqb e7) e8
      have wa := (qty_wf a hqa).vt
      rw [ta'] at tA wa
      rw [tb'] at tB
      have key : v = { e := .cond c2 a1.e b1.e, t := cl.vt } ∧ s2 = sb1 := by
        have hrv : ∀ {ec : Expr} {t : CType} {s3 : Elab.St}, t = cl.vt →
            (.ok ({ e := ec, t := t }, s3) : Except String (EV × Elab.St)) = .ok (v0, s1) →
            v = { e := ec, t := cl.vt } ∧ s2 = s3 := by
          rintro ec t s3 rfl h
          cases h
          rw [rval_plain rfl rfl, Except.ok.injEq, Prod.mk.injEq] at h2
          exact ⟨h2.1.symm, h2.2.symm⟩
        have htv : ∀ {ec : Expr} {t : CType} {s3 : Elab.St},
            (.ok ({ e := ec, t := t }, s3) : Except String (EV × Elab.St)) = .ok (v0, s1) → t = cl.vt := by
          intro ec t s3 h
          cases h
          rw [rval_plain rfl rfl, Except.ok.injEq, Prod.mk.injEq] at h2
          rw [← tv, ← h2.1]
        cases hvt : cl.vt with
        | int k =>
          rw [hvt] at tA tB
          simp only [tA, tB, isFloat, Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            StateT.pure, pure, Except.pure] at h1
          have e := htv h1
          have := hrv e h1
          rw [hvt] at e this
          simpa only [toKind, tA, tB, e, beq_self_eq_true, ↓reduceIte] using this
        | float k =>
          rw [hvt] at tA tB
          have hct : ∀ s3 : Elab.St, commonType (.float k) (.float k) s3 = .ok (.float k, s3) := by
            intro s3; cases k <;> rfl
          have hac : ∀ (w : EV) (s3 : Elab.St), w.t = .float k → arithConv (.float k) w s3 = .ok (w.e, s3) := by
            intro w s3 h
            simp [arithConv, arithConvC, h, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
              StateT.get, pure, StateT.pure, Except.pure]
          simp only [tA, tB, isFloat, isArith, isInt, Bool.or_self, Bool.or_true, Bool.false_or, Bool.and_self,
            ↓reduceIte, StateT.bind, bind, Except.bind, hct] at h1
          rw [hac _ _ rfl] at h1
          dsimp only at h1
          rw [hac _ _ rfl] at h1
          have := hrv hvt.symm h1
          rwa [hvt] at this
        | pointer q t =>
          rw [hvt] at tA tB wa
          simp only [tA, tB, isFloat, Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            compatible_ptr wa] at h1
          have hT : ∀ b : Bool, (if b then (StateT.pure (CType.pointer
              { const := q.const || q.const, volatile := q.volatile || q.volatile } t) : E CType)
              else StateT.pure (CType.pointer
              { const := q.const || q.const, volatile := q.volatile || q.volatile } t)) =
              StateT.pure (CType.pointer
              { const := q.const || q.const, volatile := q.volatile || q.volatile } t) := fun b => by
            cases b <;> rfl
          simp only [pure, hT, ite_self, StateT.bind, StateT.pure, Except.pure, bind, Except.bind] at h1
          have e := htv h1
          have := hrv e h1
          rw [hvt] at e this
          rw [e] at this
          have hn : ∀ {x : Ast.Expr} {w : EV}, NVOk x w = true → w.t = .pointer q t →
              (if w.nullVoid then Expr.nullPtr (.pointer q t) else if w.t == .pointer q t then w.e
                else .cast w.t (.pointer q t) w.e) = w.e := by
            intro x w nv tw
            by_cases h : w.nullVoid = true
            · obtain ⟨h1, h2⟩ := NVOk.null nv h
              rw [tw] at h1
              rw [h1, h2, h]; rfl
            · simp [h, tw]
          have na := hn nvA tA
          have nb := hn nvB tB
          simp only [tA, tB] at na nb
          rwa [na, nb] at this
        | void | array _ _ | function _ _ _ | composite _ _ =>
          rw [hvt] at tA tB
          simp only [tA, tB, isFloat, Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true, StateT.pure, pure, Except.pure] at h1
          have := hrv hvt.symm h1
          rwa [hvt] at this
      obtain ⟨rfl, rfl⟩ := key
      exact ⟨(kc.trans ka).trans kb, stepP_cond hcv hcc sa sb,
        fun h => by rw [voidE_qty h] at hq; cases hq⟩
    simp only [peffOk, hd, Bool.false_or, Bool.and_eq_true] at hok
    obtain ⟨⟨hokc, hva, hvb⟩, hoka, hokb⟩ := hok
    have hq : condConv dm σ c a b = false := by
      rw [condConv, voidE_qty (e := .cond c a b) (by simp [voidE, hva, hvb])]; rfl
    rw [elabExpr] at h1
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.pure, Except.bind] at h1
    rcases e1 : elabExpr n c s with _ | ⟨c0, sc0⟩ <;> simp only [e1, reduceCtorEq] at h1
    rcases e2 : rval c0 sc0 with _ | ⟨c1, sc1⟩ <;> simp only [e2, reduceCtorEq] at h1
    rcases e3 : requireScalar c1 "the first operand of ?:" sc1 with _ | ⟨_, sc2⟩ <;>
      simp only [e3, reduceCtorEq] at h1
    rcases e4 : Elab.truth c1 sc2 with _ | ⟨c2, sc3⟩ <;> simp only [e4, reduceCtorEq] at h1
    obtain ⟨kc, hcc⟩ := elabTestP_ok (w := "the first operand of ?:") hs hc ha hokc e1 e2 (by rw [e3]; exact e4)
    rcases e5 : elabExpr n a sc3 with _ | ⟨a0, sa0⟩ <;> simp only [e5, reduceCtorEq] at h1
    rcases e6 : rval a0 sa0 with _ | ⟨a1, sa1⟩ <;> simp only [e6, reduceCtorEq] at h1
    rcases e7 : elabExpr n b sa1 with _ | ⟨b0, sb0⟩ <;> simp only [e7, reduceCtorEq] at h1
    rcases e8 : rval b0 sb0 with _ | ⟨b1, sb1⟩ <;> simp only [e8, reduceCtorEq] at h1
    obtain ⟨ka, sa, ta⟩ := elabEffV hs hc a n (ha.keep kc) hoka e5 e6
    obtain ⟨kb, sb, tb⟩ := elabEffV hs hc b n ((ha.keep kc).keep ka) hokb e7 e8
    simp only [ta hva, tb hvb, isFloat, Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rw [rval_plain rfl rfl, Except.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨(kc.trans ka).trans kb, stepP_cond hq hcc sa sb, fun _ => rfl⟩
  | .call f args, n + 1, _, _, _, _, _, ha, hok, h1, h2 => elabEffCall hs hc ha hok h1 h2
  | .const _, n + 1, _, _, _, _, _, ha, hok, h1, h2 | .ident _, n + 1, _, _, _, _, _, ha, hok, h1, h2
  | .unary .., n + 1, _, _, _, _, _, ha, hok, h1, h2
  | .index .., n + 1, _, _, _, _, _, ha, hok, h1, h2 | .binary .., n + 1, _, _, _, _, _, ha, hok, h1, h2
  | .member .., n + 1, _, _, _, _, _, ha, hok, h1, h2 | .assign .., n + 1, _, _, _, _, _, ha, hok, h1, h2
  | .prefix .., n + 1, _, _, _, _, _, ha, hok, h1, h2 | .postfix .., n + 1, _, _, _, _, _, ha, hok, h1, h2
  | .string _, n + 1, _, _, _, _, _, ha, hok, h1, h2 | .generic .., n + 1, _, _, _, _, _, ha, hok, h1, h2
  | .trailing .., n + 1, _, _, _, _, _, ha, hok, h1, h2 | .compound .., n + 1, _, _, _, _, _, ha, hok, h1, h2
  | .sizeofE _, n + 1, _, _, _, _, _, ha, hok, h1, h2 | .sizeofT _, n + 1, _, _, _, _, _, ha, hok, h1, h2
  | .alignofT _, n + 1, _, _, _, _, _, ha, hok, h1, h2 =>
    elabEffQ hs hc ha (fun _ => rfl) (by simp) hok h1 h2

theorem elabEffectP_ok (hs : PSane dm) (hc : ctx.dm = dm) {e : Ast.Expr} {s s' : Elab.St}
    {ce : Expr} (ha : PAgrees dm σ s ctx env) (hok : peffOk dm σ e = true)
    (he : elabEffect e s = .ok (ce, s')) :
    PKeeps s s' ∧ StepP dm σ ctx env (some ce) (some e) := by
  unfold elabEffect at he
  simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
  obtain ⟨⟨v0, s1⟩, h1, he⟩ := bind_ok.1 he
  rcases h2 : rval v0 s1 with _ | ⟨v, s2⟩ <;> rw [h2] at he <;> cases he
  exact let ⟨k, h, _⟩ := elabEffV hs hc e _ ha hok h1 h2; ⟨k, h⟩

theorem PAgrees.push {s s' : Elab.St} (h : PAgrees dm σ s ctx env)
    (hi : s'.ids = [] :: s.ids) (hd : s'.dm = s.dm) (hg : s'.guard = s.guard)
    (ht : s'.tenv = s.tenv) (hf : s'.flex = s.flex) (hq : s'.memberQuals = s.memberQuals)
    (hr : s'.ret = s.ret) (hu : s'.used = s.used)
    (hgl : ∀ c, s'.isGlobalName c = s.isGlobalName c) (htg : s'.tags = [] :: s.tags)
    (hcn : s'.tagCount = s.tagCount) (hco : s'.composites = s.composites)
    (hbf : s'.bitFields = s.bitFields) :
    PAgrees dm σ s' ctx env :=
  have key : ∀ x, ([] :: s.ids).findSome? (·.lookup x) = s.ids.findSome? (·.lookup x) :=
    fun _ => rfl
  ⟨hd.trans h.dm, hg.trans h.guard, fun x t c p hx => by
    rw [hi, key]; exact h.obj x t c p hx, fun x v hx => by rw [hi, key]; exact h.enum x v hx,
    ht.trans h.tenv, h.ctenv, h.pos, hbf.trans h.bits, h.bitsOk, h.bitsIn,
    ⟨hf.trans h.flex.1, h.flex.2⟩,
    fun k tag f => by rw [hq]; exact h.quals k tag f, hr.trans h.ret,
    fun x t c p hx => by
      obtain ⟨core, q, st, h1, h2⟩ := h.taken x t c p hx
      exact ⟨core, q, st, by rw [hi, key]; exact h1, by rw [hu, hgl]; exact h2⟩,
    by rw [hi]; exact List.cons_ne_nil _ _, fun tg k c h' => by
      rw [htg]; exact h.stag tg k c h', by rw [hd]; exact h.lay,
    fun x g r ps hx => by rw [hi, key, hd]; exact h.fn x g r ps hx,
    hcn.trans h.cnt, by rw [hco, hd]; exact h.comps, by rw [hco]; exact h.impl,
    by rw [hd]; exact h.complete, h.qdef, fun x t c hx => by rw [hi, key]; exact h.tdef x t c hx,
    by rw [hd]; exact h.sigs, fun c hc => h.envg c (by rwa [hgl] at hc), h.stat, h.fst⟩

theorem inBlockP_ok {p : E (List Stmt)} {Q : List Stmt → Prop} {s s' : Elab.St} {cs : Stmt}
    (ha : PAgrees dm σ s ctx env)
    (hp : ∀ s1 css s2, PAgrees dm σ s1 ctx env → p s1 = .ok (css, s2) → PKeeps s1 s2 ∧ Q css)
    (h : inBlock p s = .ok (cs, s')) : PKeeps s s' ∧ ∃ css, cs = seqs css ∧ Q css := by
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
  obtain ⟨⟨i2, d2, b2, g2, t2, f2, q2, w2, r2, u2, l2, tg2, pg2⟩, hq⟩ :=
    hp _ css s2 (by exact ha.push rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl rfl rfl rfl) heq
  simp only at i2 d2 b2 g2 t2 f2 q2 w2 r2 tg2 h
  rw [b2] at h
  simp only [List.head?_cons, StateT.pure, Except.pure, pure] at h
  cases h
  exact ⟨⟨by simp [i2], d2, by simp, g2, t2, f2, q2, w2, r2, u2, l2, by simp [tg2], pg2⟩, css, rfl, hq⟩

theorem inLoopP_ok {α : Type} {p : E α} {Q : α → Prop} {s s' : Elab.St} {x : α}
    (ha : PAgrees dm σ s ctx env)
    (hp : ∀ s1 x s2, PAgrees dm σ s1 ctx env → p s1 = .ok (x, s2) → PKeeps s1 s2 ∧ Q x)
    (h : inLoop p s = .ok (x, s')) : PKeeps s s' ∧ Q x := by
  unfold inLoop at h
  simp only [bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, pure, StateT.pure, Except.pure] at h
  split at h
  · cases h
  rename_i v heq
  obtain ⟨y, s2⟩ := v
  cases h
  obtain ⟨k, hq⟩ := hp _ y s2 (by exact ha.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, rfl, rfl⟩) heq
  exact ⟨⟨k.ids, k.dm, k.blocks, k.guard, k.tenv, k.flex, k.memberQuals, k.swk, k.ret, k.used, k.glob, k.tags, k.prog⟩, hq⟩

/-- A statement in a block of its own (`Elab.oneBlock`). -/
theorem oneBlockP_ok {p : E Stmt} {C : Stmt → Prop} {s s' : Elab.St} {cs : Stmt} (ha : PAgrees dm σ s ctx env)
    (ih : ∀ s1 cs s2, PAgrees dm σ s1 ctx env → p s1 = .ok (cs, s2) → PKeeps s1 s2 ∧ C cs)
    (h : oneBlock p s = .ok (cs, s')) : PKeeps s s' ∧ C cs := by
  obtain ⟨k, css, rfl, hq⟩ := inBlockP_ok (Q := fun css => ∃ c, css = [c] ∧ C c) ha (fun s1 css s2 ha1 hp => by
      simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at hp
      split at hp
      · cases hp
      rename_i v heq
      obtain ⟨c, s3⟩ := v
      cases hp
      obtain ⟨k, hc⟩ := ih s1 c s3 ha1 heq
      exact ⟨k, c, rfl, hc⟩) h
  obtain ⟨c, rfl, hc⟩ := hq
  exact ⟨k, hc⟩

/-- A body: a statement in a block of its own. -/
theorem bodyP_ok {n : Nat} {b : Ast.Stmt} {s s' : Elab.St} {cs : Stmt}
    (ha : PAgrees dm σ s ctx env)
    (ih : ∀ s1 cs s2, PAgrees dm σ s1 ctx env → elabStmt n b s1 = .ok (cs, s2) →
      PKeeps s1 s2 ∧ AgreeP dm ctx env cs (PExec dm σ · b))
    (h : oneBlock (elabStmt n b) s = .ok (cs, s')) :
    PKeeps s s' ∧ AgreeP dm ctx env cs (PExec dm σ · b) :=
  oneBlockP_ok (C := fun cs => AgreeP dm ctx env cs (PExec dm σ · b)) ha ih h

theorem mapM_effectP_ok (hs : PSane dm) (hc : ctx.dm = dm) {oi : Option Ast.Expr}
    {s s' : Elab.St} {ci : Option Expr} (ha : PAgrees dm σ s ctx env)
    (hok : oi.all (peffOk dm σ) = true) (h : oi.mapM elabEffect s = .ok (ci, s')) :
    PKeeps s s' ∧ StepP dm σ ctx env ci oi := by
  cases oi with
  | none =>
    simp only [Option.mapM, pure, StateT.pure, Except.pure] at h
    cases h; exact ⟨PKeeps.refl _, StepP.none⟩
  | some e =>
    simp only [Option.all_some] at hok
    simp only [Option.mapM, Functor.map, StateT.map, bind, Except.bind, pure,
      Except.pure] at h
    split at h
    · cases h
    rename_i v heq
    obtain ⟨ce, s1⟩ := v
    cases h
    exact elabEffectP_ok hs hc ha hok heq

theorem mapM_condP_ok (hs : PSane dm) (hc : ctx.dm = dm) {oc : Option Ast.Expr} {w : String}
    {s s' : Elab.St} {cc : Option Expr} (ha : PAgrees dm σ s ctx env)
    (hok : oc.all (pcondOk dm σ) = true)
    (h : oc.mapM (elabCond · w) s = .ok (cc, s')) :
    PKeeps s s' ∧ CondP dm σ ctx env cc oc := by
  cases oc with
  | none =>
    simp only [Option.mapM, pure, StateT.pure, Except.pure] at h
    cases h; exact ⟨PKeeps.refl _, CondP.none⟩
  | some c =>
    simp only [Option.all_some] at hok
    simp only [Option.mapM, Functor.map, StateT.map, bind, Except.bind, pure,
      Except.pure] at h
    split at h
    · cases h
    rename_i v heq
    obtain ⟨ce, s1⟩ := v
    cases h
    exact elabCondP_ok hs hc ha hok heq

/-- The claim for statements and block items at one fuel of the
elaborator. -/
def PStmtClaim (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (n : Nat) : Prop :=
  (∀ st s cs s', pstmtOk dm σ st = true → PAgrees dm σ s ctx env →
    elabStmt n st s = .ok (cs, s') → PKeeps s s' ∧ AgreeP dm ctx env cs (PExec dm σ · st)) ∧
  (∀ items s css s', pitemsOk dm σ items = true → PAgrees dm σ s ctx env →
    elabItems n items s = .ok (css, s') →
      PKeeps s s' ∧ css.length = items.length ∧
        AgreeP dm ctx env (seqs css) (PExecItems dm σ · items))

theorem pstmtClaim_zero : PStmtClaim dm σ ctx env 0 := by
  refine ⟨fun st s cs s' _ _ he => ?_, fun items s css s' _ _ he => ?_⟩
  · rw [elabStmt.eq_def] at he
    simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Except.bind] at he
    split at he <;> cases he
  · rw [elabItems.eq_def] at he
    simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Except.bind] at he
    split at he <;> cases he

theorem pstmtClaim_succ (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat}
    (ih : PStmtClaim dm σ ctx env n) : PStmtClaim dm σ ctx env (n + 1) := by
  refine ⟨fun st s cs s' hok ha he => ?_, fun items s css s' hok ha he => ?_⟩
  · rw [elabStmt.eq_def] at he
    cases st with
    | compound items =>
      simp only [pstmtOk] at hok
      dsimp only at he
      obtain ⟨k, css, rfl, -, hq⟩ := inBlockP_ok (Q := fun css => css.length = items.length ∧
        AgreeP dm ctx env (seqs css) (PExecItems dm σ · items)) ha
        (fun s1 css s2 ha1 hp => let ⟨k, hl, hq⟩ := ih.2 items s1 css s2 hok ha1 hp; ⟨k, hl, hq⟩) he
      exact ⟨k, agreeP_block hq⟩
    | expr e =>
      dsimp only at he
      cases e with
      | none =>
        simp only [pure, StateT.pure, Except.pure] at he
        cases he; exact ⟨PKeeps.refl _, agreeP_null⟩
      | some e =>
        simp only [pstmtOk] at hok
        simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
        split at he
        · cases he
        rename_i v heq
        obtain ⟨ce, s1⟩ := v
        cases he
        obtain ⟨k, hd⟩ := elabEffectP_ok hs hc ha hok heq
        exact ⟨k, agreeP_expr hd⟩
    | ifThen c t =>
      simp only [pstmtOk] at hok
      dsimp only at he
      refine oneBlockP_ok
        (C := fun cs => AgreeP dm ctx env cs (PExec dm σ · (.ifThen c t))) ha (fun s cs s' ha he => ?_) he
      simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hkc, hok⟩ := hok
      split at he
      · cases he
      rename_i v heq
      obtain ⟨ce, s1⟩ := v
      obtain ⟨k1, hc1⟩ := elabCondP_ok hs hc ha hkc heq
      split at he
      · cases he
      rename_i v heq2
      obtain ⟨ct, s2⟩ := v
      cases he
      obtain ⟨k2, ht⟩ := bodyP_ok (ha.keep k1)
        (fun s1 cs s2 ha1 hp => ih.1 t s1 cs s2 hok ha1 hp) heq2
      exact ⟨k1.trans k2, agreeP_ifThen hc1 ht⟩
    | ifElse c t e =>
      simp only [pstmtOk] at hok
      dsimp only at he
      refine oneBlockP_ok
        (C := fun cs => AgreeP dm ctx env cs (PExec dm σ · (.ifElse c t e))) ha (fun s cs s' ha he => ?_) he
      simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
      simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨hkc, hokt⟩, hoke⟩ := hok
      split at he
      · cases he
      rename_i v heq
      obtain ⟨ce, s1⟩ := v
      obtain ⟨k1, hc1⟩ := elabCondP_ok hs hc ha hkc heq
      split at he
      · cases he
      rename_i v heq2
      obtain ⟨ct, s2⟩ := v
      obtain ⟨k2, ht⟩ := bodyP_ok (ha.keep k1)
        (fun s1 cs s2 ha1 hp => ih.1 t s1 cs s2 hokt ha1 hp) heq2
      split at he
      · cases he
      rename_i v heq3
      obtain ⟨cf, s3⟩ := v
      cases he
      obtain ⟨k3, hf⟩ := bodyP_ok ((ha.keep k1).keep k2)
        (fun s1 cs s2 ha1 hp => ih.1 e s1 cs s2 hoke ha1 hp) heq3
      exact ⟨(k1.trans k2).trans k3, agreeP_ifElse hc1 ht hf⟩
    | «while» c b =>
      simp only [pstmtOk] at hok
      dsimp only at he
      refine oneBlockP_ok
        (C := fun cs => AgreeP dm ctx env cs (PExec dm σ · (.while c b))) ha (fun s cs s' ha he => ?_) he
      simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hkc, hok⟩ := hok
      split at he
      · cases he
      rename_i v heq
      obtain ⟨ce, s1⟩ := v
      obtain ⟨k1, hc1⟩ := elabCondP_ok hs hc ha hkc heq
      split at he
      · cases he
      rename_i v heq2
      obtain ⟨cb, s2⟩ := v
      cases he
      obtain ⟨k2, hb⟩ := inLoopP_ok (Q := fun cb => AgreeP dm ctx env cb (PExec dm σ · b))
        (ha.keep k1) (fun s1 x s2 ha1 hp => bodyP_ok ha1
          (fun s1 cs s2 ha1 hp => ih.1 b s1 cs s2 hok ha1 hp) hp) heq2
      exact ⟨k1.trans k2, agreeP_while hc1 hb⟩
    | doWhile b c =>
      simp only [pstmtOk] at hok
      dsimp only at he
      refine oneBlockP_ok
        (C := fun cs => AgreeP dm ctx env cs (PExec dm σ · (.doWhile b c))) ha (fun s cs s' ha he => ?_) he
      simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hkc, hok⟩ := hok
      split at he
      · cases he
      rename_i v heq
      obtain ⟨cb, s1⟩ := v
      obtain ⟨k1, hb⟩ := inLoopP_ok (Q := fun cb => AgreeP dm ctx env cb (PExec dm σ · b)) ha
        (fun s1 x s2 ha1 hp => bodyP_ok ha1
          (fun s1 cs s2 ha1 hp => ih.1 b s1 cs s2 hok ha1 hp) hp) heq
      split at he
      · cases he
      rename_i v heq2
      obtain ⟨ce, s2⟩ := v
      cases he
      obtain ⟨k2, hc1⟩ := elabCondP_ok hs hc (ha.keep k1) hkc heq2
      exact ⟨k1.trans k2, agreeP_do hc1 hb⟩
    | «for» i c st b =>
      simp only [pstmtOk] at hok
      dsimp only at he
      refine oneBlockP_ok
        (C := fun cs => AgreeP dm ctx env cs (PExec dm σ · (.for i c st b))) ha (fun s cs s' ha he => ?_) he
      unfold forStmt at he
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
      obtain ⟨k4, hb⟩ := inLoopP_ok (Q := fun cb => AgreeP dm ctx env cb (PExec dm σ · b))
        (((ha.keep k1).keep k2).keep k3) (fun s1 x s2 ha1 hp => bodyP_ok ha1
          (fun s1 cs s2 ha1 hp => ih.1 b s1 cs s2 hob ha1 hp) hp) heq4
      refine ⟨((k1.trans k2).trans k3).trans k4, ?_⟩
      have hl := agreeP_for_loop hcc hst hb
      cases i with
      | none =>
        simp only [Option.mapM, pure, StateT.pure, Except.pure] at heq
        cases heq
        exact hl
      | some i =>
        simp only [Option.mapM, Functor.map, StateT.map, bind, Except.bind, pure,
          Except.pure] at heq
        split at heq
        · cases heq
        cases heq
        exact agreeP_for_init hi hl
    | «continue» =>
      dsimp only at he
      simp only [bind, StateT.bind, Except.bind, pure, Except.pure, get, getThe,
        MonadStateOf.get, StateT.get] at he
      split at he
      · simp [err, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, throw,
          throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure] at he
      · cases he; exact ⟨PKeeps.refl _, agreeP_continue⟩
    | «break» =>
      dsimp only at he
      simp only [bind, StateT.bind, Except.bind, pure, Except.pure, get, getThe,
        MonadStateOf.get, StateT.get] at he
      split at he
      · simp [err, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, throw,
          throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure] at he
      · cases he; exact ⟨PKeeps.refl _, agreeP_break⟩
    | _ => simp [pstmtOk] at hok
  · rw [elabItems.eq_def] at he
    cases items with
    | nil =>
      dsimp only at he
      simp only [pure, StateT.pure, Except.pure] at he
      cases he
      exact ⟨PKeeps.refl _, rfl, agreeP_items_nil⟩
    | cons it rest =>
      cases it with
      | decl l d => simp [pitemsOk] at hok
      | stmt l st =>
        simp only [pitemsOk, Bool.and_eq_true] at hok
        obtain ⟨hst, hrest⟩ := hok
        dsimp only at he
        simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, modify,
          modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at he
        split at he
        · cases he
        rename_i v heq
        obtain ⟨c, s2⟩ := v
        obtain ⟨k1, h1⟩ := ih.1 st _ c s2 hst (by exact ha.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, rfl, rfl⟩) heq
        split at he
        · cases he
        rename_i v heq2
        obtain ⟨cr, s3⟩ := v
        cases he
        have k1' : PKeeps s s2 := ⟨k1.ids, k1.dm, k1.blocks, k1.guard, k1.tenv, k1.flex,
          k1.memberQuals, k1.swk, k1.ret, k1.used, k1.glob, k1.tags, k1.prog⟩
        obtain ⟨k2, hl, h2⟩ := ih.2 rest s2 cr s3 hrest (ha.keep k1') heq2
        refine ⟨k1'.trans k2, by simp [hl], ?_⟩
        cases cr with
        | nil =>
          cases rest with
          | nil => exact agreeP_items_one h1
          | cons _ _ => simp at hl
        | cons c2 cr =>
          cases rest with
          | nil => simp at hl
          | cons it2 rest2 =>
            show AgreeP dm ctx env (.seq c (seqs (c2 :: cr))) _
            exact agreeP_items_cons h1 h2

theorem pstmtClaim (hs : PSane dm) (hc : ctx.dm = dm) : ∀ n, PStmtClaim dm σ ctx env n
  | 0 => pstmtClaim_zero
  | n + 1 => pstmtClaim_succ hs hc (pstmtClaim hs hc n)

/-- The elaborator on statements over pointers, structures and side
effects through them: where its scopes agree with the identifiers of the
semantics, every execution of a statement of the fragment that
completes from a small memory, normally or by `break` or `continue`
(§6.8.6.2p2, §6.8.6.3p2), the core statement it gives completes in the
same way with the same memory, for some fuel. -/
theorem elab_pstmt (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} {st : Ast.Stmt}
    {s s' : Elab.St} {cs : Stmt} (hok : pstmtOk dm σ st = true) (ha : PAgrees dm σ s ctx env)
    (he : elabStmt n st s = .ok (cs, s')) {m : Mem} {o : Out} {m' : Mem} (hm : Small dm ctx m)
    (hr : PExec dm σ m st (.ok o m')) :
    Small dm ctx m' ∧ ∃ f, execStmt ctx env f cs none m = coreOut (.ok o m') :=
  ((pstmtClaim hs hc n).1 st s cs s' hok ha he).2.fwd m _ hm hr rfl

end safecc.Front.Sem
