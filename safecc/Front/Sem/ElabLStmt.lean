-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.LStmt
import safecc.Front.Sem.ElabPStmt

/-!
# The elaborator on `switch` and labeled statements

The theorem (`elab_lstmt`): for a statement of the fragment of
`safecc.Front.Sem.LStmt`, the core statement the elaborator gives
refines the statement's execution (`LExec`) as `elab_pstmt` does: every
execution that completes from a small memory, the core statement gives
for some fuel, with the same way of completing and the same memory.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}

/-! ## The core statements, entered at a label -/

/-- The core label of a label of the surface semantics. -/
def Tgt.core : Tgt → Label
  | .case _ v => .caseOf v
  | .dflt => .defaultCase

theorem exec_seqL (f : Nat) (s1 s2 : Stmt) (l : Label) (m : Mem)
    (h1 : Tame (execStmt ctx env f s1 (some l) m))
    (h2 : ∀ m', Tame (execStmt ctx env f s2 none m'))
    (h3 : Tame (execStmt ctx env f s2 (some l) m)) :
    execStmt ctx env (f + 1) (.seq s1 s2) (some l) m =
      if s1.hasLabel l then
        match execStmt ctx env f s1 (some l) m with
        | .ok (.normal, m') => execStmt ctx env f s2 none m'
        | r => r
      else execStmt ctx env f s2 (some l) m := by
  rw [execStmt]
  simp only [bind, StateT.bind]
  cases hl : s1.hasLabel l
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact bind_hnd (fun l o => if (Stmt.seq s1 s2).catches l then
      execStmt ctx env f (.seq s1 s2) (some (.named l)) else pure o) h3
  · simp only [↓reduceIte, StateT.bind]
    rcases hx : execStmt ctx env f s1 (some l) m with e | ⟨o, m1⟩
    · rfl
    · rw [hx] at h1
      cases o with
      | normal =>
        exact bind_hnd (fun l o => if (Stmt.seq s1 s2).catches l then
          execStmt ctx env f (.seq s1 s2) (some (.named l)) else pure o) (h2 m1)
      | goto l => exact absurd rfl (h1 l m1)
      | _ => rfl

theorem exec_iteL (f : Nat) (c : Expr) (s1 s2 : Stmt) (l : Label) (m : Mem)
    (h : Tame (execStmt ctx env f (if s1.hasLabel l then s1 else s2) (some l) m)) :
    execStmt ctx env (f + 1) (.ite c s1 s2) (some l) m =
      execStmt ctx env f (if s1.hasLabel l then s1 else s2) (some l) m := by
  rw [execStmt]
  exact bind_hnd (fun l o => if (Stmt.ite c s1 s2).catches l then
    execStmt ctx env f (.ite c s1 s2) (some (.named l)) else pure o) h

theorem exec_whileL (f : Nat) (c : Expr) (b : Stmt) (l : Label) (m : Mem)
    (h1 : Tame (execStmt ctx env f b (some l) m))
    (h2 : ∀ m', Tame (execStmt ctx env f (.while c b) none m')) :
    execStmt ctx env (f + 1) (.while c b) (some l) m =
      match execStmt ctx env f b (some l) m with
      | .ok (.brk, m2) => .ok (.normal, m2)
      | .ok (.normal, m2) => execStmt ctx env f (.while c b) none m2
      | .ok (.cont, m2) => execStmt ctx env f (.while c b) none m2
      | r => r := by
  rw [execStmt]
  simp only [bind, StateT.bind]
  rcases hb : execStmt ctx env f b (some l) m with e | ⟨o, m2⟩
  · rfl
  · rw [hb] at h1
    cases o with
    | normal | cont =>
      exact bind_hnd (fun l o => if (Stmt.while c b).catches l then
        execStmt ctx env f (.while c b) (some (.named l)) else pure o) (h2 m2)
    | goto l => exact absurd rfl (h1 l m2)
    | _ => rfl

theorem exec_doT (f : Nat) (b : Stmt) (c : Expr) (t : Option Label) (m : Mem)
    (h1 : Tame (execStmt ctx env f b t m))
    (h2 : ∀ m', Tame (execStmt ctx env f (.doWhile b c) none m')) :
    execStmt ctx env (f + 1) (.doWhile b c) t m =
      match execStmt ctx env f b t m with
      | .ok (.brk, m2) => .ok (.normal, m2)
      | .ok (.normal, m2) => doNext ctx env f b c m2
      | .ok (.cont, m2) => doNext ctx env f b c m2
      | r => r := by
  rw [execStmt]
  simp only [bind, StateT.bind]
  rcases hb : execStmt ctx env f b t m with e | ⟨o, m2⟩
  · rfl
  · rw [hb] at h1
    cases o with
    | normal | cont =>
      simp only [Except.bind, doNext, ccond, act, StateT.bind]
      rcases hx : evalRv ctx env f c m2 with e | ⟨v, m3⟩
      · rfl
      · simp only [bind, Except.bind]
        rcases ht : Interp.truth v m3 with e | ⟨bb, m4⟩
        · rfl
        · cases bb
          · rfl
          · exact bind_hnd (fun l o => if (Stmt.doWhile b c).catches l then
              execStmt ctx env f (.doWhile b c) (some (.named l)) else pure o) (h2 m4)
    | goto l => exact absurd rfl (h1 l m2)
    | _ => rfl

theorem exec_forL (f : Nat) (oc st : Option Expr) (b : Stmt) (l : Label) (m : Mem)
    (h1 : Tame (execStmt ctx env f b (some l) m))
    (h2 : ∀ m', Tame (execStmt ctx env f (.for oc st b) none m')) :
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
    rcases hb : execStmt ctx env f b (some l) m with e | ⟨o, m2⟩
    · rfl
    · rw [hb] at h1
      cases o with
      | normal | cont =>
        simp only [Except.bind, forNext, cstep]
        cases st with
        | none =>
          exact bind_hnd (fun l o => if (Stmt.for none none b).catches l then
            execStmt ctx env f (.for none none b) (some (.named l)) else pure o) (h2 m2)
        | some e =>
          simp only [StateT.bind, effOf]
          rcases hx : evalRv ctx env f e m2 with e' | ⟨v, m3⟩
          · rfl
          · simp only [bind, Except.bind]
            exact bind_hnd (fun l o => if (Stmt.for none (some e) b).catches l then
              execStmt ctx env f (.for none (some e) b) (some (.named l)) else pure o) (h2 m3)
      | goto l => exact absurd rfl (h1 l m2)
      | _ => rfl
  | some c =>
    dsimp only
    simp only [bind, StateT.bind]
    rcases hb : execStmt ctx env f b (some l) m with e | ⟨o, m2⟩
    · rfl
    · rw [hb] at h1
      cases o with
      | normal | cont =>
        simp only [Except.bind, forNext, cstep]
        cases st with
        | none =>
          exact bind_hnd (fun l o => if (Stmt.for (some c) none b).catches l then
            execStmt ctx env f (.for (some c) none b) (some (.named l)) else pure o) (h2 m2)
        | some e =>
          simp only [StateT.bind, effOf]
          rcases hx : evalRv ctx env f e m2 with e' | ⟨v, m3⟩
          · rfl
          · simp only [bind, Except.bind]
            exact bind_hnd (fun l o => if (Stmt.for (some c) (some e) b).catches l then
              execStmt ctx env f (.for (some c) (some e) b) (some (.named l)) else pure o) (h2 m3)
      | goto l => exact absurd rfl (h1 l m2)
      | _ => rfl

theorem exec_labeled (f : Nat) (l : Label) (s : Stmt) (t : Option Label) (m : Mem)
    (h : Tame (execStmt ctx env f s (match t with
      | none => none
      | some l' => if l == l' then none else some l') m)) :
    execStmt ctx env (f + 1) (.labeled l s) t m =
      execStmt ctx env f s (match t with
        | none => none
        | some l' => if l == l' then none else some l') m := by
  cases t with
  | none =>
    rw [execStmt]
    exact bind_hnd (fun l' o => if (Stmt.labeled l s).catches l' then
      execStmt ctx env f (.labeled l s) (some (.named l')) else pure o) h
  | some l' =>
    rw [execStmt]
    exact bind_hnd (fun l'' o => if (Stmt.labeled l s).catches l'' then
      execStmt ctx env f (.labeled l s) (some (.named l'')) else pure o) h

theorem exec_switch (f : Nat) (k : IntKind) (e : Expr) (b : Stmt) (m : Mem)
    (h : ∀ l m', Tame (execStmt ctx env f b (some l) m')) :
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
  rcases hx : evalRv ctx env f e m with x | ⟨v, m1⟩
  · rfl
  · simp only [Except.bind, act]
    rcases ht : switchTarget ctx.dm b v m1 with x | ⟨tl, m2⟩
    · rfl
    · cases tl with
      | none => rfl
      | some l =>
        simp only [StateT.bind]
        have := h l m2
        rcases hb : execStmt ctx env f b (some l) m2 with x | ⟨o, m3⟩
        · rfl
        · rw [hb] at this
          cases o with
          | goto l' => exact absurd rfl (this l' m3)
          | brk => rfl
          | _ => rfl

theorem exec_switchL (f : Nat) (k : IntKind) (e : Expr) (b : Stmt) (l : Label) (m : Mem)
    (h : Tame (execStmt ctx env f b (some l) m)) :
    execStmt ctx env (f + 1) (.switch k e b) (some l) m =
      match execStmt ctx env f b (some l) m with
      | .ok (.brk, m3) => .ok (.normal, m3)
      | r => r := by
  rw [execStmt]
  simp only [bind, StateT.bind]
  rcases hb : execStmt ctx env f b (some l) m with x | ⟨o, m3⟩
  · rfl
  · rw [hb] at h
    cases o with
    | goto l' => exact absurd rfl (h l' m3)
    | _ => rfl

theorem tame_zeroT (cs : Stmt) (t : Option Label) (m : Mem) :
    Tame (execStmt ctx env 0 cs t m) := by
  rw [execStmt]; exact tame_error _

/-- A statement without labels, entered at one, passes no `goto` on. -/
theorem tame_noLabel (s : Stmt)
    (hs : s = .skip ∨ s = .break ∨ s = .continue ∨ ∃ e, s = .expr e) (f : Nat) (l : Label)
    (m : Mem) : Tame (execStmt ctx env f s (some l) m) := by
  cases f with
  | zero => exact tame_zeroT _ _ _
  | succ g =>
    intro l' m' h
    rw [execStmt.eq_def] at h
    rcases hs with rfl | rfl | rfl | ⟨e, rfl⟩ <;>
      simp [act, stuck, bind, StateT.bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
        StateT.lift] at h

theorem skip_tame (f : Nat) (t : Option Label) (m : Mem) :
    Tame (execStmt ctx env f .skip t m) := by
  cases t with
  | none => exact (agree_skip (ctx := ctx) (env := env)).tame f m
  | some l => exact tame_noLabel _ (.inl rfl) f l m

theorem exec_upT {cs : Stmt} {f g : Nat} {t : Option Label} {m : Mem} {r : SRes}
    (h : execStmt ctx env f cs t m = coreOut r) (hr : r ≠ .unseq) (hfg : f ≤ g) :
    execStmt ctx env g cs t m = coreOut r := by
  rw [execStmt_mono env cs t hfg m (by rw [h]; exact coreOut_ne hr), h]

/-! ## Agreement -/

/-- A target of the `switch` whose promoted type is `k`. -/
def TgtOk (k : IntKind) : Option Tgt → Prop
  | some (.case k' _) => k' = k
  | _ => True

theorem brkN_failed {r : SRes} (h : (brkN r).failed = false) : r.failed = false := by
  rcases r with ⟨o, m⟩ | u | _ <;> first | rfl | (cases o <;> rfl) | cases h

theorem brkN_small {r : SRes} (h : SmallR dm r) : SmallR dm (brkN r) := by
  rcases r with ⟨o, m⟩ | u | _
  · cases o <;> exact h
  · trivial
  · trivial

theorem coreOut_brkN (r : SRes) :
    (match coreOut r with
      | .ok (.brk, m3) => .ok (.normal, m3)
      | r => r) = coreOut (brkN r) := by
  rcases r with ⟨o, m⟩ | u | _
  · cases o <;> rfl
  · rfl
  · rfl

/-- The core statement `cs` and the statement `st`, in the body of a
`switch` of promoted type `k`: the core gives each result that completes
of `st` from a small memory, from its beginning or from a label of the
`switch`; it has the labels `st` has, and its `case` labels are values
of type `k`; and it passes no `goto` on. -/
structure AgreeL (dm : DataModel) (σ : PEnv) (k : IntKind) (ctx : Ctx Stmt) (env : C.Env)
    (cs : Stmt) (st : Ast.Stmt) : Prop where
  fwd : ∀ m t r, Small dm m → LExec dm σ m st t r → TgtOk k t → r.failed = false →
    SmallR dm r ∧ ∃ f, execStmt ctx env f cs (t.map Tgt.core) m = coreOut r
  tame : ∀ f t m, Tame (execStmt ctx env f cs t m)
  lab : ∀ t, TgtOk k (some t) → cs.hasLabel t.core = hasL dm t st
  caseIn : ∀ v, cs.hasLabel (.caseOf v) = true → dm.inRange k v

/-- `AgreeL` for block items. -/
structure AgreeLI (dm : DataModel) (σ : PEnv) (k : IntKind) (ctx : Ctx Stmt) (env : C.Env)
    (cs : Stmt) (items : List Ast.BlockItem) : Prop where
  fwd : ∀ m t r, Small dm m → LItems dm σ m items t r → TgtOk k t → r.failed = false →
    SmallR dm r ∧ ∃ f, execStmt ctx env f cs (t.map Tgt.core) m = coreOut r
  tame : ∀ f t m, Tame (execStmt ctx env f cs t m)
  lab : ∀ t, TgtOk k (some t) → cs.hasLabel t.core = hasLI dm t items
  caseIn : ∀ v, cs.hasLabel (.caseOf v) = true → dm.inRange k v

theorem AgreeL.fwdN {k : IntKind} {cs : Stmt} {st : Ast.Stmt} (h : AgreeL dm σ k ctx env cs st)
    {m : Mem} {r : SRes} (hm : Small dm m) (hr : LExec dm σ m st none r) (hf : r.failed = false) :
    SmallR dm r ∧ ∃ f, execStmt ctx env f cs none m = coreOut r :=
  h.fwd m none r hm hr trivial hf

theorem AgreeL.fwdS {k : IntKind} {cs : Stmt} {st : Ast.Stmt} (h : AgreeL dm σ k ctx env cs st)
    {m : Mem} {g : Tgt} {r : SRes} (hm : Small dm m) (hr : LExec dm σ m st (some g) r)
    (hk : TgtOk k (some g)) (hf : r.failed = false) :
    SmallR dm r ∧ ∃ f, execStmt ctx env f cs (some g.core) m = coreOut r :=
  h.fwd m (some g) r hm hr hk hf

theorem tgt_core_ne_named (t : Tgt) (l : Ident) : (Label.named l == t.core) = false := by
  cases t <;> rfl

theorem agreeL_null {k : IntKind} : AgreeL dm σ k ctx env .skip (.expr none) where
  fwd m t r hm hr _ _ := by cases hr; exact ⟨hm, 1, exec_skip 0 m⟩
  tame := skip_tame
  lab _ _ := rfl
  caseIn _ h := by cases h

theorem agreeL_break {k : IntKind} : AgreeL dm σ k ctx env .break .break where
  fwd m t r hm hr _ _ := by cases hr; exact ⟨hm, 1, exec_break 0 m⟩
  tame f t m := by
    cases t with
    | none => exact (agreeP_break (dm := dm) (σ := σ) (ctx := ctx) (env := env)).tame f m
    | some l => exact tame_noLabel _ (.inr (.inl rfl)) f l m
  lab _ _ := rfl
  caseIn _ h := by cases h

theorem agreeL_continue {k : IntKind} : AgreeL dm σ k ctx env .continue .continue where
  fwd m t r hm hr _ _ := by cases hr; exact ⟨hm, 1, exec_continue 0 m⟩
  tame f t m := by
    cases t with
    | none => exact (agreeP_continue (dm := dm) (σ := σ) (ctx := ctx) (env := env)).tame f m
    | some l => exact tame_noLabel _ (.inr (.inr (.inl rfl))) f l m
  lab _ _ := rfl
  caseIn _ h := by cases h

theorem agreeL_expr {k : IntKind} {ce : Expr} {e : Ast.Expr}
    (hs : StepP dm σ ctx env (some ce) (some e)) :
    AgreeL dm σ k ctx env (.expr ce) (.expr (some e)) where
  fwd m t r hm hr _ hf := by
    obtain ⟨N, hN⟩ := hs
    cases hr with
    | expr he =>
      obtain ⟨hsm, hc⟩ := hN N (Nat.le_refl _) m hm _ he
      exact ⟨hsm, N + 1, by rw [Option.map_none, exec_expr', hc]; rfl⟩
    | exprErr he => rw [ofErr_failed] at hf; cases hf
  tame f t m := by
    cases t with
    | none => exact (agreeP_expr (dm := dm) (σ := σ) hs).tame f m
    | some l => exact tame_noLabel _ (.inr (.inr (.inr ⟨_, rfl⟩))) f l m
  lab _ _ := rfl
  caseIn _ h := by cases h

theorem agreeL_ifElse {k : IntKind} {ce : Expr} {c : Ast.Expr} {ct cf : Stmt} {t e : Ast.Stmt}
    (hc : CondP dm σ ctx env (some ce) (some c))
    (ht : AgreeL dm σ k ctx env ct t) (he : AgreeL dm σ k ctx env cf e) :
    AgreeL dm σ k ctx env (.ite ce ct cf) (.ifElse c t e) where
  fwd m g r hm hr hk hf := by
    obtain ⟨N, hN⟩ := id hc
    cases hr with
    | ifElseT hv hx h =>
      obtain ⟨hsm, -⟩ := hN N (Nat.le_refl _) m hm _ _ hv
      obtain ⟨hr, g, hg⟩ := ht.fwd _ none r hsm h trivial hf
      obtain ⟨-, hcc⟩ := hN (max N g) (Nat.le_max_left _ _) m hm _ _ hv
      refine ⟨hr, max N g + 1, ?_⟩
      rw [Option.map_none, exec_ite' _ _ _ _ _ (ht.tame _ none) (he.tame _ none), hcc]
      simp only [show (_ != (0 : Int)) = true by simpa using hx, ↓reduceIte]
      exact exec_upT hg (ne_unseq hf) (Nat.le_max_right _ _)
    | ifElseF hv h =>
      obtain ⟨hsm, -⟩ := hN N (Nat.le_refl _) m hm _ _ hv
      obtain ⟨hr, g, hg⟩ := he.fwd _ none r hsm h trivial hf
      obtain ⟨-, hcc⟩ := hN (max N g) (Nat.le_max_left _ _) m hm _ _ hv
      refine ⟨hr, max N g + 1, ?_⟩
      rw [Option.map_none, exec_ite' _ _ _ _ _ (ht.tame _ none) (he.tame _ none), hcc]
      exact exec_upT hg (ne_unseq hf) (Nat.le_max_right _ _)
    | ifElseErr hv => rw [ofErr_failed] at hf; cases hf
    | @ifElseL1 _ _ _ _ g' _ hl h =>
      obtain ⟨hr, g, hg⟩ := ht.fwd _ _ r hm h hk hf
      refine ⟨hr, g + 1, ?_⟩
      have hl' : ct.hasLabel g'.core = true := (ht.lab g' hk).trans hl
      rw [Option.map_some, exec_iteL _ _ _ _ _ _ (by rw [hl']; exact ht.tame _ _ _), hl']
      exact hg
    | @ifElseL2 _ _ _ _ g' _ hl h =>
      obtain ⟨hr, g, hg⟩ := he.fwd _ _ r hm h hk hf
      refine ⟨hr, g + 1, ?_⟩
      have hl' : ct.hasLabel g'.core = false := (ht.lab g' hk).trans hl
      rw [Option.map_some, exec_iteL _ _ _ _ _ _ (by rw [hl']; exact he.tame _ _ _), hl']
      exact hg
  tame f t m := by
    cases f with
    | zero => exact tame_zeroT _ _ _
    | succ g =>
      cases t with
      | none =>
        rw [exec_ite' _ _ _ _ _ (ht.tame _ none) (he.tame _ none)]
        rcases ccond ctx env g (some ce) m with x | ⟨b, m1⟩
        · exact tame_error _
        · cases b
          · exact he.tame g none m1
          · exact ht.tame g none m1
      | some l =>
        rw [exec_iteL _ _ _ _ _ _ (by split <;> first | exact ht.tame _ _ _ | exact he.tame _ _ _)]
        split
        · exact ht.tame _ _ _
        · exact he.tame _ _ _
  lab g hk := by simp [Stmt.hasLabel, hasL, ht.lab g hk, he.lab g hk]
  caseIn v h := by
    simp only [Stmt.hasLabel, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ht.caseIn v h
    · exact he.caseIn v h

theorem agreeL_ifThen {k : IntKind} {ce : Expr} {c : Ast.Expr} {ct : Stmt} {t : Ast.Stmt}
    (hc : CondP dm σ ctx env (some ce) (some c)) (ht : AgreeL dm σ k ctx env ct t) :
    AgreeL dm σ k ctx env (.ite ce ct .skip) (.ifThen c t) where
  fwd m g r hm hr hk hf := by
    obtain ⟨N, hN⟩ := id hc
    cases hr with
    | ifThenT hv hx h =>
      obtain ⟨hsm, -⟩ := hN N (Nat.le_refl _) m hm _ _ hv
      obtain ⟨hr, g, hg⟩ := ht.fwd _ none r hsm h trivial hf
      obtain ⟨-, hcc⟩ := hN (max N g) (Nat.le_max_left _ _) m hm _ _ hv
      refine ⟨hr, max N g + 1, ?_⟩
      rw [Option.map_none, exec_ite' _ _ _ _ _ (ht.tame _ none) (skip_tame _ none), hcc]
      simp only [show (_ != (0 : Int)) = true by simpa using hx, ↓reduceIte]
      exact exec_upT hg (ne_unseq hf) (Nat.le_max_right _ _)
    | ifThenF hv =>
      obtain ⟨hsm, -⟩ := hN N (Nat.le_refl _) m hm _ _ hv
      refine ⟨hsm, N + 1 + 1, ?_⟩
      rw [Option.map_none, exec_ite' _ _ _ _ _ (ht.tame _ none) (skip_tame _ none),
        hN (N + 1) (by omega) m hm _ _ hv |>.2]
      exact exec_skip _ _
    | ifThenErr hv => rw [ofErr_failed] at hf; cases hf
    | @ifThenL _ _ _ g' _ hl h =>
      obtain ⟨hr, g, hg⟩ := ht.fwd _ _ r hm h hk hf
      refine ⟨hr, g + 1, ?_⟩
      have hl' : ct.hasLabel g'.core = true := (ht.lab g' hk).trans hl
      rw [Option.map_some, exec_iteL _ _ _ _ _ _ (by rw [hl']; exact ht.tame _ _ _), hl']
      exact hg
  tame f t m := by
    cases f with
    | zero => exact tame_zeroT _ _ _
    | succ g =>
      cases t with
      | none =>
        rw [exec_ite' _ _ _ _ _ (ht.tame _ none) (skip_tame _ none)]
        rcases ccond ctx env g (some ce) m with x | ⟨b, m1⟩
        · exact tame_error _
        · cases b
          · exact skip_tame g none m1
          · exact ht.tame g none m1
      | some l =>
        rw [exec_iteL _ _ _ _ _ _ (by split <;> first | exact ht.tame _ _ _ | exact skip_tame _ _ _)]
        split
        · exact ht.tame _ _ _
        · exact skip_tame _ _ _
  lab g hk := by simp [Stmt.hasLabel, hasL, ht.lab g hk]
  caseIn v h := by
    simp only [Stmt.hasLabel, Bool.or_false] at h
    exact ht.caseIn v h

theorem agreeL_block {k : IntKind} {cs : Stmt} {items : List Ast.BlockItem}
    (h : AgreeLI dm σ k ctx env cs items) :
    AgreeL dm σ k ctx env cs (.compound items) where
  fwd m t r hm hr hk hf := by
    cases hr with
    | block h' => exact h.fwd m none r hm h' hk hf
    | blockL h' => exact h.fwd m _ r hm h' hk hf
  tame := h.tame
  lab t hk := h.lab t hk
  caseIn := h.caseIn

theorem agreeL_items_nil {k : IntKind} : AgreeLI dm σ k ctx env .skip [] where
  fwd m t r hm hr _ _ := by cases hr; exact ⟨hm, 1, exec_skip 0 m⟩
  tame := skip_tame
  lab _ _ := rfl
  caseIn _ h := by cases h

theorem agreeL_items_one {k : IntKind} {cs : Stmt} {l : Nat} {st : Ast.Stmt}
    (h : AgreeL dm σ k ctx env cs st) :
    AgreeLI dm σ k ctx env cs [.stmt l st] where
  fwd m t r hm hr hk hf := by
    cases hr with
    | next h1 h2 => cases h2; exact h.fwd m _ _ hm h1 hk hf
    | stop h1 _ => exact h.fwd m _ r hm h1 hk hf
    | nextL _ h1 h2 => cases h2; exact h.fwd m _ _ hm h1 hk hf
    | stopL _ h1 _ => exact h.fwd m _ r hm h1 hk hf
    | skipL _ h2 => cases h2
  tame := h.tame
  lab t hk := by simp [hasLI, h.lab t hk]
  caseIn := h.caseIn

theorem agreeL_items_cons {k : IntKind} {cs cr : Stmt} {l : Nat} {st : Ast.Stmt}
    {rest : List Ast.BlockItem}
    (h1 : AgreeL dm σ k ctx env cs st) (h2 : AgreeLI dm σ k ctx env cr rest) :
    AgreeLI dm σ k ctx env (.seq cs cr) (.stmt l st :: rest) where
  fwd m t r hm hr hk hf := by
    cases hr with
    | next ha hb =>
      obtain ⟨hs1, g1, e1⟩ := h1.fwd m none _ hm ha trivial rfl
      simp only [Option.map_none] at e1
      obtain ⟨hr, g2, e2⟩ := h2.fwd _ none r hs1 hb trivial hf
      refine ⟨hr, max g1 g2 + 1, ?_⟩
      rw [Option.map_none, exec_seq _ _ _ _ (h1.tame _ _ _) (h2.tame _ none),
        exec_upT e1 (by intro h; cases h) (Nat.le_max_left _ _)]
      exact exec_upT e2 (ne_unseq hf) (Nat.le_max_right _ _)
    | stop ha hne =>
      obtain ⟨hr, g1, e1⟩ := h1.fwd m none _ hm ha trivial hf
      refine ⟨hr, g1 + 1, ?_⟩
      simp only [Option.map_none] at e1
      rw [Option.map_none, exec_seq _ _ _ _ (h1.tame _ _ _) (h2.tame _ none), e1]
      rcases r with ⟨o, m'⟩ | u | _
      · cases o with
        | normal => exact absurd rfl (hne m')
        | _ => rfl
      · rfl
      · cases hf
    | @nextL _ _ _ _ g _ _ hl ha hb =>
      obtain ⟨hs1, g1, e1⟩ := h1.fwd m _ _ hm ha hk rfl
      simp only [Option.map_some] at e1
      obtain ⟨hr, g2, e2⟩ := h2.fwd _ none r hs1 hb trivial hf
      refine ⟨hr, max g1 g2 + 1, ?_⟩
      have hl' : cs.hasLabel g.core = true := (h1.lab g hk).trans hl
      rw [Option.map_some, exec_seqL _ _ _ _ _ (h1.tame _ _ _) (h2.tame _ none) (h2.tame _ _ _),
        hl']
      simp only [↓reduceIte]
      rw [exec_upT e1 (by intro h; cases h) (Nat.le_max_left _ _)]
      exact exec_upT e2 (ne_unseq hf) (Nat.le_max_right _ _)
    | @stopL _ _ _ _ g _ hl ha hne =>
      obtain ⟨hr, g1, e1⟩ := h1.fwd m _ _ hm ha hk hf
      refine ⟨hr, g1 + 1, ?_⟩
      have hl' : cs.hasLabel g.core = true := (h1.lab g hk).trans hl
      rw [Option.map_some, exec_seqL _ _ _ _ _ (h1.tame _ _ _) (h2.tame _ none) (h2.tame _ _ _),
        hl']
      simp only [↓reduceIte]
      simp only [Option.map_some] at e1
      rw [e1]
      rcases r with ⟨o, m'⟩ | u | _
      · cases o with
        | normal => exact absurd rfl (hne m')
        | _ => rfl
      · rfl
      · cases hf
    | @skipL _ _ _ _ g _ hl hb =>
      obtain ⟨hr, g2, e2⟩ := h2.fwd _ _ r hm hb hk hf
      refine ⟨hr, g2 + 1, ?_⟩
      have hl' : cs.hasLabel g.core = false := (h1.lab g hk).trans hl
      rw [Option.map_some, exec_seqL _ _ _ _ _ (h1.tame _ _ _) (h2.tame _ none) (h2.tame _ _ _),
        hl']
      exact e2
  tame f t m := by
    cases f with
    | zero => exact tame_zeroT _ _ _
    | succ g =>
      cases t with
      | none =>
        rw [exec_seq _ _ _ _ (h1.tame _ _ _) (h2.tame _ none)]
        have t1 := h1.tame g none m
        rcases hx : execStmt ctx env g cs none m with e | ⟨o, m'⟩
        · exact tame_error _
        · rw [hx] at t1
          cases o with
          | normal => exact h2.tame g none m'
          | _ => exact t1
      | some l =>
        rw [exec_seqL _ _ _ _ _ (h1.tame _ _ _) (h2.tame _ none) (h2.tame _ _ _)]
        split
        · have t1 := h1.tame g (some l) m
          rcases hx : execStmt ctx env g cs (some l) m with e | ⟨o, m'⟩
          · exact tame_error _
          · rw [hx] at t1
            cases o with
            | normal => exact h2.tame g none m'
            | _ => exact t1
        · exact h2.tame _ _ _
  lab t hk := by simp [Stmt.hasLabel, hasLI, h1.lab t hk, h2.lab t hk]
  caseIn v h := by
    simp only [Stmt.hasLabel, Bool.or_eq_true] at h
    rcases h with h | h
    · exact h1.caseIn v h
    · exact h2.caseIn v h

/-! ## Labels -/

theorem agreeL_labeled {k : IntKind} {l : Ident} {cs : Stmt} {st : Ast.Stmt}
    (h : AgreeL dm σ k ctx env cs st) :
    AgreeL dm σ k ctx env (.labeled (.named l) cs) (.labeled l st) where
  fwd m t r hm hr hk hf := by
    cases hr with
    | labeled h' =>
      obtain ⟨hr, g, hg⟩ := h.fwd m none r hm h' trivial hf
      exact ⟨hr, g + 1, by rw [Option.map_none, exec_labeled _ _ _ _ _ (h.tame _ _ _)]; exact hg⟩
    | labeledL h' =>
      obtain ⟨hr, g, hg⟩ := h.fwd m _ r hm h' hk hf
      refine ⟨hr, g + 1, ?_⟩
      rw [Option.map_some, exec_labeled _ _ _ _ _ (h.tame _ _ _)]
      simp only [tgt_core_ne_named, Bool.false_eq_true, ↓reduceIte]
      exact hg
  tame f t m := by
    cases f with
    | zero => exact tame_zeroT _ _ _
    | succ g => rw [exec_labeled _ _ _ _ _ (h.tame _ _ _)]; exact h.tame _ _ _
  lab t hk := by simp [Stmt.hasLabel, hasL, h.lab t hk]; cases t <;> simp [Tgt.core]
  caseIn v hv := by
    simp only [Stmt.hasLabel, Bool.or_eq_true] at hv
    rcases hv with hv | hv
    · simp at hv
    · exact h.caseIn v hv

theorem hit_eq {k : IntKind} {e : Ast.Expr} {w : Int} (hw : caseVal dm e = some w) {g : Tgt}
    (hk : TgtOk k (some g)) : (Label.caseOf (dm.convert k w) == g.core) = hitCase dm e g := by
  cases g with
  | case k' v =>
    simp only [TgtOk] at hk
    subst hk
    simp only [hitCase, hw, Tgt.core, Option.any_some]
    cases h : (dm.convert k' w == v)
    · simp only [beq_eq_false_iff_ne, ne_eq, Label.caseOf.injEq] at h ⊢; exact h
    · simp only [beq_iff_eq, Label.caseOf.injEq] at h ⊢; exact h
  | dflt => rfl

theorem agreeL_case {k : IntKind} {e : Ast.Expr} {w : Int} {cs : Stmt} {st : Ast.Stmt}
    (hw : caseVal dm e = some w) (hin : dm.inRange k (dm.convert k w))
    (h : AgreeL dm σ k ctx env cs st) :
    AgreeL dm σ k ctx env (.labeled (.caseOf (dm.convert k w)) cs) (.case e st) where
  fwd m t r hm hr hk hf := by
    cases hr with
    | case h' =>
      obtain ⟨hr, g, hg⟩ := h.fwd m none r hm h' trivial hf
      exact ⟨hr, g + 1, by rw [Option.map_none, exec_labeled _ _ _ _ _ (h.tame _ _ _)]; exact hg⟩
    | @caseHit _ _ _ g _ hh h' =>
      obtain ⟨hr, f, hg⟩ := h.fwd m none r hm h' trivial hf
      refine ⟨hr, f + 1, ?_⟩
      rw [Option.map_some, exec_labeled _ _ _ _ _ (h.tame _ _ _)]
      simp only [hit_eq hw hk, hh, ↓reduceIte]
      exact hg
    | @caseL _ _ _ g _ hh h' =>
      obtain ⟨hr, f, hg⟩ := h.fwd m _ r hm h' hk hf
      refine ⟨hr, f + 1, ?_⟩
      rw [Option.map_some, exec_labeled _ _ _ _ _ (h.tame _ _ _)]
      simp only [hit_eq hw hk, hh, Bool.false_eq_true, ↓reduceIte]
      exact hg
  tame f t m := by
    cases f with
    | zero => exact tame_zeroT _ _ _
    | succ g => rw [exec_labeled _ _ _ _ _ (h.tame _ _ _)]; exact h.tame _ _ _
  lab t hk := by simp only [Stmt.hasLabel, hasL, hit_eq hw hk, h.lab t hk]
  caseIn v hv := by
    simp only [Stmt.hasLabel, Bool.or_eq_true, beq_iff_eq, Label.caseOf.injEq] at hv
    rcases hv with rfl | hv
    · exact hin
    · exact h.caseIn v hv

theorem dflt_eq (g : Tgt) : (Label.defaultCase == g.core) = (g == .dflt) := by
  cases g <;> rfl

theorem agreeL_default {k : IntKind} {cs : Stmt} {st : Ast.Stmt}
    (h : AgreeL dm σ k ctx env cs st) :
    AgreeL dm σ k ctx env (.labeled .defaultCase cs) (.default st) where
  fwd m t r hm hr hk hf := by
    cases hr with
    | default h' =>
      obtain ⟨hr, g, hg⟩ := h.fwd m none r hm h' trivial hf
      exact ⟨hr, g + 1, by rw [Option.map_none, exec_labeled _ _ _ _ _ (h.tame _ _ _)]; exact hg⟩
    | defaultHit h' =>
      obtain ⟨hr, f, hg⟩ := h.fwd m none r hm h' trivial hf
      exact ⟨hr, f + 1, by rw [Option.map_some, exec_labeled _ _ _ _ _ (h.tame _ _ _)]; exact hg⟩
    | @defaultL _ _ g _ hne h' =>
      obtain ⟨hr, f, hg⟩ := h.fwd m _ r hm h' hk hf
      refine ⟨hr, f + 1, ?_⟩
      rw [Option.map_some, exec_labeled _ _ _ _ _ (h.tame _ _ _)]
      simp only [dflt_eq, beq_iff_eq, hne, ↓reduceIte]
      exact hg
  tame f t m := by
    cases f with
    | zero => exact tame_zeroT _ _ _
    | succ g => rw [exec_labeled _ _ _ _ _ (h.tame _ _ _)]; exact h.tame _ _ _
  lab t hk := by simp only [Stmt.hasLabel, hasL, dflt_eq, h.lab t hk]
  caseIn v hv := by
    simp only [Stmt.hasLabel, Bool.or_eq_true] at hv
    rcases hv with hv | hv
    · simp at hv
    · exact h.caseIn v hv

/-! ## Loops -/

set_option maxHeartbeats 1000000 in
theorem while_fwdL {k : IntKind} {ce : Expr} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondP dm σ ctx env (some ce) (some c)) (hb : AgreeL dm σ k ctx env cb b) :
    ∀ {m st t r}, LExec dm σ m st t r → st = .while c b → t = none → Small dm m →
      r.failed = false → SmallR dm r ∧ ∃ f, execStmt ctx env f (.while ce cb) none m = coreOut r
  | m, _, _, _, .whileF hv, rfl, rfl => fun hm _ => by
    obtain ⟨N, hN⟩ := hc
    obtain ⟨hsm, hcc⟩ := hN N (Nat.le_refl _) m hm _ _ hv
    refine ⟨hsm, N + 1, ?_⟩
    rw [exec_while' _ _ _ _ (hb.tame _ none) (while_tame (fun f m => hb.tame f none m) _), hcc]
    rfl
  | m, _, _, _, .whileErr hv, rfl, rfl => fun _ hf => by rw [ofErr_failed] at hf; cases hf
  | m, _, _, _, .whileBrk (x := x) hv hx hbody, rfl, rfl => fun hm _ => by
    obtain ⟨N, hN⟩ := hc
    obtain ⟨hsm, -⟩ := hN N (Nat.le_refl _) m hm _ _ hv
    obtain ⟨hr, g, hg⟩ := hb.fwdN hsm hbody rfl
    obtain ⟨-, hcc⟩ := hN (max N g) (Nat.le_max_left _ _) m hm _ _ hv
    refine ⟨hr, max N g + 1, ?_⟩
    rw [exec_while' _ _ _ _ (hb.tame _ none) (while_tame (fun f m => hb.tame f none m) _), hcc]
    simp only [show (x != 0) = true by simpa using hx]
    rw [exec_upT hg (by intro h; cases h) (Nat.le_max_right _ _)]
    rfl
  | m, _, _, r, .whileBodyErr _ _ _ hfl, rfl, rfl => fun _ hf => by rw [hfl] at hf; cases hf
  | m, _, _, r, .whileNext (x := x) (o := o) hv hx hbody ho hrest, rfl, rfl => fun hm hf => by
    obtain ⟨N, hN⟩ := id hc
    obtain ⟨hsm, -⟩ := hN N (Nat.le_refl _) m hm _ _ hv
    obtain ⟨hs2, g, hg⟩ := hb.fwdN hsm hbody rfl
    obtain ⟨hr, w, hw⟩ := while_fwdL hc hb hrest rfl rfl hs2 hf
    obtain ⟨-, hcc⟩ := hN (max N (max g w)) (by omega) m hm _ _ hv
    refine ⟨hr, max N (max g w) + 1, ?_⟩
    rw [exec_while' _ _ _ _ (hb.tame _ none) (while_tame (fun f m => hb.tame f none m) _), hcc]
    simp only [show (x != 0) = true by simpa using hx]
    rw [exec_upT hg (by intro h; cases h) (by omega)]
    cases o with
    | normal => exact exec_upT hw (ne_unseq hf) (by omega)
    | cont => exact exec_upT hw (ne_unseq hf) (by omega)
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
  | _, _, _, _, .block _, h1, h2
  | _, _, _, _, .labeled _, h1, h2
  | _, _, _, _, .case _, h1, h2
  | _, _, _, _, .default _, h1, h2
  | _, _, _, _, .switchErr _, h1, h2
  | _, _, _, _, .switchNone _ _ _ _, h1, h2
  | _, _, _, _, .switchCase _ _ _ _, h1, h2
  | _, _, _, _, .switchDflt _ _ _ _ _, h1, h2
  | _, _, _, _, .labeledL _, h1, h2
  | _, _, _, _, .caseHit _ _, h1, h2
  | _, _, _, _, .caseL _ _, h1, h2
  | _, _, _, _, .defaultHit _, h1, h2
  | _, _, _, _, .defaultL _ _, h1, h2
  | _, _, _, _, .blockL _, h1, h2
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
    AgreeL dm σ k ctx env (.while ce cb) (.while c b) where
  fwd m t r hm hr hk hf := by
    cases t with
    | none => exact while_fwdL hc hb hr rfl rfl hm hf
    | some g =>
      have hw := while_tame (ce := ce) (fun f m => hb.tame f none m)
      cases hr with
      | whileLBrk h =>
        obtain ⟨hr, f, hg⟩ := hb.fwdS hm h hk rfl
        refine ⟨hr, f + 1, ?_⟩
        simp only [Option.map_some]
        rw [exec_whileL _ _ _ _ _ (hb.tame _ _ _) (hw _), hg]
        rfl
      | whileLErr _ hfl => rw [hfl] at hf; cases hf
      | @whileLNext _ _ _ _ o _ _ h ho hrest =>
        obtain ⟨hs2, g1, hg⟩ := hb.fwdS hm h hk rfl
        obtain ⟨hr, w, hw'⟩ := while_fwdL hc hb hrest rfl rfl hs2 hf
        refine ⟨hr, max g1 w + 1, ?_⟩
        simp only [Option.map_some]
        rw [exec_whileL _ _ _ _ _ (hb.tame _ _ _) (hw _),
          exec_upT hg (by intro h; cases h) (Nat.le_max_left _ _)]
        cases o with
        | normal => exact exec_upT hw' (ne_unseq hf) (Nat.le_max_right _ _)
        | cont => exact exec_upT hw' (ne_unseq hf) (Nat.le_max_right _ _)
        | brk => exact absurd rfl ho
  tame f t m := by
    have hw := while_tame (ce := ce) (fun f m => hb.tame f none m)
    cases t with
    | none => exact hw f m
    | some l =>
      cases f with
      | zero => exact tame_zeroT _ _ _
      | succ g =>
        rw [exec_whileL _ _ _ _ _ (hb.tame _ _ _) (hw _)]
        have hbt := hb.tame g (some l) m
        rcases hx : execStmt ctx env g cb (some l) m with e | ⟨o, m2⟩
        · exact tame_error _
        · rw [hx] at hbt
          cases o with
          | normal | cont => exact hw g m2
          | brk => intro l m h; cases h
          | _ => exact hbt
  lab t hk := by simp only [Stmt.hasLabel, hasL, hb.lab t hk]
  caseIn v hv := by simp only [Stmt.hasLabel] at hv; exact hb.caseIn v hv

set_option maxHeartbeats 1000000 in
theorem do_fwdL {k : IntKind} {ce : Expr} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondP dm σ ctx env (some ce) (some c)) (hb : AgreeL dm σ k ctx env cb b) :
    ∀ {m st t r}, LExec dm σ m st t r → st = .doWhile b c → t = none → Small dm m →
      r.failed = false → SmallR dm r ∧ ∃ f, execStmt ctx env f (.doWhile cb ce) none m = coreOut r
  | m, _, _, _, .doBrk hbody, rfl, rfl => fun hm _ => by
    obtain ⟨hr, g, hg⟩ := hb.fwdN hm hbody rfl
    refine ⟨hr, g + 1, ?_⟩
    rw [exec_do _ _ _ _ (hb.tame _ _ _) (do_tame (fun f m => hb.tame f none m) _), hg]
    rfl
  | m, _, _, r, .doBodyErr _ hfl, rfl, rfl => fun _ hf => by rw [hfl] at hf; cases hf
  | m, _, _, _, .doF (o := o) (m' := m') hbody ho hv, rfl, rfl => fun hm _ => by
    obtain ⟨hs1, g, hg⟩ := hb.fwdN hm hbody rfl
    obtain ⟨N, hN⟩ := hc
    obtain ⟨hsm, hcc⟩ := hN (max g N) (Nat.le_max_right _ _) m' hs1 _ _ hv
    refine ⟨hsm, max g N + 1, ?_⟩
    rw [exec_do _ _ _ _ (hb.tame _ _ _) (do_tame (fun f m => hb.tame f none m) _),
      exec_upT hg (by intro h; cases h) (Nat.le_max_left _ _)]
    cases o with
    | normal | cont =>
      simp only [coreOut, doNext]
      rw [hcc]
      rfl
    | brk => exact absurd rfl ho
  | m, _, _, _, .doCondErr _ _ _, rfl, rfl => fun _ hf => by rw [ofErr_failed] at hf; cases hf
  | m, _, _, r, .doNext (o := o) (m' := m') (x := x) hbody ho hv hx hrest, rfl, rfl => fun hm hf => by
    obtain ⟨hs1, g, hg⟩ := hb.fwdN hm hbody rfl
    obtain ⟨N, hN⟩ := id hc
    obtain ⟨hs2, -⟩ := hN N (Nat.le_refl _) m' hs1 _ _ hv
    obtain ⟨hr, w, hw⟩ := do_fwdL hc hb hrest rfl rfl hs2 hf
    obtain ⟨-, hcc⟩ := hN (max g (max N w)) (by omega) m' hs1 _ _ hv
    refine ⟨hr, max g (max N w) + 1, ?_⟩
    rw [exec_do _ _ _ _ (hb.tame _ _ _) (do_tame (fun f m => hb.tame f none m) _),
      exec_upT hg (by intro h; cases h) (by omega)]
    cases o with
    | normal | cont =>
      simp only [coreOut, doNext]
      rw [hcc]
      simp only [show (x != 0) = true by simpa using hx]
      exact exec_upT hw (ne_unseq hf) (by omega)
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
  | _, _, _, _, .block _, h1, h2
  | _, _, _, _, .labeled _, h1, h2
  | _, _, _, _, .case _, h1, h2
  | _, _, _, _, .default _, h1, h2
  | _, _, _, _, .switchErr _, h1, h2
  | _, _, _, _, .switchNone _ _ _ _, h1, h2
  | _, _, _, _, .switchCase _ _ _ _, h1, h2
  | _, _, _, _, .switchDflt _ _ _ _ _, h1, h2
  | _, _, _, _, .labeledL _, h1, h2
  | _, _, _, _, .caseHit _ _, h1, h2
  | _, _, _, _, .caseL _ _, h1, h2
  | _, _, _, _, .defaultHit _, h1, h2
  | _, _, _, _, .defaultL _ _, h1, h2
  | _, _, _, _, .blockL _, h1, h2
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

theorem agreeL_do {k : IntKind} {ce : Expr} {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt}
    (hc : CondP dm σ ctx env (some ce) (some c)) (hb : AgreeL dm σ k ctx env cb b) :
    AgreeL dm σ k ctx env (.doWhile cb ce) (.doWhile b c) where
  fwd m t r hm hr hk hf := by
    have hd := do_tame (ce := ce) (fun f m => hb.tame f none m)
    cases t with
    | none => exact do_fwdL hc hb hr rfl rfl hm hf
    | some g =>
      cases hr with
      | doLBrk h =>
        obtain ⟨hr, f, hg⟩ := hb.fwdS hm h hk rfl
        refine ⟨hr, f + 1, ?_⟩
        simp only [Option.map_some]
        rw [exec_doT _ _ _ _ _ (hb.tame _ _ _) (hd _), hg]
        rfl
      | doLErr _ hfl => rw [hfl] at hf; cases hf
      | @doLF _ _ _ _ o m' _ h ho hv =>
        obtain ⟨hs1, g1, hg⟩ := hb.fwdS hm h hk rfl
        obtain ⟨N, hN⟩ := hc
        obtain ⟨hsm, hcc⟩ := hN (max g1 N) (Nat.le_max_right _ _) m' hs1 _ _ hv
        refine ⟨hsm, max g1 N + 1, ?_⟩
        simp only [Option.map_some]
        rw [exec_doT _ _ _ _ _ (hb.tame _ _ _) (hd _),
          exec_upT hg (by intro h; cases h) (Nat.le_max_left _ _)]
        cases o with
        | normal | cont =>
          simp only [coreOut, doNext]
          rw [hcc]
          rfl
        | brk => exact absurd rfl ho
      | doLCondErr _ _ _ => rw [ofErr_failed] at hf; cases hf
      | @doLNext _ _ _ _ o m' x _ _ h ho hv hx hrest =>
        obtain ⟨hs1, g1, hg⟩ := hb.fwdS hm h hk rfl
        obtain ⟨N, hN⟩ := id hc
        obtain ⟨hs2, -⟩ := hN N (Nat.le_refl _) m' hs1 _ _ hv
        obtain ⟨hr, w, hw⟩ := do_fwdL hc hb hrest rfl rfl hs2 hf
        obtain ⟨-, hcc⟩ := hN (max g1 (max N w)) (by omega) m' hs1 _ _ hv
        refine ⟨hr, max g1 (max N w) + 1, ?_⟩
        simp only [Option.map_some]
        rw [exec_doT _ _ _ _ _ (hb.tame _ _ _) (hd _),
          exec_upT hg (by intro h; cases h) (by omega)]
        cases o with
        | normal | cont =>
          simp only [coreOut, doNext]
          rw [hcc]
          simp only [show (x != 0) = true by simpa using hx]
          exact exec_upT hw (ne_unseq hf) (by omega)
        | brk => exact absurd rfl ho
  tame f t m := by
    have hd := do_tame (ce := ce) (fun f m => hb.tame f none m)
    cases f with
    | zero => exact tame_zeroT _ _ _
    | succ g =>
      rw [exec_doT _ _ _ _ _ (hb.tame _ _ _) (hd _)]
      have hbt := hb.tame g t m
      rcases hx : execStmt ctx env g cb t m with e | ⟨o, m2⟩
      · exact tame_error _
      · rw [hx] at hbt
        have hn : Tame (doNext ctx env g cb ce m2) := by
          unfold doNext
          rcases ccond ctx env g (some ce) m2 with e | ⟨bb, m3⟩
          · exact tame_error _
          · cases bb
            · intro l m h; cases h
            · exact hd g m3
        cases o with
        | normal | cont => exact hn
        | brk => intro l m h; cases h
        | _ => exact hbt
  lab t hk := by simp only [Stmt.hasLabel, hasL, hb.lab t hk]
  caseIn v hv := by simp only [Stmt.hasLabel] at hv; exact hb.caseIn v hv

set_option maxHeartbeats 1000000 in
theorem for_fwdL {k : IntKind} {oc cs : Option Expr} {c st : Option Ast.Expr} {cb : Stmt}
    {b : Ast.Stmt} (hc : CondP dm σ ctx env oc c) (hs : StepP dm σ ctx env cs st)
    (hb : AgreeL dm σ k ctx env cb b) :
    ∀ {m s t r}, LExec dm σ m s t r → s = .for none c st b → t = none → Small dm m →
      r.failed = false → SmallR dm r ∧ ∃ f, execStmt ctx env f (.for oc cs cb) none m = coreOut r
  | m, _, _, _, .forF hv, rfl, rfl => fun hm _ => by
    obtain ⟨N, hN⟩ := hc
    obtain ⟨hsm, hcc⟩ := hN N (Nat.le_refl _) m hm _ _ hv
    refine ⟨hsm, N + 1, ?_⟩
    rw [exec_for _ _ _ _ _ (hb.tame _ none) (for_tame (fun f m => hb.tame f none m) _), hcc]
    rfl
  | m, _, _, _, .forCondErr hv, rfl, rfl => fun _ hf => by rw [ofErr_failed] at hf; cases hf
  | m, _, _, _, .forBrk (x := x) hv hx hbody, rfl, rfl => fun hm _ => by
    obtain ⟨N, hN⟩ := hc
    obtain ⟨hsm, -⟩ := hN N (Nat.le_refl _) m hm _ _ hv
    obtain ⟨hr, g, hg⟩ := hb.fwdN hsm hbody rfl
    obtain ⟨-, hcc⟩ := hN (max N g) (Nat.le_max_left _ _) m hm _ _ hv
    refine ⟨hr, max N g + 1, ?_⟩
    rw [exec_for _ _ _ _ _ (hb.tame _ none) (for_tame (fun f m => hb.tame f none m) _), hcc]
    simp only [show (x != 0) = true by simpa using hx]
    rw [exec_upT hg (by intro h; cases h) (Nat.le_max_right _ _)]
    rfl
  | m, _, _, r, .forBodyErr _ _ _ hfl, rfl, rfl => fun _ hf => by rw [hfl] at hf; cases hf
  | m, _, _, _, .forStepErr _ _ _ _ _, rfl, rfl => fun _ hf => by
    rw [ofErr_failed] at hf; cases hf
  | m, _, _, r, .forNext (x := x) (o := o) (m' := m') hv hx hbody ho hst hrest, rfl, rfl =>
    fun hm hf => by
    obtain ⟨N, hN⟩ := id hc
    obtain ⟨S, hS⟩ := id hs
    obtain ⟨hsm, -⟩ := hN N (Nat.le_refl _) m hm _ _ hv
    obtain ⟨hs2, g, hg⟩ := hb.fwdN hsm hbody rfl
    obtain ⟨hs3, -⟩ := hS S (Nat.le_refl _) m' hs2 _ hst
    obtain ⟨hr, w, hw⟩ := for_fwdL hc hs hb hrest rfl rfl hs3 hf
    obtain ⟨-, hcc⟩ := hN (max N (max g (max S w))) (by omega) m hm _ _ hv
    obtain ⟨-, hm2⟩ := hS (max N (max g (max S w))) (by omega) m' hs2 _ hst
    refine ⟨hr, max N (max g (max S w)) + 1, ?_⟩
    rw [exec_for _ _ _ _ _ (hb.tame _ none) (for_tame (fun f m => hb.tame f none m) _), hcc]
    simp only [show (x != 0) = true by simpa using hx]
    rw [exec_upT hg (by intro h; cases h) (by omega)]
    cases o with
    | normal | cont =>
      simp only [coreOut, forNext]
      rw [hm2]
      dsimp only
      rw [exec_upT hw (ne_unseq hf) (by omega)]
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
  | _, _, _, _, .block _, h1, h2
  | _, _, _, _, .labeled _, h1, h2
  | _, _, _, _, .case _, h1, h2
  | _, _, _, _, .default _, h1, h2
  | _, _, _, _, .switchErr _, h1, h2
  | _, _, _, _, .switchNone _ _ _ _, h1, h2
  | _, _, _, _, .switchCase _ _ _ _, h1, h2
  | _, _, _, _, .switchDflt _ _ _ _ _, h1, h2
  | _, _, _, _, .labeledL _, h1, h2
  | _, _, _, _, .caseHit _ _, h1, h2
  | _, _, _, _, .caseL _ _, h1, h2
  | _, _, _, _, .defaultHit _, h1, h2
  | _, _, _, _, .defaultL _ _, h1, h2
  | _, _, _, _, .blockL _, h1, h2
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

theorem forNext_tame {f : Nat} {oc cs : Option Expr} {cb : Stmt}
    (ih : ∀ m, Tame (execStmt ctx env f (.for oc cs cb) none m)) (m : Mem) :
    Tame (forNext ctx env f oc cs cb m) := by
  unfold forNext
  rcases cstep ctx env f cs m with e | m3
  · exact tame_error _
  · exact ih m3

theorem agreeL_for_loop {k : IntKind} {oc cs : Option Expr} {c st : Option Ast.Expr} {cb : Stmt}
    {b : Ast.Stmt} (hc : CondP dm σ ctx env oc c) (hs : StepP dm σ ctx env cs st)
    (hb : AgreeL dm σ k ctx env cb b) :
    AgreeL dm σ k ctx env (.for oc cs cb) (.for none c st b) where
  fwd m t r hm hr hk hf := by
    have hft := for_tame (oc := oc) (cs := cs) (fun f m => hb.tame f none m)
    cases t with
    | none => exact for_fwdL hc hs hb hr rfl rfl hm hf
    | some g =>
      cases hr with
      | forLBrk h =>
        obtain ⟨hr, f, hg⟩ := hb.fwdS hm h hk rfl
        refine ⟨hr, f + 1, ?_⟩
        simp only [Option.map_some]
        rw [exec_forL _ _ _ _ _ _ (hb.tame _ _ _) (hft _), hg]
        rfl
      | forLErr _ hfl => rw [hfl] at hf; cases hf
      | forLStepErr _ _ _ => rw [ofErr_failed] at hf; cases hf
      | @forLNext _ _ _ _ _ o m' _ _ h ho hst hrest =>
        obtain ⟨S, hS⟩ := id hs
        obtain ⟨hs2, g1, hg⟩ := hb.fwdS hm h hk rfl
        obtain ⟨hs3, -⟩ := hS S (Nat.le_refl _) m' hs2 _ hst
        obtain ⟨hr, w, hw⟩ := for_fwdL hc hs hb hrest rfl rfl hs3 hf
        obtain ⟨-, hm2⟩ := hS (max g1 (max S w)) (by omega) m' hs2 _ hst
        refine ⟨hr, max g1 (max S w) + 1, ?_⟩
        simp only [Option.map_some]
        rw [exec_forL _ _ _ _ _ _ (hb.tame _ _ _) (hft _),
          exec_upT hg (by intro h; cases h) (by omega)]
        cases o with
        | normal | cont =>
          simp only [coreOut, forNext]
          rw [hm2]
          dsimp only
          rw [exec_upT hw (ne_unseq hf) (by omega)]
          rfl
        | brk => exact absurd rfl ho
  tame f t m := by
    have hft := for_tame (oc := oc) (cs := cs) (fun f m => hb.tame f none m)
    cases t with
    | none => exact hft f m
    | some l =>
      cases f with
      | zero => exact tame_zeroT _ _ _
      | succ g =>
        rw [exec_forL _ _ _ _ _ _ (hb.tame _ _ _) (hft _)]
        have hbt := hb.tame g (some l) m
        rcases hx : execStmt ctx env g cb (some l) m with e | ⟨o, m2⟩
        · exact tame_error _
        · rw [hx] at hbt
          cases o with
          | normal | cont => exact forNext_tame (hft g) m2
          | brk => intro l m h; cases h
          | _ => exact hbt
  lab t hk := by simp only [Stmt.hasLabel, hasL, hb.lab t hk]
  caseIn v hv := by simp only [Stmt.hasLabel] at hv; exact hb.caseIn v hv

/-- A `for` with a first clause: the core gives the clause as an
expression statement before the loop, which a jump into the body skips. -/
theorem agreeL_for_init {k : IntKind} {ie : Expr} {i : Ast.Expr} {cl : Stmt}
    {c st : Option Ast.Expr} {b : Ast.Stmt} (hi : StepP dm σ ctx env (some ie) (some i))
    (hl : AgreeL dm σ k ctx env cl (.for none c st b)) :
    AgreeL dm σ k ctx env (.seq (.expr ie) cl) (.for (some i) c st b) where
  fwd m t r hm hr hk hf := by
    have he := (agreeL_expr (k := k) (dm := dm) (σ := σ) hi).tame
    cases hr with
    | forInit hx h =>
      obtain ⟨N, hN⟩ := id hi
      rename_i m1
      obtain ⟨hs1, hcc⟩ := hN N (Nat.le_refl _) m hm m1 hx
      obtain ⟨hr, g, hg⟩ := hl.fwdN hs1 h hf
      have e1 : execStmt ctx env (N + 1) (.expr ie) none m = coreOut (.ok .normal m1) := by
        rw [exec_expr', hcc]; rfl
      refine ⟨hr, max (N + 1) g + 1, ?_⟩
      rw [Option.map_none, exec_seq _ _ _ _ (he _ _ _) (hl.tame _ none),
        exec_upT e1 (by intro h; cases h) (Nat.le_max_left _ _)]
      exact exec_upT hg (ne_unseq hf) (Nat.le_max_right _ _)
    | forInitErr hx => rw [ofErr_failed] at hf; cases hf
    | forInitL h =>
      obtain ⟨hr, g, hg⟩ := hl.fwdS hm h hk hf
      refine ⟨hr, g + 1, ?_⟩
      rw [Option.map_some, exec_seqL _ _ _ _ _ (he _ _ _) (hl.tame _ none) (hl.tame _ _ _)]
      exact hg
  tame f t m := by
    have he := (agreeL_expr (k := k) (dm := dm) (σ := σ) hi).tame
    cases f with
    | zero => exact tame_zeroT _ _ _
    | succ g =>
      cases t with
      | none =>
        rw [exec_seq _ _ _ _ (he _ _ _) (hl.tame _ none)]
        have t1 := he g none m
        rcases hx : execStmt ctx env g (.expr ie) none m with e | ⟨o, m'⟩
        · exact tame_error _
        · rw [hx] at t1
          cases o with
          | normal => exact hl.tame g none m'
          | _ => exact t1
      | some l =>
        rw [exec_seqL _ _ _ _ _ (he _ _ _) (hl.tame _ none) (hl.tame _ _ _)]
        exact hl.tame _ _ _
  lab t hk := by simp only [Stmt.hasLabel, hasL, Bool.false_or, hl.lab t hk]
  caseIn v hv := by
    simp only [Stmt.hasLabel, Bool.false_or] at hv
    exact hl.caseIn v hv

/-! ## `switch` -/

theorem pcval_int {ce : Expr} {k0 : IntKind} {c : Ast.Expr}
    (hq : QR dm ctx env ce (.int k0) (fun m => qval dm σ m c)) {m m1 : Mem} {x : Int}
    (hm : Small dm m) (h : pcval dm σ m c = .ok (x, m1)) :
    ∃ fp, qval dm σ m c = .ok (.int x, m1, fp) := by
  obtain ⟨N, hN⟩ := hq
  unfold pcval at h
  obtain ⟨⟨v, m2, fp⟩, h1, h⟩ := qbind_ok.1 h
  obtain ⟨hfit, -, -⟩ := hN N (Nat.le_refl _) m hm v m2 fp h1
  obtain ⟨y, rfl, -⟩ := hfit.int
  simp only [SV.toInt, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨fp, h1⟩

theorem switchTarget_eq {k : IntKind} {b : Stmt} (h : ∀ v, b.hasLabel (.caseOf v) = true → dm.inRange k v)
    (x : Int) (m : Mem) :
    switchTarget dm b (.int k x) m = .ok (if b.hasLabel (.caseOf x) then some (.caseOf x)
      else if b.hasLabel .defaultCase then some .defaultCase else none, m) := by
  have hall : (b.caseLabels.all fun c => decide (dm.inRange k c)) = true := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro c hc
    exact h c ((Stmt.mem_caseLabels c b).1 hc)
  simp only [switchTarget, asInt, caseCheck, hall, ↓reduceIte, bind, StateT.bind, pure,
    StateT.pure, Except.bind, Except.pure]
  split <;> (try split) <;> rfl

theorem agreeL_switch (hs : PSane dm) (hsc : ctx.dm = dm) {k k' k0 : IntKind} {v : EV}
    {c : Ast.Expr} {cb : Stmt} {b : Ast.Stmt} (hk : swKind dm σ c = some k')
    (ht : v.t = .int k0) (hq : QR dm ctx env v.e (.int k0) (fun m => qval dm σ m c))
    (hb : AgreeL dm σ k' ctx env cb b) :
    AgreeL dm σ k ctx env (.switch k' (Elab.toKind k' v) cb) (.switch c b) where
  fwd m t r hm hr hkt hf := by
    obtain ⟨N, hN⟩ := QR.toKind (k := k') hs.sane hsc ht hq
    have key : ∀ {x m1}, pcval dm σ m c = .ok (x, m1) → ∀ f, N ≤ f →
        Small dm m1 ∧ evalRv ctx env f (Elab.toKind k' v) m = .ok (.int k' (dm.convert k' x), m1) := by
      intro x m1 hx f hf
      obtain ⟨fp, hq'⟩ := pcval_int hq hm hx
      obtain ⟨-, hsm, he⟩ := hN f hf m hm _ m1 fp (qmap_of hq' rfl)
      exact ⟨hsm, he⟩
    have hst := switchTarget_eq (dm := dm) hb.caseIn
    cases hr with
    | switchErr hv => rw [ofErr_failed] at hf; cases hf
    | @switchNone _ _ _ _ x _ hk2 hv hn hd =>
      rw [hk] at hk2; cases hk2
      obtain ⟨hsm, he⟩ := key hv N (Nat.le_refl _)
      refine ⟨hsm, N + 1, ?_⟩
      rw [Option.map_none, exec_switch _ _ _ _ _ (fun l m => hb.tame _ _ _), he, hsc]
      dsimp only
      rw [hst]
      have hn' := (hb.lab (.case k' (dm.convert k' x)) rfl).trans hn
      have hd' := (hb.lab .dflt trivial).trans hd
      simp only [Tgt.core] at hn' hd'
      simp only [hn', hd', Bool.false_eq_true, ↓reduceIte]
      rfl
    | @switchCase _ _ _ _ x _ _ hk2 hv hl h =>
      rw [hk] at hk2; cases hk2
      obtain ⟨hsm, -⟩ := key hv N (Nat.le_refl _)
      obtain ⟨hr, g, hg⟩ := hb.fwdS hsm h rfl (brkN_failed hf)
      obtain ⟨-, he⟩ := key hv (max N g) (Nat.le_max_left _ _)
      refine ⟨brkN_small hr, max N g + 1, ?_⟩
      have hl' := (hb.lab (.case k' (dm.convert k' x)) rfl).trans hl
      simp only [Tgt.core] at hl' hg
      rw [Option.map_none, exec_switch _ _ _ _ _ (fun l m => hb.tame _ _ _), he, hsc]
      dsimp only
      rw [hst]
      simp only [hl', ↓reduceIte]
      rw [exec_upT hg (ne_unseq (brkN_failed hf)) (Nat.le_max_right _ _)]
      exact coreOut_brkN _
    | @switchDflt _ _ _ _ x _ _ hk2 hv hn hd h =>
      rw [hk] at hk2; cases hk2
      obtain ⟨hsm, -⟩ := key hv N (Nat.le_refl _)
      obtain ⟨hr, g, hg⟩ := hb.fwdS hsm h trivial (brkN_failed hf)
      obtain ⟨-, he⟩ := key hv (max N g) (Nat.le_max_left _ _)
      refine ⟨brkN_small hr, max N g + 1, ?_⟩
      have hn' := (hb.lab (.case k' (dm.convert k' x)) rfl).trans hn
      have hd' := (hb.lab .dflt trivial).trans hd
      simp only [Tgt.core] at hn' hd' hg
      rw [Option.map_none, exec_switch _ _ _ _ _ (fun l m => hb.tame _ _ _), he, hsc]
      dsimp only
      rw [hst]
      simp only [hn', hd', Bool.false_eq_true, ↓reduceIte]
      rw [exec_upT hg (ne_unseq (brkN_failed hf)) (Nat.le_max_right _ _)]
      exact coreOut_brkN _
  tame f t m := by
    cases f with
    | zero => exact tame_zeroT _ _ _
    | succ g =>
      cases t with
      | none =>
        rw [exec_switch _ _ _ _ _ (fun l m => hb.tame _ _ _)]
        rcases evalRv ctx env g (Elab.toKind k' v) m with x | ⟨w, m1⟩
        · exact tame_error _
        · dsimp only
          rcases switchTarget ctx.dm cb w m1 with x | ⟨tl, m2⟩
          · exact tame_error _
          · cases tl with
            | none => intro l m h; cases h
            | some l =>
              dsimp only
              have hbt := hb.tame g (some l) m2
              rcases hx : execStmt ctx env g cb (some l) m2 with e | ⟨o, m3⟩
              · exact tame_error _
              · rw [hx] at hbt
                cases o with
                | brk => intro l m h; cases h
                | _ => exact hbt
      | some l =>
        rw [exec_switchL _ _ _ _ _ _ (hb.tame _ _ _)]
        have hbt := hb.tame g (some l) m
        rcases hx : execStmt ctx env g cb (some l) m with e | ⟨o, m3⟩
        · exact tame_error _
        · rw [hx] at hbt
          cases o with
          | brk => intro l m h; cases h
          | _ => exact hbt
  lab t _ := by cases t <;> rfl
  caseIn v hv := by cases hv

/-! ## The elaborator -/

/-- The promoted type of the innermost `switch` the elaborator is in. -/
def topK (s : Elab.St) : IntKind := (s.switches.map (·.1)).headD .int

theorem PKeeps.topK {s s' : Elab.St} (h : PKeeps s s') : topK s' = topK s := by
  simp only [Front.Sem.topK, h.swk]

theorem AgreeL.retop {k k' : IntKind} {cs : Stmt} {st : Ast.Stmt} (h : AgreeL dm σ k ctx env cs st)
    (hk : k = k') : AgreeL dm σ k' ctx env cs st := hk ▸ h

theorem AgreeLI.retop {k k' : IntKind} {cs : Stmt} {items : List Ast.BlockItem}
    (h : AgreeLI dm σ k ctx env cs items) (hk : k = k') : AgreeLI dm σ k' ctx env cs items :=
  hk ▸ h

/-- The agreement of scopes holds of a state with the same scopes,
whatever its `switch` statements and loops. -/
theorem PAgrees.same {s s' : Elab.St} (h : PAgrees dm σ s ctx env) (hi : s'.ids = s.ids)
    (hd : s'.dm = s.dm) (hg : s'.guard = s.guard) (ht : s'.tenv = s.tenv)
    (hf : s'.flex = s.flex) (hq : s'.memberQuals = s.memberQuals) : PAgrees dm σ s' ctx env :=
  ⟨hd.trans h.dm, hg.trans h.guard, fun x t c p hx hot => by
    rw [hi]; exact h.obj x t c p hx hot, fun x v hx => by rw [hi]; exact h.enum x v hx,
    ht.trans h.tenv, h.ctenv, h.pos, h.noRun,
    fun k tag => by rw [hf]; exact h.noFlex k tag,
    fun k tag f => by rw [hq]; exact h.quals k tag f⟩

/-- The constant of a `case` label of the fragment, as the elaborator
finds it. -/
theorem elabICE_const {e : Ast.Expr} {w : Int} (hw : caseVal dm e = some w) {n : Nat}
    {what : String} {s s' : Elab.St} {p : IntKind × Int} (hd : s.dm = dm)
    (h : elabICE n e what s = .ok (p, s')) : p.2 = w ∧ s' = s := by
  cases n with
  | zero =>
    rw [elabICE] at h
    simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Except.bind, pure, Except.pure, StateT.lift] at h
  | succ n =>
    unfold caseVal at hw
    split at hw
    · rename_i v k
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hw
      obtain ⟨hin, rfl⟩ := hw
      rw [elabICE] at h
      simp only [bind, StateT.bind, Except.bind] at h
      cases n with
      | zero =>
        rw [elabExpr] at h
        simp [err, throw, throwThe, MonadExceptOf.throw, get, getThe, MonadStateOf.get,
          StateT.get, Except.bind, pure, Except.pure, StateT.lift, StateT.bind, bind] at h
      | succ n =>
        rw [elabExpr] at h
        simp [pure, StateT.pure, Except.pure, rval_plain, StateT.bind, Except.bind, bind, Elab.cval,
          get, getThe, MonadStateOf.get, StateT.get, Elab.constVal, hd, hin] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
    · rename_i v k
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hw
      obtain ⟨hin, rfl⟩ := hw
      rw [elabICE] at h
      simp only [bind, StateT.bind, Except.bind] at h
      cases n with
      | zero =>
        rw [elabExpr] at h
        simp [err, throw, throwThe, MonadExceptOf.throw, get, getThe, MonadStateOf.get,
          StateT.get, Except.bind, pure, Except.pure, StateT.lift, StateT.bind, bind] at h
      | succ n =>
        rw [elabExpr] at h
        simp [pure, StateT.pure, Except.pure, rval_plain, StateT.bind, Except.bind, bind, Elab.cval,
          get, getThe, MonadStateOf.get, StateT.get, Elab.constVal, hd, hin] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
    · simp at hw

theorem inBlockL_ok {p : E (List Stmt)} {Q : List Stmt → Prop} {s s' : Elab.St} {cs : Stmt}
    (ha : PAgrees dm σ s ctx env)
    (hp : ∀ s1 css s2, PAgrees dm σ s1 ctx env → topK s1 = topK s → p s1 = .ok (css, s2) →
      PKeeps s1 s2 ∧ Q css)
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
  obtain ⟨⟨i2, d2, b2, g2, t2, f2, q2, w2⟩, hq⟩ :=
    hp _ css s2 (by exact ha.push rfl rfl rfl rfl rfl rfl) (by exact rfl) heq
  simp only at i2 d2 b2 g2 t2 f2 q2 w2 h
  rw [b2] at h
  simp only [List.head?_cons, StateT.pure, Except.pure, pure] at h
  cases h
  exact ⟨⟨by simp [i2], d2, by simp, g2, t2, f2, q2, w2⟩, css, rfl, hq⟩

theorem inLoopL_ok {α : Type} {p : E α} {Q : α → Prop} {s s' : Elab.St} {x : α}
    (ha : PAgrees dm σ s ctx env)
    (hp : ∀ s1 x s2, PAgrees dm σ s1 ctx env → topK s1 = topK s → p s1 = .ok (x, s2) →
      PKeeps s1 s2 ∧ Q x)
    (h : inLoop p s = .ok (x, s')) : PKeeps s s' ∧ Q x := by
  unfold inLoop at h
  simp only [bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, pure, StateT.pure, Except.pure] at h
  split at h
  · cases h
  rename_i v heq
  obtain ⟨y, s2⟩ := v
  cases h
  obtain ⟨k, hq⟩ := hp _ y s2 (by exact ha.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (by exact rfl) heq
  exact ⟨⟨k.ids, k.dm, k.blocks, k.guard, k.tenv, k.flex, k.memberQuals, k.swk⟩, hq⟩

/-- A body: a statement in a block of its own. -/
theorem bodyL_ok {n : Nat} {b : Ast.Stmt} {s s' : Elab.St} {cs : Stmt}
    (ha : PAgrees dm σ s ctx env)
    (ih : ∀ s1 cs s2, PAgrees dm σ s1 ctx env → elabStmt n b s1 = .ok (cs, s2) →
      PKeeps s1 s2 ∧ AgreeL dm σ (topK s1) ctx env cs b)
    (h : inBlock (do return [← elabStmt n b]) s = .ok (cs, s')) :
    PKeeps s s' ∧ AgreeL dm σ (topK s) ctx env cs b := by
  obtain ⟨k, css, rfl, hq⟩ := inBlockL_ok (Q := fun css => ∃ c, css = [c] ∧
    AgreeL dm σ (topK s) ctx env c b) ha (fun s1 css s2 ha1 ht hp => by
      simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at hp
      split at hp
      · cases hp
      rename_i v heq
      obtain ⟨c, s3⟩ := v
      cases hp
      obtain ⟨k, hc⟩ := ih s1 c s3 ha1 heq
      exact ⟨k, c, rfl, hc.retop ht⟩) h
  obtain ⟨c, rfl, hc⟩ := hq
  exact ⟨k, hc⟩

/-- The claim for statements and block items at one fuel of the
elaborator. -/
def LStmtClaim (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (n : Nat) : Prop :=
  (∀ st s cs s', lstmtOk dm σ st = true → PAgrees dm σ s ctx env →
    elabStmt n st s = .ok (cs, s') → PKeeps s s' ∧ AgreeL dm σ (topK s) ctx env cs st) ∧
  (∀ items s css s', litemsOk dm σ items = true → PAgrees dm σ s ctx env →
    elabItems n items s = .ok (css, s') →
      PKeeps s s' ∧ css.length = items.length ∧ AgreeLI dm σ (topK s) ctx env (seqs css) items)

theorem lstmtClaim_zero : LStmtClaim dm σ ctx env 0 := by
  refine ⟨fun st s cs s' _ _ he => ?_, fun items s css s' _ _ he => ?_⟩
  · rw [elabStmt.eq_def] at he
    simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Except.bind] at he
    split at he <;> cases he
  · rw [elabItems.eq_def] at he
    simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Except.bind] at he
    split at he <;> cases he

theorem lstmtClaim_succ (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat}
    (ih : LStmtClaim dm σ ctx env n) : LStmtClaim dm σ ctx env (n + 1) := by
  refine ⟨fun st s cs s' hok ha he => ?_, fun items s css s' hok ha he => ?_⟩
  · rw [elabStmt.eq_def] at he
    cases st with
    | compound items =>
      simp only [lstmtOk] at hok
      dsimp only at he
      obtain ⟨k, css, rfl, -, hq⟩ := inBlockL_ok (Q := fun css => css.length = items.length ∧
        AgreeLI dm σ (topK s) ctx env (seqs css) items) ha
        (fun s1 css s2 ha1 ht hp => let ⟨k, hl, hq⟩ := ih.2 items s1 css s2 hok ha1 hp;
          ⟨k, hl, hq.retop ht⟩) he
      exact ⟨k, agreeL_block hq⟩
    | expr e =>
      dsimp only at he
      cases e with
      | none =>
        simp only [pure, StateT.pure, Except.pure] at he
        cases he; exact ⟨PKeeps.refl _, agreeL_null⟩
      | some e =>
        simp only [lstmtOk] at hok
        simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
        split at he
        · cases he
        rename_i v heq
        obtain ⟨ce, s1⟩ := v
        cases he
        obtain ⟨k, hd⟩ := elabEffectP_ok hs hc ha hok heq
        exact ⟨k, agreeL_expr hd⟩
    | ifThen c t =>
      simp only [lstmtOk] at hok
      dsimp only at he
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
      obtain ⟨k2, ht⟩ := bodyL_ok (ha.keep k1)
        (fun s1 cs s2 ha1 hp => ih.1 t s1 cs s2 hok ha1 hp) heq2
      exact ⟨k1.trans k2, agreeL_ifThen hc1 (ht.retop k1.topK)⟩
    | ifElse c t e =>
      simp only [lstmtOk] at hok
      dsimp only at he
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
      obtain ⟨k2, ht⟩ := bodyL_ok (ha.keep k1)
        (fun s1 cs s2 ha1 hp => ih.1 t s1 cs s2 hokt ha1 hp) heq2
      split at he
      · cases he
      rename_i v heq3
      obtain ⟨cf, s3⟩ := v
      cases he
      obtain ⟨k3, hf⟩ := bodyL_ok ((ha.keep k1).keep k2)
        (fun s1 cs s2 ha1 hp => ih.1 e s1 cs s2 hoke ha1 hp) heq3
      exact ⟨(k1.trans k2).trans k3, agreeL_ifElse hc1 (ht.retop k1.topK)
        (hf.retop (k1.trans k2).topK)⟩
    | «while» c b =>
      simp only [lstmtOk] at hok
      dsimp only at he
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
      obtain ⟨k2, hb⟩ := inLoopL_ok (Q := fun cb => AgreeL dm σ (topK s1) ctx env cb b)
        (ha.keep k1) (fun s1' x s2 ha1 ht hp =>
          let ⟨kk, hh⟩ := bodyL_ok ha1 (fun s1 cs s2 ha1 hp => ih.1 b s1 cs s2 hok ha1 hp) hp
          ⟨kk, hh.retop ht⟩) heq2
      exact ⟨k1.trans k2, agreeL_while hc1 (hb.retop k1.topK)⟩
    | doWhile b c =>
      simp only [lstmtOk] at hok
      dsimp only at he
      simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at he
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hkc, hok⟩ := hok
      split at he
      · cases he
      rename_i v heq
      obtain ⟨cb, s1⟩ := v
      obtain ⟨k1, hb⟩ := inLoopL_ok (Q := fun cb => AgreeL dm σ (topK s) ctx env cb b) ha
        (fun s1' x s2 ha1 ht hp =>
          let ⟨kk, hh⟩ := bodyL_ok ha1 (fun s1 cs s2 ha1 hp => ih.1 b s1 cs s2 hok ha1 hp) hp
          ⟨kk, hh.retop ht⟩) heq
      split at he
      · cases he
      rename_i v heq2
      obtain ⟨ce, s2⟩ := v
      cases he
      obtain ⟨k2, hc1⟩ := elabCondP_ok hs hc (ha.keep k1) hkc heq2
      exact ⟨k1.trans k2, agreeL_do hc1 hb⟩
    | «for» i c st b =>
      simp only [lstmtOk] at hok
      dsimp only at he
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
      obtain ⟨k4, hb⟩ := inLoopL_ok (Q := fun cb => AgreeL dm σ (topK s3) ctx env cb b)
        (((ha.keep k1).keep k2).keep k3) (fun s1' x s2 ha1 ht hp =>
          let ⟨kk, hh⟩ := bodyL_ok ha1 (fun s1 cs s2 ha1 hp => ih.1 b s1 cs s2 hob ha1 hp) hp
          ⟨kk, hh.retop ht⟩) heq4
      refine ⟨((k1.trans k2).trans k3).trans k4, ?_⟩
      have hl := agreeL_for_loop hcc hst (hb.retop ((k1.trans k2).trans k3).topK)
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
        exact agreeL_for_init hi hl
    | «continue» =>
      dsimp only at he
      simp only [bind, StateT.bind, Except.bind, pure, Except.pure, get, getThe,
        MonadStateOf.get, StateT.get] at he
      split at he
      · simp [err, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, throw,
          throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure] at he
      · cases he; exact ⟨PKeeps.refl _, agreeL_continue⟩
    | «break» =>
      dsimp only at he
      simp only [bind, StateT.bind, Except.bind, pure, Except.pure, get, getThe,
        MonadStateOf.get, StateT.get] at he
      split at he
      · simp [err, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, throw,
          throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure] at he
      · cases he; exact ⟨PKeeps.refl _, agreeL_break⟩
    | labeled l b =>
      simp only [lstmtOk] at hok
      dsimp only at he
      simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, modify,
        modifyGet, MonadStateOf.modifyGet, pure, Except.pure] at he
      split at he
      · simp [err, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
          throw, throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure] at he
      · simp only [StateT.modifyGet, Except.bind, StateT.bind, StateT.pure, pure, Except.pure, bind] at he
        split at he
        · cases he
        rename_i v heq
        obtain ⟨cb, s2⟩ := v
        cases he
        obtain ⟨k, hb⟩ := ih.1 b _ cb s2 hok (by exact ha.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) heq
        exact ⟨⟨k.ids, k.dm, k.blocks, k.guard, k.tenv, k.flex, k.memberQuals, k.swk⟩,
          agreeL_labeled hb⟩
    | case e b =>
      simp only [lstmtOk, Bool.and_eq_true] at hok
      obtain ⟨hcv, hok⟩ := hok
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hcv
      dsimp only at he
      simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        Except.pure] at he
      rcases hsw : s.switches with _ | ⟨⟨k, cs0, dflt, outer⟩, rest⟩ <;> simp only [hsw] at he
      · simp [err, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
          throw, throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure] at he
      · simp only [StateT.bind, bind, Except.bind] at he
        split at he
        · cases he
        rename_i v heq
        obtain ⟨⟨k0, w'⟩, s1⟩ := v
        obtain ⟨hw', hs1⟩ := elabICE_const hw ha.dm heq
        simp only at hw'
        subst hw' s1
        simp only at he
        split at he
        · simp [err, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
            throw, throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure] at he
        · simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.bind,
            StateT.pure, bind, Except.bind, pure, Except.pure] at he
          split at he
          · cases he
          rename_i v heq2
          obtain ⟨cb, s2⟩ := v
          cases he
          obtain ⟨k1, hb⟩ := ih.1 b _ cb s2 hok
            (by exact ha.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [hsw]⟩) heq2
          have htop : topK s = k := by simp [topK, hsw]
          refine ⟨⟨k1.ids, k1.dm, k1.blocks, k1.guard, k1.tenv, k1.flex, k1.memberQuals,
            by rw [k1.swk]; simp [hsw]⟩, ?_⟩
          rw [htop, ha.dm]
          exact agreeL_case hw (dm.convert_inRange k _ (hs.sane.width k)) (hb.retop rfl)
    | «default» b =>
      simp only [lstmtOk] at hok
      dsimp only at he
      simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        Except.pure] at he
      rcases hsw : s.switches with _ | ⟨⟨k, cs0, dflt, outer⟩, rest⟩ <;> simp only [hsw] at he
      · simp [err, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
          throw, throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure] at he
      · split at he
        · simp [err, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
            throw, throwThe, MonadExceptOf.throw, StateT.lift, pure, Except.pure] at he
        · simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.bind,
            StateT.pure, bind, Except.bind, pure, Except.pure] at he
          split at he
          · cases he
          rename_i v heq2
          obtain ⟨cb, s2⟩ := v
          cases he
          obtain ⟨k1, hb⟩ := ih.1 b _ cb s2 hok
            (by exact ha.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [hsw]⟩) heq2
          refine ⟨⟨k1.ids, k1.dm, k1.blocks, k1.guard, k1.tenv, k1.flex, k1.memberQuals,
            by rw [k1.swk]; simp [hsw]⟩, ?_⟩
          exact agreeL_default (hb.retop (by simp [topK, hsw]))
    | switch c b =>
      simp only [lstmtOk, Bool.and_eq_true] at hok
      obtain ⟨hks, hok⟩ := hok
      obtain ⟨k', hk⟩ := Option.isSome_iff_exists.1 hks
      have hk0 := hk
      unfold swKind at hk0
      rcases hq : qty dm σ c with _ | cl <;> simp only [hq] at hk0
      · cases hk0
      rcases hvt : cl.vt with _ | k0 <;> simp only [hvt] at hk0 <;> try cases hk0
      dsimp only at he
      simp only [bind, StateT.bind, Except.bind] at he
      obtain ⟨⟨v0, s1⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨v, s2⟩, h2, he⟩ := bind_ok.1 he
      obtain ⟨k1, -, -, tv, hr⟩ := QRes.rval hs hc ha hq (elab_peff hs hc c _ ha hq h1) h2
      rw [hvt] at tv hr
      have ha2 := ha.keep k1
      simp only [get, getThe, MonadStateOf.get, StateT.get, kindOf_int tv, set, MonadStateOf.set,
        StateT.set, pure, Except.pure, StateT.pure] at he
      split at he
      · cases he
      rename_i v4 heq
      obtain ⟨cb, s4⟩ := v4
      simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
        Except.pure] at he
      cases he
      obtain ⟨k2, hb⟩ := bodyL_ok (by exact ha2.same rfl rfl rfl rfl rfl rfl)
        (fun s1 cs s2 ha1 hp => ih.1 b s1 cs s2 hok ha1 hp) heq
      have hdm : s2.dm = dm := ha2.dm
      refine ⟨k1.trans ⟨k2.ids, k2.dm, k2.blocks, k2.guard, k2.tenv, k2.flex, k2.memberQuals, ?_⟩, ?_⟩
      · simp only [List.map_drop, k2.swk, List.map_cons, List.drop_succ_cons, List.drop_zero]
      · rw [hdm]
        have hk' : swKind dm σ c = some (dm.promote k0) := by
          simp only [swKind, hq, hvt]
        exact agreeL_switch hs hc hk' tv hr (hb.retop (by simp [topK, hdm]))
    | _ => simp [lstmtOk] at hok
  · rw [elabItems.eq_def] at he
    cases items with
    | nil =>
      dsimp only at he
      simp only [pure, StateT.pure, Except.pure] at he
      cases he
      exact ⟨PKeeps.refl _, rfl, agreeL_items_nil⟩
    | cons it rest =>
      cases it with
      | decl l d => simp [litemsOk] at hok
      | stmt l st =>
        simp only [litemsOk, Bool.and_eq_true] at hok
        obtain ⟨hst, hrest⟩ := hok
        dsimp only at he
        simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, modify,
          modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at he
        split at he
        · cases he
        rename_i v heq
        obtain ⟨c, s2⟩ := v
        obtain ⟨k1, h1⟩ := ih.1 st _ c s2 hst (by exact ha.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) heq
        split at he
        · cases he
        rename_i v heq2
        obtain ⟨cr, s3⟩ := v
        cases he
        have k1' : PKeeps s s2 := ⟨k1.ids, k1.dm, k1.blocks, k1.guard, k1.tenv, k1.flex,
          k1.memberQuals, k1.swk⟩
        obtain ⟨k2, hl, h2⟩ := ih.2 rest s2 cr s3 hrest (ha.keep k1') heq2
        have h1 := h1.retop (show topK _ = topK s from rfl)
        have h2 := h2.retop k1'.topK
        refine ⟨k1'.trans k2, by simp [hl], ?_⟩
        cases cr with
        | nil =>
          cases rest with
          | nil => exact agreeL_items_one h1
          | cons _ _ => simp at hl
        | cons c2 cr =>
          cases rest with
          | nil => simp at hl
          | cons it2 rest2 =>
            show AgreeLI dm σ _ ctx env (.seq c (seqs (c2 :: cr))) _
            exact agreeL_items_cons h1 h2

theorem lstmtClaim (hs : PSane dm) (hc : ctx.dm = dm) : ∀ n, LStmtClaim dm σ ctx env n
  | 0 => lstmtClaim_zero
  | n + 1 => lstmtClaim_succ hs hc (lstmtClaim hs hc n)

/-- The elaborator on `switch`, `case`, `default` and labeled statements
over expressions with pointers and side effects: where its scopes agree
with the identifiers of the semantics, every execution of a statement of
the fragment that completes from a small memory, normally or by `break`
or `continue` (§6.8.6.2p2, §6.8.6.3p2), the core statement it gives
completes in the same way with the same memory, for some fuel. A
`switch` jumps to the same label in the core statement as in the
semantics (§6.8.4.2p4, p5). -/
theorem elab_lstmt (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} {st : Ast.Stmt}
    {s s' : Elab.St} {cs : Stmt} (hok : lstmtOk dm σ st = true) (ha : PAgrees dm σ s ctx env)
    (he : elabStmt n st s = .ok (cs, s')) {m : Mem} {o : Out} {m' : Mem} (hm : Small dm m)
    (hr : LExec dm σ m st none (.ok o m')) :
    Small dm m' ∧ ∃ f, execStmt ctx env f cs none m = coreOut (.ok o m') :=
  ((lstmtClaim hs hc n).1 st s cs s' hok ha he).2.fwdN hm hr rfl

end safecc.Front.Sem
