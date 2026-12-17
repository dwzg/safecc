-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.LStmt
import safecc.Front.Sem.ElabPStmt

/-!
# The elaborator on declarations

What the elaborator gives for a declaration of the fragment of
`safecc.Front.Sem.LStmt` (`ldecl`): its declaration specifiers name the
type the semantics gives them (§6.7.2p2, §6.7.3), its declarator the
type of the identifier (§6.7.6.1p1), and the declaration a fresh core
object, which the declaration makes indeterminate (§6.2.4p6), or to
which it assigns its initializer (§6.7.9p11).

Whether block items are of the fragment does not depend on where their
objects are (`litemsOk_bind`), and the core interpreter allocates the
objects of a block and ends their lifetimes as the semantics does
(`allocFold_some`, `KillsAs`, §6.2.4p2, p6).
-/

namespace safecc.Front.Sem

open safecc.C safecc.Front.Elab

/-! ## Loops -/

/-- A loop each of whose steps goes on, with the state of the elaborator
unchanged, is a left fold. -/
theorem forIn_yield {α β σ' ε : Type} (l : List α) (f : α → β → StateT σ' (Except ε) (ForInStep β))
    (g : β → α → β) (h : ∀ x ∈ l, ∀ b s, f x b s = .ok (.yield (g b x), s)) :
    ∀ (b : β) (s : σ'), forIn l b f s = .ok (l.foldl g b, s) := by
  induction l with
  | nil => intro b s; rfl
  | cons a l ih =>
    intro b s
    rw [List.forIn_cons]
    simp only [bind, StateT.bind, h a (List.mem_cons_self ..) b s, Except.bind]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _ s

/-! ## Type specifiers -/

theorem PrimCount.add_comm (c : PrimCount) (a b : String) : (c.add a).add b = (c.add b).add a := by
  unfold PrimCount.add
  split <;> split <;> simp only <;> (try split) <;> (try split) <;> simp_all <;> omega

theorem kindSpellings_type : ∀ w ∈ kindSpellings,
    (w.1.foldl PrimCount.add {}).type = .ok (.int w.2) ∧ (w.1.foldl PrimCount.add {}).total ≠ 0 := by
  intro w hw
  simp only [kindSpellings, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩

/-- The type specifiers of the fragment name the type `primKind` gives,
in any order (§6.7.2p2). -/
theorem primKind_type {ks : List String} {k : IntKind} (h : primKind ks = some k) :
    (ks.foldl PrimCount.add {}).type = .ok (.int k) ∧ (ks.foldl PrimCount.add {}).total ≠ 0 := by
  unfold primKind at h
  rcases hf : kindSpellings.find? (fun w => ks.isPerm w.1) with _ | w <;> rw [hf] at h
  · cases h
  simp only [Option.map_some, Option.some.injEq] at h
  subst h
  have hp : ks.Perm w.1 := List.isPerm_iff.1 (by simpa using List.find?_some hf)
  rw [hp.foldl_eq' (fun x _ y _ z => PrimCount.add_comm z x y)]
  exact kindSpellings_type w (List.mem_of_find?_eq_some hf)

/-- The step of the loop of `elabSpecs` on a specifier of the fragment. -/
def specStep (b : PrimCount × Option QType × SpecInfo × Bool × Bool) : Ast.Spec →
    PrimCount × Option QType × SpecInfo × Bool × Bool
  | .prim k => (b.1.add k, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2)
  | .qual _ => (b.1, b.2.1, b.2.2.1, true, b.2.2.2.2)
  | _ => b

/-- Unfolding `primSpecs` on a list with a first specifier. -/
theorem primSpecs_cons {x : Ast.Spec} {ss : List Ast.Spec} {r : List String × Bool}
    (h : primSpecs (x :: ss) = some r) :
    (∃ k r', x = .prim k ∧ primSpecs ss = some r' ∧ r = (k :: r'.1, r'.2)) ∨
    (∃ r', x = .qual "const" ∧ primSpecs ss = some r' ∧ r = (r'.1, true)) := by
  cases x with
  | prim k =>
    simp only [primSpecs] at h
    obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inl ⟨k, r', rfl, h', rfl⟩
  | qual q =>
    by_cases hq : q = "const"
    · subst hq
      simp only [primSpecs] at h
      obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.1 h
      exact .inr ⟨r', rfl, h', rfl⟩
    · simp [primSpecs, hq] at h
  | _ => simp [primSpecs] at h

theorem primSpecs_mem {specs : List Ast.Spec} {r : List String × Bool} {x : Ast.Spec}
    (h : primSpecs specs = some r) (hx : x ∈ specs) : (∃ k, x = .prim k) ∨ x = .qual "const" := by
  induction specs generalizing r with
  | nil => cases hx
  | cons y ss ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · rcases primSpecs_cons h with ⟨k, _, rfl, -⟩ | ⟨_, rfl, -⟩
      · exact .inl ⟨k, rfl⟩
      · exact .inr rfl
    · rcases primSpecs_cons h with ⟨_, _, -, h', -⟩ | ⟨_, -, h', -⟩ <;> exact ih h' hx

theorem specStep_fold (specs : List Ast.Spec) : ∀ {ks : List String} {c : Bool}
    (p : PrimCount) (i : SpecInfo) (c0 : Bool), primSpecs specs = some (ks, c) →
    specs.foldl specStep (p, none, i, c0, false) = (ks.foldl PrimCount.add p, none, i, c0 || c, false) := by
  induction specs with
  | nil =>
    intro ks c p i c0 h
    simp only [primSpecs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | cons x ss ih =>
    intro ks c p i c0 h
    rcases primSpecs_cons h with ⟨k, ⟨ks', c'⟩, rfl, h', e⟩ | ⟨⟨ks', c'⟩, rfl, h', e⟩ <;>
      simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e
    · simp only [List.foldl_cons, specStep]
      exact ih _ _ _ h'
    · simp only [List.foldl_cons, specStep]
      rw [ih _ _ _ h']
      simp

/-- The declaration specifiers of the fragment give the type that
`primSpecs` and `primKind` give, and nothing else (§6.7.2p2, §6.7.3). -/
theorem elabSpecs_prim {n : Nat} {specs : List Ast.Spec} {s s' : Elab.St} {info : SpecInfo}
    {ks : List String} {c : Bool} {k : IntKind}
    (hp : primSpecs specs = some (ks, c)) (hk : primKind ks = some k)
    (h : elabSpecs n specs s = .ok (info, s')) :
    s' = s ∧ info = { ty := { ty := .int k, const := c } } := by
  cases n with
  | zero => rw [elabSpecs] at h; exact absurd h err_ok
  | succ n =>
  rw [elabSpecs] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [forIn_yield _ _ specStep] at h
  · rw [specStep_fold specs _ _ _ hp] at h
    obtain ⟨ht, hz⟩ := primKind_type hk
    simp [ht, hz, pure, StateT.pure, Except.pure] at h
    exact ⟨h.2.symm, h.1.symm⟩
  · intro x hx b s
    obtain ⟨k, rfl⟩ | rfl := primSpecs_mem hp hx <;> rfl
/-- The type a pointer declarator with the qualifiers `q` makes of `t`
(§6.7.6.1p1), as the elaborator has it. -/
def ptrQ (t : QType) (q : List String) : QType :=
  { ty := .pointer { const := t.const, volatile := t.volatile } t.ty, const := q.contains "const",
    volatile := q.contains "volatile" }

theorem allConst_contains {q : List String} (h : q.all (· == "const") = true) {w : String}
    (hw : w ≠ "const") : q.contains w = false := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [List.contains_cons, ih h, Bool.or_false, beq_eq_false_iff_ne]
    exact fun e => hw e

theorem allConst_countOf {q : List String} (h : q.all (· == "const") = true) :
    Ast.countOf q = none := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [Ast.countOf, List.findSome?_cons] at ih ⊢
    rw [show Ast.countedBy? "const" = none by decide]
    exact ih h

theorem elabDeclarator_ptrs {n : Nat} {base : QType} {ptrs : List (List String)} {x : String}
    {s s' : Elab.St} {di : DeclInfo} (hq : ptrs.all (·.all (· == "const")) = true)
    (h : elabDeclarator n base (.mk ptrs (.ident x)) s = .ok (di, s')) :
    s' = s ∧ di = { name := some x, ty := ptrs.foldl ptrQ base } := by
  cases n with
  | zero => rw [elabDeclarator] at h; exact absurd h err_ok
  | succ n =>
  rw [elabDeclarator] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [forIn_yield _ _ ptrQ] at h
  · cases n with
    | zero => dsimp only at h; rw [elabDirect.eq_def] at h; exact absurd h err_ok
    | succ n =>
      dsimp only at h
      rw [elabDirect.eq_def] at h
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨h.2.symm, h.1.symm⟩
  · intro q hq' b s
    have hc : q.all (· == "const") = true := List.all_eq_true.1 hq q hq'
    have ha : q.contains "_Atomic" = false := allConst_contains hc (by decide)
    simp only [ha, Bool.false_eq_true, ↓reduceIte, allConst_countOf hc, Option.isSome_none]
    rfl
/-- The type the declarator gives is that of `ptrDecl` (§6.7.6.1p1). -/
theorem ptrQ_fold : ∀ (ptrs : List (List String)) (t : CType) (c : Bool),
    ptrs.all (·.all (· == "const")) = true →
    ptrs.foldl ptrQ { ty := t, const := c } =
      { ty := (ptrDecl (t, c) ptrs).1, const := (ptrDecl (t, c) ptrs).2 }
  | [], _, _, _ => rfl
  | q :: qs, t, c, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.foldl_cons, ptrDecl]
    have hv : q.contains "volatile" = false := allConst_contains h.1 (by decide)
    have e : ptrQ { ty := t, const := c } q =
        { ty := .pointer { const := c } t, const := q.contains "const" } := by
      simp only [ptrQ, hv]
    rw [e]
    exact ptrQ_fold qs _ _ h.2

/-- Integer and pointer types, those of the objects the declarations of
the fragment declare. -/
def scalarTy : CType → Bool
  | .int _ | .pointer .. => true
  | _ => false

theorem ptrDecl_scalar : ∀ (ptrs : List (List String)) (t : CType) (c : Bool),
    scalarTy t = true → scalarTy (ptrDecl (t, c) ptrs).1 = true
  | [], _, _, h => h
  | _ :: qs, _, _, _ => ptrDecl_scalar qs _ _ rfl

theorem checkFree_ok {x : String} {again : Binding → Bool} {s s' : Elab.St} {u : Unit}
    (h : checkFree x again s = .ok (u, s')) : s' = s := by
  unfold checkFree lookupIdHere at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.pure] at h
  rcases hb : s.ids.head?.bind fun y => List.lookup x y with _ | b <;> rw [hb] at h
  · cases h; rfl
  · dsimp only at h
    split at h
    · cases h; rfl
    · exact absurd h err_ok

theorem localName_ok {x : String} {s s' : Elab.St} {c : Ident} (h : localName x s = .ok (c, s')) :
    s' = { s with used := c :: s.used } ∧ (s.used.contains c || s.isGlobalName c) = false := by
  unfold localName at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, set, MonadStateOf.set] at h
  split at h
  · exact absurd h err_bind_ok
  · rename_i hn
    simp only [StateT.bind, StateT.set, StateT.pure
      ] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simpa using hn⟩

theorem bitZero_scalar {t : CType} (ht : scalarTy t = true) (lv : Expr) (s : Elab.St) :
    bitZero fuel t lv s = .ok ([], s) := by
  rw [show fuel = 99999 + 1 from rfl, bitZero]
  cases t <;> simp_all [scalarTy, hasBitFields, get, getThe, MonadStateOf.get, StateT.get, bind,
    StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

theorem isComplete_scalar {t : CType} (ht : scalarTy t = true) (s : Elab.St) :
    isComplete t s = .ok (true, s) := by
  cases t <;> simp_all [scalarTy, isComplete, sizeAlign, get, getThe, MonadStateOf.get, StateT.get,
    bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

theorem alignedType_scalar {t : CType} (ht : scalarTy t = true) (s : Elab.St) :
    alignedType t 0 s = .ok (t, s) := by
  cases t <;> simp_all [scalarTy, alignedType, alignOf, sizeAlign, get, getThe, MonadStateOf.get,
    StateT.get, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

/-- The scopes after `x` is declared as `b` in the innermost one. -/
def bindIds (ids : List (List (String × Binding))) (x : String) (b : Binding) :
    List (List (String × Binding)) :=
  match ids with
  | f :: fs => ((x, b) :: f) :: fs
  | [] => [[(x, b)]]

/-- The objects of the enclosing blocks after the innermost one gets the
object `c` of type `t`. -/
def addBlock (blocks : List (List (Ident × CType))) (c : Ident) (t : CType) :
    List (List (Ident × CType)) :=
  match blocks with
  | b :: bs => (b ++ [(c, t)]) :: bs
  | [] => []

theorem elabDecl_prim {specs : List Ast.Spec} {ptrs : List (List String)} {x : String} {s s' : Elab.St} {out : List Stmt}
    {ks : List String} {c : Bool} {k : IntKind}
    (hp : primSpecs specs = some (ks, c)) (hk : primKind ks = some k)
    (hq : ptrs.all (·.all (· == "const")) = true) (hl : 2 ≤ s.ids.length)
    (h : elabDecl (.decl specs [⟨.mk ptrs (.ident x), none⟩]) s = .ok (out, s')) :
    ∃ core, out = [.uninit core (ptrDecl (.int k, c) ptrs).1] ∧ core ∉ s.used ∧
      s.isGlobalName core = false ∧
      s' = { s with
        used := core :: s.used
        ids := bindIds s.ids x (.var core ⟨(ptrDecl (.int k, c) ptrs).1, (ptrDecl (.int k, c) ptrs).2, false⟩ false)
        blocks := addBlock s.blocks core (ptrDecl (.int k, c) ptrs).1 } := by
  unfold elabDecl at h
  simp only [bind, StateT.bind, Except.bind, atFileScope, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure] at h
  simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  simp only [StateT.bind] at h
  obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := elabSpecs_prim hp hk h1
  have hf : decide (s1.ids.length ≤ 1) = false := by simp; omega
  simp only [hf, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, bne_self_eq_false,
    reduceCtorEq, Bool.false_and, Bool.not_false, Bool.and_false, 
    beq_iff_eq, List.forIn_cons, List.forIn_nil] at h
  simp only [bind, StateT.bind, Except.bind] at h
  obtain ⟨⟨out', s3⟩, h3, h⟩ := bind_ok.1 h
  simp only [StateT.pure] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨⟨st, s4⟩, h4, h⟩ := bind_ok.1 h3
  obtain ⟨⟨di, s5⟩, h5, h4⟩ := bind_ok.1 h4
  obtain ⟨rfl, rfl⟩ := elabDeclarator_ptrs hq h5
  rw [ptrQ_fold _ _ _ hq] at h4
  have hsc := ptrDecl_scalar ptrs (.int k) c rfl
  generalize ptrDecl (.int k, c) ptrs = tc at h4 hsc ⊢
  obtain ⟨t, c'⟩ := tc
  simp only at hsc
  obtain ⟨f, fs, hids⟩ : ∃ f fs, s5.ids = f :: fs := by
    cases hi : s5.ids with
    | nil => rw [hi] at hl; simp at hl
    | cons f fs => exact ⟨f, fs, rfl⟩
  have hfn : isFunc t = false := by revert hsc; cases t <;> simp [scalarTy, isFunc]
  simp only [hfn, Bool.false_eq_true, ↓reduceIte] at h4
  simp only [StateT.bind] at h4
  obtain ⟨⟨u, s6⟩, h6, h4⟩ := bind_ok.1 h4
  cases checkFree_ok h6
  obtain ⟨⟨core, s7⟩, h7, h4⟩ := bind_ok.1 h4
  obtain ⟨rfl, hfr⟩ := localName_ok h7
  obtain ⟨⟨u2, s8⟩, h8, h4⟩ := bind_ok.1 h4
  simp only [bindId, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq, hids] at h8
  obtain ⟨-, rfl⟩ := h8
  rw [bitZero_scalar hsc] at h4
  simp only [bind, Except.bind] at h4
  rw [isComplete_scalar hsc] at h4
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.bind] at h4
  rw [alignedType_scalar hsc] at h4
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.pure,
    pure, Except.pure] at h4
  obtain ⟨rfl, rfl⟩ := h4
  clear h1 h3 h5 h6 h7
  simp only [Bool.or_eq_false_iff] at hfr
  simp only [List.nil_append, List.map_nil, List.append_nil] at h
  rcases hb : s5.blocks with _ | ⟨b, bs⟩ <;> simp only [hb] at h <;>
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;>
    exact ⟨core, rfl, by simpa using hfr.1, hfr.2, by simp [bindIds, addBlock, hids]⟩
/-- The initialization of a scalar object with an expression: its value,
converted as for assignment, stored in the object (§6.7.9p11). -/
theorem unbrace_expr {i : Ast.Init} {e : Ast.Expr} (h : unbrace i = .expr e) :
    i = .expr e ∨ ∃ b, i = .list [.mk [] (.expr e)] b := by
  unfold unbrace at h
  split at h
  · subst h; exact .inr ⟨_, rfl⟩
  · exact .inl h

theorem autoInit_scalar {t : CType} {c' : Bool} {core : Ident} {e : Ast.Expr} {i : Ast.Init}
    {s s' : Elab.St} {r : List Stmt × CType} (ht : scalarTy t = true) (hi : unbrace i = .expr e)
    (h : autoInit { ty := t, const := c' } (.var core) i s = .ok (r, s')) :
    ∃ n v0 s1 v s2 val, elabExpr n e s = .ok (v0, s1) ∧ rval v0 s1 = .ok (v, s2) ∧
      convertTo t v "initialization" s2 = .ok (val, s') ∧
      r = ([.expr (.assign t (.var core) val)], t) := by
  unfold autoInit at h
  simp only [bind, StateT.bind, Except.bind] at h
  obtain ⟨⟨⟨leaves, used⟩, s3⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨N, h1⟩ : ∃ N, initObject (N + 1) t 0 (.var core) (.expr e) s =
      .ok ((leaves, used), s3) := by
    rcases unbrace_expr hi with rfl | ⟨b, rfl⟩
    · exact ⟨99999, h1⟩
    · refine ⟨99998, ?_⟩
      rw [show fuel = 99998 + 1 + 1 from rfl, initObject] at h1
      rotate_left
      all_goals try (intros; subst_vars; simp [scalarTy] at ht; done)
      exact h1
  rw [initObject] at h1
  rotate_left
  all_goals try (intros; subst_vars; simp [scalarTy] at ht; done)
  simp only [bind, StateT.bind, Except.bind] at h1
  obtain ⟨⟨v0, s1⟩, h2, h1⟩ := bind_ok.1 h1
  obtain ⟨⟨v, s2⟩, h3, h1⟩ := bind_ok.1 h1
  obtain ⟨⟨val, s4⟩, h4, h1⟩ := bind_ok.1 h1
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
  refine ⟨N, v0, s1, v, s2, val, h2, h3, ?_⟩
  clear h1
  unfold autoStores at h
  revert h
  cases t <;> simp only [scalarTy, Bool.false_eq_true] at ht <;> intro h <;>
    simp [resolveUnions, completeArray, bind, StateT.bind, Except.bind, pure, StateT.pure,
      Except.pure, assignEV_plain, List.forIn_cons, List.forIn_nil] at h
  all_goals obtain ⟨rfl, rfl⟩ := h; exact ⟨h4, rfl⟩
/-- A declaration of the fragment with an initializer: the elaborator
binds the identifier, elaborates the initializer in its scope
(§6.2.1p7) and assigns its converted value to the object. -/
theorem elabDecl_primI {specs : List Ast.Spec} {ptrs : List (List String)} {x : String} {s s' : Elab.St} {out : List Stmt}
    {ks : List String} {c : Bool} {k : IntKind}
    (hp : primSpecs specs = some (ks, c)) (hk : primKind ks = some k)
    (hq : ptrs.all (·.all (· == "const")) = true) (hl : 2 ≤ s.ids.length)
    {e : Ast.Expr} {i : Ast.Init} (hi : unbrace i = .expr e)
    (h : elabDecl (.decl specs [⟨.mk ptrs (.ident x), some i⟩]) s = .ok (out, s')) :
    ∃ core, core ∉ s.used ∧ s.isGlobalName core = false ∧
      ∃ n v0 s1 v s2 val s3,
      elabExpr n e { s with
        used := core :: s.used
        ids := bindIds s.ids x (.var core ⟨(ptrDecl (.int k, c) ptrs).1, (ptrDecl (.int k, c) ptrs).2, false⟩ false) } = .ok (v0, s1) ∧
      rval v0 s1 = .ok (v, s2) ∧
      convertTo (ptrDecl (.int k, c) ptrs).1 v "initialization" s2 = .ok (val, s3) ∧
      out = [.expr (.assign (ptrDecl (.int k, c) ptrs).1 (.var core) val)] ∧
      s' = { s3 with
        ids := bindIds s3.ids x (.var core ⟨(ptrDecl (.int k, c) ptrs).1, (ptrDecl (.int k, c) ptrs).2, false⟩ false)
        blocks := addBlock s3.blocks core (ptrDecl (.int k, c) ptrs).1 } := by
  unfold elabDecl at h
  simp only [bind, StateT.bind, Except.bind, atFileScope, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure] at h
  simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  simp only [StateT.bind] at h
  obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := elabSpecs_prim hp hk h1
  have hf : decide (s1.ids.length ≤ 1) = false := by simp; omega
  simp only [hf, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, bne_self_eq_false,
    reduceCtorEq, Bool.false_and, Bool.not_false, Bool.and_false, 
    beq_iff_eq, List.forIn_cons, List.forIn_nil] at h
  simp only [bind, StateT.bind, Except.bind] at h
  obtain ⟨⟨out', s3⟩, h3, h⟩ := bind_ok.1 h
  simp only [StateT.pure] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨⟨st, s4⟩, h4, h⟩ := bind_ok.1 h3
  obtain ⟨⟨di, s5⟩, h5, h4⟩ := bind_ok.1 h4
  obtain ⟨rfl, rfl⟩ := elabDeclarator_ptrs hq h5
  rw [ptrQ_fold _ _ _ hq] at h4
  have hsc := ptrDecl_scalar ptrs (.int k) c rfl
  generalize ptrDecl (.int k, c) ptrs = tc at h4 hsc ⊢
  obtain ⟨t, c'⟩ := tc
  simp only at hsc
  obtain ⟨f, fs, hids⟩ : ∃ f fs, s5.ids = f :: fs := by
    cases hi : s5.ids with
    | nil => rw [hi] at hl; simp at hl
    | cons f fs => exact ⟨f, fs, rfl⟩
  have hfn : isFunc t = false := by revert hsc; cases t <;> simp [scalarTy, isFunc]
  simp only [hfn, Bool.false_eq_true, ↓reduceIte] at h4
  simp only [StateT.bind] at h4
  obtain ⟨⟨u, s6⟩, h6, h4⟩ := bind_ok.1 h4
  cases checkFree_ok h6
  obtain ⟨⟨core, s7⟩, h7, h4⟩ := bind_ok.1 h4
  obtain ⟨rfl, hfr⟩ := localName_ok h7
  obtain ⟨⟨u2, s8⟩, h8, h4⟩ := bind_ok.1 h4
  simp only [bindId, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq, hids] at h8
  obtain ⟨-, rfl⟩ := h8
  simp only [bind, Except.bind] at h4
  obtain ⟨⟨⟨stmts, ty'⟩, s9⟩, h9, h4⟩ := bind_ok.1 h4
  obtain ⟨N, v0, s10, v, s11, val, h10, h11, h12, he9⟩ := autoInit_scalar hsc hi h9
  simp only [Prod.mk.injEq] at he9
  obtain ⟨rfl, rfl⟩ := he9
  simp only [bindId, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure] at h4
  rw [isComplete_scalar hsc] at h4
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.bind] at h4
  rw [alignedType_scalar hsc] at h4
  simp only [StateT.modifyGet, StateT.pure,
    pure, Except.pure] at h4
  obtain ⟨rfl, rfl⟩ := h4
  simp only [Bool.or_eq_false_iff] at hfr
  simp only [List.nil_append] at h
  refine ⟨core, by simpa using hfr.1, hfr.2, N, v0, s10, v, s11, val, s9, ?_, h11, h12, ?_⟩
  · simpa [bindIds, hids] using h10
  rcases hi9 : s9.ids with _ | ⟨f9, fs9⟩ <;> simp only [hi9] at h <;>
    rcases hb9 : s9.blocks with _ | ⟨b9, bs9⟩ <;> simp only [hb9] at h <;>
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;>
    exact ⟨rfl, by simp [bindIds, addBlock]⟩
theorem ldecl_some {d : Ast.Decl} {x : String} {t : CType} {c : Bool} {i : Option Ast.Init}
    (h : ldecl d = some (x, t, c, i)) : ∃ specs ptrs ks c0 k i0,
    d = .decl specs [⟨.mk ptrs (.ident x), i0⟩] ∧ i = i0.map unbrace ∧ primSpecs specs = some (ks, c0) ∧
      primKind ks = some k ∧ ptrs.all (·.all (· == "const")) = true ∧
      ptrDecl (.int k, c0) ptrs = (t, c) := by
  unfold ldecl at h
  split at h
  · rename_i specs ptrs x' i'
    rcases hp : primSpecs specs with _ | ⟨ks, c0⟩ <;> simp only [hp] at h
    · cases h
    rcases hk : primKind ks with _ | k <;> simp only [hk] at h
    · cases h
    split at h
    · rename_i hq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, ht, hc, rfl⟩ := h
      exact ⟨specs, ptrs, ks, c0, k, i', rfl, rfl, hp, hk, hq, by rw [← ht, ← hc]⟩
    · cases h
  · cases h

/-- A declaration of the fragment without an initializer, in a block:
the elaborator gives it a core object of its type, whose name no object
of the function or of the program has, binds its identifier to it in
the innermost scope, adds it to the objects of the innermost block, and
makes it indeterminate where the declaration is (§6.2.4p6). -/
theorem elabDecl_obj {d : Ast.Decl} {x : String} {t : CType} {c : Bool} {s s' : Elab.St}
    {out : List Stmt} (hd : ldecl d = some (x, t, c, none)) (hl : 2 ≤ s.ids.length)
    (h : elabDecl d s = .ok (out, s')) :
    ∃ core, out = [.uninit core t] ∧ core ∉ s.used ∧ s.isGlobalName core = false ∧
      s' = { s with
        used := core :: s.used
        ids := bindIds s.ids x (.var core ⟨t, c, false⟩ false)
        blocks := addBlock s.blocks core t } := by
  obtain ⟨specs, ptrs, ks, c0, k, i0, rfl, hi, hp, hk, hq, he⟩ := ldecl_some hd
  cases i0 with
  | some _ => cases hi
  | none => ?_
  have := elabDecl_prim hp hk hq hl h
  rw [he] at this
  exact this


/-- A declaration of the fragment with an expression as initializer, in a
block. -/
theorem elabDecl_init {d : Ast.Decl} {x : String} {t : CType} {c : Bool} {e : Ast.Expr}
    {s s' : Elab.St} {out : List Stmt} (hd : ldecl d = some (x, t, c, some (.expr e)))
    (hl : 2 ≤ s.ids.length) (h : elabDecl d s = .ok (out, s')) :
    ∃ core, core ∉ s.used ∧ s.isGlobalName core = false ∧
      ∃ n v0 s1 v s2 val s3,
      elabExpr n e { s with
        used := core :: s.used
        ids := bindIds s.ids x (.var core ⟨t, c, false⟩ false) } = .ok (v0, s1) ∧
      rval v0 s1 = .ok (v, s2) ∧ convertTo t v "initialization" s2 = .ok (val, s3) ∧
      out = [.expr (.assign t (.var core) val)] ∧
      s' = { s3 with
        ids := bindIds s3.ids x (.var core ⟨t, c, false⟩ false)
        blocks := addBlock s3.blocks core t } := by
  obtain ⟨specs, ptrs, ks, c0, k, i0, rfl, hi, hp, hk, hq, he⟩ := ldecl_some hd
  cases i0 with
  | none => cases hi
  | some i1 => ?_
  simp only [Option.map_some, Option.some.injEq] at hi
  have := elabDecl_primI hp hk hq hl hi.symm h
  rw [he] at this
  exact this

/-! ## The fragment does not depend on where objects are -/

variable {dm : DataModel} {σ : PEnv}

@[simp] theorem PEnv.erase_tags (σ : PEnv) : σ.erase.tags = σ.tags := rfl
@[simp] theorem PEnv.erase_cq (σ : PEnv) : σ.erase.cq = σ.cq := rfl
@[simp] theorem PEnv.erase_ret (σ : PEnv) : σ.erase.ret = σ.ret := rfl
@[simp] theorem PEnv.erase_ids (σ : PEnv) (x : String) :
    σ.erase.ids x = (σ.ids x).map PDen.erase := rfl

theorem constFree_erase {n : Nat} {t : CType} : constFree σ.erase n t = constFree σ n t := by
  induction n generalizing t <;> cases t <;> simp [constFree, *]

/-- The types of expressions do not depend on where objects are
(§6.5.1p2). -/
theorem qty_erase (e : Ast.Expr) : qty dm σ.erase e = qty dm σ e := by
  induction e using qty.induct (dm := dm) (σ := σ) <;>
    first
    | (rw [qty, qty]; simp_all [PDen.erase, constFree_erase]; done)
    | (rw [qty.eq_def, qty.eq_def]; try (split <;> simp_all))

theorem peffOk_erase : peffOk dm σ.erase = peffOk dm σ := by
  funext e; simp [peffOk, qty_erase]

theorem pcondOk_erase : pcondOk dm σ.erase = pcondOk dm σ := by
  funext e; simp [pcondOk, qty_erase]

theorem PDen.erase_erase (d : PDen) : d.erase.erase = d.erase := by cases d <;> rfl

theorem PEnv.erase_bind (σ : PEnv) (x : String) (t : CType) (c : Bool) :
    (σ.bind x (.obj t c default)).erase = σ.erase.bind x (.obj t c default) := by
  simp only [PEnv.erase, PEnv.bind]
  congr 1
  funext y
  split <;> rfl

theorem PEnv.erase_bind_erase (σ : PEnv) (x : String) (t : CType) (c : Bool) :
    (σ.erase.bind x (.obj t c default)).erase = (σ.bind x (.obj t c default)).erase := by
  simp only [PEnv.erase, PEnv.bind]
  congr 1
  funext y
  split
  · rfl
  · simp [Option.map_map, Function.comp_def, PDen.erase_erase]

theorem PEnv.erase_bind_obj (σ : PEnv) (x : String) (t : CType) (c : Bool) (p : Pointer) :
    (σ.bind x (.obj t c p)).erase = (σ.bind x (.obj t c default)).erase := by
  simp only [PEnv.erase, PEnv.bind]
  congr 1
  funext y
  split <;> rfl

theorem linitOk_erase {t : CType} {e : Ast.Expr} : linitOk dm σ.erase t e = linitOk dm σ t e := by
  simp [linitOk, qty_erase]

theorem ldeclOk_erase {x : String} {t : CType} : ldeclOk dm σ.erase x t = ldeclOk dm σ x t := rfl

mutual
/-- Whether a statement is of the fragment does not depend on where
objects are. -/
theorem lstmtOk_erase : ∀ (σ : PEnv) (st : Ast.Stmt), lstmtOk dm σ.erase st = lstmtOk dm σ st
  | σ, .expr none | σ, .break | σ, .continue | σ, .goto _ | σ, .return none => by simp [lstmtOk]
  | σ, .expr (some e) => by simp [lstmtOk, peffOk, qty_erase]
  | σ, .return (some e) => by simp [lstmtOk, retOk, qty_erase]
  | σ, .ifThen c t => by simp [lstmtOk, pcondOk, qty_erase, lstmtOk_erase σ t]
  | σ, .ifElse c t e => by
    simp [lstmtOk, pcondOk, qty_erase, lstmtOk_erase σ t, lstmtOk_erase σ e]
  | σ, .while c b => by simp [lstmtOk, pcondOk, qty_erase, lstmtOk_erase σ b]
  | σ, .doWhile b c => by simp [lstmtOk, pcondOk, qty_erase, lstmtOk_erase σ b]
  | σ, .for i c st b => by
    simp [lstmtOk, pcondOk_erase, peffOk_erase, lstmtOk_erase σ b]
  | σ, .compound items => by simp [lstmtOk, litemsOk_erase σ items]
  | σ, .labeled _ b => by simp [lstmtOk, lstmtOk_erase σ b]
  | σ, .default b => by simp [lstmtOk, lstmtOk_erase σ b]
  | σ, .case e b => by simp [lstmtOk, lstmtOk_erase σ b]
  | σ, .switch c b => by simp [lstmtOk, swKind, qty_erase, lstmtOk_erase σ b]
  | σ, .forDecl d c st b => by
    simp only [lstmtOk]
    split
    · rename_i x t k h
      rw [ldeclOk_erase, ← pcondOk_erase (σ := σ.erase.bind x (.obj t k default)),
        ← peffOk_erase (σ := σ.erase.bind x (.obj t k default)),
        ← lstmtOk_erase (σ.erase.bind x (.obj t k default)) b, PEnv.erase_bind_erase,
        pcondOk_erase, peffOk_erase, lstmtOk_erase (σ.bind x (.obj t k default)) b]
    · rename_i x t k e h
      rw [ldeclOk_erase, ← pcondOk_erase (σ := σ.erase.bind x (.obj t k default)),
        ← peffOk_erase (σ := σ.erase.bind x (.obj t k default)),
        ← linitOk_erase (σ := σ.erase.bind x (.obj t k default)),
        ← lstmtOk_erase (σ.erase.bind x (.obj t k default)) b, PEnv.erase_bind_erase,
        pcondOk_erase, peffOk_erase, linitOk_erase, lstmtOk_erase (σ.bind x (.obj t k default)) b]
    · rfl

theorem litemsOk_erase : ∀ (σ : PEnv) (items : List Ast.BlockItem),
    litemsOk dm σ.erase items = litemsOk dm σ items
  | σ, [] => rfl
  | σ, .stmt _ s :: rest => by simp [litemsOk, lstmtOk_erase σ s, litemsOk_erase σ rest]
  | σ, .decl _ d :: rest => by
    simp only [litemsOk]
    split
    · rename_i x t c h
      rw [ldeclOk_erase, ← litemsOk_erase (σ.erase.bind x (.obj t c default)) rest,
        PEnv.erase_bind_erase, litemsOk_erase (σ.bind x (.obj t c default)) rest]
    · rename_i x t c e h
      rw [ldeclOk_erase, ← litemsOk_erase (σ.erase.bind x (.obj t c default)) rest,
        PEnv.erase_bind_erase, litemsOk_erase (σ.bind x (.obj t c default)) rest,
        ← linitOk_erase (σ := σ.erase.bind x (.obj t c default)), PEnv.erase_bind_erase,
        linitOk_erase]
    · rfl
end

/-- A declaration of block items of the fragment. -/
theorem litemsOk_decl {l : Nat} {d : Ast.Decl} {rest : List Ast.BlockItem}
    (h : litemsOk dm σ (.decl l d :: rest) = true) :
    ∃ x t c i, ldecl d = some (x, t, c, i) ∧ ldeclOk dm σ x t = true ∧
      litemsOk dm (σ.bind x (.obj t c default)) rest = true := by
  simp only [litemsOk] at h
  split at h
  · rename_i x t c hd
    simp only [Bool.and_eq_true] at h
    exact ⟨x, t, c, none, hd, h.1, h.2⟩
  · rename_i x t c e hd
    simp only [Bool.and_eq_true] at h
    exact ⟨x, t, c, _, hd, h.1.1, h.2⟩
  · cases h

/-- A `for` statement with a declaration is of the fragment as the block
it is equivalent to is (§6.8.5.3p1). -/
theorem lstmtOk_forDecl {d : Ast.Decl} {c st : Option Ast.Expr} {b : Ast.Stmt} :
    lstmtOk dm σ (.forDecl d c st b) = litemsOk dm σ (forBlock d c st b) := by
  simp only [lstmtOk, forBlock, litemsOk]
  split <;> simp

/-- The block items after a declaration are of the fragment wherever
its object is. -/
theorem litemsOk_bind {x : String} {t : CType} {c : Bool} (p : Pointer)
    {items : List Ast.BlockItem} :
    litemsOk dm (σ.bind x (.obj t c p)) items = litemsOk dm (σ.bind x (.obj t c default)) items := by
  rw [← litemsOk_erase, PEnv.erase_bind_obj, litemsOk_erase]

/-- The initializer of a declaration is of the fragment wherever its
object is. -/
theorem linitOk_bind {x : String} {t t' : CType} {c : Bool} (p : Pointer) {e : Ast.Expr} :
    linitOk dm (σ.bind x (.obj t c p)) t' e = linitOk dm (σ.bind x (.obj t c default)) t' e := by
  rw [← linitOk_erase, PEnv.erase_bind_obj, linitOk_erase]

/-- The objects a block of the fragment declares have a positive size
that a `ptrdiff_t` holds (§6.2.6.1p2, §6.5.6p9). -/
theorem litemsOk_sizes (hs : PSane dm) :
    ∀ {σ : PEnv} {items : List Ast.BlockItem}, (∀ ci ∈ σ.tags, 0 < ci.size) →
    litemsOk dm σ items = true →
    ∀ t ∈ blockTys items, ∀ sz a, sizeAlign dm σ.tags t = some (sz, a) →
      0 < sz ∧ (sz : Int) ≤ dm.maxValue (pdKind dm)
  | _, [], _, _ => by simp [blockTys]
  | σ, .stmt _ s :: rest, hpos, h => by
    simp only [litemsOk, Bool.and_eq_true] at h
    simpa [blockTys] using litemsOk_sizes hs hpos h.2
  | σ, .decl _ d :: rest, hpos, h => by
    obtain ⟨x, t, c, i, hd, hok, hr⟩ := litemsOk_decl h
    have hr' := litemsOk_sizes hs (σ := σ.bind x (.obj t c default)) hpos hr
    simp only [blockTys, hd, List.mem_cons]
    rintro t' (rfl | ht') sz a hsa
    · simp only [ldeclOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
      obtain ⟨⟨-, hot⟩, hsz⟩ := hok
      obtain ⟨a', ha', hp⟩ := objTy_size hs σ.tags hpos t' hot
      rw [hsa] at ha' hsz
      simp only [Option.some.injEq, Prod.mk.injEq] at ha'
      simp only [Option.any_some, decide_eq_true_eq] at hsz
      exact ⟨ha'.1 ▸ hp, hsz⟩
    · exact hr' t' ht' sz a hsa

/-! ## Blocks with objects -/

open safecc.C.Interp

variable {ctx : Ctx Stmt} {env : C.Env}

/-- The core environment after the objects `D` of a block are allocated
at `ps`, as the core interpreter makes it. -/
def benv (D : List (Ident × CType)) (ps : List Pointer) (env : C.Env) : C.Env :=
  (D.zip ps).foldl (fun e dp => (dp.1.1, dp.2) :: e) env

/-- The allocations of the core interpreter `ids` are the objects at
`ps`: their lifetimes end as those of `ps`. -/
def KillsAs (ids : List AllocId) (ps : List Pointer) : Prop :=
  ∀ m, ids.foldl Mem.kill m = lkillM ps m

/-- A step of `allocObjects`. -/
def allocStep (ctx : Ctx Stmt) : C.Env × List AllocId → Ident × CType → Act (C.Env × List AllocId) :=
  fun (env, ids) (x, t) => do
    let (s, a) ← sizeAlignOf ctx t
    let (id, base) ← allocObject s a
    return ((x, ⟨.alloc id, base⟩) :: env, id :: ids)

theorem allocObjects_eq (D : List (Ident × CType)) :
    allocObjects ctx env D = D.foldlM (allocStep ctx) (env, []) := rfl

theorem sizeAlignOf_eq (hcd : ctx.dm = dm) (hct : ctx.tenv = σ.tags) {t : CType} {sz a : Nat}
    (h : sizeAlign dm σ.tags t = some (sz, a)) (m : Mem) :
    sizeAlignOf ctx t m = .ok ((sz, a), m) := by
  simp [sizeAlignOf, hcd, hct, h, pure, StateT.pure, Except.pure]

/-- Allocating the objects of a block, as the core interpreter does, is
allocating them as the semantics does (§6.2.4p6). -/
theorem allocFold_some (hcd : ctx.dm = dm) (hct : ctx.tenv = σ.tags) :
    ∀ (D : List (Ident × CType)) (env0 : C.Env) (ids0 : List AllocId) (m m1 : Mem)
      (ps : List Pointer), lalloc dm σ.tags m (D.map (·.2)) = some (m1, ps) →
    ∃ ids, D.foldlM (allocStep ctx) (env0, ids0) m = .ok ((benv D ps env0, ids ++ ids0), m1) ∧
      KillsAs ids ps ∧ ps.length = D.length
  | [], env0, ids0, m, m1, ps, h => by
    simp only [List.map_nil, lalloc, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, fun _ => rfl, rfl⟩
  | (x, t) :: D, env0, ids0, m, m1, ps, h => by
    simp only [List.map_cons, lalloc] at h
    rcases hs : sizeAlign dm σ.tags t with _ | ⟨sz, a⟩ <;> rw [hs] at h
    · cases h
    dsimp only at h
    rcases ha : m.alloc .object sz a false with _ | ⟨m', id⟩ <;> rw [ha] at h
    · cases h
    dsimp only at h
    rcases hr : lalloc dm σ.tags m' (D.map (·.2)) with _ | ⟨m2, ps'⟩ <;> rw [hr] at h
    · cases h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨ids, h1, h2, h3⟩ := allocFold_some hcd hct D ((x, ⟨.alloc id, m'.allocs[id]!.base⟩) :: env0)
      (id :: ids0) m' m2 ps' hr
    refine ⟨ids ++ [id], ?_, fun m0 => ?_, by simp [h3]⟩
    · rw [List.foldlM_cons]
      simp only [allocStep, bind, StateT.bind, Except.bind, sizeAlignOf_eq hcd hct hs]
      simp only [allocObject, ha, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
        StateT.get, set, MonadStateOf.set, StateT.set, pure, StateT.pure, Except.pure]
      rw [h1]
      simp [benv]
    · rw [List.foldl_append, h2]
      rfl

/-- The core environment `env` has the objects `D` of a block at `ps`. -/
def Pend (env : C.Env) : List (Ident × CType) → List Pointer → Prop
  | [], [] => True
  | d :: D, p :: ps => env.lookup d.1 = some p ∧ Pend env D ps
  | _, _ => False

theorem benv_old {c : Ident} : ∀ (D : List (Ident × CType)) (ps : List Pointer) (env : C.Env),
    c ∉ D.map (·.1) → (benv D ps env).lookup c = env.lookup c
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | d :: D, p :: ps, env, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    show (benv D ps ((d.1, p) :: env)).lookup c = _
    rw [benv_old D ps _ h.2]
    simp [List.lookup, beq_eq_false_iff_ne.2 h.1]

theorem benv_new : ∀ (D : List (Ident × CType)) (ps : List Pointer) (env : C.Env),
    (D.map (·.1)).Nodup → ps.length = D.length → Pend (benv D ps env) D ps
  | [], [], _, _, _ => trivial
  | d :: D, p :: ps, env, hn, hl => by
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨?_, benv_new D ps _ hn.2 (by simpa using hl)⟩
    show (benv D ps ((d.1, p) :: env)).lookup d.1 = _
    rw [benv_old D ps _ hn.1]
    simp [List.lookup]
  | [], _ :: _, _, _, hl | _ :: _, [], _, _, hl => by simp at hl

theorem Small.kill {m : Mem} (hm : Small dm m) (id : AllocId) : Small dm (m.kill id) := by
  intro a ha
  simp only [Mem.kill] at ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  simp only [List.getElem_modify]
  have hi' : i < m.allocs.length := by simpa using hi
  have := hm _ (List.getElem_mem hi')
  split <;> simpa using this

theorem Small.killAll {m : Mem} (hm : Small dm m) : ∀ ps : List Pointer, Small dm (lkillM ps m)
  | [] => hm
  | p :: ps => by
    show Small dm (match p.prov with
      | .alloc id => (lkillM ps m).kill id
      | .empty => lkillM ps m)
    cases p.prov with
    | alloc id => exact (Small.killAll hm ps).kill id
    | empty => exact Small.killAll hm ps

theorem Small.alloc {m m' : Mem} {sz a : Nat} {id : AllocId} (hm : Small dm m)
    (hs : 0 < sz) (hb : (sz : Int) ≤ dm.maxValue (pdKind dm))
    (h : m.alloc .object sz a false = some (m', id)) : Small dm m' := by
  unfold Mem.alloc at h
  dsimp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    intro b hb'
    simp only [List.mem_append, List.mem_singleton] at hb'
    rcases hb' with hb' | rfl
    · exact hm b hb'
    · simp only
      rw [Nat.max_eq_left hs]
      exact hb
  · cases h

theorem Small.ofLalloc {E : TypeEnv} :
    ∀ (ts : List CType) {m m1 : Mem} {ps : List Pointer}, Small dm m →
    (∀ t ∈ ts, ∀ sz a, sizeAlign dm E t = some (sz, a) → 0 < sz ∧ (sz : Int) ≤ dm.maxValue (pdKind dm)) →
    lalloc dm E m ts = some (m1, ps) → Small dm m1
  | [], _, _, _, hm, _, h => by
    simp only [lalloc, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; exact hm
  | t :: ts, m, m1, ps, hm, hb, h => by
    simp only [lalloc] at h
    rcases hs : sizeAlign dm E t with _ | ⟨sz, a⟩ <;> rw [hs] at h
    · cases h
    dsimp only at h
    rcases ha : m.alloc .object sz a false with _ | ⟨m', id⟩ <;> rw [ha] at h
    · cases h
    dsimp only at h
    rcases hr : lalloc dm E m' ts with _ | ⟨m2, ps'⟩ <;> rw [hr] at h
    · cases h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨h1, h2⟩ := hb t (List.mem_cons_self ..) sz a hs
    exact Small.ofLalloc ts (hm.alloc h1 h2 ha) (fun t' ht' => hb t' (List.mem_cons_of_mem _ ht')) hr

/-- A block with objects runs as the core interpreter allocates them,
runs its body and ends their lifetimes (§6.2.4p6). -/
theorem exec_block (f : Nat) (D : List (Ident × CType)) (body : Stmt) (t : Option Label) (m : Mem) :
    execStmt ctx env (f + 1) (.block D body) t m =
      match allocObjects ctx env D m with
      | .error e => .error e.toStop
      | .ok ((env', ids), m1) =>
        match execStmt ctx env' f body t m1 with
        | .error e => .error e
        | .ok (o, m2) => .ok (o, ids.foldl Mem.kill m2) := by
  rw [execStmt]
  simp only [bind, StateT.bind, act]
  rcases h1 : allocObjects ctx env D m with e | ⟨⟨env', ids⟩, m1⟩
  · simp only [Except.bind]
  · rcases h2 : execStmt ctx env' f body t m1 with e | ⟨o, m2⟩
    · simp only [h2, Except.bind]
    · simp only [h2, Except.bind, killAll, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.pure, StateT.pure]
      cases o <;> rfl

/-- A declaration without an initializer makes its object indeterminate
(§6.2.4p6). -/
theorem exec_uninit (hcd : ctx.dm = dm) (hct : ctx.tenv = σ.tags) {f : Nat} {c : Ident} {t : CType}
    {p : Pointer} {m : Mem} {sz a : Nat} (hp : (env.lookup c <|> ctx.globals.lookup c) = some p)
    (hs : sizeAlign dm σ.tags t = some (sz, a)) :
    execStmt ctx env (f + 1) (.uninit c t) none m =
      match lundef dm σ.tags m p t with
      | .ok m' => .ok (.normal, m')
      | .error u => .error (.ub u) := by
  rw [execStmt]
  simp only [bind, StateT.bind, act, uninitVar, lookupVar, hp, uninitAt, sizeAlignOf, hcd, hct, hs,
    lundef, pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get, StateT.get, liftUB, set,
    MonadStateOf.set, StateT.set]
  rcases h : m.storeBytes p (List.replicate sz .uninit) a with u | m' <;>
    simp [h, Except.bind, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.pure, pure,
      Except.pure, bind, Except.bind] <;> rfl

end safecc.Front.Sem
