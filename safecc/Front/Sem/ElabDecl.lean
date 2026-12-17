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

/-- The size of an array declarator of the fragment, an integer constant
(§6.6p6). -/
theorem elabICE_lit {n : Nat} {v : Nat} {k : IntKind} {w : String} {s s' : Elab.St}
    {r : IntKind × Int} (h : elabICE n (.const (.int v k)) w s = .ok (r, s')) :
    s' = s ∧ r = (k, (v : Int)) := by
  cases n with
  | zero => rw [elabICE] at h; exact absurd h err_ok
  | succ n =>
  rw [elabICE] at h
  simp only [bind, StateT.bind, Except.bind] at h
  cases n with
  | zero =>
    rw [elabExpr] at h; simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind,
      get, getThe, MonadStateOf.get, StateT.get, Except.bind, StateT.lift, pure, Except.pure] at h
  | succ n =>
  rw [elabExpr] at h
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, Except.bind, StateT.pure] at h
  rw [rval_plain rfl rfl] at h
  simp only at h
  rcases hc : Elab.cval (.intConst k ↑v) s with _ | ⟨cv, s2⟩ <;> rw [hc] at h
  · cases h
  simp only [Elab.cval, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
    pure, StateT.pure, Except.pure, Except.bind, Except.ok.injEq, Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  dsimp only at h
  simp only [Elab.constVal] at h
  by_cases hin : s.dm.inRange k ↑v
  · simp only [hin, decide_true, ↓reduceIte, StateT.pure, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    exact ⟨h.2.symm, h.1.symm⟩
  · simp only [hin, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    exact absurd h err_ok

/-- An array declarator of the fragment. -/
theorem ldirect_array {t t' : CType} {d : Ast.DirectDecl} {qs : List String}
    {sz : Option Ast.Expr} {x : String} (h : ldirect t (.array d qs sz) = some (x, t')) :
    ∃ v k, qs = [] ∧ sz = some (.const (.int v k)) ∧ 0 < v ∧
      ldirect (.array t v) d = some (x, t') := by
  unfold ldirect at h
  split at h
  · rename_i heq; cases heq
  · rename_i heq
    simp only [Ast.DirectDecl.array.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    split at h
    · exact ⟨_, _, rfl, rfl, by assumption, h⟩
    · cases h
  · cases h

/-- The elaborator gives the type of `ldirect` to a direct declarator of
the fragment (§6.7.6.2p3). -/
theorem elabDirect_ldirect : ∀ (dd : Ast.DirectDecl) (n : Nat) (q : QType) {s s' : Elab.St}
    {di : DeclInfo} {x : String} {t : CType}, ldirect q.ty dd = some (x, t) →
    elabDirect n q dd s = .ok (di, s') → s' = s ∧ di = { name := some x, ty := { q with ty := t } }
  | .ident y, n, q, s, s', di, x, t, hd, h => by
    simp only [ldirect, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    cases n with
    | zero => rw [elabDirect] at h; exact absurd h err_ok
    | succ n =>
      rw [elabDirect] at h
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨h.2.symm, h.1.symm⟩
  | .array d qs sz, n, q, s, s', di, x, t, hd, h => by
    obtain ⟨v, k0, rfl, rfl, hv, hd⟩ := ldirect_array hd
    cases n with
    | zero => rw [elabDirect] at h; exact absurd h err_ok
    | succ n =>
      rw [elabDirect] at h
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind,
        StateT.bind, Except.bind] at h
      rw [show isComplete q.ty s = .ok ((sizeAlign s.dm s.tenv q.ty).isSome, s) from rfl] at h
      dsimp only at h
      split at h
      · exact absurd h err_bind_ok
      simp only [StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure,
        bind, Except.bind] at h
      split at h
      · exact absurd h err_bind_ok
      obtain ⟨⟨len, s2⟩, h1, h⟩ := bind_ok.1 h
      simp only [StateT.bind] at h1
      obtain ⟨⟨r, s3⟩, h3, h1⟩ := bind_ok.1 h1
      obtain ⟨rfl, rfl⟩ := elabICE_lit h3
      have hv' : ¬ ((v : Int) ≤ 0) := by omega
      simp only [hv', ↓reduceIte, StateT.pure, pure, Except.pure, Int.toNat_natCast,
        Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := elabDirect_ldirect d n _ hd h
      exact ⟨rfl, rfl⟩
  | .none, _, _, _, _, _, _, _, hd, _ | .paren _, _, _, _, _, _, _, _, hd, _
  | .func .., _, _, _, _, _, _, _, hd, _ => by
    simp [ldirect] at hd
/-- The elaborator gives the type of `ldirect` to a declarator of the
fragment (§6.7.6.1p1, §6.7.6.2p3). -/
theorem elabDeclarator_ldirect {n : Nat} {base : QType} {ptrs : List (List String)}
    {dd : Ast.DirectDecl} {x : String} {t : CType} {s s' : Elab.St} {di : DeclInfo}
    (hq : ptrs.all (·.all (· == "const")) = true)
    (hd : ldirect (ptrs.foldl ptrQ base).ty dd = some (x, t))
    (h : elabDeclarator n base (.mk ptrs dd) s = .ok (di, s')) :
    s' = s ∧ di = { name := some x, ty := { ptrs.foldl ptrQ base with ty := t } } := by
  cases n with
  | zero => rw [elabDeclarator] at h; exact absurd h err_ok
  | succ n =>
  rw [elabDeclarator] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [forIn_yield _ _ ptrQ] at h
  · exact elabDirect_ldirect dd n _ hd h
  · intro q hq' b s
    have hc : q.all (· == "const") = true := List.all_eq_true.1 hq q hq'
    have ha : q.contains "_Atomic" = false := allConst_contains hc (by decide)
    simp only [ha, Bool.false_eq_true, ↓reduceIte, allConst_countOf hc, Option.isSome_none]
    rfl

/-- Integer and pointer types and arrays of them, those of the objects
the declarations of the fragment declare. -/
def plainTy : CType → Bool
  | .int _ | .pointer .. => true
  | .array t n => n != 0 && plainTy t
  | _ => false

theorem ldirect_plain : ∀ {t t' : CType} (dd : Ast.DirectDecl) {x : String},
    plainTy t = true → ldirect t dd = some (x, t') → plainTy t' = true
  | _, _, .ident _, _, ht, h => by
    simp only [ldirect, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact ht
  | _, _, .array d _ _, _, ht, h => by
    obtain ⟨v, _, rfl, rfl, hv, h⟩ := ldirect_array h
    exact ldirect_plain d (by simp [plainTy, ht]; omega) h
  | _, _, .none, _, _, h | _, _, .paren _, _, _, h | _, _, .func .., _, _, h => by
    simp [ldirect] at h

/-- A declarator of the fragment gives its identifier the type of the
specifiers and pointers, or an array type. -/
theorem ldirect_cases : ∀ {t t' : CType} (dd : Ast.DirectDecl) {x : String},
    ldirect t dd = some (x, t') → (dd = .ident x ∧ t' = t) ∨ ∃ e n, t' = .array e n
  | _, _, .ident _, _, h => by
    simp only [ldirect, Option.some.injEq, Prod.mk.injEq] at h
    exact .inl ⟨by rw [h.1], h.2.symm⟩
  | _, _, .array d _ _, _, h => by
    obtain ⟨v, _, rfl, rfl, -, h⟩ := ldirect_array h
    rcases ldirect_cases d h with ⟨-, rfl⟩ | h
    · exact .inr ⟨_, _, rfl⟩
    · exact .inr h
  | _, _, .none, _, h | _, _, .paren _, _, h | _, _, .func .., _, h => by simp [ldirect] at h

theorem plainTy_ptrDecl : ∀ (ptrs : List (List String)) (t : CType) (c : Bool),
    plainTy t = true → plainTy (ptrDecl (t, c) ptrs).1 = true
  | [], _, _, h => h
  | _ :: qs, _, _, _ => plainTy_ptrDecl qs _ _ rfl

theorem plain_sizeAlign {dm : DataModel} {E : TypeEnv} :
    ∀ {t : CType}, plainTy t = true → ∃ sz a, sizeAlign dm E t = some (sz, a)
  | .int _, _ => ⟨_, _, rfl⟩
  | .pointer .., _ => ⟨_, _, rfl⟩
  | .array t n, h => by
    simp only [plainTy, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨sz, a, e⟩ := plain_sizeAlign (dm := dm) (E := E) h.2
    exact ⟨n * sz, a, by simp [sizeAlign, h.1, e]⟩

theorem hasBitFields_plain {s : Elab.St} : ∀ (n : Nat) {t : CType}, plainTy t = true →
    hasBitFields s n t = false
  | 0, _, _ => by simp [hasBitFields]
  | n + 1, .int _, _ | n + 1, .pointer .., _ => by simp [hasBitFields]
  | n + 1, .array t _, h => by
    simp only [plainTy, Bool.and_eq_true] at h
    simp only [hasBitFields]; exact hasBitFields_plain n h.2

theorem bitZero_plain {t : CType} (ht : plainTy t = true) (lv : Expr) (s : Elab.St) :
    bitZero fuel t lv s = .ok ([], s) := by
  rw [show fuel = 99999 + 1 from rfl, bitZero]
  simp [hasBitFields_plain _ ht, get, getThe, MonadStateOf.get, StateT.get, bind,
    StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

theorem isComplete_plain {t : CType} (ht : plainTy t = true) (s : Elab.St) :
    isComplete t s = .ok (true, s) := by
  obtain ⟨sz, a, e⟩ := plain_sizeAlign (dm := s.dm) (E := s.tenv) ht
  simp [isComplete, e, get, getThe, MonadStateOf.get, StateT.get,
    bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

theorem alignedType_plain {t : CType} (ht : plainTy t = true) (s : Elab.St) :
    alignedType t 0 s = .ok (t, s) := by
  obtain ⟨sz, a, e⟩ := plain_sizeAlign (dm := s.dm) (E := s.tenv) ht
  simp [alignedType, alignOf, e, get, getThe, MonadStateOf.get,
    StateT.get, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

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

theorem elabDecl_prim {specs : List Ast.Spec} {ptrs : List (List String)} {dd : Ast.DirectDecl}
    {x : String} {t : CType} {s s' : Elab.St} {out : List Stmt}
    {ks : List String} {c : Bool} {k : IntKind}
    (hp : primSpecs specs = some (ks, c)) (hk : primKind ks = some k)
    (hq : ptrs.all (·.all (· == "const")) = true) (hl : 2 ≤ s.ids.length)
    (hdd : ldirect (ptrDecl (.int k, c) ptrs).1 dd = some (x, t))
    (h : elabDecl (.decl specs [⟨.mk ptrs dd, none⟩]) s = .ok (out, s')) :
    ∃ core, out = [.uninit core t] ∧ core ∉ s.used ∧
      s.isGlobalName core = false ∧
      s' = { s with
        used := core :: s.used
        ids := bindIds s.ids x (.var core ⟨t, (ptrDecl (.int k, c) ptrs).2, false⟩ false)
        blocks := addBlock s.blocks core t } := by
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
  obtain ⟨rfl, rfl⟩ := elabDeclarator_ldirect hq (by rw [ptrQ_fold _ _ _ hq]; exact hdd) h5
  rw [ptrQ_fold _ _ _ hq] at h4
  have hsc : plainTy t = true := ldirect_plain dd (plainTy_ptrDecl ptrs (.int k) c rfl) hdd
  generalize (ptrDecl (.int k, c) ptrs).2 = c' at h4 ⊢
  obtain ⟨f, fs, hids⟩ : ∃ f fs, s5.ids = f :: fs := by
    cases hi : s5.ids with
    | nil => rw [hi] at hl; simp at hl
    | cons f fs => exact ⟨f, fs, rfl⟩
  have hfn : isFunc t = false := by revert hsc; cases t <;> simp [plainTy, isFunc]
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
  rw [bitZero_plain hsc] at h4
  simp only [bind, Except.bind] at h4
  rw [isComplete_plain hsc] at h4
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.bind] at h4
  rw [alignedType_plain hsc] at h4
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
/-! ## Initializer lists of arrays (§6.7.9p17–p21)

The elaborator's leaves of a list of expressions for an array of scalars,
and the stores `autoStores` makes of them: the elements the list leaves
out are zeroed first (§6.7.9p10, p21), then the elements it gives are
stored in order. -/

theorem initObject_scalar {e : Ast.Expr} : ∀ (n : Nat) {t : CType} {off : Nat} {lv : Expr}
    {i : Ast.Init} {s s' : Elab.St} {r : List Leaf × Nat}, scalarTy t = true →
    unbrace i = .expr e → initObject n t off lv i s = .ok (r, s') →
    ∃ n' v0 s1 v s2 val, elabExpr n' e s = .ok (v0, s1) ∧ rval v0 s1 = .ok (v, s2) ∧
      convertTo t v "initialization" s2 = .ok (val, s') ∧
      r = ([{ off := off, ty := t, lv := lv, val := val }], 0)
  | 0, _, _, _, _, _, _, _, _, _, h => by rw [initObject] at h; exact absurd h err_ok
  | n + 1, t, off, lv, i, s, s', r, ht, hi, h => by
    rcases unbrace_expr hi with rfl | ⟨b, rfl⟩
    · rw [initObject] at h
      rotate_left
      all_goals try (intros; subst_vars; simp [scalarTy] at ht; done)
      simp only [bind, StateT.bind, Except.bind] at h
      obtain ⟨⟨v0, s1⟩, h2, h1⟩ := bind_ok.1 h
      obtain ⟨⟨v, s2⟩, h3, h1⟩ := bind_ok.1 h1
      obtain ⟨⟨val, s4⟩, h4, h1⟩ := bind_ok.1 h1
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨n, v0, s1, v, s2, val, h2, h3, h4, rfl⟩
    · rw [initObject] at h
      rotate_left
      all_goals try (intros; subst_vars; simp [scalarTy] at ht; done)
      exact initObject_scalar n ht rfl h

/-- The leaves of the expressions `es` for the elements `j`, `j + 1`, …
of an array at `off` whose elements have type `elem`: each expression
elaborated, rvalue, converted to the element type (§6.7.9p11). -/
def LeavesOf (elem : CType) (lv : Expr) (off : Nat) : Nat → List Ast.Expr → Elab.St → List Leaf →
    Elab.St → Prop
  | _, [], s, ls, s' => ls = [] ∧ s' = s
  | j, e :: es, s, ls, s' => ∃ sz n v0 s1 v s2 val s3 ls', sizeOf elem s = .ok (sz, s) ∧
    elabExpr n e s = .ok (v0, s1) ∧ rval v0 s1 = .ok (v, s2) ∧
    convertTo elem v "initialization" s2 = .ok (val, s3) ∧
    ls = { off := off + j * sz, ty := elem, lv := elemLv s.dm elem lv j, val := val } :: ls' ∧
    LeavesOf elem lv off (j + 1) es s3 ls' s'

theorem listExprs_cons {it : Ast.InitItem} {items : List Ast.InitItem} {es : List Ast.Expr}
    (h : listExprs (it :: items) = some es) :
    ∃ i e es', it = .mk [] i ∧ unbrace i = .expr e ∧ listExprs items = some es' ∧ es = e :: es' := by
  rcases it with ⟨_ | ⟨d, ds⟩, i⟩
  · simp only [listExprs] at h
    split at h
    · rename_i e he
      obtain ⟨es', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨i, e, es', rfl, he, h1, rfl⟩
    · cases h
  · simp [listExprs] at h

theorem sizeOf_scalar {t : CType} (ht : scalarTy t = true) (s : Elab.St) :
    sizeOf t s = .ok ((sizeAlign s.dm s.tenv t).elim 0 (·.1), s) := by
  cases t <;> simp_all [scalarTy, Elab.sizeOf, sizeAlign, get, getThe, MonadStateOf.get, StateT.get,
    bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

theorem fieldObject_arr {elem : CType} {len off : Nat} {lv : Expr} {j : Nat} {s : Elab.St}
    (ht : scalarTy elem = true) :
    fieldObject (.array elem len) off lv j s =
      .ok ((off + j * (sizeAlign s.dm s.tenv elem).elim 0 (·.1), elem, elemLv s.dm elem lv j,
        none, j), s) := by
  unfold fieldObject
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind, pure,
    Except.pure]
  rw [sizeOf_scalar ht]
  rfl

theorem initItems_arr {elem : CType} {len off : Nat} {lv : Expr} (hsc : scalarTy elem = true) :
    ∀ (items : List Ast.InitItem) (es : List Ast.Expr) (n j used : Nat) (first : Bool)
      (acc : List Leaf) (s s' : Elab.St) (r : List Leaf × List Ast.InitItem × Nat),
    listExprs items = some es → j + es.length ≤ len →
    initItems n (.array elem len) off lv items true first j used len false acc s = .ok (r, s') →
    ∃ ls u, LeavesOf elem lv off j es s ls s' ∧ r = (acc ++ ls, [], u)
  | [], es, n, j, used, first, acc, s, s', r, hes, hj, h => by
    simp only [listExprs, Option.some.injEq] at hes
    subst hes
    cases n with
    | zero => rw [initItems] at h; exact absurd h err_ok
    | succ n =>
      rw [initItems] at h <;> try (simp; done)
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], used, ⟨rfl, rfl⟩, by simp⟩
  | it :: items, es, n, j, used, first, acc, s, s', r, hes, hj, h => by
    obtain ⟨i, e, es', rfl, hi, hes', rfl⟩ := listExprs_cons hes
    cases n with
    | zero => rw [initItems] at h; exact absurd h err_ok
    | succ n =>
      rw [initItems] at h <;> try (simp; done)
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
      have hjl : (!false && decide (j ≥ len)) = false := by
        simp only [List.length_cons] at hj; simp; omega
      simp only [hjl, Bool.false_eq_true, ↓reduceIte, StateT.bind] at h
      rw [fieldObject_arr hsc] at h
      obtain ⟨⟨fo, s0⟩, h0, h⟩ := bind_ok.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h0
      obtain ⟨rfl, rfl⟩ := h0
      dsimp only at h
      have hsz := sizeOf_scalar hsc s
      have key : ∀ {r1 : List Leaf × Nat} {s1 : Elab.St},
          initObject n elem (off + j * (sizeAlign s.dm s.tenv elem).elim 0 (·.1))
            (elemLv s.dm elem lv j) i s = .ok (r1, s1) →
          initItems n (elem.array len) off lv items true false (j + 1) (max used (j + 1)) len false
            (acc ++ r1.1) s1 = .ok (r, s') →
          ∃ ls u, LeavesOf elem lv off j (e :: es') s ls s' ∧ r = (acc ++ ls, [], u) := by
        intro r1 s1 h1 h2
        obtain ⟨n', v0, s2, v, s3, val, h5, h6, h7, rfl⟩ := initObject_scalar n hsc hi h1
        simp only [List.length_cons] at hj
        obtain ⟨ls, u, hL, rfl⟩ :=
          initItems_arr hsc items es' n (j + 1) _ false _ s1 s' r hes' (by omega) h2
        exact ⟨_ :: ls, u, ⟨_, n', v0, s2, v, s3, val, s1, ls, hsz, h5, h6, h7, rfl, hL⟩,
          by simp⟩
      rcases unbrace_expr hi with rfl | ⟨b, rfl⟩
      · cases elem <;> simp only [scalarTy, Bool.false_eq_true] at hsc <;>
          simp only [StateT.bind, StateT.pure, pure, Except.pure] at h <;>
          obtain ⟨⟨b0, s0⟩, h0, h⟩ := bind_ok.1 h <;>
          simp only [Except.ok.injEq, Prod.mk.injEq] at h0 <;> obtain ⟨rfl, rfl⟩ := h0 <;>
          simp only [↓reduceIte] at h <;>
          obtain ⟨⟨r1, s1⟩, h1, h2⟩ := bind_ok.1 h <;> exact key h1 h2
      · obtain ⟨⟨r1, s1⟩, h1, h2⟩ := bind_ok.1 h
        exact key h1 h2

theorem forIn_eq {α β : Type} (l : List α) (init : β) {f : α → β → E (ForInStep β)}
    {s : Elab.St} (g : α → β → β)
    (hf : ∀ a ∈ l, ∀ b, f a b s = .ok (.yield (g a b), s)) :
    forIn l init f s = .ok (l.foldl (fun b a => g a b) init, s) := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forIn_cons, bind, StateT.bind, Except.bind]
    rw [hf a (List.mem_cons_self ..) init]
    exact ih _ fun a ha b => hf a (List.mem_cons_of_mem _ ha) b

/-- A loop of the elaborator whose body leaves the state alone and does
not fail, on the elements of the list: its result is the fold. -/
theorem forIn_ok {α β : Type} {l : List α} {init : β} {f : α → β → E (ForInStep β)}
    {s s' : Elab.St} {r : β} (h : forIn l init f s = .ok (r, s')) (g : α → β → β)
    (hf : ∀ a ∈ l, ∀ b, f a b s = .ok (.yield (g a b), s)) :
    r = l.foldl (fun b a => g a b) init ∧ s' = s := by
  induction l generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  | cons a l ih =>
    simp only [List.forIn_cons, bind, StateT.bind, Except.bind] at h
    rw [hf a (List.mem_cons_self ..) init] at h
    exact ih h fun a ha b => hf a (List.mem_cons_of_mem _ ha) b

theorem resolveUnions_none {leaves : List Leaf} {s s' : Elab.St} {r : List Leaf × Picks}
    (hp : ∀ l ∈ leaves, l.pick = none) (h : resolveUnions leaves s = .ok (r, s')) :
    r = (leaves, []) ∧ s' = s := by
  unfold resolveUnions at h
  simp only [bind, StateT.bind, Except.bind] at h
  obtain ⟨⟨⟨out, picks⟩, s1⟩, h1, h3⟩ := bind_ok.1 h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨h2, rfl⟩ := forIn_ok h1 (fun l b => (b.1.push l, b.2)) (fun a ha b => by
    simp [hp a ha, pure, StateT.pure, Except.pure])
  have hfold : ∀ (l : List Leaf) (a : Array Leaf) (ps : Picks),
      List.foldl (fun b x => (b.1.push x, b.2)) (a, ps) l = (a ++ l.toArray, ps) := by
    intro l; induction l with
    | nil => simp
    | cons x l ih => intro a ps; simp [ih]
  rw [hfold] at h2
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  simp

theorem bind_of {α β : Type} {m : E α} {k : α → E β} {s s' : Elab.St} {a : α}
    (hm : m s = .ok (a, s')) : (m >>= k) s = k a s' := by
  simp only [bind, StateT.bind, Except.bind, hm]

theorem foldl_filter_map {α β : Type} (p : α → Bool) (f : α → β) : ∀ (l : List α) (acc : List β),
    l.foldl (fun b a => if p a = true then b ++ [f a] else b) acc = acc ++ (l.filter p).map f
  | [], acc => by simp
  | a :: l, acc => by
    cases h : p a <;> simp [h, foldl_filter_map p f l]

theorem foldl_cons_rev {α β : Type} (f : α → β) : ∀ (l : List α) (acc : List β),
    l.foldl (fun b a => f a :: b) acc = (l.map f).reverse ++ acc
  | [], acc => by simp
  | a :: l, acc => by simp [foldl_cons_rev f l]

theorem filter_range_ge {k : Nat} : ∀ {n : Nat}, k ≤ n →
    (List.range n).filter (fun i => !decide (i < k)) = List.range' k (n - k)
  | 0, h => by obtain rfl : k = 0 := by omega
               simp
  | n + 1, h => by
    rw [List.range_succ, List.filter_append]
    rcases Nat.lt_or_ge n k with hn | hn
    · obtain rfl : k = n + 1 := by omega
      simp only [Nat.sub_self, List.range'_zero]
      rw [List.filter_eq_nil_iff.2 (by simp; omega)]
      simp
    · rw [filter_range_ge hn, show n + 1 - k = (n - k) + 1 by omega, List.range'_concat]
      simp [show k + (n - k) = n by omega]; omega

theorem foldl_append_map {α β : Type} (f : α → β) : ∀ (l : List α) (acc : List β),
    l.foldl (fun b a => b ++ [f a]) acc = acc ++ l.map f
  | [], acc => by simp
  | a :: l, acc => by simp [foldl_append_map f l]

theorem scalarLeaves_arr {elem : CType} {len : Nat} {lv : Expr} (hsc : scalarTy elem = true)
    (picks : Picks) (s : Elab.St) :
    scalarLeaves picks fuel (.array elem len) 0 lv s =
      .ok ((List.range len).map fun i =>
        (i * (sizeAlign s.dm s.tenv elem).elim 0 (·.1), elem, elemLv s.dm elem lv i), s) := by
  rw [show fuel = 99999 + 1 from rfl, scalarLeaves]
  simp only [bind, StateT.bind, Except.bind, subCount, pure, StateT.pure, Except.pure]
  rw [forIn_eq _ _ (fun i acc => acc ++ [(i * (sizeAlign s.dm s.tenv elem).elim 0 (·.1), elem,
    elemLv s.dm elem lv i)]) fun i _ acc => ?_]
  · simp only [foldl_append_map, List.nil_append]
  have hsl : scalarLeaves picks 99999 elem (i * (sizeAlign s.dm s.tenv elem).elim 0 (·.1))
      (elemLv s.dm elem lv i) s = .ok ([(i * (sizeAlign s.dm s.tenv elem).elim 0 (·.1), elem,
        elemLv s.dm elem lv i)], s) := by
    rw [show (99999 : Nat) = 99998 + 1 from rfl, scalarLeaves] <;>
      try (intros; subst_vars; simp [scalarTy] at hsc; done)
    cases elem <;> simp_all [scalarTy, pure, StateT.pure, Except.pure]
  simp only [subObject, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
    Except.bind, pure, StateT.pure, Except.pure]
  rw [sizeOf_scalar hsc]
  simp only [Nat.zero_add]
  rw [hsl]

/-- The zero of a scalar type, as `zeroOf` gives it (§6.7.9p10). -/
def zeroE (t : CType) : Expr :=
  match t with
  | .int k => .intConst k 0
  | _ => .nullPtr t

theorem autoStores_arr {elem : CType} {len k : Nat} {c' : Bool} {lv : Expr} {used : Nat}
    {leaves : List Leaf} {s s' : Elab.St} {r : List Expr × CType}
    (hsc : scalarTy elem = true) (hk : k ≤ len) (hlen : 0 < len)
    (hpos : 0 < (sizeAlign s.dm s.tenv elem).elim 0 (·.1))
    (hoff : leaves.map (·.off) = (List.range k).map (· * (sizeAlign s.dm s.tenv elem).elim 0 (·.1)))
    (hty : ∀ l ∈ leaves, l.ty = elem ∧ l.pick = none ∧ l.bits = none)
    (h : autoStores { ty := .array elem len, const := c' } lv leaves used s = .ok (r, s')) :
    s' = s ∧ r = ((List.range' k (len - k)).map (fun i => .assign elem (elemLv s.dm elem lv i) (zeroE elem)) ++
      leaves.map (fun l => .assign elem l.lv l.val), .array elem len) := by
  simp only [autoStores] at h
  obtain ⟨⟨⟨leaves', picks⟩, s1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨h0, rfl⟩ := resolveUnions_none (fun l hl => (hty l hl).2.1) h1
  cases h0
  obtain ⟨len', rfl⟩ : ∃ l', len = l' + 1 := ⟨len - 1, by omega⟩
  have hw : leaves.any (fun l => l.off == 0 && l.ty == .array elem (len' + 1)) = false := by
    rw [List.any_eq_false]
    intro l hl
    rw [(hty l hl).1]
    cases elem <;> simp_all [scalarTy]
  have hpl : plainTy (.array elem (len' + 1)) = true := by
    cases elem <;> simp_all [scalarTy, plainTy]
  simp only [completeArray, hw, Bool.not_false, Bool.and_true, ↓reduceIte
    ] at h
  rw [bind_of (bitZero_plain hpl lv s1)] at h
  generalize hsz : (sizeAlign s1.dm s1.tenv elem).elim 0 (·.1) = sz at hpos hoff
  rw [bind_of (forIn_eq leaves [] (g := fun l cov => (l.off, sz) :: cov) ?hc)] at h
  case hc =>
    intro l hl cov
    obtain ⟨h1, -, h3⟩ := hty l hl
    simp only [h3, h1, Option.isNone_none, ↓reduceIte, bind, StateT.bind, Except.bind]
    rw [sizeOf_scalar hsc, hsz]; rfl
  rw [bind_of (scalarLeaves_arr hsc _ _), hsz] at h
  generalize hcov : List.foldl (fun b a => (a.off, sz) :: b) [] leaves = cov at h
  rw [bind_of (forIn_eq _ [] (g := fun x out =>
    if (!cov.any fun c => decide (c.1 < x.1 + sz) && decide (x.1 < c.1 + c.2)) = true then
      out ++ [.assign elem x.2.2 (zeroE elem)] else out) ?hz)] at h
  case hz =>
    intro x hx out
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    rw [bind_of (sizeOf_scalar hsc s1), hsz]
    have hz : zeroOf elem s1 = .ok (zeroE elem, s1) := by
      cases elem <;> simp_all [scalarTy, zeroOf, zeroE, pure, StateT.pure, Except.pure]
    by_cases hc : (!cov.any fun c => decide (c.1 < i * sz + sz) && decide (i * sz < c.1 + c.2)) = true
    · simp only [hc, ↓reduceIte]
      rw [bind_of hz, bind_of (bind_of (assignEV_plain (l := { e := elemLv s1.dm elem lv i, t := elem, lv := true })
        rfl rfl s1))]
      rfl
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [bind_of (forIn_eq _ _ (g := fun l out => out ++ [.assign elem l.lv l.val]) ?hl)] at h
  case hl =>
    intro l hl out
    obtain ⟨h1, -, h3⟩ := hty l hl
    simp only [bind, StateT.bind, Except.bind, h1, h3]
    rw [assignEV_plain (l := { e := l.lv, t := elem, lv := true, bits := none }) rfl rfl]
    rfl
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, -⟩, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  have hcv : cov = ((List.range k).map fun j => (j * sz, sz)).reverse := by
    rw [← hcov, foldl_cons_rev, List.append_nil]
    congr 1
    have := congrArg (List.map fun o => (o, sz)) hoff
    simpa [List.map_map, Function.comp_def] using this
  have hc : ∀ i, (!cov.any fun c => decide (c.1 < i * sz + sz) && decide (i * sz < c.1 + c.2)) =
      !decide (i < k) := by
    intro i
    rw [hcv]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [List.any_reverse, List.any_map, List.any_eq_true, List.mem_range,
      Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, h1, h2⟩
      have e1 : j < i + 1 := by
        apply Nat.lt_of_mul_lt_mul_right (a := sz); rw [Nat.succ_mul]; exact h1
      have e2 : i < j + 1 := by
        apply Nat.lt_of_mul_lt_mul_right (a := sz); rw [Nat.succ_mul]; exact h2
      omega
    · intro hi
      exact ⟨i, hi, by omega, by
        have := Nat.mul_le_mul_right sz (Nat.le_refl i); omega⟩
  rw [foldl_append_map (fun l : Leaf => Expr.assign elem l.lv l.val), foldl_filter_map]
  simp only [List.filter_map, List.map_map, Function.comp_def, hc, List.nil_append]
  rw [filter_range_ge hk]

theorem initList_arr {elem : CType} {len off : Nat} {lv : Expr} (hsc : scalarTy elem = true)
    (hlen : 0 < len) {items : List Ast.InitItem} {es : List Ast.Expr} {n : Nat}
    {s s' : Elab.St} {r : List Leaf × List Ast.InitItem × Nat}
    (hes : listExprs items = some es) (hle : es.length ≤ len)
    (h : initList (n + 1) (.array elem len) off lv items true true s = .ok (r, s')) :
    ∃ ls u, LeavesOf elem lv off 0 es s ls s' ∧ r = (ls, [], u) := by
  rw [initList] at h
  simp only [fieldCount, isIncompleteArray, bind, StateT.bind, Except.bind, pure, StateT.pure,
    Except.pure] at h
  obtain ⟨len', rfl⟩ : ∃ l', len = l' + 1 := ⟨len - 1, by omega⟩
  obtain ⟨ls, u, hL, rfl⟩ := initItems_arr hsc items es n 0 0 true [] s s' r hes (by omega) h
  exact ⟨ls, u, hL, by simp⟩

theorem initObject_list {elem : CType} {len : Nat} {lv : Expr} (hsc : scalarTy elem = true)
    (hlen : 0 < len) {items : List Ast.InitItem} {b : Bool} {es : List Ast.Expr} {n : Nat}
    {s s' : Elab.St} {r : List Leaf × Nat}
    (hes : listExprs items = some es) (hle : es.length ≤ len)
    (hstr : ∀ e ∈ es, asString e = none)
    (h : initObject (n + 2) (.array elem len) 0 lv (.list items b) s = .ok (r, s')) :
    ∃ ls u, LeavesOf elem lv 0 0 es s ls s' ∧ r = (ls, u) := by
  have gen : ∀ {r1 : List Leaf × List Ast.InitItem × Nat} {s1 : Elab.St},
      initList (n + 1) (.array elem len) 0 lv items true true s = .ok (r1, s1) →
      ∃ ls u, LeavesOf elem lv 0 0 es s ls s1 ∧ r1 = (ls, [], u) :=
    fun h1 => initList_arr hsc hlen hes hle h1
  unfold initObject at h
  have fin : ∀ {f : List Leaf × List Ast.InitItem × Nat → E (List Leaf × Nat)},
      (∀ ls u s1, f (ls, [], u) s1 = .ok (r, s') → r = (ls, u) ∧ s' = s1) →
      (initList (n + 1) (.array elem len) 0 lv items true true >>= f) s = .ok (r, s') →
      ∃ ls u, LeavesOf elem lv 0 0 es s ls s' ∧ r = (ls, u) := by
    intro f hf h
    obtain ⟨⟨r1, s1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨ls', u, hL, rfl⟩ := gen h1
    obtain ⟨rfl, rfl⟩ := hf _ _ _ h
    exact ⟨ls', u, hL, rfl⟩
  cases elem with
  | int k =>
    by_cases hsp : ∃ x, items = [.mk [] (.expr x)]
    · obtain ⟨x, rfl⟩ := hsp
      have hx : asString x = none := by
        simp only [listExprs, unbrace, Option.map_eq_some_iff] at hes
        obtain ⟨es', h1, rfl⟩ := hes
        exact hstr x (List.mem_cons_self ..)
      simp only [hx] at h
      refine fin (fun ls u s1 h => ?_) h
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩
    · rcases items with _ | ⟨⟨_ | ⟨d, ds⟩, _ | i⟩, _ | ⟨it2, rest⟩⟩
      all_goals first
        | exact absurd ⟨_, rfl⟩ hsp
        | (dsimp only at h
           refine fin (fun ls u s1 h => ?_) h
           simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure,
             StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
           exact ⟨h.1.symm, h.2.symm⟩)
  | pointer q pt =>
    dsimp only at h
    refine fin (fun ls u s1 h => ?_) h
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure,
      StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  | _ => simp [scalarTy] at hsc

theorem iteS_ok {α : Type} {c : Prop} [Decidable c] {A B : E α} {s : Elab.St} {x : α × Elab.St}
    (h : (if c then A else B) s = .ok x) : A s = .ok x ∨ B s = .ok x := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact .inl h
  · simp only [hc, ↓reduceIte] at h; exact .inr h

theorem autoStores_ty {t : QType} {lv : Expr} {leaves : List Leaf} {used : Nat} {s s' : Elab.St}
    {out : List Expr} {ty : CType} (h : autoStores t lv leaves used s = .ok ((out, ty), s')) :
    ty = completeArray t.ty used := by
  unfold autoStores at h
  obtain ⟨_, -, h⟩ := bind_ok.1 h
  dsimp only at h
  rcases iteS_ok h with h | h
  · obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1.2.symm
  · obtain ⟨_, -, h⟩ := bind_ok.1 h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1.2.symm

theorem autoInit_arr_ty {elem : CType} {len : Nat} {c' : Bool} {lv : Expr} (hlen : 0 < len)
    {i : Ast.Init} {s s' : Elab.St} {r : List Stmt × CType}
    (h : autoInit { ty := .array elem len, const := c' } lv i s = .ok (r, s')) :
    r.2 = .array elem len := by
  unfold autoInit at h
  obtain ⟨⟨⟨leaves, used⟩, s0⟩, -, h⟩ := bind_ok.1 h
  obtain ⟨⟨⟨out, ty⟩, s2⟩, h2, h⟩ := bind_ok.1 h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [autoStores_ty h2]
  obtain ⟨n, rfl⟩ : ∃ n, len = n + 1 := ⟨len - 1, by omega⟩
  rfl

theorem autoInit_list {elem : CType} {len : Nat} {c' : Bool} {lv : Expr} (hsc : scalarTy elem = true)
    (hlen : 0 < len) {items : List Ast.InitItem} {b : Bool} {es : List Ast.Expr}
    {s s' : Elab.St} {r : List Stmt × CType}
    (hes : listExprs items = some es) (hle : es.length ≤ len)
    (hstr : ∀ e ∈ es, asString e = none)
    (h : autoInit { ty := .array elem len, const := c' } lv (.list items b) s = .ok (r, s')) :
    ∃ ls used s0 out, LeavesOf elem lv 0 0 es s ls s0 ∧
      autoStores { ty := .array elem len, const := c' } lv ls used s0 = .ok ((out, r.2), s') ∧
      r.1 = out.map Stmt.expr := by
  unfold autoInit at h
  obtain ⟨⟨⟨leaves, used⟩, s0⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨ls, u, hL, he⟩ :=
    initObject_list (n := 99998) hsc hlen hes hle hstr h1
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨⟨⟨out, ty⟩, s2⟩, h2, h⟩ := bind_ok.1 h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, _, s0, out, hL, h2, rfl⟩

/-! ## Initializer lists of structures (§6.7.9p17–p21)

The elaborator's leaves of a list of expressions for a structure of scalar
members without bit-fields, and the stores `autoStores` makes of them: the
members the list leaves out are zeroed first (§6.7.9p10, p21), then the
members it gives are stored in order. -/

/-- A `flatMap` whose function gives one element each time is a `map`. -/
theorem flatMap_single {α β : Type} {f : α → List β} {g : α → β} :
    ∀ (l : List α), (∀ x ∈ l, f x = [g x]) → l.flatMap f = l.map g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, h a (List.mem_cons_self ..),
      flatMap_single l fun x hx => h x (List.mem_cons_of_mem _ hx)]
    rfl

/-- The members of a structure without bit-fields, as the source has them
(§6.7.2.1p12): each member, with its number and offset. -/
theorem fields_struct {tag : String} {ci : CompositeInfo} {s : Elab.St}
    (hci : s.tenv.find? .struct tag = some ci)
    (hrun : ∀ m ∈ ci.decl.members, isRunMember m.name = false) :
    s.fields .struct tag = some (((List.range ci.decl.members.length).zip
      (ci.decl.members.zip ci.offsets)).map fun (i, m, o) => Field.plain i o m) := by
  unfold St.fields
  rw [hci]
  simp only [Option.some.injEq]
  apply flatMap_single
  rintro ⟨i, m, o⟩ hx
  have hm := (List.of_mem_zip (List.of_mem_zip hx).2).1
  simp [hrun m hm]

/-- Member `j` of a structure without bit-fields, as `fieldObject` gives it. -/
theorem fieldObject_struct {tag : String} {ci : CompositeInfo} {s : Elab.St}
    (hci : s.tenv.find? .struct tag = some ci)
    (hrun : ∀ m ∈ ci.decl.members, isRunMember m.name = false) {off : Nat} {lv : Expr} {j : Nat}
    {m : Member} {o : Nat} (hj : (ci.decl.members.zip ci.offsets)[j]? = some (m, o)) :
    fieldObject (.composite .struct tag) off lv j s =
      .ok ((off + o, m.ty, .member lv .struct tag m.name, none, j), s) := by
  have hl : j < ci.decl.members.length := by
    have := (List.getElem?_eq_some_iff.1 hj).1
    simp at this; omega
  have hf : (((List.range ci.decl.members.length).zip
      (ci.decl.members.zip ci.offsets)).map (fun (x : Nat × Member × Nat) =>
        Field.plain x.1 x.2.2 x.2.1))[j]? = some (.plain j o m) := by
    rw [List.getElem?_map, (List.getElem?_zip_eq_some (l₁ := List.range _) (z := (j, m, o))).2
      ⟨by simp [hl], hj⟩]
    rfl
  unfold fieldObject
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind, pure,
    Except.pure]
  rw [fields_struct hci hrun]
  simp only [hf]
  rfl

/-- A structure without bit-fields has one subobject for each member for an
initializer list (§6.7.9p17). -/
theorem fieldCount_struct {tag : String} {ci : CompositeInfo} {s : Elab.St}
    (hci : s.tenv.find? .struct tag = some ci)
    (hrun : ∀ m ∈ ci.decl.members, isRunMember m.name = false)
    (hlen : ci.offsets.length = ci.decl.members.length) :
    fieldCount (.composite .struct tag) s = .ok (ci.decl.members.length, s) := by
  unfold fieldCount
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind, pure,
    Except.pure]
  rw [fields_struct hci hrun]
  simp [hlen, StateT.pure, pure, Except.pure]


/-- The leaves that the expressions `es` give for the first members `mos`
(each with its offset) of the structure `tag` that `lv` designates
(§6.7.9p17). -/
def SLeavesOf (tag : String) (lv : Expr) : List (Member × Nat) → List Ast.Expr → Elab.St →
    List Leaf → Elab.St → Prop
  | _, [], s, ls, s' => ls = [] ∧ s' = s
  | [], _ :: _, _, _, _ => False
  | (m, o) :: mos, e :: es, s, ls, s' => ∃ n v0 s1 v s2 val s3 ls',
    elabExpr n e s = .ok (v0, s1) ∧ rval v0 s1 = .ok (v, s2) ∧
    convertTo m.ty v "initialization" s2 = .ok (val, s3) ∧
    ls = { off := o, ty := m.ty, lv := .member lv .struct tag m.name, val := val } :: ls' ∧
    SLeavesOf tag lv mos es s3 ls' s'

theorem SLeavesOf_nil {tag : String} {lv : Expr} {mos : List (Member × Nat)} {s s' : Elab.St}
    {ls : List Leaf} : SLeavesOf tag lv mos [] s ls s' ↔ ls = [] ∧ s' = s := by
  rcases mos with _ | ⟨⟨m, o⟩, mos⟩ <;> rfl

/-- The loop of `initList` on a list of expressions for a structure of
scalar members without bit-fields, from member `j` on: one leaf for each
expression, its value converted to the type of the member (§6.7.9p11,
p17). The elaborator reads the members from its state as it goes, and an
expression may change that state: `P` is an invariant of the steps that
keeps the structure as it was. -/
theorem initItems_struct {tag : String} {ci : CompositeInfo} {lv : Expr} {P : Elab.St → Prop}
    (hPci : ∀ S, P S → S.tenv.find? .struct tag = some ci)
    (hsc : ∀ m ∈ ci.decl.members, scalarTy m.ty = true)
    (hrun : ∀ m ∈ ci.decl.members, isRunMember m.name = false)
    (hlen : ci.offsets.length = ci.decl.members.length) :
    ∀ (items : List Ast.InitItem) (es : List Ast.Expr) (n j used : Nat) (first : Bool)
      (acc : List Leaf) (s s' : Elab.St) (r : List Leaf × List Ast.InitItem × Nat),
    listExprs items = some es → j + es.length ≤ ci.decl.members.length → P s →
    (∀ (i : Nat) (e : Ast.Expr) (m : Member) (S : Elab.St) (n : Nat) (v0 : EV) (S1 : Elab.St)
      (v : EV) (S2 : Elab.St) (val : Expr) (S3 : Elab.St), es[i]? = some e →
      ci.decl.members[j + i]? = some m → P S → elabExpr n e S = .ok (v0, S1) →
      rval v0 S1 = .ok (v, S2) → convertTo m.ty v "initialization" S2 = .ok (val, S3) → P S3) →
    initItems n (.composite .struct tag) 0 lv items true first j used ci.decl.members.length false
      acc s = .ok (r, s') →
    ∃ ls u, SLeavesOf tag lv ((ci.decl.members.zip ci.offsets).drop j) es s ls s' ∧
      r = (acc ++ ls, [], u)
  | [], es, n, j, used, first, acc, s, s', r, hes, hj, hP, hstep, h => by
    simp only [listExprs, Option.some.injEq] at hes
    subst hes
    cases n with
    | zero => rw [initItems] at h; exact absurd h err_ok
    | succ n =>
      rw [initItems] at h <;> try (simp; done)
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], used, SLeavesOf_nil.2 ⟨rfl, rfl⟩, by simp⟩
  | it :: items, es, n, j, used, first, acc, s, s', r, hes, hj, hP, hstep, h => by
    obtain ⟨i, e, es', rfl, hi, hes', rfl⟩ := listExprs_cons hes
    simp only [List.length_cons] at hj
    have hjl : j < (ci.decl.members.zip ci.offsets).length := by simp [hlen]; omega
    obtain ⟨⟨m, o⟩, hmo⟩ : ∃ x, (ci.decl.members.zip ci.offsets)[j]? = some x :=
      ⟨_, List.getElem?_eq_getElem hjl⟩
    have hm : m ∈ ci.decl.members := (List.of_mem_zip (List.mem_of_getElem? hmo)).1
    have hmj : ci.decl.members[j]? = some m := by
      rw [List.getElem?_zip_eq_some] at hmo; exact hmo.1
    have hdrop : (ci.decl.members.zip ci.offsets).drop j =
        (m, o) :: (ci.decl.members.zip ci.offsets).drop (j + 1) := by
      have hx := hmo
      rw [List.getElem?_eq_getElem hjl, Option.some.injEq] at hx
      rw [List.drop_eq_getElem_cons hjl, hx]
    rw [hdrop]
    have hmsc := hsc m hm
    cases n with
    | zero => rw [initItems] at h; exact absurd h err_ok
    | succ n =>
      rw [initItems] at h <;> try (simp; done)
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
      have hjl' : (!false && decide (j ≥ ci.decl.members.length)) = false := by
        simp; omega
      simp only [hjl', Bool.false_eq_true, ↓reduceIte, StateT.bind] at h
      rw [fieldObject_struct (hPci s hP) hrun hmo] at h
      obtain ⟨⟨fo, s0⟩, h0, h⟩ := bind_ok.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h0
      obtain ⟨rfl, rfl⟩ := h0
      dsimp only at h
      have key : ∀ {r1 : List Leaf × Nat} {s1 : Elab.St},
          initObject n m.ty (0 + o) (.member lv .struct tag m.name) i s = .ok (r1, s1) →
          initItems n (.composite .struct tag) 0 lv items true false (j + 1) (max used (j + 1))
            ci.decl.members.length false (acc ++ r1.1) s1 = .ok (r, s') →
          ∃ ls u, SLeavesOf tag lv ((m, o) :: (ci.decl.members.zip ci.offsets).drop (j + 1))
            (e :: es') s ls s' ∧ r = (acc ++ ls, [], u) := by
        intro r1 s1 h1 h2
        obtain ⟨n', v0, s2, v, s3, val, h5, h6, h7, rfl⟩ := initObject_scalar n hmsc hi h1
        have hP1 := hstep 0 e m s n' v0 s2 v s3 val s1 rfl (by simpa using hmj) hP h5 h6 h7
        obtain ⟨ls, u, hL, rfl⟩ :=
          initItems_struct hPci hsc hrun hlen items es' n (j + 1) _ false _ s1 s' r hes'
            (by omega) hP1 (fun i e m S n v0 S1 v S2 val S3 h1 h2 =>
              hstep (i + 1) e m S n v0 S1 v S2 val S3 (by simpa using h1)
                (by rw [← h2]; congr 1; omega)) h2
        exact ⟨{ off := o, ty := m.ty, lv := .member lv .struct tag m.name, val := val } :: ls, u,
          ⟨n', v0, s2, v, s3, val, s1, ls, h5, h6, h7, rfl, hL⟩, by simp⟩
      rcases unbrace_expr hi with rfl | ⟨b, rfl⟩
      · revert h
        rcases hty : m.ty with _ | _ | _ | _ | _ <;> rw [hty] at hmsc <;>
          simp only [scalarTy, Bool.false_eq_true] at hmsc <;> intro h <;>
          simp only [StateT.bind, StateT.pure, pure, Except.pure] at h <;>
          obtain ⟨⟨b0, s0⟩, h0, h⟩ := bind_ok.1 h <;>
          simp only [Except.ok.injEq, Prod.mk.injEq] at h0 <;> obtain ⟨rfl, rfl⟩ := h0 <;>
          simp only [↓reduceIte] at h <;>
          obtain ⟨⟨r1, s1⟩, h1, h2⟩ := bind_ok.1 h <;> exact key (hty ▸ h1) h2
      · obtain ⟨⟨r1, s1⟩, h1, h2⟩ := bind_ok.1 h
        exact key h1 h2


/-- `initObject` on a list of expressions for such a structure. -/
theorem initObject_slist {tag : String} {ci : CompositeInfo} {lv : Expr} {P : Elab.St → Prop}
    (hPci : ∀ S, P S → S.tenv.find? .struct tag = some ci)
    (hsc : ∀ m ∈ ci.decl.members, scalarTy m.ty = true)
    (hrun : ∀ m ∈ ci.decl.members, isRunMember m.name = false)
    (hlen : ci.offsets.length = ci.decl.members.length)
    {items : List Ast.InitItem} {b : Bool} {es : List Ast.Expr} {n : Nat}
    {s s' : Elab.St} {r : List Leaf × Nat}
    (hes : listExprs items = some es) (hle : es.length ≤ ci.decl.members.length) (hP : P s)
    (hstep : ∀ (i : Nat) (e : Ast.Expr) (m : Member) (S : Elab.St) (n : Nat) (v0 : EV)
      (S1 : Elab.St) (v : EV) (S2 : Elab.St) (val : Expr) (S3 : Elab.St), es[i]? = some e →
      ci.decl.members[i]? = some m → P S → elabExpr n e S = .ok (v0, S1) →
      rval v0 S1 = .ok (v, S2) → convertTo m.ty v "initialization" S2 = .ok (val, S3) → P S3)
    (h : initObject (n + 2) (.composite .struct tag) 0 lv (.list items b) s = .ok (r, s')) :
    ∃ ls u, SLeavesOf tag lv (ci.decl.members.zip ci.offsets) es s ls s' ∧ r = (ls, u) := by
  unfold initObject at h
  dsimp only at h
  obtain ⟨⟨r1, s1⟩, h1, h⟩ := bind_ok.1 h
  rw [initList] at h1
  simp only [bind, StateT.bind, Except.bind] at h1
  rw [fieldCount_struct (hPci s hP) hrun hlen] at h1
  simp only [isIncompleteArray] at h1
  obtain ⟨ls, u, hL, rfl⟩ := initItems_struct hPci hsc hrun hlen items es n 0 0 true [] s s1 r1
    hes (by omega) hP (fun i e m S n v0 S1 v S2 val S3 h1 h2 =>
      hstep i e m S n v0 S1 v S2 val S3 h1 (by simpa using h2)) h1
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure,
    StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨ls, u, by simpa using hL, by simp⟩


/-- The initialization of an automatic structure of scalar members without
bit-fields with a list of expressions without designators: the leaves of
the expressions, for the first members in order (§6.7.9p17), and the
stores `autoStores` makes of them. `P` is an invariant of the elaboration
of the expressions that keeps the structure type as it was. -/
theorem autoInit_slist {tag : String} {ci : CompositeInfo} {c' : Bool} {lv : Expr}
    {items : List Ast.InitItem} {b : Bool} {es : List Ast.Expr} {s s' : Elab.St}
    {r : List Stmt × CType}
    (hci : s.tenv.find? .struct tag = some ci)
    (hsc : ∀ m ∈ ci.decl.members, scalarTy m.ty = true)
    (hrun : ∀ m ∈ ci.decl.members, isRunMember m.name = false)
    (hlen : ci.offsets.length = ci.decl.members.length)
    (hes : listExprs items = some es) (hle : es.length ≤ ci.decl.members.length)
    (P : Elab.St → Prop) (hP : P s)
    (hPt : ∀ S, P S → S.tenv.find? .struct tag = s.tenv.find? .struct tag)
    (hstep : ∀ (i : Nat) (e : Ast.Expr) (m : Member) (S : Elab.St) (n : Nat) (v0 : EV)
      (S1 : Elab.St) (v : EV) (S2 : Elab.St) (val : Expr) (S3 : Elab.St), es[i]? = some e →
      ci.decl.members[i]? = some m → P S → elabExpr n e S = .ok (v0, S1) →
      rval v0 S1 = .ok (v, S2) → convertTo m.ty v "initialization" S2 = .ok (val, S3) → P S3)
    (h : autoInit { ty := .composite .struct tag, const := c' } lv (.list items b) s = .ok (r, s')) :
    ∃ ls used s0 out, SLeavesOf tag lv (ci.decl.members.zip ci.offsets) es s ls s0 ∧
      autoStores { ty := .composite .struct tag, const := c' } lv ls used s0 = .ok ((out, r.2), s') ∧
      r.1 = out.map Stmt.expr := by
  have hPci : ∀ S, P S → S.tenv.find? .struct tag = some ci := fun S hS => (hPt S hS).trans hci
  unfold autoInit at h
  obtain ⟨⟨⟨leaves, used⟩, s0⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨ls, u, hL, he⟩ :=
    initObject_slist (n := 99998) hPci hsc hrun hlen hes hle hP hstep h1
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨⟨⟨out, ty⟩, s2⟩, h2, h⟩ := bind_ok.1 h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, _, s0, out, hL, h2, rfl⟩

/-- A structure of scalar members without bit-fields has no bit-fields. -/
theorem hasBitFields_struct {tag : String} {ci : CompositeInfo} {s : Elab.St}
    (hci : s.tenv.find? .struct tag = some ci)
    (hsc : ∀ m ∈ ci.decl.members, scalarTy m.ty = true)
    (hrun : ∀ m ∈ ci.decl.members, isRunMember m.name = false) :
    ∀ n, hasBitFields s n (.composite .struct tag) = false
  | 0 => by simp [hasBitFields]
  | n + 1 => by
    simp only [hasBitFields, hci, List.any_eq_false]
    intro m hm
    have h := hsc m hm
    rcases hty : m.ty with _ | _ | _ | _ | _ <;> rw [hty] at h <;>
      simp_all [scalarTy, hasBitFields] <;> cases n <;> simp [hasBitFields]

theorem bitZero_struct {tag : String} {ci : CompositeInfo} {s : Elab.St}
    (hci : s.tenv.find? .struct tag = some ci)
    (hsc : ∀ m ∈ ci.decl.members, scalarTy m.ty = true)
    (hrun : ∀ m ∈ ci.decl.members, isRunMember m.name = false) (lv : Expr) :
    bitZero fuel (.composite .struct tag) lv s = .ok ([], s) := by
  rw [show fuel = 99999 + 1 from rfl, bitZero]
  simp [hasBitFields_struct hci hsc hrun, get, getThe, MonadStateOf.get, StateT.get, bind,
    StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

/-- The scalar subobjects of a structure of scalar members (§6.7.9p10):
its members, in order. -/
theorem scalarLeaves_struct {tag : String} {ci : CompositeInfo} {s : Elab.St}
    (hci : s.tenv.find? .struct tag = some ci)
    (hsc : ∀ m ∈ ci.decl.members, scalarTy m.ty = true)
    (hlen : ci.offsets.length = ci.decl.members.length) (lv : Expr) (picks : Picks) :
    scalarLeaves picks fuel (.composite .struct tag) 0 lv s =
      .ok ((ci.decl.members.zip ci.offsets).map fun (m, o) =>
        (o, m.ty, Expr.member lv .struct tag m.name), s) := by
  let F : Nat → Nat × CType × Expr := fun i =>
    match (ci.decl.members.zip ci.offsets)[i]? with
    | some (m, o) => (o, m.ty, .member lv .struct tag m.name)
    | none => (0, .void, lv)
  rw [show fuel = 99999 + 1 from rfl, scalarLeaves]
  rotate_left
  all_goals try (intros; contradiction)
  simp only [bind, StateT.bind, Except.bind, subCount, get, getThe, MonadStateOf.get, StateT.get,
    hci, pure, StateT.pure, Except.pure]
  simp only [show (CompositeKind.struct == CompositeKind.union) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  rw [forIn_eq _ _ (fun i acc => acc ++ [F i]) fun i hi acc => ?_]
  · simp only [foldl_append_map, List.nil_append, Except.ok.injEq, Prod.mk.injEq, and_true]
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, List.getElem?_map]
    by_cases hi : i < ci.decl.members.length
    · rw [List.getElem?_range hi]
      have hz : i < (ci.decl.members.zip ci.offsets).length := by simp [hlen]; omega
      rw [List.getElem?_eq_getElem hz]
      simp only [Option.map_some, F, List.getElem?_eq_getElem hz]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp [hlen]; omega)]
      rfl
  have hz : i < (ci.decl.members.zip ci.offsets).length := by
    simp [hlen]; exact List.mem_range.1 hi
  obtain ⟨⟨m, o⟩, hmo⟩ : ∃ x, (ci.decl.members.zip ci.offsets)[i]? = some x :=
    ⟨_, List.getElem?_eq_getElem hz⟩
  rw [List.getElem?_zip_eq_some] at hmo
  have hm : m ∈ ci.decl.members := List.mem_of_getElem? hmo.1
  have hF : F i = (o, m.ty, .member lv .struct tag m.name) := by
    simp only [F, List.getElem?_zip_eq_some.2 hmo]
  have hsl : scalarLeaves picks 99999 m.ty (0 + o) (.member lv .struct tag m.name) s =
      .ok ([(o, m.ty, .member lv .struct tag m.name)], s) := by
    have h := hsc m hm
    rw [show (99999 : Nat) = 99998 + 1 from rfl, scalarLeaves] <;>
      try (intros; simp_all [scalarTy]; done)
    rcases hty : m.ty with _ | _ | _ | _ | _ <;> rw [hty] at h <;>
      simp_all [scalarTy, pure, StateT.pure, Except.pure]
  simp only [subObject, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
    Except.bind, pure, StateT.pure, Except.pure, hci, hmo.1, hmo.2]
  rw [hsl, hF]

/-- A filter that keeps the elements from index `k` on is a `drop`. -/
theorem filter_eq_drop {α : Type} (p : α → Bool) :
    ∀ (L : List α) (k : Nat), (∀ i a, L[i]? = some a → (p a = true ↔ k ≤ i)) →
    L.filter p = L.drop k
  | [], _, _ => by simp
  | a :: L, 0, h => by
    rw [List.filter_eq_self.2, List.drop_zero]
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    exact (h i x hi).2 (Nat.zero_le _)
  | a :: L, k + 1, h => by
    have ha : p a = false := by
      cases hp : p a
      · rfl
      · have := (h 0 a rfl).1 hp; omega
    rw [List.filter_cons_of_neg (by simp [ha]), List.drop_succ_cons]
    exact filter_eq_drop p L k fun i x hx => by
      have := h (i + 1) x (by simpa using hx)
      exact ⟨fun hp => by have := this.1 hp; omega, fun hk => this.2 (by omega)⟩

/-- The stores for a structure of scalar members without bit-fields whose
first `k` members have leaves: the members from `k` on are zeroed first
(§6.7.9p10, p21), then the leaves are stored in order. -/
theorem autoStores_struct {tag : String} {ci : CompositeInfo} {c' : Bool} {lv : Expr} {used k : Nat}
    {leaves : List Leaf} {s s' : Elab.St} {r : List Expr × CType}
    (hci : s.tenv.find? .struct tag = some ci)
    (hsc : ∀ m ∈ ci.decl.members, scalarTy m.ty = true)
    (hrun : ∀ m ∈ ci.decl.members, isRunMember m.name = false)
    (hlen : ci.offsets.length = ci.decl.members.length)
    (hpos : ∀ m ∈ ci.decl.members, 0 < (sizeAlign s.dm s.tenv m.ty).elim 0 (·.1))
    (hdisj : ∀ (i j : Nat) (a b : Member × Nat), (ci.decl.members.zip ci.offsets)[i]? = some a →
      (ci.decl.members.zip ci.offsets)[j]? = some b → i < j →
      a.2 + (sizeAlign s.dm s.tenv a.1.ty).elim 0 (·.1) ≤ b.2)
    (hk : k ≤ ci.decl.members.length)
    (hl : leaves.map (fun l => (l.off, l.ty)) =
      ((ci.decl.members.zip ci.offsets).take k).map fun (m, o) => (o, m.ty))
    (hty : ∀ l ∈ leaves, l.pick = none ∧ l.bits = none)
    (h : autoStores { ty := .composite .struct tag, const := c' } lv leaves used s = .ok (r, s')) :
    s' = s ∧ r = (((ci.decl.members.zip ci.offsets).drop k).map (fun (m, _) =>
        Expr.assign m.ty (.member lv .struct tag m.name) (zeroE m.ty)) ++
      leaves.map (fun l => .assign l.ty l.lv l.val), .composite .struct tag) := by
  have _ := hk
  -- the type of each leaf is that of a member
  have hlm : ∀ l ∈ leaves, ∃ m ∈ ci.decl.members, l.ty = m.ty := by
    intro l hl'
    have : (l.off, l.ty) ∈ ((ci.decl.members.zip ci.offsets).take k).map fun (m, o) => (o, m.ty) :=
      hl ▸ List.mem_map_of_mem hl'
    obtain ⟨⟨m, o⟩, hx, he⟩ := List.mem_map.1 this
    simp only [Prod.mk.injEq] at he
    exact ⟨m, (List.of_mem_zip (List.mem_of_mem_take hx)).1, he.2.symm⟩
  have hlsc : ∀ l ∈ leaves, scalarTy l.ty = true := by
    intro l hl'
    obtain ⟨m, hm, he⟩ := hlm l hl'
    rw [he]; exact hsc m hm
  simp only [autoStores] at h
  obtain ⟨⟨⟨leaves', picks⟩, s1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨h0, rfl⟩ := resolveUnions_none (fun l hl => (hty l hl).1) h1
  cases h0
  have hw : leaves.any (fun l => l.off == 0 && l.ty == .composite .struct tag) = false := by
    rw [List.any_eq_false]
    intro l hl'
    have := hlsc l hl'
    revert this
    cases l.ty <;> simp [scalarTy]
  simp only [completeArray, hw, Bool.not_false, Bool.and_true, ↓reduceIte] at h
  rw [bind_of (bitZero_struct hci hsc hrun lv)] at h
  let SZ : CType → Nat := fun t => (sizeAlign s1.dm s1.tenv t).elim 0 (·.1)
  rw [bind_of (forIn_eq leaves [] (g := fun l cov => (l.off, SZ l.ty) :: cov) ?hc)] at h
  case hc =>
    intro l hl cov
    obtain ⟨-, h3⟩ := hty l hl
    simp only [h3, Option.isNone_none, ↓reduceIte, bind, StateT.bind, Except.bind]
    rw [sizeOf_scalar (hlsc l hl)]; rfl
  rw [bind_of (scalarLeaves_struct hci hsc hlen _ _)] at h
  generalize hcov : List.foldl (fun b a => (a.off, SZ a.ty) :: b) [] leaves = cov at h
  rw [bind_of (forIn_eq _ [] (g := fun x out =>
    if (!cov.any fun c => decide (c.1 < x.1 + SZ x.2.1) && decide (x.1 < c.1 + c.2)) = true then
      out ++ [.assign x.2.1 x.2.2 (zeroE x.2.1)] else out) ?hz)] at h
  case hz =>
    intro x hx out
    obtain ⟨⟨m, o⟩, hmo, rfl⟩ := List.mem_map.1 hx
    have hm : m ∈ ci.decl.members := (List.of_mem_zip hmo).1
    have hmsc := hsc m hm
    dsimp only
    rw [bind_of (sizeOf_scalar hmsc s1)]
    have hz : zeroOf m.ty s1 = .ok (zeroE m.ty, s1) := by
      revert hmsc
      cases m.ty <;> simp_all [scalarTy, zeroOf, zeroE, pure, StateT.pure, Except.pure]
    by_cases hc : (!cov.any fun c => decide (c.1 < o + (sizeAlign s1.dm s1.tenv m.ty).elim 0 (·.1)) &&
      decide (o < c.1 + c.2)) = true
    · simp only [SZ, hc, ↓reduceIte]
      rw [bind_of hz, bind_of (bind_of (assignEV_plain
        (l := { e := .member lv .struct tag m.name, t := m.ty, lv := true }) rfl rfl s1))]
      rfl
    · simp only [SZ, hc, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [bind_of (forIn_eq _ _ (g := fun l out => out ++ [.assign l.ty l.lv l.val]) ?hl)] at h
  case hl =>
    intro l hl out
    obtain ⟨-, h3⟩ := hty l hl
    simp only [bind, StateT.bind, Except.bind, h3]
    rw [assignEV_plain (l := { e := l.lv, t := l.ty, lv := true, bits := none }) rfl rfl]
    rfl
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, -⟩, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  have hcv : cov = (((ci.decl.members.zip ci.offsets).take k).map
      fun x => (x.2, SZ x.1.ty)).reverse := by
    rw [← hcov, foldl_cons_rev, List.append_nil]
    congr 1
    have := congrArg (List.map fun p : Nat × CType => (p.1, SZ p.2)) hl
    simpa [List.map_map, Function.comp_def] using this
  have hq : ∀ i (a : Member × Nat), (ci.decl.members.zip ci.offsets)[i]? = some a →
      ((!cov.any fun c => decide (c.1 < a.2 + SZ a.1.ty) && decide (a.2 < c.1 + c.2)) = true ↔
        k ≤ i) := by
    intro i a ha
    have hai : (cov.any fun c => decide (c.1 < a.2 + SZ a.1.ty) && decide (a.2 < c.1 + c.2)) =
        true ↔ i < k := by
      rw [hcv]
      simp only [List.any_reverse, List.any_map, List.any_eq_true, Function.comp_apply,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨x, hx, h1, h2⟩
        simp only [SZ] at h1 h2
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx
        rw [List.getElem?_take] at hj
        split at hj
        · rename_i hjk
          rcases Nat.lt_trichotomy i j with hij | rfl | hij
          · have := hdisj i j a x ha hj hij; omega
          · exact hjk
          · have := hdisj j i x a hj ha hij; omega
        · cases hj
      · intro hik
        have hm : a.1 ∈ ci.decl.members := (List.of_mem_zip (List.mem_of_getElem? ha)).1
        have := hpos a.1 hm
        refine ⟨a, List.mem_iff_getElem?.2 ⟨i, by rw [List.getElem?_take]; simp [hik, ha]⟩,
          by simp only [SZ]; omega, by simp only [SZ]; omega⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hai]
    omega
  rw [foldl_append_map (fun l : Leaf => Expr.assign l.ty l.lv l.val), foldl_filter_map]
  simp only [List.nil_append, List.filter_map, List.map_map]
  rw [filter_eq_drop _ _ k (fun i a ha => ?_)]
  · rfl
  · exact hq i a ha

/-- A declaration of the fragment with an initializer that keeps the
type of the object: the elaborator binds the identifier and gives the
statements of `autoInit`, as one statement. -/
theorem elabDecl_auto {specs : List Ast.Spec} {ptrs : List (List String)} {dd : Ast.DirectDecl}
    {x : String} {t : CType} {s s' : Elab.St} {out : List Stmt}
    {ks : List String} {c : Bool} {k : IntKind}
    (hp : primSpecs specs = some (ks, c)) (hk : primKind ks = some k)
    (hq : ptrs.all (·.all (· == "const")) = true) (hl : 2 ≤ s.ids.length)
    (hdd : ldirect (ptrDecl (.int k, c) ptrs).1 dd = some (x, t)) {i : Ast.Init}
    (hA : ∀ (core : Ident) s r s', autoInit { ty := t, const := (ptrDecl (.int k, c) ptrs).2 }
      (.var core) i s = .ok (r, s') → r.2 = t)
    (h : elabDecl (.decl specs [⟨.mk ptrs dd, some i⟩]) s = .ok (out, s')) :
    ∃ core, core ∉ s.used ∧ s.isGlobalName core = false ∧ ∃ stmts s3,
      autoInit { ty := t, const := (ptrDecl (.int k, c) ptrs).2 } (.var core) i { s with
        used := core :: s.used
        ids := bindIds s.ids x (.var core ⟨t, (ptrDecl (.int k, c) ptrs).2, false⟩ false) } =
        .ok ((stmts, t), s3) ∧
      out = [seqs stmts] ∧
      s' = { s3 with
        ids := bindIds s3.ids x (.var core ⟨t, (ptrDecl (.int k, c) ptrs).2, false⟩ false)
        blocks := addBlock s3.blocks core t } := by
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
  obtain ⟨rfl, rfl⟩ := elabDeclarator_ldirect hq (by rw [ptrQ_fold _ _ _ hq]; exact hdd) h5
  rw [ptrQ_fold _ _ _ hq] at h4
  have hsc : plainTy t = true := ldirect_plain dd (plainTy_ptrDecl ptrs (.int k) c rfl) hdd
  generalize (ptrDecl (.int k, c) ptrs).2 = c' at h4 hA ⊢
  obtain ⟨f, fs, hids⟩ : ∃ f fs, s5.ids = f :: fs := by
    cases hi : s5.ids with
    | nil => rw [hi] at hl; simp at hl
    | cons f fs => exact ⟨f, fs, rfl⟩
  have hfn : isFunc t = false := by revert hsc; cases t <;> simp [plainTy, isFunc]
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
  have hty : ty' = t := hA core _ _ _ h9
  subst ty'
  simp only [bindId, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure] at h4
  rw [isComplete_plain hsc] at h4
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.bind] at h4
  rw [alignedType_plain hsc] at h4
  simp only [StateT.modifyGet, StateT.pure,
    pure, Except.pure] at h4
  obtain ⟨rfl, rfl⟩ := h4
  simp only [Bool.or_eq_false_iff] at hfr
  simp only [List.nil_append] at h
  refine ⟨core, by simpa using hfr.1, hfr.2, stmts, s9, ?_, ?_⟩
  · simpa [bindIds, hids] using h9
  rcases hi9 : s9.ids with _ | ⟨f9, fs9⟩ <;> simp only [hi9] at h <;>
    rcases hb9 : s9.blocks with _ | ⟨b9, bs9⟩ <;> simp only [hb9] at h <;>
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;>
    exact ⟨rfl, by simp [bindIds, addBlock]⟩

/-! ## Structure and union types -/

/-- The variables of the loop of `elabSpecs`: the type specifiers so far,
the type a specifier named, the other specifiers, `const` and `volatile`. -/
abbrev SpecB := PrimCount × Option QType × SpecInfo × Bool × Bool

theorem constSpecs_cons {x : Ast.Spec} {ss : List Ast.Spec} (h : constSpecs (x :: ss) = true) :
    x = .qual "const" ∧ constSpecs ss = true := by
  rw [constSpecs.eq_def] at h
  split at h <;> simp_all

theorem suSpecs_cons {x : Ast.Spec} {ss : List Ast.Spec} {r : Bool × String × Bool}
    (h : suSpecs (x :: ss) = some r) :
    (∃ u tag, x = .suRef u tag ∧ constSpecs ss = true ∧ r = (u, tag, !ss.isEmpty)) ∨
    (∃ r', x = .qual "const" ∧ suSpecs ss = some r' ∧ r = (r'.1, r'.2.1, true)) := by
  rw [suSpecs.eq_def] at h
  split at h
  · cases h
  · rename_i u tag ss' heq
    cases heq
    split at h
    · cases h; exact .inl ⟨u, tag, rfl, by assumption, rfl⟩
    · cases h
  · rename_i ss' heq
    cases heq
    obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inr ⟨r', rfl, h', rfl⟩
  · cases h

theorem constSpecs_loop {f : Ast.Spec → SpecB → E (ForInStep SpecB)} {s : Elab.St}
    (hc : ∀ b : SpecB, f (.qual "const") b s = .ok (.yield (b.1, b.2.1, b.2.2.1, true, b.2.2.2.2), s)) :
    ∀ ss : List Ast.Spec, constSpecs ss = true → ∀ b : SpecB,
      forIn ss b f s = .ok ((b.1, b.2.1, b.2.2.1, b.2.2.2.1 || !ss.isEmpty, b.2.2.2.2), s)
  | [], _, b => by simp [pure, StateT.pure, Except.pure]
  | x :: ss, h, b => by
    obtain ⟨rfl, h⟩ := constSpecs_cons h
    simp only [List.forIn_cons, bind, StateT.bind, Except.bind, hc]
    rw [constSpecs_loop hc ss h]; simp

theorem suSpecs_loop {f : Ast.Spec → SpecB → E (ForInStep SpecB)} {s : Elab.St} {u : Bool}
    {tag : String} {q : QType}
    (hc : ∀ b : SpecB, f (.qual "const") b s = .ok (.yield (b.1, b.2.1, b.2.2.1, true, b.2.2.2.2), s))
    (hs : ∀ b : SpecB, b.2.1 = none →
      f (.suRef u tag) b s = .ok (.yield (b.1, some q, b.2.2.1, b.2.2.2.1, b.2.2.2.2), s)) :
    ∀ (specs : List Ast.Spec) (c : Bool), suSpecs specs = some (u, tag, c) → ∀ b : SpecB, b.2.1 = none →
      forIn specs b f s = .ok ((b.1, some q, b.2.2.1, b.2.2.2.1 || c, b.2.2.2.2), s)
  | [], _, h, _, _ => by simp [suSpecs] at h
  | x :: ss, c, h, b, hb => by
    rcases suSpecs_cons h with ⟨u', tag', rfl, hcs, e⟩ | ⟨⟨u', tag', c'⟩, rfl, h', e⟩ <;>
      simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e
    · simp only [List.forIn_cons, bind, StateT.bind, Except.bind, hs b hb]
      rw [constSpecs_loop hc ss hcs]
    · simp only [List.forIn_cons, bind, StateT.bind, Except.bind, hc]
      rw [suSpecs_loop hc hs ss c' h' (b.1, b.2.1, b.2.2.1, true, b.2.2.2.2) hb]; simp

/-- Declaration specifiers that name a structure or union type by a tag
in scope give that type, and nothing else (§6.7.2.1, §6.7.2.3p7–p9,
§6.7.3). -/
theorem elabSpecs_su {n : Nat} {specs : List Ast.Spec} {s s' : Elab.St} {info : SpecInfo}
    {u : Bool} {tag : String} {c : Bool} {ti : TagInfo}
    (hp : suSpecs specs = some (u, tag, c)) (ht : s.tags.findSome? (·.lookup tag) = some ti)
    (he : ti.isEnum = false) (hk : ti.kind = (if u then .union else .struct))
    (h : elabSpecs n specs s = .ok (info, s')) :
    s' = s ∧ info = { ty := { ty := .composite ti.kind ti.core, const := c } } := by
  cases n with
  | zero => rw [elabSpecs] at h; exact absurd h err_ok
  | succ n =>
  rw [elabSpecs] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [suSpecs_loop (q := { ty := .composite ti.kind ti.core }) (fun b => rfl) (fun b hb => ?_) specs c hp _ rfl] at h
  · simp [pure, StateT.pure, Except.pure, PrimCount.total] at h
    exact ⟨h.2.symm, h.1.symm⟩
  · simp [hb, lookupTag, ht, he, hk, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

/-- Without bit-fields in the structure and union types, no object has
them (§6.7.2.1p10). -/
theorem hasBitFields_none {s : Elab.St}
    (hbf : ∀ ci ∈ s.tenv, ∀ m ∈ ci.decl.members, isRunMember m.name = false) :
    ∀ (n : Nat) (t : CType), hasBitFields s n t = false
  | 0, _ => by simp [hasBitFields]
  | n + 1, .array t _ => by simp only [hasBitFields]; exact hasBitFields_none hbf n t
  | n + 1, .composite k tag => by
    simp only [hasBitFields]
    split
    · rename_i ci hci
      rw [List.any_eq_false]
      intro m hm
      simp [hbf ci (List.mem_of_find?_eq_some hci) m hm, hasBitFields_none hbf n]
    · rfl
  | n + 1, .int _ | n + 1, .pointer .. | n + 1, .void | n + 1, .float _ | n + 1, .function .. => by
    simp [hasBitFields]

theorem bitZero_none {E : TypeEnv}
    (hbf : ∀ ci ∈ E, ∀ m ∈ ci.decl.members, isRunMember m.name = false) {s : Elab.St}
    (hE : s.tenv = E) (t : CType) (lv : Expr) :
    bitZero fuel t lv s = .ok ([], s) := by
  subst hE
  rw [show fuel = 99999 + 1 from rfl, bitZero]
  simp [hasBitFields_none hbf, get, getThe, MonadStateOf.get, StateT.get, bind,
    StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

theorem isComplete_eq (t : CType) (s : Elab.St) :
    isComplete t s = .ok ((sizeAlign s.dm s.tenv t).isSome, s) := rfl

theorem alignedType_complete {t : CType} {dm : DataModel} {E : TypeEnv}
    (h : (sizeAlign dm E t).isSome = true) {s : Elab.St} (hd : s.dm = dm) (hE : s.tenv = E) :
    alignedType t 0 s = .ok (t, s) := by
  subst hd hE
  obtain ⟨⟨sz, a⟩, e⟩ := Option.isSome_iff_exists.1 h
  simp [alignedType, alignOf, e, get, getThe, MonadStateOf.get,
    StateT.get, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

theorem objTy_isFunc {E : TypeEnv} {t : CType} (h : objTy E t = true) : isFunc t = false := by
  cases t <;> simp_all [objTy, isFunc]

/-- A declaration without an initializer, in a block, whose specifiers
give the type `t0` (`hb`), of an object type of the fragment: as
`elabDecl_prim`, for structure and union types too (§6.2.4p6, §6.7p7). -/
theorem elabDecl_base {specs : List Ast.Spec} {ptrs : List (List String)} {dd : Ast.DirectDecl}
    {x : String} {t : CType} {s s' : Elab.St} {out : List Stmt} {t0 : CType} {c0 : Bool}
    (hb : ∀ n info s1, elabSpecs n specs s = .ok (info, s1) →
      s1 = s ∧ info = { ty := { ty := t0, const := c0 } })
    (hq : ptrs.all (·.all (· == "const")) = true) (hl : 2 ≤ s.ids.length)
    (hdd : ldirect (ptrDecl (t0, c0) ptrs).1 dd = some (x, t))
    (hot : objTy s.tenv t = true)
    (hbf : ∀ ci ∈ s.tenv, ∀ m ∈ ci.decl.members, isRunMember m.name = false)
    (h : elabDecl (.decl specs [⟨.mk ptrs dd, none⟩]) s = .ok (out, s')) :
    ∃ core, out = [.uninit core t] ∧ core ∉ s.used ∧
      s.isGlobalName core = false ∧
      s' = { s with
        used := core :: s.used
        ids := bindIds s.ids x (.var core ⟨t, (ptrDecl (t0, c0) ptrs).2, false⟩ false)
        blocks := addBlock s.blocks core t } := by
  unfold elabDecl at h
  simp only [bind, StateT.bind, Except.bind, atFileScope, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure] at h
  simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  simp only [StateT.bind] at h
  obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := hb _ _ _ h1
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
  obtain ⟨rfl, rfl⟩ := elabDeclarator_ldirect hq (by rw [ptrQ_fold _ _ _ hq]; exact hdd) h5
  rw [ptrQ_fold _ _ _ hq] at h4
  generalize (ptrDecl (t0, c0) ptrs).2 = c' at h4 ⊢
  obtain ⟨f, fs, hids⟩ : ∃ f fs, s5.ids = f :: fs := by
    cases hi : s5.ids with
    | nil => rw [hi] at hl; simp at hl
    | cons f fs => exact ⟨f, fs, rfl⟩
  simp only [objTy_isFunc hot, Bool.false_eq_true, ↓reduceIte] at h4
  simp only [StateT.bind] at h4
  obtain ⟨⟨u, s6⟩, h6, h4⟩ := bind_ok.1 h4
  cases checkFree_ok h6
  obtain ⟨⟨core, s7⟩, h7, h4⟩ := bind_ok.1 h4
  obtain ⟨rfl, hfr⟩ := localName_ok h7
  obtain ⟨⟨u2, s8⟩, h8, h4⟩ := bind_ok.1 h4
  simp only [bindId, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq, hids] at h8
  obtain ⟨-, rfl⟩ := h8
  simp only [bitZero_none hbf] at h4
  simp only [bind, Except.bind] at h4
  rw [isComplete_eq] at h4
  cases hsa : (sizeAlign s5.dm s5.tenv t).isSome
  · simp only [hsa, Bool.not_false, ↓reduceIte] at h4
    exact absurd h4 err_bind_ok
  simp only [hsa, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.bind] at h4
  simp only [alignedType_complete hsa] at h4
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

/-- The initialization of a structure or union object with an expression
of its type: its value, converted as for assignment, is stored in the
object (§6.7.9p13). -/
theorem autoInit_comp {k : CompositeKind} {tag : String} {c' : Bool} {core : Ident} {e : Ast.Expr}
    {s s' : Elab.St} {r : List Stmt × CType}
    (h : autoInit { ty := .composite k tag, const := c' } (.var core) (.expr e) s = .ok (r, s')) :
    ∃ n v0 s1 v s2 val, elabExpr n e s = .ok (v0, s1) ∧ rval v0 s1 = .ok (v, s2) ∧
      convertTo (.composite k tag) v "initialization" s2 = .ok (val, s') ∧
      r = ([.expr (.assign (.composite k tag) (.var core) val)], .composite k tag) := by
  unfold autoInit at h
  simp only [bind, StateT.bind, Except.bind] at h
  obtain ⟨⟨⟨leaves, used⟩, s3⟩, h1, h⟩ := bind_ok.1 h
  rw [show fuel = 99999 + 1 from rfl, initObject] at h1
  simp only [bind, StateT.bind, Except.bind] at h1
  obtain ⟨⟨v0, s1⟩, h2, h1⟩ := bind_ok.1 h1
  obtain ⟨⟨v, s2⟩, h3, h1⟩ := bind_ok.1 h1
  obtain ⟨⟨val, s4⟩, h4, h1⟩ := bind_ok.1 h1
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
  refine ⟨99999, v0, s1, v, s2, val, h2, h3, ?_⟩
  obtain ⟨⟨⟨out, ty⟩, s5⟩, h5, h⟩ := bind_ok.1 h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [autoStores, bind, StateT.bind] at h5
  obtain ⟨⟨⟨leaves', picks⟩, s6⟩, h6, h5⟩ := bind_ok.1 h5
  obtain ⟨h0, rfl⟩ := resolveUnions_none (fun l hl => by simp at hl; subst hl; rfl) h6
  cases h0
  simp [completeArray, bind, StateT.bind, Except.bind, pure, StateT.pure,
      Except.pure, assignEV_plain, List.forIn_cons, List.forIn_nil] at h5
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h5
  exact ⟨h4, rfl⟩

/-- The initializer `i` of an object of type `t` is the expression `e`:
for a scalar, perhaps in braces (§6.7.9p11); for a structure or union,
an expression of its type (§6.7.9p13). -/
def ExprInit (t : CType) (i : Ast.Init) (e : Ast.Expr) : Prop :=
  (scalarTy t = true ∧ unbrace i = .expr e) ∨ ((∃ k tag, t = .composite k tag) ∧ i = .expr e)

theorem ExprInit.not_func {t : CType} {i : Ast.Init} {e : Ast.Expr} (h : ExprInit t i e) :
    isFunc t = false := by
  rcases h with ⟨ht, -⟩ | ⟨⟨k, tag, rfl⟩, -⟩
  · cases t <;> simp_all [scalarTy, Elab.isFunc]
  · rfl

/-- The initialization of a scalar, structure or union object with an
expression: its value, converted as for assignment, stored in the object
(§6.7.9p11, p13). -/
theorem autoInit_expr {t : CType} {c' : Bool} {core : Ident} {e : Ast.Expr} {i : Ast.Init}
    {s s' : Elab.St} {r : List Stmt × CType} (hi : ExprInit t i e)
    (h : autoInit { ty := t, const := c' } (.var core) i s = .ok (r, s')) :
    ∃ n v0 s1 v s2 val, elabExpr n e s = .ok (v0, s1) ∧ rval v0 s1 = .ok (v, s2) ∧
      convertTo t v "initialization" s2 = .ok (val, s') ∧
      r = ([.expr (.assign t (.var core) val)], t) := by
  rcases hi with ⟨ht, hi⟩ | ⟨⟨k, tag, rfl⟩, rfl⟩
  · exact autoInit_scalar ht hi h
  · exact autoInit_comp h

/-- A declaration with an initializer that keeps the type of the object,
in a block, whose specifiers give the type `t0`: as `elabDecl_auto`, for
structure and union types too (§6.7.9p22, p23). -/
theorem elabDecl_baseAuto {specs : List Ast.Spec} {ptrs : List (List String)} {dd : Ast.DirectDecl}
    {x : String} {t : CType} {s s' : Elab.St} {out : List Stmt} {t0 : CType} {c0 : Bool}
    (hb : ∀ n info s1, elabSpecs n specs s = .ok (info, s1) →
      s1 = s ∧ info = { ty := { ty := t0, const := c0 } })
    (hq : ptrs.all (·.all (· == "const")) = true) (hl : 2 ≤ s.ids.length)
    (hdd : ldirect (ptrDecl (t0, c0) ptrs).1 dd = some (x, t))
    (hot : objTy s.tenv t = true) {i : Ast.Init}
    (hA : ∀ (core : Ident) s r s', autoInit { ty := t, const := (ptrDecl (t0, c0) ptrs).2 }
      (.var core) i s = .ok (r, s') → r.2 = t)
    (h : elabDecl (.decl specs [⟨.mk ptrs dd, some i⟩]) s = .ok (out, s')) :
    ∃ core, core ∉ s.used ∧ s.isGlobalName core = false ∧ ∃ stmts s3,
      autoInit { ty := t, const := (ptrDecl (t0, c0) ptrs).2 } (.var core) i { s with
        used := core :: s.used
        ids := bindIds s.ids x (.var core ⟨t, (ptrDecl (t0, c0) ptrs).2, false⟩ false) } =
        .ok ((stmts, t), s3) ∧
      out = [seqs stmts] ∧
      s' = { s3 with
        ids := bindIds s3.ids x (.var core ⟨t, (ptrDecl (t0, c0) ptrs).2, false⟩ false)
        blocks := addBlock s3.blocks core t } := by
  unfold elabDecl at h
  simp only [bind, StateT.bind, Except.bind, atFileScope, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure] at h
  simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  simp only [StateT.bind] at h
  obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := hb _ _ _ h1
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
  obtain ⟨rfl, rfl⟩ := elabDeclarator_ldirect hq (by rw [ptrQ_fold _ _ _ hq]; exact hdd) h5
  rw [ptrQ_fold _ _ _ hq] at h4
  generalize (ptrDecl (t0, c0) ptrs).2 = c' at h4 hA ⊢
  obtain ⟨f, fs, hids⟩ : ∃ f fs, s5.ids = f :: fs := by
    cases hi : s5.ids with
    | nil => rw [hi] at hl; simp at hl
    | cons f fs => exact ⟨f, fs, rfl⟩
  simp only [objTy_isFunc hot, Bool.false_eq_true, ↓reduceIte] at h4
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
  have hty : ty' = t := hA core _ _ _ h9
  subst ty'
  simp only [bindId, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure] at h4
  simp only [Bool.or_eq_false_iff] at hfr
  simp only [List.nil_append] at h
  rcases hi9 : s9.ids with _ | ⟨f9, fs9⟩ <;> simp only [hi9] at h4 <;>
    simp only [isComplete_eq] at h4
  all_goals
    cases hsa : (sizeAlign s9.dm s9.tenv t).isSome
    · simp only [hsa, Bool.not_false, ↓reduceIte] at h4
      exact absurd h4 err_bind_ok
    simp only [hsa, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.bind] at h4
    simp only [alignedType_complete hsa] at h4
    simp only [StateT.modifyGet, StateT.pure, pure, Except.pure] at h4
    obtain ⟨rfl, rfl⟩ := h4
    refine ⟨core, by simpa using hfr.1, hfr.2, stmts, s9, ?_, ?_⟩
    · simpa [bindIds, hids] using h9
    rcases hb9 : s9.blocks with _ | ⟨b9, bs9⟩ <;> simp only [hb9] at h <;>
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;>
      exact ⟨rfl, by simp [bindIds, addBlock, hi9]⟩

/-- A declaration with an expression as initializer, in a block, whose
specifiers give the type `t0`: as `elabDecl_primI`, for structure and
union types too (§6.2.1p7, §6.7.9p11, p13). -/
theorem elabDecl_baseI {specs : List Ast.Spec} {ptrs : List (List String)} {x : String}
    {s s' : Elab.St} {out : List Stmt} {t0 : CType} {c0 : Bool}
    (hb : ∀ n info s1, elabSpecs n specs s = .ok (info, s1) →
      s1 = s ∧ info = { ty := { ty := t0, const := c0 } })
    (hq : ptrs.all (·.all (· == "const")) = true) (hl : 2 ≤ s.ids.length)
    {e : Ast.Expr} {i : Ast.Init} (hi : ExprInit (ptrDecl (t0, c0) ptrs).1 i e)
    (h : elabDecl (.decl specs [⟨.mk ptrs (.ident x), some i⟩]) s = .ok (out, s')) :
    ∃ core, core ∉ s.used ∧ s.isGlobalName core = false ∧
      ∃ n v0 s1 v s2 val s3,
      elabExpr n e { s with
        used := core :: s.used
        ids := bindIds s.ids x (.var core ⟨(ptrDecl (t0, c0) ptrs).1, (ptrDecl (t0, c0) ptrs).2, false⟩ false) } = .ok (v0, s1) ∧
      rval v0 s1 = .ok (v, s2) ∧
      convertTo (ptrDecl (t0, c0) ptrs).1 v "initialization" s2 = .ok (val, s3) ∧
      out = [.expr (.assign (ptrDecl (t0, c0) ptrs).1 (.var core) val)] ∧
      s' = { s3 with
        ids := bindIds s3.ids x (.var core ⟨(ptrDecl (t0, c0) ptrs).1, (ptrDecl (t0, c0) ptrs).2, false⟩ false)
        blocks := addBlock s3.blocks core (ptrDecl (t0, c0) ptrs).1 } := by
  unfold elabDecl at h
  simp only [bind, StateT.bind, Except.bind, atFileScope, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure] at h
  simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  simp only [StateT.bind] at h
  obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := hb _ _ _ h1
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
  generalize ptrDecl (t0, c0) ptrs = tc at h4 hi ⊢
  obtain ⟨t, c'⟩ := tc
  simp only at hi
  obtain ⟨f, fs, hids⟩ : ∃ f fs, s5.ids = f :: fs := by
    cases hi : s5.ids with
    | nil => rw [hi] at hl; simp at hl
    | cons f fs => exact ⟨f, fs, rfl⟩
  simp only [hi.not_func, Bool.false_eq_true, ↓reduceIte] at h4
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
  obtain ⟨N, v0, s10, v, s11, val, h10, h11, h12, he9⟩ := autoInit_expr hi h9
  simp only [Prod.mk.injEq] at he9
  obtain ⟨rfl, hty⟩ := he9
  subst ty'
  simp only [bindId, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure] at h4
  simp only [Bool.or_eq_false_iff] at hfr
  simp only [List.nil_append] at h
  rcases hi9 : s9.ids with _ | ⟨f9, fs9⟩ <;> simp only [hi9] at h4 <;>
    simp only [isComplete_eq] at h4
  all_goals
    cases hsa : (sizeAlign s9.dm s9.tenv t).isSome
    · simp only [hsa, Bool.not_false, ↓reduceIte] at h4
      exact absurd h4 err_bind_ok
    simp only [hsa, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.bind] at h4
    simp only [alignedType_complete hsa] at h4
    simp only [StateT.modifyGet, StateT.pure, pure, Except.pure] at h4
    obtain ⟨rfl, rfl⟩ := h4
    refine ⟨core, by simpa using hfr.1, hfr.2, N, v0, s10, v, s11, val, s9, ?_, h11, h12, ?_⟩
    · simpa [bindIds, hids] using h10
    rcases hb9 : s9.blocks with _ | ⟨b9, bs9⟩ <;> simp only [hb9] at h <;>
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;>
      exact ⟨rfl, by simp [bindIds, addBlock, hi9]⟩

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
        blocks := addBlock s3.blocks core (ptrDecl (.int k, c) ptrs).1 } :=
  elabDecl_baseI (fun _ _ _ h1 => elabSpecs_prim hp hk h1) hq hl
    (.inl ⟨ptrDecl_scalar ptrs _ c rfl, hi⟩) h

theorem lbase_cases {st : String → Option (CompositeKind × String)} {specs : List Ast.Spec}
    {t0 : CType} {c0 : Bool} (h : lbase st specs = some (t0, c0)) :
    (∃ ks k, primSpecs specs = some (ks, c0) ∧ primKind ks = some k ∧ t0 = .int k) ∨
    (∃ u tag k core, suSpecs specs = some (u, tag, c0) ∧ st tag = some (k, core) ∧
      k = (if u then .union else .struct) ∧ t0 = .composite k core) := by
  unfold lbase at h
  rcases hp : primSpecs specs with _ | ⟨ks, c⟩ <;> simp only [hp] at h
  · rcases hs : suSpecs specs with _ | ⟨u, tag, c⟩ <;> simp only [hs] at h
    · cases h
    rcases ht : st tag with _ | ⟨k, core⟩ <;> simp only [ht] at h
    · cases h
    cases u <;> cases k <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      exact .inr ⟨_, tag, _, core, rfl, ht, by simp, rfl⟩
  · obtain ⟨k, hk, h⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨ks, k, rfl, hk, rfl⟩

theorem constSpecs_mem' : ∀ (ss : List Ast.Spec), constSpecs ss = true → ∀ y ∈ ss, y = .qual "const"
  | [], _, y, hy => by cases hy
  | z :: ss, h, y, hy => by
    have : z = .qual "const" ∧ constSpecs ss = true := by
      unfold constSpecs at h; split at h <;> simp_all
    rcases List.mem_cons.1 hy with rfl | hy
    · exact this.1
    · exact constSpecs_mem' ss this.2 y hy

theorem suSpecs_mem' : ∀ (ss : List Ast.Spec) (r : Bool × String × Bool), suSpecs ss = some r →
    ∀ y ∈ ss, y = .qual "const" ∨ ∃ u tag, y = .suRef u tag
  | [], _, _, y, hy => by cases hy
  | z :: ss, r, h, y, hy => by
    have : (∃ u tag, z = .suRef u tag ∧ constSpecs ss = true) ∨
        (z = .qual "const" ∧ ∃ r', suSpecs ss = some r') := by
      unfold suSpecs at h
      split at h
      · cases h
      · rename_i u tag ss' heq
        simp only [List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        split at h
        · rename_i hc; exact .inl ⟨u, tag, rfl, hc⟩
        · cases h
      · rename_i ss' heq
        simp only [List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        obtain ⟨r', hr', -⟩ := Option.map_eq_some_iff.1 h
        exact .inr ⟨rfl, r', hr'⟩
      · cases h
    rcases List.mem_cons.1 hy with rfl | hy
    · rcases this with ⟨u, tag, rfl, -⟩ | ⟨rfl, -⟩
      · exact .inr ⟨u, tag, rfl⟩
      · exact .inl rfl
    · rcases this with ⟨u, tag, -, hc⟩ | ⟨-, r', hr⟩
      · exact .inl (constSpecs_mem' ss hc y hy)
      · exact suSpecs_mem' ss r' hr y hy
/-- The specifiers of a declaration of the fragment are type specifiers
and `const`. -/
theorem lbase_mem {st : String → Option (CompositeKind × String)} {specs : List Ast.Spec}
    {r : CType × Bool} {x : Ast.Spec} (h : lbase st specs = some r) (hx : x ∈ specs) :
    (∃ k, x = .prim k) ∨ x = .qual "const" ∨ ∃ u tag, x = .suRef u tag := by
  rcases r with ⟨t0, c0⟩
  rcases lbase_cases h with ⟨ks, k, hp, -, -⟩ | ⟨u, tag, k, core, hs, -, -, -⟩
  · rcases primSpecs_mem hp hx with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rcases suSpecs_mem' specs _ hs x hx with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

theorem ldecl_some {st : String → Option (CompositeKind × String)} {d : Ast.Decl} {x : String}
    {t : CType} {c : Bool} {i : Option Ast.Init}
    (h : ldecl st d = some (x, t, c, i)) : ∃ specs ptrs dd t0 c0 i0,
    d = .decl specs [⟨.mk ptrs dd, i0⟩] ∧ i = i0.map (unbraceAt t) ∧ lbase st specs = some (t0, c0) ∧
      ptrs.all (·.all (· == "const")) = true ∧
      ldirect (ptrDecl (t0, c0) ptrs).1 dd = some (x, t) ∧ (ptrDecl (t0, c0) ptrs).2 = c := by
  unfold ldecl at h
  split at h
  · rename_i specs ptrs dd i'
    rcases hp : lbase st specs with _ | ⟨t0, c0⟩ <;> simp only [hp] at h
    · cases h
    split at h
    · rename_i hq
      obtain ⟨⟨x', t'⟩, hd, h⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨specs, ptrs, dd, t0, c0, i', rfl, rfl, hp, hq, hd, rfl⟩
    · cases h
  · cases h

/-- A declaration of the fragment without an initializer, in a block:
the elaborator gives it a core object of its type, whose name no object
of the function or of the program has, binds its identifier to it in
the innermost scope, adds it to the objects of the innermost block, and
makes it indeterminate where the declaration is (§6.2.4p6). -/
theorem elabDecl_obj {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}
    {s s' : Elab.St} (ha : PAgrees dm σ s ctx env) {d : Ast.Decl} {x : String} {t : CType}
    {c : Bool}
    {out : List Stmt} (hd : ldecl σ.stags d = some (x, t, c, none)) (hot : objTy σ.tags t = true)
    (hl : 2 ≤ s.ids.length) (h : elabDecl d s = .ok (out, s')) :
    ∃ core, out = [.uninit core t] ∧ core ∉ s.used ∧ s.isGlobalName core = false ∧
      s' = { s with
        used := core :: s.used
        ids := bindIds s.ids x (.var core ⟨t, c, false⟩ false)
        blocks := addBlock s.blocks core t } := by
  obtain ⟨specs, ptrs, dd, t0, c0, i0, rfl, hi, hb, hq, hdd, rfl⟩ := ldecl_some hd
  cases i0 with
  | some _ => cases hi
  | none =>
    rcases lbase_cases hb with ⟨ks, k, hp, hk, rfl⟩ | ⟨u, tag, k, core, hsu, htg, hk, rfl⟩
    · exact elabDecl_prim hp hk hq hl hdd h
    · exact elabDecl_base (fun _ _ _ h1 => elabSpecs_su hsu (ha.stag _ _ _ htg) rfl hk h1) hq hl
        hdd (by rw [ha.tenv]; exact hot) (by rw [ha.tenv]; exact ha.noRun) h

theorem unbraceAt_scalar {t : CType} {i : Ast.Init} (ht : scalarTy t = true) :
    unbraceAt t i = unbrace i := by
  cases t <;> simp_all [scalarTy, unbraceAt]

/-- A declaration of the fragment with an expression as initializer, in a
block. -/
theorem elabDecl_init {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}
    {s s' : Elab.St} (ha : PAgrees dm σ s ctx env) {d : Ast.Decl} {x : String} {t : CType}
    {c : Bool} {e : Ast.Expr}
    {out : List Stmt} (hd : ldecl σ.stags d = some (x, t, c, some (.expr e)))
    (hot : objTy σ.tags t = true)
    (ht : scalarTy t = true ∨ ∃ k tag, t = .composite k tag) (hl : 2 ≤ s.ids.length)
    (h : elabDecl d s = .ok (out, s')) :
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
  obtain ⟨specs, ptrs, dd, t0, c0, i0, rfl, hi, hb, hq, hdd, rfl⟩ := ldecl_some hd
  rcases ldirect_cases dd hdd with ⟨rfl, rfl⟩ | ⟨_, _, rfl⟩
  · cases i0 with
    | none => cases hi
    | some i1 =>
      simp only [Option.map_some, Option.some.injEq] at hi
      have hx : ExprInit (ptrDecl (t0, c0) ptrs).1 i1 e := by
        rcases ht with ht | ⟨k, tag, ht⟩
        · exact .inl ⟨ht, by rw [← unbraceAt_scalar ht]; exact hi.symm⟩
        · refine .inr ⟨⟨k, tag, ht⟩, ?_⟩
          rw [ht] at hi; exact hi.symm
      rcases lbase_cases hb with ⟨ks, k, hp, hk, rfl⟩ | ⟨u, tag, k, core, hsu, htg, hk, rfl⟩
      · exact elabDecl_baseI (fun _ _ _ h1 => elabSpecs_prim hp hk h1) hq hl hx h
      · exact elabDecl_baseI (fun _ _ _ h1 => elabSpecs_su hsu (ha.stag _ _ _ htg) rfl hk h1)
          hq hl hx h
  · rcases ht with ht | ⟨_, _, ht⟩
    · simp [scalarTy] at ht
    · cases ht

/-! ## The fragment does not depend on where objects are -/

variable {dm : DataModel} {σ : PEnv}

@[simp] theorem PEnv.erase_tags (σ : PEnv) : σ.erase.tags = σ.tags := rfl
@[simp] theorem PEnv.erase_stags (σ : PEnv) : σ.erase.stags = σ.stags := rfl
@[simp] theorem PEnv.bind_stags (σ : PEnv) (x : String) (d : PDen) :
    (σ.bind x d).stags = σ.stags := rfl
@[simp] theorem PEnv.erase_cq (σ : PEnv) : σ.erase.cq = σ.cq := rfl
@[simp] theorem PEnv.erase_ret (σ : PEnv) : σ.erase.ret = σ.ret := rfl
@[simp] theorem PEnv.erase_ids (σ : PEnv) (x : String) :
    σ.erase.ids x = (σ.ids x).map PDen.erase := rfl

theorem constFree_erase {n : Nat} {t : CType} : constFree σ.erase n t = constFree σ n t := by
  induction n generalizing t <;> cases t <;> simp [constFree, *]

/-- The types of expressions do not depend on where objects are
(§6.5.1p2). -/
theorem qty_erase (e : Ast.Expr) : qty dm σ.erase e = qty dm σ e := by
  induction e using qty.induct (dm := dm) (σ := σ)
    (motive_2 := fun as ts => qtyArgs dm σ.erase as ts = qtyArgs dm σ as ts) <;>
    first
    | (rw [qty, qty]; simp_all [PDen.erase, constFree_erase]; done)
    | rfl
    | (simp only [qtyArgs]; simp_all; done)
    | (rw [qtyArgs.eq_def, qtyArgs.eq_def]; split <;> simp_all; done)
    -- the arguments of a call, but for the shapes above
    | (rename_i as ts _ _; cases as <;> cases ts <;> simp_all [qtyArgs]; done)
    | (rw [qty.eq_def, qty.eq_def]; try (split <;> simp_all))
  -- an identifier that denotes a function
  all_goals (split <;> (try rfl) <;> rename_i heq <;> simp only [Option.map_eq_some_iff] at heq <;>
    obtain ⟨d, hd, he⟩ := heq <;> cases d <;> simp_all [PDen.erase])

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

theorem linitIOk_erase {t : CType} {i : Ast.Init} : linitIOk dm σ.erase t i = linitIOk dm σ t i := by
  cases i with
  | expr e => exact linitOk_erase
  | list items b =>
    have e : linitOk dm σ.erase = linitOk dm σ := by funext t e; exact linitOk_erase
    simp only [linitIOk, e, PEnv.erase_tags]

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
    simp only [lstmtOk, PEnv.erase_stags]
    split
    · rename_i x t k h
      rw [ldeclOk_erase, ← pcondOk_erase (σ := σ.erase.bind x (.obj t k default)),
        ← peffOk_erase (σ := σ.erase.bind x (.obj t k default)),
        ← lstmtOk_erase (σ.erase.bind x (.obj t k default)) b, PEnv.erase_bind_erase,
        pcondOk_erase, peffOk_erase, lstmtOk_erase (σ.bind x (.obj t k default)) b]
    · rename_i x t k e h
      rw [ldeclOk_erase, ← pcondOk_erase (σ := σ.erase.bind x (.obj t k default)),
        ← peffOk_erase (σ := σ.erase.bind x (.obj t k default)),
        ← linitIOk_erase (σ := σ.erase.bind x (.obj t k default)),
        ← lstmtOk_erase (σ.erase.bind x (.obj t k default)) b, PEnv.erase_bind_erase,
        pcondOk_erase, peffOk_erase, linitIOk_erase, lstmtOk_erase (σ.bind x (.obj t k default)) b]
    · rfl

theorem litemsOk_erase : ∀ (σ : PEnv) (items : List Ast.BlockItem),
    litemsOk dm σ.erase items = litemsOk dm σ items
  | σ, [] => rfl
  | σ, .stmt _ s :: rest => by simp [litemsOk, lstmtOk_erase σ s, litemsOk_erase σ rest]
  | σ, .decl _ d :: rest => by
    simp only [litemsOk, PEnv.erase_stags]
    split
    · rename_i x t c h
      rw [ldeclOk_erase, ← litemsOk_erase (σ.erase.bind x (.obj t c default)) rest,
        PEnv.erase_bind_erase, litemsOk_erase (σ.bind x (.obj t c default)) rest]
    · rename_i x t c e h
      rw [ldeclOk_erase, ← litemsOk_erase (σ.erase.bind x (.obj t c default)) rest,
        PEnv.erase_bind_erase, litemsOk_erase (σ.bind x (.obj t c default)) rest,
        ← linitIOk_erase (σ := σ.erase.bind x (.obj t c default)), PEnv.erase_bind_erase,
        linitIOk_erase]
    · rfl
end

/-- A declaration of block items of the fragment. -/
theorem litemsOk_decl {l : Nat} {d : Ast.Decl} {rest : List Ast.BlockItem}
    (h : litemsOk dm σ (.decl l d :: rest) = true) :
    ∃ x t c i, ldecl σ.stags d = some (x, t, c, i) ∧ ldeclOk dm σ x t = true ∧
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

/-- An object with an expression as initializer of the fragment has a
scalar type or a structure or union type. -/
theorem linitOk_cases {t : CType} {e : Ast.Expr} (h : linitOk dm σ t e = true) :
    scalarTy t = true ∨ ∃ k tag, t = .composite k tag := by
  unfold linitOk at h
  split at h
  · split at h
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr ⟨_, _, rfl⟩
    · cases h
  · cases h

/-- The initializer of a declaration is of the fragment wherever its
object is. -/
theorem linitOk_bind {x : String} {t t' : CType} {c : Bool} (p : Pointer) {e : Ast.Expr} :
    linitOk dm (σ.bind x (.obj t c p)) t' e = linitOk dm (σ.bind x (.obj t c default)) t' e := by
  rw [← linitOk_erase, PEnv.erase_bind_obj, linitOk_erase]

theorem linitIOk_bind {x : String} {t t' : CType} {c : Bool} (p : Pointer) {i : Ast.Init} :
    linitIOk dm (σ.bind x (.obj t c p)) t' i = linitIOk dm (σ.bind x (.obj t c default)) t' i := by
  rw [← linitIOk_erase, PEnv.erase_bind_obj, linitIOk_erase]

/-- The objects a block of the fragment declares have a positive size
that a `ptrdiff_t` holds (§6.2.6.1p2, §6.5.6p9). -/
theorem litemsOk_sizes (hs : PSane dm) :
    ∀ {σ : PEnv} {items : List Ast.BlockItem}, (∀ ci ∈ σ.tags, 0 < ci.size) →
    litemsOk dm σ items = true →
    ∀ t ∈ blockTys σ.stags items, ∀ sz a, sizeAlign dm σ.tags t = some (sz, a) →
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

/-- Ending a lifetime keeps the functions where they are: it changes only
whether an allocation is live. -/
theorem FunsAt.kill {m : Mem} (hm : FunsAt ctx m) (id : AllocId) : FunsAt ctx (m.kill id) := by
  refine hm.mono fun i a ha => ?_
  simp only [Mem.kill, List.getElem?_modify, ha]
  exact ⟨_, rfl, by split <;> rfl⟩

theorem Small.kill {m : Mem} (hm : Small dm ctx m) (id : AllocId) : Small dm ctx (m.kill id) := by
  refine ⟨?_, hm.2.kill id⟩
  intro a ha
  simp only [Mem.kill] at ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  simp only [List.getElem_modify]
  have hi' : i < m.allocs.length := by simpa using hi
  have := hm.1 _ (List.getElem_mem hi')
  split <;> simpa using this

theorem Small.killAll {m : Mem} (hm : Small dm ctx m) : ∀ ps : List Pointer, Small dm ctx (lkillM ps m)
  | [] => hm
  | p :: ps => by
    show Small dm ctx (match p.prov with
      | .alloc id => (lkillM ps m).kill id
      | .empty => lkillM ps m)
    cases p.prov with
    | alloc id => exact (Small.killAll hm ps).kill id
    | empty => exact Small.killAll hm ps

/-- An allocation keeps the functions where they are: it appends. -/
theorem FunsAt.alloc {m m' : Mem} {k : AllocKind} {sz a : Nat} {ro : Bool} {init : List MemByte}
    {id : AllocId} (hm : FunsAt ctx m) (h : m.alloc k sz a ro init = some (m', id)) :
    FunsAt ctx m' := by
  unfold Mem.alloc at h
  dsimp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    refine hm.mono fun i b hb => ⟨b, ?_, rfl⟩
    exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1).trans hb
  · cases h

theorem Small.alloc {m m' : Mem} {sz a : Nat} {id : AllocId} (hm : Small dm ctx m)
    (hs : 0 < sz) (hb : (sz : Int) ≤ dm.maxValue (pdKind dm))
    (h : m.alloc .object sz a false = some (m', id)) : Small dm ctx m' := by
  refine ⟨?_, hm.2.alloc h⟩
  unfold Mem.alloc at h
  dsimp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    intro b hb'
    simp only [List.mem_append, List.mem_singleton] at hb'
    rcases hb' with hb' | rfl
    · exact hm.1 b hb'
    · simp only
      rw [Nat.max_eq_left hs]
      exact hb
  · cases h

theorem Small.ofLalloc {E : TypeEnv} :
    ∀ (ts : List CType) {m m1 : Mem} {ps : List Pointer}, Small dm ctx m →
    (∀ t ∈ ts, ∀ sz a, sizeAlign dm E t = some (sz, a) → 0 < sz ∧ (sz : Int) ≤ dm.maxValue (pdKind dm)) →
    lalloc dm E m ts = some (m1, ps) → Small dm ctx m1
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
