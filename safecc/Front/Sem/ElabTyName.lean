-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.PEff
import safecc.Front.Sem.ElabPtr

/-!
# The elaborator on type names

What the elaborator gives for the declaration specifiers and the pointer
declarators of the fragment (`lbase`, `ptrDecl`): the type the semantics
gives them (§6.7.2p2, §6.7.2.3p7, §6.7.3, §6.7.6.1p1), with its state
unchanged; and so for a type name of the fragment (`ltyName`, §6.7.7).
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

/-- The step of the loop of `elabSpecs` on a type qualifier of the
fragment (§6.7.3). -/
def qualStep (q : String) (b : PrimCount × Option QType × SpecInfo × Bool × Bool) :
    PrimCount × Option QType × SpecInfo × Bool × Bool :=
  if q == "const" then (b.1, b.2.1, b.2.2.1, true, b.2.2.2.2)
  else (b.1, b.2.1, b.2.2.1, b.2.2.2.1, true)

/-- What `qualStep` gives: the qualifier with those before it. -/
theorem qualStep_eq {q : String} {c : Qual} (h : qualOf q = some c)
    (b : PrimCount × Option QType × SpecInfo × Bool × Bool) :
    qualStep q b = (b.1, b.2.1, b.2.2.1, b.2.2.2.1 || c.const, b.2.2.2.2 || c.volatile) := by
  rcases qualOf_some h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [qualStep]

/-- The step of the loop of `elabSpecs` on a specifier of the fragment. -/
def specStep (b : PrimCount × Option QType × SpecInfo × Bool × Bool) : Ast.Spec →
    PrimCount × Option QType × SpecInfo × Bool × Bool
  | .prim k => (b.1.add k, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2)
  | .qual q => qualStep q b
  | _ => b

/-- Unfolding `primSpecs` on a list with a first specifier. -/
theorem primSpecs_cons {x : Ast.Spec} {ss : List Ast.Spec} {r : List String × Qual}
    (h : primSpecs (x :: ss) = some r) :
    (∃ k r', x = .prim k ∧ primSpecs ss = some r' ∧ r = (k :: r'.1, r'.2)) ∨
    (∃ q c r', x = .qual q ∧ qualOf q = some c ∧ primSpecs ss = some r' ∧ r = (r'.1, c.or r'.2)) := by
  cases x with
  | prim k =>
    simp only [primSpecs] at h
    obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inl ⟨k, r', rfl, h', rfl⟩
  | qual q =>
    obtain ⟨c, r', h1, h2, h3⟩ := primSpecs_qual.1 h
    exact .inr ⟨q, c, r', rfl, h1, h2, h3⟩
  | _ => simp [primSpecs] at h

theorem primSpecs_mem {specs : List Ast.Spec} {r : List String × Qual} {x : Ast.Spec}
    (h : primSpecs specs = some r) (hx : x ∈ specs) :
    (∃ k, x = .prim k) ∨ x = .qual "const" ∨ x = .qual "volatile" := by
  induction specs generalizing r with
  | nil => cases hx
  | cons y ss ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · rcases primSpecs_cons h with ⟨k, _, rfl, -⟩ | ⟨q, c, _, rfl, hq, -⟩
      · exact .inl ⟨k, rfl⟩
      · rcases qualOf_some hq with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
    · rcases primSpecs_cons h with ⟨_, _, -, h', -⟩ | ⟨_, _, _, -, -, h', -⟩ <;> exact ih h' hx

theorem specStep_fold (specs : List Ast.Spec) : ∀ {ks : List String} {c : Qual}
    (p : PrimCount) (i : SpecInfo) (c0 v0 : Bool), primSpecs specs = some (ks, c) →
    specs.foldl specStep (p, none, i, c0, v0) =
      (ks.foldl PrimCount.add p, none, i, c0 || c.const, v0 || c.volatile) := by
  induction specs with
  | nil =>
    intro ks c p i c0 v0 h
    simp only [primSpecs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | cons x ss ih =>
    intro ks c p i c0 v0 h
    rcases primSpecs_cons h with ⟨k, ⟨ks', c'⟩, rfl, h', e⟩ | ⟨q, c1, ⟨ks', c'⟩, rfl, hq, h', e⟩ <;>
      simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e
    · simp only [List.foldl_cons, specStep]
      exact ih _ _ _ _ h'
    · simp only [List.foldl_cons, specStep, qualStep_eq hq]
      rw [ih _ _ _ _ h']
      simp [Bool.or_assoc]

/-- The declaration specifiers of the fragment give the type that
`primSpecs` and `primKind` give, and nothing else (§6.7.2p2, §6.7.3). -/
theorem elabSpecs_prim {n : Nat} {specs : List Ast.Spec} {s s' : Elab.St} {info : SpecInfo}
    {ks : List String} {c : Qual} {k : IntKind}
    (hp : primSpecs specs = some (ks, c)) (hk : primKind ks = some k)
    (h : elabSpecs n specs s = .ok (info, s')) :
    s' = s ∧ info = { ty := { ty := .int k, const := c.const, volatile := c.volatile } } := by
  cases n with
  | zero => rw [elabSpecs] at h; exact absurd h err_ok
  | succ n =>
  rw [elabSpecs] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [forIn_yield _ _ specStep] at h
  · rw [specStep_fold specs _ _ _ _ hp] at h
    obtain ⟨ht, hz⟩ := primKind_type hk
    simp [ht, hz, pure, StateT.pure, Except.pure] at h
    exact ⟨h.2.symm, h.1.symm⟩
  · intro x hx b s
    obtain ⟨k, rfl⟩ | rfl | rfl := primSpecs_mem hp hx <;> rfl

theorem floatSpellings_type : ∀ w ∈ floatSpellings,
    (w.1.foldl PrimCount.add {}).type = .ok (.float w.2) ∧ (w.1.foldl PrimCount.add {}).total ≠ 0 := by
  intro w hw
  simp only [floatSpellings, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩

/-- The type specifiers of a real floating type name the type `primFloat`
gives, in any order (§6.7.2p2). -/
theorem primFloat_type {ks : List String} {k : FloatKind} (h : primFloat ks = some k) :
    (ks.foldl PrimCount.add {}).type = .ok (.float k) ∧ (ks.foldl PrimCount.add {}).total ≠ 0 := by
  unfold primFloat at h
  rcases hf : floatSpellings.find? (fun w => ks.isPerm w.1) with _ | w <;> rw [hf] at h
  · cases h
  simp only [Option.map_some, Option.some.injEq] at h
  subst h
  have hp : ks.Perm w.1 := List.isPerm_iff.1 (by simpa using List.find?_some hf)
  rw [hp.foldl_eq' (fun x _ y _ z => PrimCount.add_comm z x y)]
  exact floatSpellings_type w (List.mem_of_find?_eq_some hf)

/-- The declaration specifiers of a real floating type, `const` or not,
give the type, and nothing else (§6.7.2p2, §6.7.3). -/
theorem elabSpecs_float {n : Nat} {specs : List Ast.Spec} {s s' : Elab.St} {info : SpecInfo}
    {ks : List String} {c : Qual} {k : FloatKind}
    (hp : primSpecs specs = some (ks, c)) (hk : primFloat ks = some k)
    (h : elabSpecs n specs s = .ok (info, s')) :
    s' = s ∧ info = { ty := { ty := .float k, const := c.const, volatile := c.volatile } } := by
  cases n with
  | zero => rw [elabSpecs] at h; exact absurd h err_ok
  | succ n =>
  rw [elabSpecs] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [forIn_yield _ _ specStep] at h
  · rw [specStep_fold specs _ _ _ _ hp] at h
    obtain ⟨ht, hz⟩ := primFloat_type hk
    simp [ht, hz, pure, StateT.pure, Except.pure] at h
    exact ⟨h.2.symm, h.1.symm⟩
  · intro x hx b s
    obtain ⟨k, rfl⟩ | rfl | rfl := primSpecs_mem hp hx <;> rfl

/-- The type specifiers of the fragment name the type `primTy` gives, in
any order (§6.7.2p2). -/
theorem primTy_type {ks : List String} {t : CType} (h : primTy ks = some t) :
    (ks.foldl PrimCount.add {}).type = .ok t ∧ (ks.foldl PrimCount.add {}).total ≠ 0 ∧
      baseTy t = true := by
  unfold primTy at h
  split at h
  · rename_i k hk
    cases h
    exact ⟨(primKind_type hk).1, (primKind_type hk).2, rfl⟩
  · split at h
    · rename_i k hk
      split at h
      · rename_i hf
        cases h
        exact ⟨(primFloat_type hk).1, (primFloat_type hk).2, hf⟩
      · cases h
    · cases h

/-- The declaration specifiers of the fragment give the type `primTy`
gives, and nothing else (§6.7.2p2, §6.7.3). -/
theorem elabSpecs_primTy {n : Nat} {specs : List Ast.Spec} {s s' : Elab.St} {info : SpecInfo}
    {ks : List String} {c : Qual} {t : CType}
    (hp : primSpecs specs = some (ks, c)) (hk : primTy ks = some t)
    (h : elabSpecs n specs s = .ok (info, s')) :
    s' = s ∧ info = { ty := { ty := t, const := c.const, volatile := c.volatile } } := by
  unfold primTy at hk
  split at hk
  · rename_i k hk'
    cases hk
    exact elabSpecs_prim hp hk' h
  · split at hk
    · rename_i k hk'
      split at hk
      · rename_i hf
        cases hk
        exact elabSpecs_float hp hk' h
      · cases hk
    · cases hk

/-- The declaration specifiers `void`, `const` or not, give `void`, and
nothing else (§6.7.2p2, §6.7.3). -/
theorem elabSpecs_voidC {n : Nat} {specs : List Ast.Spec} {s s' : Elab.St} {info : SpecInfo}
    {c : Qual} (hp : primSpecs specs = some (["void"], c))
    (h : elabSpecs n specs s = .ok (info, s')) :
    s' = s ∧ info = { ty := { ty := .void, const := c.const, volatile := c.volatile } } := by
  cases n with
  | zero => rw [elabSpecs] at h; exact absurd h err_ok
  | succ n =>
  rw [elabSpecs] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [forIn_yield _ _ specStep] at h
  · rw [specStep_fold specs _ _ _ _ hp] at h
    have ht : (({} : PrimCount).add "void").type = .ok .void := rfl
    have hz : (({} : PrimCount).add "void").total ≠ 0 := by decide
    simp [ht, hz, pure, StateT.pure, Except.pure] at h
    exact ⟨h.2.symm, h.1.symm⟩
  · intro x hx b s
    obtain ⟨k, rfl⟩ | rfl | rfl := primSpecs_mem hp hx <;> rfl

/-- The type a pointer declarator with the qualifiers `q` makes of `t`
(§6.7.6.1p1), as the elaborator has it. -/
def ptrQ (t : QType) (q : List String) : QType :=
  { ty := .pointer { const := t.const, volatile := t.volatile } t.ty, const := q.contains "const",
    volatile := q.contains "volatile" }

theorem pquOk_contains {q : List String} (h : pquOk q = true) {w : String}
    (hw : w ≠ "const") (hw' : w ≠ "restrict") : q.contains w = false := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    simp only [pquOk, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    simp only [List.contains_cons, ih h.2, Bool.or_false, beq_eq_false_iff_ne]
    rcases h.1 with rfl | rfl
    · exact hw
    · exact hw'

theorem pquOk_countOf {q : List String} (h : pquOk q = true) : Ast.countOf q = none := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    simp only [pquOk, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    simp only [Ast.countOf, List.findSome?_cons] at ih ⊢
    rcases h.1 with rfl | rfl
    · rw [show Ast.countedBy? "const" = none by decide]
      exact ih h.2
    · rw [show Ast.countedBy? "restrict" = none by decide]
      exact ih h.2

/-- The qualifiers of the fragment are not `__counted_by ( n )`. -/
theorem pquOk_filter {q : List String} (h : pquOk q = true) :
    q.filter (fun k => (Ast.countedBy? k).isNone) = q := by
  rw [List.filter_eq_self]
  intro a ha
  have := List.all_eq_true.1 h a ha
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with rfl | rfl <;> decide

theorem elabDeclarator_ptrs {n : Nat} {base : QType} {ptrs : List (List String)} {x : String}
    {s s' : Elab.St} {di : DeclInfo} (hq : ptrs.all pquOk = true)
    (h : elabDeclarator n base (.mk ptrs (.ident x)) s = .ok (di, s')) :
    s' = s ∧ di = { name := some x, ty := ptrs.foldl ptrQ base } := by
  cases n with
  | zero => rw [elabDeclarator] at h; exact absurd h err_ok
  | succ n =>
  rw [elabDeclarator] at h
  obtain ⟨-, h⟩ := ite_err_ok h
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
    have hc : pquOk q = true := List.all_eq_true.1 hq q hq'
    have ha : q.contains "_Atomic" = false := pquOk_contains hc (by decide) (by decide)
    simp only [ha, Bool.false_eq_true, ↓reduceIte, pquOk_countOf hc, Option.isSome_none]
    rfl
/-- The type the declarator gives is that of `ptrDecl` (§6.7.6.1p1). -/
theorem ptrQ_fold : ∀ (ptrs : List (List String)) (t : CType) (c : Qual),
    ptrs.all pquOk = true →
    ptrs.foldl ptrQ { ty := t, const := c.const, volatile := c.volatile } =
      { ty := (ptrDecl (t, c) ptrs).1, const := (ptrDecl (t, c) ptrs).2.const,
        volatile := (ptrDecl (t, c) ptrs).2.volatile }
  | [], _, _, _ => rfl
  | q :: qs, t, c, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.foldl_cons, ptrDecl]
    have hv : q.contains "volatile" = false := pquOk_contains h.1 (by decide) (by decide)
    have e : ptrQ { ty := t, const := c.const, volatile := c.volatile } q =
        { ty := .pointer c.quals t, const := ({ const := q.contains "const" } : Qual).const,
          volatile := ({ const := q.contains "const" } : Qual).volatile } := by
      simp only [ptrQ, hv]
    rw [e]
    exact ptrQ_fold qs _ _ h.2

/-! ## Structure and union types -/

/-- The variables of the loop of `elabSpecs`: the type specifiers so far,
the type a specifier named, the other specifiers, `const` and `volatile`. -/
abbrev SpecB := PrimCount × Option QType × SpecInfo × Bool × Bool

/-- What a loop over specifiers does with a qualifier (`qualStep`). -/
def QualOk (f : Ast.Spec → SpecB → E (ForInStep SpecB)) (s : Elab.St) : Prop :=
  ∀ q c, qualOf q = some c → ∀ b : SpecB, f (.qual q) b s = .ok (.yield (qualStep q b), s)

theorem QualOk.of {f : Ast.Spec → SpecB → E (ForInStep SpecB)} {s : Elab.St}
    (h1 : ∀ b : SpecB, f (.qual "const") b s = .ok (.yield (b.1, b.2.1, b.2.2.1, true, b.2.2.2.2), s))
    (h2 : ∀ b : SpecB, f (.qual "volatile") b s = .ok (.yield (b.1, b.2.1, b.2.2.1, b.2.2.2.1, true), s)) :
    QualOk f s := by
  intro q c hq b
  rcases qualOf_some hq with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact h1 b
  · exact h2 b

theorem qualSpecs_cons {x : Ast.Spec} {ss : List Ast.Spec} {c : Qual} (h : qualSpecs (x :: ss) = some c) :
    ∃ q c1 c2, x = .qual q ∧ qualOf q = some c1 ∧ qualSpecs ss = some c2 ∧ c = c1.or c2 := by
  cases x with
  | qual q =>
    obtain ⟨c1, c2, h1, h2, h3⟩ := qualSpecs_qual.1 h
    exact ⟨q, c1, c2, rfl, h1, h2, h3⟩
  | _ => simp [qualSpecs] at h

theorem suSpecs_cons {x : Ast.Spec} {ss : List Ast.Spec} {r : Bool × String × Qual}
    (h : suSpecs (x :: ss) = some r) :
    (∃ u tag c, x = .suRef u tag ∧ qualSpecs ss = some c ∧ r = (u, tag, c)) ∨
    (∃ q c r', x = .qual q ∧ qualOf q = some c ∧ suSpecs ss = some r' ∧ r = (r'.1, r'.2.1, c.or r'.2.2)) := by
  cases x with
  | suRef u tag =>
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inl ⟨u, tag, c, rfl, hc, rfl⟩
  | qual q =>
    obtain ⟨c, r', h1, h2, h3⟩ := suSpecs_qual.1 h
    exact .inr ⟨q, c, r', rfl, h1, h2, h3⟩
  | _ => simp [suSpecs] at h

theorem qualSpecs_loop {f : Ast.Spec → SpecB → E (ForInStep SpecB)} {s : Elab.St} (hc : QualOk f s) :
    ∀ (ss : List Ast.Spec) (c : Qual), qualSpecs ss = some c → ∀ b : SpecB,
      forIn ss b f s = .ok ((b.1, b.2.1, b.2.2.1, b.2.2.2.1 || c.const, b.2.2.2.2 || c.volatile), s)
  | [], c, h, b => by
    simp only [qualSpecs, Option.some.injEq] at h
    subst h
    simp [pure, StateT.pure, Except.pure]
  | x :: ss, c, h, b => by
    obtain ⟨q, c1, c2, rfl, hq, h', rfl⟩ := qualSpecs_cons h
    simp only [List.forIn_cons, bind, StateT.bind, Except.bind, hc q c1 hq]
    rw [qualSpecs_loop hc ss c2 h', qualStep_eq hq]
    simp [Bool.or_assoc]

theorem suSpecs_loop {f : Ast.Spec → SpecB → E (ForInStep SpecB)} {s : Elab.St} {u : Bool}
    {tag : String} {q : QType} (hc : QualOk f s)
    (hs : ∀ b : SpecB, b.2.1 = none →
      f (.suRef u tag) b s = .ok (.yield (b.1, some q, b.2.2.1, b.2.2.2.1, b.2.2.2.2), s)) :
    ∀ (specs : List Ast.Spec) (c : Qual), suSpecs specs = some (u, tag, c) → ∀ b : SpecB, b.2.1 = none →
      forIn specs b f s =
        .ok ((b.1, some q, b.2.2.1, b.2.2.2.1 || c.const, b.2.2.2.2 || c.volatile), s)
  | [], _, h, _, _ => by simp [suSpecs] at h
  | x :: ss, c, h, b, hb => by
    rcases suSpecs_cons h with ⟨u', tag', c1, rfl, hcs, e⟩ | ⟨q', c1, ⟨u', tag', c'⟩, rfl, hq, h', e⟩ <;>
      simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e
    · simp only [List.forIn_cons, bind, StateT.bind, Except.bind, hs b hb]
      rw [qualSpecs_loop hc ss _ hcs]
    · simp only [List.forIn_cons, bind, StateT.bind, Except.bind, hc q' c1 hq]
      rw [suSpecs_loop hc hs ss c' h' (qualStep q' b) (by rw [qualStep_eq hq]; exact hb), qualStep_eq hq]
      simp [Bool.or_assoc]

/-- Declaration specifiers that name a structure or union type by a tag
in scope give that type, and nothing else (§6.7.2.1, §6.7.2.3p7–p9,
§6.7.3). -/
theorem elabSpecs_su {n : Nat} {specs : List Ast.Spec} {s s' : Elab.St} {info : SpecInfo}
    {u : Bool} {tag : String} {c : Qual} {ti : TagInfo}
    (hp : suSpecs specs = some (u, tag, c)) (ht : s.tags.findSome? (·.lookup tag) = some ti)
    (he : ti.isEnum = false) (hk : ti.kind = (if u then .union else .struct))
    (h : elabSpecs n specs s = .ok (info, s')) :
    s' = s ∧ info = { ty := { ty := .composite ti.kind ti.core, const := c.const, volatile := c.volatile } } := by
  cases n with
  | zero => rw [elabSpecs] at h; exact absurd h err_ok
  | succ n =>
  rw [elabSpecs] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [suSpecs_loop (q := { ty := .composite ti.kind ti.core }) (.of (fun b => rfl) (fun b => rfl)) (fun b hb => ?_) specs c hp _ rfl] at h
  · simp [pure, StateT.pure, Except.pure, PrimCount.total] at h
    exact ⟨h.2.symm, h.1.symm⟩
  · simp [hb, lookupTag, ht, he, hk, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

theorem tdSpecs_cons {x : Ast.Spec} {ss : List Ast.Spec} {r : String × Qual}
    (h : tdSpecs (x :: ss) = some r) :
    (∃ y c, x = .typedefName y ∧ qualSpecs ss = some c ∧ r = (y, c)) ∨
    (∃ q c r', x = .qual q ∧ qualOf q = some c ∧ tdSpecs ss = some r' ∧ r = (r'.1, c.or r'.2)) := by
  cases x with
  | typedefName y =>
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inl ⟨y, c, rfl, hc, rfl⟩
  | qual q =>
    obtain ⟨c, r', h1, h2, h3⟩ := tdSpecs_qual.1 h
    exact .inr ⟨q, c, r', rfl, h1, h2, h3⟩
  | _ => simp [tdSpecs] at h

theorem enumSpecs_cons {x : Ast.Spec} {ss : List Ast.Spec} {r : String × Qual}
    (h : enumSpecs (x :: ss) = some r) :
    (∃ y c, x = .enumRef y ∧ qualSpecs ss = some c ∧ r = (y, c)) ∨
    (∃ q c r', x = .qual q ∧ qualOf q = some c ∧ enumSpecs ss = some r' ∧ r = (r'.1, c.or r'.2)) := by
  cases x with
  | enumRef y =>
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inl ⟨y, c, rfl, hc, rfl⟩
  | qual q =>
    obtain ⟨c, r', h1, h2, h3⟩ := enumSpecs_qual.1 h
    exact .inr ⟨q, c, r', rfl, h1, h2, h3⟩
  | _ => simp [enumSpecs] at h

theorem tdSpecs_loop {f : Ast.Spec → SpecB → E (ForInStep SpecB)} {s : Elab.St} {y : String}
    {q : QType} (hc : QualOk f s)
    (hs : ∀ b : SpecB, b.2.1 = none →
      f (.typedefName y) b s = .ok (.yield (b.1, some q, b.2.2.1, b.2.2.2.1, b.2.2.2.2), s)) :
    ∀ (specs : List Ast.Spec) (c : Qual), tdSpecs specs = some (y, c) → ∀ b : SpecB, b.2.1 = none →
      forIn specs b f s =
        .ok ((b.1, some q, b.2.2.1, b.2.2.2.1 || c.const, b.2.2.2.2 || c.volatile), s)
  | [], _, h, _, _ => by simp [tdSpecs] at h
  | x :: ss, c, h, b, hb => by
    rcases tdSpecs_cons h with ⟨y', c1, rfl, hcs, e⟩ | ⟨q', c1, ⟨y', c'⟩, rfl, hq, h', e⟩ <;>
      simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e
    · simp only [List.forIn_cons, bind, StateT.bind, Except.bind, hs b hb]
      rw [qualSpecs_loop hc ss _ hcs]
    · simp only [List.forIn_cons, bind, StateT.bind, Except.bind, hc q' c1 hq]
      rw [tdSpecs_loop hc hs ss c' h' (qualStep q' b) (by rw [qualStep_eq hq]; exact hb), qualStep_eq hq]
      simp [Bool.or_assoc]

/-- Declaration specifiers that name a type by a typedef name in scope
give that type, with its qualifiers and those they have, and
nothing else (§6.7.8p3, §6.7.3). -/
theorem elabSpecs_td {n : Nat} {specs : List Ast.Spec} {s s' : Elab.St} {info : SpecInfo}
    {y : String} {c c' : Qual} {t : CType}
    (hp : tdSpecs specs = some (y, c))
    (ht : s.ids.findSome? (·.lookup y) = some (.typedef { ty := t, const := c'.const, volatile := c'.volatile }))
    (h : elabSpecs n specs s = .ok (info, s')) :
    s' = s ∧ info = { ty := { ty := t, const := c'.const || c.const, volatile := c'.volatile || c.volatile } } := by
  cases n with
  | zero => rw [elabSpecs] at h; exact absurd h err_ok
  | succ n =>
  rw [elabSpecs] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [tdSpecs_loop (q := { ty := t, const := c'.const, volatile := c'.volatile }) (.of (fun b => rfl) (fun b => rfl)) (fun b hb => ?_) specs c hp _ rfl] at h
  · simp [pure, StateT.pure, Except.pure, PrimCount.total] at h
    exact ⟨h.2.symm, h.1.symm⟩
  · simp [hb, lookupId, ht, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

theorem errBind_ok {α β : Type} {m : String} {f : α → E β} {s : Elab.St} {x : β × Elab.St} :
    StateT.bind (err m : E α) f s ≠ .ok x := by
  intro h
  simp only [StateT.bind, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i heq; exact err_ok heq

theorem enumSpecs_loop {f : Ast.Spec → SpecB → E (ForInStep SpecB)} {s : Elab.St} {tag : String}
    {q : QType} (hc : QualOk f s)
    (hs : ∀ (b : SpecB) r s', b.2.1 = none → f (.enumRef tag) b s = .ok (r, s') →
      r = .yield (b.1, some q, b.2.2.1, b.2.2.2.1, b.2.2.2.2) ∧ s' = s) :
    ∀ (specs : List Ast.Spec) (c : Qual), enumSpecs specs = some (tag, c) → ∀ (b : SpecB) r s',
      b.2.1 = none → forIn specs b f s = .ok (r, s') →
      r = (b.1, some q, b.2.2.1, b.2.2.2.1 || c.const, b.2.2.2.2 || c.volatile) ∧ s' = s
  | [], _, h, _, _, _, _, _ => by simp [enumSpecs] at h
  | x :: ss, c, h, b, r, s', hb, hf => by
    rcases enumSpecs_cons h with ⟨tag', c1, rfl, hcs, e⟩ | ⟨q', c1, ⟨tag', c'⟩, rfl, hq, h', e⟩ <;>
      simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e
    · simp only [List.forIn_cons, bind, StateT.bind, Except.bind] at hf
      rcases e1 : f (.enumRef tag) b s with e | ⟨r1, s1⟩ <;> rw [e1] at hf
      · cases hf
      obtain ⟨rfl, rfl⟩ := hs b _ _ hb e1
      simp only at hf
      rw [qualSpecs_loop hc ss _ hcs] at hf
      simp only [Except.ok.injEq, Prod.mk.injEq] at hf
      exact ⟨hf.1.symm, hf.2.symm⟩
    · simp only [List.forIn_cons, bind, StateT.bind, Except.bind, hc q' c1 hq] at hf
      obtain ⟨e1, e2⟩ := enumSpecs_loop hc hs ss c' h' (qualStep q' b) r s'
        (by rw [qualStep_eq hq]; exact hb) hf
      exact ⟨by rw [e1, qualStep_eq hq]; simp [Bool.or_assoc], e2⟩

/-- Declaration specifiers that name an enumerated type by its tag give,
where the elaborator accepts them, `int`, the type the implementation
makes compatible with each enumerated type (§6.7.2.2p4, §6.7.2.3p3),
and nothing else (§6.7.3). -/
theorem elabSpecs_enumRef {n : Nat} {specs : List Ast.Spec} {s s' : Elab.St} {info : SpecInfo}
    {tag : String} {c : Qual} (hp : enumSpecs specs = some (tag, c))
    (h : elabSpecs n specs s = .ok (info, s')) :
    s' = s ∧ info = { ty := { ty := .int .int, const := c.const, volatile := c.volatile } } := by
  cases n with
  | zero => rw [elabSpecs] at h; exact absurd h err_ok
  | succ n =>
  rw [elabSpecs] at h
  simp only [bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  rename_i R rs hf
  obtain ⟨r, s1⟩ := rs
  refine (fun H => ?_) (enumSpecs_loop (q := { ty := tInt }) (.of (fun b => rfl) (fun b => rfl)) ?_ specs c hp _ r s1 rfl hf)
  · obtain ⟨rfl, rfl⟩ := H
    simp [pure, StateT.pure, Except.pure, PrimCount.total, tInt] at h
    exact ⟨h.2.symm, h.1.symm⟩
  · intro b r s' hb hs
    simp only [hb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, lookupTag, get, getThe,
      MonadStateOf.get, StateT.get, bind, StateT.bind, Except.bind, pure, StateT.pure,
      Except.pure] at hs
    rcases e : s.tags.findSome? (fun x => List.lookup tag x) with _ | ti <;> rw [e] at hs
    · exact absurd hs errBind_ok
    · by_cases hi : ti.isEnum
      · simp only [hi, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.pure, pure,
          Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
        exact ⟨hs.1.symm, hs.2.symm⟩
      · simp only [hi, Bool.not_false, ↓reduceIte] at hs
        exact absurd hs errBind_ok

theorem lbase_cases {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec}
    {t0 : CType} {c0 : Qual} (h : lbase st td specs = some (t0, c0)) :
    (∃ ks t, primSpecs specs = some (ks, c0) ∧ primTy ks = some t ∧ t0 = t) ∨
    (∃ u tag k core, suSpecs specs = some (u, tag, c0) ∧ st tag = some (k, core) ∧
      k = (if u then .union else .struct) ∧ t0 = .composite k core) ∨
    (∃ y c c', primSpecs specs = none ∧ suSpecs specs = none ∧ tdSpecs specs = some (y, c) ∧
      td y = some (t0, c') ∧ c0 = c'.or c) ∨
    (∃ tag, suSpecs specs = none ∧ enumSpecs specs = some (tag, c0) ∧ t0 = .int .int) := by
  unfold lbase at h
  rcases hp : primSpecs specs with _ | ⟨ks, c⟩ <;> simp only [hp] at h
  · rcases hs : suSpecs specs with _ | ⟨u, tag, c⟩ <;> simp only [hs] at h
    · rcases htd : tdSpecs specs with _ | ⟨y, c⟩ <;> simp only [htd] at h
      · rcases he : enumSpecs specs with _ | ⟨tag, c⟩ <;> simp only [he] at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .inr (.inr (.inr ⟨tag, rfl, rfl, rfl⟩))
      rcases ht : td y with _ | ⟨t', c'⟩ <;> simp only [ht] at h
      · cases h
      split at h
      · cases h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr (.inr (.inl ⟨y, c, c', rfl, rfl, rfl, ht, rfl⟩))
    rcases ht : st tag with _ | ⟨k, core⟩ <;> simp only [ht] at h
    · cases h
    cases u <;> cases k <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      exact .inr (.inl ⟨_, tag, _, core, rfl, ht, by simp, rfl⟩)
  · obtain ⟨k, hk, h⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨ks, k, rfl, hk, rfl⟩

theorem lbaseP_cases {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec}
    {ptrs : List (List String)} {t0 : CType} {c0 : Qual} (h : lbaseP st td specs ptrs = some (t0, c0)) :
    lbase st td specs = some (t0, c0) ∨
      (lbase st td specs = none ∧ primSpecs specs = some (["void"], c0) ∧ ptrs ≠ [] ∧ t0 = .void) := by
  unfold lbaseP at h
  rcases hb : lbase st td specs with _ | tc <;> simp only [hb] at h
  · right
    rcases hp : primSpecs specs with _ | ⟨ks, c⟩ <;> simp only [hp] at h
    · cases h
    split at h
    · rename_i hv
      obtain ⟨rfl, hne⟩ := hv
      cases h
      exact ⟨rfl, rfl, hne, rfl⟩
    · cases h
  · split at h
    · cases h
    · exact .inl h

/-- The type of `lbaseP` does not depend on the pointer declarators,
where it has one. -/
theorem lbaseP_unique {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec}
    {p1 p2 : List (List String)} {a b : CType × Qual} (h1 : lbaseP st td specs p1 = some a)
    (h2 : lbaseP st td specs p2 = some b) : a = b := by
  obtain ⟨t1, c1⟩ := a
  obtain ⟨t2, c2⟩ := b
  rcases lbaseP_cases h1 with h1 | ⟨hn1, hp1, -, rfl⟩ <;>
    rcases lbaseP_cases h2 with h2 | ⟨hn2, hp2, -, rfl⟩
  · rw [h1] at h2; exact Option.some.inj h2
  · rw [h1] at hn2; cases hn2
  · rw [h2] at hn1; cases hn1
  · rw [hp1] at hp2; cases hp2; rfl

/-- The declaration specifiers of `lbaseP` give its type, and nothing
else, where the tags in scope `st` name the same types in the elaborator
(§6.7.2p2, §6.7.2.3p7, §6.7.3). -/
theorem elabSpecs_lbaseP {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec}
    {ptrs : List (List String)} {t0 : CType} {c0 : Qual} {n : Nat} {s s' : Elab.St}
    {info : SpecInfo} (hb : lbaseP st td specs ptrs = some (t0, c0))
    (hst : ∀ tg k c, st tg = some (k, c) →
      s.tags.findSome? (·.lookup tg) = some { isEnum := false, kind := k, core := c })
    (htd : TdOk td s.ids)
    (h : elabSpecs n specs s = .ok (info, s')) :
    s' = s ∧ info = { ty := { ty := t0, const := c0.const, volatile := c0.volatile } } := by
  rcases lbaseP_cases hb with hb | ⟨-, hp, -, rfl⟩
  · rcases lbase_cases hb with ⟨ks, k, hp, hk, rfl⟩ | ⟨u, tag, k, core, hsu, htg, hk, rfl⟩ |
      ⟨y, c, c', -, -, hy, ht, rfl⟩ | ⟨tag, -, hen, rfl⟩
    · exact elabSpecs_primTy hp hk h
    · exact elabSpecs_su hsu (hst _ _ _ htg) rfl hk h
    · exact elabSpecs_td hy (htd y _ _ ht).1 h
    · exact elabSpecs_enumRef hen h
  · exact elabSpecs_voidC hp h

/-! ## Type names -/

/-- An abstract declarator of pointer declarators whose qualifiers are
`const` gives the type `ptrQ` gives, and nothing else (§6.7.6.1p1,
§6.7.7p2). -/
theorem elabDeclarator_none {n : Nat} {base : QType} {ptrs : List (List String)}
    {s s' : Elab.St} {di : DeclInfo} (hq : ptrs.all pquOk = true)
    (h : elabDeclarator n base (.mk ptrs .none) s = .ok (di, s')) :
    s' = s ∧ di = { name := none, ty := ptrs.foldl ptrQ base } := by
  cases n with
  | zero => rw [elabDeclarator] at h; exact absurd h err_ok
  | succ n =>
  rw [elabDeclarator] at h
  obtain ⟨-, h⟩ := ite_err_ok h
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
    have hc : pquOk q = true := List.all_eq_true.1 hq q hq'
    have ha : q.contains "_Atomic" = false := pquOk_contains hc (by decide) (by decide)
    simp only [ha, Bool.false_eq_true, ↓reduceIte, pquOk_countOf hc, Option.isSome_none]
    rfl

theorem ltyName_of {st : String → Option (CompositeKind × String)} {td : String → Option (CType × Qual)}
    {tn : Ast.TypeName} : ltyName st td tn = (ltyNameQ st td tn).map (·.1) := by
  obtain ⟨specs, ⟨ptrs, d⟩⟩ := tn
  cases d <;> simp only [ltyName, ltyNameQ, Option.map_none]
  split
  · split <;> rfl
  · rfl

/-- The elaborator on a type name of the fragment (`ltyNameQ`, §6.7.7p2): the type, with its
qualifiers, and the state as before. -/
theorem elabTypeName_ltyNameQ {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {tn : Ast.TypeName}
    {t : CType} {c : Qual} {n : Nat} {s s' : Elab.St} {qt : QType}
    (hst : ∀ tg k c, st tg = some (k, c) →
      s.tags.findSome? (·.lookup tg) = some { isEnum := false, kind := k, core := c })
    (htd : TdOk td s.ids)
    (ht : ltyNameQ st td tn = some (t, c)) (h : elabTypeName n tn s = .ok (qt, s')) :
    s' = s ∧ qt = { ty := t, const := c.const, volatile := c.volatile } := by
  obtain ⟨specs, ⟨ptrs, d⟩⟩ := tn
  cases d
  all_goals first | (simp [ltyNameQ] at ht; done) | skip
  simp only [ltyNameQ] at ht
  rcases hb : lbaseP st td specs ptrs with _ | ⟨t0, c0⟩ <;> simp only [hb] at ht
  · cases ht
  by_cases hq : ptrs.all pquOk = true
  · simp only [hq, ↓reduceIte, Option.some.injEq] at ht
    have hc : t = (ptrDecl (t0, c0) ptrs).1 ∧ c = (ptrDecl (t0, c0) ptrs).2 := by rw [ht]; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hc
    have hs : ∀ n info s1, elabSpecs n specs s = .ok (info, s1) →
        s1 = s ∧ info = { ty := { ty := t0, const := c0.const, volatile := c0.volatile } } :=
      fun _ _ _ h1 => elabSpecs_lbaseP hb hst htd h1
    cases n with
    | zero => rw [elabTypeName] at h; exact absurd h err_ok
    | succ n =>
    rw [elabTypeName] at h
    simp only [bind, StateT.bind, Except.bind] at h
    rcases h1 : elabSpecs n specs s with _ | ⟨info, s1⟩ <;> simp only [h1] at h
    · cases h
    obtain ⟨e1, rfl⟩ := hs n info s1 h1
    rw [e1] at h
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    simp only [StateT.bind] at h
    rcases h2 : elabDeclarator n { ty := t0, const := c0.const, volatile := c0.volatile } (.mk ptrs .none) s with _ | ⟨di, s2⟩ <;>
      simp only [h2] at h
    · cases h
    obtain ⟨rfl, rfl⟩ := elabDeclarator_none hq h2
    simp only [pure, StateT.pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, ptrQ_fold ptrs t0 c0 hq⟩
  · simp [hq] at ht

/-- A type name of the fragment (`ltyName`) names the type the semantics
gives it, and the elaborator's state is unchanged (§6.7.7p2), where the
structure and union tags in scope `st` name the same types in the
elaborator (§6.7.2.3p4). -/
theorem elabTypeName_ltyName {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {tn : Ast.TypeName}
    {t : CType} {n : Nat} {s s' : Elab.St} {qt : QType}
    (hst : ∀ tg k c, st tg = some (k, c) →
      s.tags.findSome? (·.lookup tg) = some { isEnum := false, kind := k, core := c })
    (htd : TdOk td s.ids)
    (ht : ltyName st td tn = some t) (h : elabTypeName n tn s = .ok (qt, s')) :
    s' = s ∧ qt.ty = t := by
  rw [ltyName_of] at ht
  obtain ⟨⟨t, c⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 ht
  obtain ⟨rfl, rfl⟩ := elabTypeName_ltyNameQ hst htd h1 h
  exact ⟨rfl, rfl⟩

end safecc.Front.Sem
