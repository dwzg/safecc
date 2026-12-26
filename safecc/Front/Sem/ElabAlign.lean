-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabTagBase

/-!
# The elaborator on alignment specifiers (§6.7.5)

Declaration specifiers with alignment specifiers give what they give
without them, and the strictest alignment they ask for
(`elabSpecs_lalign`); the check that they do not ask for less than the type
needs passes where the surface semantics has it (`checkAlignas_ok`).
-/

namespace safecc.Front.Sem

open safecc.C safecc.Front.Elab

/-- What the loop of `elabSpecs` has read (`SpecB`), with the alignment
`a`, and whether an alignment specifier was among it, `h`. -/
def putAl (a : Nat) (h : Bool) (b : SpecB) : SpecB :=
  (b.1, b.2.1, { b.2.2.1 with align := a, alignas := h }, b.2.2.2)

/-- `putAl` in the result of a step of the loop. -/
def putAlS (a : Nat) (h : Bool) : ForInStep SpecB → ForInStep SpecB
  | .yield b => .yield (putAl a h b)
  | .done b => .done (putAl a h b)

theorem putAl_putAl (a a' : Nat) (h h' : Bool) (b : SpecB) :
    putAl a h (putAl a' h' b) = putAl a h b := rfl

/-- The loop of `elabSpecs` on declaration specifiers with alignment
specifiers (`lalign`): it reads what it reads without them, and the
alignment they ask for, the strictest (§6.7.5p6). -/
theorem lalign_loop {F : Ast.Spec → SpecB → E (ForInStep SpecB)} {f : Ast.Spec → Option Nat}
    {s : Elab.St}
    (hal : ∀ x a b r s', isAl x = true → f x = some a → F x b s = .ok (r, s') →
      s' = s ∧ r = .yield (putAl (max b.2.2.1.align a) true b))
    (hcomm : ∀ x a h b r s1 s', isAl x = false → F x (putAl a h b) s1 = .ok (r, s') →
      ∃ b', F x b s1 = .ok (.yield b', s') ∧ r = .yield (putAl a h b'))
    (hkeep : ∀ x b r s', isAl x = false → isTagSpec x = false → F x b s = .ok (r, s') → s' = s) :
    ∀ (ss : List Ast.Spec) (o : Option Nat) (ss' : List Ast.Spec), lalign f ss = some (o, ss') →
      ∀ (a : Nat) (h : Bool) (b r : SpecB) (s' : Elab.St),
        forIn ss (putAl a h b) F s = .ok (r, s') →
        ∃ r', forIn ss' b F s = .ok (r', s') ∧ r = putAl (max a (o.getD 0)) (h || o.isSome) r' := by
  have hno : ∀ (ss : List Ast.Spec), ss.any isAl = false →
      ∀ (a : Nat) (h : Bool) (b r : SpecB) (s1 s' : Elab.St),
        forIn ss (putAl a h b) F s1 = .ok (r, s') →
        ∃ r', forIn ss b F s1 = .ok (r', s') ∧ r = putAl a h r' := by
    clear hal hkeep
    intro ss
    induction ss with
    | nil =>
      intro _ a h b r s1 s' he
      simp only [List.forIn_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨b, rfl, rfl⟩
    | cons x ss ih =>
      intro hss a h b r s1 s' he
      simp only [List.any_cons, Bool.or_eq_false_iff] at hss
      rw [List.forIn_cons] at he ⊢
      obtain ⟨r1, s2, h1, he'⟩ := stbind_ok he
      obtain ⟨b', h2, rfl⟩ := hcomm x a h b r1 s1 s2 hss.1 h1
      obtain ⟨r', h3, h4⟩ := ih hss.2 a h b' r s2 s' he'
      refine ⟨r', ?_, h4⟩
      simp only [bind, StateT.bind, h2, Except.bind]
      exact h3
  intro ss
  induction ss with
  | nil =>
    intro o ss' hl a h b r s' he
    simp only [lalign, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    obtain ⟨r', h1, h2⟩ := hno [] rfl a h b r s s' he
    exact ⟨r', h1, by simpa using h2⟩
  | cons x ss ih =>
    intro o ss' hl a h b r s' he
    unfold lalign at hl
    split at hl
    · rename_i hx
      split at hl
      · rename_i a1 o1 ss1 hf hl1
        simp only [Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        rw [List.forIn_cons] at he
        obtain ⟨r1, s2, h1, he'⟩ := stbind_ok he
        obtain ⟨rfl, rfl⟩ := hal x a1 _ r1 s2 hx hf h1
        clear he
        replace he : forIn ss (putAl (max a a1) true b) F s2 = .ok (r, s') := he'
        obtain ⟨r', h2, h3⟩ := ih o1 ss1 hl1 _ _ b r s' he
        refine ⟨r', h2, ?_⟩
        rw [h3]
        show putAl (max (max a a1) (o1.getD 0)) (true || o1.isSome) r' =
          putAl (max a (max a1 (o1.getD 0))) (h || true) r'
        rw [Nat.max_assoc, Bool.true_or, Bool.or_true]
      · cases hl
    · rename_i hx
      have hx' : isAl x = false := by simpa using hx
      split at hl
      · split at hl
        · cases hl
        · rename_i hss
          simp only [Option.some.injEq, Prod.mk.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          obtain ⟨r', h1, h2⟩ := hno (x :: ss) (by simp only [List.any_cons, hx', Bool.false_or]; simpa using hss) a h b r s s' he
          exact ⟨r', h1, by simpa using h2⟩
      · rename_i htg
        obtain ⟨⟨o1, ss1⟩, hl1, h2⟩ := Option.map_eq_some_iff.1 hl
        simp only [Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        rw [List.forIn_cons] at he
        obtain ⟨r1, s2, h1, he'⟩ := stbind_ok he
        obtain ⟨b', h2, rfl⟩ := hcomm x a h b r1 s s2 hx' h1
        have := hkeep x b _ s2 hx' (by simpa using htg) h2
        subst this
        obtain ⟨r', h3, h4⟩ := ih o1 ss1 hl1 _ _ b' r s' he'
        refine ⟨r', ?_, h4⟩
        rw [List.forIn_cons]
        simp only [bind, StateT.bind, h2, Except.bind]
        exact h3

theorem stbind_of {α β : Type} {x : E α} {f : α → E β} {s s1 : Elab.St} {a : α}
    {r : Except String (β × Elab.St)} (h1 : x s = .ok (a, s1)) (h2 : f a s1 = r) : (x >>= f) s = r := by
  simp only [bind, StateT.bind, h1, Except.bind]
  exact h2

/-- The check of `restrict` leaves the state as it is. -/
theorem checkRestrict_st : ∀ {ss : List Ast.Spec} {s : Elab.St} {r : Unit × Elab.St},
    checkRestrict ss s = .ok r → r = ((), s)
  | [], _, _, h => by cases h; rfl
  | x :: ss, s, r, h => by
    cases x
    case typedefName y =>
      simp only [checkRestrict] at h
      obtain ⟨b, s1, h1, h⟩ := stbind_ok h
      have e : s1 = s := by cases h1; rfl
      subst e
      clear h1
      rcases b with _ | b
      · exact checkRestrict_st (ss := ss) h
      cases b
      case typedef =>
        obtain ⟨-, h⟩ := ite_err_ok h
        exact checkRestrict_st (ss := ss) h
      all_goals exact checkRestrict_st (ss := ss) h
    all_goals exact checkRestrict_st (ss := ss) h

/-- It does not depend on the alignment specifiers. -/
theorem checkRestrict_lalign {f : Ast.Spec → Option Nat} : ∀ {ss : List Ast.Spec} {o : Option Nat}
    {ss' : List Ast.Spec}, lalign f ss = some (o, ss') → checkRestrict ss = checkRestrict ss'
  | [], o, ss', h => by
    simp only [lalign, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
  | s :: ss, o, ss', h => by
    unfold lalign at h
    split at h
    · rename_i hs
      split at h
      · rename_i h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        rw [← checkRestrict_lalign h1]
        cases s <;> first | rfl | cases hs
      · cases h
    · split at h
      · split at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]
      · obtain ⟨⟨o1, ss1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at h2
        rw [← h2.2]
        cases s <;> simp only [checkRestrict, checkRestrict_lalign h1]

/-- **Declaration specifiers with alignment specifiers** (§6.7.5): the
elaborator gives what it gives without them (`lalign`), and the strictest
alignment they ask for (§6.7.5p6), or none, where in its state the tags,
the typedef names and the types are those in scope and the values of
constant expressions are those of `sz`. -/
theorem elabSpecs_lalign {dm : DataModel} {sz : Ast.Expr → Option Int}
    {st : String → Option (CompositeKind × String)} {td : String → Option (CType × Qual)}
    {E : TypeEnv} {s s' : Elab.St} (hsz : SizeOk sz s) (hst : TagsOk st s) (htd : TdOk td s.ids)
    (hdm : s.dm = dm) (hE : s.tenv = E) {n : Nat} {specs ss : List Ast.Spec} {o : Option Nat}
    {info : SpecInfo} (hl : lalign (lalignOf dm sz st td E) specs = some (o, ss))
    (h : elabSpecs n specs s = .ok (info, s')) :
    ∃ info', elabSpecs n ss s = .ok (info', s') ∧
      info = { info' with align := o.getD 0, alignas := o.isSome } := by
  cases n with
  | zero => rw [elabSpecs] at h; exact absurd h err_ok
  | succ n =>
  rw [elabSpecs] at h ⊢
  rw [checkRestrict_lalign hl] at h
  obtain ⟨r, s1, h1, h⟩ := stbind_ok h
  rw [show (({}, none, { ty := default }, false, false) : SpecB) =
    putAl 0 false ({}, none, { ty := default }, false, false) from rfl] at h1
  have key := lalign_loop ?hal ?hcomm ?hkeep specs o ss hl 0 false _ r s1 h1
  case hal =>
    intro x a b r s' hx hf hs
    cases x <;> simp only [isAl, Bool.false_eq_true] at hx
    · rename_i tn
      simp only [lalignOf] at hf
      split at hf
      · rename_i t ht
        obtain ⟨⟨sz1, a1⟩, hsa, rfl⟩ := Option.map_eq_some_iff.1 hf
        simp only at hs
        obtain ⟨qt, s2, h3, hs1⟩ := stbind_ok hs
        clear hs
        obtain ⟨rfl, rfl⟩ := elabTypeName_ltyName hst htd ht h3
        obtain ⟨a2, s3, h4, hs⟩ := stbind_ok hs1
        rw [alignOf_eq (by rw [hdm, hE]; exact hsa)] at h4
        cases h4
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact ⟨rfl, rfl⟩
      · cases hf
    · rename_i e
      simp only [lalignOf] at hf
      split at hf
      · rename_i v hv
        split at hf
        · rename_i hmem
          cases hf
          simp only at hs
          obtain ⟨⟨k, w⟩, s2, h3, hs1⟩ := stbind_ok hs
          clear hs
          have hs := hs1
          obtain ⟨rfl, hw⟩ := hsz _ _ _ _ _ _ hv h3
          simp only at hw
          subst hw
          simp only [hmem, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          exact ⟨rfl, rfl⟩
        · cases hf
      · cases hf
  case hcomm =>
    intro x a h b r s1 s' hx hs
    obtain ⟨prim, ty, info0, c0, v0⟩ := b
    cases x with
    | alignasT tn => cases hx
    | alignasE e => cases hx
    | prim k =>
      cases hs
      exact ⟨_, rfl, rfl⟩
    | storage k =>
      simp only [putAl] at hs ⊢
      by_cases h1 : (k == "_Thread_local") = true
      · simp only [h1, ↓reduceIte] at hs ⊢
        obtain ⟨h2, hs⟩ := ite_err_ok hs
        cases hs
        refine ⟨(prim, ty, { info0 with threadLocal := true }, c0, v0), ?_, rfl⟩
        rw [if_neg h2]
        rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hs ⊢
        obtain ⟨h2, hs⟩ := ite_err_ok hs
        cases hs
        refine ⟨(prim, ty, { info0 with storage := some k }, c0, v0), ?_, rfl⟩
        rw [if_neg h2]
        rfl
    | qual k =>
      simp only [putAl] at hs ⊢
      by_cases h1 : (k == "const") = true
      · simp only [h1, ↓reduceIte] at hs ⊢
        cases hs; exact ⟨(_, _, _, _, _), rfl, rfl⟩
      by_cases h2 : (k == "volatile") = true
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hs ⊢
        cases hs; exact ⟨(_, _, _, _, _), rfl, rfl⟩
      by_cases h3 : (k == "restrict") = true
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hs ⊢
        obtain ⟨u, s2, h4, hs'⟩ := stbind_ok hs
        clear hs
        cases hs'
        exact ⟨(_, _, _, _, _), stbind_of h4 rfl, rfl⟩
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hs
        exact absurd hs err_bind_ok
    | func k =>
      simp only [putAl] at hs ⊢
      by_cases h1 : (k == "inline") = true <;>
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hs ⊢
        cases hs
        first
        | exact ⟨(prim, ty, { info0 with isInline := true }, c0, v0), rfl, rfl⟩
        | exact ⟨(prim, ty, { info0 with noreturn := true }, c0, v0), rfl, rfl⟩
    | typedefName y =>
      simp only [putAl] at hs ⊢
      obtain ⟨h1, hs⟩ := ite_err_ok hs
      · obtain ⟨t, s2, h2, hs'⟩ := stbind_ok hs
        clear hs
        replace hs := hs'
        simp only [h1, Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, h2, Except.bind]
        split at hs
        · cases hs; exact ⟨(_, _, _, _, _), rfl, rfl⟩
        · exact absurd hs err_bind_ok
    | su u tag ms =>
      simp only [putAl] at hs ⊢
      obtain ⟨h1, hs⟩ := ite_err_ok hs
      · obtain ⟨t, s2, h2, hs'⟩ := stbind_ok hs
        clear hs
        replace hs := hs'
        cases hs
        refine ⟨(_, _, _, _, _), ?_, rfl⟩
        simp only [h1, Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, h2, Except.bind]
        rfl
    | suRef u tag =>
      simp only [putAl] at hs ⊢
      obtain ⟨h1, hs⟩ := ite_err_ok hs
      · obtain ⟨t, s2, h2, hs'⟩ := stbind_ok hs
        clear hs
        replace hs := hs'
        simp only [h1, Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, h2, Except.bind]
        rcases t with _ | ti
        · obtain ⟨c, s3, h3, hs'⟩ := stbind_ok hs
          clear hs
          replace hs := hs'
          obtain ⟨c', s4, h4, hs⟩ := stbind_ok hs
          cases hs
          refine ⟨(_, _, _, _, _), ?_, rfl⟩
          simp only [StateT.bind, bind, h3, h4, Except.bind]
          rfl
        · simp only at hs ⊢
          obtain ⟨h3, hs⟩ := ite_err_ok hs
          · cases hs
            refine ⟨(_, _, _, _, _), ?_, rfl⟩
            simp only [h3, Bool.false_eq_true, ↓reduceIte]
            rfl
    | enumRef tag =>
      simp only [putAl] at hs ⊢
      obtain ⟨h1, hs⟩ := ite_err_ok hs
      · obtain ⟨t, s2, h2, hs'⟩ := stbind_ok hs
        clear hs
        replace hs := hs'
        simp only [h1, Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, h2, Except.bind]
        rcases t with _ | ti
        · exact absurd hs err_bind_ok
        · simp only at hs ⊢
          obtain ⟨h3, hs⟩ := ite_err_ok hs
          · cases hs
            refine ⟨(_, _, _, _, _), ?_, rfl⟩
            simp only [h3, Bool.false_eq_true, ↓reduceIte]
            rfl
    | enum tag items c =>
      simp only [putAl] at hs ⊢
      obtain ⟨h1, hs⟩ := ite_err_ok hs
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        rcases tag with _ | y
        · obtain ⟨_, s3, h3, hs'⟩ := stbind_ok hs
          clear hs
          replace hs := hs'
          cases hs
          refine ⟨(_, _, _, _, _), ?_, rfl⟩
          simp only [bind, StateT.bind, h3, Except.bind]
          rfl
        · obtain ⟨t, s2, h2, hs'⟩ := stbind_ok hs
          clear hs
          replace hs := hs'
          obtain ⟨h4, hs⟩ := ite_err_ok hs
          · obtain ⟨_, s3, h3, hs'⟩ := stbind_ok hs
            clear hs
            replace hs := hs'
            obtain ⟨_, s4, h5, hs'⟩ := stbind_ok hs
            clear hs
            replace hs := hs'
            cases hs
            refine ⟨(_, _, _, _, _), ?_, rfl⟩
            simp only [bind, StateT.bind, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte, Except.bind]
            rfl
  case hkeep =>
    intro x b r s' hx htg hs
    cases x with
    | alignasT tn => cases hx
    | alignasE e => cases hx
    | su | suRef | enum => cases htg
    | prim k => cases hs; rfl
    | storage k =>
      simp only at hs
      by_cases h1 : (k == "_Thread_local") = true <;>
        simp only [h1, Bool.false_eq_true, ↓reduceIte] at hs <;>
      · obtain ⟨-, hs⟩ := ite_err_ok hs
        cases hs; rfl
    | qual k =>
      simp only at hs
      by_cases h1 : (k == "const") = true
      · simp only [h1, ↓reduceIte] at hs
        cases hs; rfl
      by_cases h2 : (k == "volatile") = true
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hs
        cases hs; rfl
      by_cases h3 : (k == "restrict") = true
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hs
        obtain ⟨u, s2, h4, hs'⟩ := stbind_ok hs
        clear hs
        cases hs'
        cases checkRestrict_st h4; rfl
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hs
        exact absurd hs err_bind_ok
    | func k =>
      simp only at hs
      by_cases h1 : (k == "inline") = true <;>
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hs
        cases hs; rfl
    | typedefName y =>
      simp only at hs
      obtain ⟨-, hs⟩ := ite_err_ok hs
      obtain ⟨t, s2, h2, hs'⟩ := stbind_ok hs
      clear hs
      have e : s2 = s := by cases h2; rfl
      subst e
      clear h2
      split at hs'
      · cases hs'; rfl
      · exact absurd hs' err_bind_ok
    | enumRef tag =>
      simp only at hs
      obtain ⟨-, hs⟩ := ite_err_ok hs
      obtain ⟨t, s2, h2, hs'⟩ := stbind_ok hs
      clear hs
      have e : s2 = s := by cases h2; rfl
      subst e
      clear h2
      split at hs'
      · obtain ⟨-, hs⟩ := ite_err_ok hs'
        cases hs; rfl
      · exact absurd hs' err_bind_ok
  obtain ⟨r', h2, rfl⟩ := key
  obtain ⟨prim, ty, info0, c0, v0⟩ := r'
  simp only [putAl] at h
  obtain ⟨base, s2, hb, h⟩ := stbind_ok h
  cases h
  exact ⟨{ info0 with ty := { ty := base.ty, const := base.const || c0, volatile := base.volatile || v0 } },
    stbind_of h2 (stbind_of hb rfl), rfl⟩

/-- What holds of some specifier other than an alignment specifier holds
without the alignment specifiers. -/
theorem lalign_any {f : Ast.Spec → Option Nat} {g : Ast.Spec → Bool}
    (hg : ∀ x, isAl x = true → g x = false) : ∀ {ss : List Ast.Spec} {o : Option Nat}
    {ss' : List Ast.Spec}, lalign f ss = some (o, ss') → ss.any g = ss'.any g
  | [], o, ss', h => by
    simp only [lalign, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
  | s :: ss, o, ss', h => by
    unfold lalign at h
    split at h
    · rename_i hs
      split at h
      · rename_i h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        rw [List.any_cons, hg s hs, Bool.false_or, lalign_any hg h1]
      · cases h
    · split at h
      · split at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]
      · obtain ⟨⟨o1, ss1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at h2
        rw [← h2.2, List.any_cons, List.any_cons, lalign_any hg h1]

theorem sizeAlign_elem {dm : DataModel} {E : TypeEnv} : ∀ {t : CType} {sz al : Nat},
    sizeAlign dm E t = some (sz, al) → ∃ sz', sizeAlign dm E (checkAlignas.elem t) = some (sz', al)
  | .array t n, sz, al, h => by
    rw [sizeAlign] at h
    split at h
    · cases h
    · split at h
      · rename_i s a h1
        cases h
        exact sizeAlign_elem (t := t) h1
      · cases h
  | .void, _, _, h | .int _, _, _, h | .float _, _, _, h | .pointer .., _, _, h
  | .function .., _, _, h | .composite .., _, _, h => ⟨_, h⟩

/-- Alignment specifiers that may stand in a declaration (`alOk`, §6.7.5p4)
pass the elaborator's check. -/
theorem checkAlignas_ok {dm : DataModel} {E : TypeEnv} {t : CType} {a sz al : Nat} {what : String}
    {s : Elab.St} (h : alOk dm E t a = true) (hsa : sizeAlign dm E t = some (sz, al))
    (hdm : s.dm = dm) (hE : s.tenv = E) : checkAlignas a t what s = .ok ((), s) := by
  unfold checkAlignas
  by_cases h0 : a = 0
  · subst h0; rfl
  have h1 : al ≤ a := by simpa [alOk, h0, hsa] using h
  obtain ⟨sz', he⟩ := sizeAlign_elem hsa
  have hb : (a == 0) = false := by simpa using h0
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  refine stbind_of (a := true) (s1 := s) ?_ ?_
  · rw [isComplete_eq, hdm, hE, he]; rfl
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine stbind_of (alignOf_eq (by rw [hdm, hE]; exact he)) ?_
  rw [if_neg (by omega)]
  rfl

/-! ## The layout of a member, as the elaborator computes it -/

/-- What the elaborator has after the bit-fields before a member: the
members of the core type, the offset after them, and the number of members
of the implementation (`LPack.close`). -/
theorem LPack.close_tuple (q : LPack) (lim : Option Nat) : (match q.start with
    | some st =>
      if runLen q.bfs s!".bf{q.runs}" st q.bitpos lim == 0 then (q.ms, q.cur, q.runs)
      else (q.ms ++ [({ name := s!".bf{q.runs}", ty := .array (.int .uchar) (runLen q.bfs s!".bf{q.runs}" st q.bitpos lim) } : Member)],
        st + runLen q.bfs s!".bf{q.runs}" st q.bitpos lim, q.runs + 1)
    | none => (q.ms, q.cur, q.runs)) = ((q.close lim).ms, (q.close lim).cur, (q.close lim).runs) := by
  unfold LPack.close
  dsimp only
  rcases hst : q.start with _ | st
  · rfl
  · dsimp only
    generalize runLen q.bfs s!".bf{q.runs}" st q.bitpos lim = len
    by_cases hl : len = 0 <;> simp [hl]

/-- The members of the core type after a member of a structure (`LPack.add`). -/
theorem LPack.add_ms {q : LPack} {M : List Member × Nat × Nat} {sz al a : Nat}
    (hM : M = ((q.close (some (alignUp ((q.bitpos + 7) / 8) (max al a)))).ms, (q.close (some (alignUp ((q.bitpos + 7) / 8) (max al a)))).cur, (q.close (some (alignUp ((q.bitpos + 7) / 8) (max al a)))).runs)) (m : Member) (cqs : List String) :
    (if alignUp M.2.1 al < alignUp M.2.1 (max al a) then
      (M.1 ++ [({ name := s!".bf{M.2.2}", ty := .array (.int .uchar) (alignUp M.2.1 (max al a) - M.2.1) } : Member)],
        M.2.2 + 1) else (M.1, M.2.2)).1 ++ [m] = (q.add false sz al a m cqs).ms := by
  subst hM
  simp only [LPack.add, LPack.pad, Bool.false_eq_true, ↓reduceIte, gt_iff_lt]
  split <;> rfl

/-- The rest of the layout after a member of a structure (`LPack.add`). -/
theorem LPack.add_rest {q : LPack} {M : List Member × Nat × Nat} {sz al a : Nat}
    (hM : M = ((q.close (some (alignUp ((q.bitpos + 7) / 8) (max al a)))).ms, (q.close (some (alignUp ((q.bitpos + 7) / 8) (max al a)))).cur, (q.close (some (alignUp ((q.bitpos + 7) / 8) (max al a)))).runs)) (m : Member) (cqs : List String)
    {F F' : Option (String × CType × Bool × Bool)} {G G' : Nat} (hF : F = F') (hG : G = G') :
    (alignUp M.2.1 (max al a) + sz, q.bitpos, (none : Option Nat),
      (if alignUp M.2.1 al < alignUp M.2.1 (max al a) then
        (M.1 ++ [({ name := s!".bf{M.2.2}", ty := .array (.int .uchar) (alignUp M.2.1 (max al a) - M.2.1) } : Member)],
          M.2.2 + 1) else (M.1, M.2.2)).2, q.bfs, ([] : List Member), max q.align a, F, G) =
    ((q.add false sz al a m cqs).cur, (q.add false sz al a m cqs).bitpos,
      (q.add false sz al a m cqs).start, (q.add false sz al a m cqs).runs,
      (q.add false sz al a m cqs).bfs, [], (q.add false sz al a m cqs).align, F', G') := by
  subst hM hF hG
  simp only [LPack.add, LPack.pad, Bool.false_eq_true, ↓reduceIte, gt_iff_lt]
  have hb : ∀ lim, (q.close lim).bitpos = q.bitpos ∧ (q.close lim).bfs = q.bfs := by
    intro lim
    unfold LPack.close; dsimp only; split <;> (try split) <;> exact ⟨rfl, rfl⟩
  split <;> simp [(hb _).1, (hb _).2]

/-- `LPack.add_ms` for a union: each member is at offset 0. -/
theorem LPack.addU_ms {q : LPack} {M : List Member × Nat × Nat} {sz al a : Nat}
    (hM : M = ((q.close (some 0)).ms, (q.close (some 0)).cur, (q.close (some 0)).runs)) (m : Member) (cqs : List String) :
    M.1 ++ [m] = (q.add true sz al a m cqs).ms := by
  subst hM; rfl

/-- `LPack.add_rest` for a union. -/
theorem LPack.addU_rest {q : LPack} {M : List Member × Nat × Nat} {sz al a : Nat}
    (hM : M = ((q.close (some 0)).ms, (q.close (some 0)).cur, (q.close (some 0)).runs)) (m : Member) (cqs : List String)
    {F F' : Option (String × CType × Bool × Bool)} {G G' : Nat} (hF : F = F') (hG : G = G') :
    (0 + sz, q.bitpos, (none : Option Nat), M.2.2, q.bfs, ([] : List Member), max q.align a, F, G) =
    ((q.add true sz al a m cqs).cur, (q.add true sz al a m cqs).bitpos,
      (q.add true sz al a m cqs).start, (q.add true sz al a m cqs).runs,
      (q.add true sz al a m cqs).bfs, [], (q.add true sz al a m cqs).align, F', G') := by
  subst hM hF hG
  have hb : ∀ lim, (q.close lim).bitpos = q.bitpos ∧ (q.close lim).bfs = q.bfs := by
    intro lim
    unfold LPack.close; dsimp only; split <;> (try split) <;> exact ⟨rfl, rfl⟩
  simp [LPack.add, (hb _).1, (hb _).2]

/-! ## Alignment specifiers of objects -/

/-- What the alignment `a` that the specifiers of a declaration ask for does
to the object of the name `x` of the unit (§6.7.5p6): it is aligned as the
strictest of its declarations asks. -/
def setAl (x : Ident) (a : Nat) (s : Elab.St) : Elab.St :=
  { s with objs := s.objs.map fun o =>
      if (o.name == x && o.unit == s.unit) = true then { o with align := max o.align a } else o }

/-- A declaration without an alignment specifier does nothing to it. -/
theorem setAl_zero (x : Ident) (s : Elab.St) : setAl x 0 s = s := by
  have : s.objs.map (fun o => if (o.name == x && o.unit == s.unit) = true then
      { o with align := max o.align 0 } else o) = s.objs := by
    conv => rhs; rw [← Array.map_id s.objs]
    congr 1
    funext o
    split <;> simp
  rw [setAl, this]

/-- The check that alignment specifiers do not ask for less than the type
needs (§6.7.5p4) leaves the state as it is. -/
theorem checkAlignas_st {a : Nat} {t : CType} {w : String} {s s' : Elab.St} {u : Unit}
    (h : checkAlignas a t w s = .ok (u, s')) : s' = s := by
  unfold checkAlignas at h
  simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
  split at h
  · cases h; rfl
  obtain ⟨b, s1, h1, h'⟩ := stbind_ok h
  clear h
  rw [isComplete_eq] at h1
  cases h1
  split at h'
  · cases h'; rfl
  obtain ⟨n, s2, h2, h3⟩ := stbind_ok h'
  clear h'
  have e : s2 = s := by
    unfold Elab.alignOf at h2
    simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.pure] at h2
    rcases hs : sizeAlign s.dm s.tenv (checkAlignas.elem t) with _ | p <;> rw [hs] at h2
    · exact absurd h2 err_ok
    · cases h2; rfl
  subst e
  split at h3
  · exact absurd h3 err_ok
  · cases h3; rfl

/-- `static` does not matter to the alignment specifiers after it. -/
theorem lalign_static {f : Ast.Spec → Option Nat} {ss ss' : List Ast.Spec} {o : Option Nat} {k : String}
    (h : lalign f ss = some (o, ss')) :
    lalign f (.storage k :: ss) = some (o, .storage k :: ss') := by
  rw [lalign]
  simp [isAl, isTagSpec, h]

/-- What an object's alignment does not change: which names are those of
objects and functions of the program. -/
theorem setAl_isGlobalName (x : Ident) (a : Nat) (s : Elab.St) (c : Ident) :
    (setAl x a s).isGlobalName c = s.isGlobalName c := by
  simp only [Elab.St.isGlobalName, setAl]
  congr 2
  rw [Bool.eq_iff_iff, Array.any_eq_true, Array.any_eq_true]
  simp only [Array.size_map, Array.getElem_map]
  constructor <;> rintro ⟨i, hi, h⟩ <;> refine ⟨i, hi, ?_⟩
  · revert h; split <;> exact id
  · split <;> exact h

end safecc.Front.Sem
