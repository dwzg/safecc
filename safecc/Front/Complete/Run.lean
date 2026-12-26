-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Parse
import safecc.Front.Complete.Checks

/-!
# Runs of the parser

For the proof that the parser accepts what has a derivation (`safecc.Front.Complete`): `Runs p s Q` says that
the function `p` of the parser succeeds from the state `s`, with a result and a state of which `Q` holds. `At s Γ r`
says that in the state `s` the tokens `r` remain and the names `Γ` are visible. There is a lemma for each
function that reads one token or looks at one.
-/

namespace safecc.Front.Parse

open safecc.Front safecc.Front.Scoping

/-- `p` succeeds from `s`, and `Q` holds of its result and the state behind it. -/
def Runs {α : Type} (p : P α) (s : PState) (Q : α → PState → Prop) : Prop :=
  ∃ a s', p s = .ok (a, s') ∧ Q a s'

theorem noAtomic_tail {t : Token} {r : List Token} (h : noAtomic (t :: r) = true) : noAtomic r = true := by
  unfold noAtomic at h
  split at h
  · cases h
  · rename_i e; cases e; exact h
  · rename_i e; cases e

/-- The tokens `r` remain and the names `Γ` are visible. -/
structure At (s : PState) (Γ : Names) (r : List Token) : Prop where
  names : s.names.For Γ
  toks : s.toks.map (·.tok) = r
  atomic : noAtomic r = true

section
variable {α β : Type} {s : PState} {Γ : Names} {r : List Token} {t : Token}

theorem Runs.pure {a : α} {Q : α → PState → Prop} (h : Q a s) : Runs (pure a) s Q := ⟨a, s, rfl, h⟩

theorem Runs.bind {p : P α} {f : α → P β} {Q : α → PState → Prop} {R : β → PState → Prop}
    (h : Runs p s Q) (k : ∀ a s', Q a s' → Runs (f a) s' R) : Runs (p >>= f) s R := by
  obtain ⟨a, s1, h1, h2⟩ := h
  obtain ⟨b, s2, h3, h4⟩ := k a s1 h2
  refine ⟨b, s2, ?_, h4⟩
  show Except.bind (p s) _ = _
  rw [h1]; exact h3

theorem Runs.bind_inv {p : P α} {f : α → P β} {R : β → PState → Prop} (h : Runs (p >>= f) s R) :
    Runs p s fun a s' => Runs (f a) s' R := by
  obtain ⟨b, s2, h1, h2⟩ := h
  cases h3 : p s with
  | error e =>
    have : (p >>= f) s = .error e := by show Except.bind (p s) _ = _; rw [h3]; rfl
    rw [this] at h1; cases h1
  | ok q =>
    obtain ⟨a, s1⟩ := q
    refine ⟨a, s1, h3, b, s2, ?_, h2⟩
    rw [← h1]
    show _ = Except.bind (p s) _
    rw [h3]; rfl

theorem Runs.map {p : P α} {f : α → β} {Q : β → PState → Prop} (h : Runs p s fun a s' => Q (f a) s') :
    Runs (f <$> p) s Q := by
  obtain ⟨a, s1, h1, h2⟩ := h
  refine ⟨f a, s1, ?_, h2⟩
  show Except.map _ (p s) = _
  rw [h1]; rfl

theorem Runs.mono {p : P α} {Q R : α → PState → Prop} (h : Runs p s Q) (hq : ∀ a s', Q a s' → R a s') :
    Runs p s R := by
  obtain ⟨a, s1, h1, h2⟩ := h
  exact ⟨a, s1, h1, hq _ _ h2⟩

theorem bind_eq {p : P α} {f : α → P β} {a : α} {s' : PState} (h : p s = .ok (a, s')) : (p >>= f) s = f a s' := by
  show Except.bind (p s) _ = _
  rw [h]; rfl

theorem Runs.no {b : Bool} {p q : P α} {Q : α → PState → Prop} (hb : b = false) (h : Runs q s Q) :
    Runs (if b = true then p else q) s Q := by rw [hb]; exact h

/-- A check that does not fail. -/
theorem Runs.guard {b : Bool} {p : P Unit} {f : Unit → P β} {R : β → PState → Prop} (hb : b = false)
    (h : Runs (f ()) s R) : Runs ((if b = true then p else Pure.pure ()) >>= f) s R := by rw [hb]; exact h

/-- Reading the state. -/
theorem get_bind {f : PState → P β} {R : β → PState → Prop} (h : Runs (f s) s R) : Runs (get >>= f) s R := h

theorem modify_bind {g : PState → PState} {f : Unit → P β} {R : β → PState → Prop} (h : Runs (f ()) (g s) R) :
    Runs ((modify g : P Unit) >>= f) s R := h

/-- The next step reads nothing: it gives `a`. -/
theorem Runs.step {p : P α} {a : α} {f : α → P β} {R : β → PState → Prop} (h : p s = .ok (a, s))
    (k : Runs (f a) s R) : Runs (p >>= f) s R := by
  obtain ⟨b, s2, h3, h4⟩ := k
  refine ⟨b, s2, ?_, h4⟩
  show Except.bind (p s) _ = _
  rw [h]; exact h3

theorem At.params (h : At s Γ r) (q : Scope) : At { s with params := q } Γ r := ⟨h.names, h.toks, h.atomic⟩

theorem peek_eq (h : At s Γ r) : peek s = .ok (r.head?, s) := by
  show Except.ok (s.toks.head?.map (·.tok), s) = _
  rw [← h.toks]; cases s.toks <;> rfl

theorem peekAt_eq (h : At s Γ r) (i : Nat) : peekAt i s = .ok (r[i]?, s) := by
  show Except.ok (s.toks[i]?.map (·.tok), s) = _
  rw [← h.toks, List.getElem?_map]

theorem runs_advance (h : At s Γ (t :: r)) :
    Runs advance s fun _ s' => At s' Γ r ∧ s'.params = s.params := by
  obtain ⟨h1, h2, h3⟩ := h
  cases hs : s.toks with
  | nil => rw [hs] at h2; cases h2
  | cons l ls =>
    rw [hs] at h2
    refine ⟨(), { s with toks := ls, last := l.line }, ?_, ⟨h1, (List.cons.inj h2).2, noAtomic_tail h3⟩, rfl⟩
    show Except.ok ((), _) = _
    simp only [hs]

theorem line_eq (s : PState) : ∃ l, line s = .ok (l, s) := ⟨_, rfl⟩

theorem isP_eq (h : At s Γ r) (p : String) : isP p s = .ok (r.head? == some (.punct p), s) := by
  show (peek >>= fun a => pure (a == some (.punct p))) s = _
  rw [bind_eq (peek_eq h)]; rfl

theorem isK_eq (h : At s Γ r) (p : String) : isK p s = .ok (r.head? == some (.kw p), s) := by
  show (peek >>= fun a => pure (a == some (.kw p))) s = _
  rw [bind_eq (peek_eq h)]; rfl

/-- The punctuator is next, and is read. -/
theorem runs_eatP {p : String} (h : At s Γ (.punct p :: r)) :
    Runs (eatP p) s fun b s' => b = true ∧ At s' Γ r ∧ s'.params = s.params := by
  refine .step (isP_eq h p) ?_
  rw [show ((Token.punct p :: r).head? == some (.punct p)) = true by simp]
  exact (runs_advance h).bind fun _ _ h1 => .pure ⟨rfl, h1⟩

/-- Another token is next, and stays. -/
theorem runs_eatP_no {p : String} (h : At s Γ r) (hp : r.head? ≠ some (.punct p)) :
    Runs (eatP p) s fun b s' => b = false ∧ s' = s := by
  refine .step (isP_eq h p) ?_
  rw [show (r.head? == some (.punct p)) = false by simpa using hp]
  exact .pure ⟨rfl, rfl⟩

theorem runs_eatK {p : String} (h : At s Γ (.kw p :: r)) :
    Runs (eatK p) s fun b s' => b = true ∧ At s' Γ r ∧ s'.params = s.params := by
  refine .step (isK_eq h p) ?_
  rw [show ((Token.kw p :: r).head? == some (.kw p)) = true by simp]
  exact (runs_advance h).bind fun _ _ h1 => .pure ⟨rfl, h1⟩

theorem runs_eatK_no {p : String} (h : At s Γ r) (hp : r.head? ≠ some (.kw p)) :
    Runs (eatK p) s fun b s' => b = false ∧ s' = s := by
  refine .step (isK_eq h p) ?_
  rw [show (r.head? == some (.kw p)) = false by simpa using hp]
  exact .pure ⟨rfl, rfl⟩

theorem runs_expectP {p : String} (h : At s Γ (.punct p :: r)) :
    Runs (expectP p) s fun _ s' => At s' Γ r ∧ s'.params = s.params := by
  refine (runs_eatP h).bind ?_
  rintro _ _ ⟨rfl, h1⟩; exact .pure h1

theorem runs_expectK {p : String} (h : At s Γ (.kw p :: r)) :
    Runs (expectK p) s fun _ s' => At s' Γ r ∧ s'.params = s.params := by
  refine (runs_eatK h).bind ?_
  rintro _ _ ⟨rfl, h1⟩; exact .pure h1

theorem runs_expectIdent {x : String} (h : At s Γ (.ident x :: r)) :
    Runs expectIdent s fun y s' => y = x ∧ At s' Γ r ∧ s'.params = s.params := by
  refine .step (peek_eq h) ?_
  exact (runs_advance h).bind fun _ _ h1 => .pure ⟨rfl, h1⟩

theorem runs_declare (h : At s Γ r) (x : String) (td : Bool) :
    Runs (declare x td) s fun _ s' => At s' (Γ.declare x td) r ∧ s'.params = s.params :=
  ⟨(), _, rfl, ⟨h.names.declare x td, h.toks, h.atomic⟩, rfl⟩

theorem notFunc_eq {x : String} (hx : (x == "__func__") = false) (s : PState) : notFunc x s = .ok ((), s) := by
  unfold notFunc
  rw [show (x == Ast.funcName) = false from hx]; rfl

/-- A part that is a scope of its own. -/
theorem runs_inScope {s : PState} {p : P α} {q : Scope} {Q : α → PState → Prop} (h : At s Γ r)
    (hp : ∀ s1, At s1 (q :: Γ) r → s1.params = s.params → Runs p s1 fun a s' => ∃ Γ' r', At s' Γ' r' ∧
      ∀ s'', At s'' Γ r' → s''.params = s'.params → Q a s'') : Runs (inScope p q) s Q := by
  unfold inScope
  refine get_bind (modify_bind ?_)
  refine (hp { s with names := s.names.into q } ⟨h.names.into q, h.toks, h.atomic⟩ rfl).bind ?_
  rintro a s2 ⟨Γ', r', h2, h3⟩
  refine modify_bind ?_
  exact .pure (h3 _ ⟨h.names, h2.toks, h2.atomic⟩ rfl)

end

/-! ## Whether a type begins -/

theorem startsType_look {e : Scoping.Env} {Γ : Names} (h : e.For Γ) (t : Token) (hc : t ≠ .kw "__counted_by") :
    startsType e (some t) = beginsType (look Γ t) := by
  cases t with
  | ident x =>
    simp only [startsType, look, h.typedef]
    split <;> simp_all [beginsType, typeKws, otherKws]
  | kw k =>
    have a1 : ∀ a ∈ storageKws ++ primKws ++ qualKws ++ funcKws ++ ["struct", "union", "enum", "_Alignas"],
        beginsType (.kw a) = true := by decide
    have a2 : (Look.typedefName :: typeKws ++ otherKws).all (fun l => match l with
        | .kw a => a == "__counted_by" ||
          decide (a ∈ storageKws ++ primKws ++ qualKws ++ funcKws ++ ["struct", "union", "enum", "_Alignas"])
        | _ => true) = true := by decide
    have a3 : startsType e (some (.kw k)) = true ↔
        k ∈ storageKws ++ primKws ++ qualKws ++ funcKws ++ ["struct", "union", "enum", "_Alignas"] := by
      simp only [startsType, Bool.or_eq_true, decide_eq_true_eq, List.mem_append]
    rw [Bool.eq_iff_iff, a3]
    refine ⟨a1 k, fun h1 => ?_⟩
    have := List.all_eq_true.1 a2 _ (List.contains_iff_mem.1
      (show (Look.typedefName :: typeKws ++ otherKws).contains (.kw k) = true from h1))
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    exact this.resolve_left (by simpa using hc)
  | punct p => simp [startsType, look, beginsType, typeKws, otherKws]
  | _ => simp [startsType, look, beginsType, typeKws, otherKws]

theorem typeNext_eq {e : Scoping.Env} {Γ : Names} (h : e.For Γ) (r : List Token) (hc : r.head? ≠ some (.kw "__counted_by")) :
    startsType e r.head? = typeNext Γ r := by
  cases r with
  | nil => rfl
  | cons t r => exact startsType_look h t (by simpa using hc)

/-- Whether a type begins at the next token. -/
theorem typeAt0_eq {s : PState} {Γ : Names} {r : List Token} (h : At s Γ r)
    (hc : r.head? ≠ some (.kw "__counted_by")) : typeAt 0 s = .ok (typeNext Γ r, s) := by
  show (peekAt 0 >>= fun a => pure (startsType s.names a)) s = _
  rw [bind_eq (peekAt_eq h 0), ← List.head?_eq_getElem?, ← typeNext_eq h.names r hc]; rfl

/-- Whether one begins at the token behind the next one. -/
theorem typeAt1_eq {s : PState} {Γ : Names} {t : Token} {r : List Token} (h : At s Γ (t :: r))
    (hc : r.head? ≠ some (.kw "__counted_by")) : typeAt 1 s = .ok (typeNext Γ r, s) := by
  show (peekAt 1 >>= fun a => pure (startsType s.names a)) s = _
  rw [bind_eq (peekAt_eq h 1), ← typeNext_eq h.names r hc, List.head?_eq_getElem?]; rfl

/-- Where no type name in parentheses is next. -/
theorem noParen {s : PState} {Γ : Names} {r : List Token} (h : At s Γ r) (hp : looks Γ r ≠ .parenType) {β : Type}
    {f : Bool → Bool → P β} {R : β → PState → Prop} (k : ∀ a b, (a && b) = false → Runs (f a b) s R) :
    Runs (isP "(" >>= fun a => typeAt 1 >>= fun b => f a b) s R := by
  refine .step (isP_eq h "(") ?_
  by_cases h1 : r.head? = some (.punct "(")
  · obtain ⟨q, rfl⟩ : ∃ q, r = .punct "(" :: q := by
      cases r with
      | nil => cases h1
      | cons t q => cases h1; exact ⟨q, rfl⟩
    have h2 : typeNext Γ q = false := by
      cases h3 : typeNext Γ q with
      | false => rfl
      | true => rw [looks_cons, ite_eq_left ⟨rfl, h3⟩] at hp; exact absurd rfl hp
    have h3 : q.head? ≠ some (.kw "__counted_by") := by
      intro h3
      cases q with
      | nil => cases h3
      | cons t q => cases h3; revert h2; simp only [typeNext, look]; decide
    exact .step (typeAt1_eq h h3) (k _ _ (by rw [h2, Bool.and_false]))
  · obtain ⟨b, hb⟩ : ∃ b, typeAt 1 s = .ok (b, s) :=
      ⟨_, bind_eq (f := fun a => pure (startsType s.names a)) (peekAt_eq h 1)⟩
    exact .step hb (k _ _ (by rw [show (r.head? == some (Token.punct "(")) = false by simpa using h1, Bool.false_and]))

/-- Where one is. -/
theorem isParen {s : PState} {Γ : Names} {r : List Token} (h : At s Γ (.punct "(" :: r))
    (hc : typeNext Γ r = true ∧ r.head? ≠ some (.kw "__counted_by")) {β : Type} {f : Bool → Bool → P β}
    {R : β → PState → Prop} (k : Runs (f true true) s R) :
    Runs (isP "(" >>= fun a => typeAt 1 >>= fun b => f a b) s R := by
  refine .step (isP_eq h "(") (.step (typeAt1_eq h hc.2) ?_)
  rw [hc.1]; simpa using k

end safecc.Front.Parse
