-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.Ops

/-!
# The specification of macro replacement gives one result

`Repl_unique`: for given choices, definitions and text there is at most one
complete macro replacement (`safecc.Front.PP.Repl`, C17 §6.10.3). So the
specification allows no result besides the one that it is meant to allow: what
the preprocessor gives (`safecc.Front.PP.expandAll_sound`) is *the* replacement
for the choices of safecc, not one of several.
-/

namespace safecc.Front.PP

/-! ## Splits of a text -/

/-- What follows blanks begins at one place. -/
theorem blank_split {b b' X X' : Text} {e e' : Elt} (h : b ++ e :: X = b' ++ e' :: X') (hb : Blank b)
    (hb' : Blank b') (he : e.isBlank = false) (he' : e'.isBlank = false) : b = b' ∧ e = e' ∧ X = X' := by
  induction b generalizing b' with
  | nil =>
    cases b' with
    | nil => simpa using h
    | cons a b' =>
      have := hb' a (List.mem_cons_self ..)
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rw [← h.1, he] at this; cases this
  | cons a b ih =>
    cases b' with
    | nil =>
      have := hb a (List.mem_cons_self ..)
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rw [h.1, he'] at this; cases this
    | cons a' b' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2, h3⟩ := ih h.2 (fun x hx => hb x (List.mem_cons_of_mem _ hx))
        fun x hx => hb' x (List.mem_cons_of_mem _ hx)
      exact ⟨by rw [h.1, h1], h2, h3⟩

/-- The same from the end. -/
theorem blank_split_end {b b' X X' : Text} {e e' : Elt} (h : X ++ e :: b = X' ++ e' :: b') (hb : Blank b)
    (hb' : Blank b') (he : e.isBlank = false) (he' : e'.isBlank = false) : X = X' ∧ e = e' ∧ b = b' := by
  have h1 := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append,
    List.nil_append] at h1
  obtain ⟨h2, h3, h4⟩ := blank_split h1 (fun x hx => hb x (List.mem_reverse.1 hx))
    (fun x hx => hb' x (List.mem_reverse.1 hx)) he he'
  exact ⟨List.reverse_inj.1 h4, h3, List.reverse_inj.1 h2⟩

theorem depth_stuck {c : Bool} {a X : Text} {t : PTok} (ha : depth c 0 a = some 0)
    (ht : t.Is ")" ∨ (t.Is "," ∧ c = false)) : depth c 0 (a ++ .tok t :: X) = none := by
  rw [depth_append, ha]
  simp only [Option.bind_some, depth]
  rcases ht with ht | ⟨ht, rfl⟩
  · rw [ite_eq_right fun h => by simpa [ht.2] using h.2, ite_eq_left ht]
  · rw [ite_eq_right fun h => by simpa [ht.2] using h.2, ite_eq_right fun h => by simpa [ht.2] using h.2,
      ite_eq_left ⟨ht, by simp⟩]

/-- The first closing parenthesis, or comma, outside inner parentheses is at one
place. -/
theorem depth_split {c : Bool} {a a' X X' : Text} {t t' : PTok} (h : a ++ .tok t :: X = a' ++ .tok t' :: X')
    (ha : depth c 0 a = some 0) (ha' : depth c 0 a' = some 0) (ht : t.Is ")" ∨ (t.Is "," ∧ c = false))
    (ht' : t'.Is ")" ∨ (t'.Is "," ∧ c = false)) : a = a' ∧ t = t' ∧ X = X' := by
  rcases List.append_eq_append_iff.1 h with ⟨z, h1, h2⟩ | ⟨z, h1, h2⟩
  · cases z with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Elt.tok.injEq] at h2
      exact ⟨by simpa using h1.symm, h2.1, h2.2⟩
    | cons e z =>
      simp only [List.cons_append, List.cons.injEq] at h2
      rw [h1, ← h2.1, depth_stuck ha ht] at ha'; cases ha'
  · cases z with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Elt.tok.injEq] at h2
      exact ⟨by simpa using h1, h2.1.symm, h2.2.symm⟩
    | cons e z =>
      simp only [List.cons_append, List.cons.injEq] at h2
      rw [h1, ← h2.1, depth_stuck ha' ht'] at ha; cases ha

/-! ## Arguments -/

theorem joined_cons {a : Text} {as : List Text} {i : Text} (h : Joined (a :: as) i) (ha : as ≠ []) :
    ∃ c ts, c.Is "," ∧ i = a ++ .tok c :: ts ∧ Joined as ts := by
  cases h with
  | one => exact absurd rfl ha
  | cons hc h => exact ⟨_, _, hc, rfl, h⟩

theorem joined_unique {as : List Text} {i : Text} (h : Joined as i) : ∀ {as' : List Text}, Joined as' i →
    (∀ a ∈ as, Balanced false a) → (∀ a ∈ as', Balanced false a) → as = as' := by
  induction h with
  | one =>
    intro as' h' h1 h2
    cases h' with
    | one => rfl
    | cons hc h' =>
      have h3 := depth_of_balanced (h1 _ (List.mem_singleton_self _))
      rw [depth_stuck (depth_of_balanced (h2 _ (List.mem_cons_self ..))) (.inr ⟨hc, rfl⟩)] at h3
      cases h3
  | @cons a as c ts hc h ih =>
    intro as' h' h1 h2
    generalize hi : a ++ Elt.tok c :: ts = i at h'
    cases h' with
    | one =>
      have h3 := depth_of_balanced (h2 _ (List.mem_singleton_self _))
      rw [← hi, depth_stuck (depth_of_balanced (h1 _ (List.mem_cons_self ..))) (.inr ⟨hc, rfl⟩)] at h3
      cases h3
    | cons hc' h' =>
      obtain ⟨rfl, -, rfl⟩ := depth_split hi (depth_of_balanced (h1 _ (List.mem_cons_self ..)))
        (depth_of_balanced (h2 _ (List.mem_cons_self ..))) (.inr ⟨hc, rfl⟩) (.inr ⟨hc', rfl⟩)
      rw [ih h' (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) fun x hx => h2 x (List.mem_cons_of_mem _ hx)]

theorem joined_last_unique : ∀ {as as' : List Text} {v v' i : Text}, Joined (as ++ [v]) i →
    Joined (as' ++ [v']) i → as.length = as'.length → (∀ a ∈ as, Balanced false a) →
    (∀ a ∈ as', Balanced false a) → as ++ [v] = as' ++ [v']
  | [], [], v, v', i, h, h', _, _, _ => by
    cases h with
    | one =>
      cases h' with
      | one => rfl
      | cons _ h => cases h
    | cons _ h => cases h
  | [], _ :: _, _, _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, _, _, _, hl, _, _ => by simp at hl
  | a :: as, a' :: as', v, v', i, h, h', hl, h1, h2 => by
    obtain ⟨c, ts, hc, rfl, h3⟩ := joined_cons h (by simp)
    obtain ⟨c', ts', hc', hi, h4⟩ := joined_cons h' (by simp)
    obtain ⟨rfl, -, rfl⟩ := depth_split hi (depth_of_balanced (h1 _ (List.mem_cons_self ..)))
      (depth_of_balanced (h2 _ (List.mem_cons_self ..))) (.inr ⟨hc, rfl⟩) (.inr ⟨hc', rfl⟩)
    have := joined_last_unique h3 h4 (by simpa using hl) (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      fun x hx => h2 x (List.mem_cons_of_mem _ hx)
    simp only [List.cons_append, this]

/-- An invocation has its arguments in one way. -/
theorem args_unique {ps : List String} {va : Bool} {i : Text} {as as' : List Text} (h : Args ps va i as)
    (h' : Args ps va i as') : as = as' := by
  cases h with
  | none =>
    cases h' with
    | none => rfl
    | some h => exact absurd rfl h
  | some h1 h2 h3 =>
    cases h' with
    | none => exact absurd rfl h1
    | some _ h2' h3' => exact joined_unique h2 h2' h3 h3'
  | variadic h1 h2 _ h3 =>
    cases h' with
    | variadic h1' h2' _ h3' => exact joined_last_unique h1 h1' (h3.trans h3'.symm) h2 h2'

theorem depth_blank {b : Text} (h : Blank b) (c : Bool) (d : Nat) : depth c d b = some d := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    have ha := h a (List.mem_cons_self ..)
    have hb := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases a <;> first | exact hb | cases ha

theorem joined_last_depth : ∀ {as : List Text} {v i : Text}, Joined (as ++ [v]) i →
    (∀ a ∈ as, Balanced false a) → Balanced true v → depth true 0 i = some 0
  | [], v, i, h, _, hv => by
    cases h with
    | one => exact depth_of_balanced hv
    | cons _ h => cases h
  | a :: as, v, i, h, h1, hv => by
    obtain ⟨c, ts, hc, rfl, h2⟩ := joined_cons h (by simp)
    rw [depth_append, depth_mono (depth_of_balanced (h1 _ (List.mem_cons_self ..)))]
    simp only [Option.bind_some, comma_depth hc]
    exact joined_last_depth h2 (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) hv

/-- The parentheses in an invocation have their partners. -/
theorem args_depth {ps : List String} {va : Bool} {i : Text} {as : List Text} (h : Args ps va i as) :
    depth true 0 i = some 0 := by
  cases h with
  | none h => exact depth_blank h _ _
  | some _ h1 h2 => exact h1.depth fun q hq => depth_of_balanced (h2 q hq)
  | variadic h1 h2 h3 => exact joined_last_depth h1 h2 h3

/-! ## `#` and `##` -/

theorem spells_unique {ts : Text} {s : List Char} (h : Spells ts s) : ∀ {s' : List Char}, Spells ts s' →
    s = s' := by
  induction h with
  | nil => intro s' h; cases h; rfl
  | tok _ ih => intro s' h; cases h with | tok h => rw [ih h]
  | ws hw _ ih =>
    intro s' h
    cases h with
    | ws _ h => rw [ih h]
    | more h => exact absurd rfl hw
  | more _ ih =>
    intro s' h
    cases h with
    | ws hw _ => exact absurd rfl hw
    | more h => exact ih h

theorem pasted_unique {x y z z' : Elt} (h : Pasted x y z) (h' : Pasted x y z') : z = z' := by
  cases h with
  | both => cases h'; rfl
  | left => cases h'; rfl
  | right => cases h'; rfl
  | tok h1 _ => cases h' with | tok h2 _ => rw [h1] at h2; cases h2; rfl

theorem pasted_ne {x y z : Elt} (h : Pasted x y z) :
    (x.isBlank = false ∧ x ≠ .paste) ∧ (y.isBlank = false ∧ y ≠ .paste) := by
  cases h <;> exact ⟨⟨rfl, by simp⟩, rfl, by simp⟩

theorem blank_count {b : Text} (h : Blank b) : b.count .paste = 0 :=
  List.count_eq_zero.2 fun hm => by cases h _ hm

/-- The `##` with a given number of them before it is at one place. -/
theorem count_split {X X' Y Y' : Text} (h : X ++ .paste :: Y = X' ++ .paste :: Y')
    (hc : X.count .paste = X'.count .paste) : X = X' ∧ Y = Y' := by
  rcases List.append_eq_append_iff.1 h with ⟨z, h1, h2⟩ | ⟨z, h1, h2⟩
  · cases z with
    | nil => simp only [List.nil_append, List.cons.injEq, true_and] at h2; exact ⟨by simpa using h1.symm, h2⟩
    | cons e z =>
      simp only [List.cons_append, List.cons.injEq] at h2
      rw [h1, ← h2.1, List.count_append, List.count_cons_self] at hc; omega
  · cases z with
    | nil => simp only [List.nil_append, List.cons.injEq, true_and] at h2; exact ⟨by simpa using h1, h2.symm⟩
    | cons e z =>
      simp only [List.cons_append, List.cons.injEq] at h2
      rw [h1, ← h2.1, List.count_append, List.count_cons_self] at hc; omega

/-- The `##` of a list are performed in one way, for given choices. -/
theorem pastes_unique {χ : Choices} {ts out : Text} (h : Pastes χ ts out) : ∀ {out' : Text},
    Pastes χ ts out' → out = out' := by
  induction h with
  | done hp =>
    intro out' h'
    cases h' with
    | done => rfl
    | step => exact absurd (by simp) hp
  | @step l r b b' out x y z hb hb' hP hc _ ih =>
    intro out' h'
    generalize hT : l ++ x :: b ++ .paste :: b' ++ y :: r = T at h' hc
    cases h' with
    | done hp => exact absurd (by rw [← hT]; simp) hp
    | @step l2 r2 b2 b2' _ x2 y2 z2 hb2 hb2' hP2 hc2 h2 =>
      obtain ⟨⟨hx, hxp⟩, hy, -⟩ := pasted_ne hP
      obtain ⟨⟨hx2, hxp2⟩, hy2, -⟩ := pasted_ne hP2
      have hT' : (l ++ x :: b) ++ .paste :: (b' ++ y :: r) = (l2 ++ x2 :: b2) ++ .paste :: (b2' ++ y2 :: r2) := by
        simpa using hT
      obtain ⟨h3, h4⟩ := count_split hT' (by
        simp only [List.count_append, List.count_cons_of_ne hxp, List.count_cons_of_ne hxp2, blank_count hb,
          blank_count hb2, Nat.add_zero]
        rw [hc, hc2])
      obtain ⟨rfl, rfl, rfl⟩ := blank_split_end h3 hb hb2 hx hx2
      obtain ⟨rfl, rfl, rfl⟩ := blank_split h4 hb' hb2' hy hy2
      cases pasted_unique hP hP2
      exact ih h2

/-! ## Replacement -/

theorem names_inj {Γ : Ctx} {t : PTok} {d d' : Def} (h : Names Γ t d) (h' : Names Γ t d') : d = d' :=
  Option.some.inj (h.2.2.2.2.symm.trans h'.2.2.2.2)

section

variable {χ : Choices} {Γ : Ctx}

theorem repl_ws_inv {A : List String} {ts o : Text} (h : Repl χ Γ A (.ws :: ts) o) :
    ∃ o', o = .ws :: o' ∧ Repl χ Γ A ts o' := by
  generalize hT : Elt.ws :: ts = T at h
  cases h with
  | ws h => cases hT; exact ⟨_, rfl, h⟩
  | call => simp at hT
  | _ => cases hT

theorem repl_stop_inv {A : List String} {m : String} {ts o : Text} (h : Repl χ Γ A (.stop m :: ts) o) :
    Repl χ Γ A ts o := by
  generalize hT : Elt.stop m :: ts = T at h
  cases h with
  | stop h => cases hT; exact h
  | call => simp at hT
  | _ => cases hT

/-- The ways in which a text that starts with a token is replaced. -/
theorem repl_tok_inv {A : List String} {t : PTok} {ts o : Text} (h : Repl χ Γ A (.tok t :: ts) o) :
    ((∀ d, ¬ Names Γ t d) ∧ (t.kind = .ident → t.fixed = false → t.s ≠ "__LINE__" ∧ t.s ≠ "__FILE__") ∧
      ∃ o', Repl χ Γ A ts o' ∧ o = .tok t :: o') ∨
    (t.kind = .ident ∧ t.fixed = false ∧ t.s = "__LINE__" ∧ ∃ o', Repl χ Γ A ts o' ∧
      o = .tok { t with kind := .ppNumber, s := Γ.number t.line } :: o') ∨
    (t.kind = .ident ∧ t.fixed = false ∧ t.s = "__FILE__" ∧ ∃ o', Repl χ Γ A ts o' ∧
      o = .tok { t with kind := .stringLit, s := Γ.file } :: o') ∨
    ∃ d, Names Γ t d ∧
    ((t.s ∈ stops ts ++ A ∧ ∃ o', Repl χ Γ A ts o' ∧ o = .tok { t with fixed := true } :: o') ∨
    (t.s ∉ stops ts ++ A ∧
      ((∃ ps va body, d = .fn ps va body ∧ ¬ BeforeParen ts ∧ ∃ o', Repl χ Γ A ts o' ∧ o = .tok t :: o') ∨
      (∃ body els r, d = .obj body ∧ Subst χ Γ false [] [] [] body els ∧ Pastes χ els r ∧
        Repl χ Γ A (onLine (χ.line t []) r ++ .stop t.s :: ts) o) ∨
      (∃ ps va body b l inner r after els res args, d = .fn ps va body ∧
        ts = b ++ .tok l :: inner ++ .tok r :: after ∧ Blank b ∧ l.Is "(" ∧ r.Is ")" ∧
        Args ps va inner args ∧ Subst χ Γ true (params ps va) (around (stops after ++ A) args) [] body els ∧
        Pastes χ els res ∧
        Repl χ Γ A (onLine (χ.line t (b ++ .tok l :: inner ++ [.tok r])) res ++ .stop t.s ::
          (((stops (b ++ inner)).zipIdx.filter fun (_, i) =>
            χ.nested t (b ++ .tok l :: inner ++ .tok r :: after) i).map fun (m, _) => .stop m) ++
          after) o)))) := by
  generalize hT : Elt.tok t :: ts = T at h
  cases h with
  | nil => cases hT
  | ws => cases hT
  | stop => cases hT
  | keep h1 h2 h => cases hT; exact .inl ⟨h1, h2, _, h, rfl⟩
  | line h1 h2 h3 h => cases hT; exact .inr (.inl ⟨h1, h2, h3, _, h, rfl⟩)
  | file h1 h2 h3 h => cases hT; exact .inr (.inr (.inl ⟨h1, h2, h3, _, h, rfl⟩))
  | self h1 h2 h => cases hT; exact .inr (.inr (.inr ⟨_, h1, .inl ⟨h2, _, h, rfl⟩⟩))
  | alone h1 h2 h3 h =>
    cases hT; exact .inr (.inr (.inr ⟨_, h1, .inr ⟨h2, .inl ⟨_, _, _, rfl, h3, _, h, rfl⟩⟩⟩))
  | obj h1 h2 h3 h4 h =>
    cases hT; exact .inr (.inr (.inr ⟨_, h1, .inr ⟨h2, .inr (.inl ⟨_, _, _, rfl, h3, h4, h⟩)⟩⟩))
  | call h1 h2 h3 h4 h5 h6 h7 h8 h =>
    simp only [List.cons_append, List.cons.injEq, Elt.tok.injEq] at hT
    obtain ⟨rfl, rfl⟩ := hT
    exact .inr (.inr (.inr ⟨_, h1, .inr ⟨h2, .inr (.inr ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, h3, h4,
      h5, h6, h7, h8, h⟩)⟩⟩))

theorem before_call {b X : Text} {l : PTok} (hb : Blank b) (hl : l.Is "(") : BeforeParen (b ++ .tok l :: X) :=
  ⟨b, l, X, rfl, hb, hl⟩

theorem hash_not_paste {t : PTok} (h : t.IsHash) : ¬ t.IsPaste := by
  intro h'
  rcases h with h | h <;> rcases h' with h' | h' <;>
    · have := h.2.symm.trans h'.2; revert this; decide

theorem hash_not_ident {t : PTok} (h : t.IsHash) : t.kind ≠ .ident := by
  rcases h with h | h <;> · rw [h.1]; simp

theorem paste_not_ident {t : PTok} (h : t.IsPaste) : t.kind ≠ .ident := by
  rcases h with h | h <;> · rw [h.1]; simp

/-- The ways in which arguments are substituted at a token. -/
theorem subst_tok_inv {fn : Bool} {ps : List String} {args : List (Text × List String)} {pre post o : Text}
    {t : PTok} (h : Subst χ Γ fn ps args pre (.tok t :: post) o) :
    (fn = true ∧ t.IsHash ∧ ∃ b p post' i arg A s o', post = b ++ .tok p :: post' ∧ Blank b ∧
      p.kind = .ident ∧ ps.idxOf? p.s = some i ∧ args[i]? = some (arg, A) ∧
      (AfterPaste pre ∨ BeforePaste post' → χ.hashFirst = true) ∧ Spells (bare (trim arg)) s ∧
      classify ('"' :: s ++ ['"']) = some .stringLit ∧
      Subst χ Γ fn ps args (pre ++ .tok t :: b ++ [.tok p]) post' o' ∧
      o = .tok { kind := .stringLit, s := String.ofList ('"' :: s ++ ['"']) } :: o') ∨
    (t.IsPaste ∧ ∃ o', Subst χ Γ fn ps args (pre ++ [.tok t]) post o' ∧ o = .paste :: o') ∨
    (t.kind = .ident ∧ ∃ i arg A, ps.idxOf? t.s = some i ∧ args[i]? = some (arg, A) ∧
      (((AfterPaste pre ∨ BeforePaste post) ∧ ∃ o', Subst χ Γ fn ps args (pre ++ [.tok t]) post o' ∧
        o = (if bare (trim arg) = [] then [.pm] else bare (trim arg)) ++ o') ∨
      (¬ (AfterPaste pre ∨ BeforePaste post) ∧ ∃ arg' o', Repl χ Γ A (trim arg) arg' ∧
        Subst χ Γ fn ps args (pre ++ [.tok t]) post o' ∧ o = arg' ++ o'))) ∨
    ((t.kind = .ident → ps.idxOf? t.s = none) ∧ (fn = true → ¬ t.IsHash) ∧ ¬ t.IsPaste ∧
      ∃ o', Subst χ Γ fn ps args (pre ++ [.tok t]) post o' ∧ o = .tok t :: o') := by
  generalize hT : Elt.tok t :: post = T at h
  cases h with
  | nil => cases hT
  | ws => cases hT
  | hash h1 h2 h3 h4 h5 h6 h7 h8 h9 h =>
    simp only [List.cons_append, List.cons.injEq, Elt.tok.injEq] at hT
    obtain ⟨rfl, rfl⟩ := hT
    exact .inl ⟨h1, h2, _, _, _, _, _, _, _, _, rfl, h3, h4, h5, h6, h7, h8, h9, h, rfl⟩
  | paste h1 h => cases hT; exact .inr (.inl ⟨h1, _, h, rfl⟩)
  | operand h1 h2 h3 h4 h => cases hT; exact .inr (.inr (.inl ⟨h1, _, _, _, h2, h3, .inl ⟨h4, _, h, rfl⟩⟩))
  | param h1 h2 h3 h4 h5 h6 h =>
    cases hT
    exact .inr (.inr (.inl ⟨h1, _, _, _, h2, h3, .inr ⟨not_or.2 ⟨h4, h5⟩, _, _, h6, h, rfl⟩⟩))
  | other h1 h2 h3 h => cases hT; exact .inr (.inr (.inr ⟨h1, h2, h3, _, h, rfl⟩))

/-- **Macro replacement has one result** (C17 §6.10.3), for given choices of what
the standard leaves open. -/
theorem repl_unique {A : List String} {ts o o' : Text} (h : Repl χ Γ A ts o) (h' : Repl χ Γ A ts o') :
    o = o' := by
  revert o'
  refine Repl.rec (χ := χ) (Γ := Γ) (motive_1 := fun A ts o _ => ∀ {o'}, Repl χ Γ A ts o' → o = o')
    (motive_2 := fun fn ps args pre post o _ => ∀ {o'}, Subst χ Γ fn ps args pre post o' → o = o')
    ?nil ?ws ?stop ?keep ?line ?file ?self ?alone ?obj ?call ?snil ?sws ?hash ?paste ?operand ?param ?other h
  case nil =>
    intro A o' h
    generalize hT : ([] : Text) = T at h
    cases h with
    | nil => rfl
    | call => simp at hT
    | _ => cases hT
  case ws => intro A ts o _ ih o' h; obtain ⟨o2, rfl, h'⟩ := repl_ws_inv h; rw [ih h']
  case stop => intro A m ts o _ ih o' h; exact ih (repl_stop_inv h)
  case keep =>
    intro A t ts o h1 h2 _ ih o' h
    rcases repl_tok_inv h with ⟨-, -, o2, h', rfl⟩ | ⟨h3, h4, h5, -⟩ | ⟨h3, h4, h5, -⟩ | ⟨d, h3, -⟩
    · rw [ih h']
    · exact absurd h5 (h2 h3 h4).1
    · exact absurd h5 (h2 h3 h4).2
    · exact absurd h3 (h1 d)
  case line =>
    intro A t ts o h1 h2 h3 _ ih o' h
    rcases repl_tok_inv h with ⟨-, h4, -⟩ | ⟨-, -, -, o2, h', rfl⟩ | ⟨-, -, h5, -⟩ | ⟨d, h4, -⟩
    · exact absurd h3 (h4 h1 h2).1
    · rw [ih h']
    · exact absurd (h3.symm.trans h5) (by decide)
    · exact absurd h3 h4.2.2.1
  case file =>
    intro A t ts o h1 h2 h3 _ ih o' h
    rcases repl_tok_inv h with ⟨-, h4, -⟩ | ⟨-, -, h5, -⟩ | ⟨-, -, -, o2, h', rfl⟩ | ⟨d, h4, -⟩
    · exact absurd h3 (h4 h1 h2).2
    · exact absurd (h3.symm.trans h5) (by decide)
    · rw [ih h']
    · exact absurd h3 h4.2.2.2.1
  case self =>
    intro A t d ts o h1 h2 _ ih o' h
    rcases repl_tok_inv h with ⟨h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨d', h3, ⟨h4, o2, h', rfl⟩ | ⟨h4, -⟩⟩
    · exact absurd h1 (h3 d)
    · exact absurd h3 h1.2.2.1
    · exact absurd h3 h1.2.2.2.1
    · rw [ih h']
    · exact absurd h2 h4
  case alone =>
    intro A t ps va body ts o h1 h2 h3 _ ih o' h
    rcases repl_tok_inv h with ⟨h4, -⟩ | ⟨-, -, h4, -⟩ | ⟨-, -, h4, -⟩ | ⟨d', h4, ⟨h5, -⟩ | ⟨h5, h6⟩⟩
    · exact absurd h1 (h4 _)
    · exact absurd h4 h1.2.2.1
    · exact absurd h4 h1.2.2.2.1
    · exact absurd h5 h2
    cases names_inj h1 h4
    rcases h6 with ⟨_, _, _, -, -, o2, h', rfl⟩ | ⟨_, _, _, h', -⟩ | ⟨_, _, _, b, l, _, _, _, _, _, _, -, h', hb, hl, -⟩
    · rw [ih h']
    · cases h'
    · subst h'
      exact absurd (by simpa using before_call hb hl) h3
  case obj =>
    intro A t body ts els r o h1 h2 _ hp _ ihs ih o' h
    rcases repl_tok_inv h with ⟨h4, -⟩ | ⟨-, -, h4, -⟩ | ⟨-, -, h4, -⟩ | ⟨d', h4, ⟨h5, -⟩ | ⟨h5, h6⟩⟩
    · exact absurd h1 (h4 _)
    · exact absurd h4 h1.2.2.1
    · exact absurd h4 h1.2.2.2.1
    · exact absurd h5 h2
    cases names_inj h1 h4
    rcases h6 with ⟨_, _, _, h', -⟩ | ⟨_, els', r', h', hs, hp', hr⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, h', -⟩
    · cases h'
    · cases h'
      cases ihs hs
      cases pastes_unique hp hp'
      exact ih hr
    · cases h'
  case call =>
    intro A t l r ps va body b inner after els res o args h1 h2 hb hl hrp ha _ hp _ ihs ih o' h
    simp only [List.cons_append] at h
    rcases repl_tok_inv h with ⟨h4, -⟩ | ⟨-, -, h4, -⟩ | ⟨-, -, h4, -⟩ | ⟨d', h4, ⟨h5, -⟩ | ⟨h5, h6⟩⟩
    · exact absurd h1 (h4 _)
    · exact absurd h4 h1.2.2.1
    · exact absurd h4 h1.2.2.2.1
    · exact absurd h5 (by simpa using h2)
    cases names_inj h1 h4
    rcases h6 with ⟨_, _, _, -, h', -⟩ | ⟨_, _, _, h', -⟩ |
      ⟨ps', va', body', b', l', inner', r', after', els', res', args', h', h7, hb', hl', hrp', ha', hs', hp', hr'⟩
    · exact absurd (by simpa using before_call hb hl) h'
    · cases h'
    · cases h'
      have hn : ∀ {t : PTok}, (Elt.tok t).isBlank = false := rfl
      obtain ⟨rfl, hl2, h8⟩ := blank_split (by simpa using h7) hb hb' hn hn
      cases hl2
      obtain ⟨rfl, rfl, rfl⟩ := depth_split h8 (args_depth ha) (args_depth ha') (.inl hrp) (.inl hrp')
      cases args_unique ha ha'
      cases ihs hs'
      cases pastes_unique hp hp'
      exact ih hr'
  case snil =>
    intro fn ps args pre o' h
    generalize hT : ([] : Text) = T at h
    cases h with
    | nil => rfl
    | hash => simp at hT
    | _ => cases hT
  case sws =>
    intro fn ps args pre post o _ ih o' h
    generalize hT : Elt.ws :: post = T at h
    cases h with
    | ws h => cases hT; rw [ih h]
    | hash => simp at hT
    | _ => cases hT
  case hash =>
    intro fn ps args pre b post o arg t p i A s h1 h2 h3 h4 h5 h6 _ h8 _ _ ih o' h
    simp only [List.cons_append] at h
    rcases subst_tok_inv h with ⟨-, -, b', p', post', i', arg', A', s', o2, h9, hb', -, h10, h11, -, h12, -, h', rfl⟩ |
      ⟨h9, -⟩ | ⟨h9, -⟩ | ⟨-, h9, -⟩
    · obtain ⟨rfl, hp, rfl⟩ := blank_split h9 h3 hb' rfl rfl
      cases hp
      cases h5.symm.trans h10
      cases h6.symm.trans h11
      cases spells_unique h8 h12
      rw [ih h']
    · exact absurd h9 (hash_not_paste h2)
    · exact absurd h9 (hash_not_ident h2)
    · exact absurd h2 (h9 h1)
  case paste =>
    intro fn ps args pre post o t h1 _ ih o' h
    rcases subst_tok_inv h with ⟨-, h9, -⟩ | ⟨-, o2, h', rfl⟩ | ⟨h9, -⟩ | ⟨-, -, h9, -⟩
    · exact absurd h1 (hash_not_paste h9)
    · rw [ih h']
    · exact absurd h9 (paste_not_ident h1)
    · exact absurd h1 h9
  case operand =>
    intro fn ps args pre post o arg p i A h1 h2 h3 h4 _ ih o' h
    rcases subst_tok_inv h with ⟨-, h9, -⟩ | ⟨h9, -⟩ |
      ⟨-, i', arg', A', h5, h6, ⟨-, o2, h', rfl⟩ | ⟨h9, -⟩⟩ | ⟨h9, -⟩
    · exact absurd h1 (hash_not_ident h9)
    · exact absurd h1 (paste_not_ident h9)
    · cases h2.symm.trans h5
      cases h3.symm.trans h6
      rw [ih h']
    · exact absurd h4 h9
    · rw [h9 h1] at h2; cases h2
  case param =>
    intro fn ps args pre post o arg a p i A h1 h2 h3 h4 h5 _ _ ihr ih o' h
    rcases subst_tok_inv h with ⟨-, h9, -⟩ | ⟨h9, -⟩ |
      ⟨-, i', arg', A', h6, h7, ⟨h9, -⟩ | ⟨-, a', o2, hr, h', rfl⟩⟩ | ⟨h9, -⟩
    · exact absurd h1 (hash_not_ident h9)
    · exact absurd h1 (paste_not_ident h9)
    · exact absurd h9 (not_or.2 ⟨h4, h5⟩)
    · cases h2.symm.trans h6
      cases h3.symm.trans h7
      rw [ihr hr, ih h']
    · rw [h9 h1] at h2; cases h2
  case other =>
    intro fn ps args pre post o t h1 h2 h3 _ ih o' h
    rcases subst_tok_inv h with ⟨h8, h9, -⟩ | ⟨h9, -⟩ | ⟨h8, i', arg', A', h6, -⟩ | ⟨-, -, -, o2, h', rfl⟩
    · exact absurd h9 (h2 h8)
    · exact absurd h9 h3
    · rw [h1 h8] at h6; cases h6
    · rw [ih h']

end

end safecc.Front.PP
