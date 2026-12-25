-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.Spec
import safecc.Front.Preprocess

/-!
# White space as flags and as elements

The preprocessor (`safecc.Front.expand`) keeps with each token whether white
space precedes it; in the specification (`safecc.Front.PP.Repl`) white space is
an element of the text. `flag` reads a text as the preprocessor keeps it.
Several texts read the same: white space may be before or after the end of a
replacement, and more than one element of it counts as one.
-/

namespace safecc.Front.PP

/-- An element of a text with white space as a flag. -/
inductive FElt where
  | tok (t : PTok) (sp : Bool)
  | stop (m : String)
  | pm (sp : Bool)
  | paste

/-- A text with white space as flags, where `w` says whether some comes before
it; and whether some is left at the end. -/
def flag : Bool → Text → List FElt × Bool
  | w, [] => ([], w)
  | _, .ws :: r => flag true r
  | w, .tok t :: r => (.tok t w :: (flag false r).1, (flag false r).2)
  | w, .stop m :: r => (.stop m :: (flag w r).1, (flag w r).2)
  | w, .pm :: r => (.pm w :: (flag false r).1, (flag false r).2)
  | _, .paste :: r => (.paste :: (flag false r).1, (flag false r).2)

/-- White space before a text with flags. -/
def carry : Bool → List FElt → List FElt × Bool
  | w, [] => ([], w)
  | w, .tok t sp :: r => (.tok t (sp || w) :: r, false)
  | w, .stop m :: r => (.stop m :: (carry w r).1, (carry w r).2)
  | w, .pm sp :: r => (.pm (sp || w) :: r, false)
  | _, .paste :: r => (.paste :: r, false)

theorem carry_false (x : List FElt) : carry false x = (x, false) := by
  induction x with
  | nil => rfl
  | cons a r ih => cases a <;> simp [carry, ih]

theorem carry_carry (v w : Bool) (x : List FElt) :
    (carry w (carry v x).1).1 = (carry (v || w) x).1 ∧
      ((carry w (carry v x).1).2 || (carry v x).2) = (carry (v || w) x).2 := by
  induction x with
  | nil => cases v <;> cases w <;> simp [carry]
  | cons a r ih => cases a <;> simp_all [carry, Bool.or_assoc]

theorem flag_carry (w : Bool) (T : Text) :
    flag w T = ((carry w (flag false T).1).1, (carry w (flag false T).1).2 || (flag false T).2) := by
  induction T generalizing w with
  | nil => simp [flag, carry]
  | cons a r ih =>
    cases a with
    | ws =>
      simp only [flag]
      rw [ih true]
      obtain ⟨h1, h2⟩ := carry_carry true w (flag false r).1
      simp only [Bool.true_or] at h1 h2
      rw [h1, ← Bool.or_assoc, h2]
    | tok t => simp [flag, carry]
    | stop m => simp only [flag, carry]; rw [ih w]
    | pm => simp [flag, carry]
    | paste => simp [flag, carry]

theorem flag_append (w : Bool) (a b : Text) :
    flag w (a ++ b) = ((flag w a).1 ++ (flag (flag w a).2 b).1, (flag (flag w a).2 b).2) := by
  induction a generalizing w with
  | nil => simp [flag]
  | cons x r ih => cases x <;> simp [flag, ih]

/-- `k` elements of white space. -/
abbrev blanks (k : Nat) : Text := List.replicate k .ws

theorem flag_blanks (w : Bool) (k : Nat) (T : Text) :
    flag w (blanks k ++ T) = flag (w || decide (0 < k)) T := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [show blanks (k + 1) = .ws :: blanks k from rfl, List.cons_append]
    simp only [flag]
    rw [ih]; simp

/-- A text is white space, and then nothing or another element. -/
theorem blanks_split (T : Text) : ∃ k R, T = blanks k ++ R ∧ R.head? ≠ some .ws := by
  induction T with
  | nil => exact ⟨0, [], rfl, by simp⟩
  | cons a r ih =>
    by_cases h : a = .ws
    · obtain ⟨k, R, rfl, hR⟩ := ih
      exact ⟨k + 1, R, by rw [h]; rfl, hR⟩
    · exact ⟨0, a :: r, rfl, by simp [h]⟩

theorem flag_nil {w e : Bool} {T : Text} (h : flag w T = ([], e)) :
    ∃ k, T = blanks k ∧ e = (w || decide (0 < k)) := by
  obtain ⟨k, R, rfl, hR⟩ := blanks_split T
  rw [flag_blanks] at h
  cases R with
  | nil => simp only [flag, Prod.mk.injEq, true_and] at h; exact ⟨k, by simp, h.symm⟩
  | cons a r => cases a <;> simp [flag] at h hR

theorem flag_tok {w e sp : Bool} {T : Text} {t : PTok} {y : List FElt}
    (h : flag w T = (.tok t sp :: y, e)) :
    ∃ k R, T = blanks k ++ .tok t :: R ∧ sp = (w || decide (0 < k)) ∧ flag false R = (y, e) := by
  obtain ⟨k, R, rfl, hR⟩ := blanks_split T
  rw [flag_blanks] at h
  cases R with
  | nil => simp [flag] at h
  | cons a r =>
    cases a with
    | ws => simp at hR
    | tok u =>
      simp only [flag, Prod.mk.injEq, List.cons.injEq, FElt.tok.injEq] at h
      obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h
      exact ⟨k, r, rfl, h1.symm, Prod.ext h2 h3⟩
    | stop m => simp [flag] at h
    | pm => simp [flag] at h
    | paste => simp [flag] at h

theorem flag_pm {w e sp : Bool} {T : Text} {y : List FElt} (h : flag w T = (.pm sp :: y, e)) :
    ∃ k R, T = blanks k ++ .pm :: R ∧ sp = (w || decide (0 < k)) ∧ flag false R = (y, e) := by
  obtain ⟨k, R, rfl, hR⟩ := blanks_split T
  rw [flag_blanks] at h
  cases R with
  | nil => simp [flag] at h
  | cons a r =>
    cases a with
    | ws => simp at hR
    | pm =>
      simp only [flag, Prod.mk.injEq, List.cons.injEq, FElt.pm.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      exact ⟨k, r, rfl, h1.symm, Prod.ext h2 h3⟩
    | stop m => simp [flag] at h
    | tok u => simp [flag] at h
    | paste => simp [flag] at h

theorem flag_paste {w e : Bool} {T : Text} {y : List FElt} (h : flag w T = (.paste :: y, e)) :
    ∃ k R, T = blanks k ++ .paste :: R ∧ flag false R = (y, e) := by
  obtain ⟨k, R, rfl, hR⟩ := blanks_split T
  rw [flag_blanks] at h
  cases R with
  | nil => simp [flag] at h
  | cons a r =>
    cases a with
    | ws => simp at hR
    | paste =>
      simp only [flag, Prod.mk.injEq, List.cons.injEq, true_and] at h
      exact ⟨k, r, rfl, Prod.ext h.1 h.2⟩
    | stop m => simp [flag] at h
    | tok u => simp [flag] at h
    | pm => simp [flag] at h

theorem flag_stop {w e : Bool} {T : Text} {m : String} {y : List FElt}
    (h : flag w T = (.stop m :: y, e)) :
    ∃ k R, T = blanks k ++ .stop m :: R ∧ flag (w || decide (0 < k)) R = (y, e) := by
  obtain ⟨k, R, rfl, hR⟩ := blanks_split T
  rw [flag_blanks] at h
  cases R with
  | nil => simp [flag] at h
  | cons a r =>
    cases a with
    | ws => simp at hR
    | stop m' =>
      simp only [flag, Prod.mk.injEq, List.cons.injEq, FElt.stop.injEq] at h
      obtain ⟨⟨rfl, h2⟩, h3⟩ := h
      exact ⟨k, r, rfl, Prod.ext h2 h3⟩
    | tok u => simp [flag] at h
    | pm => simp [flag] at h
    | paste => simp [flag] at h

/-- A split of a text with flags is one of the text. -/
theorem flag_split {w e : Bool} : ∀ {x : List FElt} {T : Text} {y : List FElt},
    flag w T = (x ++ y, e) → ∃ a b v, T = a ++ b ∧ flag w a = (x, v) ∧ flag v b = (y, e)
  | [], T, y, h => ⟨[], T, w, rfl, rfl, h⟩
  | f :: x, T, y, h => by
    cases f with
    | tok t sp =>
      obtain ⟨k, R, rfl, h1, h2⟩ := flag_tok h
      obtain ⟨a, b, v, rfl, h3, h4⟩ := flag_split h2
      exact ⟨blanks k ++ .tok t :: a, b, v, by simp, by rw [flag_blanks]; simp [flag, h3, h1], h4⟩
    | pm sp =>
      obtain ⟨k, R, rfl, h1, h2⟩ := flag_pm h
      obtain ⟨a, b, v, rfl, h3, h4⟩ := flag_split h2
      exact ⟨blanks k ++ .pm :: a, b, v, by simp, by rw [flag_blanks]; simp [flag, h3, h1], h4⟩
    | paste =>
      obtain ⟨k, R, rfl, h2⟩ := flag_paste h
      obtain ⟨a, b, v, rfl, h3, h4⟩ := flag_split h2
      exact ⟨blanks k ++ .paste :: a, b, v, by simp, by rw [flag_blanks]; simp [flag, h3], h4⟩
    | stop m =>
      obtain ⟨k, R, rfl, h2⟩ := flag_stop h
      obtain ⟨a, b, v, rfl, h3, h4⟩ := flag_split h2
      exact ⟨blanks k ++ .stop m :: a, b, v, by simp, by rw [flag_blanks]; simp [flag, h3], h4⟩

/-! ## The preprocessor's texts -/

/-- A token of the preprocessor, for the specification. -/
def _root_.safecc.Front.Tok.pp (t : Tok) : PTok := { kind := t.kind, s := t.s, line := t.line, fixed := t.fixed }

/-- A token with its flag. -/
def ft (t : Tok) : FElt := .tok t.pp t.sp

/-- An element of a text of the preprocessor. -/
def fe : Front.Elt → FElt
  | .tok t => ft t
  | .stop m => .stop m

/-- An element of a replacement list of the preprocessor. -/
def fl : El → FElt
  | .tok t => ft t
  | .pm sp => .pm sp
  | .paste => .paste

/-- A replacement list as a text. -/
def text : List Tok → Text
  | [] => []
  | t :: ts => (if t.sp then [.ws] else []) ++ .tok t.pp :: text ts

/-- A definition of the preprocessor, for the specification. -/
def _root_.safecc.Front.Macro.def (m : Macro) : Def :=
  match m.params with
  | none => .obj (text m.body)
  | some ps => .fn ps m.variadic (text m.body)

theorem flag_text (ts : List Tok) : flag false (text ts) = (ts.map ft, false) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases h : t.sp <;> simp [text, h, flag, ih, ft]

theorem stops_append (a b : Text) : stops (a ++ b) = stops a ++ stops b := by simp [stops]

theorem stops_blanks (k : Nat) : stops (blanks k) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show blanks (k + 1) = .ws :: blanks k from rfl]; simp [stops]

/-- The marks of a text with flags. -/
def fstops (x : List FElt) : List String := x.filterMap fun | .stop m => some m | _ => none

theorem fstops_flag (w : Bool) (T : Text) : fstops (flag w T).1 = stops T := by
  induction T generalizing w with
  | nil => rfl
  | cons a r ih => cases a <;> simp [flag, fstops, stops] <;> exact ih _

theorem fstops_length (ts : List Front.Elt) : (fstops (ts.map fe)).length = Front.Elt.stops ts := by
  induction ts with
  | nil => rfl
  | cons a r ih =>
    cases a <;> simp_all [fstops, Front.Elt.stops, fe, ft]

end safecc.Front.PP
