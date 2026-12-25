-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.If
import safecc.Front.PP.Lines
import safecc_tests.Macros

/-!
# The specification of `#if` and of line numbers, on examples

Goals about the specifications `safecc.Front.PP.Controls` (C17 §6.10.1p1 to p4) and
`safecc.Front.PP.FileIs` (§5.1.1.2p1(1) to (3), §6.10.4p2), as
`safecc_tests/Macros.lean` has them for macro replacement: what they give, that
they give nothing else, and what they give no meaning.
-/

namespace DirectiveTests

open safecc.Front safecc.Front.PP MacroTests

/-! ## The condition of `#if` (§6.10.1) -/

open safecc.C (DataModel)

/-- The condition `src` with the definitions `defs` is `b`, by the
specification, and not the other. -/
def Cond (dm : DataModel) (defs src : String) (b : Bool) : Prop :=
  ∃ env ts, envOf defs = some env ∧ toks src = some ts ∧ Controls .safecc dm (ctx env) (text ts) b ∧
    ∀ b', Controls .safecc dm (ctx env) (text ts) b' → b' = b

def condRuns (dm : DataModel) (defs src : String) (b : Bool) : Bool :=
  match envOf defs, toks src with
  | some env, some ts => match condValue dm env ts with
    | .ok b' => b == b'
    | .error _ => false
  | _, _ => false

theorem cond {dm : DataModel} {defs src : String} {b : Bool} (h : condRuns dm defs src b = true) :
    Cond dm defs src b := by
  unfold condRuns at h
  split at h
  · rename_i env ts he ht
    split at h
    · rename_i b' hb
      cases eq_of_beq h
      obtain ⟨h1, h2⟩ := condValue_sound hb
      exact ⟨env, ts, he, ht, h1, h2⟩
    · cases h
  · cases h

/-- The condition is an expression of the grammar, and the specification gives
it no value: the behaviour is undefined, or a constraint is violated. -/
def NoCond (dm : DataModel) (defs src : String) : Prop :=
  ∃ env ts, envOf defs = some env ∧ toks src = some ts ∧ ∀ b, ¬ Controls .safecc dm (ctx env) (text ts) b

def condFails (dm : DataModel) (defs src : String) : Bool :=
  match envOf defs, toks src with
  | some env, some ts =>
    match replaceDefined env ts with
    | .ok ts1 =>
      match expandAll env 300 ts1 with
      | .ok ts2 =>
        if ts2.any (·.isIdent "defined") then true
        else match ifTokens dm ts2 with
        | .ok ks =>
          match parseIf ks with
          | .ok e => match e.eval dm with | .error _ => true | .ok _ => false
          | .error _ => false
        | .error _ => true
      | .error _ => false
    | .error _ => false
  | _, _ => false

theorem noCond {dm : DataModel} {defs src : String} (h : condFails dm defs src = true) :
    NoCond dm defs src := by
  unfold condFails at h
  split at h
  · rename_i env ts he ht
    refine ⟨env, ts, he, ht, fun b hb => ?_⟩
    split at h
    · rename_i ts1 h1
      split at h
      · rename_i ts2 h2
        split at h
        · rename_i h3; exact controls_none h1 h2 (.inl h3) b hb
        · rename_i h3
          split at h
          · rename_i ks h4
            split at h
            · rename_i e h5
              obtain ⟨v, h6, -⟩ := (controls_iff h1 h2 (by simpa using h3) h4 h5).1 hb
              rw [h6] at h; cases h
            · cases h
          · rename_i e h4
            exact controls_none h1 h2 (.inr fun ks hk => by rw [h4] at hk; cases hk) b hb
      · cases h
    · cases h
  · cases h

abbrev lp64 : DataModel := .lp64

-- the examples of footnotes 170 and 171, and of §6.10.8.2: signed types have the
-- range of `intmax_t`
example : Cond lp64 "" "0x80000000 > 0 && -0x80000000 < 0" true := cond (by by_kernel)
example : Cond lp64 "" "'z' - 'a' == 25" true := cond (by by_kernel)
example : Cond lp64 "" "9223372036854775807 > 0 && 0x8000000000000000 > 0 && -1 < 0" true := cond (by by_kernel)
-- §6.3.1.8: with an unsigned operand the comparison is one of `uintmax_t`; `0u`
-- decides the type of the whole, though it is not evaluated (§6.5.15p5)
example : Cond lp64 "" "-1 < 0u" false := cond (by by_kernel)
example : Cond lp64 "" "(1 ? -1 : 0u) > 0" true := cond (by by_kernel)
example : Cond lp64 "" "~0u == 18446744073709551615u && 0u - 1 > 0" true := cond (by by_kernel)
-- §6.10.1p1, p4: `defined`, and identifiers that are left, keywords too
example : Cond lp64 "#define X\n#define Y(a) a\n" "defined X && defined ( Y ) && !defined Z && defined __LINE__" true :=
  cond (by by_kernel)
example : Cond lp64 "#define X Z\n#define f(a) (a + 1)\n" "X == 0 && int == 0 && f(2) == 3" true := cond (by by_kernel)
-- §6.10.1p4: a `defined` that replacement makes, §6.10.1p1: another form
example : NoCond lp64 "#define D defined\n" "D X" := noCond (by by_kernel)
example (o : Text) : ¬ Defineds (one "f" [] []) [.tok (nm "defined"), .tok (nu "3")] o := by
  intro h
  generalize hT : [Elt.tok (nm "defined"), .tok (nu "3")] = T at h
  cases h with
  | nil => cases hT
  | skip h _ => cases hT; exact h _ rfl ⟨rfl, rfl⟩
  | name _ hb hx _ =>
    simp only [List.cons_append, List.cons.injEq] at hT
    obtain ⟨-, h1, -⟩ := blank_split (b := []) hT.2 (by simp [Blank]) hb rfl rfl
    cases h1; cases hx
  | paren _ ha hl =>
    simp only [List.cons_append, List.append_assoc, List.cons.injEq] at hT
    obtain ⟨-, h1, -⟩ := blank_split (b := []) hT.2 (by simp [Blank]) ha rfl rfl
    cases h1; exact absurd hl (by decide)

/-- `#define D defined` -/
def madeDefined : Ctx where
  macros n := if n = "D" then some (.obj [.tok (nm "defined")]) else none
  file := ""
  number _ := ""

-- the first of the two from the rules alone, for `D` in the place of `D X`: the
-- text after replacement is `defined`, which `Controls` does not allow
example (b : Bool) : ¬ Controls .safecc lp64 madeDefined [.tok (nm "D")] b := by
  intro h
  cases h with
  | mk h1 h2 h3 =>
    cases defineds_unique h1 (.skip (fun t h => by cases h; exact fun h => absurd h.2 (by decide)) .nil)
    have hr := repl_unique h2 (.obj (body := [.tok (nm "defined")]) (els := [.tok (nm "defined")])
      ⟨rfl, rfl, by decide, by decide, rfl⟩ (by decide)
      (.other (fun _ => rfl) (by simp) (no_hash (by decide)).2 .nil) (.done (by simp))
      (.keep (fun _ h => by have := h.2.2.2.2; simp [nm, madeDefined] at this) (fun _ _ => by decide) (.stop .nil)))
    subst hr
    exact h3 _ (List.mem_singleton_self _) ⟨rfl, rfl⟩
-- §6.6p6, §6.10.1p2: no floating constant, string literal or other character, also
-- where it is not evaluated; and no constant without a type (§6.4.4p2)
example : NoCond lp64 "" "1.0" := noCond (by by_kernel)
example : NoCond lp64 "" "1 || \"a\"" := noCond (by by_kernel)
example : NoCond lp64 "" "1 || @" := noCond (by by_kernel)
example : NoCond lp64 "" "9223372036854775808" := noCond (by by_kernel)
example : NoCond lp64 "" "u'\\xfffff'" := noCond (by by_kernel)

/-- The largest `intmax_t` and the least. -/
def lim : String := "#define MAX 9223372036854775807\n#define MIN (-MAX - 1)\n"

-- §6.5p5, §6.5.5p6: overflow
example : NoCond lp64 lim "MAX + 1" := noCond (by by_kernel)
example : NoCond lp64 lim "MIN - 1" := noCond (by by_kernel)
example : NoCond lp64 lim "MAX * 2" := noCond (by by_kernel)
example : NoCond lp64 lim "-MIN" := noCond (by by_kernel)
example : NoCond lp64 lim "MIN / -1" := noCond (by by_kernel)
example : NoCond lp64 lim "MIN % -1" := noCond (by by_kernel)
example : Cond lp64 lim "MAX + 1u == 0x8000000000000000 && -7 / 2 == -3 && -7 % 2 == -1" true := cond (by by_kernel)
-- §6.5.5p5: division by zero
example : NoCond lp64 "" "1 / 0" := noCond (by by_kernel)
example : NoCond lp64 "" "1 % 0u" := noCond (by by_kernel)
-- §6.5.7p3: a shift by a negative or too large count, p4: of a negative number,
-- or one that overflows, to the left
example : NoCond lp64 "" "1 << 64" := noCond (by by_kernel)
example : NoCond lp64 "" "1 >> 64" := noCond (by by_kernel)
example : NoCond lp64 "" "1 << -1" := noCond (by by_kernel)
example : NoCond lp64 "" "-1 << 1" := noCond (by by_kernel)
example : NoCond lp64 "" "1 << 63" := noCond (by by_kernel)
example : Cond lp64 "" "1u << 63 == 0x8000000000000000 && 1 << 62 > 0" true := cond (by by_kernel)
-- §6.5.7p5: `>>` of a negative number, the implementation's choice
example : Cond lp64 "" "-1 >> 1 == -1 && -5 >> 1 == -3" true := cond (by by_kernel)
-- §6.6p3: a comma operator that is evaluated
example : NoCond lp64 "" "(1, 2)" := noCond (by by_kernel)
-- the same in operands that are not evaluated: they do no harm
example : Cond lp64 lim "0 && MAX + 1" false := cond (by by_kernel)
example : Cond lp64 lim "1 || (-MIN, MIN / -1, 1 / 0)" true := cond (by by_kernel)
example : Cond lp64 "" "1 ? 2 : 1 << 64" true := cond (by by_kernel)
-- the same from the rules alone: `0 && 1 / 0`
example : IfVal lp64 (.node .logicalAndExpression [.leaf (.int 0 .int), p "&&",
    .node .multiplicativeExpression [.leaf (.int 1 .int), p "/", .leaf (.int 0 .int)]]) 0 .intmax :=
  .andFalse .int (.arith (o := .div) rfl .int .int)
-- §6.5.15p2: the third operand takes the rest, §6.5.6p1: from the left
example : Cond lp64 "" "1 ? 0 : 0 ? 1 : 1" false := cond (by by_kernel)
example : Cond lp64 "" "10 - 4 - 3 == 3 && 2 + 3 * 4 == 14 && (1 | 2 ^ 2 & 0) == 3" true := cond (by by_kernel)

/-! ## Lines (§5.1.1.2p1(1) to (3), §6.10.4p2) -/

/-- The tokens of a line with their numbers, and the number of the line after it. -/
def shown (l : SLine) : List (String × Nat) × Nat :=
  (l.text.filterMap fun | .tok t => some (t.s, t.line) | _ => none, l.next)

/-- The file `src` has the lines `ls`, by the specification, and no others. -/
def Has (src : String) (ls : List (List (String × Nat) × Nat)) : Prop :=
  ∃ sls, FileIs src.toList sls ∧ sls.map shown = ls ∧ ∀ sls', FileIs src.toList sls' → sls' = sls

def linesRun (src : String) (ls : List (List (String × Nat) × Nat)) : Bool :=
  match fileLines src with
  | .ok l => l.map (fun l => (l.toks.map fun t => (t.s, t.line), l.next)) == ls
  | .error _ => false

theorem shown_eq {s : SLine} {l : Line} (h : SameLine s l) :
    shown s = (l.toks.map fun t => (t.s, t.line), l.next) := by
  obtain ⟨-, h1, e, h2⟩ := h
  have key : ∀ (T : Text) (w : Bool), (T.filterMap fun | .tok t => some (t.s, t.line) | _ => none) =
      (flag w T).1.filterMap fun | .tok t _ => some (t.s, t.line) | _ => none := by
    intro T
    induction T with
    | nil => intro w; rfl
    | cons a r ih =>
      intro w
      cases a with
      | ws => exact ih true
      | tok t => exact congrArg ((t.s, t.line) :: ·) (ih false)
      | stop m => exact ih w
      | pm => exact ih false
      | paste => exact ih false
  simp only [shown, h1]
  rw [key s.text true, h2, List.filterMap_map]
  congr 1
  induction l.toks with
  | nil => rfl
  | cons t ts ih => exact congrArg ((t.s, t.line) :: ·) ih

theorem has {src : String} {ls : List (List (String × Nat) × Nat)} (h : linesRun src ls = true) : Has src ls := by
  unfold linesRun at h
  split at h
  · rename_i l hl
    obtain ⟨sls, h1, h2⟩ := fileLines_sound hl
    refine ⟨sls, h1, ?_, fun sls' h' => fileIs_unique h' h1⟩
    rw [← eq_of_beq h]
    clear h hl h1
    induction h2 with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons, shown_eq h, ih]
  · cases h

-- a token that a line splice cuts is on the line of its first character, the
-- tokens after the splice on the line where they stand; the next line is the one
-- after the new-line that ends this one
example : Has "a\\\nb c\nd\n" [([("ab", 1), ("c", 2)], 3), ([("d", 3)], 4)] := has (by by_kernel)
example : Has "\\\n\\\na\\\n\n__LI\\\nNE__\n" [([("a", 3)], 5), ([("__LINE__", 5)], 7)] := has (by by_kernel)
-- the same with the trigraph of the backslash (§5.2.1.1), and `\r\n` for a new-line
example : Has "a??/\nb c\n" [([("ab", 1), ("c", 2)], 3)] := has (by by_kernel)
example : Has "a\r\nb\\\r\nc\r\n" [([("a", 1)], 2), ([("bc", 2)], 4)] := has (by by_kernel)
-- a comment over several lines ends no line; it is no part of a token
example : Has "a/*\n\n*/b\nc\n" [([("a", 1), ("b", 3)], 4), ([("c", 4)], 5)] := has (by by_kernel)
-- a splice in the marks of a comment, and in a `//` comment
example : Has "/\\\n* x *\\\n/ a\n" [([("a", 3)], 4)] := has (by by_kernel)
example : Has "a // x\\\ny\nb\n" [([("a", 1)], 3), ([("b", 3)], 4)] := has (by by_kernel)
-- a splice in a string literal is before phase 3, a comment mark in one is none
example : Has "\"a\\\nb/*\" c\n" [([("\"ab/*\"", 1), ("c", 2)], 3)] := has (by by_kernel)
-- an empty file, and empty lines
example : Has "" [] := has (by by_kernel)
example : Has "\n\na\n" [([], 2), ([], 3), ([("a", 3)], 4)] := has (by by_kernel)

/-- §5.1.1.2p1(2): a file that is not empty ends in a new-line, without a
backslash before it. -/
example (ls : List SLine) : ¬ FileIs ['a'] ls := by
  rintro ⟨h | h | ⟨a, c, h, -⟩, -⟩
  · cases h
  · exact absurd h (by decide)
  · have := congrArg List.length h
    simp [trigraphs] at this

example (ls : List SLine) : ¬ FileIs ['a', '\\', '\n'] ls := by
  rintro ⟨h | h | ⟨a, c, h, hc⟩, -⟩
  · cases h
  · exact absurd h (by decide)
  · rw [show trigraphs ['a', '\\', '\n'] = ['a'] ++ ['\\', '\n'] by decide] at h
    have := (List.append_inj' h rfl).2
    simp only [List.cons.injEq, and_true] at this
    exact hc this.symm

/-- §6.4p3: an unmatched quote. -/
example (is : List Item) : ¬ Lexes ['\'', '\n'] is := by
  intro h
  generalize hT : ['\'', '\n'] = T at h
  cases h with
  | nil => cases hT
  | nl => cases hT
  | space h => cases hT; cases h
  | block => cases hT
  | line => cases hT
  | @tok k q cs _ _ hc h1 h2 _ _ =>
    match q, hT with
    | [], _ => rw [show classify [] = none by decide] at hc; cases hc
    | [_], hT => cases hT; exact h1 rfl
    | [_, _], hT => cases hT; rw [show classify _ = none by decide] at hc; cases hc
    | _ :: _ :: _ :: _, hT => simp at hT

end DirectiveTests
