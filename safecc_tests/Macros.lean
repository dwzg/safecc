-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Elab.Tactic
import safecc.Front.PP.Sound

/-!
# The specification of macro replacement, on the examples of the standard

`safecc.Front.PP.Repl` says what macro replacement is. That it is what C17
§6.10.3 means is a matter of reading both, and no theorem; so here it is held
against the examples of the standard (§6.10.3.3p4, §6.10.3.4p4, §6.10.3.5) and
against the sentences of §6.10.3 that they do not touch. The goals are about the
specification: `Gives` says that it has the result, and no other one.

The last part shows what the choices of the translator (`Choices`) are.
-/

namespace MacroTests

open safecc.Front safecc.Front.PP

/-- The tokens of a source text of lines without directives. -/
def toks (src : String) : Option (List Tok) :=
  match fileLines (src ++ "\n") with
  | .ok ls => some (ls.map (·.toks)).flatten
  | .error _ => none

/-- The definitions of a text of `#define` lines. -/
def envOf (defs : String) : Option Env :=
  match fileLines defs with
  | .ok ls => (ls.mapM fun l => (parseDefine (l.toks.drop 2)).toOption).map fun ms =>
      { macros := ms, file := "main.c", lineDelta := 0 }
  | .error _ => none

/-- The classes and spellings of the tokens of a text. -/
def spelled (ts : Text) : List (Kind × String) :=
  ts.filterMap fun | .tok t => some (t.kind, t.s) | _ => none

/-- With the choices `χ` and the definitions `defs`, macro replacement of `src`
gives `out`, by the specification, and nothing else. -/
def Gives (χ : Choices) (defs src out : String) : Prop :=
  ∃ env ts us O, envOf defs = some env ∧ toks src = some ts ∧ toks out = some us ∧
    Repl χ (ctx env) [] (text ts) O ∧ spelled O = us.map (fun t => (t.kind, t.s)) ∧
    ∀ O', Repl χ (ctx env) [] (text ts) O' → O' = O

/-- What the preprocessor gives. -/
def runs (defs src out : String) : Bool :=
  match envOf defs, toks src, toks out with
  | some env, some ts, some us =>
    match expandAll env 300 ts with
    | .ok o => o.map (fun t => (t.kind, t.s)) == us.map fun t => (t.kind, t.s)
    | .error _ => false
  | _, _, _ => false

theorem spelled_flag (w : Bool) (T : Text) : spelled T =
    (flag w T).1.filterMap fun | .tok t _ => some (t.kind, t.s) | _ => none := by
  induction T generalizing w with
  | nil => rfl
  | cons a r ih =>
    cases a with
    | ws => exact ih true
    | tok t => exact congrArg ((t.kind, t.s) :: ·) (ih false)
    | stop m => exact ih w
    | pm => exact ih false
    | paste => exact ih false

/-- The preprocessor finds the result, and it is that of the specification. -/
theorem gives {defs src out : String} (h : runs defs src out = true) : Gives .safecc defs src out := by
  unfold runs at h
  split at h
  · rename_i env ts us he ht hu
    split at h
    · rename_i o ho
      obtain ⟨O, e, h1, h2, h3⟩ := expandAll_sound ho
      refine ⟨env, ts, us, O, he, ht, hu, h1, ?_, h3⟩
      rw [spelled_flag false, h2, ← eq_of_beq h, List.filterMap_map]
      clear h h1 h2 h3 ho ht
      induction o with
      | nil => rfl
      | cons t o ih => exact congrArg ((t.kind, t.s) :: ·) ih
    · cases h
  · cases h

open Lean Elab Tactic in
/-- Closes `b = true` if the kernel evaluates `b` to `true`. As `decide +kernel`,
but where `b` is false that evaluates it again outside the kernel for its
message, and takes all memory. -/
elab "by_kernel" : tactic => do
  (← getMainGoal).assign (← Meta.mkEqRefl (mkConst ``true))


/-! ## The examples of the standard -/

/-- §6.10.3.5p5, EXAMPLE 3: rescanning, and names that are not replaced again.
In `t(t(g)(0) + t)(1)` the last `t` of the argument stays, although it stands
before a `(` when the outer `t` is rescanned: it was "no longer available". -/
def defs3 : String := "\
#define x 2
#define f(a) f(x * (a))
#define g f
#define z z[0]
#define h g(~
#define m(a) a(w)
#define w 0,1
#define t(a) a
#define p() int
#define q(x) x
#define r(x,y) x ## y
#define str(x) # x
"

example : Gives .safecc defs3 "\
f(y+1) + f(f(z)) % t(t(g)(0) + t)(1);
g(x+(3,4)-w) | h 5) & m
(f)^m(m);
p() i[q()] = { q(1), r(2,3), r(4,), r(,5), r(,) };
char c[2][6] = { str(hello), str() };" "\
f(2 * (y+1)) + f(2 * (f(2 * (z[0])))) % f(2 * (0)) + t(1);
f(2 * (2+(3,4)-0,1)) | f(2 * (~ 5)) & f(2 * (0,1))^m(0,1);
int i[] = { 1, 23, 4, 5, };
char c[2][6] = { \"hello\", \"\" };" := gives (by by_kernel)

/-- §6.10.3.5p6, EXAMPLE 4: strings and concatenation. -/
def defs4 : String := "\
#define str(s) # s
#define xstr(s) str(s)
#define debug(s, t) printf(\"x\" # s \"= %d, x\" # t \"= %s\", \\
 x ## s, x ## t)
#define INCFILE(n) vers ## n
#define glue(a, b) a ## b
#define xglue(a, b) glue(a, b)
#define HIGHLOW \"hello\"
#define LOW LOW \", world\"
"

-- the operand of `#include` in the example stands on a line of its own here
example : Gives .safecc defs4 "\
debug(1, 2);
fputs(str(strncmp(\"abc\\0d\", \"abc\", '\\4') // this goes away
 == 0) str(: @\\n), s);
xstr(INCFILE(2).h)
glue(HIGH, LOW);
xglue(HIGH, LOW)" "\
printf(\"x\" \"1\" \"= %d, x\" \"2\" \"= %s\", x1, x2);
fputs(\"strncmp(\\\"abc\\\\0d\\\", \\\"abc\\\", '\\\\4') == 0\" \": @\\n\", s);
\"vers2.h\"
\"hello\";
\"hello\" \", world\"" := gives (by by_kernel)

/-- §6.10.3.5p7, EXAMPLE 5: placemarkers. -/
example : Gives .safecc "#define t(x,y,z) x ## y ## z\n"
    "int j[] = { t(1,2,3), t(,4,5), t(6,,7), t(8,9,), t(10,,), t(,11,), t(,,12), t(,,) };"
    "int j[] = { 123, 45, 67, 89, 10, 11, 12, };" := gives (by by_kernel)

/-- §6.10.3.5p9, EXAMPLE 7: variable arguments. -/
def defs7 : String := "\
#define debug(...) fprintf(stderr, __VA_ARGS__)
#define showlist(...) puts(#__VA_ARGS__)
#define report(test, ...) ((test)?puts(#test):\\
 printf(__VA_ARGS__))
"

example : Gives .safecc defs7 "\
debug(\"Flag\");
debug(\"X = %d\\n\", x);
showlist(The first, second, and third items.);
report(x>y, \"x is %d but y is %d\", x, y);" "\
fprintf(stderr, \"Flag\");
fprintf(stderr, \"X = %d\\n\", x);
puts(\"The first, second, and third items.\");
((x>y)?puts(\"x>y\"): printf(\"x is %d but y is %d\", x, y));" := gives (by by_kernel)

/-- §6.10.3.3p4, EXAMPLE: a `##` that `##` makes is no operator. -/
example : Gives .safecc "\
#define hash_hash # ## #
#define mkstr(a) # a
#define in_between(a) mkstr(a)
#define join(c, d) in_between(c hash_hash d)
" "char p[] = join(x, y);" "char p[] = \"x ## y\";" := gives (by by_kernel)

/-! ## Sentences of §6.10.3 -/

-- §6.10.3.4p2: a name that is not replaced in an argument is not replaced
-- later either, though the outer macro has nothing to do with it
example : Gives .safecc "#define s(a) a\n#define t(a) a\n" "s(t(t)(1))" "t(1)" := gives (by by_kernel)
-- each of two macros that name one another is replaced until it meets itself
example : Gives .safecc "#define a b c\n#define b a d\n" "a b" "a d c b c d" := gives (by by_kernel)
-- §6.10.3.4p1: the rest of the file is rescanned along
example : Gives .safecc "#define e(x) x\n#define d e\n" "d(1) d (d(2)) d" "1 2 e" := gives (by by_kernel)
-- §6.10.3.1p1: the operands of `#` and `##` are not replaced
example : Gives .safecc "#define one 1\n#define c(a) #a a##_ a\n" "c(one)" "\"one\" one_ 1" :=
  gives (by by_kernel)
-- §6.10.3.2p2: white space between the tokens is one space
example : Gives .safecc "#define str(a) #a\n" "str(  a  +/**/b\n c )" "\"a + b c\"" :=
  gives (by by_kernel)
-- §6.10.3p11: commas in parentheses do not separate arguments
example : Gives .safecc "#define fst(a, b) a\n" "fst((1, 2), (3))" "(1, 2)" := gives (by by_kernel)
-- §6.4.6p3: the other spellings of the operators
example : Gives .safecc "%:define c(a, b) a %:%: b %:a\n" "c(1, 2)" "12 \"1\"" := gives (by by_kernel)
-- a line, and the name of the file (§6.10.8.1)
example : Gives .safecc "#define f(a) a __LINE__\n" "\nf(__LINE__\n)\n__FILE__" "2 2 \"main.c\"" :=
  gives (by by_kernel)

/-! ## The choices of the translator -/

/-- §6.10.3.4p4, EXAMPLE: with `#define f(a) a*g` and `#define g(a) f(a)` it is
unspecified whether `f(2)(9)` becomes `2*9*g` or `2*f(9)`. safecc makes the
first of it. -/
example : Gives .safecc "#define f(a) a*g\n#define g(a) f(a)\n" "f(2)(9)" "2*9*g" :=
  gives (by by_kernel)

/-- As safecc, but an invocation is nested in the replacement whose end it
reaches over. -/
def nesting : Choices := { Choices.safecc with nested := fun _ _ _ => true }

def nm (s : String) : PTok := { kind := .ident, s }
def pu (s : String) : PTok := { kind := .punct, s }
def nu (s : String) : PTok := { kind := .ppNumber, s }

/-- The definitions of that example. -/
def defs44 : Ctx where
  macros n :=
    if n = "f" then some (.fn ["a"] false [.tok (nm "a"), .tok (pu "*"), .tok (nm "g")])
    else if n = "g" then some (.fn ["a"] false [.tok (nm "f"), .tok (pu "("), .tok (nm "a"), .tok (pu ")")])
    else none
  file := ""
  number _ := ""

theorem keep {χ : Choices} {Γ : Ctx} {A : List String} {t : PTok} {ts out : Text} (ht : t.kind ≠ .ident)
    (h : Repl χ Γ A ts out) : Repl χ Γ A (.tok t :: ts) (.tok t :: out) :=
  .keep (fun _ hd => ht hd.1) (fun h => absurd h ht) h

theorem no_hash {t : PTok} (h : t.kind = .ident ∨ t.s = "*" ∨ t.s = "(" ∨ t.s = ")") :
    ¬ t.IsHash ∧ ¬ t.IsPaste := by
  simp only [PTok.IsHash, PTok.IsPaste, PTok.Is]
  rcases h with h | h | h | h <;> simp [h]

theorem no_paste {t : PTok} {ts : Text} (ht : ¬ t.IsPaste) : ¬ BeforePaste (.tok t :: ts) := by
  rintro ⟨b, u, r, h, hb, hu⟩
  obtain ⟨-, h, -⟩ := blank_split (b := []) h (by simp [Blank]) hb rfl rfl
  cases h; exact ht hu

theorem not_after (ts : Text) {t : PTok} (ht : ¬ t.IsPaste) : ¬ AfterPaste (ts ++ [.tok t]) :=
  fun h => ht ((afterPaste_tok _ _).1 h)

/-- With nested invocations it becomes the second, `2*f(9)`: there, `f` meets the
replacement of `f`. -/
example : Repl nesting defs44 [] [.tok (nm "f"), .tok (pu "("), .tok (nu "2"), .tok (pu ")"),
      .tok (pu "("), .tok (nu "9"), .tok (pu ")")]
    [.tok (nu "2"), .tok (pu "*"), .tok { nm "f" with fixed := true }, .tok (pu "("), .tok (nu "9"),
      .tok (pu ")")] := by
  refine .call (b := []) (inner := [.tok (nu "2")]) (after := [.tok (pu "("), .tok (nu "9"), .tok (pu ")")])
    (args := [[.tok (nu "2")]]) (els := [.tok (nu "2"), .tok (pu "*"), .tok (nm "g")])
    (body := [.tok (nm "a"), .tok (pu "*"), .tok (nm "g")]) (ps := ["a"]) (va := false)
    ⟨rfl, rfl, by decide, by decide, rfl⟩ (by decide)
    (by simp [Blank]) (by decide) (by decide)
    (.some (by simp) .one (fun a ha => by
      rw [List.mem_singleton.1 ha]; exact balanced_of_depth (by decide)) (by decide))
    (.param (arg := [.tok (nu "2")]) (arg' := [.tok (nu "2")]) rfl rfl rfl (by simp [AfterPaste])
      (no_paste (no_hash (by decide)).2) (keep (by decide) .nil)
      (.other (by decide) (fun _ => (no_hash (by decide)).1) (no_hash (by decide)).2
        (.other (fun _ => rfl) (fun _ => (no_hash (by decide)).1) (no_hash (by decide)).2 .nil)))
    (.done (by simp)) ?_
  refine keep (by decide) (keep (by decide) ?_)
  refine .call (b := [.stop "f"]) (inner := [.tok (nu "9")]) (after := [])
    (args := [[.tok (nu "9")]]) (els := [.tok (nm "f"), .tok (pu "("), .tok (nu "9"), .tok (pu ")")])
    (body := [.tok (nm "f"), .tok (pu "("), .tok (nm "a"), .tok (pu ")")]) (ps := ["a"]) (va := false)
    ⟨rfl, rfl, by decide, by decide, rfl⟩ (by decide)
    (by simp [Blank, Elt.isBlank]) (by decide) (by decide)
    (.some (by simp) .one (fun a ha => by
      rw [List.mem_singleton.1 ha]; exact balanced_of_depth (by decide)) (by decide))
    (.other (fun _ => rfl) (fun _ => (no_hash (by decide)).1) (no_hash (by decide)).2
      (.other (by decide) (fun _ => (no_hash (by decide)).1) (no_hash (by decide)).2
        (.param (arg := [.tok (nu "9")]) (arg' := [.tok (nu "9")]) rfl rfl rfl
          (not_after _ (no_hash (by decide)).2) (no_paste (no_hash (by decide)).2) (keep (by decide) .nil)
          (.other (by decide) (fun _ => (no_hash (by decide)).1) (no_hash (by decide)).2 .nil))))
    (.done (by simp)) ?_
  exact .self (d := .fn ["a"] false [.tok (nm "a"), .tok (pu "*"), .tok (nm "g")])
    ⟨rfl, rfl, by decide, by decide, rfl⟩ (by decide)
    (keep (by decide) (keep (by decide) (keep (by decide) (.stop (.stop .nil)))))

/-- §6.10.3.4p2 for the replacement of an argument: with `#define f g(f)` and
`#define g(a) a`, the `f` in the argument of `g` stands in the replacement of
`f`, though not in the text of the argument. It becomes `f`, for good. -/
example : Repl .safecc { macros := fun n =>
      if n = "f" then some (.obj [.tok (nm "g"), .tok (pu "("), .tok (nm "f"), .tok (pu ")")])
      else if n = "g" then some (.fn ["a"] false [.tok (nm "a")]) else none, file := "", number := fun _ => "" }
    [] [.tok (nm "f")] [.tok { nm "f" with fixed := true }] := by
  refine .obj (els := [.tok (nm "g"), .tok (pu "("), .tok (nm "f"), .tok (pu ")")])
    (body := [.tok (nm "g"), .tok (pu "("), .tok (nm "f"), .tok (pu ")")]) ⟨rfl, rfl, by decide, by decide, rfl⟩
    (by decide)
    (.other (fun _ => rfl) (by simp) (no_hash (by decide)).2
      (.other (by decide) (by simp) (no_hash (by decide)).2
        (.other (fun _ => rfl) (by simp) (no_hash (by decide)).2
          (.other (by decide) (by simp) (no_hash (by decide)).2 .nil))))
    (.done (by simp)) ?_
  refine .call (b := []) (inner := [.tok (nm "f")]) (after := [.stop "f"]) (args := [[.tok (nm "f")]])
    (els := [.tok { nm "f" with fixed := true }]) (body := [.tok (nm "a")]) (ps := ["a"]) (va := false)
    ⟨rfl, rfl, by decide, by decide, rfl⟩ (by decide) (by simp [Blank]) (by decide) (by decide)
    (.some (by simp) .one (fun a ha => by
      rw [List.mem_singleton.1 ha]; exact balanced_of_depth (by decide)) (by decide))
    (.param (arg := [.tok (nm "f")]) (arg' := [.tok { nm "f" with fixed := true }]) (out := []) rfl rfl rfl
      (by simp [AfterPaste]) (by simp [BeforePaste])
      (.self (d := .obj _) ⟨rfl, rfl, by decide, by decide, rfl⟩ (by decide) .nil) .nil)
    (.done (by simp)) ?_
  exact .keep (fun _ h => by cases h.2.1) (fun _ h => by cases h) (.stop (.stop .nil))

/-- §6.10.3.3p3: "The order of evaluation of `##` operators is unspecified."
safecc performs `1 ## e ## +` from the left, and gets a number. -/
example : Gives .safecc "#define p(a, b, c) a ## b ## c\n" "p(1, e, +)" "1e+" := gives (by by_kernel)

/-- As safecc, but the last `##` of a list is performed first. -/
def fromRight : Choices := { Choices.safecc with paste := fun ts => ts.count .paste - 1 }

/-- From the right there is no result, as `e+` is no token: the behaviour is
undefined. -/
example (out : Text) : ¬ Pastes fromRight [.tok (nu "1"), .paste, .tok (nm "e"), .paste, .tok (pu "+")] out := by
  intro h
  generalize hT : [Elt.tok (nu "1"), .paste, .tok (nm "e"), .paste, .tok (pu "+")] = T at h
  cases h with
  | done h => exact h (by rw [← hT]; simp)
  | @step l r b b' _ x y z hb hb' hP hc _ =>
    obtain ⟨⟨hx, hxp⟩, hy, -⟩ := pasted_ne hP
    rw [← hT] at hc
    obtain ⟨h1, h2⟩ := count_split (X := [.tok (nu "1"), .paste, .tok (nm "e")]) (Y := [.tok (pu "+")])
      (X' := l ++ x :: b) (Y' := b' ++ y :: r) (by simpa using hT) (by
        rw [List.count_append, List.count_cons_of_ne hxp, blank_count hb, hc]; decide)
    obtain ⟨-, rfl, -⟩ := blank_split_end (X := [.tok (nu "1"), .paste]) (b := []) h1 (by simp [Blank]) hb rfl hx
    obtain ⟨-, rfl, -⟩ := blank_split (b := []) h2 (by simp [Blank]) hb' rfl hy
    cases hP with
    | tok h _ => rw [show classify _ = none by decide] at h; cases h

/-! ## What has no result

Where the behaviour is undefined or a constraint is violated, the specification
must have no result either. No theorem about the preprocessor shows this, as it
rejects these programs itself. -/

/-- An invocation is replaced in no other way than as one. -/
theorem call_only {Γ : Ctx} {χ : Choices} {t l r : PTok} {ps : List String} {va : Bool}
    {body inner after O : Text} (hn : Names Γ t (.fn ps va body)) (hl : l.Is "(") (hr : r.Is ")")
    (hd : depth true 0 inner = some 0) (hs : stops (inner ++ after) = [])
    (h : Repl χ Γ [] (.tok t :: .tok l :: (inner ++ .tok r :: after)) O) :
    ∃ args els res, Args ps va inner args ∧
      Subst χ Γ true (params ps va) (around [] args) [] body els ∧ Pastes χ els res := by
  have hs' : stops (.tok l :: (inner ++ .tok r :: after)) = [] := by
    rw [stops_append] at hs
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 hs
    show stops (inner ++ .tok r :: after) = []
    rw [stops_append, h1]; exact h2
  rcases repl_tok_inv h with ⟨h4, -⟩ | ⟨-, -, h4, -⟩ | ⟨-, -, h4, -⟩ | ⟨d', h4, ⟨h5, -⟩ | ⟨-, h6⟩⟩
  · exact absurd hn (h4 _)
  · exact absurd h4 hn.2.2.1
  · exact absurd h4 hn.2.2.2.1
  · rw [hs'] at h5; cases h5
  cases names_inj hn h4
  rcases h6 with ⟨_, _, _, -, h', -⟩ | ⟨_, _, _, h', -⟩ |
    ⟨_, _, _, b, l', inner', r', after', els, res, args, h', h7, hb, hl', hr', ha, hsub, hp, -⟩
  · exact absurd ⟨[], l, _, rfl, by simp [Blank], hl⟩ h'
  · cases h'
  · cases h'
    obtain ⟨-, -, h8⟩ := blank_split (b := []) (b' := b) (X' := inner' ++ .tok r' :: after')
      (e' := .tok l') (by simpa using h7) (by simp [Blank]) hb rfl rfl
    obtain ⟨rfl, -, rfl⟩ := depth_split h8 hd (args_depth ha) (.inl hr) (.inl hr')
    rw [stops_append] at hs
    rw [(List.append_eq_nil_iff.1 hs).2] at hsub
    exact ⟨args, els, res, ha, hsub, hp⟩

def one (n : String) (ps : List String) (body : Text) : Ctx where
  macros m := if m = n then some (.fn ps false body) else none
  file := ""
  number _ := ""

/-- §6.10.3p4: as many arguments as parameters. -/
example (O : Text) : ¬ Repl .safecc (one "f" ["a"] []) [] [.tok (nm "f"), .tok (pu "("), .tok (nu "1"),
    .tok (pu ","), .tok (nu "2"), .tok (pu ")")] O := by
  intro h
  obtain ⟨args, -, -, ha, -⟩ := call_only (inner := [.tok (nu "1"), .tok (pu ","), .tok (nu "2")])
    (after := []) ⟨rfl, rfl, by decide, by decide, rfl⟩ (by decide) (by decide) (by decide) rfl h
  cases ha with
  | some _ hj hb hl =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hl
    have hx := depth_of_balanced (hb _ (List.mem_singleton_self _))
    generalize hi : [Elt.tok (nu "1"), .tok (pu ","), .tok (nu "2")] = i at hj
    cases hj with
    | one => rw [← hi] at hx; exact absurd hx (by decide)
    | cons _ hj => cases hj

/-- And none for a macro without parameters. -/
example (O : Text) : ¬ Repl .safecc (one "f" [] []) [] [.tok (nm "f"), .tok (pu "("), .tok (nu "1"),
    .tok (pu ")")] O := by
  intro h
  obtain ⟨args, -, -, ha, -⟩ := call_only (inner := [.tok (nu "1")])
    (after := []) ⟨rfl, rfl, by decide, by decide, rfl⟩ (by decide) (by decide) (by decide) rfl h
  cases ha with
  | none hb => exact absurd (hb _ (List.mem_singleton_self _)) (by decide)
  | some hn => exact absurd rfl hn

/-- §6.10.3p4: "there shall exist a `)`". -/
example (O : Text) : ¬ Repl .safecc (one "f" ["a"] []) [] [.tok (nm "f"), .tok (pu "("), .tok (nu "1")] O := by
  intro h
  rcases repl_tok_inv h with ⟨h4, -⟩ | ⟨-, -, h4, -⟩ | ⟨-, -, h4, -⟩ | ⟨d', h4, ⟨h5, -⟩ | ⟨-, h6⟩⟩
  · exact h4 _ ⟨rfl, rfl, by decide, by decide, rfl⟩
  · exact absurd h4 (by decide)
  · exact absurd h4 (by decide)
  · exact absurd h5 (by decide)
  rcases h6 with ⟨_, _, _, -, h', -⟩ | ⟨_, _, _, h', -⟩ |
    ⟨_, _, _, b, l', inner', r', after', els, res, args, -, h7, hb, hl', hr', -⟩
  · exact absurd ⟨[], pu "(", _, rfl, by simp [Blank], by decide⟩ h'
  · have := h4.2.2.2.2; rw [h'] at this; cases this
  · obtain ⟨-, -, h8⟩ := blank_split (b := []) (b' := b) (X' := inner' ++ .tok r' :: after')
      (e' := .tok l') (by simpa using h7) (by simp [Blank]) hb rfl rfl
    cases inner' with
    | nil => cases h8; exact absurd hr' (by decide)
    | cons a i => simp at h8

/-- What `##` has to make of two tokens. -/
theorem paste_two {χ : Choices} {a b : PTok} {out : Text} (h : Pastes χ [.tok a, .paste, .tok b] out) :
    ∃ z, Pasted (.tok a) (.tok b) z := by
  generalize hT : [Elt.tok a, .paste, .tok b] = T at h
  cases h with
  | done h => exact absurd (by rw [← hT]; simp) h
  | @step l r b1 b' _ x y z hb hb' hP _ _ =>
    obtain ⟨⟨hx, hxp⟩, hy, -⟩ := pasted_ne hP
    have h0 := congrArg (List.count .paste) hT
    simp only [List.count_append, List.count_cons_of_ne hxp, List.count_cons_self, blank_count hb,
      blank_count hb'] at h0
    simp only [List.count_cons, List.count_nil] at h0
    obtain ⟨h1, h2⟩ := count_split (X := [.tok a]) (Y := [.tok b])
      (X' := l ++ x :: b1) (Y' := b' ++ y :: r) (by simpa using hT) (by
        rw [List.count_append, List.count_cons_of_ne hxp, blank_count hb]
        simp at h0 ⊢; omega)
    obtain ⟨-, rfl, -⟩ := blank_split_end (X := []) (b := []) h1 (by simp [Blank]) hb rfl hx
    obtain ⟨-, rfl, -⟩ := blank_split (b := []) h2 (by simp [Blank]) hb' rfl hy
    exact ⟨z, hP⟩

/-- `#define c(a, b) a ## b` -/
def glueDef : Ctx := one "c" ["a", "b"] [.tok (nm "a"), .tok (pu "##"), .tok (nm "b")]

/-- The operands of `##` are the arguments. -/
theorem glue_only {a b : PTok} {O : Text} (ha : depth false 0 [.tok a] = some 0)
    (hb : depth false 0 [.tok b] = some 0) (h : Repl .safecc glueDef [] [.tok (nm "c"), .tok (pu "("), .tok a,
      .tok (pu ","), .tok b, .tok (pu ")")] O) : ∃ z, Pasted (.tok a) (.tok b) z := by
  have hj : Joined [[Elt.tok a], [Elt.tok b]] [.tok a, .tok (pu ","), .tok b] :=
    .cons (a := [.tok a]) (c := pu ",") (by decide) .one
  have hA : Args ["a", "b"] false [.tok a, .tok (pu ","), .tok b] [[.tok a], [.tok b]] :=
    .some (by simp) hj (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact balanced_of_depth ha
      · exact balanced_of_depth hb) (by simp)
  obtain ⟨args, els, res, hA', hs, hp⟩ := call_only (inner := [.tok a, .tok (pu ","), .tok b])
    (after := []) ⟨rfl, rfl, by decide, by decide, rfl⟩ (by decide) (by decide) (args_depth hA) rfl h
  cases args_unique hA hA'
  -- the three tokens of the replacement list
  rcases subst_tok_inv hs with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, i, x, A, hi, hx, ⟨-, o1, hs1, rfl⟩ | ⟨h, -⟩⟩ | ⟨h, -⟩
  · exact absurd h (no_hash (.inl rfl)).1
  · exact absurd h (no_hash (.inl rfl)).2
  · cases hi; cases hx
    rcases subst_tok_inv hs1 with ⟨-, h, -⟩ | ⟨-, o2, hs2, rfl⟩ | ⟨h, -⟩ | ⟨-, -, h, -⟩
    · exact absurd (.inl (by decide)) (hash_not_paste h)
    · rcases subst_tok_inv hs2 with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, i, x, A, hi, hx, ⟨-, o3, hs3, rfl⟩ | ⟨h, -⟩⟩ | ⟨h, -⟩
      · exact absurd h (no_hash (.inl rfl)).1
      · exact absurd h (no_hash (.inl rfl)).2
      · cases hi; cases hx
        cases hs3
        exact paste_two hp
      · exact absurd (.inl ((afterPaste_tok _ _).2 (.inl (by decide)))) h
      · exact absurd (h rfl) (by decide)
    · cases h
    · exact absurd (.inl (by decide)) h
  · exact absurd (.inr ⟨[], pu "##", _, rfl, by simp [Blank], .inl (by decide)⟩) h
  · exact absurd (h rfl) (by decide)

/-- §6.10.3.3p3: the result of `##` is a token. -/
example (O : Text) : ¬ Repl .safecc glueDef [] [.tok (nm "c"), .tok (pu "("), .tok (nm "e"),
    .tok (pu ","), .tok (pu "+"), .tok (pu ")")] O := by
  intro h
  obtain ⟨z, h⟩ := glue_only (by decide) (by decide) h
  cases h with
  | tok h _ => rw [show classify _ = none by decide] at h; cases h

/-- §5.1.1.2p1(4): `##` makes no universal character name. -/
example (O : Text) : ¬ Repl .safecc glueDef [] [.tok (nm "c"), .tok (pu "("), .tok { kind := .other, s := "\\" },
    .tok (pu ","), .tok (nm "u00c1"), .tok (pu ")")] O := by
  intro h
  obtain ⟨z, h⟩ := glue_only (by decide) (by decide) h
  cases h with
  | tok _ h =>
    rcases h ⟨[], 'u', ['0', '0', 'c', '1'], by decide, .inl rfl⟩ with ⟨a, c, b, h, -⟩ | ⟨a, c, b, h, -⟩
    · have := congrArg List.length h
      simp only [List.length_append, List.length_cons] at this
      have h1 : (("\\" : String).toList).length = 1 := by decide
      omega
    · have h1 : '\\' ∈ ("u00c1" : String).toList := by
        rw [show ("u00c1" : String).toList = (nm "u00c1").s.toList from rfl, h]; simp
      revert h1; decide

/-- §6.10.3p5: nor the identifier `__VA_ARGS__`. -/
example (O : Text) : ¬ Repl .safecc glueDef [] [.tok (nm "c"), .tok (pu "("), .tok (nm "__VA_"),
    .tok (pu ","), .tok (nm "ARGS__"), .tok (pu ")")] O := by
  intro h
  obtain ⟨z, h⟩ := glue_only (by decide) (by decide) h
  cases h with
  | tok _ _ h => exact h (by decide)

/-- `#define s(a) #a` and an argument of one token. -/
theorem hash_only {χ : Choices} {post : Text} {t : PTok} {O : Text} (ht : depth false 0 [.tok t] = some 0)
    (h : Repl χ (one "s" ["a"] (.tok (pu "#") :: .tok (nm "a") :: post)) [] [.tok (nm "s"), .tok (pu "("), .tok t,
      .tok (pu ")")] O) : classify ('"' :: quoted t ++ ['"']) = some .stringLit ∧
      (BeforePaste post → χ.hashFirst = true) := by
  have hA : Args ["a"] false [.tok t] [[.tok t]] := .some (by simp) .one (by
    intro x hx; rw [List.mem_singleton.1 hx]; exact balanced_of_depth ht) (by simp)
  obtain ⟨args, els, res, hA', hs, hp⟩ := call_only (inner := [.tok t])
    (after := []) ⟨rfl, rfl, by decide, by decide, rfl⟩ (by decide) (by decide) (args_depth hA) rfl h
  cases args_unique hA hA'
  generalize hT : Elt.tok (pu "#") :: .tok (nm "a") :: post = T at hs
  cases hs with
  | nil => cases hT
  | ws => cases hT
  | @hash _ _ _ _ _ _ _ _ _ _ _ _ s _ _ hb _ hi hx hf hsp hc _ =>
    simp only [List.cons_append, List.cons.injEq] at hT
    obtain ⟨-, h2, rfl⟩ := blank_split (b := []) hT.2 (by simp [Blank]) hb rfl rfl
    cases h2; cases hi; cases hx
    have : quoted t = s := by simpa using spells_unique (.tok (t := t) .nil) hsp
    exact ⟨this ▸ hc, fun h => hf (.inr h)⟩
  | paste h _ => cases hT; exact absurd h (by rintro (h | h) <;> exact absurd h (by decide))
  | operand h => cases hT; cases h
  | param h => cases hT; cases h
  | other _ h => cases hT; exact absurd (.inl (by decide)) (h rfl)

/-- §6.10.3.2p2: `#` makes a valid string literal. -/
example (O : Text) : ¬ Repl .safecc (one "s" ["a"] [.tok (pu "#"), .tok (nm "a")]) [] [.tok (nm "s"),
    .tok (pu "("), .tok { kind := .other, s := "\\" }, .tok (pu ")")] O := by
  intro h
  exact absurd (hash_only (by decide) h).1 (by decide)

/-- §6.10.3.2p2: a translator may perform the `##` of `#a ## b` first, and then
the program has no meaning. -/
example (O : Text) : ¬ Repl { Choices.safecc with hashFirst := false }
    (one "s" ["a"] [.tok (pu "#"), .tok (nm "a"), .tok (pu "##"), .tok (nm "b")]) [] [.tok (nm "s"),
    .tok (pu "("), .tok (nu "1"), .tok (pu ")")] O := by
  intro h
  have := (hash_only (by decide) h).2 ⟨[], pu "##", _, rfl, by simp [Blank], .inl (by decide)⟩
  cases this

end MacroTests
