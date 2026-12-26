-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.ExecUnique
import safecc.Front.PP.LexComplete
import safecc_tests.Macros

/-!
# The specification of the directives and of files, on examples

Goals about the specification `safecc.Front.PP.Phase4` (C17 §6.10), as
`safecc_tests/Macros.lean` has them for macro replacement: what files give, that they
give nothing else, and which have no meaning.
-/

namespace FileTests

open safecc safecc.Front safecc.Front.PP MacroTests

/-- Some files with their texts. -/
def files (fs : List (String × String)) : String → Option String := fun p => fs.lookup p

/-- The file `main.c` with the text `src`, which can include `fs`, has the tokens of `out` after
translation phase 4, by the specification, and no others. -/
def Gives4 (fs : List (String × String)) (src out : String) : Prop :=
  ∃ o ts, toks out = some ts ∧ Phase4 .safecc .rv64 (files fs) "main.c" src o ∧ classed o = classed (ts.map Tok.pp) ∧
    ∀ o', Phase4 .safecc .rv64 (files fs) "main.c" src o' → o' = o

def runs4 (fs : List (String × String)) (src out : String) : Bool :=
  match toks out, (preprocessAsk .rv64 "main.c" src).ans (files fs) with
  | some ts, .ok o => classed (o.toList.map Tok.pp) == classed (ts.map Tok.pp)
  | _, _ => false

theorem gives4 {fs : List (String × String)} {src out : String} (h : runs4 fs src out = true) : Gives4 fs src out := by
  unfold runs4 at h
  split at h
  · rename_i ts o ht ho
    have h1 := preprocessAsk_sound ho
    exact ⟨_, ts, ht, h1, eq_of_beq h, fun _ h => phase4_unique h h1⟩
  · cases h

/-- The file has no meaning, whatever choices a translator makes in macro replacement. -/
def NoMeaning (fs : List (String × String)) (src : String) : Prop :=
  ∀ χ o, ¬ Phase4 χ .rv64 (files fs) "main.c" src o

/-! ## Conditional inclusion (§6.10.1) -/

-- a skipped group: only the names of the directives count (§6.10p4, §6.10.1p6)
example : Gives4 [] "#if 0\n#if 1 +\n#elif )\n#else x\n#endif y\n#ifdef\n#endif\n#endif\na\n" "a" :=
  gives4 (by by_kernel)
example : Gives4 [] "#if 0\n#include\n#include <nothing.h>\n#error no\n#unknown\n# 3\n#define\n#line 0\n#endif\na\n" "a" :=
  gives4 (by by_kernel)
example : Gives4 [] "#if 0\n#pragma __VA_ARGS__\n#define __VA_ARGS__\n#undef __VA_ARGS__\n#line __VA_ARGS__\n#endif\na\n" "a" :=
  gives4 (by by_kernel)
example : Gives4 [] "#ifdef X\n__VA_ARGS__ #\n#else\na\n#endif\n#ifndef X\nb\n#endif\n" "a b" := gives4 (by by_kernel)
-- §6.10.1p6: the conditions in their order; none behind the group that is processed is evaluated
example : Gives4 [] "#if 1\na\n#elif 1 / 0 (\nb\n#elif __VA_ARGS__\n#else\nc\n#endif\n" "a" := gives4 (by by_kernel)
example : Gives4 [] "#if 0\na\n#elif 1\nb\n#elif 1 / 0\nc\n#else\nd\n#endif\n" "b" := gives4 (by by_kernel)
example : Gives4 [] "#if 0\na\n#elif 0\nb\n#else\nd\n#endif\n#if 0\n#endif\n" "d" := gives4 (by by_kernel)
example : Gives4 [] "#if 1\n#if 0\na\n#else\n#if 1\nb\n#endif\nc\n#endif\n#endif\n" "b c" := gives4 (by by_kernel)

/-- The names of the directives do not fit together. -/
def misfit (src : String) : Bool :=
  match fileLines src with
  | .ok ls => nest [] (ls.map fun l => match l.kind with | .named n _ => some n | _ => none) != some []
  | .error _ => false

theorem name_eq {s : SLine} {l : Line} (h : SameLine s l) :
    s.name = match l.kind with | .named n _ => some n | _ => none := by
  unfold SLine.name; rw [kind_eq h]; cases l.kind <;> rfl

theorem names_eq {sls : List SLine} {ls : List Line} (h : All2 SameLine sls ls) :
    sls.map SLine.name = ls.map fun l => match l.kind with | .named n _ => some n | _ => none := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, name_eq h, ih]

theorem noMeaning_nest {fs : List (String × String)} {src : String} (h : misfit src = true) : NoMeaning fs src := by
  rintro χ o ⟨ls, st, h1, h2⟩
  unfold misfit at h
  split at h
  · rename_i l hl
    obtain ⟨sls, h3, h4⟩ := fileLines_sound hl
    cases fileIs_unique h1 h3
    rw [← names_eq h4, exec_nest h2] at h
    simp at h
  · cases h

-- §6.10p1: what the syntax of an if-section does not allow
example : NoMeaning [] "#if 1\n#else\n#elif 1\n#endif\n" := noMeaning_nest (by by_kernel)
example : NoMeaning [] "#if 0\n#else\n#else\n#endif\n" := noMeaning_nest (by by_kernel)
example : NoMeaning [] "#if 0\n#if 1\n#else\n#else\n#endif\n#endif\n" := noMeaning_nest (by by_kernel)
example : NoMeaning [] "#endif\n" := noMeaning_nest (by by_kernel)
example : NoMeaning [] "#else\n" := noMeaning_nest (by by_kernel)
example : NoMeaning [] "#elif 1\n" := noMeaning_nest (by by_kernel)
example : NoMeaning [] "a\n#if 1\nb\n" := noMeaning_nest (by by_kernel)
example : NoMeaning [] "#if 0\n#endif\n#ifdef X\n#else\n" := noMeaning_nest (by by_kernel)

variable {χ : Choices} {t : Target} {fs : String → Option String} {st st' : State} {o : List PTok}

/-- Nothing may stand behind the `#else` and the `#endif` of a section in a group that is processed (§6.10p1).
Here the group in front of it is empty; `r` are the lines behind it. -/
theorem extra {i e : SLine} {b : Bool} {n : String} {x : PP.Elt} {a : Text} {r : List SLine}
    (hi : Cond χ t.dataModel st.ctx i b) (hn : n = "else" ∨ n = "endif") (he : e.kind = .named n (x :: a)) :
    ¬ Exec χ t fs st (i :: e :: r) st' o := by
  intro h
  obtain ⟨m, a', hk, hm⟩ := cond_opens hi
  have hends : Ends (e :: r) := .inr ⟨e, r, rfl, closes_of he (by rcases hn with rfl | rfl <;> simp)⟩
  -- the rest of the section begins with the line
  have key : ∀ {g tl ls : List SLine}, Group g → Tail false tl → i :: e :: r = i :: g ++ tl ++ ls →
      ∃ c tl', tl = c :: tl' ∧ c = e := by
    intro g tl ls hg ht hT
    simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and] at hT
    obtain ⟨rfl, h1⟩ := group_unique .nil hg hends (tail_ends ht) (by simpa using hT)
    obtain ⟨c, tl', rfl, -⟩ := tail_starts ht
    simp only [List.cons_append, List.cons.injEq] at h1
    exact ⟨c, tl', rfl, h1.1.symm⟩
  have bad : ∀ {c : SLine} {m : String}, c = e → ¬ c.Bare m true := by
    rintro c m rfl ⟨a1, h1, h2⟩
    rw [he] at h1; cases h1; cases (h2 rfl).1
  have elif : ∀ {c : SLine} {a1 : Text}, c = e → c.kind ≠ .named "elif" a1 := by
    rintro c a1 rfl h1
    rw [he] at h1; rcases hn with rfl | rfl <;> simp at h1
  generalize hT : i :: e :: r = T at h
  cases h with
  | nil => cases hT
  | @text _ _ ts _ _ _ _ h3 h4 =>
    cases ts with
    | nil => exact h3 rfl
    | cons y ts =>
      simp only [List.cons_append, List.cons.injEq] at hT
      have := (h4 y (List.mem_cons_self ..)).1; rw [← hT.1, hk] at this; cases this
  | null h3 => cases hT; rw [hk] at h3; cases h3
  | pragma h3 | define h3 | undef h3 | line h3 | incl h3 =>
    cases hT; rw [hk] at h3; cases h3; revert hm; decide
  | ifTrue _ h4 h5 =>
    have hi : i = _ := (List.cons.inj (by simpa using hT)).1
    subst hi
    obtain ⟨c, tl', h6, h7⟩ := key h4 (Tail.weaken h5) hT
    cases h5 with
    | endif h => cases h6; exact bad h7 h
    | elseGroup h => cases h6; exact bad h7 h
    | elifGroup h => cases h6; exact elif h7 h
  | ifFalse _ h4 h5 =>
    have hi : i = _ := (List.cons.inj (by simpa using hT)).1
    subst hi
    obtain ⟨c, tl', h6, h7⟩ := key h4 (section_tail h5) hT
    cases h5 with
    | endif h => cases h6; exact bad h7 h
    | elseGroup h => cases h6; exact bad h7 h
    | elifTrue h => cases h6; exact elif h7 h
    | elifFalse h => cases h6; exact elif h7 h

/-- §6.10.3p5: `__VA_ARGS__` stands in no `#pragma` of a group that is processed. -/
theorem pragma_va {l : SLine} {a : Text} {t : PTok} {ls : List SLine} (hk : l.kind = .named "pragma" a) (ht : .tok t ∈ a)
    (h1 : t.kind = .ident) (h2 : t.s = "__VA_ARGS__") : ¬ Exec χ .rv64 fs st (l :: ls) st' o := by
  intro h
  generalize hT : l :: ls = T at h
  cases h with
  | nil => cases hT
  | @text _ _ ts _ _ _ _ h3 h4 =>
    cases ts with
    | nil => exact h3 rfl
    | cons y ts =>
      simp only [List.cons_append, List.cons.injEq] at hT
      have := (h4 y (List.mem_cons_self ..)).1; rw [← hT.1, hk] at this; cases this
  | null h3 | define h3 | undef h3 | line h3 | incl h3 => cases hT; rw [hk] at h3; simp at h3
  | pragma h3 _ h4 => cases hT; rw [hk] at h3; cases h3; exact h4 _ ht ⟨h1, h2⟩
  | ifTrue h3 | ifFalse h3 =>
    have := (List.cons.inj (by simpa using hT)).1
    subst this
    obtain ⟨_, _, h4, hm⟩ := cond_opens h3
    rw [hk] at h4; cases h4; revert hm; decide

/-! ## Files (§6.10.2) and what goes over their ends -/

example : Gives4 [("inc.h", "#define A 1\nb A\n")] "#include \"inc.h\"\nA\n" "b 1 1" := gives4 (by by_kernel)
example : Gives4 [("d/a.h", "#include \"b.h\"\n"), ("d/b.h", "x\n")] "#include \"d/a.h\"\n" "x" := gives4 (by by_kernel)
-- §6.10.2p4: a header name made by replacement; p3: a header where there is no such file
example : Gives4 [("inc.h", "x\n")] "#define H \"inc.h\"\n#include H\n" "x" := gives4 (by by_kernel)
example : Gives4 [] "#include \"stdbool.h\"\ntrue\n" "1" := gives4 (by by_kernel)

/-- §6.4.7p3, §6.10.2p4: a line that begins with characters between `<` and `>`, or between quotes, for which the
behaviour is undefined has no meaning, whatever is behind them (`a`), and whatever macros there are: it is not
macro-replaced. -/
theorem undefined_name {χ : Choices} {Γ : Ctx} {l : SLine} {args : Text} {angle b : Bool} {m a n : List Char}
    (hl : l.afterName.flatMap Item.spelling = (if angle then '<' else '"') :: m ++ (if angle then '>' else '"') :: a)
    (hm : (if angle then '>' else '"') ∉ m) (hn : ¬ NameOk angle m) : ¬ IncludeName χ Γ l args b n := by
  intro h
  cases h with
  | computed h => exact h (hl ▸ ⟨angle, m, a, rfl, hm, .inr hn⟩)
  | direct h =>
    rw [hl] at h
    obtain ⟨a', h1, h2, -⟩ := h
    have hb : angle = b := by cases angle <;> cases b <;> first | rfl | exact absurd (List.cons.inj h1).1 (by decide)
    subst hb
    -- both names end at the first closing delimiter
    have h3 : m ++ closing angle :: a = n ++ closing angle :: a' := (List.cons.inj h1).2
    have h4 := congrArg (List.takeWhile (· != closing angle)) h3
    rw [takeWhile_prefix (c := closing angle) hm, takeWhile_prefix (closing_notin h2)] at h4
    exact hn (h4 ▸ h2)

/-- The line behind `#include` is `cs`. -/
abbrev Incl (cs : String) (l : SLine) : Prop := l.afterName.flatMap Item.spelling = cs.toList

section
variable {χ : Choices} {Γ : Ctx} {l : SLine} {args : Text} {b : Bool} {n : List Char}

-- each character of §6.4.7p3 between `<` and `>`, where macros could make a header name of the line
example (h : Incl "<F('a')>" l) : ¬ IncludeName χ Γ l args b n :=
  undefined_name (angle := true) (m := "F('a')".toList) (a := []) h (by decide) (fun h => h.2.2.1 (by decide))
example (h : Incl "<F(\\)>" l) : ¬ IncludeName χ Γ l args b n :=
  undefined_name (angle := true) (m := "F(\\)".toList) (a := []) h (by decide) (fun h => h.2.2.2.1 (by decide))
example (h : Incl "<F(\"a\")>" l) : ¬ IncludeName χ Γ l args b n :=
  undefined_name (angle := true) (m := "F(\"a\")".toList) (a := []) h (by decide) (fun h => h.2.2.2.2.1 (by decide))
example (h : Incl "<a//b>" l) : ¬ IncludeName χ Γ l args b n :=
  undefined_name (angle := true) (m := "a//b".toList) (a := []) h (by decide)
    (fun h => (h.2.2.2.2.2.2 ['a'] ['b']).1 rfl)
example (h : Incl "<a/*b>*/" l) : ¬ IncludeName χ Γ l args b n :=
  undefined_name (angle := true) (m := "a/*b".toList) (a := ['*', '/']) h (by decide)
    (fun h => (h.2.2.2.2.2.2 ['a'] ['b']).2 rfl)
-- the `>` in a string literal, with something behind it
example (h : Incl "<F(\"b>c\")>" l) : ¬ IncludeName χ Γ l args b n :=
  undefined_name (angle := true) (m := "F(\"b".toList) (a := "c\")>".toList) h (by decide)
    (fun h => h.2.2.2.2.1 (by decide))
-- and between quotes
example (h : Incl "\"a'b\"" l) : ¬ IncludeName χ Γ l args b n :=
  undefined_name (angle := false) (m := "a'b".toList) (a := []) h (by decide) (fun h => h.2.2.1 (by decide))
example (h : Incl "\"a\\b\"" l) : ¬ IncludeName χ Γ l args b n :=
  undefined_name (angle := false) (m := "a\\b".toList) (a := []) h (by decide) (fun h => h.2.2.2.1 (by decide))
example (h : Incl "\"a//b\"" l) : ¬ IncludeName χ Γ l args b n :=
  undefined_name (angle := false) (m := "a//b".toList) (a := []) h (by decide)
    (fun h => (h.2.2.2.2.2.2 ['a'] ['b']).1 rfl)
example (h : Incl "\"a/*b\"" l) : ¬ IncludeName χ Γ l args b n :=
  undefined_name (angle := false) (m := "a/*b".toList) (a := []) h (by decide)
    (fun h => (h.2.2.2.2.2.2 ['a'] ['b']).2 rfl)
end
-- something behind a name that is allowed: §6.10.2p4
example : Gives4 [] "#define E\n#include <stdbool.h> E\ntrue\n" "1" := gives4 (by by_kernel)

-- a file is found before the header with its name, in quotes
example : Gives4 [("stdbool.h", "mine\n")] "#include \"stdbool.h\"\n#include <stdbool.h>\ntrue\n" "mine 1" :=
  gives4 (by by_kernel)

/-- A line that includes a file whose directives do not fit together: no if-section begins in one file and ends
in another. -/
theorem include_nest {l : SLine} {a : Text} {name : List Char} {src : String} {ls : List SLine}
    (hk : l.kind = .named "include" a) (hn : IncludeName χ st.ctx l a false name)
    (hf : fs (dirOf st.path ++ String.ofList name) = some src) (hm : misfit src = true) :
    ¬ Exec χ t fs st (l :: ls) st' o := by
  intro h
  have h1 := (exec_one_inv (by rw [hk]; simp)
    (by rintro ⟨_, _, h, hm⟩; rw [hk] at h; cases h; revert hm; decide) h).2
  rw [hk] at h1
  obtain ⟨angle, name', path', src', inner, st1, o1, o2, rfl, h2, h3, h4, h5, -⟩ := h1
  obtain ⟨rfl, rfl⟩ := includeName_unique hn h2
  obtain ⟨-, rfl⟩ := found_unique (.file hf) h3
  unfold misfit at hm
  split at hm
  · rename_i ls' hl
    obtain ⟨sls, h6, h7⟩ := fileLines_sound hl
    cases fileIs_unique h4 h6
    rw [← names_eq h7, exec_nest h5] at hm
    simp at hm
  · cases hm

/-- An invocation whose `)` does not stand in the same text lines has no meaning (§6.10.3p4, p11): neither with a
directive before it nor in the file that includes this one. `f` is a macro with a parameter. -/
theorem no_close {ls rest : List SLine} {n : PTok} {d : Def} {ps : List String} {va : Bool} {body : Text}
    (hd : d = .fn ps va body) (hn : Names st.ctx n d) (hj : joined ls = [.ws, .tok n, .tok (pu "("), .tok (nu "1")])
    (hl : ∀ l ∈ ls, l.kind = .text ∧ l.NoLone ∧ NoVa l.text) (hr : ∀ l, rest.head? = some l → l.kind ≠ .text) :
    ¬ Exec χ t fs st (ls ++ rest) st' o := by
  subst hd
  intro h
  obtain ⟨O, _, _, -, h1, -⟩ := exec_text_inv (by rintro rfl; simp [joined] at hj) hl hr h
  rw [hj] at h1
  obtain ⟨_, -, h1⟩ := repl_ws_inv h1
  rcases repl_tok_inv h1 with ⟨h4, -⟩ | ⟨-, -, h4, -⟩ | ⟨-, -, h4, -⟩ | ⟨d', h4, ⟨h5, -⟩ | ⟨-, h6⟩⟩
  · exact h4 _ hn
  · exact hn.2.2.1 h4
  · exact hn.2.2.2.1 h4
  · simp [stops] at h5
  cases names_inj hn h4
  rcases h6 with ⟨_, _, _, -, h', -⟩ | ⟨_, _, _, h', -⟩ |
    ⟨_, _, _, b, l', inner', r', after', els, res, args, -, h7, hb, hl', hr', -⟩
  · exact absurd ⟨[], pu "(", _, rfl, by simp [Blank], by decide⟩ h'
  · cases h'
  · obtain ⟨-, -, h8⟩ := blank_split (b := []) (b' := b) (X' := inner' ++ .tok r' :: after')
      (e' := .tok l') (by simpa using h7) (by simp [Blank]) hb rfl rfl
    cases inner' with
    | nil => cases h8; exact absurd hr' (by decide)
    | cons a i => simp at h8

/-- The text of a line with the tokens `ts`, with no space between them. -/
def lineOf (ts : List PTok) : SLine := { items := ts.map fun t => (.tok t.kind t.s.toList, 0), next := 0 }

/-- `#define f(x) x` -/
def withF : State where
  macros n := if n = "f" then some (.fn ["x"] false [.tok (nm "x")]) else none
  path := ""
  file := ""
  delta := 0

-- `f(1`, an `#include` or any other directive, and then what may be a `)`
example {l : SLine} {ls : List SLine} (h : l.kind ≠ .text) :
    ¬ Exec χ t fs withF (lineOf [nm "f", pu "(", nu "1"] :: l :: ls) st' o :=
  no_close (ls := [_]) (n := nm "f") rfl ⟨rfl, rfl, by decide, by decide, rfl⟩ (by decide)
    (by
      intro x hx; rw [List.mem_singleton.1 hx]
      refine ⟨rfl, by unfold SLine.NoLone; decide, fun t ht => ?_⟩
      rw [show (lineOf [nm "f", pu "(", nu "1"]).text = [.tok (nm "f"), .tok (pu "("), .tok (nu "1")] from by decide] at ht
      simp only [List.mem_cons, PP.Elt.tok.injEq, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> decide)
    (by rintro _ h'; cases h'; exact h)
-- `f(1` at the end of an included file
example : ¬ Exec χ t fs withF [lineOf [nm "f", pu "(", nu "1"]] st' o :=
  no_close (ls := [_]) (rest := []) (n := nm "f") rfl ⟨rfl, rfl, by decide, by decide, rfl⟩ (by decide)
    (by
      intro x hx; rw [List.mem_singleton.1 hx]
      refine ⟨rfl, by unfold SLine.NoLone; decide, fun t ht => ?_⟩
      rw [show (lineOf [nm "f", pu "(", nu "1"]).text = [.tok (nm "f"), .tok (pu "("), .tok (nu "1")] from by decide] at ht
      simp only [List.mem_cons, PP.Elt.tok.injEq, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> decide)
    (by simp)
-- over lines, also an empty one, it has one (§6.10.3p10)
example : Gives4 [] "#define f(x) x\nf(\n1\n\n) f\n(2)\n" "1 2" := gives4 (by by_kernel)

/-! ## Control lines -/

-- §6.10.3.5p2: `#undef` of a name that is no macro is ignored; a macro lasts until its `#undef`
example : Gives4 [] "#undef X\n#define X 1\nX\n#undef X\nX\n#define X 2\nX\n" "1 X 2" := gives4 (by by_kernel)
-- §6.10.3p1, p2: the same definition again, with other white space, as in EXAMPLE 6 of §6.10.3.5
example : Gives4 [] "\
#define OBJ_LIKE (1-1)
#define OBJ_LIKE /* white space */ (1-1) /* other */
#define FUNC_LIKE(a) ( a )
#define FUNC_LIKE( a )( /* note the white space */ \\
 a /* other stuff on this line
 */ )
OBJ_LIKE FUNC_LIKE(2)
" "(1-1) ( 2 )" := gives4 (by by_kernel)
-- §6.10.4: the number is that of the next line; in an included file it is of no effect for the one that includes it
example : Gives4 [("inc.h", "__LINE__ __FILE__\n#line 50 \"x.c\"\n__LINE__ __FILE__\n\n__LINE__\n")]
    "__LINE__\n#include \"inc.h\"\n__LINE__ __FILE__\n#line 010\n__LINE__ __FILE__\n"
    "1 1 \"inc.h\" 50 \"x.c\" 52 3 \"main.c\" 10 \"main.c\"" := gives4 (by by_kernel)
-- §6.10.7, §6.10.6, §6.10.9; the spellings `%:` of `#` (§6.4.6p3)
example : Gives4 [] "#\n%: define A 1\n#pragma STDC FP_CONTRACT ON\n#pragma x\nA _Pragma(\"STDC FENV_ACCESS OFF\") b\n" "1 b" :=
  gives4 (by by_kernel)
-- §6.10p8, EXAMPLE: what replacement makes is no directive
example : Gives4 [] "#define EMPTY\nEMPTY # include <file.h>\n" "# include <file.h>" := gives4 (by by_kernel)
-- §6.10p5: white space in a text line is any
example : Gives4 [] "a\x0bb\x0c\n" "a b" := gives4 (by by_kernel)

/-- A directive that has no rule: `#error` (§6.10.5), one with another name, and `#` before something that is no
name (§6.10p9). -/
example {l : SLine} {ls : List SLine} {a : Text} (hk : l.kind = .named "error" a ∨ l.kind = .named "warning" a ∨ l.kind = .other) :
    ¬ Exec χ t fs st (l :: ls) st' o := by
  intro h
  have h1 := (exec_one_inv (by rcases hk with hk | hk | hk <;> rw [hk] <;> simp)
    (by rintro ⟨_, _, h, hm⟩; rcases hk with hk | hk | hk <;> rw [hk] at h <;> cases h <;> revert hm <;> decide) h).2
  rcases hk with hk | hk | hk <;> rw [hk] at h1 <;> exact h1

/-- A directive that is no part of an if-section, with other white space than spaces and tabs (§6.10p5). -/
theorem no_space {l : SLine} {ls : List SLine} {n : String} {a : Text} (hk : l.kind = .named n a)
    (hn : n ∉ ["if", "ifdef", "ifndef"]) (hs : ¬ l.SpaceOk) : ¬ Exec χ t fs st (l :: ls) st' o := fun h =>
  hs (exec_one_inv (by rw [hk]; simp) (by rintro ⟨_, _, h, hm⟩; rw [hk] at h; cases h; exact hn hm) h).1.2

example {ls : List SLine} : ¬ Exec χ t fs st ({ items := [(.tok .punct ['#'], 1), (.tok .ident "undef".toList, 1),
    (.ws ['\x0b'], 1), (.tok .ident ['X'], 1)], next := 2 } :: ls) st' o :=
  no_space (n := "undef") (a := [.tok { nm "X" with line := 1 }]) (by rfl) (by decide) (by
    rintro ⟨h, -⟩; exact h (by decide))

/-- A macro may not be defined again as something else (§6.10.3p2), and a predefined one not at all (§6.10.8p2). -/
theorem no_define {l : SLine} {ls : List SLine} {a : Text} {n : String} {d : Def} (hk : l.kind = .named "define" a)
    (hd : Defines a n d) (h1 : n ∈ reserved ∨ ∃ d', st.macros n = some d' ∧ d' ≠ d) : ¬ Exec χ t fs st (l :: ls) st' o := by
  intro h
  -- by the rules alone: no other one is for a line of this kind
  have other : ∀ {l' : SLine}, l' = l → ∀ {k : LineKind}, l'.kind = k → k = .named "define" a := by
    rintro _ rfl k h; rw [← h, hk]
  generalize hT : l :: ls = T at h
  cases h with
  | nil => cases hT
  | @text _ _ ts _ _ _ _ h3 h4 =>
    cases ts with
    | nil => exact h3 rfl
    | cons y ts =>
      simp only [List.cons_append, List.cons.injEq] at hT
      cases other hT.1.symm (h4 y (List.mem_cons_self ..)).1
  | null h3 => cases hT; cases other rfl h3
  | pragma h3 | undef h3 | line h3 | incl h3 => cases hT; have := other rfl h3; simp at this
  | define h3 _ h4 h5 _ h6 =>
    cases hT
    cases other rfl h3
    obtain ⟨rfl, rfl⟩ := defines_unique hd h4
    rcases h1 with h1 | ⟨d', h1, h7⟩
    · exact h5 h1
    · rcases h6 with h6 | h6
      · rw [h1] at h6; cases h6
      · rw [h1] at h6; cases h6; exact h7 rfl
  | ifTrue h3 | ifFalse h3 =>
    simp only [List.cons_append, List.cons.injEq] at hT
    obtain ⟨n, a', h4, h5⟩ := cond_opens h3
    cases other hT.1.symm h4
    revert h5; decide

-- `#define f 2` where `f` has a parameter, and `#define __FILE__`
example {l : SLine} {ls : List SLine} (hk : l.kind = .named "define" [.tok (nm "f"), .ws, .tok (nu "2")]) :
    ¬ Exec χ t fs withF (l :: ls) st' o :=
  no_define hk (.obj rfl (by simp) (by
    refine ⟨fun t r h => ?_, fun t r h => ?_, fun _ t h => ?_⟩
    · cases h; rintro (h | h) <;> exact absurd h (by decide)
    · have := (List.append_inj' (s₁ := []) h rfl).2; cases this; rintro (h | h) <;> exact absurd h (by decide)
    · rw [PP.Elt.tok.inj (List.mem_singleton.1 h)]; decide))
    (.inr ⟨_, rfl, by simp⟩)
example {l : SLine} {ls : List SLine} (hk : l.kind = .named "define" [.tok (nm "__FILE__")]) :
    ¬ Exec χ t fs st (l :: ls) st' o := no_define hk (.empty rfl) (.inl (by decide))

/-- §6.10.6p2: after `STDC` a pragma has one of three forms. -/
example : ¬ PragmaOk [(.ident, "STDC"), (.ident, "FP_CONTRACT"), (.ident, "on")] := by
  intro h
  obtain ⟨a, b, h1, -, h2⟩ := h rfl
  cases h1; revert h2; decide

/-- §6.4.7p3: the characters that a header name may not have. -/
example : ¬ NameOk false "a//b.h".toList ∧ ¬ NameOk true "a/*b".toList ∧ ¬ NameOk false "a\\b.h".toList ∧
    ¬ NameOk true "a'b".toList ∧ ¬ NameOk true "a\"b".toList ∧ NameOk false "sys/a-b.h".toList := by
  simp only [← nameOk_iff]; decide

/-! ## Phases 1 to 3 -/

/-- A file that phase 3 rejects has no meaning, also if what is wrong stands in a skipped group. -/
theorem noMeaning_lines {fs : List (String × String)} {src : String}
    (h : (match fileLines src with | .error _ => true | .ok _ => false) = true) : NoMeaning fs src := by
  rintro χ o ⟨ls, st, h1, -⟩
  split at h
  · rename_i e he; exact fileLines_none he ls h1
  · cases h

-- §6.4.9p1: a comment does not end, also in a skipped group
example : NoMeaning [] "#if 0\n/* \n#endif\n" := noMeaning_lines (by by_kernel)

/-! ## Quotes without their partners (§6.4p3)

In a skipped group they do no harm, which is more than the standard says. -/

example : Gives4 [] "#if 0\ndon't \"\n#error can't\n#elif 1\na\n#elif it's\n#else\nisn't\n#endif\nb\n" "a b" :=
  gives4 (by by_kernel)

/-- A line with one that is processed: a text line, or a directive that is no part of an if-section. -/
theorem no_lone {l : SLine} {ls : List SLine} (h1 : ¬ l.Opens) (h2 : ¬ l.NoLone) : ¬ Exec χ t fs st (l :: ls) st' o := by
  intro h
  by_cases hk : l.kind = .text
  · generalize hT : l :: ls = T at h
    cases h with
    | @text _ _ ts _ _ _ _ h3 h4 =>
      cases ts with
      | nil => exact h3 rfl
      | cons y ts =>
        simp only [List.cons_append, List.cons.injEq] at hT
        exact h2 (hT.1 ▸ (h4 y (List.mem_cons_self ..)).2.1)
    | nil => cases hT
    | null h3 | pragma h3 | define h3 | undef h3 | line h3 | incl h3 => cases hT; rw [hk] at h3; cases h3
    | ifTrue h3 | ifFalse h3 =>
      simp only [List.cons_append, List.cons.injEq] at hT
      exact h1 (hT.1 ▸ cond_opens h3)
  · exact h2 (exec_one_inv hk h1 h).1.1

/-- An `#if` line with one. -/
example {dm : safecc.C.DataModel} {Γ : Ctx} {l : SLine} {b : Bool} (h : ¬ l.NoLone) : ¬ Cond χ dm Γ l b := by
  intro hc; cases hc with | expr _ hp | ifdef _ hp | ifndef _ hp => exact h hp.1

/-- In the arguments of an invocation, on the line behind that of its `(`. -/
example {l l' : SLine} {ls : List SLine} (hk : l'.kind = .text) (h : ¬ l'.NoLone) (hk' : l.kind = .text) :
    ¬ Exec χ t fs st (l :: l' :: ls) st' o := by
  intro he
  generalize hT : l :: l' :: ls = T at he
  cases he with
  | @text _ _ ts _ _ _ _ h3 h4 h5 =>
    match ts, h3 with
    | [y], _ => cases hT; exact h5 l' rfl hk
    | y :: z :: ts, _ =>
      simp only [List.cons_append, List.cons.injEq] at hT
      exact h (hT.2.1 ▸ (h4 z (by simp)).2.1)
  | nil => cases hT
  | null h3 | pragma h3 | define h3 | undef h3 | line h3 | incl h3 => cases hT; rw [hk'] at h3; cases h3
  | ifTrue h3 | ifFalse h3 =>
    simp only [List.cons_append, List.cons.injEq] at hT
    obtain ⟨_, _, h6, -⟩ := cond_opens h3
    rw [← hT.1, hk'] at h6; cases h6

end FileTests
