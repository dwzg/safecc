# The preprocessor: a specification of §6.10, and what to prove

Status (2026-12-25): done. Phase 4 is specified (`Phase4`) and proved
(`preprocess_sound`, `phase4_unique`, and `preprocess_iff` for what is rejected), and there is an end-to-end theorem from the
text of a file (`runFile_exit`). The
preprocessor (`safecc.Front.preprocess`) is tested against gcc and clang; the last
section says what that testing found.

| Module | What |
|---|---|
| `safecc/Front/PP/Spec.lean` | the specification: `Repl`, `Subst`, `Pastes`, `Spells`, `Args`, and `Choices` for what the standard leaves open |
| `safecc/Front/PP/Unique.lean` | `repl_unique`: at most one result for given choices |
| `safecc/Front/PP/Sound.lean` | `expandAll_sound`: what `expandAll` gives is that result, for `Choices.safecc` |
| `safecc/Front/PP/Flag.lean`, `Args.lean`, `Ops.lean` | lemmas |
| `safecc/Front/PP/IfSpec.lean` | the specification of the condition: `Controls`, with `Defineds`, `IfTok`, `HasTy` and `IfVal` |
| `safecc/Front/PP/If.lean`, `IfVal.lean`, `IfUnique.lean` | `condValue_sound` and `controls_unique` |
| `safecc/Front/PP/LineSpec.lean` | the specification of the lines of a file: `FileIs` |
| `safecc/Front/PP/Lines.lean` | `fileLines_sound` and `fileIs_unique` |
| `safecc/Front/PP/ExecSpec.lean` | the specification of the directives and of files: `Phase4`, with `Exec`, `Group`, `Defines`, `IncludeName`, `LineArgs`, `Pragmas`; its header says which rule stands for which production of §6.10p1 |
| `safecc/Front/PP/Group.lean`, `Direct.lean`, `Exec.lean` | `preprocessAsk_sound`: what `exec` gives is what `Exec` says |
| `safecc/Front/PP/ExecUnique.lean` | `phase4_unique`, `preprocess_sound` |
| `safecc/Front/PP/LexComplete.lean` | `lex_iff`, `fileLines_none`: phases 1 to 3 reject only what has no meaning |
| `safecc/Front/PP/Total.lean`, `IfTotal.lean`, `DirectTotal.lean`, `GroupTotal.lean`, `ExecTotal.lean` | `preprocess_complete`, `preprocess_iff`: what is rejected has no meaning, or is at a limit |
| `safecc/EndToEndFile.lean` | `runFile`, `runFile_exit` |
| `safecc_tests/Macros.lean`, `Directives.lean`, `Files.lean` | the examples of the standard, and programs without a result, as theorems about the specification |

The sections up to "What a wrong specification could hide" are the design as it was
before the work, with notes on what became of it. Some names have changed in the code:
`Invokes` is a part of `Repl.call`, with `Args`; `Parses` and `Part` are gone, see
"Steps 6 and 7".

## Where the theorems start

`runSource_exit` speaks of a syntax tree `tu`: if `runSource` gives a value
for it, the executable returns that value. Between the text of the file and
the tree lie translation phases 1 to 7 (§5.1.1.2p1):

| Phase | Function | What is proved |
|---|---|---|
| 1, 2 | `phases12` | the characters: nothing, a few lines, which are their own specification; the line numbers: `fileLines_sound` |
| 3 | `lex` | `lex_sound`: the items are a decomposition by the rules of §6.4 (`Lexes`) |
| 4 | `preprocess` | `preprocess_sound`: the tokens are those of `Phase4` |
| 5, 6, 7 | `tokens` | `tokens_iff`: the tokens are those of `Phase7`, and none are given where it has none |
| 7 | `parse` | `parse_sound`: the tree is the derivation in the grammar of Annex A.2 that the standard means (`15-tokens-and-names.md`) |

Before this work a fault in phase 4 changed the program that the theorems are about,
and nothing in them showed it. The aim was a relation `Phase4` between a file and
its preprocessing tokens that a reader can compare with §6.10 clause by
clause, a proof that the function meets it, and a theorem that starts from the
text.

## What the standard says, and where it goes

One definition for each clause, with the clause in its comment. The names on
the right are those of the specification, not of the code.

| Clause | What it says | Definition |
|---|---|---|
| §6.10p1 | the syntax: groups, if-sections, control lines, text lines | `Part`, `Parses` |
| §6.10p2, p8 | a directive starts with a `#` that is first on its line before any replacement | `Parses` |
| §6.10p4 | in a skipped group only the directive's name matters | `Parses.skipped` |
| §6.10.1p1, p4 | `defined`, then replacement, then identifiers are 0 | `Controls` |
| §6.10.1p4, §6.6 | the value, in `intmax_t` and `uintmax_t` | `IfVal` |
| §6.10.1p5, p6 | `#ifdef`; the first group that is true, else `#else` | `Exec.section` |
| §6.10.2p2–p4 | the directive is replaced by the contents of the file | `Exec.include`, `Names` |
| §6.10.3p1, p2 | when a macro may be defined again | `Same` |
| §6.10.3p3, p5, p6, §6.10.3.2p1, §6.10.3.3p1 | what a definition must look like | `Defines` |
| §6.10.3p4, p10–p12 | what an invocation is, and its arguments | `Invokes` |
| §6.10.3.1p1 | which arguments are replaced before they are substituted | `Subst.param` |
| §6.10.3.2p2 | `#` | `Subst.hash`, `Spells` |
| §6.10.3.3p2, p3 | `##` and placemarkers | `Subst.arg`, `Pastes` |
| §6.10.3.4p1, p2 | rescanning; the macro being replaced | `Repl` |
| §6.10.3.5p1, p2 | `#undef`, the scope of a definition | `Exec.undef` |
| §6.10.4p2–p5 | line numbers and `#line` | `LineOf`, `Exec.line` |
| §6.10.5, §6.10.6, §6.10.7, §6.10.9 | `#error`, `#pragma`, null, `_Pragma` | `Exec`, `Pragmas` |
| §6.10.8 | the predefined names | `predefined`, `Repl.line`, `Repl.file` |

### Replacement (§6.10.3.1 to §6.10.3.4)

The hard sentence is §6.10.3.4p2:

> If the name of the macro being replaced is found during this scan of the
> replacement list (not including the rest of the source file's preprocessing
> tokens), it is not replaced. Furthermore, if any nested replacements
> encounter the name of the macro being replaced, it is not replaced.

It speaks of a place in the text: where the replacement list ends and the rest
of the file begins. So the text of the specification has marks for these
places. `stop M` is where the replacement of `M` ends. `M` is being replaced
at a place if a `stop M` lies ahead. Nested replacements need no words of
their own, as their marks lie inside.

```lean
inductive Elt | tok (t : PTok) (fixed : Bool) | stop (m : String)

/-- `Repl Γ A ts out`: `ts`, completely macro-replaced with the macros `Γ`, is
`out`. `A` are the macros being replaced around `ts`. -/
inductive Repl (Γ : Macros) : List String → List Elt → List PTok → Prop
  | nil   : Repl Γ A [] []
  | stop  : Repl Γ A ts out → Repl Γ A (.stop m :: ts) out
  -- no macro name, or one that is no longer available (p2, last sentence)
  | keep  : ¬ Available Γ t fixed → Repl Γ A ts out →
      Repl Γ A (.tok t fixed :: ts) (t :: out)
  -- the name of a macro that is being replaced (p2): it stays, for good
  | self  : Γ t = some m → t ∈ A ++ stops ts → Repl Γ A ts out →
      Repl Γ A (.tok t false :: ts) (t.fix :: out)
  -- the name of a function-like macro without a `(` (§6.10.3p10)
  | alone : Γ t = some (.fn ..) → ¬ StartsParen ts → Repl Γ A ts out →
      Repl Γ A (.tok t false :: ts) (t :: out)
  -- an object-like macro (§6.10.3p9): its list, then the rest
  | obj   : Γ t = some (.obj body) → t ∉ A ++ stops ts → Subst Γ … body r →
      Repl Γ A (r ++ .stop t :: ts) out → Repl Γ A (.tok t false :: ts) out
  -- a function-like one (§6.10.3p10, §6.10.3.1 to §6.10.3.4)
  | call  : Γ t = some (.fn ps va body) → t ∉ A ++ stops ts →
      Invokes ts args after crossed → … → Subst Γ … body args r →
      Repl Γ A (r ++ .stop t :: kept ++ after) out →
      Repl Γ A (.tok t false :: ts) out
```

* `Invokes ts args after crossed` says that `ts` is `(`, the arguments with
  commas between them, `)` and `after`; each argument has balanced parentheses
  and no comma outside them. It is a statement about a split of the text and
  not a loop. `crossed` are the marks before the `)`.
* `Subst` replaces the parameters. One that stands alone gets the argument
  after `Repl` of the argument alone ("as if they formed the rest of the
  preprocessing file", §6.10.3.1p1). One next to `##` gets the argument as it
  is, or a placemarker; one after `#` the string. An argument for which there
  is no lone parameter is not replaced at all, so what is wrong in it is no
  error.
* `Pastes` joins the operands of `##`.

This is not the algorithm of Prosser (X3J11/86-196, 1986), which the committee
turned into the text of the standard and which gives each token a hide set.
The two differ once an argument has been replaced completely. By the text,
the replacements in it are over. By the hide sets, their names stay hidden in
what comes out of it. gcc and clang do what the text says. safecc used hide
sets until this note was written, and gave another result for macros that
recur by delaying a name; see the last section. That is a reason to write the
specification from the text.

### Conditionals, files and lines

`Parses` turns the lines of a file into the tree of §6.10p1, and `Exec` gives
the tree a meaning, with one rule for each kind of part:

```lean
/-- `Exec st parts st' out`: from the state `st` (the macros, the presumed
name and line), the parts give the tokens `out` and the state `st'`. -/
inductive Exec : State → List Part → State → List PTok → Prop
```

* *Text lines* that follow one another are replaced as one text, since the
  arguments of an invocation may go over lines (§6.10.3p10). A directive ends
  that text: the token after the last one is then the `#` of the directive,
  and no `(`. gcc and clang see it so too, also for a `(` at the start of an
  included file.
* *If-sections.* The rule names the group that is taken: the conditions of
  those before it are 0, its own is not. Nothing is asked of the conditions
  after it: C17 says that they are "processed as if they were in a group that
  is skipped" (§6.10.1p6, new since C11).
* *`#include`.* The files are a function from paths to texts. The built-in
  headers are the function that the compiler uses (`builtinHeader`): what they
  contain is the implementation's choice (§6.10.2p2, §7), and a mistake there
  is one in the library, not in phase 4.
* *Line numbers.* §6.10.4p2 counts the new-lines read "in translation phase 1
  while processing the source file to the current token". Phase 2 removes
  some of them. So phases 1 and 2 are stated on characters that carry the
  number of their line, and a token has the number of its first character.

### `#if` expressions

`IfVal` is a big-step relation on the derivation trees of `Grammar.lean` for
`constant-expression`, with a value and its type (`intmax_t` or
`uintmax_t`). An operand that is not evaluated has no premise about its
value, only about its type. An operation without a defined result has no rule.

As it is now: the arithmetic is that of the program's integers
(`DataModel.arith`), which the surface semantics uses and which was read against
§6.5 before; the two types are `MaxTy`. The relation is not about identifiers,
which are 0 by then. That the expression has one value needs that the grammar
gives the tokens one derivation. This is proved for the trees that have a type
(`derives_unique`), by the operators outside parentheses.

## What the standard leaves open

| Clause | What is open | In the specification |
|---|---|---|
| §6.10.3.4p4 | whether an invocation whose arguments reach over the end of a replacement is nested in it | `Choices.nested`: the rule `call` keeps the marks in `crossed` that it chooses. safecc keeps none |
| §6.10.3.2p2, §6.10.3.3p3 | the order of `#` and `##` | `Choices.paste` and `Choices.hashFirst`. safecc performs `#` first and `##` from the left (see below) |
| none | the white space around a macro that is replaced, which `#` can show | the textual reading: it stays. The standard does not say this; gcc does so, clang not always |
| §6.10.8.1 | the line of `__LINE__` in an invocation over several lines | `Choices.line`; safecc: that of the name. gcc and clang differ |
| §6.10.4p5, footnote 177 | the line number after `#line __LINE__`, which has two possible values | the line of the `__LINE__` itself |
| §6.10.2p3 | where a file is searched for | next to the file with the directive; then the built-in headers |
| §6.10.8.1 | the date and time if they are not available | fixed ones |
| §6.10.1p4 | whether a character constant has the value it has in the program | it has |
| §6.10.1p4 | a `defined` in an argument of a macro, as in `f(defined X)` | it is evaluated before the macros are replaced. One can also read that the token is then "generated as a result of this replacement process", which is undefined |
| §6.10.4p2 | the line of a token that a line splice cuts | that of its first character |

Where the standard is clear and compilers differ: a character constant has the type
`int` (§6.4.4.4p10), so in `#if` that of `intmax_t`. gcc and clang take it for
unsigned where plain `char` is unsigned, as on RISC-V, so that `'a' / -1` is 0
there and -97 here.

*The order of `##`.* With `1 ## e ## +`, joining from the left gives `1e` and
`1e+`; from the right, `e+` is no token and the behaviour is undefined. A
program with such a macro depends on an unspecified order. Two ways:

1. every order must give a token (each run of neighbouring operands is one).
   This is what the surface semantics does with unsequenced side effects. The
   function then has to reject such a macro; it takes it today, as gcc and
   clang do;
2. some order must. The function stays as it is, and the theorem says that
   the program is one of those that the standard allows.

Decided: neither. An implementation may choose the order, and gcc, clang and
safecc take it from the left. So the order is one of the choices of `χ`, and the
theorem is about the order from the left. A program that needs it has no meaning
with another conforming translator; the header of `Spec.lean` and the paper say
so. `safecc_tests/Macros.lean` proves both halves for the example.

## What is undefined

A relation says so by having no rule. The function must then not succeed, or
the proof fails. This is where proof helps most: a silent acceptance is what
tests find last. The cases:

| Clause | Case | Today |
|---|---|---|
| §5.1.1.2p1(4) | `##` forms a universal character name | rejected (new) |
| §6.4p3 | an unmatched `'` or `"` | rejected, but in a skipped group taken (see "What we take beyond the standard") |
| §6.10.1p4 | `defined` made by replacement, or in another form | rejected |
| §6.10.3p11 | a directive in the arguments | rejected |
| §6.10.3.2p2, §6.10.3.3p3 | `#` or `##` gives no token | rejected |
| §6.10.4p3 | a line number of 0 or above 2147483647 | rejected (new) |
| §6.10.8p2 | a predefined name, or `defined`, is defined or undefined | rejected (all names: new) |
| §6.10p9 | a non-directive is executed | rejected |

Constraint violations are treated the same way.

## The theorems

**Soundness**, which is the one that counts:

```lean
theorem preprocess_sound (h : preprocess t files path src = .ok out) :
    Phase4 t files path src out
```

It says nothing about a file that the function rejects. That it accepts what
it should stays a matter of tests, as for the parser.

**Uniqueness up to the choices.** A relation that is too loose makes soundness
worthless, and a proof does not show it. So the open choices are a parameter:
`Phase4 χ`, where `χ` answers each question of the table above. For a given
`χ` the output is unique:

```lean
theorem Phase4.unique (h1 : Phase4 χ t files path src o1)
    (h2 : Phase4 χ t files path src o2) : o1 = o2
```

With that, the examples of the standard are tests of the specification in
both directions. `example : Phase4 … out` follows from soundness and a
computation, and that nothing else is related follows from uniqueness. For
f(2)(9) of §6.10.3.4p4 the two results are proved for two `χ`.

Without a condition on `χ`, uniqueness is false, by design. For replacement it
is proved (`repl_unique`): the rules of `Repl` exclude each other, and an
invocation splits a text in one way. It does not find every premise that is
missing. A rule that gives a meaning to an undefined program still gives only
one. The premises of that kind have goals of their own, that a program has no
result: the wrong number of arguments, no `)`, `##` that gives no token or a
universal character name, `#` that gives no string literal.

**Not proposed now:** that replacement ends. It does, I believe: inside a
replacement fewer macros are available, and an invocation that reaches over an
end uses up a `)` of the text after it. For the hide sets this was open for
macros that take macro names as arguments (Chataing, Dolan, Scherer and
Yallop, POPL 2024, section 7). The function runs on fuel, and says so when it
has none left, so soundness does not need it.

## From the text to the executable

`runSource_exit` stays as it is. A new theorem starts earlier:

```lean
def runFile (t) (files : String → Option String) (path src : String) (ly …) :=
  parseFile t files path src >>= fun tu => runSource t path tu ly fuel d fpFuel

theorem runFile_exit (ht : t ∈ Target.all)
    (h : runFile t files path src ly fuel d fpFuel = .ok (o, v, m')) … :
    (∃ pts ts tu, Phase4 t files path src pts ∧ tokens t.dataModel pts = .ok ts ∧
      Derives .translationUnit ts tu ∧ runSource t path tu ly fuel d fpFuel = .ok (o, v, m')) ∧
    -- and the conclusion of runSource_exit, word for word
```

The first half says which program the second is about. No statement gets
weaker: the old theorem is a part of the proof of the new one.

Two things need care.

* *Files.* The driver reads files in `IO`, and `preprocess` runs in any monad
  for that. The theorem is about a pure function. I propose to make the
  function pure: it takes the files read so far, and gives the tokens, an
  error, or the path of the next file it needs. The driver calls it again with
  that file. Then the function that runs is the one that is proved.
* *Phases 5 to 7.* `tokens` is its own specification: a table of keywords and
  the reading of constants. (Since then it has one, `Phase7`; `15-tokens-and-names.md`.)

## What a wrong specification could hide

* *A misreading that the function shares*, since the same authors write both.
  Three of the faults below were of this kind: the white space, the arguments
  that are not replaced, the hide sets. Against it: the table of clauses
  above, the examples of §6.10.3.5 as theorems, and the comparison with gcc and
  clang, which stays.
* *A premise too many.* If a rule asks for more than the standard, the function
  must reject more, or the proof fails; it cannot be hidden, but valid
  programs may be lost. Tests see it.
* *A premise too few* makes the specification loose. Uniqueness finds most of
  it: with two rules for one text, it is false.
* *The headers and the predefined names* are taken from the function. A wrong
  `INT_MAX` is a fault that `Phase4` allows. The unit tests compare the headers
  with the data model.
* *The texts themselves*: that `files` is what the disk holds, and that
  characters are what an editor shows (phase 1 is implementation-defined).

As for the other parts of the specification, mutants should be planted in it
once it is there (`scripts/check-mutants.sh`, kind `spec`).

## Order of work and size

| Step | What | Lines, about |
|---|---|---|
| 1 | the specification, with the examples of the standard as goals | 450 |
| 2 | `Invokes`, `Subst`, `Pastes`, `Spells`: soundness | 500 |
| 3 | `Repl`: soundness of `expand` | 600 |
| 4 | `#if`: the parser against the grammar, the evaluator against `IfVal` | 600 |
| 5 | lines: phases 1 and 2 with line numbers, `Lexes` on them | 300 |
| 6 | `Exec` on the lines, with `#include`; the pure function in the form of `Exec`; uniqueness for given files | 900 |
| 7 | the driver's loop, `runFile` and `runFile_exit` | 200 |
| 8 | uniqueness | 500 |

All are done, in 1,100 lines of specification (half of them comments) and 7,200 of
proofs.

## What the specification found

Three faults that no test had shown, all on 2026-12-25 and before any proof:

| Clause | Fault |
|---|---|
| §6.10.3.2p2 | an argument kept the white space before its first token if the end of a replacement stood before that: `"[ a]"` for `"[a]"`. In the text of the specification the two are neighbours, and one asks which goes first |
| §6.4p1, p3 | the rules `Lexes` for phase 3 were too loose: they let a name be classed as any other character, and an unmatched quote be a token. The function was right |
| §6.4.4.4p9, §6.10.1p4 | a character constant that is out of the range of its type was accepted in `#if`: `u'\xfffff'` was 1048575. The program's constants were checked. Both now use one function |

## Steps 6 and 7: what changed in the design

* **No tree.** `Parses` was to turn the lines into the tree of §6.10p1, and
  `Exec` to give the tree a meaning. `Exec` speaks of the lines themselves:
  an if-section is the line `#if`, a group, and then the rest of the section
  (`Section`, or `Tail` if it is skipped), where a group (`Group`) is a list of
  lines in which every `#if` has its `#endif`. The split is unique as that of an
  invocation is (`group_unique`, `tail_unique`). A skipped group is a `Group` and
  nothing else is asked of it, which is what §6.10.1p6 says ("directives are
  processed only through the name"). An if-section that starts in one file and ends
  in another has no split.
* **The function has the form of `Exec`.** The old one worked through a list of lines
  and ends of files, with a stack of open conditionals. `exec` calls itself for a group
  and for an included file, and the proof is an induction on its fuel. The lines of a
  group are a loop, so a long file needs no stack.
* **Files.** `preprocess` is pure: its result (`Ask`) is the tokens, an error, or the path
  of a file and what to do with its text. So nothing is computed twice, unlike in the
  first plan, where the driver called the function again. The driver's loop (`Ask.go`)
  reads each path once and keeps its text. `go_ans` says that the result is that for any
  function from paths to texts that has the texts that were read, and
  `preprocess_sound` is about such a function.

**Limits.** There are three, each with a message (`limits`); nothing else that has a meaning is rejected
(below). `#include` may nest 200 deep, and groups that are processed 4,000 deep, all
files together; §5.2.4.1p1 asks for 15 and 63. Skipped groups have no
limit. 4,000 levels run on a stack of 512 KiB. The third are the steps, 100,000,000: one for each line, and
for each token that macro replacement looks at. A text gets those that the lines before it left, but does not
take its own from the lines behind it, so this bounds each text that is replaced and not a file. Until
2026-12-26 a text had 1,000,000 and 64 for each of its tokens, which 18 macros that each double
their argument used up; now it takes 25. Large texts (seconds of processor time, memory):

| Text | Result | Cost |
|---|---|---|
| 24 macros, each two uses of the one before | 16,777,216 tokens | 21, 1,284 MB |
| 25 of them | the message | 25, 869 MB |
| 40 of them | the message | 27, 482 MB |
| 40 function-like ones with an argument | the message | 68, 213 MB |

**Speed**, now and before (`-E`, seconds of processor time): 100,000 text lines with macros 20.4
and 20.4; 14,000 if-sections 2.5 and 2.7; 1,000 nested conditionals 0.04 and 0.04; 4,000 nested
0.14 and 0.27; 199 nested includes 0.16 and 0.16; 500 includes in a row 0.8 and 0.8. The lexer
takes most of it.

**What we reject beyond the constraints.** Undefined behaviour in phases 1 to 4, with the
clause in the message; so three things that gcc or clang take
(`tests/Run/reject/ACCEPTED.tsv`):

| Clause | Case |
|---|---|
| §6.10p5 | a vertical tab or form feed between the tokens of a directive that is processed (a constraint; clang takes it) |
| §6.10.6p2, §6.10.9p1 | `#pragma STDC` or `_Pragma("STDC ...")` with none of the three forms (gcc takes it) |
| §6.4.7p3 | `\`, `'`, `//` or `/*` in a header name, or `"` in one between `<` and `>` (both take `"a//b.h"`) |

**`#include` with such a character.** The delimiters are looked for in the characters of the line, so
`#include <F("b>c")>` has a `"` between its `<` and `>`. It is undefined whatever stands behind the `>`, and the
line is not macro-replaced (`HasForm`); gcc and clang look for a file `F("b`, too. Until 2026-12-26 both the
specification and `includeName` replaced `F` if such a name was not the whole line, and for
`#include <F("b>/*c")>` they differed. `#include <stdio.h> E` with an empty macro `E` is an
`#include` after replacement (§6.10.2p4), as before.

**`__VA_ARGS__`** can stand only in the replacement list of a macro with `...` (§6.10.3p5, a constraint). It was
taken in a `#pragma` until 2026-12-26. That it can neither come from `##` nor stand in the string of a
`_Pragma` is our reading, as p5 does not speak of them; gcc and clang reject both. In a group that is skipped
it may stand anywhere, for there only the names of the directives count (§6.10.1p6).

**What we take beyond the standard.** A `'` or `"` without its partner in a skipped group, as in
`don't`. It is undefined also there (§6.4p3), since phase 3 comes before the groups, but programs
have it and every compiler takes it. Phase 3 gives it as a token of a class of its own
(`Kind.lone`, `Lexes.lone`). A `Group` does not look at it, and nor does an `#elif` behind the group
that is processed. A line that is processed may not have it (`SLine.NoLone`), as a text line, also
between the parentheses of an invocation, or as a directive; the message is that of phase 3. The
string of a `_Pragma` may not either.

**`#elif` behind the group that is processed.** Its condition is not evaluated and may be
anything, `#elif 1 / 0 (` too. In C11 it was not clear whether it is evaluated; defect report
412 asked, and C17 has the answer in §6.10.1p6: "their controlling directives are processed as
if they were in a group that is skipped". In a skipped group only the name counts.

**A choice of the implementation that changed.** Tokens that make a header name after macro
replacement (§6.10.2p4) are spelled with a space where white space was. A space behind the `<`
was dropped before; now it is a part of the name, as for gcc.

## Would a second evaluator help?

The relation is tested against gcc only through the function. One could write a
second evaluator from the rules, and compare it with the function on the random
texts. It is not worth it, for what it could find is proved or lies elsewhere:

* Where both give a result, the results are equal. That is soundness and
  uniqueness together: any evaluator that follows the rules gives what
  `expandAll` gives. The same for `condValue` and `fileLines`.
* Where the relation gives a result that is not the standard's, the function
  gives it too, and the comparison of the function with gcc shows it.
* Where the function rejects a text and the relation gives it a meaning, there
  is something to find: a premise too few in the relation, or a valid text
  lost. The comparison with gcc shows the second kind (both reject the same
  texts today). For the first kind an evaluator would only help on texts that
  are undefined, and the random texts are made to be defined. The goals about
  texts without a result are for this, one for each premise of that kind.

A theorem does better than an evaluator there, and since 2026-12-26 there is one (next section).

## What is rejected has no meaning

`preprocess_complete`: if `Phase4` gives a file tokens, with the choices of safecc, `preprocess` gives them, or its error is
the message of a limit. `preprocess_iff`: it succeeds if and only if `Phase4` has a result and the error is none of
these. The proof has the form of the one of soundness, an induction on the steps: where they are used up the message is a
limit's. Each part is the other direction of a theorem that was there.

| File | What is read if it has a meaning |
|---|---|
| `Total.lean` | arguments, `#`, `##`, substitution, replacement (`expandAll_total`). The macros must have no parameter twice (§6.10.3p6), which `#define` sees to |
| `IfTotal.lean` | `defined`; an `#if` expression with a type is found by the parser, for which eight steps a token are enough (`parseIf_total`) |
| `DirectTotal.lean` | `#define`, header names, `#line`, pragmas |
| `GroupTotal.lean` | lines; `skipGroup` and `skipRest`; two definitions that are one for §6.10.3p2 are equal (`macro_inj`) |
| `ExecTotal.lean` | the directives, groups and files |

Before it, some 9,000 small texts were compared with clang (`-pedantic-errors`), enumerated from a few tokens for each
kind of directive. The texts and the plan of the proof showed three faults, two that took what
has no meaning and one that rejected what the specification took: the ones on `#include` and `__VA_ARGS__` above.
The proof itself showed none.

## What the testing found (2026-12-25)

Compared with gcc 14 and clang on some 240 small texts, the examples of the
standard, and random texts (`tests/Random/gen_macros.py`, now a part of
`scripts/difftest-random.sh`). These were wrong and are fixed, each with a
test:

| Clause | Fault |
|---|---|
| §6.10.3.4p2 | a name stayed hidden after its replacement was over (above): macros that recur by delaying a name gave other tokens |
| §6.10.3.1p1 | every argument was replaced, also one that is only stringized, pasted or not used; valid texts were rejected |
| §6.10.3.2p2 | white space was lost where a macro is replaced by nothing, and `#` showed it |
| §6.10.4p3 | `#line 010` was 8; `0x10`, `10u`, 0 and too large numbers were taken; the count was off after a directive over several lines |
| §6.10.4p4 | the file name was escaped twice in `__FILE__` |
| §6.10.2p3 | after `#line` with a name, files were searched for next to that name |
| §6.10.3p5 | `__VA_ARGS__` outside a variadic macro was taken |
| §6.10.1 | tokens after `#else` and `#endif` were taken when the group before was skipped |
| §6.6p3 | a comma operator in an operand that is not evaluated was rejected |
| §6.4.4.4p11 | `u` and `U` character constants were signed in `#if`, `L'\xffffffff'` was positive |
| §6.10.8p2 | the names of §6.10.8.2 and §6.10.8.3 could be defined and undefined |
| §5.1.1.2p1(4) | `##` could form a universal character name |

The first, the third and the line numbers changed what a program means without
a word. No executable of the test programs changes.

Left as they are: `$` in identifiers
is not accepted; `#pragma` is ignored.
