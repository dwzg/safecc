# From preprocessing tokens to the right tree

Design of two specifications that close the gap between phase 4 (`14-preprocessor.md`) and the
elaborator: phases 5 to 7 (`tokens`), and which derivation of the grammar is the right one where the
grammar of Annex A.2 gives more than one. Status: done. Of the second, the relation, its checker and theorem
(1) are done (`safecc/Front/Scoping.lean`, `ScopeCheck.lean`, `parse_sound`), and so is theorem (2)
(`safecc/Front/Scope/OneTree.lean`, `right_unique`). The first is done as well (section 2).

The second came first: the prototype of its checker found programs that got another meaning without
a message ("What the prototype found").

## 1. Which derivation is the right one

`parse_sound` says that the tree is a derivation of the tokens (`Derives`). The grammar is ambiguous,
so that is not enough: in `T * x;` it allows a declaration and a multiplication. The standard decides
in the text, by scopes (§6.2.1, §6.2.3, §6.7.8p3) and by some rules on single constructs.

### The relation

`Scoped Γ t Γ'`: read from left to right where `Γ` says which identifiers are typedef names, the tree
`t` obeys the rules, and `Γ'` holds after it. `Γ` is a list of scopes, the innermost first; a scope
is a list of ordinary identifiers, each a typedef name or not. Tags, members and labels have name
spaces of their own (§6.2.3p1) and do not occur in it. `Right ts t` is
`Derives translation-unit ts t ∧ ∃ Γ', Scoped initial t Γ'`.

| Node | Rule | Clause |
|---|---|---|
| `typedef-name: x` | `x` is a typedef name in `Γ` | 6.7.8p3 |
| `primary-expression: x` | `x` is not | 6.5.1p2 |
| `identifier-list` | none of its identifiers is | 6.9.1p6 |
| `enumerator` | declares its constant after its value | 6.2.1p7 |
| `init-declarator` | declares its name after the declarator and before the initializer; a typedef name if the specifiers have `typedef` | 6.2.1p7, 6.7.8p3 |
| `parameter-declaration` | declares its name after the declarator | 6.2.1p7 |
| `struct-declarator` | declares nothing: a member | 6.2.3p1 |
| `parameter-type-list`, `compound-statement` | a scope | 6.2.1p4, 6.8.2p2 |
| selection and iteration statements, and each substatement | a scope | 6.8.4p3, 6.8.5p5 |
| `function-definition` | declares its name; the scope of the parameter list next to the name, with all that is declared in the list, goes on in the body, and the rest of the declarator is outside | 6.2.1p4 |
| lists of specifiers | a type specifier, and a typedef name or an atomic type specifier only as the only one | 6.7.2p2 |
| `parameter-declaration` with a name | the name is not a typedef name in `Γ` that stands directly behind a `(` | 6.7.6.3p11 |
| `if (c) s else e` | `s` does not end in an `if` without `else` | 6.8.4.1p3 |
| every other node | its children, from left to right | |

Four readings, to be stated in the doc of the definition:

* **§6.7.6.3p11 and §6.8.4.1p3 look at what stands before, not behind.** "Can be treated as a typedef
  name" and "if that is allowed by the syntax" could be read as asking whether the rest of the
  program parses. `int f(int (T[const *]))` and an `else` that would fit an outer `if` only show the
  difference. Jourdan and Pottier (TOPLAS 2017, sections 2.2.1 and 2.4) discuss both and
  take the reading of gcc and clang, as we do.
* **An enumeration constant in an expression** is `primary-expression: identifier`, and not
  `constant: enumeration-constant`. The grammar has both for each such use. The syntax tree has one
  form for the two, and the elaborator looks the name up, so the choice has no influence on the meaning.
* **`_Atomic (`** begins a type specifier (§6.7.2.4p4). For `int _Atomic (x);`, where §6.7.2p2 excludes that,
  `Scoped` leaves the reading with a qualifier. The parser rejects both.
* **An identifier that is not declared** is not a typedef name. The elaborator rejects it (§6.5.1p2).

### The theorems

1. `parse ts = .ok tu → Right (tokens of ts) tu.tree`, in place of `parse_sound`: stronger, so the
   statement changes under the lock, and `parseFile_sound` and `runFile_exit` with it.
2. `Right ts t → Right ts t' → t = t'`. It does not speak of the parser.

(1) by a checker, as `Tree.check` does it for `Derives`: `parse` walks the tree once and
fails if a rule is violated, and the checker is proved sound for the relation. The cost is one more
walk, 0.4 s of 1.3 s of `parse` on a file of 99,000 lines with 11,000 functions. A fault of the parser is then a message and not another meaning.
The checker must not be the first to see an *invalid* program, so the parser gets messages for three
cases that it leaves to the elaborator or misses: a list without a type specifier (`const x;`), a type
specifier after a typedef name (`T unsigned x;`), and a typedef name in an identifier list that is not
its first (`f(a, T)`).

(2) by induction on the size of the smaller tree, over all symbols at once, in the form (`Same`): if two
right derivations of the same symbol start at the same place and in the same `Γ`, and what follows each cannot
continue it, they are the same. Two tables, on what a symbol begins with and what goes on with it
(`safecc/Front/Scope/First.lean`), are checked against `prods` by the kernel. With one lemma for a
node and one for the left-recursive lists they settle all but 16 of the 81 nonterminals. A look at the next token
sees whether an identifier is a typedef name, and in three cases one token more. By hand:

| Where | What decides | File |
|---|---|---|
| `( type-name )`: cast, compound literal, operand of `sizeof` | the `{` behind it | `Expressions` |
| an operand and an assignment | the unary expression that both begin with | `Expressions` |
| a parameter with a name, and without | 6.7.6.3p11 | `Declarators` |
| the end of a list of specifiers; `_Atomic (` | 6.7.2p2 | `Specifiers` |
| a label, and an expression or declaration | the `:` | `Labels`, `Nodes` |
| `else` | 6.8.4.1p3 | `OneTree` |
| a function definition, and a declaration | what follows the first declarator | `OneTree` |
| the parts of declarations | the specifiers first, then the tables | `Declarations` |

The alternative, to prove that the parser finds every right derivation, would give
(2) only for programs that it accepts, has the fuel and the state of the parser in each step, and is longer.

### What the prototype found

A checker of these rules, run on the 851 C files under `tests/`: 831 pass, 19 are rejected
by the parser (texts for the lexer and the preprocessor, and programs in `reject/`), one
(`reject/no_specifier.c`) has a list without a type specifier. On programs written for the
rules, against clang and gcc, four faults. Each gives some valid programs another meaning without a message:

1. **Parser: the enumeration constants of a parameter list were not in scope in the body.** After
   `typedef int T;`, in `int f(enum { T } e) { int x = 5; { T * x; x = 0; } return x; }` it took
   `T * x;` for a declaration; the program returned 5, and 0 with gcc and clang. Corrected: `PState.params`
   keeps the scope of the list next to the identifier, and `external` goes on in it.
2. **Elaborator: the same, for tags too.** With `struct s { char c; };` before it,
   `int f(struct s { int a, b; } *p) { return sizeof(struct s); }` gives 1, not 8.
3. **Elaborator: the selection and iteration statements are not blocks**, only their substatements:
   `enum { x = 1 }; { while (sizeof(enum { x = 2 }) == 4) break; return x; }` gives 2, not 1; the same with
   `if`, `switch`, `do` and `for` with an expression, and with tags. The parser was right here.
4. **Elaborator: a parameter is not in scope in the later parameters.** After `char T;`,
   `int f(int T, char (*p)[sizeof T]) { return sizeof *p; }` gives 1, not 4.

2 to 4 are corrected apart from this design. `Scoped` says what the elaborator has to do for ordinary
identifiers; that it does so is a theorem about the elaborator and no part of this step.

A generator writes programs in which three names are typedef names, objects, enumeration constants, members and
parameters in nested scopes. Of 867 programs that clang accepts, the parser rejected 511 before the correction
and misread 40 by the checker; now it misreads and rejects none.

### Goals, mutants, comparison

`safecc_tests/Scopes.lean`. Goals from the standard's examples: §6.7.8p6 (`unsigned t:4; const t:5; plain r:5;`, `t f(t (t));`,
`long t;`), §6.2.1p7, §6.7.6.3p11, §6.8.4.1p3. For each rule of the table one
program that obeys it and one derivation that `Derives` allows and `Scoped` does not. Mutants: each rule
dropped, a declaration before its initializer against after it, the scope of the parameters not kept in the body.
Comparison with gcc: `tests/Random/gen_scopes.py`, whose programs add up what each name means (`sizeof`, the
value of a constant). It becomes a suite of `scripts/difftest-random.sh` when the elaborator is corrected: of
200 programs, the compiler before all corrections gave 6 the value of clang.

### Estimate

| Part | Lines |
|---|---|
| relation and its doc | 310 (done) |
| checker, its soundness, `parse`, the three messages | 420 (done) |
| what holds behind a tree is unique | 150 (done) |
| goals, mutants, generator | 960 (done) |
| uniqueness of the tree | 3530 (done; the estimate was 1800 to 2500) |

The first four rows are a step of their own, and the one that protects programs. The uniqueness is most of the
work and shows that no rule is missing. Thinking it through has shown one already: `int _Atomic (T);` had two
derivations until the rule for §6.7.2p2 named atomic type specifiers.

## 2. Phases 5 to 7

`safecc/Front/TokenSpec.lean`: `Phase7 dm ps ts` says that the preprocessing tokens `ps` become the tokens
`ts`, each with its line. `tokens_iff`: `tokens` gives `ts` if and only if `Phase7` holds, so it is sound, rejects only
what has no tokens, and there is one result (`phase7_unique`). `runFile_exit_spec` is the end-to-end theorem
with `Phase7` in place of `tokens`, and with the tree as the only one that the text has.

* **Characters** (`CChars`; §6.4.4.4, §6.4.5, §6.4.3, §5.2.2): from the characters between the quotes to code points
  and the numbers of numeric escape sequences, each of these the longest one (p7).
* **Integer constants**: the spelling (`IntSpelled`, §6.4.4.1p1, p4), and the type as the first in the list of p5 that can
  represent the value (`IntType`).
* **Floating constants**: the form is the regular expression `floatRe`, which is a relation (`Matches`) and close to the
  grammar of §6.4.4.2. The token keeps its spelling, so rounding is no matter of these phases: the value is that
  of `Elab.Fp.literal`, which the semantics uses.
* **Character constants** (`CharSpelled`, p9 to p11), with what J.3.4 leaves to us.
* **String literals** (`StrSpelled`): as many as stand next to each other are one, each decoded by itself, all
  encoded with the prefix that they have together (`Joined`, §6.4.5p5).

In the specification as functions, which the compiler uses too: the values of digits and simple escape sequences, `ucnOk`,
`utf8`, `utf16` and `strUnits`, `multiChar`, and the tables of keywords, digraphs and types.

**What it found.** A literal without a prefix *before* one with a prefix was encoded by itself, since the function
knew only the prefixes before it: `sizeof("\u00e9" L"b")` was 16 and not 12. The rule for `StrSpelled` has one prefix
for all, and `tokens` did not meet it. A lone backslash at the end of a literal, which the lexer does not let through, is
now an error too.

Goals: `safecc_tests/Phase7.lean`, with the examples of §6.4.4.4p12 to p15 and §6.4.5p8 and the table of §6.4.4.1p5 for both
data models. Four mutants. Comparison with gcc and clang: `tests/Random/gen_tokens.py`.
