# Front end: design (phase 3)

Status: draft (2026-12-12). This note fixes the stages of the front end,
from a source file to the core language (`safecc.C.Syntax`) that the
semantics and the compiler take, and what is proved about each.
Clean-room rule: the front end is designed from the C17 standard and the
papers in `docs/provenance.md`.

## Stages

The front end follows the translation phases of C17 §5.1.1.2p1.

1. **Phases 1 to 3: lexing** (`safecc.Front.Lex`). Done.
   - *Phase 1.* Trigraphs are replaced (§5.2.1.1).
   - *Phase 2.* Line splices are deleted.
   - *Phase 3.* The text becomes preprocessing tokens, white space,
     comments and new-lines.
   - Each class of preprocessing token is a regular expression
     transcribed from the grammar of §6.4. The lexer finds the longest
     prefix that is a preprocessing token (§6.4p4), with a matcher based
     on the derivatives of regular expressions (`safecc.Front.Regex`).
   - *What is proved.*
     - The matcher is correct (`accepts_iff`).
     - The longest-prefix search is correct (`longestPrefix_some`).
     - A successful lex meets the declarative specification `Lexes`
       (`lex_sound`): the items' spellings are the text, each token is in
       its class, and no longer prefix is a preprocessing token.
   - *Tested.* `scripts/difftest-run.sh` checks the tokens against
     clang's, on the corpus and on `tests/Lex`.
   - *Implementation-defined choices.*
     - Source characters are Unicode scalar values, read as UTF-8.
     - A carriage return before a new-line ends a line.
     - Identifiers take no characters beyond those of §6.4.2.1 and
       universal character names.
   - *Errors.* A source file that does not end in a new-line, an unmatched
     quote (§6.4p3) and an unterminated comment are reported.
2. **Phase 4: preprocessing** (`safecc.Front.Preprocess`). Done, tested,
   not yet proved.
   - *Directives.* `#define` and `#undef` (object-like and function-like
     macros, `#` and `##`); `#if`, `#ifdef`, `#ifndef`, `#elif`, `#else`
     and `#endif`, with the constant expressions of §6.10.1
     (`safecc.Front.PPExpr`, in `intmax_t` and `uintmax_t`; overflow and
     division by zero are errors); `#include`; `#line`, `#error`,
     `#pragma` (ignored) and the null directive. Any other directive is
     an error.
   - *Macro replacement* follows §6.10.3. A token that names a macro
     being replaced carries a hide set and is never replaced again
     (§6.10.3.4p2). The arity of a call is checked as C17 states it: a
     variadic macro needs more arguments than named parameters.
   - *Predefined macros* (§6.10.8): `__STDC__`, `__STDC_HOSTED__` (0),
     `__STDC_VERSION__` (`201710L`), `__LINE__`, `__FILE__`, `__DATE__`
     and `__TIME__` (fixed, so builds are reproducible),
     `__STDC_UTF_16__`, `__STDC_UTF_32__`, the `__STDC_NO_*__` macros
     for atomics, complex, threads and VLAs, and `__riscv` and
     `__riscv_xlen`.
   - *Headers.* The freestanding headers of §4p6 (`<float.h>`,
     `<iso646.h>`, `<limits.h>`, `<stdalign.h>`, `<stdarg.h>`,
     `<stdbool.h>`, `<stddef.h>`, `<stdint.h>`, `<stdnoreturn.h>`) are
     built in (`safecc.Front.Headers`). They are generated from the
     target's data model, so they agree with the J.3 profile. A quoted
     `#include` is looked up first next to the including file.
   - *Header names* (§6.4.7) are read from the spelling of the tokens
     after `#include`, or from their replacement (§6.10.2p4).
   - *Tested.* `safecc -E FILE` prints the result. `scripts/difftest-run.sh`
     checks that its tokens are clang's on `tests/Preprocess`, which has
     the examples of §6.10.3.5. Unit tests are in
     `safecc_tests/Preprocess.lean`.
   - *Not done.*
     - `_Pragma` (§6.10.9).
     - `<stdarg.h>` names `__builtin_va_*`, which the parser and the
       elaborator do not know yet.
     - Speed: the lexer runs on derivatives without caching, about
       0.6 MB of text a second.
   - *To prove.* Nothing about the preprocessor is proved yet: it ends
     because it runs on fuel. Still open:
     - replacement terminates without running out of fuel;
     - every token of the output comes from the source, a header or a
       macro's replacement list;
     - a specification of §6.10.3 that `expand` is proved to meet.
3. **Phases 5 to 7: tokens** (`safecc.Front.Token`). Done, tested.
   - *Phase 5.* The characters and escape sequences of character
     constants and string literals become values (§6.4.4.4, §6.4.5). A
     universal character name is checked against §6.4.3p2, a numeric
     escape against the range of its element type (§6.4.4.4p9).
   - *Phase 6.* Adjacent string literals are concatenated (§6.4.5p5),
     after phase 5, so `"\x12" "3"` has two elements.
   - *Phase 7.* Preprocessing tokens become tokens (`Token`): keywords
     (§6.4.1), identifiers, integer constants with the type of §6.4.4.1p5
     for the target's data model, character constants with their value
     and type, string literals with their elements, and punctuators
     (digraphs as their equivalents, §6.4.6p3). Floating constants are
     recognised (§6.4.4.2) and kept as spelled; the elaborator will
     reject them while the core language has no floating types. A
     pp-number that is no constant, an integer constant too large for
     its types (§6.4.4p2) and a stray character are errors (§6.4p2).
   - *Implementation-defined choices* (J.3.4).
     - The execution character set is Unicode: UTF-8 in character
       strings, UTF-16 in `char16_t` strings, code points in `wchar_t`
       (`int`) and `char32_t` strings.
     - A character constant of several characters, or of a character
       that is not one byte, is an error.
     - String literals with different prefixes are not concatenated.
   - *Tested.* `safecc --tokens FILE` prints the tokens. Unit tests are
     in `safecc_tests/Token.lean`.
4. **Parsing** (`safecc.Front.Grammar`, `safecc.Front.Ast`,
   `safecc.Front.Parse`). Done, proved sound.
   - *The grammar.* `Grammar.rules` is a table of the productions of
     Annex A.2, all of them, one line for each as the standard writes
     them; an optional symbol (§6.1p1) is an item of its own kind.
     `Derives s ts t` says that the symbol `s` derives the tokens `ts`
     with derivation tree `t`.
   - *The syntax tree* (`Ast`) is what the elaborator will read:
     expressions, declarations, statements, as written. Each syntax tree
     stands for one derivation tree (the functions named `tree`), so it
     keeps the parentheses, the order of the specifiers and the
     trailing commas.
   - *The parser* is a recursive descent parser on fuel; binary
     operators are read by their levels.
   - *Typedef names.* A typedef name is told from an identifier by the
     scope of its declaration (§6.7.8p3), so the parser keeps the
     scopes of the ordinary identifiers: file scope, blocks (also those
     of selection and iteration statements, §6.8.4p3, §6.8.5p5),
     function prototypes, and a function's parameters in its body. A
     declarator's identifier is in scope from the end of the declarator
     (§6.2.1p7). In declaration specifiers an identifier is a typedef
     name only if no type specifier came before (§6.7.2p2), and in a
     parameter declaration an identifier that can be a typedef name is
     one (§6.7.6.3p11).
   - *What is proved.* `parse_sound`: if `parse` returns a syntax tree,
     its tree is a derivation of the tokens from `translation-unit`.
     - The proof is by checking each result: `parse` runs the parser,
       builds the derivation tree and checks it against the table
       (`Tree.check`, which looks at each node once), and compares its
       leaves with the tokens. `Tree.check_sound` proves that a tree
       that passes is a derivation.
     - So the theorem does not depend on how the parser is written, and
       stays true when the parser changes. What it costs: one more pass
       over the tree, and a parser bug shows as an internal error on
       that input, not as a wrong tree.
     - The grammar is ambiguous where `typedef-name` is an identifier.
       The theorem says the result is *a* derivation; that it is the
       one §6.7.8p3 means is the scope rule above, which is tested.
   - *Not proved.* Completeness: that every derivable token string is
     accepted (with the scope rule). It is tested: the corpus, as
     `safecc.C.Print` writes it, and `tests/Parse` are parsed in
     `scripts/difftest-run.sh` (`safecc --parse FILE` prints the
     derivations), and `safecc_tests/Parse.lean` has the cases of the
     typedef rule and the syntax errors.
   - *Not accepted yet.* Generic selections (§6.5.1.1), `_Atomic (
     type-name )` (§6.7.2.4), `static` and `*` in array declarators
     (§6.7.6.2), identifier lists and declaration lists (functions
     without a prototype, §6.7.6.3, §6.9.1; `()` is accepted), and the
     built-ins of `<stdarg.h>`, which are not in the grammar.
   - *Headers.* `offsetof` is now `((size_t)&((type *)0)->member)`,
     which is in the grammar; the elaborator has to take it as an
     integer constant expression (§6.6p10).
5. **Elaboration.**
   - The surface tree becomes the core language. Every implicit
     conversion is made explicit (03-semantics, decision 1), constant
     expressions are folded, and the constraints of clause 6 are
     checked.
   - The elaborator defines the meaning of the surface syntax, clause by
     clause, so it is reviewed against the standard and tested
     differentially (the interpreter against gcc and clang), as the
     interpreter is.

## Order of work

1. Phases 1 to 3. Done: `safecc.Front.Regex`, `safecc.Front.Lex`
   (`lex_sound`), the driver's `safecc --lex FILE`, unit tests in
   `safecc_tests/Lex.lean`, and the comparison with clang in
   `scripts/difftest-run.sh`.
2. Phase 4. Done: `safecc.Front.Preprocess`, `safecc -E FILE`, unit
   tests and the comparison with clang. Its proofs are open (above).
3. Phases 5 to 7 and the parser. Done: `safecc.Front.Token`,
   `safecc.Front.Grammar` (the table of Annex A.2 and `check_sound`),
   `safecc.Front.Ast`, `safecc.Front.Parse` (`parse_sound`), the
   driver's `safecc --tokens FILE` and `safecc --parse FILE`, unit tests
   and the corpus in `scripts/difftest-run.sh`.
4. The elaborator. Then `safecc FILE.c` compiles a source file to an ELF
   executable (`Emit.elfFile`), and the corpus is written as C source
   instead of Lean terms.
