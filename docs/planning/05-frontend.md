# Front end: design (phase 3)

Status: draft (2026-12-11). This note fixes the stages of the front end,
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
     - `<stdarg.h>` and `<stddef.h>` name `__builtin_va_*` and
       `__builtin_offsetof`, which the elaborator must provide.
     - Speed: the lexer runs on derivatives without caching, about
       0.6 MB of text a second.
   - *To prove.* Nothing about the preprocessor is proved yet: it ends
     because it runs on fuel. Still open:
     - replacement terminates without running out of fuel;
     - every token of the output comes from the source, a header or a
       macro's replacement list;
     - a specification of §6.10.3 that `expand` is proved to meet.
3. **Phases 5 to 7: tokens.**
   - *Phases 5 and 6.* The values of character constants and string
     literals (§6.4.4.4, §6.4.5), and the concatenation of adjacent
     string literals.
   - *Phase 7.* Preprocessing tokens become tokens: keywords (§6.4.1),
     and integer and floating constants with their types (§6.4.4.1). A
     pp-number that is no constant is an error.
4. **Parsing.**
   - The phrase structure of Annex A.2 becomes a surface syntax tree.
   - A typedef name is told from an identifier by the scope of its
     declaration (§6.7.8p3), so the parser keeps the scopes.
   - *What is proved.* The parser is proved sound against an inductive
     transcription of the grammar. Its completeness is tested: the
     printer `safecc.C.Print` and the corpus are parsed back.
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
3. Phases 5 to 7, and the parser, for the subset of C the core language
   covers.
4. The elaborator. Then `safecc FILE.c` compiles a source file to an ELF
   executable (`Emit.elfFile`), and the corpus is written as C source
   instead of Lean terms.
