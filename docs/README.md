# Documentation

New here? Read the [README](../README.md) first, then
[what is done and proved](status.md).

## Using safecc

| Document | For |
|---|---|
| [Status](status.md) | What each part does, what is proved about it, and what the safe profile accepts |
| [Safety manual](safety-manual/README.md) | What is trusted, implementation-defined behaviour, rules for interrupt handlers |
| [The paper](../paper/README.md) | The whole story, with measurements; CI builds the PDF |

## Working on safecc

| Document | For |
|---|---|
| [Contributing](../CONTRIBUTING.md) | Rules: sign-off, clean room, trust discipline, checks before a push |
| [Open work](planning/08-open-work.md) | What is left, known deviations, state of the audit findings |
| [Provenance](provenance.md) | The sources that each component was designed from |
| [Audits](audits/README.md) | Readings of the theorem statements against the standard |
| `statements.lock`, `statements-under.lock` | The locked theorem statements and what they rest on; written by `scripts/check-statements.sh` |

## Design notes

Each note was written when the work began and has grown with it. The first lines
say what its state is. Files keep their names, since comments in the code refer to
them.

**From the source to the core language**

| Note | Subject |
|---|---|
| [05 Front end](planning/05-frontend.md) | The translation phases, the elaborator, and what is proved of each |
| [14 Preprocessor](planning/14-preprocessor.md) | A specification of §6.10 and its proof |
| [15 Tokens and names](planning/15-tokens-and-names.md) | Phases 5 to 7, and which derivation of the grammar is meant |
| [09 Floating types](planning/09-floats.md) | `float`, `double` and `long double` in the theorems |
| [10 `volatile`](planning/10-volatile.md) | Volatile objects and the registers of devices |
| [11 64-bit integers on RV32](planning/11-wide.md) | How they become pairs of words |
| [12 Variable arguments](planning/12-variadic.md) | `...` and `<stdarg.h>` |
| [16 Implementation objects](planning/16-implementation-objects.md) | The objects that the elaborator adds |

**From the core language to the machine**

| Note | Subject |
|---|---|
| [03 Semantics](planning/03-semantics.md) | Core language, memory model, undefined behaviour |
| [04 Compiler](planning/04-compiler.md) | The correctness theorem, the passes, ELF, run-time checks |
| [06 Sail bridge](planning/06-sail-bridge.md) | Our machine and the official model of RISC-V |
| [13 Sail bridge on RV32](planning/13-bridge32.md) | The same for RV32 |

**The safe profile**

| Note | Subject |
|---|---|
| [07 Safe profile](planning/07-safe-profile.md) | The profile, its check and its proof, stage by stage |

**How the project began**

| Note | Subject |
|---|---|
| [01 Foundations](planning/01-foundations.md) | Which standard, which language, what to trust (December 2026) |
| [02 Decisions](planning/02-decisions.md) | Licence, scope, bounds safety, IEC 61508 |
| [Paper outline](paper/outline.md) | The first outline of the paper, superseded by `paper/` |
| [Agent log](paper/agent-log.md) | Where the AI agent went wrong, and how it was found |
