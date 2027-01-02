# What is done, and what is proved

The state of each part of safecc, with the names of the main theorems. What is
left is in the [open-work list](planning/08-open-work.md); what the theorems rest
on is in the [safety manual](safety-manual/README.md). The statements themselves
are recorded in [`statements.lock`](statements.lock).

**Contents:**
[the whole chain](#the-whole-chain) ·
[front end](#front-end) ·
[floating types](#floating-types) ·
[back end](#back-end) ·
[executable and machine](#executable-and-machine) ·
[devices](#devices) ·
[run-time checks](#run-time-checks) ·
[safe profile](#the-safe-profile) ·
[memory bound](#a-bound-on-memory) ·
[testing](#testing)

## The whole chain

| Theorem | What it says |
|---|---|
| `runFile_exit_spec` | From the text of a file: if `main` returns a value in the surface semantics, the process of the executable never fails and exits with it, with the device accesses of the source |
| `runFile_loop_spec` | For a `main` that does not return, as a control loop: the process never fails and never ends, if the source makes any number of turns of the loop (`LProg.Reaches`). The author of the program proves that with an invariant; `safecc_tests/Loops.lean` has examples |
| `driver_compile_exit_room` | The same as the first for the compiler's driver, with 64-bit integers on RV32 |
| `driver_compile_exit_fp` | The same with floating types |
| `SailBridge.runSource_sail` | From the C source to the Sail model of RISC-V |

These theorems are about programs in the *proved fragment*: those that the
surface semantics reads and the elaborator accepts.
`lake exe paper-fragment --why FILE` says whether a program is in it, and if not,
why.

The front end is proved in one direction. For a program that has undefined
behaviour the theorems say nothing.

## Front end

| Phase | Code | Proved |
|---|---|---|
| 1 to 3: lines and preprocessing tokens | `Front.Lex` | The tokens are the longest of the grammar of §6.4 |
| 4: the preprocessor | `Front.Preprocess` | Its result is what a specification of §6.10 gives (`preprocess_sound`), and it rejects no file that has a meaning, but for three named limits (`preprocess_iff`) |
| 5 to 7: tokens with their values and types | `Front.Token` | They are those of a specification of §6.4 (`tokens_iff`) |
| 7: the parser | `Front.Parse` | It gives the derivation of Annex A.2 that the standard means (`parse_sound`, `right_unique`), and accepts every program that has one, but for six named forms (`parse_iff`) |
| 7: the elaborator | `Front.Elab` | On the proved fragment, the core program means what the source means (`elab_peff`, `elab_lstmt`, `elabUnit_run`) |

**The elaborator** writes out every implicit conversion and checks the
constraints of clause 6. It rejects what it does not support, with the line of
the source. The meaning of the source is a semantics written from clauses 6.5 to
6.9 (`safecc.Front.Sem`). In it:

- unsequenced side effects on one object are undefined (§6.5p2);
- a defined program gives the same result in every order of evaluation that
  §6.5p3 allows;
- a run that goes on forever does so in the core program too.

The fragment has integers, pointers, arrays, structures, unions, bit-fields,
floating types, all statements, functions (with a variable number of arguments
too), pointers to functions, and initializers. Item 1 of the
[open-work list](planning/08-open-work.md#1-the-elaborator-proved) has the full
list.

**64-bit integers on RV32** become pairs of words before the program is
compiled (`safecc.Front.Wide`). That step is proved, with the memory that the
added functions need set aside.

Design: [front end](planning/05-frontend.md),
[preprocessor](planning/14-preprocessor.md),
[tokens and parser](planning/15-tokens-and-names.md),
[64-bit integers](planning/11-wide.md).

## Floating types

`float`, `double` and `long double` (binary128) are computed by functions on
their IEEE 754 encodings. These are proved against a model in Lean
(`safecc.C.Ieee`; `fp_correct`, `fp_correct128`), and the end-to-end theorem covers
programs that use them (`driver_compile_exit_fp`), but for a few operations.

Design: [floating types](planning/09-floats.md).

## Back end

Ten passes and three that simplify lead from the core language to linked
RISC-V instructions. Each is proved correct by a forward simulation, and the
theorems compose:

- `Compiler.Pipeline.toRv_correct`: for a core program that does not fail, the
  code does not fail, halts exactly when the program terminates, with its exit
  status, and its trace is the program's accesses to devices.
- `compile_correct` states this for the compiler as one function from a core
  program to an ELF file (`safecc.Compiler.compile`).

They start from an abstract machine, which is proved equivalent to the reference
interpreter (`safecc.C.Machine.runProgram_iff`). Its memory model has provenance, as
in TS 6010.

Design: [semantics](planning/03-semantics.md), [compiler](planning/04-compiler.md).

## Executable and machine

- **Machine.** `safecc.Rv` is a small model of RV64 and RV32 that fetches and
  decodes its instructions from memory. The decoder is proved to undo the
  encoder. Misaligned accesses are faults, so the theorems say that there are
  none.
- **ELF.** A loader that reads the file gets back the image that was written, and
  its bytes are the start state of the back end's theorem. From every state a
  loader makes of it, the process calls Linux's `exit` exactly when the C program
  terminates, with its exit status (`toRv_elf_exit_correct`).
- **Sail.** `bridge/` proves that our machine agrees with the Sail model of
  RISC-V on RV64 and RV32, from the model's reset to the environment call that ends
  the program.

Design: [Sail bridge](planning/06-sail-bridge.md),
[the bridge on RV32](planning/13-bridge32.md).

## Devices

`--device BASE:SIZE[:WIDTH]` and `--top ADDR` lay the executable out for a
platform with memory-mapped devices. A program reaches them by volatile accesses
through pointers made from integers. The theorems say that the accesses of the
machine are those of the source, in order and with their values.

`safecc --run-surface --trace` prints the accesses of the source, and
`safecc --run --trace` those of the core program. The programs of `tests/Device`
write to the UART of QEMU's `virt` machine and run there without an operating
system.

Design: [`volatile` and devices](planning/10-volatile.md).

## Run-time checks

With `--checked`, an arithmetic operator whose operands make it undefined ends the
program with status 134: signed overflow, division by zero, a quotient or shift
that cannot be represented, a shift count out of range.

`compileChecked_correct` is the theorem of the compiler for the semantics in which
these operations end the program. Every other undefined behaviour is still
excluded by its hypothesis. On RV32 the checks of 64-bit arithmetic are in the
functions that it is lowered to (`Front.Wide.lowered_behaves`).

## The safe profile

A program that `--safe` accepts fails in the checked semantics only by running out
of memory (`safecc.Safe.checked_fault`). So the theorem holds for it with that one
assumption (`compileSafe_correct`), and nobody has to reason about undefined
behaviour.

From the C source (`driver_compileSafe_src`, for programs of one file): if `main`
returns a value, the executable exits with it, or a check has ended it with status
134. Where the inserted checks can fire on undefined behaviour only, it exits with
the value. `safecc --profile FILE` says which of the two holds.

### What the profile has

**Objects**
- integers and floating types, automatic or of static storage duration;
- arrays and structures of them, nested in each other, also as values that are
  assigned, passed and returned;
- unions whose members overlap only where they have integer objects of one size;
- objects that may be read before they are assigned, if their address is taken:
  they are set to zero, and a note names them;
- arrays that a loop fills before they are read.

**Pointers**
- parameters that point to an object, a member or an element;
- counted parameters, `T *__counted_by(n) p` from `<safecc.h>`, and arrays whose
  size every call shows or the parameter declares (`T a[static 4]`);
- pointers that move through an array (`for (p = a; p != a + n; p++)`,
  `while (n--) *d++ = *s++`), one past its end included, with `<` and `p - s`;
- null pointers, comparisons with `==` and `!=`, and pointers returned by
  functions;
- parameters through which a function assigns an object of its caller;
- pointers stored in objects, if they are null or point to objects of static
  storage duration or to functions: lists and trees over a static array, tables
  of pointers and of functions;
- pointers of a function to its own objects;
- parameters that are pointers to functions.

**Everything else**
- all statements, `switch` and `goto` included;
- the registers of devices, as `*(volatile T *)ADDRESS` or as members of a
  structure there.

Side effects may not be unsequenced with each other or with a read of their
object (`i = i++`).

### What is checked at run time

The index of an array, the count of a counted pointer where it is not known, null
where a stored pointer is used, a pointer that moves too far, integer arithmetic,
and conversions of a floating value to an integer type that does not have it. A
check that fires ends the program with status 134.

### When an accepted program is still rejected

The theorem compares the program with the inserted checks to the one without them
(`Front.Guard.relProgram`). Where this comparison fails, `--safe` and `--bounded`
reject the program. That is a limit of safecc, not a mistake in the program. One
case is known: a value of a character type passed for a count of a character type;
write `n + 0`.

Design: [the safe profile](planning/07-safe-profile.md).

## A bound on memory

`--bounded` computes the bytes of automatic objects and frames along the deepest
chain of calls and blocks (`safecc.Safe.memBound`). It needs a program without
recursion and without calls through pointers. If the layout has room for the bound,
the theorem needs no assumption on the execution any more
(`compileBounded_correct`): the executable does not fail, and behaves as the C
program does.

## Testing

Proofs do not say that a specification is the right one, so:

- the interpreters, gcc, clang and the executables under QEMU have to agree on the
  programs of `tests/Run` and `tests/Link`, and on random programs;
- each pass is compared with the interpreter;
- the c-testsuite and the torture tests of GCC are run from their own
  repositories;
- planted bugs show whether the proofs and the tests notice mistakes
  (`scripts/check-mutants.sh`).

The [paper](../paper/README.md) has the numbers.
