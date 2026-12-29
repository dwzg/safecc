# safecc

A formally verified C17 compiler for RISC-V, written and proved in Lean 4.
**Status: compiles C source files to RISC-V executables; the back end is
verified against a model of RISC-V, the front end is tested.** The
repository has:
- C17 integer types and struct layout for RISC-V;
- a provenance-based memory model (TS 6010);
- an elaborated core language;
- an executable reference interpreter that detects UB;
- an abstract machine (small-step semantics), proved equivalent to the
  interpreter, against which compiler correctness is stated;
- ten compiler passes and three that simplify, from the core language to
  linked RISC-V instructions, each proved correct by a forward simulation; their
  theorems compose (`safecc.Compiler.Pipeline.toRv_correct`): for a
  program of the core language that does not fail, the code does not fail, halts exactly when
  the program terminates, with its exit status, and produces the
  program's device accesses as its trace;
- a small machine model of RV64 and RV32 (`safecc.Rv`), which fetches
  and decodes its instructions from memory and against which the last
  pass is proved, an instruction encoder with a proved decoder, and an
  assembly printer;
- an ELF writer, with the proof that a loader reads back the image it
  wrote, and the executable of a linked program, whose loaded bytes are
  proved to be the start state of the last pass's theorem; from any
  state a loader makes of it, the process calls Linux's `exit` exactly
  when the C program terminates, with its exit status
  (`toRv_elf_exit_correct`);
- the start of the front end: translation phases 1 to 3 (trigraphs, line
  splices, preprocessing tokens), proved to produce the longest tokens of
  the grammar of §6.4 (`safecc --lex FILE`), and phase 4, the
  preprocessor, with the freestanding headers built in (`safecc -E FILE`;
  tested against gcc and clang), whose tokens are proved to be those that §6.10
  gives (`preprocess_sound`), and which is proved to reject no file with a
  meaning, but for three named limits (`preprocess_iff`); phases 5 to 7, the tokens with
  the values and types of their constants, proved to be those of a
  specification of §6.4 (`safecc --tokens FILE`, `tokens_iff`); and
  the parser, proved sound against a table of the grammar of C17
  Annex A.2 and the rules that say which derivation is meant, as those
  for typedef names, and proved to accept every program with such a
  derivation but for six named forms (`safecc --parse FILE`, `parse_sound`,
  `parse_iff`);
- the elaborator, from syntax trees to the core language, with every
  implicit conversion written out and the constraints of clause 6
  checked (tested against gcc and clang; what is not supported is
  rejected, with the line of the source); proved, so far, on integer
  expressions whose operands may assign to, increment or decrement
  integer objects, with the unsequenced side effects of §6.5p2
  undefined and every order of evaluation of operands (§6.5p3) giving
  the same result, on pointers, arrays and the members of structures
  and unions in expressions without side effects and in an
  assignment, compound assignment, `++` or `--` through them, and on the statements `if`, `while`, `do`, `for`,
  `break`, `continue`, `switch`, labels, `goto`, `return`, blocks and
  expression statements built from those expressions: a semantics of them written from clauses 6.5
  and 6.8 (`safecc.Front.Sem`) and the theorems that the core code the
  elaborator gives has their value, side effect, undefined behaviour
  and way of completing, and runs forever where they do (`elab_int`,
  `elab_assign`, `elab_eff`, `elab_ptr`, `elab_pasg`, `elab_peff`,
  `elab_stmt`, `elab_pstmt`, `elab_lstmt`); `float`, `double` and `long double` (binary128) are computed by functions on
  their IEEE 754 encodings, proved against a model in Lean
  (`safecc.C.Ieee`); programs with them are covered by the
  end-to-end theorem `driver_compile_exit_fp`, but for a few operations
  (docs/planning/09-floats.md);
- the compiler as one function from a core program to an ELF executable
  (`safecc.Compiler.compile`), with the theorem of the passes stated for
  it (`compile_correct`), and the driver: `safecc FILE... -o OUT` compiles
  C source files, each a translation unit of the program, and
  `safecc --run FILE...` runs the program in the interpreter of the
  semantics, which reports undefined behaviour. On RV32 the compiler
  takes the program after 64-bit integers have become pairs of words
  (`safecc.Front.Wide`), which is proved but for volatile 64-bit
  integers, with the memory that the added functions need set aside
  (`driver_compile_exit_room`). For a program whose `main` does not return,
  as a control loop, `runFile_loop_spec` says that the process never fails and
  never ends, if the source makes any number of turns of the loop, which may be in
  `main` or in a function that it calls
  (`LProg.Reaches`), which its author proves with an invariant
  (`safecc_tests/Loops.lean`);
- devices: the executable is laid out for a platform with memory-mapped
  devices (`--device BASE:SIZE[:WIDTH]`, `--top ADDR`;
  `Compiler.Layout`), which a program reaches by volatile accesses
  through pointers made from integers, and the theorem of the compiler
  says that the accesses of the machine to the devices are those of the
  core program, in order and with their values; from the C source too, whose
  semantics has the same devices (`runFile_exit_spec` for the answers that the run is computed with,
  `runFile_loop_spec` for every answer). `safecc --run-surface --trace`
  prints the accesses of the source, `safecc --run --trace` those of the core program. The programs of `tests/Device` write to the UART of
  QEMU's `virt` machine: their executables run there without an
  operating system, on RV64 and RV32;
- run-time checks for integer arithmetic (`safecc --checked FILE... -o
  OUT`, `safecc.Compiler.compileChecked`): where an arithmetic operator
  is applied to operands on which the standard leaves it undefined
  (signed overflow, division by zero, a quotient or shift that is not
  representable, a shift count out of range), the program ends with
  exit status 134 instead. The theorem (`compileChecked_correct`) is
  that of the compiler, for the C semantics in which these operations
  end the program (`cChecked`); every other undefined behaviour is still
  excluded by its hypothesis. As without the checks, it is about the
  programs of the proved fragment. `safecc --run --checked FILE...` runs
  that semantics. On RV32 the checks of 64-bit arithmetic are in the
  functions it is lowered to, which is proved
  (`safecc.Front.Wide.lowered_behaves`), but for volatile integers of 64 bits;
- the first stages of the safe profile (`safecc --safe FILE... -o OUT`,
  `safecc.Safe.check`): programs of functions and objects of integer
  types, automatic or of static storage duration, with `switch`, and
  arrays and structures of integers, nested in each other, of static and
  of automatic storage duration (`const` tables and strings among them),
  whose indices are checked at run time (an index outside its array ends
  the program with status 134), parameters that point to such
  objects (`T *p`, `const T *p`: the address of an assigned object, of a
  member or of an element is passed), and structures assigned, passed
  and returned as values, which brings the 64-bit integers of RV32 into
  the profile, and counted pointers (`T *__counted_by(n) p`, from
  `<safecc.h>`: a parameter that points to the first of `n` elements,
  whose subscripts are checked against `n`, and whose callers pass an
  array or another counted pointer with a count that is checked where
  it is not known, or the pointer moved on by a constant for the
  elements that are left, as in `sum(p + 1, n - 1)` and, for an array,
  `sum(a + 1, 3)` or `sum(&a[4], 0)`), and arrays passed without a count where every call shows
  the same number of elements or the parameter is declared with it (`T a[static 4]`), and pointers that move through an array that
  the function names or through the elements of a counted parameter
  (`for (p = a; p != a + n; p++)`, `while (n--) *d++ = *s++`, `f(p + i, n - i)`, `return p - s`:
  a pointer may be one past the last element, C17 6.5.6p8, be compared by `<` and
  subtracted; reading through it there, or moving it further, ends the program
  with status 134), and the registers of the platform's devices
  (`*(volatile T *)ADDRESS` and the members of a structure there, with
  `--device`: the check knows each access goes to a register of a
  device), and arrays of automatic storage duration that a loop
  fills before they are read, by an index or a pointer that moves (the check follows the
  loop iteration by iteration), and objects of automatic storage duration that may be read before they are
  assigned, if their address is taken (they are set to zero, and a note names them), and `goto` (each label checked from what every jump to it
  brings), and unions whose members overlap only where they have integer
  objects of one size, and null pointers (compared with a null pointer,
  and checked where `*p` is applied), and pointers compared with each
  other by `==` and `!=`, or with the address of an object of static
  storage duration or of a part of what a pointer points to, and objects of pointer type of a function
  assigned the pointers it holds, or the address of an object of static
  storage duration (a string literal among them) or of a part of what a
  pointer points to, or the pointer a function returns (a null pointer
  or the address of an object of static storage duration), which may
  also be passed on at once or compared, and
  out-parameters (a function that
  assigns the whole object a parameter points to before it reads it, on
  every path, may be passed the address of an unassigned object, which
  the caller then reads, and may pass its own out-parameter on), and
  parameters that are pointers to functions (`int (*f)(int)`: called,
  or passed on; a function of the program of that type is passed for
  one), and pointers stored in structures, arrays and objects of static storage
  duration, if they are null or point to objects of static storage duration
  (lists and trees over a static array of nodes, tables of pointers; `p->next->key` is
  checked against null at each step) or to functions of the program (tables of functions; a call through
  a stored pointer is checked against null), and pointers of a function to its own objects (`int *p = &x;
  *p = 2;`, for an object declared before the pointer in its block or one
  around it, read, assigned or passed through the pointer), and `float`,
  `double` and `long double` wherever an integer type may stand (a conversion to an
  integer type that does not have the value, C17 6.3.1.4p1, ends the
  program with status 134); without other
  pointers; and no side effects unsequenced with each other or with
  a read of their object (`i = i++`, C17 6.5p2).
  A program the check accepts
  fails in the checked semantics
  only by running out of memory (`safecc.Safe.checked_fault`), so the
  theorem of the compiler with run-time checks holds for it with that
  one assumption on its execution (`compileSafe_correct`): no reasoning
  about undefined behaviour is left to the user. From the C source: if
  `main` returns a value in the surface semantics, the executable that
  `--safe` writes exits with it, or a check has ended it with status 134
  (`safecc.Safe.driver_compileSafe_src`); where the inserted checks can
  only fire on undefined behaviour of that semantics, it exits with the
  value. This holds for programs of one file. The theorem asks for a comparison of
  the program with checks and the one without
  (`safecc.Front.Guard.relProgram`), and `--safe` and `--bounded` reject a program
  for which it fails, which is a limit or a fault of safecc, not of the program: where a value
  of a character type is itself passed for a count of a character type (write `n + 0`).
  `safecc --profile FILE...` says
  whether a program is in the profile, and what the comparison gives;
- a bound on the memory a program takes (`safecc --bounded FILE... -o
  OUT`, `safecc.Safe.memBound`): the bytes of objects with automatic
  storage duration and of frames along the deepest chain of calls and
  blocks, for a program whose functions do not call each other in a
  cycle and that calls no function through a pointer. For a program in the safe profile whose bound the layout has
  room for, the theorem of the compiler holds with no assumption on the
  execution left (`safecc.Safe.compileBounded_correct`): the executable
  does not fail, and behaves as the C program does. `safecc --profile`
  prints the bound.

The interpreter is differentially tested against gcc and clang, and the
passes against the interpreter on that corpus, on RV64 and RV32. The
executables of the corpus also run under QEMU's RISC-V emulation. The C
programs of `tests/Run` and, with several translation units, of
`tests/Link` go through the whole compiler from source: the
interpreter, gcc, clang and the executables under QEMU have to agree. The machine model
is our own; `bridge/` proves that it agrees with the Sail model of RISC-V,
on RV64 and on RV32, from the model's reset to the environment call that
ends the program (`SailBridge.runSource_sail`, from the C source). The proof holds for programs
that pass the compiler's checks and the selector's support test.

**Goals:**
- **Conformance:** a conforming *freestanding* C17 implementation first,
  then C23.
- **Target:** RISC-V, RV64 first, then RV32.
- **The safe profile:** an end-to-end proof that the binary behaves as the C
  source, plus a profile under which accepted programs provably have no
  undefined behaviour (or trap deterministically).
- **MISRA:** MISRA C:2025 rule checking on top of the safe profile.
- **Qualification:** documentation aimed at IEC 61508-3 tool qualification.

## Build

Requires [elan](https://github.com/leanprover/elan). The Lean version is
pinned in `lean-toolchain`.

```
lake build                         # library and driver
lake test                          # unit tests
lake lint                          # trust linter on the verified library
scripts/ci.sh                      # everything CI runs
lake exe safecc --target-info rv64 # show the RV64 data model
```

## Documents
- [Foundational decisions](docs/planning/01-foundations.md): which C
  standard to target, MISRA, implementation language, self-hosting and
  trust.
- [Decisions, rounds 1–2](docs/planning/02-decisions.md): licence, scope,
  bounds-safety design, IEC 61508 plan.
- [Semantic foundation](docs/planning/03-semantics.md): design, what is
  proved, testing, next steps.
- [Compiler design](docs/planning/04-compiler.md): correctness theorem, proof
  method, pass pipeline.
- [Front-end design](docs/planning/05-frontend.md): the translation phases,
  from a source file to the core language, and what is proved of each.
- [The Sail bridge](docs/planning/06-sail-bridge.md): the Sail model built
  with our toolchain (`scripts/sail-model.sh`), its trust, and the proofs
  that our machine model agrees with it (`bridge/`).
- [The Sail bridge on RV32](docs/planning/13-bridge32.md): how the same
  proofs are built for both widths, and what differs.
- [The safe profile](docs/planning/07-safe-profile.md): the subset of C
  whose programs need no hypothesis about undefined behaviour, its
  check, the proof, and the stages to come.
- [Contributing](CONTRIBUTING.md): DCO, clean-room rule, trust discipline.
- [Safety manual](docs/safety-manual/README.md): outline and trusted base.
- [Provenance log](docs/provenance.md).

## Licence

Apache-2.0 WITH LLVM-exception. See [LICENSE](LICENSE).
