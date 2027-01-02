# safecc

A formally verified C17 compiler for RISC-V, written and proved in
[Lean 4](https://lean-lang.org). It compiles C source files to ELF
executables for RV64 and RV32, for Linux or bare metal.

For programs in the *proved fragment* of C17, a theorem connects the text of
the source file to the bytes of the executable: if `main` returns a value
in a semantics of C written from the standard, the process never fails and
exits with that value, and it accesses the registers of devices exactly as
the source does.

> **Status: research prototype.** safecc is the private research project of
> one person, and an AI agent wrote all code, proofs and documents under
> their direction. It has had no independent review. Please read
> [what the theorems do not say](#limits) before you rely on it.

## Quick start

You need [elan](https://github.com/leanprover/elan), which installs the
version of Lean that `lean-toolchain` names. To run the executables on
another machine, use QEMU.

```sh
lake build safecc                # the first build takes a while
alias safecc=$PWD/.lake/build/bin/safecc
```

Take this program, `sum.c`:

```c
static const int t[5] = { 3, 1, 4, 1, 5 };

static int sum(int n) {
  int s = 0;
  for (int i = 0; i < n; i++) s += t[i];
  return s;
}

int main(void) { return sum(5); }
```

```sh
safecc sum.c -o sum              # compile for RV64 (--target rv32 for RV32)
qemu-riscv64 ./sum; echo $?      # 14

safecc --run sum.c; echo $?      # the same in the interpreter of the semantics
safecc --profile sum.c           # is it in the safe profile, and how much memory does it need?
```

With `sum(6)` the program reads past the end of `t`, which is undefined
behaviour. The interpreter reports it, and `safecc --safe sum.c -o sum` makes
an executable that checks the index and ends with status 134.

## Modes

| Command | What you get |
|---|---|
| `safecc F.c -o OUT` | An executable. For programs of the fragment without undefined behaviour it is proved to do what the source says. |
| `safecc --checked F.c -o OUT` | Undefined integer arithmetic (overflow, division by zero, bad shifts) ends the program with status 134. |
| `safecc --safe F.c -o OUT` | Only programs of the *safe profile*. Indices, null pointers and counts are checked too; nothing about undefined behaviour is left for you to show. |
| `safecc --bounded F.c -o OUT` | As `--safe`, with a proved bound on the memory the program needs. |
| `safecc --run F.c` | The program in the interpreter of the core semantics, which reports undefined behaviour. |
| `safecc --run-surface F.c` | The program in the semantics of C source that the theorems use. |
| `safecc --profile F.c` | Whether the program is in the safe profile, and its memory bound. |

Several files are the translation units of one program. `--device` and
`--top` lay the executable out for a platform with memory-mapped devices.
`safecc` without arguments lists all options.

## What is proved

```
 C source ──▶ tokens ──▶ syntax tree ──▶ core program ──▶ … 13 passes … ──▶ machine code ──▶ ELF file
          phases 1–7    parser       elaborator      back end                       writer
```

- **Front end.** The preprocessor, the tokens and the parser meet
  specifications of the standard's clauses. The elaborator keeps the
  meaning of every program in the proved fragment.
- **Back end.** Each pass is proved by a simulation, and the theorems
  compose down to the instructions in memory.
- **Executable.** The start state of the process follows from the bytes of
  the ELF file. No page is both writable and executable.
- **Machine.** On bare metal our model of RISC-V is proved to agree with the
  official [Sail model](https://github.com/riscv/sail-riscv), for both targets.
- **Floating types** are computed by functions on integers, proved against
  an IEEE 754 model.
- **The safe profile.** An accepted program can fail only by running out
  of memory, and with `--bounded` not even so. The theorem then needs no
  hypothesis about undefined behaviour.

The theorems rest on Lean's three standard axioms only, and CI checks that.
The main one is `runFile_exit_spec` in
[`safecc/EndToEndFile.lean`](safecc/EndToEndFile.lean). The
[status page](docs/status.md) has the details of each part, with the names of
the theorems.

## Limits

- **The fragment is smaller than what the compiler accepts.** Outside it,
  a program is compiled and tested, but not covered by the theorem.
- **Programs that never return** need a proof by their author that each
  turn of their loop is defined (`runFile_loop_spec`).
- **Freestanding C only.** There is no C library, and no variable length
  arrays, `_Atomic`, threads or complex numbers.
- **The code is slow.** The compiler hardly optimises, and floating types
  are computed in software.
- **Some parts are trusted**, among them Lean, the driver, and the semantics
  of C itself. The [safety manual](docs/safety-manual/README.md) lists them
  all.

Nothing rests on proofs alone: the compiler is also tested against gcc and
clang on thousands of programs, and planted bugs check that the proofs and
the tests notice mistakes.

## Repository

| Path | Contents |
|---|---|
| `safecc/` | The verified library: `C/` (core language, semantics, memory model), `Front/` (front end), `Compiler/` (back end), `Rv/` (RISC-V, ELF), `Safe/` (safe profile) |
| `Main.lean` | The command-line driver |
| `bridge/` | The proofs against the Sail model, a package of its own |
| `tests/`, `safecc_tests/` | C programs, and unit tests in Lean |
| `Lint/`, `scripts/` | The trust linter, the lock on theorem statements, test scripts, CI |
| `docs/` | Documentation: start at [docs/README.md](docs/README.md) |
| `paper/` | The paper about safecc, built by CI |

## Development

```sh
lake build          # library and driver
lake test           # unit tests
lake lint           # trust linter on the verified library
scripts/ci.sh       # everything that CI runs; do this before every push
```

[CONTRIBUTING.md](CONTRIBUTING.md) has the rules. The most important one:
safecc is developed independently of CompCert and its ports, and nobody who
works on it reads their code.

## Licence

Apache-2.0 WITH LLVM-exception. See [LICENSE](LICENSE). The text of the paper
is under CC BY 4.0.
