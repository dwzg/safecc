# The Sail bridge: experiment and plan

Status: experiment done (2026-12-11), bridge not started. This note
records how the Lean output of the Sail RISC-V model was built with our
toolchain, what it contains that matters for trust, and the plan for the
milestone that proves our machine model (`safecc.Rv`) agrees with it.

## What was built

Nothing here is in the repository yet: the experiment ran in scratch
directories, by these steps.

1. **Sail from source.**
   - Commit `9bd2f40` of `rems-project/sail` (2026-12-11). It reports
     itself as `Sail 0.20.3 (sail2 @ 9bd2f40)`; the Lean output of
     sail-riscv needs this development version, not the 0.20.3 release.
   - OCaml 5.3.0 through opam 2.1.5, with z3, `libgmp-dev` and
     `pkg-config` from Ubuntu. Then `opam install --deps-only .` and
     `make install` in the Sail checkout. cvc4 was not needed for the
     Lean output.
2. **The Lean model** from `riscv/sail-riscv`, commit `f352d8b`
   (2026-12-11):
   ```
   cmake -S . -B build -G Ninja -DDOWNLOAD_CPP_DEPENDENCIES=FALSE
   cmake --build build --target generated_lean_rv64d
   cmake --build build --target generated_lean_rv32d
   cmake --build build --target generated_lean_executable_rv64d
   ```
   Each target takes about 6 minutes and writes a Lake package under
   `build/model/`.
3. **Our toolchain.**
   - Each package pins Lean v4.34.1 and requires the support library
     `rems-project/lean-sail` at tag `v10` (commit `e234ce9`), which also
     pins v4.34.1.
   - We set `lean-toolchain` to v4.36.0 in a checkout of lean-sail `v10`
     and in each model, pointed the model's `Sail` requirement at that
     checkout (`path = ...`), and ran `lake update` and `lake build`.

## Results

| Package | Lines of Lean | Build on v4.36.0 (4 cores) | Errors |
|---|---|---|---|
| lean-sail `v10` | 1,690 | 9 s | 0 |
| RV64D | 182,789 | 392 s (381 jobs) | 0 |
| RV32D | 182,886 | 409 s (381 jobs) | 0 |
| RV64D, executable variant | about the same | 392 s | 0 |

- **Builds.** Everything builds on v4.36.0 without a change. The only
  diagnostic is one warning, an unused `termination_by` in `Vmem.lean`.
- **Largest file.** `InstsEnd.lean` (75,000 lines, the `execute`
  functions) takes 175 s alone.
- **Lean versions.** The mismatch noted earlier (v4.29.0) was the pin of
  sail-riscv's `lean_emulator`, not of the model. The model targets
  v4.34.1, which is close enough.

## Trust

The model cannot live under `safecc/`: the lint bans `axiom`, `Float`,
`partial` and `IO` there.
- **Default variant.**
  - `RiscvExtras.lean` declares 75 `axiom`s as uninterpreted functions:
    - the floating-point operations;
    - the load reservations;
    - terminal reads and writes;
    - random bits;
    - the switch for experimental extensions.
  - `#print axioms` lists all of them for the whole step `try_step`.
  - The integer instruction families need few of them. For example, the
    `execute` of the family that holds `ITYPE` needs none beyond `propext`
    and `Quot.sound`. The decoder `ext_decode` also needs
    `sys_enable_experimental_extensions`.
- **Executable variant.**
  - `RiscvExtrasExecutable.lean` defines the same names: as `panic`
    (logically `default`), or as `false`.
  - `try_step`, `ext_decode` and every `execute` depend only on `propext`,
    `Classical.choice` and `Quot.sound`.
  - Its stubs give floating point a meaning RISC-V does not have, so a
    bridge built on it must not state anything about floating-point
    instructions.
- **Elsewhere.**
  - `FakeReal.lean` defines `real` as `Float`.
  - lean-sail has one `partial` function, the elaborator of its
    `match_bv` syntax. It is meta-level code, not part of the model.
  - lean-sail's runner uses `IO`.
- **Rule for the bridge.**
  - The bridge is a separate Lake package outside `safecc/`.
  - Each of its theorems must print only the three standard axioms under
    `#print axioms`, and a test checks that.
  - For the platform stubs we would write our own handwritten file in
    place of `RiscvExtras.lean`: each stub a `noncomputable def` whose
    value is `Classical.ofNonempty`. The stubs then stay unspecified, as
    the axioms leave them, but with no new axiom.

## Shape of the model

- **Effects.**
  - An instruction is a program in a free monad (`PreSailM`) over the
    effects of lean-sail's `ArchSem` interface: register reads and writes,
    memory reads and writes, barriers, exceptions and others.
  - lean-sail's sequential interpreter, which uses `Std` hash maps, is
    only one interpretation.
  - The bridge can interpret the effects directly against the state of
    `safecc.Rv`.
- **Instruction meanings** are short and read like the specification. For
  example, `ADDI` writes `rX_bits rs1 + sign_extend imm` with `wX_bits`.
- **The whole step** (`try_step`) also covers:
  - privilege modes and interrupts;
  - PMP and PMA checks;
  - address translation;
  - compressed and misaligned fetch;
  - the platform configuration (`PlatformConfig.lean`, 12,000 lines).

## What remains

1. **Packaging.** Either vendor the generated packages (about 183,000
   lines each, BSD-2-Clause), or generate them in a CI job: build Sail at
   a pinned commit, then generate the model at a pinned sail-riscv commit.
   That costs about 15 minutes to set up opam and Sail, plus 6 minutes per
   model to generate it and 7 minutes to build it, unless cached. This is
   a maintainer decision.
2. **Configuration.**
   - The bridge theorem holds for one machine configuration: memory as
     main memory, no address translation, PMP allowing every access, no
     pending interrupts.
   - It must also fix the privilege mode.
   - Our executables run as Linux user processes, where `ecall` with
     `a7 = 93` is the `exit` system call. Sail models `ecall` as a trap,
     so the end-to-end statement must assume the kernel's `exit`. That
     assumption is to be added to the safety manual.
3. **Decode.**
   - Prove that, on the words our encoder produces, Sail's decoder gives
     the instruction our decoder gives.
   - `bv_decide` cannot be used: it trusts `Lean.ofReduceBool`, as
     `native_decide` does. The proofs go by case analysis and `simp`, so
     their size is the main risk.
4. **Execute.** For each instruction we emit (RV64I, RV32I and `M`),
   prove that Sail's `execute`, interpreted on our state, is our `step`.
5. **Pilot first.** Prove `ADDI` all the way, through decode, execute and
   `try_step` under the configuration, to measure the cost before
   committing to the rest.
