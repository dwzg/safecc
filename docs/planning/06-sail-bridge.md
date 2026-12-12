# The Sail bridge: experiment and plan

Status: started (2026-12-12). The generated model is committed as an
archive, checked against Sail in CI, and
the bridge package has its first instruction at the level of `execute`.
This note records how the Lean output of the Sail RISC-V model is built
with our toolchain, what it contains that matters for trust, and the plan
for the milestone that proves our machine model (`safecc.Rv`) agrees
with it.

## What was built

The first experiment (2026-12-11) took these steps by hand.
`scripts/sail-generate.sh` now takes them for RV64, at the versions pinned
in `bridge/sail.env` (see "In the repository" below).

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
     `rems-project/lean-sail` at tag `v10` (commit `e4745c8`), which also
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
  - Each of its theorems must depend only on the three standard axioms.
    `#assert_std_axioms` checks each one, and a self-test checks that it
    rejects `sorry` and `native_decide`.
  - The platform stubs: `scripts/sail-model.sh` rewrites each `axiom` of
    the generated `RiscvExtras.lean` to a `noncomputable def` whose value
    is `Classical.ofNonempty`. The stubs then stay unspecified, as the
    axioms leave them, but with no new axiom. With them, the whole step
    `try_step` depends only on the standard three.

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

## In the repository

- **`bridge/sail.env`** pins the commits of Sail, sail-riscv and
  lean-sail, the OCaml version, and `MODEL_SHA256`, the hash of the
  committed model's files.
- **`bridge/model/Lean_RV64D.tar.gz`** (830 KB; 52 MB unpacked) is the
  model exactly as Sail writes it, with the licences of sail-riscv and
  Sail. lean-sail has no licence file, so it is fetched, not stored.
- **`scripts/sail-generate.sh`** builds Sail with opam unless the pinned
  Sail is on `PATH`, and generates the model. `--check` fails unless the
  result has hash `MODEL_SHA256`; `--update` replaces the archive and the
  hash.
- **`scripts/sail-model.sh`** checks the archive against `MODEL_SHA256`,
  unpacks it to `bridge/.model` (not tracked), fetches lean-sail, and
  applies our toolchain and our stubs. A stamp file makes it a no-op when
  nothing changed. It needs no opam.
- **`bridge/`** is a Lake package that requires safecc and the model.
  - `SailBridge.Interp`: `run` interprets the model's effects on a bridge
    state `SState`, which keeps `x1`–`x31` by number. `run_bind`: `run` is
    a monad morphism.
  - `SailBridge.Regs`: `rX_bits` and `wX_bits` are `getX` and `setX`.
    `RegsAgree` relates the registers to those of `safecc.Rv.State`.
  - `SailBridge.Interp` also interprets memory reads (from `SState.mem`,
    little-endian) and Sail's early-return monad `SailME` (`runE`).
  - `SailBridge.Eval`: symbolic evaluation of model programs. `sail_eval`
    splits a program at its effects and reduces known conditions;
    `reduceRunReg` evaluates register reads and writes, `reduceGroundBEq`
    comparisons of enumeration constants, and `run_forIn_yield` Sail
    loops whose iterations change nothing.
  - `SailBridge.Fetch`: `run_fetch`, the model's instruction fetch in
    machine mode with PMP off, at a 4-aligned `PC` in executable RAM:
    it reads the word from `SState.mem` and changes nothing. It goes
    through address translation, the PMA and PMP checks (a loop over the
    16 PMP entries) and the device test; each step is a lemma that checks
    in about a second.
  - `SailBridge.Extensions`: the extension checks the decoder makes
    (`Zihintpause`, `Zicfilp`) read registers only and leave the state
    alone.
  - `SailBridge.Decode`: decoder tests as arithmetic on the word
    (`beq_toNat`, `sail_extract_toNat`), and the decoders of the register
    and `funct3` fields.
  - `SailBridge.OpImm`: the pilot.
    - `run_execute_addi` computes Sail's `execute` of `ADDI`, and
      `addi_agrees` proves it writes what safecc's `IOp.eval` computes.
      Each proof takes about a second.
    - `run_decode_addi`: Sail's `ext_decode`, on any word with the
      `OP-IMM` opcode and `funct3` 0, gives `ADDI` with the word's fields.
      `decode_addi`: a word safecc's `decode` reads as `addi` is such a
      word, with the same fields.
    - `addi_decode_execute`: Sail decodes and executes such a word as
      safecc does.
    - The decode proof takes about 60 seconds. It unfolds the decoder's
      chain of tries (`encdec_backwards`, 28.8k lines), splits the binds
      with `run_bind`, and rewrites one try at a time (`conv` on the head
      of the chain), so `simp` never sees the whole chain. The tries
      before `ITYPE` are `ZICBOP`, `NTL`, the `PAUSE`/`LPAD`/`UTYPE`
      block, `JAL`, `JALR` and `BTYPE`; later encodings cost more.
  - `SailBridge`: `#assert_std_axioms` on every theorem.
- **CI.**
  - The `bridge` job of `.github/workflows/ci.yml` restores the unpacked
    and built model from a cache keyed by the archive, `bridge/sail.env`,
    `scripts/sail-model.sh` and `lean-toolchain`. On a miss it unpacks and
    builds the model, and saves the cache before it builds the bridge, so
    a failing proof does not lose the built model.
  - `.github/workflows/sail-model.yml` runs `scripts/sail-generate.sh
    --check` when the pins, the archive or the generator change, weekly,
    and on demand. It caches Sail's opam switch.
  - `scripts/ci.sh` builds the bridge (the first time, about 7 minutes to
    build the model). The main CI job skips that with
    `SAFECC_SKIP_BRIDGE=1`, as the `bridge` job covers it.

## What remains

1. **Packaging.** Decided (2026-12-12): commit the generated model as an
   archive with its hash, and check in CI that Sail regenerates it. Plain
   files were rejected: `InstsEnd.lean` alone is 48.8 MB, close to
   GitHub's 50 MB warning, and its diffs are unreadable. Generating on
   every cache miss was rejected because opam resolves Sail's own
   dependencies afresh, so the output the proofs are about would not be
   recorded. RV32 is added when the bridge reaches RV32.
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
     the instruction our decoder gives. `ADDI` is done.
   - The cost grows with an encoding's place in the chain of tries. If
     that is too slow for late encodings, prove once, per opcode, which
     tries fail, rather than per instruction.
   - `bv_decide` cannot be used: it trusts `Lean.ofReduceBool`, as
     `native_decide` does. The proofs go by case analysis and `simp`, so
     their size is the main risk.
4. **Execute.** For each instruction we emit (RV64I, RV32I and `M`),
   prove that Sail's `execute`, interpreted on our state, is our `step`.
   Loads and stores need `run` to interpret memory effects. `ADDI` is
   done.
5. **Pilot first.** Take `ADDI` the rest of the way: fetch, decode and
   execute are done; the rest of `try_step` (triggers, interrupts, the
   program counter and counters) under the configuration is next, to
   measure the cost before doing the rest.
