# Contributing to safecc

safecc is a formally verified C17 compiler for RISC-V, written and proved in
Lean 4. [docs/README.md](docs/README.md) is the index of its documents. These
rules exist so that the final correctness theorem means what it says.

## 1. Licence and sign-off (DCO)

safecc is licensed under **Apache-2.0 WITH LLVM-exception** (see `LICENSE`).
Every source file starts with:

```
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
```

We use the [Developer Certificate of Origin](https://developercertificate.org/).
Sign off every commit with `git commit -s`, which adds:

```
Signed-off-by: Your Name <you@example.com>
```

**AI-agent commits.** An AI agent cannot certify the DCO itself. It may add
the `Signed-off-by` of the human who directs the work, but **only when that
human has explicitly authorised it**. The human is then responsible for the
certification. The project maintainer, Dennis Witzig, has given that
authorisation for agent sessions working on his behalf. Without such an
authorisation, agent commits carry only a `Co-Authored-By` trailer, and the
human who merges certifies the DCO with a `Signed-off-by` line in the
squash-merge commit. CI lists unsigned agent commits as notes
(`scripts/check-dco.sh`).

## 2. Clean-room rule (independence from CompCert)

safecc is developed **independently of CompCert and of CompCert4Lean**.

- **Do not** read, fetch, copy, translate or paste from:
  - CompCert's source code (`.v`, `.ml`, any file, including the LGPL ones);
  - CompCert4Lean (`fanlong/compcert4lean`);
  - Certora CLean;
  - any other port of CompCert.
- **Allowed sources:**
  - published papers, including papers *about* CompCert;
  - the ISO C standard and its drafts (N-documents);
  - ISO/IEC TS 6010;
  - the RISC-V specifications and the Sail RISC-V model (BSD-2-Clause);
  - the System V Application Binary Interface (the ELF format) and the
    RISC-V ELF psABI;
  - Linux's system-call convention for RISC-V (system-call numbers and
    registers);
  - Lean core, Batteries and Mathlib (Apache-2.0).
- **Record** the papers a component is based on in
  [`docs/provenance.md`](docs/provenance.md), in the same pull request.
- **AI agents** working on this repository are bound by the same rule (see
  `CLAUDE.md`).

## 3. Trust discipline for the verified library

Everything under `safecc/` is checked by the trust linter (`lake lint`,
source in `Lint/Trust.lean`). A declaration in `safecc` must **not**:

- be `unsafe`, `partial`, or `opaque`;
- declare an `axiom`;
- use `@[extern]` or `@[implemented_by]`;
- depend on any axiom other than `propext`, `Classical.choice` and
  `Quot.sound`. This rules out `sorry` and `native_decide`.

Further rules, enforced by review:

- **No `Float` in the verified library.** Floating-point semantics
  comes from our own IEEE 754 model (`safecc.C.Ieee`).
- **No `IO` in the verified library.** I/O belongs to the driver
  (`Main.lean`), which is trusted and must stay thin.
- **Termination** comes from structural or well-founded recursion, or from an
  explicit fuel argument whose exhaustion is a defined error.
- **Citations.** State definitions in terms of the C standard, and cite the
  clause (for example "C17 §6.5.6p8") in doc comments.

The single exemption in the linter covers compiler-generated constructor-index
helpers (`I.ctorIdx`). Their implementation belongs to Lean's code generator,
which is part of the documented trusted base; see the
[safety manual](docs/safety-manual/README.md).

### Locked theorem statements

The statements of the headline theorems, the axioms they depend on, and
the definitions that give them their meaning are listed in
`Lint/statements.txt` and recorded in `docs/statements.lock` (name,
digest, axioms, statement text). `scripts/check-statements.sh` fails if
any of them differs from the lock, and prints the statement diff. A
deliberate change is accepted with `scripts/check-statements.sh --accept`
**in the same commit**, whose message says why the statement changed, so
that review sees the diff of the lock. Add new headline theorems to
`Lint/statements.txt` (then `--accept`).

Everything those statements rest on, listed or not, is recorded with a
digest each in `docs/statements-under.lock`: definitions, inductive types
with their rules, and the statements of theorems used inside them. A change
there is accepted in the same way, and the commit message says what it means
for the theorems. The functions the theorems are *about* (the parser, the
elaborator, the compiler, the check of the safe profile) are marked
`subject` in the list, and changes to their bodies are not reported: the
theorems say what they do. `scripts/check-statements-fixtures.sh`
checks that the check catches planted changes; CI runs both.

### Mutation check (before a release)

`scripts/check-mutants.sh` plants the bugs of `scripts/mutants.txt`, one
at a time, in a copy of the repository, and asks of each whether the proofs
still build and whether the tests notice it (`--help` says how). There are
mutants of the elaborator, of the back end, and of the specification
together with the compiler that follows it. A mutant of the elaborator or
the back end whose proofs still build is a gap in the theorems, and a
mutant that no test notices is a gap in the tests: report it, never hide
it. All of them take many hours, so the run is not part of `scripts/ci.sh`;
run it before publishing results and before a release, with
`--record paper/data/mutants.tsv`. A run can be cut into parts: name the
mutants, or give `--kind`, `--proofs` or `--tests`. After a change of a
line that a mutant changes, `--check` says that it no longer applies:
update the mutant.

### Independent check of the proofs (before a release)

`scripts/check-independent.sh` exports the locked theorems with all they
depend on and has nanoda, a type checker that shares no code with Lean's
kernel, check them. It takes about half an hour, so it is not part of
`scripts/ci.sh`; run it before publishing results and before a release, and
record the result in `paper/data/independent.tsv`. If it stops on a proof
that Lean accepts, the usual reasons are a `rfl` that unfolds a large
definition twice, or a function evaluated on a large literal; change the
proof, not the statement.

### The Sail bridge

`bridge/` proves that the RISC-V model of `safecc.Rv` agrees with the Sail
RISC-V model, for RV64 and, from the same sources, for RV32
(`bridge/rv32`; what differs is in `SailWidth.lean`). The models are
generated by Sail and committed as archives (`bridge/model`, unpacked by
`scripts/sail-model.sh`), and they use
`Float`, `partial` and `IO`, so the bridge is a separate package outside
the linter. Instead:
- every theorem of the bridge must be checked with `#assert_std_axioms`
  in `bridge/SailBridge.lean`, which fails unless the theorem depends only
  on the three axioms above;
- the model's own axioms are replaced by unspecified definitions when it
  is unpacked, and `scripts/sail-model.sh` fails if one is left;
- the archives are checked against their hashes (`MODEL_SHA256` and
  `MODEL32_SHA256` in `bridge/sail.env`), and CI checks that Sail
  regenerates them.

Never weaken this check, its self-test (`bridge/tests/AxiomCheck.lean`) or
the rewrite of the model's axioms. Never edit an archive by hand: change
the pins in `bridge/sail.env` and run `scripts/sail-generate.sh --update`.

## 4. Before you push

```
scripts/ci.sh
```

This runs `lake build`, `lake test`, `lake lint`, the linter self-test,
the statement lock and its self-test, the
SPDX header check, a driver smoke test and the Sail bridge (the first
run builds the two Sail models, about 7 minutes each). CI runs the same
script, and builds the bridge in a job of its own for each width.

## 5. Layout

| Path | Contents |
|---|---|
| `safecc/` | Verified library (definitions and proofs). Subject to `lake lint`. |
| `safecc/C/` | The core language: types, memory model, interpreter, abstract machine, IEEE 754 model. |
| `safecc/Front/` | The front end, the semantics of C source (`Sem/`), and the lowerings (`Fp/`, `Wide/`). |
| `safecc/Compiler/` | The passes from the core language to ELF, and their proofs. |
| `safecc/Rv/` | The model of RISC-V, its encoder and the ELF format. |
| `safecc/Safe/` | The safe profile and the bound on memory. |
| `Main.lean` | Command-line driver (trusted, unverified, thin). |
| `safecc_tests/` | Unit tests (`lake test`). |
| `Lint/Trust.lean` | Trust linter (`lake lint`). |
| `tests/LintFixtures.lean` | Deliberate violations the linter must catch. |
| `bridge/` | The Sail bridge: proofs against the generated Sail RISC-V model (a separate Lake package; `bridge/rv32/` builds the same proofs for RV32). |
| `scripts/` | CI helper scripts. |
| `tests/` | C programs and the checks that run them. |
| `docs/planning/` | Design notes, and the list of open work. |
| `paper/` | The paper, built by `scripts/paper.sh`. |
| `docs/safety-manual/` | IEC 61508-oriented safety manual (in progress). |
| `docs/provenance.md` | Clean-room provenance log. |
