# Contributing to safecc

safecc is a formally verified C17 compiler for RISC-V, written and proved in
Lean 4. The design rationale is in [docs/planning](docs/planning). These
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

- **No `Float` in the verified library.** Floating-point semantics will come
  from our own IEEE 754 model.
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

### The Sail bridge

`bridge/` proves that the RISC-V model of `safecc.Rv` agrees with the Sail
RISC-V model. The model is generated (`scripts/sail-model.sh`) and uses
`Float`, `partial` and `IO`, so the bridge is a separate package outside
the linter. Instead:
- every theorem of the bridge must be checked with `#assert_std_axioms`
  in `bridge/SailBridge.lean`, which fails unless the theorem depends only
  on the three axioms above;
- the model's own axioms are replaced by unspecified definitions when it
  is generated, and the generator fails if one is left.

Never weaken this check, its self-test (`bridge/tests/AxiomCheck.lean`) or
the generator's rewrite of the model's axioms.

## 4. Before you push

```
scripts/ci.sh
```

This runs `lake build`, `lake test`, `lake lint`, the linter self-test, the
SPDX header check and a driver smoke test. CI runs the same script. Once
you have generated the Sail model (`scripts/sail-model.sh`, which needs
opam), it also builds the bridge; CI builds the bridge in a job of its
own.

## 5. Layout

| Path | Contents |
|---|---|
| `safecc/` | Verified library (definitions and proofs). Subject to `lake lint`. |
| `safecc/C/` | C language: implementation-defined parameters, later syntax and semantics. |
| `Main.lean` | Command-line driver (trusted, unverified, thin). |
| `safecc_tests/` | Unit tests (`lake test`). |
| `Lint/Trust.lean` | Trust linter (`lake lint`). |
| `tests/LintFixtures.lean` | Deliberate violations the linter must catch. |
| `bridge/` | The Sail bridge: proofs against the generated Sail RISC-V model (a separate Lake package). |
| `scripts/` | CI helper scripts. |
| `docs/planning/` | Design decisions. |
| `docs/safety-manual/` | IEC 61508-oriented safety manual (in progress). |
| `docs/provenance.md` | Clean-room provenance log. |
