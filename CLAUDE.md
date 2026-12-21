# Instructions for AI agents working on safecc

Read `CONTRIBUTING.md` first. The points below are the ones agents most often
get wrong.

## Clean room: hard rule
- **Never fetch, read, quote, translate or reproduce code from:**
  - CompCert (any file, any licence);
  - CompCert4Lean (`fanlong/compcert4lean`);
  - Certora CLean;
  - any other CompCert port.
- **Don't reproduce CompCert from memory either.** If you notice yourself
  recalling CompCert's definitions, lemma names or proof scripts, stop and
  design from the standard and the papers instead.
- **Allowed sources:**
  - papers;
  - the ISO C standard and its drafts;
  - TS 6010;
  - RISC-V specifications and the Sail model;
  - the System V ABI (ELF format) and the RISC-V ELF psABI;
  - Linux's system-call convention for RISC-V;
  - Lean core, Batteries and Mathlib.
- **Record** the papers you relied on in `docs/provenance.md`.

## Trust discipline
- **Banned in `safecc/`:** `sorry`, `native_decide`, `partial`, `unsafe`,
  `opaque`, `axiom`, `@[extern]`, `@[implemented_by]`, `Float` and `IO`.
  `lake lint` enforces most of this.
- **Never weaken the linter, its fixtures, or a theorem statement to make
  CI pass.** If a proof is hard, say so and leave the work open in a
  separate branch.
- Changing a locked theorem statement requires
  `scripts/check-statements.sh --accept` in the same commit, and the
  commit message must say why.
- **Cite the C standard clause** in doc comments for every semantic
  definition.

## Workflow
- **Toolchain:** pinned in `lean-toolchain` (Lean 4.36.0). Install it with
  elan.
- **Before every push, run `scripts/ci.sh`.**
- **Sign-off.** Add
  `Signed-off-by: Dennis Witzig <50058606+dwzg@users.noreply.github.com>`
  to every commit; the maintainer has authorised this. Never sign off in
  anyone else's name.
- **Branch.** Work on `main` and push to `main`.
