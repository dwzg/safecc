# The safecc paper

The paper describes safecc: what its theorems say, what they rest on, and
how an AI agent built it. Author: Dennis Witzig (<https://wtzg.de>).
Licence of the text: CC BY 4.0. It is published on the author's blog and
in this repository, with no venue.

## Building

```
scripts/paper.sh          # or: make -C paper
```

This needs [tectonic](https://tectonic-typesetting.github.io), which
fetches the TeX packages itself. It does not need Lean. It writes
`paper/safecc.pdf` (not committed), fails on undefined references or
citations, and prints how many `\todo` markers are left. `scripts/ci.sh`
builds the paper when tectonic is installed. CI builds it in the job
`paper` and keeps the PDF as an artifact of the run.

## Layout

- `safecc.tex`: the preamble and the order of the sections.
- `sections/*.tex`: one file per section. `related.tex` is written
  separately.
- `refs.bib`: the bibliography (natbib, `plainnat`).
- `generated/`: written by `scripts/paper-numbers.sh`; do not edit.
- `data/mutants.tsv`: the results of the last run of
  `scripts/check-mutants.sh`, which writes them (`--record`); not part of
  `scripts/ci.sh`, because a run takes many hours.
- `tools/Fragment.lean`: `lake exe paper-fragment`, which checks the
  computable hypotheses of the end-to-end theorem on each test program.

## Rules

1. **Numbers come from `generated/numbers.tex`.** The text uses its
   macros (`\linesLib`, `\runDefinedInside`, …) and never a number typed
   by hand. To add a number, add it to `scripts/paper-numbers.sh`. Run
   that script (it needs the Lean build) before publishing, and commit
   what it writes. The draft states the commit the numbers are from.
2. **Every citation is checked at its primary source.** Quotations,
   numbers and claims about another work come from reading it, not from
   memory or from another paper's summary of it. Until a work has been
   read, write `\todo{cite: ...}` instead of `\cite`.
3. **The clean room holds for the paper too.** CompCert, its ports and
   CompCert4Lean may be cited as papers; their code is not read (see
   `CLAUDE.md`).
4. **Proved and tested are kept apart.** Every claim says which it is,
   and names the theorem, script or commit that backs it.
5. **Uncertain facts are marked** with `\todo{...}`, which prints in red.
