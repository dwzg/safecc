# The Sail RISC-V model, as generated Lean

`Lean_RV64D.tar.gz` and `Lean_RV32D.tar.gz` are the Lean output of the Sail
RISC-V model (`riscv/sail-riscv`) for RV64 and for RV32, exactly as the
Sail compiler (`rems-project/sail`) writes them, at the commits pinned in
`../sail.env`. Sail takes the width as a configuration, so each width has
a model of its own. `MODEL_SHA256` and `MODEL32_SHA256` there are the
hashes of their files' names and contents.

- `scripts/sail-model.sh` checks the hashes, unpacks the archives to
  `bridge/.model` and adapts them for the bridge (our Lean toolchain, the
  support library lean-sail fetched at its pinned commit, and the
  platform stubs without axioms).
- `scripts/sail-generate.sh --check` builds Sail and generates the models
  from source, and fails unless the results are these archives. CI runs it
  when the pinned versions change, and weekly
  (`.github/workflows/sail-model.yml`).
- `scripts/sail-generate.sh --update` replaces the archives and the hashes,
  after a change of the pinned versions.

Licences: the models are under the BSD two-clause licence of sail-riscv
(`LICENCE.sail-riscv`); the parts generated from Sail's library are
under Sail's BSD two-clause licence (`LICENSE.sail`). lean-sail has no
licence file, so it is not stored here.
