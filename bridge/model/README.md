# The Sail RISC-V model, as generated Lean

`Lean_RV64D.tar.gz` is the Lean output of the Sail RISC-V model
(`riscv/sail-riscv`) for RV64, exactly as the Sail compiler
(`rems-project/sail`) writes it, at the commits pinned in
`../sail.env`. `MODEL_SHA256` there is the hash of its files' names and
contents.

- `scripts/sail-model.sh` checks the hash, unpacks the archive to
  `bridge/.model` and adapts it for the bridge (our Lean toolchain, the
  support library lean-sail fetched at its pinned commit, and the
  platform stubs without axioms).
- `scripts/sail-generate.sh --check` builds Sail and generates the model
  from source, and fails unless the result is this archive. CI runs it
  when the pinned versions change, and weekly
  (`.github/workflows/sail-model.yml`).
- `scripts/sail-generate.sh --update` replaces the archive and the hash,
  after a change of the pinned versions.

Licences: the model is under the BSD two-clause licence of sail-riscv
(`LICENCE.sail-riscv`); the parts generated from Sail's library are
under Sail's BSD two-clause licence (`LICENSE.sail`). lean-sail has no
licence file, so it is not stored here.
