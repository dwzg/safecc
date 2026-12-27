#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# Everything CI runs. Run it locally before pushing.
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== SPDX headers"
missing="$(git ls-files '*.lean' '*.sh' | while read -r f; do
  head -3 "$f" | grep -q 'SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception' || echo "$f"
done)"
if [ -n "$missing" ]; then
  echo "missing SPDX header in:"; echo "$missing"; exit 1
fi

echo "== the evaluator's copy of the semantics (scripts/gen-fast.py)"
python3 scripts/gen-fast.py --check

echo "== the mutants still apply (scripts/check-mutants.sh; running them takes hours)"
scripts/check-mutants.sh --check

echo "== build"
lake build

echo "== test"
lake test

echo "== trust lint (verified library)"
lake lint

echo "== trust lint self-test (fixtures)"
scripts/check-lint-fixtures.sh

echo "== statement lock (headline theorems, their axioms and meaning)"
scripts/check-statements.sh

echo "== statement lock self-test (planted faults)"
scripts/check-statements-fixtures.sh

echo "== compile-time differential test against clang (RISC-V)"
scripts/difftest-static.sh

echo "== run-time differential test against gcc/clang"
scripts/difftest-run.sh | grep -v "^native  ok"

echo "== the accesses of the machine code to volatile objects"
python3 scripts/volatile-accesses.py

echo "== random programs against gcc/clang"
scripts/difftest-random.sh

echo "== held-out programs"
scripts/difftest-heldout.sh

echo "== Sail bridge"
# The first run unpacks and builds the committed Sail models (about 7
# minutes each); later runs reuse it. CI runs this step in a job of its own and
# skips it here with SAFECC_SKIP_BRIDGE=1.
if [ "${SAFECC_SKIP_BRIDGE:-}" = 1 ]; then
  echo "bridge  skip SAFECC_SKIP_BRIDGE=1 (CI builds the bridge in its own job)"
else
  scripts/bridge.sh
fi

echo "== paper"
# Optional: built only where tectonic is installed. CI builds it in a job of
# its own. The numbers it quotes come from scripts/paper-numbers.sh.
if command -v tectonic >/dev/null 2>&1; then
  scripts/paper.sh
else
  echo "paper   skip tectonic is not installed"
fi

echo "== driver smoke test"
lake exe safecc --version
lake exe safecc --target-info rv64 >/dev/null
lake exe safecc --target-info rv32 >/dev/null

echo "all checks passed"
