#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# Everything CI runs. Run it locally before pushing.
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== build"
lake build

echo "== test"
lake test

echo "== trust lint (verified library)"
lake lint

echo "== trust lint self-test (fixtures)"
scripts/check-lint-fixtures.sh

echo "== compile-time differential test against clang (RISC-V)"
scripts/difftest-static.sh

echo "== run-time differential test against gcc/clang"
scripts/difftest-run.sh | grep -v "^native  ok"

echo "== Sail bridge"
# The bridge needs the generated Sail model (scripts/sail-model.sh, which
# needs opam to build Sail); CI runs it in its own job. Locally it runs
# once bridge/.model exists.
if [ -d bridge/.model ]; then
  scripts/bridge.sh
else
  echo "bridge  skip bridge/.model not generated (run scripts/sail-model.sh)"
fi

echo "== SPDX headers"
missing="$(git ls-files '*.lean' '*.sh' | while read -r f; do
  head -3 "$f" | grep -q 'SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception' || echo "$f"
done)"
if [ -n "$missing" ]; then
  echo "missing SPDX header in:"; echo "$missing"; exit 1
fi

echo "== driver smoke test"
lake exe safecc --version
lake exe safecc --target-info rv64 >/dev/null
lake exe safecc --target-info rv32 >/dev/null

echo "all checks passed"
