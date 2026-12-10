#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# Self-test for the trust linter: running it on tests/LintFixtures.lean must
# fail, must report every `bad*` declaration, and must report no `good*`
# declaration (in particular, not the compiler-generated GoodEnum.ctorIdx).
set -euo pipefail
cd "$(dirname "$0")/.."

lake build LintFixtures trustlint >/dev/null

set +e
out="$(lake exe trustlint LintFixtures 2>&1)"
status=$?
set -e

fail=0
if [ "$status" -eq 0 ]; then
  echo "FAIL: linter accepted LintFixtures"
  fail=1
fi

expected=(
  badUnsafe badPartial badOpaque badAxiom badUsesAxiom badSorry
  badNativeDecide badImplementedBy badExtern badFakeCtor.ctorIdx
)
for d in "${expected[@]}"; do
  if ! grep -q "^trustlint: LintFixtures\.${d}:" <<<"$out"; then
    echo "FAIL: linter did not report LintFixtures.${d}"
    fail=1
  fi
done

if grep -q "^trustlint: LintFixtures\.\(good\|GoodEnum\)" <<<"$out"; then
  echo "FAIL: linter reported a good declaration:"
  grep "^trustlint: LintFixtures\.\(good\|GoodEnum\)" <<<"$out"
  fail=1
fi

if [ "$fail" -ne 0 ]; then
  echo "--- linter output ---"
  echo "$out"
  exit 1
fi
echo "lint fixtures: OK (${#expected[@]} expected violations reported, no false positives)"
