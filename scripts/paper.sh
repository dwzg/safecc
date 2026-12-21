#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# Builds the paper, paper/safecc.pdf, with tectonic
# (https://tectonic-typesetting.github.io), which fetches the TeX packages
# it needs itself. Does not need Lean: the numbers the paper quotes are
# in paper/generated/, which scripts/paper-numbers.sh writes.
#
# Usage: scripts/paper.sh
# Prints the \todo markers that are left, and fails on undefined
# references (citations marked \todo{cite: ...} are not citations).
set -euo pipefail
cd "$(dirname "$0")/../paper"

if ! command -v tectonic >/dev/null 2>&1; then
  echo "paper: tectonic is not installed" >&2; exit 2
fi

log="$(mktemp)"
trap 'rm -f "$log"' EXIT
tectonic --keep-logs --print safecc.tex >"$log" 2>&1 || { cat "$log"; exit 1; }

if grep -E "undefined|Citation .* undefined|There were undefined" safecc.log | grep -v "^Package rerunfilecheck" >/dev/null; then
  echo "paper: undefined references or citations:" >&2
  grep -E "undefined" safecc.log >&2
  exit 1
fi
n="$(grep -o '\\todo{' sections/*.tex safecc.tex | wc -l | tr -d ' ')"
pages="$(grep -o 'Output written on [^ ]* ([0-9]* page' safecc.log | grep -o '[0-9]* page' | cut -d' ' -f1 || true)"
echo "paper: wrote paper/safecc.pdf (${pages:-?} pages, $n \\todo markers left)"
