#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# Build the Sail bridge (bridge/): generate the Sail model if it is out of
# date (scripts/sail-model.sh), build the bridge, whose root module checks
# that every theorem uses only the standard axioms, and check that the
# axiom check rejects `sorry` and `native_decide`.
set -euo pipefail
cd "$(dirname "$0")/.."

scripts/sail-model.sh
cd bridge
lake build 2>&1 | grep -v '^✔\|Vmem.lean:668:0: unused `termination_by`\|Replayed LeanRV64D.Vmem'
out="$(lake env lean tests/AxiomCheck.lean 2>&1 || true)"
if ! grep -q "uses_sorry depends on axioms outside the standard three: \[sorryAx\]" <<<"$out" ||
   ! grep -q "uses_native_decide depends on axioms outside the standard three" <<<"$out"; then
  echo "bridge: the axiom check accepted a theorem it must reject:"
  echo "$out"
  exit 1
fi
echo "bridge  ok   theorems use only the standard axioms; the check rejects sorry and native_decide"
