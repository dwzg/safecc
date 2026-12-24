#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# Build the Sail bridge, for RV64 (bridge/) and for RV32 (bridge/rv32/, the
# same proofs against the RV32 model): unpack the Sail model if it is out of
# date (scripts/sail-model.sh), build the bridge, whose root module checks
# that every theorem uses only the standard axioms, and check that the
# axiom check rejects `sorry` and `native_decide`.
#
#   scripts/bridge.sh              both
#   scripts/bridge.sh rv64|rv32    one
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD

case "${1:-all}" in
  all) targets="rv64 rv32" ;;
  rv64|rv32) targets=$1 ;;
  *) echo "usage: $0 [rv64|rv32]"; exit 2 ;;
esac

# The output of `lake build` without the modules that built, and without the
# warnings in the modules of safecc (its own build shows them) and in the
# model. A module that failed is shown.
quiet() {
  awk '/^(✔|⚠|✖|ℹ) \[/ { skip = /^✔/ || (/^⚠/ && / (safecc|LeanRV[0-9]*D)\./) }
       /^(Some required|error|Build)/ { skip = 0 }
       !skip'
}

for t in $targets; do
  scripts/sail-model.sh "$t"
  case "$t" in
    rv64) dir=bridge ;;
    rv32) dir=bridge/rv32 ;;
  esac
  cd "$root/$dir"
  lake build 2>&1 | quiet
  out="$(lake env lean "$root/bridge/tests/AxiomCheck.lean" 2>&1 || true)"
  if ! grep -q "uses_sorry depends on axioms outside the standard three: \[sorryAx\]" <<<"$out" ||
     ! grep -q "uses_native_decide depends on axioms outside the standard three" <<<"$out"; then
    echo "bridge: the axiom check accepted a theorem it must reject ($t):"
    echo "$out"
    exit 1
  fi
  echo "bridge  ok   $t: theorems use only the standard axioms; the check rejects sorry and native_decide"
  cd "$root"
done
