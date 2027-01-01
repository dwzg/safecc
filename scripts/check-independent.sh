#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# Checks the proofs of the locked theorems again with nanoda, a type
# checker for Lean written in Rust that shares no code with Lean's kernel.
# Both are in the pinned toolchain. The theorems (the lines `theorem` of
# Lint/statements.txt) and the `@[csimp]` theorems, by which the code generator
# replaces definitions, are exported with all they depend on, Lean's own
# library included, and nanoda checks each declaration of the export. The
# export may have the axioms propext, Classical.choice and Quot.sound and no
# other.
#
# nanoda keeps what it computes, and the whole export at once needs more
# than 26 GB. So it is checked in parts (scripts/check-independent.py): in
# each, SIZE of its theorems are checked, and the others are assumed, as
# axioms with their statements. Each theorem is checked in one part, and the
# definitions in every part. A theorem may use only what is before it in the
# export, which nanoda enforces, so the parts together say what one run says.
#
# First it checks that the parts reject a wrong proof, two theorems that are
# proved by each other, and an axiom that is not permitted: a small module is exported and the export is altered.
#
# What this does not check: that the export has the statements we mean (the
# statement lock is for that) and that nanoda, its natural-number and
# string extensions or the exporter are right.
#
# Not part of scripts/ci.sh: it takes about three quarters of an hour and some gigabytes
# of disk. Run it before publishing results.
#
# Usage: scripts/check-independent.sh [DIR]   (DIR: where the export goes and
# stays; default: a temporary directory, removed at the end)
# SIZE in the environment: the theorems of a part (default 1250, for which
# nanoda needs up to about 6 GB).
set -euo pipefail
cd "$(dirname "$0")/.."

if [ $# -gt 0 ]; then
  dir="$1"; mkdir -p "$dir"; dir="$(cd "$dir" && pwd)"
else
  dir="$(mktemp -d)"; trap 'rm -rf "$dir"' EXIT
fi
bin="$(lean --print-prefix)/bin"
check() { python3 -I scripts/check-independent.py "$bin/nanoda_bin" "$@"; } # EXPORT SIZE

# The self-test. `two` says 2 = 2 by `rfl`; in the altered export the
# statement is the same and the proof is one of 3 = 3.
mkdir -p "$dir/self"
cat >"$dir/self/SelfTest.lean" <<'LEAN'
prelude
import Init.Prelude
theorem SelfTest.two : @Eq Nat 2 2 := @rfl Nat 2
theorem SelfTest.other : @Eq Nat 3 3 := @rfl Nat 3
theorem SelfTest.last : @Eq Nat 2 2 := SelfTest.two
axiom SelfTest.ax : @Eq Nat 2 3
theorem SelfTest.useAx : @Eq Nat 2 3 := SelfTest.ax
LEAN
(cd "$dir/self" && "$bin/lean" -o SelfTest.olean SelfTest.lean)
exp() { LEAN_PATH="$dir/self" "$bin/leanexport" SelfTest -- "$@"; }
# `other` first: a term may only refer to lines before it
exp SelfTest.other SelfTest.last >"$dir/self/good"
exp SelfTest.useAx >"$dir/self/axiom"
python3 -I - "$dir/self/good" "$dir/self/bad" "$dir/self/circle" <<'PY'
import json, sys
lines = [json.loads(l) for l in open(sys.argv[1])]
names = {d["in"]: d["str"]["str"] for d in lines if "str" in d and "in" in d}
t = {names[d["thm"]["name"]]: d["thm"] for d in lines if "thm" in d}
t["two"]["value"] = t["other"]["value"]
with open(sys.argv[2], "w") as fh:
    for d in lines:
        fh.write(json.dumps(d) + "\n")
# `two` proved by `last`, which is proved by `two`
lines = [json.loads(l) for l in open(sys.argv[1])]
i = next(i for i, d in enumerate(lines) if "thm" in d and names[d["thm"]["name"]] == "two")
(two, name, const, last) = lines[i:]
assert "in" in name and "const" in const and last["thm"]["value"] == const["ie"]
n = const["ie"]
two["thm"]["value"], last["thm"]["value"] = n, n + 1
lines[i:] = [name, {"const": {"name": name["in"], "us": []}, "ie": n}, two, {**const, "ie": n + 1}, last]
with open(sys.argv[3], "w") as fh:
    for d in lines:
        fh.write(json.dumps(d) + "\n")
PY
for size in 1 100; do
  check "$dir/self/good" $size >"$dir/self/log" 2>&1 ||
    { echo "FAIL: the correct module is rejected:"; cat "$dir/self/log"; exit 1; }
  for f in bad circle axiom; do
    if check "$dir/self/$f" $size >"$dir/self/log.$f" 2>&1; then
      echo "FAIL: the altered export '$f' is accepted"; exit 1
    fi
  done
  # They must be rejected for the right reason, not because they do not parse.
  if grep -q 'parser' "$dir/self/log.bad" || ! grep -q 'REJECTED' "$dir/self/log.bad" ||
      grep -q 'parser' "$dir/self/log.circle" || ! grep -q 'REJECTED' "$dir/self/log.circle" ||
      ! grep -q 'axiom SelfTest.ax' "$dir/self/log.axiom"; then
    echo "FAIL: the altered exports are rejected for another reason:"
    cat "$dir/self/log.bad" "$dir/self/log.circle" "$dir/self/log.axiom"; exit 1
  fi
done
echo "independent: self-test OK (a wrong proof, a circular one and an axiom are rejected)"

lake build safecc_lib >/dev/null 2>&1 || { echo "FAIL: lake build"; exit 1; }
theorems="$(awk '$1=="theorem" {print $2}' Lint/statements.txt)"
# The equations that Lean's code generator uses (`@[csimp]`): the executable
# rests on them, and no locked theorem does.
equations="$(lake env lean scripts/csimp-theorems.lean)"
[ "$(wc -l <<<"$equations" | tr -d ' ')" -ge 20 ] || { echo "FAIL: the @[csimp] theorems are not found"; exit 1; }
echo "independent: exporting $(wc -l <<<"$theorems" | tr -d ' ') locked theorems, $(wc -l <<<"$equations" | tr -d ' ') equations of the code generator, and what they depend on"
# shellcheck disable=SC2086
lake env "$bin/leanexport" safecc -- $theorems $equations >"$dir/safecc.export"
check "$dir/safecc.export" "${SIZE:-1250}" || { echo "FAIL: nanoda does not accept the export"; exit 1; }
echo "independent: OK"
