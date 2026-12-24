#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# How long safecc takes on large programs (scripts/gen-large.py): the seconds
# of processor time for each kind of program and each number of lines. The
# time should grow with the number of lines, and not with its square. Not run
# by ci.sh, as the numbers depend on the machine.
#
#   scripts/compile-time.sh [LINES...]
#
# LINES are the sizes (1000 10000 50000), TARGET is the target (rv64).
set -euo pipefail
cd "$(dirname "$0")/.."
[ $# -gt 0 ] || set -- 1000 10000 50000

lake build safecc >/dev/null
dir="$(mktemp -d)"
trap 'rm -rf "$dir"' EXIT
export LC_ALL=C
TIMEFORMAT=%U
printf 'kind'; printf '\t%s' "$@"; printf '\n'
for kind in funs one data globals; do
  printf '%s' "$kind"
  for n in "$@"; do
    python3 scripts/gen-large.py "$kind" "$n" >"$dir/p.c"
    t="$( { time .lake/build/bin/safecc "$dir/p.c" -o "$dir/p.elf" --target "${TARGET:-rv64}"; } 2>&1 )"
    printf '\t%s' "$t"
  done
  printf '\n'
done
