#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# Tests the specification itself. The surface semantics (safecc/Front/Sem) is
# what the end-to-end theorems say C means; `safecc --run-surface` runs it, by
# an evaluator proved sound (Front.Sem.evalProg_sound). This runs every test
# program that is in its fragment, for RV64 and RV32, and compares:
#   - tests/Run and tests/Run/ordinary with the interpreter of the core
#     semantics (`safecc --run`), which scripts/difftest-run.sh compares with
#     gcc and clang;
#   - tests/Run/ub and tests/Run/trap, whose behaviour is undefined: the
#     semantics must find that too;
#   - tests/Heldout, Heldout2 and Heldout3 with their EXPECTED.tsv, what clang gave;
#   - tests/Surface, written against the semantics from the text of the
#     standard: each program checks itself and returns 0, or the number of the
#     check that failed. gcc 14 returns 0 too, but for init_override.c, where
#     it is wrong (see there). Those of tests/Surface/ub are undefined.
#   - tests/Surface/apart: where the semantics is known not to say what the
#     standard says.
# A program of tests/Run that was in the fragment (paper/generated/fragment-programs.txt)
# has to be in it still. Every difference is a finding. tests/Surface/DIFFERENCES.tsv lists the known
# ones, each with what the semantics does and why; any other one, and one that
# is listed but gone, fails.
#
#   scripts/difftest-surface.sh [FILE...]
#
# SURFACE_LIMIT is the time limit of a run in seconds (60): a program that
# takes longer is listed as slow and not compared. SURFACE_JOBS is the number
# of programs that run at once (1). SURFACE_OUT is a file for the table.
# SURFACE_SLOW is how many runs may be slow (any number): more of them mean that
# the evaluator got slower, and fail.
set -euo pipefail
cd "$(dirname "$0")/.."

lake build safecc >/dev/null
dir="$(mktemp -d)"
trap 'rm -rf "$dir"' EXIT
export SAFECC=.lake/build/bin/safecc LIMIT="${SURFACE_LIMIT:-60}"

if [ $# -gt 0 ]; then
  printf '%s\n' "$@" >"$dir/files"
else
  ls tests/Run/*.c tests/Run/ordinary/*.c tests/Run/ub/*.c tests/Run/trap/*.c tests/Heldout/*.c \
    tests/Heldout2/*.c tests/Heldout3/*.c tests/Surface/*.c tests/Surface/ub/*.c tests/Surface/apart/*.c >"$dir/files"
fi

# One line for the program $1 on the target $2: the file, the target, the
# verdict, the seconds, what the semantics gives, and what was expected.
cat >"$dir/one.sh" <<'ONE'
f="$1"; t="$2"; tmp="$3/$(echo "$f.$t" | tr / _)"
say() { printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$f" "$t" "$1" "$secs" "$2" "$3"; }
start=$(date +%s)
timeout "$LIMIT" "$SAFECC" --run-surface "$f" --target "$t" 2>"$tmp" && status=0 || status=$?
secs=$(($(date +%s) - start))
msg="$(head -n 1 "$tmp" | sed 's/^safecc: [^ ]*: //')"
if [ "$status" -eq 124 ] && [ "$secs" -ge "$LIMIT" ]; then say slow - -; exit; fi
case "$msg" in "outside the fragment"*)
  if grep -qxF "$f" paper/generated/fragment-programs.txt; then
    say FAIL "$msg" "inside, as paper/generated/fragment-programs.txt says"
  else say outside - -; fi
  exit ;;
esac
got="${msg:-$status}"
# a mistake of the semantics or of the implementation, whatever the program does
case "$msg" in *"object of the implementation was overwritten"*) say FAIL "$got" "no such failure"; exit ;; esac
known="$(awk -F'\t' -v f="$f" -v t="$t" '$1 == f || $1 == f ":" t {print $2}' tests/Surface/DIFFERENCES.tsv)"
case "$f" in
  */ub/*|*/trap/*) want="undefined behaviour" ;;
  tests/Heldout*/*) want="$(awk -F'\t' -v f="$(basename "$f")" '$1 == f {print $2}' "$(dirname "$f")/EXPECTED.tsv")" ;;
  tests/Surface/apart/*) want="$(awk -F'\t' -v f="$f" '$1 == f {print $3}' tests/Surface/DIFFERENCES.tsv)" ;;
  tests/Surface/*) want=0 ;;
  *)
    timeout "$((LIMIT * 4))" "$SAFECC" --run "$f" --target "$t" 2>"$tmp" && want=0 || want=$?
    if [ -s "$tmp" ]; then want="$(head -n 1 "$tmp" | sed 's/^safecc: [^ ]*: //')"
    elif [ "$want" -eq 124 ] && [ $(($(date +%s) - start - secs)) -ge $((LIMIT * 4)) ]; then say slow "$got" "(the core interpreter)"; exit; fi ;;
esac
same=no
case "$got" in "$want"|"undefined behaviour"*) [ "${got#"$want"}" != "$got" ] && same=yes ;; esac
if [ -n "$known" ]; then
  if [ "$known" = "$got" ]; then say known "$got" "$want"; else say FAIL "$got" "the listed difference: $known"; fi
elif [ "$same" = yes ]; then say ok "$got" "$want"
else say FAIL "$got" "$want"; fi
ONE

while read -r f; do for t in rv64 rv32; do printf '%s %s\n' "$f" "$t"; done; done <"$dir/files" |
  xargs -P "${SURFACE_JOBS:-1}" -n 2 sh -c 'bash "$0/one.sh" "$1" "$2" "$0"' "$dir" >"$dir/table"
LC_ALL=C sort -o "$dir/table" "$dir/table"
if [ -n "${SURFACE_OUT:-}" ]; then
  { printf 'file\ttarget\tverdict\tseconds\tsemantics\texpected\n'; cat "$dir/table"; } >"$SURFACE_OUT"
fi

awk -F'\t' '
  $3 == "FAIL"  {print "surface FAIL " $1 " (" $2 "): " $5 ", expected " $6}
  $3 == "known" {print "surface known " $1 " (" $2 "): " $5 ", expected " $6}
  $3 == "slow"  {print "surface slow " $1 " (" $2 ")"}' "$dir/table"
awk -F'\t' '
  {d = $1; sub(/\/[^\/]*$/, "", d); k = d "\t" $2; if (!(k in n)) o[++m] = k; n[k]++; c[k, $3]++}
  END {for (i = 1; i <= m; i++) {k = o[i]; split(k, a, "\t")
    printf "surface %-19s %s: %3d programs, %3d agree, %d differ as listed, %d differ, %d slow, %d outside the fragment\n",
      a[1], a[2], n[k], c[k, "ok"], c[k, "known"], c[k, "FAIL"], c[k, "slow"], c[k, "outside"]}}' "$dir/table"
if awk -F'\t' '$3 == "FAIL" {e = 1} END {exit !e}' "$dir/table"; then exit 1; fi
slow="$(awk -F'\t' '$3 == "slow" {n++} END {print n + 0}' "$dir/table")"
if [ -n "${SURFACE_SLOW:-}" ] && [ "$slow" -gt "$SURFACE_SLOW" ]; then
  echo "surface FAIL $slow runs take longer than $LIMIT s, and $SURFACE_SLOW may: did the evaluator get slower?"
  exit 1
fi
echo "surface ok   no difference but those of tests/Surface/DIFFERENCES.tsv (time limit $LIMIT s)"
