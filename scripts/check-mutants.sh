#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# Mutation check: are the theorems strong enough to notice a wrong
# elaborator? Each mutant below is a deliberate bug in the elaborator
# (safecc/Front/Elab). For each, this script copies the repository to a
# scratch directory, applies the mutant there, and builds the proofs of
# the front end (TARGETS, default safecc.Front.Sem.ElabRun). The proofs
# must FAIL to build:
#
#   caught    a proof module under safecc/Front/Sem fails: the theorems
#             notice the bug;
#   SURVIVED  everything builds: the theorems do not notice the bug. This
#             is a finding about the theorems (the bug lies outside the
#             fragment they cover, or they are too weak); report it,
#             never hide it by removing the mutant;
#   invalid   the mutant does not apply (the code changed: update it) or
#             breaks the elaborator itself (it does not type-check).
#
# The checkout is never touched. Not part of scripts/ci.sh: each mutant
# rebuilds the proofs that depend on the elaborator (up to the whole of
# safecc/Front/Sem for a survivor), so run it before publishing results
# and before a release.
#
# The differential tests cannot run on a mutant: the driver imports the
# whole library, proofs included, so it does not build either.
#
# Usage: scripts/check-mutants.sh [--keep] [MUTANT ...]
#   MUTANT      run only these (default: all); --list prints them
#   --keep      keep the scratch copies (printed at the end)
# Environment: TARGETS (lake targets to build), MUTANT_DIR (scratch root).
# Exits with 1 if a mutant survived or is invalid.
set -euo pipefail
cd "$(dirname "$0")/.."
root="$(pwd)"

TARGETS="${TARGETS:-safecc.Front.Sem.ElabRun}"

# mutant NAME FILE OLD NEW WHAT: in FILE, replace the whole lines OLD
# (which must occur exactly once) by NEW; WHAT says what the bug breaks.
names=(); files=(); olds=(); news=(); whats=()
mutant() { names+=("$1"); files+=("$2"); olds+=("$3"); news+=("$4"); whats+=("$5"); }

mutant sub-swap safecc/Front/Elab/Expr.lean \
  '        | _, _ => arithBinop .sub a b' \
  '        | _, _ => arithBinop .sub b a' \
  'integer a - b elaborated as b - a (§6.5.6p6)'
mutant conv-drop safecc/Front/Elab/Conv.lean \
  $'  match dst, v.t with\n  | .int k, .int _ => return toKind k v\n  | .int _, .float _ | .float _, .int _ | .float _, .float _ => arithConv dst v' \
  $'  match dst, v.t with\n  | .int k, .int _ => return v.e\n  | .int _, .float _ | .float _, .int _ | .float _, .float _ => arithConv dst v' \
  'no conversion of an integer to the type it is assigned to (§6.5.16.1p2)'
mutant member-offset safecc/Front/Elab/Expr.lean \
  '          let off := if u then 0 else alignUp cur (max al req)' \
  '          let off := if u then 0 else alignUp (cur + 1) (max al req)' \
  'a member of a structure placed after one more byte of padding (§6.7.2.1p15)'
mutant bitfield-width safecc/Front/Elab/Conv.lean \
  '    let hi := min (sh + w) (8 * i + 8) - 8 * i' \
  '    let hi := min (sh + w - 1) (8 * i + 8) - 8 * i' \
  'a bit-field store writes one bit fewer (§6.7.2.1p10)'
mutant land-lor safecc/Front/Elab/Expr.lean \
  '        return { e := if op == .land then .logAnd x y else .logOr x y, t := tInt }' \
  '        return { e := if op == .land then .logOr x y else .logAnd x y, t := tInt }' \
  '&& elaborated as || and the converse (§6.5.13, §6.5.14)'
# Survives (2026-12-21): floating types are outside the fragment of the
# surface semantics, so no theorem speaks of floating arithmetic. Kept so
# that the gap stays visible until they are in.
mutant float-sub-swap safecc/Front/Elab/Conv.lean \
  '    return { e := ← fpCall (name ++ sz) R [R, R] [x, y], t }' \
  '    return { e := ← fpCall (name ++ sz) R [R, R] [y, x], t }' \
  'floating a - b (and a / b) computed with the operands swapped (§6.5.5, §6.5.6)'

keep=0
only=()
while [ $# -gt 0 ]; do
  case "$1" in
    --keep) keep=1 ;;
    --list) for i in "${!names[@]}"; do echo "${names[$i]}: ${whats[$i]}"; done; exit 0 ;;
    -*) echo "unknown option $1" >&2; exit 2 ;;
    *) only+=("$1") ;;
  esac
  shift
done

scratch="${MUTANT_DIR:-$(mktemp -d)}"
mkdir -p "$scratch"
echo "mutants: scratch directory $scratch; targets: $TARGETS"

# Build the targets in DIR, logging to LOG; stop at the first failing
# module (only this build's own process group is stopped).
build() { # DIR LOG -> 0 built, 1 failed
  local dir="$1" log="$2"
  ( cd "$dir" && exec perl -e 'setpgrp(0, 0); exec @ARGV' lake build $TARGETS ) >"$log" 2>&1 &
  local pid=$!
  while kill -0 "$pid" 2>/dev/null; do
    if grep -q '^error: .*\.lean:' "$log"; then
      sleep 2
      kill -TERM -- "-$pid" 2>/dev/null || true
      wait "$pid" 2>/dev/null || true
      return 1
    fi
    sleep 5
  done
  wait "$pid"
}

results=()
bad=0
for i in "${!names[@]}"; do
  name="${names[$i]}"; file="${files[$i]}"; old="${olds[$i]}"; new="${news[$i]}"
  what="${whats[$i]}"
  if [ ${#only[@]} -gt 0 ] && ! printf '%s\n' "${only[@]}" | grep -qx "$name"; then continue; fi
  dir="$scratch/$name"
  rm -rf "$dir"
  # an APFS clone where available, so that the build products are reused
  cp -c -R "$root" "$dir" 2>/dev/null || cp -R "$root" "$dir"
  if ! OLD="$old" NEW="$new" python3 - "$dir/$file" <<'PY'
import os, sys
p = sys.argv[1]; old = os.environ["OLD"]; new = os.environ["NEW"]
lines = open(p, encoding="utf-8").read().split("\n")
o = old.split("\n")
at = [i for i in range(len(lines)) if lines[i:i + len(o)] == o]
if len(at) != 1:
    sys.exit(1)
lines[at[0]:at[0] + len(o)] = new.split("\n")
open(p, "w", encoding="utf-8").write("\n".join(lines))
PY
  then
    results+=("invalid   $name: the line to replace is not found exactly once in $file")
    bad=1
    continue
  fi
  start=$(date +%s)
  log="$dir/mutant-build.log"
  if build "$dir" "$log"; then
    verdict="SURVIVED"
    bad=1
  else
    failed="$(grep -o '^error: [^:]*\.lean' "$log" | head -1 | sed 's/^error: //')"
    case "$failed" in
      safecc/Front/Sem/*) verdict="caught" ;;
      *) verdict="invalid"; bad=1 ;;
    esac
    verdict="$verdict ($failed)"
  fi
  secs=$(( $(date +%s) - start ))
  line="$(printf '%-9s %s: %s [%ss]' "${verdict%% *}" "$name" "$what" "$secs")"
  if [ "${verdict#* }" != "$verdict" ]; then line="$line ${verdict#* }"; fi
  results+=("$line")
  echo "$line"
  [ "$keep" -eq 1 ] || rm -rf "$dir"
done

echo "--- mutants ---"
printf '%s\n' "${results[@]}"
if [ "$keep" -eq 1 ]; then
  echo "copies kept in $scratch"
else
  rmdir "$scratch" 2>/dev/null || true
fi
exit "$bad"
