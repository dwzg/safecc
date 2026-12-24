#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# Self-test for the statement lock (scripts/check-statements.sh), like
# check-lint-fixtures.sh for the trust linter. From the list
# tests/StatementLock/list.txt it generates a lock, checks that the
# unchanged lock passes, then plants faults and checks that each is
# reported, and nothing else:
#   - an altered statement (one line of safecc.Front.parse_sound's type);
#   - an altered axiom set (safecc.C.Machine.runMain_iff);
#   - an altered body (safecc.Compiler.cLTS);
#   - a locked theorem dropped from the list (FixtureDropped.thm);
#   - a locked and listed theorem that no longer exists (FixtureMissing.thm);
#     nor is a lock written with it.
# safecc.Rv.eflts is left alone and must not be reported.
# It also checks that the body digest of a definition by structural
# recursion (safecc.Front.Sem.allocFuns) covers its auxiliary `._f`,
# which holds its cases (the body itself is only `brecOn` applied to it).
#
# Then it checks the lock of the definitions under the statements on two
# versions of a module, tests/StatementLock/{before,after}, that differ in
# such definitions while the statement of the listed theorem is the same.
set -euo pipefail
cd "$(dirname "$0")/.."

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
list=tests/StatementLock/list.txt
fail=0

scripts/check-statements.sh --list "$list" --lock "$tmp/lock" --accept >/dev/null
if ! out="$(scripts/check-statements.sh --list "$list" --lock "$tmp/lock" 2>&1)"; then
  echo "FAIL: the unchanged lock is rejected:"; echo "$out"; exit 1
fi
if ! awk '/^## /{name=$2} name=="safecc.Front.Sem.allocFuns" && /^body-aux:/' "$tmp/lock" \
    | grep -qF 'safecc.Front.Sem.allocFuns._f'; then
  echo "FAIL: the body digest of allocFuns does not cover allocFuns._f"; exit 1
fi

# The body digests must be of the definitions: different definitions have
# different ones. (A digest of printed text was once that of the printer's
# error message, for each declaration it could not print.)
for l in "$tmp/lock" docs/statements.lock; do
  dup="$(grep '^body-digest: [0-9a-f]' "$l" | sort | uniq -d)"
  if [ -n "$dup" ]; then
    echo "FAIL: definitions in $l share a body digest:"; echo "$dup"; exit 1
  fi
done

# Plant the faults.
cp "$list" "$tmp/list"
echo "theorem FixtureMissing.thm" >>"$tmp/list"
if scripts/check-statements.sh --list "$tmp/list" --lock "$tmp/missing" --accept >/dev/null; then
  echo "FAIL: a theorem that does not exist is accepted into a lock"; exit 1
fi
awk '
  /^## /{name=$2}
  name=="safecc.Front.parse_sound" && /^type-digest:/ {print "type-digest: 1111"; next}
  name=="safecc.Front.parse_sound" && /^type:/ {print; getline; sub(/ts/, "ts'\''"); print; next}
  name=="safecc.C.Machine.runMain_iff" && /^axioms:/ {print "axioms: Classical.choice, propext"; next}
  name=="safecc.Compiler.cLTS" && /^body-digest:/ {print "body-digest: 0000"; next}
  {print}
  END {
    print ""; print "## FixtureDropped.thm"; print "kind: theorem"
    print ""; print "## FixtureMissing.thm"; print "kind: theorem"
  }
' "$tmp/lock" >"$tmp/planted"
cp "$tmp/lock" "$tmp/lock.orig"
cp "$tmp/planted" "$tmp/lock"
if cmp -s "$tmp/lock" "$tmp/lock.orig"; then
  echo "FAIL: could not plant the faults"; exit 1
fi

set +e
out="$(scripts/check-statements.sh --list "$tmp/list" --lock "$tmp/lock" 2>&1)"
status=$?
set -e

if [ "$status" -eq 0 ]; then
  echo "FAIL: the check accepted a lock with planted faults"
  fail=1
fi
expected=(
  "safecc.Front.parse_sound: changed: type-digest"
  "safecc.C.Machine.runMain_iff: changed: axioms"
  "safecc.Compiler.cLTS: changed: body-digest"
  "FixtureDropped.thm: in the lock but no longer in"
  "FixtureMissing.thm: does not exist"
)
for e in "${expected[@]}"; do
  if ! grep -qF "  $e" <<<"$out"; then
    echo "FAIL: not reported: $e"
    fail=1
  fi
done
if grep -q "^  safecc.Rv.eflts" <<<"$out"; then
  echo "FAIL: reported the unchanged safecc.Rv.eflts"
  fail=1
fi
# The diff must show the altered statement text.
if ! grep -q "^-.*ts'" <<<"$out"; then
  echo "FAIL: the diff does not show the altered statement"
  fail=1
fi

if [ "$fail" -ne 0 ]; then
  echo "--- check output ---"; echo "$out"; exit 1
fi

# The definitions under the statements: compile the two versions, and
# compare what the tool prints for them.
lean="$(lake env printenv LEAN 2>/dev/null || true)"; lean="${lean:-lean}"
tool="$PWD/.lake/build/bin/stmtlock"
printf '%s\n' "import LockFixture" "theorem LockFixture.thm" "subject LockFixture.subject" >"$tmp/fixture.txt"
for v in before after; do
  mkdir "$tmp/$v"
  "$lean" -o "$tmp/$v/LockFixture.olean" "tests/StatementLock/$v/LockFixture.lean"
  LEAN_PATH="$tmp/$v" "$tool" "$tmp/fixture.txt" | grep -v '^axioms:' >"$tmp/$v.lock"
  LEAN_PATH="$tmp/$v" "$tool" --closure "$tmp/fixture.txt" >"$tmp/$v.under"
done
if ! cmp -s "$tmp/before.lock" "$tmp/after.lock"; then
  echo "FAIL: the statement of LockFixture.thm differs between the versions"; exit 1
fi
if ! grep -q '^subject LockFixture.subject ' "$tmp/before.under"; then
  echo "FAIL: LockFixture.subject is not under the statement"; exit 1
fi
got="$({ diff "$tmp/before.under" "$tmp/after.under" || true; } | awk '/^[<>]/ {print $3}' | LC_ALL=C sort -u | paste -sd' ' -)"
want="LockFixture.Rule LockFixture.helper LockFixture.rec'"
if [ "$got" != "$want" ]; then
  echo "FAIL: changed under the statement: $want"; echo "      reported: $got"; exit 1
fi
echo "statement lock fixtures: OK ($((${#expected[@]} + 3)) planted faults reported, no false positives)"
