#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# The held-out programs (tests/Heldout, Heldout2 and Heldout3, see the README.md of
# each): safecc's executables must
# exit with the status of EXPECTED.tsv, for both targets, with and without
# run-time checks. They run under qemu-user where it is present; without it
# the programs are only compiled. The interpreter is not run here, as it
# takes minutes on some of them.
#
# The program headers of every executable are read (scripts/check-wx.py): no
# page may be both writable and executable.
#
# The check of the safe profile has a limit of 20 s for three programs on RV32: it
# takes less than 2 s, and took 16 to 65 s when it repeated a search at each
# call (safecc/Safe/Check.lean, "What is computed once").
#
# With --keep DIR, the executables are left in DIR (to run them elsewhere).
set -euo pipefail
cd "$(dirname "$0")/.."

lake build safecc >/dev/null
if [ "${1:-}" = --keep ]; then
  dir="$2"; mkdir -p "$dir"
else
  dir="$(mktemp -d)"
  trap 'rm -rf "$dir"' EXIT
fi

n=0
ran=0
fail=0
for corpus in tests/Heldout tests/Heldout2 tests/Heldout3; do
while IFS=$'\t' read -r f want; do
  case "$f" in *.c) ;; *) continue ;; esac
  for pair in "rv64 qemu-riscv64" "rv32 qemu-riscv32"; do
    set -- $pair
    for mode in "" --checked; do
      elf="$dir/${f%.c}.$1${mode:+.checked}.elf"
      if ! .lake/build/bin/safecc "$corpus/$f" -o "$elf" --target "$1" $mode 2>"$dir/err"; then
        echo "heldout FAIL $f ($1 $mode): $(head -n 1 "$dir/err")"; fail=1; continue
      fi
      if command -v "$2" >/dev/null 2>&1; then
        set +e; timeout 900 "$2" "$elf"; status=$?; set -e
        if [ "$status" -ne "$want" ]; then
          echo "heldout FAIL $f ($2 $mode): exit $status, expected $want"; fail=1
        fi
        ran=$((ran + 1))
      fi
    done
  done
  n=$((n + 1))
done <"$corpus/EXPECTED.tsv"
done
rm -f "$dir/err"
scripts/check-wx.py "$dir"/*.elf || fail=1
if command -v timeout >/dev/null 2>&1; then
  # the first two are in the profile, and the third is not (status 1)
  for r in "Heldout2/36_kalman_tracker 0" "Heldout/lu 0" "Heldout2/32_bignum_rsa 1"; do
    set -- $r
    set +e; timeout 20 .lake/build/bin/safecc --profile "tests/$1.c" --target rv32 >/dev/null 2>&1; status=$?; set -e
    if [ "$status" -eq 124 ]; then
      echo "heldout FAIL $1.c (rv32): --profile takes more than 20 s"; fail=1
    elif [ "$status" -ne "$2" ]; then
      echo "heldout FAIL $1.c (rv32): --profile exits $status, expected $2"; fail=1
    fi
  done
fi
[ "$fail" -eq 0 ] || exit 1
[ "$n" -gt 0 ] || { echo "heldout FAIL no programs"; exit 1; }
echo "heldout ok   $n programs compile for both targets, with and without checks; $ran executables run, with the expected status"
