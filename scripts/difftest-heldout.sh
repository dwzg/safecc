#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# The held-out programs (tests/Heldout and tests/Heldout2, see the README.md of
# each): safecc's executables must
# exit with the status of EXPECTED.tsv, for both targets, with and without
# run-time checks. They run under qemu-user where it is present; without it
# the programs are only compiled. The interpreter is not run here, as it
# takes minutes on some of them.
#
# The program headers of every executable are read (scripts/check-wx.py): no
# page may be both writable and executable.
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
for corpus in tests/Heldout tests/Heldout2; do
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
        set +e; timeout 300 "$2" "$elf"; status=$?; set -e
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
[ "$fail" -eq 0 ] || exit 1
[ "$n" -gt 0 ] || { echo "heldout FAIL no programs"; exit 1; }
echo "heldout ok   $n programs compile for both targets, with and without checks; $ran executables run, with the expected status"
