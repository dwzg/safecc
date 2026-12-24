#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# Random programs (tests/Random) against gcc or clang: the interpreter of the
# core semantics on RV64 and RV32, the surface semantics where the program is
# in its fragment and, where qemu-riscv64 and qemu-riscv32 are installed, the
# executables, must return what the host compiler's program does. Where the
# host compiler has the undefined-behaviour sanitizer, a program that it
# reports is an error of the generator. The programs of gen_bits.py are
# compiled with the run-time checks too (`--checked`; the interpreter of the
# checked semantics is too slow for some), and those of gen_safe.py are also
# run and compiled as programs of the safe profile (`--safe`), in which all of
# them must be.
#
#   scripts/difftest-random.sh [FROM [COUNT]]
#
# The seeds FROM to FROM + COUNT - 1 (0 and 40) of each generator, a quarter as
# many of gen_floats.py. The same
# seeds give the same programs, so ci.sh runs the same ones each time; try
# others by hand after a change of the elaborator or the back end. SAFECC is the
# compiler to test, if not the one of this tree.
set -euo pipefail
cd "$(dirname "$0")/.."
from="${1:-0}"; count="${2:-40}"

[ -n "${SAFECC:-}" ] || lake build safecc >/dev/null
safecc="${SAFECC:-.lake/build/bin/safecc}"
dir="$(mktemp -d)"
trap 'rm -rf "$dir"' EXIT
cc=""
for c in gcc clang; do command -v "$c" >/dev/null 2>&1 && { cc="$c"; break; }; done
[ -n "$cc" ] || { echo "random  skipped: neither gcc nor clang is installed"; exit 0; }
san="-fsanitize=undefined -fno-sanitize-recover=undefined"
echo 'int main(void) { return 0; }' >"$dir/san.c"
# shellcheck disable=SC2086
if ! { $cc $san "$dir/san.c" -o "$dir/san" 2>/dev/null && "$dir/san"; }; then san=""; fi

ran=0; elf=0; surface=0
for gen in ints bits safe paths bytes floats; do
  case "$gen" in ints|paths|bytes|floats) modes=("") ;; bits) modes=("" --checked) ;; safe) modes=("" --safe) ;; esac
  mkdir "$dir/$gen"
  # an operation on a floating type is a call that the interpreters run, so
  # fewer of those programs
  n="$count"; [ "$gen" != floats ] || n=$(((count + 3) / 4))
  python3 "tests/Random/gen_$gen.py" "$from" $((from + n)) "$dir/$gen"
  for f in "$dir/$gen"/*.c; do
    seed="$gen $(basename "$f" .c)"
    # shellcheck disable=SC2086
    $cc -std=c17 -w -funsigned-char -ffp-contract=off $san "$f" -o "$dir/host"
    set +e; "$dir/host" 2>"$dir/err"; want=$?; set -e
    if [ -s "$dir/err" ]; then
      echo "random  FAIL $seed: the program has undefined behaviour: $(head -n 1 "$dir/err")"; exit 1
    fi
    for t in rv64 rv32; do
      for mode in "${modes[@]}"; do
        if [ "$mode" != --checked ]; then
          # shellcheck disable=SC2086
          { set +e; "$safecc" --run $mode "$f" --target "$t" 2>"$dir/err"; got=$?; set -e; }
          if [ "$got" -ne "$want" ] || [ -s "$dir/err" ]; then
            echo "random  FAIL $seed ($t $mode): the interpreter gives $got, $cc $want: $(head -n 1 "$dir/err")"
            cp "$f" "${TMPDIR:-/tmp}/random-$gen-$(basename "$f")"; exit 1
          fi
        fi
        # shellcheck disable=SC2086
        "$safecc" "$f" -o "$dir/elf" --target "$t" $mode
        if command -v "qemu-riscv${t#rv}" >/dev/null 2>&1; then
          set +e; "qemu-riscv${t#rv}" "$dir/elf"; got=$?; set -e
          if [ "$got" -ne "$want" ]; then
            echo "random  FAIL $seed ($t $mode): the executable gives $got, $cc $want"; exit 1
          fi
          elf=$((elf + 1))
        fi
      done
      set +e; "$safecc" --run-surface "$f" --target "$t" 2>"$dir/err"; got=$?; set -e
      if ! grep -q "outside the fragment" "$dir/err"; then
        if [ "$got" -ne "$want" ] || [ -s "$dir/err" ]; then
          echo "random  FAIL $seed ($t): the surface semantics gives $got, $cc $want: $(head -n 1 "$dir/err")"
          cp "$f" "${TMPDIR:-/tmp}/random-$gen-$(basename "$f")"; exit 1
        fi
        surface=$((surface + 1))
      fi
    done
    ran=$((ran + 1))
  done
done
echo "random  ok   $ran programs agree with $cc in the interpreter on both targets, $surface runs in the surface semantics, and $elf executables"
