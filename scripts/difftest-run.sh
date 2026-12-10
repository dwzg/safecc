#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# Run-time differential test. Each corpus program (tests/Difftest/Programs.lean):
#   1. runs in safecc's reference interpreter, which must give the expected
#      outcome;
#   2. is printed as C. Defined programs are compiled with gcc and clang
#      (-O0 and -O2, -funsigned-char to match the RISC-V LP64 data model) and
#      must exit with the same status. UB programs whose UB a sanitizer can see
#      must fail under gcc -fsanitize=address,undefined.
set -euo pipefail
cd "$(dirname "$0")/.."

lake build difftest-run >/dev/null
dir="$(mktemp -d)"
trap 'rm -rf "$dir"' EXIT

lake exe difftest-run "$dir"

compilers=()
for c in gcc clang; do command -v "$c" >/dev/null 2>&1 && compilers+=("$c"); done
if [ "${#compilers[@]}" -eq 0 ]; then
  echo "difftest-run: no host C compiler, skipping native runs"; exit 0
fi

flags=(-std=c17 -funsigned-char -w)
fail=0
while read -r name kind a b; do
  src="$dir/$name.c"
  if [ "$kind" = exit ]; then
    for c in "${compilers[@]}"; do
      for o in -O0 -O2; do
        "$c" "${flags[@]}" "$o" "$src" -o "$dir/$name.bin"
        set +e; "$dir/$name.bin"; status=$?; set -e
        if [ "$status" -eq "$a" ]; then
          echo "native  ok   $name ($c $o): exit $status"
        else
          echo "native  FAIL $name ($c $o): exit $status, expected $a"; fail=1
        fi
      done
    done
  else
    if [ "$b" = yes ] && command -v gcc >/dev/null 2>&1; then
      if gcc "${flags[@]}" -O0 -g -fsanitize=address,undefined -fno-sanitize-recover=all \
           "$src" -o "$dir/$name.san" 2>/dev/null; then
        set +e; "$dir/$name.san" >/dev/null 2>&1; status=$?; set -e
        if [ "$status" -ne 0 ]; then
          echo "sanit.  ok   $name: gcc sanitizers also report UB ($a)"
        else
          echo "sanit.  FAIL $name: interpreter reports $a, sanitized run exited 0"; fail=1
        fi
      else
        echo "sanit.  skip $name: sanitizer runtime not available"
      fi
    else
      echo "sanit.  n/a  $name: $a (not visible to sanitizers)"
    fi
  fi
done < "$dir/expectations.txt"

exit "$fail"
