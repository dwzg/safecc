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
# them must be. So must those of gen_safe_floats.py, which compute with floating
# types, and of gen_safe_traps.py, which may apply an operator, a subscript or a
# conversion where it is undefined: they are compiled with a bound on their
# memory (`--bounded`), and run in the interpreter on RV64. Where the sanitizers
# report a program of gen_safe_traps.py, it must end with status 134, and the
# surface semantics must find undefined behaviour too. Those of gen_safe_moves.py
# move pointers over arrays; a pointer that leaves its array is undefined where it is
# formed, which no sanitizer reports, so the program for the host (`-DHOST`) says
# itself where it is, with status 134. Those of gen_safe_zero.py read objects that are
# not assigned on every path, which the profile sets to 0 and names: nothing else may be on
# the standard error. The program for the host initializes them with 0. In those of odd seeds a
# function assigns every object first; in the others the surface semantics may find that an
# unassigned object is read, which counts as no run of it. Those of gen_safe_stored.py store
# pointers to objects of static storage duration in lists, trees and tables. Half of them
# call functions through stored pointers, and say so in their first line: --bounded must
# reject these, and compile the others. Those of gen_floats.py
# compute with `float`, `double` and `long double`, and are compiled with the
# run-time checks too; what they compute in `long double` is exact in 53 bits, as
# the type has another format on each host. Those of gen_decls.py have the
# declarations that are written in another way before they are compiled or get a
# meaning (safecc.Front.Rewrite), which no theorem is about. Those of gen_assign.py
# combine an lvalue that has side effects with right operands of many forms, and
# those of gen_promote.py compute with the values of bit-fields as they are, in
# the types that these have in expressions, and store to volatile ones and their
# neighbours. A program outside the fragment of the surface semantics is an error, but for these:
# some of gen_assign.py (volatile objects of floating types, and `op=` on other volatile ones with a
# floating operand); all of gen_scopes.py, as they define enumerations in parameter lists, casts and
# the operands of `sizeof`, which the fragment does not read; those of gen_tokens.py with a string
# literal that has a prefix L, u or U, as it reads those of `char` only; and on RV32 those of
# gen_promote.py with a volatile bit-field that is accessed by 64 bits, for which the lowering is
# not proved.
# Those of gen_scopes.py use three names as typedef names, objects, constants,
# parameters and tags in nested scopes, and those of gen_tokens.py add up the types and
# values of constants and string literals. Those of gen_rounding.py have the
# hard cases of the operations on floating types: results at the middle of two
# values or beside it, subnormal and infinite ones, NaNs. The generator computes
# what is right, without a compiler, and each must return 0; a host whose `long
# double` is not that of RISC-V, and that has no `_Float128`, leaves out the
# checks of that type, and safecc makes them all the same. The texts of
# gen_macros.py are for the preprocessor: `safecc -E` must give the
# preprocessing tokens that the host compiler gives, and reject a text that it
# rejects. Their #if expressions and groups have values the generator knows. The
# white space that `#` keeps in a string is compared with gcc only: the standard
# does not say how much is left around a replaced macro, and clang drops some.
#
#   scripts/difftest-random.sh [FROM [COUNT]]
#
# The seeds FROM to FROM + COUNT - 1 (0 and 40) of each generator, a quarter as
# many of gen_floats.py and gen_rounding.py, and ten times as many of
# gen_macros.py. The same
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
san="-fsanitize=undefined,float-cast-overflow -fno-sanitize-recover=all"
echo 'int main(void) { return 0; }' >"$dir/san.c"
# shellcheck disable=SC2086
if ! { $cc $san "$dir/san.c" -o "$dir/san" 2>/dev/null && "$dir/san"; }; then san=""; fi

# Take the notes about objects of $1 that are set to 0 out of $dir/err; each has to name
# one that the program declares so.
zeroed=0
notes() {
  sed -n "s,^safecc: $1: note: [a-z0-9]*: \([a-z0-9]*\) may be read before it is assigned; it is set to zero where it is declared (C17 6\.7\.9p10\, J\.2)\$,\1,p" "$dir/err" >"$dir/named"
  while read -r x; do
    grep -Eq " $x(\[[0-9]*\])* ZERO;" "$1" || { echo "$x is not to be set to 0" >>"$dir/err"; return; }
    zeroed=$((zeroed + 1))
  done <"$dir/named"
  grep -v "^safecc: $1: note: .* it is set to zero where it is declared (C17 6.7.9p10, J.2)\$" "$dir/err" >"$dir/rest" || true
  mv "$dir/rest" "$dir/err"
}

ran=0; elf=0; surface=0; bound=0; calls=0
for gen in ints bits safe safe_floats safe_traps safe_moves safe_zero safe_stored paths bytes floats rounding decls scopes tokens assign promote; do
  # the modes of the executables, and those of the interpreter on RV64 and RV32
  case "$gen" in
    ints|paths|bytes|rounding|decls|scopes|tokens|assign|promote) modes=(""); run64=("") run32=("") ;;
    bits|floats) modes=("" --checked) run64=("") run32=("") ;;
    safe) modes=("" --safe) run64=("" --safe) run32=("" --safe) ;;
    safe_floats) modes=("" --bounded) run64=("") run32=() ;;
    safe_traps) modes=(--bounded) run64=(--safe) run32=() ;;
    safe_moves) modes=(--bounded) run64=(--safe) run32=(--safe) ;;
    safe_zero) modes=(--bounded) run64=(--safe) run32=() ;;
    safe_stored) modes=(--bounded) run64=(--safe) run32=() ;;
  esac
  # gcc does not report an overflow in a value that a conversion then cuts off,
  # so clang is asked for these where it is there
  hc="$cc"
  if [ "$gen" = safe_traps ]; then
    [ -n "$san" ] || continue
    # shellcheck disable=SC2086
    if clang $san "$dir/san.c" -o "$dir/san" 2>/dev/null && "$dir/san"; then hc=clang; fi
  fi
  inside=0
  mkdir "$dir/$gen"
  # an operation on a floating type is a call that the interpreter runs, so
  # fewer of those programs
  n="$count"; case "$gen" in floats|rounding) n=$(((count + 3) / 4)) ;; esac
  python3 "tests/Random/gen_$gen.py" "$from" $((from + n)) "$dir/$gen"
  for f in "$dir/$gen"/*.c; do
    seed="$gen $(basename "$f" .c)"
    # shellcheck disable=SC2086
    "$hc" -std=c17 -w -funsigned-char -ffp-contract=off -DHOST -I include $san "$f" -o "$dir/host"
    # what the shell says of a program that a sanitizer aborts goes there too
    set +e; { "$dir/host"; } 2>"$dir/err"; want=$?; set -e
    if [ "$gen" = rounding ] && [ "$want" -ne 0 ]; then
      echo "random  FAIL $seed: $hc disagrees with the generator in check $want"; exit 1
    fi
    if [ "$gen" = safe_traps ] && [ -s "$dir/err" ]; then
      want=134
    elif [ -s "$dir/err" ]; then
      echo "random  FAIL $seed: the program has undefined behaviour: $(head -n 1 "$dir/err")"; exit 1
    fi
    for t in rv64 rv32; do
      if [ "$t" = rv64 ]; then runs=("${run64[@]}"); else runs=("${run32[@]+"${run32[@]}"}"); fi
      for mode in "${runs[@]+"${runs[@]}"}"; do
        # shellcheck disable=SC2086
        { set +e; "$safecc" --run $mode "$f" --target "$t" 2>"$dir/err"; got=$?; set -e; }
        [ "$gen" != safe_zero ] || notes "$f"
        if [ "$got" -ne "$want" ] || [ -s "$dir/err" ]; then
          echo "random  FAIL $seed ($t $mode): the interpreter gives $got, $hc $want: $(head -n 1 "$dir/err")"
          cp "$f" "${TMPDIR:-/tmp}/random-$gen-$(basename "$f")"; exit 1
        fi
      done
      use=("${modes[@]}")
      if [ "$gen" = safe_stored ]; then
        if head -n 1 "$f" | grep -qx '/\* calls through stored pointers \*/'; then
          # there is no bound on the memory of such a program
          use=(--safe)
          mkdir "$dir/unbounded.$calls"
          set +e; "$safecc" "$f" -o "$dir/unbounded.$calls/elf" --target "$t" --bounded 2>"$dir/err"; got=$?; set -e
          if [ "$got" -ne 1 ] || [ -e "$dir/unbounded.$calls/elf" ] || [ "$(cat "$dir/err")" != \
              "safecc: $f: not bounded: a function is called through a pointer, or functions call each other in a cycle" ]; then
            echo "random  FAIL $seed ($t --bounded): exit $got, not rejected for its calls through pointers: $(head -n 1 "$dir/err")"; exit 1
          fi
          calls=$((calls + 1))
        else
          bound=$((bound + 1))
        fi
      fi
      for mode in "${use[@]}"; do
        # shellcheck disable=SC2086
        "$safecc" "$f" -o "$dir/elf" --target "$t" $mode 2>"$dir/err" || { cat "$dir/err"; echo "random  FAIL $seed ($t $mode): not compiled"; exit 1; }
        [ "$gen" != safe_zero ] || notes "$f"
        if [ -s "$dir/err" ]; then echo "random  FAIL $seed ($t $mode): $(head -n 1 "$dir/err")"; exit 1; fi
        if command -v "qemu-riscv${t#rv}" >/dev/null 2>&1; then
          set +e; "qemu-riscv${t#rv}" "$dir/elf"; got=$?; set -e
          if [ "$got" -ne "$want" ]; then
            echo "random  FAIL $seed ($t $mode): the executable gives $got, $hc $want"; exit 1
          fi
          elf=$((elf + 1))
        fi
      done
      if [ "$t" = rv32 ] && [ ${#run32[@]} -eq 0 ]; then continue; fi
      # a count that is too large is no undefined behaviour of itself
      if [ "$gen" = safe_moves ] && [ "$want" -eq 134 ]; then continue; fi
      set +e; "$safecc" --run-surface "$f" --target "$t" 2>"$dir/err"; got=$?; set -e
      # a mistake of the semantics or of the implementation, whatever the program does
      if grep -q "object of the implementation was overwritten" "$dir/err"; then
        echo "random  FAIL $seed ($t): $(head -n 1 "$dir/err")"
        cp "$f" "${TMPDIR:-/tmp}/random-$gen-$(basename "$f")"; exit 1
      fi
      if [ "$want" -eq 134 ] && grep -q "undefined behaviour" "$dir/err"; then got=134; : >"$dir/err"; fi
      if [ "$gen" = safe_zero ] && [ $((10#$(basename "$f" .c | tr -d r) % 2)) -eq 0 ] && grep -q "undefined behaviour: uninitialized" "$dir/err"; then continue; fi
      if ! grep -q "outside the fragment" "$dir/err"; then
        if [ "$got" -ne "$want" ] || [ -s "$dir/err" ]; then
          echo "random  FAIL $seed ($t): the surface semantics gives $got, $hc $want: $(head -n 1 "$dir/err")"
          cp "$f" "${TMPDIR:-/tmp}/random-$gen-$(basename "$f")"; exit 1
        fi
        surface=$((surface + 1)); inside=$((inside + 1))
      else
        # or a generator could stop testing the semantics, and nobody would see it
        case "$gen $t" in
          scopes*|assign*) out=ok ;;
          tokens*) out="$(if grep -Eq '[LuU]"' "$f"; then echo ok; fi)" ;;
          "promote rv32") out="$(if grep -q "the lowering is not proved for it" "$dir/err"; then echo ok; fi)" ;;
          *) out="" ;;
        esac
        if [ -z "$out" ]; then
          echo "random  FAIL $seed ($t): outside the fragment: $(head -n 1 "$dir/err")"
          cp "$f" "${TMPDIR:-/tmp}/random-$gen-$(basename "$f")"; exit 1
        fi
      fi
    done
    ran=$((ran + 1))
  done
  # and most of the runs of these have to be inside all the same
  if [ "$gen" = assign ] && [ "$inside" -lt "$count" ] || [ "$gen" = promote ] && [ "$inside" -le "$count" ] && [ "$count" -ge 10 ]; then
    echo "random  FAIL $gen: only $inside runs of $((2 * count)) are inside the fragment"; exit 1
  fi
  # a generator that never gets a value from the semantics does not test it
  if [ "$gen" != scopes ] && [ "$inside" -eq 0 ] && [ "$count" -ge 2 ]; then
    echo "random  FAIL $gen: no run in the surface semantics gives a value"; exit 1
  fi
  echo "random       $gen: $inside runs in the surface semantics"
done
# both kinds of programs of gen_safe_stored.py, where there are two seeds or more
if [ "$count" -ge 2 ] && { [ "$bound" -eq 0 ] || [ "$calls" -eq 0 ]; }; then
  echo "random  FAIL safe_stored: $bound programs with a bound on their memory, $calls without"; exit 1
fi
mkdir "$dir/macros"
python3 tests/Random/gen_macros.py $((10 * from)) $((10 * (from + count))) "$dir/macros"
# the tokens of a text, one a line
tokens() {
  "$safecc" --lex "$1" >"$1.tokens"
  if [ "$cc" = clang ] || "$cc" --version | grep -q clang; then
    tr -d ' ' <"$1.tokens" >"$1.tokens.1"; mv "$1.tokens.1" "$1.tokens"
  fi
}
macros=0; rejected=0
for f in "$dir/macros"/*.c; do
  seed="macros $(basename "$f" .c)"
  set +e
  "$safecc" -E "$f" >"$f.ours" 2>"$dir/err"; got=$?
  "$cc" -E -P -std=c17 -undef -pedantic-errors "$f" >"$f.host" 2>"$dir/host.err"; want=$?
  set -e
  if [ $((got != 0)) -ne $((want != 0)) ]; then
    echo "random  FAIL $seed: only one of safecc and $cc rejects it: $(cat "$dir/err" "$dir/host.err" | head -n 1)"
    cp "$f" "${TMPDIR:-/tmp}/random-macros-$(basename "$f")"; exit 1
  fi
  if [ "$got" -ne 0 ]; then rejected=$((rejected + 1)); continue; fi
  tokens "$f.ours"; tokens "$f.host"
  if ! cmp -s "$f.ours.tokens" "$f.host.tokens" || grep -q WRONG "$f.ours"; then
    echo "random  FAIL $seed: the preprocessing tokens are not those of $cc"
    diff "$f.ours.tokens" "$f.host.tokens" | head -n 5 || true
    cp "$f" "${TMPDIR:-/tmp}/random-macros-$(basename "$f")"; exit 1
  fi
  macros=$((macros + 1))
done
echo "random  ok   $macros texts preprocessed as $cc does, $rejected rejected by both"
echo "random  ok   stored pointers: $bound times --bounded gives a bound, $calls times it rejects calls through them"
echo "random  ok   $ran programs agree with $cc in the interpreter, $surface runs in the surface semantics, and $elf executables, $zeroed notes of objects set to 0"
