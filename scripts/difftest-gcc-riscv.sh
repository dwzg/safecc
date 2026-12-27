#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# The same target, another compiler: programs without undefined behaviour,
# compiled for RISC-V by gcc and by safecc, must end with the same status
# under qemu-user. The other tests compare with compilers for the host, whose
# types have other sizes: nothing there has a `long` of 32 bits, a `long
# double` in binary128 with the integers of RV32, or RV32's layout.
#
#   scripts/difftest-gcc-riscv.sh [FROM [COUNT]]
#
# The programs are those of tests/Run and tests/Exec, the held-out ones, and
# random ones, for each target: the seeds FROM to FROM + COUNT - 1 (0 and 40)
# of tests/Random/gen_model.py (conversions, arithmetic, calls) and
# gen_layout.py (types and layout), and a quarter as many of gen_fpbits.py
# (bit patterns through the operations on floating types).
#
# gcc compiles each program three times for a target: with -O0 and -O2 for
# registers for floating types, and with -O1 without them, where libgcc
# computes. If the three do not agree, the program has undefined behaviour or
# another choice of the implementation shows, and that is a failure too.
# safecc compiles it without checks and with them (--checked).
#
# Two choices of the implementation differ and stay out of the generators: an
# enumerated type is `int` in safecc, and `unsigned` in gcc if it has no
# negative value (C17 6.7.2.2p4), and `char32_t` is `unsigned long` in the gcc
# for bare machines on RV32, and `unsigned int` in safecc, as on Linux.
#
# The compiler is riscv64-unknown-elf-gcc (Debian and Ubuntu:
# gcc-riscv64-unknown-elf, which has libgcc for rv32gc, rv32imac, rv64gc and
# rv64imac), or the command RISCV_GCC. On a Mac that can be one in a container
# that has this folder and the temporary one (TMPDIR) at the same places:
#   RISCV_GCC="docker exec NAME riscv64-unknown-elf-gcc"
# SAFECC is the compiler to test, if not the one of this tree, and JOBS the
# number of programs at a time.
set -euo pipefail
cd "$(dirname "$0")/.."

# One program: difftest-gcc-riscv.sh --one FILE TARGET
if [ "${1:-}" = --one ]; then
  f="$2"; t="$3"
  b="$work/bin/$t.$(echo "$f" | tr '/ ' '__')"
  case "$t" in
    rv32) gccs=("-O0 -march=rv32gc -mabi=ilp32d" "-O2 -march=rv32gc -mabi=ilp32d" "-O1 -march=rv32imac -mabi=ilp32") ;;
    rv64) gccs=("-O0 -march=rv64gc -mabi=lp64d" "-O2 -march=rv64gc -mabi=lp64d" "-O1 -march=rv64imac -mabi=lp64") ;;
  esac
  # the status of the executable; a program that does not end has status 124
  status() { set +e; timeout 300 "qemu-riscv${t#rv}" "$1" >/dev/null 2>&1; echo $?; }
  want=""
  for o in "${gccs[@]}"; do
    # one thread, so an object of thread storage duration is a static one
    # shellcheck disable=SC2086
    if ! $RISCV_GCC -std=c17 -w -ffreestanding -nostdlib -static -D_Thread_local= $o \
        "$work/start.c" -x c "$f" -lgcc -o "$b.gcc" 2>"$b.err"; then
      echo "gcc-rv  FAIL $f ($t): gcc $o: $(grep -m 1 error "$b.err" || head -n 1 "$b.err")"; exit 0
    fi
    got="$(status "$b.gcc")"
    if [ -z "$want" ]; then want="$got"; fi
    if [ "$got" -ne "$want" ]; then
      echo "gcc-rv  FAIL $f ($t): gcc with $o exits $got, and with ${gccs[0]} $want"; exit 0
    fi
  done
  for mode in "" --checked; do
    # shellcheck disable=SC2086
    if ! $safecc "$f" -o "$b.elf" --target "$t" $mode 2>"$b.err"; then
      echo "gcc-rv  FAIL $f ($t${mode:+ $mode}): $(head -n 1 "$b.err")"; exit 0
    fi
    got="$(status "$b.elf")"
    if [ "$got" -ne "$want" ]; then
      echo "gcc-rv  FAIL $f ($t${mode:+ $mode}): exit $got, and gcc's exits $want"; exit 0
    fi
  done
  rm -f "$b".*
  echo ok; exit 0
fi

from="${1:-0}"; count="${2:-40}"
export RISCV_GCC="${RISCV_GCC:-riscv64-unknown-elf-gcc}"
if ! $RISCV_GCC --version >/dev/null 2>&1; then
  echo "gcc-rv  skip gcc for RISC-V not found (riscv64-unknown-elf-gcc, or RISCV_GCC)"; exit 0
fi
for t in 64 32; do
  command -v "qemu-riscv$t" >/dev/null 2>&1 || { echo "gcc-rv  skip qemu-riscv$t not found"; exit 0; }
done
[ -n "${SAFECC:-}" ] || lake build safecc >/dev/null
export safecc="${SAFECC:-.lake/build/bin/safecc}"
work="$(mktemp -d)"; export work
trap 'rm -rf "$work"' EXIT
mkdir "$work/bin"

# The start of a process on Linux (RISC-V ELF psABI, Linux's system calls), and
# the functions that gcc may call where a program calls none (its manual,
# "Standards").
cat >"$work/start.c" <<'C'
__asm__(".globl _start\n_start:\n"
        " .option push\n .option norelax\n la gp, __global_pointer$\n .option pop\n"
#if __riscv_xlen == 64
        " ld a0, 0(sp)\n addi a1, sp, 8\n"
#else
        " lw a0, 0(sp)\n addi a1, sp, 4\n"
#endif
        " andi sp, sp, -16\n call main\n li a7, 93\n ecall\n");
__attribute__((weak)) void *memcpy(void *d, const void *s, __SIZE_TYPE__ n) {
  char *a = d; const char *b = s;
  while (n--) *a++ = *b++;
  return d;
}
__attribute__((weak)) void *memmove(void *d, const void *s, __SIZE_TYPE__ n) {
  char *a = d; const char *b = s;
  if (a < b) while (n--) *a++ = *b++;
  else while (n--) a[n] = b[n];
  return d;
}
__attribute__((weak)) void *memset(void *d, int c, __SIZE_TYPE__ n) {
  char *a = d;
  while (n--) *a++ = (char)c;
  return d;
}
__attribute__((weak)) int memcmp(const void *x, const void *y, __SIZE_TYPE__ n) {
  const unsigned char *a = x, *b = y;
  for (; n--; a++, b++) if (*a != *b) return *a - *b;
  return 0;
}
__attribute__((weak)) void abort(void) {
  __asm__ volatile("li a7, 93\n li a0, 134\n ecall");
  __builtin_unreachable();
}
C

to=$((from + count)); quarter=$(((count + 3) / 4))
list() { for f in "$@"; do echo "$f $t"; done; }
for t in rv32 rv64; do
  case "$t" in rv32) model=ilp32 ;; rv64) model=lp64 ;; esac
  python3 tests/Random/gen_model.py "$from" "$to" "$work/model.$t" "$model"
  python3 tests/Random/gen_layout.py "$from" "$to" "$work/layout.$t" "$model"
  python3 tests/Random/gen_fpbits.py "$from" $((from + quarter)) "$work/fpbits.$t"
  list tests/Run/*.c tests/Exec/*.c tests/Heldout/*.c tests/Heldout2/*.c tests/Heldout3/*.c
  list "$work/model.$t"/*.c "$work/layout.$t"/*.c "$work/fpbits.$t"/*.c
done >"$work/list"

jobs="${JOBS:-$(getconf _NPROCESSORS_ONLN)}"
xargs -n 2 -P "$jobs" bash scripts/difftest-gcc-riscv.sh --one <"$work/list" >"$work/out"
n="$(wc -l <"$work/list" | tr -d ' ')"
ok="$(grep -c '^ok$' "$work/out" || true)"
if [ "$ok" -ne "$n" ]; then
  grep -v '^ok$' "$work/out" || true
  # the random programs that failed, to look at
  mkdir -p "${TMPDIR:-/tmp}/gcc-riscv"
  grep -o "$work/[a-z0-9.]*/[a-z0-9]*\.c" "$work/out" | sort -u | while read -r f; do
    cp "$f" "${TMPDIR:-/tmp}/gcc-riscv/$(basename "$(dirname "$f")").$(basename "$f")"
  done
  echo "gcc-rv  FAIL $((n - ok)) of $n programs; the random ones are in ${TMPDIR:-/tmp}/gcc-riscv"; exit 1
fi
version="$($RISCV_GCC -dumpfullversion)"
echo "gcc-rv  ok   $n programs, half of them for RV32 and half for RV64, exit as with gcc $version (compiled in 3 ways), without checks and with them"
