#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# Run-time differential test. Each corpus program (tests/Difftest/Programs.lean):
#   1. runs in safecc's reference interpreter, which must give the expected
#      outcome, and is lexed by safecc as clang lexes it (with tests/Lex);
#      tests/Preprocess is preprocessed by safecc as clang preprocesses it;
#      the program as printed in C, and tests/Parse, are parsed by safecc;
#   2. has its RISC-V code (compiler pass 10) assembled by llvm-mc, if present,
#      and its ELF executable run under qemu-riscv64 and qemu-riscv32, if
#      present, which must exit with the expected status;
#   3. is printed as C. Defined programs are compiled with gcc and clang
#      (-O0 and -O2, -funsigned-char to match the RISC-V LP64 data model) and
#      must exit with the same status. UB programs whose UB a sanitizer can see
#      must fail under gcc -fsanitize=address,undefined.
# The printed programs also go through safecc's front end. Then the C
# programs of tests/Run, and those of several translation units of
# tests/Link, are elaborated by safecc from source, run in the interpreter,
# compiled to executables and compared with gcc and clang.
set -euo pipefail
cd "$(dirname "$0")/.."

lake build difftest-run safecc >/dev/null
dir="$(mktemp -d)"
trap 'rm -rf "$dir"' EXIT

lake exe difftest-run "$dir"

# Translation phases 1 to 3 (safecc.Front.lexFile, `safecc --lex`) must give
# the preprocessing tokens clang gives, on the corpus and on tests/Lex. Clang
# dumps its tokens after preprocessing, so these files have no directives.
# Up to version 22 or so there are tabs between the columns; since then there
# are spaces, and a \ stands before each \ and " of a token.
cat >"$dir/tokens.sed" <<'SED'
/^eof /d
/^[a-z0-9_]* '.*'	/{
  s/^[a-z0-9_]* '\(.*\)'	.*/\1/p
  d
}
/^[a-z0-9_]*  *'.*'  *Loc=</{
  s/^[a-z0-9_]*  *'\(.*\)'  *Loc=<.*/\1/
  s/\\\(.\)/\1/g
  p
}
SED
if command -v clang >/dev/null 2>&1; then
  n=0
  for f in tests/Lex/*.c "$dir"/*.c; do
    if ! diff <(.lake/build/bin/safecc --lex "$f") \
        <(clang -std=c17 -w -fno-dollars-in-identifiers -fsyntax-only -Xclang -dump-tokens "$f" 2>&1 |
          sed -n -f "$dir/tokens.sed") >"$dir/lex.diff"; then
      echo "lex     FAIL $f: tokens differ from clang's"
      cat "$dir/lex.diff"
      exit 1
    fi
    n=$((n + 1))
  done
  echo "lex     ok   $n files lexed as clang does"
else
  echo "lex     skip clang not found"
fi

# Translation phase 4 (safecc.Front.preprocess, `safecc -E`) must give the
# tokens clang's preprocessor gives, on tests/Preprocess: both outputs are
# lexed by `safecc --lex` and compared. Clang runs for RISC-V (unsigned
# char) without its own predefined macros and headers.
if command -v clang >/dev/null 2>&1; then
  n=0
  for f in tests/Preprocess/*.c; do
    .lake/build/bin/safecc -E "$f" >"$dir/pp.ours"
    clang --target=riscv64-unknown-elf -E -P -undef -nostdinc -ffreestanding -std=c17 -w "$f" \
      >"$dir/pp.clang"
    if ! diff <(.lake/build/bin/safecc --lex "$dir/pp.ours") \
        <(.lake/build/bin/safecc --lex "$dir/pp.clang") >"$dir/pp.diff"; then
      echo "pp      FAIL $f: preprocessed tokens differ from clang's"
      cat "$dir/pp.diff"
      exit 1
    fi
    n=$((n + 1))
  done
  echo "pp      ok   $n files preprocessed as clang does"
else
  echo "pp      skip clang not found"
fi

# Translation phases 5 to 7 and the parser (safecc.Front.parse, `safecc
# --parse`) must accept the corpus as the core language printer writes it,
# and tests/Parse; the result is checked to be a derivation in the grammar of
# C17 Annex A.2. Clang must accept tests/Parse as well, so that those files
# are C.
n=0
for f in tests/Parse/*.c "$dir"/*.c; do
  if ! .lake/build/bin/safecc --parse "$f" >/dev/null 2>"$dir/parse.err"; then
    echo "parse   FAIL $f"
    cat "$dir/parse.err"
    exit 1
  fi
  n=$((n + 1))
done
echo "parse   ok   $n files parsed"
if command -v clang >/dev/null 2>&1; then
  for f in tests/Parse/*.c; do
    if ! clang --target=riscv64-unknown-elf -ffreestanding -std=c17 -w -fsyntax-only "$f" \
        2>"$dir/parse.err"; then
      echo "parse   FAIL $f: clang rejects it"
      cat "$dir/parse.err"
      exit 1
    fi
  done
  echo "parse   ok   clang accepts tests/Parse"
else
  echo "parse   skip clang not found"
fi

# The corpus from source: the program as the core language printer writes it
# goes through the front end (`safecc --run`, for RV64, whose data model the
# printed types are for) and must give the expected outcome in the
# interpreter, and as an executable under qemu-riscv64. One program is left
# out: the printer writes the core statement that makes an object
# indeterminate as a comment, so the C text of ub_goto_uninit is defined.
n=0
while read -r name kind a b; do
  [ "$name" = ub_goto_uninit ] && continue
  set +e; .lake/build/bin/safecc --run "$dir/$name.c" 2>"$dir/run.err"; status=$?; set -e
  if [ "$kind" = exit ]; then
    if [ "$status" -ne "$a" ] || [ -s "$dir/run.err" ]; then
      echo "corpus  FAIL $name: from source the interpreter exits $status, expected $a"; exit 1
    fi
    if ! .lake/build/bin/safecc "$dir/$name.c" -o "$dir/run.elf" 2>"$dir/run.err"; then
      echo "corpus  FAIL $name: $(head -n 1 "$dir/run.err")"; exit 1
    fi
    if command -v qemu-riscv64 >/dev/null 2>&1; then
      set +e; timeout 60 qemu-riscv64 "$dir/run.elf"; status=$?; set -e
      if [ "$status" -ne "$a" ]; then
        echo "corpus  FAIL $name (qemu-riscv64): from source exit $status, expected $a"; exit 1
      fi
    fi
  elif [ "$status" -ne 125 ] || ! grep -q "undefined behaviour: ${a##*.} " "$dir/run.err"; then
    echo "corpus  FAIL $name: from source the interpreter does not report ${a##*.}"; exit 1
  fi
  n=$((n + 1))
done < "$dir/expectations.txt"
echo "corpus  ok   $n programs of the corpus give the expected outcome from their C text"

# The RISC-V code of pass 10 must assemble: every instruction exists and its
# immediates fit their fields. Where llvm-objcopy is present, the assembler's
# bytes must be those of safecc's encoder (Rv.Instr.encode).
LLVM_MC="${LLVM_MC:-llvm-mc}"
OBJCOPY="${OBJCOPY:-llvm-objcopy}"
if command -v "$LLVM_MC" >/dev/null 2>&1; then
  n=0
  m=0
  for pair in "rv64 riscv64" "rv32 riscv32"; do
    set -- $pair
    for s in "$dir"/*."$1".s; do
      [ -e "$s" ] || continue
      "$LLVM_MC" -triple="$2" -mattr=+m -filetype=obj -o "$s.o" "$s"
      n=$((n + 1))
      if command -v "$OBJCOPY" >/dev/null 2>&1; then
        "$OBJCOPY" -O binary --only-section=.text "$s.o" "$s.bin"
        if od -An -v -tx1 "$s.bin" | tr -s ' ' '\n' | sed '/^$/d' | cmp -s - "${s%.s}.hex"; then
          m=$((m + 1))
        else
          echo "encode  FAIL $(basename "$s"): llvm-mc's bytes differ from Rv.Instr.encode's"
          exit 1
        fi
      fi
    done
  done
  echo "asm     ok   $n listings assembled by $LLVM_MC, $m encoded as it does"
else
  echo "asm     skip $LLVM_MC not found"
fi

# The ELF executables of pass 10's code (Compiler.Emit.elfFile) must run
# under QEMU's user-mode emulation and exit with the expected status: the
# code runs on an independent implementation of RISC-V, not only on
# safecc's own model (safecc.Rv).
n=0
for pair in "rv64 qemu-riscv64" "rv32 qemu-riscv32"; do
  set -- $pair
  if ! command -v "$2" >/dev/null 2>&1; then
    echo "qemu    skip $2 not found"
    continue
  fi
  while read -r name kind a b; do
    [ "$kind" = exit ] || continue
    elf="$dir/$name.$1.elf"
    [ -e "$elf" ] || continue
    chmod +x "$elf"
    set +e; timeout 60 "$2" "$elf"; status=$?; set -e
    if [ "$status" -ne "$a" ]; then
      echo "qemu    FAIL $name ($1): exit $status, expected $a"
      exit 1
    fi
    n=$((n + 1))
  done < "$dir/expectations.txt"
done
echo "qemu    ok   $n executables exited as expected"

# No program has an object of the implementation with static storage duration, but the one
# for the arguments of main: a function may be interrupted (C17 5.2.3).
lake exe difftest-run --objects tests/Run/*.c tests/Heldout/*.c

# No page of an executable may be both writable and executable
# (Compiler.compile_wx): the program headers are read without safecc. Its code uses gp, sp and tp
# only as the handler of an interrupt needs (docs/safety-manual).
scripts/check-wx.py --self-test
scripts/check-wx.py "$dir"/*.elf

# The programs of tests/Run, from C source. The interpreter of the C
# semantics on the elaborated program (`safecc --run`) gives the exit
# status. gcc and clang, natively at -O0 and -O2, must give the same; so
# must the executables safecc compiles (`safecc FILE -o OUT`,
# Compiler.compile), under qemu-riscv64 and qemu-riscv32, and the
# interpreter for RV32.
# The executables safecc compiles with run-time checks (`--checked`,
# Compiler.compileChecked) must give that status too: a check never ends a
# program without undefined behaviour.
# tests/Run/ordinary has ordinary programs of the kind textbooks have
# (sorting, lists in static pools, string functions, CRC, ...), tested the
# same way; they measure the proved fragment on programs that were not
# written to test the compiler (scripts/paper-numbers.sh).
# tests/Run/ub has programs with undefined behaviour, which the interpreter
# must report; tests/Run/reject has constraint violations, which safecc,
# gcc and clang must all reject, but for the programs of ACCEPTED.tsv there,
# which one of them takes. tests/Run/trap has programs whose
# undefined behaviour the run-time checks catch. tests/Layout is described
# below.
hosts=()
for c in gcc clang; do command -v "$c" >/dev/null 2>&1 && hosts+=("$c"); done
# Where the host's `long double` is its `double`, as on macOS for ARM, long_double.c
# computes something else there: it is compared with the executables only.
narrow=no
if [ "${#hosts[@]}" -gt 0 ] && [ "$(echo __LDBL_MANT_DIG__ | "${hosts[0]}" -E -P - | tail -n 1)" = 53 ]; then narrow=yes; fi
n=0
for f in tests/Run/*.c tests/Run/ordinary/*.c; do
  name="$(basename "$f" .c)"
  set +e; .lake/build/bin/safecc --run "$f" 2>"$dir/run.err"; want=$?; set -e
  if [ -s "$dir/run.err" ]; then
    echo "source  FAIL $name: $(head -n 1 "$dir/run.err")"; exit 1
  fi
  set +e; .lake/build/bin/safecc --run "$f" --target rv32 2>/dev/null; status=$?; set -e
  if [ "$status" -ne "$want" ]; then
    echo "source  FAIL $name: the interpreter exits $status for rv32, $want for rv64"; exit 1
  fi
  for c in "${hosts[@]}"; do
    [ "$name $narrow" != "long_double yes" ] || { echo "source  note $name: not compared with $c, whose long double is double"; continue; }
    for o in -O0 -O2; do
      "$c" -std=c17 -funsigned-char -w "$o" "$f" -o "$dir/run.bin"
      set +e; "$dir/run.bin"; status=$?; set -e
      if [ "$status" -ne "$want" ]; then
        echo "source  FAIL $name ($c $o): exit $status, the interpreter exits $want"; exit 1
      fi
    done
  done
  for pair in "rv64 qemu-riscv64" "rv32 qemu-riscv32"; do
    set -- $pair
    for mode in "" --checked; do
      if ! .lake/build/bin/safecc "$f" -o "$dir/run.elf" --target "$1" $mode 2>"$dir/run.err"; then
        echo "source  FAIL $name ($1 $mode): $(head -n 1 "$dir/run.err")"; exit 1
      fi
      scripts/check-wx.py "$dir/run.elf" >"$dir/run.out" || { cat "$dir/run.out"; exit 1; }
      if command -v "$2" >/dev/null 2>&1; then
        set +e; timeout 60 "$2" "$dir/run.elf"; status=$?; set -e
        if [ "$status" -ne "$want" ]; then
          echo "source  FAIL $name ($2 $mode): exit $status, the interpreter exits $want"; exit 1
        fi
      fi
    done
  done
  n=$((n + 1))
done
echo "source  ok   $n programs of tests/Run: interpreter, ${hosts[*]:-no host compiler} and executables, with and without run-time checks, agree"
n=0
for f in tests/Run/ub/*.c; do
  set +e; .lake/build/bin/safecc --run "$f" 2>"$dir/run.err"; status=$?; set -e
  if [ "$status" -ne 125 ] || ! grep -q "undefined behaviour" "$dir/run.err"; then
    echo "source  FAIL $f: the interpreter reports no undefined behaviour (exit $status)"; exit 1
  fi
  n=$((n + 1))
done
echo "source  ok   $n programs of tests/Run/ub: undefined behaviour reported"

# The programs of tests/Run/trap apply an arithmetic operator to operands
# on which it is undefined (C17 6.5p5, 6.5.5p5, 6.5.5p6, 6.5.7p3, 6.5.7p4).
# The interpreter must report that. In the checked semantics (`safecc --run
# --checked`, Compiler.runChecked) the program must end with status 134,
# and so must the executable compiled with run-time checks (`--checked`),
# for RV64 and RV32. Where gcc has its sanitizer, the program built with
# -fsanitize=undefined must fail, so that the behaviour is undefined for an
# independent implementation as well. On RV32 the arithmetic on 64-bit
# integers is checked by the functions it is lowered to (Front.Wide).
# Those of tests/Run/trap/float_* convert a floating value to an integer type
# that does not have its integral part (6.3.1.4p1). For a `long double` the core
# program has a value there, so the surface semantics must report it, and the
# sanitizer needs -fsanitize=float-cast-overflow.
san=""
if command -v gcc >/dev/null 2>&1 && echo 'int main(void) { return 0; }' >"$dir/san.c" &&
    gcc -fsanitize=undefined -fno-sanitize-recover=all "$dir/san.c" -o "$dir/san.bin" 2>/dev/null &&
    "$dir/san.bin"; then
  san=gcc
fi
n=0
for f in tests/Run/trap/*.c; do
  run=--run; sans=undefined
  case "$f" in */float_*) run=--run-surface; sans=undefined,float-cast-overflow ;; esac
  set +e; .lake/build/bin/safecc $run "$f" 2>"$dir/run.err"; status=$?; set -e
  if [ "$status" -ne 125 ] || ! grep -q "undefined behaviour" "$dir/run.err"; then
    echo "trap    FAIL $f: the interpreter ($run) reports no undefined behaviour (exit $status)"; exit 1
  fi
  for pair in "rv64 qemu-riscv64" "rv32 qemu-riscv32"; do
    set -- $pair
    set +e; .lake/build/bin/safecc --run --checked "$f" --target "$1" 2>"$dir/run.err"; status=$?; set -e
    if [ "$status" -ne 134 ] || [ -s "$dir/run.err" ]; then
      echo "trap    FAIL $f ($1): the checked semantics exits $status, expected 134"; exit 1
    fi
    if ! .lake/build/bin/safecc "$f" -o "$dir/run.elf" --target "$1" --checked 2>"$dir/run.err"; then
      echo "trap    FAIL $f ($1): $(head -n 1 "$dir/run.err")"; exit 1
    fi
    if command -v "$2" >/dev/null 2>&1; then
      set +e; timeout 60 "$2" "$dir/run.elf"; status=$?; set -e
      if [ "$status" -ne 134 ]; then
        echo "trap    FAIL $f ($2): exit $status, expected 134"; exit 1
      fi
    fi
  done
  if [ -n "$san" ]; then
    gcc -std=c17 -funsigned-char -w -fsanitize="$sans" -fno-sanitize-recover=all "$f" -o "$dir/run.bin"
    if "$dir/run.bin" 2>/dev/null; then
      echo "trap    FAIL $f: gcc's sanitizer sees no undefined behaviour"; exit 1
    fi
  fi
  n=$((n + 1))
done
note=""
if [ -n "$san" ]; then note=", undefined for the sanitizer of gcc"; fi
echo "trap    ok   $n programs of tests/Run/trap: status 134 in the checked semantics and from the checked executables$note"

# The programs of tests/Run/forever have a main that does not return
# (safecc.Front.Sem.runFile_loop_spec): their executables, without checks,
# with them, and with a bound on the memory, must still run after 2 s.
n=0; ran=0
for f in tests/Run/forever/*.c; do
  for pair in "rv64 qemu-riscv64" "rv32 qemu-riscv32"; do
    set -- $pair
    for mode in "" --checked --bounded; do
      if ! .lake/build/bin/safecc "$f" -o "$dir/run.elf" --target "$1" $mode 2>"$dir/run.err"; then
        echo "forever FAIL $f ($1 $mode): $(head -n 1 "$dir/run.err")"; exit 1
      fi
      if command -v "$2" >/dev/null 2>&1; then
        set +e; timeout 2 "$2" "$dir/run.elf"; status=$?; set -e
        if [ "$status" -ne 124 ]; then
          echo "forever FAIL $f ($2 $mode): exit $status, and it should still run"; exit 1
        fi
        ran=$((ran + 1))
      fi
    done
  done
  n=$((n + 1))
done
[ "$n" -gt 0 ] || { echo "forever FAIL no programs"; exit 1; }
echo "forever ok   $n programs compile; $ran executables still run after 2 s"

# The safe profile (Safe.check, docs/planning/07-safe-profile.md). The
# programs of tests/Run/safe are in it for both targets (`safecc
# --profile`), and the checked semantics on the program elaborated for the
# profile (`safecc --run --safe`) and their executables compiled with
# `--safe` must give the status of the interpreter and of the host
# compilers. They have a bound on their memory (Safe.memBound): `--profile`
# says so, and `--bounded` gives the executable of `--safe`. Those of
# tests/Run/safe/recursive have functions that call themselves, or call a
# function through a pointer, and so no bound: `--profile` says so, and
# `--bounded` must reject them and write no executable. Those of tests/Run/safe/trap are in the
# profile and apply an arithmetic operator where it is undefined, or
# subscript an array outside it, or a pointer declared with __counted_by
# outside its count, or pass such a pointer for more elements than there
# are, or apply * to a null pointer, or call a function through one (stored_call_*), or convert a floating value to an integer
# type that does not have it: status 134. The host compilers read include/safecc.h, where
# __counted_by is nothing. Those of
# tests/Run/safe/reject are not in the profile: `--profile` and `--safe`
# must reject them, and `--safe` must write no executable.
n=0
for f in tests/Run/safe/*.c tests/Run/safe/recursive/*.c tests/Run/safe/trap/*.c; do
  name="$(basename "$f" .c)"
  want=134
  pairs=("rv64 qemu-riscv64" "rv32 qemu-riscv32")
  case "$f" in
    tests/Run/safe/trap/*) ;;
    *)
      set +e; .lake/build/bin/safecc --run "$f" 2>"$dir/run.err"; want=$?; set -e
      if [ -s "$dir/run.err" ]; then
        echo "safe    FAIL $name: $(head -n 1 "$dir/run.err")"; exit 1
      fi
      for c in "${hosts[@]}"; do
        "$c" -std=c17 -funsigned-char -ffp-contract=off -w -O0 -I include "$f" -o "$dir/run.bin"
        set +e; "$dir/run.bin"; status=$?; set -e
        if [ "$status" -ne "$want" ]; then
          echo "safe    FAIL $name ($c): exit $status, the interpreter exits $want"; exit 1
        fi
      done ;;
  esac
  for pair in "${pairs[@]}"; do
    set -- $pair
    if ! .lake/build/bin/safecc --profile "$f" --target "$1" >"$dir/run.out" 2>"$dir/run.err"; then
      echo "safe    FAIL $name ($1): $(head -n 1 "$dir/run.err")"; exit 1
    fi
    bound=": bounded: at most"
    case "$f" in tests/Run/safe/recursive/*|tests/Run/safe/trap/stored_call_*) bound=": not bounded: " ;; esac
    if ! grep -q "$bound" "$dir/run.out"; then
      echo "safe    FAIL $name ($1): --profile says $(tail -n 1 "$dir/run.out"), expected '$bound'"; exit 1
    fi
    # --profile, --safe and --bounded reject a program with checks that is not shown to be the
    # one without them with checks put in (Front.Guard.relProgram): no theorem says what
    # its checks have to do with the source. Those of tests/Run/safe/unrelated are such ones.
    set +e; .lake/build/bin/safecc --run --safe "$f" --target "$1" 2>"$dir/run.err"; status=$?; set -e
    if [ "$status" -ne "$want" ] || [ -s "$dir/run.err" ]; then
      echo "safe    FAIL $name ($1): the checked semantics exits $status, expected $want"; exit 1
    fi
    # a check that --profile calls sure fires only where main does not return
    # in the surface semantics either (Safe.driver_compileSafe_src); some of the programs
    # are outside its fragment (status 1)
    case "$f" in
      tests/Run/safe/trap/*)
        if grep -q "checks: each fires only" "$dir/run.out"; then
          set +e; .lake/build/bin/safecc --run-surface "$f" --target "$1" >/dev/null 2>&1; status=$?; set -e
          if [ "$status" -ne 125 ] && [ "$status" -ne 1 ]; then
            echo "safe    FAIL $name ($1): a sure check fires, but the surface semantics exits $status"; exit 1
          fi
        fi ;;
    esac
    # the conversions from floating types are checked without the profile too
    case "$f" in
      tests/Run/safe/trap/float_*)
        set +e; .lake/build/bin/safecc --run --checked "$f" --target "$1" 2>"$dir/run.err"; status=$?; set -e
        if [ "$status" -ne "$want" ] || [ -s "$dir/run.err" ]; then
          echo "safe    FAIL $name ($1): --run --checked exits $status, expected $want"; exit 1
        fi ;;
    esac
    if ! .lake/build/bin/safecc "$f" -o "$dir/run.elf" --target "$1" --safe 2>"$dir/run.err"; then
      echo "safe    FAIL $name ($1): $(head -n 1 "$dir/run.err")"; exit 1
    fi
    rm -f "$dir/bounded.elf"
    set +e; .lake/build/bin/safecc "$f" -o "$dir/bounded.elf" --target "$1" --bounded 2>"$dir/run.err"; status=$?; set -e
    case "$f" in
      tests/Run/safe/recursive/*|tests/Run/safe/trap/stored_call_*)
        if [ "$status" -ne 1 ] || ! grep -q "not bounded" "$dir/run.err" || [ -e "$dir/bounded.elf" ]; then
          echo "safe    FAIL $name ($1): --bounded does not reject it (exit $status)"; exit 1
        fi ;;
      *)
        if [ "$status" -ne 0 ] || ! cmp -s "$dir/run.elf" "$dir/bounded.elf"; then
          echo "safe    FAIL $name ($1): --bounded: exit $status $(head -n 1 "$dir/run.err")"; exit 1
        fi ;;
    esac
    if command -v "$2" >/dev/null 2>&1; then
      set +e; timeout 60 "$2" "$dir/run.elf"; status=$?; set -e
      if [ "$status" -ne "$want" ]; then
        echo "safe    FAIL $name ($2): exit $status, expected $want"; exit 1
      fi
    fi
  done
  n=$((n + 1))
done
# Those of tests/Run/safe/zero have automatic objects that the check cannot show to be
# assigned before they are read: the profile sets them to 0, and says so. Each program names
# them ("zero: FUNCTION: OBJECT"), and its status: safecc must write exactly these notes, on
# the standard error, or for --profile among its lines. The host compilers set such objects to
# 0 too, if asked to. Those of zero/recursive have no bound on their memory.
z=0
for f in tests/Run/safe/zero/*.c tests/Run/safe/zero/recursive/*.c; do
  name="$(basename "$f" .c)"
  want="$(sed -n 's,^/\* status: \(.*\) \*/$,\1,p' "$f")"
  sed -n "s,^/\* zero: \(.*\) \*/\$,safecc: $f: note: \1 may be read before it is assigned; it is set to zero where it is declared (C17 6.7.9p10\, J.2),p" "$f" >"$dir/notes"
  [ -s "$dir/notes" ] || { echo "safe    FAIL $name: no object is named"; exit 1; }
  for c in "${hosts[@]}"; do
    if "$c" -std=c17 -funsigned-char -ffp-contract=off -w -O0 -ftrivial-auto-var-init=zero "$f" -o "$dir/run.bin" 2>/dev/null; then
      set +e; "$dir/run.bin"; status=$?; set -e
      if [ "$status" -ne "$want" ]; then
        echo "safe    FAIL $name ($c -ftrivial-auto-var-init=zero): exit $status, expected $want"; exit 1
      fi
    fi
  done
  for pair in "rv64 qemu-riscv64" "rv32 qemu-riscv32"; do
    set -- $pair
    if ! .lake/build/bin/safecc --profile "$f" --target "$1" >"$dir/run.out" 2>"$dir/run.err" ||
        [ -s "$dir/run.err" ] || ! grep ": note: " "$dir/run.out" | cmp -s - "$dir/notes" ||
        ! grep -q "checks: \(each\|one\) " "$dir/run.out"; then
      echo "safe    FAIL $name ($1): --profile: $(cat "$dir/run.out" "$dir/run.err" | head -n 3)"; exit 1
    fi
    set +e; .lake/build/bin/safecc --run --safe "$f" --target "$1" 2>"$dir/run.err"; status=$?; set -e
    if [ "$status" -ne "$want" ] || ! cmp -s "$dir/run.err" "$dir/notes"; then
      echo "safe    FAIL $name ($1): --run --safe exits $status, expected $want: $(head -n 1 "$dir/run.err")"; exit 1
    fi
    modes=(--safe --bounded)
    case "$f" in tests/Run/safe/zero/recursive/*) modes=(--safe) ;; esac
    for mode in "${modes[@]}"; do
      if ! .lake/build/bin/safecc "$f" -o "$dir/run.elf" --target "$1" $mode 2>"$dir/run.err" ||
          ! cmp -s "$dir/run.err" "$dir/notes"; then
        echo "safe    FAIL $name ($1 $mode): $(head -n 1 "$dir/run.err")"; exit 1
      fi
      if command -v "$2" >/dev/null 2>&1; then
        set +e; timeout 60 "$2" "$dir/run.elf"; status=$?; set -e
        if [ "$status" -ne "$want" ]; then
          echo "safe    FAIL $name ($2 $mode): exit $status, expected $want"; exit 1
        fi
      fi
    done
  done
  z=$((z + 1))
done
r=0
for f in tests/Run/safe/reject/*.c tests/Run/safe/unrelated/*.c; do
  name="$(basename "$f" .c)"
  why="not in the safe profile"
  case "$f" in */unrelated/*) why="a limit or a fault of safecc, not of the program" ;; esac
  for t in rv64 rv32; do
    set +e; .lake/build/bin/safecc --profile "$f" --target "$t" >/dev/null 2>"$dir/run.err"; status=$?; set -e
    if [ "$status" -ne 1 ] || ! grep -q "$why" "$dir/run.err"; then
      echo "safe    FAIL $name ($t): --profile does not reject it (exit $status)"; exit 1
    fi
    rm -f "$dir/safe.elf"
    set +e; .lake/build/bin/safecc "$f" -o "$dir/safe.elf" --target "$t" --safe 2>"$dir/run.err"; status=$?; set -e
    if [ "$status" -ne 1 ] || ! grep -q "$why" "$dir/run.err" || [ -e "$dir/safe.elf" ]; then
      echo "safe    FAIL $name ($t): --safe does not reject it (exit $status)"; exit 1
    fi
    set +e; .lake/build/bin/safecc "$f" -o "$dir/safe.elf" --target "$t" --bounded 2>"$dir/run.err"; status=$?; set -e
    if [ "$status" -ne 1 ] || ! grep -q "$why" "$dir/run.err" || [ -e "$dir/safe.elf" ]; then
      echo "safe    FAIL $name ($t): --bounded does not reject it (exit $status)"; exit 1
    fi
  done
  r=$((r + 1))
done
.lake/build/bin/safecc --profile tests/Run/safe/reject/zero_large.c >/dev/null 2>"$dir/run.err" || true
if ! grep -q "note: main: buf has more than" "$dir/run.err"; then
  echo "safe    FAIL zero_large: nothing says that the object is too large to be set to 0"; exit 1
fi
.lake/build/bin/safecc --profile tests/Run/safe/unrelated/count_char.c >/dev/null 2>"$dir/run.err" || true
if ! grep -q "note: main: a count of character type is passed directly to last: write n + 0" "$dir/run.err"; then
  echo "safe    FAIL count_char: nothing says what helps"; exit 1
fi
echo "safe    ok   $n programs in the safe profile run as in the checked semantics and have the bound on their memory they should, $z with objects that are set to 0 say so, $r programs outside it are rejected"

# Objects that do not fit below the top of the layout are rejected before their memory is made, which would not
# end for these. A megabyte that fits below a small top goes
# through (the stack ends above the 64 KB at the start of the memory, which Linux gives no process).
for t in rv64 rv32; do
  for size in "[2130706433]" "[5000000000000000000]" "[100000][100000][100000]"; do
    echo "static char a$size; int main(void) { return sizeof a == 0; }" >"$dir/big.c"
    for mode in "" --checked --safe; do
      # shellcheck disable=SC2086
      set +e; timeout 60 .lake/build/bin/safecc "$dir/big.c" -o "$dir/big.elf" --target "$t" $mode 2>"$dir/run.err"; status=$?; set -e
      if [ "$status" -ne 1 ] || ! grep -q "the objects of static storage duration take\|not in the safe profile: object a" "$dir/run.err"; then
        echo "size    FAIL char a$size ($t $mode): exit $status, $(head -n 1 "$dir/run.err")"; exit 1
      fi
    done
  done
  for size in 1044479 1114113; do
    echo "static char a[$size]; int main(void) { a[$size - 1] = 7; return a[$size - 1] + a[0]; }" >"$dir/big.c"
    set +e; timeout 60 .lake/build/bin/safecc "$dir/big.c" -o "$dir/big.elf" --target "$t" --top 0x1110000 2>"$dir/run.err"; status=$?; set -e
    if [ "$size" = 1114113 ]; then
      if [ "$status" -ne 1 ]; then echo "size    FAIL char a[$size] ($t): exit $status, it does not fit"; exit 1; fi
      continue
    fi
    if [ "$status" -ne 0 ]; then echo "size    FAIL char a[$size] ($t): $(head -n 1 "$dir/run.err")"; exit 1; fi
    if command -v "qemu-riscv${t#rv}" >/dev/null 2>&1; then
      set +e; timeout 60 "qemu-riscv${t#rv}" "$dir/big.elf"; status=$?; set -e
      if [ "$status" -ne 7 ]; then echo "size    FAIL char a[$size] ($t): exit $status, expected 7"; exit 1; fi
    fi
  done
done
echo "size    ok   objects that do not fit below the top are rejected at once, and one that fits runs"

# Devices (C17 5.1.2.3p6, 6.7.3p7). The programs of tests/Device write to
# a UART at 0x10000000 and poll its status register, as the `virt` machine
# of QEMU has one (`--device 0x10000000:8:1`). In the interpreter (`safecc
# --run --trace`, where a read of the device is answered with 0x60, the
# idle status of that UART) the bytes written to the UART are the output
# of the program. The checked semantics must give the same; so must the
# executables, plain and with the run-time checks, laid out for the memory
# of that machine (`--top`) and run by qemu-system-riscv64 and
# qemu-system-riscv32, if present, with scripts/bare-shim.py as the
# execution environment: the output of the UART and the exit status.
# Those of tests/Device/trap apply an arithmetic operator where it is
# undefined: with the run-time checks, the output up to there and status
# 134. A program the safe profile accepts for that platform (`--profile
# --device`) is also run and compiled with --safe, and one with a bound on
# its memory with --bounded; the profile rejects it without the device.
# plic.c and arrays.c also use the interrupt controller of that machine, whose registers
# take accesses of 32 bits only: a bit-field accessed by bytes is a fault.
#
# The surface semantics, the specification in the theorems, must make the same
# accesses with the same values and give the same status (`--run-surface --trace`), also where the
# registers answer something else (0x61: a character has arrived).
# tests/Device/ub: accesses that are undefined, with the reason. tests/Device/forever: main does
# not return, so the beginning of the output is compared, within a time limit; safecc_tests/Loops.lean
# computes the same beginning from the semantics.
uart_out() { awk '$1 == "write" && $2 == 268435456 { printf "%c", $4 }'; }
n=0
ns=0
nb=0
nsurf=0
ndiff=0
for f in tests/Device/*.c tests/Device/trap/*.c; do
  name="$(basename "$f" .c)"
  modes=("" "--checked")
  dev=(--device 0x10000000:8:1)
  if [ "$name" = plic ] || [ "$name" = arrays ]; then dev+=(--device 0x0c000000:0x1000:4); fi
  case "$f" in tests/Device/trap/*) modes=("--checked") ;; esac
  if .lake/build/bin/safecc --profile "$f" "${dev[@]}" --top 0x82000000 >"$dir/prof.out" 2>&1; then
    modes+=("--safe")
    ns=$((ns + 1))
    if grep -q ": bounded:" "$dir/prof.out"; then
      modes+=("--bounded")
      nb=$((nb + 1))
    fi
    if .lake/build/bin/safecc --profile "$f" >/dev/null 2>&1; then
      echo "device  FAIL $name: the safe profile accepts it without the device"; exit 1
    fi
  fi
  for mode in "${modes[@]}"; do
    # the interpreter has no --bounded: the bound is about the executable
    runmode="$mode"
    if [ "$mode" = "--bounded" ]; then runmode="--safe"; fi
    for t in rv64 rv32; do
      set +e
      .lake/build/bin/safecc --run $runmode "$f" --target "$t" "${dev[@]}" --reads 0x60 --trace \
        >"$dir/dev.trace" 2>"$dir/run.err"
      want=$?
      set -e
      if [ -s "$dir/run.err" ]; then
        echo "device  FAIL $name ($t $mode): $(head -n 1 "$dir/run.err")"; exit 1
      fi
      if [ -z "$mode" ]; then
        for reads in 0x60 0x61; do
          set +e
          .lake/build/bin/safecc --run "$f" --target "$t" "${dev[@]}" --reads "$reads" --trace >"$dir/dev.run" 2>"$dir/run.err"
          st=$?
          .lake/build/bin/safecc --run-surface "$f" --target "$t" "${dev[@]}" --reads "$reads" --trace --top 0x82000000 \
            >"$dir/dev.surf" 2>"$dir/surf.err"
          got=$?
          set -e
          if [ -s "$dir/run.err" ] || [ -s "$dir/surf.err" ] || [ "$got" -ne "$st" ] || ! cmp -s "$dir/dev.run" "$dir/dev.surf"; then
            echo "device  FAIL $name ($t, --reads $reads): the surface semantics gives $got and other accesses, --run $st: \
$(cat "$dir/run.err" "$dir/surf.err" | head -n 1)"; exit 1
          fi
          cp "$dir/dev.surf" "$dir/dev.$reads"
        done
        nsurf=$((nsurf + 1))
        if ! cmp -s "$dir/dev.0x60" "$dir/dev.0x61"; then ndiff=$((ndiff + 1)); fi
      fi
      uart_out <"$dir/dev.trace" >"$dir/dev.want"
      if [ ! -s "$dir/dev.want" ]; then
        echo "device  FAIL $name ($t $mode): the program writes nothing"; exit 1
      fi
      case "$f" in
        tests/Device/trap/*)
          if [ "$want" -ne 134 ]; then
            echo "device  FAIL $name ($t $mode): exit $want, expected 134"; exit 1
          fi ;;
      esac
      if ! .lake/build/bin/safecc $mode "$f" -o "$dir/dev.elf" --target "$t" "${dev[@]}" \
          --top 0x82000000 2>"$dir/run.err"; then
        echo "device  FAIL $name ($t $mode): $(head -n 1 "$dir/run.err")"; exit 1
      fi
      scripts/check-wx.py "$dir/dev.elf" >"$dir/run.out" || { cat "$dir/run.out"; exit 1; }
      q="qemu-system-riscv${t#rv}"
      if command -v "$q" >/dev/null 2>&1; then
        scripts/bare-shim.py "$dir/dev.elf" "$dir/shim.bin"
        set +e
        timeout 60 "$q" -machine virt -m 128M -bios none -display none -monitor none \
          -serial stdio -device loader,file="$dir/shim.bin",addr=0x80000000 \
          -device loader,file="$dir/dev.elf" >"$dir/dev.out" 2>"$dir/run.err" </dev/null
        status=$?
        set -e
        if [ "$status" -ne "$want" ]; then
          echo "device  FAIL $name ($q $mode): exit $status, expected $want"; exit 1
        fi
        if ! cmp -s "$dir/dev.out" "$dir/dev.want"; then
          echo "device  FAIL $name ($q $mode): the output of the UART differs"; exit 1
        fi
      fi
    done
  done
  n=$((n + 1))
done
if [ "$nsurf" -lt 10 ] || [ "$ndiff" -lt 10 ]; then
  echo "device  FAIL only $nsurf traces of the surface semantics compared, $ndiff depend on the answers"; exit 1
fi
echo "device  ok   $nsurf programs make the same accesses in the surface semantics as in the interpreter, for two answers of the registers"
# undefined accesses, and what the message says
while read -r name what; do
  for t in rv64 rv32; do
    set +e
    .lake/build/bin/safecc --run-surface "tests/Device/ub/$name.c" --target "$t" --device 0x0c000000:0x1000 2>"$dir/run.err"
    status=$?
    set -e
    if [ "$status" -ne 125 ] || ! grep -qF "$what" "$dir/run.err"; then
      echo "device  FAIL ub/$name ($t): exit $status, $(head -n 1 "$dir/run.err"); expected: $what"; exit 1
    fi
  done
done <<'EOF'
array *(volatile unsigned *)(BASE + 4 * i)
order undefined behaviour: arithNoObject
nowhere undefined behaviour: arithNoObject
misaligned undefined behaviour: misaligned
EOF
# loops that do not end
for f in tests/Device/forever/*.c; do
  name="$(basename "$f" .c)"
  want="${f%.c}.out"
  size=$(wc -c <"$want" | tr -d " ")
  for mode in "" --checked --bounded; do
    for t in rv64 rv32; do
      if ! .lake/build/bin/safecc $mode "$f" -o "$dir/dev.elf" --target "$t" --device 0x10000000:8:1 --top 0x82000000 \
          2>"$dir/run.err"; then
        echo "device  FAIL forever/$name ($t $mode): $(head -n 1 "$dir/run.err")"; exit 1
      fi
      q="qemu-system-riscv${t#rv}"
      if command -v "$q" >/dev/null 2>&1; then
        scripts/bare-shim.py "$dir/dev.elf" "$dir/shim.bin"
        set +e
        timeout 5 "$q" -machine virt -m 128M -bios none -display none -monitor none \
          -serial stdio -device loader,file="$dir/shim.bin",addr=0x80000000 \
          -device loader,file="$dir/dev.elf" 2>"$dir/run.err" </dev/null | head -c "$size" >"$dir/dev.out"
        set -e
        if ! cmp -s "$dir/dev.out" "$want"; then
          echo "device  FAIL forever/$name ($q $mode): the output does not begin as the semantics says"; exit 1
        fi
      fi
    done
  done
done
echo "device  ok   a loop without an end makes the accesses that the semantics gives for its first turns"
# a device inside the memory of the executable is rejected
if .lake/build/bin/safecc tests/Device/hello.c -o "$dir/dev.elf" --device 0x7ff00000:0x1000000 \
    2>"$dir/run.err" || ! grep -q "overlaps the memory" "$dir/run.err"; then
  echo "device  FAIL a device region inside the memory of the executable is not rejected"; exit 1
fi
if [ "$ns" -lt 3 ] || [ "$nb" -lt 2 ]; then
  echo "device  FAIL only $ns programs of tests/Device are in the safe profile, $nb bounded"; exit 1
fi
if command -v qemu-system-riscv64 >/dev/null 2>&1 && command -v qemu-system-riscv32 >/dev/null 2>&1; then
  echo "device  ok   $n programs write to a UART as in the interpreter, on RV64 and RV32 under qemu-system; $ns of them in the safe profile, $nb bounded"
else
  echo "device  ok   $n programs write to a UART in the interpreter (qemu-system-riscv64 and qemu-system-riscv32 not found: the executables did not run); $ns of them in the safe profile, $nb bounded"
fi

# A function of more than 1 MiB of code, on both targets: its jumps are out
# of the reach of `jal` (RISC-V Unprivileged ISA, "Unconditional Jumps":
# ±1 MiB), so pass 10 jumps with `auipc` and `jalr`. The back edge of the
# `for` loop and its exit cross the whole body. That of the `do` loop starts
# at its condition: a branch whose first successor is laid already, around
# whose jump it skips two instructions, not one.
{
  echo 'unsigned f(unsigned s, unsigned n) {'
  echo '  unsigned k = 0;'
  echo '  do {'
  echo '  for (unsigned i = 0; i < n; i++) {'
  echo '    if (s & 1) s = s * 3 + 1; else s = s / 2 + 7;'
  for k in $(seq 1 16000); do
    echo "    s = s * 5 + (s >> 3) + $k; if (s % 7 == 3) s ^= $k;"
  done
  echo '  }'
  echo '  } while (++k < n);'
  echo '  return s;'
  echo '}'
  echo 'int main(void) { return f(1, 2) % 251; }'
} >"$dir/far.c"
if command -v gcc >/dev/null 2>&1; then
  gcc -std=c17 -w -O0 "$dir/far.c" -o "$dir/far.gcc"
  set +e; "$dir/far.gcc"; want=$?; set -e
  for t in rv64 rv32; do
    for flag in "" --checked; do
      # shellcheck disable=SC2086
      .lake/build/bin/safecc "$dir/far.c" -o "$dir/far.elf" --target "$t" $flag
      size=$(wc -c <"$dir/far.elf" | tr -d " ")
      if [ "$size" -le 1048576 ]; then
        echo "far     FAIL ($t $flag): the executable has $size bytes, no function over 1 MiB"; exit 1
      fi
      q="qemu-riscv${t#rv}"
      if command -v "$q" >/dev/null 2>&1; then
        set +e; "$q" "$dir/far.elf"; status=$?; set -e
        if [ "$status" -ne "$want" ]; then
          echo "far     FAIL ($t $flag): exit $status, gcc's program exits $want"; exit 1
        fi
      fi
    done
  done
  echo "far     ok   a function over 1 MiB of code runs as gcc's (exit $want), plain and checked, on both targets"
else
  echo "far     skip gcc not found"
fi
n=0
for f in tests/Run/reject/*.c; do
  set +e; .lake/build/bin/safecc --run "$f" 2>/dev/null; status=$?; set -e
  if [ "$status" -ne 1 ]; then
    echo "source  FAIL $f: safecc does not reject it (exit $status)"; exit 1
  fi
  for c in "${hosts[@]}"; do
    # what `gcc` is: on some systems it is clang
    who="$c"
    if [ "$c" = gcc ] && ! gcc --version | grep -q "Free Software Foundation"; then who=clang; fi
    taken="$(awk -F'\t' -v n="$(basename "$f" .c)" '$1 == n { print " " $2 " " }' tests/Run/reject/ACCEPTED.tsv)"
    if "$c" -std=c17 -pedantic-errors -fsyntax-only "$f" 2>/dev/null; then
      case "$taken" in *" $who "*) ;; *) echo "source  FAIL $f: $c accepts it"; exit 1 ;; esac
    else
      case "$taken" in *" $who "*) echo "source  FAIL $f: $c rejects it, against ACCEPTED.tsv"; exit 1 ;; esac
    fi
  done
  n=$((n + 1))
done
echo "source  ok   $n programs of tests/Run/reject: rejected by safecc${hosts[*]:+ and, but for those of ACCEPTED.tsv, ${hosts[*]}}"

# Two programs with 20,000 pairs of parentheses, deeper than the walks through the syntax trees go
# (Ast.fitsUnit). What stands inside must not be overlooked: a function that is defined with an empty
# list has no prototype (C17 6.7.6.3p14), so a call with arguments that is not executed is right
# (6.5.2.2p6), and the address of an object declared with register is not taken (6.5.3.2p1).
nested() { awk -v n="$1" -v x="$2" 'BEGIN { for (i = 0; i < n; i++) printf "("; printf "%s", x; for (i = 0; i < n; i++) printf ")" }'; }
printf 'int f() { return 1; }\nint main() {\n  if (0) %s(1);\n  return f() - 1;\n}\n' "$(nested 20000 f)" >"$dir/deep_call.c"
printf 'int main(void) {\n  register int x = 1;\n  int *p = %s;\n  return *p - 1;\n}\n' "$(nested 20000 '&x')" >"$dir/deep_register.c"
set +e; .lake/build/bin/safecc --run "$dir/deep_call.c" 2>"$dir/deep.err"; status=$?; set -e
if [ "$status" -ne 0 ] || [ -s "$dir/deep.err" ]; then
  echo "source  FAIL deep_call: exit $status, expected 0: $(head -n 1 "$dir/deep.err")"; exit 1
fi
set +e; .lake/build/bin/safecc --run "$dir/deep_register.c" 2>"$dir/deep.err"; status=$?; set -e
if [ "$status" -ne 1 ] || ! grep -q "declared with register (C17 6.5.3.2p1)" "$dir/deep.err"; then
  echo "source  FAIL deep_register: exit $status, not rejected for & on a register object: $(head -n 1 "$dir/deep.err")"; exit 1
fi
echo "source  ok   20,000 nested parentheses: what stands inside is not overlooked"

# The programs of tests/Link have several translation units: the .c files
# of a directory. They are run as those of tests/Run are. tests/Link/reject
# has programs that safecc, gcc and clang must all reject, the host
# compilers when they compile and link; tests/Link/undefined has programs
# whose units declare an object or function with types that are not
# compatible (C17 6.2.7p2), which is undefined and which safecc must reject
# for that reason.
n=0
for d in tests/Link/*/; do
  name="$(basename "$d")"
  case "$name" in reject|undefined) continue ;; esac
  files=("$d"*.c)
  set +e; .lake/build/bin/safecc --run "${files[@]}" 2>"$dir/run.err"; want=$?; set -e
  if [ -s "$dir/run.err" ]; then
    echo "link    FAIL $name: $(head -n 1 "$dir/run.err")"; exit 1
  fi
  set +e; .lake/build/bin/safecc --run "${files[@]}" --target rv32 2>/dev/null; status=$?; set -e
  if [ "$status" -ne "$want" ]; then
    echo "link    FAIL $name: the interpreter exits $status for rv32, $want for rv64"; exit 1
  fi
  for c in "${hosts[@]}"; do
    for o in -O0 -O2; do
      "$c" -std=c17 -funsigned-char -w "$o" "${files[@]}" -o "$dir/run.bin"
      set +e; "$dir/run.bin"; status=$?; set -e
      if [ "$status" -ne "$want" ]; then
        echo "link    FAIL $name ($c $o): exit $status, the interpreter exits $want"; exit 1
      fi
    done
  done
  for pair in "rv64 qemu-riscv64" "rv32 qemu-riscv32"; do
    set -- $pair
    if ! .lake/build/bin/safecc "${files[@]}" -o "$dir/run.elf" --target "$1" 2>"$dir/run.err"; then
      echo "link    FAIL $name ($1): $(head -n 1 "$dir/run.err")"; exit 1
    fi
    if command -v "$2" >/dev/null 2>&1; then
      set +e; timeout 60 "$2" "$dir/run.elf"; status=$?; set -e
      if [ "$status" -ne "$want" ]; then
        echo "link    FAIL $name ($2): exit $status, the interpreter exits $want"; exit 1
      fi
    fi
  done
  n=$((n + 1))
done
echo "link    ok   $n programs of tests/Link: interpreter, ${hosts[*]:-no host compiler} and executables agree"
n=0
for d in tests/Link/reject/*/; do
  files=("$d"*.c)
  set +e; .lake/build/bin/safecc --run "${files[@]}" 2>/dev/null; status=$?; set -e
  if [ "$status" -ne 1 ]; then
    echo "link    FAIL $d: safecc does not reject it (exit $status)"; exit 1
  fi
  for c in "${hosts[@]}"; do
    if "$c" -std=c17 -pedantic-errors "${files[@]}" -o "$dir/run.bin" 2>/dev/null; then
      # the host compilers of macOS let these two pass
      case "$(uname) $d" in
        "Darwin tests/Link/reject/object_function/"|"Darwin tests/Link/reject/object_twice/")
          echo "link    note $d: $c accepts it on macOS"; continue ;;
      esac
      echo "link    FAIL $d: $c accepts it"; exit 1
    fi
  done
  n=$((n + 1))
done
echo "link    ok   $n programs of tests/Link/reject: rejected by safecc${hosts[*]:+ and ${hosts[*]}}"
n=0
for d in tests/Link/undefined/*/; do
  files=("$d"*.c)
  set +e; .lake/build/bin/safecc --run "${files[@]}" 2>"$dir/run.err"; status=$?; set -e
  if [ "$status" -ne 1 ] || ! grep -q "(C17 6.2.7p2)" "$dir/run.err"; then
    echo "link    FAIL $d: safecc does not reject it for C17 6.2.7p2 (exit $status)"; exit 1
  fi
  n=$((n + 1))
done
echo "link    ok   $n programs of tests/Link/undefined: rejected by safecc"

# The programs of tests/Exec are too long for the interpreter: gcc and
# clang, natively at -O0 and -O2, give the exit status, and the executables
# safecc compiles must give the same under qemu-riscv64 and qemu-riscv32.
n=0
if [ "${#hosts[@]}" -gt 0 ]; then
  for f in tests/Exec/*.c; do
    name="$(basename "$f" .c)"
    want=
    for c in "${hosts[@]}"; do
      for o in -O0 -O2; do
        "$c" -std=c17 -funsigned-char -w "$o" "$f" -o "$dir/run.bin"
        set +e; "$dir/run.bin"; status=$?; set -e
        if [ -z "$want" ]; then want=$status; fi
        if [ "$status" -ne "$want" ]; then
          echo "exec    FAIL $name ($c $o): exit $status, ${hosts[0]} -O0 exits $want"; exit 1
        fi
      done
    done
    for pair in "rv64 qemu-riscv64" "rv32 qemu-riscv32"; do
      set -- $pair
      if ! .lake/build/bin/safecc "$f" -o "$dir/run.elf" --target "$1" 2>"$dir/run.err"; then
        echo "exec    FAIL $name ($1): $(head -n 1 "$dir/run.err")"; exit 1
      fi
      if command -v "$2" >/dev/null 2>&1; then
        # float_table takes half a minute for RV32 on a fast machine, where its
        # arithmetic is in software; the limit is for programs that hang.
        set +e; timeout 300 "$2" "$dir/run.elf"; status=$?; set -e
        if [ "$status" -ne "$want" ]; then
          echo "exec    FAIL $name ($2): exit $status, ${hosts[0]} exits $want"; exit 1
        fi
      fi
    done
    n=$((n + 1))
  done
  echo "exec    ok   $n programs of tests/Exec: ${hosts[*]} and executables agree"
else
  echo "exec    skip tests/Exec: no host C compiler"
fi

# The layout of structures with bit-fields: tests/Layout has static
# assertions for each target, which safecc must accept, and clang for that
# target where it has it.
for t in rv64 rv32; do
  f="tests/Layout/$t.c"
  if ! .lake/build/bin/safecc --run "$f" --target "$t" 2>"$dir/run.err"; then
    echo "layout  FAIL $t: $(head -n 1 "$dir/run.err")"; exit 1
  fi
  triple="riscv${t#rv}-unknown-linux-gnu"
  if command -v clang >/dev/null 2>&1 && clang --print-targets 2>/dev/null | grep -q "riscv${t#rv}"; then
    if ! clang --target="$triple" -std=c17 -fsyntax-only "$f" 2>"$dir/run.err"; then
      echo "layout  FAIL $t: clang disagrees: $(head -n 1 "$dir/run.err")"; exit 1
    fi
    echo "layout  ok   $t: safecc and clang agree on $(grep -c '^_Static_assert' "$f") assertions"
  else
    echo "layout  ok   $t: safecc accepts $(grep -c '^_Static_assert' "$f") assertions (no clang for the target)"
  fi
done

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
