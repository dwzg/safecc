#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# Compile-time differential test: safecc's integer and layout semantics,
# written as _Static_asserts, must be accepted by Clang for real RISC-V
# targets. Needs a clang with the RISC-V backend (CLANG, default: clang).
set -euo pipefail
cd "$(dirname "$0")/.."

CLANG="${CLANG:-clang}"
if ! command -v "$CLANG" >/dev/null 2>&1; then
  echo "difftest-static: $CLANG not found, skipping"; exit 0
fi

lake build difftest-static >/dev/null
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT

for pair in "rv64 riscv64-unknown-elf" "rv32 riscv32-unknown-elf"; do
  set -- $pair
  lake exe difftest-static "$1" > "$out/$1.c"
  "$CLANG" --target="$2" -std=c17 -ffreestanding -fsyntax-only -ferror-limit=20 "$out/$1.c"
  echo "difftest-static: $1 ($2): $(grep -c _Static_assert "$out/$1.c") assertions OK"
done
