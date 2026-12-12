#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# Generate the Lean output of the Sail RISC-V model (RV64) from source, at
# the versions pinned in bridge/sail.env, and compare it with the committed
# archive bridge/model/Lean_RV64D.tar.gz or replace that archive.
#
#   scripts/sail-generate.sh --check    fail unless generating gives the
#                                       committed model (MODEL_SHA256)
#   scripts/sail-generate.sh --update   write the archive and MODEL_SHA256
#
# The archive holds the model exactly as Sail writes it; scripts/sail-model.sh
# unpacks it and adapts it for the bridge. MODEL_SHA256 is a hash of the
# files' names and contents (model_hash below), so it does not depend on how
# the archive was packed.
#
# Needs git, cmake, ninja and, unless the pinned `sail` is on PATH, opam
# (with libgmp-dev, pkg-config and z3) to build Sail; the build goes into
# the current opam switch, or a new one with OCAML_VERSION. Work files go
# to $SAIL_WORK (default .lake/sail-work).
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
# shellcheck source=../bridge/sail.env
. bridge/sail.env

mode=${1:-}
case "$mode" in --check|--update) ;; *) echo "usage: $0 --check|--update"; exit 2 ;; esac

work=${SAIL_WORK:-$root/.lake/sail-work}
mkdir -p "$work"

# The hash of the files under directory $2 of $1: their names and contents.
model_hash() {
  (cd "$1" && find "$2" -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum) |
    sha256sum | cut -c1-64
}

# Fetch one commit of a GitHub repository into a directory.
fetch() { # repo commit dir
  if [ "$(git -C "$3" rev-parse HEAD 2>/dev/null)" = "$2" ]; then return; fi
  rm -rf "$3"
  git init -q "$3"
  git -C "$3" fetch -q --depth 1 "https://github.com/$1" "$2"
  git -C "$3" checkout -q FETCH_HEAD
}

# 1. Sail.
if command -v opam >/dev/null 2>&1; then eval "$(opam env 2>/dev/null)" || true; fi
if ! sail --version 2>/dev/null | grep -q "${SAIL_COMMIT:0:7}"; then
  echo "sail-generate: building Sail ${SAIL_COMMIT:0:7}"
  if [ ! -d "${OPAMROOT:-$HOME/.opam}" ]; then
    opam init --yes --no-setup --disable-sandboxing --shell=sh --compiler="$OCAML_VERSION"
  fi
  eval "$(opam env)"
  fetch rems-project/sail "$SAIL_COMMIT" "$work/sail"
  (cd "$work/sail" && opam install --yes --deps-only . && make install)
  sail --version | grep -q "${SAIL_COMMIT:0:7}"
fi

# 2. The model.
echo "sail-generate: generating the model at ${SAIL_RISCV_COMMIT:0:7}"
fetch riscv/sail-riscv "$SAIL_RISCV_COMMIT" "$work/sail-riscv"
cmake -S "$work/sail-riscv" -B "$work/sail-riscv/build" -G Ninja -DCMAKE_BUILD_TYPE=RelWithDebInfo \
  -DDOWNLOAD_CPP_DEPENDENCIES=FALSE >/dev/null
cmake --build "$work/sail-riscv/build" --target generated_lean_rv64d
gen=$work/sail-riscv/build/model
grep -q "rev = \"$LEAN_SAIL_TAG\"" "$gen/Lean_RV64D/lakefile.toml" || {
  echo "sail-generate: the generated lakefile does not require lean-sail $LEAN_SAIL_TAG"; exit 1; }

# 3. A copy of the output alone (without build outputs), and its hash.
rm -rf "$work/out"
mkdir -p "$work/out"
(cd "$gen" && tar --exclude=.lake -cf - Lean_RV64D) | (cd "$work/out" && tar -xf -)
hash=$(model_hash "$work/out" Lean_RV64D)

if [ "$mode" = --check ]; then
  if [ "$hash" != "$MODEL_SHA256" ]; then
    echo "sail-generate: the generated model ($hash) is not the committed one ($MODEL_SHA256)"
    exit 1
  fi
  echo "sail-generate: ok   the committed model is what Sail generates"
  exit 0
fi

mkdir -p bridge/model
(cd "$work/out" && tar --sort=name --owner=0 --group=0 --numeric-owner --mtime=@0 \
  -cf - Lean_RV64D) | gzip -9n >bridge/model/Lean_RV64D.tar.gz
cp "$work/sail-riscv/LICENCE" bridge/model/LICENCE.sail-riscv
sed -i "s/^MODEL_SHA256=.*/MODEL_SHA256=$hash/" bridge/sail.env
grep -q "^MODEL_SHA256=$hash$" bridge/sail.env
echo "sail-generate: wrote bridge/model/Lean_RV64D.tar.gz ($hash)"
