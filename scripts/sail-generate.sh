#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# Generate the Lean output of the Sail RISC-V model, for RV64 and for RV32,
# from source, at the versions pinned in bridge/sail.env, and compare it with
# the committed archives bridge/model/Lean_RV64D.tar.gz and
# bridge/model/Lean_RV32D.tar.gz or replace those archives.
#
#   scripts/sail-generate.sh --check    fail unless generating gives the
#                                       committed models (MODEL_SHA256,
#                                       MODEL32_SHA256)
#   scripts/sail-generate.sh --update   write the archives and the hashes
#
# An archive holds the model exactly as Sail writes it; scripts/sail-model.sh
# unpacks it and adapts it for the bridge. The hashes are of the files' names
# and contents (model_hash below), so they do not depend on how the archives
# were packed.
#
# Needs git, cmake, python3 and, unless the pinned `sail` is on PATH, opam
# (with gmp, pkg-config and z3) to build Sail; the build goes into the
# current opam switch, or a new one with OCAML_VERSION (set OPAMROOT to a
# directory of its own to leave your switches alone). ninja is used when
# there is one, make otherwise. Work files go to $SAIL_WORK (default
# .lake/sail-work).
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

# 2. The models.
echo "sail-generate: generating the models at ${SAIL_RISCV_COMMIT:0:7}"
fetch riscv/sail-riscv "$SAIL_RISCV_COMMIT" "$work/sail-riscv"
if command -v ninja >/dev/null 2>&1; then generator=Ninja; else generator="Unix Makefiles"; fi
cmake -S "$work/sail-riscv" -B "$work/sail-riscv/build" -G "$generator" -DCMAKE_BUILD_TYPE=RelWithDebInfo \
  -DDOWNLOAD_CPP_DEPENDENCIES=FALSE >/dev/null
gen=$work/sail-riscv/build/model
rm -rf "$work/out"
mkdir -p "$work/out" bridge/model

status=0
# model: the package Sail writes; target: the one that generates it; var: the
# name of its hash in bridge/sail.env.
generate() { # model target var
  local model=$1 target=$2 var=$3 hash
  cmake --build "$work/sail-riscv/build" --target "$target"
  grep -q "rev = \"$LEAN_SAIL_TAG\"" "$gen/$model/lakefile.toml" || {
    echo "sail-generate: the generated lakefile does not require lean-sail $LEAN_SAIL_TAG"; exit 1; }

  # A copy of the output alone (without build outputs), and its hash.
  (cd "$gen" && tar --exclude=.lake -cf - "$model") | (cd "$work/out" && tar -xf -)
  hash=$(model_hash "$work/out" "$model")

  if [ "$mode" = --check ]; then
    if [ "$hash" != "${!var:-}" ]; then
      echo "sail-generate: the generated $model ($hash) is not the committed one ($var=${!var:-})"
      status=1
    else
      echo "sail-generate: ok   the committed $model is what Sail generates"
    fi
    return
  fi

  # A reproducible archive: sorted names, no owners, no times.
  python3 -I - "$work/out" "$model" "bridge/model/$model.tar.gz" <<'PY'
import gzip, os, sys, tarfile
top, model, out = sys.argv[1:]
names = [model]
for d, dirs, files in os.walk(os.path.join(top, model)):
    names += [os.path.relpath(os.path.join(d, f), top) for f in dirs + files]
def plain(t):
    t.uid = t.gid = t.mtime = 0
    t.uname = t.gname = ""
    t.mode = 0o755 if t.isdir() else 0o644
    return t
with open(out, "wb") as f, gzip.GzipFile("", "wb", 9, f, 0) as z, \
        tarfile.open(fileobj=z, mode="w", format=tarfile.GNU_FORMAT) as tar:
    for n in sorted(names):
        tar.add(os.path.join(top, n), n, recursive=False, filter=plain)
PY
  sed "s/^$var=.*/$var=$hash/" bridge/sail.env >"$work/sail.env"
  cat "$work/sail.env" >bridge/sail.env
  grep -q "^$var=$hash$" bridge/sail.env
  echo "sail-generate: wrote bridge/model/$model.tar.gz ($hash)"
}
generate Lean_RV64D generated_lean_rv64d MODEL_SHA256
generate Lean_RV32D generated_lean_rv32d MODEL32_SHA256

[ "$mode" = --check ] || cp "$work/sail-riscv/LICENCE" bridge/model/LICENCE.sail-riscv
exit $status
