#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# Generate the Lean output of the Sail RISC-V model (RV64) at the versions
# pinned in bridge/sail.env, and make it a Lake package the bridge
# (bridge/) can require, built with our Lean toolchain.
#
#   scripts/sail-model.sh          generate bridge/.model if out of date
#
# Output, all in bridge/.model (not tracked by git):
#   lean-sail/     the support library at LEAN_SAIL_COMMIT;
#   Lean_RV64D/    the model, with our lean-toolchain, requiring
#                  ../lean-sail, and with the platform stubs below;
#   stamp          what it was generated from.
#
# Needs git, cmake, ninja and, unless the right `sail` is on PATH, opam
# (with libgmp-dev, pkg-config and z3) to build Sail; the build goes into
# the current opam switch, or a new one with OCAML_VERSION.
#
# Platform stubs: the model's handwritten RiscvExtras.lean declares the
# platform's hooks and the floating-point operations as `axiom`s, which the
# bridge's trust rule forbids. Each becomes a `noncomputable def` whose
# value is `Classical.ofNonempty`: as unspecified as the axiom (nothing can
# be proved about it but its type), with no new axiom. The bridge proves
# nothing about the instructions that use them.
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
# shellcheck source=../bridge/sail.env
. bridge/sail.env

out=$root/bridge/.model
work=${SAIL_WORK:-$root/.lake/sail-work}
stamp="sail=$SAIL_COMMIT riscv=$SAIL_RISCV_COMMIT lean-sail=$LEAN_SAIL_COMMIT\
 toolchain=$(cat lean-toolchain) script=$(sha256sum scripts/sail-model.sh | cut -c1-16)"

if [ -f "$out/stamp" ] && [ "$(cat "$out/stamp")" = "$stamp" ]; then
  echo "sail-model: bridge/.model is up to date"
  exit 0
fi

# Fetch one commit of a GitHub repository into a directory.
fetch() { # repo commit dir
  if [ "$(git -C "$3" rev-parse HEAD 2>/dev/null)" = "$2" ]; then return; fi
  rm -rf "$3"
  git init -q "$3"
  git -C "$3" fetch -q --depth 1 "https://github.com/$1" "$2"
  git -C "$3" checkout -q FETCH_HEAD
}

mkdir -p "$work"

# 1. Sail.
if command -v opam >/dev/null 2>&1; then eval "$(opam env 2>/dev/null)" || true; fi
if ! sail --version 2>/dev/null | grep -q "${SAIL_COMMIT:0:7}"; then
  echo "sail-model: building Sail ${SAIL_COMMIT:0:7}"
  if [ ! -d "${OPAMROOT:-$HOME/.opam}" ]; then
    opam init --yes --no-setup --disable-sandboxing --shell=sh --compiler="$OCAML_VERSION"
  fi
  eval "$(opam env)"
  fetch rems-project/sail "$SAIL_COMMIT" "$work/sail"
  (cd "$work/sail" && opam install --yes --deps-only . && make install)
  sail --version | grep -q "${SAIL_COMMIT:0:7}"
fi

# 2. The model.
echo "sail-model: generating the model at ${SAIL_RISCV_COMMIT:0:7}"
fetch riscv/sail-riscv "$SAIL_RISCV_COMMIT" "$work/sail-riscv"
cmake -S "$work/sail-riscv" -B "$work/sail-riscv/build" -G Ninja -DCMAKE_BUILD_TYPE=RelWithDebInfo \
  -DDOWNLOAD_CPP_DEPENDENCIES=FALSE >/dev/null
cmake --build "$work/sail-riscv/build" --target generated_lean_rv64d
gen=$work/sail-riscv/build/model/Lean_RV64D
grep -q "rev = \"$LEAN_SAIL_TAG\"" "$gen/lakefile.toml" || {
  echo "sail-model: the generated lakefile does not require lean-sail $LEAN_SAIL_TAG"; exit 1; }

# 3. The support library.
rm -rf "$out"
mkdir -p "$out"
fetch rems-project/lean-sail "$LEAN_SAIL_COMMIT" "$out/lean-sail"
rm -rf "$out/lean-sail/.git"
cp lean-toolchain "$out/lean-sail/lean-toolchain"

# 4. The package, with our toolchain, the local support library and the stubs.
cp -r "$gen" "$out/Lean_RV64D"
m=$out/Lean_RV64D
cp lean-toolchain "$m/lean-toolchain"
sed -i 's|^git = ".*lean-sail.*"$|path = "../lean-sail"|; /^rev = /d' "$m/lakefile.toml"
grep -q '^path = "../lean-sail"$' "$m/lakefile.toml"
x=$m/LeanRV64D/RiscvExtras.lean
grep -q '^axiom ' "$x"
sed -i -E 's/^axiom ([A-Za-z0-9_]+)(.*)$/noncomputable def \1\2 := Classical.ofNonempty/' "$x"
sed -i 's/^section Effectful$/section Effectful\n\ninstance {α : Type} [h : Nonempty α] : Nonempty (SailM α) := h.elim fun a => ⟨pure a⟩/' "$x"
if grep -rqE '^\s*axiom ' "$m" --include='*.lean'; then
  echo "sail-model: an axiom is left in the model"; exit 1
fi
(cd "$m" && lake update >/dev/null)
(cd bridge && lake update >/dev/null)

echo "$stamp" >"$out/stamp"
echo "sail-model: bridge/.model generated"
