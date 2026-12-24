#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# Mutation check: would the proofs, and would the tests, notice a wrong
# elaborator, a wrong back end or a wrong specification? The mutants are in
# scripts/mutants.txt, one bug each; scripts/check-mutants.py plants them in
# copies of the repository and says what it does (--help).
set -euo pipefail
exec python3 "$(dirname "$0")/check-mutants.py" "$@"
