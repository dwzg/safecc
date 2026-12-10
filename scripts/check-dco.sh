#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#
# Developer Certificate of Origin check: every non-merge commit in BASE..HEAD
# must carry a "Signed-off-by:" trailer.
#
# Exception: a commit authored by an AI coding agent cannot certify the DCO
# itself. Such commits are listed and allowed, and the human who merges the
# pull request certifies the DCO with a sign-off on the squash-merge commit
# (see CONTRIBUTING.md).
#
# Usage: scripts/check-dco.sh BASE HEAD
set -euo pipefail

base="${1:?usage: check-dco.sh BASE HEAD}"
head="${2:?usage: check-dco.sh BASE HEAD}"

# Author e-mail addresses of AI coding agents.
agent_emails=("noreply@anthropic.com")

fail=0
while read -r sha; do
  [ -z "$sha" ] && continue
  email="$(git log -1 --format='%ae' "$sha")"
  subject="$(git log -1 --format='%s' "$sha")"
  if git log -1 --format='%B' "$sha" | grep -qE '^Signed-off-by: .+ <.+>$'; then
    continue
  fi
  is_agent=0
  for a in "${agent_emails[@]}"; do
    [ "$email" = "$a" ] && is_agent=1
  done
  if [ "$is_agent" -eq 1 ]; then
    echo "note: agent-authored commit ${sha:0:12} (${subject}) needs a human sign-off at merge"
  else
    echo "error: commit ${sha:0:12} (${subject}) by ${email} has no Signed-off-by trailer (use git commit -s)"
    fail=1
  fi
done < <(git rev-list --no-merges "${base}..${head}")

exit "$fail"
