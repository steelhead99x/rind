#!/usr/bin/env bash
# Runs `admin/prove` with these arguments in its dev shell, under a `quest gate`
# deadline that outlasts the longest wait for a Lean slot and the time budget
# the run starts once it has one (`hold_lean_host`).
set -euo pipefail
if [[ -n ${QUEST_GATE_ADMITTED:-} ]]; then
    echo "just prove: run this outside \`quest gate\`: it starts its own, and an outer one's deadline would also count the wait for a Lean slot" >&2
    exit 2
fi
exec quest gate --timeout 12h sh/subshell.sh prove -- admin/prove "$@"
