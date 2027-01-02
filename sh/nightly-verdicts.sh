#!/usr/bin/env bash
# Print the verdicts this attempt of nightly.yml reached, as a JSON array of
# the checkpoint markers Kixel Quest's batches read from job names:
#   quest-v1 schedule <suite> <base>..<head> green|red <finished, Unix ms>
# https://github.com/kixel-ai/quest/blob/main/docs/github-actions.md#nightly-batches
#
# A suite is green once its workflow passed, and red once a job of it failed at
# anything but setup or `prove`'s time limit. Any other outcome, such as a cancelled or timed-out job
# or a failed download, tested nothing conclusive: it gets no marker, so the
# next batch runs the suite again even if main has not moved.
#
# Usage: NEEDS=... GH_TOKEN=... sh/nightly-verdicts.sh
# NEEDS is `toJSON(needs)` of a job that needs `batch` and every suite. GH_TOKEN
# needs actions: read. Actions sets the GITHUB_ variables.
set -euo pipefail

: "${NEEDS:?}" "${GH_TOKEN:?}" "${GITHUB_REPOSITORY:?}" "${GITHUB_RUN_ID:?}" "${GITHUB_RUN_ATTEMPT:?}"

# The names of the steps that only prepare a runner, move files, or report that
# a check ran out of time.
# sh/test_nightly.py checks that they cover every action the suites use.
setup='^(Set up|Post|Complete job|Install|Checkout|Rust cache|Dev shell|Boot a simulator|Let i686 run natively|Restore|Look up|Save|Out of time$|Run actions/|Run \./\.github/actions/(nix|nextest|slot-mbx|userns)$)'

# An attempt that reruns only the failed jobs lists only those, and Quest reads
# the other suites' markers from the attempt that ran them.
jobs=$(gh api --paginate \
    "repos/$GITHUB_REPOSITORY/actions/runs/$GITHUB_RUN_ID/attempts/$GITHUB_RUN_ATTEMPT/jobs?per_page=100" \
    --jq '.jobs[] | {name, conclusion, completed_at, steps}')
jq -cs --arg needs "$NEEDS" --arg setup "$setup" '
    . as $jobs
    | ($needs | fromjson) as $needs
    | [$needs.batch.outputs.ranges | fromjson | to_entries[]
        | .key as $suite
        | [$jobs[] | select((.name | startswith("\($suite) / ")) and .conclusion != "skipped")] as $ran
        | select($ran != [])
        | (if $needs[$suite].result == "success" then "green"
            elif any($ran[]; .conclusion == "failure"
                and any(.steps[]; .conclusion == "failure" and (.name | test($setup) | not))) then "red"
            else empty end) as $verdict
        | ([$ran[].completed_at | fromdate] | max * 1000) as $finished
        | "quest-v1 schedule \($suite) \(.value.base)..\(.value.head) \($verdict) \($finished)"]' <<<"$jobs"
