#!/usr/bin/env bash
# The release's gate on rind's proofs, which gate no merge: for each release
# PR's commit that `main` gained since BEFORE, as sh/release.sh walks them,
# waits for a run of the prove workflow on main whose inputs are the release
# commit's, and fails unless one passed with its `lean` job. Such a run checked
# the bytes, every Lean and HOL Light proof main had not passed on the same
# inputs, and the cosimulation. A push runs `lean` only when it lands a release
# PR, reusing a scheduled run's verdict when the Lean inputs match, so another
# push's run never counts. Nor do nightly.yml's and weekly.yml's calls, which
# are no runs of prove.yml. The weekly model and spec tests (`vg`,
# `spec-tests`) are left to `just release-check`.
# release.yml runs this before publishing.
#
# Usage: GH_TOKEN=... GH_REPO=owner/repo sh/release-proved.sh [BEFORE]
# Without BEFORE, only HEAD is considered, as in sh/release.sh. GH_TOKEN needs
# actions: read and pull-requests: read.
set -euo pipefail

before=${1:-}
: "${GH_TOKEN:?sh/release-proved.sh reads the runs of prove.yml with GH_TOKEN}"
: "${GH_REPO:?sh/release-proved.sh needs GH_REPO, the repository as owner/repo}"
cd "$(git rev-parse --show-toplevel)"

range=(--max-count=1 HEAD)
[[ -z "$before" ]] || range=("$before..HEAD")

# Each `on.push.paths` glob on stdin as a pathspec. Git applies an exclusion
# wherever it is listed, as GitHub does one after every inclusion.
pathspecs() {
    sed -E 's/^!/:(exclude,glob)/; t; s/^/:(glob)/'
}

# Polls a minute apart: up to 10 minutes for a run to appear, as GitHub starts
# the push's beside this one, then until one passes or all have ended. Only a
# push that landed no release PR, which runs no `lean` and never counts, can be
# cancelled by another run (prove.yml), so one that ended without passing
# failed or was stopped, and is never retried.
appear=10
for commit in $(git rev-list --first-parent --reverse "${range[@]}"); do
    # release-plz's own test for a release (release_always = false): a pull
    # request the commit belongs to came from a `release-plz-` branch. For a
    # commit on main, GitHub lists only the merged one that landed it.
    branches=$(gh api "repos/$GH_REPO/commits/$commit/pulls" --jq '.[].head.ref')
    grep -q '^release-plz-' <<<"$branches" || continue

    # From the workflow as of the commit.
    mapfile -t paths < <(git show "$commit:.github/workflows/prove.yml" | yq -r '.on.push.paths[]' | pathspecs)
    ((${#paths[@]})) || {
        echo "error: prove.yml at $commit lists no push paths" >&2
        exit 1
    }
    # The commits whose prove inputs are the release's: the last up to it to
    # change them, and each after it on main that changes none. A push
    # starts prove only at its head, which may be any of them.
    proved=$(git log --first-parent -1 --format=%H "$commit" -- "${paths[@]}")
    [[ -n "$proved" ]] || {
        echo "error: no commit up to $commit changed prove's paths" >&2
        exit 1
    }
    same=("$proved")
    for next in $(git rev-list --first-parent --reverse "$proved..HEAD"); do
        git diff --quiet "$next^" "$next" -- "${paths[@]}" || break
        same+=("$next")
    done
    echo "release-proved: release $commit has the prove inputs of ${same[*]}" >&2

    polls=0
    while :; do
        # main's own runs: a push or a dispatch on main.
        runs=$(for sha in "${same[@]}"; do
            gh api "repos/$GH_REPO/actions/workflows/prove.yml/runs?head_sha=$sha&branch=main&per_page=100" \
                --jq '.workflow_runs[] | select(.event != "pull_request")'
        done | jq -s .)
        passed=
        for run in $(jq -r '.[] | select(.conclusion == "success") | .id' <<<"$runs"); do
            lean=$(gh api "repos/$GH_REPO/actions/runs/$run/jobs?per_page=100" \
                --jq '[.jobs[] | select(.name == "lean") | .conclusion] | first // "missing"')
            if [[ $lean == success ]]; then
                passed=$(jq -r --argjson run "$run" '.[] | select(.id == $run) | .html_url' <<<"$runs")
                break
            fi
        done
        if [[ -n $passed ]]; then
            echo "release-proved: $passed passed" >&2
            break
        fi
        if jq -e 'length == 0' <<<"$runs" >/dev/null; then
            ((polls < appear)) || {
                echo "error: prove has no run on main at ${same[*]} after $appear minutes" >&2
                exit 1
            }
        elif jq -e 'all(.[]; .status == "completed")' <<<"$runs" >/dev/null; then
            echo "error: prove did not pass with lean on main at ${same[*]}, which release $commit's proofs come from:" >&2
            jq -r '.[] | "  \(.conclusion) \(.html_url)"' <<<"$runs" >&2
            echo "After a flake, rerun its failed jobs, then this Release run; a real failure needs a fix and a new release PR." >&2
            echo "A run that passed without lean skipped it: dispatch prove on main while main's prove inputs are still the release's, then, once it passes, dispatch Release on main with -f before=<this run's BEFORE> (a rerun keeps this run's HEAD, so it never sees the new run)." >&2
            exit 1
        fi
        polls=$((polls + 1))
        sleep 60
    done
done
