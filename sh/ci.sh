#!/usr/bin/env bash
# Run `just ci`: quest.toml's tasks over the branch diff against BASE (the PR
# base, then a main upstream, then origin/main), or every task with --all.
# Over a diff it runs the pr tier, the merge queue's set, plus the nightly
# tasks a PR owes before it opens: rs-extended, semver, and site. Quest reuses
# this host's passes for the same inputs.
# CHECK_QUEUE=1, for the merge queue, runs the pr tier's affected tasks alone,
# stops at the first failure, and reuses no pass from the runner's disk.
# CHECK_MODULES names the tasks to run instead, whatever their tier, or in the
# queue the affected tasks to keep.
# --all, check.yml's nightly run, runs every task over the whole tree and
# reuses no pass.
# --query prints the tasks it would run without running them.
set -euo pipefail

usage="usage: sh/ci.sh [BASE|--all] [--query]"
base=${1:-}
query=${2:-}
if [[ $# -gt 2 || (-n "$query" && "$query" != --query) ]]; then
    echo "$usage" >&2
    exit 2
fi

cd "$(git rev-parse --show-toplevel)"

tier=nightly
[[ -z "${CHECK_QUEUE:-}" ]] || tier='pr'
args=(--tier "$tier")
if [[ "$base" == --all ]]; then
    args+=(--all --no-cache)
else
    # Resolved once, so a second PR lookup cannot pick another base for
    # semver's check than for the selection.
    merge_base=$(sh/changed.sh --merge-base "$base")
    args+=(--base "$merge_base")
fi
[[ -z "${CHECK_QUEUE:-}" ]] || args+=(--fail-fast --no-local-cache)

only=()
if [[ -n "${CHECK_MODULES:-}" && (-z "${CHECK_QUEUE:-}" || "$base" == --all) ]]; then
    for name in $CHECK_MODULES; do only+=("$name"); done
elif [[ "$base" != --all ]]; then
    # Not piped, so a failed query fails the run instead of reading as no
    # affected task.
    picked=$(quest test "${args[@]}" --query)
    owed='["rs-extended", "semver", "site"]'
    [[ -z "${CHECK_QUEUE:-}" ]] || owed='[]'
    names=$(jq -r --argjson owed "$owed" '.include[] | select(.tier == "pr" or (.task as $t | $owed | index($t))) | .task' <<<"$picked")
    while IFS= read -r name; do
        # rs-extended runs the FIPS checks for every FIPS crate the diff
        # reaches, so fips would repeat them.
        if [[ -n "$name" && ! ("$name" == fips && $'\n'"$names"$'\n' == *$'\n'rs-extended$'\n'*) ]]; then
            only+=("$name")
        fi
    done <<<"$names"
    # What a task's paths cannot say: admin/test-scope's map changes when a
    # file under rind/src/{low,mid,high}/ is added or deleted, a rename's two
    # sides included, and the site's link check catches a link to any file
    # the branch deleted, which site/inputs.txt need not list.
    layout=$({
        git diff --name-only --no-renames --diff-filter=AD "$merge_base"
        git ls-files --others --exclude-standard
    } | grep -E '^rind/src/(low|mid|high)/' || true)
    if [[ -n "$layout" && " ${only[*]} " != *" scope "* ]]; then
        only+=(scope)
    fi
    if [[ -z "${CHECK_QUEUE:-}" && " ${only[*]} " != *" site "* ]] &&
        [[ -n "$(git diff --name-only --no-renames --diff-filter=D "$merge_base")" ]]; then
        only+=(site)
    fi
    # The queue's CHECK_MODULES keeps only the affected tasks it names, as
    # the aarch64 job's does those whose result depends on the host.
    if [[ -n "${CHECK_QUEUE:-}" && -n "${CHECK_MODULES:-}" ]]; then
        kept=()
        for name in "${only[@]}"; do
            [[ " $CHECK_MODULES " != *" $name "* ]] || kept+=("$name")
        done
        only=("${kept[@]}")
    fi
    if ((${#only[@]} == 0)); then
        echo "ci: no task is affected" >&2
        exit 0
    fi
fi
for name in "${only[@]}"; do args+=(--only "$name"); done

if [[ -n "$query" ]]; then
    quest test "${args[@]}" --query | jq -r '.include[] | select(.tier != null) | .task'
    exit
fi
exec quest test "${args[@]}"
