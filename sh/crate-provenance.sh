#!/usr/bin/env bash
# Describe the source of each staged crate. A release step can publish from
# several main commits, while GitHub signs on behalf of the current run.
set -euo pipefail

directory=${1:?usage: sh/crate-provenance.sh SUBJECTS_DIRECTORY}
shopt -s nullglob
archives=("$directory"/*.crate)
if ((${#archives[@]} == 0)); then exit 0; fi

sources=$(
    for archive in "${archives[@]}"; do
        name=${archive##*/}
        tar -xzOf "$archive" "${name%.crate}/.cargo_vcs_info.json" |
            jq -ec --arg name "$name" 'select(.git.sha1 | test("^[0-9a-f]{40}$")) | {key: $name, value: .git.sha1}' ||
            exit 1
    done | jq -es from_entries
)
"$(dirname "$0")/provenance.sh" "$GITHUB_SHA" "$GITHUB_REF" |
    jq -e --argjson sources "$sources" --arg repo "$GITHUB_SERVER_URL/$GITHUB_REPOSITORY" --arg run "$GITHUB_SHA" '
        .buildDefinition.externalParameters.crateSources = $sources |
        .buildDefinition.resolvedDependencies += (
            $sources | [.[]] | unique | map(select(. != $run) |
                {uri: "git+\($repo)@\(.)", digest: {gitCommit: .}}))'
