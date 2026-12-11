#!/usr/bin/env bash
# Open or update the release PR, then publish a release PR that landed since
# BEFORE.
#
# Usage: sh/release.sh [BEFORE]
# release-plz publishes only when HEAD is a release PR's commit (release_always
# = false), but the merge queue can land several squash commits in quick
# succession, so other PRs can follow the release PR onto `main`. Each commit `main` gained since BEFORE gets its
# own `release-plz release`, which publishes from that commit only when it is
# the release PR's, keeping later PRs out of the release. Without BEFORE, only
# HEAD is considered.
set -euo pipefail

before=${1:-}
: "${GITHUB_TOKEN:?GITHUB_TOKEN is required}"

release-plz release-pr --git-token "$GITHUB_TOKEN"

cargo_wrapper=()
publish_dir=
if [[ -n "${CRATE_SUBJECTS:-}" ]]; then
    publish_dir=$(mktemp -d)
    export CARGO_PUBLISH_BIN
    CARGO_PUBLISH_BIN=$(command -v "${CARGO:-cargo}")
    # The publish loop checks out older release commits.
    install -m 755 sh/cargo-publish.sh "$publish_dir/cargo"
    install -m 755 sh/crate-subject.sh "$publish_dir/crate-subject.sh"
    # The wrapper also comes first on PATH, so a release-plz that runs `cargo`
    # from PATH instead of honoring CARGO still stages what it publishes. The
    # wrapper runs the absolute CARGO_PUBLISH_BIN, never PATH's `cargo`.
    cargo_wrapper=(env "CARGO=$publish_dir/cargo" "PATH=$publish_dir:$PATH")
fi

# Record that the job cannot vouch for every crate this commit's release-plz
# run uploaded. .github/workflows/release.yml attests the staged subjects
# first, then fails on the marker.
unaccounted() {
    local marker
    mkdir -p "$CRATE_SUBJECTS"
    marker=$(mktemp "$CRATE_SUBJECTS/.missing.XXXXXX")
    printf '%s\n' "$@" >"$marker"
    printf 'error: %s\n' "$1" >&2
}

# Check the packages release-plz reports releasing from COMMIT against the
# archives sh/cargo-publish.sh staged, an independent check on the wrapper:
# a crate uploaded without it has no verified archive. release-plz reports
# Git-only releases too, so only the commit's crates.io packages count.
# Registry presence is never taken as provenance; only a staged archive is.
reconcile() {
    local commit=$1 status=$2 report=$3 releases='' config packages name version kind unstaged=''
    if ((status == 0)); then
        # Exactly one JSON report: missing or malformed output is not an empty
        # release.
        if ! releases=$(jq -rs '
            if length == 1 and (.[0].releases | type) == "array" and
                all(.[0].releases[]; (.package_name | type) == "string" and (.version | type) == "string")
            then [.[0].releases[] | [.package_name, .version]] | unique | .[] | @tsv else error end' \
            <"$report" 2>/dev/null); then
            unaccounted "release-plz release at $commit gave no parseable --output json report, so its uploads cannot be reconciled"
            return
        fi
        [[ -n "$releases" ]] || return 0
    fi
    # Each package of the commit, as crates-io where sh/cargo-publish.sh would
    # publish it and .release-plz.toml does not keep it Git-only, else git.
    if ! config=$(yq -o=json . .release-plz.toml) ||
        ! packages=$("$CARGO_PUBLISH_BIN" metadata --format-version 1 --no-deps --locked |
            jq -r --argjson config "$config" '
                def git_only($name):
                    ([$config.package[]? | select(.name == $name and has("git_only")) | .git_only] +
                        [$config.workspace // {} | select(has("git_only")) | .git_only] + [false])[0];
                .packages[] |
                    [.name, .version,
                        if (.publish == null or .publish == ["crates-io"]) and git_only(.name) != true
                        then "crates-io" else "git" end] | @tsv'); then
        unaccounted "could not list the crates.io packages of $commit to reconcile release-plz's report"
        return
    fi
    local -A kinds=()
    while IFS=$'\t' read -r name version kind; do
        kinds[$name]=$kind
        if [[ "$kind" == crates-io && ! -f "$CRATE_SUBJECTS/$name-$version.crate" ]]; then
            unstaged+="  $name@$version"$'\n'
        fi
    done <<<"$packages"
    if ((status != 0)); then
        # release-plz reports nothing after a failure, so a crate it uploaded
        # before failing could have bypassed the wrapper unseen.
        unaccounted "release-plz release failed at $commit before reporting what it published," \
            "so a crate it uploaded outside sh/cargo-publish.sh cannot be ruled out." \
            "Check these crates.io packages and attest any published with .github/workflows/crate-attest.yml:" \
            "${unstaged%$'\n'}"
        return
    fi
    while IFS=$'\t' read -r name version; do
        case "${kinds[$name]:-}" in
        "") unaccounted "release-plz reported releasing $name@$version at $commit, which is no package of that commit" ;;
        crates-io)
            [[ -f "$CRATE_SUBJECTS/$name-$version.crate" ]] ||
                unaccounted "release-plz reported publishing $name@$version at $commit, but sh/cargo-publish.sh staged no verified archive for it"
            ;;
        esac
    done <<<"$releases"
}

range=(--max-count=1 HEAD)
[[ -z "$before" ]] || range=("$before..HEAD")
# First parents only: an upstream merge is one commit of `main`, not every
# graviola commit it brings in.
commits=$(git rev-list --first-parent --reverse "${range[@]}")

start=$(git symbolic-ref --quiet --short HEAD || git rev-parse HEAD)
report=$(mktemp)
status=0
restore_checkout() {
    if [[ -n "$publish_dir" ]]; then rm -rf -- "$publish_dir"; fi
    rm -f -- "$report"
    git checkout --quiet "$start"
    # A reconcile error under set -e must not mask release-plz's own failure.
    if ((status != 0)); then exit "$status"; fi
}
trap restore_checkout EXIT
for commit in $commits; do
    git checkout --quiet --detach "$commit"
    status=0
    "${cargo_wrapper[@]}" release-plz release --git-token "$GITHUB_TOKEN" --output json >"$report" || status=$?
    cat -- "$report"
    if [[ -n "$publish_dir" ]]; then reconcile "$commit" "$status" "$report"; fi
    if ((status != 0)); then exit "$status"; fi
done
