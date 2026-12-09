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
    cargo_wrapper=(env "CARGO=$publish_dir/cargo")
fi

range=(--max-count=1 HEAD)
[[ -z "$before" ]] || range=("$before..HEAD")
# First parents only: an upstream merge is one commit of `main`, not every
# graviola commit it brings in.
commits=$(git rev-list --first-parent --reverse "${range[@]}")

start=$(git symbolic-ref --quiet --short HEAD || git rev-parse HEAD)
restore_checkout() {
    if [[ -n "$publish_dir" ]]; then rm -rf -- "$publish_dir"; fi
    git checkout --quiet "$start"
}
trap restore_checkout EXIT
for commit in $commits; do
    git checkout --quiet --detach "$commit"
    "${cargo_wrapper[@]}" release-plz release --git-token "$GITHUB_TOKEN"
done
