#!/usr/bin/env bash
# Stage a crate already on crates.io for SLSA signing, for an upload whose
# signing failed. crates.io must record that this repository's workflow
# uploaded it by trusted publishing, which a hand upload lacks; the archive
# must name a clean commit on main's first-parent chain; and a rebuild there
# with `cargo package` must match it byte for byte. A changed toolchain, or a
# newer release of a crate it depends on that the rebuilt lock picks up, can
# keep it from matching, and it is refused.
set -euo pipefail

usage='usage: sh/attest-existing-crate.sh CRATE@VERSION SUBJECTS_DIRECTORY'
[[ $# == 2 ]] || { echo "$usage" >&2; exit 2; }
selection=$1
subjects=$2
name=${selection%%@*}
version=${selection#*@}
package="$name-$version"
cargo=${CARGO:-cargo}
repository=${GITHUB_REPOSITORY:?}

work=$(mktemp -d)
cleanup() {
    if [[ -d "$work/source" ]]; then git worktree remove --force "$work/source"; fi
    rm -rf -- "$work"
}
trap cleanup EXIT
# Checks the index checksum, the bytes, and that the archive is clean.
digest=$("$(dirname "$0")/crate-subject.sh" "$selection" "$work/registry")
commit=$(tar -xzOf "$work/registry/$package.crate" "$package/.cargo_vcs_info.json" | jq -er .git.sha1)
if ! git rev-list --first-parent HEAD | grep -xF "$commit" >/dev/null; then
    echo "error: $selection was packaged from $commit, which is not on main" >&2
    exit 1
fi
# crates.io trusts only release.yml in the `publish` environment to publish
# by trusted publishing, and records the run that did. That run publishes
# from main's commits up to the one it started at.
if ! publisher=$(curl --disable --proto '=https' --fail --silent --show-error \
        --user-agent "$repository release workflow" \
        "https://crates.io/api/v1/crates/$name/$version" |
    jq -er --arg repository "$repository" '
        .version.trustpub_data | select(.provider == "github" and
            (.repository | ascii_downcase) == ($repository | ascii_downcase)) |
        .sha | select(test("^[0-9a-f]{40}$"))'); then
    echo "error: crates.io does not record that $repository's workflow published $selection" >&2
    exit 1
fi
if ! git merge-base --is-ancestor "$commit" "$publisher" 2>/dev/null; then
    echo "error: $selection's commit $commit is not in the publishing run's commit $publisher" >&2
    exit 1
fi
git worktree add --quiet --detach "$work/source" "$commit"
if ! "$cargo" metadata --locked --no-deps --format-version 1 --manifest-path "$work/source/Cargo.toml" |
    jq -e --arg name "$name" '
        .packages | any(.name == $name and (.publish == null or .publish == ["crates-io"]))' >/dev/null; then
    echo "error: $name is not a publishable workspace crate at $commit" >&2
    exit 1
fi
CARGO_TARGET_DIR="$work/target" "$cargo" package --no-verify --registry crates-io \
    --manifest-path "$work/source/Cargo.toml" --package "$name" >&2
rebuilt=$(sha256sum <"$work/target/package/$package.crate")
if [[ "${rebuilt%% *}" != "$digest" ]]; then
    echo "error: rebuilding $selection at $commit does not reproduce the crates.io archive" >&2
    exit 1
fi
mkdir -p "$subjects"
mv -- "$work/registry/$package.crate" "$subjects/$package.crate"
