#!/usr/bin/env bash
# Fail a branch that breaks the public API of a published crate it changed,
# unless it is marked breaking. cargo-semver-checks compares each crate's
# rustdoc at HEAD with the same crate at the branch's merge-base: crates.io's
# release is the wrong baseline, since main holds every breaking change a
# minor release batches.
#
# Usage: sh/semver.sh [BASE]
# rind below 1.0 may break only in a minor release, which a `!` marks: a
# commit subject between BASE and HEAD, or PR_TITLE, as in `feat(kem)!: ...`.
# A marked branch skips rind's check. An adapter's API is its upstream's, so a
# plain `!` does not excuse it: it breaks in the change that sets its version
# to its upstream's next breaking release, which cargo-semver-checks reads
# from the manifest, or in one marked with its name as the scope, such as
# `fix(rind-ring)!: ...`, which restores parity the patch release owes.
#
# release-plz reads any `!` as breaking for every crate its commit touches, so a
# marked branch also sets the next version of each adapter it changes by hand,
# API break or not, or the next release PR would propose a breaking version that
# sh/adapter-versions.sh refuses.
set -euo pipefail

usage="usage: sh/semver.sh [BASE]"
if [[ $# -gt 1 ]]; then
    echo "$usage" >&2
    exit 2
fi

cd "$(git rev-parse --show-toplevel)"
base=$(sh/changed.sh --merge-base "${1:-}")
changed=$(sh/changed.sh "$base")

# The crates that reach crates.io, which each sit in a directory of their name:
# `publish = false` gives the others an empty `publish` list.
metadata=$(cargo metadata --format-version 1 --no-deps --locked)
published=$(jq -r '.packages[] | select(.publish == null) | .name' <<<"$metadata")
adapters=$(sh/adapter-versions.sh --list)

subjects=$(git log --format=%s "$base..HEAD"; printf '%s\n' "${PR_TITLE:-}")
# A `!` whose scope names an adapter marks that adapter only.
marked() {
    if [[ "$1" == rind ]]; then
        local others
        others=$(grep -vE '^[a-z]+\((.*,)?rind-[^),]*(,.*)?\)!:' <<<"$subjects" || true)
        grep -qE '^[a-z]+(\([^)]*\))?!:' <<<"$others"
    else
        grep -qE "^[a-z]+\((.*,)?$1(,.*)?\)!:" <<<"$subjects"
    fi
}

# cargo-semver-checks checks BASE out afresh on every run, which rebuilds the
# baseline's rustdoc. The JSON it builds, 18 MB for rind, is cached per
# package, BASE, toolchain, and this script, which picks its options, so a
# rerun over the same base builds only HEAD's. A base unused for a week is
# dropped.
target=$(jq -r .target_directory <<<"$metadata")
key=$({
    rustc -vV
    cargo semver-checks --version
    cat sh/semver.sh
} | sha256sum)
caches=${XDG_CACHE_HOME:-$HOME/.cache}/rind/semver
cache=$caches/$base-${key:0:16}
mkdir -p "$cache"
touch "$cache"
# Another worktree pruning the same directory at once is harmless.
find "$caches" -mindepth 1 -maxdepth 1 -type d -mtime +7 -exec rm -rf {} + 2>/dev/null || true

status=0
# Unpublished adapters too: release-plz versions rind-openssl from its tags.
if grep -qE '^[a-z]+(\([^)]*\))?!:' <<<"$subjects"; then
    for adapter in $adapters; do
        grep -q "^$adapter/" <<<"$changed" || continue
        latest=$(git tag -l "$adapter-v*" --sort=-v:refname | head -n1)
        # One never released has no version to move past.
        [[ -n "$latest" ]] || continue
        released=${latest#"$adapter-v"}
        version=$(jq -r --arg p "$adapter" '.packages[] | select(.name == $p) | .version' <<<"$metadata")
        if [[ "$released" == "$version" ||
            "$(printf '%s\n%s\n' "$released" "$version" | sort -V | tail -n1)" != "$version" ]]; then
            echo "semver: this branch is marked breaking and changes $adapter, but $version is not newer than its latest release $released; set its next version" >&2
            status=1
        fi
    done
fi
for package in $published; do
    # Only its library's source and manifest reach a crate's API.
    grep -qE "^$package/(src/|Cargo\.toml$|build\.rs$)" <<<"$changed" || continue
    # A crate new in this branch has no baseline to compare with.
    if ! git cat-file -e "$base:$package/Cargo.toml" 2>/dev/null; then
        echo "semver: $package is new; no baseline"
        continue
    fi
    if marked "$package"; then
        echo "semver: $package is marked breaking; skipping its check"
        continue
    fi
    baseline=$cache/$package.json
    args=(--package "$package")
    # A rustdoc baseline carries no manifest, so cargo-semver-checks skips its
    # feature lints: a changed manifest rebuilds the baseline from BASE.
    cached=
    if [[ -f "$baseline" ]] && ! grep -qx "$package/Cargo.toml" <<<"$changed"; then
        cached=1
        args+=(--baseline-rustdoc "$baseline")
    else
        args+=(--baseline-rev "$base")
    fi
    # Below 1.0, a patch release adds API, so only a break is a finding. An
    # adapter's release type comes from its version: unbumped, cargo-semver-checks
    # assumes minor, and the one that sets the version to upstream's next
    # breaking release may break. admin/adapter-api holds the rest of an
    # adapter's API to its upstream's.
    [[ "$package" != rind ]] || args+=(--release-type minor)
    stamp=$cache/.stamp.$$
    touch "$stamp"
    cargo semver-checks "${args[@]}" || status=1
    if [[ -z "$cached" ]]; then
        # The baseline's JSON under BASE's checkout, in the directory
        # cargo-semver-checks makes for each crate it documents. Only one
        # this run wrote is cached: a run that failed before building it
        # could otherwise cache one an older toolchain left.
        built=$(find "$target/semver-checks/git-$base" -mindepth 4 -maxdepth 4 -path '*/target/doc/*' \
            -name "${package//-/_}.json" -newer "$stamp" -print -quit 2>/dev/null || true)
        if [[ -n "$built" ]]; then
            cp "$built" "$baseline.$$"
            mv "$baseline.$$" "$baseline"
        fi
    fi
    rm -f "$stamp"
done
exit "$status"
