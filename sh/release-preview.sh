#!/usr/bin/env bash
# Print each published crate's next version were MAIN released now, for Kixel
# Quest's Promotion PR, as a JSON array of {name, version, breaking}. A crate
# with nothing to release keeps its version. `breaking` says whether Cargo
# counts the version as incompatible with the crate's last release, by its tag.
#
# `release-plz update` picks the versions, as the release PR it opens on main
# does. It edits the manifests, so it runs in a throwaway clone.
#
# Usage: sh/release-preview.sh MAIN [STABLE RELEASE]
# Quest passes the last two, which no version depends on. Reads crates.io.
set -euo pipefail

main=${1:?usage: sh/release-preview.sh MAIN [STABLE RELEASE]}
cd "$(git rev-parse --show-toplevel)"

# Quest runs this outside the dev shell and parses all of stdout.
if [[ -z "${IN_RIND_DEV_SHELL:-}" ]]; then
    exec nix develop --command "$0" "$@"
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
git clone --quiet --no-checkout . "$tmp/rind"
cd "$tmp/rind"
git checkout --quiet "$main"
release-plz update --repo-url https://github.com/kixel-ai/rind >&2

released=$(git tag --list '*-v*' --sort=-v:refname)
cargo metadata --format-version 1 --no-deps --locked | jq -ce --arg released "$released" '
    # The leading components that a compatible version shares.
    def series: split("[-+]"; null)[0] | split(".") | map(tonumber)
        | if .[0] > 0 then .[:1] elif .[1] > 0 then .[:2] else . end;
    ($released | split("\n")) as $tags
    | [.packages[] | select(.publish == null or .publish == ["crates-io"])
        | "\(.name)-v" as $tag
        | (first($tags[] | select(startswith($tag)) | ltrimstr($tag) | select(test("^[0-9]"))) // null) as $last
        | {name, version, breaking: ($last != null and ($last | series) != (.version | series))}]
    | if . == [] then error("no published crate") else . end'
