#!/usr/bin/env bash
# Check each named crate's API against its last crates.io release before the
# version its manifest holds, and fail when that version is not the bump the
# API change needs. Unlike sh/semver.sh, which compares a PR with its
# merge-base, this compares what a release would publish with what crates.io
# already has. It needs no token: crates.io's sparse index lists every
# version, yanked ones marked, and static.crates.io serves each archive.
#
# Usage: sh/semver-release.sh [CRATE...]
# With no crate named, it checks every workspace crate that reaches crates.io
# (`publish` unset).
#
# The baseline: the newest version on crates.io below the manifest's picks
# the release line, its major version from 1.0 on and 0.<minor> below it; the
# baseline is that line's newest non-yanked version below the manifest's, or,
# when the maintainer has yanked every one, as when an adapter's only release
# is pulled ahead of its parity fix, the newest yanked one. A stable version
# considers only the line's stable releases when it has any. So 0.5.0 compares
# against 0.4.1, a maintenance line's 2.0.0 against nothing even with 3.0.0
# published, and 2.0.1 against 2.0.0. Git tags play no part: a tag published
# from main before a maintenance branch split is not merged into it.
#
# Each baseline's archive is downloaded, checked against the index's sha256,
# and handed to cargo-semver-checks as `--baseline-root`, the one way it
# accepts a yanked version, so yanked and live baselines take the same path.
# cargo-semver-checks reads the release type from the two versions; a `!`
# commit mark never waives it.
#
# - No version below the manifest's on crates.io: the crate is skipped.
# - The manifest's version already on crates.io: no release would publish
#   it. A crate named on the command line fails; with none named it is
#   skipped as unbumped. cargo-semver-checks never sees it, since it would
#   read an equal version as a minor release, under which a 0.x break passes.
# - An adapter's parity fix (CONTRIBUTING.md, "Releases"): a patch release
#   may remove items only an adapter that admin/adapter-api configures added
#   beyond its upstream. It passes when every finding is a removal and
#   `admin/adapter-api --removed` finds none of the items and impls the
#   baseline offers and HEAD does not in the upstream version Cargo.lock
#   resolves, in each feature combination its table leaves unskipped; so a
#   feature skipped since the baseline (or at all, when the baseline's archive
#   has no table), or another upstream crate or module, refuses it. Anything
#   else removed still fails.
#
# Tests point it elsewhere: SEMVER_RELEASE_INDEX replaces
# https://index.crates.io and SEMVER_RELEASE_DOWNLOAD replaces
# https://static.crates.io/crates, each any URL curl reads, file:// included.
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."

index=${SEMVER_RELEASE_INDEX:-https://index.crates.io}
download=${SEMVER_RELEASE_DOWNLOAD:-https://static.crates.io/crates}
agent='rind-semver-release (sh/semver-release.sh)'

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

metadata=$(cargo metadata --format-version 1 --no-deps --locked)
published=$(jq -r '.packages[] | select(.publish == null) | .name' <<<"$metadata" | sort)

named=
if (($# > 0)); then
    named=1
    crates=("$@")
    for crate in "${crates[@]}"; do
        if ! grep -qxF -- "$crate" <<<"$published"; then
            echo "semver-release: $crate is not a workspace crate that reaches crates.io" >&2
            exit 2
        fi
    done
else
    mapfile -t crates <<<"$published"
fi

# A version's sort key, as SemVer orders versions: a pre-release below its
# release, numeric identifiers below alphanumeric ones, as jq orders numbers
# below strings, and build metadata ignored.
# shellcheck disable=SC2016 # jq programs, not shell expansions.
semver='
def key: sub("\\+.*$"; "") | capture("^(?<core>[^-]+)(-(?<pre>.*))?$") as $v
    | ($v.core | split(".") | map(tonumber))
      + (if $v.pre == null then [1] else [0] + ($v.pre | split(".") | map(tonumber? // .)) end);
def line: key | if .[0] == 0 then .[0:2] else .[0:1] end;
'

# The sparse index's path for a crate, as Cargo lays it out.
index_path() {
    local name=${1,,}
    case ${#name} in
        1) echo "1/$name" ;;
        2) echo "2/$name" ;;
        3) echo "3/${name:0:1}/$name" ;;
        *) echo "${name:0:2}/${name:2:2}/$name" ;;
    esac
}

# Fetches a URL into a file. Returns 1 when it does not exist, and fails on
# anything else, so a network error never reads as an unpublished crate.
fetch() {
    local url=$1 out=$2 code status=0
    code=$(curl -sS -L -A "$agent" -o "$out" -w '%{http_code}' -- "$url") || status=$?
    # curl's 37 is a file:// URL that names no file.
    if [[ "$code" == 404 || "$status" == 37 ]]; then
        return 1
    fi
    if ((status != 0)) || [[ "$code" != 200 && "$code" != 000 ]]; then
        echo "semver-release: fetching $url failed (HTTP $code, curl $status)" >&2
        exit 1
    fi
}

sha256() {
    if command -v sha256sum >/dev/null; then
        sha256sum "$1" | cut -d' ' -f1
    else
        shasum -a 256 "$1" | cut -d' ' -f1
    fi
}

# The release type cargo-semver-checks reads from two versions: whether only
# the patch number (or pre-release) differs within a line.
patch_release() {
    jq -en --arg a "$1" --arg b "$2" "$semver"'
        ($a | key) as $x | ($b | key) as $y | $x[0:2] == $y[0:2]' >/dev/null
}

# The api table admin/adapter-api reads, or null.
api_table() {
    jq -c --arg p "$2" '.packages[] | select(.name == $p) | .metadata.rind.api // null' <<<"$1"
}

# Whether the findings in $1 are an adapter parity fix, as the header says.
parity_fix() {
    local crate=$1 log=$2 base_version=$3 version=$4 root=$5 head_api base_api lints
    head_api=$(api_table "$metadata" "$crate")
    [[ "$head_api" != null ]] || return 1
    patch_release "$base_version" "$version" || return 1
    # Every finding a removal: an item, an associated item, a variant, or a
    # field gone, as cargo-semver-checks names them.
    lints=$(sed -n 's/^--- failure \([a-z0-9_]*\):.*/\1/p' "$log" | sort -u)
    [[ -n "$lints" ]] || return 1
    if grep -vE '_(missing|removed)$|_removed_associated_' <<<"$lints" >/dev/null; then
        echo "semver-release: $crate: not only removals: $(tr '\n' ' ' <<<"$lints")" >&2
        return 1
    fi
    base_api=$(api_table "$(cargo metadata --format-version 1 --no-deps --offline \
        --manifest-path "$root/Cargo.toml")" "$crate")
    # The table names the upstream the removals are checked against, and a
    # feature it skips is one admin/adapter-api cannot check them in.
    if ! jq -en --argjson h "$head_api" --argjson b "$base_api" \
        '$b == null or ($h.crate == $b.crate and $h.module == $b.module)' >/dev/null; then
        echo "semver-release: $crate: [package.metadata.rind.api] names another upstream than $base_version's" >&2
        return 1
    fi
    if ! jq -en --argjson h "$head_api" --argjson b "$base_api" \
        '(($h.skip // {}) | keys) - ((($b // {}).skip // {}) | keys) | length == 0' >/dev/null; then
        echo "semver-release: $crate: skips features for admin/adapter-api that $base_version did not" >&2
        return 1
    fi
    echo "semver-release: $crate: checking the removals against its upstream with admin/adapter-api"
    python3 admin/adapter-api --removed "$root" "$crate" || return 1
}

status=0
for crate in "${crates[@]}"; do
    version=$(jq -r --arg p "$crate" '.packages[] | select(.name == $p) | .version' <<<"$metadata")
    entries=$work/$crate.index
    if ! fetch "$index/$(index_path "$crate")" "$entries"; then
        echo "semver-release: $crate is not on crates.io; skipping"
        continue
    fi
    # Each index line is one version; `yanked` marks a pulled one.
    if jq -se --arg v "$version" 'any(.[]; .vers == $v)' "$entries" >/dev/null; then
        if [[ -n "$named" ]]; then
            echo "semver-release: $crate $version is already on crates.io; a release must bump it" >&2
            status=1
        else
            echo "semver-release: $crate $version is already on crates.io; skipping it as unbumped"
        fi
        continue
    fi
    baseline=$(jq -sr --arg v "$version" "$semver"'
        ($v | key) as $head
        | map(select((.vers | key) < $head)) | sort_by(.vers | key)
        | if length == 0 then empty else
            (last.vers | line) as $line
            | map(select((.vers | line) == $line)) as $same0
            # A stable release compares against a stable one when its line
            # has one: cargo-semver-checks reads a pre-release to its final
            # release as a major change, which would let a break through.
            | ($same0 | map(select(.vers | test("^[^+]*-") | not))) as $stable
            | (if ($v | test("^[^+]*-") | not) and ($stable | length) > 0 then $stable else $same0 end) as $same
            | (($same | map(select(.yanked | not))) | last) // ($same | last)
            | "\(.vers) \(.cksum) \(.yanked)"
          end' "$entries")
    if [[ -z "$baseline" ]]; then
        echo "semver-release: $crate has no release below $version on crates.io; skipping"
        continue
    fi
    read -r base_version cksum yanked <<<"$baseline"
    archive=$work/$crate-$base_version.crate
    if ! fetch "$download/$crate/$crate-$base_version.crate" "$archive"; then
        echo "semver-release: $crate $base_version is in the index but its archive is missing" >&2
        status=1
        continue
    fi
    if [[ "$(sha256 "$archive")" != "$cksum" ]]; then
        echo "semver-release: $crate $base_version's archive does not match the index's checksum" >&2
        status=1
        continue
    fi
    mkdir -p "$work/$crate"
    tar -xzf "$archive" -C "$work/$crate"
    root=$work/$crate/$crate-$base_version
    note=
    [[ "$yanked" != true ]] || note=', yanked, as every release on its line is'
    echo "semver-release: $crate $version against $base_version$note"
    log=$work/$crate.log
    if cargo semver-checks --package "$crate" --baseline-root "$root" 2>&1 | tee "$log"; then
        continue
    fi
    if parity_fix "$crate" "$log" "$base_version" "$version" "$root"; then
        echo "semver-release: $crate $version removes only items its upstream lacks; a parity fix may ship as a patch"
        continue
    fi
    echo "semver-release: $crate $version is not the bump its API change against $base_version needs" >&2
    status=1
done
exit "$status"
