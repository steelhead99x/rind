#!/usr/bin/env bash
# Print the Cargo package arguments for the crates a diff touches, plus every
# workspace crate depending on them, one argument per line.
#
# Usage: sh/select.sh CHANGED_FILE [ALL] [--lib|--no-dependents-on-low] [--merge-base REV]
# A change outside any crate's directory (the root manifest, the lockfile,
# thirdparty/ test vectors, the hang bounds, the flake's toolchain) can reach
# every crate, so it selects --workspace, as does a non-empty ALL. --lib keeps
# only the crates with a library, which `cargo test --doc` requires. --no-dependents-on-low, for
# `just check`, leaves out rind's dependents when the diff changes rind only
# under rind/src/low/, outside the CPU dispatch every primitive shares: that
# code is private, so rind's own tests cover it, and `just ci` still runs the
# dependents. --merge-base, the diff's base, leaves out each crate depending
# on rind whose families in admin/test-scope.toml's [adapters] the diff
# changes none of, when it changes only private code of rind's families
# (admin/test-scope adapters): the crate still compiles against rind, and
# calls no code that changed. `--all` runs them all.
set -euo pipefail

usage="usage: sh/select.sh CHANGED_FILE [ALL] [--lib|--no-dependents-on-low] [--merge-base REV]"
changed=${1:?$usage}
all=${2:-}
mode=
merge_base=
shift $(($# < 2 ? $# : 2))
while (($#)); do
    case "$1" in
        --lib | --no-dependents-on-low)
            [[ -z "$mode" ]] || {
                echo "$usage" >&2
                exit 2
            }
            mode=$1
            ;;
        --merge-base)
            merge_base=${2:?$usage}
            shift
            ;;
        *)
            echo "$usage" >&2
            exit 2
            ;;
    esac
    shift
done

if [[ -n "$all" ]]; then
    echo --workspace
    exit
fi

root=$(git rev-parse --show-toplevel)
metadata=$(cargo metadata --format-version 1 --no-deps --locked)

# Each member's directory, relative to the root, and its name.
declare -A dirs=()
while IFS=$'\t' read -r dir name; do
    dirs[$dir]=$name
done < <(jq -r --arg root "$root/" '.packages[] | [(.manifest_path | ltrimstr($root) | rtrimstr("/Cargo.toml")), .name] | @tsv' <<<"$metadata")

declare -A selected=()
while IFS= read -r path; do
    # The innermost crate directory holding the path, so a nested crate such
    # as rind-fips/module is selected rather than its parent.
    dir=${path%/*}
    while [[ "$dir" == */* && -z "${dirs[$dir]:-}" ]]; do
        dir=${dir%/*}
    done
    if [[ "$path" == */* && -n "${dirs[$dir]:-}" ]]; then
        selected[${dirs[$dir]}]=1
    elif grep -qE '^(thirdparty/|Cargo\.(toml|lock)$|\.rustfmt(\.unstable)?\.toml$|clippy\.toml$|\.config/nextest\.toml$|flake\.(nix|lock)$)' <<<"$path"; then
        echo --workspace
        exit
    fi
done <"$changed"

# Add workspace dependents until nothing new appears: each edge is a
# dependency, its dependent, and whether only the dependent's tests use it.
# A crate selected only for its tests changes no library its own dependents
# link, so they are not selected through it. rind-fips's build script builds
# rind-fips-module with a cargo of its own, an edge the metadata does not
# show.
edges=$(jq -r '.packages[] | .name as $n | .dependencies[] | select(.path != null) | [.name, $n, (.kind // "normal")] | @tsv' <<<"$metadata")
edges+=$'\nrind-fips-module\trind-fips\tbuild'
if [[ "$mode" == --no-dependents-on-low ]] && grep -q '^rind/' "$changed" &&
    ! grep '^rind/' "$changed" | grep -qvE '^rind/src/low/' &&
    ! grep -qE '^rind/src/low/((mod|entry|cpu|mcdt|mcdt_none|macros|abi|inline_assembly_safety)\.rs|abi/.+|[^/]+/(mod|cpu)\.rs)$' "$changed"; then
    edges=$(grep -v $'^rind\t' <<<"$edges")
fi
if [[ -n "$merge_base" ]]; then
    # Run even for a diff that leaves rind alone, so a crate that starts
    # naming another family fails here rather than being skipped wrongly.
    skip=$(python3 admin/test-scope adapters "$changed" "$merge_base")
    if [[ -n "$skip" ]]; then
        edges=$(awk -F '\t' 'NR == FNR { skip[$0] = 1; next } !($1 == "rind" && $2 in skip)' <(printf '%s\n' "$skip") - <<<"$edges")
    fi
fi
grew=1
while [[ -n "$grew" ]]; do
    grew=
    while IFS=$'\t' read -r dep dependent kind; do
        # 1 when the crate's library changes, 2 when only its tests do.
        reach=1
        [[ "$kind" != dev ]] || reach=2
        if [[ "${selected[$dep]:-}" == 1 && "${selected[$dependent]:-3}" -gt "$reach" ]]; then
            selected[$dependent]=$reach
            grew=1
        fi
    done <<<"$edges"
done

libs=$(jq -r '.packages[] | select(any(.targets[]; .kind | index("lib"))) | .name' <<<"$metadata")
for name in "${!selected[@]}"; do
    if [[ "$mode" != --lib ]] || grep -qxF "$name" <<<"$libs"; then
        printf -- '-p\n%s\n' "$name"
    fi
done
