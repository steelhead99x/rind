#!/usr/bin/env bash
# Package and verify every crate the next release could publish, together,
# uploading nothing and needing no crates.io credentials.
#
# Usage: sh/package-preflight.sh [--allow-dirty] [--offline] [-v|-q] [-j N]
# The set is every workspace crate crates.io accepts (`publish` unset or
# naming only crates-io), less each that `.release-plz.toml` marks, itself or
# by its `[workspace]` default, `release = false`, `publish = false` or
# `git_only = true`, which release-plz never uploads. One
# `cargo package --locked` names them all, so Cargo verifies each archive
# against its siblings' archives through a temporary local registry
# (stabilized in Cargo 1.90): an adapter that needs its core's unreleased
# version resolves, while a build input an archive omits, or a dependency on a
# crate neither in the set nor on crates.io, fails here instead of after the
# first crates in the batch have published. The archives stay in the target
# directory's package/ directory. The arguments go to `cargo package`: only
# those that keep it packaging and verifying the whole set, so none can make a
# skipped check report a pass.
set -euo pipefail

jobs='^(-?[0-9]+|default)$'
args=("$@")
for ((i = 0; i < ${#args[@]}; i++)); do
    arg=${args[i]}
    case "$arg" in
        --allow-dirty | --offline | --frozen | -v | -vv | --verbose | -q | --quiet) continue ;;
        # Cargo takes a negative count as CPUs to leave free, and `default` as its
        # own count over a configured `build.jobs`.
        -j | --jobs)
            [[ "${args[++i]:-}" =~ $jobs ]] && continue
            arg+=" ${args[i]:-}"
            ;;
        --jobs=*) [[ "${arg#--jobs=}" =~ $jobs ]] && continue ;;
        -j*) [[ "${arg#-j}" =~ $jobs ]] && continue ;;
    esac
    echo "error: sh/package-preflight.sh does not pass $arg to cargo package" >&2
    exit 2
done

cargo=${CARGO:-cargo}
cd "$(git rev-parse --show-toplevel)"

# Older Cargo packages several crates but verifies each against crates.io
# alone, so a sibling's unreleased version fails to resolve; refuse it rather
# than fall back to verifying crates one by one.
version=$("$cargo" --version)
if [[ ! "$version" =~ ^cargo\ 1\.([0-9]+)\. ]] || ((BASH_REMATCH[1] < 90)); then
    echo "error: $version cannot verify a crate against its siblings' unpublished archives; Cargo 1.90 or later can" >&2
    exit 1
fi

metadata=$(mktemp)
trap 'rm -f "$metadata"' EXIT
"$cargo" metadata --format-version 1 --no-deps --locked >"$metadata"

# A parser, not grep: a key may sit under any `[[package]]` table, in any order.
# A command substitution, not a process one, so its failure stops the script
# rather than leave the list empty, which Cargo reads as the whole workspace.
eligible=$(python3 - "$metadata" .release-plz.toml <<'PY'
import json
import sys
import tomllib

with open(sys.argv[1]) as f:
    metadata = json.load(f)
members = set(metadata["workspace_members"])
publishable = sorted(
    package["name"]
    for package in metadata["packages"]
    if package["id"] in members and package["publish"] in (None, ["crates-io"])
)

with open(sys.argv[2], "rb") as f:
    config = tomllib.load(f)
names = {package["name"] for package in metadata["packages"] if package["id"] in members}
# A package's own key overrides the `[workspace]` default, as in release-plz.
defaults = config.get("workspace", {})
entries = {}
for entry in config.get("package", []):
    # A misspelled entry would otherwise leave its crate in the set silently.
    if entry["name"] not in names:
        sys.exit(f"error: {sys.argv[2]} configures {entry['name']}, which is not a workspace crate")
    entries[entry["name"]] = entry
excluded = {}
for name in names:
    entry = entries.get(name, {})
    setting = lambda key, default: entry.get(key, defaults.get(key, default))
    reasons = [
        f"{key} = {'true' if skip else 'false'}"
        for key, skip in (("release", False), ("publish", False), ("git_only", True))
        if setting(key, not skip) is skip
    ]
    if reasons:
        excluded[name] = " and ".join(reasons)

for name in sorted(excluded):
    if name in publishable:
        print(f"excluded: {name} ({excluded[name]})", file=sys.stderr)
eligible = [name for name in publishable if name not in excluded]
if not eligible:
    sys.exit("error: no crate is eligible to publish")
print("\n".join(eligible))
PY
)
mapfile -t crates <<<"$eligible"

echo "package-preflight: packaging ${#crates[@]} crates: ${crates[*]}" >&2
packages=()
for crate in "${crates[@]}"; do
    packages+=(--package "$crate")
done

# Cargo reads no token to package; unset them anyway, so a run proves the
# check needs none.
began=$SECONDS
env -u CARGO_REGISTRY_TOKEN -u CARGO_REGISTRIES_CRATES_IO_TOKEN \
    "$cargo" package --locked "${packages[@]}" "$@"
echo "package-preflight: packaged and verified ${#crates[@]} crates in $((SECONDS - began))s" >&2
