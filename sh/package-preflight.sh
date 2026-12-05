#!/usr/bin/env bash
# Package and verify every crate the next release could publish, together,
# uploading nothing and needing no crates.io credentials.
#
# Usage: sh/package-preflight.sh [CARGO PACKAGE ARGUMENTS...]
# The set is every workspace crate crates.io accepts (`publish` unset or
# naming only crates-io), less each `.release-plz.toml` package marked
# `release = false` or `git_only = true`, which release-plz never uploads. One
# `cargo package --locked` names them all, so Cargo verifies each archive
# against its siblings' archives through a temporary local registry
# (stabilized in Cargo 1.90): an adapter that needs its core's unreleased
# version resolves, while a build input an archive omits, or a dependency on a
# crate neither in the set nor on crates.io, fails here instead of after the
# first crates in the batch have published. The archives stay in the target
# directory's package/ directory. Extra arguments go to `cargo package`, such as
# --allow-dirty for a checkout with uncommitted changes.
set -euo pipefail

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
excluded = {}
for entry in config.get("package", []):
    name = entry["name"]
    # A misspelled entry would otherwise leave its crate in the set silently.
    if name not in names:
        sys.exit(f"error: {sys.argv[2]} configures {name}, which is not a workspace crate")
    reasons = []
    if entry.get("release") is False:
        reasons.append("release = false")
    if entry.get("git_only") is True:
        reasons.append("git_only = true")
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
