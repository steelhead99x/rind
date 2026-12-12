#!/usr/bin/env bash
# Exercise sh/semver-release.sh offline, against a fixture index and archives
# in place of crates.io, and a stub admin/adapter-api.
set -euo pipefail

script=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/semver-release.sh
fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT
export SEMVER_RELEASE_INDEX=file://$fixture/index
export SEMVER_RELEASE_DOWNLOAD=file://$fixture/download
export CARGO_NET_OFFLINE=true
# One target directory for every case, so the toolchain's std docs build once.
export CARGO_TARGET_DIR=$fixture/target

# A crate's manifest, with an optional api table for admin/adapter-api.
manifest() {
    local name=$1 version=$2 api=${3:-}
    printf '[package]\nname = "%s"\nversion = "%s"\nedition = "2021"\n' "$name" "$version"
    [[ -z "$api" ]] || printf '\n[package.metadata.rind.api]\n%s\n' "$api"
}

# Publishes NAME VERSION with lib.rs SOURCE to the fixture index, yanked when
# YANKED is true.
publish() {
    local name=$1 version=$2 yanked=$3 source=$4 api=${5:-} dir archive cksum
    dir=$fixture/build/$name-$version
    mkdir -p "$dir/src" "$fixture/download/$name" "$fixture/index/${name:0:2}/${name:2:2}"
    manifest "$name" "$version" "$api" >"$dir/Cargo.toml"
    printf '%s\n' "$source" >"$dir/src/lib.rs"
    archive=$fixture/download/$name/$name-$version.crate
    tar -czf "$archive" -C "$fixture/build" "$name-$version"
    cksum=$(sha256sum "$archive" | cut -d' ' -f1)
    jq -cn --arg n "$name" --arg v "$version" --arg c "$cksum" --argjson y "$yanked" \
        '{name: $n, vers: $v, deps: [], cksum: $c, features: {}, yanked: $y}' \
        >>"$fixture/index/${name:0:2}/${name:2:2}/$name"
}

# A fresh workspace holding the script and a stub admin/adapter-api, which
# prints the version of the baseline it is handed and passes unless
# ADAPTER_API_FAILS is set.
workspace() {
    ws=$fixture/ws-$1
    mkdir -p "$ws/sh" "$ws/admin"
    cp "$script" "$ws/sh/"
    cat >"$ws/admin/adapter-api" <<'EOF'
import os, sys
import tomllib
flag, root, crate = sys.argv[1:]
with open(os.path.join(root, "Cargo.toml"), "rb") as f:
    base = tomllib.load(f)["package"]["version"]
print(f"adapter-api stub: {flag} {crate} at {base}")
sys.exit(1 if os.environ.get("ADAPTER_API_FAILS") else 0)
EOF
    printf '[workspace]\nresolver = "2"\nmembers = []\n' >"$ws/Cargo.toml"
}

# Adds a member crate at HEAD to the current workspace.
member() {
    local name=$1 version=$2 source=$3 api=${4:-} publish=${5:-}
    mkdir -p "$ws/$name/src"
    manifest "$name" "$version" "$api" >"$ws/$name/Cargo.toml"
    [[ -z "$publish" ]] || sed -i '/^edition/a publish = false' "$ws/$name/Cargo.toml"
    printf '%s\n' "$source" >"$ws/$name/src/lib.rs"
    sed -i "s|^members = \[\(.*\)\]|members = [\1, \"$name\"]|; s|\[, |[|" "$ws/Cargo.toml"
    (cd "$ws" && cargo generate-lockfile --offline -q)
}

# Runs the script with ARGS and checks its result (pass, fail, or an exit
# status) and that its output matches each pattern after it.
check() {
    local want=$1 out status=0 pattern code
    shift
    case "$want" in
        pass) code=0 ;;
        fail) code=1 ;;
        *) code=$want ;;
    esac
    local args=()
    while (($#)) && [[ "$1" != -- ]]; do
        args+=("$1")
        shift
    done
    shift
    out=$(bash "$ws/sh/semver-release.sh" "${args[@]}" 2>&1) || status=$?
    if ((status != code)); then
        printf 'expected %s from semver-release %s in %s, got %s:\n%s\n' \
            "$want" "${args[*]}" "$ws" "$status" "$out" >&2
        exit 1
    fi
    for pattern; do
        if ! grep -qE -- "$pattern" <<<"$out"; then
            printf 'semver-release %s in %s: no line matches %s:\n%s\n' \
                "${args[*]}" "$ws" "$pattern" "$out" >&2
            exit 1
        fi
    done
    printf '%s\n' "$out" >"$ws/last.log"
}

two='pub fn kept() {}
pub fn dropped() {}'
one='pub fn kept() {}'
ran='Checked \[|checks? (passed|failed)|semver requires'
api='crate = "upstream"
module = ""
omitted = ["gone"]'

# (1) A break at a patch bump fails.
publish fx-patch 1.2.0 false "$two"
workspace patch
member fx-patch 1.2.1 "$one"
check fail fx-patch -- 'fx-patch 1.2.1 against 1.2.0$' 'function_missing' 'is not the bump'

# (2) The same break at a 0.x minor bump passes, against the previous minor's
# release rather than skipping.
publish fx-zero 0.4.0 false "$two"
publish fx-zero 0.4.1 false "$two"
workspace zero
member fx-zero 0.5.0 "$one"
check pass fx-zero -- 'fx-zero 0.5.0 against 0.4.1$' "$ran"
# A 0.x patch bump with it fails.
workspace zero-patch
member fx-zero 0.4.2 "$one"
check fail fx-zero -- 'against 0.4.1$' 'function_missing'

# (3) An unbumped crate with a break fails when named and is skipped as
# unbumped with none named; a crate that sets `publish = false` is not checked.
publish fx-same 1.0.0 false "$two"
workspace same
member fx-same 1.0.0 "$one"
member fx-private 9.9.9 "$one" '' private
check fail fx-same -- 'fx-same 1.0.0 is already on crates.io; a release must bump it'
check pass -- 'fx-same 1.0.0 is already on crates.io; skipping it as unbumped'
if grep -q fx-private "$ws/last.log" || grep -qE "$ran" "$ws/last.log"; then
    echo 'semver-release checked an unpublished or unbumped crate' >&2
    exit 1
fi
check 2 fx-private -- 'not a workspace crate that reaches crates.io'

# (4) An adapter's removal at a patch bump passes when admin/adapter-api
# finds the removed items absent from upstream, and fails when it does not.
publish fx-adapter 1.0.0 false "$two" "$api"
workspace adapter
member fx-adapter 1.0.1 "$one" "$api"
check pass fx-adapter -- 'function_missing' 'adapter-api stub: --removed fx-adapter at 1.0.0$' \
    'a parity fix may ship as a patch'
ADAPTER_API_FAILS=1 check fail fx-adapter -- 'adapter-api stub: --removed fx-adapter' 'is not the bump'
# A baseline published before its adapter had a table qualifies too.
publish fx-untabled 1.0.0 false "$two"
workspace untabled
member fx-untabled 1.0.1 "$one" "$api"
check pass fx-untabled -- 'adapter-api stub: --removed fx-untabled at 1.0.0$' 'a parity fix may ship as a patch'
# Not when the table skips a feature admin/adapter-api would check removals
# in, which an untabled baseline never skipped, or names another upstream.
workspace untabled-skip
member fx-untabled 1.0.1 "$one" "$api
skip = { extra = \"reason\" }"
check fail fx-untabled -- 'skips features for admin/adapter-api that 1.0.0 did not' 'is not the bump'
workspace adapter-module
member fx-adapter 1.0.1 "$one" "${api/module = \"\"/module = \"other\"}"
check fail fx-adapter -- 'names another upstream than 1.0.0' 'is not the bump'
# Not for a crate admin/adapter-api does not configure.
publish fx-plain 1.0.0 false "$two"
workspace plain
member fx-plain 1.0.1 "$one"
check fail fx-plain -- 'is not the bump'
if grep -q 'adapter-api stub' "$ws/last.log"; then
    echo 'semver-release ran admin/adapter-api for a crate it does not configure' >&2
    exit 1
fi
# Nor for anything but a removal.
publish fx-changed 1.0.0 false 'pub fn f(_: u8) {}' "$api"
workspace changed
member fx-changed 1.0.1 'pub fn f(_: u8, _: u8) {}' "$api"
check fail fx-changed -- 'not only removals' 'is not the bump'

# (5) A maintenance line's first release skips with a later major published,
# and its next patch compares against it.
publish fx-maint 3.0.0 false "$one"
workspace maint
member fx-maint 2.0.0 "$two"
check pass fx-maint -- 'fx-maint has no release below 2.0.0 on crates.io; skipping'
if grep -qE "$ran" "$ws/last.log"; then
    echo 'semver-release compared a maintenance line with nothing below it' >&2
    exit 1
fi
publish fx-maint 2.0.0 false "$two"
workspace maint-patch
member fx-maint 2.0.1 "$one"
check fail fx-maint -- 'fx-maint 2.0.1 against 2.0.0$' 'function_missing'

# (6) A line whose releases are all yanked falls back to its newest yanked
# one; one live release on the line wins over newer yanked ones.
publish fx-yank 1.0.0 true "$two"
publish fx-yank 1.0.1 true "$two"
publish fx-yank 0.9.0 false "$two"
workspace yank
member fx-yank 1.0.2 "$two"
check pass fx-yank -- 'fx-yank 1.0.2 against 1.0.1, yanked, as every release on its line is$' "$ran"
publish fx-live 1.0.0 false "$two"
publish fx-live 1.0.1 true "$two"
workspace live
member fx-live 1.0.2 "$two"
check pass fx-live -- 'fx-live 1.0.2 against 1.0.0$'

# A stable release compares against its line's stable release, not a newer
# pre-release, and against a pre-release only when the line has nothing else.
publish fx-pre 0.5.0 false "$two"
publish fx-pre 0.5.1-rc.1 false "$one"
workspace pre
member fx-pre 0.5.1 "$one"
check fail fx-pre -- 'fx-pre 0.5.1 against 0.5.0$' 'function_missing'
publish fx-rc 1.0.0-rc.1 false "$two"
workspace rc
member fx-rc 1.0.0 "$two"
check pass fx-rc -- 'fx-rc 1.0.0 against 1.0.0-rc.1$' "$ran"

# A crate crates.io lacks is skipped; an archive that does not match the
# index's checksum fails.
workspace new
member fx-new 0.1.0 "$one"
check pass fx-new -- 'fx-new is not on crates.io; skipping'
publish fx-tamper 1.0.0 false "$two"
printf 'x' >>"$fixture/download/fx-tamper/fx-tamper-1.0.0.crate"
workspace tamper
member fx-tamper 1.0.1 "$two"
check fail fx-tamper -- "does not match the index's checksum"

echo 'semver-release: fixture cases pass'
