#!/usr/bin/env bash
# Run sh/package-preflight.sh on a fixture workspace, offline: a core crate and
# an adapter needing the core's unpublished version, neither on crates.io,
# pass, without the crates .release-plz.toml holds back; an archive omitting a
# build input, or a dependency on a sibling .release-plz.toml keeps off
# crates.io, fails at the adapter.
set -euo pipefail

script=$PWD/sh/package-preflight.sh
fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT
cd "$fixture"
while IFS= read -r variable; do
    unset "$variable"
done < <(git rev-parse --local-env-vars)
# A home of its own, so nothing reads the caller's index cache or credentials.
export CARGO_HOME=$fixture/.cargo-home CARGO_TARGET_DIR=$fixture/.target
git init -q --template=
printf '/.cargo-home/\n/.target/\n' >.gitignore

core=rind-preflight-fixture-core
adapter=rind-preflight-fixture-adapter
cat >Cargo.toml <<'EOF'
[workspace]
members = ["core", "adapter", "unreleased", "tagged", "held", "internal"]
resolver = "2"

[workspace.package]
version = "0.2.0"
edition = "2021"
license = "MIT"
description = "package-preflight fixture"
repository = "https://example.invalid/fixture"
EOF
cat >.release-plz.toml <<'EOF'
[[package]]
name = "rind-preflight-fixture-unreleased"
release = false

[[package]]
name = "rind-preflight-fixture-tagged"
git_only = true

[[package]]
name = "rind-preflight-fixture-held"
publish = false
EOF
crate() {
    mkdir -p "$1/src"
    cat >"$1/Cargo.toml" <<EOF
[package]
name = "rind-preflight-fixture-$1"
version.workspace = true
edition.workspace = true
license.workspace = true
description.workspace = true
repository.workspace = true
$2
EOF
    printf '%s\n' "$3" >"$1/src/lib.rs"
}
crate core '' 'pub fn answer() -> u32 { 42 }'
crate unreleased '' 'pub fn answer() -> u32 { 7 }'
crate tagged '' ''
crate held '' ''
crate internal 'publish = false' ''
adapter_manifest() {
    crate adapter "$1
[dependencies]
$core = { version = \"0.2.0\", path = \"../core\" }
$2" "pub fn answer() -> u32 { $3 }"
}

# Runs the script on the committed fixture, leaving its output in $output.
preflight() {
    git add -A
    git -c user.name=Test -c user.email=test@example.com -c core.hooksPath=.git/hooks \
        commit -qm "$1" --no-gpg-sign
    rm -rf "$CARGO_TARGET_DIR"
    "${CARGO:-cargo}" generate-lockfile --offline -q
    git add -A
    git -c user.name=Test -c user.email=test@example.com -c core.hooksPath=.git/hooks \
        commit -qm "$1 lock" --no-gpg-sign --allow-empty
    output=$(bash "$script" --offline -j -1 2>&1)
}
fail() {
    printf 'package-preflight test: %s\n%s\n' "$1" "$output" >&2
    exit 1
}

adapter_manifest '' '' 'rind_preflight_fixture_core::answer()'
preflight 'Adapter on the unpublished core' || fail 'the fixture failed'
grep -qxF "package-preflight: packaging 2 crates: $adapter $core" <<<"$output" ||
    fail 'expected exactly the core and the adapter to be packaged'
for crate in "$core" "$adapter"; do
    [[ -f "$CARGO_TARGET_DIR/package/$crate-0.2.0.crate" ]] || fail "no archive for $crate"
done
# The adapter's verification built against the core's archive, not its path.
grep -q "Unpacking $core v0.2.0 (registry \`.*tmp-registry\`)" <<<"$output" ||
    fail "the adapter did not verify against the core's archive"

# A flag that would skip verification yet report a pass is refused.
for flag in --no-verify --list '-j --list'; do
    # shellcheck disable=SC2086 # Each case splits into its arguments.
    ! output=$(bash "$script" $flag 2>&1) || fail "$flag passed"
    grep -qF "does not pass $flag " <<<"$output" || fail "expected $flag to be refused"
done

# A build input outside the adapter's include list.
adapter_manifest 'include = ["src/lib.rs"]' '' 'include_str!("../answer.txt").len() as u32'
printf '42\n' >adapter/answer.txt
! preflight 'Adapter omitting a build input' || fail 'an omitted build input passed'
grep -qF "error: failed to verify package tarball" <<<"$output" ||
    fail 'expected a verification failure'
[[ $(grep -E '^ *Verifying ' <<<"$output" | tail -n 1) == *" $adapter v0.2.0 "* ]] ||
    fail 'expected the adapter to fail verification'
rm adapter/answer.txt

# A sibling that resolves by path in the workspace but is never uploaded.
adapter_manifest '' 'rind-preflight-fixture-unreleased = { version = "0.2.0", path = "../unreleased" }' \
    'rind_preflight_fixture_unreleased::answer()'
! preflight 'Adapter on an unreleased sibling' || fail 'an unresolvable dependency passed'
grep -qF "required by package \`$adapter v0.2.0" <<<"$output" ||
    fail 'expected the adapter to fail resolving'

# An entry naming no workspace crate is refused, not ignored.
printf '[[package]]\nname = "rind-preflight-fixture-misspelled"\nrelease = false\n' >>.release-plz.toml
adapter_manifest '' '' 'rind_preflight_fixture_core::answer()'
! preflight 'Misspelled release-plz entry' || fail 'a misspelled entry passed'
grep -qF 'configures rind-preflight-fixture-misspelled, which is not a workspace crate' <<<"$output" ||
    fail 'expected the misspelled entry to be named'
