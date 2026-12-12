#!/usr/bin/env bash
# Exercise sh/semver.sh's marks and adapter versions on a fixture workspace,
# with cargo-semver-checks stubbed out.
set -euo pipefail

fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT
mkdir -p "$fixture/sh" "$fixture/bin"
cp sh/{adapter-versions,changed,semver}.sh "$fixture/sh/"
cargo=$(command -v cargo)
# sh/semver.sh caches baselines, which the fixture keeps to itself.
export REAL_CARGO=$cargo OUTER_PATH=$PATH CARGO_HOME=${CARGO_HOME:-$HOME/.cargo} XDG_CACHE_HOME=$fixture/cache
cd "$fixture"
while IFS= read -r variable; do
    unset "$variable"
done < <(git rev-parse --local-env-vars)
export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null
unset PR_TITLE

# The real cargo reads the workspace, under the caller's PATH so a cargo
# wrapper such as mbx's does not find this stub again; the stub finds no break
# unless told to.
cat >bin/cargo <<'EOS'
#!/usr/bin/env bash
[[ "${1:-}" == semver-checks ]] || PATH=$OUTER_PATH exec "$REAL_CARGO" "$@"
echo "checked $3"
[[ "$3" != "${BROKEN:-}" ]]
EOS
chmod +x bin/cargo
export PATH="$fixture/bin:$PATH"

# crate NAME VERSION [MANIFEST LINES]
crate() {
    mkdir -p "$1/src"
    printf '[package]\nname = "%s"\nversion = "%s"\nedition = "2024"\n%s\n' "$1" "$2" "${3:-}" >"$1/Cargo.toml"
    touch "$1/src/lib.rs"
}
commit() {
    git add -A
    git -c user.name=Test -c user.email=test@example.com -c core.hooksPath=.git/hooks \
        commit -qm "$1" --allow-empty --no-gpg-sign
}
printf '[workspace]\nresolver = "3"\nmembers = ["rind*"]\n' >Cargo.toml
printf '/bin/\n/cache/\n' >.gitignore
crate rind 0.5.0
crate rind-ring 0.17.5 $'[package.metadata.rind]\nupstream = "0.17"'
crate rind-rustls 0.23.5 $'[package.metadata.rind]\nupstream = "0.23"'
crate rind-dimpl 0.9.9 $'[package.metadata.rind]\nupstream = "0.9"'
# Never released, and not an adapter.
crate rind-bench 0.1.0 'publish = false'
git init -q --template= -b main
commit 'Release'
git tag rind-ring-v0.17.5
git tag rind-rustls-v0.23.5
git tag rind-dimpl-v0.9.9
git tag rind-bench-v0.1.0

# Branch from main, committing SUBJECT over edits to the source of each CRATE,
# to its version too for CRATE=VERSION, or only to its tests for CRATE/tests.
branch() {
    local subject=$1 change name
    shift
    git checkout -q --detach main
    for change in "$@"; do
        if [[ "$change" == */tests ]]; then
            mkdir -p "$change"
            echo '// edited' >>"$change/it.rs"
            continue
        fi
        name=${change%%=*}
        echo '// edited' >>"$name/src/lib.rs"
        [[ "$change" == "$name" ]] ||
            sed -i.bak "s/^version = .*/version = \"${change#*=}\"/" "$name/Cargo.toml"
        rm -f "$name/Cargo.toml.bak"
    done
    commit "$subject"
}
# expect pass|fail LINES: the status, and the stub's and the script's reports,
# one `checked CRATE`, `skipped CRATE`, or `stale CRATE` each, in order.
expect() {
    local want=$1 lines=$2 got=pass output actual
    output=$(bash sh/semver.sh main 2>&1) || got=fail
    actual=$(sed -nE 's/^(checked .*)/\1/p
        s/^semver: (.*) is marked breaking; skipping its check$/skipped \1/p
        s/^semver: this branch is marked breaking and changes ([^,]*),.*/stale \1/p' <<<"$output" | sort)
    if [[ "$got" != "$want" || "$actual" != "$lines" ]]; then
        printf 'test-semver: %s: expected %s with <%s>, got %s:\n%s\n' \
            "$(git log -1 --format=%s)" "$want" "$lines" "$got" "$output" >&2
        exit 1
    fi
}

# Any `!` holds each adapter the branch changes past its release, scoped or not.
branch 'feat(hpke)!: rename' rind rind-rustls
expect fail $'checked rind-rustls\nskipped rind\nstale rind-rustls'
branch 'feat!: rename' rind-rustls
expect fail $'checked rind-rustls\nstale rind-rustls'
branch 'feat(hpke)!: rename' rind rind-rustls=0.23.6
expect pass $'checked rind-rustls\nskipped rind'
branch 'feat(hpke)!: rename' rind-rustls=0.23.4
expect fail $'checked rind-rustls\nstale rind-rustls'
# Versions order by number, not by text.
branch 'feat(hpke)!: rename' rind-dimpl=0.9.10
expect pass 'checked rind-dimpl'
branch 'feat(hpke)!: rename' rind-dimpl
expect fail $'checked rind-dimpl\nstale rind-dimpl'
# Each stale adapter is named at once.
branch 'feat(hpke)!: rename' rind-dimpl rind-ring rind-rustls
expect fail $'checked rind-dimpl\nchecked rind-ring\nchecked rind-rustls\nstale rind-dimpl\nstale rind-ring\nstale rind-rustls'
# A change to an adapter's tests alone owes its version too, but reaches no API.
branch 'feat(hpke)!: rename' rind rind-rustls/tests
expect fail $'skipped rind\nstale rind-rustls'
branch 'feat(hpke): rename' rind-rustls/tests
expect pass ''
# A PR title marks a branch too.
branch 'feat(hpke): rename' rind-rustls
PR_TITLE='feat(hpke)!: rename' expect fail $'checked rind-rustls\nstale rind-rustls'
# An unmarked branch, an untouched adapter, and a crate that is no adapter owe
# no version.
branch 'feat(hpke): rename' rind rind-dimpl rind-rustls
expect pass $'checked rind\nchecked rind-dimpl\nchecked rind-rustls'
branch 'feat(hpke)!: rename' rind rind-bench
expect pass 'skipped rind'

# An adapter's own scope marks it alone, and needs its version all the same.
branch 'fix(rind-ring)!: parity' rind-ring
expect fail $'skipped rind-ring\nstale rind-ring'
branch 'fix(rind-ring)!: parity' rind-ring=0.17.6
BROKEN=rind-ring expect pass 'skipped rind-ring'
branch 'fix(rind-ring)!: parity' rind rind-ring=0.17.6 rind-rustls
expect fail $'checked rind\nchecked rind-rustls\nskipped rind-ring\nstale rind-rustls'
# A hand-set version does not excuse a break a plain `!` covers only for rind.
branch 'feat(hpke)!: rename' rind rind-rustls=0.23.6
BROKEN=rind-rustls expect fail $'checked rind-rustls\nskipped rind'

# An adapter the branch adds has no release to move past.
git checkout -q --detach main
crate rind-str0m 0.26.0 $'[package.metadata.rind]\nupstream = "0.26"'
commit 'feat!: rind-str0m'
expect pass ''
