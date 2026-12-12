#!/usr/bin/env bash
# Exercise `just ci`'s task selection and quest.toml's agreement with the
# dispatcher and the site, without touching the caller's checkout.
set -euo pipefail

root=$PWD

# Every quest.toml task runs a step sh/dispatch.sh has.
while IFS= read -r task; do
    grep -qE "^        ([a-z]+:[a-z-]+ \| )?(check|task):${task}[ )|]" sh/dispatch.sh || {
        echo "quest.toml's $task task has no step in sh/dispatch.sh" >&2
        exit 1
    }
done < <(python3 -c 'import tomllib; print("\n".join(tomllib.load(open("quest.toml", "rb"))["tests"]))')

# A Cargo task's paths select it, so they must cover every member crate.
cargo metadata --format-version 1 --no-deps --locked |
    jq -r --arg root "$PWD/" '.packages[].manifest_path | ltrimstr($root)' |
    python3 -c '
import fnmatch, sys, tomllib
manifests = sys.stdin.read().split()
for name, task in tomllib.load(open("quest.toml", "rb"))["tests"].items():
    if task.get("workspace") != "cargo":
        continue
    for manifest in manifests:
        if not any(manifest.startswith(p) if p.endswith("/") else fnmatch.fnmatch(manifest, p) for p in task["paths"]):
            sys.exit(f"quest.toml task {name}: no path selects {manifest}")
'

# The site task's paths name every file site/inputs.txt lists.
python3 - <<'EOF'
import pathlib, sys, tomllib
paths = set(tomllib.load(open("quest.toml", "rb"))["tests"]["site"]["paths"])
listed = [line for line in pathlib.Path("site/inputs.txt").read_text().splitlines() if line and not line.startswith("#")]
missing = [path for path in listed if path not in paths]
if missing:
    sys.exit(f"quest.toml's site task lacks site/inputs.txt's {', '.join(missing)}")
EOF

# The merge queue runs this under its own CHECK_QUEUE and CHECK_MODULES, which
# each case below sets for itself.
unset CHECK_QUEUE CHECK_MODULES

fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT
mkdir "$fixture/sh" "$fixture/bin"
cp sh/{ci,changed,dispatch}.sh "$fixture/sh/"
cd "$fixture"
while IFS= read -r variable; do
    unset "$variable"
done < <(git rev-parse --local-env-vars)
commit() {
    git -c user.name=Test -c user.email=test@example.com -c core.hooksPath=.git/hooks \
        commit -qm "$1" --allow-empty --no-gpg-sign
}
git init -q --template=
touch doomed
git add sh doomed
commit 'Selector fixture'

# A stacked PR's parent, which gh names, is the base.
git update-ref refs/remotes/origin/main HEAD
commit 'Parent change'
git update-ref refs/remotes/origin/parent HEAD
parent=$(git rev-parse HEAD)
commit 'Child change'
cat >bin/gh <<'EOF'
#!/usr/bin/env bash
printf 'parent\n'
EOF
cat >bin/timeout <<'EOF'
#!/usr/bin/env bash
shift
exec "$@"
EOF
# A quest that records each call and answers a query with $PICKED.
cat >bin/quest <<'EOF'
#!/usr/bin/env bash
printf '%s\n' "$*" >>quest.calls
[[ " $* " != *" --query "* ]] || printf '%s\n' "$PICKED"
EOF
chmod +x bin/*
export PATH="$PWD/bin:$PATH"

expect() {
    local want=$1 got
    got=$(cat quest.calls)
    rm quest.calls
    if [[ "$got" != "$want" ]]; then
        printf 'expected quest calls:\n%s\ngot:\n%s\n' "$want" "$got" >&2
        exit 1
    fi
}

# Over a diff: the pr tier and the nightly tasks a PR owes, over the parent's
# merge base, and nothing else the query picks.
# shellcheck disable=SC2089,SC2090 # JSON, which the stub prints verbatim
export PICKED='{"include":[{"task":"rs","tier":"pr"},{"task":"cross","tier":"nightly"},{"task":"semver","tier":"nightly"},{"task":"setup","tier":null}]}'
bash sh/ci.sh >/dev/null 2>&1
expect "test --tier nightly --base $parent --query
test --tier nightly --base $parent --only rs --only semver"

# rs-extended runs the FIPS checks itself, so fips is left out beside it.
PICKED='{"include":[{"task":"fips","tier":"pr"},{"task":"rs-extended","tier":"nightly"}]}' bash sh/ci.sh >/dev/null 2>&1
expect "test --tier nightly --base $parent --query
test --tier nightly --base $parent --only rs-extended"

# A branch deleting a file owes the site's link check.
git rm -q doomed
commit 'Delete'
bash sh/ci.sh "$parent" >/dev/null 2>&1
expect "test --tier nightly --base $parent --query
test --tier nightly --base $parent --only rs --only semver --only site"

# The merge queue runs the pr tier's tasks alone, failing fast and reusing no
# pass from the runner's disk, and owes no site check for a deletion.
q="--tier pr --base $parent --fail-fast --no-local-cache"
CHECK_QUEUE=1 bash sh/ci.sh "$parent" >/dev/null 2>&1
expect "test $q --query
test $q --only rs"
PICKED='{"include":[{"task":"fips","tier":"pr"},{"task":"rs-extended","tier":"nightly"}]}' CHECK_QUEUE=1 bash sh/ci.sh "$parent" >/dev/null 2>&1
expect "test $q --query
test $q --only fips"
# The queue's CHECK_MODULES keeps only the affected tasks it names, and runs
# nothing when it names none of them.
PICKED='{"include":[{"task":"fips","tier":"pr"},{"task":"format","tier":"pr"},{"task":"rs","tier":"pr"}]}' CHECK_QUEUE=1 CHECK_MODULES='rs fips' bash sh/ci.sh "$parent" >/dev/null 2>&1
expect "test $q --query
test $q --only fips --only rs"
PICKED='{"include":[{"task":"format","tier":"pr"}]}' CHECK_QUEUE=1 CHECK_MODULES='rs fips' bash sh/ci.sh "$parent" >/dev/null 2>&1
expect "test $q --query"

# Adding a file under rind/src/{low,mid,high}/ owes admin/test-scope's check,
# in the queue too.
mkdir -p rind/src/mid
touch rind/src/mid/new.rs
CHECK_QUEUE=1 bash sh/ci.sh "$parent" >/dev/null 2>&1
expect "test $q --query
test $q --only rs --only scope"
rm -r rind

# The nightly run takes every task and reuses no pass.
bash sh/ci.sh --all >/dev/null 2>&1
expect "test --tier nightly --all --no-cache"

# Nothing affected runs nothing.
PICKED='{"include":[{"task":"cross","tier":"nightly"}]}' bash sh/ci.sh "$(git rev-parse HEAD)" >/dev/null 2>&1
expect "test --tier nightly --base $(git rev-parse HEAD) --query"

# A task ignores the CHECK_MODULES that picked it, as the merge queue's
# aarch64 job sets.
out=$(CHECK_MODULES=rs ALLOW_HOST_TOOLCHAIN=1 bash sh/dispatch.sh task nostep 2>&1) && exit 1
[[ "$out" == *"has no step for nostep"* ]] || {
    printf 'expected a missing step, got:\n%s\n' "$out" >&2
    exit 1
}

cd "$root"
