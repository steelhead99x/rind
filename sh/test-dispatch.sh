#!/usr/bin/env bash
# Exercise `just ci`'s task selection and quest.toml's agreement with the
# dispatcher and the site, without touching the caller's checkout.
set -euo pipefail

root=$PWD

# Every quest.toml task has its own implementation script and the dispatcher
# can load it. The shared library and entrypoint are cache inputs for each task.
while IFS= read -r task; do
    test -x "sh/tasks/$task.sh" || {
        echo "quest.toml's $task task has no sh/tasks/$task.sh" >&2
        exit 1
    }
    python3 - "$task" <<'PYTHON'
import sys, tomllib
task = sys.argv[1]
inputs = tomllib.load(open("quest.toml", "rb"))["tests"][task]["inputs"]
for path in ("sh/dispatch.sh", "sh/tasks/lib.sh", f"sh/tasks/{task}.sh"):
    if path not in inputs:
        raise SystemExit(f"quest.toml's {task} task does not input {path}")
PYTHON
done < <(python3 -c 'import tomllib; print("\n".join(tomllib.load(open("quest.toml", "rb"))["tests"]))')

# A Cargo task's paths select it, so they must cover every member crate.
cargo metadata --format-version 1 --no-deps --locked |
    jq -r --arg root "$PWD/" '.packages[].manifest_path | ltrimstr($root)' |
    python3 -c '
import fnmatch, sys, tomllib
manifests = sys.stdin.read().split()
tasks = tomllib.load(open("quest.toml", "rb"))["tests"]
for name in ("wasm-fixture", "wasm"):
    if "sh/crates.sh" not in tasks[name]["paths"]:
        sys.exit(f"quest.toml task {name}: no path selects sh/crates.sh")
for name, task in tasks.items():
    if task.get("workspace") != "cargo" and name != "msrv":
        continue
    for manifest in manifests:
        if not any(manifest.startswith(p) if p.endswith("/") else fnmatch.fnmatch(manifest, p) for p in task["paths"]):
            sys.exit(f"quest.toml task {name}: no path selects {manifest}")
'

# quest.toml's selections, and the workflow filters that must agree with it.
python3 sh/test_affected.py

# The merge queue runs this under its own CHECK_QUEUE and CHECK_MODULES, which
# each case below sets for itself.
unset CHECK_QUEUE CHECK_MODULES GITHUB_ACTIONS
# Quest reads these before it looks for the PR that names a base.
unset QUEST_LAND_BASE GITHUB_BASE_REF

fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT
mkdir "$fixture/sh" "$fixture/bin"
cp sh/{ci,dispatch,doctest-env}.sh sh/affected.py "$fixture/sh/"
cp -r sh/tasks "$fixture/sh/"
cd "$fixture"
export RIND_NO_GATE=1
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

# The drop manifest scans every Rust source, including newly added modules.
# Both the queue and the local dispatcher must notice an isolated addition.
mkdir -p admin rind/src/mid
cp "$root/quest.toml" .
touch admin/drop-glue-test
echo 'from pathlib import Path; Path("manifest-ran").touch()' >admin/drop-manifest
git add quest.toml admin
commit 'Drop manifest fixture'
mkdir -p rind-low/src/low/x86_64
for source in rind/src/mid/new.rs rind-low/src/low/x86_64/cpuid.rs; do
    touch "$source"
    quest test --tier pr --base HEAD --json | jq -e 'any(.include[]; .task == "drops")' >/dev/null
    CHECK_MODULES=drops ALLOW_HOST_TOOLCHAIN=1 bash sh/dispatch.sh check HEAD
    test -f manifest-ran
    rm "$source" manifest-ran
done
rm -r rind rind-low

# A stacked PR's parent, which gh names, is the base.
git update-ref refs/remotes/origin/main HEAD
commit 'Parent change'
git update-ref refs/remotes/origin/parent HEAD
parent=$(git rev-parse HEAD)
commit 'Child change'
cat >bin/gh <<'EOF'
#!/usr/bin/env bash
printf '[{"baseRefName":"parent","isCrossRepository":false}]\n'
EOF
cat >bin/timeout <<'EOF'
#!/usr/bin/env bash
shift
exec "$@"
EOF
# A quest that records each call and answers a query with $PICKED, but leaves
# `changed` to the real one, unrecorded.
REAL_QUEST=$(command -v quest)
export REAL_QUEST
cat >bin/quest <<'EOF'
#!/usr/bin/env bash
[[ "${1:-}" != changed ]] || exec "$REAL_QUEST" "$@"
printf '%s\n' "$*" >>quest.calls
[[ " $* " != *" --json "* ]] || printf '%s\n' "$PICKED"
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
expect "test --tier nightly --base $parent --json
test --tier nightly --base $parent --only rs --only semver"

# A branch deleting a file owes the site's link check.
git rm -q doomed
commit 'Delete'
bash sh/ci.sh "$parent" >/dev/null 2>&1
expect "test --tier nightly --base $parent --json
test --tier nightly --base $parent --only rs --only semver --only site"

# The merge queue runs the pr tier's tasks alone, failing fast and reusing no
# pass from the runner's disk, and owes no site check for a deletion.
q="--tier pr --base $parent --fail-fast --no-local-cache"
CHECK_QUEUE=1 bash sh/ci.sh "$parent" >/dev/null 2>&1
expect "test $q --json
test $q --only rs"
PICKED='{"include":[{"task":"wasm-fixture","tier":"pr"},{"task":"rs-extended","tier":"nightly"}]}' CHECK_QUEUE=1 bash sh/ci.sh "$parent" >/dev/null 2>&1
expect "test $q --json
test $q --only wasm-fixture"
# On the queue's runner it drops the passes on Quest's disk cache instead, so
# that Quest uploads its own, and only when it runs the tasks. The captured
# dev shells stay.
mkdir -p cache/quest/{tasks,dev-shell-env,dev-shell-drv,gate}
GITHUB_ACTIONS=true XDG_CACHE_HOME=$PWD/cache CHECK_QUEUE=1 bash sh/ci.sh "$parent" --query >/dev/null 2>&1
[[ -d cache/quest/tasks ]]
rm quest.calls
GITHUB_ACTIONS=true XDG_CACHE_HOME=$PWD/cache CHECK_QUEUE=1 bash sh/ci.sh "$parent" >/dev/null 2>&1
expect "test ${q% --no-local-cache} --json
test ${q% --no-local-cache} --only rs"
[[ "$(LC_ALL=C ls cache/quest)" == $'dev-shell-drv\ndev-shell-env\ngate' ]]
rm -r cache
# The queue's CHECK_MODULES keeps only the affected tasks it names, and runs
# nothing when it names none of them.
PICKED='{"include":[{"task":"wasm-fixture","tier":"pr"},{"task":"format","tier":"pr"},{"task":"rs","tier":"pr"}]}' CHECK_QUEUE=1 CHECK_MODULES='rs wasm-fixture' bash sh/ci.sh "$parent" >/dev/null 2>&1
expect "test $q --json
test $q --only wasm-fixture --only rs"
PICKED='{"include":[{"task":"format","tier":"pr"}]}' CHECK_QUEUE=1 CHECK_MODULES='rs wasm-fixture' bash sh/ci.sh "$parent" >/dev/null 2>&1
expect "test $q --json"

# A leading `-` leaves a task out, as the x86_64 job does the one aarch64 runs.
PICKED='{"include":[{"task":"prove-bytes","tier":"pr"},{"task":"rs","tier":"pr"}]}' CHECK_QUEUE=1 CHECK_MODULES=-prove-bytes bash sh/ci.sh "$parent" >/dev/null 2>&1
expect "test $q --json
test $q --only rs"
PICKED='{"include":[{"task":"prove-bytes","tier":"pr"}]}' CHECK_QUEUE=1 CHECK_MODULES=-prove-bytes bash sh/ci.sh "$parent" >/dev/null 2>&1
expect "test $q --json"
CHECK_MODULES=-prove-bytes bash sh/ci.sh --all >/dev/null 2>&1
expect "test --tier nightly --all --no-cache --skip prove-bytes"
# It leaves out a named task too, and leaving out every one runs nothing.
for base in "$parent" --all; do
    CHECK_MODULES='rs prove-bytes -prove-bytes' bash sh/ci.sh "$base" >/dev/null 2>&1
    if [[ "$base" == --all ]]; then
        expect "test --tier nightly --all --no-cache --only rs"
    else
        expect "test --tier nightly --base $parent --only rs"
    fi
    CHECK_MODULES='prove-bytes -prove-bytes' bash sh/ci.sh "$base" >/dev/null 2>&1
    [[ ! -e quest.calls ]]
done
out=$(CHECK_MODULES=-prove-byte bash sh/ci.sh "$parent" 2>&1) && exit 1
[[ "$out" == *"'prove-byte', which is no quest.toml task"* && ! -e quest.calls ]]

# Adding a file under rind/src/{low,mid,high}/ owes admin/test-scope's check,
# in the queue too.
mkdir -p rind/src/mid
touch rind/src/mid/new.rs
CHECK_QUEUE=1 bash sh/ci.sh "$parent" >/dev/null 2>&1
expect "test $q --json
test $q --only rs --only scope"
rm -r rind

# Local --all takes every task and reuses no pass.
bash sh/ci.sh --all >/dev/null 2>&1
expect "test --tier nightly --all --no-cache"

# Nothing affected runs nothing.
PICKED='{"include":[{"task":"cross","tier":"nightly"}]}' bash sh/ci.sh "$(git rev-parse HEAD)" >/dev/null 2>&1
expect "test --tier nightly --base $(git rev-parse HEAD) --json"

# A task ignores the CHECK_MODULES that picked it, as the merge queue's
# aarch64 job sets.
out=$(CHECK_MODULES=rs ALLOW_HOST_TOOLCHAIN=1 bash sh/dispatch.sh task nostep 2>&1) && exit 1
[[ "$out" == *"has no step for nostep"* ]] || {
    printf 'expected a missing step, got:\n%s\n' "$out" >&2
    exit 1
}

# The heartbeat and panic-guard ratchets compare with the diff's base, or
# with the one quest changed finds where a run over every task has none.
for script in lean-modules panic-guard; do
    echo "import sys; print('$script', *sys.argv[1:])" >"admin/$script"
done
for run in "task ledger-ratchet" "check --all"; do
    for base in "" "$(git rev-parse HEAD)"; do
        [[ "$run" == task* || -z "$base" ]] || continue
        # shellcheck disable=SC2086 # An action and its argument.
        out=$(QUEST_BASE=$base CHECK_MODULES=ledger-ratchet ALLOW_HOST_TOOLCHAIN=1 bash sh/dispatch.sh $run 2>&1)
        [[ "$out" == *"lean-modules --heartbeat-base ${base:-$parent}"* && "$out" == *"panic-guard ratchet ${base:-$parent}"* ]] || {
            printf 'expected a ratchet against %s, got:\n%s\n' "${base:-$parent}" "$out" >&2
            exit 1
        }
    done
done

# On a fresh checkout, let mbx link target before a proof or fixture build can
# create a plain directory there.
cat >bin/cargo <<'EOF'
#!/usr/bin/env bash
if [[ "$*" == 'check -p rind --bins --locked' ]]; then
    ln -s "$PWD/build" target
else
    [[ -L target && "$*" == *'--target-dir target' ]] && touch fixture-ran
fi
EOF
cat >sh/subshell.sh <<'EOF'
#!/usr/bin/env bash
[[ -L target && "$*" == 'ct-vartime -- admin/prove drop-listings --check' ]] && touch proof-ran
EOF
cat >admin/linked-aead <<'EOF'
#!/usr/bin/env bash
[[ -L target ]] && touch linked-ran
EOF
chmod +x bin/cargo sh/subshell.sh admin/linked-aead
mkdir build
for task in drop-listings drop-listings-full; do
    (unset CARGO_TARGET_DIR && ALLOW_HOST_TOOLCHAIN=1 bash sh/dispatch.sh task "$task")
    rm proof-ran target
done
(unset CARGO_TARGET_DIR && ALLOW_HOST_TOOLCHAIN=1 bash sh/dispatch.sh task fixtures)
rm fixture-ran linked-ran target

# A task script is isolated in the affected map. Editing bench must not rerun
# the Rust or ABI tasks, which only read their own script plus shared helpers.
printf '%s\n' sh/tasks/bench.sh >changed
if python3 sh/affected.py changed rs abi-check | grep -q .; then
    echo "editing sh/tasks/bench.sh unexpectedly reaches rs or abi-check" >&2
    exit 1
fi
rm changed

# A misspelled internal role must fail even when a published crate matches.
cat >bin/cargo <<'EOF'
#!/usr/bin/env bash
cat "$(dirname "$0")/../metadata.json"
EOF
chmod +x bin/cargo
cat >metadata.json <<'JSON'
{"packages":[
  {"name":"core","publish":null,"metadata":{"rind":{"role":"core"}}},
  {"name":"helper","publish":[],"metadata":{"rind":{"role":"interal"}}}
]}
JSON
if out=$("$root/sh/crates.sh" 2>&1) || [[ "$out" != *helper* ]]; then
    printf 'expected an invalid role error naming helper, got:\n%s\n' "$out" >&2
    exit 1
fi

# sh/cargo-publish.sh accepts crates.io whether implicit or explicitly named.
cat >metadata.json <<'JSON'
{"packages":[
  {"name":"core","publish":null,"metadata":{"rind":{"role":"core"}}},
  {"name":"rind-wrapper","publish":["crates-io"],"metadata":{"rind":{"role":"adapter"}}}
]}
JSON
if ! out=$("$root/sh/crates.sh" 2>&1) || [[ "$out" != "-p core -p rind-wrapper" ]]; then
    printf 'expected both crates.io packages, got:\n%s\n' "$out" >&2
    exit 1
fi
if ! out=$("$root/sh/adapter-versions.sh" --list) || [[ "$out" != "rind-wrapper" ]]; then
    printf 'expected the explicitly published adapter, got:\n%s\n' "$out" >&2
    exit 1
fi
# Native jq on Windows writes CRLF unless asked for binary output. Git
# Bash strips only the LF, leaving a CR in Cargo's final package name.
real_jq=$(command -v jq)
cat >bin/jq <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
case $1 in
    --binary | -[!-]*b* | -b*) exec "$REAL_JQ" "$@" ;;
    *) "$REAL_JQ" "$@" | while IFS= read -r line; do printf '%s\r\n' "$line"; done ;;
esac
EOF
chmod +x bin/jq
if ! out=$(REAL_JQ="$real_jq" "$root/sh/crates.sh" -- printf '<%s>') || [[ "$out" != "<-p><core><-p><rind-wrapper>" ]]; then
    printf 'unexpected Windows package arguments: %q\n' "$out" >&2
    exit 1
fi
rm bin/jq
# A valid role must not mask a typo that would skip all the adapters.
if out=$("$root/sh/crates.sh" core adapetr -- echo 2>&1) || [[ "$out" != *adapetr* ]]; then
    printf 'expected an unknown role to stop the command, got:\n%s\n' "$out" >&2
    exit 1
fi
# A misspelled exclusion must not silently run the command on every crate.
if out=$("$root/sh/crates.sh" --except rind-wrappr -- echo 2>&1) || [[ "$out" != *rind-wrappr* ]]; then
    printf 'expected an unknown crate to stop the command, got:\n%s\n' "$out" >&2
    exit 1
fi
if ! out=$("$root/sh/crates.sh" --except rind-wrapper -- echo) || [[ "$out" != "-p core" ]]; then
    printf 'expected just core after excluding the adapter, got:\n%s\n' "$out" >&2
    exit 1
fi
# An internal role must not hide a package that can be released.
jq '.packages[1].metadata.rind.role = "internal"' metadata.json >changed.json
mv changed.json metadata.json
if out=$("$root/sh/crates.sh" 2>&1) || [[ "$out" != *wrapper* ]]; then
    printf 'expected an invalid role error naming wrapper, got:\n%s\n' "$out" >&2
    exit 1
fi

cd "$root"
