#!/usr/bin/env bash
# Exercise the workflow's shell steps with synthetic Cargo, registry and signer.
set -euo pipefail

scripts=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
if [[ "${1:-}" != --isolated ]]; then
    fixture=$(mktemp -d)
    trap 'rm -rf -- "$fixture"' EXIT
    env -i PATH="$PATH" LC_ALL=C CARGO_HOME="$fixture/cargo-home" \
        GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_TERMINAL_PROMPT=0 \
        bash "$scripts/test-release-attestation.sh" --isolated "$fixture"
    exit
fi
export FIXTURE=$2
workflow="$scripts/../.github/workflows/release.yml"
attest_workflow="$scripts/../.github/workflows/crate-attest.yml"
cd "$FIXTURE"
mkdir sh bin registry packaged
cp "$scripts"/{release,cargo-publish,crate-subject,crate-provenance,provenance,attest-existing-crate}.sh sh/
# git-only is a crates.io package to Cargo that release-plz only tags, and
# tag-only one Cargo itself keeps off the registry.
cat >.release-plz.toml <<'TOML'
[workspace]
release_always = false

[[package]]
name = "git-only"
git_only = true
TOML
git init -q --template=
git add sh .release-plz.toml
git -c user.name=Test -c user.email=test@example.com commit -qm 'Release base' --no-gpg-sign
export BEFORE
BEFORE=$(git rev-parse HEAD)
git -c user.name=Test -c user.email=test@example.com commit -qm 'Release' --allow-empty --no-gpg-sign
export RELEASE_COMMIT
RELEASE_COMMIT=$(git rev-parse HEAD)
git -c user.name=Test -c user.email=test@example.com commit -qm 'Workflow checkout' --allow-empty --no-gpg-sign
export GITHUB_SHA
GITHUB_SHA=$(git rev-parse HEAD)
export PATH="$FIXTURE/bin:$PATH" GITHUB_TOKEN=synthetic-app
export GITHUB_REPOSITORY=fixture/repo GITHUB_SERVER_URL=https://github.com
export GITHUB_REF=refs/heads/main GITHUB_WORKFLOW_REF=fixture/repo/.github/workflows/release.yml@refs/heads/main
export GITHUB_REPOSITORY_ID=11 GITHUB_REPOSITORY_OWNER_ID=21 GITHUB_EVENT_NAME=workflow_dispatch
export GITHUB_RUN_ID=100 GITHUB_RUN_ATTEMPT=2 RUNNER_ENVIRONMENT=github-hosted
export RUNNER_TEMP="$FIXTURE/run" GITHUB_OUTPUT="$FIXTURE/output"
export CRATE_SUBJECTS="$RUNNER_TEMP/release-crates" CRATE_INDEX_DELAY=0

archive() {
    local name=$1 dirty=$2 commit=${3:-$RELEASE_COMMIT} digest
    mkdir -p "contents/$name-1.0.0"
    jq -nc --arg sha1 "$commit" --argjson dirty "$dirty" '{git: {$sha1, $dirty}}' \
        >"contents/$name-1.0.0/.cargo_vcs_info.json"
    tar -czf "registry/$name-1.0.0.crate" -C contents "$name-1.0.0"
    cp "registry/$name-1.0.0.crate" packaged/
    digest=$(sha256sum <"registry/$name-1.0.0.crate")
    jq -nc --arg name "$name" --arg cksum "${digest%% *}" '{$name, vers: "1.0.0", $cksum}' >"registry/$name"
}
for name in clean manual later-failure indexed-late wrong-digest missing substituted no-package path bypass; do
    archive "$name" false
done
archive dirty true
printf 'different bytes\n' >>registry/wrong-digest-1.0.0.crate
rm registry/missing
printf 'different bytes with the same source metadata\n' >contents/substituted-1.0.0/changed
tar -czf registry/substituted-1.0.0.crate -C contents substituted-1.0.0
sum=$(sha256sum <registry/substituted-1.0.0.crate)
jq -c --arg digest "${sum%% *}" '.cksum = $digest' registry/substituted >registry/substitution
mv registry/substitution registry/substituted

cat >bin/cargo <<'SCRIPT'
#!/usr/bin/env bash
set -euo pipefail
[[ "${GITHUB_TOKEN:-synthetic-app}" == synthetic-app && ! -v CARGO_REGISTRY_TOKEN && ! -v ACTIONS_ID_TOKEN_REQUEST_TOKEN ]]
case "$1" in
    metadata)
        jq -nc '{packages: ([("clean","manual","later-failure","indexed-late","wrong-digest","missing","dirty","substituted","no-package","no-archive","side","path","bypass","git-only") |
            {name: ., version: "1.0.0", publish: null}] + [{name: "tag-only", version: "1.0.0", publish: []}])}'
        ;;
    package | publish)
        command=$1
        name=''
        registry=''
        shift
        while (($#)); do
            case "$1" in
                --dry-run) exit 0 ;;
                --package) name=$2; shift ;;
                --registry) registry=$2; shift ;;
            esac
            shift
        done
        [[ "$registry" == crates-io && -n "$name" ]]
        if [[ "$command" == package ]]; then
            if [[ "$name" == no-package ]]; then
                echo 'error: injected package failure' >&2
                exit 1
            fi
            # Cargo reports success but leaves no archive to hash.
            [[ "$name" != no-archive ]] || exit 0
            mkdir -p "$CARGO_TARGET_DIR/package"
            cp "$FIXTURE/packaged/$name-1.0.0.crate" "$CARGO_TARGET_DIR/package/"
            exit 0
        fi
        case "$name" in
            manual) echo 'error: crate version `1.0.0` is already uploaded' >&2; exit 101 ;;
            later-failure) echo 'error: registry rejected a later publish' >&2; exit 101 ;;
            indexed-late) echo 'error: index check failed after upload' >&2; exit 101 ;;
        esac
        printf 'Uploading %s\n' "$name" >&2
        echo "$name" >>"$FIXTURE/cargo-success"
        ;;
    *) exit 1 ;;
esac
SCRIPT
cat >bin/release-plz <<'SCRIPT'
#!/usr/bin/env bash
set -euo pipefail
[[ "$2" == --git-token && "$3" == synthetic-app ]]
[[ "$1" != release-pr ]] || exit 0
[[ "$4" == --output && "$5" == json && $# == 5 ]]
# release-plz's report: every package it tagged, crates.io or Git-only. It
# prints nothing when it fails.
released=()
report() {
    jq -nc '{releases: [$ARGS.positional[] | {package_name: ., prs: [], tag: "\(.)-v1.0.0", version: "1.0.0"}]}' \
        --args "${released[@]}"
}
if [[ "$(git rev-parse HEAD)" != "$RELEASE_COMMIT" ]]; then report; exit 0; fi
cargo_publish() {
    "$CARGO" publish --color always --manifest-path Cargo.toml --package "$@"
}
publish_package() {
    local name=$1 status=0
    cargo_publish "$@" 2>"$FIXTURE/cargo-publish.log" || status=$?
    cat "$FIXTURE/cargo-publish.log" >&2
    if ((status == 101)) &&
        grep -Fq 'crate version `1.0.0` is already uploaded' "$FIXTURE/cargo-publish.log"; then
        return 0
    fi
    ((status == 0)) || return "$status"
    # release-plz inspects stderr in addition to checking Cargo's exit code.
    if grep -q 'error:' "$FIXTURE/cargo-publish.log"; then return 101; fi
    grep -q Uploading "$FIXTURE/cargo-publish.log"
    tag "$name"
}
tag() {
    echo "$1" >>"$FIXTURE/tagged"
    released+=("$1")
}
case "$ATTEMPT" in
    noop) ;;
    # A release-plz that ignores CARGO and runs Cargo from PATH.
    path) CARGO=cargo publish_package path ;;
    # One that runs Cargo by an absolute path, past both wrappers.
    bypass)
        publish_package clean
        CARGO="$FIXTURE/bin/cargo" publish_package bypass --registry crates-io
        ;;
    git-only)
        publish_package clean
        tag git-only
        tag tag-only
        ;;
    no-report)
        publish_package clean
        exit 0
        ;;
    bad-report)
        publish_package clean
        echo 'Published clean'
        report
        exit 0
        ;;
    stranger)
        publish_package clean
        tag stranger
        ;;
    partial)
        cargo_publish manual --dry-run
        publish_package clean
        publish_package later-failure
        ;;
    mixed)
        publish_package clean
        publish_package wrong-digest
        ;;
    *) publish_package "$ATTEMPT" ;;
esac
report
SCRIPT
cat >bin/curl <<'SCRIPT'
#!/usr/bin/env bash
set -euo pipefail
[[ "${GITHUB_TOKEN:-synthetic-app}" == synthetic-app && ! -v GH_TOKEN && ! -v ACTIONS_RUNTIME_TOKEN ]]
case "${*: -1}" in
    https://index.crates.io/*)
        [[ " $* " == *" --max-time "* ]]
        entry="$FIXTURE/registry/$(basename "${!#}")"
        # An index that lags the upload serves no entry for its first polls.
        if [[ -s "$entry.lag" ]]; then
            lag=$(<"$entry.lag")
            if ((lag > 0)); then echo $((lag - 1)) >"$entry.lag"; exit 22; fi
        fi
        cat "$entry"
        ;;
    https://static.crates.io/crates/*)
        [[ "${*: -3:1}" == --output && " $* " == *" --max-time "* ]]
        cp "$FIXTURE/registry/$(basename "${!#}")" "${*: -2:1}"
        ;;
    *) exit 2 ;;
esac
SCRIPT
cat >bin/nix <<'SCRIPT'
#!/usr/bin/env bash
set -euo pipefail
[[ "$1" == develop && "$2" == --command ]]
shift 2
exec "$@"
SCRIPT
cat >bin/just <<'SCRIPT'
#!/usr/bin/env bash
set -euo pipefail
[[ "$1" == release ]]
exec sh/release.sh "$2"
SCRIPT
chmod +x bin/*

run_step() {
    yq -er ".jobs.release.steps[] | select(.name == \"$1\") | .run" "$workflow" >"$FIXTURE/step.sh"
    bash -eo pipefail "$FIXTURE/step.sh"
}
run_attest_step() {
    yq -er ".jobs.attest.steps[] | select(.name == \"$1\") | .run" "$attest_workflow" >"$FIXTURE/step.sh"
    bash -eo pipefail "$FIXTURE/step.sh"
}

# Check the workflow routes earlier subjects to the signer after failure, and
# that neither the failed publish nor a failed signer is made nonfatal.
steps=$(yq -o=json '.jobs.release.steps' "$workflow")
jq -e '
    any(.[]; .id == "crate-subjects" and
        (.if | contains("steps.publish.outcome") and contains("failure") and contains("!cancelled()"))) and
    any(.[]; .id == "publish" and .["continue-on-error"] != true) and
    any(.[]; .name == "Attest published crates" and .["continue-on-error"] != true and
        (.if | contains("steps.crate-subjects.outputs.present") and contains("!cancelled()")) and
        (.with["subject-path"] == "${{ runner.temp }}/release-crates/*.crate")) and
    any(.[]; .name == "Fail on missing crate attestations" and .["continue-on-error"] != true and
        (.if | contains("steps.publish.outcome") and contains("failure") and contains("!cancelled()")))
' <<<"$steps" >/dev/null
# A failed crate attestation fails `release`, so no job below it may wait on
# the implicit success() of every ancestor.
yq -o=json '.jobs | to_entries | map(select(.value.needs != null and .key != "release"))' "$workflow" |
    jq -e 'all(.[]; .value.if | type == "string" and contains("!cancelled()"))' >/dev/null

# Release signs only build provenance for what its run published, and the
# attest workflow signs only the registry predicate, from main's environment.
yq -o=json . "$workflow" | jq -e '
    [.. | objects | select(has("predicate-type")) | .["predicate-type"]] | unique ==
        ["https://slsa.dev/provenance/v1"]' >/dev/null
yq -o=json '.' "$attest_workflow" | jq -e '
    (.on | keys) == ["workflow_dispatch"] and (.jobs | keys) == ["attest"] and
    .jobs.attest.environment == "publish" and
    any(.jobs.attest.steps[]; .with["fetch-depth"] == 0) and
    (.jobs.attest.if | contains("github.ref == \u0027refs/heads/main\u0027")) and
    ([.. | objects | select(has("predicate-type")) | .["predicate-type"]] ==
        ["https://github.com/kixel-ai/rind/attestations/crates-io-archive/v1"]) and
    any(.jobs.attest.steps[]; .name == "Attest the verified registry archive" and
        .with["subject-path"] == "${{ runner.temp }}/crates/*.crate")' >/dev/null

simulate_release() {
    local publish_status=0 attest_status=0 missing_status=0
    mkdir -p "$RUNNER_TEMP"
    : >"$GITHUB_OUTPUT"
    run_step Release || publish_status=$?
    [[ "$(git rev-parse HEAD)" == "$GITHUB_SHA" ]] || return
    run_step 'Describe staged crate builds' || return
    if grep -qx present=true "$GITHUB_OUTPUT"; then
        printf '%s\n' "$CRATE_SUBJECTS"/*.crate >"$FIXTURE/signer-input"
        attest_status=${SIGNER_EXIT:-0}
    fi
    run_step 'Fail on missing crate attestations' >"$FIXTURE/fail-step.log" || missing_status=$?
    echo "$missing_status" >"$FIXTURE/missing-status"
    ((publish_status == 0)) || return "$publish_status"
    ((attest_status == 0)) || return "$attest_status"
    return "$missing_status"
}

status=0
ATTEMPT=partial simulate_release 2>partial.log || status=$?
[[ "$status" == 101 ]]
grep -Fq 'registry rejected a later publish' partial.log
# release-plz reports nothing after failing, so the job also fails on the
# uploads it cannot reconcile, after attesting the verified subject.
[[ "$(cat missing-status)" == 1 ]]
grep -Fq "release-plz release failed at $RELEASE_COMMIT" fail-step.log
grep -Fxq '  later-failure@1.0.0' fail-step.log
# clean's archive is staged and attested, so it is not listed to check.
if grep -Fxq '  clean@1.0.0' fail-step.log; then exit 1; fi
[[ "$(cat signer-input)" == "$CRATE_SUBJECTS/clean-1.0.0.crate" ]]
[[ "$(cat cargo-success)" == clean ]]
if grep -qx completed=true "$GITHUB_OUTPUT"; then exit 1; fi
cmp registry/clean-1.0.0.crate "$CRATE_SUBJECTS/clean-1.0.0.crate"
jq -e --arg run "$GITHUB_SHA" --arg commit "$RELEASE_COMMIT" '
    .buildDefinition.resolvedDependencies |
    [.[].digest.gitCommit] == [$run, $commit]' "$RUNNER_TEMP/crate-provenance.json" >/dev/null
jq -e --arg commit "$RELEASE_COMMIT" '.buildDefinition.externalParameters.crateSources ==
    {"clean-1.0.0.crate": $commit}' "$RUNNER_TEMP/crate-provenance.json" >/dev/null

for attempt in noop manual indexed-late wrong-digest missing dirty substituted no-package no-archive; do
    rm -r -- "$RUNNER_TEMP"
    rm -f -- signer-input tagged
    status=0
    ATTEMPT="$attempt" simulate_release 2>"$attempt.log" || status=$?
    case "$attempt" in
        noop | manual) [[ "$status" == 0 && ! -e tagged ]] ;;
        indexed-late) [[ "$status" == 101 && ! -e tagged ]] ;;
        # Without the packaged digest the wrapper refuses to upload at all.
        no-package | no-archive)
            [[ "$status" == 1 && ! -e tagged ]]
            if grep -qx "$attempt" cargo-success; then exit 1; fi
            if grep -qx completed=true "$GITHUB_OUTPUT"; then exit 1; fi
            grep -Fq "could not hash the package for $attempt@1.0.0" "$attempt.log"
            ;;
        *)
            [[ "$status" == 1 && "$(cat tagged)" == "$attempt" ]]
            grep -qx completed=true "$GITHUB_OUTPUT"
            grep -Fq "could not prepare its attestation" "$attempt.log"
            ;;
    esac
    [[ ! -e signer-input && ! -s "$RUNNER_TEMP/crate-provenance.json" ]]
done

rm -r -- "$RUNNER_TEMP"
rm -f -- tagged
status=0
ATTEMPT=mixed simulate_release >mixed.log 2>&1 || status=$?
[[ "$status" == 1 && "$(cat tagged)" == $'clean\nwrong-digest' ]]
[[ "$(cat signer-input)" == "$CRATE_SUBJECTS/clean-1.0.0.crate" ]]
grep -qx completed=true "$GITHUB_OUTPUT"
grep -Fq 'lack verified attestation subjects' fail-step.log

# release-plz's report is reconciled against the staged archives. The
# controls pass: Cargo run from PATH still reaches the wrapper, and Git-only
# releases need no crates.io archive. Every other run attests the verified
# clean crate and then fails.
for attempt in path git-only bypass no-report bad-report stranger; do
    rm -r -- "$RUNNER_TEMP"
    rm -f -- signer-input tagged cargo-success
    status=0
    ATTEMPT="$attempt" simulate_release 2>"$attempt.log" || status=$?
    grep -qx completed=true "$GITHUB_OUTPUT"
    case "$attempt" in
        path)
            [[ "$status" == 0 && "$(cat signer-input)" == "$CRATE_SUBJECTS/path-1.0.0.crate" ]]
            cmp registry/path-1.0.0.crate "$CRATE_SUBJECTS/path-1.0.0.crate"
            ;;
        git-only)
            [[ "$status" == 0 && "$(cat tagged)" == $'clean\ngit-only\ntag-only' ]]
            [[ "$(cat signer-input)" == "$CRATE_SUBJECTS/clean-1.0.0.crate" ]]
            ;;
        *)
            [[ "$status" == 1 && "$(cat signer-input)" == "$CRATE_SUBJECTS/clean-1.0.0.crate" ]]
            grep -Fq 'lack verified attestation subjects' "$FIXTURE/fail-step.log"
            ;;
    esac
    case "$attempt" in
        path | git-only)
            [[ -z "$(find "$CRATE_SUBJECTS" -name '.missing.*')" ]]
            ;;
        bypass)
            # The upload happened without the wrapper, so only the report
            # reveals it.
            [[ "$(cat cargo-success)" == $'clean\nbypass' && ! -e "$CRATE_SUBJECTS/bypass-1.0.0.crate" ]]
            grep -Fq "release-plz reported publishing bypass@1.0.0 at $RELEASE_COMMIT, but sh/cargo-publish.sh staged no verified archive" fail-step.log
            ;;
        no-report | bad-report) grep -Fq 'gave no parseable --output json report' fail-step.log ;;
        stranger) grep -Fq 'reported releasing stranger@1.0.0' fail-step.log ;;
    esac
done

# A .release-plz.toml that does not parse leaves the Git-only set unknown,
# so the release cannot be reconciled rather than reading as no overrides.
rm -r -- "$RUNNER_TEMP"
rm -f -- signer-input
echo 'not toml [' >.release-plz.toml
status=0
ATTEMPT=clean simulate_release 2>bad-config.log || status=$?
git checkout --quiet -- .release-plz.toml
[[ "$status" == 1 && "$(cat signer-input)" == "$CRATE_SUBJECTS/clean-1.0.0.crate" ]]
grep -Fq "could not list the crates.io packages of $RELEASE_COMMIT" fail-step.log

# Cargo can exit 0 before the index shows the upload. The publisher polls
# the index for a bounded time instead of leaving the crate unattested.
rm -r -- "$RUNNER_TEMP"
rm -f -- signer-input
echo 2 >registry/clean.lag
ATTEMPT=clean simulate_release
[[ "$(cat registry/clean.lag)" == 0 && "$(cat signer-input)" == "$CRATE_SUBJECTS/clean-1.0.0.crate" ]]
rm registry/clean.lag

rm -r -- "$RUNNER_TEMP"
status=0
ATTEMPT=clean SIGNER_EXIT=1 simulate_release || status=$?
[[ "$status" == 1 && -f signer-input ]]
grep -qx completed=true "$GITHUB_OUTPUT"

# The recovery path checks the immutable registry digest and describes the
# current verification attempt, even when the earlier upload exited nonzero.
export CRATE=indexed-late@1.0.0
unset GITHUB_TOKEN
rm -f cargo-success
run_attest_step 'Verify the published crate'
[[ ! -e cargo-success ]]
cmp registry/indexed-late-1.0.0.crate "$RUNNER_TEMP/crates/indexed-late-1.0.0.crate"
jq -e --arg run 'https://github.com/fixture/repo/actions/runs/100/attempts/2' \
    --arg sha "$(jq -r .cksum registry/indexed-late)" '
    . == {crate: "indexed-late@1.0.0", registry: "https://crates.io",
        digest: {sha256: $sha}, verificationRun: $run}' "$RUNNER_TEMP/crate-verification.json" >/dev/null
if CRATE=wrong-digest@1.0.0 run_attest_step 'Verify the published crate' 2>/dev/null; then exit 1; fi
if CRATE=unknown@1.0.0 run_attest_step 'Verify the published crate' 2>/dev/null; then exit 1; fi

# The recovery path vouches only for archives built from main's first-parent
# history, not from a branch merely merged into it.
ident=(-c user.name=Test -c user.email=test@example.com)
side=$(git "${ident[@]}" commit-tree 'HEAD^{tree}' -p "$BEFORE" -m 'Side branch')
git update-ref HEAD "$(git "${ident[@]}" commit-tree 'HEAD^{tree}' -p HEAD -p "$side" -m 'Merge side branch')"
git merge-base --is-ancestor "$side" HEAD
archive side false "$side"
if CRATE=side@1.0.0 run_attest_step 'Verify the published crate' 2>side.log; then exit 1; fi
grep -Fq "built from $side, which is not on main's first-parent history" side.log
[[ ! -e "$RUNNER_TEMP/crates/side-1.0.0.crate" ]]
CRATE=indexed-late@1.0.0 run_attest_step 'Verify the published crate'
