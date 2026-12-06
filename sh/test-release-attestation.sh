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
cd "$FIXTURE"
mkdir sh bin registry packaged
cp "$scripts"/{release,cargo-publish,crate-subject,crate-provenance,provenance,attest-existing-crate}.sh sh/
git init -q --template=
git add sh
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
export CRATE_SUBJECTS="$RUNNER_TEMP/release-crates"

archive() {
    local name=$1 dirty=$2 sha1=${3:-$RELEASE_COMMIT} digest
    mkdir -p "contents/$name-1.0.0"
    jq -nc --arg sha1 "$sha1" --argjson dirty "$dirty" '{git: {$sha1, $dirty}}' \
        >"contents/$name-1.0.0/.cargo_vcs_info.json"
    tar -czf "registry/$name-1.0.0.crate" -C contents "$name-1.0.0"
    cp "registry/$name-1.0.0.crate" packaged/
    digest=$(sha256sum <"registry/$name-1.0.0.crate")
    jq -nc --arg name "$name" --arg cksum "${digest%% *}" '{$name, vers: "1.0.0", $cksum}' >"registry/$name"
    mkdir -p registry/api
    jq -nc --arg repository "$GITHUB_REPOSITORY" --arg sha "$GITHUB_SHA" \
        '{version: {trustpub_data: {provider: "github", $repository, run_id: "99", $sha}}}' >"registry/api/$name"
}
for name in clean manual later-failure indexed-late wrong-digest missing substituted no-package hand early foreign; do
    archive "$name" false
done
# Uploaded by hand, which crates.io records without trusted publishing.
jq -c '.version.trustpub_data = null' registry/api/hand >registry/api/hand.new
mv registry/api/hand.new registry/api/hand
# Uploaded by trusted publishing from another repository.
jq -c '.version.trustpub_data.repository = "other/repo"' registry/api/foreign >registry/api/foreign.new
mv registry/api/foreign.new registry/api/foreign
# Uploaded by a run that started before the archive's commit.
jq -c --arg sha "$BEFORE" '.version.trustpub_data.sha = $sha' registry/api/early >registry/api/early.new
mv registry/api/early.new registry/api/early
archive dirty true
# Packaged from a commit that never reached main.
side=$(git -c user.name=Test -c user.email=test@example.com commit-tree -p "$BEFORE" -m 'Side branch' "$BEFORE^{tree}")
archive off-main false "$side"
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
        jq -nc '{packages: [("clean","manual","later-failure","indexed-late","wrong-digest","missing","dirty","substituted","no-package","off-main","hand","early","foreign") |
            {name: ., version: "1.0.0", publish: null}]}'
        ;;
    package | publish)
        command=$1
        name=''
        manifest=''
        registry=''
        shift
        while (($#)); do
            case "$1" in
                --dry-run) exit 0 ;;
                --package) name=$2; shift ;;
                --manifest-path) manifest=$2; shift ;;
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
            mkdir -p "$CARGO_TARGET_DIR/package"
            # A rebuild packs from a checkout of the archive's commit.
            if [[ "$manifest" != Cargo.toml ]]; then
                git -C "$(dirname "$manifest")" rev-parse HEAD >"$FIXTURE/rebuilt-at"
            fi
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
[[ "$(git rev-parse HEAD)" == "$RELEASE_COMMIT" ]] || exit 0
cargo_publish() {
    "$CARGO" publish --color always --manifest-path Cargo.toml --package "$@"
}
publish_package() {
    local name=$1 status=0
    cargo_publish "$name" 2>"$FIXTURE/cargo-publish.log" || status=$?
    cat "$FIXTURE/cargo-publish.log" >&2
    if ((status == 101)) &&
        grep -Fq 'crate version `1.0.0` is already uploaded' "$FIXTURE/cargo-publish.log"; then
        return 0
    fi
    ((status == 0)) || return "$status"
    # release-plz inspects stderr in addition to checking Cargo's exit code.
    if grep -q 'error:' "$FIXTURE/cargo-publish.log"; then return 101; fi
    grep -q Uploading "$FIXTURE/cargo-publish.log"
    echo "$name" >>"$FIXTURE/tagged"
}
case "$ATTEMPT" in
    noop) ;;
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
SCRIPT
cat >bin/curl <<'SCRIPT'
#!/usr/bin/env bash
set -euo pipefail
[[ "${GITHUB_TOKEN:-synthetic-app}" == synthetic-app && ! -v GH_TOKEN && ! -v ACTIONS_RUNTIME_TOKEN ]]
case "${*: -1}" in
    https://crates.io/api/v1/crates/*)
        [[ "${*: -3:1}" == --user-agent ]]
        name=${!#%/*}
        cat "$FIXTURE/registry/api/${name##*/}"
        ;;
    https://index.crates.io/*)
        cat "$FIXTURE/registry/$(basename "${!#}")"
        ;;
    https://static.crates.io/crates/*)
        [[ "${*: -3:1}" == --output ]]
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
        (.if | contains("steps.publish.outcome") and contains("failure") and contains("!cancelled()"))) and
    any(.[]; .id == "crate-subjects" and (.if | contains("steps.rebuild.outcome == \u0027success\u0027"))) and
    ([.[].name] | index("Rebuild a published crate") < index("Describe staged crate builds")) and
    all(.[]; .uses == null or (.uses | startswith("actions/attest@") | not) or
        .with["predicate-type"] == null or .with["predicate-type"] == "https://slsa.dev/provenance/v1")
' <<<"$steps" >/dev/null
# A failed crate attestation fails `release`, so no later job may wait on the
# implicit success() of every ancestor.
yq -o=json '.jobs | to_entries | map(select(.value.needs != null))' "$workflow" |
    jq -e 'all(.[]; .value.if | type == "string" and contains("!cancelled()"))' >/dev/null

yq -r '.["run-name"]' "$workflow" | grep -Fq "Attest existing crate"
yq -r '.concurrency.group' "$workflow" | grep -Fq "format('attest-only-{0}', github.run_id)"
site_workflow="$scripts/../.github/workflows/site-deploy.yml"
yq -r '.jobs.deploy.if' "$site_workflow" |
    grep -Fq "github.event.workflow_run.display_title != 'Attest existing crate'"
yq -e '(has("concurrency") | not) and .jobs.deploy.concurrency.group == "site-deploy"' "$site_workflow" >/dev/null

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
    run_step 'Fail on missing crate attestations' || missing_status=$?
    ((publish_status == 0)) || return "$publish_status"
    ((attest_status == 0)) || return "$attest_status"
    return "$missing_status"
}

status=0
ATTEMPT=partial simulate_release 2>partial.log || status=$?
[[ "$status" == 101 ]]
grep -Fq 'registry rejected a later publish' partial.log
[[ "$(cat signer-input)" == "$CRATE_SUBJECTS/clean-1.0.0.crate" ]]
[[ "$(cat cargo-success)" == clean ]]
if grep -qx completed=true "$GITHUB_OUTPUT"; then exit 1; fi
cmp registry/clean-1.0.0.crate "$CRATE_SUBJECTS/clean-1.0.0.crate"
jq -e --arg run "$GITHUB_SHA" --arg commit "$RELEASE_COMMIT" '
    .buildDefinition.resolvedDependencies |
    [.[].digest.gitCommit] == [$run, $commit]' "$RUNNER_TEMP/crate-provenance.json" >/dev/null
jq -e --arg commit "$RELEASE_COMMIT" '.buildDefinition.externalParameters.crateSources ==
    {"clean-1.0.0.crate": $commit}' "$RUNNER_TEMP/crate-provenance.json" >/dev/null

for attempt in noop manual indexed-late wrong-digest missing dirty substituted no-package; do
    rm -r -- "$RUNNER_TEMP"
    rm -f -- signer-input tagged
    status=0
    ATTEMPT="$attempt" simulate_release 2>"$attempt.log" || status=$?
    case "$attempt" in
        noop | manual) [[ "$status" == 0 && ! -e tagged ]] ;;
        indexed-late) [[ "$status" == 101 && ! -e tagged ]] ;;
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
grep -Fq 'lack verified attestation subjects' mixed.log

rm -r -- "$RUNNER_TEMP"
status=0
ATTEMPT=clean SIGNER_EXIT=1 simulate_release || status=$?
[[ "$status" == 1 && -f signer-input ]]
grep -qx completed=true "$GITHUB_OUTPUT"

# A dispatch rebuilds a crate whose upload went unsigned and signs the registry
# archive with the same provenance only when the rebuild reproduces it.
export CRATE=indexed-late@1.0.0 BEFORE=
unset GITHUB_TOKEN
rm -f cargo-success
rm -rf -- "$RUNNER_TEMP"
run_step 'Rebuild a published crate'
[[ ! -e cargo-success && "$(cat rebuilt-at)" == "$RELEASE_COMMIT" ]]
cmp registry/indexed-late-1.0.0.crate "$CRATE_SUBJECTS/indexed-late-1.0.0.crate"
run_step 'Describe staged crate builds'
jq -e --arg commit "$RELEASE_COMMIT" '.buildDefinition.externalParameters.crateSources ==
    {"indexed-late-1.0.0.crate": $commit}' "$RUNNER_TEMP/crate-provenance.json" >/dev/null
[[ "$(git worktree list | wc -l)" == 1 ]]
# A hand-packed archive, a byte-identical hand upload, one another
# repository published, an upload by a run
# that predates the archive's commit, one built from a dirty tree or off main,
# a digest the index disagrees with, a crate outside the workspace, and a
# release range are refused, and nothing is staged.
for crate in substituted hand foreign early dirty off-main wrong-digest unknown; do
    rm -rf -- "$RUNNER_TEMP"
    rm -f -- rebuilt-at
    if CRATE=$crate@1.0.0 run_step 'Rebuild a published crate' 2>"rebuild-$crate.log"; then exit 1; fi
    [[ ! -e "$CRATE_SUBJECTS/$crate-1.0.0.crate" ]]
done
grep -Fq 'does not reproduce the crates.io archive' rebuild-substituted.log
grep -Fq 'dirty, or mismatched VCS metadata' rebuild-dirty.log
grep -Fq 'which is not on main' rebuild-off-main.log
grep -Fq "does not record that fixture/repo's workflow published" rebuild-hand.log
grep -Fq "is not in the publishing run's commit" rebuild-early.log
grep -Fq "does not record that fixture/repo's workflow published" rebuild-foreign.log
[[ ! -e rebuilt-at && "$(git worktree list | wc -l)" == 1 ]]
if BEFORE=abc run_step 'Rebuild a published crate' >/dev/null; then exit 1; fi
