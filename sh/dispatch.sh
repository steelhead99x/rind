#!/usr/bin/env bash
# Run `just check`, `just fix`, or `just ci` over one resolved branch diff.
# check, the local loop before a push, runs only the Rust tests and the
# repository lints that take a second. ci over a diff, the run before opening
# or updating a PR, runs check's modules, adding the Rust targets' other builds
# and docs, the browser build for changes to the wasm fixture, and the modules
# marked `pr` below. CHECK_QUEUE=1 leaves the `pr` ones out, for the merge
# queue. `ci --all`, check.yml's nightly run, runs every module over the whole
# tree.
# check and ci run CHECK_JOBS lanes of modules at once (default 3); 1 runs
# them in order and streams their output. CHECK_MODULES limits the selection to
# the modules it names, or skips those named with a leading `-`; ci's may name
# any module, in the gate or not.
# CHECK_FAIL_FAST=1 stops every lane at the first failed module, for the merge
# queue, which ejects a failing group either way and gains nothing from the
# rest.
# CHECK_TIMES=FILE also writes each module's wall seconds, CPU milliseconds,
# and name there, one per line, ending with the whole run's.
# `--query` prints the selection before CI installs its toolchain and caches.
set -euo pipefail

usage="usage: sh/dispatch.sh check|fix|ci [BASE|--all] [--query]"
action=${1:?$usage}
base=${2:-}
query=${3:-}
if [[ $# -gt 3 || (-n "$query" && "$query" != --query) ]]; then
    echo "$usage" >&2
    exit 2
fi
case "$action" in
    check | fix | ci) ;;
    *)
        echo "$usage" >&2
        exit 2
        ;;
esac

# A host toolchain may differ from CI's pinned one. This flake's dev shell sets
# IN_RIND_DEV_SHELL.
if [[ -z "$query" && -z "${IN_RIND_DEV_SHELL:-}" && -z "${ALLOW_HOST_TOOLCHAIN:-}" ]]; then
    echo "error: run inside the Nix dev shell ('nix develop' or direnv) so tools match CI" >&2
    echo "       or set ALLOW_HOST_TOOLCHAIN=1 to use the host toolchain anyway" >&2
    exit 1
fi

cd "$(git rev-parse --show-toplevel)"

# Inside the dev shell, Cargo can still run a host's rustup rustfmt and clippy
# from $CARGO_HOME/bin; sh/toolchain.sh stops before any check runs with them.
if [[ -z "$query" && -n "${IN_RIND_DEV_SHELL:-}" && -z "${ALLOW_HOST_TOOLCHAIN:-}" ]]; then
    sh/toolchain.sh
fi

changed=$(mktemp)
trap 'rm -f "$changed"' EXIT

all=
if [[ "$base" == --all ]]; then
    all=1
else
    # Resolved once, since the deletions below need it too.
    merge_base=$(sh/changed.sh --merge-base "$base")
    sh/changed.sh "$merge_base" >"$changed"

    # These files hold the map and the recipes that call it, and match no
    # module, so a change to them would otherwise validate none of it.
    if grep -qE '^(justfile|sh/(dispatch|changed|select|backends)\.sh)$' "$changed"; then
        echo "$action: root orchestration changed; running everything." >&2
        all=1
    fi
fi

# The impact map: each module registers once, in the order its lane starts, so
# the slowest come first. A module is in scope when a changed path matches its
# pattern; an empty pattern is a repository-wide lint that runs on every diff.
# After the pattern:
#   tools='...'        The commands it needs, for check and fix. A module
#                      missing one is skipped locally, so an incomplete
#                      toolchain checks less; under CI_STRICT (CI) it is an
#                      error, up front, because there a skip is
#                      indistinguishable from a pass.
#   check-tools='...'  More commands only its check needs.
#   compiles           Its check builds Rust in target/, so CI restores the
#                      Rust build cache when one is selected.
#   lane=NAME          Modules that share mutable state run in one lane, in
#                      module order; every other module is a lane of its own,
#                      and lanes run concurrently. Cargo's build directory
#                      lock already serializes builds sharing a target.
#   check              `just check` runs it too, as do the merge queue and
#                      `just ci` over a diff.
#   pr                 `just ci` over a diff runs it too, but not the merge
#                      queue, where it would cost every group minutes to
#                      catch only a break two PRs make together, which
#                      check.yml's nightly run catches. A module marked
#                      neither `check` nor `pr` runs only there.
#   fix                `just fix` runs it too.
declare -A scope=() tools=() check_tools=() compiles=() lane=()
cis=()
checks=()
prs=()
fixes=()
module() {
    local name=$1 option
    scope[$name]=$2
    tools[$name]=
    check_tools[$name]=
    cis+=("$name")
    shift 2
    for option; do
        case "$option" in
            tools=*) tools[$name]=${option#tools=} ;;
            check-tools=*) check_tools[$name]=${option#check-tools=} ;;
            compiles) compiles[$name]=1 ;;
            lane=*) lane[$name]=${option#lane=} ;;
            check) checks+=("$name") ;;
            pr) prs+=("$name") ;;
            fix) fixes+=("$name") ;;
            *)
                echo "error: module $name has an unknown option '$option'" >&2
                exit 2
                ;;
        esac
    done
}

# sh/select.sh narrows this to the changed crates and their dependents.
module rs '^(rind[^/]*/|admin/[^/]+/(src/|Cargo\.toml$)|fuzz/|thirdparty/|Cargo\.(toml|lock)$|\.rustfmt(\.unstable)?\.toml$|clippy\.toml$|\.config/nextest\.toml$|flake\.(nix|lock)$)' \
    tools='cargo jq rustfmt-unstable' check-tools='cargo-nextest clippy-driver python3 timeout' compiles check fix
# The map admin/test-scope scopes `just check`'s rind tests by, against the
# tests `cargo nextest list` finds: on a change to the map, its script, or a
# test, or one adding or deleting a file under rind/src/{low,mid,high}/ (see
# below), but not an edit there, which changes no mapping.
module scope '^(admin/test-scope(\.toml)?$|rind/tests/)' \
    tools='python3 cargo cargo-nextest clippy-driver' compiles check
# rind's aarch64, armv7, portable, and wasm32 builds, which the host's own
# build skips, and which a toolchain bump can break. A change under one
# backend's low/ directory checks only the builds of that backend (see
# `reach`), so an x86_64 kernel selects none of them. On Linux its aarch64 and
# armv7 builds run in nix's cross shells.
cross_tools=cargo
[[ $(uname -s) != Linux ]] || cross_tools='cargo nix'
# `sh/bare-metal.sh`, `sh/bare-metal-rustc` and `sh/build-target-test.sh`
# are this module's scripts. They are not under `rind/src/`, so `reach`
# treats a change to them as every backend.
module cross '^(rind/(src/|tests/|Cargo\.toml$|build\.rs$)|rind-bench/Cargo\.toml$|sh/(bare-metal((-test)?\.sh|-rustc)|build-target-test\.sh)$|Cargo\.(toml|lock)$|flake\.(nix|lock)$)' \
    tools="$cross_tools" compiles
# The published adapters' wasm32 builds, and the tests the nightly runs there.
# rind's manifest picks the random source rind-ring's browser feature reaches.
module wasm '^(rind/Cargo\.toml$|rind-(aws-lc-rs|ring|digest|aead|kem|signature|rustls|rcgen|jsonwebtoken|dimpl|str0m|openmls|object-store|rand-core)/(src/|tests/|Cargo\.toml$)|admin/wasm-fixture/|Cargo\.(toml|lock)$|flake\.(nix|lock)$)' \
    tools='cargo jq' compiles
# The adapters that build without `std`, on a target with none: rind-ring and
# rind-rustls, as ring 0.17 and rustls 0.23 build, and rind-aws-lc-rs, which
# aws-lc-rs cannot.
module nostd '^(rind/Cargo\.toml$|rind-(ring|rustls|aws-lc-rs|digest|aead|kem|signature)/(src/|Cargo\.toml$)|Cargo\.(toml|lock)$|flake\.(nix|lock)$)' \
    tools='cargo' compiles
# Dependents may build each crate with the rust-version it declares. Plain
# `cargo check` covers the lib and bin targets, all a dependent builds, so a
# crate's tests, benches, and docs cannot break it. A Rust crate nested in
# an adapter, such as rind-fips/module/, counts too.
module msrv '^(rind[^/]*/(src/|build\.rs$|Cargo\.toml$)|rind[^/]*/([^/]+/)+(src/.*\.rs$|build\.rs$|Cargo\.toml$)|fuzz/|Cargo\.(toml|lock)$|flake\.(nix|lock)$)' \
    tools='nix cargo jq' compiles
# Variable-time instructions in rind's release builds, which a change to its
# code, dependencies, toolchain, or the scan itself can bring. A change under
# one backend's low/ directory scans only that backend's targets.
module vartime '^(rind/(src/|Cargo\.toml$|build\.rs$)|Cargo\.(toml|lock)$|flake\.(nix|lock)$|admin/ct-vartime)' \
    tools='nix' compiles
# rind-dart's Dart package, whose build hook compiles the crate into a target
# directory of its own.
module dart '^rind-dart/' \
    tools='nix' fix
# pyrind's Python tests and type stubs, against its built wheel, and
# pyrind-cryptography's, with pyjwt's and joserfc's suites, which the lock
# pins. rind's own changes reach them in the nightly wheels workflow instead.
module py '^(rind-python/|sh/python\.sh$|flake\.lock$)' \
    tools='cargo jq maturin python3' compiles
# OpenSSL's own tests with rind-openssl loaded, against the OpenSSL the flake
# pins. rind's own changes reach the provider through its tests.
module openssl '^(rind-openssl/|sh/openssl\.sh$|flake\.(nix|lock)$)' \
    tools='nix' compiles
# The fixture builds this checkout's adapters under the rind-patch shims.
module patch '^(patch/|rind-ring/|rind-aws-lc-rs/|(rind/)?Cargo\.toml$|sh/patch\.sh$)' \
    tools='cargo jq git' compiles fix
# rind's low, mid, and high layers reference only the layers below them.
module structure '^(rind/(src/|Cargo\.toml$)|admin/structure$)' \
    tools='cargo cargo-modules'
# Every public function of rind's either makes an `Entry`, which sets DIT on
# aarch64 for a secret, or admin/dit-coverage.txt says how it needs none.
module dit '^(rind/src/|admin/dit-coverage(\.txt)?$)' \
    tools='python3' check
# The barrier after `msr DIT, #1` in rind's release builds: Apple's sequence
# on Apple's targets, none on other aarch64 targets (admin/dit-disasm).
module ditbarrier '^(rind/(src/low/(aarch64/|entry)|build\.rs$|Cargo\.toml$)|admin/dit-disasm$|flake\.(nix|lock)$)' \
    tools='nix' compiles
# admin/build-cost builds these against rind's public API, and
# admin/binary-size reports what the diff does to rind's size in each, which
# any change to rind's code or the toolchain can move, passing whatever it is.
module fixtures '^(rind/(src/|Cargo\.toml$|build\.rs$)|rind-rustls/(src/|Cargo\.toml$|build\.rs$)|Cargo\.toml$|flake\.(nix|lock)$|admin/build-cost-fixtures/(rind|rustls)/|admin/binary-size(-[a-z]+\.lock)?$)' \
    tools='cargo git nm python3' compiles pr
# Advisories, licenses, and sources move with any manifest or the policy.
module deny '(^|/)Cargo\.(toml|lock)$|^deny\.toml$' \
    tools='cargo-deny' check
# Audits of the published rind crate's dependencies, which a lockfile or
# manifest change can add to, against supply-chain/'s audits, imports, and
# exemptions.
module vet '(^|/)Cargo\.(toml|lock)$|^supply-chain/' \
    tools='cargo-vet' check
# proofs/README.md's TCB & Axiom Ledger counts the axioms the Lean files
# declare, and fails on a `sorry` or an axiom its groups do not name.
module ledger '^(proofs/(README\.md|.*\.lean)$|AUDIT\.md$|admin/(ledger|prove)$)' \
    tools='python3 git' check fix
# An adapter's manifest holds both its version and its upstream requirement.
module versions '^(rind-[^/]+/Cargo\.toml$|sh/adapter-versions\.sh$)' \
    tools='cargo jq' check
# A published crate's public API against the merge-base's: a break needs a `!`
# mark, and an adapter's one that names it (sh/semver.sh).
module semver '^(rind[^/]*/(src/|Cargo\.toml$)|sh/semver\.sh$)' \
    tools='cargo cargo-semver-checks jq' compiles pr
# Each adapter's API against its upstream's, which reaches rind only through a
# lockfile change, as read by the flake's rustdoc. rind-object-store and
# rind-rand-core have none to copy, and the RustCrypto trait adapters check
# theirs in tests/upstream.rs (admin/adapter-api says why).
module adapters '^(rind/(src/|Cargo\.toml$)|rind-(aws-lc-rs|ring|rustls|rcgen|jsonwebtoken|dimpl|str0m|openmls)/(src/|Cargo\.toml$|README\.md$)|Cargo\.lock$|flake\.(nix|lock)$|admin/adapter-api$)' \
    tools='cargo python3' compiles
module license '^(rind/src/|LICENSE$|rind[^/]*/((cryptography/)?LICENSE|Cargo\.toml)$|admin/scan-license$)' \
    tools='cmp find grep' check fix
# TESTING.md's table names every export, test, and vector file.
module testing '^(TESTING\.md$|admin/testing$|rind/(src|tests)/|fuzz/)' \
    tools='python3' check
# AUDIT.md's pins table is generated from the files that hold the pins, its
# `unsafe` table must name every area whose Rust files hold `unsafe`, and the
# quests it links name gaps that finishing them closes.
module audit '^(AUDIT\.md$|admin/(audit|import-[a-z-]+|prove-bytes|sync-(acvp|vectors))$|thirdparty/s2n-bignum/RIND\.md$|(rind/)?Cargo\.(toml|lock)$|quest/|.*\.rs$)' \
    tools='python3 git' check fix
# COMPATIBILITY.md is generated from the CPU scans.
module compat '^(COMPATIBILITY\.md$|admin/x86-cpus?(/|$))' \
    tools='python3' check fix
# BENCHMARKS.md and the README's comparison are generated from the results,
# the verified-code table, and the gap decisions, which link the quests that
# close them. Its reproduction command names flake.nix's pinned toolchain.
# admin/apple-bytes's policy test runs here, since it reads that table.
# admin/hw/ab's devbench test rides along, as the other benchmark tooling's.
module bench '^(BENCHMARKS\.md$|README\.md$|benchmarks/|admin/(bench-report|apple-bytes(-test)?$|hw/ab(-test)?$)|quest/|flake\.nix$)' \
    tools='python3' check
# The landing page, on a diff to its own code, the shell and CI setup it builds
# in, or a repository file site/inputs.txt lists, which it reads or links with
# an anchor; a diff that deletes or renames a file selects it too (see below),
# since its link check catches a link to a file that is gone.
site_inputs=
while IFS= read -r input; do
    [[ -n "$input" && "$input" != '#'* ]] || continue
    [[ "$input" =~ ^[A-Za-z0-9_./-]+$ ]] || {
        echo "error: site/inputs.txt lists '$input', which sh/dispatch.sh cannot match" >&2
        exit 2
    }
    site_inputs+="|${input//./\\.}\$"
done <site/inputs.txt
module site "^(site/|sh/site\.sh$|flake\.(nix|lock)$|\.github/actions/(just|nix)/$site_inputs)" \
    tools='nix' pr
# Quest documents form one graph, so any change validates the whole tree, as
# does a bump of the flake-pinned validator.
module quest '^(quest/|flake\.lock$)' \
    tools='quest' check
# alert.yml must watch every workflow that runs outside a pull request, every
# third-party action must be pinned, every scheduled workflow must run whole
# when the release check dispatches it, and every job of a workflow that takes
# `jobs` must honor it.
module gh '^(\.github/|sh/(alert|pins|release-check|select-jobs)\.sh$)' \
    tools='actionlint yq jq' check
# The tool versions CI installs by hand agree with themselves, and just's with
# the nixpkgs flake.lock locks (sh/tool-pins.sh); a flake.lock bump that moves
# nixpkgs' just fails here until the action follows.
module toolpins '^(\.github/(workflows|actions)/|flake\.lock$|sh/tool-pins\.sh$)' \
    tools='jq nix' pr
module shell '' \
    tools='shellcheck' check
# The check above that Cargo's fmt and clippy are the shell's toolchain.
module toolchain '^sh/toolchain\.sh$' \
    tools='bash grep' check
module nix '' \
    tools='nixfmt' check fix

# The rind backends that the changed paths matching a module's pattern compile
# into, one per line, or `all` when one of them lies outside rind/src/, such as
# a manifest, the toolchain, or the module's own script.
reach() {
    local matching
    if [[ -n "$all" ]]; then
        echo all
        return
    fi
    matching=$(grep -E "${scope[$1]}" "$changed" || true)
    if grep -qv '^rind/src/' <<<"$matching"; then
        echo all
    else
        sh/backends.sh - <<<"$matching"
    fi
}

# Whether `reach` printed `all` or any of the backends named after it.
reaches() {
    local backends=$1 name
    shift
    [[ "$backends" != all ]] || return 0
    for name; do
        grep -qxF "$name" <<<"$backends" && return 0
    done
    return 1
}

# The backend this host's native build compiles.
case "$(uname -m)" in
    x86_64) host=x86_64 ;;
    aarch64 | arm64) host=aarch64 ;;
    *) host=portable ;;
esac

verb=$action
[[ "$verb" != ci ]] || verb=check

case "$action" in
    ci) modules=("${cis[@]}") ;;
    check) modules=("${checks[@]}") ;;
    fix) modules=("${fixes[@]}") ;;
esac

# CHECK_MODULES names the modules to run, or with a leading `-` those to skip.
declare -A only=() skip=()
for word in ${CHECK_MODULES:-}; do
    name=${word#-}
    if [[ " ${modules[*]} " != *" $name "* ]]; then
        echo "error: CHECK_MODULES names '$name', which $action does not run; pick from: ${modules[*]}" >&2
        exit 2
    fi
    if [[ "$word" == -* ]]; then skip[$name]=1; else only[$name]=1; fi
done

# ci over a diff runs the gate's modules alone, unless CHECK_MODULES names
# others: check's, the browser build for its fixture, and, but for the merge
# queue, the `pr` ones. Orchestration diffs keep to the gate too; `--all` does not.
declare -A gate=()
wasm_browser_only=
if [[ "$action" == ci && "$base" != --all ]] && ((${#only[@]} == 0)); then
    gated=("${checks[@]}")
    [[ -n "${CHECK_QUEUE:-}" ]] || gated+=("${prs[@]}")
    # The fixture's dependencies are only enabled on the browser target.
    if grep -q '^admin/wasm-fixture/' "$changed"; then
        gated+=(wasm)
        wasm_browser_only=1
    fi
    for name in "${gated[@]}"; do gate[$name]=1; done
fi

# Whether the branch deleted a path, a rename's old one included, which
# sh/changed.sh lists among the changed ones without saying so.
deleted=
[[ -n "$all" ]] || deleted=$(git diff --name-only --no-renames --diff-filter=D "$merge_base")

# Whether the branch added or deleted a file under rind/src/{low,mid,high}/,
# a rename's two sides included, which can change admin/test-scope's map.
layout=
if [[ -z "$all" ]]; then
    layout=$({
        git diff --name-only --no-renames --diff-filter=AD "$merge_base"
        git ls-files --others --exclude-standard
    } | grep -E '^rind/src/(low|mid|high)/' || true)
fi

selected=()
missing=()
for module in "${modules[@]}"; do
    if [[ -v "skip[$module]" ]] || { ((${#only[@]})) && [[ ! -v "only[$module]" ]]; } ||
        { ((${#gate[@]})) && [[ ! -v "gate[$module]" ]]; }; then
        continue
    fi
    pattern=${scope[$module]}
    if [[ -z "$all" && -n "$pattern" ]] && ! grep -qE "$pattern" "$changed" &&
        ! [[ "$module" == site && -n "$deleted" ]] && ! [[ "$module" == scope && -n "$layout" ]]; then
        continue
    fi
    # The host's build already covers its own backend. A plain assignment, so
    # a failing `reach` stops the run instead of reading as no backend.
    if [[ "$verb:$module" == check:cross ]]; then
        cross_reach=$(reach cross)
        reaches "$cross_reach" aarch64 arm portable || continue
    fi
    # Selection must not depend on the tools setup has yet to install.
    if [[ -n "$query" ]]; then
        selected+=("$module")
        continue
    fi
    absent=()
    needs=${tools[$module]}
    [[ "$verb" != check ]] || needs+=" ${check_tools[$module]}"
    for tool in $needs; do
        command -v "$tool" >/dev/null 2>&1 || absent+=("$tool")
    done
    if ((${#absent[@]} == 0)); then
        selected+=("$module")
    elif [[ -n "${CI_STRICT:-}" ]]; then
        missing+=("${absent[@]}")
    else
        echo "$action: skipping $module; missing ${absent[*]}" >&2
    fi
done

# A query runs on the host before Nix is installed.
if [[ -n "$query" ]]; then
    needed=false
    rust=false
    for module in "${selected[@]}"; do
        needed=true
        [[ ! -v "compiles[$module]" ]] || rust=true
    done
    echo "needed=$needed"
    echo "rust=$rust"
    echo "modules=${selected[*]}"
    exit
fi

if ((${#missing[@]} > 0)); then
    echo "error: missing tools under CI_STRICT: $(printf '%s\n' "${missing[@]}" | sort -u | tr '\n' ' ')" >&2
    exit 1
fi

# The portable backend, forced on a target; an explicit target keeps its
# builds apart from the host's, and its build scripts unflagged.
portable='--cfg rind_portable --cfg curve25519_dalek_backend="serial"'

# A trapped shell defers its trap while a foreground command runs, and a TERM
# that lands just before the fork never reaches the command, so a cancel would
# wait for the whole module. A lane and its module therefore fork every
# command as a job: `wait` runs the trap at once, and Bash runs a trap left
# pending across the fork as soon as the fork returns. Without job control,
# an async list ignores INT and QUIT, which the job restores for the command,
# and may read /dev/null instead of the caller's stdin, which it redirects
# explicitly.
run() {
    {
        trap - INT QUIT
        exec "$@"
    } <&0 &
    wait "$!"
}

# A TERM trap's body: resend TERM to the lane's process group, which reaches a
# job forked after the first TERM, then return once every job has exited. The
# resend can land while Bash still records `wait` as its builtin, which makes
# the next `wait` return at once (see the EXIT trap below), so it waits again.
stop() {
    trap '' TERM
    kill -TERM 0
    until wait; do :; done
}

# Writes the files matching a pathspec to $listed, NUL-separated: untracked
# ones too, as sh/changed.sh counts them, so a new file is linted before it is
# staged.
files() {
    run git ls-files -z --cached --others --exclude-standard -- "$@" >"$listed"
}

# Whether the Cargo arguments after CRATE, as sh/select.sh prints them, name
# it or the whole workspace, which no arguments at all also mean.
names() {
    local crate=$1 arg
    shift
    (($#)) || return 0
    for arg; do
        [[ "$arg" != "$crate" && "$arg" != --workspace ]] || return 0
    done
    return 1
}

# Whether the Cargo arguments after WHICH, as sh/select.sh prints them, select
# a target that `--tests` (WHICH is tests) or `--all-targets` builds: one
# `cargo metadata` lists, with `test` set for the first, whose required
# features are all on by default, which is none. A build of none compiles no
# unit, so its `--timings` fails with "no timing data found in log".
has_targets() {
    local which=$1 arg crates=()
    shift
    (($#)) || return 0
    for arg; do
        [[ "$arg" != --workspace ]] || return 0
        [[ "$arg" == -p ]] || crates+=("$arg")
    done
    cargo metadata --format-version 1 --no-deps --locked |
        jq -e --arg which "$which" --args '[.packages[] | select(.name | IN($ARGS.positional[])) | .targets[] | select((.["required-features"] // []) == [] and (if $which == "tests" then .test else (.kind | index("custom-build") | not) end))] | length > 0' "${crates[@]}" >/dev/null
}

# One module's check or fix, run through `run`.
step() {
    local listed=$logs/$2.files packages libs backends target targets
    case "$1:$2" in
        check:rs)
            # The local loop leaves out rind's dependents on a change to its
            # private low-level code (sh/select.sh), and runs only rind's
            # tests for the primitive families the diff touches
            # (admin/test-scope), leaving out the dependents then too; ci
            # runs every test.
            local select=() rind='' rest=() scoped=() filter='' i
            [[ "$action" == ci ]] || select=(--no-dependents-on-low)
            mapfile -t packages < <(sh/select.sh "$changed" "$all" "${select[@]}")
            for ((i = 0; i < ${#packages[@]}; i++)); do
                if [[ "${packages[i]}" == -p && "${packages[i + 1]:-}" == rind ]]; then
                    rind=1
                    i=$((i + 1))
                else
                    rest+=("${packages[i]}")
                fi
            done
            if [[ "$action" == check && -n "$rind" ]]; then
                filter=$(python3 admin/test-scope args "$changed" "$merge_base") || return 1
            fi
            # A change the map scopes alters no public signature, so rind's
            # dependents still compile against it, and rind's own tests, its
            # differential ones among them, cover what it does: only the
            # crates the diff changes outside rind, and their dependents, run.
            # Not for a change to a file other than Rust source, such as a
            # key under rind/src/high/ the fuzz targets include.
            if [[ -n "$filter" ]] && ! grep '^rind/' "$changed" | grep -v '\.rs$' >/dev/null; then
                grep -v '^rind/' "$changed" >"$logs/rs.outside" || true
                mapfile -t rest < <(sh/select.sh "$logs/rs.outside")
            fi
            # Every member, without `--all`, which would also format the path
            # dependencies outside the workspace: thirdparty/'s vendored
            # forks, which keep their upstream's format.
            run cargo fmt --check
            RUSTFMT=rustfmt-unstable run cargo fmt --check -- --config-path=.rustfmt.unstable.toml
            # Clippy lints each workspace crate as the tests compile it, so the
            # lints cost no build of their own, and build.warnings fails on any
            # warning, clippy's or rustc's, a cached unit's replayed one too.
            # Every build below runs under the wrapper, which is part of each
            # unit's fingerprint, so they reuse each other's work.
            local RUSTC_WORKSPACE_WRAPPER CARGO_BUILD_WARNINGS=deny
            RUSTC_WORKSPACE_WRAPPER=$(command -v clippy-driver)
            export RUSTC_WORKSPACE_WRAPPER CARGO_BUILD_WARNINGS
            # CI keeps Cargo's per-crate build timings of the two main builds,
            # which queue-build.yml uploads, so a compile regression shows
            # without profiling by hand. The test build's is taken by whichever
            # command builds the test binaries first. A build that selects no
            # target has no timings to report, so it passes none.
            local timings=() build_timings=()
            ! github || ! has_targets tests "${packages[@]}" || timings=(--timings)
            ! github || ! has_targets all "${packages[@]}" || build_timings=(--timings)
            # A unit test admin/test-scope.toml names may have been renamed by
            # an edit that selects no `scope` module. Listed with the package
            # and target arguments of the run that tests rind, so the two
            # share a build, and one Cargo run builds rind's library tests
            # beside its integration tests rather than before them. A scoped
            # run's arguments end with its `-E` filter, which the listing
            # leaves out so it sees every unit test.
            if [[ -n "$filter" ]]; then
                mapfile -t scoped <<<"$filter"
                run python3 admin/test-scope units -p rind "${scoped[@]:0:${#scoped[@]}-2}"
            elif [[ -n "$rind" || ${#packages[@]} -eq 0 || " ${packages[*]} " == *" --workspace "* ]]; then
                run python3 admin/test-scope units "${packages[@]}" --tests "${timings[@]}"
            fi
            # nextest runs the test binaries in parallel but not doc tests. Like
            # `cargo test`, it passes a selection with no tests.
            if [[ -n "$filter" ]]; then
                # The other crates in a run of their own, so the filter never
                # drops their tests.
                run cargo nextest run -p rind "${scoped[@]}" --locked --no-tests=warn --cargo-profile test-fast
                if ((${#rest[@]} > 0)); then
                    run cargo nextest run "${rest[@]}" --tests --locked --no-tests=warn --cargo-profile test-fast
                fi
            else
                run cargo nextest run "${packages[@]}" --tests --locked --no-tests=warn --cargo-profile test-fast "${timings[@]}"
            fi
            # The local loop stops at the tests but for the FIPS crates' own
            # changes, below; ci goes on.
            if [[ "$action" == ci ]]; then
                # What --tests leaves unbuilt, and so unlinted: benches,
                # examples, binaries that set `test = false`, such as the fuzz
                # targets, and a library no test links.
                run cargo build "${packages[@]}" --all-targets --locked --profile test-fast "${build_timings[@]}"
                if names rind "${packages[@]}"; then
                    # rind's `zeroize` feature, whose impls the zeroing test
                    # holds to their claim: it requires `ZeroizeOnDrop` of
                    # every type it checks.
                    run cargo nextest run -p rind --features zeroize --test zeroing --locked --cargo-profile test-fast
                    # rind without the algorithms its features hold, as the
                    # adapters build it: no combination may leave dead code, a
                    # key of an algorithm left out is refused by its feature's
                    # name, and the other signature types' encodings fit its
                    # smaller buffers. rind has no bench or example, so
                    # --tests builds all its targets.
                    run cargo nextest run -p rind --no-default-features --tests --locked --cargo-profile test-fast -E 'test(high::signature::)'
                    for features in ml-dsa slh-dsa; do
                        run cargo clippy -p rind --no-default-features --features "$features" --lib --locked --profile test-fast -- --deny warnings
                    done
                    # rind's `__ctgrind` hooks, and crabgrind's bindgen build
                    # dependency, which only ctgrind.yml otherwise builds.
                    # bindgen accepts syn and prettyplease releases that don't
                    # compile together, so a lockfile update can pair them.
                    # Its build script needs libclang: on Linux only the
                    # ctgrind shell has it, whose minimal toolchain has no
                    # clippy; macOS has Xcode's.
                    if [[ $(uname -s) == Linux ]]; then
                        RUSTC_WORKSPACE_WRAPPER='' run nix develop .#ctgrind --command cargo check -p rind --features __ctgrind --lib --locked
                    else
                        run cargo clippy -p rind --features __ctgrind --lib --locked --profile test-fast -- --deny warnings
                    fi
                fi
            fi
            # The FIPS module's own code compiles only under its cfg, which a
            # workspace build leaves off, and only for glibc Linux on x86_64
            # and aarch64, where rind-fips is not empty. Its break build
            # checks, on every call, the stack each service zeroes, and fails
            # each self-test. Its ACVP build adds the deterministic forms
            # rind-acvp answers ACVP with, and rind-acvp compiles only with
            # the `module` feature that builds it; its offline run answers
            # every vector set on each of this CPU's paths, with the dev
            # shell's acvptool. ci runs them whenever rind or the module
            # changes, since rind-acvp's answers come from rind's services;
            # the local loop only under `--all` or when the FIPS crates
            # themselves change, not for an edit to this script alone.
            local fips=
            if [[ "$action" == ci ]]; then
                if names rind-fips "${packages[@]}" || names rind-acvp "${packages[@]}"; then fips=1; fi
            elif [[ "$base" == --all ]] || grep -qE '^rind-(fips|acvp)/' "$changed"; then
                fips=1
            fi
            if [[ -n "$fips" && "$(rustc -vV | sed -n 's/^host: //p')" =~ ^(x86_64|aarch64)-unknown-linux-gnu$ ]]; then
                for features in '' acvp; do
                    RUSTFLAGS='--cfg rind_fips --cfg rind_cpu_disable' run cargo clippy -p rind-fips-module \
                        --features "$features" --locked --target-dir target/fips-module -- --deny warnings
                done
                if [[ -n "$all" ]] || grep -q '^rind-fips/' "$changed"; then
                    run cargo nextest run -p rind-fips --features __break_tests --locked --cargo-profile test-fast
                fi
                # rind-acvp has no bench or example, so --tests builds all its
                # targets.
                run cargo nextest run -p rind-acvp --features module --tests --locked --cargo-profile test-fast
            fi
            # rind-aws-lc-rs's `fips` feature backs its services with rind-fips's
            # module, so it builds and tests only where that module exists. Its
            # `skip` list keeps the feature out of admin/adapter-api.
            if names rind-aws-lc-rs "${packages[@]}" &&
                [[ "$(rustc -vV | sed -n 's/^host: //p')" =~ ^(x86_64|aarch64)-unknown-linux-gnu$ ]]; then
                run cargo clippy -p rind-aws-lc-rs --features fips --all-targets --locked -- --deny warnings
                run cargo nextest run -p rind-aws-lc-rs --features fips --locked --no-tests=warn --cargo-profile test-fast
            fi
            # rind-rustls's `fips` feature does the same for the TLS provider,
            # and its `skip` list keeps it out of admin/adapter-api too.
            if names rind-rustls "${packages[@]}" &&
                [[ "$(rustc -vV | sed -n 's/^host: //p')" =~ ^(x86_64|aarch64)-unknown-linux-gnu$ ]]; then
                run cargo clippy -p rind-rustls --features fips --all-targets --locked -- --deny warnings
                run cargo nextest run -p rind-rustls --features fips --locked --no-tests=warn --cargo-profile test-fast
            fi
            [[ "$action" == ci ]] || return 0
            # Doc tests need a library. No packages at all means the workspace.
            mapfile -t libs < <(sh/select.sh "$changed" "$all" --lib)
            if ((${#libs[@]} > 0 || ${#packages[@]} == 0)); then
                # nextest runs no doc tests, so this bounds theirs. timeout
                # leads a process group of its own and kills all of it at the
                # deadline, a deadlocked doctest included. A lane cancel's
                # TERM goes to the lane's group, so the trap forwards it to
                # timeout, which passes it on to its group. `$!` is set as
                # soon as the fork returns, before a pending trap runs.
                trap 'kill -TERM "$!" 2>/dev/null; stop; exit 143' TERM
                timeout 5m cargo test "${libs[@]}" --locked --doc --profile test-fast &
                wait "$!"
                trap 'stop; exit 143' TERM
                # A broken or private intra-doc link renders as plain text on
                # docs.rs. Its dependencies build in check mode, which the
                # tests' build never shares, so clippy there would only cost.
                RUSTC_WORKSPACE_WRAPPER='' RUSTDOCFLAGS='--deny warnings' run cargo doc "${libs[@]}" --no-deps --locked --profile test-fast
            fi
            ;;
        check:scope)
            # Under the wrapper and warnings `rs` builds rind's tests with,
            # so the two share one build, and timed in CI as `rs` is, since
            # whichever lane gets there first compiles the tests.
            local RUSTC_WORKSPACE_WRAPPER CARGO_BUILD_WARNINGS=deny timings=()
            RUSTC_WORKSPACE_WRAPPER=$(command -v clippy-driver)
            export RUSTC_WORKSPACE_WRAPPER CARGO_BUILD_WARNINGS
            ! github || timings=(--timings)
            run python3 admin/test-scope check "${timings[@]}"
            ;;
        fix:rs)
            mapfile -t packages < <(sh/select.sh "$changed" "$all")
            run cargo fmt
            RUSTFMT=rustfmt-unstable run cargo fmt -- --config-path=.rustfmt.unstable.toml
            run cargo clippy "${packages[@]}" --all-targets --fix --allow-dirty --allow-staged
            ;;
        check:msrv)
            backends=$(reach msrv)
            # An adapter whose upstream needs a newer Rust declares that
            # rust-version instead, which its users need anyway, so it is
            # checked on its own version, in the flake's msrv-<version>
            # shell, on every run. An unpublished crate with a rust-version
            # of its own is left out, since no user builds it on that version;
            # a published one with none promises no Rust version, an error.
            local own args=() versions=() i name version
            # Plain assignments, so a failing cargo or jq stops the module.
            own=$(cargo metadata --format-version 1 --no-deps --locked)
            own=$(jq -r '(.packages[] | select(.name == "rind") | .rust_version) as $v
                | .packages[] | select(.rust_version != $v)
                | if .publish == [] then "\(.name) -"
                  elif .rust_version == null then error("\(.name) is published but declares no rust-version")
                  else "\(.name) \(.rust_version)" end' <<<"$own" | LC_ALL=C sort)
            # The host's own check runs only when the change reaches the
            # host's backend: one under another backend's low/ directory
            # compiles nothing here.
            if reaches "$backends" "$host"; then
                mapfile -t packages < <(sh/select.sh "$changed" "$all")
                # A change that selects no crate, such as the flake's, can
                # still change the toolchain.
                ((${#packages[@]} > 0)) || packages=(--workspace)
                for ((i = 0; i < ${#packages[@]}; i++)); do
                    if [[ "${packages[i]}" == -p ]]; then
                        i=$((i + 1))
                        # Each crate with its own version is checked below.
                        if ! awk -v name="${packages[i]}" '$1 == name { found = 1 } END { exit !found }' <<<"$own"; then
                            args+=(-p "${packages[i]}")
                        fi
                    elif [[ "${packages[i]}" == --workspace ]]; then
                        args+=(--workspace)
                        while read -r name version; do
                            [[ -z "$name" ]] || args+=(--exclude "$name")
                        done <<<"$own"
                    fi
                done
                if ((${#args[@]} > 0)); then
                    run nix develop .#msrv --command cargo check "${args[@]}" --locked
                fi
            fi
            # One check per declared version. cargo keys its outputs by rustc
            # version, so these share target/ with the check above without
            # rebuilding each other's.
            mapfile -t versions < <(awk 'NF == 2 && $2 != "-" { print $2 }' <<<"$own" | sort -u)
            for version in "${versions[@]}"; do
                mapfile -t args < <(awk -v version="$version" '$2 == version { print "-p"; print $1 }' <<<"$own")
                run nix develop ".#msrv-${version//./_}" --command cargo check "${args[@]}" --locked
            done
            # rind and rind-rustls on each other backend this change reaches.
            # i686 has only the portable one.
            for target in aarch64:aarch64-unknown-linux-gnu arm:armv7-unknown-linux-gnueabihf portable:i686-unknown-linux-gnu; do
                if reaches "$backends" "${target%%:*}"; then
                    run nix develop .#msrv --command cargo check -p rind -p rind-rustls --lib --locked --target "${target#*:}"
                fi
            done
            ;;
        check:cross)
            backends=$(reach cross)
            # The tests too, in the shells whose C toolchain builds their
            # aws-lc-rs dev-dependency, so test code that only these targets
            # compile is checked before it lands. aarch64 in release, as
            # sh/qemu.sh explains: nixpkgs' cross gcc fails aws-lc's -O0 probes.
            # Those shells are Linux-only, so elsewhere the library alone.
            if reaches "$backends" aarch64; then
                if [[ $(uname -s) == Linux ]]; then
                    run nix develop .#aarch64 --command cargo clippy -p rind --all-targets --locked --release \
                        --target aarch64-unknown-linux-gnu -- --deny warnings
                else
                    run cargo clippy -p rind --lib --locked --target aarch64-unknown-linux-gnu -- --deny warnings
                fi
            fi
            if reaches "$backends" arm; then
                if [[ $(uname -s) == Linux ]]; then
                    run nix develop .#armv7 --command cargo clippy -p rind --all-targets --locked \
                        --target armv7-unknown-linux-gnueabihf -- --deny warnings
                else
                    run cargo clippy -p rind --lib --locked --target armv7-unknown-linux-gnueabihf -- --deny warnings
                fi
            fi
            if reaches "$backends" portable; then
                # The FIPS module's source rides along: its cfg touches only
                # where randomness comes from, which no backend changes, and
                # the CPU check, which only the backends it builds on have.
                CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS="$portable --cfg rind_fips" \
                    run cargo clippy -p rind --lib --locked --target x86_64-unknown-linux-gnu -- --deny warnings
                # And on a 32-bit target, whose Poly1305 and GHASH differ.
                CARGO_TARGET_ARMV7_UNKNOWN_LINUX_GNUEABIHF_RUSTFLAGS="$portable" \
                    run cargo clippy -p rind --lib --locked --target armv7-unknown-linux-gnueabihf -- --deny warnings
                # wasm32 compiles on the portable backend; the browser target
                # needs getrandom's JavaScript source, WASI has its own.
                run cargo clippy -p rind --lib --locked --target wasm32-wasip2 -- --deny warnings
                run cargo clippy -p rind --lib --locked --target wasm32-unknown-unknown \
                    --features getrandom/wasm_js -- --deny warnings
                # The library clippy never builds rind's test binaries for
                # wasm, whose `cctv` and `heap_scratch` carry wasm-only code
                # in place of aws-lc; the nightly `just wasm` runs them.
                run cargo clippy -p rind --test heap_scratch --test cctv --locked \
                    --target wasm32-wasip2 -- --deny warnings
            fi
            # And without std, on bare metal, which builds only the portable
            # backend and, on `x86_64-unknown-none` with SSE2, the x86_64 one
            # (see rind/build.rs). A change that reaches neither skips the
            # script. `run` keeps the lane's INT/QUIT trap, which a bare
            # script would not. The harness needs no toolchain. Xtensa is
            # `just xtensa`: its compiler is not in this shell.
            if reaches "$backends" x86_64 portable; then
                run sh/bare-metal-test.sh
                run sh/bare-metal.sh
            fi
            # rind/build.rs's ARM backend and Poly1305 multiply choice, for
            # built-in triples and custom specifications under any file name.
            run sh/build-target-test.sh
            ;;
        check:wasm)
            # Each published adapter, as sh/adapter-versions.sh finds them.
            local adapters adapter_args
            adapter_args=$(cargo metadata --format-version 1 --no-deps --locked |
                jq -er '.packages[] | select((.name | startswith("rind-")) and .publish == null) | "-p", .name')
            mapfile -t adapters <<<"$adapter_args"
            # The fixture adds the browser features a caller supplies.
            run cargo clippy -p wasm-fixture "${adapters[@]}" --lib --locked --target wasm32-unknown-unknown -- --deny warnings
            [[ -z "$wasm_browser_only" ]] || return 0
            run cargo clippy "${adapters[@]}" --lib --locked --target wasm32-wasip2 -- --deny warnings
            # The tests `just wasm` runs, without the differential ones.
            run cargo clippy -p rind-rustls -p rind-ring --lib --tests --locked --target wasm32-wasip2 -- --deny warnings
            # rind-ring's tests also take ring's browser feature.
            run cargo clippy -p rind-ring --lib --test ring --locked --target wasm32-unknown-unknown \
                --features wasm32_unknown_unknown_js -- --deny warnings
            # And the tests `just wasm` runs there.
            run cargo clippy -p rind-rustls --lib --tests --locked --target wasm32-unknown-unknown -- --deny warnings
            ;;
        check:nostd)
            # rind-ring with and without `alloc`, which gates RSA, and
            # rind-rustls without `std`, which gates what it gates in rustls,
            # with and without `tls12`; rind-aws-lc-rs has no `std` to turn
            # off, nor have the RustCrypto trait adapters, whose features
            # only turn on their trait crates' (rind-aead's `alloc` the
            # allocating `Aead`). x86_64-unknown-none builds rind's portable
            # backend, as check:cross explains, and is built as well as
            # linted for the same reason. rind-signature builds without its
            # `rsa` feature: rsa's sha2 dependency fails LLVM codegen for its
            # x86 backend on a target without SSE unless built with
            # `--cfg sha2_backend="soft"`, as its README says.
            local nostd='--cfg getrandom_backend="custom" --cfg curve25519_dalek_backend="serial"' args
            for args in 'rind-ring --no-default-features' 'rind-ring --features=alloc' \
                'rind-rustls --no-default-features' 'rind-rustls --no-default-features --features=tls12' \
                rind-aws-lc-rs 'rind-aead --no-default-features' \
                'rind-kem --no-default-features' \
                'rind-digest -p rind-aead -p rind-kem -p rind-signature --all-features'; do
                # shellcheck disable=SC2086 # each row is a package and its flags
                RUSTFLAGS="$nostd" run cargo clippy --lib --locked --target x86_64-unknown-none -p $args -- --deny warnings
            done
            RUSTFLAGS="$nostd --deny warnings" run cargo build --lib --locked --target x86_64-unknown-none \
                -p rind-ring -p rind-rustls -p rind-aws-lc-rs --no-default-features \
                --features=rind-ring/alloc,rind-rustls/tls12,rind-aws-lc-rs/ring-io,rind-aws-lc-rs/ring-sig-verify
            RUSTFLAGS="$nostd --deny warnings" run cargo build --lib --locked --target x86_64-unknown-none \
                -p rind-digest -p rind-aead -p rind-kem --all-features
            RUSTFLAGS="$nostd --deny warnings" run cargo build --lib --locked --target x86_64-unknown-none \
                -p rind-signature --no-default-features --features=ed25519,p256,p384,p521,ml-dsa
            ;;
        check:vartime)
            # Each backend's targets, as admin/ct-vartime names them; no
            # target at all scans every one.
            backends=$(reach vartime)
            targets=()
            if [[ "$backends" != all ]]; then
                ! reaches "$backends" x86_64 || targets+=(x86_64-unknown-linux-gnu)
                ! reaches "$backends" aarch64 || targets+=(aarch64-unknown-linux-gnu)
                ! reaches "$backends" arm || targets+=(armv7-unknown-linux-gnueabihf)
                ! reaches "$backends" portable || targets+=(
                    x86_64-unknown-linux-gnu+portable armv7-unknown-linux-gnueabihf+portable
                    i686-unknown-linux-gnu arm-unknown-linux-gnueabihf loongarch64-unknown-linux-gnu
                    powerpc-unknown-linux-gnu powerpc64-unknown-linux-gnu powerpc64le-unknown-linux-gnu
                    riscv64gc-unknown-linux-gnu s390x-unknown-linux-gnu
                    armv7-unknown-linux-gnueabihf+mul16 thumbv6m-none-eabi+mul16
                    thumbv7m-none-eabi+mul16 thumbv8m.base-none-eabi+mul16
                    armv5te-unknown-linux-gnueabi+mul16 riscv32i-unknown-none-elf+mul16
                    riscv32imac-unknown-none-elf+branch
                )
            fi
            run nix develop .#ct-vartime --command admin/ct-vartime-test
            run nix develop .#ct-vartime --command admin/ct-vartime "${targets[@]}"
            ;;
        check:structure) run admin/structure ;;
        check:dit) run python3 admin/dit-coverage ;;
        check:ditbarrier) run nix develop .#dit-disasm --command admin/dit-disasm ;;
        check:deny) run cargo deny --locked check ;;
        check:vet) run cargo vet --locked ;;
        check:versions) run sh/adapter-versions.sh ;;
        check:semver)
            # Reuse the diff base so a second PR lookup cannot fall back to
            # main and let a parent's `!` waive a child's break.
            if [[ "$base" == --all ]]; then
                run sh/semver.sh
            else
                run sh/semver.sh "$merge_base"
            fi
            ;;
        check:adapters) run python3 admin/adapter-api ;;
        check:quest) run quest check ;;
        check:license) run bash admin/scan-license ;;
        fix:license) run bash admin/scan-license fix ;;
        check:testing) run python3 admin/testing ;;
        check:audit) run python3 admin/audit check ;;
        fix:audit) run python3 admin/audit fix ;;
        check:ledger) run python3 admin/ledger check ;;
        fix:ledger) run python3 admin/ledger fix ;;
        check:compat)
            run python3 admin/x86-cpu markdown-table >"$logs/compat.md"
            run diff -u COMPATIBILITY.md "$logs/compat.md"
            ;;
        fix:compat) run python3 admin/x86-cpu markdown-table >COMPATIBILITY.md ;;
        check:bench)
            run python3 admin/bench-report-test
            run python3 admin/apple-bytes-test
            run python3 admin/hw/ab-test
            run python3 admin/bench-report render --check
            ;;
        # Each fixture is its own workspace and resolves its own lockfile.
        # `--all` has no base to compare with.
        check:fixtures)
            if [[ -z "${merge_base:-}" ]]; then run admin/binary-size; else run admin/binary-size --base "$merge_base"; fi
            ;;
        check:patch) run sh/patch.sh ;;
        fix:patch) run cargo fmt --manifest-path patch/fixture/Cargo.toml ;;
        check:py) run sh/python.sh test ;;
        check:dart) run nix develop .#dart --command sh/dart.sh check ;;
        check:openssl) run nix develop .#openssl --command sh/openssl.sh ;;
        check:site) run nix develop .#site --command sh/site.sh ;;
        fix:dart) run nix develop .#dart --command sh/dart.sh fix ;;
        check:gh)
            run actionlint
            # See queue-build.yml: main's copy runs against every group's tree.
            if grep -nE '^[[:space:]]*(-[[:space:]]*)?uses:[[:space:]]*\./' .github/workflows/queue-build.yml; then
                echo "error: queue-build.yml must use no local action; put the setup in \`just ci\`" >&2
                return 1
            fi
            run sh/alert.sh check
            run sh/pins.sh
            run sh/release-check.sh --check >/dev/null
            run sh/select-jobs.sh --check
            ;;
        check:toolpins) run sh/tool-pins.sh ;;
        check:shell)
            files 'sh/*.sh' 'admin/hw/*.sh'
            run xargs -0 shellcheck <"$listed"
            run bash sh/test-dispatch.sh
            ;;
        check:toolchain) run sh/toolchain.sh --self-test ;;
        check:nix)
            files '*.nix'
            run xargs -0 nixfmt --check <"$listed"
            ;;
        fix:nix)
            files '*.nix'
            run xargs -0 nixfmt <"$listed"
            ;;
        *)
            echo "error: $action has no step for $2" >&2
            return 2
            ;;
    esac
}

# Lanes run at most this many at a time. fix stays serial: its fixers rewrite
# files the others read.
limit=${CHECK_JOBS:-3}
[[ "$action" != fix ]] || limit=1
if [[ ! "$limit" =~ ^[1-9][0-9]*$ ]]; then
    echo "error: CHECK_JOBS must be a positive integer, not '$limit'" >&2
    exit 2
fi

# Lanes stream their output only while one runs at a time.
stream=
((limit > 1)) || stream=1

lanes=()
declare -A members=()
for module in "${selected[@]}"; do
    name=${lane[$module]:-$module}
    [[ -v "members[$name]" ]] || lanes+=("$name")
    members[$name]+=" $module"
done

github() {
    [[ -n "${GITHUB_ACTIONS:-}" ]]
}

# Sets cpu to the CPU milliseconds, user and system, of every child this shell
# has waited for. `times` must run in this shell, not a command substitution's
# fork, whose children are its own. Bash prints three decimals, with the
# locale's decimal point.
lane_cpu() {
    local user system each minutes seconds
    times >"$times.cpu"
    { read -r _ _ && read -r user system; } <"$times.cpu"
    cpu=0
    for each in "$user" "$system"; do
        minutes=${each%%m*}
        seconds=${each#*m}
        seconds=${seconds%s}
        cpu=$((cpu + minutes * 60000 + 10#${seconds%[.,]*} * 1000 + 10#${seconds#*[.,]}))
    done
}

# Run one lane's modules in order, appending each one's wall seconds and CPU
# milliseconds to the lane's times file and announcing each one's start and
# end on fd 3. A failed module leaves the lane's later ones to run, unless
# CHECK_FAIL_FAST is set. A TERM stops the running module, waits for it, and
# records the module it cut short. CPU counts only processes the module
# waited for, so not the work of a daemon such as Nix's.
run_lane() {
    times=$1
    shift
    current=
    lane_status=0
    trap 'stop; cancelled; exit 143' TERM
    for module in "$@"; do
        current="$verb $module"
        began=$SECONDS
        lane_cpu
        cpu_began=$cpu
        if github; then echo "::group::$current"; else echo "==> $current"; fi
        echo "$action: $current started" >&3
        # A job, as `run` explains; errexit stays on inside it. Untrapped, the
        # module would die on TERM at once, orphaning its commands. Trapped,
        # it exits once they do, so a cancel returns only after the whole
        # tree has exited.
        (
            trap - INT QUIT
            set -e
            trap 'stop; exit 143' TERM
            step "$verb" "$module"
        ) &
        set +e
        wait "$!"
        status=$?
        set -e
        ! github || echo "::endgroup::"
        if ((status)); then
            record failed
            ((lane_status)) || lane_status=$status
            current=
            [[ -z "${CHECK_FAIL_FAST:-}" ]] || return "$lane_status"
            continue
        fi
        record
        current=
    done
    return "$lane_status"
}
record() {
    local seconds=$((SECONDS - began))
    lane_cpu
    echo "$seconds $((cpu - cpu_began)) $current${1:+ ($1)}" >>"$times"
    echo "$action: $current ${1:-passed} in ${seconds}s" >&3
}
cancelled() {
    [[ -n "$current" ]] || return 0
    ! github || echo "::endgroup::"
    record cancelled
}

# Each module's wall and CPU time, printed when the run ends, pass or fail, so
# the slow module of a check or a queue run is named without reading log
# timestamps. GitHub Actions also gets it in the job summary, and CHECK_TIMES
# in its file. Concurrent modules overlap, so the whole run comes last.
report() {
    local name row seconds cpu label total=0 rows=()
    for name in "${lanes[@]:0:next}"; do
        [[ ! -f "$logs/$name.times" ]] || mapfile -t -O "${#rows[@]}" rows <"$logs/$name.times"
    done
    ((${#rows[@]})) || return 0
    for row in "${rows[@]}"; do
        read -r seconds cpu label <<<"$row"
        total=$((total + cpu))
    done
    rows+=("$SECONDS $total whole run")
    [[ -z "${CHECK_TIMES:-}" ]] || printf '%s\n' "${rows[@]}" >"$CHECK_TIMES"
    echo "$action: wall and CPU seconds per module" >&2
    for row in "${rows[@]}"; do
        read -r seconds cpu label <<<"$row"
        printf '%6d %7d  %s\n' "$seconds" "$((cpu / 1000))" "$label" >&2
    done
    [[ -n "${GITHUB_STEP_SUMMARY:-}" ]] || return 0
    {
        printf '| %s module | Wall seconds | CPU seconds |\n| --- | ---: | ---: |\n' "$action"
        for row in "${rows[@]}"; do
            read -r seconds cpu label <<<"$row"
            printf '| %s | %d | %d |\n' "$label" "$seconds" "$((cpu / 1000))"
        done
    } >>"$GITHUB_STEP_SUMMARY"
}

# Stop every running lane, whose process group holds its whole tree. The job
# table also holds a lane a signal interrupted before `running` recorded it.
cancel() {
    local pid
    for pid in $(jobs -pr); do
        kill -TERM -- "-$pid" 2>/dev/null || true
    done
}

logs=$(mktemp -d)
declare -A running=()
next=0
failed=()
failed_status=0
# A trapped signal that lands after `wait -n` returns, before the next builtin
# runs, makes Bash end the exit trap's first wait at once, though that signal's
# trap already ran; the next wait blocks until every lane has exited.
trap 'cancel; until wait; do :; done; report; rm -rf "$logs" "$changed"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

# Each lane runs in its own process group, so a cancel reaches its whole tree;
# a lane shell stops its running module and waits for it before it exits.
# Concurrent lanes buffer their output and print it whole when they finish; a
# serial run streams instead. A buffered lane still announces each module on
# the run's stderr as it starts and ends, so a run cut off mid-module, such as
# by a job timeout that never reaches this script, names the module it stopped
# in. Every lane completes even when another fails, so one failing check
# cannot hide unrelated failures; under CHECK_FAIL_FAST the first failure
# cancels the running lanes and starts no more.
set -m
stopping=
while true; do
    while [[ -z "$stopping" ]] && ((next < ${#lanes[@]} && ${#running[@]} < limit)); do
        name=${lanes[next]}
        next=$((next + 1))
        read -ra lane_modules <<<"${members[$name]}"
        if [[ -n "$stream" ]]; then
            run_lane "$logs/$name.times" "${lane_modules[@]}" </dev/null 3>/dev/null &
        else
            run_lane "$logs/$name.times" "${lane_modules[@]}" </dev/null 3>&2 >"$logs/$name.log" 2>&1 &
        fi
        running[$!]=$name
    done
    ((${#running[@]})) || break

    status=0
    wait -n -p pid "${!running[@]}" || status=$?
    name=${running[$pid]}
    unset "running[$pid]"
    if ((status)) && [[ -z "$stopping" ]]; then
        failed+=("$name")
        ((failed_status)) || failed_status=$status
        if [[ -n "${CHECK_FAIL_FAST:-}" ]]; then
            stopping=1
            cancel
        fi
    fi
    [[ -n "$stream" ]] || cat "$logs/$name.log"
done

# Name every failed module after all independent work has completed.
if ((${#failed[@]})); then
    for name in "${failed[@]}"; do
        # A lane killed before its first record leaves no times file.
        failed_modules=
        [[ ! -e "$logs/$name.times" ]] ||
            failed_modules=$(sed -n 's/^[0-9]* [0-9]* \(.*\) (failed)$/\1/p' "$logs/$name.times")
        while IFS= read -r module; do
            if github; then echo "::error::$action: $module failed"; else echo "$action: $module failed" >&2; fi
        done <<<"${failed_modules:-${members[$name]# }}"
    done
    exit "$failed_status"
fi
