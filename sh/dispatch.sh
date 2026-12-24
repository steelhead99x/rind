#!/usr/bin/env bash
# Run `just check` or `just fix` over one resolved branch diff, or one
# quest.toml task over the whole tree.
# check, the local loop before a push, runs only the Rust tests and the
# repository lints that take a second, narrowing rind's tests to the
# primitives the diff touches (admin/test-scope). `just ci` and the merge queue
# run quest.toml's tasks instead (sh/ci.sh), each of which calls
# `sh/dispatch.sh task NAME`: that runs NAME's step over the whole tree, as
# Quest's cache keys a pass on the task's inputs rather than on a diff, and
# takes a Cargo task's crates from QUEST_CARGO_PACKAGES.
# check and fix run CHECK_JOBS lanes of modules at once (default 3); 1 runs
# them in order and streams their output. CHECK_MODULES limits the selection
# to the modules it names, or skips those named with a leading `-`.
set -euo pipefail

usage="usage: sh/dispatch.sh check|fix [BASE|--all] | task NAME"
action=${1:?$usage}
base=${2:-}
if (($# > 2)); then
    echo "$usage" >&2
    exit 2
fi
case "$action" in
    check | fix) ;;
    task) [[ -n "$base" ]] || {
        echo "$usage" >&2
        exit 2
    } ;;
    *)
        echo "$usage" >&2
        exit 2
        ;;
esac

# A host toolchain may differ from CI's pinned one. This flake's dev shell sets
# IN_RIND_DEV_SHELL.
if [[ -z "${IN_RIND_DEV_SHELL:-}" && -z "${ALLOW_HOST_TOOLCHAIN:-}" ]]; then
    echo "error: run inside the Nix dev shell ('nix develop' or direnv) so tools match CI" >&2
    echo "       or set ALLOW_HOST_TOOLCHAIN=1 to use the host toolchain anyway" >&2
    exit 1
fi

cd "$(git rev-parse --show-toplevel)"
# Keep doctest runner selection shared with its focused shell tests.
source sh/doctest-env.sh
# The modules' Python reads and writes UTF-8, as rind's files are, rather than
# the locale's encoding, which on Windows is a code page such as cp1252.
export PYTHONUTF8=1

changed=$(mktemp)
trap 'rm -f "$changed"' EXIT

all=
merge_base=
if [[ "$action" == task ]]; then
    all=1
    # Only the tasks quest.toml leaves uncached read the diff's base.
    merge_base=${QUEST_BASE:-}
elif [[ "$base" == --all ]]; then
    all=1
else
    # Resolved once, since the deletions below need it too.
    merge_base=$(sh/changed.sh --merge-base "$base")
    sh/changed.sh "$merge_base" >"$changed"
fi

# The modules of `just check` and `just fix`: each registers once, in the order
# its lane starts, so the slowest come first. A module is in scope when a
# changed path reaches the quest.toml task of its name (sh/affected.py), so
# `just ci` and the merge queue share its paths. After the name:
#   always             A repository-wide lint, which runs on every diff.
#   tools='...'        The commands it needs. A module missing one is skipped,
#                      so an incomplete toolchain checks less; `just ci` runs
#                      it regardless and fails.
#   check-tools='...'  More commands only its check needs.
#   check              `just check` runs it.
#   fix                `just fix` runs it.
declare -A always=() tools=() check_tools=()
checks=()
fixes=()
module() {
    local name=$1 option
    tools[$name]=
    check_tools[$name]=
    shift
    for option; do
        case "$option" in
            always) always[$name]=1 ;;
            tools=*) tools[$name]=${option#tools=} ;;
            check-tools=*) check_tools[$name]=${option#check-tools=} ;;
            check) checks+=("$name") ;;
            fix) fixes+=("$name") ;;
            *)
                echo "error: module $name has an unknown option '$option'" >&2
                exit 2
                ;;
        esac
    done
}

# sh/select.sh narrows this to the changed crates and their dependents.
module rs \
    tools='cargo jq rustfmt rustfmt-unstable python3' check-tools='cargo-nextest clippy-driver timeout' check fix
# The map admin/test-scope scopes `just check`'s rind tests by, against the
# tests `cargo nextest list` finds: on a change to the map, its script, or a
# test, or one adding or deleting a file under rind/src/{low,mid,high}/ (see
# below), but not an edit there, which changes no mapping.
module scope \
    tools='python3 cargo cargo-nextest clippy-driver' check
module patch tools='cargo' fix
module deny tools='cargo-deny' check
module vet tools='cargo-vet' check
module ledger \
    tools='python3 git' check fix
module ledger-test \
    tools='python3 git' check
module prove-test \
    tools='python3 git flock' check
module versions tools='cargo jq' check
module license \
    tools='cargo cmp find grep jq python3' check fix
module testing tools='python3' check
module audit \
    tools='python3 git' check fix
module ct-sde tools='python3' check
# Check the drop-glue manifest against zeroing.rs and run the lifter's self-test.
module drops tools='python3' check
module compat tools='python3' check fix
module bench \
    tools='python3 git yq' check
module bench-test \
    tools='python3 git' check
module quest tools='quest' check
module gh \
    tools='actionlint yq jq' check
module shell always tools='shellcheck' check
module nix always tools='nixfmt' check fix

case "$action" in
    check) modules=("${checks[@]}") ;;
    fix) modules=("${fixes[@]}") ;;
    task) modules=() ;;
esac

# CHECK_MODULES names the modules to run, or with a leading `-` those to skip.
# A task runs under sh/ci.sh's, which name tasks instead.
declare -A only=() skip=()
[[ "$action" == task ]] || for word in ${CHECK_MODULES:-}; do
    name=${word#-}
    if [[ " ${modules[*]} " != *" $name "* ]]; then
        echo "error: CHECK_MODULES names '$name', which $action does not run; pick from: ${modules[*]}" >&2
        exit 2
    fi
    if [[ "$word" == -* ]]; then skip[$name]=1; else only[$name]=1; fi
done

affected=
if [[ -z "$all" ]]; then
    affected=" $(python3 sh/affected.py "$changed" all "${modules[@]}" | tr '\n' ' ')"
    # A change to the scripts and recipes that run the modules, which would
    # otherwise validate little of it.
    if [[ "$affected" == *" all "* ]]; then
        echo "$action: root orchestration changed; running everything." >&2
        all=1
    fi
fi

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
for module in "${modules[@]}"; do
    if [[ -v "skip[$module]" ]] || { ((${#only[@]})) && [[ ! -v "only[$module]" ]]; }; then
        continue
    fi
    if [[ -z "$all" && ! -v "always[$module]" && "$affected" != *" $module "* ]] &&
        ! [[ "$module" == scope && -n "$layout" ]]; then
        continue
    fi
    absent=()
    needs=${tools[$module]}
    [[ "$action" != check ]] || needs+=" ${check_tools[$module]}"
    for tool in $needs; do
        command -v "$tool" >/dev/null 2>&1 || absent+=("$tool")
    done
    if ((${#absent[@]} == 0)); then
        selected+=("$module")
    else
        echo "$action: skipping $module; missing ${absent[*]}" >&2
    fi
done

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

rs_select() {
    sh/select.sh "$changed" "$all" --no-dependents-on-low
}

rs_scope() {
    if [[ " $* " == *" -p rind "* ]]; then
        python3 admin/test-scope args "$changed" "$merge_base"
    fi
}

# Formats the workspace's Rust code with both rustfmts, passing its arguments,
# such as --check, to each. Over a diff, only the changed files of the
# workspace's members, under their crate's edition, as `cargo fmt` formats
# them, rather than parsing all of it twice: rustfmt reaches the modules a file
# declares from it. Generated files are left to the scripts that write them,
# whose headers say so; they include the data files `include!` pulls in, which
# rustfmt cannot parse alone, and the modules `#[rustfmt::skip]` declares.
# `--all`, or a diff that changes what decides the format (rustfmt's
# configuration, a manifest's edition, the toolchain), formats every member,
# without `--all`, which would also format the path dependencies outside the
# workspace: thirdparty/'s vendored forks, which keep their upstream's format.
rustfmt_changed() {
    local metadata dir edition path paths
    if [[ -n "$all" ]] || grep -qE '^\.rustfmt(\.unstable)?\.toml$|(^|/)Cargo\.toml$|^flake\.(nix|lock)$' "$changed"; then
        run cargo fmt "$@"
        RUSTFMT=rustfmt-unstable run cargo fmt "$@" -- --config-path=.rustfmt.unstable.toml
        return
    fi
    metadata=$(cargo metadata --format-version 1 --no-deps --locked)
    # Each member's directory, relative to the root, and its edition.
    local -A editions=() files=()
    while IFS=$'\t' read -r dir edition; do
        editions[$dir]=$edition
    done < <(jq -r --arg root "$PWD/" '.packages[] | [(.manifest_path | ltrimstr($root) | rtrimstr("/Cargo.toml")), .edition] | @tsv' <<<"$metadata")
    while IFS= read -r path; do
        # A deleted file is listed too.
        [[ "$path" == */*.rs && -f "$path" ]] || continue
        # The innermost member holding the file, as sh/select.sh finds it.
        dir=${path%/*}
        while [[ "$dir" == */* && -z "${editions[$dir]:-}" ]]; do
            dir=${dir%/*}
        done
        [[ -n "${editions[$dir]:-}" ]] || continue
        ! head -n 10 "$path" | grep -qiE '@generated|generated by|do not edit by hand' || continue
        files[${editions[$dir]}]+="$path"$'\n'
    done <"$changed"
    for edition in "${!files[@]}"; do
        mapfile -t paths <<<"${files[$edition]%$'\n'}"
        run rustfmt --edition "$edition" "$@" -- "${paths[@]}"
        run rustfmt-unstable --edition "$edition" "$@" --config-path=.rustfmt.unstable.toml -- "${paths[@]}"
    done
}

# Clippy lints each workspace crate as the tests compile it, so the lints
# cost no build of their own, and build.warnings fails on any warning,
# clippy's or rustc's, a cached unit's replayed one too. Every build under the
# wrapper shares its fingerprint, so they reuse each other's work.
clippy_wrapper() {
    RUSTC_WORKSPACE_WRAPPER=$(command -v clippy-driver)
    CARGO_BUILD_WARNINGS=deny
    export RUSTC_WORKSPACE_WRAPPER CARGO_BUILD_WARNINGS
}

# One module's check, fix, or task, run through `run`.
step() {
    local listed=$logs/$2.files packages libs target
    case "$1:$2" in
        check:rs)
            # The local loop leaves out rind's dependents on a change to its
            # private low-level code (sh/select.sh), and runs only rind's
            # tests for the primitive families the diff touches
            # (admin/test-scope), leaving out the dependents then too; ci
            # runs every test.
            local rest=() scoped=() filter='' i out
            # A plain assignment, so a failed selection fails the module
            # rather than reading as no packages, the workspace.
            out=$(rs_select) || return 1
            mapfile -t packages < <(printf '%s' "$out")
            for ((i = 0; i < ${#packages[@]}; i++)); do
                if [[ "${packages[i]}" == -p && "${packages[i + 1]:-}" =~ ^rind(-tests)?$ ]]; then
                    i=$((i + 1))
                else
                    rest+=("${packages[i]}")
                fi
            done
            filter=$(rs_scope "${packages[@]}") || return 1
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
            rustfmt_changed --check
            clippy_wrapper
            # A unit test admin/test-scope.toml names may have been renamed by
            # an edit that selects no `scope` module. Listed with the package
            # and target arguments of the run that tests rind, so the two
            # share a build, and one Cargo run builds rind's library tests
            # beside its integration tests rather than before them. A scoped
            # run's arguments end with its `-E` filter, which the listing
            # leaves out so it sees every unit test.
            if [[ -n "$filter" ]]; then
                mapfile -t scoped <<<"$filter"
                run python3 admin/test-scope units -p rind -p rind-tests "${scoped[@]:0:${#scoped[@]}-2}"
            elif names rind "${packages[@]}"; then
                run python3 admin/test-scope units "${packages[@]}" --tests
            fi
            # nextest runs the test binaries in parallel but not doc tests. Like
            # `cargo test`, it passes a selection with no tests.
            if [[ -n "$filter" ]]; then
                # The other crates in a run of their own, so the filter never
                # drops their tests.
                run cargo nextest run -p rind -p rind-tests "${scoped[@]}" --locked --no-tests=warn --cargo-profile test-fast
                if ((${#rest[@]} > 0)); then
                    run cargo nextest run "${rest[@]}" --tests --locked --no-tests=warn --cargo-profile test-fast
                fi
            else
                run cargo nextest run "${packages[@]}" --tests --locked --no-tests=warn --cargo-profile test-fast
            fi
            ;;
        task:abi-check)
            clippy_wrapper
            run sh/abi-check.sh
            ;;
        task:format) rustfmt_changed --check ;;
        task:rs)
            # The merge queue's Rust tests, of exactly the crates Quest
            # selected, with a JUnit report it splits into each crate's pass.
            # nextest writes it under the target directory, which mbx may put
            # outside the checkout.
            local junit=target/quest/rs-junit.xml report
            local units=" ${QUEST_UNITS:?} "
            # shellcheck disable=SC2206 # Quest's `-p <package ID>` pairs
            packages=(${QUEST_CARGO_PACKAGES:?})
            clippy_wrapper
            # A unit test admin/test-scope.toml names may have been renamed by
            # an edit that selects no `scope` task. Listed with the run's
            # package and target arguments, so the two share a build.
            if [[ "$units" == *" rind "* ]]; then
                run python3 admin/test-scope units "${packages[@]}" --tests
            fi
            report=$(cargo metadata --format-version 1 --no-deps --locked | jq -er .target_directory)/nextest/quest/junit.xml
            rm -f "$junit" "$report"
            run cargo nextest run "${packages[@]}" --tests --locked --no-tests=warn --cargo-profile test-fast --profile quest
            mkdir -p "${junit%/*}"
            cp "$report" "$junit"
            ;;
        task:rs-extended)
            # What `rs` leaves to `just ci` and the nightly run, for the same
            # crates: the other targets' builds, rind's feature sets, the doc
            # tests, and the docs.
            local units=" ${QUEST_UNITS:?} " out
            # shellcheck disable=SC2206 # Quest's `-p <package ID>` pairs
            packages=(${QUEST_CARGO_PACKAGES:?})
            clippy_wrapper
            # What --tests leaves unbuilt, and so unlinted: benches, examples,
            # binaries that set `test = false`, such as the fuzz targets, and a
            # library no test links.
            run cargo build "${packages[@]}" --all-targets --locked --profile test-fast
            if [[ "$units" == *" rind "* || "$units" == *" rind-tests "* ]]; then
                # rind's `zeroize` feature, whose impls the zeroing test holds
                # to their claim: it requires `ZeroizeOnDrop` of every type it
                # checks.
                run cargo nextest run -p rind-tests --features zeroize --test zeroing --locked --cargo-profile test-fast
                # rind without the algorithms its features hold, as the
                # adapters build it: no combination may leave dead code, a key
                # of an algorithm left out is refused by its feature's name,
                # and the other signature types' encodings fit its smaller
                # buffers. rind has no bench or example, so --tests builds all
                # its targets.
                run cargo nextest run -p rind -p rind-tests --no-default-features --tests --locked --cargo-profile test-fast -E 'test(high::signature::)'
                for features in ml-dsa slh-dsa; do
                    run cargo clippy -p rind --no-default-features --features "$features" --lib --locked --profile test-fast -- --deny warnings
                done
                # rind's `__ctgrind` hooks, and crabgrind's bindgen build
                # dependency, which only ctgrind.yml otherwise builds. bindgen
                # accepts syn and prettyplease releases that don't compile
                # together, so a lockfile update can pair them. Its build
                # script needs libclang. Use the workflow's minimal toolchain
                # on Linux, which has no clippy. macOS has Xcode's libclang.
                if [[ $(uname -s) == Linux ]]; then
                    RUSTC_WORKSPACE_WRAPPER='' run sh/subshell.sh ctgrind -- cargo check -p rind -p rind-tests --features __ctgrind --lib --tests --locked
                    # The adapters as `admin/ctgrind adapters` builds them.
                    RUSTC_WORKSPACE_WRAPPER='' run sh/subshell.sh ctgrind -- cargo check --workspace --exclude rind --exclude rind-tests --features rind/__ctgrind --lib --test it --locked
                else
                    run cargo clippy -p rind -p rind-tests --features __ctgrind --lib --tests --locked --profile test-fast -- --deny warnings
                fi
            fi
            # Doc tests need a library.
            # A plain assignment, so a failed query fails the task rather than
            # reading as no library.
            out=$(cargo metadata --format-version 1 --no-deps --locked |
                jq -r --arg units "$units" '.packages[] | select(any(.targets[]; .kind | index("lib")))
                    | .name as $name | select($units | contains(" \($name) ")) | "-p", $name') || return 1
            mapfile -t libs <<<"$out"
            [[ -n "$out" ]] || libs=()
            ((${#libs[@]})) || return 0
            # Keep the all-targets package set for feature unification.
            # Cargo skips non-libraries for --doc, but dropping them here
            # rebuilds shared dependencies with fewer features. Time only
            # the executables rustdoc launches, including their children.
            (
                doctest_env "$PWD/sh/doctest.sh"
                run cargo test "${packages[@]}" --locked --doc --profile test-fast
            )
            # A broken or private intra-doc link renders as plain text on
            # docs.rs. Its dependencies build in check mode, which the tests'
            # build never shares, so clippy there would only cost.
            RUSTC_WORKSPACE_WRAPPER='' RUSTDOCFLAGS='--deny warnings' run cargo doc "${libs[@]}" --no-deps --locked --profile test-fast
            ;;
        check:scope)
            # Under the wrapper and warnings `rs` builds rind's tests with,
            # so the two share one build.
            local filter out
            clippy_wrapper
            packages=(-p rind -p rind-tests)
            if [[ " ${selected[*]} " == *" rs "* ]]; then
                out=$(rs_select) || return 1
                mapfile -t packages < <(printf '%s' "$out")
                filter=$(rs_scope "${packages[@]}") || return 1
                # A scoped rs run selects rind and rind-tests. A run that selects
                # other crates cannot share rind's test build.
                if [[ -n "$filter" ]] || ! names rind "${packages[@]}"; then
                    packages=(-p rind -p rind-tests)
                fi
            fi
            run python3 admin/test-scope check "${packages[@]}"
            ;;
        fix:rs)
            mapfile -t packages < <(sh/select.sh "$changed" "$all")
            rustfmt_changed
            run cargo clippy "${packages[@]}" --all-targets --fix --allow-dirty --allow-staged
            ;;
        check:msrv)
            # An adapter whose upstream needs a newer Rust declares that
            # rust-version instead, which its users need anyway, so it is
            # checked on its own version, in the flake's msrv-<version>
            # shell, on every run. An unpublished crate with a rust-version
            # of its own is left out, since no user builds it on that version;
            # a published one with none promises no Rust version, an error.
            local own args=() versions=() name version
            # Plain assignments, so a failing cargo or jq stops the module.
            own=$(cargo metadata --format-version 1 --no-deps --locked)
            own=$(jq -r '(.packages[] | select(.name == "rind") | .rust_version) as $v
                | .packages[] | select(.rust_version != $v)
                | if .publish == [] then "\(.name) -"
                  elif .rust_version == null then error("\(.name) is published but declares no rust-version")
                  else "\(.name) \(.rust_version)" end' <<<"$own" | LC_ALL=C sort)
            # A crate with its own version is checked below.
            args=(--workspace)
            while read -r name version; do
                [[ -z "$name" ]] || args+=(--exclude "$name")
            done <<<"$own"
            run sh/subshell.sh msrv -- cargo check "${args[@]}" --locked
            # One check per declared version. cargo keys its outputs by rustc
            # version, so these share target/ with the check above without
            # rebuilding each other's.
            mapfile -t versions < <(awk 'NF == 2 && $2 != "-" { print $2 }' <<<"$own" | sort -u)
            for version in "${versions[@]}"; do
                mapfile -t args < <(awk -v version="$version" '$2 == version { print "-p"; print $1 }' <<<"$own")
                run sh/subshell.sh "msrv-${version//./_}" -- cargo check "${args[@]}" --locked
            done
            # rind and rind-rustls on each other backend. i686 has only the
            # portable one.
            for target in aarch64-unknown-linux-gnu armv7-unknown-linux-gnueabihf i686-unknown-linux-gnu; do
                run sh/subshell.sh msrv -- cargo check -p rind -p rind-rustls --lib --locked --target "$target"
            done
            ;;
        check:cross)
            # The tests too, in the shells whose C toolchain builds their
            # aws-lc-rs dev-dependency, so test code that only these targets
            # compile is checked before it lands. aarch64 in release, as
            # sh/qemu.sh explains: nixpkgs' cross gcc fails aws-lc's -O0 probes.
            # Those shells are Linux-only, so elsewhere the library alone.
            if [[ $(uname -s) == Linux ]]; then
                run sh/subshell.sh aarch64 -- cargo clippy -p rind -p rind-tests --all-targets --locked --release \
                    --target aarch64-unknown-linux-gnu -- --deny warnings
                run sh/subshell.sh armv7 -- cargo clippy -p rind -p rind-tests --all-targets --locked \
                    --target armv7-unknown-linux-gnueabihf -- --deny warnings
            else
                run cargo clippy -p rind --lib --locked --target aarch64-unknown-linux-gnu -- --deny warnings
                run cargo clippy -p rind --lib --locked --target armv7-unknown-linux-gnueabihf -- --deny warnings
            fi
            # The portable backend, forced on a target; an explicit target keeps
            # its builds apart from the host's, and its build scripts unflagged.
            local portable
            portable=$(<sh/portable.rustflags)
            CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS="$portable" \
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
            # wasm, whose `it` (its `cctv`) and `heap_scratch` carry
            # wasm-only code in place of aws-lc; the nightly `just wasm`
            # runs them.
            run cargo clippy -p rind-tests --test heap_scratch --test it --locked \
                --target wasm32-wasip2 -- --deny warnings
            # A target with no `std` for each architecture rind has assembly
            # for; x86_64's, which disables SSE2, runs the portable backend.
            # Without an OS getrandom has no source but the one its caller
            # supplies, which a library build need not link. Built as well as
            # linted, since codegen can fail where a check passes: on
            # x86_64-unknown-none, curve25519-dalek compiles its AVX2 backend,
            # which crashes LLVM there, unless the caller picks `serial`.
            # See UPSTREAM.md, "curve25519-dalek cannot compile without SSE".
            local rustflags
            # The last two have no compare-and-swap, on 32-bit Arm and RISC-V
            # (docs/platforms.md).
            for target in aarch64-unknown-none armv7a-none-eabi x86_64-unknown-none \
                thumbv6m-none-eabi riscv32imc-unknown-none-elf; do
                rustflags='--cfg getrandom_backend="custom"'
                [[ $target != x86_64* ]] || rustflags+=' --cfg curve25519_dalek_backend="serial"'
                RUSTFLAGS="$rustflags" \
                    run cargo clippy -p rind --lib --locked --target "$target" -- --deny warnings
                RUSTFLAGS="$rustflags --deny warnings" \
                    run cargo build -p rind --lib --locked --target "$target"
            done
            # Exercise the refusal without installing a second RISC-V target.
            # An unrelated build failure must not count as the expected error.
            if RUSTFLAGS='--cfg getrandom_backend="custom" -Ctarget-feature=-m' \
                run cargo check -p rind --lib --locked --target riscv32imc-unknown-none-elf \
                --color never 2>"$logs/no-m.log"; then
                echo "error: rind built for 32-bit RISC-V without M" >&2
                return 1
            fi
            if ! grep -qF 'error: rind needs a hardware multiply on 32-bit RISC-V' "$logs/no-m.log"; then
                cat "$logs/no-m.log" >&2
                return 1
            fi
            ;;
        task:wasm-fixture | check:wasm)
            # Each published adapter.
            local adapters adapter_args
            adapter_args=$(sh/crates.sh adapter)
            read -ra adapters <<<"$adapter_args"
            # The fixture adds the browser features a caller supplies.
            run cargo clippy -p wasm-fixture "${adapters[@]}" --lib --locked --target wasm32-unknown-unknown -- --deny warnings
            [[ "$2" != wasm-fixture ]] || return 0
            run cargo clippy "${adapters[@]}" --lib --locked --target wasm32-wasip2 -- --deny warnings
            # The tests `just wasm` runs, without the differential ones, for the
            # adapters whose tests run on wasm (`[package.metadata.rind] wasm = true`).
            local wasm_names crate
            wasm_names=$(sh/crates.sh --names --with wasm adapter)
            local -a wasm_crates=() wasm_packages=()
            while IFS= read -r crate; do
                wasm_crates+=("$crate")
                wasm_packages+=(-p "$crate")
            done <<<"$wasm_names"
            run cargo clippy "${wasm_packages[@]}" --lib --tests --locked --target wasm32-wasip2 -- --deny warnings
            for crate in "${wasm_crates[@]}"; do
                case $crate in
                    # rind-ring's tests also take ring's browser feature.
                    rind-ring)
                        run cargo clippy -p rind-ring --lib --test ring --locked --target wasm32-unknown-unknown \
                            --features wasm32_unknown_unknown_js -- --deny warnings
                        ;;
                    rind-rustls)
                        run cargo clippy -p rind-rustls --lib --tests --locked --target wasm32-unknown-unknown -- --deny warnings
                        ;;
                    *)
                        echo "check:wasm: no browser test command for $crate, which sets wasm = true" >&2
                        exit 1
                        ;;
                esac
            done
            ;;
        check:nostd)
            # rind-ring with and without `alloc`, which gates RSA, and
            # rind-rustls without `std`, which gates what it gates in rustls,
            # with and without `tls12`; rind-aws-lc-rs has no `std` to turn
            # off. Build and lint x86_64-unknown-none for the same reasons
            # as check:cross.
            local nostd='--cfg getrandom_backend="custom" --cfg curve25519_dalek_backend="serial"' args crate names
            # The adapters that build without `std`, from `[package.metadata.rind] nostd = true`.
            names=$(sh/crates.sh --names --with nostd adapter)
            local -a nostd_crates=() packages=() features=()
            while IFS= read -r crate; do nostd_crates+=("$crate"); done <<<"$names"
            for crate in "${nostd_crates[@]}"; do
                # Each adapter's feature rows, as clippy arguments after `-p`.
                local -a rows
                case $crate in
                    rind-ring) rows=('--no-default-features' '--features=alloc') ;;
                    rind-rustls) rows=('--no-default-features' '--no-default-features --features=tls12') ;;
                    rind-aws-lc-rs) rows=('') ;;
                    *)
                        echo "check:nostd: no feature rows for $crate, which sets nostd = true" >&2
                        exit 1
                        ;;
                esac
                for args in "${rows[@]}"; do
                    # shellcheck disable=SC2086 # each row is its flags
                    RUSTFLAGS="$nostd" run cargo clippy --lib --locked --target x86_64-unknown-none -p "$crate" $args -- --deny warnings
                done
                packages+=(-p "$crate")
            done
            # The features the combined no_std build turns on, for the adapters it holds.
            for crate in "${nostd_crates[@]}"; do
                case $crate in
                    rind-ring) features+=(rind-ring/alloc) ;;
                    rind-rustls) features+=(rind-rustls/tls12) ;;
                    rind-aws-lc-rs) features+=(rind-aws-lc-rs/ring-io rind-aws-lc-rs/ring-sig-verify) ;;
                esac
            done
            local feature_list
            feature_list=$(IFS=,; echo "${features[*]}")
            RUSTFLAGS="$nostd --deny warnings" run cargo build --lib --locked --target x86_64-unknown-none \
                "${packages[@]}" --no-default-features --features="$feature_list"
            ;;
        check:vartime)
            run sh/subshell.sh ct-vartime -- admin/ct-vartime-test
            # The ESP32-S3's scan needs the esp toolchain, which the
            # esp32s3-poly1305 task's shell holds; its proofs of the scan's
            # own logic need only Python.
            run sh/subshell.sh ct-vartime -- admin/esp32s3-poly1305 --self-test
            # No target scans every one.
            run sh/subshell.sh ct-vartime -- admin/ct-vartime
            ;;
        check:esp32s3-poly1305)
            # The scan of both ESP32-S3 targets at opt-level 3, s, and z, with
            # the esp toolchain flake.nix pins. The shell exists only on x86_64
            # Linux, so other hosts skip the scan. So does check.yml's nightly
            # run with no base: the weekly
            # esp32s3-poly1305 workflow scans main in the same shell, so
            # the nightly would only repeat it, from a cold Nix store.
            if [[ "$(uname -s)" != Linux || "$(uname -m)" != x86_64 ]]; then
                echo "esp32s3-poly1305: skipped because the Nix shell requires x86_64 Linux; the x86_64 merge-queue Build job and the weekly esp32s3-poly1305 workflow run the scan" >&2
            elif [[ "${QUEST_TIER:-}" == nightly && -z "${QUEST_BASE:-}" ]]; then
                echo "esp32s3-poly1305: skipped in an --all run; the weekly esp32s3-poly1305 workflow scans main" >&2
            else
                run sh/subshell.sh esp32s3 -- admin/esp32s3-poly1305
            fi
            ;;
        check:kani)
            # The Kani shell is x86_64-only. Pull requests compile every
            # harness; the daily workflow runs the uncached model checking.
            if [[ "$(uname -s)" != Linux || "$(uname -m)" != x86_64 ]]; then
                echo "kani: skipped because the Nix shell requires x86_64 Linux" >&2
            else
                run sh/subshell.sh kani -- sh/kani.sh --compile-only
            fi
            ;;
        check:structure) run admin/structure ;;
        check:deny) run cargo deny --locked check ;;
        check:vet) run cargo vet --locked ;;
        check:versions) run sh/adapter-versions.sh ;;
        check:semver)
            run bash sh/test-semver.sh
            # Reuse sh/ci.sh's diff base, Quest's QUEST_BASE, so a second PR
            # lookup cannot fall back to main and let a parent's `!` waive a
            # child's break. A run over every task has none.
            if [[ -z "$merge_base" ]]; then
                run sh/semver.sh
            else
                run sh/semver.sh "$merge_base"
            fi
            ;;
        check:adapters) run python3 admin/adapter-api ;;
        check:quest) run quest check ;;
        check:license)
            run bash admin/scan-license
            run python3 admin/check-upstream-license
            ;;
        fix:license) run bash admin/scan-license fix ;;
        check:testing)
            run python3 admin/testing
            run python3 admin/ct-binsec --check
            ;;
        check:audit)
            run python3 admin/audit check
            run python3 admin/audit-test
            ;;
        fix:audit) run python3 admin/audit fix ;;
        check:ledger)
            run python3 admin/lean-modules
            run python3 admin/vg-bridges --imports
            run python3 admin/ledger check
            if [[ -n "$all" ]] || grep -qE '^(rind/src/|proofs/.*\.lean$|admin/check-hand-model-quotes$|admin/check-quote\.sh$|admin/proof-quotes$)' "$changed"; then
                run bash admin/check-hand-model-quotes
            fi
            # Also holds the committed bindings to the Rust calls they describe.
            run python3 admin/prove-bytes-test
            # Its routine walk asserts each kernel's source lines, which
            # otherwise only proof-quotes-test and prove.yml reach.
            run python3 admin/prove-bytes list >/dev/null
            ;;
        check:ledger-test)
            run python3 admin/ledger-test
            run python3 admin/proof-quotes-test
            run python3 admin/lean-translations-test
            ;;
        check:prove-test)
            run bash admin/check-quote-test
            run python3 admin/lean-kem-params-test
            run bash admin/translation-cache-test
            run python3 admin/vg-bytes --self-test
            run python3 admin/lean-modules-test
            run python3 admin/vg-bridges-test
            run python3 admin/memory-budget-test
            run python3 admin/external-kernels-test
            run python3 admin/dalek-test
            run python3 admin/prove-fork-dependents-test
            ;;
        fix:ledger) run python3 admin/ledger fix ;;
        check:ct-sde) run python3 admin/ct-sde-test ;;
        check:drops)
            run python3 admin/drop-manifest
            run python3 admin/drop-glue-test
            ;;
        check:compat)
            run python3 admin/x86-cpu markdown-table >"$logs/compat.md"
            run diff -u docs/compatibility.md "$logs/compat.md"
            ;;
        fix:compat) run python3 admin/x86-cpu markdown-table >docs/compatibility.md ;;
        check:bench)
            run python3 admin/proof-docs-test
            run python3 admin/bench-report render --check
            ;;
        check:bench-test)
            run python3 admin/bench-report-test
            run python3 admin/hol-replays-test
            run python3 admin/apple-bytes-test
            ;;
        # Each fixture is its own workspace and resolves its own lockfile.
        # The rustls one picks its provider by feature, with none by default.
        check:fixtures)
            run cargo check --manifest-path admin/build-cost-fixtures/rind/Cargo.toml --target-dir target
            run cargo check --manifest-path admin/build-cost-fixtures/rustls/Cargo.toml --features rind --target-dir target
            ;;
        check:patch) run sh/patch.sh ;;
        fix:patch) run cargo fmt --manifest-path patch/fixture/Cargo.toml ;;
        check:site) run sh/subshell.sh site -- sh/site.sh ;;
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
        check:shell)
            files 'sh/*.sh'
            run xargs -0 shellcheck <"$listed"
            run bash sh/test-dispatch.sh
            run bash sh/test-doctest.sh
            run bash sh/test-subshell.sh
            run bash sh/test-mbx-toolchain.sh
            run bash sh/test-alert.sh
            run python3 sh/test_nightly.py
            run python3 sh/test_prove_nightly.py
            ;;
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

# A task runs its one step in the foreground; Quest gates, times, and reports
# it.
if [[ "$action" == task ]]; then
    logs=$(mktemp -d)
    trap 'rm -rf "$logs" "$changed"' EXIT
    case "$base" in
        format | rs | rs-extended | abi-check | wasm-fixture) step task "$base" ;;
        *) step check "$base" ;;
    esac
    exit
fi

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

# The modules yet to start, in the order they registered, and those started.
# rs and scope, the two that compile Rust, share one build, so Cargo's lock on
# the target directory runs them one after the other.
lanes=("${selected[@]}")
started=()

# Run one module as a lane, appending its wall seconds to the lane's times
# file and announcing its start and end on fd 3. A TERM stops the module,
# waits for it, and records it as cancelled.
run_lane() {
    times=$1
    current="$action $2"
    trap 'stop; cancelled; exit 143' TERM
    began=$SECONDS
    echo "==> $current"
    echo "$action: $current started" >&3
    # A job, as `run` explains; errexit stays on inside it. Untrapped, the
    # module would die on TERM at once, orphaning its commands. Trapped, it
    # exits once they do, so a cancel returns only after the whole tree has
    # exited.
    (
        trap - INT QUIT
        set -e
        trap 'stop; exit 143' TERM
        step "$action" "$2"
    ) &
    set +e
    wait "$!"
    status=$?
    set -e
    if ((status)); then
        record failed
        return "$status"
    fi
    record
}
record() {
    local seconds=$((SECONDS - began))
    echo "$seconds $current${1:+ ($1)}" >>"$times"
    echo "$action: $current ${1:-passed} in ${seconds}s" >&3
    current=
}
cancelled() {
    [[ -n "$current" ]] || return 0
    record cancelled
}

# Each module's wall time, printed when the run ends, pass or fail, so the
# slow module of a check is named without reading log timestamps. Concurrent
# modules overlap, so the whole run comes last.
report() {
    local name row seconds label rows=()
    for name in "${started[@]}"; do
        [[ ! -f "$logs/$name.times" ]] || mapfile -t -O "${#rows[@]}" rows <"$logs/$name.times"
    done
    ((${#rows[@]})) || return 0
    rows+=("$SECONDS whole run")
    echo "$action: wall seconds per module" >&2
    for row in "${rows[@]}"; do
        read -r seconds label <<<"$row"
        printf '%6d  %s\n' "$seconds" "$label" >&2
    done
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
failed=()
failed_status=0
# A trapped signal that lands after `wait -n` returns, before the next builtin
# runs, makes Bash end the exit trap's first wait at once, though that signal's
# trap already ran; the next wait blocks until every lane has exited.
trap 'cancel; until wait; do :; done; report; rm -rf "$logs" "$changed"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

# Each lane runs in its own process group, so a cancel reaches its whole tree;
# a lane shell stops its module and waits for it before it exits. Concurrent
# lanes buffer their output and print it whole when they finish; a serial run
# streams instead. A buffered lane still announces its module on the run's
# stderr as it starts and ends, so a run cut off mid-module, such as
# by a job timeout that never reaches this script, names the module it stopped
# in. Every lane completes even when another fails, so one failing check
# cannot hide unrelated failures.
set -m
while true; do
    while ((${#lanes[@]} && ${#running[@]} < limit)); do
        name=${lanes[0]}
        lanes=("${lanes[@]:1}")
        started+=("$name")
        if [[ -n "$stream" ]]; then
            run_lane "$logs/$name.times" "$name" </dev/null 3>/dev/null &
        else
            run_lane "$logs/$name.times" "$name" </dev/null 3>&2 >"$logs/$name.log" 2>&1 &
        fi
        running[$!]=$name
    done
    ((${#running[@]})) || break

    status=0
    wait -n -p pid "${!running[@]}" || status=$?
    name=${running[$pid]}
    unset "running[$pid]"
    if ((status)); then
        failed+=("$name")
        ((failed_status)) || failed_status=$status
    fi
    [[ -n "$stream" ]] || cat "$logs/$name.log"
done

# Name every failed module after all independent work has completed.
if ((${#failed[@]})); then
    for name in "${failed[@]}"; do
        echo "$action: $name failed" >&2
    done
    exit "$failed_status"
fi
