#!/usr/bin/env bash
# Exercise sh/subshell.sh's two paths with stub `dev-shell-exec` and `nix`.
set -euo pipefail

root=$PWD

# Every file flake.nix names by a fixed path, read or built from, is one
# dev-shell-exec watches. (Member manifests read by name only name the msrv-*
# shells, so an edit there names a new, uncached shell rather than changing a
# cached one.)
while IFS= read -r file; do
    grep -qF -- "--watch $file" sh/subshell.sh || {
        echo "sh/subshell.sh does not watch $file, which flake.nix reads" >&2
        exit 1
    }
done < <(grep -oE '\./[A-Za-z][^ );"}]*' flake.nix | sed 's|^\./||' | sort -u)

stubs=$(mktemp -d)
trap 'rm -rf "$stubs"' EXIT
mkdir "$stubs/with" "$stubs/without"
# Only the stubs on PATH, so a real dev-shell-exec on the host's cannot leak in.
bash=$(command -v bash)
for tool in dev-shell-exec nix; do
    # shellcheck disable=SC2016 # The stub expands these when it runs.
    printf '#!%s\nprintf "%%s\\n" %s "$@" "wrapper=${RUSTC_WORKSPACE_WRAPPER-unset}"\n' "$bash" "$tool" >"$stubs/with/$tool"
    chmod +x "$stubs/with/$tool"
done
cp "$stubs/with/nix" "$stubs/without/nix"

expect() {
    local dir=$1 expected=$2
    shift 2
    local actual
    actual=$(RUSTC_WORKSPACE_WRAPPER='' PATH="$stubs/$dir" "$bash" "$root/sh/subshell.sh" "$@")
    [ "$actual" = "$expected" ] || {
        printf 'sh/subshell.sh %s with stubs in %s printed:\n%s\nexpected:\n%s\n' "$*" "$dir" "$actual" "$expected" >&2
        exit 1
    }
}

expect with "$(printf '%s\n' dev-shell-exec --watch Cargo.toml --watch Cargo.lock --watch site/package.json \
    --watch admin/ct-qemu-plugin.c --watch admin/ct-vartime-targets.txt ct-vartime -- cargo check 'a b' -- 'wrapper=')" ct-vartime -- cargo check 'a b' --
expect without "$(printf '%s\n' nix develop .#msrv-1_91 --command cargo check 'a b' -- 'wrapper=')" \
    msrv-1_91 -- cargo check 'a b' --

# Proof subshells wrap with a user systemd memory scope when available.
mkdir "$stubs/capped"
cp "$stubs/with/dev-shell-exec" "$stubs/with/nix" "$stubs/capped/"
# shellcheck disable=SC2016 # The stub expands these when it runs.
printf '#!%s\nprintf "%%s\\n" systemd-run "$@"\n' "$bash" >"$stubs/capped/systemd-run"
chmod +x "$stubs/capped/systemd-run"
# Provide uname and id in capped/ so PATH="$stubs/capped" stays self-contained.
ln -s "$(command -v uname)" "$stubs/capped/uname"
ln -s "$(command -v id)" "$stubs/capped/id"
: >"$stubs/fake-bus"
capped() {
    GITHUB_ACTIONS='' RIND_SUBSHELL_SCOPED='' \
        RIND_SUBSHELL_MEMORY_MAX='' RIND_SUBSHELL_MEMORY_HIGH='' RIND_SUBSHELL_SWAP_MAX='' \
        RIND_SYSTEMD_BUS="$stubs/fake-bus" RUSTC_WORKSPACE_WRAPPER='' \
        PATH="$stubs/capped" "$bash" "$root/sh/subshell.sh" prove -- admin/prove lean
}
# Each run names its own unit, so match the varying suffix and then compare the rest exactly.
units=()
for _ in 1 2; do
    actual=$(capped)
    [[ $actual =~ --unit=(rind-prove-[0-9]+-[0-9]+)$'\n' ]] || {
        printf 'sh/subshell.sh prove (capped) named no rind-prove-<pid>-<random> unit:\n%s\n' "$actual" >&2
        exit 1
    }
    unit=${BASH_REMATCH[1]}
    units+=("$unit")
    expected=$(printf '%s\n' systemd-run --user --quiet --scope "--unit=$unit" --slice=background.slice \
        -p MemoryHigh=32G -p MemoryMax=40G -p MemorySwapMax=8G -- \
        dev-shell-exec --watch Cargo.toml --watch Cargo.lock --watch site/package.json \
        --watch admin/ct-qemu-plugin.c --watch admin/ct-vartime-targets.txt prove -- admin/prove lean)
    [ "$actual" = "$expected" ] || {
        printf 'sh/subshell.sh prove (capped) printed:\n%s\nexpected:\n%s\n' "$actual" "$expected" >&2
        exit 1
    }
done
[ "${units[0]}" != "${units[1]}" ] || {
    echo "sh/subshell.sh prove reused the unit name ${units[0]}" >&2
    exit 1
}
# Disabling the scope cap or running under CI passes through directly.
actual=$(GITHUB_ACTIONS=true RIND_SYSTEMD_BUS="$stubs/fake-bus" RUSTC_WORKSPACE_WRAPPER='' \
    PATH="$stubs/capped" "$bash" "$root/sh/subshell.sh" prove -- admin/prove lean)
expected=$(printf '%s\n' dev-shell-exec --watch Cargo.toml --watch Cargo.lock --watch site/package.json \
    --watch admin/ct-qemu-plugin.c --watch admin/ct-vartime-targets.txt prove -- admin/prove lean 'wrapper=')
[ "$actual" = "$expected" ] || {
    printf 'sh/subshell.sh prove (CI) printed:\n%s\nexpected:\n%s\n' "$actual" "$expected" >&2
    exit 1
}
actual=$(GITHUB_ACTIONS='' RIND_SUBSHELL_MEMORY_MAX=0 \
    RIND_SYSTEMD_BUS="$stubs/fake-bus" RUSTC_WORKSPACE_WRAPPER='' \
    PATH="$stubs/capped" "$bash" "$root/sh/subshell.sh" prove -- admin/prove lean)
[ "$actual" = "$expected" ] || {
    printf 'sh/subshell.sh prove (disabled) printed:\n%s\nexpected:\n%s\n' "$actual" "$expected" >&2
    exit 1
}

# In a `quest gate` scope, sh/memory-cap.sh lowers each limit above the proof's and
# raises none, at once and after a daemon-reload applies the drop-ins in name order.
gate_scope() {
    local LC_ALL=C fake=$stubs/host when=$1 want="$5 $6 $7" property value dropin
    local scope=$fake/sys/fs/cgroup/quest-gate-1.scope overrides=$fake/quest-gate-1.scope.d
    local -A knob=([MemoryMax]=memory.max [MemoryHigh]=memory.high [MemorySwapMax]=memory.swap.max)
    apply() {
        while IFS='=' read -r property value; do
            if [ -n "$value" ]; then echo "$value" >"$scope/${knob[$property]}"; fi
        done
    }
    systemctl() {
        case $2 in
        show) echo "${overrides%.d}" ;;
        set-property)
            for property in "${@:5}"; do
                echo "$property" | tee "$overrides/50-${property%%=*}.conf" | apply
            done
            ;;
        esac
    }
    expect_limits() {
        local got
        got=$(cat "$scope"/memory.{max,high,swap.max} | numfmt --to-unit=Gi --invalid=ignore | xargs)
        [ "$got" = "$want" ] || {
            echo "sh/memory-cap.sh took a scope with $when to $got GiB $1, not $want" >&2
            exit 1
        }
    }
    rm -rf "$fake"
    mkdir -p "$fake/proc/self" "$scope" "$overrides"
    echo 0::/quest-gate-1.scope >"$fake/proc/self/cgroup"
    printf '%s\n' "MemoryMax=$2" "MemoryHigh=$3" "MemorySwapMax=$4" |
        numfmt --delimiter== --field=2 --from-unit=Gi --invalid=ignore |
        tee "$overrides/memory-guard.conf" | apply
    # shellcheck source=sh/memory-cap.sh
    source "$root/sh/memory-cap.sh"
    cap_gate_scope "$fake"
    expect_limits "at once"
    for dropin in "$overrides"/*.conf; do apply <"$dropin"; done
    expect_limits "after a daemon-reload"
}
# A scope's memory.max, memory.high and memory.swap.max in GiB, then what they become.
while IFS='|' read -r when limits; do
    # shellcheck disable=SC2086 # Six words.
    (unset "${!RIND_SUBSHELL_@}" && gate_scope "$when" $limits)
done <<EOF
no limits|max max max 40 32 8
looser memory and tighter swap|113 110 4 40 32 4
tighter memory and looser swap|20 18 16 20 18 8
tighter memory and swap|20 18 4 20 18 4
EOF

for bad in "-s390x -- true" "ct-vartime" "ct-vartime cargo" "ct-vartime --" ".#x -- true" "-- true"; do
    # shellcheck disable=SC2086 # Split each case into its arguments.
    if PATH="$stubs/with" "$bash" "$root/sh/subshell.sh" $bad 2>/dev/null; then
        echo "sh/subshell.sh accepted: $bad" >&2
        exit 1
    fi
done
