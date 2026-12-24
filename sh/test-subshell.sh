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
    --watch admin/ct-qemu-plugin.c ct-vartime -- cargo check 'a b' -- 'wrapper=')" ct-vartime -- cargo check 'a b' --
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
    local proc_root=${1:-$stubs/no-proc}
    GITHUB_ACTIONS='' RIND_SUBSHELL_SCOPED='' \
        RIND_PROC_ROOT="$proc_root" \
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
        --watch admin/ct-qemu-plugin.c prove -- admin/prove lean)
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
    --watch admin/ct-qemu-plugin.c prove -- admin/prove lean 'wrapper=')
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

# Gate scopes keep the stricter of the host and rind limits. Nothing here
# reads the real cgroup or talks to the host's systemd. Run in a subshell so
# fixture exports do not leak into later tests.
(
export RIND_PROC_ROOT="$stubs/proc" RIND_CGROUP_ROOT="$stubs/cgroup"
export RIND_SUBSHELL_MEMORY_MAX=40G RIND_SUBSHELL_MEMORY_HIGH=32G RIND_SUBSHELL_SWAP_MAX=8G
unit=quest-gate-test.scope
scope="/user.slice/app.slice/$unit"
dir="$RIND_CGROUP_ROOT$scope"
mkdir -p "$RIND_PROC_ROOT/self" "$dir" "$stubs/runtime"
chmod 700 "$stubs/runtime"
export XDG_RUNTIME_DIR="$stubs/runtime"
printf '0::%s\n' "$scope" >"$RIND_PROC_ROOT/self/cgroup"
# shellcheck disable=SC2016 # The stub expands these when it runs.
printf '#!%s\nprintf "%%s\\n" systemctl "$@"\n' "$bash" >"$stubs/capped/systemctl"
chmod +x "$stubs/capped/systemctl"
printf '#!%s\nexit 0\n' "$bash" >"$stubs/capped/flock"
chmod +x "$stubs/capped/flock"

scope_limits() {
    local name value
    for name in max high swap.max; do
        value=$1
        shift
        if [[ -n $value ]]; then
            printf '%s\n' "$value" >"$dir/memory.$name"
        else
            rm -f "$dir/memory.$name"
        fi
    done
}

expect_gate() {
    local label=$1 status=$2 actual rc=0 expected=''
    shift 2
    if (($#)); then
        expected=$(printf '%s\n' systemctl --user set-property --runtime "$unit" "$@")
    fi
    # shellcheck disable=SC2016 # The subshell expands $1 when it runs.
    actual=$(PATH="$stubs/capped" "$bash" -euo pipefail -c 'source "$1"; cap_gate_scope' _ "$root/sh/memory-cap.sh") || rc=$?
    if [[ $rc != "$status" || $actual != "$expected" ]]; then
        printf 'cap_gate_scope (%s) exited %s, want %s; printed:\n%s\nexpected:\n%s\n' \
            "$label" "$rc" "$status" "$actual" "$expected" >&2
        exit 1
    fi
}

GiB=$((1024 ** 3))
scope_limits "$((113 * GiB))" "$((90 * GiB))" "$((4 * GiB))"
expect_gate 'host limits with 4 GiB swap' 0 "MemoryMax=$((40 * GiB))" "MemoryHigh=$((32 * GiB))"
# The subshell must stay inside the gate's deadline, not start a new scope.
actual=$(capped "$RIND_PROC_ROOT")
expected=$(printf '%s\n' systemctl --user set-property --runtime "$unit" "MemoryMax=$((40 * GiB))" "MemoryHigh=$((32 * GiB))" \
    dev-shell-exec --watch Cargo.toml --watch Cargo.lock --watch site/package.json \
    --watch admin/ct-qemu-plugin.c prove -- admin/prove lean 'wrapper=')
[[ $actual == "$expected" ]] || {
    printf 'sh/subshell.sh prove (gate scope) printed:\n%s\nexpected:\n%s\n' "$actual" "$expected" >&2
    exit 1
}

scope_limits max max max
expect_gate unlimited 0 "MemoryMax=$((40 * GiB))" "MemoryHigh=$((32 * GiB))" "MemorySwapMax=$((8 * GiB))"
scope_limits "$((40 * GiB))" "$((32 * GiB))" "$((8 * GiB))"
expect_gate 'equal caps' 0
actual=$(capped "$RIND_PROC_ROOT")
expected=$(printf '%s\n' dev-shell-exec --watch Cargo.toml --watch Cargo.lock --watch site/package.json \
    --watch admin/ct-qemu-plugin.c prove -- admin/prove lean 'wrapper=')
[[ $actual == "$expected" ]] || {
    printf 'sh/subshell.sh prove (equal gate caps) printed:\n%s\nexpected:\n%s\n' "$actual" "$expected" >&2
    exit 1
}
scope_limits "$((20 * GiB))" "$((16 * GiB))" 0
expect_gate 'stricter caps' 0
scope_limits "$((113 * GiB))" "$((16 * GiB))" "$((16 * GiB))"
expect_gate 'stricter high and larger swap' 0 "MemoryMax=$((40 * GiB))" "MemorySwapMax=$((8 * GiB))"
scope_limits "$((20 * GiB))" max max
expect_gate 'high bounded by a stricter hard cap' 0 "MemoryHigh=$((20 * GiB))" "MemorySwapMax=$((8 * GiB))"
scope_limits '' max max
expect_gate 'unknown hard cap: only swap can be lowered safely' 0 "MemorySwapMax=$((8 * GiB))"
scope_limits max '' ''
expect_gate 'missing optional limits' 0 "MemoryMax=$((40 * GiB))"
scope_limits "$((40 * GiB))" max max
RIND_SUBSHELL_MEMORY_HIGH=0 RIND_SUBSHELL_SWAP_MAX=0 expect_gate 'disabled optional caps' 0
RIND_SUBSHELL_MEMORY_MAX=0 expect_gate 'disabled scope cap' 1

# Compare bytes, including equality and a difference of just one byte.
scope_limits "$((40 * GiB + 1))" "$((32 * GiB))" "$((8 * GiB))"
RIND_SUBSHELL_MEMORY_MAX=40960M RIND_SUBSHELL_MEMORY_HIGH=33554432K \
    RIND_SUBSHELL_SWAP_MAX=$((8 * GiB)) expect_gate 'equivalent binary units' 0 "MemoryMax=$((40 * GiB))"
scope_limits "$((1024 * GiB + 1))" "$((GiB + GiB / 2 + 1))" 0
RIND_SUBSHELL_MEMORY_MAX=1T RIND_SUBSHELL_MEMORY_HIGH=1.5G \
    expect_gate 'terabytes and fractional sizes' 0 "MemoryMax=$((1024 * GiB))" "MemoryHigh=$((GiB + GiB / 2))"
scope_limits 4097 1035 0
RIND_SUBSHELL_MEMORY_MAX=04096B RIND_SUBSHELL_MEMORY_HIGH=1.01K \
    expect_gate 'byte suffix and rounded-down fractional bytes' 0 MemoryMax=4096 MemoryHigh=1034
scope_limits 4097 1034 0
RIND_SUBSHELL_MEMORY_MAX=04096B RIND_SUBSHELL_MEMORY_HIGH=1.01K \
    expect_gate 'fractional bytes equal to host high limit' 0 MemoryMax=4096

# With 80 GiB of RAM, 50% is 40 GiB and 12.5% is 10 GiB.
printf 'MemTotal: %s kB\nSwapTotal: %s kB\n' "$((80 * GiB / 1024))" "$((8 * GiB / 1024))" >"$RIND_PROC_ROOT/meminfo"
scope_limits "$((40 * GiB + 1))" "$((10 * GiB))" 0
RIND_SUBSHELL_MEMORY_MAX=50% RIND_SUBSHELL_MEMORY_HIGH=12.5% \
    expect_gate 'percentages of MemTotal: tighten max only' 0 "MemoryMax=$((40 * GiB))"
scope_limits "$((40 * GiB))" "$((10 * GiB + 1))" 0
RIND_SUBSHELL_MEMORY_MAX=50% RIND_SUBSHELL_MEMORY_HIGH=12.5% \
    expect_gate 'percentages of MemTotal: tighten high only' 0 "MemoryHigh=$((10 * GiB))"
RIND_SUBSHELL_MEMORY_MAX=125% expect_gate 'reject percentage above 100%' 1
# MemorySwapMax percentages scale by SwapTotal (8 GiB), not MemTotal (80 GiB).
scope_limits "$((40 * GiB))" "$((32 * GiB))" max
RIND_SUBSHELL_SWAP_MAX=50% expect_gate 'swap percentage scales by SwapTotal' 0 "MemorySwapMax=$((4 * GiB))"
# A container root cgroup limit lower than MemTotal scales percentages, while an
# intermediate slice cap bounds MemoryHigh without halving percentage MemoryMax.
printf '%s\n' "$((32 * GiB))" >"$RIND_CGROUP_ROOT/memory.max"
printf '%s\n' "$((16 * GiB))" >"$RIND_CGROUP_ROOT/user.slice/memory.max"
scope_limits "$((32 * GiB))" max 0
RIND_SUBSHELL_MEMORY_MAX=50% RIND_SUBSHELL_MEMORY_HIGH=75% \
    expect_gate 'percentages scale by root cgroup, high bounded by slice' 0 "MemoryMax=$((16 * GiB))" "MemoryHigh=$((16 * GiB))"
scope_limits max max 0
expect_gate 'high bounded by tighter ancestor hard cap' 0 "MemoryMax=$((40 * GiB))" "MemoryHigh=$((16 * GiB))"
rm -f "$RIND_CGROUP_ROOT/memory.max" "$RIND_CGROUP_ROOT/user.slice/memory.max"
# Repeated or out-of-order units are rejected.
scope_limits max max 0
RIND_SUBSHELL_MEMORY_MAX='1G 1G' expect_gate 'reject repeated unit' 1
RIND_SUBSHELL_MEMORY_MAX='512M 1G' expect_gate 'reject out-of-order units' 1
RIND_SUBSHELL_MEMORY_MAX=' 0 ' expect_gate 'whitespace-padded zero disables scope cap' 1

# systemd accepts infinity; treat it as no tightening and keep bounding high by a finite host cap.
scope_limits "$((113 * GiB))" "$((90 * GiB))" "$((4 * GiB))"
RIND_SUBSHELL_SWAP_MAX=infinity expect_gate 'infinity swap keeps max and high tightening' 0 "MemoryMax=$((40 * GiB))" "MemoryHigh=$((32 * GiB))"
scope_limits "$((20 * GiB))" max max
RIND_SUBSHELL_MEMORY_MAX=infinity expect_gate 'infinity max still bounds high by host cap' 0 "MemoryHigh=$((20 * GiB))" "MemorySwapMax=$((8 * GiB))"
scope_limits max max max
RIND_SUBSHELL_MEMORY_MAX=infinity expect_gate 'infinity max with unlimited host cap still sets high' 0 "MemoryHigh=$((32 * GiB))" "MemorySwapMax=$((8 * GiB))"

# Compound sizes and large IEC suffixes (P/E).
scope_limits "$((2 * GiB))" "$((GiB + 512 * 1024 * 1024 + 1))" 0
RIND_SUBSHELL_MEMORY_MAX='1G 512M' RIND_SUBSHELL_MEMORY_HIGH='1G512M' \
    expect_gate 'compound sizes' 0 "MemoryMax=$((GiB + 512 * 1024 * 1024))" "MemoryHigh=$((GiB + 512 * 1024 * 1024))"
scope_limits "$((40 * GiB + 1))" "$((10 * GiB + 1))" 0
RIND_SUBSHELL_MEMORY_MAX='40 G' RIND_SUBSHELL_MEMORY_HIGH=' 12.5% ' \
    expect_gate 'spaced unit and padded percentage' 0 "MemoryMax=$((40 * GiB))" "MemoryHigh=$((10 * GiB))"
scope_limits max max 0
RIND_SUBSHELL_MEMORY_MAX=1P RIND_SUBSHELL_MEMORY_HIGH=1E \
    expect_gate 'P and E suffixes without overflow' 0 "MemoryMax=$((1024 ** 5))" "MemoryHigh=$((1024 ** 5))"
RIND_SUBSHELL_MEMORY_MAX=1E RIND_SUBSHELL_MEMORY_HIGH=0 \
    expect_gate '1E hard cap exact bytes' 0 "MemoryMax=$((1024 ** 6))"

mkdir -p "$RIND_CGROUP_ROOT/user.slice/app.slice/other.scope"
for name in max high swap.max; do
    printf 'max\n' >"$RIND_CGROUP_ROOT/user.slice/app.slice/other.scope/memory.$name"
done
printf '0::/user.slice/app.slice/other.scope\n' >"$RIND_PROC_ROOT/self/cgroup"
expect_gate 'outside a quest gate' 1
)

for bad in "-s390x -- true" "ct-vartime" "ct-vartime cargo" "ct-vartime --" ".#x -- true" "-- true"; do
    # shellcheck disable=SC2086 # Split each case into its arguments.
    if PATH="$stubs/with" "$bash" "$root/sh/subshell.sh" $bad 2>/dev/null; then
        echo "sh/subshell.sh accepted: $bad" >&2
        exit 1
    fi
done
