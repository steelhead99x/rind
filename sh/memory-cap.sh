# shellcheck shell=bash disable=SC2034 # Sourced: the callers read these.
# The memory one local proof run may use, for `sh/subshell.sh`'s scope and
# `admin/prove`'s Lean slots: `RIND_SUBSHELL_MEMORY_HIGH`, where the kernel
# starts to throttle it, `RIND_SUBSHELL_MEMORY_MAX` (`0` disables the cap), and
# `RIND_SUBSHELL_SWAP_MAX`, each a size such as `40G`.
mem_high=${RIND_SUBSHELL_MEMORY_HIGH:-32G}
mem_max=${RIND_SUBSHELL_MEMORY_MAX:-40G}
swap_max=${RIND_SUBSHELL_SWAP_MAX:-8G}

# Lowers the `quest gate` scope this shell runs in to those limits, keeping each
# of its own that is lower, and fails outside one. A proof moved to a scope of its
# own would outlive the gate's deadline and keep its Lean slot. It reads
# `$1/proc` and `$1/sys/fs/cgroup`, for sh/test-subshell.sh.
cap_gate_scope() {
    local root=${1:-} hierarchy cgroup unit property file limit current dropins
    local -a limits=()
    [[ $mem_max != 0 && -r $root/proc/self/cgroup ]] && command -v systemctl >/dev/null 2>&1 || return 1
    IFS=: read -r hierarchy _ cgroup <"$root/proc/self/cgroup"
    unit=${cgroup##*/}
    [[ $hierarchy == 0 && $unit == quest-gate-*.scope ]] || return 1
    while read -r property file limit; do
        [[ $limit != 0 ]] || continue
        limit=$(numfmt --from=iec "$limit") || exit 2
        current=$(<"$root/sys/fs/cgroup$cgroup/$file")
        if [[ $current == max ]] || ((limit < current)); then
            limits+=("$property=$limit")
        fi
    done <<EOF
MemoryMax memory.max $mem_max
MemoryHigh memory.high $mem_high
MemorySwapMax memory.swap.max $swap_max
EOF
    ((${#limits[@]})) || return 0
    # A daemon-reload applies every drop-in again in name order, so the hosts'
    # `memory-guard.conf` would undo `set-property`'s `50-*.conf`, but not this.
    dropins=$(systemctl --user show -P FragmentPath "$unit").d
    mkdir -p "$dropins" && printf '%s\n' '[Scope]' "${limits[@]}" >>"$dropins/zz-rind.conf" &&
        systemctl --user set-property --runtime "$unit" "${limits[@]}"
}
