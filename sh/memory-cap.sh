# shellcheck shell=bash disable=SC2034 # Sourced: the callers read these.
# The memory one local proof run may use, for `sh/subshell.sh`'s scope and
# `admin/prove`'s Lean slots: `RIND_SUBSHELL_MEMORY_HIGH` (throttling starts),
# `RIND_SUBSHELL_MEMORY_MAX` (hard cap), and `RIND_SUBSHELL_SWAP_MAX`.
# A literal 0 disables the corresponding cap, or all three for the hard cap.
mem_high=${RIND_SUBSHELL_MEMORY_HIGH:-32G}
mem_max=${RIND_SUBSHELL_MEMORY_MAX:-40G}
swap_max=${RIND_SUBSHELL_SWAP_MAX:-8G}

# Compare `max` or decimal bytes against decimal bytes without integer overflow.
gate_limit_above() {
    local LC_ALL=C current=$1 target=$2
    [[ $current == max || ${#current} -gt ${#target} ||
        ( ${#current} -eq ${#target} && $current > $target ) ]]
}

# Add two non-negative decimal integers without integer overflow.
decimal_add() {
    local a=$1 b=$2 i j sum carry=0 out=''
    i=$((${#a} - 1))
    j=$((${#b} - 1))
    while ((i >= 0 || j >= 0 || carry > 0)); do
        sum=$carry
        ((i >= 0)) && sum=$((sum + ${a:i:1}))
        ((j >= 0)) && sum=$((sum + ${b:j:1}))
        out=$((sum % 10))$out
        carry=$((sum / 10))
        i=$((i - 1))
        j=$((j - 1))
    done
    out=${out#"${out%%[!0]*}"}
    printf '%s\n' "${out:-0}"
}

# Multiply a non-negative decimal integer by a small factor (< 10^15) without overflow.
decimal_mul() {
    local digits=$1 factor=$2 i carry=0 out=''
    for ((i = ${#digits} - 1; i >= 0; i--)); do
        carry=$(( ${digits:i:1} * factor + carry ))
        out=$((carry % 10))$out
        carry=$((carry / 10))
    done
    if ((carry > 0)); then
        out=$carry$out
    fi
    out=${out#"${out%%[!0]*}"}
    printf '%s\n' "${out:-0}"
}

# Print decimal bytes for a systemd size (single or compound B/K/M/G/T/P/E, or
# percentage of MemTotal), rounding fractional bytes down.
parse_memory_bytes() {
    local LC_ALL=C rest=${1-} cgroup_root=${2:-${RIND_CGROUP_ROOT:-/sys/fs/cgroup}} cgroup_path=${3-} property=${4-}
    local total=0 digits fraction suffix places steps prod
    rest=${rest#"${rest%%[!$' \t']*}"}
    rest=${rest%"${rest##*[!$' \t']}"}
    [[ -n $rest ]] || return 1

    # Percentage of MemTotal (must be the whole value).
    if [[ $rest =~ ^([0-9]+)(\.([0-9]+))?%$ ]]; then
        digits=${BASH_REMATCH[1]} fraction=${BASH_REMATCH[3]}
        # systemd rejects percentages outside [0, 100].
        local int_pct=${digits#"${digits%%[!0]*}"}
        int_pct=${int_pct:-0}
        if (( ${#int_pct} > 3 || 10#$int_pct > 100 )) ||
            ( (( 10#$int_pct == 100 )) && [[ $fraction =~ [1-9] ]] ); then
            return 1
        fi
        places=$((${#fraction} + 2))
        local meminfo=${RIND_PROC_ROOT:-/proc}/meminfo want_key=MemTotal: key kib unit extra mem_kib=''
        [[ $property != MemorySwapMax ]] || want_key=SwapTotal:
        [[ -r $meminfo ]] || return 1
        while IFS=$' \t' read -r key kib unit extra || [[ -n $key ]]; do
            [[ $key == "$want_key" ]] || continue
            [[ $kib =~ ^[0-9]+$ && $unit == kB && -z $extra ]] || return 1
            mem_kib=${kib#"${kib%%[!0]*}"}
            mem_kib=${mem_kib:-0}
            break
        done <"$meminfo"
        [[ -n $mem_kib ]] || return 1
        local mem_bytes pct=$digits$fraction p acc=0 term i zeros
        mem_bytes=$(decimal_mul "$mem_kib" 1024)
        # Match systemd's physical_memory(): min(MemTotal, root cgroup memory.max), not intermediate slices.
        if [[ $property != MemorySwapMax ]]; then
            local root_max
            if IFS= read -r root_max 2>/dev/null <"$cgroup_root/memory.max" &&
                [[ $root_max =~ ^(0|[1-9][0-9]*)$ ]] &&
                gate_limit_above "$mem_bytes" "$root_max"; then
                mem_bytes=$root_max
            fi
        fi
        for ((i = ${#pct} - 1; i >= 0; i--)); do
            term=$(decimal_mul "$mem_bytes" "${pct:i:1}")
            if [[ $term != 0 ]]; then
                zeros=''
                for ((p = 0; p < ${#pct} - 1 - i; p++)); do zeros+='0'; done
                acc=$(decimal_add "$acc" "$term$zeros")
            fi
        done
        if ((${#acc} <= places)); then
            printf '0\n'
        else
            acc=${acc:0:${#acc}-places}
            acc=${acc#"${acc%%[!0]*}"}
            printf '%s\n' "${acc:-0}"
        fi
        return 0
    fi

    # One or more size components (e.g. `40G`, `1.5G`, `1G 512M`, `1G512M`, `1P`, `4096B`).
    local s last_steps=7
    while [[ -n $rest ]]; do
        [[ $rest =~ ^([0-9]+)(\.([0-9]+))?[[:space:]]*([BKMGTPE]?)([[:space:]]*(.*))?$ ]] || return 1
        digits=${BASH_REMATCH[1]} fraction=${BASH_REMATCH[3]} suffix=${BASH_REMATCH[4]}
        rest=${BASH_REMATCH[6]}
        places=${#fraction}
        steps=0
        case $suffix in
            '' | B) [[ -z $fraction ]] || return 1 ;;
            K) steps=1 ;;
            M) steps=2 ;;
            G) steps=3 ;;
            T) steps=4 ;;
            P) steps=5 ;;
            E) steps=6 ;;
        esac
        ((steps < last_steps)) || return 1
        last_steps=$steps
        prod=$digits$fraction
        for ((s = 0; s < steps; s++)); do
            prod=$(decimal_mul "$prod" 1024)
        done
        if ((places > 0)); then
            if ((${#prod} <= places)); then
                prod=0
            else
                prod=${prod:0:${#prod}-places}
                prod=${prod#"${prod%%[!0]*}"}
                prod=${prod:-0}
            fi
        fi
        total=$(decimal_add "$total" "$prod")
    done
    printf '%s\n' "$total"
}

# Tighten only limits that are readable and looser than rind's. Bound throttling
# by the resulting hard cap; if the hard cap is unknown, only swap can change.
# Fail outside a `quest gate` scope. A proof moved to its own scope would outlive
# the gate's deadline and keep its Lean slot. The proc and cgroup roots can be
# overridden for tests.
cap_gate_scope() {
    local proc_cgroup=${RIND_PROC_ROOT:-/proc}/self/cgroup hierarchy cgroup unit norm_max=$mem_max
    norm_max=${norm_max#"${norm_max%%[!$' 	']*}"}
    norm_max=${norm_max%"${norm_max##*[!$' 	']}"}
    [[ $norm_max != 0 && -r $proc_cgroup ]] || return 1
    IFS=: read -r hierarchy _ cgroup <"$proc_cgroup" || return 1
    unit=${cgroup##*/}
    [[ $hierarchy == 0 && $unit == quest-gate-*.scope ]] || return 1

    local dir=${RIND_CGROUP_ROOT:-/sys/fs/cgroup}$cgroup
    local lock_dir=${XDG_RUNTIME_DIR:-/run/user/$(id -u)} lock_fd=''
    command -v flock >/dev/null 2>&1 || return 1
    [[ -d $lock_dir && -O $lock_dir && -w $lock_dir && ! -L $lock_dir ]] || return 1
    { exec {lock_fd}>>"$lock_dir/rind-gate-cap.lock"; } 2>/dev/null || return 1
    if ! flock "$lock_fd"; then
        exec {lock_fd}>&-
        return 1
    fi
    local name property value current bytes hard_bytes='' rc=0
    local -a limits=()
    for name in max high swap.max; do
        case $name in
            max) property=MemoryMax value=$mem_max ;;
            high)
                [[ -n $hard_bytes ]] || continue
                property=MemoryHigh value=$mem_high
                ;;
            swap.max) property=MemorySwapMax value=$swap_max ;;
        esac
        value=${value#"${value%%[!$' 	']*}"}
        value=${value%"${value##*[!$' 	']}"}
        [[ $value != 0 ]] || continue
        IFS= read -r current 2>/dev/null <"$dir/memory.$name" || continue
        [[ $current == max || $current =~ ^(0|[1-9][0-9]*)$ ]] || continue
        if [[ $value == infinity ]]; then
            bytes=$current
        else
            if ! bytes=$(parse_memory_bytes "$value" "${RIND_CGROUP_ROOT:-/sys/fs/cgroup}" "$cgroup" "$property"); then
                printf 'cap_gate_scope: invalid %s: %s\n' "$property" "$value" >&2
                [[ -z $lock_fd ]] || exec {lock_fd}>&-
                return 1
            fi
            if [[ $name == high && $hard_bytes != max ]] && gate_limit_above "$bytes" "$hard_bytes"; then
                bytes=$hard_bytes
            fi
            if gate_limit_above "$current" "$bytes"; then
                limits+=("$property=$bytes")
            else
                bytes=$current
            fi
        fi
        if [[ $name == max ]]; then
            hard_bytes=$bytes
            local anc=${cgroup%/*} anc_max
            while :; do
                if IFS= read -r anc_max 2>/dev/null <"${RIND_CGROUP_ROOT:-/sys/fs/cgroup}$anc/memory.max" &&
                    [[ $anc_max =~ ^(0|[1-9][0-9]*)$ ]] &&
                    gate_limit_above "$hard_bytes" "$anc_max"; then
                    hard_bytes=$anc_max
                fi
                [[ -n $anc && $anc != / ]] || break
                anc=${anc%/*}
            done
        fi
    done

    if ((${#limits[@]})); then
        if ! command -v systemctl >/dev/null 2>&1; then
            rc=1
        else
            systemctl --user set-property --runtime "$unit" "${limits[@]}" || rc=$?
        fi
    fi
    [[ -z $lock_fd ]] || exec {lock_fd}>&-
    return "$rc"
}
