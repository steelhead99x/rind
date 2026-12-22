#!/usr/bin/env bash
# Run a command in one of flake.nix's named dev shells, from the workspace root:
# `sh/subshell.sh <subshell> -- <command> [args...]`.
#
# With dotfiles' `dev-shell-exec` on PATH, it reuses the checkout's cached
# `nix print-dev-env` script and evaluates the flake only when the shell may
# have changed; otherwise it runs `nix develop .#<subshell> --command`, as
# hosted CI does.
#
# Proof shells (`prove`, `hol-light`, `vg`) default to bounded memory outside
# CI on Linux with a reachable `systemd-run --user`, running in a transient
# `background.slice` scope capped by `RIND_SUBSHELL_MEMORY_HIGH` (`32G`),
# `RIND_SUBSHELL_MEMORY_MAX` (`40G`, `0` disables), and
# `RIND_SUBSHELL_SWAP_MAX` (`8G`), so one runaway proof cannot starve sibling
# builds on a shared host.
set -euo pipefail

if [ $# -lt 3 ] || [ "$2" != -- ] || [[ ! $1 =~ ^[A-Za-z0-9][A-Za-z0-9_-]*$ ]]; then
    echo "usage: sh/subshell.sh <subshell> -- <command> [args...]" >&2
    exit 2
fi
subshell=$1
shift 2

if command -v dev-shell-exec >/dev/null 2>&1; then
    # Files flake.nix reads or builds from besides itself and flake.lock, so an
    # uncommitted edit renews the cache (sh/test-subshell.sh checks this list).
    cmd=(
        dev-shell-exec
        --watch Cargo.toml --watch Cargo.lock --watch site/package.json
        --watch admin/ct-qemu-plugin.c --watch admin/ct-vartime-targets.txt
        "$subshell" -- "$@"
    )
else
    cmd=(nix develop ".#$subshell" --command "$@")
fi

case $subshell in
prove | hol-light | vg)
    if [[ ${GITHUB_ACTIONS:-} != true ]]; then
        mem_max=${RIND_SUBSHELL_MEMORY_MAX:-40G}
        mem_high=${RIND_SUBSHELL_MEMORY_HIGH:-32G}
        swap_max=${RIND_SUBSHELL_SWAP_MAX:-8G}
        bus=${RIND_SYSTEMD_BUS:-${XDG_RUNTIME_DIR:-/run/user/$(id -u)}/bus}
        if [[ $mem_max != 0 && -z ${RIND_SUBSHELL_SCOPED:-} ]] &&
            [[ $(uname -s) == Linux || -n ${RIND_SYSTEMD_BUS:-} ]] &&
            [[ -e $bus ]] && command -v systemd-run >/dev/null 2>&1; then
            export RIND_SUBSHELL_SCOPED=1
            # Ensure systemd-run --user can reach the bus even when XDG_RUNTIME_DIR is unset.
            if [[ -z ${DBUS_SESSION_BUS_ADDRESS:-} && -z ${XDG_RUNTIME_DIR:-} ]]; then
                export DBUS_SESSION_BUS_ADDRESS="unix:path=$bus"
            fi
            # Name the unit so host reports and OOM logs attribute it to rind. systemd
            # refuses a name still loaded, which a reused PID alone could repeat.
            scope=(systemd-run --user --quiet --scope --unit="rind-$subshell-$$-$RANDOM" --slice=background.slice)
            [[ $mem_high == 0 ]] || scope+=(-p "MemoryHigh=$mem_high")
            scope+=(-p "MemoryMax=$mem_max")
            [[ $swap_max == 0 ]] || scope+=(-p "MemorySwapMax=$swap_max")
            cmd=("${scope[@]}" -- "${cmd[@]}")
        fi
    fi
    ;;
esac

exec "${cmd[@]}"
