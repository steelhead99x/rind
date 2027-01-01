#!/usr/bin/env bash
# Implementation for dispatch task ledger-ratchet.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:ledger-ratchet)
            ratchet_base=$merge_base
            if [[ -z "$ratchet_base" ]]; then
                ratchet_base=$(quest changed --merge-base "${QUEST_BASE:-}")
            fi
            run python3 admin/lean-modules --heartbeat-base "$ratchet_base"
            run python3 admin/panic-guard ratchet "$ratchet_base"
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
