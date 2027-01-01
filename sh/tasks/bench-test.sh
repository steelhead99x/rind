#!/usr/bin/env bash
# Implementation for dispatch task bench-test.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:bench-test)
            run python3 admin/bench-report-test
            run python3 admin/verified-test
            run python3 admin/apple-bytes-test
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
