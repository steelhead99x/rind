#!/usr/bin/env bash
# Run Kani's bounded checks on the portable backend.
# The parser harnesses supplement the mandatory unbounded Lean proofs.
# Two planted bugs check that Kani catches out-of-bounds access and overflow.
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."

mode="verify"
case "${1:-}" in
    "") ;;
    --compile-only)
        mode="compile-only"
        if (( $# != 1 )); then
            echo "usage: sh/kani.sh [--compile-only]" >&2
            exit 2
        fi
        ;;
    *)
        echo "usage: sh/kani.sh [--compile-only]" >&2
        exit 2
        ;;
esac

# Every harness Kani should report, so one it silently drops, such as one a
# cfg left out, fails the run.
declared=$(grep -rhE '^\s*#\[kani::proof\]' rind/src | wc -l)
if ((declared == 0)); then
    echo "kani: no #[kani::proof] harness under rind/src" >&2
    exit 1
fi

log=$(mktemp)
trap 'rm -f "$log"' EXIT
start=$SECONDS
# Kani cannot check assembly. Use the same portable build as sh/miri.sh.
RUSTFLAGS=$(grep -v '^#' sh/portable-rustflags)
export RUSTFLAGS

if [[ "$mode" == compile-only ]]; then
    status=0
    cargo kani -p rind --only-codegen 2>&1 | tee "$log" || status=$?
    if ((status != 0)); then
        echo "kani: compile-only failed with exit $status, after $((SECONDS - start))s" >&2
        exit 1
    fi

    # `list` reports the harnesses compiled from the package's manifest. Run it
    # from rind/ because cargo-kani's list subcommand has no package option.
    list_status=0
    listed=$(cd rind && cargo kani list 2>&1) || list_status=$?
    printf '%s\n' "$listed" >> "$log"
    total=$(awk -F'|' '$2 ~ /Total/ { gsub(/[[:space:]]/, "", $4); print $4 }' <<<"$listed" | tail -n 1)
    if ((list_status != 0)) || [[ -z "$total" ]] || ! [[ "$total" =~ ^[0-9]+$ ]] || ((total != declared)); then
        echo "kani: harness listing failed or reported ${total:-no total}, of $declared declared, after $((SECONDS - start))s" >&2
        exit 1
    fi
    echo "kani: $total harnesses compiled in $((SECONDS - start))s"
    exit 0
fi

status=0
cargo kani -p rind --output-format terse 2>&1 | tee "$log" || status=$?
seconds=$((SECONDS - start))

summary=$(grep -E '^Complete - [0-9]+ successfully verified harnesses, [0-9]+ failures, [0-9]+ total\.$' "$log" | tail -n 1 || true)
if [[ -z "$summary" ]]; then
    echo "kani: no summary line after ${seconds}s (exit $status)" >&2
    exit 1
fi
read -r verified failures total < <(sed -E 's/^Complete - ([0-9]+) [^,]*, ([0-9]+) [^,]*, ([0-9]+) .*/\1 \2 \3/' <<<"$summary")
if ((status != 0 || failures != 0 || verified != total || total != declared)); then
    echo "kani: $summary, of $declared declared, exit $status, after ${seconds}s" >&2
    exit 1
fi
echo "kani: $total harnesses verified in ${seconds}s"
