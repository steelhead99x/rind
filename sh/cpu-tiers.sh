#!/usr/bin/env bash
# Run COMMAND once for each slower CPU tier this host can be denied down to,
# with the `RIND_CPU_DISABLE_*` variables that hide its features and the
# `RIND_TEST_*` variables that fail the run that lands on the wrong path. A
# release build honours the denials only with `--cfg rind_cpu_disable`.
#
# Usage: sh/cpu-tiers.sh COMMAND [ARGS...]
#        sh/cpu-tiers.sh --build-tests
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)

if (($# == 0)) || [[ $1 == --build-tests && $# != 1 ]]; then
    echo "usage: sh/cpu-tiers.sh COMMAND [ARGS...] | --build-tests" >&2
    exit 1
fi

# Rust's name for the host's architecture, which `uname -m` gives as arm64 on
# macOS, and may give as x86_64 in an emulated Git Bash on Windows on Arm.
host=$(rustc -vV | sed -n 's/^host: //p')
case "${host%%-*}" in
    x86_64)
        # The tiers of sh/cpu-tier-table, in order.
        listed=$("$here/cpu-tier.sh" list cpu-tiers-x86_64)
        tiers=()
        while IFS= read -r tier; do tiers+=("$tier"); done <<<"$listed"
        ;;
    aarch64)
        # The tiers of sh/cpu-tier-table, in order.
        listed=$("$here/cpu-tier.sh" list cpu-tiers-aarch64)
        tiers=()
        while IFS= read -r tier; do tiers+=("$tier"); done <<<"$listed"
        ;;
    *)
        echo "error: sh/cpu-tiers.sh knows the tiers of x86_64 and aarch64 only" >&2
        exit 1
        ;;
esac

if [[ $1 == --build-tests ]]; then
    # Share the set of passed million-case implementations across nextest
    # processes, starting with the unmasked CPU.
    cctv_dir=$(mktemp -d)
    trap 'rm -f -- "$cctv_dir"/*; rmdir -- "$cctv_dir"' EXIT
    release_tests=(env RIND_TEST_MLKEM_CCTV_DIR="$cctv_dir" SLOW_TESTS=1
        RUSTFLAGS='--cfg rind_cpu_disable' cargo nextest run --release -p rind -p rind-tests --lib --test it
        --success-output=immediate cctv_accumulated detects_the_expected_cpu)
    "${release_tests[@]}"
fi

for tier in "${tiers[@]}"; do
    echo "sh/cpu-tiers.sh: $tier" >&2
    # Each tier is a list of assignments, split into words on purpose.
    read -r -a mask <<<"$tier"
    if [[ $1 == --build-tests ]]; then
        # Keep the core tests on every mask. Only the TLS and DTLS adapters
        # choose their cipher suite order themselves based on the CPU.
        tests='package(=rind) | package(=rind-tests)'
        if [[ $tier == *RIND_CPU_DISABLE_aes=1* ]]; then
            tests+=' | package(=rind-rustls) | package(=rind-dimpl) | package(=rind-str0m)'
        fi
        env "${mask[@]}" cargo nextest run --cargo-profile test-fast --workspace -E "$tests"
        env "${mask[@]}" "${release_tests[@]}"
    else
        env "${mask[@]}" "$@"
    fi
done
