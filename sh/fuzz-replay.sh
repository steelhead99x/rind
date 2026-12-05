#!/usr/bin/env bash
# Replay a fuzz target's corpus once on each CPU tier of an architecture, so
# the inputs the fuzzer found on the runner's own paths also check the others.
# Each tier denies what the one before it denied and more, walking down the
# tiers TESTING.md lists, since a faster path that needs only some of a tier's
# denied features would otherwise still run. The target must take
# `RIND_CPU_DISABLE_*`, as a build with `--cfg rind_cpu_disable` does. Extra
# arguments go to libFuzzer.
#
# Usage: sh/fuzz-replay.sh ARCH TARGET CORPUS [ARGS...]
#
# Every replay has `keys` sign once per SLH-DSA set and kind of input (ML-DSA's
# cheap arms sign every input), since an SLH-DSA signature costs seconds
# natively and most of a minute under SDE or qemu, while the corpus holds
# hundreds of keys and messages that sign; a tier's code runs with the first,
# and the fuzzing runs sign every one.
#
# ARCH is the target's: x86_64, aarch64, or armv7, whose tiers a 32-bit ARM
# host or an aarch64 host whose CPU has AArch32 runs natively where its CPU
# has their features, and under qemu-arm otherwise; or
# x86_64-sde and x86_64-sde-vaes, which run it under Intel SDE, each its own
# tier so that fuzz.yml gives each its own job.
set -euo pipefail

usage="usage: sh/fuzz-replay.sh ARCH TARGET CORPUS [ARGS...]"
arch=${1:?$usage}
target=${2:?$usage}
corpus=${3:?$usage}
shift 3

# The features each tier denies beyond the one before, and whether each
# runs under qemu-arm.
runner=()
emulate=()
case "$arch" in
    # fuzz.yml fuzzes on x86_64 itself, so this list skips the runner's own
    # paths. The tiers are: VAES without AVX-512; AVX2 and ADX without VAES or
    # the SHA extensions; Haswell's AVX2 without ADX; Sandy Bridge's AVX
    # without AVX2 or MOVBE, which reaches rind's VEX-encoded AES-GCM rather
    # than Vale's; AES-NI without AVX; SSSE3 without AES-NI; and SSE2.
    x86_64)
        tiers=(
            "avx512f avx512bw"
            "vaes sha intel"
            "adx"
            "avx2 movbe"
            "avx"
            "aes pclmulqdq sse41"
            "ssse3"
        )
        ;;
    # A runner has AVX-512, VAES, and the SHA extensions or lacks them from run
    # to run, so Diamond Rapids, which selects every path, runs them all, and
    # VAES without AVX-512 runs the next. The x86_64 replay covers the tiers
    # below. LeakSanitizer is off under SDE: see UPSTREAM.md,
    # "LeakSanitizer deadlocks under Intel SDE".
    x86_64-sde)
        runner=(env ASAN_OPTIONS=detect_leaks=0 sde -dmr --)
        tiers=("")
        ;;
    x86_64-sde-vaes)
        runner=(env ASAN_OPTIONS=detect_leaks=0 sde -dmr --)
        tiers=("avx512f avx512bw")
        ;;
    aarch64)
        tiers=(
            ""
            "sha3"
            "aes pmull sha2"
        )
        ;;
    # The crypto extension, NEON alone, and neither. A 32-bit ARM host, or an
    # aarch64 host whose CPU has AArch32, runs each tier natively whose
    # features its CPU has, as a Raspberry Pi 4's lacks the extension, and
    # the rest under qemu's `max` CPU, which has them all. arm64 Linux refuses
    # the 32-bit personality on a CPU without AArch32, as sh/armv7-tiers.sh
    # explains; there every tier runs under qemu. See UPSTREAM.md, "Some
    # GitHub arm64 runners lack AArch32".
    armv7)
        tiers=(
            ""
            "aes pmull sha1 sha2"
            "neon"
        )
        needs=("neon aes pmull sha1 sha2" "neon" "")
        features=
        case $(uname -m) in
            armv7l | armv8l) features=$(grep -m1 '^Features' /proc/cpuinfo || true) ;;
            aarch64) features=$(setarch linux32 grep -m1 '^Features' /proc/cpuinfo 2>/dev/null || true) ;;
        esac
        for i in "${!tiers[@]}"; do
            emulate[i]=$([[ -n $features ]] && echo false || echo true)
            for feature in ${needs[i]}; do
                [[ " ${features#*:} " == *" $feature "* ]] || emulate[i]=true
            done
        done
        if [[ " ${emulate[*]} " == *" true "* ]] && ! command -v qemu-arm >/dev/null; then
            echo "error: this host cannot run every armv7 tier natively and has no qemu-arm" >&2
            exit 1
        fi
        ;;
    *)
        echo "error: no CPU tiers for $arch" >&2
        exit 1
        ;;
esac

# The FIPS module refuses to load on a CPU without the features it requires
# (rind-fips/README.md), so its target stops before the first tier that
# denies one.
if [[ $(basename "$target") == fips ]]; then
    case "$arch" in
        x86_64 | x86_64-sde | x86_64-sde-vaes) required=" aes pclmulqdq adx movbe " ;;
        aarch64) required=" aes pmull sha2 " ;;
        *)
            echo "error: the FIPS module does not build for $arch" >&2
            exit 1
            ;;
    esac
    kept=()
    for tier in "${tiers[@]}"; do
        for feature in $tier; do
            if [[ $required == *" $feature "* ]]; then
                break 2
            fi
        done
        kept+=("$tier")
    done
    tiers=("${kept[@]}")
fi

deny=()
for i in "${!tiers[@]}"; do
    for feature in ${tiers[i]}; do
        deny+=("RIND_CPU_DISABLE_$feature=1")
    done
    tier_runner=("${runner[@]}")
    via=
    if [[ ${emulate[i]:-false} == true ]]; then
        tier_runner=(qemu-arm -cpu max)
        via=" under qemu-arm"
    fi
    echo "==> replaying $corpus on $arch$via denying: ${deny[*]:-nothing}" >&2
    env RIND_FUZZ_SIGN_ONCE=1 "${deny[@]}" "${tier_runner[@]}" "$target" -runs=0 "$@" "$corpus"
done
