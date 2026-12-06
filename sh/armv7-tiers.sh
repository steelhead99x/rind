# shellcheck shell=bash disable=SC2034
# Sourced by sh/armv7.sh and `admin/coverage armv7`: sets the command prefix
# each of rind's armv7 tiers runs its tests under, `crypto`, `cortex_a15`, and
# `no_neon`, given the armv7 shell's qemu runner.
#
# The crypto extension's tier takes qemu's `max` CPU, which has it and so
# NEON. The NEON-denied tier hides NEON, and with it the extension, behind
# rind's software mask, leaving only the scalar paths. Each runs natively on
# an aarch64 host whose CPU can run it, such as most of GitHub's arm64
# runners: arm64 Linux refuses the 32-bit personality on a CPU without
# AArch32, such as Graviton 4, a VM on Apple silicon, or some of GitHub's
# arm64 runners (see UPSTREAM.md, "Some GitHub arm64 runners lack AArch32"),
# and under it /proc/cpuinfo lists the
# AArch32 features, which on a Raspberry Pi 4 lack the extension. The
# Cortex-A15 is ARMv7 with NEON but without the extension: its tier stays
# under qemu, where an instruction from the extension faults.
#
# RIND_ARMV7_NATIVE_A15=1 runs the Cortex-A15 tier natively instead, with
# the extension hidden behind rind's software mask, as the release checks'
# Pi leg does. That mask holds only where rind's dispatch honours it, which
# RIND_TEST_ARM_CRYPTO_EXT=0 checks (in the prefix, for `admin/coverage`,
# which sets no RIND_TEST_* itself), so the qemu run stays the stronger check
# and the default. Set, it fails here on a CPU whose AArch32 lacks the
# extension rather than falling back to qemu, so a leg meant to run natively
# never silently doesn't.
#
# Every tier runs natively only on a kernel with 4 KiB pages: the armv7
# shell's glibc and libgcc_s are linked for them, and a kernel with larger
# pages, such as the Raspberry Pi 5's default `kernel_2712.img` with 16 KiB,
# refuses to load them ("ELF load command address/offset not page-aligned").
# There the tiers stay under qemu, and RIND_ARMV7_NATIVE_A15=1 fails; the
# Pi 5 boots `kernel8.img` for 4 KiB pages.
native=(env -u CARGO_TARGET_ARMV7_UNKNOWN_LINUX_GNUEABIHF_RUNNER)
crypto=(env QEMU_CPU=max)
cortex_a15=(env QEMU_CPU=cortex-a15)
no_neon=(env)
case "${RIND_ARMV7_NATIVE_A15:-}" in
    '' | 0) native_a15=false ;;
    1) native_a15=true ;;
    *)
        echo "error: RIND_ARMV7_NATIVE_A15 is '$RIND_ARMV7_NATIVE_A15'; set it to 1 or leave it unset" >&2
        exit 1
        ;;
esac
has_crypto=false
page_size=$(getconf PAGESIZE 2>/dev/null || echo unknown)
if [[ "$(uname -m)" == aarch64 && "$page_size" != 4096 ]]; then
    echo "armv7: this kernel's pages are $page_size bytes, not 4096, so every tier runs under qemu" >&2
elif [[ "$(uname -m)" == aarch64 ]] && features=$(setarch linux32 grep -m1 '^Features' /proc/cpuinfo 2>/dev/null); then
    echo "armv7: the NEON-denied tier runs natively" >&2
    no_neon=("${native[@]}")
    has_crypto=true
    for feature in aes pmull sha1 sha2; do
        [[ " ${features#*:} " == *" $feature "* ]] || has_crypto=false
    done
    if [[ "$has_crypto" == true ]]; then
        echo "armv7: the crypto extension's tier runs natively" >&2
        crypto=("${native[@]}")
    fi
fi
if [[ "$native_a15" == true ]]; then
    if [[ "$(uname -m)" == aarch64 && "$page_size" != 4096 ]]; then
        echo "error: RIND_ARMV7_NATIVE_A15=1 needs a kernel with 4 KiB pages, which the armv7 shell's libraries are linked for; this one's are $page_size bytes (a Raspberry Pi 5 boots kernel8.img for 4 KiB pages)" >&2
        exit 1
    fi
    if [[ "$has_crypto" != true ]]; then
        echo "error: RIND_ARMV7_NATIVE_A15=1 needs an aarch64 host whose AArch32 has aes, pmull, sha1, and sha2; unset it to run the Cortex-A15 tier under qemu" >&2
        exit 1
    fi
    echo "armv7: the Cortex-A15 tier runs natively, with the crypto extension denied" >&2
    cortex_a15=("${native[@]}" RIND_CPU_DISABLE_aes=1 RIND_CPU_DISABLE_pmull=1 RIND_CPU_DISABLE_sha1=1 RIND_CPU_DISABLE_sha2=1 RIND_TEST_ARM_CRYPTO_EXT=0)
fi
