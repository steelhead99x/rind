#!/usr/bin/env bash
# Exercise sh/armv7-tiers.sh's tier choice on stand-in hosts, with `uname`,
# `setarch`, and `getconf` stubbed, so its native Cortex-A15 opt-in is checked
# on any host.
set -euo pipefail

stubs=$(mktemp -d)
trap 'rm -rf "$stubs"' EXIT
# STUB_MACHINE is the host's `uname -m`; STUB_FEATURES its AArch32 features,
# unset for a CPU without AArch32, whose 32-bit personality setarch refuses;
# STUB_PAGESIZE the kernel's page size, 4096 unless set.
cat >"$stubs/uname" <<'STUB'
#!/usr/bin/env bash
echo "$STUB_MACHINE"
STUB
cat >"$stubs/setarch" <<'STUB'
#!/usr/bin/env bash
[[ -n "${STUB_FEATURES+set}" ]] || exit 1
echo "Features	: $STUB_FEATURES"
STUB
cat >"$stubs/getconf" <<'STUB'
#!/usr/bin/env bash
[[ "$1" == PAGESIZE ]] || exit 1
echo "${STUB_PAGESIZE:-4096}"
STUB
chmod +x "$stubs/uname" "$stubs/setarch" "$stubs/getconf"
tiers=$(realpath "$(dirname "${BASH_SOURCE[0]}")/armv7-tiers.sh")

pi5='half thumb fastmult vfp edsp neon vfpv3 tls vfpv4 idiva idivt lpae evtstrm aes pmull sha1 sha2 crc32'
pi4='half thumb fastmult vfp edsp neon vfpv3 tls vfpv4 idiva idivt lpae evtstrm crc32'
runner=(env -u CARGO_TARGET_ARMV7_UNKNOWN_LINUX_GNUEABIHF_RUNNER)
denied="${runner[*]} RIND_CPU_DISABLE_aes=1 RIND_CPU_DISABLE_pmull=1 RIND_CPU_DISABLE_sha1=1 RIND_CPU_DISABLE_sha2=1 RIND_TEST_ARM_CRYPTO_EXT=0"

# Sources the script in a subshell with the variables given, and prints each
# tier's prefix, or the script's exit status.
tiers_for() {
    # shellcheck disable=SC2016 # expanded by the inner shell
    env -u RIND_ARMV7_NATIVE_A15 -u STUB_FEATURES -u STUB_PAGESIZE PATH="$stubs:$PATH" "$@" bash -c '
        set -euo pipefail
        source "$1" 2>/dev/null
        printf "crypto=%s\ncortex_a15=%s\nno_neon=%s\n" "${crypto[*]}" "${cortex_a15[*]}" "${no_neon[*]}"
    ' _ "$tiers" || echo "exit=$?"
}

check() {
    local name=$1 expected=$2 actual
    shift 2
    actual=$(tiers_for "$@")
    if [[ "$actual" != "$expected" ]]; then
        printf 'unexpected tiers on %s:\n%s\nexpected:\n%s\n' "$name" "$actual" "$expected" >&2
        exit 1
    fi
}

qemu=$'crypto=env QEMU_CPU=max\ncortex_a15=env QEMU_CPU=cortex-a15\nno_neon=env'
check 'x86_64' "$qemu" STUB_MACHINE=x86_64
check 'aarch64 without AArch32' "$qemu" STUB_MACHINE=aarch64
check 'a Pi 4' $'crypto=env QEMU_CPU=max\ncortex_a15=env QEMU_CPU=cortex-a15\nno_neon='"${runner[*]}" \
    STUB_MACHINE=aarch64 STUB_FEATURES="$pi4"
check 'a Pi 5' $'crypto='"${runner[*]}"$'\ncortex_a15=env QEMU_CPU=cortex-a15\nno_neon='"${runner[*]}" \
    STUB_MACHINE=aarch64 STUB_FEATURES="$pi5"
check 'a Pi 5, opted out' $'crypto='"${runner[*]}"$'\ncortex_a15=env QEMU_CPU=cortex-a15\nno_neon='"${runner[*]}" \
    RIND_ARMV7_NATIVE_A15=0 STUB_MACHINE=aarch64 STUB_FEATURES="$pi5"
check 'a Pi 5, opted in' $'crypto='"${runner[*]}"$'\ncortex_a15='"$denied"$'\nno_neon='"${runner[*]}" \
    RIND_ARMV7_NATIVE_A15=1 STUB_MACHINE=aarch64 STUB_FEATURES="$pi5"
# Opted in, a host that cannot run the tier natively fails rather than taking
# qemu, as does a value the script does not know.
check 'a Pi 4, opted in' exit=1 RIND_ARMV7_NATIVE_A15=1 STUB_MACHINE=aarch64 STUB_FEATURES="$pi4"
check 'a CPU with only some of the extension, opted in' exit=1 \
    RIND_ARMV7_NATIVE_A15=1 STUB_MACHINE=aarch64 STUB_FEATURES="${pi5/ pmull/}"
check 'aarch64 without AArch32, opted in' exit=1 RIND_ARMV7_NATIVE_A15=1 STUB_MACHINE=aarch64
check 'x86_64, opted in' exit=1 RIND_ARMV7_NATIVE_A15=1 STUB_MACHINE=x86_64
check 'a Pi 5, with an unknown value' exit=1 RIND_ARMV7_NATIVE_A15=yes STUB_MACHINE=aarch64 STUB_FEATURES="$pi5"
# A kernel with 16 KiB pages, as the Pi 5's default, cannot load the armv7
# shell's libraries, so every tier stays under qemu, and the opt-in fails.
check 'a Pi 5 with 16 KiB pages' "$qemu" STUB_MACHINE=aarch64 STUB_FEATURES="$pi5" STUB_PAGESIZE=16384
check 'a Pi 5 with 16 KiB pages, opted in' exit=1 \
    RIND_ARMV7_NATIVE_A15=1 STUB_MACHINE=aarch64 STUB_FEATURES="$pi5" STUB_PAGESIZE=16384
check 'x86_64 with 16 KiB pages' "$qemu" STUB_MACHINE=x86_64 STUB_PAGESIZE=16384
