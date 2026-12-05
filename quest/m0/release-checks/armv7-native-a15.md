# [XS] armv7's Cortex-A15 tier has an opt-in native mode

## Goal

`sh/armv7-tiers.sh` offers an opt-in native mode for the `cortex_a15` tier (NEON without the crypto extension): on an aarch64 host that runs AArch32 code with the extension, it runs the tier's tests without `qemu-arm`, hiding the extension with `RIND_CPU_DISABLE_{aes,pmull,sha1,sha2}=1` and expecting `RIND_TEST_ARM_CRYPTO_EXT=0`. Without the opt-in the tier stays under `QEMU_CPU=cortex-a15` as today; with it, a CPU lacking AArch32 or the extension fails the run instead of falling back, so `build.yml`'s armv7 leg and the scheduled batches are unchanged. [aarch32-pi](/quest/m0/release-checks/aarch32-pi.md) turns it on for the release checks' Pi leg.

## Plan

Split out of [aarch32-pi](/quest/m0/release-checks/aarch32-pi.md) on 2026-12-05 (maintainer), so this part lands before [release-gate](/quest/m0/release-checks/release-gate.md) creates `release-checks.yml`.

- Opt in with an environment variable `sh/armv7.sh` passes through (name it in the script header), reusing the script's existing AArch32 feature probe. With the opt-in set, fail with a clear error when the probe finds no AArch32 or not all of `aes`, `pmull`, `sha1`, and `sha2`, rather than falling back to qemu, so a leg meant to run natively never silently doesn't. Under qemu an extension instruction faults, so the qemu tier stays the stronger check: the native mode relies on `rind/src/low/arm/cpu.rs` honoring the disable toggles, which `RIND_TEST_ARM_CRYPTO_EXT=0` asserts.
- [ci-speed](/quest/m0/ci-speed/README.md)'s 2026-11-17 decision (only the Cortex-A15 tier stays under qemu) still holds for CI: this mode is off unless a leg opts in, and only the release checks' Pi leg will.
- Validate by dispatching `build.yml`'s armv7 leg on the branch with the opt-in set (most `ubuntu-24.04-arm` machines run AArch32 natively with the extension; some lack AArch32, per `UPSTREAM.md`, so check `setarch linux32 true` succeeds in the run and re-dispatch if it lands on one that fails) and confirming the tier passes with no `qemu-arm` process, and once without it, unchanged. Record both runs' tier times in the PR.

## Related

- [aarch32-pi](/quest/m0/release-checks/aarch32-pi.md) - sets the opt-in on the Pi release leg
