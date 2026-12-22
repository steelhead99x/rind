# [M] rind's armv7 and Android ARM release legs run natively on the Pi

## Goal

The release checks' armv7 leg and Android's `arm-linux-androideabi`, `armv7-linux-androideabi` and `aarch64-linux-android` test binaries run natively on the Raspberry Pi 5 `public-aarch32` runner class, with no qemu binfmt handler involved, and each leg's time on the Pi is recorded against its qemu run. The scheduled batches keep running the same legs on GitHub's hosted runners under qemu, as kixel-ai/dotfiles' plan keeps public async work there. (`qemu (armv6)` and `qemu (armv6-softfloat)` were retired by [kixel-ai/rind#1815](https://github.com/kixel-ai/rind/pull/1815), and `python.yml` is retired by [remove-python](/quest/m0/slim-down/remove-python.md).)

Non-goals: the Pi itself, which kixel-ai/dotfiles provisions; big-endian targets ([s390x-ibm](/quest/m1/release-s390x-ibm.md)).

## Plan

Decided 2026-12-01 by the maintainer (rind's release checks): ✅ armv6/armv7 legs and Android arm/armv7/aarch64 test binaries move to a Raspberry Pi 5 `public-aarch32` runner class (rejected, in kixel-ai/dotfiles' plan: renting an Ampere Altra VM outside the tailnet fleet; keeping qemu and making armv7 signal only). The Pi's Cortex-A76 executes AArch32 at EL0, which some of GitHub's arm64 runners (`UPSTREAM.md`, "Some GitHub arm64 runners lack AArch32") and Apple silicon don't.

Decided 2026-12-01 (maintainer, /quest-run): ✅ ctgrind's `armv7-qemu` row stays on GitHub's hosted runner and is not one of the legs that move (rejected: moving it to the Pi). qemu is its measuring instrument, not an emulator for a missing CPU: `admin/ct-qemu` traces armv7's crypto-extension code through a TCG plugin because Valgrind hides that extension, so on the Pi it would still run under qemu, only slower.

Legs, with medians over 2026-11-24 to 2026-12-01 on GitHub's runners ([speed](/quest/m1/release-checks-speed.md) has the full table):

- `build.yml`'s `armv7` (27 min on `ubuntu-24.04-arm`, its CPU-tier runs partly under qemu).
- `build.yml`'s `android (arm-linux-androideabi)` (45 to 57), `android (armv7-linux-androideabi)` (37 to 41) and `android (aarch64-linux-android)` (20 to 24), which run `cross test` with qemu-user's binfmt handlers. On the Pi, build them for the target and run the test binaries natively against a bionic userspace: the NDK ships no runnable linker (its sysroot `libc.so` is a link-time stub), so use the Android system root the `cross` images give qemu today (its `/system/bin/linker` and libraries), with no qemu, or an Android container on the Pi. If neither runs, put the choice under `## Waiting` for the maintainer rather than keeping qemu.

The `public-aarch32` runner group must admit `release-checks.yml` and the suites it calls at `@main` and `@stable` across every authorized release route ([release-gate](/quest/m0/release-checks/release-gate.md)): `stable`'s merge queue (`quest-queue/stable/`) and authorized `workflow_dispatch` runs on `main` or `stable` for recovery dispatches (targeting a commit already in that branch's history, since pinning a called workflow does not change the caller ref; `rustcrypto-prev` and `dart-release.yml` are retired by [slim-down](/quest/m0/slim-down/README.md)). Give dotfiles the exact workflow paths and ref/event admission list. Each leg takes its runner from an input, so `release-checks.yml` passes `[self-hosted, public-aarch32]` and the batches pass the hosted runner they use today. Mind each leg's CPU model, since the shells assume qemu:

- The flake sets `CARGO_TARGET_*_RUNNER=qemu-arm` for 32-bit ARM targets on `aarch64-linux` (`canExecute`), so the Pi legs unset it, as `sh/armv7-tiers.sh`'s `native` prefix does.
- armv7's `cortex_a15` tier (NEON without the crypto extension) runs under `qemu-arm` unless `RIND_ARMV7_NATIVE_A15=1` runs it natively with the extension denied (`sh/armv7-tiers.sh`). The release checks' Pi leg sets it; the batches leave it unset and keep `QEMU_CPU=cortex-a15`, where an extension instruction faults.

Outside this quest's scope, noted so nothing waits on it by mistake: kixel-ai/dotfiles' `pi.md` also lists `bench`'s `native (armv7-unknown-linux-gnueabihf)` rows and `coverage`'s armv7 `measure` row, which are signal, while its runner group admits only release-check workflows at `@main` and `@stable`. They stay on hosted runners unless dotfiles widens the group.

Verify: because `release-checks.yml` calls protected-branch workflow copies (`@main`/`@stable`) and only admits authorized branch history, pre-merge validation checks workflow syntax, runner-input plumbing, and native Pi execution via local/fixture checks (`just ci`, `sh/armv7-tiers.sh` native mode without `qemu-arm`). Once this PR lands, add a tracked post-merge follow-up quest outside `m0` to verify both a live authorized `workflow_dispatch` on `main`/`stable` (direct-cut route) and a live `stable` queue candidate run every leg on the Pi with no `qemu-arm` process (`ps` or unregistered binfmt) and record each leg's Pi time beside its qemu median.

## Waiting

- kixel-ai/dotfiles: [#511](https://github.com/kixel-ai/dotfiles/pull/511) lands and `quest/m0/runner-classes/pi.md` is done, so a `public-aarch32` runner is registered in kixel-ai; check that `pi.md` is deleted from dotfiles' `main` and that `gh api orgs/kixel-ai/actions/runners --jq '.runners[] | select(.labels[].name == "public-aarch32") | .status'` prints `online`.

## Required

- [release-gate](/quest/m0/release-checks/release-gate.md) - creates `release-checks.yml`
