# [S] rind's big-endian release leg runs natively on IBM's s390x runners

## Goal

The release checks' big-endian leg, today `build.yml`'s `qemu (s390x)` (22 minutes median, 27 at most, on `ubuntu-latest` under qemu-user), runs natively on an IBM actionspz s390x runner, on kixel-ai/rind only, and its time there is recorded against the qemu run. The scheduled batches may keep the qemu leg as signal or use the same runner, whichever the runner's terms allow.

Non-goals: the other qemu leg (riscv64), which leaves the release checks for signal ([speed](/quest/m4/release-checks-speed.md)).

## Plan

Decided 2026-12-21 (maintainer, `/quest-plan` pre-announcement audit): ✅ keep exotic CI targets (including s390x) and deprioritize this quest from `m1` to `m4` (rejected: deleting exotic CI targets).

Decided 2026-12-01 by the maintainer (rind's release checks): ✅ s390x moves to IBM's free actionspz runners. s390x covers big-endian, and i686 and armv7 cover 32-bit, so powerpc, powerpc64, riscv64, riscv64-musl and loongarch64 leave the release checks.

- Once the App is installed, find the runner label IBM assigns, and run a one-job workflow on it to confirm `uname -m` prints `s390x`.
- The leg takes its runner from an input. `release-checks.yml` passes the s390x label, and the leg runs natively, with no qemu binfmt handler. The flake has no `s390x-linux` system (only `x86_64-linux`, `aarch64-linux` and `aarch64-darwin`), its `s390x` shell is a cross toolchain for qemu, and cache.nixos.org builds nothing for s390x, so the leg installs stable Rust and `cargo-nextest` without Nix, as `build.yml`'s jobs without Nix do, and uses the runner's C compiler. It runs `sh/qemu.sh`'s package list, `cargo clippy` and `cargo nextest run` with its `CARGO_PROFILE_RELEASE_{DEBUG_ASSERTIONS,OVERFLOW_CHECKS}=true`; move them into one script both legs call, so the lists can't drift. Keep its portable-backend and big-endian expectations as the qemu leg has them.
- The runner is outside our fleet, and an outside party runs it. Before the leg uses it, check IBM's terms for which events and refs it accepts (a release candidate's push to the queue's candidate ref, and dispatches), that it runs no pull request's code, and that the job needs no secret. Record what you find in the PR.
- Record the leg's native time in [speed](/quest/m4/release-checks-speed.md)'s table.

## Waiting

- Maintainer (action): apply for IBM's free s390x runners at [IBM/actionspz](https://github.com/IBM/actionspz/issues), and once approved, install the `power-z-gha-runner` GitHub App on kixel-ai/rind only (not the whole organization). Applying and installing an App need the maintainer's GitHub account. Check: a dispatched job on the runner's label prints `s390x` for `uname -m`.

## Required

- [release-gate](/quest/m0/release-gate.md) - creates `release-checks.yml`
