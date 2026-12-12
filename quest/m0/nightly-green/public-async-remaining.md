# [S] Switch remaining Nix-backed async x86 jobs onto self-hosted public-async runners

## Goal

The remaining Nix-backed trusted async x86_64 Linux jobs in `.github/workflows/check.yml`, `miri.yml`, `x86-cpu.yml` (`build` and `check`), `coverage.yml` (x86_64 `native` and `portable`), `build.yml` (`wasm`, `qemu`, `portable`, and `openmls`), and `fuzz.yml` (`replay-x86_64-sde`) run on `[self-hosted, public-async]` on upstream `main` while keeping hosted Ubuntu runners on branches and forks. Non-Nix jobs (`x86-cpu.yml`'s `scope`, `coverage.yml`'s `gate`, `build.yml`'s `build`/`musl`/`android`, `sanitizers.yml`, and `fuzz.yml`'s `build`/`fuzz`/`fuzz-portable`), measurement jobs (`bench`, `timing`, `ctgrind`), releases, and non-x86 legs remain hosted. Each switched workflow's next `main` run completes on `public-async`, with before-and-after durations reported, `timeout-minutes` sized from measured runs, and any job that cannot run inside `kx-async`'s container (for example if Intel SDE hits a container restriction) kept hosted with the reason documented.

Non-goals: migrating `sanitizers.yml`, `build.yml`'s `build`/`musl`/`android`, `fuzz.yml`'s libfuzzer jobs, or the lightweight Python-only `x86-cpu.yml` `scope` and `coverage.yml` `gate` jobs into Nix shells; moving ARM/macOS/Windows, measurement, or release/publishing jobs.

## Plan

Decided 2026-12-12 (maintainer, `/quest-import` of [kixel-ai/rind#1863](https://github.com/kixel-ai/rind/issues/1863)): ✅ second phase of the Nix-backed `public-async` rollout after [public-async-canary](/quest/m0/nightly-green/public-async-canary.md), leaving Ubuntu/Docker-only jobs on hosted runners (rejected: single PR for all nine workflows; migrating non-Nix Ubuntu jobs to Nix shells).

- Apply the same upstream-`main` `runs-on` guard established in [public-async-canary](/quest/m0/nightly-green/public-async-canary.md) to:
  - `check.yml` (`check`)
  - `miri.yml` (x86_64 jobs)
  - `x86-cpu.yml` (`build`, `check`)
  - `coverage.yml` (x86_64 `native` and `portable` matrix rows, keeping `ubuntu-24.04-arm` hosted)
  - `build.yml` (`wasm`, `qemu`, `portable`, `openmls`)
  - `fuzz.yml` (`replay-x86_64-sde`)
- Guard `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0` with `if: runner.environment != 'self-hosted'` in `x86-cpu.yml`, `coverage.yml`, and `fuzz.yml` (`replay-x86_64-sde`). Nix installation already skips on self-hosted runners via `.github/actions/nix/action.yml` from [public-async-canary](/quest/m0/nightly-green/public-async-canary.md).
- Verify Intel SDE compatibility inside `kx-async`'s nspawn container on the first `main` run of `x86-cpu.yml`, `coverage.yml` (x86 native), and `fuzz.yml` (`replay-x86_64-sde`); if SDE requires a privilege the container denies, keep those SDE jobs on hosted runners and document why.
- Keep non-Nix jobs hosted (`x86-cpu.yml`'s `scope`, `coverage.yml`'s `gate`, `build.yml`'s `build`/`musl`/`android`, `sanitizers.yml`, and `fuzz.yml`'s `build`/`fuzz`/`fuzz-portable`), since `kx-async` is a NixOS container without `apt-get` or Docker and `scope`/`gate` invoke Python directly outside Nix.
- Confirm every switched workflow's next `main` run completes on `public-async`, record before-and-after durations and any jobs kept hosted, and set `timeout-minutes` from the measured durations.

## Required

- [public-async-canary](/quest/m0/nightly-green/public-async-canary.md) - validates `public-async` routing, `.github/actions/nix` self-hosted guard, and merge-queue latency under proof load first

## Closes

- [#1863](https://github.com/kixel-ai/rind/issues/1863)

## Related

- [one-nightly](/quest/m0/nightly-green/one-nightly.md) - unifying scheduled workflows later requires adding `nightly.yml@refs/heads/main` to `kixel-ai/dotfiles`' `nixos/modules/ci-public-workflows.nix` if it routes onto `public-async`
- [x86-coverage-scope](/quest/m0/nightly-green/x86-coverage-scope.md) - scopes x86 coverage reruns independently of runner placement
- [x86-cpu-slhdsa-sde](/quest/m0/nightly-green/x86-cpu-slhdsa-sde.md) - investigates SLH-DSA SDE runtime independently of runner placement
