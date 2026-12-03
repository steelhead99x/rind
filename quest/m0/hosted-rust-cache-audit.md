# [S] Fix check.yml's Rust cache and prune low-ROI hosted caches

## Goal

`.github/workflows/check.yml` fingerprints the Nix dev-shell compiler and saves only on `main`, and hosted GitHub Actions Rust caches stay well below the 10 GB repository budget so they never evict `prove`'s cached proof pass keys.

## Plan

- Fix `.github/workflows/check.yml:47`: it currently invokes `Swatinem/rust-cache` directly instead of `./.github/actions/rust-cache`, so it lacks `cmd-format: nix develop . --command {0}` (fingerprinting the runner's host `rustc`/`cargo` instead of the Nix shell that runs on line 51), lacks `save-if: ${{ github.ref == 'refs/heads/main' }}` (writing multi-GB caches on branch dispatches), and lacks `key: ${{ github.workflow }}`. Switch it to `./.github/actions/rust-cache` or drop caching there if it does not repay restore/upload time.
- Audit the remaining hosted `rust-cache` entries (`build.yml` `armv7`, `portable`, `openmls`; `x86-cpu.yml` `build`, `acvp`), which consumed 9.64 GB of the 10 GB repo limit on 2026-12-01, sharing that eviction pool with `.github/actions/prove/action.yml`.
- Inspect recent workflow logs for exact hits, partial restores, restore/upload duration, and post-restore rebuild time; drop cross-run caches that do not pay for their size or time, or share a single build artifact within a run where appropriate. Record the before/after cache footprint in the PR.

## Related

- [The merge queue builds through mbx, warm across groups](/quest/m0/queue-warm-target.md) - covers self-hosted `mbx` caching rather than hosted Actions caches

## Closes

- [#1348](https://github.com/kixel-ai/rind/issues/1348)
