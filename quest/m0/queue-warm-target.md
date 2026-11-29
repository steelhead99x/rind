# [S] Record the merge queue's mbx savings

## Goal

A second build through the shim, from a fresh checkout, records `mbx stats` hits and bytes written, and the day after the queue builds through mbx, rind-ci's disk writes are compared with the 2026-11-13 baseline.

## Plan

The shim, `queue-build.yml`'s mbx steps, and dropping `target/fips-module` are in this quest's PR. `admin/binary-size` still passes `--target-dir target/binary-size`: its rustc wrapper changes the code without changing Cargo's fingerprint, and the merge queue does not run that module (`fixtures` is a PR check). The aarch64 queue job is unchanged: the measured wear is the nixos `rind-queue` runner, and that VM is not the host whose `ci-runners.nix` collects the store.

- Pin is 1.31.0, not the plan's 1.30.0. 1.30 bypasses a target crate whose rustflags it did not model (jdx/mr-boxington#1003), and before 1.31.0 target seeding recreated a nested target directory without the `CACHEDIR.TAG` `cargo clean` needs (jdx/mr-boxington#993). rust2's queue pins the same release.
- Before review, build twice through the shim from two fresh checkouts with a scratch `MBX_CACHE_DIR` and `MBX_TARGET_ROOT`, and record the second build's `mbx stats` hits and bytes written.
- After it lands, compare the next day's rind-ci writes with the baseline (about 155 GB in 13.5 hours, about 5.7 GB a job over 27 jobs) from the container's `Consumed ... written to disk` journal lines, and note the result on the PR.
- The rind land fixer starts warm only when dotfiles' `nixos/modules/quest-land.nix` gives rind `fixerCaches.mbx` at 1.31.0 (today rind takes only `cargo`). That change is dotfiles' to plan.

## Waiting

- Maintainer (PC): run the two scratch builds on a host with Nix and mbx, and record the second build's hits and bytes on the PR. This session has neither. Check: the PR's validation names those numbers.

## Related

- [rind's dev shell builds through the shared compile cache](/quest/m2/mbx-dev-shell.md) - the shells outside this hook, and the shim's missing-cargo failure
