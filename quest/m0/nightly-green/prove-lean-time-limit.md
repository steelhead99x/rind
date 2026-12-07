# [M] prove.yml's hosted lean job completes within its time and memory limits

## Goal

`.github/workflows/prove.yml`'s hosted `lean` job completes reliably within its time and memory limits on `main` pushes and scheduled runs, without weakening Lean checking or kernel replay.

Non-goals: redesigning self-hosted [release-checks](/quest/m0/release-checks/README.md) or dropping any checked theorem or replay step.

## Plan

- `prove.yml:335-365` runs `lean` on `ubuntu-24.04` (16 GiB RAM) with `timeout-minutes: 90` and `RIND_PROVE_BUILD_THREADS: "3"`. On a cache miss it runs full `admin/prove lean`, including `kernel_replay` at `LEAN_NUM_THREADS=4` (`admin/prove:1239`), which has begun hitting both the 90-minute timeout and 16 GiB RSS pressure as the Lean proof tree grew (blocking `sh/release-proved.sh` and future `main -> stable` promotion).
- Measure wall time and peak RSS per phase (`lake build` by target/subtree, quote checks, axiom guards, `kernel_replay` at 1-4 threads) on an `ubuntu-24.04`-equivalent footprint before picking the fix.
- Prefer cutting peak memory and wall time first (for example, capping `kernel_replay`'s thread count on 16 GiB hosts, splitting `lean` per target or independent subtree like `hol-light-*`, or caching Lake `.olean` build outputs) over merely raising `timeout-minutes`. Keep every Lean proof, quote check, axiom guard, and external/fresh-kernel replay running.

## Closes

- [#1595](https://github.com/kixel-ai/rind/issues/1595)

## Related

- [prove lean module check](/quest/m1/prove-lean-module-check.md) - prevents accidental non-module Lean files from regressing incremental `.olean` builds
- [release-checks](/quest/m0/release-checks/README.md) - self-hosted release verification suite
- [one-nightly](/quest/m0/nightly-green/one-nightly.md) - folds `prove` into the unified scheduled batch
