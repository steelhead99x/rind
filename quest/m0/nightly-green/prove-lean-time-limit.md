# [M] Check the Lean proofs on a self-hosted runner

## Goal

`.github/workflows/prove.yml` checks the Lean proofs again (`admin/prove lean`, strict: kernel replay included) nightly and on each push to `main` that reaches them, on the larger self-hosted runner class, so they pass reliably within the job's time limit, and releases are unblocked: `sh/release-proved.sh` (or its [release-gate](/quest/m0/release-checks/release-gate.md) successor) drops its check that fails every release while `prove.yml` has no `lean` job, and waits on a passing run with the Lean job instead. The docs that now say to run `admin/prove lean` locally (`proofs/README.md`, `TESTING.md`, `CONTRIBUTING.md`, `sh/release-proved.sh`, `prove.yml`'s header) say the workflow checks them again and drop the note that releases are blocked.

Non-goals: putting the job back on GitHub's hosted runners, weakening what `admin/prove lean` checks, or duplicating open PR [kixel-ai/rind#1543](https://github.com/kixel-ai/rind/pull/1543) (external Lean kernels).

## Plan

Decided 2026-12-12 (maintainer, `/quest-run`): ✅ drop the hosted `lean` job, which hit `ubuntu-24.04`'s 90-minute limit on every run ([run 48915110912](https://github.com/kixel-ai/rind/actions/runs/48915110912)), and move full Lean onto self-hosted runners (later settled below as `public-async`; rejected: keeping the job on hosted runners behind a `--fast` driver and `.olean` caching, the 2026-12-07 plan). Decided 2026-12-12 (maintainer, [kixel-ai/rind#1833](https://github.com/kixel-ai/rind/pull/1833#issuecomment-7645566825)): ✅ block releases until this job exists (rejected: accepting the gap; requiring a recorded local `admin/prove lean` pass). Decided 2026-12-12 (maintainer, `/quest-import` of [kixel-ai/rind#1863](https://github.com/kixel-ai/rind/issues/1863)): ✅ target `azure-ci`'s `[self-hosted, public-async]` runners on upstream `main` after [public-async-canary](/quest/m0/nightly-green/public-async-canary.md) validates `prove.yml` there. The removing PR left `admin/prove key lean` and the prove action's key lookup and save in place, dropping only the action's `check: lean` branch.

- Add a `lean` job to `prove.yml` routed to `[self-hosted, public-async]` on upstream `main` (with hosted fallback or branch-dispatch handling matching [public-async-canary](/quest/m0/nightly-green/public-async-canary.md), so branch dispatches do not sit queued for 24 hours), with the `key` step and `.github/actions/prove` (restore its `check: lean` branch) as the removed job had, and a timeout from a measured strict run.
- Size `LEAN_NUM_THREADS`, `RIND_PROVE_BUILD_THREADS`, and `RIND_PROVE_TRANSLATIONS` to `kx-async`'s memory (`ci-async.slice` starts at `MemoryHigh=32G` shared across `kx-async`'s 6 runners), or leave them to `admin/prove`'s own sizing (`admin/memory-budget`) if that fits; locally one replay worker peaked at 14 GiB in 54 minutes and four at 22.6 GiB in 32. If concurrent async jobs contend on memory, coordinate a `MemoryHigh` adjustment in `kixel-ai/dotfiles`.
- Put back the push paths only the Lean check reads (`admin/lean-modules`, `admin/kernel-replay.lean`, `admin/import-dalek`, `admin/dalek-closure`, `admin/spec-tests/check-core-models`, `admin/spec-tests/list-core-models.lean`, `admin/simd-vectors.rs`, `admin/avx512-vectors.rs`), as `admin/prove`'s `result_key lean` lists them.
- Validate with one dispatched strict run and one push-to-`main` cache hit, recording wall time, queue wait, and peak RSS, and confirming `public` merge-queue latency holds under concurrent Lean load.

## Required

- [public-async-canary](/quest/m0/nightly-green/public-async-canary.md) - validates `prove.yml` on `[self-hosted, public-async]` once `kixel-ai/dotfiles#994` deploys

## Closes

- [#1595](https://github.com/kixel-ai/rind/issues/1595)

## Related

- [proof-speed](/quest/m0/proof-speed/README.md) - overarching proof speedup epic
- [external-lean-kernels](/quest/m1/external-lean-kernels.md) - runs `nanoda_bin` and `con-ron` alongside `kernel-replay` in strict mode only
- [release-checks](/quest/m0/release-checks/README.md) - self-hosted release verification suite
