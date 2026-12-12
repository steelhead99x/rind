# [S] Measure CI and the thinner merge gate after ci-speed's changes

## Goal

Measure rind's PR wait times, hosted Actions machine-hours, and the thinner merge gate's compute per merged PR ([kixel-ai/rind#1167](https://github.com/kixel-ai/rind/pull/1167)) over 14 days of `merge_group` runs after it landed, replacing #1167's projection against the 23 groups measured before (4.8 min `Queue build / Build` and 1.7 min `Queue build / Build aarch64 Linux`) and recording the full before-and-after comparison in this PR. Every check the queue left out still runs on `main` after the merge, daily in `check.yml` or in [one-nightly](/quest/m0/nightly-green/one-nightly.md)'s batch once that lands.

## Plan

Merged with `merge-gate-batching.md` and moved to m1 on 2026-12-10 (maintainer, `/quest-plan` backlog audit) to eliminate the double 14-day measurement wait (superseding the finished `m0/ci-speed/` epic's earlier m0 placement; git history keeps its earlier baseline notes):

- ✅ CI runs no checks on pull requests (`pr-check.yml` and `pr-macos.yml` deleted); the merge queue is the only synchronous gate, while nightly, weekly, and dispatched suites run on hosted runners (maintainer, 2026-11-27).
- ✅ Keep one PR per merge group and keep `Build aarch64 Linux` gating merges (maintainer, 2026-11-29, [kixel-ai/rind#1167](https://github.com/kixel-ai/rind/pull/1167#issuecomment-7255554503); rejected: batching several PRs per group; non-gating aarch64).
- ✅ A check that moves off the gate runs as a `batch` suite of [one-nightly](/quest/m0/nightly-green/one-nightly.md)'s `nightly.yml`, not on each push to `main` (2026-12-02, [kixel-ai/rind#1377](https://github.com/kixel-ai/rind/pull/1377)). Until it lands, `check.yml`'s daily run is that batch.
- Measurement method (Actions REST API): measure per-label wait (`created_at` to `started_at`), machine-hours per workflow (against the 2026-11-12 baseline of 4,050 h / 14 days and p90 37 min wait), and every `merge_group` run's `Queue build` jobs normalized by PRs merged in the same window (`gh pr list --state merged`). Name any group whose build ran a FIPS crate's checks. [kixel-ai/rind#1746](https://github.com/kixel-ai/rind/pull/1746) switches `Build` to warm mbx builds, so split the x86_64 window at its landing and credit #1167 only with the part before it.

## Scheduled

- 2026-12-21 - 14 days of merge groups after [kixel-ai/rind#1167](https://github.com/kixel-ai/rind/pull/1167) landed
