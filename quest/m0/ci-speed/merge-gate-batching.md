# [S] The thinner merge gate's compute per merged PR is measured

## Goal

The merge queue's measured compute per merged PR, before and after [kixel-ai/rind#1167](https://github.com/kixel-ai/rind/pull/1167) thinned the gate to the tests and quick lints, replaces that PR's projection: `Queue build / Build` and `Queue build / Build aarch64 Linux` minutes per merged PR from at least 14 days of merge groups after it landed, against the 23 groups it measured before (4.8 and 1.7 min). Every check the queue left out (the rest of `rs` past its tests, and the slower modules) still runs on `main` after the merge, daily in `check.yml` or in [one-nightly](/quest/m0/nightly-green/one-nightly.md)'s batch once that lands.

## Plan

Planned with the maintainer on 2026-11-27 (`/quest-run`), who asked for less compute to merge and for batched tests, such as nightly runs, instead. [kixel-ai/rind#1167](https://github.com/kixel-ai/rind/pull/1167) stopped the queue's `rs` at the tests on both arches and left the rest to `check.yml`'s nightly `just ci --all`.

- ✅ Keep one PR per merge group and keep `Build aarch64 Linux` gating merges (maintainer, 2026-11-29, [kixel-ai/rind#1167](https://github.com/kixel-ai/rind/pull/1167#issuecomment-7255554503); rejected: batching several PRs per group; non-gating aarch64). GitHub builds one merge group per queued PR whatever the merge limits, so groups would save no build.
- ✅ A check that moves off the gate runs as a `batch` suite of [one-nightly](/quest/m0/nightly-green/one-nightly.md)'s `nightly.yml`, not on each push to `main` (2026-12-02, [kixel-ai/rind#1377](https://github.com/kixel-ai/rind/pull/1377); rejected: [kixel-ai/rind#1167](https://github.com/kixel-ai/rind/pull/1167)'s first approach, a coalesced `push` run of `check.yml`). Until it lands, `check.yml`'s daily run is that batch.
- Measure with the Actions REST API: every `merge_group` run's `Queue build` jobs, normalized by the PRs merged in the same window (`gh pr list --state merged`). Name any group whose build ran a FIPS crate's checks, which the queue still runs when those crates change.

## Scheduled

- 2026-12-21 - 14 days of merge groups after the thinner gate lands; move it later if it lands after 2026-12-07

## Related

- [The merge queue builds through mbx, warm across groups](/quest/m0/queue-warm-target.md) - removes the cold test build, the rest of the queue's time
