# Every rind release candidate passes its release checks

## Goal

Nothing rind publishes ships until `release-checks.yml` passes on the exact commit that ships: `main -> stable` promotions and backports on `stable`'s merge queue, stock `release-plz` releases on `stable` (taking the bump-only fast path once `stable` is verified), and direct cuts on the commit they publish. The release checks are rind's nightly suites less interop and the weekly and signal-only ones, run on our runners and on native hardware instead of emulation, and aimed at about 20 minutes.

Once every child lands, this epic closes immediately (so `quest/m0/` does not block the first live promotions into `stable`) and files a post-cutover follow-up issue (tracked outside `m0`) to measure the release checks' wall time across the first three live release candidates against the 20-minute aim with each leg's time.

Non-goals: a hard time limit on the release checks; gating anything on the scheduled batches, which stay signal ([nightly-green](/quest/m0/nightly-green/README.md)); holding `quest/m0/` open for post-cutover release measurements.

## Plan

Decided 2026-12-01 and 2026-12-02 by the maintainer (cross-repo release model in [kixel-ai/quest#1158](https://github.com/kixel-ai/quest/pull/1158), superseding closed [kixel-ai/quest#1154](https://github.com/kixel-ai/quest/pull/1154), and `/quest-run` settling [kixel-ai/rind#1384](https://github.com/kixel-ai/rind/issues/1384)):

- ✅ Every release candidate runs `release-checks.yml` on `stable`'s merge queue before shipping (reusing warm task-cache hits from `main`'s green nightly where deterministic), and stock `release-plz` runs on `stable` with a bump-only fast path (`main -> stable` merge-commit promotion refreshed by green nightly with manual maintainer merge, plus automated `quest-sync/stable-to-main -> main` merge-commit back-sync; rejected: single-branch `release-plz-*` picks in `main`'s queue from closed #1154).
- ✅ Release checks are one reusable `release-checks.yml` that rind owns: its nightly suites minus interop and weekly-only suites. Weekly suites are signal only, and interop never gates a release.
- ✅ Aim the release checks at about 20 minutes, without a hard gate, on our self-hosted runners with aggressive caching, sharding, and native hardware in place of emulation.
- ✅ Drop x86_64 macOS from CI, release checks and release artifacts.

## Related

- [nightly-green](/quest/m0/nightly-green/README.md) - the scheduled batches, signal only, plus `main -> stable` Promotion PR refresh
- [merge-gate-batching](/quest/m0/ci-speed/merge-gate-batching.md) - the `main` queue's own fast gate
