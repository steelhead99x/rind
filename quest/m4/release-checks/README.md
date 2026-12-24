# Every rind release candidate passes its release checks

## Goal

Nothing rind publishes ships until `release-checks.yml` passes on it: `main -> stable` promotions and backports on `stable`'s merge queue, and the daily publish from `stable`, whose bump commit adds only versions and changelogs to a commit that passed ([release-gate](/quest/m0/release-gate.md)). They are guarded by package preflight and adapter-version checks, with i686 Android running natively. The release checks are rind's nightly suites less interop and the weekly and signal-only ones; moving legs onto self-hosted/native hardware for the ~20-minute aim is tracked in [release-checks-speed](/quest/m4/release-checks-speed.md), [release-aarch32-pi](/quest/m4/release-aarch32-pi.md), and [release-s390x-ibm](/quest/m4/release-s390x-ibm.md).

Once every child here lands, this epic closes and adds a post-cutover follow-up quest to measure the release checks' wall time across the first three live release candidates.

Non-goals: a hard time limit on the release checks; gating anything on the scheduled batches, which stay signal ([nightly-green](/quest/m4/nightly-green/README.md)).

## Plan

Decided 2026-12-01 and 2026-12-02 by the maintainer (cross-repo release model in [kixel-ai/quest#1158](https://github.com/kixel-ai/quest/pull/1158), superseding closed [kixel-ai/quest#1154](https://github.com/kixel-ai/quest/pull/1154), and `/quest-run` settling [kixel-ai/rind#1384](https://github.com/kixel-ai/rind/issues/1384)):

- ✅ Every release candidate runs `release-checks.yml` on `stable`'s merge queue before shipping (reusing warm task-cache hits from `main`'s green nightly where deterministic), and stock `release-plz` runs on `stable`, since 2026-12-04 as a scheduled direct publish with no Release PR (`main -> stable` merge-commit promotion refreshed by green nightly with manual maintainer merge, plus automated `quest-sync/stable-to-main -> main` merge-commit back-sync; rejected: single-branch `release-plz-*` picks in `main`'s queue from closed #1154).
- ✅ Release checks are one reusable `release-checks.yml` that rind owns: its nightly suites minus interop and weekly-only suites. Weekly suites are signal only, and interop never gates a release.
- ✅ Self-hosted runner sharding and native hardware legs (~20-minute aim, not a hard gate) are tracked in [release-checks-speed](/quest/m4/release-checks-speed.md), [release-aarch32-pi](/quest/m4/release-aarch32-pi.md) (moved to m1 on 2026-12-10 while waiting on external runner provisioning), and [release-s390x-ibm](/quest/m4/release-s390x-ibm.md) (deprioritized further to m4 on 2026-12-21 while keeping the qemu leg).
- ✅ Drop x86_64 macOS from CI, release checks and release artifacts.

## Related

- [nightly-green](/quest/m4/nightly-green/README.md) - the scheduled batches, signal only, plus `main -> stable` Promotion PR refresh
- [release-checks-speed](/quest/m4/release-checks-speed.md) - self-hosted runner sharding and ~20-minute aim (moved to m1 while waiting on dotfiles Windows runner)
