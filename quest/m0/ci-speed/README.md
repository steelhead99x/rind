# Speed up post-ci-diet CI, caching, and merge-queue tail latency

## Goal

Cut post-`ci-diet` CI runner-hours, `public-async` queue waits, GitHub Actions cache quota pressure, and merge-queue tail latency across `prove.yml`, `release.yml`, `check.yml`, `queue-build.yml`, `build.yml`, `sanitizers.yml`, `lints.yml`, `miri.yml`, `nanoda.yml`, `nix-cache.yml`, `site-deploy.yml`, and `x86-cpu.yml` without weakening verification soundness, test coverage, or `ci.md` runner trust boundaries.

Non-goals: duplicating `quest/m0/ci-diet/*`, `quest/m0/proof-speed/*`, or [release-checks-speed](/quest/m4/release-checks-speed.md); moving untrusted PR or fork code onto self-hosted runners or trusted write caches; editing other repositories (`kixel-ai/quest#2466` tracks per-crate Cargo task-cache changes).

## Plan

Most quests in this group are independent and can land in parallel.

## Related

- [ci-diet](/quest/m0/ci-diet/README.md) - complementary scheduled CI diet
- [proof-speed](/quest/m0/proof-speed/README.md) - complementary Lean proof build and kernel-replay speedups
- [release-gate](/quest/m0/release-gate.md) - replaces `prove.yml` push and `release.yml` stopgaps on cutover
