# Every rind release candidate passes its release checks

## Goal

Nothing rind publishes ships until `release-checks.yml` passes on the exact commit that ships: a release-plz pull request on its merge-queue candidate, and a direct cut on the commit it publishes. The release checks are rind's nightly suites less interop and the weekly and signal-only ones, run on our runners and on native hardware instead of emulation, and aimed at about 20 minutes. Once every child lands, this epic's own PR measures the release checks' wall time on the next three release candidates, and on a dispatch against `main` if fewer than three come in two weeks, and records it against the 20-minute aim with each leg's time.

Non-goals: a hard time limit on the release checks; gating anything on the scheduled batches, which stay signal ([nightly-green](/quest/m0/nightly-green/README.md)).

## Plan

Decided 2026-12-01 by the maintainer (cross-repo release model, [kixel-ai/quest#1154](https://github.com/kixel-ai/quest/pull/1154): `quest/m0/ci/nightly-batch.md` and `quest/m0/ci/release-candidate-checks.md`):

- ✅ Every release candidate runs the repository's release checks on itself before it ships or lands. In the maintainer's words, "run the nightly after hitting the merge button" (rejected: releasing only a commit a scheduled batch found green, the 2026-11-30 plan).
- ✅ Release checks are one reusable `release-checks.yml` that rind owns: its nightly suites minus interop and weekly-only suites. Weekly suites are signal only, and interop never gates a release.
- ✅ Aim the release checks at about 20 minutes, without a hard gate, on our self-hosted runners with aggressive caching, sharding, and native hardware in place of emulation.
- ✅ For rind: a `release-plz-*` pull request is a release pick in the `main` queue and runs `release-checks.yml` on its candidate ("run nightly after hitting the merge button on release plz"). There is no separate post-merge nightly gate.
- ✅ Drop x86_64 macOS from CI, release checks and release artifacts.

## Related

- [nightly-green](/quest/m0/nightly-green/README.md) - the scheduled batches, signal only
- [merge-gate-batching](/quest/m0/ci-speed/merge-gate-batching.md) - the `main` queue's own gate, which a release pick runs beside the release checks
