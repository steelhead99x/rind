# [L] Gate stable with release-checks.yml and publish from it daily

## Goal

rind releases from `stable`, as `kixel-ai/quest`'s [shared contract](https://github.com/kixel-ai/quest/blob/main/quest/m0/ci/release-check-target.md) and its [rind pilot](https://github.com/kixel-ai/quest/blob/main/quest/m0/ci/spike-stable-release-plz.md) describe:

- **Gate**: every promotion and backport passes `release-checks.yml`, reported as `release-gate`, on `stable`'s queue candidate before it lands. Promotions add no version bumps beyond any set by hand on `main`, are merged by hand, and land as two-parent merge commits.
- **Publish**: once a day, or on dispatch, stock `release-plz` bumps versions directly on `stable` and publishes, breaking bumps included, with no Release PR.
- **Back-sync**: a `quest-sync/stable-to-main -> main` merge-commit PR carries the published versions and changelogs back.
- **Evidence kept**: nothing publishes without its strict proofs, a minor `rind` release still needs a fresh benchmark report, and every published crate keeps its provenance attestation.

`sh/release-check.sh`, `just release-check`, `sh/release-proved.sh`, `release.yml`'s Proofs job, `release-pr.yml`, and `prove.yml`'s `push` trigger are deleted.

Non-goals: rolling `stable` out to other repositories (`kixel-ai/quest`).

## Plan

Why: 0.4.0's release ([kixel-ai/rind#1058](https://github.com/kixel-ai/rind/pull/1058)) took the maintainer and an agent about two days, because `just release-check` went stale whenever `main` moved.

Decided 2026-12-23 (maintainer, answering [kixel-ai/quest#2198](https://github.com/kixel-ai/quest/pull/2198)):

- ✅ Raise `one-nightly` ahead of proof work and rewrite this quest with it, amending the 2026-12-22 move to `m4` in [kixel-ai/rind#2564](https://github.com/kixel-ai/rind/pull/2564) (rejected: leaving both in `m4`).
- ✅ A second `quest-land` watcher on the existing bot, with `base = "stable"`, lands `stable`, and the [`stable` candidate rule](https://github.com/kixel-ai/rind/rules/29326626) switches from the Kixel Quest App to that bot (rejected: building on the Kixel Quest App, which would hold the pilot until its queue serves `stable`).

Decided 2026-12-04 (maintainer, recorded in the [shared contract](https://github.com/kixel-ai/quest/blob/main/quest/m0/ci/release-check-target.md) by [kixel-ai/quest#1376](https://github.com/kixel-ai/quest/pull/1376)), replacing this quest's Release PR, bump-only fast path and App-recorded checks:

- ✅ Publish from `stable` on a schedule plus dispatch. Amended 2026-12-23 (maintainer): ✅ once a day at most (rejected: every 6 hours).
- ✅ Push every bump, breaking ones included, directly to `stable` through the release App's bypass. The manual promotion merge already chose it.
- ✅ The Promotion PR previews each crate's next version with breaking bumps marked.

The same day the maintainer [retired](https://github.com/kixel-ai/quest/blob/main/quest/README.md) `quest check --release` ([kixel-ai/quest#1391](https://github.com/kixel-ai/quest/issues/1391)), so milestones themselves gate no release (an unrelated open `m0` quest never holds one); a release still waits on the explicit blockers its release quest lists under `## Required` (for `0.6.0`, [unwedge-rind-0-6-0-release](/quest/m0/unwedge-rind-0-6-0-release.md)'s `## Required`, including [bench-report-refresh](/quest/m0/bench-report-refresh.md)).

Still standing (maintainer, 2026-11-09, 2026-11-29 and 2026-12-02):

- ✅ Releases gate on CI alone, and a pass means every job passed, with no tolerated failures.
- ✅ A release raising `rind`'s minor version needs the benchmark refresh `docs/releases.md` describes.
- ✅ Weekly suites are signal-only.

The plan:

- **`release-checks.yml`** (`workflow_call` with `ref`, plus `workflow_dispatch` for a commit already on `main` or `stable`) calls each of [`nightly.yml`](/.github/workflows/nightly.yml)'s gating suite workflows directly (`build.yml`, `check.yml`, `lints.yml`, `prove.yml`, `regenerate.yml`, `sanitizers.yml` — not through `nightly.yml`), passing each its `ref` and `runner` inputs plus `tier: full` (their `workflow_call` default) on `build.yml` and `sanitizers.yml` so release checks run every leg, with `prove` in `mode: strict`, and ends in one `release-gate` result that fails unless every job succeeded. A push to `quest-queue/stable/candidate` runs it. Alert on a failed dispatch; a candidate's failure stays on its PR.
- **Extra checks by candidate**:
  - A promotion fails when its preview names another `stable` tip or latest release.
  - It fails when its preview raises `rind` to the minor version [bench-report-refresh](/quest/m0/bench-report-refresh.md) still names, since that quest moves on to the next minor only once its refresh lands.
  - It fails while a crate it would publish has no version on crates.io, since trusted publishing cannot create one.
  - A backport fails `cargo-semver-checks` on any breaking change.
- **Landing**: Quest's queue already lands both sync PRs as two-parent merges ([kixel-ai/quest#2343](https://github.com/kixel-ai/quest/pull/2343)), so this needs no landing route of its own. The new watcher treats `release-gate` as [candidate-only](https://github.com/kixel-ai/quest/blob/main/docs/merge-queue.md#the-watchers-own-queue).
- **Scheduled publish**: a daily schedule on `main`, timed ahead of the daily batch so its promotion refresh sees the new release (a publish dispatched later leaves an open promotion stale until the next batch), dispatches `release.yml` on `stable`, waits, and takes its conclusion. `release.yml` keeps its name and `publish` environment, which crates.io trusts, and that environment deploys only from `stable`. One run at a time, it:
  1. Finishes an earlier run's own bump commit whose versions crates.io or the tags lack, from that commit. A version set by hand on `main` is not one: it was set by an ungated commit, so it goes through the steps below from `stable`'s tip.
  2. Runs `release-plz update` with full dependency updates off, on warm `mbx`. Refuses the bump if it changes anything but versions, workspace lockfile entries and changelogs, fails `sh/adapter-versions.sh`, or fails to `cargo package` the whole bumped set in one run before anything is pushed or uploaded: every crate `sh/crates.sh` lists that `.release-plz.toml` neither holds nor keeps Git-only, each verified against its siblings' new versions. `sh/release.sh` packages each crate only as it publishes it, so today a late failure strands the crates before it. The check also runs locally without registry credentials.
  3. Requires a successful `release-gate` from GitHub Actions on the bump's exact parent. This replaces `sh/release-proved.sh` as the proof gate, since the bump skips the queue.
  4. Pushes only that commit. A push rejected because `stable` moved publishes nothing, and the next run retries.
  5. Runs `release-plz release`, without `release_always = false`, copying any migration notes from the Promotion PR into the release notes.
- **Provenance**: keep `sh/cargo-publish.sh`'s verified archives, the attestation steps, the failure on a missing attestation, and `crate-attest.yml`, which must accept commits on `stable`. Move `sh/release-check.sh --check`'s attestation fixtures into their own check before deleting that script.
- **First versions** published by hand: `docs/releases.md` requires a passing `release-checks.yml` dispatch for the exact source commit on `main`, before the promotion that carries the crate.
- **Back-sync**: on every push to `stable`, bump pushes included, open or update the PR when merging `stable` changes `main`'s tree or conflicts, else close a stale one. Repair it by the [2026-12-13 decision](https://github.com/kixel-ai/quest/pull/1978#issuecomment-7677219460).
- **Cutover**: close any open release PR from `main`, and rewrite the release guide in `docs/releases.md`, moving the maintainer's version review from the release PR to the Promotion PR's preview.

Tests: the publish does nothing when `stable` has nothing new or its push is rejected, resumes its own unpublished bump after `stable` moved, publishes a hand-set version only from a gated tip, and refuses a bump with any other change, an unproven parent, or an adapter that fails to package against its core crate's new version; a promotion with a stale preview, a benchmark refresh still due, or a crate new to crates.io fails; a failed attestation still fails the job. The live promotion, publish, backport and back-sync belong to Quest's pilot, which needs this landed first.

## Waiting

- kixel-ai/dotfiles: the `stable` settings and the second watcher are live: the existing bot, not the Kixel Quest App, may push the `stable` candidate; it and the release App (today the same App) may push `stable`; `publish` deploys from `stable`; and the runner groups admit the release suites from `stable` as well as `main`. Require `release-gate` only after a real candidate reports it. Check the two public rules with `gh api repos/kixel-ai/rind/rulesets/29326626 --jq .bypass_actors` and `gh api repos/kixel-ai/rind/rulesets/28552342 --jq .bypass_actors`, both of which must list App 1039466.
