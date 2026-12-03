# [S] Retire alert.yml and Discord workflow alerting

## Goal

Remove `.github/workflows/alert.yml`, `sh/alert.sh`, its `sh/alert.sh check` hook in `sh/dispatch.sh`, and `DISCORD_WEBHOOK` usage on `kixel-ai/rind` once `kixel.quest` monitors every run category `alert.yml` covers today (`schedule`, `push` runs including `prove` and `Site deploy` on `main`, `branch_protection_rule` runs such as `Scorecard`, and `Release`, `Dart release`, and `Site deploy` runs however triggered, plus any planned release-gate check workflow) directly from GitHub runs and routes their notifications.

Non-goals: changing which scheduled, push, deploy, or release workflows run, or modifying `kixel.quest` itself.

## Plan

Decided 2026-11-30 (maintainer, `/quest-plan` in `kixel-ai/quest`, [kixel-ai/quest#1080](https://github.com/kixel-ai/quest/pull/1080)):

- ✅ Detect failed non-PR GitHub runs directly inside `kixel.quest` across every installed repository instead of maintaining per-repo `alert.yml` workflows and `DISCORD_WEBHOOK` secrets (rejected: per-repo `POST /alerts` workflow steps; waiting for `quest.toml` coalesced nightlies).

Implementation notes:

- Before deleting, verify `kixel.quest` covers every alert category `.github/workflows/alert.yml` enforces on `kixel-ai/rind`, and preserves its noise exclusions:
  - Opens an incident at `https://kixel.quest/a/<id>` (and forwards to Discord/Web Push) for failures, `startup_failure`, and job time-limit cancellations (which GitHub reports as `cancelled` when a job hits `timeout-minutes`) across `schedule`, `push` (including `prove` and `Site deploy` on `main`), `branch_protection_rule` (`Scorecard`), and `Release`, `Dart release`, and `Site deploy` runs (plus `release-checks.yml`, planned by [release-gate](/quest/m0/release-checks/release-gate.md), if landed), and auto-resolves on recovery.
  - Once [one-nightly](/quest/m0/nightly-green/one-nightly.md) lands, keys `nightly.yml`'s incidents by suite (each called workflow), including batches Kixel Quest dispatches with the batch marker, resolves one only when a later run of that suite passes (a batch that skipped the suite resolves nothing), and opens none for the batch step's self-cancelled runs, as kixel-ai/quest's `quest/m0/ci/nightly-batch.md` plans. A failed `release-checks.yml` run on a release candidate or a direct cut alerts too.
  - Opens NO incident for superseded or hand-cancelled runs (where no job hit its time limit) or manual `workflow_dispatch` runs outside `Release`, `Dart release`, and `Site deploy`.
- Delete `.github/workflows/alert.yml` and `sh/alert.sh`.
- Remove the `sh/alert.sh check` invocation (`sh/dispatch.sh:883`), the `alert` entry in `sh/dispatch.sh`'s `module gh` path regex and comment (`sh/dispatch.sh:244-248`), the `sh/alert.sh` comment in `flake.nix`, and stale `alert.yml` comments/references in `.github/workflows/site-deploy.yml`, `.github/workflows/fuzz.yml`, and `TESTING.md`.

Tests: `just check` and `just ci` pass with `alert.yml` and `sh/alert.sh` removed and no remaining references in workflows, scripts, or docs.

## Waiting

- kixel-ai/quest: [CI-run alert detection](https://github.com/kixel-ai/quest/blob/main/quest/m0/alerts/ci-runs.md) and [alert visibility and Discord forwarding](https://github.com/kixel-ai/quest/blob/main/quest/m0/alerts/visibility.md) land and are deployed on `kixel.quest` covering all `kixel-ai/rind` non-PR run categories above (`schedule`, `push`, `branch_protection_rule`, `Release`, `Dart release`, `Site deploy`). Check both quest files are deleted from `kixel-ai/quest`'s `main`.
