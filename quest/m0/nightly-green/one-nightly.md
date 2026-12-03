# [L] One batched nightly entry point runs rind's scheduled suites, scoped to what changed

## Goal

One workflow, `.github/workflows/nightly.yml`, is the only scheduled entry point for rind's suites on `main`, run as kixel-ai/quest's shared nightly batch. It starts every 6 hours. Its batch step cancels its own run when no `batch`-tier suite's inputs changed since the commit of that suite's newest tested run and no `weekly` suite is due, so a skip never ends green and a commit that touches no suite's inputs (docs only, say) starts no empty run. Otherwise the run calls the other scheduled suites as reusable workflows on `main`'s head:

- each `batch`-tier suite only when its inputs changed since the commit of its newest tested run;
- each `weekly`-tier suite once a week, whether or not `main` moved, with a full, uncached pass.

Runs coalesce: at most one runs and one waits, a newer tick replaces a waiting one, and nothing cancels a running batch. No suite but `prove` runs on a push to `main`, and `prove`'s push trigger goes with the release scripts that read it ([release-gate](/quest/m0/release-checks/release-gate.md)). Batches are signal: a failing suite opens or updates its own alert, which only a later passing run of that suite resolves, and no release reads a batch's result. The suites stay dispatchable on branches as today, and are the pieces `release-checks.yml` calls ([release-gate](/quest/m0/release-checks/release-gate.md)).

Non-goals: changing what any suite checks; gating a release on a batch; the merge queue; how agents dispatch suites on branches (`sh/select-jobs.sh`).

## Plan

Decided by the maintainer in the cross-repo CI plan ([kixel-ai/quest#1154](https://github.com/kixel-ai/quest/pull/1154), `quest/m0/ci/nightly-batch.md`):

- ✅ 2026-11-30: move every repository to the 6-hour cadence now, red nightlies included (rejected: moving rind only once its nightly is green; waiting for Kixel Quest's own coalescing).
- ✅ 2026-11-30: a red nightly task blocks releases until it is fixed, with no quarantine list. On 2026-12-01 this is enforced by each release candidate running its release checks itself, not by reading batches.
- ✅ 2026-12-01: scope each batch to what changed. A suite runs only when its inputs changed since the commit it last tested (rejected: every suite in every batch, which would multiply rind's scheduled load 4 to 10 times; a longer interval).
- ✅ 2026-12-01: weekly suites stay weekly and are signal only (rejected: weekly suites in every batch; holding releases on a weekly suite's verdict).
- ✅ 2026-12-01: batches are signal and alerts only. Every release runs its release checks on its own candidate instead. This drops the nightly-green check, the newest-green cron cut, and any verdict carried across commits, which the 2026-11-30 plan had (rejected: releasing only a commit whose suites passed in batches).

These supersede two older plans where they differ, and the PR notes both:

- The [ci-speed epic](/quest/m0/ci-speed/README.md)'s 2026-11-21 "nightly/weekly batching" and its 2026-11-24 rule that "a push to main checks those [proofs] whose keys main has not passed".
- [kixel-ai/rind#1167](https://github.com/kixel-ai/rind/pull/1167) (open, finishing `merge-gate-batching`), which adds a coalesced `push` trigger to `check.yml`. `check.yml` becomes a `batch` suite `nightly.yml` calls instead, whichever lands second.

Today (from `.github/workflows/*.yml` and the scheduled runs on `main`, 2026-11-23 to 2026-11-30; job-minutes are each workflow's latest scheduled run):

- 18 cron workflows. Daily: `build` (about 1,120 job-min), `prove` (470), `coverage` (270), `python` (50), `sanitizers` (45), `Check` (21), `dart-libraries` (19), `quality lints` (10), `openssl-libraries` (8), `regenerate` (2), about 2,000 job-min a day. Weekly: `fuzz` (1,510), `ctgrind` (1,030), `miri` (620), `bench` (280), `timing` (200), `x86-cpu` (155), `ESP32-S3 SHA-256 layout` (1), `Scorecard` (1), about 3,800 job-min a week.
- `prove.yml` also runs on every push to `main` touching its paths, about 188 runs a week at about 178 job-min each, checking only the keys `main` lacks.
- Agents dispatch `prove`, `bench`, `ctgrind`, `fuzz` and `miri` on `quest/*` branches with `jobs`/`benchmarks`/`targets` inputs. That stays.

The plan:

- Add `nightly.yml` with `schedule: "0 */6 * * *"` and `workflow_dispatch`, and call kixel-ai/quest's shared batch step first. Its rules, from `nightly-batch.md`: a run is tested when it concluded `success` or `failure` with its test jobs run; a cancelled run leaves its commit untested; `schedule` runs and input-less dispatches on `main` whose `run-name` carries the batch marker count, and no other dispatch does; only the batch job gets `actions: write`; an unreadable run history fails the step. It writes the batch range (`base..head` and its PRs) to the job summary.
- Tiers:
  - `batch`: today's daily suites, `build`, `Check`, `quality lints`, `regenerate`, `sanitizers`, `coverage`, `python`, `dart-libraries`, `openssl-libraries`, and `prove`.
  - `weekly`: `fuzz`, `ctgrind`, `miri`, `bench`, `timing`, `x86-cpu`, the ESP32 check, and `prove`'s full, uncached run (every job, `spec-tests`, `vg` and `neon` included, reading no key cache).
- Each suite declares its inputs with Quest's path-pattern rules (`quest.toml`'s `paths`), always including its own workflow files and `nightly.yml`. A suite with no declared inputs runs in every batch. `prove.yml`'s `push.paths` list is its inputs today. A red suite whose inputs haven't changed isn't rerun; re-running its failed attempt on the same commit clears a flaky one, and a suite's latest attempt is its verdict. A red `weekly` suite also runs in the next batch that changes its inputs, so a fix clears its alert without waiting a week.
- `prove` in a batch runs in today's push mode, looking each key up and checking what `main` lacks. A called workflow sees its caller's event (`schedule` or `workflow_dispatch`), so `prove.yml` can no longer pick its mode from `github.event_name` (its `== 'push'` and `!= 'push'` conditions, and the `select` job's guard failing any `jobs` run on `main`): add a `mode` input (`push` for keyed, `full` for uncached) to its `workflow_call` and `workflow_dispatch`, replace every `github.event_name` check with it, and have the batch pass `push`, the weekly tier `full`, and `release-checks.yml` `push`. The `select` job's guard keeps failing any `jobs` run on `main`, whatever the mode, until [release-gate](/quest/m0/release-checks/release-gate.md) deletes `sh/release-proved.sh`: that script would otherwise accept a full-mode dispatch on `main` with `jobs: cosim` as proof of the whole release. `.github/actions/prove/action.yml`'s cache lookup also requires a `push` event, so a keyed batch would rerun every Lean and cosim job whose key is cached: have it look up any nonempty key, and full mode pass an empty one (HOL Light's lookup stays in `prove.yml`). A push run has no inputs, so while the push trigger lasts each condition reads `github.event_name == 'push' || inputs.mode == 'push'` (and its negation); [release-gate](/quest/m0/release-checks/release-gate.md) drops the event half with the trigger. Its weekly run checks everything without reading the key cache, as today's nightly does, so a stale or planted entry never hides a failure for more than a week. `release-checks.yml` scopes `prove` through Quest's task cache too ([speed](/quest/m0/release-checks/speed.md)). The `keys` job, the `Key` steps, and `admin/prove key` stay.
- The concurrency group is keyed on the ref (`nightly-${{ github.ref }}`) without `cancel-in-progress`, which gives GitHub's one-running, one-pending coalescing per ref. A run longer than the interval, such as `miri`'s 4.5 hours, coalesces on its own.
- Each suite becomes a reusable workflow (`on: workflow_call`, keeping `workflow_dispatch`, losing `schedule`), taking its runner class as an input so `release-checks.yml` can place it on our runners while batches stay on GitHub's hosted ones. `dart-libraries`, `openssl-libraries` and `python` already take `workflow_call`. A suite's own `concurrency` with `cancel-in-progress: true` keyed on `github.ref` would let one batch cancel another's suite midway, and a direct cut's `release-checks.yml` dispatch on `main` would share those groups with the batch's suites, so each would cancel the other: when called, key each suite's group on the calling workflow and `inputs.ref || github.ref` (as `python.yml` already keys on its ref input), so a called run never shares a group with another caller's, or drop `cancel-in-progress` for called runs.
- A called workflow's runs are listed under the caller, so every lookup of a suite's past runs by workflow file must read `nightly.yml`'s runs instead (or both, until the old runs' artifacts expire):
  - `bench.yml`'s previous-run download (`gh run list --workflow bench.yml --event schedule --limit 2`), which under `nightly.yml` would take the 6-hourly batch before it, where `bench` didn't run, and fail `gh run download` every week;
  - `admin/bench-report`'s `weekly`, the same query, which writes BENCHMARKS.md's CPU tiers.

  Both scan completed `nightly.yml` runs on `main` (scheduled and batch-marked dispatches) for the newest earlier run that uploaded `bench-*` artifacts (`admin/bench-report`: the newest 20 such runs), not the newest runs.
  - `sh/fuzz-corpus.sh`'s corpus restore (`actions/workflows/fuzz.yml/runs`).

  `bench`'s gate (`if: github.event_name == 'schedule'`) still sees the caller's `schedule` event, and also needs to accept the batch-marked dispatch the batch step counts.
- Keep `prove.yml`'s `push` trigger, `sh/release-proved.sh` and `release.yml`'s Proofs job working until [release-gate](/quest/m0/release-checks/release-gate.md) replaces them: it deletes the push trigger together with the script and the job, so no release falls between the two changes. Until then, while `nightly.yml` also runs `prove`, the push runs stay as they are. Keep `sh/release-check.sh` working too: once only `nightly.yml` and Scorecard keep `on.schedule`, have it dispatch the suites `nightly.yml` calls, with its `bench` and `dart-libraries` exclusions, instead of reading `on.schedule`.
- `Scorecard` keeps its own workflow and weekly cron. It scores the repository rather than testing a commit, it also runs on `branch_protection_rule`, and `ossf/scorecard-action` verifies the publishing workflow's contents through its OIDC token, so calling it from another workflow risks its published score.
- Alerts are per suite, plus one for the batch itself: a batch whose batch step or setup fails before any suite runs (an unreadable run history, a broken `nightly.yml`) alerts as the batch, while its self-cancelled skips never alert. `alert.yml` lists `nightly` (plus `Scorecard`, `Release`, `Dart release`, `Site deploy`, and `prove` while its push trigger lasts, until [release-gate](/quest/m0/release-checks/release-gate.md) removes both), and `sh/alert.sh check` with it, and posts each failed suite (called workflow) of a batch on its own, ignoring the batch step's self-cancelled runs. Its `if:` admits only `schedule`, `push` and `branch_protection_rule` events or a listed release workflow's name, so it also admits a `nightly` run whose `run-name` carries the batch marker, or a dispatched batch's failure posts nothing. `prove`'s keyed and weekly full runs are separate suites in the run history and alerts (say `prove` and `prove-full`), so a keyed pass, which skips `spec-tests`, `vg` and `neon`, never clears a full run's failure. [retire-alert-workflow](/quest/m3/retire-alert-workflow.md)'s Kixel Quest replacement keys incidents by suite and resolves one only when a later run of that suite passes; a skipped suite neither passes nor fails.
- Update TESTING.md, CONTRIBUTING.md, and the workflows' header comments that say "nightly", "daily" or "on a push to main".

Validation: once `nightly.yml` lands, its second scheduled run with `main` unchanged, or moved only by a commit touching no suite's inputs, and no weekly suite due cancels itself. A run after a commit touching only one suite's inputs runs only that suite and writes the range. A due weekly suite runs on an unchanged `main`. Two ticks during a running batch leave one waiting. `bench`'s gate and the fuzz corpus restore read the previous run's artifacts. `sh/alert.sh check` passes.

## Waiting

- kixel-ai/quest: quest/m0/ci/nightly-batch.md lands; check it is deleted on main (`gh api repos/kixel-ai/quest/contents/quest/m0/ci/nightly-batch.md` returns 404). It ships the shared batch step this quest calls ([kixel-ai/quest#1154](https://github.com/kixel-ai/quest/pull/1154)).

## Related

- [release-gate](/quest/m0/release-checks/release-gate.md) - `release-checks.yml`, which calls the suites this makes reusable and gates releases instead of the batches
- [retire-alert-workflow](/quest/m3/retire-alert-workflow.md) - replaces `alert.yml`, whose list this quest edits
- [lean-runner-memory](/quest/m0/lean-runner-memory.md) - fixes the `lean` job each batch runs
