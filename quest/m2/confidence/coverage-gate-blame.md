# [M] A failing nightly coverage gate lists the PRs that may have lost coverage

## Goal

When `main`'s nightly `coverage` gate fails, it runs `admin/coverage-gate blame` and uploads a report listing each newly uncovered gap alongside the candidate PRs merged since the last passing gate (marking gaps *unattributed* unless a same-host before/after check proves a PR caused them), while keeping `coverage.yml` read-only and adding zero cost to pull requests or the merge queue.

Non-goals: giving `coverage.yml` write permissions or auto-attributing runner CPU variance without same-host confirmation.

## Plan

Decided 2026-12-05 (maintainer, `/quest-run`, [kixel-ai/rind#1168](https://github.com/kixel-ai/rind/pull/1168#issuecomment-7444560144)): ✅ the nightly attributes each new coverage gap to candidate PRs from history and marks any gap with no confirmed cause *unattributed* (never drift); quest tooling with write access files follow-ups and comments on confirmed PRs, while `coverage.yml` stays read-only and uploads its report as an artifact (rejected: report only with nobody filing/commenting; no attribution, leaving manual bisection).

- Add `admin/coverage-gate blame`, taking the failing run's tier files, the last passing gate's tier files, and that run's commit. Use the source diff (`git diff` hunk line mapping between `<last green>` and `<failing>`) to map unchanged spans across revisions (so inserting lines or comments inside a function does not shift an already-uncovered branch into a false new gap) and handle edited spans separately, listing candidate commits in `<last green>..<failing>`:
  - commits touching the uncovered span (`git blame` over the range);
  - commits touching callers or tests reaching that code (`git log -G '<function name>'`, crate `tests/`, and the file's own test module);
  - for a stale `admin/coverage.allow` entry, commits changing the function or its callers.
- Map commits to PRs via squash-commit `(#N)` subjects. Treat every history match (even a lone candidate) as a lead, never a verdict: a gap is *attributed* only after same-host before/after confirmation, and otherwise stays *unattributed* with candidates listed. If the last passing run's tier artifacts expired, say so and report every gap as *unattributed*.
- Target the final workflow layout once [one-nightly](/quest/m0/nightly-green/one-nightly.md) makes `coverage` a reusable suite under `nightly.yml` (reading the newest passing `nightly.yml` coverage gate, or `coverage.yml` before that). Keep `contents: read` and upload a `coverage-blame` artifact (Markdown + JSON) on gate failure.
- Test `blame` against a fixture cut from [kixel-ai/rind#1168](https://github.com/kixel-ai/rind/pull/1168) (`run 46092106690` and the last green run before it): verify it lists `#1053`, `#1047`, and `#1102` as candidates, lists or marks *unattributed* `#1054`, `#1139`, `#1142`, and `#1032`, and never names a PR outside `<last green>..<failing>`.

## Required

- [coverage-gate-baseline](/quest/m0/coverage-gate-baseline.md) - restores a green coverage baseline first
- [one-nightly](/quest/m0/nightly-green/one-nightly.md) - settles the `nightly.yml` artifact layout that `blame` reads

## Closes

- [#1582](https://github.com/kixel-ai/rind/issues/1582)

## Related

- [merge-gate-batching](/quest/m0/ci-speed/merge-gate-batching.md) - moved checks off the merge gate into post-merge batches
