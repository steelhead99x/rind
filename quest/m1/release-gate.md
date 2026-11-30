# [M] Releases gate on CI alone

## Goal

Once the maintainer approves a release PR, it merges within a few hours with no agent or person waiting on it. CI runs the release check on the PR's head by itself and records its `release-check` status. A pass carries to a newer head that changes nothing a published crate or the release job uses, and the PR merges once the check passes on its head.

Non-goal: making the scheduled suites themselves faster.

## Plan

Why: rind 0.4.0's release (release PR [kixel-ai/rind#1058](https://github.com/kixel-ai/rind/pull/1058), 2026-11-27 to 29) needed the maintainer and an agent for about two days:

- `just release-check` is a local script that dispatches every scheduled workflow on the release PR and waits for all of them. An agent's two-hour background limit killed it twice before it recorded a status.
- Every merge to `main` rewrites the release PR, so a passed check went stale mid-run: [kixel-ai/rind#1178](https://github.com/kixel-ai/rind/pull/1178), a bench-harness bump, moved the head while ctgrind was still running.
- Mutation testing of everything since 0.3.2 needed 2 to 3 days. It is deleted, so the check runs none.

Decided 2026-11-29 (maintainer, /quest-plan):

- Goal as above ✅ (rejected: keep the release waiting on mutation testing, made faster some other way; drop the quest and keep running the check by hand).
- Merging: ✅ the maintainer approves the release PR whenever they want a release, and it merges by itself once the check passes on its head (rejected: merging whenever the check passes, which ships every green `main` and takes release timing from the maintainer; the check only reports and the maintainer merges by hand). CONTRIBUTING.md's Reviews section changes to match.
- Drift: ✅ a pass carries to a newer head when the diff between them touches no file that `cargo package --list` ships in any crate the release publishes, and none of the workflows and scripts the release job runs. Any other change reruns the check (rejected: every change reruns, which on a busy day never settles). This automates what the maintainer accepted by hand for #1178.
- A release PR that raises rind's minor version doesn't merge on approval alone while the benchmark refresh CONTRIBUTING.md's Releases section requires is missing: approval plus a passing check must not skip it. How the gate tells (the refresh quest still in the tree, or BENCHMARKS.md unchanged since the last minor release) is the implementer's call.
- A pass means every workflow the check runs passed. The maintainer held 0.4.0 for a clean run rather than accept failures in unpublished crates, so the check has no list of failures it tolerates.

Recommended, not decided:

- A workflow on the release-plz branch's pushes that calls the scheduled workflows (as reusable workflows or dispatches) and sets the status when they finish, so nothing waits on a laptop or an agent. Today's exclusions (`bench`, `dart-libraries`, Scorecard) stay, for the reasons `sh/release-check.sh` gives.
- When a run finds the drift rule satisfied, it copies the pass to the new head instead of rerunning.
- A failed check alerts the way a failed scheduled run does (`alert.yml`), and leaves the approval standing, so a fix on `main` plus the release PR's next update reruns it.
- `release.yml`'s Proofs gate is unchanged: it still waits for `prove` on `main` before anything publishes.
