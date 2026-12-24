# [S] Confirm the first queue-landed release on its exact commit

## Goal

Verify that GitHub, strict Lean selection, the proof gate and stock `release-plz` agree on the first release commit landed by Kixel Quest after [the queue fix](https://github.com/kixel-ai/quest/pull/2185).

## Plan

On 2026-12-18, GitHub’s `commits/{sha}/pulls` returned exactly one merged PR into main for each queue landing. Both `head.sha` and `merge_commit_sha` matched the queried commit for [#2211](https://github.com/kixel-ai/rind/pull/2211) ([5200d57](https://github.com/kixel-ai/rind/commit/5200d57b2b1344ce44ac48ffee0c3f67c359251f)) and [#2208](https://github.com/kixel-ai/rind/pull/2208) ([6424f87](https://github.com/kixel-ai/rind/commit/6424f8777f4b0fcea3982dd64a2f227f225dc6f8)). These lookups cannot establish when the association first became visible to push workflows.

In the [no-publish rehearsal](https://github.com/kixel-ai/rind/pull/2216), all three checks skipped #2211 and a commit with no associated PR. All three recognized the earlier release [#1555](https://github.com/kixel-ai/rind/pull/1555) ([ee602d5](https://github.com/kixel-ai/rind/commit/ee602d557167aab99e44ab8999a033a0c0742754)). The gate rejected its cancelled proof run. With simulated job results, it accepted successful Lean and rejected skipped Lean. Neither queue landing was a release.

AFK advisor decision, 2026-12-18: watch the first actual release rather than landing a synthetic `release-plz-*` PR that could publish pending versions. This replaces the Dec 17 plan to observe both properties together before landing. It clears only the queue rehearsal prerequisite. The maintainer still controls release approval and the normal release checks still apply.

On the first release push, use the landed SHA, even if a later commit is already on main:

1. Assert that `gh api repos/kixel-ai/rind/commits/$sha/pulls` returns the expected merged PR from a `release-plz-*` branch into main with `merge_commit_sha == $sha`. An empty or mismatched result fails this check even if Release is green.
2. Check the push's prove run selected `lean` and that Release → Proofs logged the release SHA and a passing prove run with successful Lean on matching inputs. A skipped gate is a failure.
3. Verify Release → Plz recognized that same commit and the release tags point to it. Record run links and the SHA. Investigate any disagreement before retrying publication.

## Waiting

- kixel-ai/rind: [0.6.0 release PR](https://github.com/kixel-ai/rind/pull/1830) or its successor lands through the queue. Check the merged PR and both push runs as above.

## Closes

- [#2201](https://github.com/kixel-ai/rind/issues/2201)

## Related

- [release-gate](/quest/m0/release-gate.md) - will eventually delete these PR lookups once its stable-branch prerequisites land
