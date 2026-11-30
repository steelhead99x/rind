# [XS] The event policy covers queue-pr.yml, and both sides of the queue pass live

## Goal

`repo-settings check` reports no drift for kixel-ai/rind. Its `Pull request target` Actions event policy covers only `.github/workflows/queue-pr.yml` and allows only `pull_request_target`, so pull requests still get their queue contexts after GitHub blocks `pull_request_target` on 2026-12-02. Since `queue.yml` runs only for `merge_group`, the policy doesn't cover it. On the real surface, a same-repo PR and a fork PR each show `Queue build / Build` and `Queue build / Build aarch64 Linux` skipped from `Queue (pull request)` and enter the queue, and a merge group passes on `queue.yml` alone.

## Plan

[kixel-ai/rind#1239](https://github.com/kixel-ai/rind/pull/1239) moved the pull request side into `queue-pr.yml`. [kixel-ai/dotfiles#441](https://github.com/kixel-ai/dotfiles/pull/441) lists it in `PULL_REQUEST_WORKFLOWS`, rewrites the `EVENT_POLICY` comment that cited rind's `merge_group`, and lets its `Queue guard` stay on GitHub's runners (`HOSTED_GATES`).

Agent: m0, because Dec 2's cutover blocks queue admission unless the policy names `queue-pr.yml`.

- Once dotfiles#441 lands, run `bin/repo-settings check --org kixel-ai` from dotfiles' `main`. rind should show one fixable line, `Pull request target Actions policy is different`. Fix it with `bin/repo-settings apply --org kixel-ai`, after confirming that every other fixable line it would apply is wanted, since apply fixes the whole org. Then check again and confirm rind has no drift.
- If this runs after 2026-12-02, GitHub blocked every PR event between rind#1239 landing and the apply, pushes to older PRs included, and applying the policy replays none. So edit the title or body of every open PR to `main` whose current head lacks either required queue context, however old the PR is, so it gets them from `queue-pr.yml`.
- The stall this guards against, a fork PR on a live group's commit hiding that group's contexts, wasn't reproduced: that takes a live group and holds it until it times out. The fix rests on GitHub's documented rule that it reads only the latest check suite of each workflow on a commit.

## Waiting

- kixel-ai/dotfiles: [#441](https://github.com/kixel-ai/dotfiles/pull/441) lands; check with `gh pr view 441 -R kixel-ai/dotfiles --json state`.

## Related

- [The merge queue builds through mbx, warm across groups](/quest/m0/queue-warm-target.md) - also edits the queue's workflows
