# Review follow-ups for steelhead99x/rind fork PRs

## Goal

Land each fork PR the review notes cover, one quest per PR or small group, in the order below. Nothing goes to upstream until the maintainer says so.

## Plan

Nothing remains. The adapter mutation campaigns #23 left (a whole `rind-aws-lc-rs` x86_64 campaign and the aarch64 ones) were dropped when upstream deleted mutation testing ([kixel-ai/rind#1208](https://github.com/kixel-ai/rind/pull/1208), 2026-11-29), which the fork takes in its upstream sync (#379).

Landed or closed, their quests deleted: #118, #82, #69, #94, #85 (by #181), #87 (by #340), and #23 (66afd139e) landed; #84 (fork #154 and upstream kixel-ai/rind#856), #79 (the maintainer rejected its twin, kixel-ai/rind#790, for under 1%), and #102 (closed for upstream kixel-ai/rind#794) were superseded. #76, #39, #64, #117, #106, and #107 merged. #119 is closed: fork `main` already has its fix.

Many PRs sit on a stacked base such as `fork/bench-report`; check a PR's base before retargeting it, because that pulls in the whole stack.

Rules from the review notes:

- Work only on the fork PR branch. Do not push to `up/*` branches.
- Merge upstream changes; never rebase or force-push.
- Merge upstream main only after a clean second review.
- Commit author and committer: steelhead99x.
- Leave the core zeroing ml_dsa Mac failure to upstream #803.
