# [XS] Move xwing-tiers to m1 once its m4 blockers merge

## Goal

`quest/m4/verified/xwing-tiers.md` moves to `quest/m1/xwing-tiers.md` once its three claimed `m4` proof blockers merge and delete themselves, and `quest/m1/README.md` drops its temporary list of `m4`-held post-quantum quests.

Non-goals: modifying any of the in-flight proof PRs or moving quests before their `m4` requirements merge.

## Plan

- Five blockers from [kixel-ai/rind#1475](https://github.com/kixel-ai/rind/issues/1475) have already merged and deleted their quests (`mlkem-construction`, `mlkem1024-sampler-8x`, `mlkem-512-1024`, `avx-ifma-curve25519`, and `ml-dsa`). Decided 2026-12-06 (maintainer, `/quest-import` Round 1 Goal 8): ✅ move both `cfrg-hybrids.md` and `cnsa2-announce.md` into `quest/m1/` immediately once their proof prerequisites landed (rejected: leaving `cnsa2-announce.md` in `m4/pq`).
- The three remaining `m4` blockers required by `quest/m4/verified/xwing-tiers.md` are claimed by open PRs that delete their quests on merge:
  - `quest/m4/verified/xwing-aarch64.md` ([kixel-ai/rind#1548](https://github.com/kixel-ai/rind/pull/1548))
  - `quest/m4/verified/mlkem-vg.md` ([kixel-ai/rind#1558](https://github.com/kixel-ai/rind/pull/1558))
  - `quest/m4/verified/mlkem-portable.md` ([kixel-ai/rind#1575](https://github.com/kixel-ai/rind/pull/1575))
- Once all three PRs merge (leaving `xwing-tiers.md` with no `m4` requirements), run `quest mv quest/m4/verified/xwing-tiers.md quest/m1/xwing-tiers.md`, remove the temporary `m4`-wait paragraph from `quest/m1/README.md`, run `quest check`, and delete this quest.

## Parked

- until [kixel-ai/rind#1548](https://github.com/kixel-ai/rind/pull/1548), [kixel-ai/rind#1558](https://github.com/kixel-ai/rind/pull/1558), and [kixel-ai/rind#1575](https://github.com/kixel-ai/rind/pull/1575) merge and delete the three `m4` blockers required by `xwing-tiers.md` - `m1` cannot list `m4` quests under `## Required`, so unpark once `xwing-aarch64.md`, `mlkem-vg.md`, and `mlkem-portable.md` are gone from `quest/m4/verified/`.

## Closes

- [#1475](https://github.com/kixel-ai/rind/issues/1475)

## Related

- [X-Wing is proven on x86_64 and aarch64 with SHA3 instructions](/quest/m4/verified/xwing-tiers.md) - the remaining quest to move into `m1`
