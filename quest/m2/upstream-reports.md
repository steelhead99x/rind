# [M] rind's workarounds and fork changes are offered upstream

## Goal

Every `UPSTREAM.md` workaround entry not yet reported has an issue (or a PR, where the fix is small and clear) in its upstream project, and its entry links to it. Entries whose upstream has since fixed the bug have their workaround removed instead.

Every upstream under `UPSTREAM.md`'s Forks has an issue offering to upstream rind's changes to it, listed from the fork's change list, and its entry's **Offered** links to it.

## Plan

Planned with the maintainer on 2026-11-10: ✅ report once rind is more mature, at the maintainer's call (rejected: after rind 1.0; after m2 completes).

Extended with the maintainer on 2026-11-13: ✅ once rind is complete enough, file an issue on each upstream rind forks offering its changes, in this quest (rejected: a separate quest). Both go out under the same maturity call and in the same batch of drafts.

- These projects are outside [the orgs AGENTS.md lists](/AGENTS.md#development). Show the maintainer the batch of issue drafts and post only what they approve.
- Recheck each bug against the upstream's current release first, and search for an existing report, before drafting.
- For each fork, drop from the offer what upstream has merged since, and group the rest the way upstream would review it, such as s2n-bignum's model additions apart from rind's specs. The issue offers PRs; it does not open them.
- The fallible Zen 5 AES-GCM cache (`rind/src/low/x86_64/aes_gcm_vg.rs`) is one of this fork's changes to kixel-ai/rind. Forks does not list that upstream, so this batch still offers that fix with the other fork changes, and not as its own issue ([aes-gcm-vg-cache-alloc](/quest/m2/aes-gcm-vg-cache-alloc.md)).
- Decided 2026-11-18 (maintainer, /quest-complete): ✅ not yet (rejected: start reporting now); ask again once rind 0.4 ships, so reports cite a released version. The benchmark report refresh, the other condition, landed in [kixel-ai/rind#619](https://github.com/kixel-ai/rind/pull/619).
- Decided 2026-11-29 (maintainer, after 0.4.0 shipped, on [kixel-ai/rind#897](https://github.com/kixel-ai/rind/pull/897)): ✅ still not yet (rejected: start reporting now). Ask again once rind 0.5 ships (agent's choice, since the maintainer named no trigger).
- The drafts, and the triage of every entry, are in [`admin/upstream-report-drafts.md`](/admin/upstream-report-drafts.md), from steelhead99x's research ([steelhead99x/rind#161](https://github.com/steelhead99x/rind/pull/161)), rechecked on 2026-11-29. Recheck each draft against upstream on the day it is posted, link the issue from its entry, and delete the file once every draft is posted or dropped.

## Waiting

- Maintainer: is rind mature enough to start reporting upstream? An agent can't judge this; it is the maintainer's view of rind's standing. It was not yet on 2026-11-18 and again on 2026-11-29, after 0.4.0 shipped; ask again once rind 0.5 ships. The Tier 1 drafts in `admin/upstream-report-drafts.md` (Valgrind, cpufeatures, aws-lc's acvptool, BINSEC, rust-lang/rust) are ready for the maintainer to read.
  - Not yet (Recommended) - the latest answer; the drafts wait in the tree and get rechecked when this is asked again
  - Start with Tier 1 - approve each of the five Tier 1 drafts' text, then post them
