# [M] rind's fork changes and proofs are offered upstream

## Goal

Every upstream under `UPSTREAM.md`'s Forks has an issue offering to upstream rind's changes to it, listed from the fork's change list, and its entry's **Offered** links to it.

Each Lean or HOL Light proof rind wrote for code it runs (`proofs/`) is offered to the upstream that would take it, at the maintainer's call; the quests that produce them offer nothing themselves. That includes proofs since deleted that the maintainer chose to offer, such as the aarch64 SHA-512 proof, [`sha512_block_data_order_hw.ml`](https://github.com/kixel-ai/rind/blob/ae29c5d79061b89d2eff70712fc54381eddb8323/proofs/hol-light/aarch64/sha512_block_data_order_hw.ml), and the SHA-256 proof from [kixel-ai/rind#552](https://github.com/kixel-ai/rind/pull/552), offered to awslabs/s2n-bignum once [#420](https://github.com/awslabs/s2n-bignum/pull/420) merges (maintainer, 2026-11-12, on [kixel-ai/rind#661](https://github.com/kixel-ai/rind/pull/661)), which [re-audit](/quest/m2/verified/re-audit.md) hands here.

Bug reports are not this quest's: they go upstream as they are found ([CONTRIBUTING.md](/CONTRIBUTING.md#upstream)).

## Plan

Moved to m5 by the maintainer on 2026-12-03 (`/quest-run`, [#1516](https://github.com/kixel-ai/rind/pull/1516)): ✅ rind forks what it needs instead of waiting on an upstream, and quests offering its changes upstream are parked in the last milestone.

Rescoped by the maintainer on 2026-12-04 (`/quest-run`, [#1516](https://github.com/kixel-ai/rind/pull/1516)): ✅ generic bugs are reported upstream as they are found, with the maintainer's OK outside the orgs AGENTS.md lists, and this quest keeps only offering finished proofs and fork changes; asking Aeneas or Charon for features rind needs is dropped, since AGENTS.md forbids feature requests to unblock rind (rejected: deleting the offers; batching bug reports in m5).

Planned with the maintainer on 2026-11-10: ✅ offer once rind is more mature, at the maintainer's call (rejected: after rind 1.0; after m2 completes).

Extended with the maintainer on 2026-11-13: ✅ once rind is complete enough, file an issue on each upstream rind forks offering its changes, in this quest (rejected: a separate quest).

- These projects are outside [the orgs AGENTS.md lists](/AGENTS.md#development). Show the maintainer the batch of offer drafts and post only what they approve.
- For each fork, drop from the offer what upstream has merged since, and group the rest the way upstream would review it, such as s2n-bignum's model additions apart from rind's specs. The issue offers PRs; it does not open them.
- Decided 2026-11-18 (maintainer, /quest-complete): ✅ not yet (rejected: start reporting now); ask again once rind 0.4 ships. The benchmark report refresh, the other condition, landed in [kixel-ai/rind#619](https://github.com/kixel-ai/rind/pull/619).
- Decided 2026-11-29 (maintainer, after 0.4.0 shipped, on [kixel-ai/rind#897](https://github.com/kixel-ai/rind/pull/897)): ✅ still not yet (rejected: start reporting now). Ask again once rind 0.5 ships (agent's choice, since the maintainer named no trigger).
- Decided 2026-12-05 (maintainer, /quest-run, after 0.5.0 shipped): ✅ not yet; ask again once rind 0.6 ships (rejected: start offering now), since many proof PRs are still in flight and offers made now would soon be stale.
- Decided 2026-12-11 (maintainer, /quest-run, as 0.6.0 was publishing): ✅ not yet; ask again once rind 0.7 ships (rejected: start the fork offers only; start all offers now), since proof PRs such as [#1672](https://github.com/kixel-ai/rind/pull/1672), [#1355](https://github.com/kixel-ai/rind/pull/1355), [#1448](https://github.com/kixel-ai/rind/pull/1448), and [#1454](https://github.com/kixel-ai/rind/pull/1454) are still in flight.
- The fork offer drafts are in [`admin/upstream-report-drafts.md`](/admin/upstream-report-drafts.md#43-the-fork-offers) (update to include the [kixel-ai/nanoda](https://github.com/kixel-ai/nanoda) independent-recheck fork added to `UPSTREAM.md` in [kixel-ai/rind#1543](https://github.com/kixel-ai/rind/pull/1543); drop any agent-patched Aeneas/Charon fork offer unless still actively maintained per the 2026-12-22 decision in [kixel-ai/aeneas#1](https://github.com/kixel-ai/aeneas/pull/1#issuecomment-7960895184)). Recheck each against upstream on the day it is posted and link the issue from its fork's entry.

## Waiting

- Maintainer (action): once rind 0.7.0 is published on crates.io (`cargo search rind`), decide whether to start the fork and proof offers, then delete this wait; they hold until then while proof PRs are still in flight (decided 2026-12-11, maintainer, `/quest-run`, as 0.6.0 was publishing)
