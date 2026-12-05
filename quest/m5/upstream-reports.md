# [M] rind's fork changes and proofs are offered upstream

## Goal

Every upstream under `UPSTREAM.md`'s Forks has an issue offering to upstream rind's changes to it, listed from the fork's change list, and its entry's **Offered** links to it. kixel-ai/rind, the upstream this fork syncs from, has an issue (or a PR) for each fork change the Plan offers it, and each bullet links to it.

Each Lean or HOL Light proof rind wrote for code it runs (`proofs/`) is offered to the upstream that would take it, at the maintainer's call; the quests that produce them offer nothing themselves. That includes proofs since deleted that the maintainer chose to offer, such as the aarch64 SHA-512 proof, [`sha512_block_data_order_hw.ml`](https://github.com/kixel-ai/rind/blob/ae29c5d79061b89d2eff70712fc54381eddb8323/proofs/hol-light/aarch64/sha512_block_data_order_hw.ml), and the SHA-256 proof from [kixel-ai/rind#552](https://github.com/kixel-ai/rind/pull/552), offered to awslabs/s2n-bignum once [#420](https://github.com/awslabs/s2n-bignum/pull/420) merges (maintainer, 2026-11-12, on [kixel-ai/rind#661](https://github.com/kixel-ai/rind/pull/661)), which [re-audit](/quest/m4/verified/re-audit.md) hands here.

Bug reports are not this quest's: they go upstream as they are found ([CONTRIBUTING.md](/CONTRIBUTING.md#upstream)).

## Plan

Moved to m5 by the maintainer on 2026-12-03 (`/quest-run`, [#1516](https://github.com/kixel-ai/rind/pull/1516)): ✅ rind forks what it needs instead of waiting on an upstream, and quests offering its changes upstream are parked in the last milestone.

Rescoped by the maintainer on 2026-12-04 (`/quest-run`, [#1516](https://github.com/kixel-ai/rind/pull/1516)): ✅ generic bugs are reported upstream as they are found, with the maintainer's OK outside the orgs AGENTS.md lists, and this quest keeps only offering finished proofs and fork changes; asking Aeneas or Charon for features rind needs is dropped, since AGENTS.md forbids feature requests to unblock rind (rejected: deleting the offers; batching bug reports in m5).

Planned with the maintainer on 2026-11-10: ✅ offer once rind is more mature, at the maintainer's call (rejected: after rind 1.0; after m2 completes).

Extended with the maintainer on 2026-11-13: ✅ once rind is complete enough, file an issue on each upstream rind forks offering its changes, in this quest (rejected: a separate quest).

- These projects are outside [the orgs AGENTS.md lists](/AGENTS.md#development). Show the maintainer the batch of offer drafts and post only what they approve.
- For each fork, drop from the offer what upstream has merged since, and group the rest the way upstream would review it, such as s2n-bignum's model additions apart from rind's specs. The issue offers PRs; it does not open them.
- Offers to kixel-ai/rind: fork changes in files this fork shares with kixel-ai/rind, which is not under Forks. They go out with this batch, once the maintainer approves it; agents do not post them.
  - Accepted 2026-12-05 (maintainer, on [steelhead99x/rind#412](https://github.com/steelhead99x/rind/pull/412)): offer a fork speedup in a file shared with kixel-ai/rind, so that upstream's weekly bench, the only source of the report's tiers, times it ([portable-sha1](/quest/m2/speed/portable-sha1.md) waits on it).
  - rind, portable SHA-1 rounds (`rind/src/low/generic/sha1.rs`, near line 87): upstream's portable SHA-1 runs its 80 rounds as four `for t in (..).step_by(5)` loops, so the schedule window gets indexed at run time. From 1200 B up it takes 1.15 to 1.26× aws-lc's integer C time for SHA-1 and up to 1.30× for HMAC-SHA-1 in [run 46185734689](https://github.com/kixel-ai/rind/actions/runs/46185734689), the `gaps.toml` portable SHA-1 entry. Fix: [steelhead99x/rind#348](https://github.com/steelhead99x/rind/pull/348) writes out all 80 rounds with a constant index each, as aws-lc's `sha1_block_data_order_nohw` does, and adds a RustCrypto differential test. With the portable row forced on a shared 2-core Xeon VM (measured in steelhead99x/rind#412), `swole sim` counts rind at 0.93 to 0.95× aws-lc's instructions from 1200 B up for SHA-1 and 0.86 to 0.94× for HMAC-SHA-1. It passes `admin/ctgrind` on the portable backend with the HMAC key and message secret. armv7 runs aws-lc's routine, so it isn't affected. This bullet is the draft; `admin/upstream-report-drafts.md` has no row for it.
- Decided 2026-11-18 (maintainer, /quest-complete): ✅ not yet (rejected: start reporting now); ask again once rind 0.4 ships. The benchmark report refresh, the other condition, landed in [kixel-ai/rind#619](https://github.com/kixel-ai/rind/pull/619).
- Decided 2026-11-29 (maintainer, after 0.4.0 shipped, on [kixel-ai/rind#897](https://github.com/kixel-ai/rind/pull/897)): ✅ still not yet (rejected: start reporting now). Ask again once rind 0.5 ships (agent's choice, since the maintainer named no trigger).
- The fork offer drafts are in [`admin/upstream-report-drafts.md`](/admin/upstream-report-drafts.md#43-the-fork-offers). Recheck each against upstream on the day it is posted and link the issue from its fork's entry.

## Waiting

- Maintainer: is rind mature enough to start offering its fork changes and proofs upstream? An agent can't judge this; it is the maintainer's view of rind's standing. It was not yet on 2026-11-18 and again on 2026-11-29, after 0.4.0 shipped; ask again once rind 0.5 ships. The s2n-bignum offer draft in `admin/upstream-report-drafts.md` is ready for the maintainer to read.
  - Not yet (Recommended) - the latest answer; the drafts wait in the tree and get rechecked when this is asked again
  - Start offering - approve each offer draft's text, then post it
