# [M] rind's workarounds and fork changes are offered upstream

## Goal

Every `UPSTREAM.md` workaround entry not yet reported has an issue (or a PR, where the fix is small and clear) in its upstream project, and its entry links to it. Entries whose upstream has since fixed the bug have their workaround removed instead.

Every upstream under `UPSTREAM.md`'s Forks has an issue offering to upstream rind's changes to it, listed from the fork's change list, and its entry's **Offered** links to it.

Every fork fix listed under Plan's kixel-ai/rind reports has a report on kixel-ai/rind offering it, linked from its bullet.

## Plan

Planned with the maintainer on 2026-11-10: ✅ report once rind is more mature, at the maintainer's call (rejected: after rind 1.0; after m2 completes).

Extended with the maintainer on 2026-11-13: ✅ once rind is complete enough, file an issue on each upstream rind forks offering its changes, in this quest (rejected: a separate quest). Both go out under the same maturity call and in the same batch of drafts.

- These projects are outside [the orgs AGENTS.md lists](/AGENTS.md#development). Show the maintainer the batch of issue drafts and post only what they approve.
- Recheck each bug against the upstream's current release first, and search for an existing report, before drafting.
- For each fork, drop from the offer what upstream has merged since, and group the rest the way upstream would review it, such as s2n-bignum's model additions apart from rind's specs. The issue offers PRs; it does not open them.
- Decided 2026-11-18 (maintainer, /quest-complete): ✅ not yet (rejected: start reporting now); ask again once rind 0.4 ships, so reports cite a released version. The benchmark report refresh, the other condition, landed in [kixel-ai/rind#619](https://github.com/kixel-ai/rind/pull/619).

- kixel-ai/rind reports, fixes this fork made to code it took unchanged from kixel-ai/rind, so a sync does not bring the old code back:
  - OPAQUE's registration `store` and login `LoginState::finish` (`rind/src/high/opaque.rs`) stretched a server's evaluated element equal to the client's own blinded element; fixed in [steelhead99x/rind#372](https://github.com/steelhead99x/rind/pull/372) by refusing it in constant time with `Error::BadSignature` before Argon2id. RFC 9807 and RFC 9497 do not name the case. Found by the full review of steelhead99x/rind#349.

## Waiting

- Maintainer: say rind is mature enough to start reporting upstream. An agent can't judge this; it is the maintainer's view of rind's standing. Not yet, as of 2026-11-18: ask again once [rind 0.4 ships](/quest/m2/api/release-0.4.md). Clear it by removing this item.
