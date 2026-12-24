# [XS] The correctness post and rind.kixel.me are announced

## Goal

The maintainer's second blog post, about how rind is verified, is published, and it and `rind.kixel.me` are announced together.

## Plan

Decided 2026-11-12 (maintainer, /quest-plan): ✅ announce the site with a new post once everything feasible is formally verified (rejected: announce with rind 0.4; announce the site by itself when it goes live; no announcement). The launch post was about speed and cost and did not cover correctness, so that is the second story. ✅ "Everything feasible" is every hot tier of x86_64 and aarch64 proven (originally `m4/verified`, now split across `m1` PQ/TLS/proof-trust and `m2/verified`; rejected: m3's verification epic, which is sooner but leaves recorded gaps for the post to explain; cold tiers few machines run).

Decided 2026-12-22 (maintainer, `/quest-plan` `✓` audit): ✅ gate the announcement on green scheduled replays, signed `✓` foundations, and generated per-`✓` website audit pages (rejected: announcing without signed `✓` pages or green replays).

- The post claims what is proven that day and no further. The epics it waits for cover the hot tiers, so the cold tiers [m3/verified](/quest/m3/verified/README.md) plans (armv7, the legacy hashes, and x86_64 and aarch64 without AES or SHA hardware) are still unproven when it goes out, unless they landed first. It names them as the gap in its own words. The site's verified-code map (`site/src/pages/verified.astro`) does not show them: its columns are the report's hosts, and no host is a cold tier. So the post links the map for what is proven, and does not lean on it for what is not unless the map has those columns by then.
- The site is live and indexed long before this; the announcement is what sends people to it.
- As with the launch post, the maintainer writes the prose. Its charts and the pull request live in moq.dev's repository, whose quest tree plans them; the verified-code map's data, each host's `grid` in `admin/bench-report render --site`, is the data to draw from.
- When the post is up, link it from the README and from the site beside the launch post, and delete this quest.
- Any post outside the maintainer's organisations is theirs to send. An agent drafts one only when asked.

## Waiting

- Maintainer (action): write and publish the post, and send the announcement. An agent cannot: the words and the accounts are the maintainer's. Check: the post is live and the announcement has been sent. (Adding the README and site links is this quest's completion work once cleared.)

## Required

- [Every rind path is proven, with the smallest trust base](/quest/m2/verified/README.md) - every remaining hot tier of x86_64 and aarch64 proven, which is as far as the post's claim goes
- [RSA verification and signing are proven end to end on aarch64](/quest/m1/rsa-aarch64-end-to-end.md) - completes hot-tier RSA proofs
- [Public hostile-input parsers and verification/decapsulation entry points are proven panic-free in Lean](/quest/m2/tcb/panic-freedom/parsers-and-entries.md) - finishes aarch64 hostile-input panic-freedom coverage behind Rind's `✓` Rust panic-freedom claim
- [Maintainer reviews and hash-pins the foundations of today's live ✓ entries](/quest/m1/foundations/maintainer-review-current-checkmarks.md) - ensures published `✓` marks have signed human review
- [Generate readable per-✓ audit pages on the website](/quest/m1/foundations/checkmark-audit-pages.md) - publishes the exact theorem and reviewed axioms behind every `✓`
- [Enforce replay freshness on the site and add a separate constant-time badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md) - ensures green scheduled replays and unambiguous functional vs. constant-time marks before announcing
