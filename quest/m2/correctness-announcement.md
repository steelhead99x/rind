# [XS] The correctness post and rind.kixel.ai are announced

## Goal

The maintainer's second blog post, about how rind is verified, is published, and it and `rind.kixel.ai` are announced together.

## Plan

Decided 2026-11-12 (maintainer, /quest-plan): ✅ announce the site with a new post once everything feasible is formally verified (rejected: announce with rind 0.4; announce the site by itself when it goes live; no announcement). The launch post was about speed and cost and did not cover correctness, so that is the second story. ✅ "Everything feasible" is every hot tier of x86_64 and aarch64 proven (originally `m4/verified`, now split across `m1` PQ/TLS/proof-trust and `m2/verified`; rejected: m3's verification epic, which is sooner but leaves recorded gaps for the post to explain; cold tiers few machines run).

- The post claims what is proven that day and no further. The epics it waits for cover the hot tiers, so the cold tiers [m3/verified](/quest/m3/verified/README.md) plans (armv7, the legacy hashes, and x86_64 and aarch64 without AES or SHA hardware) are still unproven when it goes out, unless they landed first. It names them as the gap in its own words. The site's verified-code map (`site/src/pages/verified.astro`) does not show them: its columns are the report's hosts, and no host is a cold tier. So the post links the map for what is proven, and does not lean on it for what is not unless the map has those columns by then.
- The site is live and indexed long before this; the announcement is what sends people to it.
- As with the launch post, the maintainer writes the prose. Its charts and the pull request live in moq.dev's repository, whose quest tree plans them; the verified-code map's data, each host's `grid` in `benchmarks/report.json`, is the data to draw from.
- When the post is up, link it from the README and from the site beside the launch post, and delete this quest.
- Any post outside the maintainer's organisations is theirs to send. An agent drafts one only when asked.

## Waiting

- Maintainer (action): write and publish the post, and send the announcement. An agent cannot: the words and the accounts are the maintainer's. Check: the post is live and the announcement has been sent. (Adding the README and site links is this quest's completion work once cleared.)

## Required

- [Every rind path is proven, with the smallest trust base](/quest/m2/verified/README.md) - every remaining hot tier of x86_64 and aarch64 proven, which is as far as the post's claim goes
- [pyca/verified-garbage's proofs are vendored and checked by rind](/quest/m1/vg-proofs/README.md) - checks VG's proofs inside rind's Lake workspace and replaces hand-restated VG axioms
- [Independent external Lean kernels re-check every proof](/quest/m1/external-lean-kernels.md) - cross-checks all proofs through `nanoda_bin` and `con-ron` beside Lean's C++ kernel
- [Compiled .olean and ledger checks audit compiler overrides and kernel bypasses](/quest/m1/olean-tcb-audit.md) - closes compiler-override seams that kernels cannot see
- [No pinned theorem rests on hypotheses that cannot hold together](/quest/m1/hypothesis-witnesses.md) - rules out vacuous theorems across pinned proofs
- [TLS 1.3's post-quantum operations earn the strict ✓](/quest/m1/tls-pq-proofs/README.md) - completes hot-tier TLS PQ proofs
- [X-Wing is proven on x86_64 and aarch64 with SHA3 instructions](/quest/m1/xwing-tiers.md) - completes hot-tier X-Wing proofs
- [ML-DSA streaming Signer/Verifier and expanded PKCS#8 key loading are proven](/quest/m1/mldsa-streaming-and-pkcs8.md) - completes hot-tier ML-DSA public API proofs
- [Every hot-tier post-quantum assembly routine has a Lean constant-time proof](/quest/m1/pq-ct/README.md) - completes PQ assembly constant-time proofs
- [HPKE (including post-quantum KEMs) is proven](/quest/m1/hpke.md) - proves HPKE on x86_64 and aarch64
- [ChaCha20-Poly1305 is proven on x86_64](/quest/m1/chacha20-poly1305-x86/README.md) - completes TLS 1.3 ChaCha20-Poly1305 on x86_64
- [RSA verification and signing are proven end to end on aarch64](/quest/m1/rsa-aarch64-end-to-end.md) - completes hot-tier RSA proofs (transitively requiring `rsa-sign` and `der-keys-and-ecdsa-signatures`)
- [x86_64's other RSA Montgomery products are proven](/quest/m1/rsa-x86-mont.md) - completes x86_64 RSA Montgomery products
- [x86_64's dual RSAZ IFMA exponentiation is proven](/quest/m1/rsa-x86-ifma.md) - completes x86_64 IFMA RSA exponentiation
- [ReuseCache's ownership invariant takes a value predicate](/quest/m1/reuse-cache-owns-predicate.md) - strengthens the cached key-expansion invariant shared by ML-DSA and RSA
