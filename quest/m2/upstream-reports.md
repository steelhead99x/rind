# [M] rind's workarounds and fork changes are offered upstream

## Goal

Every `UPSTREAM.md` workaround entry not yet reported has an issue (or a PR, where the fix is small and clear) in its upstream project, and its entry links to it. Entries whose upstream has since fixed the bug have their workaround removed instead.

Every upstream under `UPSTREAM.md`'s Forks has an issue offering to upstream rind's changes to it, listed from the fork's change list, and its entry's **Offered** links to it.

kixel-ai/rind, the upstream this fork syncs from, has an issue (or a PR, where the fix is small and clear) for each finding under the Plan's kixel-ai/rind reports, and each bullet links to it.

## Plan

Planned with the maintainer on 2026-11-10: ✅ report once rind is more mature, at the maintainer's call (rejected: after rind 1.0; after m2 completes).

Extended with the maintainer on 2026-11-13: ✅ once rind is complete enough, file an issue on each upstream rind forks offering its changes, in this quest (rejected: a separate quest). Both go out under the same maturity call and in the same batch of drafts.

- These projects are outside [the orgs AGENTS.md lists](/AGENTS.md#development). Show the maintainer the batch of issue drafts and post only what they approve.
- Recheck each bug against the upstream's current release first, and search for an existing report, before drafting.
- For each fork, drop from the offer what upstream has merged since, and group the rest the way upstream would review it, such as s2n-bignum's model additions apart from rind's specs. The issue offers PRs; it does not open them.
- The fork allocates the optional Zen 5 AES-GCM cache (`rind/src/low/x86_64/aes_gcm_vg.rs`) fallibly: if allocation fails, that key runs BoringSSL's kernel instead of aborting, including for a record whose tag is invalid. kixel-ai/rind, where that file came from, is not under Forks, so this batch still offers kixel-ai/rind that fix, and not as its own issue.
- kixel-ai/rind reports: findings in files this fork takes unchanged from kixel-ai/rind, accepted in the fork and reported upstream instead of patched, so later syncs do not conflict.
  - Accepted 2026-12-03 (maintainer, on [steelhead99x/rind#379](https://github.com/steelhead99x/rind/pull/379), the 8ece10bb sync, whose reviewers found them in files byte-identical to kixel-ai/rind 8ece10bb).
  - rind-openssl, ECDH short buffers (`rind-openssl/src/ecdh.rs`, near line 99): with `ec = 1`, `EVP_PKEY_derive` into a buffer shorter than the shared secret, such as 16 bytes for P-256, is refused, where OpenSSL's default provider writes the first `outlen` bytes. Fix: report the full length for a null-buffer query, and copy and report `min(outlen, len)` for a nonempty buffer. Already tracked upstream as [kixel-ai/rind#1370](https://github.com/kixel-ai/rind/issues/1370), and fixed in the fork by [steelhead99x/rind#407](https://github.com/steelhead99x/rind/pull/407).
  - rind-openssl, unreadable `kdf-type` (`rind-openssl/src/ecdh.rs`, near line 124): a `kdf-type` passed as a UTF-8 pointer, such as to `X963KDF`, makes `Param::utf8()` return `None`, the setter treats it as absent and succeeds, and `derive` then returns the raw ECDH secret despite the KDF the caller chose. Fix: accept a present `kdf-type` only when it decodes to the empty string.
  - rind-openssl, P-521 DER maximum (`rind-openssl/src/ec.rs`, near line 162): the adapter computes a 141-byte maximum P-521 DER signature and refuses the 139-byte buffer OpenSSL 3.0's `EVP_PKEY_get_size` reports for a default-provider key, so SHA-512 signing routed to rind fails. Each P-521 INTEGER fits in 66 content bytes, sign byte included, as the order's top byte is 0x01. Fix: count the extra sign byte only for byte-aligned orders (width from the order's bit length), and expect 139 for P-521.
  - rind-openssl, curve-name case (`rind-openssl/src/ec.rs`, near line 113): `gen_set_params` matches curve short names byte for byte, so `group=SECP384R1`, which OpenSSL's default provider accepts for P-384 key generation, is refused. Fix: compare supported short names case-insensitively, cross-checked with a mixed-case name against the default provider. Already tracked upstream as [kixel-ai/rind#1370](https://github.com/kixel-ai/rind/issues/1370), and fixed in the fork by [steelhead99x/rind#407](https://github.com/steelhead99x/rind/pull/407).
  - rind-openssl, `priv` import scratch (`rind-openssl/src/params.rs`, near line 182): importing a heavily zero-padded P-256 `priv` integer makes `unsigned_be` copy the whole input before checking that the value fits in 32 bytes, so a large input's allocation can abort the host. Fix: check the excess bytes for nonzero padding in place, in constant time, and copy at most the curve width.
  - rind-signature, no inherent `SigningKey::verify` (`rind-signature/src/ed25519.rs`, near line 268): ed25519-dalek 3.0.0 has an inherent `SigningKey::verify` (`src/signing.rs:337`), so `key.verify(msg, sig)` compiles there without importing `Verifier`, but the adapter offers only the trait method. Fix: add an inherent forwarding method, tested from a scope without the trait import.
  - rind-signature, multipart `concat()` (`rind-signature/src/ecdsa.rs`, lines 133, 150, 272, and 285): multipart signing and verification `concat()` every part into one buffer, which allocates a second copy of the message (a large image verified from slices can exhaust memory) and panics on a 32-bit target when repeated references describe more than `usize::MAX` bytes, where RustCrypto hashes the parts in sequence. The Ed25519, RSA, and ML-DSA adapters make the same copy. Fix: feed each part into the digest and use rind's digest operations (`sign_digest`, `verify_digest`) for fixed-width and DER ECDSA, with streaming paths that keep each other adapter's signature semantics.
- Decided 2026-11-18 (maintainer, /quest-complete): ✅ not yet (rejected: start reporting now); ask again once rind 0.4 ships, so reports cite a released version. The benchmark report refresh, the other condition, landed in [kixel-ai/rind#619](https://github.com/kixel-ai/rind/pull/619).
- Decided 2026-11-29 (maintainer, after 0.4.0 shipped, on [kixel-ai/rind#897](https://github.com/kixel-ai/rind/pull/897)): ✅ still not yet (rejected: start reporting now). Ask again once rind 0.5 ships (agent's choice, since the maintainer named no trigger).
- The drafts, and the triage of every entry, are in [`admin/upstream-report-drafts.md`](/admin/upstream-report-drafts.md), from steelhead99x's research ([steelhead99x/rind#161](https://github.com/steelhead99x/rind/pull/161)), rechecked on 2026-11-29. Recheck each draft against upstream on the day it is posted, link the issue from its entry, and delete the file once every draft is posted or dropped.

## Waiting

- Maintainer: is rind mature enough to start reporting upstream? An agent can't judge this; it is the maintainer's view of rind's standing. It was not yet on 2026-11-18 and again on 2026-11-29, after 0.4.0 shipped; ask again once rind 0.5 ships. The Tier 1 drafts in `admin/upstream-report-drafts.md` (Valgrind, cpufeatures, aws-lc's acvptool, BINSEC, rust-lang/rust) are ready for the maintainer to read.
  - Not yet (Recommended) - the latest answer; the drafts wait in the tree and get rechecked when this is asked again
  - Start with Tier 1 - approve each of the five Tier 1 drafts' text, then post them
