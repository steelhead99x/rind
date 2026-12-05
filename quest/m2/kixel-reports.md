# [S] Findings in kixel-ai/rind's files are reported to kixel-ai/rind

## Goal

kixel-ai/rind, the upstream this fork syncs from, has an issue (or a PR, where the fix is small and clear) for each finding under the Plan, and each bullet links to it.

## Plan

Split from the fork's copy of `quest/m2/upstream-reports.md` by the kixel-ai/rind a4516363 sync, since [kixel-ai/rind#1516](https://github.com/kixel-ai/rind/pull/1516) moved that quest to [m5](/quest/m5/upstream-reports.md) and scoped it to offering finished proofs and fork changes, with bug reports going upstream as they are found ([CONTRIBUTING.md](/CONTRIBUTING.md#upstream)). These findings are kixel-ai/rind's bugs, so they stay in m2.

- Agents do not post or comment on kixel-ai/rind: the maintainer posts each report, or approves an agent's draft and posts it.
- The fork allocates the optional Zen 5 AES-GCM cache (`rind/src/low/x86_64/aes_gcm_vg.rs`) fallibly: if allocation fails, that key runs BoringSSL's kernel instead of aborting, including for a record whose tag is invalid. kixel-ai/rind, where that file came from, is not under Forks, so this batch still offers kixel-ai/rind that fix, and not as its own issue.
- kixel-ai/rind reports: findings in files this fork takes unchanged from kixel-ai/rind, accepted in the fork and reported upstream instead of patched, so later syncs do not conflict.
  - Accepted 2026-12-03 (maintainer, on [steelhead99x/rind#379](https://github.com/steelhead99x/rind/pull/379), the 8ece10bb sync, whose reviewers found them in files byte-identical to kixel-ai/rind 8ece10bb).
  - rind-openssl, ECDH short buffers (`rind-openssl/src/ecdh.rs`, near line 99): with `ec = 1`, `EVP_PKEY_derive` into a buffer shorter than the shared secret, such as 16 bytes for P-256, is refused, where OpenSSL's default provider writes the first `outlen` bytes. Fix: report the full length for a null-buffer query, and copy and report `min(outlen, len)` for a nonempty buffer.
  - rind-openssl, unreadable `kdf-type` (`rind-openssl/src/ecdh.rs`, near line 124): a `kdf-type` passed as a UTF-8 pointer, such as to `X963KDF`, makes `Param::utf8()` return `None`, the setter treats it as absent and succeeds, and `derive` then returns the raw ECDH secret despite the KDF the caller chose. Fix: accept a present `kdf-type` only when it decodes to the empty string.
  - rind-openssl, P-521 DER maximum (`rind-openssl/src/ec.rs`, near line 162): the adapter computes a 141-byte maximum P-521 DER signature and refuses the 139-byte buffer OpenSSL 3.0's `EVP_PKEY_get_size` reports for a default-provider key, so SHA-512 signing routed to rind fails. Each P-521 INTEGER fits in 66 content bytes, sign byte included, as the order's top byte is 0x01. Fix: count the extra sign byte only for byte-aligned orders (width from the order's bit length), and expect 139 for P-521.
  - rind-openssl, curve-name case (`rind-openssl/src/ec.rs`, near line 113): `gen_set_params` matches curve short names byte for byte, so `group=SECP384R1`, which OpenSSL's default provider accepts for P-384 key generation, is refused. Fix: compare supported short names case-insensitively, cross-checked with a mixed-case name against the default provider.
  - rind-openssl, `priv` import scratch (`rind-openssl/src/params.rs`, near line 182): importing a heavily zero-padded P-256 `priv` integer makes `unsigned_be` copy the whole input before checking that the value fits in 32 bytes, so a large input's allocation can abort the host. Fix: check the excess bytes for nonzero padding in place, in constant time, and copy at most the curve width.
  - rind-signature, no inherent `SigningKey::verify` (`rind-signature/src/ed25519.rs`, near line 268): ed25519-dalek 3.0.0 has an inherent `SigningKey::verify` (`src/signing.rs:337`), so `key.verify(msg, sig)` compiles there without importing `Verifier`, but the adapter offers only the trait method. Fix: add an inherent forwarding method, tested from a scope without the trait import.
  - rind-signature, multipart `concat()` (`rind-signature/src/ecdsa.rs`, lines 133, 150, 272, and 285): multipart signing and verification `concat()` every part into one buffer, which allocates a second copy of the message (a large image verified from slices can exhaust memory) and panics on a 32-bit target when repeated references describe more than `usize::MAX` bytes, where RustCrypto hashes the parts in sequence. The Ed25519, RSA, and ML-DSA adapters make the same copy. Fix: feed each part into the digest and use rind's digest operations (`sign_digest`, `verify_digest`) for fixed-width and DER ECDSA, with streaming paths that keep each other adapter's signature semantics.

  - Found 2026-12-05 by the a4516363 sync's review (steelhead99x/rind#409), in files byte-identical to kixel-ai/rind a4516363.
  - rind-aws-lc-rs, unbounded SPKI copies (`rind-aws-lc-rs/src/spki.rs`, near line 19): the parser accepts a valid SPKI followed by any number of trailing bytes, and the agreement and ECDSA `ParsedPublicKey` constructors copy the whole input with an infallible allocation, so a refused allocation aborts. Fix: reserve the copy fallibly and return `KeyRejected` when the allocation fails.

## Waiting

- Maintainer: post each finding above to kixel-ai/rind (or approve drafts), and link each bullet to its issue. Recheck each against kixel-ai/rind's current `main` first, since a later sync may already carry the fix.
