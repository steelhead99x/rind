# [S] Enforce symmetric 1024-bit RSA prime floor in rind core and fix MultiPrimeRsa error reporting

## Goal

Fix two RSA private-key loading bugs in `rind` while preserving `rind-aws-lc-rs` upstream parity:

1. **Symmetric prime-size floor in `rind` core (`rind/src/mid/rsa_priv.rs:60-71`):** Enforce `MIN_PRIVATE_MODULUS_BITS..=MAX_PRIVATE_MODULUS_BITS` (`1024..=4096` bits) symmetrically on **both** `p_bits` and `q_bits` on `rind::rsa`'s default private-key loaders (`rsa::KeyPair`, `oaep::DecryptingKey`). Today `RsaPrivateKey::new` checks `q_bits < 2 || !(MIN_PRIVATE_MODULUS_BYTES..=MAX_PRIVATE_MODULUS_BYTES).contains(&p_len)`, which accepts `q = 3` (`q_bits = 2`) whenever `p` is 2046+ bits, rejects the symmetric key `(p = 3, q = 2046-bit)`, and admits `1017..=1023`-bit `p` via byte-ceil rounding despite `MIN_PRIVATE_MODULUS_BITS = 1024` and the test comment on `short_prime_refused`. Keep `rind-aws-lc-rs` compatible with `aws-lc-rs` (whose `RSA_check_key` accepts unbalanced valid RSA-2048 keys such as 1025-bit `p` + 1023-bit `q`) via `rind::rsa::legacy` (matching [PR #3171](https://github.com/kixel-ai/rind/pull/3171)'s legacy-loader pattern for OIDs and 2047-bit keys).
2. **Reachable `KeyFormatError::MultiPrimeRsa` (`rind/src/high/rsa.rs:511-559`):** Return `KeyFormatError::MultiPrimeRsa` for genuine RFC 8017 Appendix A.1.2 multi-prime `RSAPrivateKey` documents carrying `otherPrimeInfos` after `coefficient` (`qi`). Today `read_private` calls `der::end(rest)?` unconditionally at line 522 before `private_components` checks `if multi`, so real multi-prime keys fail with `KeyFormatError::Asn1(asn1::Error::UnexpectedTrailingData)` instead of `KeyFormatError::MultiPrimeRsa`.

All workspace tests (ACVP, Wycheproof, `rind-ring`, `rind-aws-lc-rs`) and affected Lean proofs (`RsaPrivKey.lean`) pass cleanly.

Non-goals: adding a retry cap to `mid/rsa_priv/generate.rs`, changing `rsa::PublicKey` or `rsa::KeyPair` modulus-bit floors (owned by [rsa-key-floors-and-oid-separation](/quest/m4/api-cleanup/rsa-key-floors-and-oid-separation.md) and [rsa-public-key-floor-and-pss-any-salt](/quest/m0/rsa-public-key-floor-and-pss-any-salt.md)), breaking `rind-aws-lc-rs` parity on unbalanced RSA-2048 keys, or supporting multi-prime RSA signing/decryption.

## Plan

Decided 2026-12-31 (Orchestrator, `/quest-plan` bug-hunt audit): ✅ enforce `1024..=4096` bits symmetrically on both `p_bits` and `q_bits` in `rind::rsa`'s default private-key loaders (two 1024-bit primes give a modulus of at least 2047 bits, preserving `MIN_MODULUS_BITS = 2047` and `rsa2086-unbalanced.der`'s 1028/1058-bit primes), route `rind-aws-lc-rs`'s unbalanced-prime compatibility through `rind::rsa::legacy` (per [the adapter rule in AGENTS.md](/AGENTS.md#required) so `rind-aws-lc-rs` never diverges on valid 1025/1023-bit `aws-lc-rs` keys), fix `MultiPrimeRsa` error reporting, gate `0.6.0` on this quest alongside `#3171` so the tightened RSA floor lands in the `0.6.0` breaking RSA wave rather than a `0.6.x` patch, and wait on [PR #3171](https://github.com/kixel-ai/rind/pull/3171) to avoid RSA-loading merge conflicts (rejected: symmetric byte-length `128..=512` check admitting 1017..=1023-bit primes; breaking `rind-aws-lc-rs` parity with a README note; letting a key-floor tightening slip into a `0.6.x` patch; adding a speculative retry cap to `generate.rs`).

Implementation steps:

1. **Enforce symmetric 1024..=4096-bit bounds on `p` and `q` in `rind` core and preserve `rind-aws-lc-rs` parity (`rind/src/mid/rsa_priv.rs`, `rind/src/high/signature/rsa.rs`, `rind/src/high/oaep.rs`, `rind-aws-lc-rs`):**
   - In `RsaPrivateKey::new` (`rsa_priv.rs:64-70`), enforce symmetric bit-length bounds (`MIN_PRIVATE_MODULUS_BITS..=MAX_PRIVATE_MODULUS_BITS`, i.e. `1024..=4096`) on both `p_bits` and `q_bits` for `rind`'s default private-key loaders, while exposing a `rind::rsa::legacy` private-key loader hook (building on [PR #3171](https://github.com/kixel-ai/rind/pull/3171)'s `rind::rsa::legacy` module) for `rind-aws-lc-rs` that accepts unbalanced valid keys (e.g., 1025-bit `p` + 1023-bit `q`, while still enforcing `p_bits <= 4096`, `q_bits <= 4096`, odd primes, `p_bits >= 2`, `q_bits >= 2`, and `n >= MIN_MODULUS_BITS`, matching `aws-lc-rs` differentially).
   - Add unit tests in `rind/src/mid/rsa_priv.rs`, `rind/src/high/rsa.rs`, and `rind-aws-lc-rs` covering:
     - `q = 3` with a 2046-bit `p` (refused with `KeyFormatError::RsaPrimes` in `rind` core),
     - `p = 3` with a 2046-bit `q` (refused with `KeyFormatError::RsaPrimes` in `rind` core),
     - 1023-bit / 1025-bit primes in both orders (refused with `KeyFormatError::RsaPrimes` in `rind` core; verified differentially against `aws-lc-rs` in `rind-aws-lc-rs`),
     - 1024-bit / 1024-bit primes (accepted in both).
   - Verify all ACVP, Wycheproof, `rind-ring`, and `rind-aws-lc-rs` RSA fixtures pass.
2. **Fix `MultiPrimeRsa` error ordering (`rind/src/high/rsa.rs`):**
   - In `read_private` (`rsa.rs:505-536`), check outer `der::end(after)?` as before, and when `multi` is true, allow trailing `otherPrimeInfos` inside the `RSAPrivateKey` sequence (or verify the `SEQUENCE` tag / structure before reporting `KeyFormatError::MultiPrimeRsa` in `private_components`) while still calling `der::end(rest)?` for two-prime (`version = 0`) keys.
   - Add a unit test in `rind/src/high/rsa.rs` with a valid RFC 8017 multi-prime DER key containing `otherPrimeInfos` asserting `KeyFormatError::MultiPrimeRsa`, plus a negative test confirming trailing garbage after the outer `SEQUENCE` or inside a `version = 0` key still returns `KeyFormatError::Asn1(asn1::Error::UnexpectedTrailingData)`.
3. **Update proofs, migration notes, and verify:**
   - Re-extract and update `proofs/Rind/*/RsaPrivKey.lean` (and any DER/RSA key-loading Lean proofs affected by `read_private` or `RsaPrivateKey::new`).
   - Mark the PR as breaking (`feat(rsa)!:`) if `rind::rsa` rejects keys accepted in `0.5.0`, and note the symmetric 1024-bit prime floor in `docs/migrating/guide.md`.
   - Run `just test rsa`, `just prove lean --changed`, `admin/ctgrind`, and `just ci`.

## Hosts

- linux - Aeneas extraction, Lean proof checking, and `admin/ctgrind` run on Linux

## Waiting

- kixel-ai/rind: [PR #3171](https://github.com/kixel-ai/rind/pull/3171) ([rsa-key-floors-and-oid-separation](/quest/m4/api-cleanup/rsa-key-floors-and-oid-separation.md)) lands on `main`, introducing `rind::rsa::legacy` and avoiding merge conflicts in RSA private-key loading. Check with `gh pr view 3171 --repo kixel-ai/rind --json state`.

## Related

- [Harden rind::rsa 2048-bit key floors and id-RSAES-OAEP OID separation](/quest/m4/api-cleanup/rsa-key-floors-and-oid-separation.md) - introduces `rind::rsa::legacy` and overlaps in RSA key loading
- [Enforce 2048-bit floor on rsa::PublicKey and move PSS_*_ANY_SALT to verify::legacy](/quest/m0/rsa-public-key-floor-and-pss-any-salt.md) - companion RSA floor hardening
- [Gate and ship rind 0.6.0 as the settled pre-1.0 API release](/quest/m0/unwedge-rind-0-6-0-release.md) - gates `0.6.0` so the RSA floor tightening lands in the `0.6.0` breaking wave
