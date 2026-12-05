# [XS] rind-openssl's NIST curves behave as OpenSSL's default provider does

## Goal

With `ec = 1`, `rind-openssl`'s ECDH and EC key management match OpenSSL 3's default provider on short-buffer ECDH truncation and case-insensitive curve names, accept OpenSSL's boolean spellings for `ec`, and document `default-digest`'s intentional difference in `rind-openssl/README.md`.

## Plan

Found by the re-review of [kixel-ai/rind#868](https://github.com/kixel-ai/rind/pull/868) in [kixel-ai/rind#1309](https://github.com/kixel-ai/rind/pull/1309).

Decided 2026-12-01 (maintainer, `/quest-import`): ✅ keep `default-digest` returning each curve's own digest (`SHA2-384` / `SHA2-512`) and document the divergence in `rind-openssl/README.md` (since rind refuses signing P-384/P-521 with SHA-256), and accept OpenSSL's boolean spellings (`yes`/`true`/`on`, etc.) for `ec` (rejected: returning `SHA2-256`, which breaks `crypto.sign(null, ...)` until cross-digest signing exists; keeping `ec` restricted to `0`/`1`).

- ECDH: confirm against OpenSSL 3.5's `providers/implementations/exchange/ecdh_exch.c` that `ecdh_plain_derive` truncates to `min(outlen, ecdhsize)` rather than rejecting short buffers; update `rind-openssl/src/ecdh.rs` to copy `min(outlen, len)` bytes and write that length to `*secretlen`. Update `fuzz/fuzzer/openssl.rs` to exercise the `secret.len() < curve.len()` case, asserting that the returned length equals `min(outlen, curve.len())` and comparing the derived output against the first `min(outlen, curve.len())` bytes of the reference secret, and add a cross-check against the default provider in `rind-openssl/tests`.
- Curve names: confirm OpenSSL's `ossl_ec_curve_name2nid` compares case-insensitively, switch `Curve::from_name` in `rind-openssl/src/ec.rs` to `eq_ignore_ascii_case` (matching `Hash::from_name`, `encoding`, and `point_format` in the same file), and flip `names_resolve_to_the_three_curves`.
- Config & docs: check which boolean spellings OpenSSL's `activate` config accepts and accept the same in `rind-openssl/src/provider.rs` for `ec` (preventing silent provider load failure and fallback to the default provider on OpenSSL 3.0.13+). Document `default-digest` returning the curve's own digest (and its effect on `crypto.sign(null, ...)` / `pkeyutl -rawin`) in `rind-openssl/README.md`.

## Closes

- [#1370](https://github.com/kixel-ai/rind/issues/1370)
