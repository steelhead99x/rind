# [S] rind-openssl's ML-KEM encapsulates from OpenSSL's ikme

## Goal

rind-openssl's ML-KEM provider honors OpenSSL's `ikme` parameter on an encapsulation, as the default provider does: the 32 bytes it carries are the message FIPS 203 encapsulates, so the same key and `ikme` give the ciphertext and shared secret OpenSSL's give, byte for byte. It no longer fails with `unsupported by rind`, and rind-openssl's README no longer lists `ikme` as something rind cannot back.

## Plan

[kixel-ai/rind#1219](https://github.com/kixel-ai/rind/pull/1219) adds `rind::kem::Message`, which this uses; the maintainer asked for the follow-up there on 2026-11-29 (kixelated).

- `MlKem::set_params` in `rind-openssl/src/ml_kem.rs` refuses `ikme` on an encapsulation today. Read it as OpenSSL does, exactly 32 bytes and any other length an invalid-parameter error, into the context as a `Message` (`Message::from_random_bytes` wipes the copy rind holds; the caller's `OSSL_PARAM` array is the caller's to wipe), and make `encapsulate` use it when set and `public.encapsulate()` otherwise. A `Message` is consumed by one encapsulation, so an encapsulation that has output buffers takes it out of the context, even if a buffer is too small: a second `EVP_PKEY_encapsulate` without a new `ikme` encapsulates with fresh randomness. A length query (null output) leaves the pending `ikme` in place, since the caller's usual sequence is `ikme`, query the lengths, then encapsulate into buffers, and consuming it on the query would silently break parity with OpenSSL's default provider.
- Decapsulation still ignores `ikme`, so one parameter array serves both, and the context-duplication refusal stays.
- Depends on the next rind release carrying `kem::Message`: bump `rind-openssl`'s `rind` requirement in the same PR per `sh/adapter-versions.sh`, and land it after that release or with the path override CI uses.
- Tests, in `rind-openssl/tests/pq.rs`: `ml_kem_operations_take_what_the_default_provider_takes` changes from asserting the refusal to asserting the default provider's result (`common::openssl_3_5`, as its cross-checks do): the same key and `ikme` give identical ciphertexts and secrets from rind and from OpenSSL 3.5's provider for all three sets, and OpenSSL's own ACVP encapsulation vectors pass through `EVP_PKEY_encapsulate`. Add a wrong-length `ikme` case, a length query followed by a buffered call (same ciphertext as OpenSSL's), and a `zeroing` check that the context holds no `ikme` after the call.
- Drop the README line (`rind-openssl/README.md`, "ML-KEM encapsulation from the caller's randomness") and the `ikme` mention in [rind-openssl's ML-KEM and ML-DSA fuzz target](/quest/m4/openssl-pq-fuzz.md), which then fuzzes `ikme` at lengths around 32 instead of expecting a refusal.
- A secret path: `ikme` is secret-dependent input, so the same ctgrind row as `Message::encapsulate`'s covers it (`mid::mlkem::encaps_internal`); the adapter marks the bytes secret through `crabgrind` as AGENTS.md describes for adapters, if it copies them.

## Related

- [rind-openssl's ML-KEM and ML-DSA fuzz target](/quest/m4/openssl-pq-fuzz.md) - fuzzes the parameters rind refuses today, `ikme` among them
