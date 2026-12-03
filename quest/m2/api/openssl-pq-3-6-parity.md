# [M] rind-openssl's ML-KEM and ML-DSA match OpenSSL 3.6's default provider

## Goal

`rind-openssl`'s ML-KEM and ML-DSA providers match OpenSSL 3.5/3.6's default provider on `security-category` reporting, `OSSL_PARAM_OCTET_PTR` parameter acceptance, and bounded-memory streaming ML-DSA (`SIGN_MESSAGE_UPDATE/FINAL` and `VERIFY_MESSAGE_UPDATE/FINAL`), cross-checked differentially against OpenSSL's default provider.

## Plan

Found by the re-review of [kixel-ai/rind#1053](https://github.com/kixel-ai/rind/pull/1053) in [kixel-ai/rind#1309](https://github.com/kixel-ai/rind/pull/1309). Verified against `main`:
- Key import (`pub`, `seed`, `priv` in `rind-openssl/src/pq_keymgmt.rs:361` and `encoded-pub-key` at `:565`) already uses `Param::key_octets()` (`rind-openssl/src/params.rs:108-123`), which accepts both `OCTET_PTR` and `OCTET_STRING`; however `gen_set_params` (`seed` at `pq_keymgmt.rs:641`), `ml_dsa.rs:425,446` (`context-string`, `test-entropy`), `keymgmt.rs:571` / `ec.rs:1222` (`dhkem-ikm`), `ed25519.rs:263` (`context-string`), and `ecdsa.rs:195` (`signature`) still call `Param::octets()`, accepting only `OCTET_STRING`.
- `rind-openssl/src/pq_keymgmt.rs:466-470, 517-537` never reports `security-category` (returning -1 where OpenSSL 3.6's `EVP_PKEY_get_security_category` reports 1/3/5 for ML-KEM, 2/3/5 for ML-DSA, and 0 for X25519 and Ed25519; `ec.rs:1012,1037` already reports 0).
- `rind-openssl/src/ml_dsa.rs:215-268` omits `SIGNATURE_SIGN_MESSAGE_UPDATE/FINAL` and `SIGNATURE_VERIFY_MESSAGE_UPDATE/FINAL` (`ffi.rs:257-261` already defines the constants).

Decided 2026-12-02 (maintainer, `/quest-import`, settling [kixel-ai/rind#1387](https://github.com/kixel-ai/rind/issues/1387)): ✅ implement bounded-memory incremental FIPS 204 mu hashing in `rind` and expose ML-DSA `SIGN_MESSAGE_UPDATE/FINAL` and `VERIFY_MESSAGE_UPDATE/FINAL` in `rind-openssl` alongside `security-category` and `OCTET_PTR` parity (rejected: listing streaming ML-DSA as unsupported in `rind-openssl/README.md`).

- Check each remaining `Param::octets()` site against OpenSSL's default provider (`OSSL_PARAM_get_octet_string_ptr` vs `OSSL_PARAM_get_octet_string`) and accept `OCTET_PTR` wherever OpenSSL does.
- Report `security-category` in `pq_keymgmt.rs` (1/3/5 for ML-KEM-512/768/1024, 2/3/5 for ML-DSA-44/65/87) and verify X25519 and Ed25519 report 0 as OpenSSL 3.6 does.
- Add bounded-memory incremental FIPS 204 mu (`SHAKE256(tr || M')`) hashing in `rind`'s ML-DSA (never buffering an arbitrary-size message in memory), wire `SIGN_MESSAGE_UPDATE/FINAL` and `VERIFY_MESSAGE_UPDATE/FINAL` in `rind-openssl/src/ml_dsa.rs`, and keep any new secret-handling paths constant-time with ctgrind coverage per `AGENTS.md`.
- Add differential tests in `rind-openssl/tests` comparing `OCTET_PTR` params, `EVP_PKEY_get_security_category`, and both one-shot and multi-chunk streaming ML-DSA sign/verify against OpenSSL's default provider (keeping OpenSSL 3.5 compatibility where 3.6 symbols are absent).

## Closes

- [#1387](https://github.com/kixel-ai/rind/issues/1387)
