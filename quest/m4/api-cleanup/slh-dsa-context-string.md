# [S] Add FIPS 205 context string parameter to rind::slh_dsa sign and verify

## Goal

`rind::slh_dsa::KeyPair::sign(&self, context: &[u8], message: &[u8])` and `rind::slh_dsa::PublicKey::verify(&self, context: &[u8], message: &[u8], signature: &[u8])` accept FIPS 205's pure-mode context string (up to 255 bytes), matching `rind::ml_dsa`'s signature shape (`sign` fails with `Error::WrongLength` over 255 bytes; `verify` fails with `Error::BadSignature` over 255 bytes, matching `ml_dsa`). All workspace callers, FIPS 205 ACVP/Wycheproof tests (including non-empty contexts), docs, and `SlhDsaApi` Lean proofs pass.

Non-goals: adding pre-hash SLH-DSA (`HashSLH-DSA`) or a streaming SLH-DSA signer/verifier.

## Plan

Decided 2026-12-12 (maintainer, `/quest-plan`): ✅ add `context: &[u8]` to `slh_dsa::KeyPair::sign` and `slh_dsa::PublicKey::verify` to match `ml_dsa` (rejected: keeping `slh_dsa` empty-context only).

- In `rind/src/high/signature/slh_dsa.rs`:
  - Replace the hardcoded `const PREFIX: [u8; 2] = [0, 0];` at `slh_dsa.rs:24` with a FIPS 205 pure-mode domain prefix `[0u8, context.len() as u8]` followed by `context` (passed to `mid::slhdsa`, which already takes a prefix slice), rejecting `context.len() > 255` with `Error::WrongLength` in `KeyPair::sign` and `Error::BadSignature` in `PublicKey::verify`, matching `ml_dsa`.
  - Update rustdoc in `rind/src/lib.rs`, `rind/src/high/signature/slh_dsa.rs`, `ARCHITECTURE.md`, and `MIGRATING.md`.
- Update callers across `rind/tests/`, `rind-bench/`, and `fuzz/fuzzer/{verify,keys}.rs`.
- Add test coverage for empty, non-empty, 255-byte, and 256-byte contexts (including cross-context rejection and FIPS 205 ACVP vectors with non-empty contexts where present) plus ctgrind.
- Update `proofs/Rind/{X86_64,Aarch64}/SlhDsaApi.lean` (and any cold-tier SLH-DSA proofs) and verify with `admin/prove lean`, `admin/ctgrind`, and `just ci`.
- Mark the PR as breaking (`feat!:`) per `STABILITY.md`.
