# [M] Enforce hash pinning in ECDSA verify_digest and sign_digest

## Goal

`rind::ecdsa::PublicKey::verify_digest` and `rind::ecdsa::KeyPair::sign_digest` refuse any `Digest` whose hash does not match the key's bound algorithm with `Error::Unsupported`. To preserve every cross-hash ECDSA combination currently supported (P-256, P-384, and P-521 paired with SHA-256, SHA-384, or SHA-512 in both `ASN1` and `FIXED` encodings), `ecdsa::verify` and `ecdsa::sign` expose all 18 curve/hash/encoding descriptors (each dead-code-stripped via `const fn` fn pointers). `ecdsa::PublicKey::new` and `from_spki` also take `&'static VerificationAlgorithm` (matching `ecdsa::KeyPair`, `agreement::PublicKey`, `aead::Key`, `digest::Context`, and `hmac::Key`), storing `ZeroableRef<VerificationAlgorithm>` directly instead of a redundant `Ecdsa` copy. `rind-aws-lc-rs`, `rind-dimpl`, `rind-bench`, `rind/tests/it/wycheproof.rs`, `rind/tests/crosschecks_curves.rs`, `fuzz/fuzzer/sign.rs`, `MIGRATING.md`, and Lean `EcdsaDispatch` proofs are updated to bind keys directly to matching descriptors.

Non-goals: unbinding the hash or encoding from `ecdsa::KeyPair` / `ecdsa::PublicKey` at load time, or changing `rind::KeyPair::from_pkcs8`.

## Plan

Decided 2026-12-12 (maintainer, `/quest-plan` + review):

- ✅ Keep bound ECDSA keys, enforce hash pinning in `verify_digest` and `sign_digest`, and add missing cross-hash constants (rejected: binding ECDSA keys only to their curve and passing scheme at sign/verify; dropping the change).
- ✅ Change `ecdsa::PublicKey::{new, from_spki}` to take `&'static VerificationAlgorithm` and store `ZeroableRef<VerificationAlgorithm>` directly (rejected: keeping borrowed `&VerificationAlgorithm` with a per-static self-getter indirection).

- In `rind/src/high/signature/ecdsa.rs`:
  - Change `PublicKey::new` and `PublicKey::from_spki` to take `algorithm: &'static VerificationAlgorithm`, replacing the copied `algorithm: Ecdsa` field on `PublicKey` with `ZeroableRef<VerificationAlgorithm>` (preserving `Zeroable` and dead-code stripping, and letting [trait-and-loader-parity](/quest/m4/api-cleanup/trait-and-loader-parity.md) expose `PublicKey::algorithm()` directly).
  - Expose the full 3 curves (`P256`, `P384`, `P521`) x 3 SHA-2 hashes (`SHA256`, `SHA384`, `SHA512`) x 2 encodings (`ASN1`, `FIXED`) matrix in `ecdsa::verify` (adding the 6 missing `_FIXED` cross-hash constants: `P256_SHA384_FIXED`, `P256_SHA512_FIXED`, `P384_SHA256_FIXED`, `P384_SHA512_FIXED`, `P521_SHA256_FIXED`, `P521_SHA384_FIXED`) and `ecdsa::sign` (adding the 12 missing cross-hash signing constants). Each descriptor links only its own curve/hash/encoding via `with_ecdsa!`, so unused combinations add zero binary size.
  - Check `digest.id()` against `self.algorithm.hash` in both `PublicKey::verify_digest` and `KeyPair::sign_digest`, returning `Err(Error::Unsupported)` on mismatch (so `sign_digest` never mixes one SHA-2 hash for the digest with another for RFC 6979 nonces). Update their rustdoc accordingly.
- Update every workspace caller and test that relied on cross-hash `verify_digest`/`sign_digest`:
  - `rind-aws-lc-rs/src/signature.rs`: map every `EcdsaVerificationAlgorithm` and `EcdsaSigningAlgorithm` directly to its matching `rind::ecdsa` constant (removing the workaround comment that relied on `verify_digest`/`sign_digest` replacing the hash).
  - `rind/tests/it/wycheproof.rs`: bind the P-256/SHA-512, P-384/SHA-256, and P-384/SHA-512 (`ASN1` and `FIXED`) Wycheproof test files to their matching `ecdsa::verify` descriptors instead of the curve's default hash.
  - `rind/tests/crosschecks_curves.rs`, `rind/src/high/signature/tests.rs`, `rind-dimpl/tests/it/provider.rs` (P-384/SHA-256 test at lines 979-985), `rind-bench/benches/p{256,384,521}.rs`, `fuzz/fuzzer/sign.rs`, and `MIGRATING.md` (rows 236-237).
- Add unit tests confirming that `verify_digest` and `sign_digest` return `Error::Unsupported` for every mismatched SHA-2 digest pair across SHA-256, SHA-384, and SHA-512.
- Update ECDSA Lean dispatch proofs (`proofs/Rind/{X86_64,Aarch64}/EcdsaDispatch.lean` and related files) and verify with `admin/prove lean`, `admin/ctgrind`, and `just ci`.
- Mark the PR as breaking (`feat!:`) per `STABILITY.md` since rejecting mismatched hashes changes runtime behavior for existing callers.

## Required

- [Remove rind-openmls and the five RustCrypto trait bridges](/quest/m0/slim-down/remove-unused-adapters.md) - avoids churning `rind-signature` before its removal
- [Remove rind-python (pyrind and pyrind-cryptography)](/quest/m0/slim-down/remove-python.md) - avoids churning `rind-python` before its removal
