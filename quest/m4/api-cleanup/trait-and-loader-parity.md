# [S] Add PartialEq/Eq on algorithm descriptors and .algorithm() accessors

## Goal

All kept `rind` algorithm and suite descriptors implement `PartialEq + Eq` (matching `agreement::Algorithm`), and `aead::Key`, `ecdsa::KeyPair`, and `ecdsa::PublicKey` expose `.algorithm()` accessors (matching `hmac::Key`, `agreement`, and `hpke`). All additions are non-breaking and preserve per-algorithm dead-code stripping.

Non-goals: adding `ecdsa::KeyPair::from_scalar` or `kem::DecapsulationKey::has_seed` (dropped: no workspace caller needs them, and `kem::DecapsulationKey` has no `to_pkcs8()` so serializers already branch on `to_seed()`), or changing any existing method signatures.

## Plan

Decided 2026-12-12 (maintainer, `/quest-plan` + review): ✅ add `PartialEq`/`Eq` on kept algorithm descriptors and `.algorithm()` on `aead::Key`, `ecdsa::KeyPair`, and `ecdsa::PublicKey`, and drop `ecdsa::KeyPair::from_scalar` and `kem::DecapsulationKey::has_seed` (rejected: adding `from_scalar` and `has_seed`; dropping all parity items).

Implementation:

- Implement `PartialEq` and `Eq` on every kept algorithm/suite descriptor (comparing by internal ID or semantic fields without referencing other algorithms' code, so dead-code stripping is preserved):
  - `aead::Algorithm`, `aead::quic::Algorithm`, `cipher::Algorithm`, `digest::Algorithm`, `hmac::Algorithm`, `hkdf::Algorithm`, `pbkdf2::Algorithm`, `hpke::{Kem, Kdf, Aead, Suite}`, `ecdsa::{SigningAlgorithm, VerificationAlgorithm}`, `rsa::{SigningAlgorithm, VerificationAlgorithm, OaepAlgorithm}`.
  - Note: `rsa::SigningAlgorithm` / `rsa::VerificationAlgorithm` include `const fn` constructors (`pss_sha*`, `floor_in_bytes`), so compare by their semantic fields (`scheme` / `verification` + `min_bits`), not pointer identity.
- Add `.algorithm()` accessors:
  - `aead::Key::algorithm(&self) -> &'static aead::Algorithm` (returned via `Ops` without linking unused ciphers).
  - `ecdsa::KeyPair::algorithm(&self) -> &'static ecdsa::SigningAlgorithm` (stored via `ZeroableRef` from `KeyPair`'s existing `&'static SigningAlgorithm` parameter).
  - `ecdsa::PublicKey::algorithm(&self) -> &'static ecdsa::VerificationAlgorithm` (reads the `ZeroableRef<VerificationAlgorithm>` stored in the public key, preserving dead-code stripping without self-getter indirection).
- Add unit tests for every added trait impl and accessor (including `PartialEq` reflexivity/distinction on `rsa::VerificationAlgorithm::floor_in_bytes` and custom PSS salt lengths, and `tests/zeroing.rs`).
- Verify any touched `Ops`/struct layouts in Lean proofs with `admin/prove lean --changed`, `admin/ctgrind`, and `just ci`.
