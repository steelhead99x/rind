# [M] Make hkdf::Salt::extract and Prk::expand infallible and remove Okm

## Goal

`rind::hkdf::Salt::extract` returns `Prk` directly (infallibly), `rind::hkdf::Prk::expand` returns `L::Output` directly via an associated `Output` type on the sealed `hkdf::KeyType` trait (infallibly, dropping `Result`), and `rind::hkdf::Okm` is removed. Callers write `salt.extract(ikm).expand(&[b"aead"], &aead::AES_256_GCM)` directly without `?`, `unwrap()`, `From<Okm>`, or nested `&'a [&'a [u8]]` lifetimes. All workspace callers, adapters, `MIGRATING.md`, and Lean proofs (`Hkdf.lean`, `HkdfAead.lean`, `HkdfAes.lean`) are updated.

Non-goals: making `Prk::fill` infallible (it must still reject outputs longer than 255 hash outputs with `Error::WrongLength`), or unsealing `hkdf::KeyType`.

## Plan

Decided 2026-12-12 (maintainer, `/quest-plan`, replacing `quest/m4/hkdf-extract-infallible.md`): ✅ make both `Salt::extract` and `Prk::expand` infallible and remove `Okm` via `KeyType::Output` (rejected: keeping `hkdf-extract-infallible.md` scoped only to `Salt::extract` with `Okm` kept; dropping the change).

- In `rind/src/high/hkdf.rs`:
  - Change `Salt::extract(&self, secret: &[u8]) -> Prk` (since `rind-fips` was retired in [kixel-ai/rind#1823](https://github.com/kixel-ai/rind/pull/1823), `extract` never fails).
  - Add `type Output;` (and sealed internal construction method) to `hkdf::KeyType`, implemented for `&'static aead::Algorithm` (`aead::Key`), `&'static aead::quic::Algorithm` (`aead::quic::HeaderProtectionKey`), `&'static hmac::Algorithm` (`hmac::Key`), and `&'static hkdf::Algorithm` (`hkdf::Prk`). `aead::RandomizedNonceKey` implements `KeyType` in [aead-nonces-aad-and-randomized-key](/quest/m4/api-cleanup/aead-nonces-aad-and-randomized-key.md), which requires this quest.
  - Change `Prk::expand<L: KeyType>(&self, info: &[&[u8]], key_type: L) -> L::Output` so expansion runs directly into the stack buffer and returns the constructed key without an intermediate `Okm`.
  - Remove `hkdf::Okm` and its `From<Okm>` impls and re-export in `rind/src/lib.rs`.
- Update callers across the workspace (`rind/src/high/hpke.rs`, `rind-rustls`, `rind-ring`, `rind-aws-lc-rs`, `rind-dimpl`, `rind-str0m`, `rind-bench`, `fuzz`, `rind/tests/`, `MIGRATING.md`).
- Update Lean proofs (`proofs/Rind/{X86_64,Aarch64}/Hkdf.lean`, `HkdfAead.lean`, `HkdfAes.lean`, and `proofs/README.md`) to prove `Prk::expand` directly for each `KeyType` instead of `From<Okm>`, and verify with `admin/prove lean`, `admin/ctgrind`, `tests/zeroing.rs`, and `just ci`.
- Mark the PR as breaking (`feat!:`) per `STABILITY.md`.

## Required

- [Remove rind-openmls and the five RustCrypto trait bridges](/quest/m0/slim-down/remove-unused-adapters.md) - avoids churning removed adapters
- [Remove the six unused niche protocols and dead group internals from rind](/quest/m0/slim-down/remove-niche-protocols.md) - removes `spake2plus`/`opaque` callers of `hkdf::Salt::extract` first
- [Remove rind-python (pyrind and pyrind-cryptography)](/quest/m0/slim-down/remove-python.md) - avoids churning `rind-python` before its removal
