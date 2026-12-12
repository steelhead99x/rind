# [L] Simplify AEAD open nonces, add vectored AAD, finish RandomizedNonceKey, and mark Sealer must_use

## Goal

In one coordinated AEAD breaking change:

- `aead::Key::open_in_place` and `open_in_place_separate_tag` take `nonce: &[u8; 12]` instead of `Nonce`, and `aead::gcm::Key::open_in_place` and `open_in_place_separate_tag` take `iv: &[u8]` instead of `Iv<'_>` (validating non-empty / `< 2^61` bytes with `Error::WrongLength`), reserving `assume_unique_for_key` strictly for sealing.
- `aead::Key`, `aead::Sealer`, `aead::gcm::Key`, and `aead::RandomizedNonceKey` take vectored `aad: &[&[u8]]` (matching `hkdf::Prk::fill`), eliminating scratch allocations for split headers such as `rind-str0m/src/srtp.rs`'s SRTCP split AAD without regressing single-slice short-packet throughput.
- `aead::RandomizedNonceKey` implements `Clone`, `seal_in_place_separate_tag`, `open_in_place_separate_tag`, and `hkdf::KeyType` derivation (taking `nonce: &[u8; 24]` on `open_*` to match `aead::Key::open_*`, with `RandomNonce::as_bytes(&self) -> &[u8; 24]` and `TryFrom<&[u8]>`).
- `aead::Sealer` carries `#[must_use]`.

All workspace callers, adapters, tests, benchmarks, and Lean proofs (`AeadDispatch`, `AesGcmApi`, `GcmKey`, `ChaCha20Poly1305`, `XChaCha20Poly1305`) pass.

Non-goals: changing sealing `Nonce` / `Iv<'_>` uniqueness wrappers, changing `rind::hpke`'s public single-slice `aad: &[u8]` (RFC 9180 defines single-buffer AAD, `rind-rustls` ECH passes single slices, and keeping it avoids touching [PR #1827](https://github.com/kixel-ai/rind/pull/1827)'s HPKE proofs), adding a second typed/generic symmetric AEAD API alongside `&'static Algorithm`, adding an `Into<Aad>` wrapper trait, or changing `Sealer`'s cipher linking (owned by [sealer-links-one-cipher](/quest/m4/adoption/sealer-links-one-cipher.md)).

## Plan

Decided 2026-12-12 (maintainer, `/quest-plan`):

- ✅ Take `&[u8; 12]` on `aead::Key::open_*` (and `&[u8]` on `gcm::Key::open_*`), finish `RandomizedNonceKey`, and mark `Sealer` `#[must_use]` (rejected: keeping `Nonce`/`Iv` on `open_*`; dropping the change).
- ✅ Take vectored `aad: &[&[u8]]` directly across `rind::aead`, keeping `&'static Algorithm` as the single symmetric API (rejected: typed/generic symmetric fast paths; `impl Into<Aad<'_>>`; separate `*_vectored` methods; dropping vectored AAD).

Implementation steps:

- In `rind/src/aead.rs` and `rind/src/aead/gcm.rs`:
  - Change `Key::open_*` to take `nonce: &[u8; 12]` and `gcm::Key::open_*` to take `iv: &[u8]` (calling `check_gcm_iv(iv)?` internally); update rustdoc examples so decryption never wraps nonces in `assume_unique_for_key`.
  - Add `#[must_use = "call finish() to produce the authentication tag"]` on `Sealer`.
  - On `RandomizedNonceKey`: implement `Clone` under `Entry::new_secret()`, add `seal_in_place_separate_tag` and `open_in_place_separate_tag`, take `nonce: &[u8; 24]` on `open_in_place` and `open_in_place_separate_tag`, add `RandomNonce::as_bytes(&self) -> &[u8; 24]` and `TryFrom<&[u8]> for RandomNonce` returning `Error::WrongLength`, and implement `hkdf::KeyType` (using `KeyType::Output = RandomizedNonceKey` landed by [hkdf-infallible-and-no-okm](/quest/m4/api-cleanup/hkdf-infallible-and-no-okm.md), via a dedicated algorithm marker such as `aead::XCHACHA20_POLY1305` or `RandomizedNonceKey` marker type).
  - Thread `aad: &[&[u8]]` through `aead.rs`, `aead/gcm.rs`, `mid/aes_gcm.rs`, `mid/gcm_sealer.rs`, `mid/chacha20poly1305.rs`, and `mid/xchacha20poly1305.rs`: validate total AAD length with checked addition against AES-GCM's `2^61 - 1` limit before modifying `in_out`, keep a zero-overhead `[] | [single]` fast path straight to the fused single-slice kernels, and feed multi-slice AAD incrementally into GHASH / Poly1305 without heap allocation.
- Update workspace callers (`rind/src/high/hpke.rs`, `rind-rustls`, `rind-ring`, `rind-aws-lc-rs`, `rind-dimpl`, `rind-str0m` including dropping the `aads.concat()` allocation at `rind-str0m/src/srtp.rs:175-183`, `rind-bench`, `fuzz`, `rind/tests/`, `MIGRATING.md`).
- Add tests covering empty `&[]`, `&[b""]`, single-slice, multi-slice AAD crossing 16-byte block boundaries, differential equivalence against concatenated AAD, `RandomizedNonceKey` clone/separate-tag/HKDF derivation/zeroing/ctgrind, and `RandomNonce::try_from`.
- Benchmark paired single-slice short packets (`32B`, `quic-64B`, `1350B`) to confirm no regression from the `&[&[u8]]` fast path.
- Update AEAD Lean proofs (`AeadDispatch`, `AesGcmApi`, `GcmKey`, `ChaCha20Poly1305`, `XChaCha20Poly1305`, `HkdfAead`) and verify with `admin/prove lean`, `admin/ctgrind`, `tests/zeroing.rs`, and `just ci`.
- Mark the PR as breaking (`feat!:`) per `STABILITY.md`.

## Required

- [Remove rind-openmls and the five RustCrypto trait bridges](/quest/m0/slim-down/remove-unused-adapters.md) - avoids churning `rind-aead` and `rind-openmls` before their removal
- [Remove rind-python (pyrind and pyrind-cryptography)](/quest/m0/slim-down/remove-python.md) - avoids churning `rind-python` before its removal
- [Make hkdf::Salt::extract and Prk::expand infallible and remove Okm](/quest/m4/api-cleanup/hkdf-infallible-and-no-okm.md) - lands `hkdf::KeyType::Output` first so `RandomizedNonceKey` implements it once without a throwaway `From<Okm>`

## Related

- [Link only the key's cipher into aead::Sealer](/quest/m4/adoption/sealer-links-one-cipher.md)
- [Specialize aead::Key Ops dispatch by CPU tier and key size](/quest/m5/speed/aead-key-ops-specialization.md)
