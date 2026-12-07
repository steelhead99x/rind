# [S] rind-signature adds inherent ed25519::SigningKey::verify and removes infallible multipart concat

## Goal

`rind-signature` exposes an inherent `ed25519::SigningKey::verify` matching `ed25519-dalek` and removes infallible `msg.concat()` from `multipart_sign` and `multipart_verify` by streaming ECDSA and ML-DSA directly through `rind` and using fallible concatenation for Ed25519 and RSA.

Non-goals: adding new streaming Ed25519 or RSA APIs to `rind`, or backporting to `rustcrypto-prev` in this PR (port to `rustcrypto-prev` as a follow-up once this lands on `main`).

## Plan

- **Inherent `ed25519::SigningKey::verify` ([#1580](https://github.com/kixel-ai/rind/issues/1580)):** Add `pub fn verify(&self, message: &[u8], signature: &Signature) -> Result<(), Error>` to `impl SigningKey` in `rind-signature/src/ed25519.rs` delegating to `<Self as Verifier<Signature>>::verify` (or `self.verifying_key().verify(...)`), matching `ed25519-dalek` 3.0.0. Add a test in a module that does not import `Verifier`.
- **Multipart streaming and fallible fallback ([#1588](https://github.com/kixel-ai/rind/issues/1588)):**
  - `rind-signature/src/ecdsa.rs` (`multipart_sign`, `multipart_verify`): hash parts iteratively with `rind::digest::Context` and call `sign_digest` / `verify_digest` (`rind/src/high/signature/ecdsa.rs:426,668`) with O(1) memory.
  - `rind-signature/src/ml_dsa.rs` (`multipart_sign`, `multipart_verify`): stream parts through `rind`'s `signer(b"")` / `verifier(b"")` (`rind/src/high/signature/ml_dsa.rs:97,260`) with O(1) memory.
  - `rind-signature/src/ed25519.rs` and `rsa.rs`: replace `msg.concat()` with a shared fallible helper using `checked_add` and `Vec::try_reserve_exact`, returning `Err(Error::new())` on overflow or allocation failure instead of panicking on 32-bit `isize::MAX` or aborting on OOM.
  - Update `rind-signature/README.md:7` so it reflects streaming ECDSA and ML-DSA and fallible buffering for Ed25519 and RSA.
- Add differential tests covering empty slices, split boundaries, and fallible length-overflow errors. Note a follow-up port to `rustcrypto-prev` ([previous-majors](/quest/m2/rustcrypto/previous-majors.md)) once this merges.

## Closes

- [#1580](https://github.com/kixel-ai/rind/issues/1580)
- [#1588](https://github.com/kixel-ai/rind/issues/1588)

## Related

- [Release the previous-major RustCrypto adapters from the rustcrypto-prev branch](/quest/m2/rustcrypto/previous-majors.md) - `rind-signature` 2.x on `rustcrypto-prev` should receive the inherent `verify` and multipart fixes once landed on `main`
