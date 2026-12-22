# [M] Take &PublicKey in agreement::PrivateKey::agree and cache the parsed point

## Goal

`rind::agreement::PrivateKey::agree` takes `&agreement::PublicKey` instead of `&[u8]`, `agreement::PublicKey` caches its parsed and validated curve point (built once in `PublicKey::new` / `from_spki`, supporting uncompressed, compressed, and hybrid NIST points), passing a `PublicKey` of another algorithm fails with `Error::Unsupported`, and all workspace callers, adapters, tests, and Lean proofs are updated.

Non-goals: keeping a second raw-slice `agree(&[u8])` method alongside `agree(&PublicKey)`.

## Plan

Decided 2026-12-12 (maintainer, `/quest-plan`): ✅ change `agreement::PrivateKey::agree` to take `&PublicKey` and cache the parsed point inside `PublicKey` (rejected: keeping `agree(&[u8])` and adding `agree_public(&PublicKey)`; dropping the change).

- In `rind/src/high/agreement.rs`:
  - Store the validated curve public key (`x25519::PublicKey`, `p256::PublicKey`, `p384::PublicKey`, `p521::PublicKey`) alongside the encoded uncompressed bytes inside `PublicKey` (preserving `Zeroable` so `PrivateKey`'s whole-value drop zeroing still wipes every byte, and preserving dead-code stripping so naming one algorithm links only that curve's parsing and agreement code).
  - Change `PrivateKey::agree(&self, peer: &PublicKey) -> Result<SharedSecret, Error>` to check that `peer` matches `self`'s algorithm (returning `Error::Unsupported` on mismatch) and run Diffie-Hellman directly on the cached parsed point without re-validating it.
  - Ensure `PrivateKey::public_key(&self)` constructs its `PublicKey` without re-validating the point from bytes when the curve already holds it.
- Update callers across the workspace: `rind/src/high/hpke.rs` (note RFC 9180 still hashes `enc` as sent on the wire while passing the parsed `PublicKey` to `agree`), `rind-rustls`, `rind-ring`, `rind-aws-lc-rs`, `rind-dimpl`, `rind-str0m`, `rind-bench`, `fuzz`, `rind/tests/`, and `MIGRATING.md`.
- Add unit tests verifying algorithm mismatch returns `Error::Unsupported`, compressed and hybrid NIST points agree cleanly through `PublicKey::new` -> `agree`, and `tests/zeroing.rs` + `admin/ctgrind` pass.
- Update affected Lean agreement/HPKE proofs and verify with `admin/prove lean`, `admin/ctgrind`, and `just ci`.
- Mark the PR as breaking (`feat!:`) per `STABILITY.md`.

## Required

- [Remove rind-openmls and the five RustCrypto trait bridges](/quest/m0/slim-down/remove-unused-adapters.md) - avoids churning `rind-openmls` and `rind-kem` before their removal
- [Remove rind-python (pyrind and pyrind-cryptography)](/quest/m0/slim-down/remove-python.md) - avoids churning `rind-python` before its removal
