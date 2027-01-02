# [M] Harden rind::rsa 2048-bit key floors and id-RSAES-OAEP OID separation

## Goal

Tighten `rind::rsa`'s misuse resistance and move `rind-ring`/`rind-aws-lc-rs`'s legacy quirks behind `rind::rsa::legacy`:

- Enforce a `>= 2048`-bit modulus floor directly in `rind::rsa::KeyPair` constructors (`from_pkcs8`, `from_pkcs1`, `from_components`), moving `rind-ring`'s 2047-bit compatibility (`prime_bits()`, `VerificationAlgorithm::floor_in_bytes()`, and a 2047-bit loader) behind `rind::rsa::legacy` so direct callers and the five other adapters get `>= 2048` bits by construction without manual `modulus_bits() < 2048` checks.
- Reject `id-RSAES-OAEP` PKCS#8 and SPKI OIDs on `rind::rsa::KeyPair` and `rind::rsa::PublicKey`, accepting `id-RSAES-OAEP` only in `rsa::DecryptingKey` and `rsa::EncryptingKey` so encryption-only keys cannot silently sign or verify in `rind` core (while providing a `rind::rsa::legacy` compatibility loader solely for `rind-aws-lc-rs` to preserve `aws-lc-rs`'s permissive OID parity per [the adapter rule in AGENTS.md](/AGENTS.md#required); `rind-ring` uses only the 2047-bit `rsaEncryption` loader, matching `ring 0.17.14` which rejects `id-RSAES-OAEP`).

All workspace callers, adapters, tests, `docs/migrating/guide.md`, and RSA/OAEP Lean proofs pass.

Non-goals: weakening `rind::rsa`'s default `KeyPair` / `PublicKey` loaders to accept `id-RSAES-OAEP` or 2047-bit moduli, introducing an upstream divergence in `rind-aws-lc-rs`, removing 1024-bit legacy RSA verification under `rsa::verify::legacy`, or adding `PublicKey::{modulus, exponent}` (split into rsa-public-key-components-and-der-cleanup).

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan`):
- ✅ Enforce `>= 2048` bits in `rind::rsa::KeyPair` (moving 2047-bit `rind-ring` compat under `rind::rsa::legacy`) AND reject `id-RSAES-OAEP` on signing/verifying keys (rejected: keeping `id-RSAES-OAEP` accepted on signing keys for aws-lc-rs parity; keeping 2047-bit keys on `rsa::KeyPair`).

Split non-breaking component accessors and `rsa::Plaintext` zeroization into parallel `[S]` sibling quests on 2026-12-28 (`/quest-plan` parallel-unblocking audit).

1. **OID separation & 2048-bit floor (`rind/src/high/{rsa.rs, signature/rsa.rs, oaep.rs}`):**
   - Split `key_algorithms!()` into signing/general OIDs (`rsaEncryption`, `id-ea-rsa`) for `rsa::KeyPair` / `rsa::PublicKey` and encryption OIDs (`rsaEncryption`, `id-RSAES-OAEP`, `id-ea-rsa`) for `rsa::DecryptingKey` / `rsa::EncryptingKey`.
   - Enforce `modulus_len_bits() >= 2048` inside `rsa::KeyPair::new`, moving 2047-bit loading (`rsaEncryption` only, matching `ring 0.17.14`), `prime_bits()`, and `VerificationAlgorithm::floor_in_bytes()` into `rind::rsa::legacy` for `rind-ring`, and exposing a separate `rind::rsa::legacy` permissive `id-RSAES-OAEP` PKCS#8/SPKI loader used solely by `rind-aws-lc-rs`. Delete redundant `modulus_bits() < 2048` checks in `rind-rustls`, `rind-rcgen`, `rind-jsonwebtoken`, `rind-object-store`, and `rind-aws-lc-rs`.
   - Document the `id-RSAES-OAEP` signing rejection in `rind`'s rustdoc and `docs/migrating/guide.md`, and add unit tests verifying both strict rejection on `rind::rsa::{KeyPair, PublicKey}` and upstream parity on `rind-aws-lc-rs`.
2. **Proofs & validation:**
   - Re-extract with Aeneas and update RSA / OAEP Lean proofs (`Rsa`, `RsaApi`, `RsaLoad`, `OaepApi`, `OaepLoad`, `Der/Keys`) across x86_64, aarch64, and portable; verify with `just prove lean --changed`, `admin/ctgrind`, `admin/adapter-api`, and `just ci`.
   - Mark the PR as breaking (`feat!:`) per `docs/stability.md`.

## Hosts

- linux - Lean proof checking and Aeneas extraction run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Accept RFC 4055 RSAES-OAEP-params in RSA SubjectPublicKeyInfo decoding](/quest/m0/rsa-oaep-spki-params.md) - updates `id-RSAES-OAEP` SPKI parameter decoding
- [Clean up rind's pre-1.0 public API for safety, footprint, and consistency](/quest/m4/api-cleanup/README.md) - coordinates pre-1.0 API breaking changes
