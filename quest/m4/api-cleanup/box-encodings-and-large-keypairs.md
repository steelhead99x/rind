# [M] Back Pkcs8 and Spki with Box<[u8]> and box large rind::KeyPair variants

## Goal

`rind::encoding::Pkcs8` and `rind::encoding::Spki` store exact-sized heap slices (`Option<Box<[u8]>>` for `Pkcs8`, zeroed on drop; `Box<[u8]>` for `Spki`, keeping `Clone`) instead of worst-case ~5 KiB / ~2.6 KiB inline stack `Buffer`s, and `rind::KeyPair` boxes its genuinely large variants (`Rsa(Box<rsa::KeyPair>)`, `MlDsa44(Box<...>)`, `MlDsa65(Box<...>)`, `MlDsa87(Box<...>)`) while keeping small variants (`EcdsaP256`, `EcdsaP384`, `EcdsaP521`, `Ed25519`, and `SlhDsa*`, whose keys are at most 192 bytes) inline. Stack size for `ed25519`/`ecdsa` encoding exports drops from multi-KiB to a pointer pair, and `size_of::<rind::KeyPair>()` drops from the ~8-15 KiB `Rsa`/`MlDsa87` bound down to the inline ECDSA P-521 footprint (~2.5-3 KiB, dominated by `p521::VerifyingKey`'s two inline `ReuseCache` tables). All zeroing tests, heap-scratch checks, adapters, and Lean proofs pass.

Non-goals: boxing `ecdsa::KeyPair`, `slh_dsa::KeyPair` (which is <= 192 bytes; only its signatures are large and already boxed), `rsa::Signature`, `ecdsa::Signature`, `ed25519::Signature`, `encoding::Sec1`, or changing `no_std + alloc` requirements.

## Plan

Decided 2026-12-12 (maintainer, `/quest-plan`): ✅ back `Pkcs8` and `Spki` with exact-sized `Box<[u8]>` and box large variants (`Rsa`, `MlDsa*`) in `rind::KeyPair`, keeping `SlhDsa*` inline because its key pair is <= 192 bytes, far below inline ECDSA P-521 (rejected: keeping `rind::KeyPair` variants unboxed; dropping the change).

- In `rind/src/high/signature.rs`:
  - Replace `Pkcs8(Buffer<MAX_PKCS8_LEN>)` with `Pkcs8(Option<Box<[u8]>>)` following `argon2::Secret` (`rind/src/high/argon2.rs:67-70, 152-159`): `Drop` takes the `Box<[u8]>`, wipes the heap slice with `low::zeroise(&mut bytes)`, and wipes the emptied wrapper with `low::zeroise_value(self)`, verified by `rind/tests/zeroing.rs` and `rind/tests/heap_scratch.rs`.
  - Encode `Pkcs8` into an algorithm-sized stack temporary buffer and copy the written span into `Pkcs8(Some(Box<[u8]>))`, leaving the stack temporary unwiped per `AGENTS.md`'s wiping policy (only the heap slice and wrapper are wiped in `Pkcs8::drop`).
  - Replace `Spki(Buffer<MAX_SPKI_LEN>)` with `Spki(Box<[u8]>)`, encoding into a temporary buffer sized to the algorithm's own maximum and copying the written span into `Box<[u8]>`.
  - Keep `AsRef<[u8]>` and `Debug` (redacted for `Pkcs8`, byte-showing for `Spki`) unchanged.
- In `rind/src/high/signature/any.rs`:
  - Box `Rsa` and `MlDsa*` variants in `rind::KeyPair` (`Rsa(Box<rsa::KeyPair>)`, `MlDsa*(Box<ml_dsa::KeyPair<...>>)`), keeping `Ecdsa*`, `Ed25519`, and `SlhDsa*` inline.
  - Add a `const` size assertion bounding `size_of::<rind::KeyPair>()` tightly to the inline `ecdsa::KeyPair` footprint (verified on 64-bit targets, e.g., `size_of::<rind::KeyPair>() <= size_of::<ecdsa::KeyPair>() + 32`).
- Update callers matching on `rind::KeyPair` across the workspace (`rind-rustls`, `rind-rcgen`, `rind-jsonwebtoken`, `rind-dimpl`, `rind/tests/`, `fuzz`, `MIGRATING.md`).
- Update affected Lean proofs (`SignatureBuffer`, `MlDsaPkcs8`, `MlDsaSpki`, `RsaDispatch`, etc.) and verify with `admin/prove lean`, `admin/ctgrind`, `tests/zeroing.rs`, `tests/heap_scratch.rs`, and `just ci`.
- Mark the PR as breaking (`feat!:`) per `STABILITY.md` because `rind::KeyPair`'s public variant field types change.

## Required

- [Remove rind-openmls and the five RustCrypto trait bridges](/quest/m0/slim-down/remove-unused-adapters.md) - avoids churning removed adapters
- [Remove rind-python (pyrind and pyrind-cryptography)](/quest/m0/slim-down/remove-python.md) - avoids churning `rind-python` before its removal
