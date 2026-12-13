# [S] Rename rsa::PublicKey::new and rsa::EncryptingKey::new to from_pkcs1

## Goal

`rind::rsa::PublicKey::new` and `rind::rsa::EncryptingKey::new` are renamed to `from_pkcs1`, so every DER loader in `rind` names its encoding (`from_pkcs1`, `from_pkcs8`, `from_spki`, `from_sec1`) and `new` is reserved exclusively for raw key bytes. All workspace callers, adapters, tests, docs, `MIGRATING.md`, and Lean proofs are updated.

Non-goals: keeping deprecated `new` aliases on `rsa::PublicKey` or `rsa::EncryptingKey`, or changing `from_spki` / `from_components`.

## Plan

Decided 2026-12-12 (maintainer, `/quest-plan`): ✅ rename `rsa::PublicKey::new` and `rsa::EncryptingKey::new` to `from_pkcs1` (rejected: keeping `new`).

- Rename `PublicKey::new` -> `PublicKey::from_pkcs1` in `rind/src/high/signature/rsa.rs` and `EncryptingKey::new` -> `EncryptingKey::from_pkcs1` in `rind/src/high/oaep.rs`.
- Update all callers and docs across `rind/src/lib.rs`, `rind/tests/`, `rind-rustls`, `rind-ring`, `rind-aws-lc-rs`, `rind-jsonwebtoken`, `rind-rcgen`, `rind-bench`, `fuzz`, `ARCHITECTURE.md`, and `MIGRATING.md`.
- Update Lean proof references (`proofs/Rind/{X86_64,Aarch64}/RsaDispatch.lean` and related files) and verify with `admin/prove lean` and `just ci`.
- Mark the PR as breaking (`feat!:`) per `STABILITY.md`.

## Required

- [Remove rind-openmls and the five RustCrypto trait bridges](/quest/m0/slim-down/remove-unused-adapters.md) - avoids churning `rind-signature` before its removal
- [Remove rind-python (pyrind and pyrind-cryptography)](/quest/m0/slim-down/remove-python.md) - avoids churning `rind-python` before its removal
