# [M] RSA verification and signing are proven end to end on aarch64

## Goal

RSA-2048 and RSA-4096 PKCS#1 v1.5 and PSS verification and signing (plus OAEP) earn `benchmarks/verified.toml`'s strict `✓` on aarch64 Linux, and on macOS where `admin/apple-bytes` passes for the routines the rows name (on 2026-11-29 it found aarch64's `bn_mul_mont` matching only in its layout, as its inner 32-byte alignment pads by where Mach-O puts its entry, so such a row takes `os = "linux"`).

## Plan

- Keep `proofs/Rind/Aarch64/RsaMont.lean` hand-written. It proves the Montgomery products under `LinuxBuild` from rind's combined HOL Light `BN_MUL_MONT_SUBROUTINE_CORRECT` theorem. The [maintainer accepted](https://github.com/kixel-ai/rind/pull/934#issuecomment-7405171090) the import's trusted Linux address bounds for the 4x path's `x + 32` and `m + 32`.
- Translate and instantiate `RsaPublic`, `RsaVerify`, `RsaPss`, `RsaDispatch`, `RsaPrivKey`, `RsaExp`, `RsaGather`, `RsaPrivate`, and OAEP on aarch64 over the hand-written `RsaMont.lean`'s `MontProducts` and aarch64's proven SHA-256/SHA-512/CT-compare axioms.
- Prove any aarch64-specific table-gather or glue differences via Aeneas to Lean under the composition rule.
- Pin the top-level aarch64 RSA verification, signing, and OAEP theorems in `proofs/Rind/Aarch64/Axioms.lean`, document RSA-2048, RSA-4096, and OAEP in `proofs/README.md`, and add `benchmarks/verified.toml` entries for the existing `rsa2048-*` rows in `admin/bench-report`'s `OPERATIONS` (registering `rsa4096`/`oaep` rows first if badging them).

## Required

- [RSA signing, decryption, and key generation are proven](/quest/m4/verified/rsa-sign.md) - completes the shared Aeneas proofs of PKCS#1 v1.5, PSS, OAEP, and RSA-4096 signing
- [RSA SPKI and PKCS#8 key loading are proven](/quest/m4/verified/der-keys-and-ecdsa-signatures.md) - encodes a public key's PKCS#1 DER on first use, so the verify rows' timed `PublicKey::new` runs no encoder, and states RSA key loading on x86_64, which aarch64's can follow
