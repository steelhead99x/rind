# [M] Prove remaining hot-tier HPKE suites and x86_64 RSA-OAEP / RSA-3072/4096

## Goal

Close the remaining unmarked hot-tier HPKE and x86_64 RSA gaps in `ALGORITHMS.md` on `x86_64` and `aarch64` so every mainline HPKE suite and RSA-OAEP / multi-size RSA path earns `✓` in `benchmarks/verified/`:

- **HPKE beyond X25519 + AES-128-GCM** (`benchmarks/verified/hpke.toml`): prove `rind::hpke` sender/recipient setup, export-only mode, and seal/open on `x86_64` and `aarch64` for DHKEM(P-256/P-384/P-521), ML-KEM-{512,768,1024}, X-Wing, HKDF-SHA{384,512}, AES-256-GCM, and ChaCha20-Poly1305 against `Rind.HaclHpke` / `Rind.Exec.HpkeSpec`.
- **x86_64 RSA-OAEP and RSA-3072/4096** (`benchmarks/verified/rsa.toml`): prove `rind::rsa::oaep` encryption, decryption, and `EncryptingKey`/`DecryptingKey` loaders on `x86_64` (mirroring AArch64's already-proven `OaepApi`/`OaepLoad`), and extend x86_64 and aarch64 RSA verification/signing coverage to RSA-3072 and RSA-4096 PSS/PKCS#1 v1.5 across SHA-256/384/512 (plus `no AVX2` x86_64 where proven assembly already exists).

Non-goals: proving `RsaGenerate` (blocked by upstream Aeneas limitations tracked in [aeneas-fn-pointers](/quest/m4/aeneas-fn-pointers.md)), duplicating open-assumption discharge on already-registered X25519 HPKE and x86_64 RSA-4096 PKCS#1 rows (owned by [discharge-hpke-and-rsa4096-assumptions](/quest/m1/foundations/discharge-hpke-and-rsa4096-assumptions.md)), or proving `portable` RSA/HPKE (owned by [portable](/quest/m2/portable/README.md)).

## Plan

Decided 2027-01-01 (maintainer, `/quest-plan` vision backlog audit): ✅ cover the remaining hot-tier HPKE suites and x86_64 RSA-OAEP / RSA-3072/4096 paths explicitly under `m2/verified/` so `ALGORITHMS.md`'s hot-tier tables have no unmarked mainline PQ/HPKE/RSA gaps (`VISION.md`).

- Wait for [verify-pre-1-0-api](/quest/m0/verify-pre-1-0-api.md) (which completes `monomorphic-agreement` `#3238`, `monomorphic-hmac-hkdf-pbkdf2`, and the `0.6.0` RSA floor/OID wave) so HPKE and RSA proofs target the frozen pre-1.0 API once without double migration.
- Reuse `proofs/Rind/X86_64/OaepApi.lean` and `OaepLoad.lean` (already shared via `admin/lean-copies` with AArch64!) to register x86_64 OAEP witnesses in `proofs/Rind/X86_64/Checks/RsaWitnesses.lean` and `benchmarks/verified/rsa.toml`.
- Extend `proofs/Rind/X86_64/Hpke.lean` and `HpkeHacl.lean` (copied to AArch64) across all DHKEM and PQ KEM suites and AEAD/KDF combinations, keeping each entry free of `open_assumptions`.
- Verify with `just prove lean --changed`, `admin/bench-report check`, `admin/audit fix`, and `just ci`.

## Hosts

- linux - Aeneas extraction, Lean proofs, and `admin/prove lean --changed` run on Linux (`azure-x64` or `azure-arm`)

## Required

- [Verify rind's pre-1.0 public API surface end-to-end](/quest/m0/verify-pre-1-0-api.md) - freezes monomorphic `agreement`, `hmac`/`hkdf`, and `rsa` APIs so HPKE and RSA-OAEP proofs migrate once

## Related

- [Discharge open theorem assumptions on HPKE and x86_64 RSA-4096 rows](/quest/m1/foundations/discharge-hpke-and-rsa4096-assumptions.md) - discharges open assumptions on the already-registered X25519 HPKE and x86_64 RSA-4096 rows
- [Every rind path is proven, with the smallest trust base](/quest/m2/verified/README.md) - parent verification epic
