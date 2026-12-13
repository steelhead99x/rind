# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [0.2.1](https://github.com/kixel-ai/rind/compare/rind-python-v0.2.0...rind-python-v0.2.1) - 2026-12-11

### Added

- *(ecdsa)* PublicKey::new takes compressed and hybrid SEC 1 points ([#1638](https://github.com/kixel-ai/rind/pull/1638))

### Fixed

- *(release)* require prebuilt bumps for dependency lock updates ([#1498](https://github.com/kixel-ai/rind/pull/1498))

### Other

- pin Vale and aws-lc axiom quotes ([#1549](https://github.com/kixel-ai/rind/pull/1549))
- Lean states pyca/verified-garbage's IFMA P-256 ECDH leakage, and BINSEC checks its Rust, retiring its SDE trace ([#1184](https://github.com/kixel-ai/rind/pull/1184))
- Correct SPDX headers on files embedding narrower-licensed upstream code ([#1640](https://github.com/kixel-ai/rind/pull/1640))
- x86_64 VAES AES-CTR and AES-CBC decrypt via pyca/verified-garbage ([#1439](https://github.com/kixel-ai/rind/pull/1439))
- state rind's goal, simplify the README, and correct stale claims ([#1585](https://github.com/kixel-ai/rind/pull/1585))
- cut redundant tests, duplicated test scaffolding, and unread CI machinery ([#1552](https://github.com/kixel-ai/rind/pull/1552))
- *(armv7)* compose ChaCha20-Poly1305 seal and open proofs ([#1451](https://github.com/kixel-ai/rind/pull/1451))

## [0.2.0](https://github.com/kixel-ai/rind/compare/rind-python-v0.1.3...rind-python-v0.2.0) - 2026-12-04

x86_64 macOS wheels no longer ship and CI no longer tests Intel Macs. To install pyrind on an Intel Mac, build the source distribution with a Rust toolchain.

pyrind takes the shape rind 0.4 did: `pyrind.signature` is gone, and `pyrind.ecdsa`, `pyrind.ed25519`, and `pyrind.rsa` each have a `KeyPair` and a `PublicKey`, with their algorithms under each module's `sign` and `verify`. A public key's constructor takes the algorithm's own encoding, `from_spki` a `SubjectPublicKeyInfo`, and `to_spki` is only on public keys. An RSA public key is bound to no algorithm: `verify` takes one, and raises `KeyRejected` for a modulus below its floor, where 0.1 refused the key as it loaded. Every `public_key()` returns the same object each call. pyrind-cryptography 0.1.1 moves to these calls and keeps pyca/cryptography's API.

| pyrind 0.1 | pyrind 0.2 |
|---|---|
| `signature.EcdsaKeyPair` | `ecdsa.KeyPair` |
| `signature.Ed25519KeyPair` | `ed25519.KeyPair` |
| `signature.RsaKeyPair` | `rsa.KeyPair` |
| `signature.EcdsaSigningAlgorithm` | `ecdsa.SigningAlgorithm` |
| `signature.RsaSigningAlgorithm` | `rsa.SigningAlgorithm` |
| `signature.VerificationAlgorithm`, for ECDSA | `ecdsa.VerificationAlgorithm` |
| `signature.VerificationAlgorithm`, for Ed25519 | none: `ed25519.PublicKey` takes no algorithm |
| `signature.RsaVerificationAlgorithm` | `rsa.VerificationAlgorithm` |
| `signature.sign.ECDSA_P256_SHA256_ASN1` and the other `ECDSA_` | `ecdsa.sign.P256_SHA256_ASN1` and so on |
| `signature.sign.RSA_PKCS1_SHA256` and the other `RSA_` | `rsa.sign.PKCS1_SHA256` and so on |
| `signature.verify.ECDSA_P256_SHA256_ASN1` and the other `ECDSA_` | `ecdsa.verify.P256_SHA256_ASN1` and so on |
| `signature.verify.ED25519` | none |
| `signature.verify.RSA_PKCS1_SHA256` and the other `RSA_` | `rsa.verify.PKCS1_SHA256` and so on |
| `signature.verify.legacy.RSA_PKCS1_1024_SHA1` and the others | `rsa.verify.legacy.PKCS1_1024_SHA1` and so on |
| `signature.PublicKey(verify.ECDSA_P256_SHA256_ASN1, point)` | `ecdsa.PublicKey(ecdsa.verify.P256_SHA256_ASN1, point)`, which refuses a `SubjectPublicKeyInfo` |
| `signature.PublicKey(verify.ED25519, key)` | `ed25519.PublicKey(key)`, which refuses a `SubjectPublicKeyInfo` |
| `signature.PublicKey(verify.RSA_PKCS1_SHA256, der)`, PKCS#1 or SPKI | `rsa.PublicKey(der)`, PKCS#1 only, or `rsa.PublicKey.from_spki(der)` |
| `signature.PublicKey.from_spki(algorithm, der)` | `ecdsa.PublicKey.from_spki(algorithm, der)`, `ed25519.PublicKey.from_spki(der)`, or `rsa.PublicKey.from_spki(der)` |
| `signature.PublicKey.from_components(algorithm, n, e)` | `rsa.PublicKey.from_components(n, e)` |
| `public_key.verify(message, signature)`, for RSA | `public_key.verify(algorithm, message, signature)` |
| an RSA key below the algorithm's floor, refused as it loads | refused with `KeyRejected` by `verify` |
| none | `rsa.PublicKey.modulus_len()` |
| `RsaKeyPair.public_key(algorithm)` | `rsa.KeyPair.public_key()` |
| `EcdsaKeyPair.to_spki()`, `Ed25519KeyPair.to_spki()`, `RsaKeyPair.to_spki()` | `key_pair.public_key().to_spki()` |
| `rsa.DecryptingKey.to_spki()` | `decrypting_key.public_key().to_spki()` |
| `rsa.EncryptingKey(algorithm, der)`, PKCS#1 or SPKI | `rsa.EncryptingKey(algorithm, der)`, PKCS#1 only, or `rsa.EncryptingKey.from_spki(algorithm, der)` |
| `key_wrap.AesKek.wrap(key)`, `unwrap(wrapped)` | `wrap_key(key_wrap.Mode.KW, key)`, `unwrap_key(key_wrap.Mode.KW, wrapped)` |
| `key_wrap.AesKek.wrap_padded(key)`, `unwrap_padded(wrapped)` | `wrap_key(key_wrap.Mode.KWP, key)`, `unwrap_key(key_wrap.Mode.KWP, wrapped)` |

### Added

- *(vg)* re-pin pyca/verified-garbage to 7768cb5e ([#1253](https://github.com/kixel-ai/rind/pull/1253))
- *(python)* [**breaking**] pyrind takes rind 0.4's shape ([#1213](https://github.com/kixel-ai/rind/pull/1213))

### Fixed

- *(pyrind-cryptography)* preserve retries and release GCM buffers ([#1395](https://github.com/kixel-ai/rind/pull/1395))
- take upstream changes since the pins (2026-11-28 run) ([#1183](https://github.com/kixel-ai/rind/pull/1183))
- *(deps)* curve25519-dalek 5.1.0 for RUSTSEC-2026-0620 ([#1223](https://github.com/kixel-ai/rind/pull/1223))

### Other

- rind's x86_64 SSE4.1 ChaCha20-Poly1305 seal and open are structured copies proven constant-time ([#1306](https://github.com/kixel-ai/rind/pull/1306))
- rind's x86_64 AVX-512 AES-GCM update kernels are structured copies proven constant-time ([#1310](https://github.com/kixel-ai/rind/pull/1310))
- *(python)* test the sdist on PyPy and free-threaded CPython ([#1406](https://github.com/kixel-ai/rind/pull/1406))
- drop x86_64 macOS from CI and release artifacts ([#1397](https://github.com/kixel-ai/rind/pull/1397))
- Re-review PRs merged under quest v0.27.0-v0.29.0 ([#1309](https://github.com/kixel-ai/rind/pull/1309))
- rind's Lean proofs move to Lean 4.36.0 with its Mathlib and Aeneas ([#1298](https://github.com/kixel-ai/rind/pull/1298))
- Speed up Ed25519 verification on Coffee Lake U0 ([#1427](https://github.com/kixel-ai/rind/pull/1427))
- aarch64 AES-192-GCM without SHA-3 via pyca/verified-garbage ([#1262](https://github.com/kixel-ai/rind/pull/1262))
- X25519 and Ed25519 verification run on AVX-IFMA without AVX-512 ([#1231](https://github.com/kixel-ai/rind/pull/1231))
- rind's x86_64 AVX2 AES-GCM update kernels are structured copies proven constant-time ([#1275](https://github.com/kixel-ai/rind/pull/1275))
- rind's x86_64 AVX2 ChaCha20-Poly1305 open is a structured copy proven constant-time ([#1273](https://github.com/kixel-ai/rind/pull/1273))
- *(ed25519)* Zen 3 verifies on curve25519-dalek's AVX2 backend ([#1248](https://github.com/kixel-ai/rind/pull/1248))
- Clippy forbids accidental panics in rind and non-ring adapters ([#1175](https://github.com/kixel-ai/rind/pull/1175))
- ristretto255's variable-base multiplication runs curve25519-dalek's AVX2 formulas ([#943](https://github.com/kixel-ai/rind/pull/943))
- SLH-DSA's SHAKE sets on x86_64 match the SPHINCS+ AVX2 C ([#872](https://github.com/kixel-ai/rind/pull/872))
- Argon2id runs NEON on aarch64, and AVX-512F and SSSE3 on x86_64 ([#822](https://github.com/kixel-ai/rind/pull/822))

## [0.1.3](https://github.com/kixel-ai/rind/compare/rind-python-v0.1.2...rind-python-v0.1.3) - 2026-11-28

pyrind's Python API only gains items in this release: `pyrind.cipher`, `pyrind.key_wrap`, and `copy()` on digest and HMAC contexts. The entries marked breaking, and those adding rind features such as SLH-DSA and Argon2id, change rind's Rust API, which pyrind builds on but does not expose. Its key objects wipe when Python frees them, though the `bytes` a key was loaded from or exported to are Python's and stay unwiped, and it still offers only ML-KEM-768: the typed ML-KEM API, which adds ML-KEM-512 and ML-KEM-1024, is rind's.

### Added

- [**breaking**] always wipe keys, removing the `wipe` feature ([#609](https://github.com/kixel-ai/rind/pull/609))
- [**breaking**] per-algorithm signature modules and one API shape; in rind, `aead::gcm::TagLength` is now `#[non_exhaustive]`, so a `match` on it needs a `_` arm ([#781](https://github.com/kixel-ai/rind/pull/781))
- *(hkdf)* [**breaking**] Prk::new loads a pseudorandom key, Prk::fill writes a slice ([#758](https://github.com/kixel-ai/rind/pull/758))
- *(kem)* [**breaking**] rind's typed ML-KEM API adds ML-KEM-512 and ML-KEM-1024 ([#606](https://github.com/kixel-ai/rind/pull/606))
- *(signature)* SLH-DSA, all twelve FIPS 205 parameter sets ([#641](https://github.com/kixel-ai/rind/pull/641))
- *(argon2)* rind offers Argon2id ([#634](https://github.com/kixel-ai/rind/pull/634))
- [**breaking**] rind needs no runtime CPU check ([#696](https://github.com/kixel-ai/rind/pull/696))
- *(fips)* [**breaking**] the rind-fips module, and HKDF's extract and expand and CBC's padded encrypt return Result ([#704](https://github.com/kixel-ai/rind/pull/704))
- *(release)* publish pyrind-cryptography to PyPI ([#618](https://github.com/kixel-ai/rind/pull/618))
- *(python)* pyrind-cryptography, pyca's hazmat API on pyrind ([#553](https://github.com/kixel-ai/rind/pull/553))
- *(agreement)* [**breaking**] keys keep their public key and algorithm ([#529](https://github.com/kixel-ai/rind/pull/529))

### Fixed

- *(python)* wipe copied secret arguments ([#959](https://github.com/kixel-ai/rind/pull/959))
- *(sha512)* run no VSHA512 instruction on x86_64 ([#821](https://github.com/kixel-ai/rind/pull/821))
- *(release)* release pyrind as 0.1.3, which pyrind-cryptography needs ([#688](https://github.com/kixel-ai/rind/pull/688))

### Other

- AES-GCM on Zen 5 runs verified-garbage's AVX-512 kernels from 6 KB ([#1139](https://github.com/kixel-ai/rind/pull/1139))
- rind's x86_64 AVX2 ChaCha20-Poly1305 seal is a structured copy proven constant-time ([#1144](https://github.com/kixel-ai/rind/pull/1144))
- rind's aarch64 ChaCha20-Poly1305 copy is laid out in its Lean model and proven constant-time ([#1118](https://github.com/kixel-ai/rind/pull/1118))
- rind states pyca/verified-garbage's leakage contracts for SVE2 ChaCha20-Poly1305 and x86_64 ML-KEM-768 ([#931](https://github.com/kixel-ai/rind/pull/931))
- s2n-bignum's gcm_ae and gcm_ad, and its key schedules, are Vale's ([#1050](https://github.com/kixel-ai/rind/pull/1050))
- AES-GCM on aarch64 is proven at every length for AES-128 and AES-256 ([#1045](https://github.com/kixel-ai/rind/pull/1045))
- *(aarch64)* SLH-DSA runs SHA-256 four lanes at a time; ML-KEM compresses on mlkem-native's NEON ([#1036](https://github.com/kixel-ai/rind/pull/1036))
- Fuzz the FFI boundaries of rind-dart, rind-python, and rind-fips ([#970](https://github.com/kixel-ai/rind/pull/970))
- armv7 inverts mod an RSA modulus as fast as RustCrypto ([#1007](https://github.com/kixel-ai/rind/pull/1007))
- Close existing adapter parity gaps across rind-rcgen, rind_cryptography, rind-ring, and rind-aws-lc-rs ([#961](https://github.com/kixel-ai/rind/pull/961))
- ChaCha20-Poly1305 on x86_64 with AVX-512 runs pyca/verified-garbage's code where it is faster ([#953](https://github.com/kixel-ai/rind/pull/953))
- RSA public-key setup runs pyca/verified-garbage's R² mod n where it is faster ([#952](https://github.com/kixel-ai/rind/pull/952))
- The portable backend's SHA-2 runs aws-lc's C block functions, ported to Rust ([#944](https://github.com/kixel-ai/rind/pull/944))
- P-384 earns the ✓ from pyca/verified-garbage's proof ([#926](https://github.com/kixel-ai/rind/pull/926))
- armv7 without the crypto extension runs aws-lc's NEON AES and GHASH ([#913](https://github.com/kixel-ai/rind/pull/913))
- aarch64 cipher::ChaCha20 runs pyca/verified-garbage's code where it is faster ([#882](https://github.com/kixel-ai/rind/pull/882))
- P-384 ECDSA runs pyca/verified-garbage's code where it is faster ([#847](https://github.com/kixel-ai/rind/pull/847))
- ChaCha20-Poly1305's aarch64 SVE2 one pass imports pyca/verified-garbage's theorems ([#885](https://github.com/kixel-ai/rind/pull/885))
- *(portable)* pure-Rust ESP32-S3 SHA-256 in IRAM, rolled SHA-512 and HChaCha ([#793](https://github.com/kixel-ai/rind/pull/793))
- PBKDF2 on aarch64 earns the ✓ from pyca/verified-garbage's proof ([#890](https://github.com/kixel-ai/rind/pull/890))
- P-256's proofs compose pyca/verified-garbage's theorems ([#888](https://github.com/kixel-ai/rind/pull/888))
- X25519 and Ed25519 on AVX-512 IFMA earn the ✓ from pyca/verified-garbage's proofs ([#887](https://github.com/kixel-ai/rind/pull/887))
- every published function the coverage report listed runs under a test, or says why not ([#862](https://github.com/kixel-ai/rind/pull/862))
- [**breaking**] digest contexts build their state in place, and hmac::Context::sign takes &mut self ([#864](https://github.com/kixel-ai/rind/pull/864))
- VG's ChaCha20 axioms are stated over its vendored spec, not rind's copy ([#886](https://github.com/kixel-ai/rind/pull/886))
- ML-KEM-768 imports pyca/verified-garbage's theorems as axioms, and its proof quest moves to m4 ([#858](https://github.com/kixel-ai/rind/pull/858))
- `cipher::ChaCha20` earns the ✓ from pyca/verified-garbage's proof ([#853](https://github.com/kixel-ai/rind/pull/853))
- P-256 runs pyca/verified-garbage's public key, ECDH, and verification where it is faster ([#846](https://github.com/kixel-ai/rind/pull/846))
- Vendored verified-garbage code matches the pinned 0aa40d6c ([#877](https://github.com/kixel-ai/rind/pull/877))
- PBKDF2 on aarch64 runs pyca/verified-garbage's code where it is faster ([#850](https://github.com/kixel-ai/rind/pull/850))
- ChaCha20-Poly1305 on aarch64 runs pyca/verified-garbage's code where it is faster ([#813](https://github.com/kixel-ai/rind/pull/813))
- ML-KEM-768 runs pyca/verified-garbage's code where it is faster ([#812](https://github.com/kixel-ai/rind/pull/812))
- `cipher::ChaCha20` runs verified-garbage's AVX2 and AVX-512 VL routines on x86_64 ([#811](https://github.com/kixel-ai/rind/pull/811))
- VG's ISA models are cosimulated for the instructions rind runs ([#815](https://github.com/kixel-ai/rind/pull/815))
- *(rsa)* RSA on AVX-512 IFMA runs pyca/verified-garbage's public operation and CRT where they measured faster ([#814](https://github.com/kixel-ai/rind/pull/814))
- *(ed25519)* x86_64 verification multiplies half-size scalars ([#768](https://github.com/kixel-ai/rind/pull/768))
- take upstream changes since the pins (2026-11-14 run) ([#787](https://github.com/kixel-ai/rind/pull/787))
- vendor the Wycheproof, CAVP, and CCTV vectors the tests read ([#714](https://github.com/kixel-ai/rind/pull/714))
- release and queue from the kixel-ai org ([#711](https://github.com/kixel-ai/rind/pull/711))

## [0.1.2](https://github.com/kixel-ai/rind/compare/rind-python-v0.1.1...rind-python-v0.1.2) - 2026-11-08

### Other

- *(python)* test musl and armv7 wheels ([#496](https://github.com/kixel-ai/rind/pull/496))

## [0.1.1](https://github.com/kixel-ai/rind/compare/rind-python-v0.1.0...rind-python-v0.1.1) - 2026-11-08

### Other

- updated the following local packages: rind

## [0.1.0](https://github.com/kixel-ai/rind/releases/tag/rind-python-v0.1.0) - 2026-11-07

### Added

- *(python)* pyrind, rind's API for Python ([#459](https://github.com/kixel-ai/rind/pull/459))
