# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [3.0.1](https://github.com/kixel-ai/rind/compare/rind-openssl-v3.0.0...rind-openssl-v3.0.1) - 2026-12-11

### Added

- *(hpke)* [**breaking**] HPKE's post-quantum KEMs ([#1442](https://github.com/kixel-ai/rind/pull/1442))

### Fixed

- *(rind-openssl)* fail closed on kdf-type, P-521 signature size, bounded priv import, classical octet strings ([#1619](https://github.com/kixel-ai/rind/pull/1619))
- *(openssl)* honor ML-KEM encapsulation ikme ([#1408](https://github.com/kixel-ai/rind/pull/1408))

### Other

- *(release)* set rind-rustls 0.23.6, rind-openmls 0.6.2, rind-openssl 3.0.1 by hand ([#1747](https://github.com/kixel-ai/rind/pull/1747))
- cut redundant tests, duplicated test scaffolding, and unread CI machinery ([#1552](https://github.com/kixel-ai/rind/pull/1552))

## [3.0.0](https://github.com/kixel-ai/rind/releases/tag/rind-openssl-v3.0.0) - 2026-12-04

### Added

- *(rind)* EC public keys read in the forms aws-lc-rs reads, hybrid included ([#1230](https://github.com/kixel-ai/rind/pull/1230))
- *(ml-dsa)* stream messages in rind, and match OpenSSL 3.6's ML-KEM and ML-DSA in rind-openssl ([#1479](https://github.com/kixel-ai/rind/pull/1479))
- *(kem)* [**breaking**] X-Wing ([#861](https://github.com/kixel-ai/rind/pull/861))
- *(ml_dsa)* [**breaking**] sign and verify under a FIPS 204 context string ([#1126](https://github.com/kixel-ai/rind/pull/1126))
- *(openssl)* ML-KEM and ML-DSA in rind-openssl for OpenSSL 3.5+ ([#1053](https://github.com/kixel-ai/rind/pull/1053))
- [**breaking**] always wipe keys, removing the `wipe` feature ([#609](https://github.com/kixel-ai/rind/pull/609))
- [**breaking**] per-algorithm signature modules and one API shape ([#781](https://github.com/kixel-ai/rind/pull/781))
- *(argon2)* rind offers Argon2id ([#634](https://github.com/kixel-ai/rind/pull/634))

### Fixed

- *(openssl)* match EC derive and config behavior ([#1399](https://github.com/kixel-ai/rind/pull/1399))
- *(openssl)* import key pointers and secure private exports ([#1445](https://github.com/kixel-ai/rind/pull/1445))
- take upstream changes since the pins (2026-11-28 run) ([#1183](https://github.com/kixel-ai/rind/pull/1183))
- *(rind-openssl)* ML-DSA signature tests require OpenSSL 3.5 ([#1173](https://github.com/kixel-ai/rind/pull/1173))
- *(sha512)* run no VSHA512 instruction on x86_64 ([#821](https://github.com/kixel-ai/rind/pull/821))

### Other

- Every LICENSE a package ships equals the root's, and scan-license checks it ([#1287](https://github.com/kixel-ai/rind/pull/1287))
- rind's x86_64 AVX2 AES-GCM update kernels are structured copies proven constant-time ([#1275](https://github.com/kixel-ai/rind/pull/1275))
- *(ed25519)* Zen 3 verifies on curve25519-dalek's AVX2 backend ([#1248](https://github.com/kixel-ai/rind/pull/1248))
- Clippy forbids accidental panics in rind and non-ring adapters ([#1175](https://github.com/kixel-ai/rind/pull/1175))
- The NIST curves in rind's OpenSSL provider ([#868](https://github.com/kixel-ai/rind/pull/868))
- Prebuilt rind-openssl libraries ([#874](https://github.com/kixel-ai/rind/pull/874))
- Argon2id runs NEON on aarch64, and AVX-512F and SSSE3 on x86_64 ([#822](https://github.com/kixel-ai/rind/pull/822))
- release ([#1058](https://github.com/kixel-ai/rind/pull/1058))
- *(aarch64)* SLH-DSA runs SHA-256 four lanes at a time; ML-KEM compresses on mlkem-native's NEON ([#1036](https://github.com/kixel-ai/rind/pull/1036))
- armv7 without the crypto extension runs aws-lc's NEON AES and GHASH ([#913](https://github.com/kixel-ai/rind/pull/913))
- rind-openssl's ctgrind tests pass on the nightly toolchain ([#805](https://github.com/kixel-ai/rind/pull/805))
- *(ed25519)* x86_64 verification multiplies half-size scalars ([#768](https://github.com/kixel-ai/rind/pull/768))
- take upstream changes since the pins (2026-11-14 run) ([#787](https://github.com/kixel-ai/rind/pull/787))
- rind as an OpenSSL 3 provider for X25519 and Ed25519 ([#658](https://github.com/kixel-ai/rind/pull/658))
