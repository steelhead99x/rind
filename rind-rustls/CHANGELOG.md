# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [0.23.6](https://github.com/kixel-ai/rind/compare/rind-rustls-v0.23.5...rind-rustls-v0.23.6) - 2026-12-11

### Added

- *(ecdsa)* PublicKey::new takes compressed and hybrid SEC 1 points ([#1638](https://github.com/kixel-ai/rind/pull/1638))
- *(hpke)* [**breaking**] HPKE's post-quantum KEMs ([#1442](https://github.com/kixel-ai/rind/pull/1442))

### Fixed

- *(rind-rustls)* TLS 1.3 HKDF on rind::hkdf, leaving no unwiped heap PRK ([#1639](https://github.com/kixel-ai/rind/pull/1639))
- *(rind-rustls)* import SignatureScheme only where wasm builds use it ([#1600](https://github.com/kixel-ai/rind/pull/1600))

### Other

- *(tests)* collapse integration test binaries into tests/it ([#1765](https://github.com/kixel-ai/rind/pull/1765))
- *(release)* set rind-rustls 0.23.6, rind-openmls 0.6.2, rind-openssl 3.0.1 by hand ([#1747](https://github.com/kixel-ai/rind/pull/1747))
- cut redundant tests, duplicated test scaffolding, and unread CI machinery ([#1552](https://github.com/kixel-ai/rind/pull/1552))

## [0.23.5](https://github.com/kixel-ai/rind/compare/rind-rustls-v0.23.4...rind-rustls-v0.23.5) - 2026-12-04

### Added

- *(rind)* EC public keys read in the forms aws-lc-rs reads, hybrid included ([#1230](https://github.com/kixel-ai/rind/pull/1230))
- *(rind-rustls)* MLKEM1024 and ML-DSA, for parity with rustls's aws-lc-rs provider ([#1215](https://github.com/kixel-ai/rind/pull/1215))

### Fixed

- *(rind-rustls,rind-aws-lc-rs)* [**breaking**] drop the adapters' fips feature ([#1477](https://github.com/kixel-ai/rind/pull/1477)); not in steelhead99x/rind, which keeps `fips`
- *(rind-rustls)* seal and open multipath QUIC packets per path ([#1278](https://github.com/kixel-ai/rind/pull/1278))

### Other

- FIPS builds of rind-rustls and rind-aws-lc-rs ([#873](https://github.com/kixel-ai/rind/pull/873))
- Clippy forbids accidental panics in rind and non-ring adapters ([#1175](https://github.com/kixel-ai/rind/pull/1175))
- Mutation testing is gone ([#1208](https://github.com/kixel-ai/rind/pull/1208))

## [0.23.4](https://github.com/kixel-ai/rind/compare/rind-rustls-v0.23.3...rind-rustls-v0.23.4) - 2026-11-28

Requires rind 0.4. This release matches rustls's `crypto::aws_lc_rs` API item for item, but for what its README lists under "What rind cannot back", such as `kx_group::MLKEM1024`: `default_provider()` returns `CryptoProvider`, not a `Result`, so drop the `.unwrap()`, and items rustls's provider lacks, such as `MissingFeature`, `empty_provider()`, the `verify` module, and `kx_group::SECP521R1`, are gone. A change that restores upstream's API is a bug fix, released as a patch (CONTRIBUTING.md's Releases section). The provider still offers only the ML-KEM-768 key-exchange groups. The other entries marked breaking change rind's API or another crate's, which this crate does not expose.

### Added

- rind's `ml-dsa` and `slh-dsa` features, on by default, so building rind with `default-features = false` leaves ML-DSA and SLH-DSA out, as the adapters do (rind-aws-lc-rs and rind-openssl turn ML-DSA back on); a build for one CPU links one tier, and CI holds rind's size in a binary ([#1008](https://github.com/kixel-ai/rind/pull/1008))
- rind-rustls and rind-aws-lc-rs build without std ([#968](https://github.com/kixel-ai/rind/pull/968))
- *(site)* the README and crates link rind.kixel.ai, and a pasted link shows a social card ([#844](https://github.com/kixel-ai/rind/pull/844))
- *(site)* a page per library at `/from/<library>`, with a picker on the landing page ([#826](https://github.com/kixel-ai/rind/pull/826))
- rind's adapters build for wasm32, and rind-rustls's and rind-ring's tests run on wasip2 ([#762](https://github.com/kixel-ai/rind/pull/762))
- [**breaking**] per-algorithm signature modules and one API shape; in rind, `aead::gcm::TagLength` is now `#[non_exhaustive]`, so a `match` on it needs a `_` arm ([#781](https://github.com/kixel-ai/rind/pull/781))
- *(kem)* [**breaking**] rind's typed ML-KEM API adds ML-KEM-512 and ML-KEM-1024 ([#606](https://github.com/kixel-ai/rind/pull/606))
- HPKE (RFC 9180), and rind-rustls's HPKE suites for ECH ([#585](https://github.com/kixel-ai/rind/pull/585))
- *(agreement)* [**breaking**] keys keep their public key and algorithm ([#529](https://github.com/kixel-ai/rind/pull/529))

### Fixed

- *(adapters)* match each adapter's API to its upstream's, and drop the drift list ([#783](https://github.com/kixel-ai/rind/pull/783))
- *(rustls)* [**breaking**] rind-rustls is rustls's aws-lc-rs provider, item for item ([#521](https://github.com/kixel-ai/rind/pull/521))

### Other

- rind-ring sizes RSA keys by their primes, as ring does ([#1032](https://github.com/kixel-ai/rind/pull/1032))
- gate nightly coverage across every tier, lint feature powersets, and run wasm32-unknown-unknown tests ([#965](https://github.com/kixel-ai/rind/pull/965))
- *(rustls)* hold rind's DIT guard across small records on Apple silicon ([#1011](https://github.com/kixel-ai/rind/pull/1011))
- *(adapters)* catch the mutants the adapter campaign excluded ([#792](https://github.com/kixel-ai/rind/pull/792))
- `rind::KeyPair` loads a PKCS#8 key of any signing type in one call ([#857](https://github.com/kixel-ai/rind/pull/857))
- every published function the coverage report listed runs under a test, or says why not ([#862](https://github.com/kixel-ai/rind/pull/862))
- ML-KEM-768 runs pyca/verified-garbage's code where it is faster ([#812](https://github.com/kixel-ai/rind/pull/812))
- time rustls handshakes on every logical CPU; pin handshake allocations ([#752](https://github.com/kixel-ai/rind/pull/752))
- diff each adapter's API against its upstream's ([#698](https://github.com/kixel-ai/rind/pull/698))
- release and queue from the kixel-ai org ([#711](https://github.com/kixel-ai/rind/pull/711))

## [0.23.3](https://github.com/kixel-ai/rind/compare/rind-rustls-v0.23.2...rind-rustls-v0.23.3) - 2026-11-08

### Other

- updated the following local packages: rind

## [0.23.2](https://github.com/kixel-ai/rind/compare/rind-rustls-v0.23.1...rind-rustls-v0.23.2) - 2026-11-08

### Other

- updated the following local packages: rind

## [0.23.1](https://github.com/kixel-ai/rind/compare/rind-rustls-v0.23.0...rind-rustls-v0.23.1) - 2026-11-07

### Other

- updated the following local packages: rind

## [0.23.0](https://github.com/kixel-ai/rind/compare/rind-rustls-v0.2.0...rind-rustls-v0.23.0) - 2026-11-07

### Added

- [**breaking**] each adapter's version matches the upstream it adapts ([#440](https://github.com/kixel-ai/rind/pull/440))

### Other

- *(release)* ship rind as 0.2.1, not 0.3.0 ([#457](https://github.com/kixel-ai/rind/pull/457))
- test iOS in the simulator and Android under cross ([#432](https://github.com/kixel-ai/rind/pull/432))

## [0.2.0](https://github.com/kixel-ai/rind/compare/rind-rustls-v0.1.13...rind-rustls-v0.2.0) - 2026-11-06

### Added

- [**breaking**] audit rind's public API, and apply its decisions, before 0.2.0 ([#383](https://github.com/kixel-ai/rind/pull/383))

### Fixed

- *(adapters)* [**breaking**] return each adapter's own MissingFeature, not rind's ([#420](https://github.com/kixel-ai/rind/pull/420))

### Other

- *(sha256)* [**breaking**] finish SHA-NI hashes in registers, and digest contexts by reference ([#352](https://github.com/kixel-ai/rind/pull/352))

## [0.1.13](https://github.com/kixel-ai/rind/compare/rind-rustls-v0.1.12...rind-rustls-v0.1.13) - 2026-11-05

### Added

- *(rind-rustls)* build a lean provider from per-algorithm exports ([#332](https://github.com/kixel-ai/rind/pull/332))

### Other

- add rind logos and credit upstream projects ([#313](https://github.com/kixel-ai/rind/pull/313))

## [0.1.12](https://github.com/kixel-ai/rind/compare/rind-rustls-v0.1.11...rind-rustls-v0.1.12) - 2026-11-03

### Other

- updated the following local packages: rind

## [0.1.11](https://github.com/kixel-ai/rind/compare/rind-rustls-v0.1.10...rind-rustls-v0.1.11) - 2026-11-03

### Other

- updated the following local packages: rind

## [0.1.10](https://github.com/kixel-ai/rind/compare/rind-rustls-v0.1.9...rind-rustls-v0.1.10) - 2026-11-02

### Other

- updated the following local packages: rind

## [0.1.9](https://github.com/kixel-ai/rind/compare/rind-rustls-v0.1.8...rind-rustls-v0.1.9) - 2026-11-02

### Other

- updated the following local packages: rind

## [0.1.8](https://github.com/kixel-ai/rind/compare/rind-rustls-v0.1.7...rind-rustls-v0.1.8) - 2026-11-02

### Other

- updated the following local packages: rind

## [0.1.7](https://github.com/kixel-ai/rind/compare/rind-rustls-v0.1.6...rind-rustls-v0.1.7) - 2026-11-02

### Other

- updated the following local packages: rind

## [0.1.6](https://github.com/kixel-ai/rind/compare/rind-rustls-v0.1.5...rind-rustls-v0.1.6) - 2026-11-02

### Other

- updated the following local packages: rind

## [0.1.5](https://github.com/kixel-ai/rind/compare/rind-rustls-v0.1.4...rind-rustls-v0.1.5) - 2026-11-01

### Other

- updated the following local packages: rind

## [0.1.4](https://github.com/kixel-ai/rind/compare/rind-rustls-v0.1.3...rind-rustls-v0.1.4) - 2026-11-01

### Other

- updated the following local packages: rind

## [0.1.3](https://github.com/kixel-ai/rind/compare/rind-rustls-v0.1.2...rind-rustls-v0.1.3) - 2026-11-01

### Other

- updated the following local packages: rind

## [0.1.2](https://github.com/kixel-ai/rind/compare/rind-rustls-v0.1.1...rind-rustls-v0.1.2) - 2026-11-01

### Added

- *(x86_64)* AES and GHASH without AVX or AES-NI ([#172](https://github.com/kixel-ai/rind/pull/172))

## [0.1.1](https://github.com/kixel-ai/rind/compare/rind-rustls-v0.1.0...rind-rustls-v0.1.1) - 2026-11-01

### Added

- *(aarch64)* run on CPUs without the crypto extension ([#157](https://github.com/kixel-ai/rind/pull/157))
- *(rustls)* SECP256R1MLKEM768, MLKEM768, secp521r1, and ECDSA P-521, as aws-lc-rs's provider ([#150](https://github.com/kixel-ai/rind/pull/150))

### Fixed

- *(rustls)* declare the oldest rustls rind-rustls builds and tests with ([#152](https://github.com/kixel-ai/rind/pull/152))

## [0.1.0](https://github.com/kixel-ai/rind/releases/tag/rind-rustls-v0.1.0) - 2026-10-31

### Added

- [**breaking**] adapters mirror their upstreams and refuse unsupported CPUs at setup ([#143](https://github.com/kixel-ai/rind/pull/143))
- [**breaking**] errors by role, and RSA components take only an RSA algorithm ([#142](https://github.com/kixel-ai/rind/pull/142))
- *(signature)* [**breaking**] one PublicKey, sign and verify constants, owned encodings, RSA key checks ([#140](https://github.com/kixel-ai/rind/pull/140))
- [**breaking**] aead::Key, typed tags, legacy submodules, infallible HKDF expand ([#139](https://github.com/kixel-ai/rind/pull/139))
- *(agreement,kem)* [**breaking**] PrivateKey::agree, public_key(), slice ciphertexts ([#137](https://github.com/kixel-ai/rind/pull/137))
- *(aead)* QUIC header-protection keys ([#132](https://github.com/kixel-ai/rind/pull/132))
- [**breaking**] rind::rand, deviation docs, and the aws-lc-rs API surface audit ([#94](https://github.com/kixel-ai/rind/pull/94))
- *(rustls)* prefer ChaCha20-Poly1305 without AES hardware ([#92](https://github.com/kixel-ai/rind/pull/92))
- [**breaking**] signature key pairs bound to algorithm constants ([#89](https://github.com/kixel-ai/rind/pull/89))
- *(hmac)* [**breaking**] reusable HMAC keys bound to an algorithm constant ([#83](https://github.com/kixel-ai/rind/pull/83))
- [**breaking**] agreement and kem modules with algorithm constants ([#79](https://github.com/kixel-ai/rind/pull/79))
- *(aead)* [**breaking**] AEAD and cipher keys bound to an algorithm constant ([#75](https://github.com/kixel-ai/rind/pull/75))
- [**breaking**] digest constants replace the Hash trait ([#77](https://github.com/kixel-ai/rind/pull/77))
- *(aead)* [**breaking**] AesGcm::new refuses a bad key length ([#43](https://github.com/kixel-ai/rind/pull/43))
- [**breaking**] AEADs refuse over-long messages ([#34](https://github.com/kixel-ai/rind/pull/34))
- P-384 on armv7 over fiat-crypto's arithmetic ([#23](https://github.com/kixel-ai/rind/pull/23))
- raw AES, AES-CTR, and ChaCha20 on armv7 ([#21](https://github.com/kixel-ai/rind/pull/21))
- *(rustls)* QUIC packet and header protection keys ([#15](https://github.com/kixel-ai/rind/pull/15))
- build armv7 on a libcrux backend ([#8](https://github.com/kixel-ai/rind/pull/8))
- [**breaking**] bootstrap rind from graviola ([#1](https://github.com/kixel-ai/rind/pull/1))

### Fixed

- *(rustls)* refuse oversized TLS 1.2 ChaCha20-Poly1305 records ([#135](https://github.com/kixel-ai/rind/pull/135))

### Other

- attribute every algorithm's source and license ([#88](https://github.com/kixel-ai/rind/pull/88))
- follow the move to kixel-ai/rind ([#50](https://github.com/kixel-ai/rind/pull/50))
- one workspace rust-version ([#33](https://github.com/kixel-ai/rind/pull/33))
- ctgrind the adapter crates' secret paths ([#19](https://github.com/kixel-ai/rind/pull/19))
- start rind at 0.1.0 and enable releases ([#2](https://github.com/kixel-ai/rind/pull/2))
