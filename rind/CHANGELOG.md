# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Other

- *(aarch64)* run s2n-bignum's narrow-multiplier schedules for the elliptic curves and for RSA's 16- and 32-word Montgomery products (RSA-2048's CRT primes and modulus, RSA-4096's CRT primes) on Cortex-A72, Cortex-A76, and Neoverse N1. Other aarch64 cores, including ones this crate does not recognise, keep the `_alt` schedules and `bn_mul_mont`. Each narrow routine has s2n-bignum's HOL Light correctness proof, whose bytes `admin/prove-bytes` checks against rind's release build, and not yet the Lean composition

## [0.6.0](https://github.com/kixel-ai/rind/compare/rind-v0.5.0...rind-v0.6.0) - 2026-12-11

### Added

- *(proofs)* prove X-Wing on aarch64 without SHA-3 instructions ([#1548](https://github.com/kixel-ai/rind/pull/1548))
- *(proofs)* Argon2id's Rust traversal meets its memory wrapper's assertions ([#1574](https://github.com/kixel-ai/rind/pull/1574))
- *(ecdsa)* PublicKey::new takes compressed and hybrid SEC 1 points ([#1638](https://github.com/kixel-ai/rind/pull/1638))
- *(proofs)* compose armv7's NEON AES-GCM in Lean ([#1647](https://github.com/kixel-ai/rind/pull/1647))
- *(proofs)* verify armv7 SHA-1 compression ([#1458](https://github.com/kixel-ai/rind/pull/1458))
- *(bench-report)* mark proofs full (✓), assumed (?), or partial (◐) ([#1635](https://github.com/kixel-ai/rind/pull/1635))
- *(hpke)* [**breaking**] HPKE's post-quantum KEMs ([#1442](https://github.com/kixel-ai/rind/pull/1442))

### Fixed

- *(proofs)* apply aarch64 Encaps' constructor directly so check-core-models passes ([#1708](https://github.com/kixel-ai/rind/pull/1708))
- *(aarch64)* stage unaligned scalar SHA-512 input so NSym's alignment precondition holds ([#1642](https://github.com/kixel-ai/rind/pull/1642))
- *(vrf)* ECVRF-P256 verify hashes SEC 1's identity at infinity per RFC 9381 ([#1645](https://github.com/kixel-ai/rind/pull/1645))
- *(vg)* tighten the checks left from the 7768cb5e re-pin ([#1634](https://github.com/kixel-ai/rind/pull/1634))
- *(rind)* AVX-512 AES-GCM dispatch requires BMI2; ABI scanner reads doc-commented routines ([#1636](https://github.com/kixel-ai/rind/pull/1636))
- *(prove)* split aarch64's SHA-512 rows by SHA3, since Apple's build lacks the scalar routine ([#1610](https://github.com/kixel-ai/rind/pull/1610))
- *(test)* run the secret-entry panic test only where panics unwind ([#1602](https://github.com/kixel-ai/rind/pull/1602))
- *(kem)* wipe X-Wing decapsulation keys' trailing padding on 32-bit targets ([#1601](https://github.com/kixel-ai/rind/pull/1601))

### Other

- BINSEC checks the Rust around VG's SVE2 ChaCha20-Poly1305 on aarch64 ([#1782](https://github.com/kixel-ai/rind/pull/1782))
- *(mlkem)* prove rind's own ML-KEM samplers without assuming Halts ([#1740](https://github.com/kixel-ai/rind/pull/1740))
- Deduplicate AES-GCM GhashTable and speed up key setup ([#1774](https://github.com/kixel-ai/rind/pull/1774))
- *(tests)* collapse integration test binaries into tests/it ([#1765](https://github.com/kixel-ai/rind/pull/1765))
- ML-DSA's proofs hold without loop bounds ([#1743](https://github.com/kixel-ai/rind/pull/1743))
- Split asserting slice wrappers into unchecked routines for axiom generation ([#1732](https://github.com/kixel-ai/rind/pull/1732))
- ML-KEM's portable NTT wins back the speed counted loops cost ([#1735](https://github.com/kixel-ai/rind/pull/1735))
- *(x86_64)* run VG's 512-bit RSA-2048 CRT form on Zen 5 ([#1727](https://github.com/kixel-ai/rind/pull/1727))
- armv7's HMAC-SHA1 and HMAC-SHA256 are proven ([#1737](https://github.com/kixel-ai/rind/pull/1737))
- load-based taint for the RISC-V secret-branch proof ([#1734](https://github.com/kixel-ai/rind/pull/1734))
- Add armv7 AES-GCM entries to benchmarks/verified.toml ([#1736](https://github.com/kixel-ai/rind/pull/1736))
- *(mlkem)* hold a key pair's decoded encapsulation key once ([#1726](https://github.com/kixel-ai/rind/pull/1726))
- A native Windows host runs the Lean proof chain ([#1725](https://github.com/kixel-ai/rind/pull/1725))
- aarch64's HOL Light axioms are generated ([#1664](https://github.com/kixel-ai/rind/pull/1664))
- x86_64's HOL Light axioms are generated ([#1663](https://github.com/kixel-ai/rind/pull/1663))
- *(portable)* Poly1305 in 26-bit limbs on the ESP32-S3 ([#1572](https://github.com/kixel-ai/rind/pull/1572))
- prove x86_64 RSA-2048 signing with loaded keys ([#1185](https://github.com/kixel-ai/rind/pull/1185))
- Prove P-521 ECDH and ECDSA: agreement, keys, signing, and verification ([#1551](https://github.com/kixel-ai/rind/pull/1551))
- Ed25519 verification's AVX2 backend is proven ([#1583](https://github.com/kixel-ai/rind/pull/1583))
- RSA SPKI and PKCS#8 key loading are proven: lazy PKCS#1 encoding and RSA load proofs ([#1557](https://github.com/kixel-ai/rind/pull/1557))
- aarch64's eight-way AES-192-GCM main loops are proven ([#1189](https://github.com/kixel-ai/rind/pull/1189))
- pin Vale and aws-lc axiom quotes ([#1549](https://github.com/kixel-ai/rind/pull/1549))
- *(oprf)* ristretto255 HashToGroup checks the identity by its coordinates ([#1624](https://github.com/kixel-ai/rind/pull/1624))
- Lean states pyca/verified-garbage's IFMA P-256 ECDH leakage, and BINSEC checks its Rust, retiring its SDE trace ([#1184](https://github.com/kixel-ai/rind/pull/1184))
- *(armv7)* Ed25519 earns its armv7 ✓ ([#1598](https://github.com/kixel-ai/rind/pull/1598))
- ML-KEM's portable arithmetic is proven ([#1575](https://github.com/kixel-ai/rind/pull/1575))
- SLH-DSA's construction is proven ([#1563](https://github.com/kixel-ai/rind/pull/1563))
- Benchmark report refresh for rind 0.5.x ([#1480](https://github.com/kixel-ai/rind/pull/1480))
- Verify AES-GCM dispatch and VAES kernels on x86_64 ([#1525](https://github.com/kixel-ai/rind/pull/1525))
- ML-KEM-768 earns the ✓ from pyca/verified-garbage's proof ([#1558](https://github.com/kixel-ai/rind/pull/1558))
- *(ecdsa)* defer RFC 6979's closing update to the next draw ([#1629](https://github.com/kixel-ai/rind/pull/1629))
- Prove x86_64 VAES AES-CTR and AES-CBC decryption ([#1641](https://github.com/kixel-ai/rind/pull/1641))
- armv7's crypto-extension AES block, AES-CTR, and AES-CBC APIs are proven ([#1565](https://github.com/kixel-ai/rind/pull/1565))
- re-sweep VG 7768cb5e dispatch for aarch64 ChaCha20 and RSA-3072 IFMA ([#1661](https://github.com/kixel-ai/rind/pull/1661))
- ML-KEM's x86_64 reduction avoids AVX/SSE transition assists ([#1436](https://github.com/kixel-ai/rind/pull/1436))
- hold the proven aarch64 ChaCha20-Poly1305 copy's bytes in Apple's build ([#1643](https://github.com/kixel-ai/rind/pull/1643))
- pyca/verified-garbage's aarch64 AES-GCM: constant time and the spec bridge ([#1461](https://github.com/kixel-ai/rind/pull/1461))
- *(der)* translate asn1::Any's comparison, retiring its hand model ([#1584](https://github.com/kixel-ai/rind/pull/1584))
- Correct SPDX headers on files embedding narrower-licensed upstream code ([#1640](https://github.com/kixel-ai/rind/pull/1640))
- The AVX-IFMA X25519 ladder drops its stack-spill wipe ([#1597](https://github.com/kixel-ai/rind/pull/1597))
- rind-kem is on crates.io ([#1567](https://github.com/kixel-ai/rind/pull/1567))
- armv7's bitsliced AES-CTR is proven ([#1573](https://github.com/kixel-ai/rind/pull/1573))
- ECVRF, OPRF/VOPRF, and FROST are proven ([#1533](https://github.com/kixel-ai/rind/pull/1533))
- *(slhdsa)* shape mid::slhdsa for Aeneas and translate it ([#1615](https://github.com/kixel-ai/rind/pull/1615))
- x86_64 VAES AES-CTR and AES-CBC decrypt via pyca/verified-garbage ([#1439](https://github.com/kixel-ai/rind/pull/1439))
- ML-KEM-512 and ML-KEM-1024 are proven ([#1569](https://github.com/kixel-ai/rind/pull/1569))
- aws-lc's ChaCha20-Poly1305 seal and open are proven on aarch64 ([#1562](https://github.com/kixel-ai/rind/pull/1562))
- *(slh-dsa)* run each parameter set's ACVP signing as its own test ([#1609](https://github.com/kixel-ai/rind/pull/1609))
- armv7's crypto-extension AES and GHASH routines are constant-time ([#1564](https://github.com/kixel-ai/rind/pull/1564))
- *(armv7)* verify scalar SHA-512 and Rust dispatch ([#1453](https://github.com/kixel-ai/rind/pull/1453))
- X25519 and Ed25519 verification on AVX-IFMA without AVX-512 are proven ([#1305](https://github.com/kixel-ai/rind/pull/1305))
- armv7's ChaCha20, ChaCha20-Poly1305, and XChaCha20-Poly1305 are proven ([#1570](https://github.com/kixel-ai/rind/pull/1570))
- state rind's goal, simplify the README, and correct stale claims ([#1585](https://github.com/kixel-ai/rind/pull/1585))
- The nightly coverage gate passes, and stops failing on drift alone ([#1168](https://github.com/kixel-ai/rind/pull/1168))
- rind-digest, rind-aead, and rind-signature are on crates.io ([#1302](https://github.com/kixel-ai/rind/pull/1302))
- Argon2id selects exactly the reference blocks RFC 9106 allows ([#1518](https://github.com/kixel-ai/rind/pull/1518))
- armv7's x25519_NEON has a secret-independent trace proof ([#1517](https://github.com/kixel-ai/rind/pull/1517))
- *(bench)* report desktop's efficiency-core gaps ([#1413](https://github.com/kixel-ai/rind/pull/1413))
- cut redundant tests, duplicated test scaffolding, and unread CI machinery ([#1552](https://github.com/kixel-ai/rind/pull/1552))
- ML-DSA-44, ML-DSA-65, and ML-DSA-87 are proven ([#1521](https://github.com/kixel-ai/rind/pull/1521))
- *(armv7)* compose ChaCha20-Poly1305 seal and open proofs ([#1451](https://github.com/kixel-ai/rind/pull/1451))
- Constant-time RSA private-key loading and one-shot IFMA verify glue ([#1437](https://github.com/kixel-ai/rind/pull/1437))
- ML-KEM-768's construction is proven ([#1299](https://github.com/kixel-ai/rind/pull/1299))
- ML-KEM-1024's eight-way AVX-512 sampler is proven ([#1194](https://github.com/kixel-ai/rind/pull/1194))
- armv7's crypto-extension AES and GHASH are proven ([#1294](https://github.com/kixel-ai/rind/pull/1294))
- PKCS#8, SEC 1, PKCS#1, and SPKI key loading are proven ([#1357](https://github.com/kixel-ai/rind/pull/1357))
- Prove the public SHA-256 digest dispatch on armv7 ([#1535](https://github.com/kixel-ai/rind/pull/1535))
- bsaes's eight-block cipher is proven on armv7 ([#1537](https://github.com/kixel-ai/rind/pull/1537))

## [0.5.0](https://github.com/kixel-ai/rind/compare/rind-v0.4.0...rind-v0.5.0) - 2026-12-04

x86_64 macOS builds are no longer tested. CI tests macOS on Apple silicon.

### Added

- *(vg)* re-pin pyca/verified-garbage to 7768cb5e ([#1253](https://github.com/kixel-ai/rind/pull/1253))
- *(rind)* EC public keys read in the forms aws-lc-rs reads, hybrid included ([#1230](https://github.com/kixel-ai/rind/pull/1230))
- *(proofs)* verify ARMv7 vpaes key expansion and constant-time traces ([#1455](https://github.com/kixel-ai/rind/pull/1455))
- *(proofs)* verify armv7 NEON ChaCha20 ([#1452](https://github.com/kixel-ai/rind/pull/1452))
- *(ml-dsa)* stream messages in rind, and match OpenSSL 3.6's ML-KEM and ML-DSA in rind-openssl ([#1479](https://github.com/kixel-ai/rind/pull/1479))
- *(kem)* add the rind-kem RustCrypto adapter ([#1424](https://github.com/kixel-ai/rind/pull/1424))
- *(proofs)* prove armv7's NEON and integer SHA-256 routines ([#1297](https://github.com/kixel-ai/rind/pull/1297))
- *(kem)* encapsulate ML-KEM from a caller-supplied message ([#1219](https://github.com/kixel-ai/rind/pull/1219))
- *(aead)* rind::aead::Key is Clone, and rind-aead clones it instead of keeping key bytes ([#1227](https://github.com/kixel-ai/rind/pull/1227))
- *(kem)* [**breaking**] X-Wing ([#861](https://github.com/kixel-ai/rind/pull/861))

### Fixed

- mark the storage constant-time checks read ([#1434](https://github.com/kixel-ai/rind/pull/1434))
- *(quest)* close the Windows Embassy link quest, fixed by #1396 ([#1484](https://github.com/kixel-ai/rind/pull/1484))
- *(fuzz)* replay OPAQUE randomness from the input seed ([#1495](https://github.com/kixel-ai/rind/pull/1495))
- guard copies of keyed state and private keys ([#1421](https://github.com/kixel-ai/rind/pull/1421))
- take upstream changes since the pins (2026-11-28 run) ([#1183](https://github.com/kixel-ai/rind/pull/1183))
- *(deps)* curve25519-dalek 5.1.0 for RUSTSEC-2026-0620 ([#1223](https://github.com/kixel-ai/rind/pull/1223))

### Other

- Variable-time multi-scalar multiplication for VOPRF, ECVRF, and FROST ([#1440](https://github.com/kixel-ai/rind/pull/1440))
- armv7's vpaes-to-bsaes key conversion is proven ([#1513](https://github.com/kixel-ai/rind/pull/1513))
- *(armv7)* verify NEON Poly1305 for every streaming split ([#1460](https://github.com/kixel-ai/rind/pull/1460))
- SLH-DSA's x86_64 multi-way Keccak kernels are proven ([#1523](https://github.com/kixel-ai/rind/pull/1523))
- *(aes-gcm)* compare aws-lc's and BoringSSL's AES-GCM kernels on Arrow Lake P- and E-cores ([#1520](https://github.com/kixel-ai/rind/pull/1520))
- verify ristretto255 and the shipped RFC 9380 suites ([#1459](https://github.com/kixel-ai/rind/pull/1459))
- SLH-DSA's multi-way SHA-256 kernels are proven ([#1524](https://github.com/kixel-ai/rind/pull/1524))
- *(binsec)* check aarch64 NEON GHASH within the scheduled budget ([#1447](https://github.com/kixel-ai/rind/pull/1447))
- rind's x86_64 SSE4.1 ChaCha20-Poly1305 seal and open are structured copies proven constant-time ([#1306](https://github.com/kixel-ai/rind/pull/1306))
- *(pbkdf2)* SHA-256's own round loop, 16% faster on x86_64's SHA extensions ([#1510](https://github.com/kixel-ai/rind/pull/1510))
- *(aes-gcm)* dispatch short Zen 5 records by tail length ([#1429](https://github.com/kixel-ai/rind/pull/1429))
- *(spake2plus)* precompute the RFC 9383 point combs ([#1511](https://github.com/kixel-ai/rind/pull/1511))
- *(mldsa)* prove the NEON rounding, hint, and multiply-accumulate wrappers ([#1449](https://github.com/kixel-ai/rind/pull/1449))
- rind's x86_64 AVX-512 AES-GCM update kernels are structured copies proven constant-time ([#1310](https://github.com/kixel-ai/rind/pull/1310))
- *(proofs)* prove SHA-2 hash-to-curve message expansion ([#1500](https://github.com/kixel-ai/rind/pull/1500))
- armv7's ChaCha20 routines are constant-time ([#1457](https://github.com/kixel-ai/rind/pull/1457))
- drop x86_64 macOS from CI and release artifacts ([#1397](https://github.com/kixel-ai/rind/pull/1397))
- Re-review PRs merged under quest v0.27.0-v0.29.0 ([#1309](https://github.com/kixel-ai/rind/pull/1309))
- *(hmac-drbg)* use joint HMAC setup on AVX-512 FP16 ([#1428](https://github.com/kixel-ai/rind/pull/1428))
- Speed up Ed25519 verification on Coffee Lake U0 ([#1427](https://github.com/kixel-ai/rind/pull/1427))
- deduplicate million-case ML-KEM tests across CPU masks ([#1396](https://github.com/kixel-ai/rind/pull/1396))
- armv7's X25519 is proven ([#1254](https://github.com/kixel-ai/rind/pull/1254))
- armv7's NEON AES is proven ([#1296](https://github.com/kixel-ai/rind/pull/1296))
- link the rustcrypto-prev branch for the previous RustCrypto trait majors ([#1229](https://github.com/kixel-ai/rind/pull/1229))
- armv7's ChaCha20_ctr32_nohw is proven against RFC 8439 ([#1295](https://github.com/kixel-ai/rind/pull/1295))
- *(x86_64)* HMAC-SHA384/512 key setup runs verified-garbage's AVX-512 init with avx512fp16 ([#1261](https://github.com/kixel-ai/rind/pull/1261))
- aarch64 AES-192-GCM without SHA-3 via pyca/verified-garbage ([#1262](https://github.com/kixel-ai/rind/pull/1262))
- *(fuzz)* PQ signing and OPAQUE client fuzzing, aarch64 ML-DSA BINSEC ([#1232](https://github.com/kixel-ai/rind/pull/1232))
- X25519 and Ed25519 verification run on AVX-IFMA without AVX-512 ([#1231](https://github.com/kixel-ai/rind/pull/1231))
- x86_64's 8x Montgomery square without BMI2 and ADX is proven ([#1260](https://github.com/kixel-ai/rind/pull/1260))
- SPAKE2+ matches rs-matter's ([#1264](https://github.com/kixel-ai/rind/pull/1264))
- The ML-KEM encapsulation vectors replay through the public Message ([#1286](https://github.com/kixel-ai/rind/pull/1286))
- rind's x86_64 AVX2 AES-GCM update kernels are structured copies proven constant-time ([#1275](https://github.com/kixel-ai/rind/pull/1275))
- rind's s2n-bignum fork takes upstream's AES-GCM stack clearing and AVX-512 models ([#1265](https://github.com/kixel-ai/rind/pull/1265))
- rind's x86_64 AVX2 ChaCha20-Poly1305 open is a structured copy proven constant-time ([#1273](https://github.com/kixel-ai/rind/pull/1273))
- aarch64's ML-KEM-768 decapsulation key parsing is proven to be FIPS 203's input checks ([#1251](https://github.com/kixel-ai/rind/pull/1251))
- aarch64's NEON ChaCha20 is proven ([#1247](https://github.com/kixel-ai/rind/pull/1247))
- *(miri)* replay oracle-bound cases recorded natively ([#1249](https://github.com/kixel-ai/rind/pull/1249))
- *(ed25519)* Zen 3 verifies on curve25519-dalek's AVX2 backend ([#1248](https://github.com/kixel-ai/rind/pull/1248))
- ECDSA DER signature verification is proven on x86_64 and aarch64 ([#1245](https://github.com/kixel-ai/rind/pull/1245))
- Ed25519 verification on aarch64 is proven again ([#1252](https://github.com/kixel-ai/rind/pull/1252))
- *(armv7)* verify SHA-256 dispatch and scalar SHA-512 steps ([#1243](https://github.com/kixel-ai/rind/pull/1243))
- *(mlkem)* speed up ML-KEM-768 keygen on AVX2 ([#1236](https://github.com/kixel-ai/rind/pull/1236))
- BoringSSL's AVX-512 AES-GCM key setup is proven in Lean ([#1192](https://github.com/kixel-ai/rind/pull/1192))
- Clippy forbids accidental panics in rind and non-ring adapters ([#1175](https://github.com/kixel-ai/rind/pull/1175))
- aarch64's Ed25519 verification uses half-size scalars ([#824](https://github.com/kixel-ai/rind/pull/824))
- The NIST curves in rind's OpenSSL provider ([#868](https://github.com/kixel-ai/rind/pull/868))
- ristretto255's variable-base multiplication runs curve25519-dalek's AVX2 formulas ([#943](https://github.com/kixel-ai/rind/pull/943))
- SLH-DSA's SHAKE sets on x86_64 match the SPHINCS+ AVX2 C ([#872](https://github.com/kixel-ai/rind/pull/872))
- rind-digest, rind-aead, and rind-signature implement RustCrypto's traits ([#896](https://github.com/kixel-ai/rind/pull/896))
- The Mac mini joins the benchmark report ([#1114](https://github.com/kixel-ai/rind/pull/1114))
- Prebuilt rind-openssl libraries ([#874](https://github.com/kixel-ai/rind/pull/874))
- rind's workarounds and fork changes are offered upstream ([#897](https://github.com/kixel-ai/rind/pull/897))
- CI checks each crate on the Rust version it declares ([#819](https://github.com/kixel-ai/rind/pull/819))
- Argon2id runs NEON on aarch64, and AVX-512F and SSSE3 on x86_64 ([#822](https://github.com/kixel-ai/rind/pull/822))
- The portable backend's SHA-3 is proven ([#929](https://github.com/kixel-ai/rind/pull/929))
- Mutation testing is gone ([#1208](https://github.com/kixel-ai/rind/pull/1208))

## [0.4.0](https://github.com/kixel-ai/rind/compare/rind-v0.3.2...rind-v0.4.0) - 2026-11-28

### Added

- *(ml_dsa)* [**breaking**] sign and verify under a FIPS 204 context string ([#1126](https://github.com/kixel-ai/rind/pull/1126))
- *(proofs)* prove the microcontrollers' rolled SHA-512 and ESP-IDF Xtensa's IRAM SHA-256 ([#1124](https://github.com/kixel-ai/rind/pull/1124))
- *(bench)* count instructions with rust2-bench under Valgrind, not CodSpeed ([#1013](https://github.com/kixel-ai/rind/pull/1013))
- *(proofs)* X25519 on armv7 without NEON is proven down to curve25519-dalek ([#1087](https://github.com/kixel-ai/rind/pull/1087))
- *(proofs)* ML-KEM-768's K-PKE decryption is proven on aarch64, over its routines' contracts ([#1076](https://github.com/kixel-ai/rind/pull/1076))
- generated unsafe table, benchmark methodology and exact versions, docs.rs metadata, favicon, and security links ([#1038](https://github.com/kixel-ai/rind/pull/1038))
- *(prove)* ML-KEM's compressors are byte-checked against mlkem-native's proofs ([#1079](https://github.com/kixel-ai/rind/pull/1079))
- *(openssl)* ML-KEM and ML-DSA in rind-openssl for OpenSSL 3.5+ ([#1053](https://github.com/kixel-ai/rind/pull/1053))
- *(ci)* gate semver on published crates, scope rind's changelog, and write STABILITY.md ([#1039](https://github.com/kixel-ai/rind/pull/1039))
- *(proofs)* translate ML-KEM's construction and prove its CBD sampling and aarch64 coding ([#1047](https://github.com/kixel-ai/rind/pull/1047))
- rind's `ml-dsa` and `slh-dsa` features, on by default, so building rind with `default-features = false` leaves ML-DSA and SLH-DSA out, as the adapters do (rind-aws-lc-rs and rind-openssl turn ML-DSA back on); a build for one CPU links one tier, and CI holds rind's size in a binary ([#1008](https://github.com/kixel-ai/rind/pull/1008))
- *(proofs)* armv7's bitsliced AES rounds are proven, toward AES-GCM's ✓ ([#1001](https://github.com/kixel-ai/rind/pull/1001))
- *(rind)* build without std ([#856](https://github.com/kixel-ai/rind/pull/856))
- *(site)* the README and crates link rind.kixel.ai, and a pasted link shows a social card ([#844](https://github.com/kixel-ai/rind/pull/844))
- [**breaking**] always wipe keys, removing the `wipe` feature ([#609](https://github.com/kixel-ai/rind/pull/609))
- *(fips)* rind-acvp answers ACVP test sets for the FIPS module ([#789](https://github.com/kixel-ai/rind/pull/789))
- [**breaking**] per-algorithm signature modules and one API shape; in rind, `aead::gcm::TagLength` is now `#[non_exhaustive]`, so a `match` on it needs a `_` arm ([#781](https://github.com/kixel-ai/rind/pull/781))
- *(frost)* FROST threshold signatures (RFC 9591) ([#779](https://github.com/kixel-ai/rind/pull/779))
- *(hkdf)* [**breaking**] Prk::new loads a pseudorandom key, Prk::fill writes a slice ([#758](https://github.com/kixel-ai/rind/pull/758))
- *(site)* the landing page builds from the repository ([#742](https://github.com/kixel-ai/rind/pull/742))
- *(kem)* [**breaking**] rind's typed ML-KEM API adds ML-KEM-512 and ML-KEM-1024 ([#606](https://github.com/kixel-ai/rind/pull/606))
- *(signature)* SLH-DSA, all twelve FIPS 205 parameter sets ([#641](https://github.com/kixel-ai/rind/pull/641))
- *(proofs)* an AArch32 model proves armv7's constant-time compares ([#663](https://github.com/kixel-ai/rind/pull/663))
- *(argon2)* rind offers Argon2id ([#634](https://github.com/kixel-ai/rind/pull/634))
- *(rind-aws-lc-rs)* ML-DSA ([#748](https://github.com/kixel-ai/rind/pull/748))
- [**breaking**] rind needs no runtime CPU check ([#696](https://github.com/kixel-ai/rind/pull/696))
- rind loads a PKCS#8 v2 key without its public key, as aws-lc-rs does ([#750](https://github.com/kixel-ai/rind/pull/750))
- *(aarch64)* X25519 runs s2n-bignum's routines proven constant time ([#761](https://github.com/kixel-ai/rind/pull/761))
- *(aead)* a nonce is built from an IV and a sequence number ([#754](https://github.com/kixel-ai/rind/pull/754))
- *(fips)* [**breaking**] the rind-fips module, and HKDF's extract and expand and CBC's padded encrypt return Result ([#704](https://github.com/kixel-ai/rind/pull/704))
- *(spake2plus)* add RFC 9383 and Matter PASE ([#689](https://github.com/kixel-ai/rind/pull/689))
- *(oprf)* RFC 9497 OPRF and VOPRF over ristretto255, P-256, P-384, and P-521 ([#705](https://github.com/kixel-ai/rind/pull/705))
- *(vrf)* ECVRF (RFC 9381) on edwards25519 and P-256 ([#674](https://github.com/kixel-ai/rind/pull/674))
- *(dart)* rind_cryptography, the cryptography package's Cryptography on rind ([#671](https://github.com/kixel-ai/rind/pull/671))
- *(mid)* hash to P-256, P-384, and P-521 in constant time (RFC 9380) ([#632](https://github.com/kixel-ai/rind/pull/632))
- *(openmls)* rind-openmls, an OpenMLS provider on rind ([#645](https://github.com/kixel-ai/rind/pull/645))
- *(mid)* constant-time edwards25519 scalar multiplication and ristretto255 ([#630](https://github.com/kixel-ai/rind/pull/630))
- RSA blind signatures (RFC 9474) ([#640](https://github.com/kixel-ai/rind/pull/640))
- *(release)* publish pyrind-cryptography to PyPI ([#618](https://github.com/kixel-ai/rind/pull/618))
- HPKE (RFC 9180), and rind-rustls's HPKE suites for ECH ([#585](https://github.com/kixel-ai/rind/pull/585))
- *(ct-vartime)* scan every architecture rind builds for ([#586](https://github.com/kixel-ai/rind/pull/586))
- *(test)* an ABI harness checks every assembly routine ([#564](https://github.com/kixel-ai/rind/pull/564))
- *(proofs)* HKDF's From<Okm> key conversions are proven ([#584](https://github.com/kixel-ai/rind/pull/584))
- *(python)* pyrind-cryptography, pyca's hazmat API on pyrind ([#553](https://github.com/kixel-ai/rind/pull/553))
- *(prove)* check imported assembly is the object code its proofs check ([#551](https://github.com/kixel-ai/rind/pull/551))
- *(agreement)* [**breaking**] keys keep their public key and algorithm ([#529](https://github.com/kixel-ai/rind/pull/529))
- *(cipher)* [**breaking**] AES-CBC encryption takes a typed CbcIv ([#530](https://github.com/kixel-ai/rind/pull/530))
- test rind on big-endian s390x under qemu ([#528](https://github.com/kixel-ai/rind/pull/528))
- *(hkdf)* Prk::from(okm) chains one expand into the next ([#531](https://github.com/kixel-ai/rind/pull/531))

### Fixed

- *(mlkem)* mark VG's encapsulation key public by value, which opt-z's BINSEC run reaches ([#1188](https://github.com/kixel-ai/rind/pull/1188))
- *(ct-vartime)* the MXCSR scan follows jump tables ([#1096](https://github.com/kixel-ai/rind/pull/1096))
- *(x86_64)* RSA enters VG's IFMA routines through typed naked entries ([#1075](https://github.com/kixel-ai/rind/pull/1075))
- wipe blind RSA's Blinding and VOPRF's finalized output copy; close zeroing and heap-scratch test gaps ([#1006](https://github.com/kixel-ai/rind/pull/1006))
- *(ct)* the portable backend passes ctgrind in debug builds, and the weekly run checks it ([#1002](https://github.com/kixel-ai/rind/pull/1002))
- *(mldsa)* Polys's drop wipes in place; the macOS zeroing failure was #767's, fixed by #803 ([#957](https://github.com/kixel-ai/rind/pull/957))
- *(sha512)* run no VSHA512 instruction on x86_64 ([#821](https://github.com/kixel-ai/rind/pull/821))
- *(mldsa)* verification's unkept expansion needs no drop flag ([#816](https://github.com/kixel-ai/rind/pull/816))
- armv7's debug ctgrind adapters row passes ([#818](https://github.com/kixel-ai/rind/pull/818))
- *(fips, mldsa)* aarch64's nightly build job passes ([#803](https://github.com/kixel-ai/rind/pull/803))
- *(p384)* armv7 ctgrind stops blaming the public inversion loop on the nonce ([#817](https://github.com/kixel-ai/rind/pull/817))
- *(rsa)* RSA private keys load in constant time to the last byte ([#759](https://github.com/kixel-ai/rind/pull/759))
- *(fips)* run the HMAC_DRBG self-test without a process-wide Once ([#723](https://github.com/kixel-ai/rind/pull/723))
- *(cpu)* speculation barrier after setting DIT on Apple silicon ([#766](https://github.com/kixel-ai/rind/pull/766))
- *(vrf)* report encode exhaustion and document seed and nonce timing ([#722](https://github.com/kixel-ai/rind/pull/722))
- *(aws-lc-rs)* run aws-lc-rs's own tests, and zero a refused TLS seal's output ([#679](https://github.com/kixel-ai/rind/pull/679))
- *(abi)* the armv7 harness finds its state in Thumb builds ([#670](https://github.com/kixel-ai/rind/pull/670))
- *(oaep)* leave DecryptingKey no unwiped padding on 32-bit ([#617](https://github.com/kixel-ai/rind/pull/617))
- *(ctgrind)* fix the ctgrind nightly's failures then on main ([#607](https://github.com/kixel-ai/rind/pull/607))
- fix the build nightly's failures then on main ([#600](https://github.com/kixel-ai/rind/pull/600))
- *(test)* call the unsafe zero_bytes through call!'s unsafe arm ([#593](https://github.com/kixel-ai/rind/pull/593))
- *(low)* safe assembly wrappers enforce their preconditions in release builds ([#583](https://github.com/kixel-ai/rind/pull/583))
- repair nightly checks and ARM AES key wiping ([#513](https://github.com/kixel-ai/rind/pull/513))
- *(md5)* restore WebAssembly builds ([#543](https://github.com/kixel-ai/rind/pull/543))
- *(rustls)* [**breaking**] rind-rustls is rustls's aws-lc-rs provider, item for item ([#521](https://github.com/kixel-ai/rind/pull/521))

### Other

- *(fips)* fork tests leave hang detection to the test runner's bound ([#1186](https://github.com/kixel-ai/rind/pull/1186))
- AES-GCM on Zen 5 runs verified-garbage's AVX-512 kernels from 6 KB ([#1139](https://github.com/kixel-ai/rind/pull/1139))
- rind's x86_64 AVX2 ChaCha20-Poly1305 seal is a structured copy proven constant-time ([#1144](https://github.com/kixel-ai/rind/pull/1144))
- shared hosts are timed on two reserved cores; nixos, desktop, and fedora re-measured ([#1103](https://github.com/kixel-ai/rind/pull/1103))
- x86_64's other RSA Montgomery products are proven ([#1143](https://github.com/kixel-ai/rind/pull/1143))
- armv7's vpaes_encrypt is proven against FIPS 197 ([#1148](https://github.com/kixel-ai/rind/pull/1148))
- armv7's NEON SHA-512 is proven ([#1146](https://github.com/kixel-ai/rind/pull/1146))
- AES-GCM on aarch64 is proven ([#1110](https://github.com/kixel-ai/rind/pull/1110))
- BINSEC checks the Rust around pyca/verified-garbage's AVX-512 ML-KEM-768, retiring its SDE trace ([#1142](https://github.com/kixel-ai/rind/pull/1142))
- BoringSSL's AVX2 GCM key setup is proven on x86_64 ([#1117](https://github.com/kixel-ai/rind/pull/1117))
- armv7's Ed25519 is proven down to curve25519-dalek ([#1132](https://github.com/kixel-ai/rind/pull/1132))
- RSA key loading is proven on x86_64 ([#1116](https://github.com/kixel-ai/rind/pull/1116))
- rind's aarch64 ChaCha20-Poly1305 copy is laid out in its Lean model and proven constant-time ([#1118](https://github.com/kixel-ai/rind/pull/1118))
- rind's eight-way AVX-512 Keccak-f is proven ([#1122](https://github.com/kixel-ai/rind/pull/1122))
- Ed25519 verification on x86_64 is proven again ([#1112](https://github.com/kixel-ai/rind/pull/1112))
- armv7's SHA-256 with the crypto extension is proven ([#1129](https://github.com/kixel-ai/rind/pull/1129))
- aws-lc's ChaCha20-Poly1305 AAD hash is proven on x86_64 ([#1119](https://github.com/kixel-ai/rind/pull/1119))
- *(p384)* verification adds first and checks for equal points only at a zero z ([#1106](https://github.com/kixel-ai/rind/pull/1106))
- verified-garbage's ChaCha20-Poly1305 holds on Zen 4 ([#1108](https://github.com/kixel-ai/rind/pull/1108))
- *(mlkem)* four-state SHAKE runs the eight-way AVX-512 Keccak-f ([#1105](https://github.com/kixel-ai/rind/pull/1105))
- frame the comparison with OpenSSL and replace the crates.io description ([#1100](https://github.com/kixel-ai/rind/pull/1100))
- The portable backend's RSA verification is proven ([#1085](https://github.com/kixel-ai/rind/pull/1085))
- *(p256)* verification adds first and checks for equal points only at a zero z ([#1074](https://github.com/kixel-ai/rind/pull/1074))
- armv7's Rust AES-GCM is proven ([#1089](https://github.com/kixel-ai/rind/pull/1089))
- rind offers OPAQUE ([#1054](https://github.com/kixel-ai/rind/pull/1054))
- *(queue)* the merge queue runs only the host's Rust checks and quick lints ([#1071](https://github.com/kixel-ai/rind/pull/1071))
- armv7's NEON GHASH is proven ([#1088](https://github.com/kixel-ai/rind/pull/1088))
- `cipher::ChaCha20` is proven on x86_64 ([#1048](https://github.com/kixel-ai/rind/pull/1048))
- ChaCha20-Poly1305 earns the ✓ on aarch64 from pyca/verified-garbage's SVE2 and NEON proofs ([#1077](https://github.com/kixel-ai/rind/pull/1077))
- RSA's private operation is proven on x86_64 with BMI2 and ADX ([#1049](https://github.com/kixel-ai/rind/pull/1049))
- *(ml-dsa)* x86_64 with AVX-512 expands eight polynomials at a time on the eight-way Keccak-f ([#1073](https://github.com/kixel-ai/rind/pull/1073))
- *(aes)* copy an AES key in constant-size moves, which removes AES-192's store-forwarding stall ([#1035](https://github.com/kixel-ai/rind/pull/1035))
- armv7's constant-time compares are proven for A32 and Thumb-2 callers, with the T bit in the AArch32 model ([#1084](https://github.com/kixel-ai/rind/pull/1084))
- rind-ring sizes RSA keys by their primes, as ring does ([#1032](https://github.com/kixel-ai/rind/pull/1032))
- ChaCha20-Poly1305 on x86_64 with AVX-512 IFMA earns the ✓ from pyca/verified-garbage's proof ([#1043](https://github.com/kixel-ai/rind/pull/1043))
- AES-GCM on aarch64 is proven at every length for AES-128 and AES-256 ([#1045](https://github.com/kixel-ai/rind/pull/1045))
- Miri's i686 row passes the 32-bit safegcd inverse test ([#1067](https://github.com/kixel-ai/rind/pull/1067))
- The portable SHA-2 block functions are proven in Lean ([#1051](https://github.com/kixel-ai/rind/pull/1051))
- *(aarch64)* SLH-DSA runs SHA-256 four lanes at a time; ML-KEM compresses on mlkem-native's NEON ([#1036](https://github.com/kixel-ai/rind/pull/1036))
- *(aarch64)* SHA-384/512 on the SHA-512 instructions runs verified-garbage's block function ([#1024](https://github.com/kixel-ai/rind/pull/1024))
- split crosschecks into per-family test binaries ([#1031](https://github.com/kixel-ai/rind/pull/1031))
- aarch64 ChaCha20-Poly1305 without SVE2 runs verified-garbage's NEON one pass where it is faster ([#1023](https://github.com/kixel-ai/rind/pull/1023))
- fix main's red python, dart-libraries, and ctgrind nightlies, and run rind's tests on macOS in PRs ([#1028](https://github.com/kixel-ai/rind/pull/1028))
- portable mul_add2 forms its products before its carry chains ([#1044](https://github.com/kixel-ai/rind/pull/1044))
- gate nightly coverage across every tier, lint feature powersets, and run wasm32-unknown-unknown tests ([#965](https://github.com/kixel-ai/rind/pull/965))
- Check constant time under LTO and opt-level z, require MCDT dominance, add BINSEC harnesses ([#969](https://github.com/kixel-ai/rind/pull/969))
- Fuzz the FFI boundaries of rind-dart, rind-python, and rind-fips ([#970](https://github.com/kixel-ai/rind/pull/970))
- sanitizers run ASan on denied tiers and the FIPS module, add ThreadSanitizer, and Miri checks i686 ([#974](https://github.com/kixel-ai/rind/pull/974))
- *(heap_scratch)* rsa_oaep's forged ciphertext always differs from the real one ([#1014](https://github.com/kixel-ai/rind/pull/1014))
- Benchmark report refresh, before rind 0.4 is released ([#991](https://github.com/kixel-ai/rind/pull/991))
- *(argon2)* pick G once, skip zeroing stack and memory ([#973](https://github.com/kixel-ai/rind/pull/973))
- armv7 inverts mod an RSA modulus as fast as RustCrypto ([#1007](https://github.com/kixel-ai/rind/pull/1007))
- rind sets DIT on every aarch64 core that has it ([#1005](https://github.com/kixel-ai/rind/pull/1005))
- Close existing adapter parity gaps across rind-rcgen, rind_cryptography, rind-ring, and rind-aws-lc-rs ([#961](https://github.com/kixel-ai/rind/pull/961))
- *(release)* prepare rind 0.4: hold rind-openmls, README asks for 0.4, adapters at their next patch ([#992](https://github.com/kixel-ai/rind/pull/992))
- rind's optional zeroize feature, and a rind-rand-core crate for rand_core's RNG traits ([#963](https://github.com/kixel-ai/rind/pull/963))
- ChaCha20-Poly1305 on x86_64 with AVX-512 runs pyca/verified-garbage's code where it is faster ([#953](https://github.com/kixel-ai/rind/pull/953))
- RSA public-key setup runs pyca/verified-garbage's R² mod n where it is faster ([#952](https://github.com/kixel-ai/rind/pull/952))
- fedora joins the benchmark report as its AVX-512 host ([#949](https://github.com/kixel-ai/rind/pull/949))
- Every executable Lean spec runs on the published vectors and against rind ([#919](https://github.com/kixel-ai/rind/pull/919))
- The portable backend's SHA-2 runs aws-lc's C block functions, ported to Rust ([#944](https://github.com/kixel-ai/rind/pull/944))
- fuzz targets compare with an independent oracle too ([#924](https://github.com/kixel-ai/rind/pull/924))
- P-384 earns the ✓ from pyca/verified-garbage's proof ([#926](https://github.com/kixel-ai/rind/pull/926))
- aarch64 cipher::ChaCha20 earns the ✓ from pyca/verified-garbage's proof ([#923](https://github.com/kixel-ai/rind/pull/923))
- Every differential test has an oracle that shares no code with rind ([#918](https://github.com/kixel-ai/rind/pull/918))
- Curve differential tests compare with an independent oracle too ([#921](https://github.com/kixel-ai/rind/pull/921))
- aarch64 SHA-256 on the SHA-2 instructions is proven in Lean, constant time included ([#912](https://github.com/kixel-ai/rind/pull/912))
- Symmetric differential tests compare with RustCrypto too ([#920](https://github.com/kixel-ai/rind/pull/920))
- aarch64's vpaes import drops its register zeroing ([#917](https://github.com/kixel-ai/rind/pull/917))
- In-place assembly calls derive both pointers from one mutable borrow ([#916](https://github.com/kixel-ai/rind/pull/916))
- armv7 without the crypto extension runs aws-lc's NEON AES and GHASH ([#913](https://github.com/kixel-ai/rind/pull/913))
- *(queue)* merge groups that reach x86_64 run the Intel SDE models ([#911](https://github.com/kixel-ai/rind/pull/911))
- Argon2's fBlaMka multiply wraps, so debug builds don't branch on it ([#903](https://github.com/kixel-ai/rind/pull/903))
- Benchmark report refresh, before rind 0.4 ([#619](https://github.com/kixel-ai/rind/pull/619))
- aarch64 cipher::ChaCha20 runs pyca/verified-garbage's code where it is faster ([#882](https://github.com/kixel-ai/rind/pull/882))
- P-384 ECDSA runs pyca/verified-garbage's code where it is faster ([#847](https://github.com/kixel-ai/rind/pull/847))
- ChaCha20-Poly1305's aarch64 SVE2 one pass imports pyca/verified-garbage's theorems ([#885](https://github.com/kixel-ai/rind/pull/885))
- *(portable)* pure-Rust ESP32-S3 SHA-256 in IRAM, rolled SHA-512 and HChaCha ([#793](https://github.com/kixel-ai/rind/pull/793))
- PBKDF2 on aarch64 earns the ✓ from pyca/verified-garbage's proof ([#890](https://github.com/kixel-ai/rind/pull/890))
- *(mid)* cover hash-to-curve sum edge cases and identity refusal ([#791](https://github.com/kixel-ai/rind/pull/791))
- *(hpke)* run the IETF revision's edge-case vectors ([#798](https://github.com/kixel-ai/rind/pull/798))
- `cipher::ChaCha20` on x86_64: prove rind's AVX2 kernel and loop ([#869](https://github.com/kixel-ai/rind/pull/869))
- `rind::KeyPair` loads a PKCS#8 key of any signing type in one call ([#857](https://github.com/kixel-ai/rind/pull/857))
- P-256's proofs compose pyca/verified-garbage's theorems ([#888](https://github.com/kixel-ai/rind/pull/888))
- aarch64 cores other than Apple's run a hybrid four-way Keccak-f ([#884](https://github.com/kixel-ai/rind/pull/884))
- X25519 and Ed25519 on AVX-512 IFMA earn the ✓ from pyca/verified-garbage's proofs ([#887](https://github.com/kixel-ai/rind/pull/887))
- *(ctgrind)* armv7's debug unit rows finish inside the job limit ([#843](https://github.com/kixel-ai/rind/pull/843))
- every published function the coverage report listed runs under a test, or says why not ([#862](https://github.com/kixel-ai/rind/pull/862))
- [**breaking**] digest contexts build their state in place, and hmac::Context::sign takes &mut self ([#864](https://github.com/kixel-ai/rind/pull/864))
- record Ed25519 CCTV verdicts and prove wipe canaries without panics ([#797](https://github.com/kixel-ai/rind/pull/797))
- P-384 ECDH and ECDSA are proven on x86_64 and aarch64 ([#866](https://github.com/kixel-ai/rind/pull/866))
- BINSEC's ML-KEM checks pin a message that finishes after #870 ([#894](https://github.com/kixel-ai/rind/pull/894))
- ML-KEM's decompression and message coding are proven ([#870](https://github.com/kixel-ai/rind/pull/870))
- ML-KEM-768 imports pyca/verified-garbage's theorems as axioms, and its proof quest moves to m4 ([#858](https://github.com/kixel-ai/rind/pull/858))
- `cipher::ChaCha20` earns the ✓ from pyca/verified-garbage's proof ([#853](https://github.com/kixel-ai/rind/pull/853))
- P-256 runs pyca/verified-garbage's public key, ECDH, and verification where it is faster ([#846](https://github.com/kixel-ai/rind/pull/846))
- SHA-3 stays on rind's code: aarch64 runs Keccak-f on the SHA3 instructions only on Apple's cores ([#851](https://github.com/kixel-ai/rind/pull/851))
- Vendored verified-garbage code matches the pinned 0aa40d6c ([#877](https://github.com/kixel-ai/rind/pull/877))
- x86_64 SHA-NI SHA-256 is proven ([#865](https://github.com/kixel-ai/rind/pull/865))
- PBKDF2 on aarch64 runs pyca/verified-garbage's code where it is faster ([#850](https://github.com/kixel-ai/rind/pull/850))
- AES-GCM on aarch64 is proven ([#867](https://github.com/kixel-ai/rind/pull/867))
- RSA verification on AVX-512 IFMA earns the ✓ from pyca/verified-garbage's proof ([#855](https://github.com/kixel-ai/rind/pull/855))
- ML-DSA signing checks its likeliest rejection first ([#863](https://github.com/kixel-ai/rind/pull/863))
- X25519 and Ed25519 on AVX-512 IFMA run pyca/verified-garbage's code ([#845](https://github.com/kixel-ai/rind/pull/845))
- BINSEC's ML-KEM checks finish every run ([#841](https://github.com/kixel-ai/rind/pull/841))
- ChaCha20-Poly1305 on aarch64 runs pyca/verified-garbage's code where it is faster ([#813](https://github.com/kixel-ai/rind/pull/813))
- ML-KEM-768 runs pyca/verified-garbage's code where it is faster ([#812](https://github.com/kixel-ai/rind/pull/812))
- *(mutants)* exclusions survive code moving, and --pins checks each alternative ([#804](https://github.com/kixel-ai/rind/pull/804))
- `cipher::ChaCha20` runs verified-garbage's AVX2 and AVX-512 VL routines on x86_64 ([#811](https://github.com/kixel-ai/rind/pull/811))
- *(rsa)* RSA on AVX-512 IFMA runs pyca/verified-garbage's public operation and CRT where they measured faster ([#814](https://github.com/kixel-ai/rind/pull/814))
- P-256 ECDH and ECDSA are proven on x86_64 ([#778](https://github.com/kixel-ai/rind/pull/778))
- x86_64 SHA-NI SHA-256's padding and composition are proven in Lean ([#776](https://github.com/kixel-ai/rind/pull/776))
- *(ed25519)* x86_64 verification multiplies half-size scalars ([#768](https://github.com/kixel-ai/rind/pull/768))
- proof coverage for the x86_64 AVX2 SHA-384/512 path and Ed25519 signing; the verification it proved is superseded by half-size scalars in #768, which nothing proves yet ([#629](https://github.com/kixel-ai/rind/pull/629))
- GitHub Releases per crate, docs.rs metadata, and a generated comparison in the README ([#786](https://github.com/kixel-ai/rind/pull/786))
- take upstream changes since the pins (2026-11-14 run) ([#787](https://github.com/kixel-ai/rind/pull/787))
- AUDIT.md, where a security review of rind starts ([#769](https://github.com/kixel-ai/rind/pull/769))
- the heavy suites run weekly and finish ([#743](https://github.com/kixel-ai/rind/pull/743))
- aarch64's AES-GCM kernels are proven in place ([#782](https://github.com/kixel-ai/rind/pull/782))
- *(mldsa)* a key expands once ([#767](https://github.com/kixel-ai/rind/pull/767))
- P-384's comb select on x86_64 and aarch64, giving ECDH its ✓ ([#746](https://github.com/kixel-ai/rind/pull/746))
- *(digest)* SHA-2 contexts stop stalling on store-to-load forwarding ([#764](https://github.com/kixel-ai/rind/pull/764))
- rind as an OpenSSL 3 provider for X25519 and Ed25519 ([#658](https://github.com/kixel-ai/rind/pull/658))
- vendor the Wycheproof, CAVP, and CCTV vectors the tests read ([#714](https://github.com/kixel-ai/rind/pull/714))
- Intel's MXCSR-dependent timing and DOITM are handled ([#760](https://github.com/kixel-ai/rind/pull/760))
- the README says what a version number promises ([#770](https://github.com/kixel-ai/rind/pull/770))
- *(mutants)* kill main's nine surviving mutants ([#784](https://github.com/kixel-ai/rind/pull/784))
- AES-CTR and AES-CBC are proven on aarch64, and AES key wrap on both targets ([#707](https://github.com/kixel-ai/rind/pull/707))
- SECURITY.md says how to report a vulnerability ([#765](https://github.com/kixel-ai/rind/pull/765))
- *(p521)* portable verification keeps pace with aws-lc's C ([#700](https://github.com/kixel-ai/rind/pull/700))
- x86_64 P-256 key generation and ECDSA over rind's proven select and Booth driver ([#706](https://github.com/kixel-ai/rind/pull/706))
- x86_64 AES-GCM for AES-192, any IV, and truncated tags ([#703](https://github.com/kixel-ai/rind/pull/703))
- *(sha512)* limit the aarch64 scalar build-match to Linux ([#724](https://github.com/kixel-ai/rind/pull/724))
- *(portable)* RSA's Montgomery arithmetic adds two rows a pass and splits by Karatsuba ([#702](https://github.com/kixel-ai/rind/pull/702))
- BINSEC checks RSA's private operation, ChaCha20's AVX2 kernel, ML-DSA, and aarch64 ([#622](https://github.com/kixel-ai/rind/pull/622))
- *(miri)* finish within the job limit ([#693](https://github.com/kixel-ai/rind/pull/693))
- release and queue from the kixel-ai org ([#711](https://github.com/kixel-ai/rind/pull/711))
- *(heap_scratch)* run ML-DSA's wipe checks on wasm ([#708](https://github.com/kixel-ai/rind/pull/708))
- an SP 800-90A HMAC_DRBG seeded from the OS ([#677](https://github.com/kixel-ai/rind/pull/677))
- aarch64 SHA-384/512 on the SHA-512 instructions is proven ([#661](https://github.com/kixel-ai/rind/pull/661))
- P-256 ECDH's agreement is proven on x86_64, on s2n-bignum's p256_scalarmul ([#648](https://github.com/kixel-ai/rind/pull/648))
- AES on aarch64, AES-192, and decryption against FIPS 197 on both targets ([#673](https://github.com/kixel-ai/rind/pull/673))
- ML-DSA's SHAKE readers rest on the proven sponge ([#676](https://github.com/kixel-ai/rind/pull/676))
- RSA verification is proven ([#624](https://github.com/kixel-ai/rind/pull/624))
- The portable backend's Keccak-f is proven ([#647](https://github.com/kixel-ai/rind/pull/647))
- *(portable)* run RSA and the NIST curves on 64-bit limbs on 64-bit targets ([#614](https://github.com/kixel-ai/rind/pull/614))
- *(x86_64)* run SHA-NI SHA-256 as frozen asm! blocks ([#626](https://github.com/kixel-ai/rind/pull/626))
- The SHA-3 sponge is proven ([#625](https://github.com/kixel-ai/rind/pull/625))
- list every upstream workaround in UPSTREAM.md ([#608](https://github.com/kixel-ai/rind/pull/608))
- *(quest)* rind-dart 0.1.0 is on pub.dev ([#665](https://github.com/kixel-ai/rind/pull/665))
- *(arm)* run aws-lc's NEON and integer SHA-256 and SHA-1 without the crypto extension ([#620](https://github.com/kixel-ai/rind/pull/620))
- ChaCha20-Poly1305's glue is proven on x86_64, and s2n-bignum's model decodes aws-lc's routines ([#627](https://github.com/kixel-ai/rind/pull/627))
- P-384's group and ECDH agreement on x86_64 and aarch64 ([#628](https://github.com/kixel-ai/rind/pull/628))
- rind on 32-bit x86 at the MSRV ([#623](https://github.com/kixel-ai/rind/pull/623))
- *(portable)* bitslice AES several blocks a pass with aws-lc's aes_nohw ([#621](https://github.com/kixel-ai/rind/pull/621))
- Mutation testing on armv7 ([#538](https://github.com/kixel-ai/rind/pull/538))
- *(aes)* cut per-block and per-call cost from AES-KW and AES-CBC ([#612](https://github.com/kixel-ai/rind/pull/612))
- ML-DSA-44, ML-DSA-65, and ML-DSA-87 ([#610](https://github.com/kixel-ai/rind/pull/610))
- rind's tests run on wasm32 ([#601](https://github.com/kixel-ai/rind/pull/601))
- *(portable)* AES-GCM keeps its expanded key and seals in place ([#613](https://github.com/kixel-ai/rind/pull/613))
- *(mutants)* kill the surviving mutants that need crafted inputs ([#603](https://github.com/kixel-ai/rind/pull/603))
- BINSEC checks the secret paths no proof covers ([#576](https://github.com/kixel-ai/rind/pull/576))
- The hash and KDF glue's constant-time compares are proven ([#582](https://github.com/kixel-ai/rind/pull/582))
- run NIST's ACVP sample vectors ([#555](https://github.com/kixel-ai/rind/pull/555))
- *(mutants)* mutate the AVX-512 paths under Intel SDE ([#570](https://github.com/kixel-ai/rind/pull/570))
- fail on key-derived heap scratch freed unwiped ([#581](https://github.com/kixel-ai/rind/pull/581))
- *(mutants)* mutation test DIT on macOS arm64 ([#578](https://github.com/kixel-ai/rind/pull/578))
- aarch64 SHA-256 on the SHA-2 instructions is proven ([#552](https://github.com/kixel-ai/rind/pull/552))
- A constant-time check on every tier ([#536](https://github.com/kixel-ai/rind/pull/536))
- guard pages catch assembly that reads or writes past a buffer ([#568](https://github.com/kixel-ai/rind/pull/568))
- rind on 32-bit x86 ([#524](https://github.com/kixel-ai/rind/pull/524))
- *(zeroing)* check every byte of every secret type on every tier and Windows ([#550](https://github.com/kixel-ai/rind/pull/550))
- rind on PowerPC ([#554](https://github.com/kixel-ai/rind/pull/554))
- Key types wipe their whole value ([#565](https://github.com/kixel-ai/rind/pull/565))
- run the portable backend's tests under Miri nightly ([#569](https://github.com/kixel-ai/rind/pull/569))
- *(low)* edge-limb and aws-lc vector tests for the unproven bignum assembly ([#567](https://github.com/kixel-ai/rind/pull/567))
- rind on armv6 ([#525](https://github.com/kixel-ai/rind/pull/525))
- rind on riscv64 ([#526](https://github.com/kixel-ai/rind/pull/526))
- *(ecdsa)* check a loaded P-256 key's point without an inversion on x86_64 ([#544](https://github.com/kixel-ai/rind/pull/544))
- document the API audit's misuse hazards, and hide tag bytes from Debug ([#532](https://github.com/kixel-ai/rind/pull/532))
- use the rind wordmark in the README ([#539](https://github.com/kixel-ai/rind/pull/539))
- DIT is a second layer, not rind's constant-time guarantee ([#542](https://github.com/kixel-ai/rind/pull/542))
- Update README.md
- *(hmac)* HKDF-SHA256 expand is back to its earlier speed on x86_64 ([#505](https://github.com/kixel-ai/rind/pull/505))
- *(readme)* lead with the full benchmark heatmap ([#507](https://github.com/kixel-ai/rind/pull/507))
- [**breaking**] delete rind-instant-acme, which no consumer uses ([#510](https://github.com/kixel-ai/rind/pull/510))

## [0.3.2](https://github.com/kixel-ai/rind/compare/rind-v0.3.1...rind-v0.3.2) - 2026-11-08

### Other

- *(cpu)* set DIT only on Apple's platforms, and document it ([#503](https://github.com/kixel-ai/rind/pull/503))

## [0.3.1](https://github.com/kixel-ai/rind/compare/rind-v0.3.0...rind-v0.3.1) - 2026-11-08

### Other

- refuse variable-time instructions on rind's secret paths ([#455](https://github.com/kixel-ai/rind/pull/455))

## [0.3.0](https://github.com/kixel-ai/rind/compare/rind-v0.2.1...rind-v0.3.0) - 2026-11-07

### Added

- a portable backend for architectures without rind assembly ([#458](https://github.com/kixel-ai/rind/pull/458))
- *(aws-lc-rs)* rind-aws-lc-rs offers aws-lc-rs 1.x's API backed by rind ([#465](https://github.com/kixel-ai/rind/pull/465))
- *(python)* pyrind, rind's API for Python ([#459](https://github.com/kixel-ai/rind/pull/459))
- *(str0m)* rind-str0m, a str0m CryptoProvider on rind ([#467](https://github.com/kixel-ai/rind/pull/467))
- wiping keys on drop is opt-in, under a `wipe` feature ([#461](https://github.com/kixel-ai/rind/pull/461))
- *(rind-dart)* rind for Dart and Flutter through FFI ([#462](https://github.com/kixel-ai/rind/pull/462))

### Fixed

- *(key_wrap)* fold unwrap_padded's AIV check into the word it reveals ([#489](https://github.com/kixel-ai/rind/pull/489))

### Other

- *(testing)* map every primitive and tier to its checks, and fill the small gaps ([#454](https://github.com/kixel-ai/rind/pull/454))
- Mutation testing ([#482](https://github.com/kixel-ai/rind/pull/482))
- run CCTV's, aws-lc's, and BoringSSL's vectors on every CPU tier ([#481](https://github.com/kixel-ai/rind/pull/481))
- *(aes-gcm)* run aws-lc's eight-way AES-192-GCM on aarch64 with SHA3 ([#460](https://github.com/kixel-ai/rind/pull/460))
- The hash and KDF glue is proven ([#476](https://github.com/kixel-ai/rind/pull/476))

## [0.2.1](https://github.com/kixel-ai/rind/compare/rind-v0.2.0...rind-v0.2.1) - 2026-11-07

### Added

- [**breaking**] each adapter's version matches the upstream it adapts ([#440](https://github.com/kixel-ai/rind/pull/440))
- *(bench)* measure Apple M4 natively in the bench report ([#435](https://github.com/kixel-ai/rind/pull/435))
- *(cpu)* hold DIT across a batch of calls, putting M1 AES-GCM ahead of aws-lc-rs ([#431](https://github.com/kixel-ai/rind/pull/431))
- *(aes)* AES-192 in every AES mode on every backend ([#414](https://github.com/kixel-ai/rind/pull/414))
- *(digest)* MD5 under digest::legacy ([#412](https://github.com/kixel-ai/rind/pull/412))

### Fixed

- *(ctgrind)* type the armv7 key-wrap-with-padding test's lengths ([#426](https://github.com/kixel-ai/rind/pull/426))

### Other

- *(release)* ship rind as 0.2.1, not 0.3.0 ([#457](https://github.com/kixel-ai/rind/pull/457))
- *(aarch64)* run s2n-bignum's faster _alt P-256 and P-384 Montgomery multiplication ([#434](https://github.com/kixel-ai/rind/pull/434))
- *(aes-gcm)* seal under 129 bytes on by-8 on the AVX tier ([#436](https://github.com/kixel-ai/rind/pull/436))
- *(aes-gcm)* pad Vale's partial blocks in registers, and re-set the open crossovers ([#430](https://github.com/kixel-ai/rind/pull/430))
- test iOS in the simulator and Android under cross ([#432](https://github.com/kixel-ai/rind/pull/432))
- *(aes-gcm)* check 16-byte tags as whole words, so by-8 opens no longer trail its seals ([#429](https://github.com/kixel-ai/rind/pull/429))
- *(ed25519)* verify without ADX through curve25519-dalek's AVX2 backend ([#415](https://github.com/kixel-ai/rind/pull/415))
- *(aarch64)* run s2n-bignum's by-8 AES-128-GCM kernels on cores with SHA3 ([#408](https://github.com/kixel-ai/rind/pull/408))
- *(aes-gcm)* hash and cipher partial blocks without memcpy on x86_64, and seal short messages on by-8 on VAES-AVX2 ([#409](https://github.com/kixel-ai/rind/pull/409))
- *(ecdsa)* derive a key pair's public key on its first read (P-256 generation ahead of BoringSSL) ([#407](https://github.com/kixel-ai/rind/pull/407))

## [0.2.0](https://github.com/kixel-ai/rind/compare/rind-v0.1.13...rind-v0.2.0) - 2026-11-06

### Added

- *(key_wrap)* AES key wrap with padding (RFC 5649) ([#418](https://github.com/kixel-ai/rind/pull/418))
- *(rsa)* load RSA keys named id-RSAES-OAEP or id-ea-rsa, as aws-lc-rs does ([#413](https://github.com/kixel-ai/rind/pull/413))
- *(rsa)* RSA public keys export as SPKI ([#411](https://github.com/kixel-ai/rind/pull/411))
- [**breaking**] audit rind's public API, and apply its decisions, before 0.2.0 ([#383](https://github.com/kixel-ai/rind/pull/383))
- *(keys)* SPKI, SEC1, and seed key formats, and compressed ECDH peers, for Bun ([#382](https://github.com/kixel-ai/rind/pull/382))
- *(cipher)* AES-CBC with PKCS#7 padding on every backend ([#381](https://github.com/kixel-ai/rind/pull/381))
- *(agreement)* [**breaking**] store, load, and export agreement keys, agreeing by reference ([#372](https://github.com/kixel-ai/rind/pull/372))
- *(signature)* ECDSA over a precomputed digest ([#379](https://github.com/kixel-ai/rind/pull/379))
- *(signature)* RSA-PSS with any salt length ([#363](https://github.com/kixel-ai/rind/pull/363))
- *(key_wrap)* AES key wrap (RFC 3394) on AES decryption for every backend ([#359](https://github.com/kixel-ai/rind/pull/359))
- *(rsa)* RSA-OAEP encryption and decryption, and RSA SPKI public keys ([#361](https://github.com/kixel-ai/rind/pull/361))
- *(cipher)* [**breaking**] AES-CTR over a 16-byte counter block with a per-key counter width ([#360](https://github.com/kixel-ai/rind/pull/360))
- *(aead)* AES-GCM with any IV length and truncated tags ([#362](https://github.com/kixel-ai/rind/pull/362))
- *(digest)* SHA3-256, SHA3-384, and SHA3-512 ([#358](https://github.com/kixel-ai/rind/pull/358))
- *(proofs)* prove aarch64 P-256 ECDSA end to end with Aeneas and Lean ([#346](https://github.com/kixel-ai/rind/pull/346))

### Fixed

- *(ctgrind)* green the nightly again: PBKDF2's HMAC out of line, and DIT denied under valgrind ([#406](https://github.com/kixel-ai/rind/pull/406))
- *(bench-report)* hold each host with quest gate --host, and measure macOS noise ([#399](https://github.com/kixel-ai/rind/pull/399))
- *(cpu)* run aarch64 Linux with DIT where Hyper-V hides it ([#370](https://github.com/kixel-ai/rind/pull/370))
- *(cpu)* run aarch64 Windows with DIT where the core has it ([#366](https://github.com/kixel-ai/rind/pull/366))
- *(x86_64)* build on the declared 1.90 rust-version, and gate on it ([#365](https://github.com/kixel-ai/rind/pull/365))

### Other

- *(digest)* start and reset a Context from a constant ([#416](https://github.com/kixel-ai/rind/pull/416))
- *(readme)* show how to use rind and link the details ([#410](https://github.com/kixel-ai/rind/pull/410))
- *(aarch64)* seal and open short AES-GCM messages in one pass ([#393](https://github.com/kixel-ai/rind/pull/393))
- *(aes)* header protection reads the sample straight into AES-NI ([#392](https://github.com/kixel-ai/rind/pull/392))
- *(readme)* credit Vale's proven kernel for short AES-GCM on VAES CPUs ([#402](https://github.com/kixel-ai/rind/pull/402))
- *(aes-gcm)* run Vale's kernel for short messages on VAES CPUs ([#391](https://github.com/kixel-ai/rind/pull/391))
- stop wiping anything but keys, keyed state, and private-key heap scratch ([#394](https://github.com/kixel-ai/rind/pull/394))
- *(sha)* pad SHA-1 and SHA-256's last block in registers on the SHA extensions ([#376](https://github.com/kixel-ai/rind/pull/376))
- *(ecdsa)* build a verifying key's multiples on its first verification (P-256 keygen 1.4x) ([#374](https://github.com/kixel-ai/rind/pull/374))
- a prompt has an agent migrate a repo to rind and report the results ([#357](https://github.com/kixel-ai/rind/pull/357))
- *(sha256)* [**breaking**] finish SHA-NI hashes in registers, and digest contexts by reference ([#352](https://github.com/kixel-ai/rind/pull/352))
- *(build)* test aarch64 Windows, x86_64 macOS, and musl ([#356](https://github.com/kixel-ai/rind/pull/356))

## [0.1.13](https://github.com/kixel-ai/rind/compare/rind-v0.1.12...rind-v0.1.13) - 2026-11-05

### Added

- *(proofs)* prove x86_64 AES-GCM on Vale's tier end to end with Aeneas and Lean ([#344](https://github.com/kixel-ai/rind/pull/344))
- *(proofs)* prove SHA-1, SHA-256, and HMAC's glue with Aeneas and Lean ([#338](https://github.com/kixel-ai/rind/pull/338))
- *(proofs)* prove aarch64 P-256's generator table in Lean ([#343](https://github.com/kixel-ai/rind/pull/343))
- *(bench)* publish BENCHMARKS.md from three hosts and the nightly CPU tiers ([#347](https://github.com/kixel-ai/rind/pull/347))
- *(proofs)* prove Ed25519 end to end with Aeneas and Lean ([#339](https://github.com/kixel-ai/rind/pull/339))
- *(proofs)* prove SHA-384 and SHA-512 end to end with Aeneas and Lean ([#337](https://github.com/kixel-ai/rind/pull/337))
- *(proofs)* prove ChaCha20 header protection end to end with Aeneas and Lean ([#335](https://github.com/kixel-ai/rind/pull/335))
- *(proofs)* prove aarch64 P-256 ECDH end to end ([#336](https://github.com/kixel-ai/rind/pull/336))
- *(proofs)* prove X25519 end to end with Aeneas and Lean ([#326](https://github.com/kixel-ai/rind/pull/326))
- *(p256)* run aarch64 ECDH through s2n-bignum's proven p256_scalarmul ([#321](https://github.com/kixel-ai/rind/pull/321))
- *(admin)* render BENCHMARKS.md from the benchmark results ([#316](https://github.com/kixel-ai/rind/pull/316))
- *(bench)* time every library on every host ([#309](https://github.com/kixel-ai/rind/pull/309))

### Fixed

- *(p256, p384, p521)* verify ECDSA without adding equal points ([#324](https://github.com/kixel-ai/rind/pull/324))
- enter the entry guard in hashing, HMAC, HKDF, PBKDF2, and constant-time comparison ([#299](https://github.com/kixel-ai/rind/pull/299))
- *(x86_64)* compute prefetch's stride address with wrapping arithmetic ([#301](https://github.com/kixel-ai/rind/pull/301))
- *(ecdsa)* draw a new nonce when s is zero ([#300](https://github.com/kixel-ai/rind/pull/300))
- *(ed25519)* [**breaking**] refuse public keys of small order ([#298](https://github.com/kixel-ai/rind/pull/298))

### Other

- *(release)* ship rind 0.1.13 and rind-ring 0.1.12 as patch releases ([#355](https://github.com/kixel-ai/rind/pull/355))
- *(sha2)* run OpenSSL's AVX2 and SHA512-instruction SHA-2 routines on x86_64 ([#353](https://github.com/kixel-ai/rind/pull/353))
- *(x86_64)* gather RSA's window entries by AVX2 ([#351](https://github.com/kixel-ai/rind/pull/351))
- *(quest)* plan adoption beyond MoQ, a marketing README, and m4 ([#341](https://github.com/kixel-ai/rind/pull/341))
- *(readme)* open with why to use rind and a generated headline chart ([#350](https://github.com/kixel-ai/rind/pull/350))
- *(quest)* triage the report's speed gaps into quests and recorded reasons ([#348](https://github.com/kixel-ai/rind/pull/348))
- *(quest)* close ECDSA verify speed with the equal-point cost accepted ([#345](https://github.com/kixel-ai/rind/pull/345))
- *(p256, p384, p521)* widen a reused ECDSA key's NAF to width 6 from its second verification ([#334](https://github.com/kixel-ai/rind/pull/334))
- *(p256, p384, p521)* add the public key's multiples to ECDSA verification in affine form ([#331](https://github.com/kixel-ai/rind/pull/331))
- *(aes-gcm)* run HACL*'s Vale AES-GCM on x86_64 with AVX and MOVBE ([#329](https://github.com/kixel-ai/rind/pull/329))
- link only the algorithms a binary names, and never inline assembly routines ([#315](https://github.com/kixel-ai/rind/pull/315))
- mark ✓ only where a current proof covers the code ([#325](https://github.com/kixel-ai/rind/pull/325))
- *(p256)* show rind's aarch64 base-point table meets s2n-bignum's proof ([#319](https://github.com/kixel-ai/rind/pull/319))
- add rind logos and credit upstream projects ([#313](https://github.com/kixel-ai/rind/pull/313))
- *(ctgrind)* check armv7's crypto extension for constant time under qemu ([#311](https://github.com/kixel-ai/rind/pull/311))
- check every import regenerates exactly at its pin, and write generated files atomically ([#304](https://github.com/kixel-ai/rind/pull/304))
- *(chacha20)* run HACL*'s verified rounds where x86_64 ran aws-lc's integer ChaCha20 ([#293](https://github.com/kixel-ai/rind/pull/293))
- *(chacha20)* run one block in general-purpose registers on x86_64 ([#287](https://github.com/kixel-ai/rind/pull/287))

## [0.1.12](https://github.com/kixel-ai/rind/compare/rind-v0.1.11...rind-v0.1.12) - 2026-11-03

### Other

- *(xchacha20poly1305)* run HChaCha20 in general-purpose registers ([#285](https://github.com/kixel-ai/rind/pull/285))
- *(sha256)* compress a message's whole blocks in place with SHA-NI ([#282](https://github.com/kixel-ai/rind/pull/282))
- README's Algorithms table shows current numbers and the reason for each accepted gap ([#283](https://github.com/kixel-ai/rind/pull/283))
- *(p384)* multiply armv7 P-384 with rind's Montgomery multiplication ([#273](https://github.com/kixel-ai/rind/pull/273))
- *(x86_64)* check VAES-AVX2 AES-GCM and SHA-NI HMAC's constant time under SDE ([#279](https://github.com/kixel-ai/rind/pull/279))
- *(mlkem)* run rind's ML-KEM on armv7 over OpenSSL's Keccak-f ([#254](https://github.com/kixel-ai/rind/pull/254))
- *(x86_64)* check AVX-512 AES-GCM's constant time under SDE ([#276](https://github.com/kixel-ai/rind/pull/276))

## [0.1.11](https://github.com/kixel-ai/rind/compare/rind-v0.1.10...rind-v0.1.11) - 2026-11-03

### Fixed

- *(rsa)* bound x86_64 power5's secret window by a mask, not a check ([#275](https://github.com/kixel-ai/rind/pull/275))
- *(x86_64)* wipe RSA's heap power tables before freeing them ([#267](https://github.com/kixel-ai/rind/pull/267))

### Other

- *(x86_64,aarch64)* start imported routines at aws-lc's alignment ([#274](https://github.com/kixel-ai/rind/pull/274))
- *(x86_64)* sign RSA by aws-lc's dual AVX-512 IFMA RSAZ ([#263](https://github.com/kixel-ai/rind/pull/263))
- *(quest)* close the AES-GCM key setup quest with the bench numbers ([#272](https://github.com/kixel-ai/rind/pull/272))
- *(p256)* run armv7 P-256 on the shared code with rind's Montgomery multiplication ([#253](https://github.com/kixel-ai/rind/pull/253))
- *(x86_64)* keep aws-lc's alignment of carried routines ([#262](https://github.com/kixel-ai/rind/pull/262))
- *(rsa)* exponentiate by a 5-bit window on aarch64 and armv7 ([#261](https://github.com/kixel-ai/rind/pull/261))
- *(aead)* build AES-GCM keys in place, check CPU features inline, and keep one aarch64 GHASH table ([#260](https://github.com/kixel-ai/rind/pull/260))
- *(rsa)* load keys faster and multiply odd-width moduli at their own width on armv7 ([#259](https://github.com/kixel-ai/rind/pull/259))
- *(hash)* compress the last whole block with the padding in one call ([#255](https://github.com/kixel-ai/rind/pull/255))

## [0.1.10](https://github.com/kixel-ai/rind/compare/rind-v0.1.9...rind-v0.1.10) - 2026-11-02

### Other

- *(aes-gcm)* set up keys and GHASH tables without serial chains or repeated work ([#239](https://github.com/kixel-ai/rind/pull/239))
- *(x86_64)* exponentiate RSA by aws-lc's 5-bit window and bn_power5 ([#224](https://github.com/kixel-ai/rind/pull/224))
- *(p256)* multiply the x86_64 generator by aws-lc's nistz256 routines ([#234](https://github.com/kixel-ai/rind/pull/234))
- *(rsa)* run armv7 RSA on aws-lc's Montgomery multiplication and the shared code ([#227](https://github.com/kixel-ai/rind/pull/227))
- *(hash)* buffer a short SHA-1/SHA-2 update with one copy ([#247](https://github.com/kixel-ai/rind/pull/247))
- *(mlkem)* keep H(ek) in the key instead of a second encoding ([#249](https://github.com/kixel-ai/rind/pull/249))
- *(aes-gcm)* run aws-lc's aesni_gcm on x86_64 CPUs with AVX and MOVBE but no VAES ([#240](https://github.com/kixel-ai/rind/pull/240))
- *(sha1, sha256, sha512)* pick the x86_64 block function once ([#248](https://github.com/kixel-ai/rind/pull/248))

## [0.1.9](https://github.com/kixel-ai/rind/compare/rind-v0.1.8...rind-v0.1.9) - 2026-11-02

### Fixed

- *(aarch64)* emit one unwind frame per imported macOS function ([#250](https://github.com/kixel-ai/rind/pull/250))
- *(x86_64)* reduce a Montgomery result equal to the modulus to zero ([#244](https://github.com/kixel-ai/rind/pull/244))

### Other

- *(hash)* finish hashes and HMAC from a chaining state, without copies ([#230](https://github.com/kixel-ai/rind/pull/230))
- *(p256, p384, p521)* verify ECDSA in one chain of doublings ([#228](https://github.com/kixel-ai/rind/pull/228))

## [0.1.8](https://github.com/kixel-ai/rind/compare/rind-v0.1.7...rind-v0.1.8) - 2026-11-02

### Fixed

- *(rsa)* sign with keys whose q is above p ([#242](https://github.com/kixel-ai/rind/pull/242))

### Other

- *(aarch64)* aws-lc's SHA-256 routine for the SHA-256 instructions ([#231](https://github.com/kixel-ai/rind/pull/231))
- *(aarch64)* aws-lc's Montgomery multiplication for 1024- and 2048-bit moduli ([#232](https://github.com/kixel-ai/rind/pull/232))
- *(mlkem)* ML-KEM-768 encapsulation without redundant Keccak-f and compression work ([#233](https://github.com/kixel-ai/rind/pull/233))
- *(aes-gcm)* keep x86_64's per-call blocks in vector registers ([#229](https://github.com/kixel-ai/rind/pull/229))

## [0.1.7](https://github.com/kixel-ai/rind/compare/rind-v0.1.6...rind-v0.1.7) - 2026-11-02

### Fixed

- clear the nightly quality lints and verify nightly passes on main ([#212](https://github.com/kixel-ai/rind/pull/212))
- wipe only what a returned value owns ([#221](https://github.com/kixel-ai/rind/pull/221))
- *(armv7)* stop wiping RSA per-call scratch ([#216](https://github.com/kixel-ai/rind/pull/216))

### Other

- *(bench)* audit every algorithm's speed against aws-lc-rs, ring, and other sources ([#191](https://github.com/kixel-ai/rind/pull/191))
- run ctgrind in its own dev shell ([#218](https://github.com/kixel-ai/rind/pull/218))
- *(aarch64)* aws-lc's Montgomery multiplication at every RSA size ([#206](https://github.com/kixel-ai/rind/pull/206))

## [0.1.6](https://github.com/kixel-ai/rind/compare/rind-v0.1.5...rind-v0.1.6) - 2026-11-02

### Fixed

- build on the declared MSRV, raised to 1.90 ([#199](https://github.com/kixel-ai/rind/pull/199))
- *(hash)* admin/structure reports only real layering edges ([#197](https://github.com/kixel-ai/rind/pull/197))
- *(rsa)* redraw q when it is within 2^(nlen/2 - 100) of p ([#204](https://github.com/kixel-ai/rind/pull/204))
- *(fuzz)* allow the PKCS#8 v2 refusal without a public key for ECDSA and RSA ([#198](https://github.com/kixel-ai/rind/pull/198))

### Other

- drop the redundant RSA key generation tests from the gate ([#201](https://github.com/kixel-ai/rind/pull/201))
- *(x86-cpu)* run one SDE model per dispatch path set ([#205](https://github.com/kixel-ai/rind/pull/205))

## [0.1.5](https://github.com/kixel-ai/rind/compare/rind-v0.1.4...rind-v0.1.5) - 2026-11-01

### Other

- *(aarch64)* aws-lc's Montgomery multiplication for RSA at other sizes ([#179](https://github.com/kixel-ai/rind/pull/179))

## [0.1.4](https://github.com/kixel-ai/rind/compare/rind-v0.1.3...rind-v0.1.4) - 2026-11-01

### Fixed

- constant-time in debug builds ([#189](https://github.com/kixel-ai/rind/pull/189))
- *(bench)* time forced CPU paths in release builds ([#181](https://github.com/kixel-ai/rind/pull/181))

### Other

- aws-lc's one-pass ChaCha20-Poly1305 on x86_64 and aarch64 ([#190](https://github.com/kixel-ai/rind/pull/190))
- *(x86_64)* square by bn_sqrx8x_internal, zeroing its scratch first ([#187](https://github.com/kixel-ai/rind/pull/187))
- *(x86_64)* aws-lc's mulx and nohw Montgomery routines for RSA at every size ([#183](https://github.com/kixel-ai/rind/pull/183))

## [0.1.3](https://github.com/kixel-ai/rind/compare/rind-v0.1.2...rind-v0.1.3) - 2026-11-01

### Fixed

- *(rsa)* generate keys in constant time ([#182](https://github.com/kixel-ai/rind/pull/182))
- fuzz the key loaders, take compressed key pair points, refuse ECDSA and RSA PKCS#8 v2 ([#166](https://github.com/kixel-ai/rind/pull/166))

## [0.1.2](https://github.com/kixel-ai/rind/compare/rind-v0.1.1...rind-v0.1.2) - 2026-11-01

### Added

- *(x86_64)* run on CPUs without SSSE3 ([#178](https://github.com/kixel-ai/rind/pull/178))
- *(x86_64)* AES and GHASH without AVX or AES-NI ([#172](https://github.com/kixel-ai/rind/pull/172))
- *(x86_64)* run on CPUs without AVX2 ([#171](https://github.com/kixel-ai/rind/pull/171))
- *(x86_64)* run on CPUs without ADX ([#169](https://github.com/kixel-ai/rind/pull/169))

### Fixed

- refuse trailing bytes after a PKCS#8 key ([#164](https://github.com/kixel-ai/rind/pull/164))

### Other

- *(x86_64)* aws-lc's RSAZ for RSA-2048 without ADX ([#177](https://github.com/kixel-ai/rind/pull/177))
- *(x86_64)* SSE-encoded AES-GCM and GHASH on every CPU ([#176](https://github.com/kixel-ai/rind/pull/176))
- *(x86_64)* aws-lc's AES-NI CTR with AVX too ([#173](https://github.com/kixel-ai/rind/pull/173))
- *(x86_64)* aws-lc's Montgomery multiplication for RSA without ADX ([#170](https://github.com/kixel-ai/rind/pull/170))
- *(sha256)* aws-lc's AVX routine on Intel without SHA-NI ([#165](https://github.com/kixel-ai/rind/pull/165))

## [0.1.1](https://github.com/kixel-ai/rind/compare/rind-v0.1.0...rind-v0.1.1) - 2026-11-01

### Added

- *(aarch64)* run on CPUs without the crypto extension ([#157](https://github.com/kixel-ai/rind/pull/157))
- accept 33-bit RSA public exponents ([#161](https://github.com/kixel-ai/rind/pull/161))
- load PKCS#8 keys carrying attributes ([#160](https://github.com/kixel-ai/rind/pull/160))
- *(signature)* export an ECDSA key's scalar and an Ed25519 key's seed ([#158](https://github.com/kixel-ai/rind/pull/158))
- *(ring)* add rind-ring, ring 0.17's API on rind ([#151](https://github.com/kixel-ai/rind/pull/151))
- *(hkdf)* HKDF-SHA384, HKDF-SHA512, and legacy HKDF-SHA1 ([#149](https://github.com/kixel-ai/rind/pull/149))

### Other

- cheaper ECDSA and RSA key loads and ECDSA verification ([#159](https://github.com/kixel-ai/rind/pull/159))

## [0.1.0](https://github.com/kixel-ai/rind/compare/rind-v0.0.0...rind-v0.1.0) - 2026-10-31

### Added

- [**breaking**] errors by role, and RSA components take only an RSA algorithm ([#142](https://github.com/kixel-ai/rind/pull/142))
- *(signature)* [**breaking**] one PublicKey, sign and verify constants, owned encodings, RSA key checks ([#140](https://github.com/kixel-ai/rind/pull/140))
- [**breaking**] aead::Key, typed tags, legacy submodules, infallible HKDF expand ([#139](https://github.com/kixel-ai/rind/pull/139))
- ECDH and ECDSA on P-521 ([#133](https://github.com/kixel-ai/rind/pull/133))
- *(agreement,kem)* [**breaking**] PrivateKey::agree, public_key(), slice ciphertexts ([#137](https://github.com/kixel-ai/rind/pull/137))
- *(pbkdf2)* PBKDF2-HMAC over SHA-1, SHA-256, SHA-384, and SHA-512 ([#127](https://github.com/kixel-ai/rind/pull/127))
- *(signature)* legacy RSA verification and keys from components ([#130](https://github.com/kixel-ai/rind/pull/130))
- *(aead)* QUIC header-protection keys ([#132](https://github.com/kixel-ai/rind/pull/132))
- *(digest)* SHA-512/256 ([#128](https://github.com/kixel-ai/rind/pull/128))
- constant-time slice comparison ([#131](https://github.com/kixel-ai/rind/pull/131))
- SHA-384/512 from aws-lc's assembly on every backend ([#107](https://github.com/kixel-ai/rind/pull/107))
- [**breaking**] rind::rand, deviation docs, and the aws-lc-rs API surface audit ([#94](https://github.com/kixel-ai/rind/pull/94))
- *(rustls)* prefer ChaCha20-Poly1305 without AES hardware ([#92](https://github.com/kixel-ai/rind/pull/92))
- [**breaking**] signature key pairs bound to algorithm constants ([#89](https://github.com/kixel-ai/rind/pull/89))
- *(hkdf)* [**breaking**] typed HKDF output bound to an algorithm constant ([#90](https://github.com/kixel-ai/rind/pull/90))
- *(aarch64)* AES-GCM from s2n-bignum's verified kernels ([#86](https://github.com/kixel-ai/rind/pull/86))
- *(arm)* ARMv8 crypto extension for AES, GHASH, and SHA on armv7 ([#84](https://github.com/kixel-ai/rind/pull/84))
- *(hmac)* [**breaking**] reusable HMAC keys bound to an algorithm constant ([#83](https://github.com/kixel-ai/rind/pull/83))
- [**breaking**] agreement and kem modules with algorithm constants ([#79](https://github.com/kixel-ai/rind/pull/79))
- *(aead)* [**breaking**] AEAD and cipher keys bound to an algorithm constant ([#75](https://github.com/kixel-ai/rind/pull/75))
- [**breaking**] digest constants replace the Hash trait ([#77](https://github.com/kixel-ai/rind/pull/77))
- [**breaking**] fold unnameable key errors into an exported KeyRejected ([#76](https://github.com/kixel-ai/rind/pull/76))
- [**breaking**] rename truncated_ct_equal to verify_truncated and return a Result instead of panicking ([#53](https://github.com/kixel-ai/rind/pull/53))
- *(aead)* [**breaking**] AesGcm::new refuses a bad key length ([#43](https://github.com/kixel-ai/rind/pull/43))
- [**breaking**] AEADs refuse over-long messages ([#34](https://github.com/kixel-ai/rind/pull/34))
- P-384 on armv7 over fiat-crypto's arithmetic ([#23](https://github.com/kixel-ai/rind/pull/23))
- raw AES, AES-CTR, and ChaCha20 on armv7 ([#21](https://github.com/kixel-ai/rind/pull/21))
- RSA key generation on armv7 ([#22](https://github.com/kixel-ai/rind/pull/22))
- build armv7 on a libcrux backend ([#8](https://github.com/kixel-ai/rind/pull/8))
- public CPU check naming the missing feature ([#12](https://github.com/kixel-ai/rind/pull/12))
- [**breaking**] SHA-1 and HMAC-SHA1 for legacy protocols ([#7](https://github.com/kixel-ai/rind/pull/7))
- HKDF under rind::hashing::hkdf ([#13](https://github.com/kixel-ai/rind/pull/13))
- *(jsonwebtoken)* add rind-jsonwebtoken ([#9](https://github.com/kixel-ai/rind/pull/9))
- raw AES, AES-CTR, and ChaCha20 under rind::cipher ([#6](https://github.com/kixel-ai/rind/pull/6))
- [**breaking**] bootstrap rind from graviola ([#1](https://github.com/kixel-ai/rind/pull/1))

### Fixed

- *(rind)* [**breaking**] declare the crate's license with every copied source ([#91](https://github.com/kixel-ai/rind/pull/91))
- *(ed25519)* wipe the hashed seed and signing nonce, as aws-lc does ([#81](https://github.com/kixel-ai/rind/pull/81))
- inherited wipes match aws-lc ([#73](https://github.com/kixel-ai/rind/pull/73))
- *(rsa)* verify and sign with moduli of any bit length ([#68](https://github.com/kixel-ai/rind/pull/68))
- wipe only what aws-lc wipes in the remaining paths ([#60](https://github.com/kixel-ai/rind/pull/60))
- wipe only what aws-lc wipes ([#58](https://github.com/kixel-ai/rind/pull/58))
- *(mlkem)* wipe ML-KEM intermediates and SHA-3 state on drop ([#52](https://github.com/kixel-ai/rind/pull/52))
- *(hash)* wipe the SHA message schedule after each compress call ([#41](https://github.com/kixel-ai/rind/pull/41))
- wipe HMAC and HMAC-DRBG state on drop ([#42](https://github.com/kixel-ai/rind/pull/42))
- wipe HMAC's padded key block ([#30](https://github.com/kixel-ai/rind/pull/30))
- refuse P-256 and P-384 coordinates at or above the field prime ([#25](https://github.com/kixel-ai/rind/pull/25))

### Other

- README describes rind's own API, and MIGRATING.md maps every ring and aws-lc-rs item ([#145](https://github.com/kixel-ai/rind/pull/145))
- *(signature)* check every ECDSA constant against aws-lc-rs ([#129](https://github.com/kixel-ai/rind/pull/129))
- *(arm)* X25519 shared secret on BoringSSL's NEON ladder ([#120](https://github.com/kixel-ai/rind/pull/120))
- *(x86_64)* AES-GCM on BoringSSL's VAES kernels for long messages ([#124](https://github.com/kixel-ai/rind/pull/124))
- *(x86_64)* AES-GCM tails in one masked pass, hashed with one reduction ([#116](https://github.com/kixel-ai/rind/pull/116))
- *(arm)* run aws-lc's ChaCha20 and NEON Poly1305 on armv7 ([#106](https://github.com/kixel-ai/rind/pull/106))
- *(lints)* walk the in-place aarch64 AES-GCM kernels in the codegen job ([#117](https://github.com/kixel-ai/rind/pull/117))
- *(arm)* X25519 and Ed25519 from curve25519-dalek ([#113](https://github.com/kixel-ai/rind/pull/113))
- *(ec)* multiply secret P-256 and P-384 scalars by s2n-bignum ([#108](https://github.com/kixel-ai/rind/pull/108))
- *(aarch64)* run s2n-bignum's by-8 AES-256-GCM kernels on cores with SHA3 ([#114](https://github.com/kixel-ai/rind/pull/114))
- *(quest)* drop two low-payoff fastest quests, plan aarch64 alt kernels ([#112](https://github.com/kixel-ai/rind/pull/112))
- *(aarch64)* run s2n-bignum's AES-GCM kernels in place ([#110](https://github.com/kixel-ai/rind/pull/110))
- mark unverified code that measured faster than a verified alternative ([#105](https://github.com/kixel-ai/rind/pull/105))
- *(p384)* multiply the generator by an affine comb ([#102](https://github.com/kixel-ai/rind/pull/102))
- *(arm)* cache RSA's Montgomery setup and compute it in six squarings ([#101](https://github.com/kixel-ai/rind/pull/101))
- run the armv7 job locally with `just armv7` ([#96](https://github.com/kixel-ai/rind/pull/96))
- close the verified aarch64 AES-GCM setup quest ([#97](https://github.com/kixel-ai/rind/pull/97))
- attribute every algorithm's source and license ([#88](https://github.com/kixel-ai/rind/pull/88))
- stop clearing vector registers after secret operations ([#80](https://github.com/kixel-ai/rind/pull/80))
- [**breaking**] stop tracking graviola ([#87](https://github.com/kixel-ai/rind/pull/87))
- ctgrind on armv7, fixing what it finds in the arm backend ([#36](https://github.com/kixel-ai/rind/pull/36))
- *(sha1)* run the AVX2 path's rounds in plain Rust ([#71](https://github.com/kixel-ai/rind/pull/71))
- *(sha256)* AVX2 message schedule on x86_64 without SHA-NI ([#74](https://github.com/kixel-ai/rind/pull/74))
- *(sha1)* AVX2 message schedule on x86_64 without SHA-NI ([#64](https://github.com/kixel-ai/rind/pull/64))
- close the verification gaps, fixing two RSA signing bugs they found ([#62](https://github.com/kixel-ai/rind/pull/62))
- *(hkdf)* key the PRK's HMAC once at extract ([#63](https://github.com/kixel-ai/rind/pull/63))
- follow the move to kixel-ai/rind ([#50](https://github.com/kixel-ai/rind/pull/50))
- ctgrind ML-KEM, ECDSA nonces, and AES key setup ([#39](https://github.com/kixel-ai/rind/pull/39))
- one workspace rust-version ([#33](https://github.com/kixel-ai/rind/pull/33))
- ctgrind the adapter crates' secret paths ([#19](https://github.com/kixel-ai/rind/pull/19))
- start rind at 0.1.0 and enable releases ([#2](https://github.com/kixel-ai/rind/pull/2))
- update MLKEM impl strategy
- Add an ML-KEM performance note in README
- Update README to reflect the new aarch64 stitched AES-GCM.
- Update README for ML-KEM and SHA3
- Implement SHA3-256, SHA3-512, SHAKE128 and SHAKE256
- add ed25519
- Small usability improvements for the unit tests:
- 16-wide AVX512 AES-CTR
- Document and check intel adx CPU feature bit requirement
- Add a note about RSA keygen
- Correct misuse of wNAF terminology
- cut 0.2.0
- Improve SHA512 small input performance
- add badges
- update aarch64 gcm details
- Prepare 0.2.0-alpha.0
- Tone-down cautious language
- Remove misunderstanding about what s2n-bignum verifies
- add notes on CPUs
- Allow testing for optional CPU features
- Fix invalid SPDX expression
- Improve crate docs
- more
- updates
- Improve aarch64 ghash performance
- add technical details
- adjustments
- add p384
- update with chacha20
- remove cryptogams usage
- Support RSA-PSS signatures
- randomised deterministic signing
- rev
- Add logo?
- Add license tags to each new file
- aarch64 sha256 using intrinsics
- Provide RSA on aarch64
- Add readme
