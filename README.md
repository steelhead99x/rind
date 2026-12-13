<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/kixel-ai/rind/main/admin/wordmark.svg">
    <img width="160" src="https://raw.githubusercontent.com/kixel-ai/rind/main/admin/wordmark-light.svg" alt="rind">
  </picture>
</p>

<p align="center">
  <strong>Optimized crypto. Proven in Lean.</strong><br>
  Rind pairs fast Rust cryptography with machine-checked proofs, from the API down to assembly.
</p>

<p align="center">
  <a href="https://rind.kixel.me">Website</a> ·
  <a href="https://rind.kixel.me/verified">Proofs by CPU</a> ·
  <a href="https://rind.kixel.me/#benchmarks">Benchmarks</a> ·
  <a href="#use-rind">Use Rind</a> ·
  <a href="https://docs.rs/rind/">API docs</a> ·
  <a href="https://crates.io/crates/rind">crates.io</a>
</p>

## What does Lean prove?

Flip one bit in a valid AES-GCM authentication tag. Rind rejects the message
and **zeros the plaintext** before returning. How do we know that happens
every time?

The [`aes_gcm_open` theorem][theorem] covers every input to Rind’s
`open_in_place` for AES-GCM under its stated assumptions.

| Input | What Rind does |
| --- | --- |
| Invalid length | Returns an error without panicking |
| Valid length, wrong tag | Returns an error and zeros the message buffer |
| Valid length, correct tag | Returns the exact plaintext specified by AES-GCM |

[Charon and Aeneas][proofs] translate Rind’s Rust into [Lean][lean].
Lean checks that the code matches the specification for **every input**
covered by the proof. We also check that the assembly we ship matches
the proven instructions byte for byte.

Here’s what the assembly proofs cover for specific x86-64 routines.

- **[Constant time][ct-proof]** · Changing the AES-GCM key leaves branches and memory addresses unchanged.
- **[Memory safety][bounds-proof]** · AES-GCM reads and writes only within the allowed memory regions.
- **[Zeroing][wipe-proof]** · ML-KEM-768 clears its scratch space and temporary registers before returning.

[Browse proofs by operation and CPU][coverage] · [Check the assumptions][trust] · [Run the proofs][proofs]

## Benchmarks

<!-- comparison: `admin/bench-report render` writes this table -->
Across TLS 1.3 primitives, Rind is **41% faster than aws-lc-rs** and **119% faster than OpenSSL**.

Geometric mean of throughput ratios across 235 matched cases on 7 CPUs. Only cases every library ran count toward the overall result.

Each row compares time to Rind on matching inputs. Lower is better.

| Algorithm | rind | aws-lc-rs | OpenSSL | ring | graviola | RustCrypto + dalek | libcrux |
|---|---:|---:|---:|---:|---:|---:|---:|
| TLS 1.3 overall | 1.00× ◐ | 1.41× ◐ | 2.19× | 1.42× | 1.59× ◐ | 2.21× | 6.35× ◐ |
| **Record protection** | | | | | | | |
| AES-128-GCM | 1.00× ✓ | 1.59× | 1.88× | 1.57× | 1.77× | 2.65× | 12.29× |
| AES-256-GCM | 1.00× ✓ | 1.55× | 1.81× | 1.49× | 1.78× | 2.58× | 14.66× |
| ChaCha20-Poly1305 | 1.00× ◐ | 1.12× | 1.39× | 1.09× | 1.99× | 3.50× | 2.83× ✓ |
| **Key exchange** | | | | | | | |
| X25519 | 1.00× ◐ | 1.25× ◐ | 2.29× | 2.01× | 1.16× ◐ | 2.21× | 2.81× ✓ |
| ECDH P-256 | 1.00× ✓ | 1.23× | 1.99× | 1.26× | 1.26× | 6.34× | 6.95× ✓ |
| ECDH P-384 | 1.00× ✓ | 1.21× | 4.48× | 4.36× | 1.75× | 5.50× | - |
| ECDH P-521 | 1.00× | 1.13× | 3.08× | - | - | 2.62× | - |
| ML-KEM-768 | 1.00× ? | 1.77× | 3.86× | - | 1.18× | 8.01× | 2.60× |
| ML-KEM-1024 | 1.00× ? | 1.59× | - | - | - | - | 2.31× |
| ML-KEM-512 | 1.00× ? | 1.44× | - | - | - | - | 2.16× |
| **Signatures and certificates** | | | | | | | |
| Ed25519 | 1.00× ◐ | 1.42× ◐ | 3.90× | 2.29× | 1.28× ◐ | 1.95× | 4.63× ✓ |
| ECDSA P-256 | 1.00× ✓ | 1.42× | 1.97× | 1.48× | 1.35× | 6.25× | 15.04× ✓ |
| ECDSA P-384 | 1.00× ✓ | 1.69× | 5.24× | 6.40× | 2.91× | 5.42× | - |
| ECDSA P-521 | 1.00× | 1.62× | 3.91× | - | - | 2.17× | - |
| RSA-PSS | 1.00× | 1.30× | 1.59× | 1.50× | 1.87× | 4.99× | 24.30× ✓ |
| RSA PKCS#1 v1.5 | 1.00× | 1.30× | 1.58× | 1.50× | 1.89× | 4.62× | - |
| ECDSA key loading | 1.00× ✓ | 1.63× | 4.92× | 4.77× | - | 15.97× | - |
| **Post-quantum signatures** | | | | | | | |
| ML-DSA-44 | 1.00× ✓ | 1.72× | 7.66× | - | - | 8.55× | 2.58× |
| ML-DSA-65 | 1.00× ✓ | 1.99× | 8.35× | - | - | 8.96× | 3.15× |
| ML-DSA-87 | 1.00× ✓ | 2.05× | 8.47× | - | - | 9.26× | 3.27× |
| SLH-DSA (draft) | 1.00× ✓ | - | 2.99× | - | - | 2.95× | - |
| **Hashes and key derivation** | | | | | | | |
| SHA-256 | 1.00× ✓ | 1.27× | 1.84× | 1.16× | 1.10× | 1.11× | 5.81× ✓ |
| SHA-512 | 1.00× ✓ | 1.31× ◐ | 1.45× | 1.27× | 1.72× | 1.24× | 1.69× ✓ |
| HMAC | 1.00× ✓ | 1.49× | 5.39× | 1.31× | 1.51× | 1.24× | 2.70× ◐ |
| HKDF | 1.00× ✓ | 1.75× | 7.99× | 1.40× | - | 1.20× | 3.23× ◐ |
| SHA-1 | 1.00× | 1.33× | - | 4.91× | - | 1.08× | - |
| MD5 | 1.00× ✓ | 1.01× | - | - | - | 1.24× | - |
| **Encrypted ClientHello and QUIC** | | | | | | | |
| HPKE for ECH | 1.00× | 1.67× | - | - | - | 2.40× | 6.29× |
| QUIC headers | 1.00× ✓ | 1.25× | - | 1.44× | - | - | - |
| **TLS 1.3 with rustls** | | | | | | | |
| X25519MLKEM768 | 1.00× | 1.58× | 3.18× | - | 1.30× | - | - |
| Handshakes | 1.00× | 1.56× | 3.07× | 1.60× | 1.36× | - | - |
| Resumption | 1.00× | 1.99× | 6.66× | 2.02× | 1.17× | - | - |
| Transfers | 1.00× | 1.19× | 1.27× | 1.19× | 1.52× | - | - |
| Records | 1.00× | 1.17× | 2.27× | 1.12× | 1.50× | - | - |
| **Other algorithms** | | | | | | | |
| XChaCha20-Poly1305 | 1.00× ◐ | 1.14× | - | - | 1.75× | 2.75× | 2.53× ◐ |
| SHA-3 | 1.00× ✓ | 1.07× | 1.27× | - | - | 1.09× | 1.13× |
| X-Wing | 1.00× ◐ | - | - | - | - | 4.87× | 3.55× |
| Blind RSA | 1.00× | - | - | - | - | 5.42× | - |
| OPRF / VOPRF | 1.00× ◐ | - | - | - | - | 2.65× | - |
| ECVRF | 1.00× ◐ | - | - | - | - | 2.94× | - |
| SPAKE2+ | 1.00× | - | - | - | - | 5.43× | - |
| Argon2id | 1.00× | - | 1.83× | - | - | 1.48× | - |
| DIT per call | 1.00× ◐ | - | - | - | - | - | - |

✓ means fully proven, ? proven under an assumption, and ◐ partly proven.

Expand a CPU for median times. **Bold** marks the fastest time. A dash means no measurement.

<details>
<summary>AMD Ryzen 9 5900XT · all operations</summary>

| Operation | rind | aws-lc-rs | OpenSSL | ring | graviola | RustCrypto + dalek | libcrux |
|---|---:|---:|---:|---:|---:|---:|---:|
| AES-128-GCM seal, 32 B | **45 ns** ✓ | 82 ns | 126 ns | 61 ns | 76 ns | 105 ns | 340 ns |
| AES-128-GCM seal, 1350 B | **177 ns** ✓ | 318 ns | 358 ns | 206 ns | 332 ns | 479 ns | 4.34 µs |
| AES-128-GCM seal, 16 KB | **1.47 µs** ✓ | 2.93 µs | 2.91 µs | 1.52 µs | 2.86 µs | 4.66 µs | 49.12 µs |
| AES-128-GCM open, 32 B | **36 ns** ✓ | 80 ns | 131 ns | 65 ns | 73 ns | 117 ns | 353 ns |
| AES-128-GCM open, 1350 B | **178 ns** ✓ | 326 ns | 358 ns | 206 ns | 337 ns | 498 ns | 4.31 µs |
| AES-128-GCM open, 16 KB | **1.60 µs** ✓ | 2.97 µs | 3.03 µs | 1.61 µs | 2.94 µs | 4.79 µs | 48.79 µs |
| AES-256-GCM seal, 32 B | **49 ns** ✓ | 87 ns | 140 ns | 67 ns | 82 ns | 117 ns | 471 ns |
| AES-256-GCM seal, 1350 B | **208 ns** ✓ | 339 ns | 376 ns | 241 ns | 369 ns | 563 ns | 7.23 µs |
| AES-256-GCM seal, 16 KB | **1.73 µs** ✓ | 3.05 µs | 3.14 µs | 1.77 µs | 3.27 µs | 5.53 µs | 83.21 µs |
| AES-256-GCM open, 32 B | **42 ns** ✓ | 90 ns | 137 ns | 69 ns | 77 ns | 123 ns | 495 ns |
| AES-256-GCM open, 1350 B | **194 ns** ✓ | 368 ns | 390 ns | 224 ns | 386 ns | 567 ns | 7.37 µs |
| AES-256-GCM open, 16 KB | **1.77 µs** ✓ | 3.32 µs | 3.27 µs | 1.78 µs | 3.43 µs | 5.43 µs | 86.78 µs |
| ChaCha20-Poly1305 seal, 32 B | **122 ns** ◐ | 128 ns | 276 ns | 127 ns | 232 ns | 1.30 µs | 237 ns ✓ |
| ChaCha20-Poly1305 seal, 1350 B | **569 ns** ◐ | 575 ns | 797 ns | 573 ns | 1.16 µs | 2.11 µs | 2.56 µs ✓ |
| ChaCha20-Poly1305 seal, 16 KB | 4.94 µs ◐ | 4.94 µs | 5.48 µs | **4.92 µs** | 10.66 µs | 10.35 µs | 28.03 µs ✓ |
| X25519 | 25.63 µs ✓ | 25.97 µs ◐ | 51.66 µs | 48.22 µs | **25.51 µs** ◐ | 52.74 µs | 66.66 µs ✓ |
| P-256 ECDH | **39.48 µs** ✓ | 44.85 µs | 74.31 µs | 45.28 µs | 45.07 µs | 282.88 µs | 264.86 µs ✓ |
| P-384 ECDH | **132.96 µs** ✓ | 157.14 µs | 492.64 µs | 604.35 µs | 222.03 µs | 847.74 µs | - |
| P-521 ECDH | **236.21 µs** | 253.12 µs | 421.00 µs | - | - | 600.15 µs | - |
| ML-KEM-768 key generation | **7.49 µs** ✓ | 9.83 µs | 27.96 µs | - | 9.24 µs | 62.48 µs | 18.61 µs |
| ML-KEM-768 encapsulate | **6.22 µs** ✓ | 10.13 µs | 29.38 µs | - | 11.07 µs | 72.71 µs | 16.37 µs |
| ML-KEM-768 decapsulate | **6.33 µs** ✓ | 12.26 µs | 24.36 µs | - | 7.94 µs | 94.86 µs | 17.26 µs |
| ML-KEM-1024 key generation | **12.80 µs** ✓ | 13.88 µs | - | - | - | - | 25.85 µs |
| ML-KEM-1024 encapsulate | **12.83 µs** ? | 14.46 µs | - | - | - | - | 22.59 µs |
| ML-KEM-1024 decapsulate | **8.35 µs** ✓ | 17.22 µs | - | - | - | - | 26.74 µs |
| ML-KEM-512 key generation | **5.37 µs** ✓ | 6.23 µs | - | - | - | - | 14.09 µs |
| ML-KEM-512 encapsulate | **5.84 µs** ? | 6.63 µs | - | - | - | - | 12.52 µs |
| ML-KEM-512 decapsulate | **5.18 µs** ✓ | 8.07 µs | - | - | - | - | 12.80 µs |
| Ed25519 sign | **6.21 µs** ✓ | 6.51 µs ◐ | 25.06 µs | 18.54 µs | 6.27 µs ◐ | 14.33 µs | 44.09 µs ✓ |
| Ed25519 verify | **19.20 µs** | 29.24 µs ◐ | 84.23 µs | 37.53 µs | 26.97 µs ◐ | 27.25 µs | 58.11 µs ✓ |
| P-256 ECDSA sign | **9.26 µs** ✓ | 13.11 µs | 18.04 µs | 13.95 µs | 11.25 µs | 70.58 µs | 268.54 µs ✓ |
| P-256 ECDSA verify | **33.45 µs** ✓ | 41.35 µs | - | 42.13 µs | 43.31 µs | 232.93 µs | 568.06 µs ✓ |
| P-256 ECDSA verify, DER signature | **33.47 µs** ✓ | 40.94 µs | 61.48 µs | 42.12 µs | - | 233.75 µs | - |
| P-384 ECDSA sign | **27.71 µs** ✓ | 70.19 µs | 164.40 µs | 330.19 µs | 123.65 µs | 197.00 µs | - |
| P-384 ECDSA verify | **121.97 µs** ✓ | 164.13 µs | - | 591.93 µs | 220.37 µs | 717.01 µs | - |
| P-384 ECDSA verify, DER signature | **121.99 µs** ✓ | 163.04 µs | 402.51 µs | 596.64 µs | - | 717.04 µs | - |
| P-521 ECDSA sign | **58.72 µs** | 134.98 µs | 201.49 µs | - | - | 146.50 µs | - |
| P-521 ECDSA verify | **204.63 µs** | 278.19 µs | - | - | - | 474.85 µs | - |
| P-521 ECDSA verify, DER signature | **206.06 µs** | 277.72 µs | 410.20 µs | - | - | 475.78 µs | - |
| RSA-2048 PSS sign | **425.37 µs** | 460.07 µs | 466.15 µs | 457.17 µs | 439.99 µs | 1.90 ms | 5.25 ms ✓ |
| RSA-2048 PSS verify | **12.14 µs** | 15.21 µs | 23.50 µs | 17.30 µs | 19.36 µs | 59.84 µs | 314.63 µs ✓ |
| RSA-2048 PKCS#1 sign | **425.31 µs** | 460.47 µs | 462.97 µs | 455.79 µs | 440.02 µs | 1.89 ms | - |
| RSA-2048 PKCS#1 verify | **11.81 µs** | 14.69 µs | 22.43 µs | 16.81 µs | 18.82 µs | 50.97 µs | - |
| P-256 ECDSA key load, PKCS#8 | **6.10 µs** ✓ | 8.41 µs | 37.82 µs | 9.42 µs | - | 127.92 µs | - |
| P-256 ECDSA key load, SEC 1 | **6.04 µs** ✓ | 8.30 µs | 10.11 µs | - | - | 127.71 µs | - |
| P-384 ECDSA key load, PKCS#8 | **20.97 µs** ✓ | 43.92 µs | 172.40 µs | 303.23 µs | - | 364.16 µs | - |
| P-384 ECDSA key load, SEC 1 | **20.96 µs** ✓ | 43.89 µs | 117.87 µs | - | - | 364.33 µs | - |
| ML-DSA-44 key generation | **18.04 µs** ✓ | 21.12 µs | 81.85 µs | - | - | 172.92 µs | 26.45 µs |
| ML-DSA-44 sign | **39.77 µs** ✓ | 66.63 µs | 473.09 µs | - | - | 442.16 µs | 74.41 µs |
| ML-DSA-44 verify | **5.57 µs** ✓ | 19.77 µs | 92.82 µs | - | - | 79.15 µs | 30.26 µs |
| ML-DSA-44 load and verify | **17.00 µs** ✓ | 19.89 µs | 97.44 µs | - | - | 130.39 µs | 30.83 µs |
| ML-DSA-65 key generation | **30.32 µs** ✓ | 35.90 µs | 142.09 µs | - | - | 274.21 µs | 48.15 µs |
| ML-DSA-65 sign | **58.88 µs** ✓ | 99.10 µs | 646.19 µs | - | - | 931.82 µs | 119.15 µs |
| ML-DSA-65 verify | **6.54 µs** ✓ | 32.26 µs | 142.83 µs | - | - | 112.22 µs | 51.29 µs |
| ML-DSA-65 load and verify | **27.55 µs** ✓ | 32.37 µs | 149.11 µs | - | - | 199.53 µs | 51.42 µs |
| ML-DSA-87 key generation | **47.40 µs** ✓ | 55.88 µs | 202.17 µs | - | - | 423.66 µs | 77.91 µs |
| ML-DSA-87 sign | **61.56 µs** ✓ | 125.88 µs | 760.85 µs | - | - | 1.01 ms | 157.74 µs |
| ML-DSA-87 verify | **8.83 µs** ✓ | 50.64 µs | 224.12 µs | - | - | 165.96 µs | 86.01 µs |
| ML-DSA-87 load and verify | **43.33 µs** ✓ | 50.90 µs | 229.11 µs | - | - | 308.31 µs | 83.06 µs |
| SLH-DSA-SHA2-128s key generation | **8.24 ms** ✓ | - | 29.88 ms | - | - | 17.98 ms | - |
| SLH-DSA-SHA2-128s sign | **62.95 ms** ✓ | - | 230.03 ms | - | - | 136.85 ms | - |
| SLH-DSA-SHA2-128s verify | **63.54 µs** ✓ | - | 224.50 µs | - | - | 136.96 µs | - |
| SLH-DSA-SHA2-128f key generation | **132.05 µs** ✓ | - | 478.05 µs | - | - | 290.07 µs | - |
| SLH-DSA-SHA2-128f sign | **3.05 ms** ✓ | - | 11.16 ms | - | - | 6.59 ms | - |
| SLH-DSA-SHA2-128f verify | **193.71 µs** ✓ | - | 663.84 µs | - | - | 399.96 µs | - |
| SLH-DSA-SHAKE-128f key generation | **486.71 µs** ✓ | - | 1.24 ms | - | - | 2.89 ms | - |
| SLH-DSA-SHAKE-128f sign | **11.42 ms** ✓ | - | 29.06 ms | - | - | 67.15 ms | - |
| SLH-DSA-SHAKE-128f verify | **774.72 µs** ✓ | - | 1.71 ms | - | - | 4.16 ms | - |
| SHA-256, 64 B | **63 ns** ✓ | 103 ns | 251 ns | 89 ns | 69 ns | 73 ns | 364 ns ✓ |
| SHA-256, 1350 B | **617 ns** ✓ | 667 ns | 820 ns | 659 ns | 633 ns | 645 ns | 3.86 µs ✓ |
| SHA-256, 16 KB | **7.22 µs** ✓ | 7.26 µs | 7.43 µs | 7.28 µs | 7.23 µs | 7.24 µs | 45.02 µs ✓ |
| SHA-512, 64 B | **144 ns** ✓ | 231 ns | 343 ns | 216 ns | 200 ns | 202 ns | 253 ns ✓ |
| SHA-512, 1350 B | **1.32 µs** ✓ | 1.91 µs | 1.55 µs | 1.90 µs | 1.89 µs | 1.93 µs | 2.63 µs ✓ |
| SHA-512, 16 KB | **15.13 µs** ✓ | 21.74 µs | 15.67 µs | 21.80 µs | 21.69 µs | 22.20 µs | 30.32 µs ✓ |
| HMAC-SHA256, 64 B | **148 ns** ✓ | 296 ns | 2.71 µs | 233 ns | 192 ns | 195 ns | 893 ns ✓ |
| HMAC-SHA256, 1350 B | **712 ns** ✓ | 855 ns | 3.26 µs | 822 ns | 758 ns | 758 ns | 4.40 µs ✓ |
| HMAC-SHA384, 64 B | **540 ns** ✓ | 847 ns | 3.19 µs | 789 ns | 764 ns | 780 ns | 1.00 µs |
| HMAC-SHA384, 1350 B | **1.72 µs** ✓ | 2.53 µs | 4.43 µs | 2.48 µs | 2.46 µs | 2.49 µs | 3.32 µs |
| HMAC-SHA512, 64 B | **536 ns** ✓ | 847 ns | 3.18 µs | 789 ns | 755 ns | 777 ns | 979 ns |
| HMAC-SHA512, 1350 B | **1.72 µs** ✓ | 2.54 µs | 4.41 µs | 2.48 µs | 2.44 µs | 2.48 µs | 3.35 µs |
| HKDF-SHA256 extract and expand | **279 ns** ✓ | 401 ns | 2.93 µs | 432 ns | - | 372 ns | 1.46 µs ✓ |
| HKDF-SHA256 expand | **95 ns** ✓ | 197 ns | 2.19 µs | 152 ns | - | 113 ns | 754 ns ✓ |
| HKDF-SHA384 extract and expand | **1.12 µs** ✓ | 1.60 µs | 4.01 µs | 1.61 µs | - | 1.55 µs | 2.00 µs |
| HKDF-SHA384 expand | **313 ns** ✓ | 798 ns | 2.70 µs | 437 ns | - | 403 ns | 1.01 µs |
| HKDF-SHA512 extract and expand | **1.11 µs** ✓ | 1.59 µs | 3.96 µs | 1.61 µs | - | 1.55 µs | 1.99 µs |
| HKDF-SHA512 expand | **296 ns** ✓ | 788 ns | 2.68 µs | 439 ns | - | 404 ns | 1.01 µs |
| HPKE X25519 sender setup | **27.16 µs** | 29.21 µs | - | - | - | 68.55 µs | 78.86 µs |
| HPKE X25519 recipient setup | **21.23 µs** | 28.86 µs | - | - | - | 56.44 µs | 74.79 µs |
| HPKE AES-128-GCM seal, 1350 B | **206 ns** | 469 ns | - | - | - | 508 ns | 4.83 µs |
| HPKE AES-128-GCM open, 1350 B | **236 ns** | 535 ns | - | - | - | 557 ns | 4.44 µs |
| AES-128 header protection | **6 ns** ✓ | 7 ns | - | 8 ns | - | - | - |
| AES-256 header protection | **6 ns** ✓ | 10 ns | - | 11 ns | - | - | - |
| ChaCha20 header protection | **81 ns** ✓ | 89 ns | - | 84 ns | - | - | - |
| full handshake, X25519MLKEM768 | **224.39 µs** | 329.55 µs | 700.14 µs | - | 278.25 µs | - | - |
| full handshake, X25519 | **194.92 µs** | 282.71 µs | 591.92 µs | 309.96 µs | 229.75 µs | - | - |
| full handshake, P-256 | **223.55 µs** | 320.51 µs | 649.15 µs | 304.74 µs | 271.74 µs | - | - |
| full handshake, Ed25519 certificate | **157.59 µs** | 232.57 µs | 664.02 µs | 298.92 µs | 179.58 µs | - | - |
| full handshake, RSA-2048 certificate | **556.12 µs** | 662.54 µs | 940.63 µs | 684.86 µs | 594.26 µs | - | - |
| resumed handshake, X25519 | **78.94 µs** | 140.87 µs | 388.11 µs | 165.82 µs | 81.96 µs | - | - |
| 1 MB transfer, AES-128-GCM | **282.26 µs** | 455.86 µs | 498.20 µs | 284.89 µs | 449.94 µs | - | - |
| 1 MB transfer, AES-256-GCM | **305.57 µs** | 483.53 µs | 525.49 µs | 306.13 µs | 506.67 µs | - | - |
| 1 MB transfer, ChaCha20-Poly1305 | 725.62 µs | 729.41 µs | 844.84 µs | **725.23 µs** | 1.47 ms | - | - |
| one record, AES-128-GCM, 64 B | **292 ns** | 409 ns | 940 ns | 359 ns | 407 ns | - | - |
| one record, AES-128-GCM, 256 B | **334 ns** | 502 ns | 1.03 µs | 401 ns | 437 ns | - | - |
| one record, AES-128-GCM, 1 KB | **542 ns** | 811 ns | 1.39 µs | 591 ns | 755 ns | - | - |
| one record, ChaCha20-Poly1305, 64 B | **435 ns** | 465 ns | 1.34 µs | 450 ns | 708 ns | - | - |
| one record, ChaCha20-Poly1305, 256 B | **564 ns** | 614 ns | 1.55 µs | 567 ns | 1.18 µs | - | - |
| one record, ChaCha20-Poly1305, 1 KB | **1.12 µs** | 1.17 µs | 2.01 µs | 1.13 µs | 2.29 µs | - | - |
| XChaCha20-Poly1305 seal, 32 B | **243 ns** ◐ | 273 ns | - | - | 360 ns | 1.43 µs | 356 ns ◐ |
| XChaCha20-Poly1305 seal, 1350 B | **692 ns** ◐ | 720 ns | - | - | 1.29 µs | 2.24 µs | 2.63 µs ◐ |
| XChaCha20-Poly1305 seal, 16 KB | **5.02 µs** ◐ | 5.08 µs | - | - | 10.79 µs | 10.73 µs | 28.05 µs ◐ |
| SHA3-256, 64 B | **254 ns** ✓ | 294 ns | 446 ns | - | - | 296 ns | 295 ns |
| SHA3-256, 1350 B | **2.26 µs** ✓ | 2.28 µs | 2.45 µs | - | - | 2.81 µs | 2.77 µs |
| SHA3-256, 16 KB | **26.71 µs** ✓ | 26.76 µs | 27.60 µs | - | - | 33.70 µs | 33.30 µs |
| SHA3-512, 64 B | **249 ns** ✓ | 302 ns | 447 ns | - | - | 295 ns | 292 ns |
| SHA3-512, 1350 B | **4.21 µs** ✓ | 4.27 µs | 4.30 µs | - | - | 5.26 µs | 5.00 µs |
| SHA3-512, 16 KB | 49.92 µs ✓ | 50.23 µs | **48.86 µs** | - | - | 62.66 µs | 59.60 µs |
| X-Wing key generation | **13.56 µs** ✓ | - | - | - | - | 76.40 µs | 52.23 µs |
| X-Wing encapsulate | **32.07 µs** ✓ | - | - | - | - | 126.40 µs | 86.76 µs |
| X-Wing decapsulate | **26.17 µs** ✓ | - | - | - | - | 207.16 µs | 102.94 µs |
| Blind RSA-2048 blind | **58.40 µs** | - | - | - | - | 436.51 µs | - |
| Blind RSA-2048 sign | **432.73 µs** | - | - | - | - | 1.90 ms | - |
| Blind RSA-2048 finalize | **12.12 µs** | - | - | - | - | 59.42 µs | - |
| Blind RSA-2048 verify | **11.72 µs** | - | - | - | - | 52.75 µs | - |
| OPRF ristretto255 blind | 38.37 µs | - | - | - | - | **37.33 µs** | - |
| OPRF ristretto255 evaluate | **25.92 µs** | - | - | - | - | 30.90 µs | - |
| OPRF ristretto255 finalize | **28.53 µs** | - | - | - | - | 43.24 µs | - |
| VOPRF P-384 blind | **140.93 µs** ✓ | - | - | - | - | 782.56 µs | - |
| VOPRF P-384 evaluate | **503.92 µs** ✓ | - | - | - | - | 3.40 ms | - |
| VOPRF P-384 finalize | **665.21 µs** ✓ | - | - | - | - | 4.80 ms | - |
| ECVRF edwards25519 prove | **80.46 µs** | - | - | - | - | 111.42 µs | - |
| ECVRF edwards25519 verify | **68.85 µs** | - | - | - | - | 116.10 µs | - |
| ECVRF P-256 prove | **91.10 µs** ✓ | - | - | - | - | 585.42 µs | - |
| ECVRF P-256 verify | **98.09 µs** ✓ | - | - | - | - | 756.64 µs | - |
| SPAKE2+ P-256 prover share | **24.39 µs** | - | - | - | - | 434.31 µs | - |
| SPAKE2+ P-256 verifier share and confirmation | **113.11 µs** | - | - | - | - | 1.09 ms | - |
| SPAKE2+ P-256 prover confirmation and key | **88.95 µs** | - | - | - | - | 655.95 µs | - |
| SPAKE2+ P-256 verifier key | **64 ns** | - | - | - | - | 90 ns | - |
| Argon2id 16 MiB t=1 p=1 | **3.43 ms** | - | 6.57 ms | - | - | 4.90 ms | - |
| Argon2id 64 MiB t=3 p=4 | **94.66 ms** | - | 140.53 ms | - | - | 120.69 ms | - |

</details>

<details>
<summary>Intel Core Ultra 7 270K Plus · all operations</summary>

| Operation | rind | aws-lc-rs | OpenSSL | ring | graviola | RustCrypto + dalek | libcrux |
|---|---:|---:|---:|---:|---:|---:|---:|
| AES-128-GCM seal, 32 B | **19 ns** ✓ | 39 ns | 58 ns | 42 ns | 43 ns | 74 ns | 177 ns |
| AES-128-GCM seal, 1350 B | **92 ns** ✓ | 153 ns | 160 ns | 120 ns | 224 ns | 276 ns | 1.98 µs |
| AES-128-GCM seal, 16 KB | **777 ns** ✓ | 1.33 µs | 1.35 µs | 798 ns | 2.05 µs | 2.49 µs | 22.61 µs |
| AES-128-GCM open, 32 B | **15 ns** ✓ | 37 ns | 60 ns | 45 ns | 37 ns | 79 ns | 161 ns |
| AES-128-GCM open, 1350 B | **90 ns** ✓ | 149 ns | 160 ns | 115 ns | 177 ns | 287 ns | 2.00 µs |
| AES-128-GCM open, 16 KB | **809 ns** ✓ | 1.33 µs | 1.31 µs | 828 ns | 1.43 µs | 2.55 µs | 22.39 µs |
| AES-256-GCM seal, 32 B | **20 ns** ✓ | 41 ns | 70 ns | 45 ns | 45 ns | 80 ns | 219 ns |
| AES-256-GCM seal, 1350 B | **106 ns** ✓ | 177 ns | 185 ns | 134 ns | 261 ns | 317 ns | 2.87 µs |
| AES-256-GCM seal, 16 KB | **937 ns** ✓ | 1.59 µs | 1.61 µs | 959 ns | 2.47 µs | 2.91 µs | 32.70 µs |
| AES-256-GCM open, 32 B | **16 ns** ✓ | 38 ns | 62 ns | 49 ns | 39 ns | 84 ns | 218 ns |
| AES-256-GCM open, 1350 B | **98 ns** ✓ | 174 ns | 191 ns | 124 ns | 205 ns | 323 ns | 2.87 µs |
| AES-256-GCM open, 16 KB | **917 ns** ✓ | 1.59 µs | 1.62 µs | 940 ns | 1.75 µs | 2.98 µs | 32.60 µs |
| ChaCha20-Poly1305 seal, 32 B | **98 ns** ◐ | 105 ns | 178 ns | 102 ns | 181 ns | 1.08 µs | 158 ns ✓ |
| ChaCha20-Poly1305 seal, 1350 B | 451 ns ◐ | 453 ns | 596 ns | **447 ns** | 909 ns | 1.69 µs | 1.77 µs ✓ |
| ChaCha20-Poly1305 seal, 16 KB | **4.10 µs** ◐ | 4.19 µs | 4.43 µs | 4.19 µs | 15.98 µs | 8.13 µs | 19.60 µs ✓ |
| X25519 | **16.44 µs** | 19.73 µs ◐ | 34.15 µs | 35.70 µs | 18.46 µs ◐ | 35.52 µs | 43.26 µs ✓ |
| P-256 ECDH | **27.99 µs** ✓ | 32.61 µs | 53.29 µs | 34.32 µs | 33.89 µs | 126.46 µs | 171.51 µs ✓ |
| P-384 ECDH | **94.17 µs** ✓ | 111.48 µs | 265.90 µs | 371.15 µs | 171.17 µs | 431.92 µs | - |
| P-521 ECDH | **161.13 µs** | 171.97 µs | 278.21 µs | - | - | 399.64 µs | - |
| ML-KEM-768 key generation | **5.83 µs** ✓ | 8.38 µs | 20.06 µs | - | 7.54 µs | 40.80 µs | 15.14 µs |
| ML-KEM-768 encapsulate | **4.47 µs** ✓ | 8.86 µs | 19.16 µs | - | 9.13 µs | 42.20 µs | 13.12 µs |
| ML-KEM-768 decapsulate | **4.62 µs** ✓ | 9.10 µs | 16.20 µs | - | 6.67 µs | 54.96 µs | 13.67 µs |
| ML-KEM-1024 key generation | **9.77 µs** ✓ | 11.33 µs | - | - | - | - | 19.90 µs |
| ML-KEM-1024 encapsulate | **9.76 µs** ? | 12.06 µs | - | - | - | - | 17.68 µs |
| ML-KEM-1024 decapsulate | **6.15 µs** ✓ | 12.66 µs | - | - | - | - | 19.04 µs |
| ML-KEM-512 key generation | **3.92 µs** ✓ | 5.81 µs | - | - | - | - | 11.64 µs |
| ML-KEM-512 encapsulate | **4.35 µs** ? | 6.31 µs | - | - | - | - | 9.89 µs |
| ML-KEM-512 decapsulate | **3.74 µs** ✓ | 6.04 µs | - | - | - | - | 10.21 µs |
| Ed25519 sign | **4.31 µs** ✓ | 4.58 µs ◐ | 13.79 µs | 13.32 µs | 4.40 µs ◐ | 9.43 µs | 29.10 µs ✓ |
| Ed25519 verify | **13.80 µs** ✓ | 21.89 µs ◐ | 45.51 µs | 26.47 µs | 19.46 µs ◐ | 22.09 µs | 43.16 µs ✓ |
| P-256 ECDSA sign | **6.62 µs** ✓ | 12.58 µs | 14.49 µs | 12.36 µs | 9.17 µs | 31.50 µs | 113.63 µs ✓ |
| P-256 ECDSA verify | **24.40 µs** ✓ | 30.75 µs | - | 33.72 µs | 32.95 µs | 105.25 µs | 270.55 µs ✓ |
| P-256 ECDSA verify, DER signature | **24.41 µs** ✓ | 30.11 µs | 46.37 µs | 33.71 µs | - | 105.36 µs | - |
| P-384 ECDSA sign | **19.72 µs** ✓ | 47.17 µs | 91.81 µs | 201.51 µs | 93.08 µs | 99.50 µs | - |
| P-384 ECDSA verify | **89.29 µs** ✓ | 116.94 µs | - | 361.18 µs | 168.84 µs | 368.23 µs | - |
| P-384 ECDSA verify, DER signature | **89.31 µs** ✓ | 117.02 µs | 219.92 µs | 361.55 µs | - | 366.73 µs | - |
| P-521 ECDSA sign | **42.23 µs** | 90.25 µs | 130.52 µs | - | - | 88.24 µs | - |
| P-521 ECDSA verify | **146.58 µs** | 187.49 µs | - | - | - | 325.25 µs | - |
| P-521 ECDSA verify, DER signature | **146.34 µs** | 190.64 µs | 267.46 µs | - | - | 326.51 µs | - |
| RSA-2048 PSS sign | 349.60 µs | 347.88 µs | 420.38 µs | **344.19 µs** | 348.61 µs | 1.04 ms | 3.84 ms ✓ |
| RSA-2048 PSS verify | **8.94 µs** | 11.44 µs | 16.55 µs | 13.35 µs | 14.54 µs | 34.40 µs | 267.87 µs ✓ |
| RSA-2048 PKCS#1 sign | 348.10 µs | 347.05 µs | 382.88 µs | **342.83 µs** | 342.91 µs | 1.04 ms | - |
| RSA-2048 PKCS#1 verify | **8.66 µs** | 10.96 µs | 15.85 µs | 12.79 µs | 14.17 µs | 28.05 µs | - |
| P-256 ECDSA key load, PKCS#8 | **4.54 µs** ✓ | 5.83 µs | 22.29 µs | 6.93 µs | - | 56.61 µs | - |
| P-256 ECDSA key load, SEC 1 | **4.49 µs** ✓ | 5.77 µs | 6.61 µs | - | - | 57.03 µs | - |
| P-384 ECDSA key load, PKCS#8 | **14.76 µs** ✓ | 28.90 µs | 93.82 µs | 186.70 µs | - | 182.62 µs | - |
| P-384 ECDSA key load, SEC 1 | **14.71 µs** ✓ | 28.91 µs | 64.63 µs | - | - | 182.91 µs | - |
| ML-DSA-44 key generation | **13.19 µs** ✓ | 16.92 µs | 52.95 µs | - | - | 91.39 µs | 22.70 µs |
| ML-DSA-44 sign | **28.16 µs** ✓ | 49.45 µs | 304.28 µs | - | - | 258.05 µs | 58.98 µs |
| ML-DSA-44 verify | **3.91 µs** ✓ | 15.03 µs | 60.86 µs | - | - | 39.15 µs | 24.29 µs |
| ML-DSA-44 load and verify | **12.32 µs** ✓ | 15.16 µs | 63.57 µs | - | - | 69.12 µs | 24.29 µs |
| ML-DSA-65 key generation | **22.90 µs** ✓ | 28.14 µs | 96.26 µs | - | - | 148.68 µs | 41.82 µs |
| ML-DSA-65 sign | **42.67 µs** ✓ | 75.02 µs | 440.63 µs | - | - | 442.85 µs | 93.66 µs |
| ML-DSA-65 verify | **4.70 µs** ✓ | 24.95 µs | 91.72 µs | - | - | 53.80 µs | 41.49 µs |
| ML-DSA-65 load and verify | **20.29 µs** ✓ | 25.01 µs | 96.71 µs | - | - | 104.10 µs | 41.42 µs |
| ML-DSA-87 key generation | **35.60 µs** ✓ | 43.09 µs | 130.23 µs | - | - | 227.57 µs | 67.25 µs |
| ML-DSA-87 sign | **44.97 µs** ✓ | 94.09 µs | 548.59 µs | - | - | 520.88 µs | 124.39 µs |
| ML-DSA-87 verify | **6.25 µs** ✓ | 39.15 µs | 143.73 µs | - | - | 78.18 µs | 68.48 µs |
| ML-DSA-87 load and verify | **32.52 µs** ✓ | 39.33 µs | 148.25 µs | - | - | 161.67 µs | 68.89 µs |
| SLH-DSA-SHA2-128s key generation | **4.68 ms** ✓ | - | 18.30 ms | - | - | 12.58 ms | - |
| SLH-DSA-SHA2-128s sign | **37.23 ms** ✓ | - | 138.43 ms | - | - | 98.06 ms | - |
| SLH-DSA-SHA2-128s verify | **44.88 µs** ✓ | - | 146.39 µs | - | - | 103.77 µs | - |
| SLH-DSA-SHA2-128f key generation | **73.19 µs** ✓ | - | 319.32 µs | - | - | 200.57 µs | - |
| SLH-DSA-SHA2-128f sign | **1.72 ms** ✓ | - | 6.68 ms | - | - | 4.74 ms | - |
| SLH-DSA-SHA2-128f verify | **116.88 µs** ✓ | - | 404.98 µs | - | - | 306.99 µs | - |
| SLH-DSA-SHAKE-128f key generation | **280.65 µs** ✓ | - | 839.82 µs | - | - | 1.73 ms | - |
| SLH-DSA-SHAKE-128f sign | **6.60 ms** ✓ | - | 19.79 ms | - | - | 40.75 ms | - |
| SLH-DSA-SHAKE-128f verify | **484.33 µs** ✓ | - | 1.26 ms | - | - | 2.36 ms | - |
| SHA-256, 64 B | **26 ns** ✓ | 67 ns | 159 ns | 60 ns | 40 ns | 40 ns | 211 ns ✓ |
| SHA-256, 1350 B | **275 ns** ✓ | 312 ns | 416 ns | 305 ns | 297 ns | 297 ns | 2.30 µs ✓ |
| SHA-256, 16 KB | **3.24 µs** ✓ | 3.28 µs | 3.40 µs | 3.28 µs | 3.26 µs | 3.27 µs | 26.58 µs ✓ |
| SHA-512, 64 B | **113 ns** ✓ | 138 ns ✓ | 231 ns | 146 ns | 152 ns | 123 ns | 156 ns ✓ |
| SHA-512, 1350 B | **1.08 µs** ✓ | 1.27 µs ✓ | 1.19 µs | 1.26 µs | 1.51 µs | 1.20 µs | 1.69 µs ✓ |
| SHA-512, 16 KB | **12.38 µs** ✓ | 14.33 µs ✓ | 12.54 µs | 14.32 µs | 17.82 µs | 13.76 µs | 20.46 µs ✓ |
| HMAC-SHA256, 64 B | **75 ns** ✓ | 182 ns | 1.58 µs | 146 ns | 113 ns | 130 ns | 591 ns ✓ |
| HMAC-SHA256, 1350 B | **329 ns** ✓ | 441 ns | 1.83 µs | 401 ns | 367 ns | 386 ns | 2.86 µs ✓ |
| HMAC-SHA384, 64 B | **424 ns** ✓ | 543 ns | 1.92 µs | 544 ns | 572 ns | 465 ns | 608 ns |
| HMAC-SHA384, 1350 B | **1.40 µs** ✓ | 1.68 µs | 2.91 µs | 1.66 µs | 1.95 µs | 1.54 µs | 2.09 µs |
| HMAC-SHA512, 64 B | **416 ns** ✓ | 543 ns | 1.90 µs | 538 ns | 566 ns | 467 ns | 630 ns |
| HMAC-SHA512, 1350 B | **1.39 µs** ✓ | 1.66 µs | 2.85 µs | 1.66 µs | 1.93 µs | 1.54 µs | 2.16 µs |
| HKDF-SHA256 extract and expand | **162 ns** ✓ | 291 ns | 1.77 µs | 310 ns | - | 235 ns | 986 ns ✓ |
| HKDF-SHA256 expand | **45 ns** ✓ | 127 ns | 1.28 µs | 123 ns | - | 87 ns | 480 ns ✓ |
| HKDF-SHA384 extract and expand | **890 ns** ✓ | 1.04 µs | 2.49 µs | 1.08 µs | - | 929 ns | 1.29 µs |
| HKDF-SHA384 expand | **245 ns** ✓ | 504 ns | 1.63 µs | 302 ns | - | 249 ns | 645 ns |
| HKDF-SHA512 extract and expand | **870 ns** ✓ | 1.04 µs | 2.46 µs | 1.08 µs | - | 934 ns | 1.30 µs |
| HKDF-SHA512 expand | **235 ns** ✓ | 504 ns | 1.62 µs | 297 ns | - | 247 ns | 650 ns |
| HPKE X25519 sender setup | **17.59 µs** | 21.65 µs | - | - | - | 45.17 µs | 50.59 µs |
| HPKE X25519 recipient setup | **13.30 µs** | 20.16 µs | - | - | - | 35.98 µs | 47.86 µs |
| HPKE AES-128-GCM seal, 1350 B | **103 ns** | 240 ns | - | - | - | 309 ns | 2.04 µs |
| HPKE AES-128-GCM open, 1350 B | **149 ns** | 290 ns | - | - | - | 334 ns | 2.14 µs |
| AES-128 header protection | **2 ns** ✓ | 4 ns | - | 4 ns | - | - | - |
| AES-256 header protection | **2 ns** ✓ | 4 ns | - | 6 ns | - | - | - |
| ChaCha20 header protection | **60 ns** ✓ | 69 ns | - | 62 ns | - | - | - |
| full handshake, X25519MLKEM768 | **151.94 µs** | 252.24 µs | 457.58 µs | - | 194.32 µs | - | - |
| full handshake, X25519 | **134.23 µs** | 208.97 µs | 374.96 µs | 226.35 µs | 166.22 µs | - | - |
| full handshake, P-256 | **155.95 µs** | 235.32 µs | 409.33 µs | 223.83 µs | 196.73 µs | - | - |
| full handshake, Ed25519 certificate | **105.35 µs** | 172.89 µs | 379.55 µs | 206.47 µs | 126.46 µs | - | - |
| full handshake, RSA-2048 certificate | **429.99 µs** | 488.06 µs | 678.73 µs | 500.79 µs | 446.40 µs | - | - |
| resumed handshake, X25519 | **49.80 µs** | 105.14 µs | 235.40 µs | 113.03 µs | 55.47 µs | - | - |
| 1 MB transfer, AES-128-GCM | 184.31 µs | 232.07 µs | 254.17 µs | **171.29 µs** | 290.53 µs | - | - |
| 1 MB transfer, AES-256-GCM | **186.13 µs** | 266.67 µs | 286.52 µs | 188.18 µs | 335.87 µs | - | - |
| 1 MB transfer, ChaCha20-Poly1305 | 590.33 µs | 593.84 µs | 652.42 µs | **589.53 µs** | 1.17 ms | - | - |
| one record, AES-128-GCM, 64 B | **162 ns** | 216 ns | 504 ns | 215 ns | 241 ns | - | - |
| one record, AES-128-GCM, 256 B | **198 ns** | 245 ns | 527 ns | 236 ns | 248 ns | - | - |
| one record, AES-128-GCM, 1 KB | **315 ns** | 399 ns | 687 ns | 359 ns | 436 ns | - | - |
| one record, ChaCha20-Poly1305, 64 B | **313 ns** | 327 ns | 796 ns | 316 ns | 523 ns | - | - |
| one record, ChaCha20-Poly1305, 256 B | **431 ns** | 446 ns | 967 ns | 437 ns | 881 ns | - | - |
| one record, ChaCha20-Poly1305, 1 KB | **849 ns** | 875 ns | 1.32 µs | 856 ns | 1.55 µs | - | - |
| XChaCha20-Poly1305 seal, 32 B | **186 ns** ◐ | 199 ns | - | - | 259 ns | 1.18 µs | 246 ns ◐ |
| XChaCha20-Poly1305 seal, 1350 B | **540 ns** ◐ | 549 ns | - | - | 990 ns | 1.79 µs | 1.85 µs ◐ |
| XChaCha20-Poly1305 seal, 16 KB | **4.18 µs** ◐ | 4.29 µs | - | - | 8.76 µs | 8.23 µs | 19.93 µs ◐ |
| SHA3-256, 64 B | 179 ns ✓ | 190 ns | 312 ns | - | - | 177 ns | **174 ns** |
| SHA3-256, 1350 B | **1.59 µs** ✓ | 1.60 µs | 1.75 µs | - | - | 1.63 µs | 1.64 µs |
| SHA3-256, 16 KB | 19.02 µs ✓ | **18.97 µs** | 19.76 µs | - | - | 19.56 µs | 19.69 µs |
| SHA3-512, 64 B | **175 ns** ✓ | 189 ns | 311 ns | - | - | 179 ns | 206 ns |
| SHA3-512, 1350 B | **2.93 µs** ✓ | 2.96 µs | 3.12 µs | - | - | 3.06 µs | 3.02 µs |
| SHA3-512, 16 KB | **34.95 µs** ✓ | 35.06 µs | 36.52 µs | - | - | 36.48 µs | 35.81 µs |
| X-Wing key generation | **10.11 µs** ✓ | - | - | - | - | 50.61 µs | 37.18 µs |
| X-Wing encapsulate | **21.39 µs** | - | - | - | - | 77.38 µs | 57.33 µs |
| X-Wing decapsulate | **17.32 µs** | - | - | - | - | 131.10 µs | 74.10 µs |
| Blind RSA-2048 blind | **41.11 µs** | - | - | - | - | 243.40 µs | - |
| Blind RSA-2048 sign | **347.71 µs** | - | - | - | - | 1.04 ms | - |
| Blind RSA-2048 finalize | **8.98 µs** | - | - | - | - | 34.06 µs | - |
| Blind RSA-2048 verify | **8.72 µs** | - | - | - | - | 29.47 µs | - |
| OPRF ristretto255 blind | **29.84 µs** ✓ | - | - | - | - | 30.90 µs | - |
| OPRF ristretto255 evaluate | **21.52 µs** ✓ | - | - | - | - | 26.07 µs | - |
| OPRF ristretto255 finalize | **22.64 µs** ✓ | - | - | - | - | 36.19 µs | - |
| VOPRF P-384 blind | **103.91 µs** ✓ | - | - | - | - | 402.10 µs | - |
| VOPRF P-384 evaluate | **370.14 µs** ✓ | - | - | - | - | 1.71 ms | - |
| VOPRF P-384 finalize | **507.24 µs** ✓ | - | - | - | - | 2.38 ms | - |
| ECVRF edwards25519 prove | **60.88 µs** ✓ | - | - | - | - | 83.71 µs | - |
| ECVRF edwards25519 verify | **50.49 µs** ✓ | - | - | - | - | 95.00 µs | - |
| ECVRF P-256 prove | **67.10 µs** ✓ | - | - | - | - | 267.01 µs | - |
| ECVRF P-256 verify | **73.58 µs** ✓ | - | - | - | - | 344.34 µs | - |
| SPAKE2+ P-256 prover share | **18.03 µs** | - | - | - | - | 195.30 µs | - |
| SPAKE2+ P-256 verifier share and confirmation | **81.35 µs** | - | - | - | - | 490.83 µs | - |
| SPAKE2+ P-256 prover confirmation and key | **62.95 µs** | - | - | - | - | 292.30 µs | - |
| SPAKE2+ P-256 verifier key | **37 ns** | - | - | - | - | 62 ns | - |
| Argon2id 16 MiB t=1 p=1 | **4.56 ms** | - | 9.48 ms | - | - | 5.82 ms | - |
| Argon2id 64 MiB t=3 p=4 | **95.88 ms** | - | 145.58 ms | - | - | 127.30 ms | - |

</details>

<details>
<summary>AMD Ryzen 9 9950X · all operations</summary>

| Operation | rind | aws-lc-rs | OpenSSL | ring | graviola | RustCrypto + dalek | libcrux |
|---|---:|---:|---:|---:|---:|---:|---:|
| AES-128-GCM seal, 32 B | **29 ns** ✓ | 56 ns | 67 ns | 49 ns | 55 ns | 114 ns | 215 ns |
| AES-128-GCM seal, 1350 B | **95 ns** ✓ | 123 ns | 131 ns | 160 ns | 150 ns | 448 ns | 2.58 µs |
| AES-128-GCM seal, 16 KB | **481 ns** ✓ | 559 ns | 590 ns | 1.14 µs | 789 ns | 3.89 µs | 28.97 µs |
| AES-128-GCM open, 32 B | **30 ns** ✓ | 57 ns | 67 ns | 68 ns | 54 ns | 113 ns | 260 ns |
| AES-128-GCM open, 1350 B | **90 ns** ✓ | 132 ns | 140 ns | 170 ns | 150 ns | 417 ns | 2.64 µs |
| AES-128-GCM open, 16 KB | **529 ns** ✓ | 659 ns | 651 ns | 1.21 µs | 752 ns | 3.63 µs | 29.15 µs |
| AES-256-GCM seal, 32 B | **32 ns** ✓ | 59 ns | 74 ns | 54 ns | 57 ns | 124 ns | 301 ns |
| AES-256-GCM seal, 1350 B | **114 ns** ✓ | 135 ns | 150 ns | 189 ns | 169 ns | 453 ns | 3.69 µs |
| AES-256-GCM seal, 16 KB | **560 ns** ✓ | 646 ns | 660 ns | 1.28 µs | 976 ns | 3.70 µs | 40.42 µs |
| AES-256-GCM open, 32 B | **32 ns** ✓ | 55 ns | 69 ns | 67 ns | 54 ns | 134 ns | 329 ns |
| AES-256-GCM open, 1350 B | **95 ns** ✓ | 138 ns | 147 ns | 180 ns | 156 ns | 463 ns | 3.62 µs |
| AES-256-GCM open, 16 KB | **622 ns** ✓ | 696 ns | 718 ns | 1.26 µs | 770 ns | 3.94 µs | 40.56 µs |
| ChaCha20-Poly1305 seal, 32 B | **144 ns** ◐ | 151 ns | 290 ns | 148 ns | 292 ns | 1.05 µs | 159 ns ✓ |
| ChaCha20-Poly1305 seal, 1350 B | **417 ns** ✓ | 526 ns | 657 ns | 518 ns | 1.19 µs | 1.98 µs | 1.68 µs ✓ |
| ChaCha20-Poly1305 seal, 16 KB | 2.87 µs ✓ | 4.77 µs | **2.73 µs** | 4.75 µs | 9.39 µs | 11.32 µs | 18.54 µs ✓ |
| X25519 | **12.08 µs** ✓ | 16.92 µs ◐ | 34.18 µs | 33.02 µs | 16.57 µs ◐ | 36.58 µs | 45.38 µs ✓ |
| P-256 ECDH | **24.58 µs** ✓ | 29.26 µs | 48.70 µs | 30.60 µs | 33.80 µs | 145.10 µs | 182.08 µs ✓ |
| P-384 ECDH | **90.81 µs** ✓ | 107.03 µs | 340.08 µs | 396.45 µs | 161.85 µs | 453.48 µs | - |
| P-521 ECDH | **172.08 µs** | 180.71 µs | 279.86 µs | - | - | 440.07 µs | - |
| ML-KEM-768 key generation | **4.88 µs** ? | 10.34 µs | 22.13 µs | - | 5.06 µs | 41.90 µs | 13.94 µs |
| ML-KEM-768 encapsulate | **4.10 µs** ? | 10.58 µs | 21.64 µs | - | 5.09 µs | 43.57 µs | 11.85 µs |
| ML-KEM-768 decapsulate | 4.63 µs ? | 12.68 µs | 18.21 µs | - | **4.39 µs** | 56.23 µs | 12.48 µs |
| ML-KEM-1024 key generation | **7.23 µs** ✓ | 16.31 µs | - | - | - | - | 19.70 µs |
| ML-KEM-1024 encapsulate | **7.14 µs** ? | 16.25 µs | - | - | - | - | 16.74 µs |
| ML-KEM-1024 decapsulate | **5.88 µs** ✓ | 18.32 µs | - | - | - | - | 17.60 µs |
| ML-KEM-512 key generation | **3.61 µs** ✓ | 5.81 µs | - | - | - | - | 10.63 µs |
| ML-KEM-512 encapsulate | **3.80 µs** ? | 6.43 µs | - | - | - | - | 9.25 µs |
| ML-KEM-512 decapsulate | **3.57 µs** ✓ | 7.85 µs | - | - | - | - | 9.65 µs |
| Ed25519 sign | **2.68 µs** ✓ | 4.30 µs ◐ | 15.95 µs | 13.82 µs | 4.31 µs ◐ | 10.54 µs | 34.48 µs ✓ |
| Ed25519 verify | **12.12 µs** ✓ | 19.35 µs ◐ | 48.90 µs | 25.95 µs | 17.57 µs ◐ | 22.32 µs | 42.81 µs ✓ |
| P-256 ECDSA sign | **6.47 µs** ✓ | 9.41 µs | 12.08 µs | 9.61 µs | 8.37 µs | 39.17 µs | 137.63 µs ✓ |
| P-256 ECDSA verify | **19.75 µs** ✓ | 28.11 µs | - | 29.05 µs | 32.87 µs | 114.01 µs | 333.97 µs ✓ |
| P-256 ECDSA verify, DER signature | **19.80 µs** ✓ | 27.72 µs | 40.98 µs | 29.02 µs | - | 114.66 µs | - |
| P-384 ECDSA sign | **18.40 µs** ✓ | 47.37 µs | 112.22 µs | 214.78 µs | 85.87 µs | 99.72 µs | - |
| P-384 ECDSA verify | **85.10 µs** ✓ | 110.22 µs | - | 405.62 µs | 156.58 µs | 417.35 µs | - |
| P-384 ECDSA verify, DER signature | **89.99 µs** ✓ | 115.61 µs | 289.57 µs | 408.90 µs | - | 416.46 µs | - |
| P-521 ECDSA sign | **45.25 µs** | 96.88 µs | 127.64 µs | - | - | 106.58 µs | - |
| P-521 ECDSA verify | **181.77 µs** | 205.50 µs | - | - | - | 360.77 µs | - |
| P-521 ECDSA verify, DER signature | **179.24 µs** | 203.51 µs | 280.12 µs | - | - | 359.88 µs | - |
| RSA-2048 PSS sign | **144.66 µs** | 165.38 µs | 167.19 µs | 344.09 µs | 313.01 µs | 1.21 ms | 3.95 ms ✓ |
| RSA-2048 PSS verify | **6.00 µs** | 11.26 µs | 16.69 µs | 13.06 µs | 13.70 µs | 39.22 µs | 264.20 µs ✓ |
| RSA-2048 PKCS#1 sign | **144.82 µs** | 167.03 µs | 166.07 µs | 337.79 µs | 332.59 µs | 1.21 ms | - |
| RSA-2048 PKCS#1 verify | **5.70 µs** | 10.77 µs | 16.06 µs | 12.46 µs | 13.26 µs | 32.50 µs | - |
| ML-DSA-65 key generation | **15.69 µs** ✓ | 30.74 µs | 108.57 µs | - | - | 170.25 µs | 36.07 µs |
| ML-DSA-65 sign | **36.85 µs** ✓ | 88.28 µs | 517.03 µs | - | - | 514.90 µs | 85.65 µs |
| ML-DSA-65 verify | **4.85 µs** ✓ | 27.59 µs | 112.02 µs | - | - | 67.92 µs | 39.60 µs |
| ML-DSA-65 load and verify | **14.15 µs** ✓ | 26.96 µs | 112.44 µs | - | - | 121.65 µs | 38.31 µs |
| SLH-DSA-SHA2-128s key generation | **6.87 ms** ✓ | - | 23.74 ms | - | - | 15.13 ms | - |
| SLH-DSA-SHA2-128s sign | **52.34 ms** ✓ | - | 179.56 ms | - | - | 115.57 ms | - |
| SLH-DSA-SHA2-128s verify | **65.11 µs** ✓ | - | 185.30 µs | - | - | 119.55 µs | - |
| SLH-DSA-SHA2-128f key generation | **109.47 µs** ✓ | - | 362.47 µs | - | - | 236.13 µs | - |
| SLH-DSA-SHA2-128f sign | **2.54 ms** ✓ | - | 8.41 ms | - | - | 5.56 ms | - |
| SLH-DSA-SHA2-128f verify | **164.36 µs** ✓ | - | 503.53 µs | - | - | 341.84 µs | - |
| SLH-DSA-SHAKE-128f key generation | **117.88 µs** ✓ | - | 1.02 ms | - | - | 2.10 ms | - |
| SLH-DSA-SHAKE-128f sign | **2.74 ms** ✓ | - | 22.53 ms | - | - | 49.54 ms | - |
| SLH-DSA-SHAKE-128f verify | **267.50 µs** ✓ | - | 1.34 ms | - | - | 2.94 ms | - |
| SHA-256, 64 B | **42 ns** ✓ | 83 ns | 196 ns | 65 ns | 61 ns | 57 ns | 224 ns ✓ |
| SHA-256, 1350 B | **542 ns** ✓ | 569 ns | 686 ns | 563 ns | 548 ns | 548 ns | 2.31 µs ✓ |
| SHA-256, 16 KB | 6.27 µs ✓ | 6.27 µs | 6.41 µs | 6.31 µs | **6.25 µs** | 6.29 µs | 27.13 µs ✓ |
| SHA-512, 64 B | **104 ns** ✓ | 150 ns | 261 ns | 153 ns | 157 ns | 125 ns | 147 ns ✓ |
| SHA-512, 1350 B | **979 ns** ✓ | 1.32 µs | 1.13 µs | 1.33 µs | 1.51 µs | 1.25 µs | 1.50 µs ✓ |
| SHA-512, 16 KB | **11.12 µs** ✓ | 14.99 µs | 11.36 µs | 15.49 µs | 17.70 µs | 14.49 µs | 16.89 µs ✓ |
| HMAC-SHA256, 64 B | **128 ns** ✓ | 223 ns | 2.06 µs | 197 ns | 149 ns | 188 ns | 597 ns ✓ |
| HMAC-SHA256, 1350 B | **636 ns** ✓ | 757 ns | 2.63 µs | 702 ns | 653 ns | 700 ns | 2.71 µs ✓ |
| HMAC-SHA384, 64 B | **406 ns** ✓ | 589 ns | 2.27 µs | 555 ns | 633 ns | 494 ns | 588 ns |
| HMAC-SHA384, 1350 B | **1.27 µs** ✓ | 1.81 µs | 3.17 µs | 1.74 µs | 2.05 µs | 1.64 µs | 1.99 µs |
| HMAC-SHA512, 64 B | **404 ns** ✓ | 609 ns | 2.24 µs | 572 ns | 612 ns | 510 ns | 540 ns |
| HMAC-SHA512, 1350 B | **1.27 µs** ✓ | 1.79 µs | 3.08 µs | 1.79 µs | 2.02 µs | 1.68 µs | 1.89 µs |
| HKDF-SHA256 extract and expand | **258 ns** ✓ | 342 ns | 2.11 µs | 379 ns | - | 322 ns | 887 ns ✓ |
| HKDF-SHA256 expand | **82 ns** ✓ | 159 ns | 1.54 µs | 133 ns | - | 98 ns | 455 ns ✓ |
| HKDF-SHA384 extract and expand | **832 ns** ✓ | 1.10 µs | 3.04 µs | 1.19 µs | - | 1.05 µs | 1.28 µs |
| HKDF-SHA384 expand | **225 ns** ✓ | 545 ns | 1.93 µs | 308 ns | - | 264 ns | 636 ns |
| HKDF-SHA512 extract and expand | **890 ns** ✓ | 1.12 µs | 2.81 µs | 1.18 µs | - | 1.01 µs | 1.31 µs |
| HKDF-SHA512 expand | **218 ns** ✓ | 540 ns | 1.90 µs | 307 ns | - | 264 ns | 695 ns |
| HPKE X25519 sender setup | **13.29 µs** | 19.67 µs | - | - | - | 48.55 µs | 53.01 µs |
| HPKE X25519 recipient setup | **10.89 µs** | 19.53 µs | - | - | - | 38.52 µs | 50.67 µs |
| HPKE AES-128-GCM seal, 1350 B | **113 ns** | 240 ns | - | - | - | 442 ns | 2.65 µs |
| HPKE AES-128-GCM open, 1350 B | **146 ns** | 286 ns | - | - | - | 513 ns | 2.80 µs |
| AES-128 header protection | **3 ns** ✓ | 5 ns | - | 6 ns | - | - | - |
| AES-256 header protection | **3 ns** ✓ | 6 ns | - | 7 ns | - | - | - |
| ChaCha20 header protection | **48 ns** ✓ | 63 ns | - | 56 ns | - | - | - |
| full handshake, X25519MLKEM768 | **129.09 µs** | 218.02 µs | 435.57 µs | - | 183.50 µs | - | - |
| full handshake, X25519 | **109.20 µs** | 178.91 µs | 360.26 µs | 203.30 µs | 162.96 µs | - | - |
| full handshake, P-256 | **133.62 µs** | 202.98 µs | 387.45 µs | 197.54 µs | 198.03 µs | - | - |
| full handshake, Ed25519 certificate | **86.42 µs** | 147.46 µs | 389.52 µs | 194.82 µs | 116.34 µs | - | - |
| full handshake, RSA-2048 certificate | **206.75 µs** | 284.02 µs | 452.81 µs | 487.08 µs | 406.48 µs | - | - |
| resumed handshake, X25519 | **42.74 µs** | 89.75 µs | 245.89 µs | 109.22 µs | 55.04 µs | - | - |
| 1 MB transfer, AES-128-GCM | **110.65 µs** | 124.22 µs | 150.18 µs | 197.43 µs | 143.34 µs | - | - |
| 1 MB transfer, AES-256-GCM | **123.03 µs** | 136.82 µs | 157.59 µs | 212.42 µs | 158.77 µs | - | - |
| 1 MB transfer, ChaCha20-Poly1305 | **417.38 µs** | 659.56 µs | 431.15 µs | 661.89 µs | 1.25 ms | - | - |
| one record, AES-128-GCM, 64 B | **215 ns** | 273 ns | 566 ns | 268 ns | 352 ns | - | - |
| one record, AES-128-GCM, 256 B | **236 ns** | 293 ns | 625 ns | 289 ns | 308 ns | - | - |
| one record, AES-128-GCM, 1 KB | **330 ns** | 409 ns | 787 ns | 423 ns | 389 ns | - | - |
| one record, ChaCha20-Poly1305, 64 B | 425 ns | 447 ns | 1.23 µs | **422 ns** | 745 ns | - | - |
| one record, ChaCha20-Poly1305, 256 B | **517 ns** | 544 ns | 1.27 µs | 522 ns | 1.35 µs | - | - |
| one record, ChaCha20-Poly1305, 1 KB | **958 ns** | 1.04 µs | 1.42 µs | 1.04 µs | 1.88 µs | - | - |
| XChaCha20-Poly1305 seal, 32 B | **261 ns** ◐ | 269 ns | - | - | 476 ns | 1.15 µs | 270 ns ◐ |
| XChaCha20-Poly1305 seal, 1350 B | **540 ns** ✓ | 642 ns | - | - | 1.37 µs | 2.08 µs | 1.79 µs ◐ |
| XChaCha20-Poly1305 seal, 16 KB | **3.00 µs** ✓ | 4.90 µs | - | - | 9.47 µs | 11.38 µs | 18.58 µs ◐ |
| SHA3-256, 64 B | **210 ns** ✓ | 229 ns | 350 ns | - | - | 219 ns | 217 ns |
| SHA3-256, 1350 B | **1.83 µs** ✓ | 1.84 µs | 1.94 µs | - | - | 2.15 µs | 2.11 µs |
| SHA3-256, 16 KB | 22.54 µs ✓ | 21.79 µs | **21.31 µs** | - | - | 25.10 µs | 26.01 µs |
| SHA3-512, 64 B | **202 ns** ✓ | 222 ns | 375 ns | - | - | 222 ns | 219 ns |
| SHA3-512, 1350 B | 3.55 µs ✓ | **3.41 µs** | 3.51 µs | - | - | 3.92 µs | 3.72 µs |
| SHA3-512, 16 KB | 41.05 µs ✓ | 40.21 µs | **39.88 µs** | - | - | 48.65 µs | 44.27 µs |
| X-Wing key generation | **7.22 µs** | - | - | - | - | 50.88 µs | 36.42 µs |
| X-Wing encapsulate | **16.09 µs** | - | - | - | - | 79.57 µs | 58.59 µs |
| X-Wing decapsulate | **14.09 µs** | - | - | - | - | 131.37 µs | 70.99 µs |
| Blind RSA-2048 blind | **38.16 µs** | - | - | - | - | 269.89 µs | - |
| Blind RSA-2048 sign | **144.82 µs** | - | - | - | - | 1.25 ms | - |
| Blind RSA-2048 finalize | **6.05 µs** | - | - | - | - | 40.46 µs | - |
| Blind RSA-2048 verify | **5.72 µs** | - | - | - | - | 33.84 µs | - |
| OPRF ristretto255 blind | **28.15 µs** ✓ | - | - | - | - | 30.40 µs | - |
| OPRF ristretto255 evaluate | **20.04 µs** ✓ | - | - | - | - | 24.66 µs | - |
| OPRF ristretto255 finalize | **20.87 µs** ✓ | - | - | - | - | 32.22 µs | - |
| VOPRF P-384 blind | **96.47 µs** ✓ | - | - | - | - | 436.23 µs | - |
| VOPRF P-384 evaluate | **333.97 µs** ✓ | - | - | - | - | 1.87 ms | - |
| VOPRF P-384 finalize | **482.98 µs** ✓ | - | - | - | - | 2.61 ms | - |
| ECVRF edwards25519 prove | **55.49 µs** ✓ | - | - | - | - | 78.23 µs | - |
| ECVRF edwards25519 verify | **69.78 µs** ✓ | - | - | - | - | 88.75 µs | - |
| ECVRF P-256 prove | **59.26 µs** ✓ | - | - | - | - | 291.29 µs | - |
| ECVRF P-256 verify | **81.26 µs** ✓ | - | - | - | - | 373.60 µs | - |
| SPAKE2+ P-256 prover share | **28.58 µs** | - | - | - | - | 215.50 µs | - |
| SPAKE2+ P-256 verifier share and confirmation | **96.92 µs** | - | - | - | - | 541.21 µs | - |
| SPAKE2+ P-256 prover confirmation and key | **70.39 µs** | - | - | - | - | 326.98 µs | - |
| SPAKE2+ P-256 verifier key | **44 ns** | - | - | - | - | 72 ns | - |
| Argon2id 16 MiB t=1 p=1 | **1.45 ms** | - | 4.54 ms | - | - | 3.56 ms | - |
| Argon2id 64 MiB t=3 p=4 | **47.49 ms** | - | 82.10 ms | - | - | 71.85 ms | - |

</details>

<details>
<summary>Apple M4 · all operations</summary>

| Operation | rind | aws-lc-rs | OpenSSL | ring | graviola | RustCrypto + dalek | libcrux |
|---|---:|---:|---:|---:|---:|---:|---:|
| AES-128-GCM seal, 32 B | **15 ns** ✓ | 49 ns | 72 ns | 43 ns | 79 ns | 25 ns | 53 ns |
| AES-128-GCM seal, 1350 B | **162 ns** ✓ | 179 ns | 204 ns | 210 ns | 216 ns | 213 ns | 603 ns |
| AES-128-GCM seal, 16 KB | 1.46 µs ✓ | **1.44 µs** | 1.50 µs | 2.00 µs | 1.59 µs | 2.29 µs | 6.88 µs |
| AES-128-GCM open, 32 B | **15 ns** ✓ | 47 ns | 66 ns | 40 ns | 85 ns | 36 ns | 64 ns |
| AES-128-GCM open, 1350 B | **167 ns** ✓ | 192 ns | 199 ns | 244 ns | 226 ns | 235 ns | 638 ns |
| AES-128-GCM open, 16 KB | **1.54 µs** ✓ | 1.57 µs | 1.65 µs | 2.16 µs | 1.69 µs | 2.42 µs | 7.01 µs |
| AES-256-GCM seal, 32 B | **16 ns** ✓ | 52 ns | 69 ns | 45 ns | 81 ns | 25 ns | 55 ns |
| AES-256-GCM seal, 1350 B | **187 ns** ✓ | 205 ns | 222 ns | 216 ns | 262 ns | 238 ns | 647 ns |
| AES-256-GCM seal, 16 KB | **1.70 µs** ✓ | 1.73 µs | 1.76 µs | 2.01 µs | 2.16 µs | 2.64 µs | 7.23 µs |
| AES-256-GCM open, 32 B | **15 ns** ✓ | 49 ns | 70 ns | 41 ns | 85 ns | 30 ns | 65 ns |
| AES-256-GCM open, 1350 B | **191 ns** ✓ | 214 ns | 230 ns | 252 ns | 263 ns | 262 ns | 646 ns |
| AES-256-GCM open, 16 KB | **1.80 µs** ✓ | 1.82 µs | 1.96 µs | 2.23 µs | 2.18 µs | 2.79 µs | 7.12 µs |
| ChaCha20-Poly1305 seal, 32 B | **151 ns** ✓ | 176 ns | 213 ns | 152 ns | 195 ns | 365 ns | 170 ns ✓ |
| ChaCha20-Poly1305 seal, 1350 B | **729 ns** ✓ | 767 ns | 828 ns | 749 ns | 1.31 µs | 1.75 µs | 1.96 µs ✓ |
| ChaCha20-Poly1305 seal, 16 KB | **5.44 µs** ✓ | 7.66 µs | 7.37 µs | 7.56 µs | 13.75 µs | 14.58 µs | 21.89 µs ✓ |
| X25519 | **16.39 µs** ✓ | 17.66 µs ◐ | 36.00 µs | 24.28 µs | 16.47 µs ◐ | 28.21 µs | 36.99 µs ✓ |
| P-256 ECDH | **25.23 µs** ✓ | 28.44 µs | 49.70 µs | 32.08 µs | 30.95 µs | 186.15 µs | 182.64 µs ✓ |
| P-384 ECDH | **85.62 µs** ✓ | 103.81 µs | 278.20 µs | 409.05 µs | 153.19 µs | 502.49 µs | - |
| P-521 ECDH | **129.54 µs** | 141.46 µs | 245.06 µs | - | - | 367.90 µs | - |
| ML-KEM-768 key generation | 6.40 µs ✓ | 7.41 µs | 24.87 µs | - | **6.07 µs** | 26.42 µs | 12.15 µs |
| ML-KEM-768 encapsulate | **4.99 µs** ✓ | 7.88 µs | 23.49 µs | - | 6.30 µs | 27.37 µs | 9.59 µs |
| ML-KEM-768 decapsulate | 4.14 µs ✓ | 7.57 µs | 24.27 µs | - | **4.10 µs** | 33.76 µs | 9.55 µs |
| ML-KEM-1024 key generation | 10.03 µs ✓ | **9.86 µs** | - | - | - | - | 18.35 µs |
| ML-KEM-1024 encapsulate | **9.40 µs** ? | 10.62 µs | - | - | - | - | 13.38 µs |
| ML-KEM-1024 decapsulate | **5.42 µs** ✓ | 10.91 µs | - | - | - | - | 13.82 µs |
| ML-KEM-512 key generation | **4.10 µs** ✓ | 5.08 µs | - | - | - | - | 6.45 µs |
| ML-KEM-512 encapsulate | **4.27 µs** ? | 5.66 µs | - | - | - | - | 5.38 µs |
| ML-KEM-512 decapsulate | **3.21 µs** ✓ | 5.03 µs | - | - | - | - | 5.47 µs |
| Ed25519 sign | **3.86 µs** ✓ | 4.12 µs ◐ | 16.57 µs | 7.00 µs | 4.13 µs ◐ | 8.54 µs | 21.94 µs ✓ |
| Ed25519 verify | **13.44 µs** ✓ | 18.39 µs ◐ | 40.24 µs | 19.92 µs | 16.53 µs ◐ | 17.05 µs | 29.22 µs ✓ |
| P-256 ECDSA sign | **6.80 µs** ✓ | 11.23 µs | 12.40 µs | 10.99 µs | 8.60 µs | 45.47 µs | 111.20 µs ✓ |
| P-256 ECDSA verify | **21.00 µs** ✓ | 27.54 µs | - | 29.00 µs | 28.21 µs | 154.26 µs | 271.91 µs ✓ |
| P-256 ECDSA verify, DER signature | **21.00 µs** ✓ | 26.76 µs | 41.67 µs | 29.00 µs | - | 153.34 µs | - |
| P-384 ECDSA sign | **17.28 µs** ✓ | 49.17 µs | 102.55 µs | 226.94 µs | 80.72 µs | 114.68 µs | - |
| P-384 ECDSA verify | **79.20 µs** ✓ | 112.06 µs | - | 394.82 µs | 150.47 µs | 423.90 µs | - |
| P-384 ECDSA verify, DER signature | **79.17 µs** ✓ | 110.05 µs | 234.85 µs | 394.66 µs | - | 424.77 µs | - |
| P-521 ECDSA sign | **35.78 µs** | 83.71 µs | 131.48 µs | - | - | 75.53 µs | - |
| P-521 ECDSA verify | **117.30 µs** | 165.34 µs | - | - | - | 235.53 µs | - |
| P-521 ECDSA verify, DER signature | **117.34 µs** | 165.03 µs | 252.25 µs | - | - | 235.57 µs | - |
| RSA-2048 PSS sign | **273.61 µs** | 279.73 µs | 333.82 µs | 329.07 µs | 553.02 µs | 1.10 ms | 4.50 ms ✓ |
| RSA-2048 PSS verify | **8.30 µs** | 10.10 µs | 17.37 µs | 11.37 µs | 18.72 µs | 39.32 µs | 295.04 µs ✓ |
| RSA-2048 PKCS#1 sign | 278.47 µs | **277.00 µs** | 340.85 µs | 332.16 µs | 553.25 µs | 1.11 ms | - |
| RSA-2048 PKCS#1 verify | **8.00 µs** | 9.42 µs | 16.40 µs | 10.93 µs | 18.48 µs | 31.17 µs | - |
| P-256 ECDSA key load, PKCS#8 | **4.85 µs** ✓ | 5.68 µs | 25.16 µs | 7.47 µs | - | 79.41 µs | - |
| P-256 ECDSA key load, SEC 1 | **4.81 µs** ✓ | 5.64 µs | 6.50 µs | - | - | 79.41 µs | - |
| P-384 ECDSA key load, PKCS#8 | **13.20 µs** ✓ | 29.48 µs | 105.60 µs | 204.91 µs | - | 206.49 µs | - |
| P-384 ECDSA key load, SEC 1 | **13.18 µs** ✓ | 29.41 µs | 72.23 µs | - | - | 206.20 µs | - |
| ML-DSA-44 key generation | **13.12 µs** ✓ | 14.14 µs | 43.65 µs | - | - | 76.58 µs | 21.09 µs |
| ML-DSA-44 sign | **25.73 µs** ✓ | 42.49 µs | 229.82 µs | - | - | 246.57 µs | 79.17 µs |
| ML-DSA-44 verify | **3.42 µs** ✓ | 11.89 µs | 47.44 µs | - | - | 34.59 µs | 21.53 µs |
| ML-DSA-44 load and verify | 12.29 µs ✓ | **12.07 µs** | 50.39 µs | - | - | 59.54 µs | 21.55 µs |
| ML-DSA-65 key generation | **21.93 µs** ✓ | 23.57 µs | 82.02 µs | - | - | 130.35 µs | 45.75 µs |
| ML-DSA-65 sign | **38.06 µs** ✓ | 62.54 µs | 372.36 µs | - | - | 428.37 µs | 127.78 µs |
| ML-DSA-65 verify | **4.24 µs** ✓ | 20.01 µs | 72.84 µs | - | - | 50.40 µs | 35.94 µs |
| ML-DSA-65 load and verify | **19.25 µs** ✓ | 20.33 µs | 76.49 µs | - | - | 90.12 µs | 35.98 µs |
| ML-DSA-87 key generation | **36.73 µs** ✓ | 37.27 µs | 109.62 µs | - | - | 181.45 µs | 57.50 µs |
| ML-DSA-87 sign | **40.83 µs** ✓ | 77.95 µs | 431.10 µs | - | - | 443.88 µs | 154.47 µs |
| ML-DSA-87 verify | **5.51 µs** ✓ | 32.54 µs | 114.88 µs | - | - | 73.89 µs | 57.12 µs |
| ML-DSA-87 load and verify | **32.17 µs** ✓ | 32.78 µs | 119.08 µs | - | - | 142.34 µs | 57.47 µs |
| SLH-DSA-SHA2-128s key generation | **7.16 ms** ✓ | - | 16.77 ms | - | - | 12.88 ms | - |
| SLH-DSA-SHA2-128s sign | **54.29 ms** ✓ | - | 130.54 ms | - | - | 94.78 ms | - |
| SLH-DSA-SHA2-128s verify | **58.23 µs** ✓ | - | 131.89 µs | - | - | 99.23 µs | - |
| SLH-DSA-SHA2-128f key generation | **112.75 µs** ✓ | - | 280.20 µs | - | - | 194.67 µs | - |
| SLH-DSA-SHA2-128f sign | **2.62 ms** ✓ | - | 6.30 ms | - | - | 4.48 ms | - |
| SLH-DSA-SHA2-128f verify | **157.52 µs** ✓ | - | 402.10 µs | - | - | 271.42 µs | - |
| SLH-DSA-SHAKE-128f key generation | **327.14 µs** ✓ | - | 704.79 µs | - | - | 1.30 ms | - |
| SLH-DSA-SHAKE-128f sign | **7.68 ms** ✓ | - | 16.30 ms | - | - | 30.64 ms | - |
| SLH-DSA-SHAKE-128f verify | **514.10 µs** ✓ | - | 988.27 µs | - | - | 1.91 ms | - |
| SHA-256, 64 B | 37 ns ✓ | 70 ns | 162 ns | 47 ns | **36 ns** | 39 ns | 232 ns ✓ |
| SHA-256, 1350 B | **414 ns** ✓ | 452 ns | 581 ns | 415 ns | 482 ns | 469 ns | 2.50 µs ✓ |
| SHA-256, 16 KB | **4.84 µs** ✓ | 4.86 µs | 5.48 µs | 4.84 µs | 5.74 µs | 5.65 µs | 29.24 µs ✓ |
| SHA-512, 64 B | **71 ns** ✓ | 115 ns ◐ | 209 ns | 92 ns | 175 ns | 91 ns | 142 ns ✓ |
| SHA-512, 1350 B | **664 ns** ✓ | 769 ns ◐ | 858 ns | 733 ns | 1.85 µs | 804 ns | 1.56 µs ✓ |
| SHA-512, 16 KB | **7.71 µs** ✓ | 8.67 µs ◐ | 8.78 µs | 8.65 µs | 21.57 µs | 9.38 µs | 18.29 µs ✓ |
| HMAC-SHA256, 64 B | **107 ns** ✓ | 248 ns | 2.16 µs | 140 ns | 109 ns | 130 ns | 565 ns ✓ |
| HMAC-SHA256, 1350 B | **524 ns** ✓ | 608 ns | 2.49 µs | 533 ns | 550 ns | 565 ns | 2.83 µs ✓ |
| HMAC-SHA384, 64 B | **274 ns** ✓ | 415 ns | 2.21 µs | 320 ns | 699 ns | 301 ns | 562 ns |
| HMAC-SHA384, 1350 B | **863 ns** ✓ | 1.08 µs | 2.85 µs | 976 ns | 2.37 µs | 937 ns | 1.98 µs |
| HMAC-SHA512, 64 B | **284 ns** ✓ | 421 ns | 2.18 µs | 321 ns | 697 ns | 312 ns | 564 ns |
| HMAC-SHA512, 1350 B | **870 ns** ✓ | 1.06 µs | 2.85 µs | 1.04 µs | 2.37 µs | 971 ns | 1.98 µs |
| HKDF-SHA256 extract and expand | **240 ns** ✓ | 337 ns | 2.25 µs | 283 ns | - | 260 ns | 952 ns ✓ |
| HKDF-SHA256 expand | **71 ns** ✓ | 153 ns | 1.58 µs | 96 ns | - | 77 ns | 479 ns ✓ |
| HKDF-SHA384 extract and expand | **611 ns** ✓ | 724 ns | 2.61 µs | 660 ns | - | 639 ns | 1.16 µs |
| HKDF-SHA384 expand | **173 ns** ✓ | 362 ns | 1.83 µs | 210 ns | - | 194 ns | 605 ns |
| HKDF-SHA512 extract and expand | **587 ns** ✓ | 714 ns | 2.57 µs | 657 ns | - | 630 ns | 1.17 µs |
| HKDF-SHA512 expand | **158 ns** ✓ | 341 ns | 1.77 µs | 198 ns | - | 182 ns | 590 ns |
| HPKE X25519 sender setup | **17.50 µs** | 20.46 µs | - | - | - | 37.86 µs | 43.64 µs |
| HPKE X25519 recipient setup | **13.37 µs** | 18.84 µs | - | - | - | 28.77 µs | 41.11 µs |
| HPKE AES-128-GCM seal, 1350 B | **182 ns** | 329 ns | - | - | - | 246 ns | 679 ns |
| HPKE AES-128-GCM open, 1350 B | **209 ns** | 346 ns | - | - | - | 296 ns | 793 ns |
| AES-128 header protection | 4 ns ✓ | **3 ns** | - | 4 ns | - | - | - |
| AES-256 header protection | 4 ns ✓ | **4 ns** | - | 4 ns | - | - | - |
| ChaCha20 header protection | **59 ns** ✓ | 74 ns | - | 70 ns | - | - | - |
| full handshake, X25519MLKEM768 | **147.84 µs** | 212.07 µs | 454.32 µs | - | 180.71 µs | - | - |
| full handshake, X25519 | **128.32 µs** | 184.46 µs | 371.60 µs | 184.65 µs | 159.64 µs | - | - |
| full handshake, P-256 | **148.36 µs** | 206.60 µs | 395.48 µs | 200.07 µs | 190.96 µs | - | - |
| full handshake, Ed25519 certificate | **107.62 µs** | 151.28 µs | 380.33 µs | 154.58 µs | 123.03 µs | - | - |
| full handshake, RSA-2048 certificate | **362.33 µs** | 402.88 µs | 643.50 µs | 451.22 µs | 694.09 µs | - | - |
| full handshake, X25519, every logical CPU | **28.32 µs** | 39.30 µs | 138.73 µs | 40.13 µs | 34.17 µs | - | - |
| resumed handshake, X25519 | **55.13 µs** | 92.10 µs | 253.03 µs | 87.35 µs | 61.59 µs | - | - |
| resumed handshake, X25519, every logical CPU | **12.94 µs** | 21.57 µs | 150.90 µs | 19.50 µs | 14.05 µs | - | - |
| 1 MB transfer, AES-128-GCM | 308.10 µs | **304.01 µs** | 334.80 µs | 376.63 µs | 325.52 µs | - | - |
| 1 MB transfer, AES-256-GCM | **342.14 µs** | 354.91 µs | 382.25 µs | 385.93 µs | 408.09 µs | - | - |
| 1 MB transfer, ChaCha20-Poly1305 | **821.31 µs** | 1.10 ms | 1.10 ms | 1.10 ms | 1.80 ms | - | - |
| one record, AES-128-GCM, 64 B | **164 ns** | 258 ns | 592 ns | 249 ns | 322 ns | - | - |
| one record, AES-128-GCM, 256 B | **243 ns** | 320 ns | 665 ns | 315 ns | 347 ns | - | - |
| one record, AES-128-GCM, 1 KB | **444 ns** | 503 ns | 847 ns | 554 ns | 546 ns | - | - |
| one record, ChaCha20-Poly1305, 64 B | 456 ns | 475 ns | 939 ns | **448 ns** | 680 ns | - | - |
| one record, ChaCha20-Poly1305, 256 B | 725 ns | 728 ns | 1.15 µs | **708 ns** | 944 ns | - | - |
| one record, ChaCha20-Poly1305, 1 KB | **1.33 µs** | 1.57 µs | 1.87 µs | 1.54 µs | 2.18 µs | - | - |
| XChaCha20-Poly1305 seal, 32 B | **725 ns** ✓ | 876 ns | - | - | 912 ns | 1.07 µs | 951 ns ◐ |
| XChaCha20-Poly1305 seal, 1350 B | **1.32 µs** ✓ | 1.44 µs | - | - | 1.92 µs | 2.53 µs | 2.70 µs ◐ |
| XChaCha20-Poly1305 seal, 16 KB | **6.12 µs** ✓ | 8.24 µs | - | - | 13.10 µs | 15.90 µs | 23.23 µs ◐ |
| SHA3-256, 64 B | 138 ns ✓ | 176 ns | 306 ns | - | - | **130 ns** | 136 ns |
| SHA3-256, 1350 B | 1.32 µs ✓ | 1.34 µs | 1.39 µs | - | - | **1.28 µs** | 1.46 µs |
| SHA3-256, 16 KB | 15.83 µs ✓ | 15.83 µs | **15.19 µs** | - | - | 15.41 µs | 17.56 µs |
| SHA3-512, 64 B | 143 ns ✓ | 172 ns | 308 ns | - | - | **137 ns** | 173 ns |
| SHA3-512, 1350 B | 2.49 µs ✓ | 2.49 µs | **2.47 µs** | - | - | 2.50 µs | 3.18 µs |
| SHA3-512, 16 KB | 31.06 µs ✓ | 29.87 µs | **28.66 µs** | - | - | 29.73 µs | 37.91 µs |
| X-Wing key generation | **10.42 µs** ✓ | - | - | - | - | 34.11 µs | 30.96 µs |
| X-Wing encapsulate | **21.20 µs** ✓ | - | - | - | - | 55.09 µs | 48.22 µs |
| X-Wing decapsulate | **16.54 µs** ✓ | - | - | - | - | 84.16 µs | 55.33 µs |
| Blind RSA-2048 blind | **34.44 µs** | - | - | - | - | 326.49 µs | - |
| Blind RSA-2048 sign | **272.62 µs** | - | - | - | - | 1.12 ms | - |
| Blind RSA-2048 finalize | **7.95 µs** | - | - | - | - | 38.48 µs | - |
| Blind RSA-2048 verify | **7.25 µs** | - | - | - | - | 32.40 µs | - |
| OPRF ristretto255 blind | **27.00 µs** ✓ | - | - | - | - | 37.03 µs | - |
| OPRF ristretto255 evaluate | **18.96 µs** ✓ | - | - | - | - | 23.28 µs | - |
| OPRF ristretto255 finalize | **20.13 µs** ✓ | - | - | - | - | 31.06 µs | - |
| VOPRF P-384 blind | **93.89 µs** ✓ | - | - | - | - | 463.44 µs | - |
| VOPRF P-384 evaluate | **321.74 µs** ✓ | - | - | - | - | 1.99 ms | - |
| VOPRF P-384 finalize | **416.04 µs** ✓ | - | - | - | - | 2.76 ms | - |
| ECVRF edwards25519 prove | **54.74 µs** ✓ | - | - | - | - | 72.11 µs | - |
| ECVRF edwards25519 verify | **44.58 µs** ✓ | - | - | - | - | 81.95 µs | - |
| ECVRF P-256 prove | **55.12 µs** ✓ | - | - | - | - | 379.11 µs | - |
| ECVRF P-256 verify | **61.56 µs** ✓ | - | - | - | - | 493.78 µs | - |
| SPAKE2+ P-256 prover share | **16.84 µs** | - | - | - | - | 289.09 µs | - |
| SPAKE2+ P-256 verifier share and confirmation | **70.20 µs** | - | - | - | - | 725.02 µs | - |
| SPAKE2+ P-256 prover confirmation and key | **54.28 µs** | - | - | - | - | 441.85 µs | - |
| SPAKE2+ P-256 verifier key | **33 ns** | - | - | - | - | 43 ns | - |
| Argon2id 16 MiB t=1 p=1 | **2.41 ms** | - | 5.16 ms | - | - | 4.22 ms | - |
| Argon2id 64 MiB t=3 p=4 | **44.91 ms** | - | 76.11 ms | - | - | 65.83 ms | - |
| AES-128-GCM seal, 32 B, DIT set per call | 56 ns ✓ | - | - | - | - | - | - |
| AES-128-GCM seal, 1350 B, DIT set per call | 198 ns ✓ | - | - | - | - | - | - |
| ChaCha20-Poly1305 seal, 32 B, DIT set per call | 190 ns ✓ | - | - | - | - | - | - |
| ChaCha20-Poly1305 seal, 1350 B, DIT set per call | 750 ns ✓ | - | - | - | - | - | - |
| X25519, DIT set per call | 16.52 µs ✓ | - | - | - | - | - | - |
| Ed25519 sign, DIT set per call | **3.95 µs** ✓ | - | - | - | - | - | - |
| Ed25519 verify, DIT set per call | **13.57 µs** ✓ | - | - | - | - | - | - |
| P-256 ECDSA sign, DIT set per call | **6.84 µs** ✓ | - | - | - | - | - | - |
| P-256 ECDSA verify, DIT set per call | **20.88 µs** ✓ | - | - | - | - | - | - |
| one record, AES-128-GCM, 64 B, DIT set per call | **243 ns** | - | - | - | - | - | - |

</details>

<details>
<summary>Apple M5 Pro · all operations</summary>

| Operation | rind | aws-lc-rs | OpenSSL | ring | graviola | RustCrypto + dalek | libcrux |
|---|---:|---:|---:|---:|---:|---:|---:|
| AES-128-GCM seal, 32 B | **14 ns** ✓ | 47 ns | 55 ns | 35 ns | 69 ns | 22 ns | 55 ns |
| AES-128-GCM seal, 1350 B | **149 ns** ✓ | 168 ns | 206 ns | 188 ns | 196 ns | 192 ns | 600 ns |
| AES-128-GCM seal, 16 KB | **1.32 µs** ✓ | 1.34 µs | 1.87 µs | 1.77 µs | 1.47 µs | 2.10 µs | 6.86 µs |
| AES-128-GCM open, 32 B | **13 ns** ✓ | 43 ns | 60 ns | 38 ns | 73 ns | 26 ns | 61 ns |
| AES-128-GCM open, 1350 B | **152 ns** ✓ | 176 ns | 224 ns | 229 ns | 209 ns | 207 ns | 628 ns |
| AES-128-GCM open, 16 KB | **1.44 µs** ✓ | 1.46 µs | 2.04 µs | 2.01 µs | 1.60 µs | 2.25 µs | 6.91 µs |
| AES-256-GCM seal, 32 B | **15 ns** ✓ | 50 ns | 56 ns | 36 ns | 68 ns | 24 ns | 53 ns |
| AES-256-GCM seal, 1350 B | **173 ns** ✓ | 186 ns | 208 ns | 193 ns | 239 ns | 215 ns | 631 ns |
| AES-256-GCM seal, 16 KB | **1.58 µs** ✓ | 1.60 µs | 1.87 µs | 1.85 µs | 2.00 µs | 2.42 µs | 7.16 µs |
| AES-256-GCM open, 32 B | **14 ns** ✓ | 52 ns | 60 ns | 38 ns | 73 ns | 26 ns | 63 ns |
| AES-256-GCM open, 1350 B | **174 ns** ✓ | 199 ns | 227 ns | 232 ns | 245 ns | 233 ns | 644 ns |
| AES-256-GCM open, 16 KB | **1.68 µs** ✓ | 1.70 µs | 2.04 µs | 2.04 µs | 2.05 µs | 2.56 µs | 7.11 µs |
| ChaCha20-Poly1305 seal, 32 B | 151 ns ✓ | 160 ns | 207 ns | **130 ns** | 186 ns | 369 ns | 167 ns ✓ |
| ChaCha20-Poly1305 seal, 1350 B | **680 ns** ✓ | 729 ns | 782 ns | 716 ns | 1.23 µs | 1.72 µs | 1.89 µs ✓ |
| ChaCha20-Poly1305 seal, 16 KB | **5.13 µs** ✓ | 7.23 µs | 6.96 µs | 7.22 µs | 12.74 µs | 14.04 µs | 20.89 µs ✓ |
| X25519 | 15.67 µs ✓ | 17.02 µs ◐ | 28.87 µs | 23.38 µs | **15.62 µs** ◐ | 26.71 µs | 33.64 µs ✓ |
| P-256 ECDH | **23.61 µs** ✓ | 26.92 µs | 45.88 µs | 29.99 µs | 27.41 µs | 129.15 µs | 165.68 µs ✓ |
| P-384 ECDH | **80.25 µs** ✓ | 96.85 µs | 743.75 µs | 350.69 µs | 139.68 µs | 420.67 µs | - |
| P-521 ECDH | **124.53 µs** | 135.14 µs | 1.64 ms | - | - | 368.22 µs | - |
| ML-KEM-768 key generation | 6.36 µs ✓ | 7.59 µs | 16.73 µs | - | **6.00 µs** | 25.64 µs | 11.76 µs |
| ML-KEM-768 encapsulate | **4.88 µs** ✓ | 8.15 µs | 16.60 µs | - | 6.24 µs | 26.65 µs | 9.17 µs |
| ML-KEM-768 decapsulate | 3.89 µs ✓ | 7.18 µs | 13.49 µs | - | **3.83 µs** | 32.15 µs | 9.28 µs |
| ML-KEM-1024 key generation | **9.42 µs** ✓ | 9.93 µs | - | - | - | - | 17.47 µs |
| ML-KEM-1024 encapsulate | **9.21 µs** ? | 10.62 µs | - | - | - | - | 12.83 µs |
| ML-KEM-1024 decapsulate | **5.13 µs** ✓ | 10.28 µs | - | - | - | - | 13.20 µs |
| ML-KEM-512 key generation | **4.12 µs** ✓ | 5.36 µs | - | - | - | - | 6.34 µs |
| ML-KEM-512 encapsulate | **4.22 µs** ? | 5.87 µs | - | - | - | - | 5.31 µs |
| ML-KEM-512 decapsulate | **2.95 µs** ✓ | 4.63 µs | - | - | - | - | 4.99 µs |
| Ed25519 sign | **3.61 µs** ✓ | 3.83 µs ◐ | 13.26 µs | 6.51 µs | 3.85 µs ◐ | 7.70 µs | 19.95 µs ✓ |
| Ed25519 verify | **11.99 µs** ✓ | 16.61 µs ◐ | 33.64 µs | 18.61 µs | 14.88 µs ◐ | 15.79 µs | 27.09 µs ✓ |
| P-256 ECDSA sign | **6.31 µs** ✓ | 10.85 µs | 11.29 µs | 10.31 µs | 7.98 µs | 33.63 µs | 106.18 µs ✓ |
| P-256 ECDSA verify | **19.55 µs** ✓ | 25.22 µs | - | 26.95 µs | 24.78 µs | 100.56 µs | 258.66 µs ✓ |
| P-256 ECDSA verify, DER signature | **19.55 µs** ✓ | 24.92 µs | 38.44 µs | 26.95 µs | - | 100.98 µs | - |
| P-384 ECDSA sign | **15.73 µs** ✓ | 43.16 µs | 350.73 µs | 190.22 µs | 74.64 µs | 96.52 µs | - |
| P-384 ECDSA verify | **73.72 µs** ✓ | 99.22 µs | - | 338.94 µs | 136.65 µs | 352.31 µs | - |
| P-384 ECDSA verify, DER signature | **73.79 µs** ✓ | 98.88 µs | 303.54 µs | 339.44 µs | - | 352.11 µs | - |
| P-521 ECDSA sign | **33.49 µs** | 76.66 µs | 866.33 µs | - | - | 68.31 µs | - |
| P-521 ECDSA verify | **111.71 µs** | 154.55 µs | - | - | - | 221.03 µs | - |
| P-521 ECDSA verify, DER signature | **111.73 µs** | 154.36 µs | 680.17 µs | - | - | 221.03 µs | - |
| RSA-2048 PSS sign | **257.14 µs** | 263.70 µs | 301.42 µs | 302.59 µs | 508.21 µs | 986.62 µs | 4.15 ms ✓ |
| RSA-2048 PSS verify | **7.80 µs** | 9.06 µs | 15.67 µs | 10.82 µs | 17.30 µs | 36.33 µs | 283.66 µs ✓ |
| RSA-2048 PKCS#1 sign | **256.62 µs** | 261.60 µs | 299.83 µs | 300.92 µs | 506.94 µs | 984.92 µs | - |
| RSA-2048 PKCS#1 verify | **7.48 µs** | 8.78 µs | 14.98 µs | 10.29 µs | 16.97 µs | 28.92 µs | - |
| P-256 ECDSA key load, PKCS#8 | **4.34 µs** ✓ | 5.14 µs | 22.25 µs | 7.09 µs | - | 58.78 µs | - |
| P-256 ECDSA key load, SEC 1 | **4.29 µs** ✓ | 5.13 µs | 5.94 µs | - | - | 58.68 µs | - |
| P-384 ECDSA key load, PKCS#8 | **11.86 µs** ✓ | 26.15 µs | 360.72 µs | 176.20 µs | - | 177.42 µs | - |
| P-384 ECDSA key load, SEC 1 | **11.81 µs** ✓ | 26.23 µs | 341.10 µs | - | - | 176.79 µs | - |
| ML-DSA-44 key generation | **12.70 µs** ✓ | 13.98 µs | 41.88 µs | - | - | 68.68 µs | 19.47 µs |
| ML-DSA-44 sign | **23.84 µs** ✓ | 39.19 µs | 219.07 µs | - | - | 227.96 µs | 72.48 µs |
| ML-DSA-44 verify | **3.19 µs** ✓ | 11.23 µs | 44.84 µs | - | - | 30.29 µs | 19.56 µs |
| ML-DSA-44 load and verify | **11.18 µs** ✓ | 11.33 µs | 47.67 µs | - | - | 51.86 µs | 19.53 µs |
| ML-DSA-65 key generation | **21.20 µs** ✓ | 22.86 µs | 78.12 µs | - | - | 116.33 µs | 42.35 µs |
| ML-DSA-65 sign | **36.09 µs** ✓ | 58.45 µs | 360.11 µs | - | - | 365.57 µs | 117.76 µs |
| ML-DSA-65 verify | **3.84 µs** ✓ | 18.89 µs | 69.07 µs | - | - | 43.11 µs | 32.41 µs |
| ML-DSA-65 load and verify | **18.23 µs** ✓ | 18.99 µs | 72.36 µs | - | - | 80.46 µs | 32.47 µs |
| ML-DSA-87 key generation | **34.85 µs** ✓ | 35.46 µs | 104.82 µs | - | - | 162.89 µs | 52.28 µs |
| ML-DSA-87 sign | **37.98 µs** ✓ | 74.49 µs | 435.97 µs | - | - | 395.07 µs | 147.85 µs |
| ML-DSA-87 verify | **5.30 µs** ✓ | 30.86 µs | 108.77 µs | - | - | 64.22 µs | 51.74 µs |
| ML-DSA-87 load and verify | **30.46 µs** ✓ | 31.13 µs | 112.75 µs | - | - | 127.06 µs | 51.71 µs |
| SLH-DSA-SHA2-128s key generation | **6.62 ms** ✓ | - | 15.30 ms | - | - | 10.20 ms | - |
| SLH-DSA-SHA2-128s sign | **50.39 ms** ✓ | - | 121.54 ms | - | - | 76.99 ms | - |
| SLH-DSA-SHA2-128s verify | **53.72 µs** ✓ | - | 113.53 µs | - | - | 77.08 µs | - |
| SLH-DSA-SHA2-128f key generation | **104.53 µs** ✓ | - | 248.61 µs | - | - | 161.04 µs | - |
| SLH-DSA-SHA2-128f sign | **2.43 ms** ✓ | - | 5.76 ms | - | - | 3.69 ms | - |
| SLH-DSA-SHA2-128f verify | **148.66 µs** ✓ | - | 348.11 µs | - | - | 219.22 µs | - |
| SLH-DSA-SHAKE-128f key generation | **313.39 µs** ✓ | - | 693.98 µs | - | - | 1.25 ms | - |
| SLH-DSA-SHAKE-128f sign | **7.29 ms** ✓ | - | 15.99 ms | - | - | 29.05 ms | - |
| SLH-DSA-SHAKE-128f verify | **480.91 µs** ✓ | - | 979.69 µs | - | - | 1.68 ms | - |
| SHA-256, 64 B | 35 ns ✓ | 72 ns | 155 ns | 44 ns | **33 ns** | 36 ns | 220 ns ✓ |
| SHA-256, 1350 B | 417 ns ✓ | 450 ns | 537 ns | 425 ns | 417 ns | **413 ns** | 2.42 µs ✓ |
| SHA-256, 16 KB | 4.96 µs ✓ | 4.97 µs | 5.06 µs | 4.94 µs | 4.92 µs | **4.92 µs** | 28.32 µs ✓ |
| SHA-512, 64 B | **67 ns** ✓ | 104 ns ◐ | 194 ns | 86 ns | 169 ns | 82 ns | 138 ns ✓ |
| SHA-512, 1350 B | **630 ns** ✓ | 781 ns ◐ | 875 ns | 729 ns | 1.81 µs | 718 ns | 1.51 µs ✓ |
| SHA-512, 16 KB | **7.34 µs** ✓ | 8.79 µs ◐ | 8.88 µs | 8.74 µs | 21.21 µs | 8.64 µs | 17.78 µs ✓ |
| HMAC-SHA256, 64 B | 100 ns ✓ | 244 ns | 1.74 µs | 127 ns | **96 ns** | 117 ns | 545 ns ✓ |
| HMAC-SHA256, 1350 B | 482 ns ✓ | 614 ns | 2.13 µs | 510 ns | **474 ns** | 490 ns | 2.75 µs ✓ |
| HMAC-SHA384, 64 B | **252 ns** ✓ | 393 ns | 1.95 µs | 307 ns | 673 ns | 285 ns | 547 ns |
| HMAC-SHA384, 1350 B | **823 ns** ✓ | 1.06 µs | 2.56 µs | 960 ns | 2.31 µs | 930 ns | 1.93 µs |
| HMAC-SHA512, 64 B | **240 ns** ✓ | 391 ns | 1.91 µs | 310 ns | 674 ns | 289 ns | 546 ns |
| HMAC-SHA512, 1350 B | **812 ns** ✓ | 1.06 µs | 2.56 µs | 962 ns | 2.31 µs | 933 ns | 1.93 µs |
| HKDF-SHA256 extract and expand | 212 ns ✓ | 310 ns | 1.92 µs | 297 ns | - | **208 ns** | 906 ns ✓ |
| HKDF-SHA256 expand | 71 ns ✓ | 155 ns | 1.44 µs | 95 ns | - | **67 ns** | 509 ns ✓ |
| HKDF-SHA384 extract and expand | **550 ns** ✓ | 653 ns | 2.38 µs | 614 ns | - | 599 ns | 1.14 µs |
| HKDF-SHA384 expand | **149 ns** ✓ | 309 ns | 1.61 µs | 198 ns | - | 173 ns | 580 ns |
| HKDF-SHA512 extract and expand | **544 ns** ✓ | 662 ns | 2.40 µs | 615 ns | - | 600 ns | 1.14 µs |
| HKDF-SHA512 expand | **147 ns** ✓ | 312 ns | 1.62 µs | 193 ns | - | 177 ns | 577 ns |
| HPKE X25519 sender setup | **16.57 µs** | 19.72 µs | - | - | - | 35.27 µs | 39.79 µs |
| HPKE X25519 recipient setup | **12.48 µs** | 17.50 µs | - | - | - | 26.74 µs | 42.34 µs |
| HPKE AES-128-GCM seal, 1350 B | **169 ns** | 302 ns | - | - | - | 230 ns | 672 ns |
| HPKE AES-128-GCM open, 1350 B | **192 ns** | 313 ns | - | - | - | 273 ns | 726 ns |
| AES-128 header protection | 4 ns ✓ | **3 ns** | - | 4 ns | - | - | - |
| AES-256 header protection | 4 ns ✓ | **4 ns** | - | 4 ns | - | - | - |
| ChaCha20 header protection | **58 ns** ✓ | 70 ns | - | 66 ns | - | - | - |
| full handshake, X25519MLKEM768 | **139.65 µs** | 204.31 µs | 390.78 µs | - | 167.04 µs | - | - |
| full handshake, X25519 | **122.10 µs** | 179.09 µs | 333.99 µs | 174.81 µs | 146.27 µs | - | - |
| full handshake, P-256 | **140.72 µs** | 197.50 µs | 365.53 µs | 188.95 µs | 170.85 µs | - | - |
| full handshake, Ed25519 certificate | **100.92 µs** | 142.58 µs | 330.18 µs | 146.91 µs | 114.28 µs | - | - |
| full handshake, RSA-2048 certificate | **338.16 µs** | 382.99 µs | 568.50 µs | 419.76 µs | 625.29 µs | - | - |
| resumed handshake, X25519 | **53.61 µs** | 90.04 µs | 226.94 µs | 83.85 µs | 59.25 µs | - | - |
| 1 MB transfer, AES-128-GCM | **278.41 µs** | 283.93 µs | 374.39 µs | 345.91 µs | 298.39 µs | - | - |
| 1 MB transfer, AES-256-GCM | **311.16 µs** | 315.52 µs | 375.27 µs | 357.09 µs | 364.70 µs | - | - |
| 1 MB transfer, ChaCha20-Poly1305 | **778.65 µs** | 1.06 ms | 1.04 ms | 1.05 ms | 1.74 ms | - | - |
| one record, AES-128-GCM, 64 B | **148 ns** | 219 ns | 525 ns | 214 ns | 272 ns | - | - |
| one record, AES-128-GCM, 256 B | **217 ns** | 275 ns | 568 ns | 278 ns | 295 ns | - | - |
| one record, AES-128-GCM, 1 KB | **397 ns** | 452 ns | 773 ns | 482 ns | 472 ns | - | - |
| one record, ChaCha20-Poly1305, 64 B | 437 ns | 445 ns | 892 ns | **428 ns** | 602 ns | - | - |
| one record, ChaCha20-Poly1305, 256 B | 689 ns | 691 ns | 1.07 µs | **673 ns** | 853 ns | - | - |
| one record, ChaCha20-Poly1305, 1 KB | **1.24 µs** | 1.47 µs | 1.67 µs | 1.45 µs | 2.07 µs | - | - |
| XChaCha20-Poly1305 seal, 32 B | **903 ns** ✓ | 1.11 µs | - | - | 1.13 µs | 1.31 µs | 1.12 µs ◐ |
| XChaCha20-Poly1305 seal, 1350 B | **1.43 µs** ✓ | 1.69 µs | - | - | 2.17 µs | 2.71 µs | 2.83 µs ◐ |
| XChaCha20-Poly1305 seal, 16 KB | **5.91 µs** ✓ | 8.24 µs | - | - | 13.60 µs | 15.71 µs | 21.96 µs ◐ |
| SHA3-256, 64 B | 131 ns ✓ | 166 ns | 285 ns | - | - | **124 ns** | 131 ns |
| SHA3-256, 1350 B | 1.25 µs ✓ | 1.28 µs | 1.37 µs | - | - | **1.21 µs** | 1.41 µs |
| SHA3-256, 16 KB | 15.09 µs ✓ | 15.17 µs | 14.64 µs | - | - | **14.61 µs** | 16.93 µs |
| SHA3-512, 64 B | 132 ns ✓ | 164 ns | 290 ns | - | - | **126 ns** | 164 ns |
| SHA3-512, 1350 B | 2.36 µs ✓ | 2.41 µs | 2.43 µs | - | - | **2.28 µs** | 3.03 µs |
| SHA3-512, 16 KB | 28.36 µs ✓ | 28.46 µs | **27.23 µs** | - | - | 27.35 µs | 36.14 µs |
| X-Wing key generation | **10.28 µs** ✓ | - | - | - | - | 32.78 µs | 28.63 µs |
| X-Wing encapsulate | **20.26 µs** ✓ | - | - | - | - | 53.61 µs | 44.10 µs |
| X-Wing decapsulate | **15.52 µs** ✓ | - | - | - | - | 80.65 µs | 50.32 µs |
| Blind RSA-2048 blind | **32.72 µs** | - | - | - | - | 294.61 µs | - |
| Blind RSA-2048 sign | **255.44 µs** | - | - | - | - | 995.44 µs | - |
| Blind RSA-2048 finalize | **7.56 µs** | - | - | - | - | 34.97 µs | - |
| Blind RSA-2048 verify | **6.79 µs** | - | - | - | - | 30.05 µs | - |
| OPRF ristretto255 blind | **24.47 µs** ✓ | - | - | - | - | 37.89 µs | - |
| OPRF ristretto255 evaluate | **17.01 µs** ✓ | - | - | - | - | 20.61 µs | - |
| OPRF ristretto255 finalize | **17.79 µs** ✓ | - | - | - | - | 27.87 µs | - |
| VOPRF P-384 blind | **86.87 µs** ✓ | - | - | - | - | 393.51 µs | - |
| VOPRF P-384 evaluate | **300.88 µs** ✓ | - | - | - | - | 1.69 ms | - |
| VOPRF P-384 finalize | **387.75 µs** ✓ | - | - | - | - | 2.33 ms | - |
| ECVRF edwards25519 prove | **49.07 µs** ✓ | - | - | - | - | 65.95 µs | - |
| ECVRF edwards25519 verify | **39.96 µs** ✓ | - | - | - | - | 74.75 µs | - |
| ECVRF P-256 prove | **51.29 µs** ✓ | - | - | - | - | 261.17 µs | - |
| ECVRF P-256 verify | **55.26 µs** ✓ | - | - | - | - | 336.49 µs | - |
| SPAKE2+ P-256 prover share | **15.49 µs** | - | - | - | - | 188.96 µs | - |
| SPAKE2+ P-256 verifier share and confirmation | **64.93 µs** | - | - | - | - | 474.66 µs | - |
| SPAKE2+ P-256 prover confirmation and key | **49.58 µs** | - | - | - | - | 284.22 µs | - |
| SPAKE2+ P-256 verifier key | **27 ns** | - | - | - | - | 38 ns | - |
| Argon2id 16 MiB t=1 p=1 | **2.22 ms** | - | 4.66 ms | - | - | 4.02 ms | - |
| Argon2id 64 MiB t=3 p=4 | **41.13 ms** | - | 67.95 ms | - | - | 61.35 ms | - |
| AES-128-GCM seal, 32 B, DIT set per call | 53 ns ✓ | - | - | - | - | - | - |
| AES-128-GCM seal, 1350 B, DIT set per call | 187 ns ✓ | - | - | - | - | - | - |
| ChaCha20-Poly1305 seal, 32 B, DIT set per call | 192 ns ✓ | - | - | - | - | - | - |
| ChaCha20-Poly1305 seal, 1350 B, DIT set per call | **704 ns** ✓ | - | - | - | - | - | - |
| X25519, DIT set per call | 15.65 µs ✓ | - | - | - | - | - | - |
| Ed25519 sign, DIT set per call | **3.64 µs** ✓ | - | - | - | - | - | - |
| Ed25519 verify, DIT set per call | **11.90 µs** ✓ | - | - | - | - | - | - |
| P-256 ECDSA sign, DIT set per call | **6.39 µs** ✓ | - | - | - | - | - | - |
| P-256 ECDSA verify, DIT set per call | **19.48 µs** ✓ | - | - | - | - | - | - |
| one record, AES-128-GCM, 64 B, DIT set per call | 234 ns | - | - | - | - | - | - |

</details>

<details>
<summary>AMD Ryzen 7 255 w/ Radeon 780M Graphics · all operations</summary>

| Operation | rind | aws-lc-rs | OpenSSL | ring | graviola | RustCrypto + dalek | libcrux |
|---|---:|---:|---:|---:|---:|---:|---:|
| AES-128-GCM seal, 32 B | **36 ns** ✓ | 65 ns | 98 ns | 55 ns | 67 ns | 149 ns | 309 ns |
| AES-128-GCM seal, 1350 B | **159 ns** ✓ | 184 ns | 214 ns | 178 ns | 210 ns | 553 ns | 3.61 µs |
| AES-128-GCM seal, 16 KB | **978 ns** ✓ | 1.07 µs | 1.11 µs | 1.24 µs | 1.27 µs | 4.76 µs | 40.66 µs |
| AES-128-GCM open, 32 B | **37 ns** ✓ | 65 ns | 74 ns | 75 ns | 94 ns | 157 ns | 329 ns |
| AES-128-GCM open, 1350 B | **154 ns** ✓ | 197 ns | 212 ns | 202 ns | 197 ns | 572 ns | 3.64 µs |
| AES-128-GCM open, 16 KB | **1.07 µs** ✓ | 1.20 µs | 1.23 µs | 1.29 µs | 1.18 µs | 4.92 µs | 40.60 µs |
| AES-256-GCM seal, 32 B | **41 ns** ✓ | 68 ns | 102 ns | 58 ns | 71 ns | 182 ns | 412 ns |
| AES-256-GCM seal, 1350 B | **178 ns** ✓ | 200 ns | 230 ns | 196 ns | 229 ns | 625 ns | 6.76 µs |
| AES-256-GCM seal, 16 KB | **1.13 µs** ✓ | 1.24 µs | 1.27 µs | 1.40 µs | 1.50 µs | 4.96 µs | 78.46 µs |
| AES-256-GCM open, 32 B | **41 ns** ✓ | 67 ns | 78 ns | 76 ns | 99 ns | 189 ns | 430 ns |
| AES-256-GCM open, 1350 B | **178 ns** ✓ | 215 ns | 224 ns | 206 ns | 234 ns | 648 ns | 6.73 µs |
| AES-256-GCM open, 16 KB | **1.24 µs** ✓ | 1.38 µs | 1.39 µs | 1.43 µs | 1.37 µs | 5.12 µs | 77.32 µs |
| ChaCha20-Poly1305 seal, 32 B | **120 ns** ◐ | 128 ns | 289 ns | 133 ns | 213 ns | 1.21 µs | 213 ns ✓ |
| ChaCha20-Poly1305 seal, 1350 B | **527 ns** ✓ | 533 ns | 706 ns | 529 ns | 1.07 µs | 1.95 µs | 2.35 µs ✓ |
| ChaCha20-Poly1305 seal, 16 KB | 3.77 µs ✓ | 4.61 µs | **3.54 µs** | 4.61 µs | 9.93 µs | 9.49 µs | 26.32 µs ✓ |
| X25519 | **12.84 µs** ✓ | 23.87 µs ◐ | 46.83 µs | 44.38 µs | 23.42 µs ◐ | 48.63 µs | 61.47 µs ✓ |
| P-256 ECDH | **25.29 µs** ✓ | 39.88 µs | 64.34 µs | 41.83 µs | 41.24 µs | 246.24 µs | 230.63 µs ✓ |
| P-384 ECDH | **118.60 µs** ✓ | 139.30 µs | 447.52 µs | 562.86 µs | 205.35 µs | 776.85 µs | - |
| P-521 ECDH | **214.76 µs** | 230.21 µs | 383.85 µs | - | - | 540.99 µs | - |
| ML-KEM-768 key generation | **5.36 µs** ? | 10.18 µs | 24.67 µs | - | 5.71 µs | 51.66 µs | 16.99 µs |
| ML-KEM-768 encapsulate | **4.38 µs** ✓ | 10.41 µs | 25.42 µs | - | 5.96 µs | 58.92 µs | 14.74 µs |
| ML-KEM-768 decapsulate | **4.72 µs** ? | 12.60 µs | 20.88 µs | - | 4.95 µs | 76.21 µs | 15.14 µs |
| ML-KEM-1024 key generation | **8.77 µs** ✓ | 14.66 µs | - | - | - | - | 22.69 µs |
| ML-KEM-1024 encapsulate | **8.76 µs** ? | 15.19 µs | - | - | - | - | 19.76 µs |
| ML-KEM-1024 decapsulate | **6.81 µs** ✓ | 17.60 µs | - | - | - | - | 21.45 µs |
| ML-KEM-512 key generation | **4.78 µs** ✓ | 5.84 µs | - | - | - | - | 12.74 µs |
| ML-KEM-512 encapsulate | **5.04 µs** ? | 6.41 µs | - | - | - | - | 10.72 µs |
| ML-KEM-512 decapsulate | **4.24 µs** ✓ | 7.58 µs | - | - | - | - | 11.15 µs |
| Ed25519 sign | **3.83 µs** ✓ | 6.10 µs ◐ | 22.84 µs | 16.84 µs | 5.82 µs ◐ | 13.05 µs | 38.65 µs ✓ |
| Ed25519 verify | **13.39 µs** ✓ | 26.88 µs ◐ | 76.12 µs | 32.02 µs | 24.63 µs ◐ | 23.04 µs | 52.27 µs ✓ |
| P-256 ECDSA sign | **8.67 µs** ✓ | 11.65 µs | 15.55 µs | 12.73 µs | 10.60 µs | 62.24 µs | 164.27 µs ✓ |
| P-256 ECDSA verify | **19.19 µs** ✓ | 37.57 µs | - | 38.96 µs | 40.01 µs | 201.45 µs | 406.00 µs ✓ |
| P-256 ECDSA verify, DER signature | **19.22 µs** ✓ | 37.28 µs | 54.35 µs | 38.95 µs | - | 201.59 µs | - |
| P-384 ECDSA sign | **24.06 µs** ✓ | 60.74 µs | 149.04 µs | 302.84 µs | 108.79 µs | 178.28 µs | - |
| P-384 ECDSA verify | **106.37 µs** ✓ | 145.89 µs | - | 545.58 µs | 202.80 µs | 645.30 µs | - |
| P-384 ECDSA verify, DER signature | **106.53 µs** ✓ | 145.43 µs | 367.36 µs | 546.70 µs | - | 644.69 µs | - |
| P-521 ECDSA sign | **53.37 µs** | 121.72 µs | 182.81 µs | - | - | 126.82 µs | - |
| P-521 ECDSA verify | **186.40 µs** | 248.55 µs | - | - | - | 442.12 µs | - |
| P-521 ECDSA verify, DER signature | **185.97 µs** | 250.36 µs | 373.31 µs | - | - | 442.09 µs | - |
| RSA-2048 PSS sign | **162.79 µs** | 176.25 µs | 178.75 µs | 419.04 µs | 402.70 µs | 1.68 ms | 4.91 ms ✓ |
| RSA-2048 PSS verify | **6.72 µs** | 13.54 µs | 20.04 µs | 15.93 µs | 17.83 µs | 53.47 µs | 312.06 µs ✓ |
| RSA-2048 PKCS#1 sign | **162.25 µs** | 177.04 µs | 178.87 µs | 418.50 µs | 402.62 µs | 1.67 ms | - |
| RSA-2048 PKCS#1 verify | **6.29 µs** | 13.19 µs | 19.20 µs | 15.21 µs | 17.28 µs | 45.76 µs | - |
| P-256 ECDSA key load, PKCS#8 | **5.59 µs** ✓ | 7.43 µs | 28.82 µs | 8.65 µs | - | 112.96 µs | - |
| P-256 ECDSA key load, SEC 1 | **5.83 µs** ✓ | 7.36 µs | 8.44 µs | - | - | 112.38 µs | - |
| P-384 ECDSA key load, PKCS#8 | **18.06 µs** ✓ | 37.67 µs | 150.89 µs | 282.04 µs | - | 329.81 µs | - |
| P-384 ECDSA key load, SEC 1 | **18.02 µs** ✓ | 37.72 µs | 107.02 µs | - | - | 329.88 µs | - |
| ML-DSA-44 key generation | **12.78 µs** ✓ | 19.06 µs | 72.90 µs | - | - | 138.83 µs | 23.92 µs |
| ML-DSA-44 sign | **33.44 µs** ✓ | 62.42 µs | 402.69 µs | - | - | 441.53 µs | 67.58 µs |
| ML-DSA-44 verify | **4.61 µs** ✓ | 17.09 µs | 82.79 µs | - | - | 62.62 µs | 27.41 µs |
| ML-DSA-44 load and verify | **12.21 µs** ✓ | 17.34 µs | 86.89 µs | - | - | 106.49 µs | 27.67 µs |
| ML-DSA-65 key generation | **20.64 µs** ✓ | 32.43 µs | 125.58 µs | - | - | 222.51 µs | 43.76 µs |
| ML-DSA-65 sign | **45.12 µs** ✓ | 92.41 µs | 633.09 µs | - | - | 689.93 µs | 106.28 µs |
| ML-DSA-65 verify | **5.26 µs** ✓ | 27.94 µs | 127.23 µs | - | - | 87.11 µs | 47.45 µs |
| ML-DSA-65 load and verify | **18.86 µs** ✓ | 28.17 µs | 133.51 µs | - | - | 163.08 µs | 46.60 µs |
| ML-DSA-87 key generation | **31.92 µs** ✓ | 50.08 µs | 178.67 µs | - | - | 350.42 µs | 71.23 µs |
| ML-DSA-87 sign | **44.77 µs** ✓ | 115.22 µs | 676.30 µs | - | - | 776.09 µs | 137.75 µs |
| ML-DSA-87 verify | **6.98 µs** ✓ | 43.94 µs | 197.15 µs | - | - | 125.44 µs | 75.02 µs |
| ML-DSA-87 load and verify | **28.48 µs** ✓ | 44.21 µs | 203.58 µs | - | - | 252.24 µs | 76.41 µs |
| SLH-DSA-SHA2-128s key generation | **7.81 ms** ✓ | - | 26.48 ms | - | - | 22.92 ms | - |
| SLH-DSA-SHA2-128s sign | **59.38 ms** ✓ | - | 202.00 ms | - | - | 172.97 ms | - |
| SLH-DSA-SHA2-128s verify | **70.49 µs** ✓ | - | 198.41 µs | - | - | 171.91 µs | - |
| SLH-DSA-SHA2-128f key generation | **121.73 µs** ✓ | - | 413.41 µs | - | - | 356.32 µs | - |
| SLH-DSA-SHA2-128f sign | **2.88 ms** ✓ | - | 9.55 ms | - | - | 8.30 ms | - |
| SLH-DSA-SHA2-128f verify | **190.26 µs** ✓ | - | 554.17 µs | - | - | 477.09 µs | - |
| SLH-DSA-SHAKE-128f key generation | **203.27 µs** ✓ | - | 1.11 ms | - | - | 2.65 ms | - |
| SLH-DSA-SHAKE-128f sign | **4.79 ms** ✓ | - | 25.79 ms | - | - | 62.14 ms | - |
| SLH-DSA-SHAKE-128f verify | **391.52 µs** ✓ | - | 1.57 ms | - | - | 3.64 ms | - |
| SHA-256, 64 B | **49 ns** ✓ | 94 ns | 204 ns | 82 ns | 65 ns | 70 ns | 285 ns ✓ |
| SHA-256, 1350 B | **580 ns** ✓ | 626 ns | 729 ns | 614 ns | 603 ns | 596 ns | 3.01 µs ✓ |
| SHA-256, 16 KB | **6.75 µs** ✓ | 6.82 µs | 6.94 µs | 6.81 µs | 6.79 µs | 6.80 µs | 35.08 µs ✓ |
| SHA-512, 64 B | **133 ns** ✓ | 198 ns | 280 ns | 195 ns | 190 ns | 196 ns | 188 ns ✓ |
| SHA-512, 1350 B | **1.22 µs** ✓ | 1.75 µs | 1.37 µs | 1.75 µs | 1.72 µs | 1.75 µs | 1.92 µs ✓ |
| SHA-512, 16 KB | **14.05 µs** ✓ | 20.09 µs | 14.26 µs | 20.07 µs | 19.88 µs | 20.05 µs | 22.33 µs ✓ |
| HMAC-SHA256, 64 B | **131 ns** ✓ | 273 ns | 2.08 µs | 217 ns | 171 ns | 188 ns | 690 ns ✓ |
| HMAC-SHA256, 1350 B | **658 ns** ✓ | 800 ns | 2.60 µs | 749 ns | 694 ns | 716 ns | 3.41 µs ✓ |
| HMAC-SHA384, 64 B | **488 ns** ✓ | 782 ns | 2.53 µs | 732 ns | 698 ns | 714 ns | 702 ns |
| HMAC-SHA384, 1350 B | **1.58 µs** ✓ | 2.34 µs | 3.60 µs | 2.28 µs | 2.23 µs | 2.27 µs | 2.43 µs |
| HMAC-SHA512, 64 B | **486 ns** ✓ | 786 ns | 2.50 µs | 728 ns | 692 ns | 714 ns | 704 ns |
| HMAC-SHA512, 1350 B | **1.58 µs** ✓ | 2.34 µs | 3.58 µs | 2.28 µs | 2.23 µs | 2.27 µs | 2.43 µs |
| HKDF-SHA256 extract and expand | **272 ns** ✓ | 366 ns | 2.32 µs | 436 ns | - | 346 ns | 1.14 µs ✓ |
| HKDF-SHA256 expand | **87 ns** ✓ | 176 ns | 1.68 µs | 152 ns | - | 110 ns | 605 ns ✓ |
| HKDF-SHA384 extract and expand | **1.03 µs** ✓ | 1.43 µs | 3.19 µs | 1.50 µs | - | 1.42 µs | 1.47 µs |
| HKDF-SHA384 expand | **277 ns** ✓ | 715 ns | 2.15 µs | 405 ns | - | 374 ns | 757 ns |
| HKDF-SHA512 extract and expand | **1.02 µs** ✓ | 1.43 µs | 3.18 µs | 1.50 µs | - | 1.42 µs | 1.57 µs |
| HKDF-SHA512 expand | **269 ns** ✓ | 712 ns | 2.16 µs | 405 ns | - | 374 ns | 793 ns |
| SHA-1, 64 B | **41 ns** | 89 ns | - | 259 ns | - | 51 ns | - |
| SHA-1, 1350 B | **538 ns** | 580 ns | - | 2.36 µs | - | 549 ns | - |
| SHA-1, 16 KB | **6.31 µs** | 6.35 µs | - | 27.01 µs | - | 6.33 µs | - |
| MD5, 64 B | **139 ns** ✓ | 144 ns | - | - | - | 167 ns | - |
| MD5, 1350 B | **1.31 µs** ✓ | 1.32 µs | - | - | - | 1.65 µs | - |
| MD5, 16 KB | 15.19 µs ✓ | **15.10 µs** | - | - | - | 19.07 µs | - |
| HPKE X25519 sender setup | **14.24 µs** | 26.98 µs | - | - | - | 62.73 µs | 70.14 µs |
| HPKE X25519 recipient setup | **10.72 µs** | 26.59 µs | - | - | - | 50.24 µs | 67.23 µs |
| HPKE AES-128-GCM seal, 1350 B | **177 ns** | 332 ns | - | - | - | 591 ns | 3.67 µs |
| HPKE AES-128-GCM open, 1350 B | **225 ns** | 395 ns | - | - | - | 645 ns | 3.83 µs |
| AES-128 header protection | **4 ns** ✓ | 6 ns | - | 24 ns | - | - | - |
| AES-256 header protection | **4 ns** ✓ | 8 ns | - | 8 ns | - | - | - |
| ChaCha20 header protection | **66 ns** ✓ | 88 ns | - | 80 ns | - | - | - |
| full handshake, X25519MLKEM768 | **139.57 µs** | 291.19 µs | 586.02 µs | - | 230.86 µs | - | - |
| full handshake, X25519 | **119.93 µs** | 246.68 µs | 488.08 µs | 280.00 µs | 208.68 µs | - | - |
| full handshake, P-256 | **144.78 µs** | 284.31 µs | 527.73 µs | 274.44 µs | 245.09 µs | - | - |
| full handshake, Ed25519 certificate | **102.72 µs** | 206.76 µs | 564.91 µs | 263.93 µs | 161.85 µs | - | - |
| full handshake, RSA-2048 certificate | **238.43 µs** | 346.91 µs | 561.80 µs | 622.31 µs | 539.82 µs | - | - |
| full handshake, X25519, every logical CPU | **13.73 µs** | 29.82 µs | 63.12 µs | 32.60 µs | 25.58 µs | - | - |
| resumed handshake, X25519 | **48.91 µs** | 122.37 µs | 310.74 µs | 150.45 µs | 73.70 µs | - | - |
| resumed handshake, X25519, every logical CPU | **5.54 µs** | 15.50 µs | 46.33 µs | 17.74 µs | 8.48 µs | - | - |
| 1 MB transfer, AES-128-GCM | **208.09 µs** | 224.73 µs | 251.50 µs | 241.58 µs | 237.71 µs | - | - |
| 1 MB transfer, AES-256-GCM | **228.34 µs** | 248.31 µs | 275.03 µs | 264.31 µs | 262.15 µs | - | - |
| 1 MB transfer, ChaCha20-Poly1305 | **571.44 µs** | 677.96 µs | 574.99 µs | 676.70 µs | 1.37 ms | - | - |
| one record, AES-128-GCM, 64 B | **252 ns** | 313 ns | 637 ns | 315 ns | 393 ns | - | - |
| one record, AES-128-GCM, 256 B | **303 ns** | 381 ns | 700 ns | 350 ns | 411 ns | - | - |
| one record, AES-128-GCM, 1 KB | **455 ns** | 589 ns | 915 ns | 510 ns | 562 ns | - | - |
| one record, ChaCha20-Poly1305, 64 B | **407 ns** | 430 ns | 1.23 µs | 423 ns | 629 ns | - | - |
| one record, ChaCha20-Poly1305, 256 B | **532 ns** | 545 ns | 1.28 µs | 534 ns | 1.07 µs | - | - |
| one record, ChaCha20-Poly1305, 1 KB | 1.15 µs | 1.09 µs | 1.61 µs | **1.07 µs** | 1.86 µs | - | - |
| XChaCha20-Poly1305 seal, 32 B | **226 ns** ◐ | 253 ns | - | - | 322 ns | 1.32 µs | 310 ns ◐ |
| XChaCha20-Poly1305 seal, 1350 B | **638 ns** ✓ | 658 ns | - | - | 1.19 µs | 2.05 µs | 2.46 µs ◐ |
| XChaCha20-Poly1305 seal, 16 KB | **3.87 µs** ✓ | 4.73 µs | - | - | 10.09 µs | 9.60 µs | 26.64 µs ◐ |
| SHA3-256, 64 B | **233 ns** ✓ | 255 ns | 389 ns | - | - | 268 ns | 261 ns |
| SHA3-256, 1350 B | **2.07 µs** ✓ | 2.09 µs | 2.17 µs | - | - | 2.52 µs | 2.38 µs |
| SHA3-256, 16 KB | 24.73 µs ✓ | 24.72 µs | **24.09 µs** | - | - | 30.12 µs | 28.48 µs |
| SHA3-512, 64 B | **232 ns** ✓ | 257 ns | 400 ns | - | - | 263 ns | 261 ns |
| SHA3-512, 1350 B | **3.90 µs** ✓ | 3.98 µs | 3.92 µs | - | - | 4.71 µs | 4.65 µs |
| SHA3-512, 16 KB | 46.35 µs ✓ | 46.39 µs | **44.82 µs** | - | - | 56.26 µs | 55.58 µs |
| X-Wing key generation | **9.16 µs** ✓ | - | - | - | - | 65.23 µs | 48.25 µs |
| X-Wing encapsulate | **17.61 µs** | - | - | - | - | 108.17 µs | 77.66 µs |
| X-Wing decapsulate | **14.48 µs** | - | - | - | - | 174.68 µs | 95.61 µs |
| Blind RSA-2048 blind | **48.87 µs** | - | - | - | - | 322.80 µs | - |
| Blind RSA-2048 sign | **162.14 µs** | - | - | - | - | 1.67 ms | - |
| Blind RSA-2048 finalize | **7.23 µs** | - | - | - | - | 52.78 µs | - |
| Blind RSA-2048 verify | **6.41 µs** | - | - | - | - | 47.27 µs | - |
| OPRF ristretto255 blind | 37.10 µs ✓ | - | - | - | - | **32.68 µs** | - |
| OPRF ristretto255 evaluate | 27.52 µs ✓ | - | - | - | - | **27.00 µs** | - |
| OPRF ristretto255 finalize | **28.84 µs** ✓ | - | - | - | - | 40.00 µs | - |
| VOPRF P-384 blind | **127.02 µs** ✓ | - | - | - | - | 700.48 µs | - |
| VOPRF P-384 evaluate | **453.21 µs** ✓ | - | - | - | - | 3.04 ms | - |
| VOPRF P-384 finalize | **602.12 µs** ✓ | - | - | - | - | 4.22 ms | - |
| ECVRF edwards25519 prove | **76.21 µs** ✓ | - | - | - | - | 96.33 µs | - |
| ECVRF edwards25519 verify | **59.53 µs** ✓ | - | - | - | - | 106.09 µs | - |
| ECVRF P-256 prove | **81.67 µs** ✓ | - | - | - | - | 504.61 µs | - |
| ECVRF P-256 verify | **87.69 µs** ✓ | - | - | - | - | 651.14 µs | - |
| SPAKE2+ P-256 prover share | **22.64 µs** | - | - | - | - | 376.80 µs | - |
| SPAKE2+ P-256 verifier share and confirmation | **102.81 µs** | - | - | - | - | 944.25 µs | - |
| SPAKE2+ P-256 prover confirmation and key | **80.41 µs** | - | - | - | - | 567.98 µs | - |
| SPAKE2+ P-256 verifier key | **43 ns** | - | - | - | - | 104 ns | - |
| Argon2id 16 MiB t=1 p=1 | **2.20 ms** | - | 5.89 ms | - | - | 4.03 ms | - |
| Argon2id 64 MiB t=3 p=4 | **48.31 ms** | - | 87.71 ms | - | - | 67.63 ms | - |

</details>

<details>
<summary>aarch64 · all operations</summary>

| Operation | rind | aws-lc-rs | OpenSSL | ring | graviola | RustCrypto + dalek | libcrux |
|---|---:|---:|---:|---:|---:|---:|---:|
| AES-128-GCM seal, 32 B | **85 ns** ✓ | 185 ns | 303 ns | 174 ns | 155 ns | 205 ns | 931 ns |
| AES-128-GCM seal, 1350 B | **860 ns** ✓ | 1.06 µs | 1.20 µs | 1.07 µs | 952 ns | 1.22 µs | 12.82 µs |
| AES-128-GCM seal, 16 KB | **8.55 µs** ✓ | 10.71 µs | 10.88 µs | 10.69 µs | 9.10 µs | 12.17 µs | 144.58 µs |
| AES-128-GCM open, 32 B | **84 ns** ✓ | 195 ns | 310 ns | 209 ns | 165 ns | 214 ns | 1.05 µs |
| AES-128-GCM open, 1350 B | **874 ns** ✓ | 1.08 µs | 1.18 µs | 1.07 µs | 986 ns | 1.26 µs | 12.84 µs |
| AES-128-GCM open, 16 KB | **8.89 µs** ✓ | 10.87 µs | 10.66 µs | 10.79 µs | 9.62 µs | 12.67 µs | 144.60 µs |
| AES-256-GCM seal, 32 B | **90 ns** ✓ | 198 ns | 312 ns | 180 ns | 165 ns | 212 ns | 1.42 µs |
| AES-256-GCM seal, 1350 B | **976 ns** ✓ | 1.18 µs | 1.31 µs | 1.18 µs | 1.15 µs | 1.34 µs | 19.46 µs |
| AES-256-GCM seal, 16 KB | **9.99 µs** ✓ | 11.96 µs | 12.08 µs | 11.96 µs | 11.32 µs | 13.45 µs | 218.06 µs |
| AES-256-GCM open, 32 B | **91 ns** ✓ | 206 ns | 317 ns | 210 ns | 168 ns | 223 ns | 1.48 µs |
| AES-256-GCM open, 1350 B | **1.03 µs** ✓ | 1.21 µs | 1.31 µs | 1.20 µs | 1.17 µs | 1.38 µs | 19.71 µs |
| AES-256-GCM open, 16 KB | **10.60 µs** ✓ | 12.28 µs | 12.18 µs | 12.17 µs | 11.79 µs | 14.01 µs | 218.47 µs |
| ChaCha20-Poly1305 seal, 32 B | **534 ns** ✓ | 558 ns | 857 ns | 540 ns | 574 ns | 1.24 µs | 726 ns ✓ |
| ChaCha20-Poly1305 seal, 1350 B | **3.18 µs** ✓ | 3.27 µs | 4.00 µs | 3.24 µs | 4.65 µs | 7.51 µs | 7.44 µs ✓ |
| ChaCha20-Poly1305 seal, 16 KB | **29.27 µs** ✓ | 32.18 µs | 37.54 µs | 32.16 µs | 48.92 µs | 61.43 µs | 80.16 µs ✓ |
| X25519 | 75.94 µs ✓ | 96.10 µs ◐ | 145.48 µs | 116.72 µs | **75.74 µs** ◐ | 131.96 µs | 176.41 µs ✓ |
| P-256 ECDH | **122.42 µs** ✓ | 164.13 µs | 222.14 µs | 135.52 µs | 139.25 µs | 671.54 µs | 680.94 µs ✓ |
| P-384 ECDH | **416.58 µs** ✓ | 563.58 µs | 3.41 ms | 1.62 ms | 709.98 µs | 2.15 ms | - |
| P-521 ECDH | **707.44 µs** | 1.09 ms | 8.36 ms | - | - | 1.75 ms | - |
| ML-KEM-768 key generation | **32.13 µs** ✓ | 37.12 µs | 74.81 µs | - | 33.52 µs | 115.02 µs | 84.60 µs |
| ML-KEM-768 encapsulate | **32.39 µs** ? | 39.53 µs | 74.44 µs | - | 36.64 µs | 126.30 µs | 78.23 µs |
| ML-KEM-768 decapsulate | **21.19 µs** ✓ | 45.62 µs | 62.37 µs | - | 22.65 µs | 159.53 µs | 83.25 µs |
| ML-KEM-1024 key generation | **48.82 µs** ✓ | 55.69 µs | - | - | - | - | 117.07 µs |
| ML-KEM-1024 encapsulate | **48.20 µs** ? | 59.56 µs | - | - | - | - | 105.09 µs |
| ML-KEM-1024 decapsulate | **27.84 µs** ✓ | 68.01 µs | - | - | - | - | 111.47 µs |
| ML-KEM-512 key generation | **19.52 µs** ✓ | 22.67 µs | - | - | - | - | 44.68 µs |
| ML-KEM-512 encapsulate | **20.26 µs** ? | 25.24 µs | - | - | - | - | 41.90 µs |
| ML-KEM-512 decapsulate | **16.47 µs** ✓ | 29.32 µs | - | - | - | - | 45.50 µs |
| Ed25519 sign | **17.54 µs** ✓ | 24.10 µs ◐ | 55.95 µs | 38.76 µs | 18.03 µs ◐ | 35.26 µs | 118.09 µs ✓ |
| Ed25519 verify | **59.61 µs** ✓ | 124.00 µs ◐ | 173.26 µs | 98.10 µs | 81.61 µs ◐ | 89.57 µs | 148.20 µs ✓ |
| P-256 ECDSA sign | **28.55 µs** ✓ | 37.44 µs | 55.18 µs | 39.50 µs | 36.52 µs | 155.02 µs | 245.10 µs ✓ |
| P-256 ECDSA verify | **103.36 µs** ✓ | 120.70 µs | 184.77 µs | 124.85 µs | 126.90 µs | 586.33 µs | 573.54 µs ✓ |
| P-384 ECDSA sign | **87.04 µs** ✓ | 211.33 µs | 1.76 ms | 876.42 µs | 374.49 µs | 461.89 µs | - |
| P-384 ECDSA verify | **394.70 µs** ✓ | 573.24 µs | 1.50 ms | 1.58 ms | 695.97 µs | 1.90 ms | - |
| P-521 ECDSA sign | **181.76 µs** | 460.65 µs | 4.41 ms | - | - | 389.09 µs | - |
| P-521 ECDSA verify | **621.74 µs** | 1.13 ms | 3.45 ms | - | - | 1.33 ms | - |
| RSA-2048 PSS sign | **1.40 ms** | 2.57 ms | 1.72 ms | 1.65 ms | 2.60 ms | 5.37 ms | 19.71 ms ✓ |
| RSA-2048 PSS verify | **42.32 µs** | 72.23 µs | 76.44 µs | 55.14 µs | 84.92 µs | 170.44 µs | 1.24 ms ✓ |
| RSA-2048 PKCS#1 sign | **1.40 ms** | 2.57 ms | 1.71 ms | 1.65 ms | 2.60 ms | 5.36 ms | - |
| RSA-2048 PKCS#1 verify | **40.89 µs** | 70.72 µs | 72.67 µs | 53.39 µs | 83.60 µs | 140.59 µs | - |
| ML-DSA-65 key generation | **125.35 µs** ✓ | 147.47 µs | 365.62 µs | - | - | 597.28 µs | 278.81 µs |
| ML-DSA-65 sign | **210.06 µs** ✓ | 347.74 µs | 1.84 ms | - | - | 1.67 ms | 683.87 µs |
| ML-DSA-65 verify | **23.11 µs** ✓ | 138.39 µs | 378.87 µs | - | - | 231.83 µs | 250.93 µs |
| ML-DSA-65 load and verify | **110.11 µs** ✓ | 138.92 µs | 397.92 µs | - | - | 424.64 µs | 251.15 µs |
| SLH-DSA-SHA2-128s key generation | **23.70 ms** ✓ | - | 75.58 ms | - | - | 49.61 ms | - |
| SLH-DSA-SHA2-128s sign | **182.63 ms** ✓ | - | 578.04 ms | - | - | 389.47 ms | - |
| SLH-DSA-SHA2-128s verify | **213.30 µs** ✓ | - | 578.59 µs | - | - | 360.32 µs | - |
| SLH-DSA-SHA2-128f key generation | **375.40 µs** ✓ | - | 1.20 ms | - | - | 798.24 µs | - |
| SLH-DSA-SHA2-128f sign | **8.82 ms** ✓ | - | 27.82 ms | - | - | 18.55 ms | - |
| SLH-DSA-SHA2-128f verify | **601.74 µs** ✓ | - | 1.70 ms | - | - | 1.11 ms | - |
| SLH-DSA-SHAKE-128f key generation | **2.01 ms** ✓ | - | 3.26 ms | - | - | 6.09 ms | - |
| SLH-DSA-SHAKE-128f sign | **47.03 ms** ✓ | - | 75.79 ms | - | - | 141.68 ms | - |
| SLH-DSA-SHAKE-128f verify | **2.92 ms** ✓ | - | 4.57 ms | - | - | 8.42 ms | - |
| SHA-256, 64 B | 180 ns ✓ | 254 ns | 717 ns | 215 ns | **168 ns** | 211 ns | 767 ns ✓ |
| SHA-256, 1350 B | **1.54 µs** ✓ | 1.61 µs | 2.06 µs | 1.57 µs | 1.91 µs | 1.76 µs | 8.18 µs ✓ |
| SHA-256, 16 KB | **17.23 µs** ✓ | 17.29 µs | 17.79 µs | 17.26 µs | 22.32 µs | 19.97 µs | 95.32 µs ✓ |
| SHA-512, 64 B | **458 ns** ✓ | 562 ns | 1.04 µs | 513 ns | 631 ns | 491 ns | 509 ns ✓ |
| SHA-512, 1350 B | **4.57 µs** ✓ | 4.66 µs | 5.15 µs | 4.61 µs | 6.45 µs | 4.71 µs | 5.29 µs ✓ |
| SHA-512, 16 KB | 53.22 µs ✓ | **53.11 µs** | 53.92 µs | 53.26 µs | 74.97 µs | 54.59 µs | 61.72 µs ✓ |
| HMAC-SHA256, 64 B | **402 ns** ✓ | 805 ns | 7.63 µs | 534 ns | 485 ns | 523 ns | 1.88 µs ✓ |
| HMAC-SHA256, 1350 B | **1.75 µs** ✓ | 2.15 µs | 9.03 µs | 1.89 µs | 2.25 µs | 2.09 µs | 9.28 µs ✓ |
| HKDF-SHA256 extract and expand | **779 ns** ✓ | 1.19 µs | 8.44 µs | 1.02 µs | - | 939 ns | 3.16 µs ✓ |
| HKDF-SHA256 expand | **238 ns** ✓ | 519 ns | 6.13 µs | 333 ns | - | 273 ns | 1.63 µs ✓ |
| HPKE X25519 sender setup | **80.24 µs** | 105.72 µs | - | - | - | 169.96 µs | 200.29 µs |
| HPKE X25519 recipient setup | **62.70 µs** | 105.21 µs | - | - | - | 135.52 µs | 191.56 µs |
| HPKE AES-128-GCM seal, 1350 B | **921 ns** | 1.57 µs | - | - | - | 1.31 µs | 13.10 µs |
| HPKE AES-128-GCM open, 1350 B | **1.02 µs** | 1.90 µs | - | - | - | 1.44 µs | 13.51 µs |
| AES-128 header protection | 18 ns ✓ | **17 ns** | - | 28 ns | - | - | - |
| AES-256 header protection | **21 ns** ✓ | 21 ns | - | 32 ns | - | - | - |
| ChaCha20 header protection | **212 ns** ✓ | 260 ns | - | 237 ns | - | - | - |
| full handshake, X25519MLKEM768 | **738.37 µs** | 1.03 ms | 2.12 ms | - | 830.62 µs | - | - |
| full handshake, X25519 | **621.78 µs** | 855.62 µs | 1.83 ms | 841.75 µs | 701.18 µs | - | - |
| full handshake, P-256 | **720.58 µs** | 1.00 ms | 2.04 ms | 882.89 µs | 833.38 µs | - | - |
| full handshake, Ed25519 certificate | **498.40 µs** | 833.81 µs | 1.77 ms | 761.90 µs | 556.30 µs | - | - |
| full handshake, RSA-2048 certificate | **1.82 ms** | 3.26 ms | 3.21 ms | 2.25 ms | 3.16 ms | - | - |
| full handshake, X25519, every logical CPU | **161.43 µs** | 878.69 µs | 1.85 ms | 220.61 µs | 181.88 µs | - | - |
| resumed handshake, X25519 | 263.38 µs | 437.84 µs | 1.21 ms | 421.50 µs | **262.28 µs** | - | - |
| resumed handshake, X25519, every logical CPU | **52.71 µs** | 117.30 µs | 1.22 ms | 82.31 µs | 53.20 µs | - | - |
| 1 MB transfer, AES-128-GCM | **1.34 ms** | 1.61 ms | 1.70 ms | 1.60 ms | 1.42 ms | - | - |
| 1 MB transfer, AES-256-GCM | **1.54 ms** | 1.79 ms | 1.88 ms | 1.78 ms | 1.71 ms | - | - |
| 1 MB transfer, ChaCha20-Poly1305 | **4.11 ms** | 4.40 ms | 5.21 ms | 4.39 ms | 6.48 ms | - | - |
| one record, AES-128-GCM, 64 B | **757 ns** | 1.02 µs | 2.52 µs | 1.00 µs | 996 ns | - | - |
| one record, AES-128-GCM, 256 B | **1.09 µs** | 1.28 µs | 2.77 µs | 1.26 µs | 1.20 µs | - | - |
| one record, AES-128-GCM, 1 KB | **2.11 µs** | 2.44 µs | 4.04 µs | 2.40 µs | 2.20 µs | - | - |
| one record, ChaCha20-Poly1305, 64 B | **1.64 µs** | 1.72 µs | 3.95 µs | 1.67 µs | 2.24 µs | - | - |
| one record, ChaCha20-Poly1305, 256 B | **2.92 µs** | 2.97 µs | 5.00 µs | 2.93 µs | 3.25 µs | - | - |
| one record, ChaCha20-Poly1305, 1 KB | **5.91 µs** | 6.10 µs | 8.57 µs | 6.08 µs | 7.93 µs | - | - |
| XChaCha20-Poly1305 seal, 32 B | 1.46 µs ✓ | **1.46 µs** | - | - | 1.47 µs | 2.13 µs | 1.62 µs ◐ |
| XChaCha20-Poly1305 seal, 1350 B | **4.10 µs** ✓ | 4.17 µs | - | - | 5.51 µs | 8.49 µs | 8.48 µs ◐ |
| XChaCha20-Poly1305 seal, 16 KB | **30.22 µs** ✓ | 33.09 µs | - | - | 49.20 µs | 63.54 µs | 81.53 µs ◐ |
| SHA3-256, 64 B | **555 ns** ✓ | 737 ns | 1.29 µs | - | - | 625 ns | 603 ns |
| SHA3-256, 1350 B | **5.05 µs** ✓ | 5.83 µs | 6.33 µs | - | - | 5.85 µs | 5.74 µs |
| SHA3-256, 16 KB | **60.35 µs** ✓ | 68.50 µs | 68.43 µs | - | - | 70.18 µs | 69.12 µs |
| SHA3-512, 64 B | **555 ns** ✓ | 736 ns | 1.28 µs | - | - | 635 ns | 600 ns |
| SHA3-512, 1350 B | **9.50 µs** ✓ | 10.86 µs | 11.28 µs | - | - | 11.00 µs | 11.04 µs |
| SHA3-512, 16 KB | **113.06 µs** ✓ | 128.38 µs | 127.16 µs | - | - | 131.77 µs | 131.76 µs |
| X-Wing key generation | **50.73 µs** ✓ | - | - | - | - | 149.50 µs | 174.21 µs |
| X-Wing encapsulate | **110.09 µs** ? | - | - | - | - | 259.79 µs | 259.21 µs |
| X-Wing decapsulate | **80.46 µs** ✓ | - | - | - | - | 400.69 µs | 337.03 µs |
| Blind RSA-2048 blind | **166.72 µs** | - | - | - | - | 1.21 ms | - |
| Blind RSA-2048 sign | **1.40 ms** | - | - | - | - | 5.35 ms | - |
| Blind RSA-2048 finalize | **41.53 µs** | - | - | - | - | 167.01 µs | - |
| Blind RSA-2048 verify | **39.28 µs** | - | - | - | - | 144.91 µs | - |
| OPRF ristretto255 blind | **108.07 µs** ✓ | - | - | - | - | 129.19 µs | - |
| OPRF ristretto255 evaluate | **83.49 µs** ✓ | - | - | - | - | 104.77 µs | - |
| OPRF ristretto255 finalize | **87.43 µs** ✓ | - | - | - | - | 129.24 µs | - |
| VOPRF P-384 blind | **423.97 µs** ✓ | - | - | - | - | 2.08 ms | - |
| VOPRF P-384 evaluate | **1.53 ms** ✓ | - | - | - | - | 8.98 ms | - |
| VOPRF P-384 finalize | **2.19 ms** ✓ | - | - | - | - | 12.50 ms | - |
| ECVRF edwards25519 prove | **222.64 µs** ✓ | - | - | - | - | 319.10 µs | - |
| ECVRF edwards25519 verify | **289.05 µs** ✓ | - | - | - | - | 371.47 µs | - |
| ECVRF P-256 prove | **260.55 µs** ✓ | - | - | - | - | 1.46 ms | - |
| ECVRF P-256 verify | **352.03 µs** ✓ | - | - | - | - | 1.88 ms | - |
| SPAKE2+ P-256 prover share | **131.10 µs** | - | - | - | - | 1.09 ms | - |
| SPAKE2+ P-256 verifier share and confirmation | **446.74 µs** | - | - | - | - | 2.73 ms | - |
| SPAKE2+ P-256 prover confirmation and key | **316.15 µs** | - | - | - | - | 1.64 ms | - |
| SPAKE2+ P-256 verifier key | **147 ns** | - | - | - | - | 210 ns | - |
| Argon2id 16 MiB t=1 p=1 | **15.11 ms** | - | 19.58 ms | - | - | 16.25 ms | - |
| Argon2id 64 MiB t=3 p=4 | **216.90 ms** | - | 260.78 ms | - | - | 236.23 ms | - |

</details>

<details>
<summary>Compare build tools, algorithms and proof coverage</summary>

| Library | Build tools beyond rustc | Lacks, of the 26 algorithms benchmarked | Formally verified |
|---|---|---|---|
| rind | [none](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#build-cost) | none | [all: MD5; aarch64: AES-GCM (some CPUs), ChaCha20-Poly1305 (some CPUs), XChaCha20-Poly1305 (some CPUs), SHA-256 (some CPUs), SHA-512 (some CPUs), SHA-3, HMAC (some CPUs), HKDF (some CPUs), X25519 (some CPUs), Ed25519 (some CPUs), P-256 (some CPUs), P-384, P-521, ML-KEM (some CPUs, some operations), X-Wing (some CPUs), ML-DSA, OPRF (some CPUs), VRF (some CPUs), SLH-DSA (some CPUs); armv7: AES-GCM, ChaCha20-Poly1305, XChaCha20-Poly1305, SHA-256, SHA-1, HMAC (some operations), X25519, Ed25519; portable: SHA-256, SHA-512, SHA-3, HMAC, HKDF, ML-KEM; x86_64: AES-GCM (some CPUs), ChaCha20-Poly1305 (some CPUs, some operations), XChaCha20-Poly1305 (some CPUs, some operations), SHA-256 (some CPUs), SHA-512 (some CPUs), SHA-3, HMAC (some CPUs), HKDF (some CPUs), X25519 (some CPUs), Ed25519 (some CPUs), P-256, P-384, P-521, RSA (some CPUs), ML-KEM (some CPUs, some operations), X-Wing, ML-DSA (some CPUs), OPRF (some CPUs), VRF (some CPUs), SLH-DSA (some CPUs)](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#verified-code) |
| [aws-lc-rs](https://github.com/aws/aws-lc-rs) | [cc](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#build-cost) | XChaCha20-Poly1305 (aws-lc has it, through aws-lc-sys), X-Wing, Blind RSA, OPRF, VRF, SPAKE2+, Argon2id, SLH-DSA | [x86_64: SHA-512 (some CPUs)](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#verified-code) |
| [OpenSSL](https://github.com/sfackler/rust-openssl) | [cc, pkg-config](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#build-cost) | XChaCha20-Poly1305, SHA-1, MD5, X-Wing, HPKE (OpenSSL has it, but the openssl crate does not), Blind RSA, OPRF, VRF, SPAKE2+ | [none](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#verified-code) |
| [ring](https://github.com/briansmith/ring) | [cc](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#build-cost) | XChaCha20-Poly1305, SHA-3, MD5, P-521, ML-KEM, X-Wing, ML-DSA, HPKE, Blind RSA, OPRF, VRF, SPAKE2+, Argon2id, SLH-DSA | [none](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#verified-code) |
| [RustCrypto + dalek](https://github.com/RustCrypto) | [none](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#build-cost) | none | [none](https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#verified-code) |

</details>
<!-- end comparison -->

[Explore all timings][times] · [Methodology][method] · [Where other libraries win][gaps]

## Supported algorithms

| Use | Algorithms |
| --- | --- |
| Authenticated encryption | AES-128/192/256-GCM, ChaCha20-Poly1305, XChaCha20-Poly1305 |
| Ciphers and key wrapping | AES block, AES-CTR, AES-CBC, AES-KW, AES-KWP, ChaCha20, QUIC header protection |
| Public-key encryption | HPKE, RSA-OAEP |
| Key agreement | X25519, ECDH on P-256, P-384 and P-521 |
| Signatures | Ed25519, ECDSA on P-256, P-384 and P-521, RSA-PSS, RSA PKCS#1 v1.5 |
| Post-quantum signatures | ML-DSA-44/65/87, SLH-DSA (all 12 parameter sets) |
| Key encapsulation | ML-KEM-512/768/1024, X-Wing |
| Hybrid TLS groups in rustls | X25519MLKEM768, secp256r1MLKEM768 |
| Hashes and MACs | SHA-256, SHA-384, SHA-512, SHA-512/256, SHA3-256/384/512, HMAC |
| Key derivation and passwords | HKDF, PBKDF2, Argon2id |
| Protocols | Blind RSA, FROST, OPRF, VOPRF, ECVRF, SPAKE2+, OPAQUE |
| Legacy compatibility | MD5, SHA-1 |

## Use Rind

Rind builds with the Rust toolchain alone. To switch, find your library
below and update `[dependencies]` in `Cargo.toml`. Or use the [Rust API][docs] directly.

### ring

Replace the dependency and keep your `ring` imports.

```toml
ring = { package = "rind-ring", version = "0.17" }
```

### aws-lc-rs

Replace the dependency and keep your `aws_lc_rs` imports.

```toml
aws-lc-rs = { package = "rind-aws-lc-rs", version = "1" }
```

### rustls

Disable the default provider and install Rind’s provider once at startup.

```toml
rustls = { version = "0.23", default-features = false, features = ["std", "tls12"] }
rind-rustls = "0.23"
```

```rust,ignore
rind_rustls::default_provider().install_default().unwrap();
```

### rcgen

Use `rind_rcgen::KeyPair` to generate keys. Set certificate serial numbers explicitly.

```toml
rcgen = { version = "0.14", default-features = false }
rind-rcgen = "0.14"
```

[ring compatibility][rind-ring] · [aws-lc-rs compatibility][rind-aws-lc-rs] ·
[rustls][rind-rustls] · [rcgen][rind-rcgen] · [All migration guides][switch] · [Build times and binary sizes][build-cost]

### Rust API

```sh
cargo add rind
```

Sign and verify a message with the [Rust API][docs].

```rust
use rind::ecdsa::{KeyPair, PublicKey, sign, verify};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let key_pair = KeyPair::generate(&sign::P256_SHA256_ASN1)?;
    let signature = key_pair.sign(b"hello")?;

    let encoded = key_pair.public_key().as_ref();
    let public_key = PublicKey::new(&verify::P256_SHA256_ASN1, encoded)?;
    public_key.verify(b"hello", signature.as_ref())?;
    Ok(())
}
```

### With an agent

Paste this into your coding agent in the repository you want to migrate.

```text
Move this repository from ring or aws-lc-rs to rind, following
https://raw.githubusercontent.com/kixel-ai/rind/main/MIGRATE.md
```

The agent compares builds, benchmarks and tests on a local branch.
For a manual migration, see the [API mapping][migrating].

## Before you depend on it

Proof coverage depends on the operation, CPU and operating system.
Rind was built with AI coding agents. It has had no independent security
audit and has no FIPS 140-3 validation.

### Compared with the alternatives

For FIPS deployments, check [AWS-LC’s certificates][aws-lc-fips] or
[OpenSSL’s validated provider][openssl-fips]. Independent audits have covered
[ring as part of rustls][rustls-audit] and RustCrypto’s
[AES-GCM][rustcrypto-aes-gcm] and [ChaCha20-Poly1305][rustcrypto-chacha].

## Security

[Report a vulnerability privately][security] or start a review with the
[threat model][audit]. [Testing][testing] covers known vectors, comparisons
against independent implementations and checks for secret-dependent branches
and memory accesses. Argon2id uses the data-dependent addressing its standard
specifies.

### Wiping keys

Rind wipes keys, keyed state and private-key-derived heap scratch on drop.
This limits how long secrets stay in freed memory. Messages, digest contexts
and stack copies generally remain untouched.

### Data-independent timing

On Arm CPUs with DIT, Rind enables it while handling secrets and restores
it on return. To pay that cost once per batch, hold a guard on the calling
thread.

```rust
let _dit = rind::cpu::Dit::hold();
```

## Supplying randomness

No rind call takes a random source: every random byte rind draws comes from
[getrandom](https://docs.rs/getrandom/0.4) 0.4's `getrandom::fill`. An
application that treats its CSPRNG as a port, as a sandbox, a JavaScript
host, or a hexagonal design does, plugs its source into getrandom once for
the whole build, and rind then makes no system call for randomness of its
own.

- To draw from a JavaScript host's Web Crypto (`crypto.getRandomValues`,
  in the browser or Node 19 or later, on `wasm32-unknown-unknown`), turn on
  getrandom's `wasm_js` feature:
  `getrandom = { version = "0.4", features = ["wasm_js"] }`.
- To draw from the application's own source, on any target, use getrandom's
  custom backend, which calls a function the application defines. Set its
  cfg for the whole build, in `.cargo/config.toml` (or as `RUSTFLAGS`):

  ```toml
  [build]
  rustflags = ['--cfg', 'getrandom_backend="custom"']
  ```

  Cargo reads rustflags from one place only: `CARGO_ENCODED_RUSTFLAGS`,
  then `RUSTFLAGS`, then a `[target]` table's, then `[build]`'s, so either
  variable set in CI drops this cfg, and getrandom quietly draws from the
  operating system again.
  Put the cfg wherever the build takes its flags from.

  Then, with `getrandom = "0.4.4"` as a dependency (earlier 0.4 releases
  fail to compile on `wasm32-unknown-unknown` when `wasm_js` is also on, as
  `rind-ring`'s `wasm32_unknown_unknown_js` feature turns it on), define the
  function once, in the binary:

  ```rust
  #[unsafe(no_mangle)]
  unsafe extern "Rust" fn __getrandom_v03_custom(
      dest: *mut u8,
      len: usize,
  ) -> Result<(), getrandom::Error> {
      // SAFETY: getrandom passes `len` writable bytes, which may be
      // uninitialized, so they are zeroed before becoming a slice.
      let buf = unsafe {
          core::ptr::write_bytes(dest, 0, len);
          core::slice::from_raw_parts_mut(dest, len)
      };
      fill_from_port(buf)
  }

  // The application's CSPRNG, which must fill all of `buf` or fail.
  fn fill_from_port(buf: &mut [u8]) -> Result<(), getrandom::Error> {
      unimplemented!("fill {} bytes from the host", buf.len())
  }
  ```

  A build that sets the cfg without defining the function fails to link.

Keys can also come from bytes the application supplies, with no draw at
all, through constructors such as `ed25519::KeyPair::from_seed`,
`ml_dsa::KeyPair::from_seed`, `kem::DecapsulationKey::from_seed` (ML-KEM
and X-Wing), `vrf::KeyPair::from_seed`, `hpke::PrivateKey::derive`,
`agreement::PrivateKey::from_scalar`, and
`ecdsa::KeyPair::from_scalar_and_public_key`. ML-KEM can also
encapsulate from 32 fresh random bytes the caller draws, with
`kem::Message::from_random_bytes(&mut bytes).encapsulate(&key)` in place of
`EncapsulationKey::encapsulate`'s own draw. The other calls that need
fresh randomness, such as signing with ECDSA, ML-DSA, or RSA-PSS,
encapsulating with X-Wing, or sealing with a random nonce, still draw
through getrandom: none has a variant taking the nonce or salt from the
caller, since a reused or biased ECDSA nonce leaks the key.

## Versions

Rind requires Rust 1.90 or later. Before 1.0, minor releases can break the
API. Patch releases preserve it. Each adapter tracks the version of the
library it supports. See [stability][stability], [supported releases][supported-versions]
and [platforms][platforms].

## Contributing

[Build and test Rind][contributing] · [Browse the roadmap][quests] ·
[Architecture][architecture] · [Algorithm sources][algorithms] · [Launch post][launch-post]

## Built on great work

Rind began as a fork of Joe Birr-Pixton’s [Graviola]. Its Rust-only build
and API design shaped Rind. [aws-lc-rs] is our reference for behavior and
performance. We build on the work of [s2n-bignum], [PyCA][pyca],
[HACL\*], [libcrux], [fiat-crypto] and [many other contributors][sources].

## License

Rind’s own code is available under Apache-2.0 OR ISC OR MIT-0. Third-party
code retains its original licenses, listed in [LICENSE].

[lean]: https://lean-lang.org/
[theorem]: https://github.com/kixel-ai/rind/blob/main/proofs/Rind/X86_64/AesGcmApi.lean
[ct-proof]: https://github.com/kixel-ai/rind/blob/main/proofs/Rind/X86_64/AesGcmAvx2Asm.lean
[bounds-proof]: https://github.com/kixel-ai/rind/blob/main/proofs/Rind/X86_64/AesGcmAvx2Update.lean
[wipe-proof]: https://github.com/kixel-ai/rind/blob/main/proofs/Rind/X86_64/VgMlKem768Ct.lean
[coverage]: https://rind.kixel.me/verified
[times]: https://rind.kixel.me/benchmarks
[method]: https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#methodology
[trust]: https://github.com/kixel-ai/rind/blob/main/proofs/README.md#trust-base
[switch]: https://rind.kixel.me/from
[Graviola]: https://github.com/ctz/graviola
[aws-lc-rs]: https://github.com/aws/aws-lc-rs
[aws-lc-fips]: https://github.com/aws/aws-lc/blob/main/crypto/fipsmodule/FIPS.md#validations
[openssl-fips]: https://openssl-library.org/source/
[rustls-audit]: https://github.com/rustls/rustls/blob/main/audit/TLS-01-report.pdf
[rustcrypto-aes-gcm]: https://github.com/RustCrypto/AEADs/tree/master/aes-gcm#security-notes
[rustcrypto-chacha]: https://github.com/RustCrypto/AEADs/tree/master/chacha20poly1305#security-notes
[s2n-bignum]: https://github.com/awslabs/s2n-bignum
[pyca]: https://github.com/pyca
[HACL\*]: https://github.com/hacl-star/hacl-star
[libcrux]: https://github.com/cryspen/libcrux
[fiat-crypto]: https://github.com/mit-plv/fiat-crypto
[docs]: https://docs.rs/rind/
[LICENSE]: https://github.com/kixel-ai/rind/blob/main/LICENSE
[rind-rcgen]: https://github.com/kixel-ai/rind/tree/main/rind-rcgen
[rind-rustls]: https://github.com/kixel-ai/rind/tree/main/rind-rustls
[rind-ring]: https://github.com/kixel-ai/rind/tree/main/rind-ring
[rind-aws-lc-rs]: https://github.com/kixel-ai/rind/tree/main/rind-aws-lc-rs
[quests]: https://github.com/kixel-ai/rind/blob/main/quest/README.md
[launch-post]: https://moq.dev/blog/rind/
[contributing]: https://github.com/kixel-ai/rind/blob/main/CONTRIBUTING.md
[supported-versions]: https://github.com/kixel-ai/rind/blob/main/SECURITY.md#supported-versions
[security]: https://github.com/kixel-ai/rind/blob/main/SECURITY.md
[migrating]: https://github.com/kixel-ai/rind/blob/main/MIGRATING.md
[gaps]: https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#known-gaps
[build-cost]: https://github.com/kixel-ai/rind/blob/main/BENCHMARKS.md#build-cost
[testing]: https://github.com/kixel-ai/rind/blob/main/TESTING.md#primitives
[proofs]: https://github.com/kixel-ai/rind/blob/main/proofs/README.md
[algorithms]: https://github.com/kixel-ai/rind/blob/main/ALGORITHMS.md
[sources]: https://github.com/kixel-ai/rind/blob/main/ALGORITHMS.md#sources
[platforms]: https://github.com/kixel-ai/rind/blob/main/PLATFORMS.md
[architecture]: https://github.com/kixel-ai/rind/blob/main/ARCHITECTURE.md
[audit]: https://github.com/kixel-ai/rind/blob/main/AUDIT.md
[stability]: https://github.com/kixel-ai/rind/blob/main/STABILITY.md
