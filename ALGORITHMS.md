# Algorithms

Whose code rind runs for each algorithm on each CPU, where that code comes
from and what of it is formally verified, and how the main paths work.
[PLATFORMS.md](PLATFORMS.md) lists the CPU features each architecture
requires.

Each cell names whose code runs on that path: the [sources](#sources) below,
rind's own code, or Graviola's. A ✓ marks code its source formally verifies,
to the extent [Sources](#sources) states, and a ⚡ unverified code chosen
because it measured faster than a verified alternative. An empty cell runs the
same sources as the one to its left. How fast each path runs, against
aws-lc-rs and ring, is in [BENCHMARKS.md's CPU tiers](BENCHMARKS.md#cpu-tiers);
the list under each table gives the reason wherever rind runs slower code by
choice.

x86_64 runs every feature. Each column to its right denies more, as
`bench.yml` describes: no AVX2 denies ADX, AVX2, BMI2, SHA-NI, AVX-512, VAES,
and VPCLMULQDQ (Sandy Bridge); no AVX also AVX (Westmere); no AES-NI also
AES-NI, PCLMULQDQ, and SSE4.1 (Core 2); and SSE2 also SSSE3. Without ADX
alone (Haswell), rind runs the same sources as x86_64, through s2n-bignum's
routines that don't use it, except that Ed25519 verification's
multiplication runs curve25519-dalek ✓ and the constant-time variable-point
multiplication of ristretto255 and edwards25519 curve25519-dalek ⚡ (see
below), and P-256 runs the no AVX2 column's code. Zen 3 runs both
multiplications on curve25519-dalek with ADX too.
CPUs with AVX2 but without SHA-NI run [OpenSSL]'s verified ✓ AVX2 SHA-256, and SLH-DSA's
SHA-2 sets [SPHINCS+]'s AVX2 eight-way SHA-256. CPUs with AVX2, BMI1, BMI2,
POPCNT, and SSSE3 run [OpenSSL]'s verified ✓ AVX2 SHA-384 and SHA-512,
including those with the SHA512 instructions, which rind does not run. Intel
CPUs with AVX and SSSE3 but without AVX2 run [aws-lc]'s AVX SHA-1 and SHA-256,
and those without that whole set its verified ✓ AVX SHA-384 and SHA-512; other
CPUs without it run aws-lc's scalar SHA-384 and SHA-512. CPUs with AVX2 but without AVX-512 run ML-KEM-768's key generation
and decapsulation on s2n-bignum ✓ + mlkem-native ✓ + Graviola ✓, rind's
construction proven for ML-KEM-768, and only its encapsulation
on [verified-garbage] (see [ML-KEM](#ml-kem)), as CPUs without AVX2 do over
mlkem-native's portable arithmetic. CPUs without AVX-512 IFMA run X25519 on s2n-bignum ✓, and Ed25519 on s2n-bignum ✓ + Graviola ✓ + rind ✓ where a verified SHA-512 routine runs (with AVX2 or Intel AVX without AVX2; see [ECC](#ecc)). With AVX2, Ed25519 verification's multiplication
runs curve25519-dalek ✓ without ADX and on Zen 3 and Coffee Lake U0.
ChaCha20-Poly1305 runs aws-lc ⚡ for short messages with AVX-512 IFMA, and
without it the no AVX2 column's aws-lc ⚡ (see
[Symmetric cryptography](#symmetric-cryptography)). CPUs with AVX-IFMA but
without AVX-512 IFMA run X25519 and Ed25519 verification on
verified-garbage's routines re-encoded for it ✓.

| Algorithm | x86_64 | no AVX2 | no AVX | no AES-NI | SSE2 |
|---|---|---|---|---|---|
| AES-GCM | BoringSSL ✓ (GNU/Linux and macOS) + HACL* ✓ + verified-garbage ✓ (Zen 5) + Graviola | aws-lc + rind | Graviola | aws-lc + rind |  |
| AES block, AES-CTR | Graviola + aws-lc ✓ (GNU/Linux and macOS) + verified-garbage ✓ (AES-CTR from four blocks) | Graviola + aws-lc ✓ (GNU/Linux and macOS) |  | aws-lc |  |
| AES-KW, AES-KWP | Graviola + rind |  |  | aws-lc + rind |  |
| AES-CBC | Graviola + aws-lc ✓ (GNU/Linux and macOS) + rind ✓ (GNU/Linux and macOS) | Graviola + aws-lc ✓ (GNU/Linux and macOS) + rind |  | aws-lc + rind |  |
| ChaCha20 | verified-garbage ✓ + Graviola ✓ + HACL* ✓ | aws-lc ✓ (x86_64-unknown-linux-gnu only) + HACL* ✓ |  |  | HACL* ✓ |
| ChaCha20 (header protection) | HACL* ✓ + rind |  |  |  |  |
| ChaCha20-Poly1305, XChaCha20-Poly1305 | verified-garbage ✓ + HACL* ✓ + aws-lc ⚡ (short messages) | aws-lc ⚡ |  | HACL* ✓ + aws-lc ⚡ + Graviola ⚡ | HACL* ✓ + aws-lc ⚡ + Graviola ⚡ |
| MD5 | rind ✓ |  |  |  |  |
| SHA-1 | rind | aws-lc |  |  |  |
| SHA-256 | Graviola ⚡ + rind ⚡ | aws-lc ⚡ |  |  |  |
| SHA-384, SHA-512, SHA-512/256 | OpenSSL ✓ | aws-lc ⚡ |  |  |  |
| SHA3-256, SHA3-384, SHA3-512 | s2n-bignum ✓ + Graviola |  |  |  |  |
| HMAC | Graviola ⚡ |  |  |  |  |
| HKDF | rind ⚡ |  |  |  |  |
| HPKE, over the rows it builds on | rind |  |  |  |  |
| ECVRF, over the rows it builds on | rind |  |  |  |  |
| OPRF, VOPRF, over the rows it builds on | rind |  |  |  |  |
| FROST, over the rows it builds on | rind |  |  |  |  |
| PBKDF2 | rind |  |  |  |  |
| Argon2id | Argon2's reference + rind |  |  |  | rind |
| SPAKE2+ | rind, over P-256 |  |  |  |  |
| OPAQUE, over the rows it builds on | rind |  |  |  |  |
| X25519 | verified-garbage ✓ |  |  |  |  |
| Ed25519 | verified-garbage ✓ |  |  |  |  |
| ristretto255 | s2n-bignum ✓ + rind, or on Zen 3 curve25519-dalek ⚡ + rind |  |  |  |  |
| P-256 ECDH, ECDSA | verified-garbage ✓ + s2n-bignum ✓ + aws-lc + Graviola ⚡ | s2n-bignum ✓ + aws-lc + Graviola ⚡ |  |  |  |
| P-384 ECDH, ECDSA | s2n-bignum ✓ + rind ✓ + Graviola ✓ + verified-garbage ✓ |  |  |  |  |
| P-521 ECDH, ECDSA | s2n-bignum ✓ + rind ✓ |  |  |  |  |
| ML-KEM-512, ML-KEM-1024 | s2n-bignum ✓ + mlkem-native ✓ + Graviola ✓ | mlkem-native ✓ + s2n-bignum ✓ + Graviola ✓ |  |  |  |
| ML-KEM-768 | verified-garbage ✓ | mlkem-native ✓ + s2n-bignum ✓ + Graviola ✓ + verified-garbage ✓ |  |  |  |
| X-Wing, over the rows it builds on | rind ✓ |  |  |  |  |
| MLKEM768-P256, MLKEM1024-P384, over the rows they build on | rind |  |  |  |  |
| ML-DSA-44, ML-DSA-65, ML-DSA-87 | s2n-bignum ✓ + mldsa-native ✓ | mldsa-native ⚡ + s2n-bignum ✓ |  |  |  |
| SLH-DSA, over the SHA-2 and SHA-3 rows it builds on | SPHINCS+ ✓ + XKCP ✓ + rind | SPHINCS+ |  |  |  |
| RSA signatures, OAEP, blind signatures, key generation | s2n-bignum ✓ + aws-lc ⚡ + rind ⚡ + verified-garbage | s2n-bignum ✓ + aws-lc ⚡ |  |  |  |

- RSA: x86_64 with ADX multiplies 1024- and 2048-bit moduli by
  [s2n-bignum]'s verified Karatsuba routines, as [#224] decided, rather than
  by [aws-lc]'s `bn_powerx5`, which led by up to 6% on an i7-8700 and trailed
  on Zen 3 and Zen 5. Without AVX2, it gathers each window entry by
  s2n-bignum's verified `bignum_copy_row_from_table` rather than, at widths
  that aren't a multiple of eight words, `bn_mul_mont_gather5`, which fuses
  a faster gather into the product. With AVX-512 IFMA, the public operation
  and the 2048-, 3072-, and 4096-bit private operation run
  [verified-garbage]'s routines (see [RSA](#rsa)). With
  BMI2 and ADX, loading a key computes `R² mod n` by verified-garbage's
  routine for moduli of a multiple of 256 bits.
- MD5: rind's portable Rust runs on every target, as no CPU has MD5
  instructions, and [`proofs/`](proofs/README.md) proves it against RFC 1321.
  On an i7-8700 it measured level with [aws-lc]'s x86_64 assembly at 16 KB
  and 8% faster at 1350 B.
- AES-GCM key setup: a key reaches its cipher through an indirect call, so
  that a binary links only the ciphers it names; the call adds about 3 ns per
  key or 32 B seal.
- P-256 without ADX: verification runs s2n-bignum's verified routines rather
  than aws-lc's `ecp_nistz256`.
- P-256 on AMD CPUs with ADX but without AVX-512 IFMA, as Zen 3: a public
  key's derivation, and with it signing's nonce point, runs rind's own base
  point multiplication rather than verified-garbage's, which measured 1.02
  to 1.06× slower there (see [ECC](#ecc)).
- Ed25519 verification: rather than recompute `[S]B - [k]A` by s2n-bignum's
  verified `edwards25519_scalarmuldouble`, x86_64 and aarch64 check `[v S]B -
  [v]R - [u]A = O` for scalars `u ≡ v k (mod 8L)` of about 128 bits, after
  ElSheikh et al., ["Accelerating EdDSA Signature Verification with Faster
  Scalar Size Halving"][half-size] (TCHES 2025), which halves the doublings.
  Solving modulo `8L` rather than the paper's `L`, with `v` odd, makes it
  accept exactly what the plain check does, torsion included, as
  `mid::half_size` argues. Its split and its four-point multiplication are
  rind's, variable-time over public inputs, over s2n-bignum's verified point
  routines. It runs over a port of curve25519-dalek's AVX2 backend on CPUs
  with AVX2 but without ADX, on Zen 3, and on Coffee Lake U0, which
  [`proofs/`](proofs/README.md) proves too, over models of its intrinsics
  that rind tests against the CPU. On a Zen 3 Ryzen 9 5900XT it verified in 0.62× aws-lc-rs's time
  against 0.72× over s2n-bignum's routines. On a Coffee Lake Core i7-8700B
  the port took 22.20 µs against 25.55 µs over s2n-bignum's routines and
  about 50 µs for aws-lc-rs. With AVX-IFMA denied on Arrow Lake, it ran 12.2%
  faster on an E-core and 5.4% slower on a P-core, so the fallback there
  uses s2n-bignum. On an Arrow Lake core under load, it
  verified in 0.72 to 0.73× aws-lc-rs's time against 0.89 to 0.92×, 0.77 to
  0.83× against 0.86 to 0.88× with ADX denied, and 0.93× against 1.10× with
  AVX2 denied as well. aarch64 runs it over the point routines
  `edwards25519_epadd`, `edwards25519_epdouble`, `edwards25519_pdouble`, and
  the field product `bignum_mul_p25519`. Wide cores run the proven `_alt`
  routines, which `proofs/` composes as on x86_64, in place of s2n-bignum's
  proven `edwards25519_scalarmuldouble_alt`, and narrow cores (Cortex-A72,
  Cortex-A76, and Neoverse N1) run the `_narrow` schedules: it verified in
  0.48× aws-lc-rs's time against 0.66× on GitHub's Neoverse N2 runner, 0.75×
  against 0.91× on an Apple M4, and 0.71× against 0.88× on an Apple M5 Pro.
- ChaCha20-Poly1305 without AES-NI and on SSE2, which lack SSE4.1: rind runs
  `poly1305_sse2`, a Rust port of BoringSSL's SSE2 `poly1305_vec.c` that
  hashes runs of eight or more whole blocks two at a time in 26-bit limbs,
  and Graviola's scalar Poly1305 for the rest.
- Sealing in pieces (`aead::Sealer`), on every backend: the one-shot kernels
  above finish the tag in the call, and the proven ones cannot stop part way
  without voiding their proofs, so the sealer runs each backend's AES-CTR and
  GHASH, or ChaCha20 and a Poly1305 in separate passes: Graviola's scalar one
  on 64-bit targets, aws-lc's NEON one on armv7 with NEON, and rind's 26-bit
  one on other 32-bit targets, in place of HACL*'s, which refuses more than
  2^32 - 1 bytes in all. Sealing a 16 KiB record on a Xeon
  6973P-C (Granite Rapids) in one piece took 1.69× the one-shot seal's time
  for AES-128-GCM (1.62× aws-lc-rs's) and 2.16× for ChaCha20-Poly1305 (1.33×
  aws-lc-rs's), and each call adds 30 to 40 ns, so 16-byte pieces took 35×
  and 9.1× (`rind-bench`'s `aead_sealer` against the one-shot `16KB` rows).
- ML-DSA: without AVX2, the FIPS 204 construction and the arithmetic run a
  Rust port of [mldsa-native]'s C, outside its CBMC proofs and, over the
  ported arithmetic, outside rind's, rather than [libcrux]'s ML-DSA, which
  measured slower at every parameter set, with AVX2 and on the portable
  backend (see [ML-DSA](#ml-dsa)).
- SHA-384 and SHA-512: CPUs with the SHA512 instructions run [OpenSSL]'s
  AVX2 routine rather than its routine for those instructions, which
  measured 5.4x faster on Arrow Lake, as Intel lists no data-independent
  timing for `VSHA512RNDS2`, `VSHA512MSG1`, or `VSHA512MSG2` (see
  [Symmetric cryptography](#symmetric-cryptography)).

aarch64 runs with the crypto extension, the SHA-512 and SHA-3
instructions, and SVE2; no crypto denies them, as a Raspberry Pi 4 lacks
them. Without SVE2 alone, as on Apple's cores and Neoverse N1 and V1,
ChaCha20-Poly1305 runs the no crypto column's code. armv7
runs in 32-bit mode, with NEON and the crypto extension; without them it runs
the code [Symmetric cryptography](#symmetric-cryptography) names. portable is
the backend for every other architecture, for big-endian aarch64 and arm, and
for ARM cores before ARMv7, which CI runs on x86_64 under
`--cfg rind_portable`: armv7's code without NEON and the crypto extension,
with portable Rust in place of the assembly armv7 runs regardless.

| Algorithm | aarch64 | no crypto | armv7 | portable |
|---|---|---|---|---|
| AES-GCM | s2n-bignum + Graviola + rind | aws-lc + rind |  | aws-lc + rind |
| AES block, AES-CTR | Graviola + rind | aws-lc |  | aws-lc |
| AES-KW, AES-KWP, AES-CBC | Graviola + rind | aws-lc + rind |  | aws-lc + rind |
| ChaCha20 | verified-garbage ✓ + Graviola ✓ |  | aws-lc ✓ + HACL* ✓ | HACL* ✓ |
| ChaCha20 (header protection) | HACL* ✓ + rind |  |  |  |
| ChaCha20-Poly1305, XChaCha20-Poly1305 | verified-garbage ✓ + HACL* ✓ | verified-garbage ✓ + aws-lc ✓ + HACL* ✓ | aws-lc ✓ + HACL* ✓ | HACL* ✓ + Graviola, except the ESP32-S3, where rind's Poly1305 ✓ runs |
| MD5 | rind ✓ |  |  |  |
| SHA-1 | rind | aws-lc | aws-lc ✓ | rind |
| SHA-256 | aws-lc ⚡ | aws-lc | aws-lc ✓ | aws-lc ✓, except ESP-IDF Xtensa, where rind's 16-round body ✓ runs from IRAM |
| SHA-384, SHA-512, SHA-512/256 | verified-garbage ✓ | aws-lc ✓ | aws-lc ✓ | aws-lc ✓, except rind's rolled loop ✓ on 32-bit microcontrollers, whose `u32`-lane sums on Xtensa are tested but not proven, and its unrolled body, not proven, on ESP32-S3 with `esp32s3-sha512-unrolled`, in IRAM on ESP-IDF; ESP-IDF's SHA peripheral driver, not proven, for public SHA-512 on ESP32-S3 with `esp32s3-sha512-hardware` |
| SHA3-256, SHA3-384, SHA3-512 | s2n-bignum ✓ + Graviola |  | OpenSSL ⚡ + Graviola | rind + Graviola |
| HMAC | Graviola ⚡ |  |  |  |
| HKDF | rind ⚡ |  |  |  |
| HPKE, over the rows it builds on | rind |  |  |  |
| ECVRF, over the rows it builds on | rind |  |  |  |
| OPRF, VOPRF, over the rows it builds on | rind |  |  |  |
| FROST, over the rows it builds on | rind |  |  |  |
| PBKDF2 | verified-garbage ✓ + rind | rind |  |  |
| Argon2id | libsodium + rind |  | rind |  |
| SPAKE2+ | rind, over P-256 |  |  |  |
| OPAQUE, over the rows it builds on | rind |  |  |  |
| X25519 | s2n-bignum ✓ |  | BoringSSL ✓ + curve25519-dalek ✓ | curve25519-dalek ⚡ |
| Ed25519 | s2n-bignum ✓ + Graviola ✓ + rind ✓ |  | curve25519-dalek ✓ + rind ✓ | curve25519-dalek ⚡ + rind ⚡ |
| ristretto255 | s2n-bignum ✓ + rind |  | curve25519-dalek | curve25519-dalek |
| P-256 ECDH, ECDSA | verified-garbage ✓ + s2n-bignum ✓ + Graviola |  | fiat-crypto ✓ + rind ⚡ + Graviola ⚡ | fiat-crypto ✓ + rind + Graviola ⚡ |
| P-384 ECDH, ECDSA | s2n-bignum ✓ + rind ✓ + Graviola ✓ + verified-garbage ✓ |  | fiat-crypto ✓ + rind ⚡ | fiat-crypto ✓ + rind |
| P-521 ECDH, ECDSA | s2n-bignum ✓ + rind ✓ |  | fiat-crypto ✓ + rind ⚡ |  |
| ML-KEM-512, ML-KEM-1024 | s2n-bignum ✓ + mlkem-native ✓ + Graviola ✓ |  | mlkem-native ⚡ + OpenSSL ⚡ + Graviola ⚡ | mlkem-native ✓ + rind ✓ + Graviola ✓ |
| ML-KEM-768 | s2n-bignum ✓ + mlkem-native ✓ + Graviola ✓ + verified-garbage ✓ | s2n-bignum ✓ + mlkem-native ✓ + Graviola ✓ | mlkem-native ⚡ + OpenSSL ⚡ + Graviola ⚡ | mlkem-native ✓ + rind ✓ + Graviola ✓ |
| X-Wing, over the rows it builds on | rind ✓ |  | rind |  |
| MLKEM768-P256, MLKEM1024-P384, over the rows they build on | rind |  |  |  |
| ML-DSA-44, ML-DSA-65, ML-DSA-87 | s2n-bignum ✓ + mldsa-native ✓ |  | mldsa-native ⚡ + OpenSSL ⚡ | mldsa-native ⚡ + rind |
| SLH-DSA, over the SHA-2 and SHA-3 rows it builds on | SPHINCS+ ✓ + rind | SPHINCS+ |  |  |
| RSA signatures, OAEP, blind signatures, key generation | s2n-bignum ✓ + aws-lc ⚡ + Graviola ⚡ + verified-garbage |  | aws-lc ⚡ + Graviola ⚡ + rind ⚡ | Graviola ⚡ + rind ⚡ |

- aarch64 chooses s2n-bignum's schedule by the multiplier for X25519,
  Ed25519, the P-256, P-384, and P-521 scalar multiplications, and RSA's
  16- and 32-word products, which take s2n-bignum's Karatsuba routines on a
  narrow core and `bn_mul_mont` on a wide one. Linux selects the narrow
  schedules only when `MIDR_EL1`, read with `mrs` under `HWCAP_CPUID` as aws-lc does, names
  Cortex-A72, Cortex-A76, or Neoverse N1. Apple, Neoverse V1, V2, V3, and N2,
  Cobalt 100, and a core rind does not recognise keep the `_alt` schedules.
  On a chip that mixes core types, the core that makes the first read
  decides. The part is read only when a schedule that has a narrow twin is
  first used, not when AES, SHA, or NEON is checked, and the read opens no
  file. A kernel without `HWCAP_CPUID`, Android, and Windows on ARM never see
  a part, so they do not switch to the narrow schedules. Each imported narrow
  routine has a HOL Light correctness proof that embeds that object's bytes.
  `admin/prove-bytes` checks those bytes against the routine's `asm!` block
  in rind's release build, the comparison
  [s2n-bignum's constant-time theorems](#s2n-bignums-constant-time-theorems)
  describes. The inventory in that section is not that comparison: "none"
  means s2n-bignum publishes no `_SUBROUTINE_SAFE` theorem for the routine.
  `p256_scalarmul`, `p256_montjmixadd`, `p521_jadd`, and `p521_jmixadd`
  are "none" on the narrow schedule and on the `_alt`
  schedule each replaces. The narrow path has a per-routine correctness
  proof and not yet rind's Lean composition: the Lean proofs of
  X25519, Ed25519, and P-256 name the `_alt` routines, so those benchmark ✓
  marks are the `_alt` cores. The SLOTHY field routines whose proofs are
  equivalences to an asserted base program stay on `_alt`, because that check
  needs the byte list.
- AES header protection on aarch64 pays the same indirect call as AES-GCM
  key setup on x86_64.
- armv7 without crypto: SHA-256 and SHA-1 run aws-lc's NEON routines, or
  its integer ones without NEON. A [native 32-bit comparison](benchmarks/armv7-sha256.md)
  measured them 1.2 to 2.2× faster than Graviola's SHA-256 and rind's SHA-1,
  which in turn ran SHA-256 28–30% faster than HACL*.
- portable: SHA-256 and SHA-384/512 run aws-lc's C block functions,
  `sha256_block_data_order_nohw` and the 64-bit
  `sha512_block_data_order_nohw`, ported to Rust in `generic::sha256` and
  `generic::sha512`. On x86_64 they took 0.83-0.93 and 0.94-1.00 of aws-lc's
  own C's time from 32 B to 16 KB, where HACL*'s ✓, which the backend ran
  before, took 0.92-0.99 and 1.25-1.33 on an Intel core, and up to 1.17 and
  1.22 on GitHub's runners; on i686 at 16 KB, 0.86 and 1.58 against HACL*'s
  1.04 and 1.72. RustCrypto's `sha2` and Graviola's portable SHA-256 measured slower
  still. [`proofs/`](proofs/README.md) proves the port in Lean against
  FIPS 180-4.
- portable: SHA-1 is rind's own compression in `generic::sha1`, with all
  80 rounds written out so every index into its 16-word schedule window is
  a constant, the shape of aws-lc's integer `sha1_block_data_order_nohw`.
  On x86_64 it ran about 6% fewer instructions a block than aws-lc's C and
  took 0.95-0.98 of its time from 1200 B to 16 KB on a shared VM, where the
  loop it replaced, which LLVM left partly rolled, took 1.01-1.11.
- portable, 32-bit microcontrollers (ESP-IDF or no OS): SHA-384/512 is
  rind's rolled loop in `generic::sha512_rolled`, a few kilobytes of code
  for a small instruction cache. On a Seeed XIAO ESP32-S3 it took about
  0.033 of HACL*'s time, whose unrolled body, about 47 KiB in 32-bit
  codegen, missed that cache. [`proofs/`](proofs/README.md) proves it in
  Lean against FIPS 180-4, with its sums as `wrapping_add`; on Xtensa they
  are `generic::sum64`'s `u32` lanes, which tests check against
  `wrapping_add` but no proof covers.
- ESP32-S3 with ESP-IDF: `esp32s3-sha512-hardware` selects the SDK's SHA
  peripheral driver for `rind::digest::SHA512`. The software compression
  proofs do not cover the driver or the peripheral.
- portable, ESP32-S3: 32-bit SHA-512 is that same rolled loop, in ordinary
  flash text with `K` in flash `.rodata`. The `esp32s3-sha512-unrolled`
  feature selects rind's unrolled body in `generic::sha512_esp32s3`
  instead: sixteen-round groups with constant indexes and an `l32i` message
  load, so no bounds check, iterator, or `memset` can outline into flash.
  On ESP-IDF that block is in `.iram1` and `K` is in `.dram1`; the driver
  `sha512_compress_blocks` stays in ordinary flash text, so the update path
  is not a cache-off API. On `xtensa-esp32s3-none-elf` there is no IRAM
  placement, so the feature leaves the unrolled body and `K` in ordinary
  flash, where the body costs 17 KiB of flash text for a speed that, at
  80 MHz, matched the IRAM placement (below); leave the feature off there
  unless you need the speed. MEASURED object sizes (esp rustc 1.97.0.0,
  8ea53bcd7; `.o` linked with the layout script's synthetic script, driver
  included; board images were not built):

  | Build | opt 3 | opt s | opt z |
  | --- | --- | --- | --- |
  | default, rolled, flash text | 1,373 | 1,425 | 1,405 |
  | default, rolled, flash `.rodata` (K and 80 bytes of other constants) | 720 | 720 | 720 |
  | `esp32s3-sha512-unrolled`, ESP-IDF, IRAM (block and pool) | 18,533 | 17,792 | 17,797 |
  | `esp32s3-sha512-unrolled`, ESP-IDF, DRAM `K` | 640 | 640 | 640 |
  | `esp32s3-sha512-unrolled`, none-elf, flash text | 18,633 | 17,889 | 17,897 |

  Those sizes were measured before rind's SHA-2 moved to aws-lc's ports;
  `admin/esp32s3-sha512-layout` prints the current ones. Board time, MEASURED
  on one S3 at 80 MHz (interleaved controls within 0.1%, SHA-512 KATs
  including one million `a` passing for rind and RustCrypto on every image):
  rind SHA-512 at 16 B / 243 B / 1500 B / 16 KB, unrolled from flash
  297.0 / 876.2 / 3,489 / 37,420 us; rolled default 322.8 / 954.9 / 3,797 /
  40,725 us; unrolled in IRAM (bench-only placement on bare metal) 296.9 /
  876.2 / 3,490 / 37,422 us. Unrolled from flash and from IRAM are equal
  within 0.01% there: on that S3 and clock the cache hides flash. The
  default trades about 8.7% of SHA-512 speed for 17,136 B of text. Earlier
  runs at 240 MHz measured the IRAM body at 0.911 to 0.918 of the rolled
  loop's cycles and unrolled from flash 11.3 to 13.1 times slower; why they
  differ is not established. `admin/esp32s3-sha512-layout` checks the
  default objects (no IRAM or DRAM section, no `l32i` byte swap, compressor
  and driver under 4,096 bytes of text and literals at opt-level 3, s, and
  z) and the unrolled ones (sections, the relocation allowlist, no call from
  the block), prints the block's IRAM and literal-pool bytes and `K`'s 640
  bytes of DRAM, fails above its `iram_ceiling`, 20,480 bytes, and runs on
  QEMU's ESP32-S3 CPU the Xtensa message load, at byte offsets 1 and 3, and
  FIPS 180-4's "abc" block through both builds' whole compressor. That run
  is the emulator's model of the core, not a cycle count. Host FIPS 180-4
  vectors, RFC 6234's one-million-`a` message included, cover both Rust
  bodies and their equality on arbitrary chaining states; both are
  straight-line over the block, and ctgrind marks the block secret.
- portable, ESP-IDF Xtensa: SHA-256 is rind's own FIPS 180-4 compression
  in `low/portable/sha256_iram.rs`, sixteen rounds unrolled and the
  schedule body run three times, placed in IRAM with `K` in `.dram1`.
  Its window follows Graviola's portable SHA-256, and its rotates and
  block load are Xtensa `asm!`. [`proofs/`](proofs/README.md) proves it in
  Lean against FIPS 180-4 through the Rust each `asm!` block stands in for,
  so the ✓ trusts those few instructions to compute what that Rust does. On that board it took
  about 0.65-0.74 of HACL*'s time from flash from 1200 B to 16 KB, and
  0.76 of HACL* placed in IRAM, for 4,516 more bytes of IRAM. Host tests
  check its Rust fallbacks against FIPS 180-4, `generic::sha256`, and
  aws-lc, and `admin/esp32s3-sha256-layout` checks the linked placement.
- portable: ChaCha20-Poly1305's Poly1305 is Graviola's on 64-bit targets
  and HACL*'s ✓ on 32-bit ones, whose streaming state counts its input in a
  32-bit length that a 64-bit AEAD can overflow, but on the ESP32-S3. There
  it is rind's, poly1305-donna-32's five 26-bit limbs in `u32`s, so each limb
  product is one `mull` and `muluh`, where HACL*'s keeps its 26-bit limbs in
  `u64`s, which a 32-bit core multiplies and adds in pieces: on an ESP32-S3,
  steelhead99x measured ChaCha20-Poly1305 seal at 0.63 to 0.71 of HACL*'s
  time, open at 0.65 to 0.73, and XChaCha20-Poly1305 seal at 0.64 to 0.78,
  from 32 B to 16 KB. [Lean](proofs/README.md#32-bit-microcontrollers)
  proves both ESP32-S3 AEADs through the portable ChaCha20, rolled
  HChaCha20, and streaming Poly1305, including both aligned word loads
  and byte loads. Tests compare the MAC with HACL*'s and Graviola's.
  Other 32-bit cores switch only once a board times it faster there.
  SHA-3's, ML-KEM's, and
  ML-DSA's Keccak-f is rind's, s2n-bignum's Keccak spec in Rust, which
  [`proofs/`](proofs/README.md) proves is FIPS 202's KECCAK-f[1600]; it
  measured as fast as RustCrypto's and libcrux-sha3's, which nothing proves.
  RSA's Montgomery multiplication is rind's own: an interleaved loop below 16
  limbs, then a separate product and reduction, with Karatsuba from 32 limbs.
  Its scratch is on the stack, never on the heap as HACL*'s is.
  [`proofs/`](proofs/README.md) proves it in Lean at every width on 64-bit
  limbs, and its signature API's SHA-256 PKCS#1 v1.5 and PSS verification
  over it. Inversion
  modulo an RSA modulus or edwards25519's order, and coprimality, run
  [libsecp256k1]'s safegcd ported to any length, as on armv7: on x86_64, at
  2048 and 4096 bits, inversion took a seventeenth to a thirty-sixth of the
  time of the textbook binary gcd it replaced, and coprimality an eleventh
  to a twenty-third.
- portable: RSA and the NIST curves run on 64-bit limbs on 64-bit targets,
  and on wasm32 built with the `wide-arithmetic` target feature (stable from
  Rust 1.101), and on armv7's 32-bit limbs on other 32-bit targets, where a
  64-bit limb's product would be a library call. On 64-bit limbs P-256 and
  P-384 run fiat-crypto's field and scalar arithmetic whole: LLVM keeps its
  carry chains in registers there, and on x86_64 armv7's P-256 loop widened
  to `u128` ran ECDH and verification no faster end to end. The 64-bit columns
  are the ones this table's portable column describes; 32-bit portable
  targets run armv7's sources, but not its X25519 and Ed25519 ✓s: rind's
  proofs of those cover armv7's build, with its assembly, and no other.
- P-521 on armv7: rind and aws-lc-rs both run [fiat-crypto]'s field
  arithmetic, which spills no carry flag there. A `umaal` multiply ran more
  instructions in [#281], so rind keeps the verified code.

The table describes `main`, and changes alongside the code it describes. The
tests use [Wycheproof]'s vectors.

## Sources

| Source | How rind uses it | License | What is verified |
|---|---|---|---|
| [Graviola] | copied: rind began as a copy of it, and rind-rustls of its rustls-graviola; its aarch64 ChaCha20 and its Poly1305 began as [cifra], CC0-1.0; the ESP-IDF Xtensa SHA-256 window and round constants follow its portable SHA-256 | Apache-2.0 OR ISC OR MIT-0 | rind's own Lean proofs cover its ChaCha20 kernels, x86_64's two-block AVX2 kernel and aarch64's four-block NEON code, through Aeneas over rind's models of the intrinsics they call, which `admin/prove` tests against the CPU, and aarch64's one-block code in general-purpose registers, from cifra: each computes RFC 8439's keystream for its blocks and XORs it into the buffer. They also cover ML-KEM's FIPS 203 construction, from rind's KEM API down to the polynomial routines and SHA-3, for all three parameter sets on portable, aarch64 and x86_64, including ML-KEM-1024's AVX-512 eight-way matrix sampler and ML-KEM-768's verified-garbage routines where they run: rind refuses invalid inputs before sampling. Where sampling is needed, it returns FIPS 203's result exactly when `SampleNTT` finishes on every matrix input and diverges without failing or panicking otherwise, including on fallback. They also cover the Graviola-derived Ed25519 (`high/ed25519.rs`), P-384 (`mid/p384.rs`), and ECDSA (`high/ecdsa.rs`) wrappers on x86_64 and aarch64 where the `rind` row below covers those operations. Nothing else of it is verified. || rind | its own code | Apache-2.0 OR ISC OR MIT-0 | [`proofs/`](proofs/README.md) proves its rolled SHA-384/512 block function for 32-bit microcontrollers, with its sums as `wrapping_add`, not the `u32`-lane sums Xtensa runs, which tests alone check, and its ESP-IDF Xtensa SHA-256 against FIPS 180-4 in Lean, the latter through the Rust its `asm!` rotates and block load stand in for, whose instructions it trusts; its Ed25519 signing and half-size verification glue on aarch64 (with the SHA-3 instructions, and on Linux without them; `proofs/Rind/X86_64/Ed25519.lean` and `Ed25519Verify.lean`, which `admin/prove` also writes for aarch64) and on x86_64 (with AVX2 or Intel AVX without AVX2, over s2n-bignum's routines and curve25519-dalek's AVX2 verification port); its Ed25519 on armv7, from its signature API down to the [curve25519-dalek] functions it calls and [aws-lc]'s SHA-384/512, whose own rows say what covers them; and its P-384 and P-521 ECDH and ECDSA glue, generator combs, and twin multiplications on x86_64 and aarch64 (`proofs/Rind/X86_64/P384Keygen.lean`, `P384Signature.lean`, `P521Keygen.lean`, `P521Signature.lean`, and their aarch64 copies), over s2n-bignum's and, for P-384, verified-garbage's routines, with the AVX2, SSE2, and NEON comb table select models tested against the CPU |
| [Argon2's reference] | ported: its AVX-512F, AVX2, and SSSE3 BlaMka rounds, `blamka-round-opt.h`, to Rust intrinsics, for Argon2id on x86_64 CPUs with each | CC0-1.0 OR Apache-2.0, taken under CC0-1.0 | nothing |
| [libsodium] | ported: its NEON Argon2 fill, `blamka-round-neon.h` and `argon2-fill-block-neon.c`, a port of the reference's SSSE3 rounds, to Rust intrinsics, for Argon2id on aarch64 | ISC; the fill's C CC0-1.0, as the reference's | nothing |
| [s2n-bignum] | copied: its assembly for the elliptic curves, RSA, ML-KEM, ML-DSA, Keccak-f, and aarch64 AES-GCM, transliterated into Rust `asm!` by `admin/parse-asm`, which ends each x86_64 routine using 256-bit registers with `vzeroupper` | Apache-2.0 OR ISC OR MIT-0; its ML-KEM, ML-DSA, and aarch64 Keccak-f routines (from mlkem-native and mldsa-native) Apache-2.0 OR ISC OR MIT; its aarch64 AES-GCM `_alt` kernels and x86_64 single-state Keccak-f (from OpenSSL) Apache-2.0 | HOL Light proofs ([x86_64](thirdparty/s2n-bignum/x86/proofs), [aarch64](thirdparty/s2n-bignum/arm/proofs)) that each routine's object code computes its specified result for all inputs; some also prove that its memory accesses stay in bounds and that its branches and addresses depend on no secret. `admin/prove bytes` checks that rind's build of each routine holds the instructions its proof lists, with the differences [below](#s2n-bignums-constant-time-theorems), so the proofs are of rind's code. The aarch64 AES-GCM kernels' theorems cover the in-place calls rind makes. |
| [HACL\*] | dependency, through libcrux-hacl-rs; copied, from libcrux-poly1305: the streaming Poly1305, for armv7 without NEON and 32-bit portable targets but the ESP32-S3, with its final mask behind a value barrier; copied, from libcrux-chacha20poly1305: the ChaCha20 rounds, for HChaCha20 and QUIC header protection and for x86_64's ChaCha20 up to one block, 128 bytes without AVX2, and every length without SSSE3, and armv7's ChaCha20 state setup, and every ChaCha20 length on the portable backend; copied, by `admin/import-hacl`: Vale's x86_64 AES-GCM assembly, as Rust naked functions; copied, by `admin/import-proof-quotes`: its Vale proof excerpts quoted in `proofs/Rind/X86_64/ValeAesGcm.lean` | Apache-2.0; Vale's AES-GCM routines port OpenSSL's `aesni_gcm`, Apache-2.0 | [F\* proofs](https://github.com/hacl-star/hacl-star/tree/f557259007db9933442dde10aa995c1b00bd3446) of memory safety, functional correctness, and secret independence of the F\* source. libcrux's Rust is compiled mechanically from HACL\*'s verified C, and that step is not itself verified. rind's Lean proofs cover the rounds, state setup and keystream XOR for header protection and x86_64's and 32-bit portable ChaCha20. They cover armv7's state setup and HChaCha20 with `cipher::ChaCha20` and the AEADs, and the rolled HChaCha20 with the ESP32-S3 AEADs. [`proofs/`](proofs/README.md) also proves rind's copy of the streaming Poly1305 against RFC 8439. Vale's [F\* proofs](https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/vale/code/arch/x64/interop/Vale.Wrapper.X64.GCMencryptOpt.fsti) that its x86_64 AES-GCM, as Vale prints it, computes AES-128-GCM and AES-256-GCM, tag check included, for any AAD and message under 2^32 bytes, in place or not, from the counter block its own routine computes, which rind runs for it, and the round keys and GHASH key powers its own routines compute. `admin/prove bytes` checks that rind's copies of the routines it runs assemble to the instructions of Vale's printed text. rind computes those keys and powers itself, and its tests check them byte for byte against Vale's routines. [`proofs/`](proofs/README.md) proves that code, and rind's Rust that splits the message into the routines' blocks and copies the partial ones, as EverCrypt's proven Low\* wrapper does, from its AEAD API down to Vale's routines. |
| [mlkem-native] | ported: its portable C polynomial arithmetic (the NTT, inverse NTT, base multiplication, reductions, byte encoding, and rejection sampling), to Rust, for armv7 and x86_64 CPUs without AVX2; copied, by `admin/import-aws-lc` from aws-lc's copy: its x86_64 AVX2 ciphertext compression at 4, 5, 10, and 11 bits, which rind ends with `vzeroupper`; copied, by `admin/import-mlkem-native`: its aarch64 NEON ciphertext compression at those widths | Apache-2.0 OR ISC OR MIT | [CBMC proofs](https://github.com/pq-code-package/mlkem-native/tree/d1b2fe782888bdb761a50336012923180be7f502/proofs/cbmc) of memory safety and coefficient bounds for its C. They do not cover rind's port, which [`proofs/`](proofs/README.md) proves against FIPS 203 in Lean, through Aeneas, for what ML-KEM runs on portable and on x86_64 without AVX2, refusing invalid inputs before sampling and returning FIPS 203's result exactly when `SampleNTT` finishes on every matrix input (diverging otherwise), which earns `✓` for all three operations at every rank on portable. On x86_64 without AVX2 it earns `✓` for key generation and decapsulation at all three sizes and for ML-KEM-768 encapsulation, including VG's fallback. ML-KEM-512 and ML-KEM-1024 encapsulation retain `?` for results timed before the parser checked the modulus ahead of sampling. [HOL Light proofs](https://github.com/pq-code-package/mlkem-native/tree/4d69d6b0358e678e3a694ea1bb8404a41770f68e/proofs/hol_light/x86_64) that its AVX2 compression's object code computes its specified result for every polynomial whose coefficients are below q = 3329, as its routines require, and [likewise](https://github.com/pq-code-package/mlkem-native/tree/4d69d6b0358e678e3a694ea1bb8404a41770f68e/proofs/hol_light/aarch64) of its aarch64 compression, for the same inputs, at the revision `admin/import-mlkem-native` takes, whose AVX2 routines end with the `vzeroupper` rind adds to aws-lc's older copy. `admin/prove bytes` checks rind's build of each is the code its proof lists, and that each constant table static it configures holds the proof's bytes. It does not check which table a wrapper passes to which routine: the aarch64 NEON test against the portable Rust and the aws-lc differential tests cover that, and the construction proofs state the wrappers' arguments as trusted. |
| [mldsa-native] | ported: its C FIPS 204 construction (`sign.c`, `packing.c`, `poly.c`, and `poly_kl.c`) on every CPU, and its portable C polynomial arithmetic for armv7, the portable backend, and x86_64 CPUs without AVX2, to Rust, at v2.0.0 | Apache-2.0 OR ISC OR MIT | [CBMC proofs](https://github.com/pq-code-package/mldsa-native/tree/834a90d5e846ffa1e1611bd24e160bb2e9b86d35/proofs/cbmc) of memory safety and coefficient bounds for its C. They do not cover rind's port, which rind's tests check against s2n-bignum's routines, [Wycheproof], ACVP, and aws-lc-rs. [`proofs/`](proofs/README.md) proves the construction's port against pyca/verified-garbage's FIPS 204 spec in Lean, through Aeneas, over s2n-bignum's routines on aarch64 and on x86_64 with AVX2; nothing proves the portable arithmetic's port. |
| [SymCrypt](https://github.com/microsoft/SymCrypt) | copied: its Lean SHA-3, SHAKE, and ML-KEM specifications from SymCRust | MIT | rind's Lean proofs use the specifications for its SHA-3, SHAKE, and ML-KEM code. |
| [aws-lc] | copied, by `admin/import-aws-lc`: its SHA-384/512 assembly for x86_64 and aarch64, its x86_64 AVX SHA-256 routine and its aarch64 one for the SHA-256 instructions, Montgomery multiplication and the x86_64 exponentiation's `bn_power5` (with two deliberate changes: rind's `bn_sqrx8x_mont` and `bn_powerx5` zero two scratch words their `mulx` squaring reads unwritten, which valgrind reports though results and timing do not depend on them; and rind squares by its own structured copies of `bn_sqr8x_mont`, keeping aws-lc's instructions: with BMI2 and ADX by `bn_sqrx8x_mont`, which always calls `bn_sqrx8x_internal`, and of that routine, whose zeroing loop clears the whole product, and without them by `bn_sqr8x_mont`, which always calls `bn_sqr8x_internal`, and of that routine, which `bn_power5` calls too, whose reduction's tail loop tests at its bottom and which drops six `0x66` and `0x67` padding prefixes the CPU ignores; RSA verification and signing from 1024 to 8192 bits, each relative to aws-lc-rs's in the same run, took 0.99 to 1.01 of their time over aws-lc's text on an Intel Xeon 6975P-C with ADX denied), AVX2 and dual AVX-512 RSAZ exponentiation, AES-NI AES-CTR, P-256's mixed addition for its generator multiplication (with one deliberate change: rind's BMI2 and ADX copy drops the `.byte 0x67` address-size prefixes aws-lc pads two of its squaring's register-only `mulx` with, which the CPU ignores and s2n-bignum's x86 model does not decode), and SSE4.1 and AVX2 ChaCha20-Poly1305 (with deliberate changes: its seal and open are rind's copies of each half, which `admin/chacha20poly1305-x86/generate` writes from aws-lc's text, and rind picks the half itself rather than through aws-lc's `OPENSSL_ia32cap_P`; they inline the AAD hash, `poly_hash_ad_internal`, rind's copy laid out as structured code, whose 13-byte path jumps to its end rather than returning mid-function and whose block loop tests at its bottom; the seals drop the `extra_in` paths rind never takes; they return the tag in `rax` and `rdx` rather than writing it to the block; and they lay out their branches as the structured `ite` and `loop` blocks of rind's Lean model of x86_64, which holds each as one program whose bytes `admin/prove lean` checks, keeping aws-lc's instructions but for a compare or a cleared count where aws-lc's text jumps into a loop or shares a tail, a `movdqu` in the seals' last partial block, register to register, and in the SSE4.1 short paths' load of the ChaCha20 constant, from an aligned address, each of which the copy writes as the same move, `movdqa`, in the AVX2 open's 256- and 384-byte tails, the length left, which aws-lc keeps on the stack frame while their rounds hash and the copy keeps in `rsi`, putting `rsi` back from the hash pointer after, so that a check treating memory as secret can follow it, a count of blocks to hash in the AVX2 open's 256-byte tail's rounds raised from 0 to the one block aws-lc hashes there anyway, and in the SSE4.1 seal, its main loop's exit from the middle, which the copy makes the loop's own end and tells apart by a compare after it, and its dispatch after the main loop, for which the copy takes the one after the first 192 bytes, dropping aws-lc's test for nothing left, which cannot hold there, and its reloads of `rcx` around it; the AVX2 seal took 0.95 to 1.01 of aws-lc's time from 16 B to 16 KB on an Intel Lion Cove, the AVX2 open 0.96 to 1.01 from 32 B to 16 KB on an AMD Zen 3, and the SSE4.1 seal and open 0.98 to 1.00 from 16 B to 16 KB on an Intel Lion Cove and 0.98 to 1.02 on an Intel Skymont), its aarch64 NEON ChaCha20-Poly1305 (with one deliberate change: rind's copy, which rind keeps by hand rather than `admin/import-aws-lc`, inlines its AAD helper `poly_hash_ad_internal` and lays out each routine's branches as the structured `ite` and `loop` blocks of rind's Lean model of AArch64, which holds each routine as one program whose bytes `admin/prove lean` checks, keeping aws-lc's instructions; it took 0.99 to 1.01 of aws-lc's time from 32 B to 16 KB on a Neoverse N2 and, in medians, 0.96 to 1.02 on an Apple M5 Pro) and eight-way AES-192-GCM, its x86_64 assembly for CPUs without AVX2 (SSSE3 ChaCha20, SSSE3 and AVX SHA-1, and SSSE3 SHA-256) without AES-NI (SSSE3 AES and GHASH), and without SSSE3 (integer SHA-1 and SHA-256), its aarch64 Montgomery multiplication, and its aarch64 assembly for CPUs without the crypto extension (NEON AES, with one deliberate change: rind's copy drops vpaes's zeroing of its registers after key setup, temporaries rind leaves unwiped; NEON GHASH, and scalar SHA-1 and SHA-256), as Rust naked functions; its 32-bit ARM assembly for ChaCha20, SHA-1 and SHA-256 (NEON and integer), SHA-384/512, Montgomery multiplication, the ARMv8 crypto extension (AES, GHASH, SHA-1, SHA-256), NEON AES (vpaes and bsaes, with one deliberate change: rind's copies drop bsaes's wipe of the key schedule it builds on the stack each call and vpaes's zeroing of its registers after key setup and its conversion to bsaes's schedule, temporaries rind leaves unwiped) and GHASH, and NEON Poly1305, in Rust `global_asm!`; and the C that drives that Poly1305, RSAZ, and `bn_power5`, that sets up its x86_64 SSSE3 GHASH table, and that computes its constant-time SSE2 AES and integer GHASH for x86_64 CPUs without SSSE3, ported to Rust, both also for armv7 without NEON and the portable backend, and its C SHA-256 and 64-bit SHA-384/512 block functions, ported to Rust for the portable backend. aws-lc takes its Poly1305, ChaCha20-Poly1305, SSSE3 GHASH, and constant-time AES and GHASH from BoringSSL and the rest from OpenSSL | Apache-2.0, including the SSSE3 GHASH table setup; Poly1305, ChaCha20-Poly1305, SSSE3 GHASH assembly, integer GHASH, and constant-time AES ISC | [SAW and NSym proofs](https://github.com/awslabs/aws-lc-verification/tree/797302470c1703cbb1a3a6fa98daffef0bfd3d80) that its x86_64 AVX and aarch64 scalar SHA-384/512 routines compute their specified result for all inputs, and rind's own HOL Light proofs cover both forms of P-256's mixed addition, of the object code rind's Linux build emits, against s2n-bignum's P-256 group law, and its SSSE3 ChaCha20, of the object code rind's `x86_64-unknown-linux-gnu` build emits, called in place as rind calls it, against s2n-bignum's RFC 8439 spec, and its AES-NI AES-CTR and AES-CBC, of the same build's objects, called in place as rind calls them, against FIPS 197 through the AES instructions' definitions. rind's Lean proofs show its copies of the aarch64 NEON ChaCha20-Poly1305 and of the x86_64 AVX2 and SSE4.1 ChaCha20-Poly1305 seal and open, in rind's extensions of VG's Lean models, take the same branches and addresses whatever the key, nonce, message, and AAD; they also show the aarch64 copy computes RFC 8439's AEAD for the Linux build's bytes, but not yet the x86_64 ones, and `admin/apple-bytes` checks Apple's build holds the aarch64 copy's bytes too. `admin/prove bytes` checks that rind's copies of the first two routines assemble to the instructions of aws-lc's text at the revision the proofs pin, so the proofs are of rind's code. rind's own HOL Light proofs also cover these 32-bit ARM routines, of the object code rind's `armv7-unknown-linux-gnueabihf` build emits: its two ChaCha20 routines against s2n-bignum's RFC 8439 spec for in-place calls (`ChaCha20_ctr32_nohw` on nonempty buffers and `ChaCha20_ctr32_neon` from 192 bytes), its NEON GHASH's two routines and its GHASH for the ARMv8 crypto extension, against SP 800-38D, its SHA-256 for the crypto extension, NEON, and integer code and its NEON and integer SHA-384/512, against s2n-bignum's FIPS 180-4 specs, the integer SHA-384/512's trace of loads, stores, and branches depending only on the code's address, its pointers, block count, stack pointer, and return address, its SHA-1 for the crypto extension, NEON, and integer code, against rind's FIPS 180-4 spec, and its NEON AES's `vpaes_encrypt` and `vpaes_ctr32_encrypt_blocks`, the latter called in place as rind calls it, against FIPS 197, with the round keys that `vpaes_set_encrypt_key` is proven to write for 128-, 192-, and 256-bit keys, and its `vpaes_encrypt_key_to_bsaes`, which converts those round keys to the plain layout bsaes reads, and its AES for the crypto extension, called in place as rind calls it (the key schedules, the block cipher, CTR, and CBC), against FIPS 197 and SP 800-38A, the decryption side in the form of FIPS 197's equivalent inverse cipher, which rind's Lean proofs show it is, and its NEON Poly1305's `openssl_poly1305_neon2_addmulmod` and `openssl_poly1305_neon2_blocks`, against Poly1305's arithmetic modulo 2^130 - 5, with secret-independent branch and memory-access traces. They also cover bsaes's `bsaes_ctr32_encrypt_blocks` against FIPS 197 and the CTR32 counter spec, for in-place calls from eight blocks on, including its stack key conversion and eight-block cipher. The bsaes CTR routine, all four vpaes routines, the NEON GHASH routines, the three SHA-1 and three SHA-256 routines, and the crypto extension's AES and GHASH routines have secret-independent branch and memory-access traces, and the NEON SHA-1 routine's loads and stores stay inside its stack region, state, message, and round constants. They cover none of its other 32-bit ARM code, nor its C. rind's own Lean proof covers the x86_64 ChaCha20-Poly1305's `poly_hash_ad_internal`, of rind's structured copy, which its four copies of the seal and open inline as rind's Linux build emits them: it hashes the AAD as RFC 8439's Poly1305 does, and its trace depends only on the AAD's address and length and the address of the key's `r`. rind's own Lean proofs also cover the x86_64 Montgomery products `bn_mul4x_mont` and `bn_mulx4x_mont` and the 8x square, rind's `bn_sqrx8x_mont` over `bn_sqrx8x_internal` with BMI2 and ADX and its `bn_sqr8x_mont` over `bn_sqr8x_internal` without them, as rind's Linux build emits them: each writes the Montgomery product below the modulus, and its trace depends only on its pointers, width, and stack pointer. [`proofs/`](proofs/README.md) proves rind's SHA-384/512 around the AVX and aarch64 scalar routines, and on armv7 the SHA-512 context Ed25519 hashes through around the NEON and integer routines and the SHA-1 and SHA-256 digest APIs and HMAC over them around their crypto-extension, NEON, and integer routines, `cipher::ChaCha20` around the SSSE3 ChaCha20, and proves rind's Rust port of its C SHA-256 and 64-bit SHA-384/512 block functions against FIPS 180-4 in Lean, and its port of the constant-time AES and integer GHASH in 32-bit words, under rind's AES-GCM for armv7 without NEON, against FIPS 197 and SP 800-38D, and composes armv7's AES-GCM around its crypto-extension AES and GHASH routines and its NEON vpaes, bsaes, and GHASH routines, and armv7's `cipher::ChaCha20`, ChaCha20-Poly1305, and XChaCha20-Poly1305 APIs around its ChaCha20 and NEON Poly1305 routines. |
| [aws-lc-verification] | copied: the pinned SAW and NSym SHA-512 excerpts, also quoted in `proofs/Rind/X86_64/AwsLc.lean` and `proofs/Rind/Aarch64/AwsLc.lean` | Apache-2.0 | `admin/prove quotes` checks the docstring excerpts and their wrapper bindings. `admin/prove bytes` checks the pinned upstream files and object code. |
| [BoringSSL] | copied, by `admin/import-boringssl`: its x86_64 VAES AES-GCM assembly, `aes-gcm-avx2-x86_64` and `aes-gcm-avx512-x86_64`, as Rust naked functions (with two deliberate changes, both to its four update kernels, `aes_gcm_enc_update_vaes_avx2`, `aes_gcm_dec_update_vaes_avx2`, `aes_gcm_enc_update_vaes_avx512`, and `aes_gcm_dec_update_vaes_avx512`, which are rind's copies, written by `admin/aes-gcm-x86/generate` from BoringSSL's text: they lay out its branches as the structured `ite` and `loop` blocks of rind's Lean model of x86_64, which holds each as one program whose bytes `admin/prove lean` checks, keeping BoringSSL's instructions but for one more test of ZF where each tail jumps past the code for fewer than 64 bytes (the AVX-512 kernels' masked partial vector), which another branch enters, and in the AVX2 kernels laying out the choice among their last one to three blocks as nested branches, which gives the three-block path one more `jmp` to the GHASH multiply they share; and they find in registers what BoringSSL's load from memory, so no branch depends on memory: the GHASH accumulator 16 bytes past the counter block rather than through a seventh argument on the stack, and the key's length as an argument rather than from the round count in the key, in place of the output's pointer, since rind runs them in place. On an Intel Arrow Lake P-core, from 256 B to 16 KB, the AVX2 copies' seals took 0.98 to 1.01 of BoringSSL's kernels' time and their opens 1.00 to 1.01; on an AMD Zen 5 core (Ryzen 9 9950X), from 2 KB to 16 KB, verified-garbage's AES-GCM turned off from 9 KB as on other AVX-512 CPUs, the AVX-512 copies' seals and opens took 0.99 to 1.00); its 32-bit ARM NEON X25519 assembly, in Rust `global_asm!`, which BoringSSL takes from [SUPERCOP]'s `neon2`, public domain | Apache-2.0 | rind's own Lean proofs cover its key setups, `gcm_init_vpclmulqdq_avx2` and `gcm_init_vpclmulqdq_avx512`, as rind's Linux build emits them: they write the GHASH key's powers to the table, H^8 down to H^1 and their Karatsuba terms or H^16 down to H^1, and their traces depend only on their two pointers. rind's Lean proofs show its copies of the four update kernels, as rind's Linux build emits them, take the same branches and addresses, and the AVX-512 ones the same masks, given the same key length, data length, and pointers, whatever the key's bytes, counter block, GHASH accumulator, and data, and that, called in place as rind calls them, they write over the buffer, the AVX-512 ones' last block partial, its AES-CTR output from the counter block, and leave in the accumulator its GHASH from the accumulator's value, over the ciphertext's blocks, the last zero-padded. [`proofs/`](proofs/README.md) restates those theorems as axioms and proves rind's AES-GCM API around them, with the key setups' theorems, on CPUs with VAES, which so earns the ✓. rind's own HOL Light proof covers its NEON X25519, of the object code rind's `armv7-unknown-linux-gnueabihf` build emits, against HOL Light's RFC 7748 spec, `rfcx25519`, and proves that the branch and memory-access trace depends only on public addresses. [`proofs/`](proofs/README.md) restates the functional theorem as an axiom and proves rind's X25519 on armv7 around it. |
| [OpenSSL] | copied, by `admin/import-openssl`: its x86_64 AVX2 SHA-256 and SHA-512 assembly, from `sha512-x86_64`, as Rust naked functions; its 32-bit ARM Keccak-f assembly, integer and NEON, `keccak1600-armv4`, in Rust `global_asm!` | Apache-2.0 | rind's own HOL Light proofs that its AVX2 SHA-256 and SHA-512 routines, of the object code rind's build emits, compute their results against s2n-bignum's FIPS 180-4 specs, and [`proofs/`](proofs/README.md)' proofs of rind's SHA-256 and SHA-384/512 around them. Nothing verifies its Keccak-f. |
| [XKCP] | ported: its AVX2 four-way Keccak-f, `KeccakP1600times4_PermuteAll_24rounds` in `KeccakP-1600-times4-SIMD256.c`, to Rust intrinsics, one row of the output state at a time as its `thetaRhoPiChiIotaPrepareTheta` computes it, again with AVX-512 VL rotations, for SLH-DSA's SHAKE sets on x86_64 with AVX2 | CC0-1.0 | [`proofs/`](proofs/README.md) proves the port's one-block SHAKE256, AVX2 and AVX-512 VL, against FIPS 202 in Lean |
| [SPHINCS+] | ported: the SPHINCS+ team's FIPS 205 code (`sign.c`, `fors.c`, `wots.c`, `merkle.c`, and its AVX2 builds' `treehashx4` and `treehashx8`, generalised over the lane count) on every CPU, and its x86_64 AVX2 eight-way SHA-256 (`sha256avx.c`), to Rust, from the `bas/fips205` branch | public domain, or CC0-1.0, 0BSD, or MIT-0 | rind's Lean proof covers FIPS 180-4 compression on each AVX2 lane, and [`proofs/`](proofs/README.md) proves the construction's port, with rind's multilane hash glue, against FIPS 205 in Lean, through Aeneas, for every parameter set, on x86_64 CPUs that run the verified SHA-256 and SHA-512 routines and on aarch64 with the crypto extension. |
| [curve25519-dalek] | dependency, with its serial backend, for armv7 and the portable backend; ported: its AVX2 backend's field arithmetic, point formulas, and base point table, to Rust intrinsics, for Ed25519 verification's four-point multiplication and for the constant-time variable-point multiplication (a fixed window of four bits over signed digits, each table entry read through masks) of ristretto255 and edwards25519, on x86_64 CPUs with AVX2 but without ADX and on Zen 3, and for Ed25519 verification on Coffee Lake U0 | BSD-3-Clause | Beneficial AI Foundation's [Lean proofs](https://github.com/Beneficial-AI-Foundation/curve25519-dalek-fork/tree/f6351dfe59cdd894f94260bc66de33d6bff8e6f6/curve25519-dalek/lean), through Aeneas, that its serial backends compute their specified results, of its fork's source; `admin/prove dalek` checks that the release rind builds translates to the same code in every definition rind's X25519 and Ed25519 reach in armv7's configuration, 32-bit with precomputed tables; the portable backend's 64-bit one is unchecked. [`proofs/`](proofs/README.md) restates those of `MontgomeryPoint::mul_clamped` and `mul_base_clamped` as axioms and proves rind's X25519 on armv7 around them, the public key on every CPU and the shared secret on CPUs without NEON; with [BoringSSL]'s NEON ladder, which rind's HOL Light proof covers, armv7's X25519 earns the ✓. It restates those of the ten Edwards and scalar functions rind's Ed25519 calls as axioms too, and proves rind's Ed25519 on armv7 around them on every CPU, whose SHA-384/512 runs [aws-lc]'s NEON or integer routine, which rind's HOL Light proofs cover, so armv7's Ed25519 earns the ✓ too. [`proofs/`](proofs/README.md) proves rind's port of its AVX2 backend's four-point multiplication, which Ed25519 verification runs, over models of its intrinsics that rind tests against the CPU; nothing yet covers the port's constant-time multiplication. Its `fiat` backend would run [fiat-crypto]'s verified field arithmetic instead, but only a `--cfg` flag for the whole build selects it, so rind refuses it rather than let the build pick. |
| [ref-impl-simulation] | copied: its twisted Edwards group law, `DalekSim/Edwards.lean`, as [`proofs/Rind/Edwards.lean`](proofs/Rind/Edwards.lean), which rind's Ed25519 proofs build on; no shipped code | MIT | it is itself a Lean proof, which `admin/prove lean` checks |
| [libsecp256k1] | ported: its constant-time safegcd inversion, `secp256k1_modinv32` and `secp256k1_modinv64`, to Rust, generalised from 256 bits to any length, for inversion modulo RSA moduli and edwards25519's group order and for coprimality on armv7 and the portable backend | MIT | nothing: Bernstein and Yang's paper and libsecp256k1's `doc/safegcd_implementation.md` argue its correctness, and [safegcd-bounds](https://github.com/sipa/safegcd-bounds/blob/master/genproofhd.md) proves, partly by computer, the divstep count rind runs for any length. rind's tests check it against s2n-bignum's, num-bigint's, and aws-lc's vectors. |
| [fiat-crypto] | copied, by `admin/import-fiat`: its NIST curve field and scalar arithmetic, for armv7 and the portable backend, with each select's mask and each subtraction's borrow out behind a value barrier, as its C has the masks with `--use-value-barrier`, and its additions, subtractions, and multiplications wrapping, so debug builds check none for overflow | MIT OR Apache-2.0 OR BSD-1-Clause | [Coq proofs](https://github.com/mit-plv/fiat-crypto/tree/67316f05d771f7f2db62beede59e9b56406a9efd) that each generated field operation is correct: evidence for the arithmetic of the Rust fiat-crypto prints. rind's copy is that Rust with `admin/import-fiat`'s mechanical edits, which `admin/import-fiat --check` undoes to fiat-crypto's exact files; the compiled copy is tested, not proved. rind's point formulas, inversion, and table lookup over them are not covered. |
| [verified-garbage] | copied, by `admin/import-vg`: its aarch64 SVE2 and NEON and x86_64 AVX-512 IFMA ChaCha20-Poly1305 seal and open, with the ChaCha20 and Poly1305 routines they call, its x86_64 ChaCha20 from 256 bytes on AVX2 and on AVX-512 VL, its aarch64 ChaCha20 on SVE2 and NEON, its x86_64 X25519 and Ed25519 for AVX-512 IFMA, with the SHA-512 and field and point routines they call, and the X25519 exchange and Ed25519 verification among them re-encoded for AVX-IFMA by `admin/avx-ifma` ✓, its x86_64 RSA public operation and CRT for AVX-512 IFMA, with the Montgomery product they call, its RSA `R² mod n` for a public modulus on x86_64 with BMI2 and ADX and on aarch64, its ML-KEM-768 encapsulation key check and encapsulation on x86_64 and on aarch64 with the SHA-3 instructions, and key generation and decapsulation on x86_64 with AVX-512, its aarch64 PBKDF2 over HMAC-SHA1 and HMAC-SHA256 with the crypto extension and over HMAC-SHA384 and HMAC-SHA512 with the SHA-512 instructions, its aarch64 SHA-384/512 block function for the SHA-512 instructions, its x86_64 HMAC-SHA384 and HMAC-SHA512 key setup for AVX-512 with AVX-512 FP16, and its P-256 public key derivation, ECDH, and ECDSA verification on x86_64 with BMI2 and ADX, ECDH and verification also for AVX-512 IFMA, and on aarch64, and its P-384 `d·G` on x86_64 and aarch64 and ECDSA verification on x86_64 with BMI2 and ADX and on aarch64, and its x86_64 AES-GCM seal and open with AVX-512, VAES, and VPCLMULQDQ, which rind runs on Zen 5 for long messages, its x86_64 AES-CTR with AVX2 and VAES, which rind runs from four blocks, and its aarch64 AES-GCM seal and open with the crypto extension, with the routine that writes their key's powers, which rind runs for AES-192 keys past the short path on cores without the SHA-3 instructions, with the Keccak, hash, arithmetic, and point routines and tables they call, as Rust naked functions, byte for byte but for `.base64` directives written out as `.byte`, which rind's minimum Rust cannot assemble; and, by `admin/import-vg-models` at the same commit, byte for byte, its Lean x86_64 and aarch64 ISA models, printers, and encoders, and the ML-KEM, SHA-3, Poly1305, and ChaCha20-Poly1305 specs, and the RSA, ChaCha20, X25519, Ed25519, P-256, P-384, and PBKDF2 specs and contracts, with the SHA-512 spec Ed25519's states and the MD5, SHA-1, SHA-2, and HMAC specs PBKDF2's take, that rind's proofs import or restate, and, for rind's leakage axioms, the ML-KEM, ChaCha20-Poly1305, and P-256 ECDH contracts and the implementation code (`Impl/`) of its aarch64 SVE2 ChaCha20-Poly1305 and x86_64 ML-KEM-768 and AVX-512 IFMA P-256 ECDH routines, with the `Impl/`, spec (`Spec/`), and proof framework (`Proof/Framework/`) modules it imports, and the AES, CTR, and CBC specs and contracts and VG's proofs of its AES rounds, key expansion, AES-CTR counter, and x86_64 AES-CBC decryption that rind's AES-CTR and AES-CBC proofs import, with the AES-mode, CMAC, GCM, and OCB specs and proofs they import, under `proofs/verified-garbage/`, with P-256's `CombTable7.lean` and `GTable9.lean` generated byte for byte by `admin/import-vg-models --tables`; and, adapted, its x86_64 AES-CBC decryption with AVX2 and VAES, `vg_aes_cbc_decrypt_unwiped_vaes`, which rind's Lean program `RindIsa/X86_64/AesCbcVaes.lean` restates reading the equivalent inverse cipher's key schedule rather than writing one from the forward schedule, and `admin/aes-cbc-vaes` encodes, which rind runs from sixteen blocks | Apache-2.0 OR BSD-3-Clause; the models taken under Apache-2.0 | [Lean proofs](https://github.com/pyca/verified-garbage/tree/7768cb5e97290ca61f29e75e8f22f4b267023554/lean) that each routine's machine code meets its contract (RFC 8439's for ChaCha20-Poly1305, RFC 7748's and RFC 8032's for X25519 and Ed25519, FIPS 203's for ML-KEM-768, SEC 1's, SP 800-56A's, and FIPS 186-5's for P-256's public keys, ECDH, and ECDSA verification, SEC 1's and FIPS 186-5's for P-384's public keys and ECDSA verification, RFC 8018's for PBKDF2, FIPS 180-4's for the SHA-384/512 block function, SP 800-38D's for AES-GCM, SP 800-38A's for AES-CTR and AES-CBC decryption), is memory safe, and takes the same branches and memory addresses whatever its secrets (but for whether ChaCha20-Poly1305's or AES-GCM's open authenticated, which their contracts let them reveal, and AES-GCM's count of prepared powers), over VG's own models of the instructions. The RSA routines rind runs are internal to VG, so their contracts are in its proofs rather than its trusted specification. `admin/prove vg` cosimulates those models for each instruction of VG's code, on the CPU or, where it lacks a feature, under Intel SDE or qemu-aarch64, but for `jmp`/`b`, static addresses, and a lone `ret`, which its bytes check covers, and checks that rind's copies are VG's text. rind claims no ✓ for this code until it imports the theorems: [`proofs/`](proofs/README.md) restates those of its x86_64 ChaCha20 as axioms, which so earns the ✓, and proves rind's Rust around them from 256 bytes, assuming the contract of rind's two-block AVX2 kernel, which runs a remainder of 65 to 255 bytes after the last whole 512-byte group, and that the CPU-feature checks find AVX2 or AVX-512 VL. It restates those of its aarch64 ChaCha20 as axioms too, which so earns the ✓, and proves rind's Rust around them on the requests they run, from 192 to 255 bytes, from 384 to 415, and from 448 with SVE2, and otherwise from 512 to 543, from 640 to 655, from 704 to 815, from 896 to 927, and from 960. It restates those of its x86_64 X25519 and Ed25519 as axioms too, which so earn the ✓, and proves rind's X25519 and Ed25519 API around them on CPUs with AVX-512 IFMA: the key types, which pass signing the digest and public key key-pair derivation wrote, and key loading. It imports those of its x86_64 RSA routines and proves rind's RSA verification and key loading around them, as well as SHA-256 signing for RSA-2048 keys with 1024-bit primes on x86_64 with BMI2 and ADX, PSS's where a proven SHA-256 routine runs, from PKCS#1 or PKCS#8 DER whose decoding its Lean proof covers, restates ML-KEM-768's as axioms and proves rind's encapsulation key check, encapsulation, key generation, and decapsulation around them, fallback included, which earns `✓` on the tiers where VG's routines run (encapsulation on x86_64 with and without AVX2 and on aarch64 with the SHA-3 instructions, and key generation and decapsulation on x86_64 with AVX-512), and restates its aarch64 SVE2 and NEON and its x86_64 AVX-512 IFMA ChaCha20-Poly1305's as axioms and proves rind's AEAD API around them, HChaCha20 over HACL*'s rounds included, which so earns the ✓, on aarch64 at every length with SVE2 and without it at the lengths the NEON routines run, and on x86_64 at the lengths that run the IFMA routines. It restates those of its P-256 routines as axioms and proves rind's P-256 ECDH and ECDSA around them, which so earns the ✓, and those of its P-384 routines as axioms and proves rind's P-384 key generation and ECDSA around them, which so earns the ✓. It restates that of its aarch64 SHA-384/512 block function, which is internal to VG, so its contract is in its proofs, as an axiom and proves rind's SHA-384/512, and the HMAC, HKDF, and Ed25519 over it, around it, which so earns the ✓. It restates those of its x86_64 HMAC-SHA384 and HMAC-SHA512 key setup as axioms, which so earns the ✓, and proves rind's HMAC, HKDF, and PBKDF2 key setup over them to be the one `HmacKey::new` computes. It restates those of its aarch64 PBKDF2 as axioms, which so earns the ✓, and proves rind's key setup, derivation, and verification around them, whose hash of a secret past a block runs rind's SHA-256 and SHA-512 proofs but rind's unproven SHA-1. It restates those of its aarch64 AES-GCM as axioms over VG's own SP 800-38D spec, which it proves is the Vale-based one rind's proofs use for AES-192, proves from a hand model of `VgKey::new` that rind's key context holds the key schedule and hash subkey VG's contract names, and proves rind's AES-GCM API around them for AES-192 keys on cores without SHA-3, which so keeps the ✓ there; it restates their constant-time theorems as axioms too, which no theorem about rind's wrapper uses yet, so the wrapper's timing rests on `admin/ctgrind`, which suppresses every secret-dependent branch report inside VG's open, and on `ct_qemu_aes_gcm_vg`. It restates those of its x86_64 AES-CTR as axioms, which so earns the ✓, and proves rind's AES-CTR API around them from four blocks, with VG's AES spec proven the one rind's Vale-based proofs use. rind proves its adapted AES-CBC decryption meets VG's CBC contract over the equivalent inverse cipher, binds its Rust call to that contract by an axiom `admin/prove lean` checks the bytes of, and proves rind's AES-CBC API around it from sixteen blocks on Linux and macOS. It restates those of its x86_64 AES-GCM as axioms too, with rind's proof that VG's AES-GCM spec is Vale's, and proves rind's AES-GCM API around them on Zen 5, which so earns the ✓ there. |
| [elliptic-curve] | copied, for the proofs only: its Lean library of elliptic curves, which the curve25519-dalek specs `proofs/curve25519-dalek` vendors state X25519 and edwards25519 over, as rind's fork in `proofs/elliptic-curve`, whose `RIND.md` lists rind's changes | Apache-2.0 | its own Lean proofs about the curves it defines; `admin/prove` builds and kernel-replays, with rind's, the modules BAIF's specs import |

rind's own code is licensed under Apache-2.0 OR ISC OR MIT-0. Copied code
keeps its source's copyright and license, which [LICENSE] lists with the
texts they require; dependencies ship their own. Every file under
`rind/src` names its license in a `SPDX-License-Identifier` comment, and
files Graviola wrote keep their `Written for Graviola by ...` header. The
`rind` crate as a whole is therefore `(Apache-2.0 OR ISC OR MIT-0) AND
(Apache-2.0 OR ISC OR MIT) AND Apache-2.0 AND ISC AND BSD-3-Clause AND
MIT`. The
adapter crates copy nothing under another license, so they stay
`Apache-2.0 OR ISC OR MIT-0`.
rind-ring runs ring's own tests, and rind-aws-lc-rs aws-lc-rs's, which keep
their sources' licenses and stay out of the published crates.

A change that copies code from a new source, or moves an algorithm to a
different one, updates this table and [LICENSE] in the same PR.

## s2n-bignum's constant-time theorems

s2n-bignum's `_SAFE` theorems prove, for every input, that the instructions a
routine executes and the addresses it accesses depend on no secret, and that
it runs no instruction whose timing depends on its operands. `admin/prove
bytes`, in the `prove` workflow, checks that each directly imported `asm!` block in
rind's release build holds the instructions listed in its proof in rind's
fork, whose [`RIND.md`](thirdparty/s2n-bignum/RIND.md) lists the proofs that
differ from upstream's, which `admin/prove hol-light` checks. A block
differs from its proof's code only as `admin/prove-bytes` lists, none of the
changes altering the result the proof states or making a branch, address, or
timing depend on a secret: the final `ret` is gone, as the Rust function
returns; an x86_64 routine using 256-bit registers ends with `vzeroupper`; an
aarch64 routine has no `BTI c`, as in the code the `_NOIBT_` theorems cover; a
routine returning from several places, or whose local subroutines follow its
`ret`, branches to the block's end from each such `ret`; and LLVM's assembler
writes some commutative x86_64 instructions with their sources swapped.

On x86_64, `bignum_mul_p521` replaces eight `shrd` instructions with
register-only shifts and ORs. `admin/prove lean` matches both encodings to
[the programs](proofs/verified-garbage/RindIsa/X86_64/MulP521.lean) and
[checks](proofs/Rind/X86_64/MulP521.lean) that the replacement preserves
the entire final state and address trace. The [axiom ledger](proofs/README.md#tcb--axiom-ledger)
records the correspondence assumed between the two x86 models.

On x86_64 rind also proves the branch and address traces of the AVX2
ML-KEM transforms, base products, multiplication cache, Montgomery conversion,
byte conversions and unpack, and scalar and four-way Keccak-f1600 in
[Lean](proofs/README.md#rinds-own-proofs-on-vgs-models). These proofs cover the inline assembly
blocks, allowing overlapping shared inputs. The table records upstream
coverage separately.

The table names, for each Rust function rind transliterates from s2n-bignum,
the routine it runs on each target and the subroutine `_SAFE` theorem that
covers it, or "none" where s2n-bignum proves none at the pinned revision.
The `mldsa_pointwise_acc_l4`, `l5`, and `l7` theorems on both targets and
`mldsa_pointwise` on x86_64 assume disjoint inputs, which the Rust wrappers'
shared borrows need not provide. rind's [x86_64](proofs/Rind/X86_64/MlDsaCt.lean)
and [aarch64](proofs/Rind/Aarch64/MlDsaCt.lean) Lean proofs cover these blocks
even when the inputs overlap, plus x86_64's `mldsa_ntt`, `mldsa_intt`, and
`mldsa_reduce`. For any two completed executions with the same public
pointers, the branches and memory addresses agree. Inferring constant time
from these traces also requires data-independent instruction timing.
`admin/prove lean` checks the blocks byte for byte against rind's Linux
release builds.

<!-- admin/prove-bytes inventory -->
| Function | x86_64 | aarch64 |
|---|---|---|
| `aes128_gcm_dec` | not imported | `aes128_gcm_dec`: `AES128_GCM_DEC_NOIBT_SUBROUTINE_SAFE` |
| `aes128_gcm_dec_alt` | not imported | `aes128_gcm_dec_alt`: `AES128_GCM_DEC_ALT_NOIBT_SUBROUTINE_SAFE` |
| `aes128_gcm_enc` | not imported | `aes128_gcm_enc`: `AES128_GCM_ENC_NOIBT_SUBROUTINE_SAFE` |
| `aes128_gcm_enc_alt` | not imported | `aes128_gcm_enc_alt`: `AES128_GCM_ENC_ALT_NOIBT_SUBROUTINE_SAFE` |
| `aes256_gcm_dec` | not imported | `aes256_gcm_dec`: `AES256_GCM_DEC_NOIBT_SUBROUTINE_SAFE` |
| `aes256_gcm_dec_alt` | not imported | `aes256_gcm_dec_alt`: `AES256_GCM_DEC_ALT_NOIBT_SUBROUTINE_SAFE` |
| `aes256_gcm_enc` | not imported | `aes256_gcm_enc`: `AES256_GCM_ENC_NOIBT_SUBROUTINE_SAFE` |
| `aes256_gcm_enc_alt` | not imported | `aes256_gcm_enc_alt`: `AES256_GCM_ENC_ALT_NOIBT_SUBROUTINE_SAFE` |
| `bignum_add` | `bignum_add`: none | `bignum_add`: none |
| `bignum_add_p25519` | `bignum_add_p25519`: none | `bignum_add_p25519`: none |
| `bignum_add_p256` | `bignum_add_p256`: none | `bignum_add_p256`: none |
| `bignum_add_p384` | `bignum_add_p384`: `BIGNUM_ADD_P384_SUBROUTINE_SAFE` | `bignum_add_p384`: `BIGNUM_ADD_P384_SUBROUTINE_SAFE` |
| `bignum_add_p521` | `bignum_add_p521`: `BIGNUM_ADD_P521_SUBROUTINE_SAFE` | `bignum_add_p521`: `BIGNUM_ADD_P521_SUBROUTINE_SAFE` |
| `bignum_bitsize` | `bignum_bitsize`: none | `bignum_bitsize`: none |
| `bignum_cmp_lt` | `bignum_lt`: none | `bignum_lt`: none |
| `bignum_coprime` | `bignum_coprime`: none | `bignum_coprime`: none |
| `bignum_copy_row_from_table` | `bignum_copy_row_from_table`: none | `bignum_copy_row_from_table`: `BIGNUM_COPY_ROW_FROM_TABLE_SUBROUTINE_SAFE` |
| `bignum_copy_row_from_table_16` | not imported | `bignum_copy_row_from_table_16`: `BIGNUM_COPY_ROW_FROM_TABLE_16_SUBROUTINE_SAFE` |
| `bignum_copy_row_from_table_32` | not imported | `bignum_copy_row_from_table_32`: `BIGNUM_COPY_ROW_FROM_TABLE_32_SUBROUTINE_SAFE` |
| `bignum_copy_row_from_table_8n` | not imported | `bignum_copy_row_from_table_8n`: `BIGNUM_COPY_ROW_FROM_TABLE_8N_SUBROUTINE_SAFE` |
| `bignum_ctz` | `bignum_ctz`: none | `bignum_ctz`: none |
| `bignum_demont` | `bignum_demont`: none | `bignum_demont`: none |
| `bignum_demont_p256` | `bignum_demont_p256`: none | `bignum_demont_p256`: none |
| `bignum_demont_p256_alt` | `bignum_demont_p256_alt`: none | not imported |
| `bignum_demont_p384` | `bignum_demont_p384`: none | `bignum_demont_p384`: none |
| `bignum_demont_p384_alt` | `bignum_demont_p384_alt`: none | not imported |
| `bignum_digitsize` | `bignum_digitsize`: none | `bignum_digitsize`: none |
| `bignum_emontredc_8n` | `bignum_emontredc_8n`: none | `bignum_emontredc_8n`: `BIGNUM_EMONTREDC_8N_SUBROUTINE_SAFE` |
| `bignum_eq` | `bignum_eq`: none | `bignum_eq`: none |
| `bignum_inv_p256` | `bignum_inv_p256`: none | `bignum_inv_p256`: none |
| `bignum_inv_p384` | `bignum_inv_p384`: none | `bignum_inv_p384`: none |
| `bignum_inv_p521` | `bignum_inv_p521`: `BIGNUM_INV_P521_SUBROUTINE_SAFE` | `bignum_inv_p521`: `BIGNUM_INV_P521_SUBROUTINE_SAFE` |
| `bignum_invsqrt_p25519` | `bignum_invsqrt_p25519`: none | `bignum_invsqrt_p25519_alt`: none |
| `bignum_invsqrt_p25519_alt` | `bignum_invsqrt_p25519_alt`: none | not imported |
| `bignum_invsqrt_p25519_narrow::bignum_invsqrt_p25519` | not imported | `bignum_invsqrt_p25519`: none |
| `bignum_kmul_16_32` | `bignum_kmul_16_32`: none | `bignum_kmul_16_32`: `BIGNUM_KMUL_16_32_SUBROUTINE_SAFE` |
| `bignum_kmul_32_64` | `bignum_kmul_32_64`: none | `bignum_kmul_32_64`: `BIGNUM_KMUL_32_64_SUBROUTINE_SAFE` |
| `bignum_ksqr_16_32` | `bignum_ksqr_16_32`: none | `bignum_ksqr_16_32`: `BIGNUM_KSQR_16_32_SUBROUTINE_SAFE` |
| `bignum_ksqr_32_64` | `bignum_ksqr_32_64`: none | `bignum_ksqr_32_64`: `BIGNUM_KSQR_32_64_SUBROUTINE_SAFE` |
| `bignum_madd_n25519` | `bignum_madd_n25519`: `BIGNUM_MADD_N25519_SUBROUTINE_SAFE` | `bignum_madd_n25519_alt`: `BIGNUM_MADD_N25519_ALT_SUBROUTINE_SAFE` |
| `bignum_madd_n25519_alt` | `bignum_madd_n25519_alt`: `BIGNUM_MADD_N25519_ALT_SUBROUTINE_SAFE` | not imported |
| `bignum_madd_n25519_narrow::bignum_madd_n25519` | not imported | `bignum_madd_n25519`: `BIGNUM_MADD_N25519_SUBROUTINE_SAFE` |
| `bignum_mod_n25519` | `bignum_mod_n25519`: `BIGNUM_MOD_N25519_SUBROUTINE_SAFE` | `bignum_mod_n25519`: `BIGNUM_MOD_N25519_SUBROUTINE_SAFE` |
| `bignum_mod_n256` | `bignum_mod_n256_4`: none | `bignum_mod_n256_4`: none |
| `bignum_mod_n384` | `bignum_mod_n384_6`: none | `bignum_mod_n384_6`: none |
| `bignum_mod_n521` | `bignum_mod_n521_9`: `BIGNUM_MOD_N521_9_SUBROUTINE_SAFE` | `bignum_mod_n521_9`: `BIGNUM_MOD_N521_9_SUBROUTINE_SAFE` |
| `bignum_mod_n521_alt` | `bignum_mod_n521_9_alt`: `BIGNUM_MOD_N521_9_ALT_SUBROUTINE_SAFE` | not imported |
| `bignum_modadd` | `bignum_modadd`: none | `bignum_modadd`: none |
| `bignum_modinv` | `bignum_modinv`: none | `bignum_modinv`: none |
| `bignum_modsub` | `bignum_modsub`: none | `bignum_modsub`: none |
| `bignum_montifier` | `bignum_montifier`: none | `bignum_montifier`: none |
| `bignum_montmul` | `bignum_montmul`: none | `bignum_montmul`: none |
| `bignum_montmul_p256` | `bignum_montmul_p256`: `BIGNUM_MONTMUL_P256_SUBROUTINE_SAFE` | `bignum_montmul_p256_alt`: none |
| `bignum_montmul_p256_alt` | `bignum_montmul_p256_alt`: none | not imported |
| `bignum_montmul_p384` | `bignum_montmul_p384`: `BIGNUM_MONTMUL_P384_SUBROUTINE_SAFE` | `bignum_montmul_p384_alt`: `BIGNUM_MONTMUL_P384_ALT_SUBROUTINE_SAFE` |
| `bignum_montmul_p384_alt` | `bignum_montmul_p384_alt`: `BIGNUM_MONTMUL_P384_ALT_SUBROUTINE_SAFE` | not imported |
| `bignum_montredc` | `bignum_montredc`: none | `bignum_montredc`: none |
| `bignum_montsqr` | not imported | `bignum_montsqr`: none |
| `bignum_montsqr_p256` | `bignum_montsqr_p256`: `BIGNUM_MONTSQR_P256_SUBROUTINE_SAFE` | `bignum_montsqr_p256_alt`: none |
| `bignum_montsqr_p256_alt` | `bignum_montsqr_p256_alt`: none | not imported |
| `bignum_montsqr_p384` | `bignum_montsqr_p384`: `BIGNUM_MONTSQR_P384_SUBROUTINE_SAFE` | `bignum_montsqr_p384_alt`: `BIGNUM_MONTSQR_P384_ALT_SUBROUTINE_SAFE` |
| `bignum_montsqr_p384_alt` | `bignum_montsqr_p384_alt`: `BIGNUM_MONTSQR_P384_ALT_SUBROUTINE_SAFE` | not imported |
| `bignum_mul` | `bignum_mul`: none | `bignum_mul`: `BIGNUM_MUL_SUBROUTINE_SAFE` |
| `bignum_mul_p25519` | `bignum_mul_p25519`: none | `bignum_mul_p25519_alt`: none |
| `bignum_mul_p25519_alt` | `bignum_mul_p25519_alt`: none | not imported |
| `bignum_mul_p25519_narrow::bignum_mul_p25519` | not imported | `bignum_mul_p25519`: none |
| `bignum_mul_p521` | `bignum_mul_p521`: `BIGNUM_MUL_P521_SUBROUTINE_SAFE` | `bignum_mul_p521_alt`: `BIGNUM_MUL_P521_ALT_SUBROUTINE_SAFE` |
| `bignum_mul_p521_alt` | `bignum_mul_p521_alt`: `BIGNUM_MUL_P521_ALT_SUBROUTINE_SAFE` | not imported |
| `bignum_mux` | `bignum_mux`: none | `bignum_mux`: none |
| `bignum_neg_p25519` | `bignum_neg_p25519`: `BIGNUM_NEG_P25519_SUBROUTINE_SAFE` | `bignum_neg_p25519`: `BIGNUM_NEG_P25519_SUBROUTINE_SAFE` |
| `bignum_neg_p256` | `bignum_neg_p256`: none | `bignum_neg_p256`: none |
| `bignum_neg_p384` | `bignum_neg_p384`: `BIGNUM_NEG_P384_SUBROUTINE_SAFE` | `bignum_neg_p384`: `BIGNUM_NEG_P384_SUBROUTINE_SAFE` |
| `bignum_neg_p521` | `bignum_neg_p521`: `BIGNUM_NEG_P521_SUBROUTINE_SAFE` | `bignum_neg_p521`: `BIGNUM_NEG_P521_SUBROUTINE_SAFE` |
| `bignum_negmodinv` | `bignum_negmodinv`: none | `bignum_negmodinv`: none |
| `bignum_optsub` | `bignum_optsub`: none | `bignum_optsub`: `BIGNUM_OPTSUB_SUBROUTINE_SAFE` |
| `bignum_sqr_p25519` | `bignum_sqr_p25519`: none | `bignum_sqr_p25519_alt`: none |
| `bignum_sqr_p25519_alt` | `bignum_sqr_p25519_alt`: none | not imported |
| `bignum_sqr_p25519_narrow::bignum_sqr_p25519` | not imported | `bignum_sqr_p25519`: none |
| `bignum_sqr_p521` | `bignum_sqr_p521`: `BIGNUM_SQR_P521_SUBROUTINE_SAFE` | `bignum_sqr_p521_alt`: `BIGNUM_SQR_P521_ALT_SUBROUTINE_SAFE` |
| `bignum_sqr_p521_alt` | `bignum_sqr_p521_alt`: `BIGNUM_SQR_P521_ALT_SUBROUTINE_SAFE` | not imported |
| `bignum_sub_p25519` | `bignum_sub_p25519`: none | `bignum_sub_p25519`: none |
| `bignum_tomont_p256` | `bignum_tomont_p256`: none | `bignum_tomont_p256`: none |
| `bignum_tomont_p256_alt` | `bignum_tomont_p256_alt`: none | not imported |
| `bignum_tomont_p384` | `bignum_tomont_p384`: `BIGNUM_TOMONT_P384_SUBROUTINE_SAFE` | `bignum_tomont_p384`: `BIGNUM_TOMONT_P384_SUBROUTINE_SAFE` |
| `bignum_tomont_p384_alt` | `bignum_tomont_p384_alt`: `BIGNUM_TOMONT_P384_ALT_SUBROUTINE_SAFE` | not imported |
| `curve25519_x25519` | `curve25519_x25519`: `CURVE25519_X25519_SUBROUTINE_SAFE` | `curve25519_x25519_byte_alt`: `CURVE25519_X25519_BYTE_ALT_SUBROUTINE_SAFE` |
| `curve25519_x25519_alt` | `curve25519_x25519_alt`: `CURVE25519_X25519_ALT_SUBROUTINE_SAFE` | not imported |
| `curve25519_x25519_narrow::curve25519_x25519` | not imported | `curve25519_x25519_byte`: `CURVE25519_X25519_BYTE_SUBROUTINE_SAFE` |
| `curve25519_x25519base` | `curve25519_x25519base`: `CURVE25519_X25519BASE_SUBROUTINE_SAFE` | `curve25519_x25519base_byte_alt`: `CURVE25519_X25519BASE_BYTE_ALT_SUBROUTINE_SAFE` |
| `curve25519_x25519base_alt` | `curve25519_x25519base_alt`: `CURVE25519_X25519BASE_ALT_SUBROUTINE_SAFE` | not imported |
| `curve25519_x25519base_narrow::curve25519_x25519base` | not imported | `curve25519_x25519base_byte`: `CURVE25519_X25519BASE_BYTE_SUBROUTINE_SAFE` |
| `edwards25519_decode` | `edwards25519_decode`: `EDWARDS25519_DECODE_SUBROUTINE_SAFE` | `edwards25519_decode_alt`: `EDWARDS25519_DECODE_ALT_SUBROUTINE_SAFE` |
| `edwards25519_decode_alt` | `edwards25519_decode_alt`: `EDWARDS25519_DECODE_ALT_SUBROUTINE_SAFE` | not imported |
| `edwards25519_decode_narrow::edwards25519_decode` | not imported | `edwards25519_decode`: `EDWARDS25519_DECODE_SUBROUTINE_SAFE` |
| `edwards25519_epadd` | `edwards25519_epadd`: none | `edwards25519_epadd_alt`: none |
| `edwards25519_epadd_alt` | `edwards25519_epadd_alt`: none | not imported |
| `edwards25519_epadd_narrow::edwards25519_epadd` | not imported | `edwards25519_epadd`: none |
| `edwards25519_epdouble` | `edwards25519_epdouble`: none | `edwards25519_epdouble_alt`: none |
| `edwards25519_epdouble_alt` | `edwards25519_epdouble_alt`: none | not imported |
| `edwards25519_epdouble_narrow::edwards25519_epdouble` | not imported | `edwards25519_epdouble`: none |
| `edwards25519_pdouble` | `edwards25519_pdouble`: none | `edwards25519_pdouble_alt`: none |
| `edwards25519_pdouble_alt` | `edwards25519_pdouble_alt`: none | not imported |
| `edwards25519_pdouble_narrow::edwards25519_pdouble` | not imported | `edwards25519_pdouble`: none |
| `edwards25519_scalarmulbase` | `edwards25519_scalarmulbase`: `EDWARDS25519_SCALARMULBASE_SUBROUTINE_SAFE` | `edwards25519_scalarmulbase_alt`: `EDWARDS25519_SCALARMULBASE_ALT_SUBROUTINE_SAFE` |
| `edwards25519_scalarmulbase_alt` | `edwards25519_scalarmulbase_alt`: `EDWARDS25519_SCALARMULBASE_ALT_SUBROUTINE_SAFE` | not imported |
| `edwards25519_scalarmulbase_narrow::edwards25519_scalarmulbase` | not imported | `edwards25519_scalarmulbase`: `EDWARDS25519_SCALARMULBASE_SUBROUTINE_SAFE` |
| `mldsa_caddq` | `mldsa_caddq`: `MLDSA_CADDQ_SUBROUTINE_SAFE` | `mldsa_caddq`: `MLDSA_CADDQ_SUBROUTINE_SAFE` |
| `mldsa_chknorm` | `mldsa_chknorm`: `MLDSA_CHKNORM_SUBROUTINE_SAFE` | `mldsa_chknorm`: `MLDSA_CHKNORM_SUBROUTINE_SAFE` |
| `mldsa_decompose_32` | `mldsa_decompose_32`: `MLDSA_DECOMPOSE_32_SUBROUTINE_SAFE` | `mldsa_decompose_32`: `MLDSA_DECOMPOSE_32_SUBROUTINE_SAFE` |
| `mldsa_decompose_88` | `mldsa_decompose_88`: `MLDSA_DECOMPOSE_88_SUBROUTINE_SAFE` | `mldsa_decompose_88`: `MLDSA_DECOMPOSE_88_SUBROUTINE_SAFE` |
| `mldsa_intt` | `mldsa_intt`: none | `mldsa_intt`: `MLDSA_INTT_SUBROUTINE_SAFE` |
| `mldsa_ntt` | `mldsa_ntt`: none | `mldsa_ntt`: `MLDSA_NTT_SUBROUTINE_SAFE` |
| `mldsa_nttunpack` | `mldsa_nttunpack`: `MLDSA_NTTUNPACK_SUBROUTINE_SAFE` | not imported |
| `mldsa_pointwise` | `mldsa_pointwise`: `MLDSA_POINTWISE_SUBROUTINE_SAFE` | `mldsa_pointwise`: `MLDSA_POINTWISE_SUBROUTINE_SAFE` |
| `mldsa_pointwise_acc_l4` | `mldsa_pointwise_acc_l4`: `MLDSA_POINTWISE_ACC_L4_SUBROUTINE_SAFE` | `mldsa_pointwise_acc_l4`: `MLDSA_POINTWISE_ACC_L4_SUBROUTINE_SAFE` |
| `mldsa_pointwise_acc_l5` | `mldsa_pointwise_acc_l5`: `MLDSA_POINTWISE_ACC_L5_SUBROUTINE_SAFE` | `mldsa_pointwise_acc_l5`: `MLDSA_POINTWISE_ACC_L5_SUBROUTINE_SAFE` |
| `mldsa_pointwise_acc_l7` | `mldsa_pointwise_acc_l7`: `MLDSA_POINTWISE_ACC_L7_SUBROUTINE_SAFE` | `mldsa_pointwise_acc_l7`: `MLDSA_POINTWISE_ACC_L7_SUBROUTINE_SAFE` |
| `mldsa_poly_use_hint_32` | `mldsa_poly_use_hint_32`: `MLDSA_POLY_USE_HINT_32_SUBROUTINE_SAFE` | `mldsa_poly_use_hint_32`: `MLDSA_USE_HINT_32_SUBROUTINE_SAFE` |
| `mldsa_poly_use_hint_88` | `mldsa_poly_use_hint_88`: `MLDSA_POLY_USE_HINT_88_SUBROUTINE_SAFE` | `mldsa_poly_use_hint_88`: `MLDSA_USE_HINT_88_SUBROUTINE_SAFE` |
| `mldsa_polyz_unpack_17` | `mldsa_polyz_unpack_17`: `MLDSA_POLYZ_UNPACK_17_SUBROUTINE_SAFE` | `mldsa_polyz_unpack_17`: `MLDSA_POLYZ_UNPACK_17_SUBROUTINE_SAFE` |
| `mldsa_polyz_unpack_19` | `mldsa_polyz_unpack_19`: `MLDSA_POLYZ_UNPACK_19_SUBROUTINE_SAFE` | `mldsa_polyz_unpack_19`: `MLDSA_POLYZ_UNPACK_19_SUBROUTINE_SAFE` |
| `mldsa_reduce` | `mldsa_reduce`: none | not imported |
| `mldsa_rej_uniform_eta2_vartime` | `mldsa_rej_uniform_eta2_VARIABLE_TIME`: `MLDSA_REJ_UNIFORM_ETA2_SUBROUTINE_SAFE` | `mldsa_rej_uniform_eta2_VARIABLE_TIME`: `MLDSA_REJ_UNIFORM_ETA2_SUBROUTINE_SAFE` |
| `mldsa_rej_uniform_eta4_vartime` | `mldsa_rej_uniform_eta4_VARIABLE_TIME`: `MLDSA_REJ_UNIFORM_ETA4_SUBROUTINE_SAFE` | `mldsa_rej_uniform_eta4_VARIABLE_TIME`: `MLDSA_REJ_UNIFORM_ETA4_SUBROUTINE_SAFE` |
| `mldsa_rej_uniform_vartime` | `mldsa_rej_uniform_VARIABLE_TIME`: `MLDSA_REJ_UNIFORM_SUBROUTINE_SAFE` | `mldsa_rej_uniform_VARIABLE_TIME`: `MLDSA_REJ_UNIFORM_SUBROUTINE_SAFE` |
| `mlkem_basemul_k2` | `mlkem_basemul_k2`: none | `mlkem_basemul_k2`: `MLKEM_BASEMUL_K2_SUBROUTINE_SAFE` |
| `mlkem_basemul_k3` | `mlkem_basemul_k3`: none | `mlkem_basemul_k3`: `MLKEM_BASEMUL_K3_SUBROUTINE_SAFE` |
| `mlkem_basemul_k4` | `mlkem_basemul_k4`: none | `mlkem_basemul_k4`: `MLKEM_BASEMUL_K4_SUBROUTINE_SAFE` |
| `mlkem_frombytes` | `mlkem_frombytes`: none | not imported |
| `mlkem_intt` | `mlkem_intt`: none | `mlkem_intt`: `MLKEM_INTT_SUBROUTINE_SAFE` |
| `mlkem_mulcache_compute` | `mlkem_mulcache_compute`: none | `mlkem_mulcache_compute`: `MLKEM_MULCACHE_COMPUTE_SUBROUTINE_SAFE` |
| `mlkem_ntt` | `mlkem_ntt`: none | `mlkem_ntt`: `MLKEM_NTT_SUBROUTINE_SAFE` |
| `mlkem_reduce` | `mlkem_reduce`: `MLKEM_REDUCE_SUBROUTINE_SAFE` | `mlkem_reduce`: `MLKEM_REDUCE_SUBROUTINE_SAFE` |
| `mlkem_rej_uniform_vartime` | `mlkem_rej_uniform_VARIABLE_TIME`: `MLKEM_REJ_UNIFORM_SUBROUTINE_SAFE` | `mlkem_rej_uniform_VARIABLE_TIME`: `MLKEM_REJ_UNIFORM_SUBROUTINE_SAFE` |
| `mlkem_tobytes` | `mlkem_tobytes`: none | `mlkem_tobytes`: `MLKEM_TOBYTES_SUBROUTINE_SAFE` |
| `mlkem_tomont` | `mlkem_tomont`: none | `mlkem_tomont`: `MLKEM_TOMONT_SUBROUTINE_SAFE` |
| `mlkem_unpack` | `mlkem_unpack`: none | not imported |
| `p256_montjadd` | `p256_montjadd`: `P256_MONTJADD_SUBROUTINE_SAFE` | `p256_montjadd_alt`: `P256_MONTJADD_ALT_SUBROUTINE_SAFE` |
| `p256_montjadd_alt` | `p256_montjadd_alt`: `P256_MONTJADD_ALT_SUBROUTINE_SAFE` | not imported |
| `p256_montjdouble` | `p256_montjdouble`: `P256_MONTJDOUBLE_SUBROUTINE_SAFE` | `p256_montjdouble_alt`: `P256_MONTJDOUBLE_ALT_SUBROUTINE_SAFE` |
| `p256_montjdouble_alt` | `p256_montjdouble_alt`: `P256_MONTJDOUBLE_ALT_SUBROUTINE_SAFE` | not imported |
| `p256_montjmixadd` | `p256_montjmixadd`: none | `p256_montjmixadd_alt`: none |
| `p256_montjmixadd_alt` | `p256_montjmixadd_alt`: none | not imported |
| `p256_montjmixadd_narrow::p256_montjmixadd` | not imported | `p256_montjmixadd`: none |
| `p256_scalarmul` | `p256_scalarmul`: none | `p256_scalarmul_alt`: none |
| `p256_scalarmul_alt` | `p256_scalarmul_alt`: none | not imported |
| `p256_scalarmul_narrow::p256_scalarmul` | not imported | `p256_scalarmul`: none |
| `p256_scalarmulbase` | not imported | `p256_scalarmulbase_alt`: none |
| `p256_scalarmulbase_narrow::p256_scalarmulbase` | not imported | `p256_scalarmulbase`: none |
| `p384_montjadd` | `p384_montjadd`: `P384_MONTJADD_SUBROUTINE_SAFE` | `p384_montjadd_alt`: `P384_MONTJADD_ALT_SUBROUTINE_SAFE` |
| `p384_montjadd_alt` | `p384_montjadd_alt`: `P384_MONTJADD_ALT_SUBROUTINE_SAFE` | not imported |
| `p384_montjdouble` | `p384_montjdouble`: `P384_MONTJDOUBLE_SUBROUTINE_SAFE` | `p384_montjdouble_alt`: `P384_MONTJDOUBLE_ALT_SUBROUTINE_SAFE` |
| `p384_montjdouble_alt` | `p384_montjdouble_alt`: `P384_MONTJDOUBLE_ALT_SUBROUTINE_SAFE` | not imported |
| `p384_montjmixadd` | `p384_montjmixadd`: none | `p384_montjmixadd_alt`: none |
| `p384_montjmixadd_alt` | `p384_montjmixadd_alt`: none | not imported |
| `p384_montjmixadd_narrow::p384_montjmixadd` | not imported | `p384_montjmixadd`: none |
| `p384_montjscalarmul` | `p384_montjscalarmul`: `P384_MONTJSCALARMUL_SUBROUTINE_SAFE` | `p384_montjscalarmul_alt`: `P384_MONTJSCALARMUL_ALT_SUBROUTINE_SAFE` |
| `p384_montjscalarmul_alt` | `p384_montjscalarmul_alt`: `P384_MONTJSCALARMUL_ALT_SUBROUTINE_SAFE` | not imported |
| `p384_montjscalarmul_narrow::p384_montjscalarmul` | not imported | `p384_montjscalarmul`: `P384_MONTJSCALARMUL_SUBROUTINE_SAFE` |
| `p521_jadd` | `p521_jadd`: `P521_JADD_SUBROUTINE_SAFE` | `p521_jadd_alt`: none |
| `p521_jadd_alt` | `p521_jadd_alt`: `P521_JADD_ALT_SUBROUTINE_SAFE` | not imported |
| `p521_jadd_narrow::p521_jadd` | not imported | `p521_jadd`: none |
| `p521_jdouble` | `p521_jdouble`: `P521_JDOUBLE_SUBROUTINE_SAFE` | `p521_jdouble_alt`: `P521_JDOUBLE_ALT_SUBROUTINE_SAFE` |
| `p521_jdouble_alt` | `p521_jdouble_alt`: `P521_JDOUBLE_ALT_SUBROUTINE_SAFE` | not imported |
| `p521_jdouble_narrow::p521_jdouble` | not imported | `p521_jdouble`: `P521_JDOUBLE_SUBROUTINE_SAFE` |
| `p521_jmixadd` | `p521_jmixadd`: none | `p521_jmixadd_alt`: none |
| `p521_jmixadd_alt` | `p521_jmixadd_alt`: none | not imported |
| `p521_jmixadd_narrow::p521_jmixadd` | not imported | `p521_jmixadd`: none |
| `p521_jscalarmul` | `p521_jscalarmul`: `P521_JSCALARMUL_SUBROUTINE_SAFE` | `p521_jscalarmul_alt`: `P521_JSCALARMUL_ALT_SUBROUTINE_SAFE` |
| `p521_jscalarmul_alt` | `p521_jscalarmul_alt`: `P521_JSCALARMUL_ALT_SUBROUTINE_SAFE` | not imported |
| `p521_jscalarmul_narrow::p521_jscalarmul` | not imported | `p521_jscalarmul`: `P521_JSCALARMUL_SUBROUTINE_SAFE` |
| `sha3_keccak2_f1600` | not imported | `sha3_keccak2_f1600`: `SHA3_KECCAK2_F1600_SUBROUTINE_SAFE` |
| `sha3_keccak4_f1600` | not imported | `sha3_keccak4_f1600`: `SHA3_KECCAK4_F1600_SUBROUTINE_SAFE` |
| `sha3_keccak4_f1600_alt::sha3_keccak4_f1600` | `sha3_keccak4_f1600_alt`: none | `sha3_keccak4_f1600_alt`: `SHA3_KECCAK4_F1600_ALT_SUBROUTINE_SAFE` |
| `sha3_keccak_f1600` | `sha3_keccak_f1600`: none | `sha3_keccak_f1600`: `SHA3_KECCAK_F1600_SUBROUTINE_SAFE` |
| `sha3_keccak_f1600_alt2::sha3_keccak_f1600` | not imported | `sha3_keccak_f1600_alt2`: `SHA3_KECCAK_F1600_ALT2_SUBROUTINE_SAFE` |
| `sha3_keccak_f1600_alt::sha3_keccak_f1600` | not imported | `sha3_keccak_f1600_alt`: `SHA3_KECCAK_F1600_ALT_SUBROUTINE_SAFE` |
| `word_recip` | `word_recip`: none | `word_recip`: none |
<!-- end admin/prove-bytes inventory -->

## Implementation details

### RSA
On x86_64 and aarch64, the Montgomery products are mostly aws-lc's, and
s2n-bignum provides the rest of the arithmetic, under the exponentiation
described below. x86_64 runs aws-lc's Montgomery multiplication as aws-lc's
`bn_mul_mont` picks it (`bn_mul4x_mont` for moduli whose width in 64-bit words
is a multiple of four, `bn_sqr8x_mont` for squaring a multiple of eight, each
by `mulx` with ADX, and `bn_mul_mont_nohw` for other widths), other than
1024- and 2048-bit moduli on CPUs with ADX, where s2n-bignum's Karatsuba
routines are as fast or faster, and the RSAZ paths below. aarch64 runs
aws-lc's `bn_mul_mont`, which picks its own squaring or 4x routine by the
width, at every size: on a Neoverse-N2 it measured 1.15 to 2 times as fast as
s2n-bignum's generic routines, and faster than its Karatsuba routines for
1024- and 2048-bit moduli.
armv7 runs the same exponentiation over aws-lc's 32-bit ARM `bn_mul_mont`
routines as aws-lc picks them (`bn_mul8x_mont_neon` with NEON for moduli whose
width in 32-bit words is a multiple of eight, and `bn_mul_mont_nohw`
otherwise), and the rest of the arithmetic in rind's portable Rust. The
portable backend runs it all in that Rust, over 64-bit limbs on 64-bit
targets and 32-bit ones elsewhere: its Montgomery products below 16 limbs by
rind's loop (Koç, Acar, and Kaliski's CIOS method), and wider ones and its
squarings by forming the product, each square's cross products once, then
reducing it, adding two rows a pass in two carry chains. A single-row
`x += y * u` issues each block of four products before that block's carry
chain, and finishes a remainder of one to three limbs one limb at a time;
blocking the two-row passes the same way measured up to 7% slower over
64-bit limbs, so they stay a limb at a time. Products split by Karatsuba's
method from 32 limbs and squares from 64, as aws-lc's C does from 16 words.
RSA signing and verification at 2048 to 8192 bits measured at 0.78 to 0.93×
aws-lc's C time without assembly on x86_64: each the median of eight
`rind-bench` runs alternating with the code before the blocks, on a shared
two-vCPU Xeon cloud VM.
On x86_64 CPUs with AVX2 but without ADX, the private operation's exponentiation modulo each 1024-bit
prime of RSA-2048 runs aws-lc's RSAZ, as aws-lc does there: Montgomery
products on AVX2 over 29-bit limbs, and a 5-bit fixed window whose table
entry is gathered by masking all 32 entries. Otherwise x86_64 runs aws-lc's
5-bit window, as `BN_mod_exp_mont_consttime` does, gathering each entry by
masking all 32 entries with AVX2, and otherwise by s2n-bignum's verified
routine, which reads every entry. For moduli of a
multiple of 512 bits other than 1024 and 2048 bits with ADX, it runs aws-lc's
`bn_power5` instead: five squarings and the product by an entry gathered by
masking all 32, in one call.
On x86_64 CPUs with AVX-512 IFMA (with F, VL, BMI2, and ADX), RSA runs
[verified-garbage]'s routines where they measured faster than rind's at
every size they cover, under rind's key types, checks, padding, and fault
check. The public operation of a 2048-, 3072-, or 4096-bit modulus with
e = 65537 runs its almost Montgomery products over 52-bit limbs, at 0.49 to
0.56× rind's time on Zen 4; other moduli and exponents keep rind's, as VG
falls back to 64-bit products there that measured 1.15 to 1.54× slower at
2056 bits. Both exponentiations of the CRT for 1024- or 2048-bit primes run
at once by its CRT, at 0.96 and 0.98× the dual RSAZ's time on Zen 4, about
0.9 on Zen 5, and 0.74 and 0.96 on a Granite Rapids Xeon, by a fixed window
whose entries are gathered by masking all of them. On CPUs with AVX512_FP16
(Intel's since Sapphire Rapids) it takes its form for two 512-bit
multipliers, as VG's own dispatch does, and so it does for 2048-bit keys on
AMD family 1Ah model 44h, Zen 5's Granite Ridge die (Ryzen 9000 desktops,
Fire Range laptops such as the Ryzen 9 9955HX, and EPYC 4005), where a
Ryzen 9 9950X ran it at 0.75× the other form's time. Zen 4 ran it 1.17×
slower and a mobile Ryzen AI 9 HX 470 (model 24h) 1.21× slower, so they and
the family 1Ah models nobody has timed keep the other form. It runs
1536-bit primes too: at VG
`7768cb5e`, a 3072-bit key's CRT took 0.82× the dual RSAZ's time on Granite
Rapids Xeons, 0.89 on an EPYC 9V74 (Zen 4), and 0.86 to 0.89 on a Ryzen 9
9950X (Zen 5), where at VG's earlier pin `0aa40d6c` it had measured 1.2 to
1.5× slower, so CPUs without AVX512_FP16 kept the dual RSAZ then. No Intel
CPU with IFMA but without AVX512_FP16, such as Ice Lake, was measured; it
takes the form Zen 4 does. The dual
RSAZ, as aws-lc's `BN_mod_exp_mont_consttime_x2` runs it, takes almost
Montgomery products on 256-bit vectors over 52-bit limbs, two moduli at a
time, and a 5-bit fixed window whose table entries are gathered by masking
all 32. It runs the keys of 1536- and 2048-bit-class primes whose modulus
has one word fewer than theirs together (2945 to 3008 bits, and 3969 to
4032), which neither form of VG's CRT takes.
Valgrind runs no AVX-512, so `admin/ct-sde` checks each of these under Intel
SDE instead.

A public key's `R² mod n`, for its Montgomery products, runs
[verified-garbage]'s `vg_rsa_public_precompute_adx` on x86_64 CPUs with
BMI2 and ADX for moduli whose width is a multiple of four 64-bit words and
whose top bit is set (every 2048-, 3072-, 4096-, 6144-, and 8192-bit
modulus), and its
`vg_rsa_public_precompute` on aarch64: `w` steps of long division by the
modulus rather than rind's `k + 1` modular doublings. On Zen 5 the x86_64
routine measured 2.5 to 3.2× as fast as rind's, which other moduli keep, as
VG's routine falls back to doublings and squarings there, 6.7× as slow at
2056 bits, and without ADX was slower at every size.

The RSA private operation always uses the CRT optimisation.

On aarch64 and armv7, modular exponentiation uses a 5-bit fixed exponent window, as aws-lc's does,
and the term is selected by the exponent bits from the table of base powers in a side-channel-free way.

On every architecture, the private operation is always followed by the public operation to verify the result
(and the result compared in a side-channel-free way).

RSA signs and verifies with PKCS#1 v1.5 and PSS, and encrypts with OAEP on
SHA-1, SHA-256, SHA-384, or SHA-512.  Private keys have 2048- to 8192-bit
moduli; verification also takes 1024-bit moduli and SHA-1, but only under
`rsa::verify::legacy`.  Every key refuses a public exponent that is
even, 1, or over 33 bits, and a private key whose components disagree is
refused when it loads, as aws-lc's `RSA_check_key` does.  Public keys load
from PKCS#1 `RSAPublicKey` or `SubjectPublicKeyInfo` DER, or from their
modulus and exponent.  Each OAEP key is bound to one hash.  OAEP decryption is
constant time through its padding check, and fails every malformed
ciphertext with the same error, so it is no Manger oracle.  PKCS#1 v1.5
encryption, which invites padding-oracle attacks, is refused.

RSA blind signatures (RFC 9474) take no arithmetic of their own: a client
blinds a message's RSASSA-PSS encoding by the public operation on a random
blind and a Montgomery multiplication, the server signs it by the private
operation above, checked against its public key, and the client unblinds the
reply by the blind's inverse, from `bignum_modinv`.  Rather than
RSASSA-PSS-VERIFY, which would branch on what a malicious reply unblinds to
(1 unblinds to the inverse itself), the client checks in constant time that
the result's public operation gives the very encoding it blinded.  Blinding
and unblinding run in constant time in the message, its prefix and salt, and
the blind, revealing only which candidate blinds rejection sampling discards
and whether the reply was good.

RSA key generation is supported for five fixed key sizes between 2048-8192-bits.
All generated keys have e = 0x10001 and, as in aws-lc, d reduced mod
lcm(p - 1, q - 1).  Generation runs in constant time in the primes, revealing
only which candidates it discards and, for one trial division discards, the
first group of small primes that divides it, as aws-lc's trial division
stops at the first prime that divides.  Each candidate is first divided by
the odd primes below 2^14, a remainder per group of primes whose product
fits in 32 bits, which leaves about 12% of random odd candidates for
Miller-Rabin against 17% for the 1024-bit product of the primes to 743 that
`bignum_coprime` checked before.  Nearly all of generation's time is
Miller-Rabin rounds on composites, so on a shared Sapphire Rapids VM
(2026-12-05) RSA-2048's instruction count with fixed randomness fell 28%
over 30 seeds, and mean CPU time per key, against aws-lc-rs's, went from
51 to 42 ms (68) at 2048 bits over 200 keys, 174 to 152 ms (242) at 3072
over 80, and 513 to 417 ms (752) at 4096 over 40.

### ECC
On x86_64 and aarch64, all ECC field and scalar arithmetic are provided by
s2n-bignum, except P256's on x86_64 where aws-lc's is named below, and
Ed25519 verification's and ristretto255's and edwards25519's constant-time
multiplication's on x86_64 CPUs with AVX2 but without ADX, and on Zen 3,
which run curve25519-dalek's AVX2 backend. Coffee Lake U0 also runs that
backend for Ed25519 verification. Ed25519 verification splits `k`
by the extended Euclidean algorithm on `8L` and `k`, stopped halfway, then
sums four multiples by Straus's method: width-5 non-adjacent forms of the
two half-size scalars over tables of `-R`'s and `±A`'s odd multiples, and
width-8 forms of `v S`'s two 128-bit halves over 10 KiB static tables each
of `B`'s and `[2^128]B`'s, so the loop runs about 128 doublings. The rest
of this section describes those backends.

On x86_64 CPUs with AVX-512 IFMA (with F, VL, AVX2, BMI1, BMI2, and ADX),
X25519 and Ed25519 run [verified-garbage]'s routines instead, its variants
for CPUs without the SHA-512 instructions, as its own dispatch picks on
every CPU with IFMA measured so far. Each is a whole RFC 7748 or RFC 8032
operation, Ed25519's SHA-512 included, since VG's lower routines are
internal ones without a contract of their own. rind keeps its key types,
loading, and checks, so it still refuses small-order Ed25519 public keys,
which VG accepts, and decodes a public key when it loads, though VG decodes
it again to verify. VG's verification checks what rind's does: canonical
encodings, `S < L`, and the equation without the cofactor, for `k` reduced
modulo `L`. On a Zen 4 EPYC 9V74, VG took 0.52-0.67 of rind's time for
X25519, and 0.66, 0.68, and 0.55 for Ed25519 key generation, signing, and
verification, in [run 43531095881]; on Zen 5 (a Ryzen 9 9950X), against
the code it replaced, 0.62-0.72 for X25519 and 0.61, 0.67, and 0.85 for
Ed25519, in [kixel-ai/rind#845](https://github.com/kixel-ai/rind/pull/845); and on a
Xeon 6975P-C, 0.66-0.72 for X25519 and 0.69, 0.66, and 0.90 for Ed25519,
in [run 44171095372] against [run 43881997679] before the switch. Without
IFMA, VG lost at some operation on every CPU measured: on a Zen 4 EPYC 9V74
whose VM hid AVX-512, 0.92-0.97 but 1.07 for verification, in [run
44169300257]; 1.10-1.77 on that run's tiers that deny ADX or AVX2; 1.09 for
signing on a Zen 3 Ryzen 9 5900XT; and up to 1.17 for verification on Arrow
Lake, whose SHA-512 instructions VG also runs, though under load.

CPUs with AVX-IFMA, the VEX encoding of IFMA, and AVX2, BMI1, BMI2, and ADX
but no AVX-512 IFMA, such as Arrow Lake, run X25519 and Ed25519 verification
on the same routines re-encoded by `admin/avx-ifma` ✓. The transform maps each
EVEX instruction on a ymm register to its VEX form and changes nothing else,
except that VG's X25519 ladder holds three accumulators in ymm16 to ymm18,
which VEX cannot name, so each live range of one moves onto a ymm register
dead throughout it, or else stays in one while a 96-byte stack frame around
the ladder's loop saves what it displaces. Like any stack temporary
(AGENTS.md), that frame is not wiped when it is freed. The re-encoded routines
are not VG's bytes, but rind's Lean proof shows the re-encoded X25519 meets
VG's contract from VG's proof, and Ed25519 verification is VG's code with VEX
encodings, so both carry the ✓ (`proofs/README.md`, "The AVX-IFMA
re-encoding"). VG's key generation and signing, and X25519's public key, use
512-bit registers, so those stay on s2n-bignum, as does verification through a
key pair's own public key, which shares the key pair's arithmetic; a public
key loaded from its bytes takes the re-encoded routine. Ed25519 verification
uses VG's variant for CPUs without the SHA-512 instructions, so no `vsha512`
instruction runs. On a Core Ultra 7 270K Plus, against s2n-bignum's mulx
routines in five paired rounds on each core type, X25519's agreement took 0.90
of their time on a P-core and 0.66 on an E-core (with key generation, 0.92 and
0.73), and Ed25519 verification 0.89 and 0.94. Zen 5 has AVX-512 IFMA, and no
AVX-IFMA, so it runs the AVX-512 routines.

Where s2n-bignum ships a routine in two verified variants, aarch64 runs the
scalar `_alt` one under the plain name: on Apple's M1 and M4 and on Neoverse
N2 it runs every curve routine rind uses in 50-98% of the time of the
other, which mixes in SIMD multiplies.

P256 base point multiplication on x86_64 runs aws-lc's algorithm: 7-bit Booth
windows over 37 rows of 64 affine points (a 152KB constant table), each row
scanned whole by rind's constant-time Rust select and added by aws-lc's mixed
addition, `ecp_nistz256_point_add_affine`, with `mulq` or with BMI2 and ADX,
in the order aws-lc's `ecp_nistz256_point_mul_base` runs them. On
aarch64 it is s2n-bignum's `p256_scalarmulbase`, over 6-bit Booth windows and
a table of each window's 32 multiples (an 88KB constant table). Variable
point multiplication is s2n-bignum's `p256_scalarmul` on both, whose proof
covers the conversion back to affine coordinates.

armv7 runs the aarch64 algorithms for P256 in portable Rust, over
fiat-crypto's field and scalar arithmetic, except its field Montgomery
multiplication and squaring, and its field addition and subtraction, which
are [OpenSSL]'s `ecp_nistz256-armv4` assembly (`ecp_nistz256_mul_mont` and `ecp_nistz256_sqr_mont`: 450 cycles
each on a Cortex-A7 against rind's 631 and 535), and its scalar Montgomery
multiplication, which is rind's. The assembly is unproven, so the check mark
on armv7's P-256 covers fiat-crypto's other arithmetic only, and the
multiplication waits on a proof of that assembly. The Rust multiplication
below, which the other 32-bit targets run, is tested against fiat-crypto
and not proven either. LLVM compiles fiat-crypto's
32-bit multiplication to save and restore the one carry flag 171 times a
call, between its interleaved carry chains; rind's carry in 64-bit
accumulators (`umaal`) instead, in 560 instructions run to fiat-crypto's
1,375. fiat-crypto cannot generate an unsaturated P256, as it does P521:
its bounds checks fail at every 32-bit limb count from 9 to 16. armv7's
P384 runs rind's Montgomery multiplication and squaring the same way, in
1,151 instructions to fiat-crypto's 2,254, over fiat-crypto's other field
and scalar arithmetic. The portable backend runs the same on 32-bit
targets other than armv7, and on 64-bit ones over fiat-crypto's 64-bit
arithmetic whole, its multiplication included.

P-256 runs [verified-garbage]'s routines instead where they measured faster
than rind's at every size, each a whole operation on encoded keys under
rind's key types and glue: ECDH, which validates the peer's point again, and
ECDSA verification of the hash's leftmost 256 bits, on x86_64 with BMI2 and
ADX (and AVX and AVX2), over 52-bit limbs with AVX-512 IFMA. On aarch64,
verification always uses VG. ECDH and public-key derivation use VG on
aarch64 unless a Cortex-A72 or A76 selects the narrow schedules. On x86_64,
public-key derivation uses VG on Intel and with AVX-512 IFMA. In CI, rind's time over aws-lc-rs's fell to 0.87 of what it
was for ECDH and to 0.66 to 0.80 for verification on x86_64 with IFMA, and
to 0.85 to 0.97 for every P-256 row on Neoverse N2. On an Arrow Lake core a public key's derivation took 0.88 of rind's time and
0.92 on Zen 5, but 1.02 to 1.06 on Zen 3, so AMD CPUs without IFMA keep
rind's for it. VG signs only by RFC 6979, so signing keeps rind's hedged
nonce and arithmetic and takes VG's derivation only for the nonce's point.
Without ADX VG measured slower, so rind's code runs there. rind's P-256
proofs cover both: they compose VG's theorems about its routines with
rind's proof of the glue around them, as `proofs/README.md` describes.

On Cortex-A72 and Cortex-A76, the narrow s2n-bignum routines handle ECDH,
public-key derivation, and signing's nonce point. Their routine proofs do
not yet compose with rind's end-to-end Lean proof. Timed interleaved with
VG over 9 rounds, key generation on a Pi 5's Cortex-A76 took 22.80 µs
against VG's 28.11 (aws-lc-rs 26.93), ECDH 125.07 against
176.33 (133.37), and signing 28.09 against 33.38 (47.29); on a Pi 4's
Cortex-A72, 41.60 against 44.32 (52.22), 228.65 against 258.83 (248.97),
and 62.17 against 65.87 (84.51). Neoverse N1 keeps VG because P-256 was
not timed there.

P384 base point multiplication uses a comb of 20 tables of 16 affine points
(a 30KB constant table) over 5-bit Booth windows, as aws-lc does. Variable
point multiplication is s2n-bignum's `p384_montjscalarmul`.

P521's prime is a Mersenne prime, so its field arithmetic is direct rather
than Montgomery's. Base point multiplication uses a comb of 27 tables of 16
affine points (a 62KB constant table) over 5-bit Booth windows, as aws-lc
does. Variable point multiplication is s2n-bignum's `p521_jscalarmul`.
s2n-bignum's P521 point addition requires points that are not at infinity,
equal, or opposite, so the comb keeps to that, selecting around the cases
it reaches.

On Arrow Lake's E-cores (Skymont) rind's P-521 takes 2.3 to 2.8 times its
P-core time, against 1.2 for all of OpenSSL's and 1.8 for
verified-garbage's fixed-base and verification paths. verified-garbage's
variable-base ECDH folds with `shld` and is as slow as rind's there. The cause
is `shrd r64, r64, imm8`, which folds every product modulo p_521 (88 sites in
the upstream routines, eight now replaced in `bignum_mul_p521`). Skymont runs it
from microcode, at about 15 cycles each against 1 on a P-core, so it takes 25
to 27 percent of P-521's time there. Replacing it with `shr`, `shl`, and `or`
through a free register at all 88 sites took
0.73 to 0.75 of the time on E-cores and 1.003 to 1.016 on P-cores
([kixel-ai/rind#1507](https://github.com/kixel-ai/rind/pull/1507)). The
`_alt` routines, which use `mul` and `adc` without ADX, have the same fold:
with ADX denied, rind took 1.02 to 1.06 of the ADX routines' time on E-cores
and 1.16 to 1.24 on P-cores, so they offer no dispatch win. The `shrd`-free
fold is proposed upstream, with its proof, in
[awslabs/s2n-bignum#527](https://github.com/awslabs/s2n-bignum/issues/527).

ECDSA verification computes `u1 G + u2 Q` in one chain of doublings, as
aws-lc does, adding terms from width-5 non-adjacent forms of the public
scalars: `u2`'s over the public key's odd multiples, computed when the key is
parsed and made affine by one batched inversion, and `u1`'s over the first
row of the base point table, at width 6 for P256, as its aarch64 row holds 32
multiples, so every addition is a mixed one. A key's second verification
also builds 17Q to 31Q, so that `u2`'s digits widen to 6 from then on: a key
verified once never pays for them. s2n-bignum's point
additions are proven only for unequal points, so P-521's first compares x's
and settles equal or opposite points by cases. P-256's and P-384's mixed
additions are also proven, by rind's own HOL Light lemmas, to leave z zero
for equal or opposite points, as rind's own formulas over fiat-crypto's
fields on armv7 and the portable backend do by construction, so they add
first and compare y's only when z is zero. The portable
backend's P521 runs the whole chain in fiat-crypto's limbs, rather than
converting each coordinate to and from words at every point routine, and
reads the x's difference from the addition's own first steps. Each curve
then checks `r` against `X / Z²` as `r Z² = X`, and `(r + n) Z² = X` when
`r + n < p`, without an inversion.
Those checks cost a key parsed and verified once, as TLS does with each
certificate key, about 5-6% against verifying without them (aarch64 and
x86_64 P-256 runs 41907443804 and 41907448202); keys verified more than once
are faster than before.

ECDSA follows RFC6979 for generation of `k`, but adds additional non-critical random input.
We do this to avoid the theoretical fragility of RFC6979 under fault conditions.
This is allowed for by RFC6979, and the HMAC-DRBG that it builds on.
The code is structured such that we pass the RFC6979 test vectors.

On x86_64 and aarch64, P-384 runs [verified-garbage]'s routines where they
measured faster: its `d·G` for ECDH's and ECDSA's key generation and for each
signature's `k G`, under rind's hedged nonce and its own `s`, and its ECDSA
verification on x86_64 CPUs with ADX and, until a key's multiples are
ready, on aarch64, where rind's twin multiplication over a reused key's
multiples measured faster. Without ADX, VG's verification measured up to
1.35× rind's on AMD's cores, so rind's runs there. ECDH's exchange keeps
s2n-bignum's code: VG's measured slower than rind's on every tier.
[`proofs/`](proofs/README.md) restates VG's P-384 theorems as axioms and
proves rind's key generation, signing, and verification around them.

For the NIST curves (P-256, P-384, and P-521), the code which selects a term
from a table of points is written in AVX2, SSE2, or NEON intrinsics on x86_64
and aarch64 (whose selection `proofs/` proves over hand models of those
intrinsics tested against the CPU), or on armv7 and portable targets is
unverified portable Rust. aarch64's P256 base point multiplication is the
exception: its selection is inside s2n-bignum's verified `p256_scalarmulbase`.

On x86_64 and aarch64, X25519 directly uses the s2n-bignum implementation,
but on x86_64 CPUs with AVX-512 IFMA, which run verified-garbage's (see above).

ristretto255's and edwards25519's constant-time variable-point multiplication
is rind's, a fixed window of four bits over s2n-bignum's point routines, or on
x86_64 CPUs with AVX2 but without ADX, and on Zen 3 (AMD's family 19h without
AVX-512), over curve25519-dalek's AVX2 formulas. Against s2n-bignum's, in the
OPRF's blind, evaluation, and finalize, those took 6 to 22 percent less time
with ADX denied on Zen 3, Zen 5, and Arrow Lake cores, and 6 to 12 percent less
on Zen 3 with ADX, but 5 to 9 percent more with ADX on Zen 5 and Arrow Lake,
which so keep s2n-bignum's. Nothing in it is proven.

ECVRF (RFC 9381) is rind's, over the curves' code above: on edwards25519, the
ristretto255 code's constant-time variable-point multiplication and
s2n-bignum's base point multiplication and decoding, or curve25519-dalek's on
armv7 and portable; on P256, the ECDH and ECDSA multiplications, and RFC6979
over the HMAC-DRBG for the nonce, with no added randomness, as the suite's
test vectors require. Proving runs in constant time in the key and the nonce.
Verification multiplies by the proof's scalars in constant time too on
edwards25519, where it is public data, as no variable-time multiplication of
an arbitrary point is there to reuse; P256's computes `s G - c Y` as ECDSA
verification does. Try-and-increment's loop runs in time that depends on the
input, as RFC 9381 notes.

The OPRFs (RFC 9497) are rind's too, over the same code: ristretto255's
constant-time multiplications and RFC 9496 map, or curve25519-dalek's on
armv7 and portable, and the NIST curves' ECDH multiplications and RFC 9380
hash-to-curve, with `expand_message_xmd` over the suite's SHA-2 for each
hash to a scalar. Blinding, evaluation, proving, and finalization run in
constant time in the input, the blind, the key, and the proof's nonce.
Verifying a DLEQ proof handles public data only: ristretto255's still
multiplies in constant time, as with ECVRF on edwards25519, and the NIST
curves' compute `s G + c Y` as ECDSA verification does, and their other
sums from constant-time products. The suites' vectors and the `voprf` crate
cover the composition, and [`proofs/`](proofs/README.md) proves it against
RFC 9497 on x86_64 and aarch64 for every suite but P521-SHA512.

FROST (RFC 9591) is rind's as well, over the same code: edwards25519's and
ristretto255's constant-time multiplications, or curve25519-dalek's on armv7
and portable, and P-256's ECDH base point multiplication and RFC 9380
`hash_to_field`. Dealing, nonce generation, and signing run in constant time
in the dealer's polynomial, the shares, and the nonces. Binding factors, the
group commitment, and verifying a share or a signature handle public data:
edwards25519's and ristretto255's still multiply in constant time, and P-256
computes its sums as ECDSA verification does. A FROST(Ed25519, SHA-512)
signature verifies through rind's Ed25519. The suites' vectors and the Zcash
Foundation's `frost-*` crates cover the composition, and
[`proofs/`](proofs/README.md) proves it against RFC 9591 on x86_64 and
aarch64 for all three suites.

OPAQUE (RFC 9807) is rind's too, over the OPRF above in its base mode and
the same groups' constant-time multiplications for its 3DH key exchange,
with HKDF, HMAC, and the transcript over the suite's SHA-2, and the client's
Argon2id below. Registration, login, and the fake response to an unknown
account run in constant time in the OPRF seed, the server's and client's
private keys, and the masking key, and the server's login in whether the
account exists (`account_presence_stays_secret`). The client's Argon2id
stretch is not constant time in the password: after the first half of its
first pass, its memory addresses depend on password-derived data. The
client declassifies the
server's public key it unmasks only once the envelope's tag has
authenticated it. RFC 9807's vectors and the `opaque-ke` crate cover the
composition; nothing in it is proven.

### ML-KEM
On aarch64, and on x86_64 CPUs with AVX2, the core polynomial arithmetic --
the NTT, inverse NTT, base multiplication and reduction -- is provided by
s2n-bignum (contributed by the mlkem-native developers), with a base
multiplication routine for each rank: 2, 3, and 4 for ML-KEM-512, ML-KEM-768,
and ML-KEM-1024. The surrounding FIPS-203 construction (key generation,
encapsulation and decapsulation) is written in Rust, generic over the
parameter set, and [`proofs/`](proofs/README.md) proves it for ML-KEM-512,
ML-KEM-768, and ML-KEM-1024 against FIPS 203 in Lean, from the API down to
those routines, on the paths rind's arithmetic runs, and around
verified-garbage's routines where they run: every operation of
ML-KEM-512 and ML-KEM-1024 on aarch64 and on x86_64, ML-KEM-1024's
eight-way AVX-512 matrix sampling included, and every operation of
ML-KEM-768 on aarch64 and on x86_64, where they run
verified-garbage's routines as below. Ciphertext compression at each width (4, 5, 10, and 11
bits) runs mlkem-native's AVX2 assembly with AVX2, and its verified NEON
assembly on aarch64, which on Apple's M5 took 78 ns a polynomial against the
Rust's 284 ns. For all eight compression routines, mlkem-native's HOL
Light proofs cover the result and [rind's Lean proofs](proofs/README.md)
cover the branches and memory addresses. BINSEC checks the Rust wrappers
during decapsulation's re-encryption.
Decompression, and ML-KEM-512's centered binomial sampling with
eta 3, are Rust on every backend: mlkem-native's NEON decompression measured
within 10 ns a polynomial of the proven Rust there.

x86_64 CPUs without AVX2 run the same construction over a Rust port of
mlkem-native's portable C arithmetic instead, in natural coefficient order as
aarch64 keeps it, and Keccak-f four states one at a time, chosen once per
process. It measured 1.3x faster than libcrux's portable ML-KEM for key
generation and encapsulation there, and 2x for decapsulation. [`proofs/`](proofs/README.md)
proves the port against FIPS 203, and with it every operation of ML-KEM-512,
ML-KEM-768, and ML-KEM-1024 there, as with AVX2: ML-KEM-768's encapsulation
runs verified-garbage's routines there too, and the port where its
`SampleNTT` reaches its bound.

armv7 runs the same construction and arithmetic, with [OpenSSL]'s Keccak-f:
NEON where the CPU has it, and integer code on bit-interleaved lanes
otherwise. Keccak-f dominates ML-KEM there, and compiled code spills its
state. With NEON it measured 1.5x faster than libcrux's portable ML-KEM for
key generation and encapsulation, and 2.8x for decapsulation. Without NEON,
under qemu, it ran key generation and encapsulation in 1.3x fewer
instructions. The portable backend runs all three parameter sets over
the same Rust arithmetic and rind's Keccak-f. [Its Lean proof](proofs/Rind/Portable/MlKem.lean)
covers key generation, key parsing, encapsulation, and decapsulation through
implicit rejection. It covers both outcomes of FIPS 203's unbounded sampling
loop, including divergence.

ML-KEM-768 runs [verified-garbage]'s routines instead where they measured
faster than rind's at every step they cover: each is a whole FIPS 203
operation, hashing included, under rind's key types and glue. Its
encapsulation, and the encapsulation key check that parsing a key runs, take
VG's on every x86_64 CPU and on aarch64 with the SHA-3 instructions, at
0.66-0.87x rind's time. Key generation and decapsulation take VG's only on
x86_64 with AVX-512 (F, BW, and VL), at 0.81x and 0.96x; elsewhere VG's
decapsulation measured 1.17-1.25x slower, and a key pair decapsulates with
the code that generated it, so both stay rind's. On aarch64 without the SHA-3
instructions VG measured 1.35x slower or more at every step, so rind's runs
there. A VG routine reports when a `SampleNTT` reaches its loop bound, with
probability below 2^-261; rind then runs its own arithmetic for that call.
[`proofs/`](proofs/README.md) proves rind's glue around VG's encapsulation key
check, encapsulation, key generation, and decapsulation, the fallback
included, over VG's theorems, which it restates as axioms, and its proof that
VG's FIPS 203 spec is SymCrypt's at ML-KEM-768. Each successful VG call
that samples the matrix witnesses termination of all nine `SampleNTT` calls.
If any sample diverges, VG must report its bound and rind's fallback diverges
without failing or panicking. The VG tiers earn `✓`, including encapsulation
on x86_64 without AVX2, where the fallback uses the portable arithmetic.
AVX-512 key generation and decapsulation timings from before the
[split-key API](https://github.com/kixel-ai/rind/pull/1726) retain `?`.
So do aarch64 encapsulation timings without SHA-3 from before the modulus
check moved ahead of sampling.

Compression and decompression are division-free, avoiding the variable-time
division behind the KyberSlash attacks.

For sampling, which is a significant factor in ML-KEM performance, we
have some different options depending on CPU features:

- We have a `SampleNTT()` which does 8-wide Keccak-f permutation followed by
  rejection sampling using AVX-512 (F, BW, VL, VBMI, VBMI2) on x86-64, for
  ML-KEM-1024. ML-KEM-512's four polynomials never fill a batch of eight.
  ML-KEM-768's nine could, but rind skips it for ML-KEM-768, including when
  it falls back from verified-garbage's routines, and samples eight four at
  a time and the ninth alone. Under the SHA-3 entry guard and dispatch
  hypotheses, Graviola's eight-way sampler returns FIPS 203's matrix when
  every `SampleNTT` finishes and diverges without failing or panicking otherwise.
- ML-KEM-768 key generation with AVX2 and without AVX-512 VL samples three
  matrix polynomials per row. The fourth lane produces two noise samples
  while sampling the first row and absorbs five blocks of `H(ek)` while
  sampling the next two rows. The remaining hash blocks finish in keygen.
- Its 8-wide Keccak-f also runs on its own for two to eight states on x86-64
  with AVX-512 F and VL: ML-DSA's matrix, secret, and mask expansion, eight
  polynomials at a time, ML-KEM-512's and ML-KEM-1024's noise sampling
  and their matrix sampling four polynomials at a time, and SLH-DSA's SHAKE
  sets' one-block hashes five to eight lanes at a time. On Zen 5 eight
  states took 192 ns, against 291 ns for four on s2n-bignum's AVX2 routine
  and 172 ns for one on its scalar one, so four states run on it too, and
  one still runs alone. Running ML-KEM's four states on it took 2-5% off
  ML-KEM-512's key generation, encapsulation, and decapsulation on Emerald
  Rapids and Granite Rapids Xeons, and moved ML-KEM-1024's by less than
  their noise. Its rotations are `vprolq`. `proofs/` proves it computes
  Keccak-f on each state (`Rind/X86_64/Keccak8Avx512.lean`).
- We have s2n-bignum's verified 4-wide Keccak-f using AVX2 on x86-64, and its
  single-state Keccak-f otherwise, except that SLH-DSA's one-block SHAKE
  hashes of three or four lanes run a port of XKCP's four-way Keccak-f ✓
  (see [SLH-DSA](#slh-dsa)).
- We have s2n-bignum's verified 2-wide Keccak-f using Neon+SHA3 on Apple
  targets.
- We have s2n-bignum's verified single-state Keccak-f on aarch64, using the
  SHA3 instructions on Apple targets, whose cores run them on every SIMD
  unit, and scalar code on others. On Neoverse N2 the scalar code measured 2.1x faster
  than the SHA3 instructions for SHA-3, and 1.1-1.3x for ML-KEM and ML-DSA,
  which run it one state at a time; mlkem-native and verified-garbage make
  the same choice. On Cortex-A72, the Raspberry Pi 4's core, that scalar
  code is s2n-bignum's `sha3_keccak_f1600_alt2`, compiled for that core,
  which permutes in 0.67x the time there; it took 1.24x on Cortex-A76 and
  1.14x on Cortex-A78AE, so only a `MIDR_EL1` naming Cortex-A72 picks it.
- We have s2n-bignum's verified 4-wide Keccak-f on aarch64 cores other than
  Apple's, and Apple's without the SHA3 instructions, which runs one state in scalar code beside two NEON pairs, after
  [Becker and Kannwischer](https://eprint.iacr.org/2022/1243), so the scalar
  pipes work while the SIMD units do: with the SHA3 instructions where the
  CPU has them, as mlkem-native's `x4_v8a_v84a_scalar`, and with NEON alone
  otherwise. Against four scalar states on Neoverse N2, it took 0.64-0.71x
  the time for SLH-DSA's SHAKE sets, 0.73-0.93x for ML-DSA's key generation
  and signing, and 0.79-0.97x for ML-KEM, and with NEON alone 0.83-0.87x,
  0.87-0.97x, and 0.90-0.98x. One to three states still run one at a time.
- We have OpenSSL's Keccak-f, on NEON or bit-interleaved in integer code, on
  armv7.
- We have rind's Keccak-f, proven in [`proofs/`](proofs/README.md), one state
  at a time, on the portable backend.

### X-Wing
X-Wing is [draft-connolly-cfrg-xwing-kem]'s hybrid of X25519 and ML-KEM-768,
composed from rows above with no arithmetic of its own: SHAKE256 expands the
32-byte seed into ML-KEM-768's `d` and `z` and X25519's key, ML-KEM-768 and
X25519 run as for their own keys, and one SHA3-256 block combines their
secrets, the X25519 ciphertext, and the X25519 public key. The decapsulation
key keeps the expanded keys, so decapsulation does not expand the seed again.
It runs ML-KEM-768 as [ML-KEM](#ml-kem) does, so a CPU's choice of routines
for that set applies, with its mitigations.

On x86_64 and aarch64, [the Lean proof](proofs/Rind/X86_64/XWingApi.lean)
covers generating the cached public key, exporting and reparsing it for
encapsulation, and parsing and decapsulating a ciphertext. The generated
key carries evidence that all nine matrix samples finish, even if VG's
bounded sampler makes rind recompute the matrix. The proof distinguishes
X25519's base point in key generation and encapsulation from its ladder
on a peer share in encapsulation and decapsulation.

The draft's text takes an all-zero X25519 secret, from a public key or a
ciphertext of small order, as any other, and `rind::kem` follows it: the
combiner still binds both public keys and the ciphertext. BoringSSL and
libcrux refuse it, as RFC 9180 does for DHKEM, and the CFRG has yet to choose
one behavior for the draft.

### MLKEM768-P256 and MLKEM1024-P384
[draft-irtf-cfrg-concrete-hybrid-kems] pairs ML-KEM-768 with P-256 and
ML-KEM-1024 with P-384 in X-Wing's construction, again from rows above with no
arithmetic of their own. The draft is not final, so a later revision may
change either KEM; rind passes the test vectors of revision 04.

SHAKE256 expands the 32-byte seed into ML-KEM's `d` and `z` and the bytes the
NIST curve's private scalar is sampled from. SHA3-256 then combines the two
secrets, the ephemeral and recipient's uncompressed points, and the KEM's name
as its label, in two blocks for P-256 and three for P-384. The decapsulation
key keeps the expanded keys, as X-Wing's does. Each half runs the routines
[ML-KEM](#ml-kem) and [ECC](#ecc) choose for the CPU. [`proofs/`](proofs/README.md)
does not cover either hybrid's composition.

Sampling follows the draft's `RandomScalar`. P-256 keeps the first of four
32-byte candidates from 1 to n - 1, and P-384 has one 48-byte candidate. Which
candidates are refused is public, and says nothing of the one kept. If none is
in range, which the draft bounds below 2^-128 for P-256 and 2^-192 for P-384,
key generation or encapsulation fails.

Unlike X-Wing's X25519 half, a NIST half can be malformed: `rind::kem` refuses
an encapsulation key or a ciphertext whose point is not uncompressed and on
the curve when it parses it, while a tampered ML-KEM half still decapsulates
to an unrelated secret.

### ML-DSA
ML-DSA-44, ML-DSA-65, and ML-DSA-87 share one FIPS 204 construction (key
generation, signing, verification, and the key and signature encodings): a
Rust port of [mldsa-native]'s C. On aarch64, and on x86_64 CPUs with AVX2,
its polynomial arithmetic and rejection sampling run s2n-bignum's verified
routines, contributed by the mldsa-native developers: the NTT and its
inverse, pointwise multiplication, reduction, decomposition, hints, norm
checks, and unpacking. There [`proofs/`](proofs/README.md) proves the
construction against FIPS 204 in Lean for all three parameter sets, from
the API down to those routines: key generation, signing, loading an expanded
private key, and verification, through the one-shot `KeyPair::sign` and
`PublicKey::verify`; the streaming `Signer` and `Verifier`, which hash `μ`
incrementally, are not proven.

x86_64 CPUs without AVX2, armv7, and the portable backend run a Rust port of
mldsa-native's portable C arithmetic instead. Its NTT walks each layer
through split slices, which leave its butterflies without bounds checks;
indexing as the C does left portable signing 1.07-1.12x slower than
aws-lc-rs. Keccak-f, which expands the matrix and samples the secrets, the
mask, and the challenge, runs as ML-KEM's does (see
[ML-KEM](#ml-kem)): eight states at a time on x86_64 with AVX-512, which
on Zen 5 took 0.59-0.62x the time for key generation, 0.59-0.67x for
verification from an encoded key, which expands the matrix, and 0.80-0.88x
for signing, and on a Xeon 6975P-C (Granite Rapids) 0.67-0.73x for key
generation and 0.85-0.96x for signing; four at a time where the CPU allows
otherwise.

Signing declassifies which attempt it accepts, and why it rejects the
others, as mldsa-native does: FIPS 204's security argument makes them
public.

On an AMD Ryzen 9 9950X shared with other jobs, so noisy, rind took
0.64-0.75x aws-lc-rs's time with AVX2, 0.82-0.91x without it, and
0.83-0.92x on the portable backend, for key generation, signing, and
verification at each parameter set. libcrux's, RustCrypto's, and
OpenSSL's ML-DSA were slower than aws-lc-rs's with AVX2, and libcrux's
portable ML-DSA was no faster than aws-lc-rs without assembly.

### SLH-DSA
SLH-DSA's twelve FIPS 205 parameter sets share one construction, generic
over the set: a Rust port of the [SPHINCS+] team's FIPS 205 code, with its
AVX2 builds' multi-lane tree hashing (`treehashx4` and `treehashx8`)
generalised over the lane count, so that each tree's leaves, WOTS+ chains,
and FORS nodes hash several at a time on every CPU.

- The SHAKE sets hash four lanes at once, or eight with AVX-512, absorbing
  `PK.seed`, the address, and the message where they lie, without copying
  them together. On x86_64 with AVX2, the one-block hashes of three or
  four lanes (every F, H, and PRF) run a Rust port of [XKCP]'s
  `KeccakP1600times4_PermuteAll_24rounds` ✓, its 25 vectors each holding
  one word of all four states, built straight from the lanes' words as
  [SPHINCS+]'s AVX2 SHAKE builds them: `PK.seed`, which every lane shares,
  broadcast, four words of four lanes by a 4x4 transpose, and the digests
  stored by another. It is compiled a second time for AVX-512 VL, whose
  `vprolq` rotates a word in one instruction. With AVX-512, five to eight
  lanes run rind's eight-way Keccak-f instead, the one ML-KEM's sampler and
  ML-DSA's expansion run, which `proofs/` proves
  (`Rind/X86_64/Keccak8Avx512.lean`), on every vendor's cores. Hashes of
  several blocks, short batches, and other backends move the lanes into
  four states around the backend's four-way Keccak-f, as ML-KEM's (see
  [ML-KEM-768](#ml-kem)); a single lane, as verification's paths up
  each tree hash, runs one state.
- On an AVX2-only Arrow Lake core (Core Ultra 7 270K Plus) the SHAKE sets
  sign in 0.98-1.00x the time of SPHINCS+'s `shake-avx2` built by GCC with
  `-march=haswell`, and verify in 0.96-1.03x, within run-to-run noise: the
  four-way kernel with its transposes takes fewer cycles than the C's
  permutation and state building, and Clang's build of the same C is
  2-4% slower than GCC's. With AVX-512 on Zen 5 (Ryzen 9 9950X) they
  sign in 0.49-0.63x the time of the same C built with `-march=native`,
  which runs four lanes, and verify in 0.75-0.88x. XKCP's port replaces
  s2n-bignum's verified four-way Keccak-f, which transposes four separate
  states in and out on every call, as it measured faster. `proofs/` proves
  the port and its VL copy (`Rind/X86_64/Shake4xAvx2.lean`), and the
  eight-way one-block hash around rind's eight-way Keccak-f
  (`Rind/X86_64/Shake8Avx512.lean`), compute FIPS 202's SHAKE256 of each
  lane's parts, with their absorbing, padding, and transposes, over Lean
  models of the instructions they run, as `proofs/` translates
  `mid::sha3`. Its constant time follows from having no branch or
  address that depends on the state, which ctgrind checks of the AVX2 copy
  and `admin/ct-sde` of the AVX-512 VL copy and the eight-way hash, which
  valgrind cannot decode.
- The SHA-2 sets hash eight lanes, each continuing SHA-256 from the state
  after the block `PK.seed || 0`, which every F, PRF, and category 1 H and
  `T_l` start with. With SHA-NI they run one at a time, which on an Arrow
  Lake core was 2.6x faster than [SPHINCS+]'s eight-way AVX2 code; without
  SHA-NI but with AVX2 that code runs, about 4x faster than one at a time.
  On aarch64 with the SHA-256 instructions, rind's own code runs four lanes
  at a time, each step of each lane's rounds between the others', since one
  lane alone waits on each instruction's latency: on Apple's M5 a block took
  18.5 ns a lane, against 30 ns one at a time. A group of one or two
  messages runs one at a time instead, since four lanes cost more than two
  serial blocks, so six messages run one group of four lanes and two serial
  hashes.
  Categories 3 and 5 hash H and `T_l` with SHA-512, one at a time.

A signature reveals its randomiser `R`, and with it the indices the message
digest picks and each tree root the layers above sign, so signing
declassifies them as it derives them. What stays secret is `SK.seed` and
`SK.prf`, and the chain values and leaves derived from them, which only
constant-time hashes touch.

On an Intel Core Ultra 7 270K Plus (Arrow Lake) shared with other jobs, rind
took 0.3-0.57x the time of the [SPHINCS+] team's AVX2 C, the fastest other
code measured, for the SHA-2 sets' key generation, signing, and
verification, and about the same for the SHAKE sets' signing and
verification, as above. OpenSSL 3.5's SLH-DSA took
2.1-3.8x rind's time, RustCrypto's `slh-dsa` 1.8-5.4x, and integritychain's
`fips205` 2.6-5.4x.

### Symmetric cryptography
SHA1 and SHA256 have straightforward implementations using hashing intrinsics
(aka "SHA-NI" on x86_64, "sha" extension on aarch64), except that aarch64 runs
aws-lc's SHA256 assembly for those instructions: it keeps a register copy off
each round's dependency chain, where LLVM's code for the intrinsics puts one
on it, and x86_64 runs LLVM's code for its SHA256 intrinsics frozen into
inline assembly, so that a proof can be about the bytes it runs, with the
last block's padding in Rust. Without SHA-NI, x86_64
selects at runtime an AVX2 message schedule with scalar rounds for SHA1, as
aws-lc does, and for SHA256 runs OpenSSL's AVX2 routine, which aws-lc leaves
out: 1.12x faster than aws-lc's AVX routine on an i7-8700 and 1.13x on Arrow
Lake, and 1.17x faster than the Rust AVX2 port it replaces on the i7-8700.
Without AVX2, both run aws-lc's AVX routines on Intel and its SSSE3 ones
elsewhere, as aws-lc picks; they are
2.2x (SHA256) and 1.7x (SHA1) faster than the pure Rust ones on Intel.
Without SSSE3 too, both run aws-lc's integer routines, as aws-lc does: 2.2x
(SHA256) and 1.25x (SHA1) faster than the pure Rust ones, and 1.3-1.5x
faster than HACL*'s SHA256.
aarch64 without the crypto extension runs aws-lc's
scalar SHA1 and SHA256 assembly. On armv7, SHA1 and SHA256 run aws-lc's
crypto-extension routines where available, its NEON routines on CPUs with
NEON alone, and its integer routines on other CPUs.

SHA384, SHA512, and SHA512/256 run aws-lc's assembly everywhere but on
x86_64 CPUs with AVX2, BMI1, BMI2, POPCNT, and SSSE3, which run OpenSSL's AVX2
routine, including where the CPU has the SHA512 instructions. Intel's
data-independent-timing list omits those instructions, so rind does not run
OpenSSL's routine for them. rind's HOL Light proof covers the AVX2 routine,
which aws-lc leaves out: 1.18x faster than aws-lc's AVX routine on an i7-8700
and 1.15x on Arrow Lake, and 1.47x faster than its scalar one on AMD's Zen 3.
Without that set, aws-lc's AVX
routine runs on Intel CPUs with AVX and SSSE3 and its scalar routine on other
CPUs, as aws-lc picks:
the AVX routine is 1.1x faster than the scalar one on Intel, and 1.5x slower
on AMD's Zen. On aarch64, its routine for the SHA-512 instructions where the CPU
has them, and its scalar routine otherwise; on 32-bit `arm`, its NEON routine
where the CPU has NEON, and its scalar routine otherwise.

HMAC-SHA384 and HMAC-SHA512 key setup runs [verified-garbage]'s
`vg_hmac_sha{384,512}_init_avx512` on x86_64 CPUs with AVX-512 VL and
AVX-512 FP16, as VG's dispatcher picks it, with VG's ✓, whose theorem
[`proofs/`](proofs/README.md) restates as an axiom (see [Sources](#sources)).
It hashes both pads' blocks in one two-block AVX-512 compression, where rind's
`HmacKey::new` compresses them one after the other. On the weekly bench's
Xeon 6975P-C in [run 46768653345](https://github.com/kixel-ai/rind/actions/runs/46768653345),
a fresh key's `hmac-sha384/32B` took 580.6 ns against VG's 593.8 (it took 1.17x
VG's before, on the runner of the run before), `hmac-sha512/32B` 572.0 against
606.5, and `hkdf-sha384/extract-expand` 1217 against 1196. Signing with a
reused key uses its saved pad states. HMAC-DRBG uses the same key setup for
ECDSA nonces.
CPUs without FP16, including AMD's Zen 4 and 5, compress the pads separately.
Zen 5 showed no gap.

PBKDF2 runs rind's loop over its HMAC, keyed once per secret, but on aarch64
with the crypto extension for HMAC-SHA1 and HMAC-SHA256, and with the SHA-512
instructions for HMAC-SHA384 and HMAC-SHA512, where it runs
[verified-garbage]'s routine, with VG's ✓, whose theorems
[`proofs/`](proofs/README.md) restates as axioms (see [Sources](#sources)). That routine is the whole of PBKDF2, keying HMAC
itself on every call, so a secret keeps HMAC's key, the secret or its hash,
for it, and `verify` derives the whole key before comparing. At 1000
iterations it took 0.90-0.93 of rind's loop's time on Neoverse N2 in [run
44171828157] and 0.82-0.85 on Apple M4. Without those instructions VG's
routine took 1.00-1.06 of rind's time on N2, so rind keeps its loop.
rind's loop chains each round's HMAC from the keyed states, and for
HMAC-SHA256 finishes both hashes straight from SHA-256's chaining values,
with no `Digest` between them: at 1000 iterations on Arrow Lake's SHA
extensions that took 0.84 of the time of the loop over HMAC's general tag,
and 0.88 of verified-garbage's x86_64 routine, which rind so leaves unused.

SHA3-256, SHA3-384, and SHA3-512 run Graviola's sponge over the Keccak-f
ML-KEM uses (see [ML-KEM](#ml-kem)), one state at a time.
[`proofs/`](proofs/README.md) proves the sponge, and ML-KEM's SHAKE calls,
against FIPS 202 down to s2n-bignum's Keccak-f routines on x86_64 and
aarch64, and the portable backend's Keccak-f against the spec those routines'
proofs state.

x86_64 decides once per process whether the CPU has AES-NI and PCLMULQDQ,
and SSSE3. Without the first two, as on Core 2 and Nehalem, AES and AES-CTR
run aws-lc's `vpaes-x86_64` assembly and GHASH its `ghash-ssse3-x86_64`,
composed into AES-GCM as aws-lc composes them, taking turns over 3 KB; both
modes measured level with aws-lc's. Without SSSE3 either, as on QEMU's
`qemu64`, they run Rust ports of the C aws-lc runs there: `aes_nohw.c`, which
bitslices eight blocks into SSE2 registers and computes the S-box as a
circuit, and `gcm_nohw.c`, which multiplies with integer multiplies of
operands masked to every fourth bit, so no carry reaches a bit it keeps.
Neither branches or indexes memory by a secret. Composed the same way,
AES-GCM and AES-CTR measured 0.82-0.92x aws-lc's time; libcrux's portable
AES-GCM measured 3-7x slower. With AES-NI and PCLMULQDQ, AES-CTR runs aws-lc's
`aes_hw_ctr32_encrypt_blocks`, 1.1-2x faster than rind's by-8 intrinsics at
every length, with or without AVX. With AVX2 and VAES, from four blocks it
runs [verified-garbage]'s `vg_aes_ctr_vaes` ✓ on rind's round keys instead,
which took 0.51-0.59x aws-lc's routine's time from 1200 bytes to 16 KB on
Arrow Lake; under four blocks aws-lc's, with less to set up, is faster.
verified-garbage proves that routine meets its CTR contract in constant time,
and rind proves its Rust around it, which splits each call where the 32-bit
counter wraps.
AES-CBC decryption with AVX2 and VAES, from sixteen blocks, runs rind's own
routine ✓, verified-garbage's `vg_aes_cbc_decrypt_unwiped_vaes` changed to
read the equivalent inverse cipher's schedule rind's AES-NI decryption keys
hold, which took 0.55-0.63x aws-lc's routine's time from 1200 bytes to 16 KB
on Arrow Lake; its constant time is proven, and that it computes CBC
decryption is proven for the bytes checked on Linux and macOS.

AES-GCM has a stitched by-8 AES-CTR and a by-8 GHASH, SSE-encoded on every
CPU: VEX encoding measured no faster with AVX, and without it, as on Westmere
and the Goldmont and Tremont Atoms, this is 1.02-1.28x faster than aws-lc's
SSE `aesni-x86_64` and `ghash-x86_64` routines. With AVX and MOVBE but no
VAES, as from Haswell through Comet Lake and on Zen 1 and 2, [HACL\*]'s
Vale AES-GCM runs the AEAD: its counter block, and a port of OpenSSL's
`aesni_gcm`, which interleaves AES-CTR and GHASH six blocks at a time from
288 bytes to encrypt and 96 to decrypt, then takes the rest a block at a time
and checks the tag. Seals under 129 bytes run the by-8 path instead, as Vale's
measured 0.94-1.19x its time there on Coffee Lake (medians 1.04-1.06x). rind computes the round keys and GHASH key powers itself,
in the layout Vale's proof assumes, since Vale's own setup measured twice as
slow, and `proofs/` proves them and the Rust around Vale's routines end to
end. Vale's proof stops at 2^32 bytes of message or AAD, so longer ones run
the by-8 code, as do those short seals, IVs other than 96 bits, and the
opening of truncated tags, whose tag check Vale's routine does not take.
`proofs/` proves the by-8 code against Vale's AES-GCM spec without that
bound, for 96-bit IVs and full tags, with AES-128 and AES-256. Every 256- and 512-bit kernel rind runs ends with
`vzeroupper`, so SSE code after one pays no AVX-SSE transition or false
dependency. There is also an optional AVX-512 by-16 AES-CTR
and GHASH.  It uses dynamic CPU feature detection, so AVX-512 is not required at runtime.
On cores with VAES, BoringSSL's kernels, which interleave AES-CTR and GHASH, take
long messages, as rind's structured copies of them. The 512-bit kernel runs
from 2 KB. Zen 5 also uses it from 256 bytes where it wins. Seals switch
according to key size and the bytes left after the last 256-byte chunk.
Opens keep by-16 at a few short lengths where its measured time wins or
ties. The 256-bit kernel runs from 256 bytes on VAES cores without AVX-512.
On Zen 5, messages of 9 KB or more with a 96-bit nonce run [verified-garbage]'s
AVX-512 seal and open instead, which took 0.91-0.99x the 512-bit kernel's
time there from 9 to 16 KB, but 0.98-1.05x at 6 to 8 KB and 1.06-1.33x at 2 to 5 KB. Their key context
holds 48 powers of the hash key, whose preparation doubled key setup's time
(75-95 to 160-190 ns), so a key makes it on its first message that long, and
a key that never sees one never does. If allocation fails, the key uses
BoringSSL's kernel for its remaining lifetime. On Granite Rapids
([#955](https://github.com/kixel-ai/rind/pull/955)) they lost below 12 KB
and won above only with AES-128 and AES-192, so other CPUs keep the 512-bit kernel.
Below 256 bytes, Vale's AES-GCM opens on VAES cores without AVX-512, where it
measured 0.83-1.09x the by-8 path's time on Zen 3 (median 0.95x), and
0.74-1.06x on Arrow Lake's P-cores and 0.70-1.08x on its E-cores (medians
0.88x and 0.90x), under an AAD of a partial block, as QUIC's and TLS's are,
or of whole ones. Short seals there run the by-8 path, which Vale trailed on
both from 16 bytes up to 176. AVX-512 cores run the by-8 path for every short
message: Vale's opens measured 0.95-1.44x its time on Zen 5 (median 1.03x),
0.96-1.37x on Granite Rapids (median 1.07x), and 0.70-1.14x on Zen 4 (median
1.00x), and its seals lost on all three.
[`proofs/`](proofs/README.md) proves the AEAD API on VAES cores down to
every path above: BoringSSL's update kernels and key setups, as rind's
copies hold them on Linux and macOS, Vale's short opens, the by-16 and by-8
paths, verified-garbage's on Zen 5, and the choice among them.
The key records its CPU tier at setup.

aarch64 decides once per process whether the CPU has the crypto extension.
With it, AES-GCM runs s2n-bignum's kernels, which interleave AES-CTR and GHASH
over whole blocks: by 8 on a core with SHA3, using its three-way XOR, as aws-lc
does on Apple and Neoverse V cores, and by 4 otherwise. They run in place,
which their theorems allow. The by-8 kernels' theorems also require the
blocks' address plus their length to be below 2^63, so with an AES-128 or
AES-256 key a buffer whose pointer tag sets bit 63, as Android's heap tags do,
runs the by-4 kernels, checked on each call: `PmullTable::eight_way` says only
that the core can run by 8. AES-192 runs aws-lc's by-8 kernels on such a core
whatever the address. Up to 15 blocks of AAD and message
sealed, or 31 opened, rind's own Rust runs instead: one pass that encrypts
every counter block and the tag's, and hashes every block with one reduction
per eight. It measured 0.41-0.97x the kernels' time on Neoverse N2 and
0.51-0.89x on Apple M1, gaining least near those limits. Its tests check it
against vpaes and NEON GHASH.

Without it, AES runs aws-lc's `vpaes-armv8`, Mike Hamburg's vector permutation
AES, whose S-box is NEON `tbl` lookups into registers, and GHASH runs aws-lc's
`ghash-neon-armv8`, which builds each product from NEON's 8-bit polynomial
multiplies. Both access memory and branch independently of secrets. AES-GCM
runs AES-CTR and GHASH over each eight blocks in turn, as aws-lc composes
them. Lean proves the branch and memory-address trace of the emitted GHASH
loop for public pointers and byte count. [Leakage theorem](proofs/Rind/Aarch64/GhashNeonCt.lean)

32-bit `arm` decides once per process from `AT_HWCAP` and `AT_HWCAP2`: with
the crypto extension, AES and AES-GCM keys use aws-lc's `aesv8-armx` and
`ghashv8-armx` assembly, composed as aws-lc does on that architecture. With
NEON alone, as on the Cortex-A7, A9, and A15, they use aws-lc's NEON
assembly, as aws-lc's AES-GCM picks it there: `vpaes-armv7`, the vector
permutation AES, for key setup, single blocks, CBC encryption, and runs under
eight blocks, `bsaes-armv7`, bitsliced eight blocks at a time, for longer
CTR and CBC decryption runs, and `ghash-armv4`'s NEON GHASH. Neither AES reads
memory or branches by a secret. bsaes reads a plain key schedule, which aws-lc
converts from vpaes's at each CTR call and rind once, when the key is made.
aws-lc's `AES_ctr128_encrypt` and `AES_cbc_encrypt`, which aws-lc-rs's
one-shot `cipher` keys call, run vpaes alone there. Without NEON either, they use the
same `aes_nohw.c` port x86_64 runs without SSSE3, in its 32-bit
configuration, which bitslices two blocks into 32-bit words, and for AES-GCM a
port of aws-lc's `gcm_nohw.c` in its 32-bit configuration, composed the same
way. A key expands both once, when it is made, holding its round keys
bitsliced, and seals and opens in place. The portable backend always takes the
paths without NEON and the extension. On an x86 or x86_64 target that enables
SSE2 at compile time, which is all of them but the soft-float
`x86_64-unknown-none`, the UEFI targets, and i586, it runs the AES port in
the SSE2 configuration x86_64 runs without SSSE3, eight blocks a pass, since
AGENTS.md lets a backend require the CPU features its target enables at
compile time. Its round keys then take 1.9 KiB. Elsewhere
it runs both ports in their 64-bit configurations on 64-bit targets, four
blocks into 64-bit words. Eight blocks in two `u64` lanes without
intrinsics measured slower there: LLVM vectorizes none of the circuit, so it
ran 95 instructions per CTR byte to four blocks' 88. Under `--cfg
rind_portable` on x86_64, the four-block port measured 0.18x the time of the
libcrux bitsliced block cipher it replaced for AES-GCM from 1200 bytes. On a
shared 2-core VM the SSE2 one took 0.49-0.77x the four-block port's time for
AES-GCM, AES-CTR, and CBC decryption at 1200 bytes and 16 KB, and 0.67-1.05x
the time of aws-lc's C, which bitslices eight blocks into SSE2 registers on
that row. aarch64 keeps four blocks. On an Apple M1 Pro under `--cfg
rind_portable`, eight blocks in NEON words took 0.62-0.84x the four-block
port's time for AES-GCM, AES-CTR, and CBC decryption at 1200 bytes and up,
but 1.29-1.46x for one to 64 bytes of AES-GCM and AES-CTR, 1.35-1.40x for CBC
encryption, and 1.58-1.79x to make a key, and little-endian aarch64 with NEON
runs the aarch64 backend anyway. VSX on powerpc64le and wasm's simd128 wait
on measurements on their own targets (`quest/m5/speed/portable-aes-vectors`).

AES-192 takes each of these paths with 12 rounds, but for three sources with
no AES-192: Vale's AES-GCM, so x86_64 runs the by-8 code where Vale would
run; s2n-bignum's aarch64 AES-GCM kernels, so aarch64 runs aws-lc's by-8
`aesv8_gcm_8x_enc_192` and `aesv8_gcm_8x_dec_192` past `short`'s lengths on a
core with SHA3, which aws-lc runs on Apple and Neoverse V cores, and without
it [verified-garbage]'s `vg_aes_gcm_{seal,open}_with_powers_aes` past
`short`'s lengths, with the key context and powers it reads made on a key's
first such message. They measured 0.82-0.86x of the AES-CTR and then GHASH
rind ran there before at 16 KB, 0.86-0.89x at 1200 bytes, and 0.89-0.92x
at 512 bytes, and 0.96x sealing at 256, on a Neoverse N2 with
SHA3 denied, and 0.85-0.95x aws-lc-rs's AES-192-GCM from 1200 bytes. The check
for them costs every key size 1 to 4 ns on messages up to 128 bytes,
measuring 1.01-1.10x of before there; AES-128 and AES-256 keys never run
them.
`proofs/Rind/Aarch64/AesGcm8x192MainLoop.lean` proves the functional
correctness of both eight-way main loops on rind's AArch64 model, and
`AesGcm8x192Loop.lean` proves their constant time, for the bytes rind's Linux
build emits (`admin/apple-bytes` does not yet check Apple's). The rest of each
kernel still awaits proof. Valgrind hides SHA3 from
`admin/ctgrind`, so `admin/ct-qemu` checks them, and the eight-way kernels,
under qemu-aarch64.
AES-NI and ARMv8 expand an AES-192 key six words per vector step, with the
SubWord the other sizes take, measured 0.88-0.94x aws-lc-rs's AES-GCM key
setup on Zen 3 and Neoverse N2; the bitsliced path runs aws-lc's schedule,
which keeps a window of a block and a half. Against aws-lc-rs, AES-192-GCM measured 0.43-0.57x on
Zen 3 with VAES and 0.44-1.03x without AVX2, as AES-128 did, 0.43-0.47x on
N2 at 32 bytes and 0.74-0.84x from 1200 bytes, where aws-lc runs its by-4
routine, and 0.90-1.02x on Apple M1 and 0.92-0.99x on M4 from 1200 bytes
with `rind::cpu::Dit::hold()` held, 1.01-1.21x without it.
AES-192-CTR and CBC measured as AES-128 did on each.

x86_64 CPUs with AVX2 run ChaCha20 from 256 bytes on [verified-garbage]'s
routines, its AVX-512 VL one where the CPU has AVX-512 VL and its AVX2 one
otherwise, with VG's ✓, whose theorems [`proofs/`](proofs/README.md)
restates as axioms (see [Sources](#sources)). It runs no slower than the
code it replaced at any length measured from 32 bytes to 16 KiB, and from
256 bytes took 0.54-0.97 of its time on Arrow Lake (AVX2) and 0.36-0.96 on
Zen 5 (AVX-512) in
[kixel-ai/rind#811](https://github.com/kixel-ai/rind/pull/811), and 0.43-0.62
at the benchmark's sizes from 1200 bytes on a Xeon 6975P in [run
43881997679]. Below 256 bytes, Graviola's two-block AVX2 kernel runs from
two blocks and HACL*'s verified rounds in general-purpose registers for one,
as QUIC header protection takes and as aws-lc runs its integer routine
there: VG's routines set up a 768-byte streaming state. VG's AVX2 routine
runs what follows its eight-block loop on narrower paths, which lost to the
kernel by up to 1.73x on Arrow Lake, so on either routine a remainder of 65
to 255 bytes after the last whole 512-byte group runs on the kernel too. Graviola's kernels compute even one block
as a single serial chain, which Zen 5's two-cycle vector latency doubles,
so header protection on them took 1.89 of aws-lc-rs's time on an EPYC 9V45
in [run 41585945720]. On HACL*'s rounds it takes 0.89 on an EPYC 9V74 (Zen
4) in [run 41678532920], against 0.83 on the kernels in [run 41657617706].
For one block, the kernels measured 1.05-1.3x faster than HACL*'s rounds on
Coffee Lake, Arrow Lake, and Zen 3, where HACL*'s rounds are within 10% of
aws-lc's integer routine. [`proofs/`](proofs/README.md) proves the
kernel against RFC 8439 over Lean models of its intrinsics, and rind's loop
around HACL*'s rounds, at every length.

x86_64 CPUs without AVX2 run ChaCha20 above 128 bytes on aws-lc's
`chacha-x86_64` SSSE3 routine, four blocks at a time, as aws-lc picks it,
whose object code, in rind's `x86_64-unknown-linux-gnu` build, rind's own HOL Light proof covers (see
[Sources](#sources)), which measured 2.4-2.7x faster than HACL*'s rounds from 256 bytes on Coffee
Lake, Zen 3, and Arrow Lake. Up to that, and at every length without SSSE3,
where aws-lc runs its integer routine, they run HACL*'s verified rounds, which
took 0.92-1.07 of that routine's time on the same CPUs. Header protection without AVX2 takes 0.91 of
aws-lc-rs's time on an EPYC 9V74 and 0.96 on a Xeon Platinum 8573C in
[run 41697909102].

aarch64 CPUs with SVE2 run ChaCha20 on [verified-garbage]'s SVE2 routine
from 192 to 255 bytes, from 384 to 415, and from 448, and CPUs without it on
VG's NEON routine from 512 to 543 bytes, from 640 to 655, from 704 to 815,
from 896 to 927, and from 960; everything else runs Graviola's NEON code
four blocks at a time and then its one-block code from cifra in
general-purpose registers; HACL*'s rounds in its place took 1.07 of its time
at 32 bytes on a Neoverse N2.
[`proofs/`](proofs/README.md) restates VG's theorems for these routines as
axioms and proves rind's Rust around them, and proves Graviola's code
through Aeneas, the NEON code over models of the intrinsics it calls that
`admin/neon-vectors.rs` tests against the CPU, so ChaCha20 earns the ✓ at
every length. The ranges are where VG's routines took less time than
Graviola's code at VG `7768cb5e`, in an interleaved sweep of every length
from 1 byte to 2112, and 4 and 16 KiB: the SVE2 routine where it did on a
Neoverse N2, at 0.53-0.997 of its time, and the NEON routine where it did on
both an Apple M5 Pro and the N2 with SVE2 unused, at 0.57-0.998. Each
sets up a 768-byte streaming state, so the SVE2 one lost by up to 2.3x
below 192 bytes, 1.22x from 256 to 383, and 1.02x from 416 to 447, and the NEON one by up to 2.3x
below 512 on the N2 and 1.07x between its ranges, where it takes the blocks
after its wide loops one at a time, XORing byte by byte. At VG's earlier pin `0aa40d6c` they had run from 128
bytes with SVE2 and from 192 to 256 and from 448 with NEON
([kixel-ai/rind#882](https://github.com/kixel-ai/rind/pull/882)).

QUIC header protection runs HACL*'s verified rounds in general-purpose
registers on every architecture, one block straight from the key and sample,
and `proofs/` proves it end to end against RFC 9001 and RFC 8439, the rounds
included. On a Neoverse-N2 it took 0.87 of the time of the code it replaced,
Graviola's NEON block, on aarch64, and 0.79 of aws-lc's `chacha-armv4` on
armv7, in [run 41861521276] against [run 41861526675].

HChaCha20, for XChaCha20, runs HACL*'s verified rounds in general-purpose
registers, as aws-lc does. On 32-bit portable, where the unrolled body is
about 5 KiB, ten calls to one double-round replace it, at the same speed on
i686; armv7 keeps the unrolled rounds. One block in vector registers is a
single serial chain, which Zen 5's two-cycle vector latency doubles. On an
EPYC 9V45, sealing 32 B with XChaCha20-Poly1305 natively takes 0.99 of
aws-lc-rs's time in [run 41585945720], against 1.11 with SSSE3 rounds in
[run 41550703300].

ChaCha20-Poly1305, and XChaCha20-Poly1305 after HChaCha20, run aws-lc's
`chacha20_poly1305` assembly, which interleaves ChaCha20 with Poly1305 in one
pass: on x86_64, rind's structured copies of its seal and open run the
AVX2 half where the CPU has the required features and the SSE4.1 half
otherwise. On aarch64 without SVE2, rind's structured copy of its NEON
routine runs at the lengths VG loses. On x86_64 CPUs with AVX-512 IFMA and
the AVX2 one pass, [verified-garbage]'s IFMA routines start at these
message lengths:

| CPU | Seal | Open |
|---|---:|---:|
| Intel | 705 B | 449 B |
| Zen 4 | 865 B | 577 B |
| Zen 5 | 321 B | 321 B |

The cutoffs follow the first crossovers measured in
[kixel-ai/rind#1526](https://github.com/kixel-ai/rind/issues/1526). Intel
CPUs with both one-pass routines use the lower cutoff measured on Granite
Rapids and Emerald Rapids.
The sweep found later reversals as the two implementations step at different
block boundaries. Other CPU families and CPUs without the features for the
AVX2 one pass use VG at every length that IFMA can cover. Arrow Lake, by
its model, runs VG's AVX2 seal and open from 1024 bytes: on `desktop`'s
P-cores under rind's glue they took 0.91 (seal) and 0.87 (open) of aws-lc's
AVX2 one pass's time at 16 KB, 0.94 and 0.98 at 1350 bytes, and were level
at 512. Other Intel cores without AVX-512 keep aws-lc's: on the Haswell
VPSes VG's own API sealed 1350 bytes in 1.14 to 1.15 µs against rind's
1.05. Where VG's routines hash with
vectors they set MXCSR's status flags, for Intel's MXCSR mitigation, and
leave them set; rind's wrappers put MXCSR back, as aws-lc never changes it,
which cost VG's 32 B seal about 20 ns on Granite Rapids, 1.15 of VG's own
API's time, which pays it once and leaves the flags set; rind now seals
that length there with aws-lc's AVX2 routine. VG's AVX-512 and
AVX-512 VL variants were slower than its IFMA one on Granite Rapids and
Zen 5, and no AVX-512 CPU without IFMA was
measured, so such CPUs keep rind's copies of aws-lc's. OpenSSL's separate AVX-512 passes
took 0.95 of VG's time at 16 KB on Zen 5 but 1.06 on Granite Rapids, and
twice it at 32 B, so rind does not take them. aws-lc's x86_64 routine reads
its pick of half from `OPENSSL_ia32cap_P`; rind picks its copy of each half
once per process, like its other paths. Without either one-pass
implementation, ChaCha20 and Poly1305 run in separate passes, as in aws-lc,
and Poly1305 hashes runs of eight or more whole blocks two at a time in SSE2
lanes of 26-bit limbs, a Rust port of BoringSSL's `poly1305_vec.c`
(`poly1305_sse2`), as aws-lc does, and the rest in Graviola's 64-bit limbs.
aarch64 CPUs with SVE2 run
[verified-garbage]'s one-pass routines instead, which rotate with SVE2's
`xar`: at VG `7768cb5e`, on a Neoverse N2, they took 0.65 to 0.99 of
aws-lc's time from 129 bytes but for opening 320 (1.01 to 1.03), were level
with it up to 128 (0.97 to 1.02), and took 0.73 to 0.94 of the time of
VG's NEON ones at every length. They run at every length: aws-lc's leads
are within 3% at scattered lengths, too small for ranges of their own. CPUs without SVE2 run its NEON
routines at the lengths where they took less time than aws-lc's on both an Apple M5 Pro and a Neoverse N2:
sealing from 577 to 768 bytes, from 897 to 1024, and from 1217, and opening
from 129 to 256, from 449 to 576, from 641 to 831, and from 961, where they
took 0.61 to 0.99 of aws-lc's time. The two codes' costs step at different
64-byte blocks, so aws-lc's stays faster by up to 1.38 at the lengths between,
or level on one of the two chips.
[`proofs/`](proofs/README.md) restates VG's theorems for its SVE2 and NEON
routines as axioms and proves rind's AEAD API around them, so VG's code
earns the ✓ wherever it runs. It proves rind's copy of aws-lc's NEON routine
too, in Lean against RFC 8439, for the Linux build's bytes, which
`admin/apple-bytes` checks Apple's build holds in any layout, so the ✓
covers every length on Linux and macOS.

Elsewhere, 32-bit `arm` runs ChaCha20 on aws-lc's `chacha-armv4` assembly,
switching from its integer routine to its NEON one at 192 bytes as aws-lc
does, where `AT_HWCAP` reports NEON. HOL Light proves both routines compute
RFC 8439 ChaCha20 for the in-place calls rind makes, and that their branches
and memory accesses depend only on public addresses and lengths. Poly1305
runs aws-lc's NEON code there too, which HOL Light proves likewise, and
HACL*'s verified Poly1305 without NEON. [`proofs/`](proofs/README.md) composes
them with rind's Rust into `cipher::ChaCha20`, ChaCha20-Poly1305, and
XChaCha20-Poly1305 on every armv7 CPU.

[Graviola]: https://github.com/ctz/graviola
[cifra]: https://github.com/ctz/cifra
[Argon2's reference]: https://github.com/P-H-C/phc-winner-argon2
[libsodium]: https://github.com/jedisct1/libsodium
[s2n-bignum]: https://github.com/awslabs/s2n-bignum
[half-size]: https://tches.iacr.org/index.php/TCHES/article/view/12225
[HACL\*]: https://github.com/hacl-star/hacl-star
[libcrux]: https://github.com/cryspen/libcrux
[draft-connolly-cfrg-xwing-kem]: https://datatracker.ietf.org/doc/draft-connolly-cfrg-xwing-kem/
[draft-irtf-cfrg-concrete-hybrid-kems]: https://datatracker.ietf.org/doc/draft-irtf-cfrg-concrete-hybrid-kems/
[mlkem-native]: https://github.com/pq-code-package/mlkem-native
[mldsa-native]: https://github.com/pq-code-package/mldsa-native
[aws-lc]: https://github.com/aws/aws-lc
[aws-lc-verification]: https://github.com/awslabs/aws-lc-verification/tree/797302470c1703cbb1a3a6fa98daffef0bfd3d80
[verified-garbage]: https://github.com/pyca/verified-garbage
[fiat-crypto]: https://github.com/mit-plv/fiat-crypto
[libsecp256k1]: https://github.com/bitcoin-core/secp256k1
[BoringSSL]: https://boringssl.googlesource.com/boringssl
[OpenSSL]: https://github.com/openssl/openssl
[SPHINCS+]: https://github.com/sphincs/sphincsplus/tree/bas/fips205
[XKCP]: https://github.com/XKCP/XKCP
[SUPERCOP]: https://bench.cr.yp.to/supercop.html
[curve25519-dalek]: https://github.com/dalek-cryptography/curve25519-dalek
[elliptic-curve]: https://github.com/Beneficial-AI-Foundation/elliptic-curve
[ref-impl-simulation]: https://github.com/Beneficial-AI-Foundation/ref-impl-simulation
[Wycheproof]: https://github.com/C2SP/wycheproof
[run 41550703300]: https://github.com/kixel-ai/rind/actions/runs/41550703300
[run 43881997679]: https://github.com/kixel-ai/rind/actions/runs/43881997679
[run 43531095881]: https://github.com/kixel-ai/rind/actions/runs/43531095881
[run 44169300257]: https://github.com/kixel-ai/rind/actions/runs/44169300257
[run 44171095372]: https://github.com/kixel-ai/rind/actions/runs/44171095372
[run 43881997679]: https://github.com/kixel-ai/rind/actions/runs/43881997679
[run 41585945720]: https://github.com/kixel-ai/rind/actions/runs/41585945720
[run 41657617706]: https://github.com/kixel-ai/rind/actions/runs/41657617706
[run 44171828157]: https://github.com/kixel-ai/rind/actions/runs/44171828157
[run 41678532920]: https://github.com/kixel-ai/rind/actions/runs/41678532920
[run 41697909102]: https://github.com/kixel-ai/rind/actions/runs/41697909102
[run 41861521276]: https://github.com/kixel-ai/rind/actions/runs/41861521276
[run 41861526675]: https://github.com/kixel-ai/rind/actions/runs/41861526675
[#224]: https://github.com/kixel-ai/rind/pull/224
[#281]: https://github.com/kixel-ai/rind/pull/281
[LICENSE]: LICENSE
