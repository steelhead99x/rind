# The hot tiers get the speedups nobody has taken yet

## Goal

On the tiers rind already runs assembly for, each speedup the 2026-11-12 audit found that the fastest library does not have, or that rind's own structure hides, is taken or measured and refused: Ed25519 verification does about half the doublings, and an ML-DSA key expands once instead of on every call.

The [private-key operation measurements](/benchmarks/private-key-operations.md) cover RSA key generation and SLH-DSA signing. The [end-to-end MoQ profile](https://github.com/kixel-ai/rind/pull/1244) measured packet protection and connection authorization. Ship improvements that hold up at the caller or record the measured reason to stop.

## Plan

Decided 2026-11-28 (maintainer, /quest-plan): ✅ include MoQ alongside existing APIs. Re-profile packet protection and connection authorization on a compatible MoQ revision. The Zen 2 comparison stays with its existing owner. Revisit a public batch API only if a caller and new end-to-end evidence justify it. Done 2026-11-29 ([kixel-ai/rind#1244](https://github.com/kixel-ai/rind/pull/1244)), a measured absence (✅ delete the quest; rejected: keep it for an AMD profile): on `desktop`'s P-cores rind is 16% of each `echo_quic` endpoint, 1.7-2.2x faster than aws-lc-rs at QUIC packet sizes, and `moq-auth`'s verifies run 1.24-1.39x faster than aws-lc-rs's, so neither shows a cost worth a change. Don't repeat the profiling without a new MoQ workload.

Decided 2026-11-28 (maintainer, /quest-plan): ✅ pair the remaining hot-tier algorithm speedups with their formal verification routes across TLS 1.3/QUIC, PQ, symmetric modes, and protocols: one-shot HMAC-SHA384/512 and single-block HKDF-Expand overhead, ML-KEM-768 lazy-decode keygen on non-AVX-512 x86_64 and Apple M4 (✅ optimize `kpke_keygen` and decode/transpose `A^T` lazily; rejected: switching keygen to VG and accepting VG's slower decaps, or keeping `gaps.toml` as is), constant-time RSA private-key load and IFMA one-shot verify glue, SLH-DSA 8-way AVX-512 Keccak-f, x86_64 VAES AES-CTR/CBC decrypt via VG's proven kernels, aarch64 AES-192-GCM without SHA-3, and variable-time MSM for VOPRF/ECVRF/FROST. Revised 2026-11-28 after review to match existing repo rules and baselines: aarch64 AES-192-GCM targets VG's already-proven AArch64 kernels per the VG-only-cell rule; RSA key load targets `PosInt::reduce_even` against rind's own baseline (since rind already beats `aws-lc-rs`); HMAC/HKDF-SHA384/512 targets VG's AVX-512 baseline; and MSM is scoped to `public_mul_sum` (including two arbitrary bases) and Edwards/ristretto255 verification paths.

Decided 2026-11-12 (maintainer, /quest-audit). None of the three shows as a gap in BENCHMARKS.md: no report host has the cores the first is about, the second is past what aws-lc-rs does, and the report times ML-DSA on no host. The cold tiers' speed was m3's, and has landed; measuring is [the bench epic's](/quest/m2/bench/README.md).

- ✅ Measure before keeping 512-bit kernels off Intel cores that downclock for them (decided 2026-11-15, closing [kixel-ai/rind#788](https://github.com/kixel-ai/rind/pull/788#issuecomment-6886973266), replacing this list's adopt-it-unmeasured decision). No host here has such a core, so rind runs its 512-bit kernels there unmeasured, as [PLATFORMS.md](/PLATFORMS.md) says; no quest. AMD's mobile Zen 5, which runs them on a halved datapath, has a host: [Mobile Zen 5 measures its 512-bit kernels](/quest/m2/speed/zen5-mobile-512.md).
- ✅ Ed25519 verification with half-size scalars, for single signatures only (rejected: a batch verification API too; neither). Nothing rind serves verifies in batches, and a batch API accepts a different set of signatures unless it is built with care.
- ML-DSA keys expand once, which needed no decision: it is the same API doing less work.

Considered and left out, so don't raise them again without new evidence:

- An RSA tier on AVX-IFMA. On Arrow Lake, disabling it in OpenSSL 3.5.9 made RSA-2048 signing take 1.85–1.86× as long on E-cores and 0.87–0.90× as long on P-cores. A signing thread can run on either type, and OpenSSL's dual CRT kernel improved E-core latency at a P-core cost. Revisit with measurements of a kernel that also holds up on P-cores. [Measurements and dispatch](/benchmarks/arrow-lake-rsa2048-ifma.md)
- A batch API for Ed25519, as above.
- RSA key generation on armv7, 1.34 to 1.93 times aws-lc-rs's time in BENCHMARKS.md: nobody generates RSA keys on a 32-bit board often enough to care.
- wasm's simd128, SVE2, and riscv64's vector crypto: no consumer on any of them, and no host to measure the last two.
- Multi-threaded Argon2id (`p > 1` thread pool): decided 2026-11-21 (maintainer, /quest-plan) to leave out, focusing instead on single-thread loop/allocation wins, additive Cargo algorithm features for binary size (`default` stays all-on; `rind-rustls` opts into `default-features = false`), a benchmark-gated (`>= 5%` win) thread-local DRBG spike, AVX-512 8-way Keccak reuse / aarch64 PQ kernels, and Rust wrapper/stack overhead.

