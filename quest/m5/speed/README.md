# The hot tiers get the speedups nobody has taken yet

## Goal

On the tiers rind already runs assembly for, close the remaining measured gaps and hot-tier speedups (short-message AES-GCM, ML-KEM-768 keygen, P-521 `shrd`-free folds, and Zen 5 / Raspberry Pi regressions), shipping improvements that hold up at the caller and respect `AGENTS.md`'s speed-vs-proof and TCB-minimization rules, or recording the measured reason to stop. (Earlier items such as Ed25519 half-size scalars, ML-DSA expand-once, and VAES CTR/CBC have already landed.)

The [private-key operation measurements](/benchmarks/private-key-operations.md) cover RSA key generation and SLH-DSA signing. The [end-to-end MoQ profile](https://github.com/kixel-ai/rind/pull/1244) measured packet protection and connection authorization. Ship improvements that hold up at the caller or record the measured reason to stop.

## Plan

Decided 2026-11-28 (maintainer, /quest-plan): ✅ include MoQ alongside existing APIs. Re-profile packet protection and connection authorization on a compatible MoQ revision. Revisit a public batch API only if a caller and new end-to-end evidence justify it. (The separate Zen 2 comparison in deleted `quest/m3/quic-path.md` was dropped by the maintainer on 2026-12-10 during the backlog audit: stale wait since `rind 0.1.13`, and `< 256 B` `Avx` AES-GCM dispatch was measured with VAES disabled in [the short-record sweep](https://github.com/kixel-ai/rind/pull/1865), leaving Vale thresholds unchanged until tested on pre-VAES hardware.) Done 2026-11-29 ([kixel-ai/rind#1244](https://github.com/kixel-ai/rind/pull/1244)), a measured absence (✅ delete the quest; rejected: keep it for an AMD profile): on `desktop`'s P-cores rind is 16% of each `echo_quic` endpoint, 1.7-2.2x faster than aws-lc-rs at QUIC packet sizes, and `moq-auth`'s verifies run 1.24-1.39x faster than aws-lc-rs's, so neither shows a cost worth a change. Don't repeat the profiling without a new MoQ workload.

Decided 2026-11-28 (maintainer, /quest-plan): ✅ pair the remaining hot-tier algorithm speedups with their formal verification routes across TLS 1.3/QUIC, PQ, symmetric modes, and protocols (amended 2026-12-16 & 2026-12-22: VG routines are **unaudited `?`**, never `✓`, until grounded on Sail/Kraken and audited specs; every `m5/speed` change must obey `AGENTS.md`'s 3% simplicity-vs-proof rule, minimize untrusted Lean LOC, and preserve zero-loophole CODEOWNERS review and local HOL Light replays for any `✓` path).

Decided 2026-11-12 (maintainer, /quest-audit). None of the three shows as a gap in docs/benchmarks.md: no report host has the cores the first is about, the second is past what aws-lc-rs does, and the report times ML-DSA on no host. The cold tiers' speed was m3's, and has landed; measuring is [the bench epic's](/quest/m5/bench/README.md).

- ✅ Measure before keeping 512-bit kernels off Intel cores that downclock for them (decided 2026-11-15, closing [kixel-ai/rind#788](https://github.com/kixel-ai/rind/pull/788#issuecomment-6886973266), replacing this list's adopt-it-unmeasured decision). No host here has such a core, so rind runs its 512-bit kernels there unmeasured, as [docs/platforms.md](/docs/platforms.md) says; no quest. AMD's mobile Zen 5, which runs them on a halved datapath, has a host: [Mobile Zen 5 measures its 512-bit kernels](/quest/m5/speed/zen5-mobile-512.md).
- ✅ Ed25519 verification with half-size scalars, for single signatures only (rejected: a batch verification API too; neither). Nothing rind serves verifies in batches, and a batch API accepts a different set of signatures unless it is built with care.
- ML-DSA keys expand once, which needed no decision: it is the same API doing less work.

Considered and left out, so don't raise them again without new evidence:

- [Specializing AES-GCM dispatch by CPU tier and key size](/benchmarks/aead-key-ops.md). Short x86_64 seals improved, but key setup and drop slowed on every CPU tested and Apple silicon saw no consistent short-packet gain.
- An RSA tier on AVX-IFMA. On Arrow Lake, disabling it in OpenSSL 3.5.9 made RSA-2048 signing take 1.85–1.86× as long on E-cores and 0.87–0.90× as long on P-cores. A signing thread can run on either type, and OpenSSL's dual CRT kernel improved E-core latency at a P-core cost. Revisit with measurements of a kernel that also holds up on P-cores. [Measurements and dispatch](/benchmarks/arrow-lake-rsa2048-ifma.md)
- A batch API for Ed25519, as above.
- RSA key generation on armv7, 1.34 to 1.93 times aws-lc-rs's time in docs/benchmarks.md: nobody generates RSA keys on a 32-bit board often enough to care.
- wasm's simd128, SVE2, and riscv64's vector crypto: no consumer on any of them, and no host to measure the last two.
- Multi-threaded Argon2id (`p > 1` thread pool): decided 2026-11-21 (maintainer, /quest-plan) to leave out, focusing instead on single-thread loop/allocation wins, additive Cargo algorithm features for binary size (`default` stays all-on; `rind-rustls` opts into `default-features = false`), a benchmark-gated (`>= 5%` win) thread-local DRBG spike, AVX-512 8-way Keccak reuse / aarch64 PQ kernels, and Rust wrapper/stack overhead.

