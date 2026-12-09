# [M] Mobile Zen 5 measures its 512-bit kernels and both core types

## Goal

On a mobile Zen 5 CPU, whose cores run 512-bit instructions on a 256-bit datapath in two halves, each 512-bit kernel rind dispatches to is timed against its 256-bit or AVX2 tier at the sizes callers use. The timing runs on a full Zen 5 core and on a Zen 5c core. Where another tier (the 256-bit one, or for AES-GCM plain AVX-512 without the Zen 5 tuning) wins on that CPU, rind's dispatch picks it there; where none does, the refusal is recorded with its numbers. VG's X25519 and Ed25519 IFMA routines use only 256-bit registers, so they are out of scope here, as are the NPU and Intel's cores that lower their clock for 512-bit registers (no host here has one).

## Plan

Decided 2026-12-05 (contributor steelhead99x, /quest-plan; no maintainer has confirmed these yet, so treat them as proposals until this plan merges): ✅ plan it in m2/speed (rejected: m2/bench, which owns the report's hosts and rows rather than dispatch; drop). The main output is a dispatch change or a measured refusal, and that is speed work. ✅ Measure ad hoc on the laptop and leave `admin/bench-report`'s `HOSTS` alone (rejected: joining the report as a shared host). The laptop's power limits and its agent and CI load make it a poor recurring report host. Joining would also give the release collector recurring SSH and passwordless-sudo access to a contributor's machine. If a maintainer wants the laptop in the report anyway, that is its own reviewed change, not part of this quest.

Why: the speed epic says of 512-bit kernels on cores where they may not pay, "No host here has such a core, so rind runs its 512-bit kernels there unmeasured" ([README](/quest/m2/speed/README.md), decided 2026-11-15). Intel's cores that lower their clock still have no host. A host now exists for the nearest case: AMD's mobile Zen 5. Every Zen 5 measurement behind rind's dispatch came from `fedora`, a desktop Ryzen 9 9950X with full 512-bit datapaths. BENCHMARKS.md's `fedora` note says "Zen 5 keeps its clock with 512-bit vectors". Even so, `HaveAvx512ForAesGcm::is_zen5` (`rind/src/low/x86_64/cpu.rs`) is true for all of AMD's family 1Ah, mobile parts included. Two consequences follow:

- Short AES-GCM records run BoringSSL's 512-bit VAES kernel by tail length ([kixel-ai/rind#1429](https://github.com/kixel-ai/rind/pull/1429), tuned on `fedora` in [kixel-ai/rind#1139](https://github.com/kixel-ai/rind/pull/1139)).
- Records of 9 KB or more run pyca/verified-garbage's AVX-512 AES-GCM (`GhashTableAvx512::new` in `rind/src/low/x86_64/ghash.rs`, PLATFORMS.md's x86_64 paragraph).

The host is a contributor's laptop with an AMD Ryzen AI 9 HX 470 (Strix/Gorgon Point, family 1Ah):

- 4 Zen 5 cores up to 5.3 GHz (CPUs 0-3 with SMT siblings 12-15) and 8 Zen 5c cores up to 3.35 GHz (CPUs 4-11 with siblings 16-23), each type with its own L3.
- AVX-512 F/BW/VL/DQ/IFMA/VBMI, VAES, VPCLMULQDQ, GFNI, BF16, VP2INTERSECT, SHA-NI, and AVX-VNNI. No AVX-512 FP16, and no VEX AVX-IFMA, so the Arrow Lake AVX-IFMA paths never run natively here.
- It also runs CI runners and agent sessions: it is the 24-core laptop that [load-aware benchmarking](/quest/m2/bench/load-aware-benchmarking.md) describes.

What to time. List every place `rind/src/low/x86_64` picks a 512-bit kernel on this CPU, and add any found beyond these:

- AES-GCM: three tiers at each size. (1) As shipped: the Zen 5 tuning, meaning the 512-bit VAES short-record dispatch and VG's AVX-512 kernel from 9 KB. (2) Plain AVX-512 without the Zen 5 tuning (`RIND_CPU_DISABLE_family1ah`), which keeps BoringSSL's 512-bit kernel as on other AVX-512 CPUs. (3) The VAES AVX2 tier (`RIND_CPU_DISABLE_avx512f`). Time seal and open at 32 B, 128 B, 256 B, 512 B, 1200 B, 1350 B, 8 KB, 9 KB, and 16 KB. Label each row with the kernel it actually reaches (`ghash.rs`, `aes_gcm.rs`), since the shortest sizes may reach no VAES kernel.
- ChaCha20: VG's AVX-512 VL keystream on zmm vectors (`chacha20.rs`, behind the bare cipher API), against its AVX2 form (`RIND_CPU_DISABLE_avx512vl`), at the same sizes, through `rind-bench/benches/cipher.rs`'s bare ChaCha20 rows with their direct VG row as the control, since aws-lc-rs has no bare ChaCha20.
- ChaCha20-Poly1305: VG's AVX-512 IFMA seal/open, against the AVX2 tier, at the same sizes. Time whatever dispatch ships at the time of the run, since [IFMA ChaCha20-Poly1305 dispatch](/quest/m2/speed/ifma-chacha20-poly1305-dispatch.md) may move Zen 5's short lengths to `seal_avx2`/`open_avx2`.
- ML-KEM, as separate rows: ML-KEM-1024 key generation and encapsulation with public-key parsing on the 8-way AVX-512 sampler (`mlkem_sample_poly_ntt_8x.rs`), the only parameter set that runs it (decapsulation reuses the matrix cached at key load, so it times no sampler), against the 4-way AVX2 sampler; and ML-KEM-768 on VG's AVX-512 key generation, encapsulation, and decapsulation, against the AVX2 tier. Key generation and decapsulation share one dispatch gate (`KeyPair` in `mlkem768_vg.rs`, since VG's decapsulation needs a `dk` VG's key generation wrote), so decide them as one row: both move only if the AVX2 tier wins each; encapsulation is its own row. ML-KEM-512 reaches neither kernel and is left out.
- Keccak: 8-way AVX-512 Keccak-f (`sha3_keccak8_f1600.rs`, used by SLH-DSA's SHAKE sets and ML-KEM), against the 4-way AVX2 one (`sha3_keccak4x_avx2.rs`), through SLH-DSA sign and verify, with RustCrypto's `slh-dsa` rows (`rind-bench/benches/slhdsa.rs`) as the control, since aws-lc-rs has no SLH-DSA.
- RSA: at 2048/3072/4096, signing and public operations, against the ADX/BMI2 tier (denying IFMA turns off every IFMA routine), with aws-lc-rs as a separate control. Without AVX-512 FP16, signing here runs VG's IFMA CRT (`crt_vg` in `rsa_ifma.rs`), and aws-lc's AVX-512 RSAZ (`rsaz_avx512.rs`) only where VG's CRT does not run; label each row with the routine it reaches. At 2048 bits, also time VG's 512-bit-multiplier CRT (`crt_vg512`) against `crt_vg`, the choice a halved datapath affects most. If [Zen 5 RSA-2048 IFMA CRT](/quest/m2/speed/zen5-rsa2048-ifma512.md) has landed, `RIND_CPU_DISABLE_family1ah` restores `crt_vg`; otherwise apply its change on a local branch for this row. Where `crt_vg` wins on both core types, mobile Zen 5 runs `crt_vg` and every other family 1Ah CPU, `fedora` included, keeps that quest's `crt_vg512`.
- Argon2id: `argon2_avx512.rs` against the AVX2 tier, with RustCrypto's `argon2` (`rind-bench/benches/argon2.rs`) as the control, since aws-lc-rs has no Argon2id.

How to time:

- Use `rind-bench` with each 256-bit tier forced by `RIND_CPU_DISABLE_*`, as the CPU tier table forces its "denied" tiers (TESTING.md). Build every tier, the shipped one included, with `RUSTFLAGS='--cfg rind_cpu_disable'`, as `sh/cpu-tiers.sh` does: a release build without it ignores `RIND_CPU_DISABLE_*` (`cpu_denied` in `rind/src/low/mod.rs`), so every "tier" would time the shipped kernel.
- Interleave A/B pairs and add an aws-lc-rs control (RustCrypto's `argon2` for Argon2id and `slh-dsa` for SLH-DSA, which aws-lc-rs lacks), following the method of [benchmarks/arrow-lake-rsa2048-ifma.md](/benchmarks/arrow-lake-rsa2048-ifma.md).
- Reserve cores following the hybrid-host decision in the [bench epic](/quest/m2/bench/README.md) (decided 2026-11-29, [kixel-ai/rind#1234](https://github.com/kixel-ai/rind/pull/1234)), which `desktop` uses. Take two whole Zen 5 cores and two whole Zen 5c cores, for example CPUs 2-3/14-15 and 10-11/22-23, and time the same rows on each. Reserve them locally with the same cgroup method `collect` uses ([kixel-ai/rind#1103](https://github.com/kixel-ai/rind/pull/1103)), run by the laptop's owner, which keeps the agents and runners off those cores for the timing.
- Record `scaling_cur_freq` and the platform profile with each run, since a laptop's power limits move with load and temperature.

Decision rule, per row:

- Change dispatch for a row only if another tier takes ≤ 0.95 of the shipped tier's time at a caller-visible size on both core types. For AES-GCM, apply the same rule, comparing each of the other two tiers against the shipped one. Gate it on a mobile Zen 5 check: AMD's CPUID Fn8000_001A performance-optimization bits if they tell the datapath width apart (check on this host and on `fedora`), otherwise family 1Ah model numbers. Keep `fedora`'s dispatch unchanged.
- If the core types disagree, keep the shipped dispatch and record the numbers for both, as the Arrow Lake RSA note did for P- and E-cores. A thread can run on either core type.
- Otherwise record the refusal.
- Any dispatch change carries its proof obligations with it, like the threshold move in [kixel-ai/rind#1429](https://github.com/kixel-ai/rind/pull/1429). Keep the theorems stated over the table's choice, so the kernels' own proofs ([kixel-ai/rind#1525](https://github.com/kixel-ai/rind/pull/1525)) stand unchanged.

Write the results to `benchmarks/zen5-mobile-512.md`, in the shape of the Arrow Lake note. Update PLATFORMS.md's Zen 5 sentence and the `is_zen5` doc comment to say what holds on mobile parts.

Considered and left out (contributor steelhead99x, /quest-plan, 2026-12-05, a proposal like those above): ✅ leave out the XDNA NPU (rejected: an NPU offload spike). Constant-time crypto on small inputs gains nothing from an int8/bf16 matrix accelerator. Moving data to and from the NPU costs more than the work itself. And rind's proofs cannot model the NPU's timing.

## Related

- [Speed regressions fail the weekly bench by its second run after they land](/quest/m2/bench/README.md) - its 2026-11-29 hybrid-host decision sets how the two core types are timed
- [Dispatch Zen 5 RSA-2048 IFMA CRT to the 512-bit-multiplier form](/quest/m2/speed/zen5-rsa2048-ifma512.md) - picks `crt_vg512` for all of family 1Ah on desktop timings; the RSA row checks it on mobile parts
- [Benchmarks say what load they ran under](/quest/m2/bench/load-aware-benchmarking.md) - measures load effects on this same laptop
- [x86_64 IFMA ChaCha20-Poly1305 dispatches short messages to AVX2 where it beats VG](/quest/m2/speed/ifma-chacha20-poly1305-dispatch.md) - may change the ChaCha20-Poly1305 dispatch this times; names this plan as the mobile Zen 5 tracker
- [Constant-time holds on real Zen 5 and Zen 5c silicon](/quest/m2/confidence/ct-timing-zen5.md) - uses the same host and core reservation
