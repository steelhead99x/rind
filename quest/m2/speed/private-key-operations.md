# [M] Take SLH-DSA's SHA-512 lanes and finish profiling private-key operations on the owner's hosts

## Goal

SLH-DSA's SHA-2 category 3 and 5 sets (192s, 192f, 256s, 256f) sign at least as fast as SPHINCS+'s AVX2 C on x86_64 hosts whose SHA-NI no longer hides their one-at-a-time SHA-512, and RSA key generation and SLH-DSA signing are profiled on the aarch64 tiers, or each records why the measured implementation should stand.

## Plan

Measured 2026-12-05 on a shared two-core Sapphire Rapids-class VM (AVX-512, IFMA, SHA-NI), by the PR that added RSA key generation's trial division ([steelhead99x/rind#422](https://github.com/steelhead99x/rind/pulls?q=head%3Aquest%2Fm2%2Fspeed%2Fprivate-key-operations)), process CPU time, medians of five alternating runs:

- SHAKE sets sign in 0.69-0.73x the time of SPHINCS+'s `shake-avx2` built with `-march=native`, and 0.41-0.43x with `-march=haswell`: nothing to take.
- SHA2-128f signs in 0.97-0.99x the C's time. SHA-NI one at a time beats rind's own eight-way AVX2 SHA-256 by 1.43-1.49x there (`RIND_CPU_DISABLE_sha`), so the existing choice stands.
- SHA2-192f and 256f sign in 1.12-1.29x and 1.16x the C's time: the C hashes H and `T_l` with four-way AVX2 SHA-512, while `Hasher::thash_in` runs SHA-512 one lane at a time. About 10,300 (192f) and 22,800 (256f) SHA-512 blocks per signature at 0.23 µs each are 23-26% of the signature. Add a multi-lane SHA-512 `finish` beside `Sha256State::finish_x8` (four-way AVX2, and an AVX-512 VL build, whose `vprorq` rotates in one instruction), keep the one-lane path for one input, and check the AVX2 copy with ctgrind and the VL copy with `admin/ct-sde`. Expected: 15-20% off those four sets' signing, enough to pass the C. The new kernel joins the multi-way SHA-256 kernels in [the SLH-DSA proof epic](/quest/m4/verified/slh-dsa/README.md)'s scope.
- The `s` sets were not timed; the same SHA-512 share applies to 192s and 256s.

RSA key generation's composites dominated its cost (94% of instructions in Miller-Rabin exponentiations, 97% of those on composites); the trial division to 2^14 took that lead. Don't repeat it without a new host class.

Keep the speed epic's armv7 keygen decision and its OpenSSL A/B prerequisite for AVX-IFMA.

## Waiting

- Maintainer (PC): profile RSA-2048/3072/4096 key generation (CPU-time distributions over at least 100 keys, rind against aws-lc-rs, `rind-bench`'s `rsa_gen` with `SWOLE_BENCH` and `SWOLE_TIME=1`) and SLH-DSA signing per parameter set (against SPHINCS+'s `shake-a64` C) on the aarch64 hosts; record the ranking here.
- Maintainer (PC): the speed epic's OpenSSL 3.5 A/B of RSA-2048 signing with and without AVX-IFMA on an Arrow Lake P-core and E-core, before any AVX-IFMA RSA tier ([measurements](/benchmarks/arrow-lake-rsa2048-ifma.md)); this host has AVX-512 IFMA but no AVX-IFMA and only OpenSSL 3.0.

## Related

- [SLH-DSA (FIPS 205) is proven](/quest/m4/verified/slh-dsa/README.md) - a new SHA-512 kernel adds to its proof scope
