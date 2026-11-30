# [M] Profile expensive private-key operations through the existing API

## Goal

Reduce latency where callers pay for key generation or signing on supported hardware, or record why the measured implementation should stand.

## Plan

Profile RSA key generation on existing x86_64 and aarch64 tiers. Keep the speed epic’s armv7 keygen decision and its OpenSSL A/B prerequisite for AVX-IFMA. Profile SLH-DSA signing at supported parameter sizes. Compare against aws-lc-rs where it offers the operation and an independent implementation otherwise. For RSA, compare timing distributions because prime generation takes a variable number of attempts. Report SLH-DSA signing by parameter set. Rank the remaining costs after accounting for the SHAKE sets' four- and eight-way hashing, at parity with SPHINCS+'s AVX2 C (see `ALGORITHMS.md`'s SLH-DSA section). Pursue the strongest unowned result through the current API, with the primitive's existing acceptance, randomness, constant-time and wiping requirements. Record end-to-end operation timings after the change or a measured reason to stop.
