# [S] P-384 ECDSA signing on Ryzen 7 255 is within 10% of verified-garbage

## Goal

On the official `amd-ryzen-7-255` host (Zen 4), `p384-ecdsa-sign` takes no more than 1.1× verified-garbage's time. The 2026-12-06 refresh at steelhead99x/rind `5fb3bdc9` (pull request 440) recorded rind at 24.66 µs against verified-garbage's 22.33 µs, 1.104× in the median (1.095× to 1.104× across the three runs). The refresh at `6ce8630f` recorded 24.06 against 22.10 µs, 1.089× (1.083× to 1.090×), under the line, so `benchmarks/gaps.toml` no longer lists it; the profile and fix plan still stand.

## Plan

The gap sits on the line and is not new. An interleaved A/B on the same host, pinned to one core, put rind at 1.08× to 1.10× verified-garbage at both `958b6dd9` (the host's previous official data, 1.087×) and `5fb3bdc9`, with rind at 24.0 to 24.3 µs and verified-garbage at 22.0 to 22.4 µs. The raw runs are in steelhead99x/rind-results under `results/amd-ryzen-7-255/5fb3bdc96bea7d17770d0079ea921aefedd637d6-fork`.

Profile (2026-12-06, main `6ce8630f`, the bench target run under `perf record -e cycles:u` and Callgrind, pinned to one core, three interleaved rounds): rind signs in 24.15 µs against verified-garbage's 22.29 (1.083×), and signs a digest in 24.03 against 22.14. Key generation is level (17.83 against 17.71). Per signature:

| | rind | verified-garbage |
|---|---|---|
| fixed-base multiplication (`vg_p384_mul_base_adx`, the same code) | 15.5 µs | 15.5 µs |
| SHA-512 compressions, 1 for the 6-byte message and the rest for the nonce | 31 (1 + 30), 3.25 µs | about 20, 2.22 µs |
| nonce inversion mod n | 1.97 µs (`bignum_modinv`) | 1.81 µs (`vg_p384_inv_mod_n`) |
| inversion mod p for `r` | 1.76 µs | 1.80 µs |
| copies (`memmove`) and scalar products | 0.66 µs | 0.22 µs |

So the extra 1.9 µs is almost all in nonce derivation. rind's `HmacDrbg` runs 7 HMACs, each keyed afresh by `HmacKey::with_key` (2 compressions for the key, 14 in all, and 16 more for the HMACs' message and outer blocks): 4 in `new`, 1 for the output, and 2 for SP 800-90A's update at the end of `generate`. A signer draws one nonce and drops the DRBG unless that nonce is rejected (probability about 2^-190), so those last 2 HMACs, 8 compressions, are wasted. Verified-garbage runs RFC 6979's 5.

The fix:

1. Derive the nonce without the trailing update: give ECDSA a one-shot nonce generator that runs the update before a second draw only, so the nonces, and RFC 6979's and the CAVP vectors, stay the same. Leave `HmacDrbg::generate` as SP 800-90A has it for the FIPS DRBG and other long-lived users. About 0.85 µs.
2. Key the output HMAC with the key schedule the last update's `V = HMAC_K(V)` already built, instead of keying the same `K` again. 2 compressions, about 0.2 µs.

Together they bring signing near 23.1 µs, 1.04× verified-garbage, and speed up P-256 and P-521 signing the same way. `rfc6979_sign_with_random` is checked by `proofs/` as it stands, so rerun `admin/prove` and update its translation with the change. The nonce inversion's 0.16 µs and the copies stay out of scope: the `vg_p384_inv_mod_n_adx` rind imports is an internal routine with no contract of its own, which only verified-garbage's verified functions may call, so it is no drop-in for `bignum_modinv`. Profiles and timings: steelhead99x/rind-results, `results/diag/amd-ryzen-7-255-oprf-p384-profile-6ce8630f-2026-12-06/` ([rind-results#117](https://github.com/steelhead99x/rind-results/pull/117)).

## Hosts

- linux - the official `amd-ryzen-7-255` host (Zen 4, Oracle Linux) whose data shows the gap
