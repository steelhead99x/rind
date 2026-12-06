# [S] SHA-1/64B on Ryzen 9 3900X closes the 1.210× gap against RustCrypto

## Goal

On a quiet pinned Ryzen 9 3900X, `sha1/64B` takes no more than 1.1× RustCrypto's time, matching the 1.210× median gap recorded in the 2026-11-29 diagnostic three-round run at steelhead99x/rind `81531498` (pull request 371). This host is not official yet, so `benchmarks/gaps.toml` has no entry until an official `<host>.json` exists.

The official `amd-ryzen-7-255` host (Zen 4, also with SHA-NI) shows the same short-message gap: the 2026-12-06 refresh at steelhead99x/rind `5fb3bdc9` (pull request 440) timed `sha1/64B` at 66.7 ns against RustCrypto's 51.8 ns, 1.29×, while 1350 B (1.03×) and 16 KB (1.01×) are within 10%. That is a fixed per-call cost, as on the 3900X, so `benchmarks/gaps.toml`'s entry for that host points here.

## Plan

The diagnostic set is published under `results/diag/amd-ryzen-9-3900x-81531498-2026-11-29` in [steelhead99x/rind-results#111](https://github.com/steelhead99x/rind-results/pull/111). `gaps_of()` at SLOWER=1.1 listed `sha1/64B` at 1.210× vs rustcrypto in the median and in all three runs. `p384-ecdsa-sign` reached 1.101× in run 2 only; the median was at or under 1.1×, so it is not in scope.

The 3900X is Zen 2 and has the SHA-NI instructions. This is not the portable-backend SHA-1 gap in [The portable backend's SHA-1 is as fast as aws-lc's integer code](/quest/m2/speed/portable-sha1.md), which is about aws-lc's integer code on the weekly portable row.

Profile rind's SHA-NI short-message path against RustCrypto at 64 bytes on this class of CPU, and plan a fix only from that profile. Do not start that code in this planning quest. When this host becomes official, add a `benchmarks/gaps.toml` entry pointing here if the gap is still over 10%.

## Hosts

- linux - the diagnostic run was on Oracle Linux Ryzen 9 3900X
- linux - the official `amd-ryzen-7-255` host (Zen 4, Oracle Linux) has the same gap

## Related

- [The portable backend's SHA-1 is as fast as aws-lc's integer code](/quest/m2/speed/portable-sha1.md) - a different SHA-1 gap, on the portable backend rather than SHA-NI
- [ML-KEM-768 keygen closes the non-AVX-512 and Apple M4 gap](/quest/m2/speed/mlkem768-keygen-lazy-decode.md) - the other consistent gap from the same 3900X diagnostic set
