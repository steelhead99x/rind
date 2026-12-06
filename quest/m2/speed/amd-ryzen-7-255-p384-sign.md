# [S] P-384 ECDSA signing on Ryzen 7 255 is within 10% of verified-garbage

## Goal

On the official `amd-ryzen-7-255` host (Zen 4), `p384-ecdsa-sign` takes no more than 1.1× verified-garbage's time. The 2026-12-06 refresh at steelhead99x/rind `5fb3bdc9` (pull request 440) recorded rind at 24.66 µs against verified-garbage's 22.33 µs, 1.104× in the median (1.095× to 1.104× across the three runs). The refresh at `6ce8630f` recorded 24.06 against 22.10 µs, 1.089× (1.083× to 1.090×), under the line, so `benchmarks/gaps.toml` no longer lists it; the profile and fix plan still stand.

## Plan

The gap sits on the line and is not new. An interleaved A/B on the same host, pinned to one core, put rind at 1.08× to 1.10× verified-garbage at both `958b6dd9` (the host's previous official data, 1.087×) and `5fb3bdc9`, with rind at 24.0 to 24.3 µs and verified-garbage at 22.0 to 22.4 µs. The raw runs are in steelhead99x/rind-results under `results/amd-ryzen-7-255/5fb3bdc96bea7d17770d0079ea921aefedd637d6-fork`.

Key generation, which is a fixed-base multiplication, takes the same time in both (17.66 against 17.55 µs), so the extra 2 µs of a signature is in what signing adds: deriving the nonce, inverting it, and the scalar arithmetic modulo the group order. Profile rind's P-384 signing against verified-garbage's on this host and plan a fix only from that profile. Do not start that code in this planning quest.

## Hosts

- linux - the official `amd-ryzen-7-255` host (Zen 4, Oracle Linux) whose data shows the gap
