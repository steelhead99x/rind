# [S] OPRF ristretto255 blind on Ryzen 7 255 closes the 1.15× gap against RustCrypto

## Goal

On the official `amd-ryzen-7-255` host (Zen 4), `oprf-ristretto255-blind` takes no more than 1.1× RustCrypto's time. The 2026-12-06 refresh at steelhead99x/rind `5fb3bdc9` (pull request 440) recorded rind at 37.8 µs against RustCrypto's 32.8 µs, 1.15× in the median and in all three runs.

## Plan

This is not a regression. An interleaved A/B on the same host, pinned to one core, timed rind at 37.1 to 37.5 µs at both `958b6dd9` (the host's previous official data) and `5fb3bdc9`. RustCrypto took 33.1 to 33.5 µs at the old commit and 32.6 to 32.7 µs at the new one, so the ratio went from 1.11–1.13× to 1.13–1.14×. The old official file's 1.094× was the low end of that spread. The raw runs are in steelhead99x/rind-results under `results/amd-ryzen-7-255/5fb3bdc96bea7d17770d0079ea921aefedd637d6-fork`.

Both libraries draw the blind from the system RNG. rind is faster than RustCrypto at evaluate (27.5 against 29.6 µs) and at finalize (28.9 against 36.9 µs), and both of those do a variable-base multiplication too, so the extra time is in what blind alone does: hashing the input to the group, sampling the scalar, or the fixed-base multiplication. Profile rind's `oprf::Blind::new` against RustCrypto's `OprfClient::blind` on this host and plan a fix only from that profile. Do not start that code in this planning quest.

## Hosts

- linux - the official `amd-ryzen-7-255` host (Zen 4, Oracle Linux) whose data shows the gap
