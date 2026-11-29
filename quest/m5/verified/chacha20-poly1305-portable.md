# [L] ChaCha20-Poly1305 is proven on x86_64 without SSE4.1

## Done / Left

Done: x86_64 `admin/prove` extracts Graviola's scalar Poly1305 and the separate-pass glue; SSE2 `poly1305_sse2::blocks` and `Powers` stay opaque. `FunsExternal` no longer opaques `low::generic::chacha20poly1305::{seal,open}`. `cipher_short_spec` records the block counter `cipher_all_spec` drops, for buffers shorter than 65 bytes, which the 32-byte Poly1305 key is. `Rind/X86_64/ChaCha20Poly1305Separate.lean` reduces seal and open to that, `cipher_all_spec`, and `Poly1305Mac`, and `seals_separate` / `opens_separate` are `Seals` / `Opens` under `RunsSeparateSeal` / `RunsSeparateOpen`, so the AEAD API, XChaCha included, applies. The Linux SSSE3 object only; Apple's copy is left out. No `benchmarks/verified.toml` row: a `[[verified]]` row is treated as a ✓, and `Poly1305Mac` is a hypothesis. `cipher_short_spec` and the glue were typechecked against a focused Charon/Aeneas extract, not a lake build of the full `Funs.lean`.

Left: scalar `add` / `mul` / `full_reduce` / `read64` / the blockwise loop against RFC 8439 (the debug `massert`s included); `poly1305_sse2::blocks` (eight blocks and up) is unproved, so long messages are not covered; `Poly1305Mac` is a hypothesis, therefore no ✓. The glue was not lake-checked against a full x86_64 `Funs.lean`. fork/main still calls generic HACL* ChaCha20, not `cipher_nohw`.

## Goal

ChaCha20-Poly1305 and XChaCha20-Poly1305 earn the ✓ on x86_64 CPUs without SSE4.1 (Core 2, Nehalem, and SSE2-only virtual CPUs), where rind runs ChaCha20 and Poly1305 in separate passes, in rind's `x86_64-unknown-linux-gnu` build: the SSSE3 ChaCha20 an x86_64 Mac assembles is Apple's copy, which the proof does not cover and this quest leaves out.

## Plan

- Runs: HACL*'s ChaCha20 rounds at every length on SSE2, and up to 128 bytes with SSSE3, aws-lc's `ChaCha20_ctr32_ssse3_4x` above; Graviola's scalar Poly1305 (`low/generic/poly1305.rs`, about 370 lines); and the separate-pass glue (`low/generic/chacha20poly1305.rs`).
- Already proven: HACL*'s rounds. libcrux's HACL* ChaCha20-Poly1305 measured 7-14% slower on SSE2, so switching fails the speed rule.
- Route: Aeneas to Lean for Graviola's Poly1305 and the glue against RFC 8439, which gives the SSE2 tier its ✓; the SSSE3 tier also runs aws-lc's SSSE3 ChaCha20, which `proofs/hol-light/x86_64/chacha20_ctr32_ssse3_4x.ml` proves, in place, for `cipher::ChaCha20` ([kixel-ai/rind#1048](https://github.com/kixel-ai/rind/pull/1048)), in rind's `x86_64-unknown-linux-gnu` build only, whose object the proof covers (an x86_64 Mac assembles Apple's copy, which no proof covers); `cipher_all_spec` in `proofs/Rind/X86_64/ChaCha20Cipher.lean` proves the `ChaCha20::cipher` the separate-pass glue calls.

