# [L] The portable 32-bit ChaCha20-Poly1305 path is proven

## Goal

The 26-bit-limb Poly1305 (`rind/src/low/generic/poly1305_32.rs`) run by ESP32-S3 and any 32-bit portable target selecting `rind_poly1305_32`, together with portable ChaCha20, the AEAD seal/open glue, and rolled HChaCha20 for XChaCha20-Poly1305, is proven end to end against RFC 8439 in Lean via Aeneas so each path earns its ✓ when proven end to end.

## Plan

Split from [chacha20-poly1305-portable](/quest/m5/verified/chacha20-poly1305-portable.md) on 2026-12-10 (`/quest-plan` backlog audit) because x86_64 without SSE4.1 (`low/generic/poly1305.rs`, 416 LOC) and 32-bit portable (`low/generic/poly1305_32.rs`, 952 LOC + portable ChaCha20 + rolled HChaCha20) are two separate codebases.

- Maintainer decision 2026-11-29: the unproven `poly1305_32` code runs ahead of HACL*'s on the condition that this proof is planned.
- Prove `poly1305_32` against RFC 8439 via Aeneas to Lean, with HACL* as the differential reference.
- Earn portable ChaCha20-Poly1305 its ✓ back only when its actual seal and open paths are proven end to end: portable ChaCha20, `poly1305_32`, and the AEAD glue, plus rolled HChaCha20 for XChaCha20-Poly1305. Each badge waits on its own path.

## Related

- [ChaCha20-Poly1305 is proven on x86_64 without SSE4.1](/quest/m5/verified/chacha20-poly1305-portable.md) - sibling proof for x86_64 scalar `poly1305.rs`
- [The ESP32-S3 Poly1305 scan covers the shipping target and the code paths it misses](/quest/m2/confidence/esp32s3-poly1305-scan-gaps.md) - constant-time binary scan for `poly1305_32.rs` on ESP32-S3
