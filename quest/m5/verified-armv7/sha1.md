# [XL] armv7's SHA-1 is proven

## Goal

SHA-1's block function and the hash APIs that call it are proven against FIPS 180-4 on every ARMv7 tier.

## Plan

- Reuse or write the FIPS 180-4 HOL Light block spec shared with the x86_64 and aarch64 work. The vendored `aarch32/proofs/sha1.ml` defines the crypto-extension instructions.
- Prove `sha1_block_data_order_hw`, `sha1_block_data_order_neon`, and `sha1_block_data_order_nohw` in `low/arm/sha_armv4.rs` against that spec. Compose their schedule, rounds, and feed-forward over each input block, including memory bounds and the public trace.
- Restate the subroutine contracts in Lean against `Rind/HashSpec.lean` and compose the entry guard, empty-input handling, and CPU dispatch with the hash and MAC glue. Check the bytes and axioms before recording coverage for the proven API paths.

## Related

- [SHA-1 on x86_64, aarch64, and the portable backend](/quest/m5/verified/sha1.md) shares the spec and the hash and MAC contracts.
