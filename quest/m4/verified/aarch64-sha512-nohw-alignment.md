# [S] Close the aarch64 scalar SHA-512 proof alignment gap

## Goal

`rind/src/low/aarch64/sha512.rs` stages unaligned input slices through an 8-byte-aligned stack buffer when calling `sha512_block_data_order_nohw` (leaving aligned calls at zero overhead), and its Lean proof discharges NSym's 8-byte alignment hypothesis for every safe `&[u8]` slice so aarch64 `!sha3` SHA-512, HMAC, HKDF, Ed25519, VRF, and OPRF rows earn strict `✓`.

Non-goals: re-proving `sha512_block_data_order_nohw` in Lean on `RindIsa`.

## Plan

Decided 2026-12-06 (maintainer, `/quest-import` settling [kixel-ai/rind#1559](https://github.com/kixel-ai/rind/issues/1559)): ✅ stage unaligned input through an aligned stack buffer in `sha512.rs` when `ptr % 8 != 0` and prove the branch in Aeneas (rejected: proving `sha512_block_data_order_nohw` directly in Lean on `RindIsa` for arbitrary alignment, ~900 lines of assembly proof on a cold `!sha3` tier).

- Background: found during [kixel-ai/rind#1549](https://github.com/kixel-ai/rind/pull/1549#issuecomment-7440736739). NSym's pinned proof of `sha512_block_data_order_nohw` (`sha512_block_data_order_init.ml:75-89`) requires 8-byte alignment for both the `[u64; 8]` state and the input buffer, whereas `rind/src/low/aarch64/sha512.rs:20-33,82-87` passes any `&[u8]` directly and `proofs/Rind/Aarch64/AwsLc.lean:47-49`'s `compress_nohw_spec` omits the alignment hypothesis (violating `quest/m4/verified/README.md:55`).
- In `rind/src/low/aarch64/sha512.rs`, keep the zero-copy fast path when `(blocks.as_ptr() as usize) % 8 == 0`, and when unaligned copy blocks through a `[u64; 16]` (128-byte, 8-byte-aligned) stack buffer in chunks before calling `sha512_block_data_order_nohw`. Add a regression test exercising unaligned slices and measure the aligned scalar SHA-512 path to confirm zero regression.
- Update `compress_nohw_spec` in `proofs/Rind/Aarch64/AwsLc.lean` to state NSym's 8-byte alignment precondition explicitly (or prove over an aligned `[u64; ...]` / aligned slice wrapper) and prove the translated `sha512.rs` wrapper discharges it for every `&[u8]`. Run `admin/prove lean` and upgrade the affected aarch64 `!sha3` rows in `benchmarks/verified.toml` (split by [kixel-ai/rind#1610](https://github.com/kixel-ai/rind/pull/1610) and marked `?` by [proof-status-marks](/quest/m2/bench/proof-status-marks.md)) back to strict `✓`.

## Closes

- [#1559](https://github.com/kixel-ai/rind/issues/1559)

## Related

- [Benchmark report distinguishes full, assumption-backed, partial, and unproven proofs](/quest/m2/bench/proof-status-marks.md) - marks these rows `?` until this alignment gap closes
