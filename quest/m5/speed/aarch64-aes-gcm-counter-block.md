# [S] Build aarch64 AES-GCM counter_block in registers

## Goal

Build aarch64 AES-GCM's `counter_block` in registers instead of overlapping narrow stack stores, keep the `counter_block_val` proof statement unchanged, and verify paired aarch64 benchmarks (including checking `mini` for regressions).

Non-goals: investigating the unproven open-path stall, auditing other narrow-store sites such as `rind/src/low/generic/ctr.rs`, or changing `counter_block_val`'s statement.

## Plan

Decided 2026-12-21 (maintainer, `/quest-import`): ✅ Plan narrow `counter_block`-only quest (rejected: full issue scope investigating open-path and other narrow stores, inline Fix PR, folding into `aarch64-aes-gcm` assembly quest, closing).

Why:
- `counter_block` (`rind/src/low/aarch64/aes_gcm.rs:144`, called from `tagged` at `:140` and `initial_counter` at `:155`) zeroes a `[u8; 16]`, copies 12 bytes, and writes `y0[15] = 0x01`, which compiles to overlapping narrow stack stores (`str`/`strb`/`strh`/`stur`) that stall the 16-byte vector `load(&y0)` in `short()`.
- `rind/src/low/x86_64/aes_gcm.rs:230` avoids the same store-to-load forwarding stall by assembling the halves in registers, and `rind/src/low/aarch64/aes_gcm.rs:314` (`load`) and `rind/src/mid/aes.rs:210` document the same hazard.
- Open-path stalls are unproven ([kixel-ai/rind#1971](https://github.com/kixel-ai/rind/pull/1971) found open rows time one call per clock pair while seals share a clock across calls) and `rind/src/low/generic/ctr.rs:66` has no measured cost, so both stay out of scope.

Implementation:
- Destructure the 12-byte nonce with an infallible array pattern (`let [a, b, ..., l] = *nonce;`) and assemble the 16-byte block in registers as `u64` + `u32` (no `unreachable!()`; standalone rustc 1.98.1 compiled that form to a single `stp` of two registers).
- Aeneas translation of the array pattern is untested; if Aeneas cannot translate it, use another infallible form that avoids overlapping narrow stores and translates cleanly.
- `admin/check-hand-model-quotes` does not list aarch64's `counter_block`, so no quote updates are expected.

Verification:
- Re-prove `counter_block_val` in `proofs/Rind/Aarch64/AesGcm.lean` without changing its statement (`counter_block_eq` depends only on that statement) and run `admin/prove lean` for Lean replay.
- Run paired `swole bench` measurements on Neoverse V3 (`azure-arm`, where the trial cut 32 B seals by ~46% / ~20 ns) and check `mini` for regressions (`mini` already seals 32 B in ~10.3 ns, so do not expect a matching win there).
- Run `just ci` on aarch64.

## Hosts

- linux - `admin/prove lean` replay and paired Neoverse V3 (`azure-arm`) benchmarks
- aarch64 - paired Neoverse V3 (`azure-arm`) benchmarks and native aarch64 tests

## Closes

- [#2507](https://github.com/kixel-ai/rind/issues/2507)

## Related

- [Unroll aarch64 AES-GCM short() four blocks at a time](/quest/m5/speed/aarch64-aes-gcm-short-4x.md) - touches the same aarch64 AES-GCM short-message hot path
- [Replace aarch64 Rust AES, CBC, CTR, AES-GCM, and GHASH intrinsics with assembly](/quest/m1/foundations/simd-to-asm/aarch64-aes-gcm.md) - modifies `rind/src/low/aarch64/aes_gcm.rs` without changing `counter_block`
