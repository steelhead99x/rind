# [M] Regain the AES-CBC decryption and key unwrapping speed the aarch64 assembly cost on Apple M5

## Goal

On Apple M5, AES-CBC decryption and 16-byte AES-KW unwrapping run within `AGENTS.md`'s 3% of the intrinsics they replaced ([before the second slice](https://github.com/kixel-ai/rind/commit/c43754715)), without a published row slowing more than 3% on Neoverse, and their Lean and Sail proofs cover the new code.

## Plan

No aarch64 AES, GHASH or AES-GCM code uses intrinsics any more, and `AesGcmModel.lean` and `Neon.lean` are gone. What is left is the 3% on speed the original goal also asked for.

Decided 2026-12-22 (maintainer, https://github.com/kixel-ai/rind/pull/2539#issuecomment-7967969546): ✅ keep this quest for one thing only, winning back the Apple M5 speed that earlier slices lost in AES-CBC decryption and 16-byte key unwrapping, with proven code (rejected: accept the slowdown and delete the quest).

The slices were measured on Neoverse V3 as they landed. Measuring them on `mini` (M5 Pro) afterwards, [slice 7](https://github.com/kixel-ai/rind/pull/2406) against c43754715, found rows over the budget:

| Row | Change on M5 Pro |
|---|---|
| `aes{128,192,256}-cbc-decrypt` at 1200 B and 1350 B | +8.0% to +9.3% |
| `aes{128,192,256}-cbc-decrypt` at 16 KB | +5.4% to +6.8% |
| `aes{128,192,256}-cbc-decrypt` at 32 B | +9.2%, +5.8%, +13.7% |
| `aes128-cbc-key` decrypt | +5.3% |
| `aes{128,256}-kw-unwrap` at 16 B | +8.4%, +24.2% |
| `aes192-cbc-encrypt` at 32 B | +3.5% (interval from +0.8%) |

The maintainer accepted one Apple row on 2026-12-21, AES-256-CTR at 32 B (+3.54% to +4.78%), so it is not part of this. Every other CBC, key wrap, key setup and QUIC header protection row was within +1.7%, and wrapping and header protection got 9% to 27% faster.

- Slice 7 alone accounts for CBC decryption: +5.3% to +14.4% against its parent. Unwrapping slowed in the [second](https://github.com/kixel-ai/rind/pull/2279), [third](https://github.com/kixel-ai/rind/pull/2315) and [sixth](https://github.com/kixel-ai/rind/pull/2365) slices.
- Try instruction placement first. The M5 fuses AESE with AESMC, and PMULL with an EOR of its product, only at an even instruction of an aligned routine, which cost the short AES-GCM opens up to 20% until `aes_gcm_short.rs` aligned its routines and added a NOP. AESD with AESIMC may follow the same rule; that is untested.
- Update `proofs/verified-garbage/RindIsa/AArch64/`'s programs with the Rust, then `AesCbc.lean`, `AesBlock.lean` and `AesSail.lean`.
