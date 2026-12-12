# [M] Specialize aead::Key Ops dispatch by CPU tier and key size

## Goal

Specialize `aead::Key`'s existing `Ops` function-pointer table by hot hardware CPU tier and key size at `Key::new` so `seal` and `open` skip per-call `AesKey`/`GhashTable`/key-size enum branching, keeping the change only if benchmarks show a measurable short-packet win without material code-size regression (otherwise recording the measured refusal).

Non-goals: changing the public `aead::Key` API or breaking link-time dead-code elimination between AES-GCM and ChaCha20-Poly1305.

## Plan

Decided 2026-12-09 (maintainer, `/quest-plan`):
- ✅ Prototype and land per-(CPU tier, key size) `Ops` specialization if benchmarks earn its cost, else record the measured refusal (rejected: Drop).
- ✅ Specialize hot hardware tiers only, keeping cold software fallbacks (`Vpaes`, `Ssse3`, `Neon`, `Nohw`) shared, and split `AES_128_GCM`/`AES_192_GCM`/`AES_256_GCM` expanders so single-algorithm binaries shrink (rejected: specialize every CPU tier uniformly).
- ✅ Keep Lean proofs green in the same PR so `aes{128,256}-gcm/*` never loses its `✓` in `BENCHMARKS.md` (rejected: land speed first and defer Lean proofs to m4).

Why:
- `rind/src/aead.rs` already pays an indirect function-pointer call through `Expanded::ops` on every `seal` and `open`, solely for dead-code elimination between `AesGcm` and `ChaCha20Poly1305`.
- Inside `low::aes_gcm`, every call then re-branches on properties that never change after `Key::new`: `AesKey` variant (`Aes128`/`Aes192`/`Aes256`/`Vpaes`/`Nohw`), `GhashTable` tier (`Avx512` with/without `zen5`, `VaesAvx2`, `Avx`, `Clmul`, `Ssse3`, `Nohw`, or aarch64 `Pmull` with/without SHA-3 capability vs `Neon`), and AES-192 dispatch (`long_aes192`). On aarch64, even a single AES-192 check previously cost short AES-128/256 packets 2-3 ns.

Implementation:
- Select a specialized static `Ops` entry in `Key::new` for each `(hot hardware tier, key size)` pair:
  - x86_64: `Avx512` (Zen 5 vs non-Zen 5), `VaesAvx2`, `Avx`, `Clmul`, each monomorphized by key size (128, 192, 256), with a shared fallback `Ops` for `Vpaes`/`Ssse3`/`Nohw`.
  - aarch64: `Pmull` with SHA-3 capability and `Pmull` without SHA-3, monomorphized by key size (128, 192, 256), with a shared fallback `Ops` for `Vpaes`/`Neon`. On the SHA-3-capable AES-128 and AES-256 entrypoints, explicitly retain the per-buffer `< 2^63` address guard (`inout.addr() < (1 << 63) - size_of_val(blocks)`) that falls back to the four-way s2n-bignum kernel for high-bit-tagged pointers (such as Android heap tags).
- Split `AES_128_GCM`, `AES_192_GCM`, and `AES_256_GCM` `Algorithm::expand` hooks so binaries naming only one AES-GCM key size drop the other two sizes' specialized entrypoints.
- Benchmark paired `swole bench` on `fedora` (Zen 5), `nixos` (Zen 3), `desktop` (Arrow Lake), and `kixtop`/`mini` (Apple silicon) across `32B`, `quic-32B`, `quic-64B`, `quic-128B`, `quic-256B`, `1350B`, and `16KB`, and measure code size by summing `rind::`/`rind_rustls::` symbol sizes (`nm --defined-only -S -C`) in release builds of `admin/build-cost-fixtures/rind` (four primitives) and `admin/build-cost-fixtures/rustls --features rind` (the TLS provider), with `CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1` and base and head built from the same checkout path (a path dependency's absolute path feeds `-C metadata`).
- Decision gate: land only if short packets show a consistent measurable speedup without material code-size regression in those builds; otherwise record the measured refusal in `ALGORITHMS.md` / `benchmarks/` and close.
- When landing, update the Lean `Ops` dispatch models (`proofs/Rind/X86_64/AesGcmApi.lean`, `proofs/Rind/Aarch64/AesGcmAead.lean`, and dispatch witnesses) in the same PR and verify with `admin/prove lean` and `admin/ctgrind`.

## Required

- [x86_64 fused single-reduction short-message AES-GCM](/quest/m5/speed/x86-aes-gcm-short-fused.md) - restructures x86_64 short-packet AES-GCM and `proofs/Rind/X86_64/AesGcm*.lean`; sequence to avoid proof/code conflicts

## Related

- [Unroll aarch64 AES-GCM short() four blocks at a time](/quest/m5/speed/aarch64-aes-gcm-short-4x.md) - reduces short-packet work inside aarch64 `short()`
