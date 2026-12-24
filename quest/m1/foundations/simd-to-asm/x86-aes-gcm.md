# [XL] Replace x86_64 Rust AES, AES-GCM, and GHASH intrinsics with assembly

## Goal

`rind/src/low/x86_64/{aes,aes_gcm,ghash}.rs` and the wrappers in `rind/src/low/x86_64/aes_gcm_{avx,vaes,vg}.rs` use no `core::arch` SIMD intrinsics: every SIMD kernel runs assembly checked by `admin/prove bytes` and `admin/apple-bytes` with Lean functional and leakage proofs, Aeneas translates the Rust key/dispatch wrappers cleanly over aligned `[u8; 16]` / `[u64; 2]` arrays, and `proofs/Rind/X86_64/{AesGcmModel,VaesInitBinding,VgAesGcmModel}.lean` are retired from `admin/lean_foundations.py` (with zero remaining `Simd.lean` or `AesGcmModel` imports) within `AGENTS.md`'s 20% threshold.

## Plan

Decided 2026-12-18 (maintainer, `/quest-plan`): ✅ prefer audited upstream assembly (`Vale`, `aws-lc`, `s2n-bignum`) within the 3% speed budget, write minimal new `global_asm!` / `.s` routines only for gaps, and land in parallel with `x86-kraken-isa-refinement` (rejected: keeping Rust intrinsics with SymCrypt axioms; Lean-generator-only emission; gating on ISA grounding first).

Decided 2026-12-22 (maintainer, [PR #2514](https://github.com/kixel-ai/rind/pull/2514#issuecomment-7960896265)): ✅ plain Rust is the final form of AES on x86_64 without SSSE3, with constant time checked by `admin/ctgrind` on the release build, as for the portable backend (rejected: assembly with a leakage proof for this tier as later work).

- Audit each x86_64 SIMD AES/GHASH tier against upstream assembly (`Vale` AVX/MOVBE, `aws-lc` AES-NI/VAES/vpaes/GHASH, in-tree VG routines): adopt audited upstream routines wherever they stay within 3% at every dispatched size, and write minimal `global_asm!` routines (SysV + Win64 ABI via `admin/parse-asm` / `rind-asm`) for the remaining AES-NI key expansion, single-block/CTR/by-8/short GCM, AVX-512 by-16 GCM, and PCLMULQDQ GHASH gaps.
- Prove functional correctness (against Vale's FIPS 197 and `Rind.GhashSpec`) and leakage contracts for every newly added routine in Lean on the shared x86_64 ISA layer (binding cleanly into `Kraken` grounding as it lands), and wire `admin/prove bytes`, `admin/apple-bytes`, `admin/ctgrind`, `admin/ct-sde`, and `admin/ct-vartime`.
- Isolate the atomic cache in `LazyVgKey` so Aeneas translates the rest of `aes_gcm_vg.rs`.
- Delete `proofs/Rind/X86_64/{AesGcmModel,VaesInitBinding,VgAesGcmModel}.lean` and remove them from `admin/lean_foundations.py`, `admin/prove`, and `proofs/README.md`.
- Run paired `swole` benchmarks across AES-GCM, AES-CTR, AES-CBC, and QUIC header protection on all x86_64 tiers to confirm no >3% regression.

### Progress

AES round keys and GHASH tables use aligned byte or word arrays. Aeneas
translates the VAES key setup and accessors, and `VaesKey.lean` proves them
directly. The two assembly calls and the table views used by the remaining
loop models are isolated in the quote-checked, unaudited
`VaesInitBinding.lean`.

Without SSSE3, `rind/src/low/generic/aes_nohw.rs` runs AES, CTR and CBC as
plain integer Rust over lanes that LLVM vectorizes to SSE2, with Lean functional
proofs and no intrinsics or hand model of its AES. That tier's AES is done.

Slice 2 decision (`quest advise`): split. [PR #2514](https://github.com/kixel-ai/rind/pull/2514)
lands that tier, retiring `AesNohwModel.lean` and `AesNohwCbcModel.lean`. The
other kernels stay in this quest.

The AES-NI, PCLMULQDQ and AVX-512 kernels in `aes.rs`, `aes_gcm.rs` and
`ghash.rs` still need assembly, proofs, and benchmarks. Take the hot TLS 1.3
AES-NI and PCLMULQDQ GHASH slices first, and bind the kernels via `SysV`
`CallDesc` ([generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md))
with `#check_spec_boundary` entry and output satisfiability witnesses
([abi-axiom-satisfiability](/quest/m1/foundations/abi-axiom-satisfiability.md))
rather than adding more bespoke `*Binding.lean` files. `AesGcmModel.lean` also
models `composed`, the loop that takes turns between CTR and GHASH on the SSSE3
and bitsliced tiers. Isolate the atomic cache in `LazyVgKey` (coordinating with
[discharge-tls13-assumptions/aead](/quest/m1/foundations/discharge-tls13-assumptions/aead.md))
to retire `VgAesGcmModel.lean`.

## Related

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - grounds the x86_64 Lean ISA semantics for `✓`
- [Port x86_64 AES HOL Light proofs to Lean](/quest/m3/verified/hol-light-to-lean/x86-aes.md) - coordinates x86_64 AES Lean ISA coverage
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - replaces `VaesInitBinding.lean` and supplies `SysV` `CallDesc` for remaining slices
- [Prove every *Linked ABI constructor satisfiable and fix copyrow bounds](/quest/m1/foundations/abi-axiom-satisfiability.md) - enforces entry and output satisfiability witnesses
- [Discharge open assumptions on x86_64 AES-GCM theorems](/quest/m1/foundations/discharge-tls13-assumptions/aead.md) - coordinates `LazyVgKey` isolation
