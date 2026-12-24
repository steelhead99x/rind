# [L] Replace x86_64 and aarch64 parallel SHA-256, multi-way Keccak, 8x ML-KEM sampler, and SHA-1 intrinsics with assembly

## Goal

`rind/src/low/{x86_64,aarch64}/{sha256x8,sha1}.rs`, `rind/src/low/x86_64/{sha3_keccak4x_avx2,sha3_keccak8_f1600,mlkem_sample_poly_ntt_8x,sha_tail}.rs`, and the `__m128i` store/tail glue in `rind/src/low/x86_64/sha256.rs` use no `core::arch` SIMD intrinsics: every parallel hash, multi-way Keccak, 8x ML-KEM sampler, and SHA-1 SIMD kernel runs assembly checked by `admin/prove bytes` and `admin/apple-bytes` with Lean functional and leakage proofs (where secret-handling), and `proofs/Rind/X86_64/Sha256x8Model.lean`, `proofs/Rind/Aarch64/Sha256x4Model.lean`, and the `sha3_keccak4x_avx2` / `sha3_keccak8_f1600` / `mlkem_sample_poly_ntt_8x` hand-model entries in `proofs/Rind/X86_64/FunsExternal.lean` are deleted within `AGENTS.md`'s 20% threshold.

## Plan

Decided 2026-12-18 (maintainer, `/quest-plan`): ✅ prefer audited upstream assembly (`aws-lc`, `s2n-bignum`, `mlkem-native`) within the 3% speed budget, write minimal new `global_asm!` routines only for gaps, and land in parallel with `x86-kraken-isa-refinement` and `armpilot-discharge-vg` (rejected: keeping Rust intrinsics with SymCrypt axioms; Lean-generator-only emission; gating on ISA grounding first).

- **Parallel SHA-256 (`low/x86_64/sha256x8.rs`, `low/aarch64/sha256x8.rs`):** replace the 8-way AVX2 and 4-way NEON Rust intrinsic block compressors with `global_asm!` routines proven against `Rind.HashSpec` (eight/four independent FIPS 180-4 compressions) in Lean, retiring `X86_64/Sha256x8Model.lean` and `Aarch64/Sha256x4Model.lean`.
- **Progress (2026-12-19):** AArch64's four-way SHA-256 compressor now uses one hand-written `sha256x4.s` (verified against `RindIsa.AArch64.Sha256x4.prog`), with the six relocation-bearing prologue instructions kept in the Rust `naked_asm!` wrapper. The separate Linux and Apple assembly copies were removed, and `admin/prove` scopes AArch64 static and direct relocation maps per function.
- **Multi-way Keccak & 8x ML-KEM sampler (`sha3_keccak4x_avx2.rs`, `sha3_keccak8_f1600.rs`, `mlkem_sample_poly_ntt_8x.rs`):** adopt `mlkem-native` / `s2n-bignum` assembly where it meets the 3% budget (or replace the AVX2/AVX-512 intrinsic kernels with `global_asm!` routines), retiring the raw-pointer `set_row` / `shared` / `row` / `load` / `store` / `store_low` hand-models in `proofs/Rind/X86_64/FunsExternal.lean` and proving the assembly against `SymCrypt`'s FIPS 202 / FIPS 203 specs.
- **SHA-256 tail & SHA-1 (`x86_64/sha_tail.rs`, `x86_64/sha256.rs`, `{x86_64,aarch64}/sha1.rs`):** replace `sha_tail.rs` and `sha256.rs`'s `__m128i` tail/store intrinsics with plain byte-array Rust (or fold into the SHA-NI `global_asm!` finish block), and replace `low/{x86_64,aarch64}/sha1.rs` SHA-NI/AVX2/ARMv8-crypto intrinsics with `aws-lc`'s SHA-1 assembly (`sha1_block_data_order_hw`, `sha1_block_data_order_avx2`) so [sha1](/quest/m3/verified/sha1.md) proves assembly rather than modeling SHA-1 intrinsics in `Simd.lean`/`Neon.lean`.
- Verify emitted bytes (`admin/prove bytes`, `admin/apple-bytes`), `admin/prove lean --changed`, `admin/ctgrind`, `admin/ct-sde`, `admin/ct-qemu`, `admin/ct-vartime`, and paired `swole` benchmarks across SLH-DSA, ML-KEM, ML-DSA, SHA-3, SHA-256, and SHA-1.

## Related

- [SHA-1 is proven on every x86_64 and aarch64 tier and the portable backend](/quest/m3/verified/sha1.md) - proves the replaced SHA-1 assembly routines without needing `Simd.lean`/`Neon.lean`
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - grounds x86_64 Lean ISA semantics for `✓`
- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - grounds AArch64 Lean ISA semantics for `✓`
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - supplies `CallDesc` for remaining assembly bindings
- [Prove every *Linked ABI constructor satisfiable and fix copyrow bounds](/quest/m1/foundations/abi-axiom-satisfiability.md) - enforces entry and output satisfiability witnesses

### Progress

- AArch64 four-way SHA-256 uses one assembly body for Linux and Apple.
  The NEON hand model and its spec-test entry are gone.
- On x86_64, SHA-1 reuses SHA-256's proven padding helper, removing
  `sha_tail.rs`. SHA-256 returns its two SHA-NI outputs as a byte array.
  The HOL Light binding checks their order.
- AArch64 SHA-1 and x86_64 AVX2 SHA-1 now use aws-lc assembly.
- The x86_64 four-way SHAKE256 output transpose uses AVX2 assembly.
  One word-packing loop replaces the `shared` and `row` pointer models.
  The full s2n-bignum four-state path cost 10–14% on SLH-DSA-SHAKE-128f
  on desktop, so keep the states interleaved across the permutation.
- The x86_64 four-way SHAKE256 AVX2 rounds run one assembly block, proven
  over RindIsa against Keccak-f[1600] with pointer-only leakage. Against the
  intrinsic rounds, paired SLH-DSA-SHAKE-128f runs on desktop took 0.4–0.8%
  longer, within noise.
- x86_64 eight-way SHA-256 runs one AVX2 assembly block, proven over
  RindIsa against FIPS 180-4 with pointer-only leakage. `Sha256x8Model`,
  its Sha256x8Ops translation, and the `Simd.lean` models only it used are
  gone. With SHA-NI disabled, paired SLH-DSA-SHA2-128s/f runs on desktop
  took 7–10% less time than the intrinsics.
- Four- and eight-way x86_64 SHAKE256 share one AVX2 block that transposes
  four states and writes their four digests directly to the caller. The
  transpose and store hand models are gone. The block leaks only the output
  address. On azure-x64, paired SLH-DSA-SHAKE runs took at most 1.14% longer
  on AVX-512. AVX2 verification of 128f measured 4.03% longer once, then
  −0.90% to +0.11% across three paired repeats. All other AVX2 rows took
  at most 1.65% longer in the full run.

- Every x86_64 multi-way Keccak kernel runs assembly: the four-way AVX-512 VL
  and eight-way rounds, and the digest and lane transposes. Plain Rust packs
  and pads the words. Each block reads and writes plain `u64` arrays and is
  proven over RindIsa with pointer-only leakage. `Keccak4xAvx2`,
  `Keccak8Avx512`, the `set_row` and sampler `store` models, and the 16
  `Simd.lean` models only they used are gone. On azure-x64, the largest paired
  slowdowns were 2.77% on AVX-512 (ML-KEM-512 encapsulation) and 1.23% on AVX2
  (SLH-DSA-SHAKE-256f verification). ML-KEM-512 key generation on AVX-512 had
  a +2.53% median over five runs, which the maintainer accepted.

### Remains

- Replace the eight-way ML-KEM sampler's rejection intrinsics with proven
  assembly (bound via `SysV` `CallDesc` from
  [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md)
  with `#check_spec_boundary` entry/output satisfiability witnesses rather than
  new bespoke `*Binding.lean` files), and retire its `load` and `store_low`
  models with the `Simd.lean` models only it uses.
- Replace the x86_64 SHA-NI compressor and register-padded finish intrinsics
  with assembly (passing a stack-padded block to aws-lc slowed 32-byte SHA-1 by
  36% and 64-byte SHA-1 by 14% in paired measurements, above the 3% budget).
  Leave the FIPS 180-4 SHA-1 assembly correctness proofs to cold-tier
  [sha1](/quest/m3/verified/sha1.md) rather than pulling `m3` proofs into `m1`.
