# [L] SLH-DSA's x86_64 multi-way Keccak kernels are proven

## Goal

The two x86_64 Keccak kernels SLH-DSA's SHAKE sets run beyond the already-proven ones are proven in Lean against FIPS 202: the four-way AVX2 Keccak-f (and its AVX-512 VL build) and the eight-way one-block SHAKE256.

## Plan

- `rind/src/low/x86_64/sha3_keccak4x_avx2.rs` is XKCP's `KeccakP1600times4_PermuteAll_24rounds` ported to intrinsics, compiled for AVX2 and again for AVX-512 VL. Translate it through Aeneas to Lean over `Rind.X86_64.Simd`, modelling the instructions it runs (xor, and-not, 64-bit shifts and rotates, `vprolq`, and byte shuffles), and prove it computes FIPS 202's Keccak-f on each of the four states against the spec the single-state proofs use, following [`ALGORITHMS.md`'s SLH-DSA section](/ALGORITHMS.md#slh-dsa). Include the transposes that build its states from the lanes' words and store the digests.
- `rind/src/low/x86_64/sha3_keccak8_f1600.rs`'s eight-way one-block SHAKE256 wraps `Keccak8Avx512.lean`'s proven permutation; prove its absorb and squeeze around it the same way.
- Add any instruction the models lack, each checked against the CPU by `admin/simd-vectors.rs` (AVX2) or `admin/avx512-vectors.rs` (AVX-512) on an x86_64 Linux host with those features, so this quest needs such a host. Constant time stays with `ctgrind` and `admin/ct-sde`.
- Pin the theorems in `proofs/Rind/X86_64/Axioms.lean` and list them in `proofs/README.md`; no `verified.toml` entry, since no SLH-DSA operation is whole until [the construction proof](/quest/m4/verified/slh-dsa/construction.md) lands.

## Hosts

- linux - x86_64 with AVX2 (and AVX-512 for the VL build and the eight-way hash) to check new instruction models
