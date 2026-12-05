# [L] SLH-DSA's multi-way SHA-256 kernels are proven

## Goal

The two multi-way SHA-256 kernels SLH-DSA's SHA2 sets run are proven in Lean to compute FIPS 180-4's SHA-256 compression on each lane: aarch64's four-way NEON kernel and x86_64's eight-way AVX2 kernel.

## Plan

- `rind/src/low/aarch64/sha256x8.rs` (four lanes over the SHA-256 instructions, each lane's steps interleaved) and `rind/src/low/x86_64/sha256x8.rs` (SPHINCS+'s eight-way AVX2 `sha256avx.c`, ported) are Rust `core::arch` intrinsics, not assembly. Translate each through Aeneas to Lean over the intrinsic models (`Rind.Aarch64.Neon`, `Rind.X86_64.Simd`), as `Keccak8Avx512.lean` does, and prove each lane equals `Rind.HashSpec`'s SHA-256 compression, the spec the single-state SHA-256 proofs use. Constant time stays with `ctgrind` and BINSEC.
- Add any intrinsic the models lack, each checked against the CPU: aarch64's by `admin/neon-vectors.rs` on an aarch64 host, x86_64's by `admin/simd-vectors.rs` on an x86_64 Linux host with AVX2. The x86_64 half therefore needs such a host; the aarch64 half runs on any aarch64 host.
- `Sha256State::finish_x8` and the `&[&[u8]]` glue above the kernels are [the construction proof](/quest/m4/verified/slh-dsa/construction.md)'s; this quest stops at the kernels' entry points, stating the theorems that proof will call.
- Pin the theorems in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean` and list them in `proofs/README.md`; no `verified.toml` entry, since no SLH-DSA operation is whole until the construction is proven.

## Hosts

- linux - x86_64 with AVX2 to check new AVX2 intrinsic models; the aarch64 half's NEON models need an aarch64 host, reached over SSH if this one is x86_64
