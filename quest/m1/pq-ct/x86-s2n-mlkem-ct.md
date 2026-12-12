# [L] x86_64 s2n-bignum ML-KEM and Keccak assembly routines have Lean ConstantTime proofs

## Goal

Every x86_64 s2n-bignum ML-KEM and SHA-3/Keccak assembly routine that lacks an upstream `_SAFE` theorem (`mlkem_ntt`, `mlkem_intt`, `mlkem_basemul_k2`, `mlkem_basemul_k3`, `mlkem_basemul_k4`, `mlkem_mulcache_compute`, `mlkem_tomont`, `mlkem_frombytes`, `mlkem_tobytes`, `mlkem_unpack`, `sha3_keccak_f1600`, and `sha3_keccak4_f1600_alt`) has a zero-axiom `VG.ConstantTime` theorem in Lean over `RindIsa/X86_64`, byte-checked against rind's compiled x86_64 Linux release build, with `ct_binsec_mlkem*` and `ct_binsec_digest` covering their Rust wrappers.

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ prove `VG.ConstantTime` in Lean on `RindIsa/X86_64` rather than adding HOL Light `_SAFE` proofs in `thirdparty/s2n-bignum`, following the 2026-11-18 Lean-assembly ruling and keeping all new CT proofs in one Lean kernel pipeline.

- Model each of the 12 routines as a `RindIsa/X86_64` `VG.Prog` (using `RindIsa`'s existing x86_64 encoder/semantics, extending and cosimulating in `admin/prove vg` any AVX2 instruction not yet modeled), matching the exact instruction bytes emitted in rind's `low::x86_64::mlkem_*` and `low::x86_64::sha3_keccak*` wrappers as checked by `admin/prove lean`.
- Prove `VG.ConstantTime` (using VG's taint/relational CT tactics in `Rind/X86_64/Taint.lean`) showing the branch and memory-address trace depends only on public pointers and entry/return addresses, with no aliasing assumptions stronger than Rust's borrow rules (shared `&` inputs may alias).
- Confirm `admin/ct-binsec` (`ct_binsec_mlkem512`, `ct_binsec_mlkem768`, `ct_binsec_mlkem1024`, `ct_binsec_digest`) continues checking the Rust glue around these routines.
- Pin every `ConstantTime` theorem in `proofs/Rind/X86_64/Axioms.lean` (zero custom axioms) and update `TESTING.md` and `proofs/README.md`.
