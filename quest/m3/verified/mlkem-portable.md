# [M] ML-KEM-512, ML-KEM-768, and ML-KEM-1024 are proven on the portable backend

## Goal

ML-KEM-512, ML-KEM-768, and ML-KEM-1024 key generation, encapsulation, and decapsulation (plus X-Wing over portable ML-KEM-768 once portable X25519 lands) earn `benchmarks/verified.toml`'s strict `✓` on the portable backend (`arch = "portable"`), proving the portable backend's Aeneas translation end-to-end against SymCrypt's FIPS 203 Lean specification without `Halts`.

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ add an explicit portable-backend ML-KEM proof quest in `m3/verified/` beside [armv7 ML-KEM](/quest/m3/verified-armv7/mlkem768.md) so ML-KEM is proven on every backend rind ships (rejected: leaving portable ML-KEM unproven).

- Reuse the portable ML-KEM polynomial arithmetic proofs (`mlkem-native`'s Rust port) already proven on x86_64 `!avx2` and `Rind/Portable/Keccak.lean`'s proven FIPS 202 sponge.
- Add the `Portable/MlKem` Aeneas family extraction in `admin/prove` and instantiate `MlKemApi`, `MlKemKem`, and `MlKemDecapKey` on `Rind/Portable/` (including `Portable/Compare.lean` for implicit-rejection constant-time comparison).
- Pin top-level theorems in `proofs/Rind/Portable/Axioms.lean`, add `arch = "portable"` ML-KEM entries to `benchmarks/verified.toml`, update `ALGORITHMS.md` and `proofs/README.md`, and run `admin/bench-report render`.

## Related

- [Compose ARMv7 ML-KEM key generation, encapsulation, and decapsulation proofs](/quest/m3/verified-armv7/mlkem768.md) - sibling armv7 ML-KEM proof
- [The portable backend's X25519 is proven](/quest/m3/verified/x25519-portable.md) - enables composing portable X-Wing once both land
