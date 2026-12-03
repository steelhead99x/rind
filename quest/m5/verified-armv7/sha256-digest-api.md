# [M] Prove the public SHA-256 digest dispatch on armv7

## Goal

Armv7's proven SHA-256 `Hash` implementation is composed in Lean through the public `rind::digest::Context::new(&SHA256)`, `update`, and `finish` dispatch against FIPS 180-4 on every armv7 tier, and once the axiom guard and kernel replay pass, armv7 `sha256/*` coverage is recorded in `benchmarks/verified.toml`.

## Plan

Follow-up from [kixel-ai/rind#1456](https://github.com/kixel-ai/rind/pull/1456), which proves the three armv7 SHA-256 assembly routines' constant-time traces and composes `sha256_hashSpec` through the internal `Hash` implementation (`quest/m5/verified-armv7/sha256.md`), leaving the public `digest::Context` layer benchmarked by `rind-bench/benches/sha2.rs` unproven on armv7.

- Extend `admin/prove`'s armv7 Aeneas translation to reach `mid::sha2::Sha256Context` and `high::digest` (`Context::new`, `update`, `finish`) and reuse `proofs/Rind/X86_64/DigestApi.lean`'s public API theorem shape (fresh context, successive updates across block boundaries, and reset state after `finish`).
- Audit the dispatch model and axioms on every armv7 tier (`nohw`, `neon`, `hw`), verify `#bv_axioms` in `proofs/Rind/Armv7/Axioms.lean` and fresh Lean kernel replay.
- Record armv7 `sha256/*` (and any other fully proven SHA-256 rows) in `benchmarks/verified.toml` and regenerate the report once all claimed tiers' functional and constant-time proofs are on `main`.

## Required

- [sha256](/quest/m5/verified-armv7/sha256.md) - constant-time traces for all three armv7 SHA-256 routines and internal `Hash` composition

## Closes

- [#1462](https://github.com/kixel-ai/rind/issues/1462)
