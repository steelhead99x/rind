# [XL] Remove the six unused niche protocols and dead group internals from rind

## Goal

The six unused niche protocol modules (`rind::frost`, `rind::oprf` / `voprf`, `rind::opaque`, `rind::spake2plus`, `rind::vrf`, and `rind::blind_rsa`), their dead internal dependencies (`mid::ristretto255`, `mid::hash_to_curve`, and any unused `edwards25519` variable-base helpers), their ~30 protocol-only dev-dependencies (including vendored `thirdparty/blind-rsa-signatures`), their fuzz targets, benchmarks, and protocol-only Lean proof modules are removed from `rind` in a pre-1.0 breaking change (`feat!:`), while preserving every retained ECDSA, P-521, and Ed25519 Lean proof. `rind::argon2`, `rind::slh_dsa`, `rind::hpke`, `rind::ml_dsa`, `rind::kem` (`XWing`), and `mid::blake2b` (used by `argon2`) remain intact.

Non-goals: removing `argon2`, `slh_dsa`, `hpke`, `ml_dsa`, or `XWing`, or breaking any kept adapter (`rind-rustls`, `rind-ring`, `rind-aws-lc-rs`, `rind-dimpl`, `rind-str0m`, `rind-rcgen`, `rind-jsonwebtoken`, `rind-object-store`).

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ remove all six niche protocols (`frost`, `oprf`/`voprf`, `opaque`, `spake2plus`, `vrf`, `blind_rsa`) plus dead `mid::ristretto255` and `mid::hash_to_curve` internals before 1.0, while keeping `argon2` and `slh_dsa` (rejected: moving them to a separate crate; keeping them in `rind`; also dropping `argon2` and `slh_dsa`; keeping dead `ristretto255` and `hash_to_curve`).

Steps:

- Mark the PR/commit as breaking (`feat!:`) per `STABILITY.md` (`sh/semver.sh`), updating any touched adapter manifests if required by `sh/semver.sh`.
- Remove public modules and `high/` implementations: `rind/src/high/frost.rs`, `rind/src/high/frost/`, `rind/src/high/oprf.rs`, `rind/src/high/oprf/`, `rind/src/high/opaque.rs`, `rind/src/high/opaque/`, `rind/src/high/spake2plus.rs`, `rind/src/high/vrf.rs`, `rind/src/high/blind_rsa.rs`, and their re-exports in `rind/src/lib.rs` and `rind/src/high/mod.rs` (plus `zeroize_on_drop.rs` entries).
- Remove dead `mid/` and `low/` internals with no remaining callers: `rind/src/mid/ristretto255.rs`, `rind/src/mid/ristretto255_tests.rs`, `rind/src/mid/portable/ristretto255.rs`, `rind/src/mid/hash_to_curve.rs`, `rind/src/mid/p256/hash_to_curve.rs`, `rind/src/mid/p384/hash_to_curve.rs`, `rind/src/mid/p521/hash_to_curve.rs`, and verify/prune `mid/edwards25519.rs` + `low/x86_64/edwards25519_msm_avx2.rs` functions that only `ristretto255`/`frost`/`vrf` called (keeping everything `ed25519` signing and verification still calls). Keep `mid/blake2b.rs` (used by `argon2`).
- Remove protocol-only dev-dependencies from `rind/Cargo.toml` and `Cargo.lock`: `pakery-crypto`, `pakery-spake2plus`, `matter-crypto`, `rs-matter-sc`, `rs-matter-crypto`, `rs-matter-utils`, `embassy-time-queue-utils`, `blind-rsa-signatures` (and `thirdparty/blind-rsa-signatures/` + `Cargo.toml`'s `exclude` entry), `akd_core`, `vrf-rfc9381`, `frost-ed25519`, `frost-ristretto255`, `frost-p256`, `voprf`, `p256-voprf`, `p384-voprf`, `p521-voprf`, `rand_core-voprf`, `opaque-ke`, `sha2-opaque`, and `rand_core` 0.10 if unused, plus `rind/tests/crosschecks_protocols.rs` (moving any `hpke` or `argon2` crosschecks into a kept test file) and protocol entries in `rind/tests/zeroing.rs`, `rind/tests/heap_scratch.rs`, `rind/src/test/binsec.rs`, `rind/src/test/reference.rs`, and `admin/ctgrind`.
- Remove protocol fuzzers (`fuzz/fuzzer/{frost,oprf,opaque,spake2plus,vrf,blind_rsa}.rs`), their `fuzz/Cargo.toml` / `.github/workflows/fuzz.yml` / `sh/fuzz-*.sh` entries, and protocol benchmarks/rows in `rind-bench/`, `admin/bench-report`, and `benchmarks/verified.toml`.
- **Preserve kept Lean proofs before deleting protocol Lean modules:** several kept ECDSA, P-521, and Ed25519 proofs currently import shared lemmas from protocol-named modules on x86_64 and aarch64:
  - `proofs/Rind/X86_64/EcdsaPublicKey.lean` imports `OprfP256` and `OprfP384` (P-256 and P-384 SEC 1 decompression);
  - `proofs/Rind/X86_64/P521Msm.lean` imports `NistKeys` (`Swu.*` Jacobian/affine lemmas);
  - `proofs/Rind/X86_64/P521Ecdsa.lean` imports `NistScalars` (scalar reduction);
  - `proofs/Rind/X86_64/Ed25519Sum.lean` imports `Ristretto255`, and `proofs/Rind/X86_64/Field25519.lean` imports `RistrettoCodec`.
  Extract those shared lemmas into kept curve/field modules and update their consumers (on both x86_64 and aarch64) first. Only then delete the protocol-only Lean modules (`Vrf*`, `Frost*`, `Oprf*`, `Ristretto*`, `NistSuites*`, `NistKeys`, `NistScalars`, `Edwards25519Point`, `RistrettoSelect`, `FrostSort`, and any other module with zero kept importers) and clean up `Axioms.lean`, `FunsExternal.lean`, `admin/prove`, and `admin/spec-tests`.
- Update docs (`README.md`, `ALGORITHMS.md`, `AUDIT.md`, `AUDIT-SCOPE.md`, `TESTING.md`, `UPSTREAM.md`, `proofs/README.md`, `site/`).
- Verify with `just ci`, `admin/prove`, `admin/ledger`, and `quest check`.

## Closes

- [#1608](https://github.com/kixel-ai/rind/issues/1608)
- [#1346](https://github.com/kixel-ai/rind/issues/1346)
