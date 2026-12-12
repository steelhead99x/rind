# Slim down rind to its core Rust library and adapters

## Goal

`rind` focuses strictly on its core Rust cryptography library and high-leverage Rust adapters (`rind-rustls`, `rind-ring`, `rind-aws-lc-rs`, and MoQ's adapters: `rind-dimpl`, `rind-str0m`, `rind-rcgen`, `rind-jsonwebtoken`, `rind-object-store`). Non-Rust bindings (`rind-dart`, `rind-python`, `rind-openssl`), the parked unpublished FIPS module (`rind-fips`, `rind-acvp`, and `rind`'s `cfg(rind_fips)` glue), the six unused niche protocols (`frost`, `oprf`/`voprf`, `opaque`, `spake2plus`, `vrf`, `blind_rsa`) plus dead internals (`mid::ristretto255`, `mid::hash_to_curve`), the unused `rind-openmls` and five RustCrypto trait bridges, and seven redundant QEMU CI architectures are removed before 1.0, and the sunsetted published packages are marked deprecated with an issue link.

Non-goals: removing `argon2`, `slh_dsa`, `hpke`, `ml_dsa`, `kem`/`XWing`, `rind-rustls`, `rind-ring`, `rind-aws-lc-rs`, MoQ's adapters, `armv7` custom assembly (used by `moq-dev/moq`'s 32-bit Android and Linux builds, with its remaining proof quests kept low-priority in `m5`), or ESP32-S3 optimizations.

## Plan

Planned with the maintainer on 2026-12-11 (`/quest-plan`, following the repository feature audit):

- ✅ Broad slim-down before 1.0: cut all three non-Rust bindings (`rind-dart`, `rind-python`, `rind-openssl`), retire parked `rind-fips`/`rind-acvp` off `main` after tagging `archive/fips`, remove the six unused niche protocols plus dead `ristretto255`/`hash_to_curve` internals while keeping `argon2` and `slh_dsa`, remove `rind-openmls` and all five RustCrypto trait bridges (`rind-digest`, `rind-aead`, `rind-kem`, `rind-signature`, `rind-rand-core`), trim `build.yml`'s 10-arch QEMU matrix to 3 representative targets (`s390x`, `powerpc`, `riscv64`), keep `armv7` assembly with remaining `armv7` proofs parked in `m5`, keep ESP32-S3, and mark sunsetted registry packages deprecated via Chrome with a link to file an issue (rejected: cutting only `rind-dart`; cutting only non-Rust bindings; keeping `rind-python`, `rind-openssl`, `rind-fips`, `rind-openmls`, RustCrypto bridges, or niche protocols; dropping `armv7` assembly or ESP32-S3).
- Each major cut lands in its own independent PR so reviews, CI checks, and rollbacks stay small.

The epic's own work, once every child has merged:

- Sweep the whole repository (`README.md`, `AUDIT.md`, `AUDIT-SCOPE.md`, `ALGORITHMS.md`, `COMPATIBILITY.md`, `CONTRIBUTING.md`, `MIGRATE.md`, `MIGRATING.md`, `PLATFORMS.md`, `SECURITY.md`, `STABILITY.md`, `TESTING.md`, `UPSTREAM.md`, `site/`, `supply-chain/`, `sh/`, `.github/workflows/`, `flake.nix`, `quest/`) for any remaining references to deleted crates, protocols, workflows, or QEMU shells.
- Run `just ci --all` and `quest check` and verify zero broken links or stale CI/doc entries remain.
