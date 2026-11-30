# [S] rind-kem implements RustCrypto's KEM traits

## Goal

A published `rind-kem` 0.3.x gives rind's ML-KEM-512, ML-KEM-768, and ML-KEM-1024 `kem` 0.3's traits under `ml-kem` 0.3's names, so code generic over `Kem`, `Encapsulate`, and `Decapsulate` runs on rind by naming a different type, as `rind-digest`, `rind-aead`, and `rind-signature` already do for their trait crates. Its tests run `ml-kem` beside it and show the same outputs.

## Plan

Decided 2026-11-12 (maintainer, /quest-audit): ✅ build RustCrypto's traits. [kixel-ai/rind#896](https://github.com/kixel-ai/rind/pull/896) landed the `digest`, `aead`, and `signature` adapters; this is what remains.

- Decided 2026-11-18 (maintainer, /quest-complete): ✅ a crate per trait crate, so this is `rind-kem` 0.3.x, following `sh/adapter-versions.sh`'s version rule as written (rejected: one `rind-rustcrypto` crate with a feature per trait crate).
- `kem` 0.3's `Encapsulate::encapsulate_with_rng` takes the caller's random source, so `rind-kem` encapsulates through rind's public `kem::Message`, which [its own quest](/quest/m2/api/kem-message.md) adds: `Message::from_random_bytes(&mut m).encapsulate(&key)` on the 32 bytes the trait's `CryptoRng` fills.
- The crate is written: `rind-kem/` at commit `4bae6cc76` in #896's history (`git fetch origin pull/896/head`), from commits `3a3484486`, `83ea03755`, `b9c7be069`, and `bf719468b` by steelhead99x. Bring it in on top of `kem::Message` as that quest lands it, crediting them, and re-check it against `main`: its sealed `ParameterSet`, the `repr(transparent)` borrow of an encapsulation key out of rind's decapsulation key, its zeroing and ctgrind tests, and `tests/upstream.rs`, which builds `ml-kem`'s example with only the crate swapped.
- Tests: against `ml-kem` as a dev-dependency on fixed and random inputs, and as what ML-KEM is at the edges: an altered ciphertext of the right length is not refused but decapsulates to FIPS 203's implicit-rejection secret, so the test is that both return the same secret and that it differs from the real one; only a ciphertext of the wrong length is an error. Plus one generic function per trait instantiated with rind's types.
- Wire it in as #896 wired the other three: the workspace, the CI package lists (`sh/armv7.sh`, `sh/portable.sh`, `sh/qemu.sh`, `admin/coverage`, `.github/workflows/build.yml`), `sh/dispatch.sh`'s wasm and nostd modules, `admin/adapter-api`'s exclusion note, MIGRATING.md's RustCrypto table, the README's adapter row, and `release = false` in `.release-plz.toml` until the maintainer publishes its first version by hand.

## Required

- [ML-KEM encapsulates from a caller-supplied message](/quest/m2/api/kem-message.md) - the public `kem::Message` that `encapsulate_with_rng` hands the caller's randomness to
