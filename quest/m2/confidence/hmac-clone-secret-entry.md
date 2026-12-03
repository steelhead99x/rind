# [XS] Cloning an HMAC key or context runs with the CPU's secret-data protections

## Goal

Every public path in the `rind` crate that copies keyed HMAC state holds `Entry::new_secret()` while it copies, as `aead::Key`'s `Clone` does: DIT on where the CPU supports it, and Apple's DMP prefetcher off where the backend documents it (M3 and later). Those are the `Clone`s of `hmac::Key`, `hmac::Context`, and `hkdf::Prk` (through its `hmac::Key`), and `hmac::Context::with_key`, whose `Keyed::start` clones the key's states. Any other public type or method in `rind` that copies a secret key or keyed state the same way gets the same, such as `kem::DecapsulationKey::to_seed` and the signature keys' `to_seed`, which copy a retained seed and have no `Clone` to find. `rind-fips` and the adapter crates are out of scope: they call `rind`'s API. Non-goals: public keys, and `hmac::Tag`'s derived `Clone`, a plain digest copy that no keyed state reaches, though its bytes can be secret when HMAC is a PRF (HKDF-Extract's output), as every `Tag` user already treats them.

## Plan

- Found in the review of [kixel-ai/rind#1227](https://github.com/kixel-ai/rind/pull/1227), which gave `aead::Key` a hand-written `Clone` for this reason (`rind/src/aead.rs`, `impl Clone for Key`). `rind/src/high/hmac.rs` still derives `Clone` on `Key` (`pub struct Key(Keyed)`) and `Context` (`pub struct Context(Streaming)`), and `rind/src/high/hkdf.rs` derives it on `Prk(hmac::Key)`, so their copies load the keyed hash states without the entry every other use of them takes.
- Write `Clone` out on `hmac::Key` and `hmac::Context`, each holding `Entry::new_secret()` around the inner clone, with the one-line why `aead.rs` gives; `Prk`'s derive then goes through `Key`'s. Hold the entry in `Context::with_key` too, since `key.0.start()` (`rind/src/high/hmac.rs`) clones the key's states. Check the other public types in `rind/src/high/` and `rind/src/` that derive `Clone` over secret state (signing keys, KEM decapsulation keys, `Prk`-like wrappers), and the public methods that return a copy of stored key material (`to_seed`, `to_bytes`-style exports) and fix those too, listing each checked type in the PR.
- Verify a second way, with a probe that tells a secret entry from a public one: `Entry::assert_held` (`rind/src/low/entry.rs`) is compiled out under `cfg(test)` and accepts either kind, so it cannot show the guard. Add a debug-only, test-visible count of live secret entries (as `rind/tests/spake2plus_entry.rs` reaches `assert_held` through a public API), and a test that clones each fixed type and calls `Context::with_key` while asserting it is nonzero inside the copy. A ctgrind row cloning under memcheck stays as the check for secret-dependent branches and addresses, which Valgrind cannot do for DIT on AArch64, so it is no substitute for the probe.

## Related

- [ct-marks-by-value](/quest/m2/confidence/ct-marks-by-value.md) - another check on how secret state is marked
