# [S] rind-openmls's post-quantum ciphersuites

## Goal

rind-openmls backs openmls_rust_crypto's `draft-ietf-mls-pq-ciphersuites` feature, offering every MLS post-quantum ciphersuite of that provider on `rind::hpke`'s post-quantum KEMs and rind's ML-DSA, and its README and `Cargo.toml` drop the feature from what rind cannot back.

## Plan

`rind::hpke` gained ML-KEM-512, ML-KEM-768, ML-KEM-1024, and MLKEM768-X25519 (X-Wing) in [kixel-ai/rind#1442](https://github.com/kixel-ai/rind/pull/1442), deriving keys as draft-ietf-hpke-pq-05 does (SHAKE256's labeled derivation under the KEM's `suite_id`).

- openmls_rust_crypto 0.6 derives its post-quantum HPKE keys as hpke-rs 0.7 does, from SHAKE256 of the IKM alone; 0.7 follows draft -05, as hpke-rs 0.8 does. The maintainer decided (2026-12-05) to add nothing to rind's API to match 0.6, so this lands once rind-openmls moves to openmls_rust_crypto 0.7.
- openmls_traits 0.7.0-rc.1's feature adds MLKEM768-P256 and MLKEM1024-P384 suites (`0xF050` to `0xF052`), so the feature waits for [their quest](/quest/m1/cfrg-hybrids.md) too: an adapter backs a feature whole or not at all.
- Extend `rind-openmls/tests` (interop and differential against openmls_rust_crypto) to the feature's ciphersuites.

## Waiting

- openmls/openmls: openmls_rust_crypto 0.7 is released stable (0.7.0-rc.1 is out; check `https://crates.io/crates/openmls_rust_crypto`), and rind-openmls moves to it.

## Required

- [MLKEM768-P256 and MLKEM1024-P384](/quest/m1/cfrg-hybrids.md) - the hybrid KEMs 0.7's feature also uses
