# [XS] fuzz::hpke covers HPKE's post-quantum KEMs

## Goal

`fuzz::hpke` differentially fuzzes HPKE's post-quantum KEMs (`ML_KEM_512`, `ML_KEM_768`, `ML_KEM_1024`, `MLKEM768_X25519`, `MLKEM768_P256`, and `MLKEM1024_P384`) against `hpke-rs`'s `HpkeLibcrux` backend alongside the 12 DHKEM suites, and `TESTING.md` reflects full HPKE fuzz coverage.

Non-goals: changing `rind::hpke`'s implementation or adding new fuzz targets outside `fuzz::hpke`.

## Plan

- `fuzz/fuzzer/hpke.rs:21-54` currently covers only the 12 DHKEM suites, leaving the PQ KEMs shipped in [kixel-ai/rind#1442](https://github.com/kixel-ai/rind/pull/1442) unfuzzed at the HPKE wire boundary.
- Enable both `"draft-ietf-hpke-pq"` and `"libcrux"` features on `fuzz/Cargo.toml:75`'s existing `hpke-rs = "0.8"` dependency (matching `rind/Cargo.toml:127`, already in `Cargo.lock`; without `"draft-ietf-hpke-pq"`, `HpkeLibcrux` returns `UnknownKemAlgorithm` for `ML_KEM_512`/`768`/`1024` and the two NIST hybrids) and mirror `rind/tests/crosschecks_protocols.rs:7-150` (`hpke::matches_hpke_rs` using `HpkeLibcrux` for `MlKem512`/`MlKem768`/`MlKem1024`/`XWingDraft06`/`MlKem768P256`/`MlKem1024P384`) inside `fuzz/fuzzer/hpke.rs` (note the issue body's `hpke_pq::matches_rust_hpke` name is stale).
- Exercise Base-mode setup, seal/open, export, and hostile malformed `enc`/peer-key/ciphertext/AAD inputs across all PQ KEMs; keep per-iteration cost bounded so corpus replay stays fast on armv7 and SDE.
- Update `TESTING.md:287` to drop the `"the DHKEMs only"` qualifier.

## Closes

- [#1577](https://github.com/kixel-ai/rind/issues/1577)
