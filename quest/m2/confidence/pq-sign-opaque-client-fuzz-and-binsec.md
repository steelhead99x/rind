# [S] Close remaining fuzzing, BINSEC, and audit-doc confidence gaps

## Goal

Post-quantum signing (ML-DSA and SLH-DSA) and OPAQUE's client side (hostile server messages) have differential fuzz targets, aarch64 BINSEC covers AES-GCM and ML-DSA without timing out in scheduled runs, and `AUDIT.md` accurately reflects the landed differential fuzz targets (`spake2plus`, `frost`, `vrf`, `oprf`, `blind_rsa`).

## Plan

- **PQ signing fuzzing (`fuzz/fuzzer/keys.rs`)**: `fuzz/fuzzer/keys.rs:1192-1233` and `:1306-1317` already cross-sign ML-DSA (against `aws-lc-rs` and RustCrypto) and SLH-DSA (against RustCrypto), with SLH-DSA throttled by `RIND_FUZZ_SIGN_ONCE` (`sh/fuzz-replay.sh:47-55`) so SDE replay does not exhaust its time budget. Extend `keys.rs`'s existing ML-DSA and SLH-DSA signing checks to fuzzer-chosen messages and contexts instead of adding an unthrottled new target, keeping SLH-DSA signing gated by `RIND_FUZZ_SIGN_ONCE` or limited to the fast `f` parameter sets.
- **OPAQUE client fuzzing (`fuzz/fuzzer/opaque.rs`)**: `opaque.rs` currently fuzzes rind's server against an `opaque-ke` client configured with `Identity` stretching (`fuzz/fuzzer/opaque.rs:33`). Because `fuzz/fuzzer/opaque.rs` lives in a separate crate (`fuzz/Cargo.toml:98`) and rind's public OPAQUE client suites run 2 GiB Argon2id (`rind/src/high/opaque.rs:126`) before rejecting a corrupted KE2 MAC (`rind/src/high/opaque.rs:1089`), keep the cheap/no-stretch `Identity` suites from `rind/src/high/opaque/tests.rs:8` private inside `rind` and export a `#[cfg(fuzzing)]`-only harness entry point that exercises rind's OPAQUE client finish paths against an `opaque-ke` server (using `#[cfg(fuzzing)]`, which `cargo fuzz` and OSS-Fuzz set, and never behind a Cargo feature or shipped public suite, so no shipped build can disable Argon2id password hardening), while keeping hostile parser/validation checks on `RegistrationResponse`, `CredentialResponse`, and KE2.
- **aarch64 BINSEC timeouts (`AUDIT.md:341-344`)**: Investigate why BINSEC times out on aarch64 AES-GCM and ML-DSA in scheduled runs; split into smaller regions or stub already-verified s2n-bignum routines using s2n-bignum's `_SAFE` constant-time theorems as the `CONTRACTS` stub basis (or plan Lean leakage contracts first for any aws-lc/non-`_SAFE` assembly routines) so both paths finish in scheduled CI.
- **Refresh `AUDIT.md`**: Update lines 329-333, which still state that SPAKE2+ and FROST have no fuzz targets and that ECVRF, OPRF/VOPRF, and Blind RSA only self-compare, even though `fuzz/fuzzer/{spake2plus,frost,vrf,oprf,blind_rsa}.rs` already diff against `pakery-spake2plus`, Zcash's `frost-*`, `akd_core`/`vrf-rfc9381`, `voprf`, and `blind-rsa-signatures`.

## Related

- [OSS-Fuzz runs rind's fuzz targets continuously](/quest/m2/confidence/oss-fuzz.md) - runs the fuzz targets once wired into `fuzz/`
