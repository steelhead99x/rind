# [M] Expand adapter differential fuzzing and close primitive fuzz coverage gaps

## Goal

Add differential fuzz targets against upstream crates for the five published adapters currently absent from `fuzz/Cargo.toml`, and close concrete input-domain blind spots in `rind`'s existing primitive fuzz targets:

1. **Missing adapter differential fuzz targets (`fuzz/Cargo.toml`, `fuzz/fuzzer/`):**
   - `rind-aws-lc-rs` vs `aws-lc-rs`: `spki.rs`, `refused.rs`, `rsa/pss.rs`, `io/der.rs`, `aead/tls.rs`, `aead/nonce_sequence.rs`, and `cipher.rs` (`apply_ctr_wrapping`).
   - `rind-ring` vs `ring`: `der.rs` (`pkcs8_v1_only`, `ecdsa_pkcs8_public_key`, `ed25519_pkcs8`), `io/der.rs`, `rsa.rs`, and `signature.rs`.
   - `rind-rcgen` vs `rcgen` / `pem`: `pem.rs` and `KeyPair` DER/PEM loading (note `rind-rcgen` and `rcgen` are already in `fuzz/Cargo.toml`!).
   - `rind-object-store` vs `object_store` / `pem` and `rind-jsonwebtoken` vs `jsonwebtoken`: custom PEM and JWK/DER/SPKI parsers.
2. **Existing primitive fuzz target gaps (`fuzz/fuzzer/`):**
   - `fuzz/fuzzer/kem.rs`: remove the stale comment claiming decapsulation keys are never exported/imported and fuzz `DecapsulationKey::new` (expanded key validation), `from_seed`, and implicit-rejection agreement against oracles.
   - `fuzz/fuzzer/kx.rs`: fuzz arbitrary-length, compressed (33/49/67-byte), and hybrid peer encodings rather than fixed-size `[u8; 32/65/97/133]` arrays only.
   - `fuzz/fuzzer/sign.rs` & `fuzz/fuzzer/verify.rs`: add the six unfuzzed cross-hash fixed-width ECDSA algorithms (`P256_SHA{384,512}_FIXED`, `P384_SHA{256,512}_FIXED`, `P521_SHA{256,384}_FIXED`), non-empty ML-DSA `Context` values + streaming `Verifier`, and `ecdsa::PublicKey::verify_digest`.
   - `fuzz/fuzzer/oaep.rs`: fuzz RSA-3072/4096 keys and `EncryptingKey::encrypt` round-trips rather than only decrypting with a hardcoded 2048-bit key.
   - `fuzz/fuzzer/hpke.rs`: fuzz cross-KDF DHKEM suites (e.g., X25519 + HKDF-SHA512), DHKEM `Exporter`, and multi-message nonce sequences.

Wire all new targets into `admin/test-scope.toml` and `.github/workflows/fuzz.yml` (keeping weekly fuzz runtime bounded).

Non-goals: running OSS-Fuzz (tracked externally in `docs/audit/overview.md`), changing adapter public APIs, or adding a shared adapter crate.

## Plan

Decided 2026-12-31 (Orchestrator, `/quest-plan` bug-hunt audit): ✅ add differential fuzz targets for the five unfuzzed adapters and close the primitive fuzzer blind spots in `m4` (behind `m0` bug fixes and `m1`/`m2` verification work) so parity divergences and parser edge cases are caught mechanically going forward (rejected: leaving five adapters with hand-written PEM/DER parsers unfuzzed; creating a shared adapter helper crate).

Implementation steps:

1. **Add differential adapter fuzz targets:**
   - Add concise differential fuzz targets in `fuzz/fuzzer/` comparing `rind-aws-lc-rs` against `aws-lc-rs`, `rind-ring` against `ring`, `rind-rcgen` against `rcgen`, `rind-object-store` against `object_store` (or its PEM/PKCS#8 parser), and `rind-jsonwebtoken` against `jsonwebtoken`, respecting each adapter README's documented intentional differences.
   - Register the new binaries in `fuzz/Cargo.toml`, `admin/test-scope.toml`, and `.github/workflows/fuzz.yml` (and update `docs/audit/overview.md` to list all fuzzed adapters).
2. **Close primitive fuzz target gaps:**
   - Update `fuzz/fuzzer/{kem,kx,sign,verify,oaep,hpke}.rs` for every gap listed in Goal §2 (keeping existing seed/corpus decoding backward-compatible where practical, matching `kem.rs`'s convention).
3. **Verify:**
   - Build all fuzz targets (`cargo fuzz build`) and run short bounded smoke fuzzing (`-max_total_time=10`) + corpus replay on every added and modified target; confirm `admin/test-scope`, `sh/test_nightly.py`, and `just ci` pass.

## Hosts

- linux - builds and runs `cargo fuzz` targets under libFuzzer/ASan
