# [S] HMAC-DRBG keys through VG's AVX-512 init with avx512fp16, and the saved CPU scans carry the feature

## Goal

`high::hmac_drbg::HmacDrbg` (RFC 6979 nonces for P-384 and P-521 ECDSA, and the FIPS DRBG) re-keys HMAC through `HmacKey::<H>::new`, so on CPUs with `avx512fp16` it keeps the two-compression key setup that `high::hmac::key_sha{384,512}` replaced for `hmac::Key`, `hkdf`, and `pbkdf2`. It keys through the same routine, and the checked-in CPU scans and the `x86-cpu` models describe `avx512fp16`.

## Plan

Decided 2026-12-02 (maintainer, /quest-run): ✅ keep this follow-up.

- Route `HmacDrbg`'s five `HmacKey::<H>::new` calls through `HmacHash::key` (or lift the hook onto `Hash` as a default `hmac_states`, which would also drop `hmac_hash!`'s `$key` parameter and the duplicated `key_sha384`/`key_sha512`), keeping `HmacKey::new` and its Lean proofs unchanged. Check `rind/src/high/hmac_drbg.rs`'s proofs, if any, and measure `p384-ecdsa-sign` on an `avx512fp16` runner with a dispatched `bench` run.
- Refresh `admin/x86-cpus/*.json` and `COMPATIBILITY.md` with `admin/x86-cpu sde-scan` and `markdown-table`, so every scan carries `avx512fp16` (`admin/bench-report`'s `proof_for` needs it to pick the `benchmarks/verified.toml` row that requires it), and add an `("Ice Lake server", "icx", _AVX512 + ["MCDT"])` model so one run still covers the AVX-512 paths without FP16 that Granite Rapids stood in for before. The dev shell's SDE sandbox needs a host where `bwrap` works, so run these through `x86-cpu.yml`.
