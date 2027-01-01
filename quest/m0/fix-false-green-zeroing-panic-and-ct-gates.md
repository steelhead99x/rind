# [M] Close false-green holes in zeroing tests, panic-lints, and constant-time gates

## Goal

Fix confirmed false-green bugs and blind spots in `rind`'s automated zeroing, panic-lint, and constant-time gates, proving every closed hole with a negative test (`AGENTS.md`):

1. **Zeroing tests:** done. Every check in `rind-tests/tests/zeroing.rs` covers the heap, and refuses an inline value that is zero before its drop.
2. **Panic lints (`admin/panic-lints`):** done.
3. **Constant-time gate holes (`admin/constant_time.py`, `admin/check-vg-traces`, `benchmarks/constant-time.toml`, `admin/ct-binsec`, `admin/ct-sde`, `rind/src/mid/vartime_instances.rs`, `admin/ctgrind.supp`):**
   - **Portable-only tests credited on hot tiers:** `X-Wing` (`rind/src/mid/xwing.rs:300`) and `HMAC-DRBG` (`rind/src/high/hmac_drbg.rs:367`) map to `ct_qemu_*` functions gated by `#[cfg(rind_backend = "portable")]`, yet `admin/check-vg-traces` ignores `#[cfg(...)]` and `benchmarks/constant-time.toml:62-79` cites `"X-Wing"` on `x86_64` and `aarch64`. Make `check-vg-traces` `cfg`-aware and add hot-tier BINSEC/SDE/QEMU harnesses for `X-Wing` and `HMAC-DRBG`.
   - **Raw substring `"Key encodings"` marker (`admin/constant_time.py:72, 286-292`):** Replace `"low::ct::secret_slice("` with real verified CT test functions covering PKCS#8, SEC1, and PKCS#1 across RSA, ECDSA, ECDH, Ed25519, X25519, and ML-DSA, and strip comments/strings before checking markers.
   - **Missing `cpu` filters in `benchmarks/constant-time.toml:118-145`:** Add explicit `cpu` filters on `aarch64` `aes*-gcm/*` and `quic-header-protection/aes*` so non-crypto-extension AArch64 hosts are classified under `VpaesCt.lean`/`GhashNeonCt.lean` instead of PMULL/AES-CE proofs.
   - **`admin/ct-binsec` (`admin/ct-binsec:548-552, 751-790`, `rind/src/test/binsec.rs:509-524`):** Guard `len == 0` underflow in `rind_ct_binsec_secret`, check public pointer on `free` and operand address on `ldmxcsr`, fail loud on `rust_begin_unwind` instead of silently halting (`halt at {panic:#x}`), and add an invalid-ciphertext RSA-OAEP BINSEC harness (exercising the `Err(Error::DecryptFailed)` path currently skipped because concrete declassification replays `bad == 0` from the valid-ciphertext run) plus `KeyPair::from_pkcs8` and `AesGcm` `Sealer` harnesses.
   - **`admin/ct-sde:193-204`:** Check child exit status and stream completeness on planted-leak tests so a crash/panic on one seed cannot false-green as a detected leak (matching `admin/ct-qemu:143-153`).
   - **`rind/src/mid/vartime_instances.rs` & `admin/ct-vartime` & `admin/ctgrind.supp`:** Instantiate missing generic public types in `vartime_instances.rs` (`AesCtr<Aes256, 32>`, `aead::Key`, `aead::Sealer`, `aead::gcm::Key`, `aead::quic::HeaderProtectionKey`, `kem::*`, `ml_dsa::*`), extend MCDT scanning to `x86_64+portable` and `i686` (or mechanically verify `Entry` coverage), and scope `rind-rcgen-pem-whitespace-strip` in `admin/ctgrind.supp:88-93` to `*10rind_rcgen3pem*`.

Non-goals: loosening any check, requiring public ML-DSA verification caches to be wiped on drop, rewriting `admin/ct-vartime`'s Thumb-1 analyzer or consolidating `admin/`'s parsers (owned by [prune-admin-tooling](/quest/m0/scope-diet/prune-admin-tooling.md)), or fixing `prove-bytes`/`win64-stack`/`apple-bytes` (split into [harden-prove-bytes-win64-stack-and-apple-bytes](/quest/m0/harden-prove-bytes-win64-stack-and-apple-bytes.md)).

## Plan

Decided 2026-12-31 (Orchestrator, `/quest-plan` bug-hunt audit): ✅ keep these false-green zeroing, `panic-lints`, and CT-gate fixes in `m0` and require a negative test for every closed bypass (`AGENTS.md`), preserving `zeroing.rs`'s `HEAP` gate for `ml_dsa`'s public cache while wrapping every secret-holding caller in `check_heap_wiped`, and splitting out `prove-bytes`/`win64-stack`/`apple-bytes` into a sibling `[S]` quest so both stay `[S]`–`[M]` and land in parallel (rejected: dropping the `HEAP` gate and breaking `ml_dsa`'s public-expansion check; cramming all verification-script fixes into one `[L]` quest).

Implementation steps:

1. Zeroing tests: done.
2. **Finish `admin/panic-lints`:** done.
3. **Close CT-gate holes and add negative tests:**
   - Update `admin/constant_time.py`, `admin/check-vg-traces`, `benchmarks/constant-time.toml`, `admin/ct-binsec`, `rind/src/test/binsec.rs`, `admin/ct-sde`, `rind/src/mid/vartime_instances.rs`, `admin/ct-vartime`, and `admin/ctgrind.supp` for every item in Goal §3.
   - Add negative tests in `admin/ct-sde-test`, `admin/ct-vartime-test`, and `admin/audit-test` / `check-vg-traces` verifying each hole now fails loud (e.g., planted crash in `ct-sde`, portable-only CT test cited on `x86_64`, raw-substring marker, `len == 0` in `ct-binsec`).
   - If any newly tightened CT check uncovers a real constant-time leak in shipped code, stop and follow `SECURITY.md` before disclosing it publicly.
4. **Verify:**
   - Run `cargo nextest run -p rind-tests --test zeroing --test heap_scratch`, `admin/panic-lints`, `sh/dispatch.sh task vg-traces`, `sh/subshell.sh ct-vartime -- admin/ct-vartime`, `sh/subshell.sh binsec -- admin/ct-binsec` on new/changed harnesses, `admin/ct-sde-test`, `admin/ctgrind`, and `just ci`.

## Hosts

- linux - runs `ct-binsec`, `ct-vartime`, `ct-sde`, `ctgrind`, and `just ci`

## Related

- [Harden prove-bytes clobber checks, win64-stack tracking, and apple-bytes coverage](/quest/m0/harden-prove-bytes-win64-stack-and-apple-bytes.md) - sibling verification-gate hardening quest
- [Panic freedom](/proofs/docs/panic-freedom.md#panic-freedom) - `admin/panic-guard`, which checks `#[expect]` sites against the Lean proofs
- [Consolidate and shrink the 118k-LOC admin/ verification tooling tree](/quest/m0/scope-diet/prune-admin-tooling.md) - later consolidation of duplicated `admin/` Rust parsers
