# [L] Extract rind/src/low into a single internal rind-low crate

## Goal

After re-measuring `rind --lib` compile time and peak RSS once the five non-split quests land, extract `rind/src/low/` whole into a single internal published crate `rind-low` (keeping today's `build.rs` backend/ARMv7 selection, `unsafe` confinement, and `admin/structure` layer boundary intact), so edits to pure-Rust `mid/` and `high/` code never re-parse, re-macro-expand, or re-assemble ~350k LOC of platform assembly and tables, with zero performance regression against `aws-lc-rs` and zero loss of Lean/HOL Light proofs.

Non-goals: splitting `rind-low` into four crates (`rind-core` + 3 `rind-asm-*`), splitting `mid`/`high` into five family crates (deferred unless re-measurement after `rind-low` still misses the ~2-3s target), changing any emitted assembly bytes, allowing `unsafe` in `rind`'s `mid`/`high` layers, or changing `rind`'s public API.

## Plan

Settled 2026-12-10 (maintainer, `/quest-plan` review): ✅ adopt the tiebreaker's simpler split: land the cheaper quests first, re-measure `rind --lib`, and extract ONE `rind-low` crate instead of four (`rind-core` + 3 `rind-asm-*`) while using family-to-adapter selection (`[adapters]` in `admin/test-scope.toml`, since replaced by `admin/test-scope adapters`, which derives each crate's families from its imports) instead of five family crates (rejected: splitting into 9 published crates up front without re-measuring).

Measured baseline (2026-12-10):
- `low/x86_64` (350,057 LOC), `low/aarch64` (188,518 LOC), `low/arm` (3,013 LOC), `low/generic` (14,946 LOC), and `low/portable` (1,898 LOC) make up **83% of `rind/src/`**.
- `rind --lib` currently spends **5.62s wall / 13.02s CPU / 1.10 GiB peak RSS** on every edit to `mid/` or `high/`.
- The `vg_*_table.rs` byte-string tables (~143k lines, 5.4 MB) are not part of that cost: a crate holding only x86_64's copy compiles in ~20-50 ms and ~5 MB RSS, `include_bytes!` moved `rind --lib` peak RSS under 1% (its CPU delta was within a loaded host's noise), and `rustfmt` skips them via `#[rustfmt::skip] mod` (re-measured 2026-12-10 in [#1771](https://github.com/kixel-ai/rind/pull/1771)). `-Z time-passes` reports `macro_expand_crate`'s +457 MB (MB as rustc prints it), which comes from the rest of `low`.

Implementation guidance:
1. **Re-measure first (gate):** after all five required non-split quests land, measure `rind --lib` incremental edit wall time, CPU time, and peak RSS (`clippy-driver`, `test-fast`). Record the baseline in the PR; if `rind --lib` is already <= ~2s / <= ~0.4 GiB without splitting, report the numbers and confirm with the maintainer whether to skip (if skipped, delete [publish-internal-crates](/quest/m0/dev-speed/publish-internal-crates.md) via `quest rm` in the same closing PR so no orphaned publish wait remains).
2. **Single `rind-low` crate boundary (`no_std` + `alloc`, matching `rind`'s `rust-version`):**
   - Move `rind/src/low/` into `rind-low`, keeping **every** item on `rind`'s public API (`Error`, `KeyRejected`, and `rind::cpu::{Dit, has_aes_hardware}`) defined in `rind` so `cargo semver-checks -p rind` and release-plz continue checking the entire public API and no cycle arises from `KeyFormatError::Asn1` or `Dit`'s doctests. Give `rind-low` a tiny `#[doc(hidden)]` internal error enum (`LowError { WrongLength, OutOfMemory }`) that `rind` maps via `From`, define `rind::cpu::{Dit, has_aes_hardware}` in `rind` as thin wrappers over hidden `rind-low` helpers, and relocate any `low/` unit tests that call `mid`/`high` or `crate::test` helpers into `rind` or `rind-tests`.
   - Keep backend selection identical across both crates **without** declaring `links` (a `links` key prevents Cargo from coexisting two breaking `rind` versions in one lockfile): factor the pure-Rust backend-selection logic (including `armv7_or_later()`, `rind_backend`, `rind_limb`, `rind_std`, `rind_sha256_iram`, `rind_poly1305_32`, `rind_mul16*`) into one shared file packaged with both `rind-low` and `rind` (with a CI check enforcing byte-identical copies if copied at package time), so both `build.rs` scripts read the same `TARGET` and `CARGO_CFG_*` inputs and emit the exact same cfgs on every target (including ARMv6 `arm-unknown-linux-gnueabihf`, ARMv5TE, and `--cfg rind_portable`), preserving `AGENTS.md`'s one-backend-per-target rule, `rind`'s 238 cfg uses, and multi-version Cargo coexistence.
   - Keep `CURVE_GENERATOR_PRECOMP` (`mid/p256/precomp.rs`) as a Rust `u64` literal in a non-opaque `rind-low` module (re-exported into `rind::mid::p256::precomp`) so `vg_p256_mul_base_adx.rs` links it with zero circular crate dependency, `admin/structure` drops its sole layer-violation exception, and Lean's `proofs/Rind/X86_64/P256Table.lean` keeps proving `tabulated` via `decide +kernel`.
   - Keep `zeroise_value` / `Zeroable` sound across the `rind-low` -> `rind` boundary without introducing `unsafe` into `rind` (`#![deny(unsafe_code)]`): expose a sealed or representation-checked zeroing API/macro from `rind-low` rather than exporting the safe crate-private `Zeroable` marker unchanged.
   - Annotate hot cross-crate low-level helpers with `#[inline]` where needed so downstream builds (which default to `lto = false`) lose no inlining across the `rind-low` -> `rind` boundary.
3. **Version policy and repo-wide path/package audit:**
   - **Lockstep exact-pinned internal crate contract:** mark `rind-low`'s public items `#[doc(hidden)]`, version `rind-low` in lockstep with `rind`, exact-pin `rind-low = { version = "=X.Y.Z", path = "../rind-low" }` in `rind/Cargo.toml` (so `cargo update` can never pair an older `rind` with a newer `rind-low`), and explicitly exempt `rind-low` from `sh/adapter-versions.sh` and `sh/semver.sh` (it is an internal crate, not an upstream adapter, so internal helper refactors never require `(rind-low)!` marks or hand-bumped versions). Update `.release-plz.toml` to release `rind-low` alongside `rind`.
   - **Charon / Lean (`admin/prove lean`):** keep extracting Rust dispatch wrappers inside `rind-low` (such as `sha256_mux::sha256_compress_blocks` unfolded by `proofs/Rind/X86_64/ShaBlocks.lean`); limit Charon opacity strictly to `extern` / `naked_asm!` machine-code leaves, never marking all of `rind-low` opaque.
   - **Repo-wide `rind/src/low`, `low::`, and `-p rind` audit:** grep the entire repository for `rind/src/low`, `low::`, and `-p rind` and update every script, workflow, and check so no test lane or backend-scoping rule silently drops `rind-low` (specifically covering `sh/qemu.sh`, `sh/armv7.sh`, `sh/portable.sh`, `sh/miri.sh`, `sh/wasm.sh`, `sh/select.sh`, `admin/test-scope`, `admin/coverage`, `admin/ctgrind`, `admin/prove bytes`, `admin/vg-bytes`, `admin/apple-bytes`, `admin/ct-vartime`, `admin/structure`, `admin/audit`, `admin/scan-license`, `admin/upstream-licenses.toml`, `rind-fips/build.rs`, `cargo vet` / `cargo deny`, `.github/workflows/build.yml`, and `.github/workflows/sanitizers.yml`).
4. **Validation:**
   - Run `just check`, `just ci`, `just portable`, `admin/structure`, `admin/prove bytes`, `admin/prove lean`, `admin/ct-vartime`, and the `android` job's `arm-linux-androideabi` leg. Step 2's byte-identical-copy check keeps the ARM version cfgs identical; `admin/ct-vartime`, the only lane that compiles ARMv6 `arm-unknown-linux-gnueabihf`, checks it still builds, and `arm-linux-androideabi` runs ARMv5TE's tests.
   - Verify per-lane test counts (`qemu`, `armv7`, `portable`, `ctgrind`, `miri`, `sanitizers`) do not drop.
   - Run paired `nix run .#swole -- bench main` against `aws-lc-rs` on hot primitives (AES-GCM, ChaCha20-Poly1305, SHA-2, P-256, X25519, ML-KEM, RSA) to verify no cross-crate inlining regression (per `AGENTS.md`).
   - Record before/after `rind --lib` incremental edit wall time, CPU time, peak RSS, and benchmark deltas in the PR body.

## Required

- [Extract rind tests and heavy differential oracles into unpublished crates](/quest/m0/dev-speed/extract-rind-tests-and-oracles.md) - removes heavy dev-deps and `--lib --test` blowup before splitting `low`

## Related

- [Publish rind-low on crates.io](/quest/m0/dev-speed/publish-internal-crates.md) - one-time manual crates.io creation immediately after this lands
