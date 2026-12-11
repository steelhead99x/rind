# [M] Derive crate/target/tier lists from metadata and deduplicate CI workflows

## Goal

Replace duplicated crate, target, portable-`RUSTFLAGS`, and CPU-tier lists across scripts, `flake.nix`, and `.github/workflows/` with metadata-driven single sources of truth (fixing `sh/portable.sh`'s missing `rind-aws-lc-rs` and `rind-str0m` drift, covering `admin/coverage`'s copy as well, sorting `Cargo.toml` workspace members, and adding missing `audit-as-crates-io = false` entries for RustCrypto adapters in `supply-chain/config.toml`), and extract repeated GitHub Actions setup steps into reusable composite actions without altering what any workflow job runs or invalidating proof cache keys.

Non-goals: moving workspace crates or scripts to new directories, modifying `.github/workflows/prove.yml` (whose edits stay consolidated in [unify-tools-and-thirdparty](/quest/m2/repo-layout/unify-tools-and-thirdparty.md) so HOL Light and Lean cache keys invalidate only once), changing what any test or CI job checks (including keeping `site-deploy.yml` build-only and preserving `build.yml`'s per-host Dart test split), or duplicating [derive-adapter-families](/quest/m0/dev-speed/derive-adapter-families.md).

## Plan

Settled 2026-12-11 (maintainer, `/quest-plan`): ✅ run metadata and CI deduplication immediately without gating on `m0/dev-speed` (rejected: blocking zero-move cleanups on `dev-speed`).

Implementation guidance:

1. **Workspace crate metadata (`[package.metadata.rind]`):**
   - Extend the existing `package.metadata.rind.upstream` convention with explicit role/capability flags (`role = "core" | "adapter" | "binding" | "fips" | "internal"`, `nostd = true`, `wasm = true`, `prebuilt = true`, `adapter-api = ...`) across workspace manifests.
   - Add one `cargo metadata` query helper and replace all 13 copy-pasted `-p` crate lists across `sh/armv7.sh`, `sh/qemu.sh`, `sh/portable.sh` (fixing its 14-crate drift that omits `rind-aws-lc-rs` and `rind-str0m`), `admin/coverage`, and `.github/workflows/build.yml`, as well as hardcoded adapter regex lists in `sh/dispatch.sh` (`wasm`, `nostd`, `adapters`), `admin/prebuilt-deps`, and `admin/scan-license`.
   - Sort `Cargo.toml` workspace `members` and add `audit-as-crates-io = false` for `rind-aead`, `rind-digest`, `rind-kem`, and `rind-signature` in `supply-chain/config.toml` to match all other published adapters.
2. **Centralize shared flags, targets, and CPU tiers:**
   - Define portable `RUSTFLAGS` (`--cfg rind_portable --cfg curve25519_dalek_backend="serial"`, currently repeated in 8 files) in one shared helper sourced/read by scripts and workflows.
   - Define CPU feature denial tiers once (currently defined separately in `sh/cpu-tiers.sh`, `sh/fuzz-replay.sh`, `.github/workflows/ctgrind.yml`, and `.github/workflows/bench.yml`).
   - Store the `ct-vartime` target list in one manifest read by `admin/ct-vartime`, `sh/dispatch.sh`, and `flake.nix` (`devShells.ct-vartime` only — verify `devShells.<sys>.{hol-light,prove}.drvPath` stays unchanged).
3. **Deduplicate `.github/workflows/` via composite actions:**
   - Extract composite actions under `.github/actions/` for SDE AppArmor sysctl across the 4 non-proof workflows (`coverage.yml`, `ctgrind.yml`, `fuzz.yml`, `x86-cpu.yml` — **leave `.github/workflows/prove.yml`'s 1-line AppArmor step inline** so `admin/prove:820`'s `result_files` hash stays intact and no extra proof rerun or unhashed action drift occurs), `cargo-zigbuild` venv setup (`dart-libraries.yml`, `openssl-libraries.yml`), `armhf` cross-apt setup (`bench.yml`, `ctgrind.yml`, `fuzz.yml`), and pinned `cargo-nextest` install (6 occurrences across `build.yml`, `ctgrind.yml`, `sanitizers.yml`).
   - Keep `site-deploy.yml` strictly build-only (if sharing with `sh/site.sh`, expose a `build` subcommand rather than running unit/browser tests on release-triggered deploys).
   - Preserve `build.yml`'s per-host Dart test split (FFI package tests on all hosts; `rind_cryptography` and its upstream suite only on Ubuntu, without adding `dart format`/`analyze` to every matrix OS).
   - Remove the stale `.github/actions/just/` pattern in `sh/dispatch.sh:240`.
4. **Validation:** run `just check`, `just ci`, `sh/test-dispatch.sh`, `sh/pins.sh`, `actionlint`, `cargo vet --locked`, confirm `.github/workflows/prove.yml` and `devShells.<sys>.{hol-light,prove}.drvPath` are untouched, and verify `sh/portable.sh` and `admin/coverage` resolve all published adapters including `rind-aws-lc-rs` and `rind-str0m`.
