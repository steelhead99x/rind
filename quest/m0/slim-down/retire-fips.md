# [M] Archive and remove rind-fips, rind-acvp, and rind's FIPS glue

## Goal

The parked, unpublished FIPS 140-3 module (`rind-fips`, `rind-fips/module`), its ACVP harness (`rind-acvp`), `rind`'s `cfg(rind_fips)` / `cfg(rind_fips_break)` build glue, and all FIPS/ACVP fuzzing, CI, and Nix tooling are archived at an annotated git tag `archive/fips` (pointing to commit `9312ed2dc`, which preserves both the FIPS code and the `quest/m5/fips/` planning docs) and removed from `main`, with `just ci` and `quest check` passing cleanly.

Non-goals: removing NIST ACVP test vectors under `thirdparty/acvp` that `rind`'s own unit tests verify against.

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ tag `archive/fips` and delete `rind-fips`, `rind-acvp`, `rind`'s FIPS glue, FIPS fuzzing, and ACVP harness CI jobs from `main` until a consumer funds validation (rejected: keeping `rind-fips` and `rind-acvp` parked live on `main` where they add ~20k LOC and build/maintenance drag).

Steps:

- Before deleting any files, create and push an annotated git tag `archive/fips` at `9312ed2dc` (the last `main` commit before the slim-down plan deleted `quest/m5/fips/`, so the tag preserves both the full FIPS implementation and the lab/cost/IG planning docs; verify `rind-fips/` and `rind-acvp/` had no subsequent commits on `main`, and mention any later commit SHA in the tag message if one occurred): `git tag -a archive/fips 9312ed2dc -m "Archive parked rind-fips, rind-acvp, and quest/m5/fips planning docs before removal from main"` and push `refs/tags/archive/fips`.
- Remove `rind-fips/` (including `rind-fips/module/`) and `rind-acvp/`, and drop them from `Cargo.toml`'s workspace members (plus `Cargo.lock` refresh).
- Remove `rind/src/fips.rs`, `rind/src/fips_rng.rs`, and all `cfg(rind_fips)` / `cfg(rind_fips_break)` gates and `unexpected_cfgs` entries in `rind/` (keeping `rind`'s standard `mid::rng`, `high::hmac_drbg` for ECDSA hedged nonces, and `thirdparty/acvp` unit-test vectors).
- Remove `fuzz/fuzzer/fips.rs` and its `fuzz/Cargo.toml`, `.github/workflows/fuzz.yml`, `sh/fuzz-seed.sh`, and `sh/fuzz-replay.sh` entries.
- Remove the `acvp` jobs from `.github/workflows/build.yml` and `.github/workflows/x86-cpu.yml`, `admin/ctgrind`'s `fips` mode, `flake.nix`'s `acvptool` package/patch, both `acvptool` entries in `UPSTREAM.md` ("Intel SDE aborts Go's `acvptool`" and "acvptool sends ML-DSA's externalMu for the external interface"), and `rind-fips` / `rind-acvp` handling in `sh/dispatch.sh`, `sh/backends.sh`, `sh/select.sh`, `sh/select-jobs.sh`, `admin/structure`, `admin/audit-scope`, `admin/test-scope`, `admin/coverage`, `supply-chain/config.toml`, and `deny.toml`.
- Update docs (`README.md`, `AUDIT.md`, `AUDIT-SCOPE.md`, `TESTING.md`, `PLATFORMS.md`, `CONTRIBUTING.md`, `site/`). Note: `AGENTS.md` mentions `rind-fips` in two bullets; keep the rule-file edit explicit for maintainer sign-off per `quest context`.
- Verify with `just ci` and `quest check`.
