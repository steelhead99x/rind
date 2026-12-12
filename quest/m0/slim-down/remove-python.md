# [M] Remove rind-python (pyrind and pyrind-cryptography)

## Goal

`rind-python` (including `rind-python/cryptography`) and all Python wheel/sdist/PyPI CI, release, fuzzing, script, and Nix packaging infrastructure are completely removed from the repository, with `just ci` and `quest check` passing cleanly.

Non-goals: removing Python itself from Nix devShells where `admin/` scripts still use `python3`, or archiving the published PyPI projects and publishing the no-fix security advisory for `pyrind-cryptography`'s cipher input validation bugs (handled by [deprecate-registries](/quest/m0/slim-down/deprecate-registries.md)).

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ remove `rind-python`, `pyrind`, and `pyrind-cryptography` along with the other non-Rust bindings (rejected: keeping `pyrind` or fixing `pyrind-cryptography`'s cipher input validation in-tree; the unpatched published versions receive a "no patched version" security advisory in [deprecate-registries](/quest/m0/slim-down/deprecate-registries.md)).

Delete and clean up every `rind-python` / `pyrind` touchpoint:

- Remove `rind-python/` and its workspace member entry in `Cargo.toml` (plus `Cargo.lock` refresh, which also drops `pyo3`).
- Remove `.github/workflows/python.yml`, the `pyrind-wheels`, `pyrind-publish`, `pyrind-cryptography-build`, and `pyrind-cryptography-publish` jobs from `.github/workflows/release.yml`, and the `[[package]] name = "rind-python"` block from `.release-plz.toml`.
- Remove `sh/python.sh`, `sh/pypi-unpublished.sh`, and all `python` / `pyrind` module and alert entries in `sh/dispatch.sh`, `sh/alert.sh`, `.github/workflows/alert.yml`, `sh/release-check.sh`, `sh/select.sh`, `sh/select-jobs.sh`, and `flake.nix` (`maturin` and Python wheel tooling, while preserving `python3` where `admin/` tools need it).
- Remove `fuzz/fuzzer/python.rs` and `fuzz/fuzzer/python.py`, their `fuzz/Cargo.toml` entries, and references in `.github/workflows/fuzz.yml`, `sh/fuzz-seed.sh`, `sh/fuzz-replay.sh`, and `admin/ctgrind`.
- Remove `rind-python` / `pyrind` entries in `supply-chain/config.toml`, `deny.toml`, `admin/structure`, `admin/audit-scope`, `admin/test-scope`, `admin/coverage`, `README.md`, `MIGRATING.md`, `TESTING.md`, `AUDIT-SCOPE.md`, `CONTRIBUTING.md`, `SECURITY.md`, `UPSTREAM.md`, `rind/Cargo.toml` comment on `pyrind`'s sdist, and `site/`.
- Verify with `just ci` and `quest check`.

## Required

- [Mark sunsetted packages deprecated on pub.dev, PyPI, crates.io, and GitHub Releases, and publish no-fix advisories](/quest/m0/slim-down/deprecate-registries.md) - publishes the final PyPI deprecation metadata through `release.yml` trusted publishing and archives the PyPI projects before `python.yml` and `release.yml`'s PyPI jobs are deleted
