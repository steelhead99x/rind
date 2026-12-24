# Reorganize repository layout, tooling, docs, and metadata

## Goal

After every child quest merges, verify the reorganized repository layout end-to-end: root holds only standard files (`README.md`, `AGENTS.md`, `CONTRIBUTING.md`, `SECURITY.md`, `LICENSE`, `REVIEW.md`, a short `MIGRATE.md` pointer for published migration prompts, and build/config manifests) and domain directories (`rind/`, `rind-low/` if extracted, `fuzz/`, `adapters/`, `tools/`, `docs/`, `proofs/`, `thirdparty/`, `benchmarks/`, `site/`, `quest/`, `supply-chain/`, plus `admin/{logo.png,wordmark*.svg}` for published package image URLs and `sh/fuzz-seed.sh` shim for OSS-Fuzz), no orphaned references to moved paths remain, and `just ci --all`, `quest check`, `site/` link checks, and tool test suites pass cleanly.

Non-goals: changing any published crate name or public API, moving `fuzz/` out of root (where `cargo-fuzz` and OSS-Fuzz expect it), splitting `flake.nix` or the Bash/Python script monoliths (deferred unless concrete pain remains after `m0/quest-task-cache` and the moves land), duplicating [m0/dev-speed](/quest/m4/dev-speed/README.md) or quest-task-cache, or normalizing `rind/src/`'s internal `high/` facade layering (avoiding Aeneas/Charon path churn).

## Plan

Closing verification steps once all children land:

- Grep the repository (code, scripts, workflows, `.github/CODEOWNERS`, `flake.nix`, docs, `site/inputs.txt`, `.claude/`, `quest/`) for stale references to moved `sh/` paths (everything except the `sh/fuzz-seed.sh` OSS-Fuzz shim), moved `admin/` paths (everything except `admin/{logo.png,wordmark*.svg}`), `patch/fixture`, `benchmarks/verified.toml`, `proofs/Foundations/`, `HUMAN_REVIEWED_FOUNDATIONS`, and moved root `.md` or crate paths, fixing any leftovers.
- Update `CONTRIBUTING.md`, `AGENTS.md`, and `docs/architecture.md` so their directory maps accurately match the final tree (and resolve `CONTRIBUTING.md:8`'s stale pointer to nested instructions by either removing it or documenting actual `.claude/rules/` files).
- Run `just ci --all`, `quest check`, `tools/prove/ledger check`, and tool test suites (confirming `.github/CODEOWNERS` still protects every moved trust-boundary path), recording the final root-directory layout summary in the closing PR.
