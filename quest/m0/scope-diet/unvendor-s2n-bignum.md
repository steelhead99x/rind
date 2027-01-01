# [M] Un-vendor thirdparty/s2n-bignum into admin/upstream plus a minimal patch overlay

## Goal

Remove the vendored 3.03M-LOC / 2,516-file / 148 MB `thirdparty/s2n-bignum/` upstream mirror from git and materialize it on demand via `admin/upstream s2n-bignum` plus a minimal committed patch/overlay directory (`thirdparty/s2n-bignum/RIND.md` and only the ~15 local diffs listed under `## Changed files`), while keeping offline PR metadata checks (`admin/audit`, `admin/ledger`, `admin/lean_dependencies.py`) zero-fetch and preserving every HOL Light, `prove-bytes`, `cosim`, and `admin/regenerate` soundness guarantee.

Non-goals: adding new local edits to `s2n-bignum` (`AGENTS.md` forbids expanding the fork), changing `s2n-bignum`'s pinned base commit (`8426974d`), weakening `admin/regenerate`'s drift verification or `admin/s2n_fork.py`'s forked-file provenance tracking, or duplicating revert-s2n-mldsa-rej-uniform-fork or prune-post-armv7-leftovers.

## Plan

Decided 2026-12-30 (maintainer, `/quest-plan` 24h PR audit): ✅ un-vendor `thirdparty/s2n-bignum/` into `admin/upstream` + a minimal committed patch/overlay applied reproducibly into `.tmp/upstream/` (rejected: keeping the full 3.03M-LOC / 148 MB upstream tree vendored in git). Why: [PR #3170](https://github.com/kixel-ai/rind/pull/3170) added `+684k` net LOC of upstream `s2n-bignum` (mostly unused standard-domain P-384 `.S`/`.ml` files), making `thirdparty/s2n-bignum/` 20× larger than `rind`'s ~150k LOC of hand-written Rust. Cargo never reads `thirdparty/s2n-bignum/`; only `admin/` importers and proof tools do—the same scripts that already fetch `aws-lc`, `hacl-star`, `fiat-crypto`, `sail-arm`, and `mlkem-native` via `admin/upstream`.

Implementation steps:

1. **Replace the vendored tree with a minimal committed overlay + reproducible materializer:**
   - Keep `thirdparty/s2n-bignum/RIND.md` (with `Base:` and `## Changed files`) and store only rind's local diffs under `thirdparty/s2n-bignum/` (either exact changed-file overlays for added/modified files matching `RIND.md`'s bullets, or clean unified patches applied onto upstream `Base:`; choose the simpler representation that makes `admin/regenerate` fail loud on any unlisted or stale diff).
   - Extend `admin/upstream` (or a small helper invoked by it, e.g., `admin/upstream s2n-bignum --fork` or automatic overlay materialization into `.tmp/upstream/s2n-bignum-fork` keyed by `Base:` + overlay content hash) to fetch unmodified upstream `awslabs/s2n-bignum` at `Base:` into the shared cache and materialize a read-only patched working tree in `.tmp/upstream/s2n-bignum-fork` (never mutating the shared unmodified upstream cache entry).
   - Verify fail-closed invariants: if a patch/overlay file is not listed in `thirdparty/s2n-bignum/RIND.md`, or a listed file is identical to upstream or missing, materialization and `admin/regenerate` fail loudly.
2. **Update every `admin/`, `proofs/`, workflow, and `quest.toml` consumer:**
   - Audit every reference to `thirdparty/s2n-bignum` across `admin/hol-axioms`, `admin/bench-report`, `admin/parse-asm/driver.*.py`, `admin/prove_lib/{bytes,cosim,hol,hol_batch,keys,tables}.py`, `admin/regenerate`, `admin/prove-bytes-test`, `admin/prove-fork-dependents-test`, `proofs/hol-light/x86_64/*.ml`, `.github/workflows/prove.yml`, and `quest.toml`:
     - Offline PR checks (`admin/audit`, `admin/ledger`, `admin/lean_dependencies.py`, `admin/lean-modules`, `admin/s2n_fork.py`) continue reading only the tiny committed `thirdparty/s2n-bignum/RIND.md` (and overlay files) with **zero network access**.
     - Online/proof runners (`admin/parse-asm`, `admin/prove bytes`, `admin/prove hol-light`, `admin/prove cosim`, `admin/regenerate`, `admin/hol-axioms`) materialize `.tmp/upstream/s2n-bignum-fork` via `admin/upstream` and read assembly/HOL Light files from there.
     - Keep `admin/prove_lib/keys.py`'s cache keys hashing `thirdparty/s2n-bignum` (now tiny: `RIND.md` + local diffs) so any base bump or patch edit still invalidates proof keys soundly.
     - Update `ALGORITHMS.md`, `UPSTREAM.md`, `CONTRIBUTING.md`, `proofs/docs/hol-light.md`, `proofs/docs/trust-base.md`, and `thirdparty/s2n-bignum/RIND.md`'s "Moving the base" instructions.
3. **Delete the ~2,500 unmodified upstream files and validate:**
   - Delete every unmodified upstream file from `thirdparty/s2n-bignum/` and report before/after file count, LOC, and `du -sh` in the PR body.
   - Add negative tests verifying that an unlisted overlay file, a redundant (identical-to-upstream) overlay file or a mismatched `Base:` fails loudly.
   - Run `admin/regenerate`, `just prove-bytes`, `admin/prove hol-light` (x86_64 + aarch64), `admin/prove cosim`, `admin/bench-report check`, `admin/ledger check`, `admin/audit check`, and `just ci`.

## Hosts

- linux - runs `admin/upstream`, `admin/regenerate`, `just prove-bytes`, `admin/prove hol-light`, and `admin/prove cosim`
- x86_64 - verifies x86_64 HOL Light proofs, `prove-bytes`, and cosimulation against the materialized fork

## Related

- [Consolidate and shrink the 118k-LOC admin/ verification tooling tree](/quest/m0/scope-diet/prune-admin-tooling.md) - complementary repository and tooling diet
