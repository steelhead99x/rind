# [S] Share Lake builds with on-demand lake cache get/put

## Goal

Once Lean 4 ships both `lean4#16461` (atomic on-demand artifact fetches) and `lean4#16951` (no-overwrite `lake cache put`) and Aeneas/Mathlib support that release, `proofs/lean-toolchain` pins it and `admin/prove` wraps `lake build` with optional on-demand `lake cache get --mappings-only` before building and non-fatal `lake cache put` after a successful build against the `fedora` service when `~/.lake/config.toml` defines it (skipping cleanly on hosted CI and Windows). This unblocks `kixel-ai/dotfiles` from retiring `bin/lake-cache-sync`.

Non-goals: modifying `fedora/artifact-cache.py` or retiring `bin/lake-cache-sync` in `kixel-ai/dotfiles` (owned by `kixel-ai/dotfiles`' `quest/m1/feature-diet/delete-lake-cache-sync.md`), or making proof runs fail when cache reads or uploads fail.

## Plan

Cross-repo design settled in `kixel-ai/dotfiles` ([kixel-ai/dotfiles#909](https://github.com/kixel-ai/dotfiles/pull/909), `quest/m1/feature-diet/delete-lake-cache-sync.md`, maintainer decisions 2026-12-10 and 2026-12-11): `fedora/artifact-cache.py` accepts Lake's SigV4 `Authorization` Credential access key ID as the writer token (`LAKE_CACHE_KEY=<token>:unused`, leaving the signature unchecked across loopback/tailnet) and answers `If-None-Match: *` with `412` before sending `100 Continue` so repeat uploads send no body.

- Bump `proofs/lean-toolchain` (and compatible Aeneas/Mathlib pins in `proofs/lakefile.toml`, `proofs/lake-manifest.json`, and `flake.nix`) to a Lean 4 release carrying both [lean4#16461](https://github.com/leanprover/lean4/pull/16461) and [lean4#16951](https://github.com/leanprover/lean4/pull/16951).
- In `admin/prove`, check whether `~/.lake/config.toml` configures a `fedora` service; if not (hosted CI, Windows, or unconfigured hosts), skip cache commands cleanly.
- Before `lake build`, run `lake cache get --mappings-only --service=fedora --scope=<toolchain-dir>/<package> --package=<package>` for each shared package (with `<toolchain-dir>` as `elan` names it, e.g. `leanprover--lean4---v4.38.0`). Let a cold or missing revision map fall through to `lake build`, check whether `--force-download` is needed to pick up mappings other hosts published since the first snapshot, and serialize mapping import with a lock unless the pinned Lake writes revision maps atomically.
- After a successful `lake build -o <mappings>`, run `lake cache put <mappings> --service=fedora --scope=<toolchain-dir>/<package>` only when a dedicated Lake writer `LAKE_CACHE_KEY` is present (keep writes off until `fedora` deploys SigV4 + `If-None-Match: *` support, and avoid reusing a broader translation-cache token unless dotfiles explicitly shares it). Ensure a failed upload never masks a passed or failed proof and confirm the pinned Lake does not log the `curl --user` credential on transfer error.
- Validate end-to-end: (1) cold second host `lake build` fetches artifacts instead of re-elaborating; (2) two concurrent worktrees on the same host verify atomic fetch and mapping-import contention; (3) stale mapping refresh picks up new peer mappings; (4) measure bytes through the real forwarder on a second `lake cache put` to confirm no artifact body is re-uploaded.

## Waiting

- leanprover/lean4: a release carrying [lean4#16461](https://github.com/leanprover/lean4/pull/16461) (in `v4.37.0-rc1`) and [lean4#16951](https://github.com/leanprover/lean4/pull/16951) (expected first in `v4.38.0-rc1`) that Aeneas and Mathlib support; check with `gh api repos/leanprover/lean4/compare/<tag>...6cb9bf8b09 --jq .status` reading `behind` or `identical`.
- kixel-ai/dotfiles: `fedora/artifact-cache.py` accepts Lake SigV4 writer credentials and answers `If-None-Match: *` with `412` in `handle_expect_100` (required before enabling `lake cache put` writes; optional read-only `get` can pilot as soon as the Lean release lands).

## Closes

- [#1776](https://github.com/kixel-ai/rind/issues/1776)

## Related

- [proof-speed](/quest/m0/proof-speed/README.md) - complementary proof-build speedup work
