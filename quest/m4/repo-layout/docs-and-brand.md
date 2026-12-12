# [M] Consolidate non-proof documentation into docs/ and preserve published brand and prompt URLs

## Goal

Move the 10 non-proof root Markdown documents plus `patch/RUSTCRYPTO.md` into `docs/` (leaving `README.md`, `AGENTS.md`, `CONTRIBUTING.md`, `SECURITY.md`, `LICENSE`, `REVIEW.md`, a short root `MIGRATE.md` pointer for published `rind` 0.4/0.5 migration prompts, and the 3 proof-coupled docs `ALGORITHMS.md`, `TESTING.md`, and `UPSTREAM.md` that move in [unify-tools-and-thirdparty](/quest/m4/repo-layout/unify-tools-and-thirdparty.md)), keep `docs/compatibility.md` as its own whole-generated file linked from `docs/platforms.md`, and preserve `admin/{logo.png,wordmark.svg,wordmark-light.svg}` at their existing paths so already-published crates.io/docs.rs pages keep their images while future releases point at `site/` / `docs/`.

Non-goals: rewriting technical content beyond updating paths/cross-links, changing `rind.kixel.ai` public URLs, touching `rind/README.md` (already a symlink to `../README.md`), deleting `admin/{logo.png,wordmark*.svg}`, moving `ALGORITHMS.md`/`TESTING.md`/`UPSTREAM.md` or touching anything under `proofs/`, `.github/workflows/prove.yml`, or `admin/prove` (all consolidated in [unify-tools-and-thirdparty](/quest/m4/repo-layout/unify-tools-and-thirdparty.md) so proof cache keys invalidate only once), or moving `proofs/README.md` or per-crate `README.md` files.

## Plan

Settled 2026-12-11 (maintainer, `/quest-plan` + review): ✅ move docs into `docs/` without root stubs for human docs (accepting that already-published pre-1.0 crates.io/docs.rs `blob/main/*.md` links — `PLATFORMS.md`, `MIGRATING.md`, `BENCHMARKS.md`, `ARCHITECTURE.md`, `AUDIT.md`, `STABILITY.md`, and later `ALGORITHMS.md` / `TESTING.md` — will 404 while future releases point at `docs/`), keep published `raw.githubusercontent.com` image URLs (`admin/logo.png`, `admin/wordmark.svg`, `admin/wordmark-light.svg`) serving in place, keep a tiny root `MIGRATE.md` pointer so published migration prompts (`README.md:115`) keep working, and leave `ALGORITHMS.md`, `TESTING.md`, and `UPSTREAM.md` for `unify-tools-and-thirdparty` so this PR touches zero files under `proofs/`, `prove.yml`, or `admin/prove` (rejected: breaking published crates.io/docs.rs images or migration prompts; keeping root stubs for all docs; leaving `MIGRATING.md` and `BENCHMARKS.md` at root permanently).

Implementation guidance:

1. **Exact document moves (10 root docs + `patch/RUSTCRYPTO.md`):**
   - `ARCHITECTURE.md` → `docs/architecture.md`
   - `PLATFORMS.md` → `docs/platforms.md`
   - `COMPATIBILITY.md` → `docs/compatibility.md` (keep generated whole by `admin/x86-cpu markdown-table` and linked from `docs/platforms.md` and `README.md`; update `sh/dispatch.sh`'s `compat` module)
   - `STABILITY.md` → `docs/stability.md`
   - `BENCHMARKS.md` → `docs/benchmarks.md`
   - `MIGRATING.md` → `docs/migrating/guide.md`
   - `MIGRATE.md` → `docs/migrating/agent-playbook.md` — leave a tiny 3-line root `MIGRATE.md` pointer telling agents to read `docs/migrating/agent-playbook.md` (so published `rind` 0.4/0.5 prompts fetching `raw.githubusercontent.com/kixel-ai/rind/main/MIGRATE.md` still succeed), and update `README.md:115` to fetch `docs/migrating/agent-playbook.md` for future releases.
   - `patch/RUSTCRYPTO.md` → `docs/migrating/rustcrypto-patch.md`
   - `AUDIT.md` → `docs/audit/overview.md`
   - `AUDIT-SCOPE.md` → `docs/audit/scope.md`
   - `AUDIT-FUNDING.md` → `docs/audit/funding.md`
2. **Preserve published image URLs:**
   - Keep `admin/logo.png`, `admin/wordmark.svg`, and `admin/wordmark-light.svg` in place because already-published immutable releases on crates.io and docs.rs embed `https://raw.githubusercontent.com/kixel-ai/rind/main/admin/{logo.png,wordmark.svg,wordmark-light.svg}` in `README.md:3-4` (`rind/README.md` symlink) and adapter `README.md` / `src/lib.rs` doc headers.
   - Copy the brand assets into `site/` (if needed for future releases / `rind.kixel.ai`) and update `README.md` and crate doc links for future releases (`blob/main/docs/...` and `site/` or `rind.kixel.ai` image URLs) so `admin/` assets can eventually be retired once pre-1.0 releases age out.
3. **Update generators, checks, and links without touching proof keys:**
   - Update `admin/audit`, `admin/bench-report`, `admin/x86-cpu`, `admin/ledger` (only its `AUDIT.md` path if referenced), `sh/dispatch.sh`, `site/inputs.txt`, `site/src/lib/`, and every internal Markdown link across root docs, crate READMEs, and `quest/`.
   - **Do not touch `proofs/`, `.github/workflows/prove.yml`, `admin/prove`, `ALGORITHMS.md`, `TESTING.md`, or `UPSTREAM.md` here** — those 3 proof-coupled docs and every `proofs/`/`prove.yml` reference move together in [unify-tools-and-thirdparty](/quest/m4/repo-layout/unify-tools-and-thirdparty.md).
4. **Validation:** run `just ci` covering `site`, `audit`, `compat`, `bench`, `ledger`, `quest`, confirm `proofs/`, `.github/workflows/prove.yml`, and `admin/prove` are untouched, and run `cargo package --list -p rind` to verify intact `rind/README.md` packaging.
