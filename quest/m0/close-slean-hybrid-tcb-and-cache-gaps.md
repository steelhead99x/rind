# [M] Close slean hybrid TCB gaps and cache-recovery bugs

## Goal

Close the verified trust-boundary and cache-recovery gaps introduced by hybrid `slean` builds ([PR #3139](https://github.com/kixel-ai/rind/pull/3139)) and `artifacts.kixel.quest` cache syncing ([PR #3258](https://github.com/kixel-ai/rind/pull/3258)), proving every closed hole with a negative test (`AGENTS.md`):

1. **Public `.olean` vs `.olean.private` consistency in `admin/kernel-replay.lean:87-96`:** For every `isModule` module, verify that `parts[0]` (public `.olean`) and `parts[1]` (`.olean.server`) match the kernel-replayed `parts[2]` (`.olean.private`) on every exported constant name, level params, type, and exposed value (or reject mismatched parts fail-closed). Today `kernel-replay.lean:94` replays only `parts.back?`, while stock `PIN_CHECK` (`#check_witness`, `#check_spec_boundary`, `example`) and `admin/panic-guard.lean` import `slean`-built modules via `.lake/replay.toml` and read `parts[0]`.
2. **Complete `PIN_CHECK` detection and stock-only witness marks (`admin/prove_lib/lake.py:133-154`, `admin/olean-audit.lean:225-232`):** Fix `PIN_CHECK`'s `(?m)^\s*example\b` regex missing `private example`, `noncomputable example`, `@[attr] example`, and `/-- doc -/ example` (match any Lean `example` declaration reliably or parse via Lean), and ensure `admin/olean-audit.lean` never accepts `rind.witness.checked` solely from `slean`'s `.olean` without stock verification.
3. **Stock dependency/checker cache integrity (`admin/lake-cache-sync`, `admin/artifact-cache/upload.mjs`, `.github/workflows/prove.yml:625-641`):** Stop restoring un-replayed executable `.ir`/checker artifacts from the shared-token `artifacts.kixel.quest` cache (build them locally, or verify them against a digest from a trust root outside the shared-token cache, since `admin/lake-cache-sync:1071,1098` already checks the cache's own recorded SHA-256 which any shared-token writer can forge), and deduplicate `slean_caches()` between `admin/lake-cache-sync:1463-1492` and `admin/lean_cache.py:92-116`.
4. **Fix broken empty-artifact retry for `proofs` (`admin/lean_cache.py:191, 234-247`):** Pass `env` through `proofs()` and extend `unlink_empty()` to scan `SLEAN / LIB` as well as stock `libraries()` so an empty `slean` `.olean` triggers clean recovery instead of failing permanently.

Non-goals: disabling `slean` hybrid builds, replacing `admin/lake-cache-sync` before upstream Lake `v4.38.0` ([lake-on-demand-cache](/quest/m4/lake-on-demand-cache.md)), duplicating `lake env` / `.olean` reload caching in [eliminate-replay-lake-env-and-olean-reloads](/quest/m0/proof-speed/eliminate-replay-lake-env-and-olean-reloads.md) ([PR #3305](https://github.com/kixel-ai/rind/pull/3305)), or rewriting `admin/kernel-replay.lean`'s chunking ([PR #3294](https://github.com/kixel-ai/rind/pull/3294)).

## Plan

Decided 2027-01-01 (Orchestrator, `/quest-plan` 35h PR audit): ✅ close the confirmed `slean` split-view `.olean`/`.olean.private` TCB gap, `PIN_CHECK` regex/witness gap, stock `.ir` cache integrity gap, and `lean_cache.py` empty-artifact retry bug in one `[M]` `m0` quest with negative tests for every gap (rejected: reverting `#3139`/`#3258` wholesale; deferring the `.olean` split-view hole until `m1`).

Implementation steps (coordinate cleanly with open [PR #3294](https://github.com/kixel-ai/rind/pull/3294) on `admin/kernel-replay.lean` and [PR #3305](https://github.com/kixel-ai/rind/pull/3305) on `admin/prove_lib/lake.py` and `admin/lean_cache.py`):

1. **Check all module `.olean` parts in `admin/kernel-replay.lean`:**
   - In `admin/kernel-replay.lean:87-96`, for `first.isModule`, verify that every constant exported in `parts[0]` and `parts[1]` matches its counterpart in `parts[2]` (`.olean.private`) in type, level parameters, and exposed value (and that no extra or altered declaration exists in `parts[0]`/`parts[1]`).
   - Add a negative fixture test in `admin/prove_lib/replay.py` (`replay_fixtures`) that swaps or mutates `parts[0]` against a valid `parts[2]` and asserts `kernel-replay` rejects it.
2. **Tighten `PIN_CHECK` and `rind.witness.checked` (`admin/prove_lib/lake.py`, `admin/olean-audit.lean`):**
   - Replace `(?m)^\s*example\b` in `admin/prove_lib/lake.py:133-134` so `private`/`noncomputable`/`@[attr]`/`/-- doc -/` prefixed `example` declarations are always caught (with negative unit tests in `admin/prove-lib-test`), and verify `admin/olean-audit.lean:225-232` rejects a forged `rind.witness.checked` on a file not stock-checked.
3. **Fix `admin/lean_cache.py` retry and harden `admin/lake-cache-sync`:**
   - Fix `admin/lean_cache.py:191,234-247` so `proofs()` honors `env` and `unlink_empty()` scans `SLEAN / LIB`, with a regression test in `admin/test-lean-cache`.
   - Harden `admin/lake-cache-sync` + `admin/artifact-cache/upload.mjs` so stock executable `.ir` / checker modules are either excluded from shared-token remote cache restore (built locally) or verified against a digest from a trust root outside the shared-token cache, and share `slean_caches()` discovery/eviction logic with `admin/lean_cache.py`.
4. **Verify:**
   - Run `admin/test-lean-cache`, `admin/prove-lib-test`, `admin/lake-cache-sync-test`, `admin/prove lean --changed`, and `just ci`.

## Hosts

- linux - runs `slean`, `kernel-replay`, `olean-audit`, and cache-sync test suites

## Related

- [Eliminate repeated lake env startups and per-module .olean reloads across Lean replay and audits](/quest/m0/proof-speed/eliminate-replay-lake-env-and-olean-reloads.md) - coordinate edits to `admin/prove_lib/lake.py` and `admin/lean_cache.py` ([PR #3305](https://github.com/kixel-ai/rind/pull/3305))
- [Retire admin/lake-cache-sync once Lake supports on-demand cache](/quest/m4/lake-on-demand-cache.md) - eventual replacement of `admin/lake-cache-sync`
