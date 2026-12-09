# [S] Cache hol_axioms statements in prove.yml's bytes job on hosted runners

## Goal

`.github/workflows/prove.yml`'s `bytes` job caches `hol_axioms`'s generated statement archive (`~/.cache/rind/translations/hol-axioms-*.tar.gz`) via `actions/cache` on hosted `ubuntu-24.04` runners for `push` / 6-hour `mode: push` runs and cached release checks, cutting `bytes` wall time from 28 to 48 minutes down to ~3 to 5 minutes whenever HOL Light theorem statements and `thirdparty/s2n-bignum` are unchanged, while keeping local `admin/prove bytes` using its existing content-addressed cache and bypassing the statement cache on weekly `mode: full` uncached runs.

Non-goals: skipping `admin/prove-bytes check`, `admin/hol-axioms check`, `admin/test-hol-axioms`, or `admin/apple-bytes check` (all comparisons still run on every `bytes` run, including cache hits).

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`):

- ✅ Place in `m0` as a standalone quest beside [prove-lean-time-limit](/quest/m0/nightly-green/prove-lean-time-limit.md) so `bytes` stops burning 28 to 48 hosted runner-minutes compiling and running `axioms.native` cold on every push (rejected: merging into `prove-lean-time-limit.md`, since `bytes` is independent of Lean and lands cleanly in its own small PR).
- ✅ Keep `admin/prove bytes`'s existing content-addressed `hol-axioms-<sha256>` cache (`admin/prove:1617-1638`) active locally and in hosted `actions/cache` for `push`, 6-hour `mode: push` batches, and cached release checks (since its key already hashes the `hol-light` dev shell, `hol_axioms_print`, `hol_light_compile`, `thirdparty/s2n-bignum`, and `axioms-inlined.ml`, and all comparisons still run on a hit). Add an explicit uncached option (e.g. `PROVE_NO_CACHE=1` / `--no-cache`) used by weekly `mode: full` (and pre-`one-nightly` `schedule` / `workflow_dispatch`) runs so a full uncached run always regenerates `statements.json` from scratch and refreshes the cache on `main`.

Approach:

1. **Why `bytes` is slow on hosted runners today:**
   - `admin/prove`'s `hol_axioms()` (`admin/prove:1617-1638`) already content-addresses `statements.json` under `hol-axioms-<sha256>` in `~/.cache/rind/translations`.
   - Hosted `ubuntu-24.04` runners have no `~/.config/artifact-cache/url` and no `actions/cache` step in `prove.yml`'s `bytes` job, so every single push rebuilds `axioms.native` cold (taking 28 to 48 minutes; e.g. 48m 47s in [run 47957956966](https://github.com/kixel-ai/rind/actions/runs/47957956966)).
2. **Add hosted `actions/cache` + uncached weekly bypass:**
   - Add an `actions/cache` step on `~/.cache/rind/translations` (keyed on `hol-axioms`'s computed key) in `prove.yml`'s `bytes` job for `push` / `mode: push` runs and cached `release-checks.yml` runs.
   - Pass `--no-cache` (or `PROVE_NO_CACHE=1`) on weekly `mode: full` runs (and pre-`one-nightly` `schedule` / `workflow_dispatch` runs) so they regenerate `statements.json` without reading the cache and save the fresh entry on `main`.
   - Keep `admin/prove-bytes check`, `admin/hol-axioms check`, `admin/test-hol-axioms`, and `admin/apple-bytes check` running unconditionally on every `bytes` run so an edit to a committed Lean axiom file or Rust assembly still fails immediately even on a cache hit.
3. **Validation:**
   - Measure before/after wall time of `bytes` on hosted `ubuntu-24.04` (cold uncached run vs warm cache hit) and verify that editing a committed generated axiom file still fails `bytes` on a cache hit.

## Related

- [prove-lean-time-limit](/quest/m0/nightly-green/prove-lean-time-limit.md) - owns `--fast` mode and hosted caching for `lean`
- [one-nightly](/quest/m0/nightly-green/one-nightly.md) - wires `prove.yml` `push` vs `full` modes into the 6-hour/weekly batch
