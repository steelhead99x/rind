# [S] SLH-DSA's ACVP signature generation finishes within nextest's debug bound

## Goal

`mid::slhdsa::tests::acvp_sig_gen` finishes well inside nextest's 900-second default timeout on hosted `build (ubuntu-latest, stable)` (and every other debug CI leg) without dropping ACVP vectors or raising nextest's bound.

Non-goal: changing Miri test scope (tracked in [voprf-miri-scope](/quest/m0/nightly-green/voprf-miri-scope.md)).

## Plan

On 2026-12-01 ([run 46605857340](https://github.com/kixel-ai/rind/actions/runs/46605857340/job/142498334704)) and 2026-12-02 ([run 46830716334](https://github.com/kixel-ai/rind/actions/runs/46830716334/job/143286817589)), `build (ubuntu-latest, stable)` killed `mid::slhdsa::tests::acvp_sig_gen` at nextest's 900-second limit. In `rind/src/mid/slhdsa.rs`, `acvp_sig_gen` runs all 12 SLH-DSA parameter sets sequentially inside a single `#[test]`, and `.config/nextest.toml` already cites it as the slowest test in the suite (326 s on Windows debug, 358 s on riscv64 QEMU).

- Profile `acvp_sig_gen` per parameter set and vector group in debug mode (including the forced CPU tiers `sh/cpu-tiers.sh` runs on `ubuntu-latest`) to determine whether one parameter set or tier regressed or whether the monolithic 12-set loop simply exceeds 900 s on slower hosted CPUs.
- If a specific backend or dispatch path is unexpectedly slow unoptimized, fix that root cause first.
- Split `acvp_sig_gen` into per-parameter-set (or per-family) tests so nextest schedules them in parallel across cores and bounds each independently while running the exact same ACVP vector set. Keep `CTGRIND_DEBUG` and `SLOW_TESTS` behavior intact.
- Do not raise `.config/nextest.toml`'s timeout. Verify in a dispatched `build` run on `build (ubuntu-latest, stable)` that all SLH-DSA ACVP tests finish well under the bound.

## Related

- [voprf-avx2-debug](/quest/m0/nightly-green/voprf-avx2-debug.md) - the other timeout from the same `build (ubuntu-latest, stable)` runs

## Closes

- [#1414](https://github.com/kixel-ai/rind/issues/1414)
