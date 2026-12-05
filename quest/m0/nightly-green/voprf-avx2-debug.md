# [S] VOPRF's largest batch finishes on the AVX-512-denied debug tier

## Goal

`high::oprf::voprf::tests::largest_batch` finishes well inside nextest's default bound (15 × 60 s) on every tier `sh/cpu-tiers.sh` runs in `build.yml`'s debug rows, so `build (windows-latest, stable)` and `build (ubuntu-latest, nightly)` pass again. The cause is found and fixed in the code, not by raising the bound.

## Plan

- Since 2026-11-29, `build`'s tier tests kill the test at 900 s on the second x86_64 tier (`RIND_CPU_DISABLE_avx512bw=1 RIND_CPU_DISABLE_avx512f=1 RIND_CPU_DISABLE_vaes=1`): main's nightly [run 46324616672](https://github.com/kixel-ai/rind/actions/runs/46324616672), jobs `build (windows-latest, stable)` and `build (ubuntu-latest, nightly)`, both `TIMEOUT [ 900.0s] high::oprf::voprf::tests::largest_batch`. On 2026-12-01 ([run 46605857340](https://github.com/kixel-ai/rind/actions/runs/46605857340/job/142498334704)) and 2026-12-02 ([run 46830716334](https://github.com/kixel-ai/rind/actions/runs/46830716334/job/143286817589)), `build (ubuntu-latest, stable)` also timed out in the same test (reported in [kixel-ai/rind#1414](https://github.com/kixel-ai/rind/issues/1414)). In the earlier jobs the test passed in 24 to 26 s undenied and on the first tier (`sha`, `intel` denied). The 2026-11-28 nightly passed.
- Likely culprit, from the commits between the two nightlies: [kixel-ai/rind#943](https://github.com/kixel-ai/rind/pull/943), which runs ristretto255's variable-base multiplication on a port of curve25519-dalek's AVX2 formulas where `HaveAvx2::check_edwards25519` (`rind/src/low/x86_64/cpu.rs`) says it is faster: without BMI2 and ADX, or on AMD family 19h without AVX-512F. Denying AVX-512F on a Zen 4 runner selects that path, and at `opt-level = 0` each AVX2 intrinsic is a call. Confirm on the runner's CPU before fixing: the jobs' logs don't name it, so print `/proc/cpuinfo`'s model (or `Get-CimInstance Win32_Processor`) in a dispatched `build` run limited to these rows, or reproduce locally on an AMD family 19h host under the same denials.
- Decide from the measurement which it is:
  - A hang (no progress at all) is a bug in the port or its dispatch; fix it.
  - If it is only slow, make the unoptimized path fast enough at the root. Measure the port's cost per multiplication unoptimized against s2n-bignum's first. Cargo sets optimization per crate, as `Cargo.toml`'s dev profile does for `curve25519-dalek`, not per module, and `admin/ctgrind`'s debug rows need rind unoptimized, so weigh that against making the test's largest batch cheaper on this path while it still checks the batch limit. Don't raise nextest's bound for it.
- List #943 under the fix PR's `## Caused by` only once the measurement confirms it.
- Verify on the real surface: dispatch `build` on the branch, limited to the two failing rows if `sh/select-jobs.sh` allows, and record the test's time on each tier.

## Related

- [slhdsa-acvp-debug](/quest/m0/nightly-green/slhdsa-acvp-debug.md) - the other timeout from the same `build (ubuntu-latest, stable)` runs

