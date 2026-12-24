# [L] Audit build and CI cost

## Goal

Audit build, test, and CI cost across the repository, proposing concrete reductions or planning follow-up quests for any regressions, and update the baseline for the next run.

## Plan

Mutation testing is out of scope: the maintainer chose on 2026-11-29 to delete it all, after its weekly campaign stopped finishing and its finds came from targeted runs. Don't recommend bringing it back without new evidence.

Decided 2026-12-15 (afk, /quest-afk): roll over to `2027-01-15` (30-day cadence, after [the 2026-12-21 CI measurement](https://github.com/kixel-ai/rind/pull/2497) and in-flight speedups settle) and file verified unaddressed cost reductions as GitHub issues ([#2067](https://github.com/kixel-ai/rind/issues/2067), [#2068](https://github.com/kixel-ai/rind/issues/2068), [#2069](https://github.com/kixel-ai/rind/issues/2069)) rather than adding new quest files on a `quest/*` branch.

Re-measure the CI part with `admin/ci-cost.py`. Divide queue minutes by first-parent commits on `main`: GitHub does not mark the PRs Kixel Quest's queue lands as merged, so `gh pr list --state merged` undercounts.

### 2026-12-15 baseline (2026-12-01T00:00Z to 2026-12-15T08:50Z, 14.37 days)

Measured from GitHub Actions REST job/step metadata and git history over 14.37 days (`2026-12-01T00:00Z` to `2026-12-15T08:50Z`; 535 first-parent commits on `main`, 572 `merge_group` runs; 100% census on all low-count workflows and Dec 13–15 `Queue`/`prove`, stratified samples on Dec 1–12 `Queue`/`prove` and high-frequency `Site deploy`/`Release`/`nix-cache`). All CI figures come from forge history without CPU profiling.

- **14.37-day actuals vs. 2026-11-12 14-day baseline (4,050 hosted h, p90 37 min PR wait):** **2,691.4 total runner-hours** (**2,609.3 h hosted**, or ~2,542 h normalized to 14.0 days, -37.2%; **82.1 h self-hosted**). **436.7 h** of those actuals were already retired mid-window (`prove / lean` dropped Dec 12 in [#1833](https://github.com/kixel-ai/rind/pull/1833): 366.9 h; retired `build.yml` rows—`macos-15-intel`, 7 `qemu` rows in [#1815](https://github.com/kixel-ai/rind/pull/1815), `dart*`, `openmls`, `acvp`: 69.9 h).
- **Runner-class split (14.37d actuals and queue wait):**
  - Hosted: `ubuntu-x64` 2,311.3 h (wait p50 2s / p90 323s), `ubuntu-arm64` 179.2 h (4s / 136s), `macos` 53.6 h (3s / 535s), `windows-x64` 53.6 h (2s / 47s), `windows-arm` 11.7 h (2s / 216s).
  - Self-hosted: `public-async` 40.9 h (started Dec 15 in [#2002](https://github.com/kixel-ai/rind/pull/2002); wait p50 **55.5 min**, p90 **78.0 min**, max **85.9 min**, n=108), `public-x64` 36.2 h (wait p50 1s / p90 88s), `public-arm64` 4.9 h (wait p50 1s / p90 2s).
- **Actions cache:** 2.66 GB across 397 active entries (well under the 10 GB limit after [#1394](https://github.com/kixel-ai/rind/pull/1394)).
- **Merge queue (`Queue`, Dec 13–15 100% census, n=141, post-[#1885](https://github.com/kixel-ai/rind/pull/1885)):**
  - `Queue build / Build` (x86_64): dur p50 **49s**, mean **71s**, p90 **166s** (down from 170s p50 / 339s mean Dec 1–7 and 4.8 min pre-[#1167](https://github.com/kixel-ai/rind/pull/1167)); wait p50 **2s**, p90 **152s**, max 3,147s (concentrated on Dec 13 while `public-1` served alone; max 89s after `public-2` returned Dec 14).
  - `Queue build / Build aarch64 Linux`: dur p50 **21s**, mean **40s**, p90 **82s** (down from 86s p50 Dec 1–7 and 1.7 min pre-#1167); wait p50 **1s**, p90 **2s**. Combined compute: **~1.85 min/queue run** (vs. 6.5 min/queue run pre-#1167; over the full 14.37d window, 41.2 h across 572 queue runs = 4.62 min/merged PR across 535 merged commits, reflecting pre-#1885 builds earlier in the window).
- **Top workflows (14.37d actuals / latest single scheduled run):**

| Workflow | Runs | Total h | Fail/can h | Latest single sched | Notes |
| --- | ---: | ---: | ---: | ---: | --- |
| `prove` | 512 | 1,519.6 | 496.0 | 6.6 h | 1,217 h `push`, 179 h dispatch, 124 h sched; Dec 13–15 push burn 37–57 h/d (`hol-light-*` + `cosim` 839.4 h, `bytes` 200.4 h, retired `lean` 366.9 h) |
| `build` | 23 | 346.7 | 47.1 | 14.5 h | `i686-windows` 30.6 h (p90 179m, debug 23.4 h), `qemu (powerpc)` 28.5 h, x86 `Artificial CPU feature tests` 30.9 h |
| `ctgrind` | 75 | 340.9 | 60.9 | 16.4 h | 307 h from 73 dispatches (94 h `ct-portable-targets` dev, 57 h `rind-tests`); `powerpc` hit 360m cap |
| `coverage` | 25 | 133.6 | 34.9 | 6.4 h | 22/25 failed (`x86 native` 51.9 h p90 237m; `armv7` cut from 147–200m to 31–34m Dec 15; gate gaps in [#2023](https://github.com/kixel-ai/rind/issues/2023)) |
| `fuzz` | 7 | 89.4 | 0.5 | 23.8 h | Healthy (6/7 pass); fixed 20 min/target budget |
| `bench` | 60 | 51.2 | 4.4 | 2.8 h | 43 h from 58 dispatches |
| `Queue` | 572 | 41.2 | 0.2 | — | 100% self-hosted; 537/572 pass |
| `x86-cpu` / `miri` / `sanitizers` / `timing` | 35 | 101.6 | 14.2 | 16.5 h sum | `miri` 7.2 h/wk, `x86-cpu` 4.8 h/wk, `timing` 3.4 h/wk, `sanitizers` 1.1 h/d |
| `Release` | 267 | 27.3 | 0.0 | — | 4.1m p50/push; moves off `main` in [release-gate](/quest/m0/release-gate.md) |
| `Site deploy` | 803 | 19.5 | 0.0 | — | 536 `push` (12.1 h) + 267 `workflow_run: [Release]` (7.4 h; only 2 releases published crates on Dec 5–6, so ~265 followed no-op PR updates) |
| `Check` | 20 | 10.4 | 6.3 | 0.4 h | Dropped from 32–45m to 21.6–24.6m after [#1875](https://github.com/kixel-ai/rind/pull/1875) (Dec 14) |
| `nix-cache` | 96 | 6.1 | 0.1 | — | Landed Dec 13 (~34–37 h extrapolated to 14 days); ~80% of pushes touch no Nix input |

- **Steady-state 14-day run-rate (at 2026-12-15 head, excluding ad-hoc dispatches):** ~1,245–1,405 h (~620–680 h hosted + ~600–700 h self-hosted `public-async` + ~25 h self-hosted merge queue), with `Check` (22–25m), `armv7` coverage (31–34m), `android (i686)` (18m), and retired `lean`/`build` rows already reflected.
- **New follow-up issues filed (unaddressed by existing quests or in-flight PRs):**
  - [#2067](https://github.com/kixel-ai/rind/issues/2067): scope `admin/prove` `result_hash` per check (`declare -f`, `prove.yml`, and cross-arch `hol_light_*` arrays caused **67.5%** spurious HOL Light busts [114/169 commits] and **92.9%** spurious `cosim` busts [157/169 commits] across 839.4 h/14.37d) and add a push result cache for `bytes` (200.4 h/14.37d, 0/70 hits <3m on Dec 13–15 pushes).
  - [#2068](https://github.com/kixel-ai/rind/issues/2068): run `.github/workflows/build.yml` (`build`, `musl`, `i686-windows`, `ios`) and `sh/cpu-tiers.sh --build-tests` debug test suites under `--cargo-profile test-fast` instead of `opt-level = 0` (~60–100+ hosted h/14d and cuts `i686-windows`'s 179–190 min release-check critical path).
  - [#2069](https://github.com/kixel-ai/rind/issues/2069): gate `.github/workflows/site-deploy.yml` on site/release-tag changes (cutting 803 runs / 19.5 h/14.37d by ~80% while still redeploying after real crate publications) and decouple `proofs/README.md` (214/535 commits = 40% of PRs) from `site/inputs.txt` and `[tests.site]` so proof/ledger PRs stop launching headless Chrome in `just ci`.
- **Tracked elsewhere (verify deltas on next run, don't duplicate):** in-flight PRs [#2045](https://github.com/kixel-ai/rind/pull/2045) (`rind-tests`), [#2028](https://github.com/kixel-ai/rind/pull/2028) (`ctgrind` qemu workers), [#2030](https://github.com/kixel-ai/rind/pull/2030) (`public-async` `cosim`/VG memory), [#2035](https://github.com/kixel-ai/rind/pull/2035) (`x86-coverage-scope`), and [#2055](https://github.com/kixel-ai/rind/pull/2055) (plans `nix-cache.yml` `paths:`—note it should also cover `quest.toml` and `admin/*/Cargo.toml` matching `quest.toml:18`—plus [#2032](https://github.com/kixel-ai/rind/issues/2032) `hol-light` push concurrency, PowerPC/ESP32-S3 retirement, CPU dispatch simplification, VG pruning, `spec-server` Mathlib split, and dropping `con-ron`); open issues [#2060](https://github.com/kixel-ai/rind/issues/2060) (P-521 emulation cost) and [#2023](https://github.com/kixel-ai/rind/issues/2023) (coverage gate); existing quests [queue-cold-targets](/quest/m4/dev-speed/queue-cold-targets.md), [extract-rind-low](/quest/m4/extract-rind-low.md), [release-gate](/quest/m0/release-gate.md), and [release-checks-speed](/quest/m4/release-checks-speed.md).
- **Minor hygiene notes (below issue threshold):** `quest.toml` (`[tests.rs]`, `[tests.rs-extended]`) and `sh/select.sh:49` match `thirdparty/` whole instead of excluding `thirdparty/s2n-bignum/` (only 1 non-Rust commit in 14.37d); `quest`-only `flake.lock` bumps (7 in 14.37d) will drop off `release.yml` via `release-gate`, and [#2067](https://github.com/kixel-ai/rind/issues/2067) will reduce their `prove.yml` work to fast cache-key lookups (though `prove.yml:85` still triggers the workflow unless trigger selection changes too).

## Role

- advice

## Scheduled

- 2027-01-15 - 30 days after the 2026-12-15 cost audit, after ci-speed (2026-12-21) and in-flight speedups settle
