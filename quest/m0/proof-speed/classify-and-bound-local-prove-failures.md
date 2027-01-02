# [M] Classify and bound local prove failure burn and VG/HOL concurrency

## Goal

Audit post-[#3199](https://github.com/kixel-ai/rind/pull/3199) local `sh/subshell.sh` / `admin/prove` failure classes on `azure-arm` and `azure-x64`, stop non-x86_64 hosts from burning CPU to an unconditional `exit 1` on skipped x86_64-only checks by failing fast in `find_skipped()` (unless explicit `--allow-partial` is passed) and splitting AArch64/x86_64 `isa` scope while distinguishing expected stale-verdict exits from proof failures, and bound the remaining unguarded `verified-garbage` and HOL Light concurrency under `sh/memory-cap.sh`.

Exit criteria: controlled `admin/prove` runs on `azure-arm` and `azure-x64` show no unexplained `exit 1`, `137`, or `143` failure burn, bounded CPU and anonymous peak RSS inside `sh/memory-cap.sh` (`24G`/`28G`/`4G`), preserved proof verdicts, and passing regression tests.

Non-goals: blindly raising `sh/memory-cap.sh` caps (`24G`/`28G`/`4G` settled by [#3199](https://github.com/kixel-ai/rind/pull/3199)), weakening proof coverage or verdict strictness, building a second local scheduler or cache, or modifying CI `prove.yml` dispatch policy.

## Plan

Decided 2026-12-30 (maintainer, `/quest-import` `#3220`): ✅ fail fast in `find_skipped()` before translating, building, or replaying on non-x86_64 hosts when x86_64-only checks (`kraken`/`isa`/`vectors`) are due (directing callers to `azure-x64` or explicit `--allow-partial`), split AArch64/x86_64 `CHECKS["isa"]` scope so AArch64-only edits stop pulling x86_64 `kraken-objects`, and distinguish expected `self.stale` verdict-refresh exits from broken-proof failures (rejected: keeping host-supported Lean checks running by default on ARM/macOS and only reclassifying the exit code, which keeps burning duplicate CPU on `azure-arm`).

Already-resolved parts of [#3220](https://github.com/kixel-ai/rind/issues/3220) (do not duplicate):
- [#3199](https://github.com/kixel-ai/rind/pull/3199) (`a8b4cc0b9`) already lowered `sh/memory-cap.sh:8-10` to `24G`/`28G`/`4G` and measured real anonymous peak RSS at `10.7–15.6 GiB` (earlier `32.0 GiB` telemetry peaks were Linux file page cache at `mem_high=32G`).
- [#3195](https://github.com/kixel-ai/rind/pull/3195) (`d6a5c2aef`) and [#3187](https://github.com/kixel-ai/rind/pull/3187) (`7b594034b`) fixed timeout cleanup races ([#3136](https://github.com/kixel-ai/rind/issues/3136)) and Lake/VG lock gaps.
- [#3214](https://github.com/kixel-ai/rind/pull/3214) (`206f6f168`) planned [#3294](https://github.com/kixel-ai/rind/pull/3294), which writes a `kernel-replay` marker per module as it passes, in CI's `.tmp/prove/keys/lean.d` and locally.

Implementation steps:

1. **Failure-class artifact audit first:**
   - Capture one representative post-[#3199](https://github.com/kixel-ai/rind/pull/3199) artifact per failure class on `azure-arm` and `azure-x64` (`exit 1` vs `137` cgroup `memory.events` `oom_kill` vs `143` timeout; commit, command/slot, cgroup `memory.current`/`high`/`max`, peak anonymous RSS vs file page cache, and stderr) before changing any memory cap or concurrency constant.
2. **Fail-fast on unsupported hosts, AArch64/x86_64 `isa` scope split, and exit classification:**
   - `admin/lean-modules:246-257` and `admin/prove_lib/isa.py:208-212`: `RELEASE` currently maps almost every `rind/src/` edit (including `rind/src/low/aarch64/`) to `CHECKS["isa"]`, pulling x86_64-only `admin/kraken-objects`. Split or narrow `CHECKS["isa"]` (and `isa.rind_isa()`) where sound so AArch64-only edits verify AArch64 release words, links, and drop glue without pulling x86_64 `kraken-objects`, while keeping full x86_64 + AArch64 `isa` coverage for shared Rust/drop-glue or x86_64 edits.
   - `admin/prove_lib/lean.py:145-162, 392-411`, `admin/prove_lib/replay.py:249-277`, and `admin/prove_lib/cli.py`: `find_skipped()` currently detects skipped x86_64 checks (`vectors`, `kraken`, `isa`) early on non-x86_64 hosts (`azure-arm`, macOS) but fails fast only when `options.key_only` is set; normal `just prove lean [--changed]` burns full translation, Lake build, and `kernel-replay` CPU and then unconditionally raises `Failed()` (`exit 1`) in `finish()` (confirmed live in [PR #3164](https://github.com/kixel-ai/rind/pull/3164) and [PR #3152](https://github.com/kixel-ai/rind/pull/3152)). Make `find_skipped()` fail fast before translation, build, or replay whenever due checks cannot run on the host (including `cake_lpr` on non-Linux hosts for full runs), naming the missing checks and pointing callers to `azure-x64` or explicit `--allow-partial` (keep `options.key_only` strictly refusing partial runs even with `--allow-partial`). For scoped `--changed` runs on macOS where `bv_decide` certificate presence is only learned after replay (`admin/prove_lib/replay.py:267-273`), either predict `bv_decide` usage upfront from the affected modules or keep it as a late skip classified under the distinct partial-run exit status below.
   - Give expected first-pass `self.stale` verdict refreshes (`CONTRIBUTING.md:208-221`, where proofs passed and `benchmarks/lean-proofs` needs updating) and explicit `--allow-partial` runs a distinct classification and non-zero exit status from broken-proof failures (`exit 1`), without loosening CI or verdict strictness (check `sh/prove.sh` and `admin/prove-lib-test` expectations). Update the non-x86_64 / aarch64 macOS usage docs in `admin/prove_lib/cli.py:33-35`, `CONTRIBUTING.md:315`, `proofs/README.md:14`, and `proofs/docs/trust-base.md:12` to reflect fail-fast behavior and `--allow-partial`.
3. **Bound remaining unguarded `verified-garbage` and HOL Light concurrency under `sh/memory-cap.sh`:**
   - `admin/lean_cache.py:71-73`: standalone `proofs/verified-garbage/` Lake builds (`vg-cosim`, `vg-print`, `rind-asm`, `AvxIfma`, `RindIsa`) currently bypass `LEAN_NUM_THREADS` and inherit Lake's unbounded `nproc` default (64–128 threads on Azure) inside the `28G` cgroup cap. Bound them with `LEAN_NUM_THREADS` derived from `admin/memory-budget --live` and the cap, while honoring explicit `RIND_PROVE_BUILD_THREADS` / `LEAN_NUM_THREADS` overrides.
   - `admin/prove_lib/vg.py:23, 51, 173-174`: currently runs `PARTS + 1 = 17` parallel cosimulation partitions (`51` concurrent processes including `17` `sde -future` / `qemu-aarch64` instances) behind only a worktree-local `host.hold("vg")` lock. Bound partition concurrency to the host memory/CPU budget and check whether host-wide admission is needed to prevent concurrent worktrees from oversubscribing the host.
   - `admin/prove_lib/hol_light.py:53, 144`: verify `host.jobs_fitting(3, 2)` under worktree-local `host.hold("hol-light")` when multiple worktrees run concurrently, and bound concurrency or add host-wide admission if cross-worktree overlap causes `137` kills.
4. **Local `--verdict-dir` `kernel-replay` checkpointing alignment:**
   - Done by [#3294](https://github.com/kixel-ai/rind/pull/3294): `admin/kernel-replay.lean` writes each module's marker as soon as the kernel accepts it and all it imports, in the local `--verdict-dir` (`~/.cache/rind/verdicts`) as in CI, so a run stopped by `exit 143` keeps them. Confirm that on a real interrupted local run ([PR #3161](https://github.com/kixel-ai/rind/pull/3161), [PR #3171](https://github.com/kixel-ai/rind/pull/3171), and [PR #3126](https://github.com/kixel-ai/rind/pull/3126) each restarted from 0%).
5. **Verify:**
   - Add regression tests in `admin/prove-lib-test`, `admin/lean-modules-test`, `admin/test-lean-cache`, and `sh/test-subshell.sh` (including negative tests that `key_only` still refuses partial runs and stale verdicts still exit non-zero).
   - Run controlled validations on `azure-arm` and `azure-x64` confirming bounded CPU/RSS and preserved proof verdicts, and pass `just ci`.

## Hosts

- linux - audits `sh/memory-cap.sh` cgroup events and runs `sh/subshell.sh` and `admin/prove` locally
- aarch64 - reproduces and verifies fail-fast, split `isa` scope, and VG bounds on `azure-arm`
- x86_64 - reproduces and verifies full Lean/Kraken/VG/HOL bounds and checkpointing on `azure-x64`

## Closes

- [#3220](https://github.com/kixel-ai/rind/issues/3220)

## Related

- [Fix nightly prove/lean 6-hour timeout and partial verdict persistence](https://github.com/kixel-ai/rind/pull/3294) - writes each module's `kernel-replay` marker as it passes
- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - overarching proof-speed epic
