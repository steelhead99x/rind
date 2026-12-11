# [M] Add --fast Lean proof driver, deduplicate translations, and cache hosted Lake builds

## Goal

`.github/workflows/prove.yml`'s hosted `lean` job completes reliably and quickly within `ubuntu-24.04`'s 90-minute and 16 GiB RAM limits on `main` pushes and scheduled runs by adding a `--fast` proof-driver mode to `admin/prove`, eliminating duplicate Charon/Aeneas translation on push misses, and caching Lake `.olean`s and translations on hosted runners, while keeping strict verification (fresh-kernel replay and future external Rust kernels) mandatory on release gates, `workflow_dispatch`, and weekly `mode: full` runs (plus pre-`one-nightly` `schedule` runs).

Non-goals: weakening release-gate soundness, moving async `main` runs off hosted `ubuntu-24.04` onto self-hosted runners, or duplicating already-landed work ([kixel-ai/rind#1172](https://github.com/kixel-ai/rind/pull/1172) for scoped `admin/prove lean <Module>` and [kixel-ai/rind#1182](https://github.com/kixel-ai/rind/pull/1182) for split Aeneas extractions) or open PR [kixel-ai/rind#1543](https://github.com/kixel-ai/rind/pull/1543) (external Lean kernels).

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`):

- ✅ Update this quest (in `m0`, closing [kixel-ai/rind#1595](https://github.com/kixel-ai/rind/issues/1595)) to own the `--fast` Lean driver, Charon/Aeneas deduplication, and hosted `.olean`/translation caching, with `bytes`/`hol_axioms` caching in a separate quest (bytes-hol-axioms-cache) (rejected: keeping `prove-lean-time-limit.md` untouched and adding a separate Lean caching quest; folding `bytes` caching into this quest).
- ✅ Keep bare `admin/prove` strict by default (running `admin/kernel-replay.lean`, future external Rust kernels `nanoda_bin`/`con-ron`, and full checks) and add `--fast` for `prove.yml`'s `push` (and future 6-hour batch) mode and local developer iteration, skipping `kernel-replay` and external Rust kernels while reusing cached `.olean`s and `~/.cache/rind/translations` (Aeneas and `dalek`) (rejected: making bare `admin/prove` fast by default with `--strict`; keeping `kernel-replay` in the fast driver).
- ✅ Keep async `main` pushes and scheduled runs on hosted `ubuntu-24.04`, while `release-checks.yml` runs on self-hosted `public` runners per [speed](/quest/m1/release-checks-speed.md) (rejected: moving async `prove.yml` pushes onto self-hosted agent/queue hosts).

Baseline (hosted 4-core / 16 GiB `ubuntu-24.04`, [run 47957956966](https://github.com/kixel-ai/rind/actions/runs/47957956966) and [run 47401553469](https://github.com/kixel-ai/rind/actions/runs/47401553469)):

- `prove.yml`'s `lean` job runs `admin/prove key lean` (~7 to 10 min) and then `.github/actions/prove` runs `admin/prove lean` again on a miss, redoing Charon and `rind_isa` (~8 to 11 min) because hosted runners lack `~/.config/artifact-cache/url`.
- Cold `dalek` takes ~11 min, cold 3-thread `lake build` takes 35 to 45+ min, and `kernel_replay` adds ~10 min (it ran one chunk per CPU, since `lean --run` ignores `LEAN_NUM_THREADS`; `admin/prove` now passes `lean -j` sized by memory, and one worker alone peaks at 14 GiB and takes 54 min on a 32-thread host, [lean-memory-sizing](https://github.com/kixel-ai/rind/pull/1772)), pushing the job past its 90-minute timeout and 16 GiB RAM budget.

Approach:

1. **`--fast` mode in `admin/prove`:**
   - Add `--fast` to `admin/prove` (leaving bare `admin/prove` and `admin/prove lean` strict by default).
   - Under `--fast`, `admin/prove lean` still runs all quote checks, `rind_isa`, `admin/lean-modules`, `dalek` (via cache when `Cargo.lock` and `proofs/elliptic-curve` are unchanged), `lake build` (Lean's built-in C++ kernel still checks every changed module during elaboration), `test-hol-axioms.lean`, and `SimdVectors.lean`, but skips `kernel_replay` (and future external Rust kernels from [external-lean-kernels](/quest/m2/confidence/external-lean-kernels.md)).
   - Document `--fast` in `admin/prove`'s usage header, `CONTRIBUTING.md`, and `proofs/README.md` for local iteration.
2. **Eliminate duplicate translation + add hosted `actions/cache`:**
   - Stop `prove.yml`'s `lean` job from running Charon/Aeneas and `rind_isa` twice on push cache misses (compute the key once, or pass the prepared translations/key directly into the prove step when the key misses).
   - Cache `~/.cache/rind/translations` (Aeneas + `dalek`) and Lake's `.olean` artifact cache (`~/.cache/lake` / `proofs/.lake/build`) via `actions/cache` on hosted runners (using restore-keys so incremental pushes re-elaborate only changed Lean modules instead of all ~300 `Rind.*` modules).
   - On strict runs, confirm the `lean` job's `LEAN_NUM_THREADS: "4"` replay neither OOMs nor times out on `ubuntu-24.04` (locally, one worker peaked at 14 GiB in 54 min and four at 22.6 GiB in 32 min, while the runner's memory sizing alone would pick one), measuring wall time and peak RSS, or move strict replay to a larger runner.
3. **Key strict vs fast on workflow mode and keep release gates strictly verified:**
   - Select fast vs strict by mode rather than hardcoding the `schedule` event (coordinate `prove.yml`'s `inputs.mode` with [one-nightly](/quest/m0/nightly-green/one-nightly.md) so whichever lands first defines `mode: push | strict | full` and the second reuses it): before `one-nightly` lands, `push` runs `--fast` while `schedule` and `workflow_dispatch` (including `just release-check`) run strict uncached; once `one-nightly` lands, scheduled 6-hour batches invoke `prove.yml` with `mode: push` (`--fast`), weekly runs invoke `mode: full` (strict uncached, reading no verdict cache), and `release-checks.yml` requires strict verdicts (`lean-<hash>`, reusing matching strict cache hits per [speed](/quest/m1/release-checks-speed.md) and running strict verification on any miss).
   - Separate `--fast` pass keys (`lean-fast-<hash>`) from strict pass keys (`lean-<hash>`): a `--fast` run skips if either `lean-<hash>` or `lean-fast-<hash>` hit, runs `--fast` on a miss, and saves `lean-fast-<hash>`. A strict release-gate run skips ONLY on `lean-<hash>` (never `lean-fast-<hash>`), runs strict mode on a miss, and saves `lean-<hash>`. Weekly `mode: full` runs read no verdict cache and save fresh `lean-<hash>` on `main`.
   - Update `sh/release-proved.sh` (until [release-gate](/quest/m0/release-checks/release-gate.md) deletes it) so a release never publishes on a `--fast` push pass alone without strict `kernel-replay` verification (requiring a strict `prove.yml` run on `main`, or accepting a passing `release-check` strict dispatch / running `kernel-replay` before publish).
4. **Validation:**
   - Measure before/after wall time and peak RSS on dispatched hosted `ubuntu-24.04` runs for both `--fast` (warm incremental and cold) and strict (`mode: full` / `workflow_dispatch`) modes, and verify `sh/release-proved.sh` rejects a `--fast`-only pass.

## Closes

- [#1595](https://github.com/kixel-ai/rind/issues/1595)

## Related

- [proof-speed](/quest/m0/proof-speed/README.md) - overarching proof speedup epic
- [external-lean-kernels](/quest/m2/confidence/external-lean-kernels.md) - runs `nanoda_bin` and `con-ron` alongside `kernel-replay` in strict mode only
- [release-checks](/quest/m0/release-checks/README.md) - self-hosted release verification suite
- [one-nightly](/quest/m0/nightly-green/one-nightly.md) - folds `prove` into the unified scheduled batch
