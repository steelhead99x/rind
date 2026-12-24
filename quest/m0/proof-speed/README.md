# [S] Proof checks run fast on pushes and dev, with strict full verification on release gates

## Goal

`admin/prove` and `.github/workflows/prove.yml` run fast on pushes to `main`, daily batches, and local iteration (parallelized HOL Light with per-proof caching, faster ML-DSA accumulate tactics, cached `hol_axioms`, pruned owned VG proofs, per-module `main`-only `actions/cache` `kernel-replay` verdict caching in `.tmp/prove/keys/lean.d`, and Mathlib-free `spec-server`), while producing real strict verdicts (fresh `kernel-replay` on every uncached module plus a full compiled axiom-allowlist audit, every HOL Light proof verified, `bytes`, `cosim`) that release gates reuse directly, plus truly uncached weekly strict runs (`mode: full`) and weekly `Rind`-only `nanoda_bin`. After the [Lean runner measurements](/TESTING.md#strict-lean), this quest's PR measures before and after wall times across `hol-light-*`, `bytes` and `lean` on their actual `main` runners, updates the timing comments in `.github/workflows/prove.yml`, and confirms every job finishes comfortably inside its time and memory limits.

Non-goals: weakening release-gate soundness, changing runner placement, or duplicating open PRs ([kixel-ai/rind#1172](https://github.com/kixel-ai/rind/pull/1172) for single `spec-server` build and scoped `admin/prove lean <Module>`, [kixel-ai/rind#1182](https://github.com/kixel-ai/rind/pull/1182) for split Aeneas extractions).

## Plan

- Baseline measured on hosted 4-core `ubuntu-24.04` runners in [run 47957956966](https://github.com/kixel-ai/rind/actions/runs/47957956966) (2026-12-07 / `2026-12-08T00:54Z`) and [run 47401553469](https://github.com/kixel-ai/rind/actions/runs/47401553469) (2026-12-04):
  - `hol-light-x86_64`: ~215 min (`11,978 s` sequential proofs; `mldsa_pointwise_acc_l7` 4,564 s, `l5` 1,933 s, `l4` 1,127 s).
  - `hol-light-aarch64`: ~165 min (`9,067 s` sequential proofs; `mldsa_pointwise_acc_l7` 3,629 s, `l4` 2,158 s, `l5` 1,769 s).
  - `hol-light-armv7`: ~65 min (`2,938 s` sequential proofs; `x25519_neon` 718 s, `sha256_armv4` 581 s).
  - `lean`: 66 to 90+ min (hitting the 90-minute timeout; duplicate Charon/Aeneas across `key` and `prove`, cold 3-thread `lake build`, `kernel-replay` ~10 min). Measured separately on a 32-thread local host, the replay peaks at 14 GiB with one worker and 25 GiB with one per CPU.
  - `bytes`: 28 to 48 min (cold `hol_axioms` build on every run).
- Decided 2026-12-17 (maintainer, [kixel-ai/rind#2198](https://github.com/kixel-ai/rind/pull/2198)): a push to `main` no longer checks Lean unless it lands a release PR. The Sunday run, dispatches and release pushes check it, so per-module Lean verdicts serve release pushes and daily `mode: push` batches, not every push.
- Decided 2026-12-23 (maintainer, [kixel-ai/rind#2636](https://github.com/kixel-ai/rind/pull/2636)): ✅ nightly Lean reuses per-module verdicts, and Sunday's `mode: full` rechecks everything (rejected: replaying every module each night).
- Unified `main`-only per-unit caching and strictness model (settled 2026-12-14, `/quest-plan` + `/quest-advice`, retiring the separate `lean-fast-<hash>` replay-skipping tier):
  - **Incremental strict (`push` / daily `mode: push`)**: restores per-proof HOL Light keys (`hol-light-<arch>.d`), per-module Lean verdicts (`lean.d`), and `hol_axioms` strictly from `main`'s `actions/cache`, replays/verifies every changed unit with fresh `kernel-replay`, audits all compiled modules against the axiom allowlist, and saves real strict `lean-<hash>` and `hol-light-*` verdicts on `github.ref == 'refs/heads/main'`.
  - **Release gate (`release-checks.yml` / `sh/release-proved.sh` / `just release-check`)**: requires strict verdicts (`lean-<hash>` with fresh `kernel-replay` and a full compiled axiom-allowlist audit, every HOL Light proof verified, `bytes`, `cosim`), reusing matching `main`-saved strict cached verdicts when inputs are unchanged (preserving [release-checks speed](/quest/m4/release-checks-speed.md)'s ~20-minute aim) and running strict verification on any miss.
  - **Weekly (`mode: full`)**: truly uncached strict run (reads no verdict or `hol_axioms` statement cache), rechecking every proof and replay from scratch, saving fresh strict keys on `main`. Keep weekly nanoda separate in `nanoda.yml`.
- After the [Lean runner measurements](/TESTING.md#strict-lean), measure one full uncached strict dispatch (including cached upstream HOL Light proof replays from [replayed upstream proofs](/proofs/docs/hol-light.md#replayed-upstream-proofs)) and one cached release push or `mode: push` batch, record before/after wall times per job in the closing PR, and refresh the timing comments in `.github/workflows/prove.yml`.

## Related

- [release-checks speed](/quest/m4/release-checks-speed.md) - self-hosted release-gate runner policy and warm task cache
