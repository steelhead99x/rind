# Proof checks run fast on pushes and dev, with strict full verification on release gates

## Goal

`admin/prove` and `.github/workflows/prove.yml` run fast on hosted `ubuntu-24.04` pushes, 6-hour batches, and local iteration (parallelized HOL Light with per-proof caching, faster ML-DSA accumulate tactics, cached `hol_axioms`, and `--fast` Lean builds), while preserving strict verification (fresh-kernel replay and external Lean kernels, reusing only matching strict verdicts through the release cache and running strict verification on any miss) for release gates and truly uncached strict runs for weekly checks. Once every child lands (alongside [prove-lean-time-limit](/quest/m0/nightly-green/prove-lean-time-limit.md)), this epic's PR measures before and after wall times across `hol-light-*`, `lean`, and `bytes` on hosted `ubuntu-24.04`, updates the timing comments in `.github/workflows/prove.yml`, and confirms every job finishes comfortably inside its time and memory limits.

Non-goals: weakening release-gate soundness, moving async `main` batches off hosted `ubuntu-24.04` onto self-hosted agent hosts, or duplicating open PRs ([kixel-ai/rind#1172](https://github.com/kixel-ai/rind/pull/1172) for single `spec-server` build and scoped `admin/prove lean <Module>`, [kixel-ai/rind#1182](https://github.com/kixel-ai/rind/pull/1182) for split Aeneas extractions, and [kixel-ai/rind#1543](https://github.com/kixel-ai/rind/pull/1543) for external Lean kernels).

## Plan

- Baseline measured on hosted 4-core `ubuntu-24.04` runners in [run 47957956966](https://github.com/kixel-ai/rind/actions/runs/47957956966) (2026-12-07 / `2026-12-08T00:54Z`) and [run 47401553469](https://github.com/kixel-ai/rind/actions/runs/47401553469) (2026-12-04):
  - `hol-light-x86_64`: ~215 min (`11,978 s` sequential proofs; `mldsa_pointwise_acc_l7` 4,564 s, `l5` 1,933 s, `l4` 1,127 s).
  - `hol-light-aarch64`: ~165 min (`9,067 s` sequential proofs; `mldsa_pointwise_acc_l7` 3,629 s, `l4` 2,158 s, `l5` 1,769 s).
  - `hol-light-armv7`: ~65 min (`2,938 s` sequential proofs; `x25519_neon` 718 s, `sha256_armv4` 581 s).
  - `lean`: 66 to 90+ min (hitting the 90-minute timeout; duplicate Charon/Aeneas across `key` and `prove`, cold 3-thread `lake build`, `kernel-replay` ~10 min + 8.7 GiB RSS).
  - `bytes`: 28 to 48 min (cold `hol_axioms` build on every run).
- Three-tier caching and strictness model across all children:
  - **Fast (`push` / 6-hour `mode: push` / local `--fast`)**: runs `admin/prove --fast`, reading and writing per-proof HOL Light keys, `lean-fast-<hash>` (skipping `kernel-replay` and external Rust kernels), and hosted `actions/cache` for `.olean`s, Aeneas/`dalek` translations, and `hol_axioms`.
  - **Release gate (`release-checks.yml` / `sh/release-proved.sh` / `just release-check`)**: requires strict verdicts (`lean-<hash>` with `kernel-replay` and external kernels, every HOL Light proof verified, `bytes`, `cosim`), reusing matching strict cached verdicts when inputs are unchanged (preserving [release-checks speed](/quest/m0/release-checks/speed.md)'s ~20-minute aim) and running strict verification on any miss; never accepts a `lean-fast-<hash>` verdict.
  - **Weekly (`mode: full`, and pre-`one-nightly` nightly `schedule`)**: truly uncached strict run (reads no verdict or `hol_axioms` statement cache), rechecking every proof and replay from scratch and saving fresh strict keys on `main`.
- After every child lands (and [prove-lean-time-limit](/quest/m0/nightly-green/prove-lean-time-limit.md) has landed), measure one full uncached strict dispatch and one cached `--fast` push run on hosted `ubuntu-24.04`, record before/after wall times per job in the closing PR, and refresh the timing comments in `.github/workflows/prove.yml`.

## Related

- [prove-lean-time-limit](/quest/m0/nightly-green/prove-lean-time-limit.md) - owns the `--fast` Lean driver, translation deduplication, and hosted `.olean`/translation caching (kept in `Related` rather than `Required` because an epic's `Required` blocks its own children, and `hol-light-parallel`, `mldsa-pointwise-acc-tactics`, and `bytes-hol-axioms-cache` are independent of Lean)
- [spec-server-single-build](/quest/m0/spec-server-single-build.md) - links `spec-server` once per nightly run and adds scoped `admin/prove lean <Module>`
- [split-aeneas-extractions](/quest/m2/split-aeneas-extractions.md) - splits monolithic `Funs.lean` extractions per algorithm family
- [external-lean-kernels](/quest/m2/confidence/external-lean-kernels.md) - runs `nanoda_bin` and `con-ron` alongside `kernel-replay` in strict mode
- [release-checks speed](/quest/m0/release-checks/speed.md) - self-hosted release-gate runner policy and warm task cache
