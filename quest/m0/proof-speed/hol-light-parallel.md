# [M] Parallelize HOL Light proofs with proof_batch and per-proof cache keys

## Goal

`admin/prove hol-light` compiles each architecture's HOL Light base once and executes independent proofs concurrently across CPU cores using native OCaml Dynlink plugins and `Unix.fork()`, with tuned `OCAMLRUNPARAM` and per-proof cache keys (reused on pushes, 6-hour batches, and release-gate cache hits, bypassed on uncached weekly/full runs). On hosted 4-core `ubuntu-24.04`, `hol-light-armv7` drops well below its 75-minute limit (superseding raising the timeout to 150 minutes), `hol-light-aarch64` and `hol-light-x86_64` drop to the single slowest proof plus build overhead, and pushes touching one routine skip every unchanged proof.

Non-goals: changing any theorem statement or axiom set, weakening strict uncached checks, or refactoring `mldsa_pointwise_acc_l{4,5,7}` tactics (owned by [mldsa-pointwise-acc-tactics](/quest/m0/proof-speed/mldsa-pointwise-acc-tactics.md)).

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`), superseding the 2026-12-06 `hol-light-armv7-time-limit.md` timeout-raise plan:

- ✅ Place in `m0` as highest priority and reuse `thirdparty/s2n-bignum/tools/proof_batch/`'s architecture (`Proof_base` + parallel `.cmxs` Dynlink plugins + `Unix.fork()` worker pool + `Hol_lib.check_axioms ()` per child) with tuned `OCAMLRUNPARAM` and per-proof cache keys, superseding raising `hol-light-armv7`'s timeout from 75 to 150 minutes (rejected: keeping a single-threaded `.native` binary and raising timeouts; skipping slow ML-DSA proofs on pushes even when changed).
- ✅ Keep bare `admin/prove` strict by default (checking every proof uncached, still parallelized across cores) and add `--fast` so `prove.yml`'s `push` / 6-hour `mode: push` runs skip proofs whose per-proof key already passed on `main` (rejected: fast-by-default with `--strict`). Release checks (`release-checks.yml`) reuse only matching strict per-proof verdicts through Quest's task cache and run any missing proof strictly, while weekly `mode: full` runs bypass the cache completely.
- ✅ Keep async `main` pushes and scheduled `prove.yml` runs on hosted `ubuntu-24.04` (rejected: moving async proof runs onto self-hosted agent/queue hosts).

Approach:

1. **Parallel HOL Light runner (`admin/prove`):**
   - Today `hol_light()` (`admin/prove:702-731`) concatenates all proofs for an architecture into one `$arch.ml`, compiles one `$arch.native`, and executes all proofs sequentially on 1 core (`x86_64`: 11,978 s; `aarch64`: 9,067 s; `armv7`: 2,938 s in [run 47957956966](https://github.com/kixel-ai/rind/actions/runs/47957956966) and [run 47686764864](https://github.com/kixel-ai/rind/actions/runs/47686764864)).
   - Reuse `thirdparty/s2n-bignum/tools/proof_batch/` (`worker.ml`, `export_opens.ml`, and its shared-base `.cmxs` compilation pattern): compile each target's `base.ml` (and shared prerequisites such as `common/mlkem_mldsa.ml` where helpful) once into `Proof_base`, compile each proof (or dependent proof group) in `proofs/hol-light/objects.txt` as a `.cmxs` plugin in parallel, initialize `Hol_lib` + `Proof_base` once in the parent, and fork up to `RIND_PROVE_HOL_JOBS` (defaulting to available cores, capped to fit 16 GiB RAM on hosted `ubuntu-24.04`) workers that load their plugin and run `Hol_lib.check_axioms ()`.
   - **Prerequisite isolation in forked workers:** because forked children do not share HOL Light theorem state across processes, any proof that depends on theorems proved in another proof file (for example `armv7/vpaes_ctr32.ml` depending on `VPAES_ENCRYPT_CORE_CORRECT` from `armv7/vpaes_encrypt.ml`, plus `vpaes_set_encrypt_key.ml` and `vpaes_encrypt_key_to_bsaes.ml`) must either be bundled into the same worker unit in dependency order or load its prerequisites inside its own forked worker (or into `Proof_base`), never run in a separate child expecting state from a sibling worker.
   - Tune `OCAMLRUNPARAM` for HOL Light execution (benchmarking minor heap and GC overhead such as `s=4M,i=32M,o=150` vs default 256 KB minor heap on a representative subset before picking the setting) and print per-proof wall time and peak RSS.
   - Keep `hol_light_fork` running in parallel where multiple fork-changed s2n-bignum routines are checked.
2. **Per-proof cache keys (preserving `result_key`'s complete-input contract):**
   - Replace the single coarse per-arch key in `result_key` with per-proof (or per-dependent-group) keys so editing one routine or proof file under `rind/src/` or `proofs/hol-light/` skips every unchanged proof on that architecture.
   - Preserve `result_key`'s completeness contract (`admin/prove:653-666`): each per-proof key must hash the proof's (and its prerequisites') inlined `.ml`, **every extracted file the proof or its prerequisites read in `$dir/$arch`** (including `.bin`, `.o`, `.symbols`, `.offset`, and data files such as `sha256_armv4.symbols` so moving an entry label inside unchanged bytes invalidates the key), the `hol-light` dev shell derivation, the runner/workflow files, and `files_hash thirdparty/s2n-bignum` (keeping the fork hash guarantees no uninlined runtime read from `thirdparty/s2n-bignum` can be missed while still isolating all edits to `rind/src/` and `proofs/hol-light/` per proof). Keep a separate key for `hol_light_fork`.
   - Because each executed HOL Light proof runs full `Hol_lib.check_axioms ()`, a per-proof verdict is strict. In `prove.yml`, `push` / 6-hour `mode: push` runs and `release-checks.yml` look up each proof's key, run only uncached proofs in parallel, and save passing keys on `main`; weekly `mode: full` (and pre-`one-nightly` `schedule` / `workflow_dispatch`) runs bypass the cache, recheck every proof in parallel, and save fresh keys on `main`.
   - Also allow targeted local runs (e.g. `admin/prove hol-light x86_64 <proof>...`) so developers and agents can check one proof natively in seconds.
3. **Validation:**
   - Measure before/after wall time and peak RSS for `hol-light-armv7`, `hol-light-aarch64`, and `hol-light-x86_64` on dispatched hosted `ubuntu-24.04` runs (both cold strict and cached `--fast` with one proof edited) and update `.github/workflows/prove.yml`'s timing comments and `timeout-minutes`.
   - Verify a negative test: injecting an extra axiom or failing proof in a forked `.cmxs` child fails the parent with nonzero exit status.

## Closes

- [#1630](https://github.com/kixel-ai/rind/issues/1630)

## Related

- [mldsa-pointwise-acc-tactics](/quest/m0/proof-speed/mldsa-pointwise-acc-tactics.md) - cuts the 60 to 76 minute single-proof floor left after parallelization
- [prove-lean-time-limit](/quest/m0/nightly-green/prove-lean-time-limit.md) - adds `--fast` for Lean proofs and hosted caching
- [hol-light-fork-dependents](/quest/m2/confidence/hol-light-fork-dependents.md) - rerunning fork-dependent s2n-bignum proofs
