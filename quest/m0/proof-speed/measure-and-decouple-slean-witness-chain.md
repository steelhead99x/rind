# [S] Measure 8-thread slean nightly build and decouple witness import chain if it still bottlenecks

## Goal

Measure `slean`'s cold build in the first post-[#3258](https://github.com/kixel-ai/rind/pull/3258) + post-[#3294](https://github.com/kixel-ai/rind/pull/3294) nightly `prove / lean` run on `main` (at 8 threads) and, if the `HpkeWitnesses` → `ChaCha20Poly1305Audit` → `Checks.*Witnesses` import chain still materially bottlenecks nightly wall time, decouple `ChaCha20Poly1305Audit` from `HpkeWitnesses` across `X86_64` and `Aarch64` without losing proof or audit coverage; otherwise retire this quest with the measured numbers.

Non-goals: refactoring witness imports before post-`#3258` 8-thread nightly data exists, weakening proof or witness-audit coverage, editing host-side runner `async.slice` / `CPUWeight=20` config in this repository (file an infra follow-up if CPU sharing dominates), or duplicating `lake env` / `.olean` reload or `kernel-replay` term-blowup work in [eliminate-replay-lake-env-and-olean-reloads](/quest/m0/proof-speed/eliminate-replay-lake-env-and-olean-reloads.md) and [profile-kernel-replay-term-blowup](/quest/m0/proof-speed/profile-kernel-replay-term-blowup.md).

## Plan

Decided 2027-01-01 (Maintainer, `/quest-import` `#3302`): ✅ plan a sequenced `[S]` quest under `quest/m0/proof-speed/` gated on [fix-nightly-prove-lean-timeout](/quest/m0/proof-speed/fix-nightly-prove-lean-timeout.md) ([PR #3294](https://github.com/kixel-ai/rind/pull/3294)) and the first post-[#3258](https://github.com/kixel-ai/rind/pull/3258) nightly `prove / lean` run to measure 8-thread `slean` first, and decouple `ChaCha20Poly1305Audit` from `HpkeWitnesses` only if the witness chain still dominates (rejected: closing `#3302` immediately before post-`#3258` nightly data; leaving `#3302` untriaged; refactoring witness imports unmeasured now; folding into `#3294` or `#3305`).

Verified evidence in current `main`:
- Nightly [53033962846](https://github.com/kixel-ai/rind/actions/runs/53033962846) ran at `f3d549ff2fa2928a0811dbd1001116c678eb7541` with `RIND_PROVE_BUILD_THREADS=4` (and no `RIND_PROVE_SLEAN_THREADS`), so `slean` saturated `3.9 / 4` threads (`97.5%`), not `3.9 / 8`. [PR #3258](https://github.com/kixel-ai/rind/pull/3258) (`3770a1ba3`) subsequently raised `RIND_PROVE_SLEAN_THREADS=8` in `.github/workflows/prove.yml:594-607` and `admin/lean_cache.py:80,173-174`; no post-`#3258` nightly has run yet.
- The `2,768 s` cold 8-thread `slean` figure in `admin/prove_lib/lake.py:39-44` was measured on unloaded `azure-arm`. On `azure-x64`, shared-host CPU throttling (`async.slice` `CPUWeight=20`, referenced in [azure-bench-workflow](/quest/m5/azure-bench-workflow.md)) lives outside this repo and must be separated from Lean DAG serialization when diagnosing nightly wall time.
- Genuine import chain on `main`: `proofs/Rind/X86_64/HpkeHacl.lean:2-4` and `proofs/Rind/X86_64/HpkePanicFree.lean:2-3` → `proofs/Rind/X86_64/HpkeWitnesses.lean:2-8` → `proofs/Rind/X86_64/ChaCha20Poly1305Audit.lean:5,141-161` (imports `HpkeWitnesses` for 6 one-line `witness.hpke.*` wrappers: `sender_seal_spec`, `sender_seal_separate_spec`, `recipient_open_spec`, `recipient_open_separate_spec`, `first_seal`, `first_open`) → `proofs/Rind/X86_64/Checks/HpkeWitnesses.lean:9` and `proofs/Rind/X86_64/Checks/ChaChaWitnesses.lean:3`. The same coupling exists in `proofs/Rind/Aarch64/ChaCha20Poly1305Audit.lean:5,154-173` (imported by `proofs/Rind/Aarch64/Checks/HpkeWitnesses.lean:2` and `proofs/Rind/Aarch64/Checks/ChaChaWitnesses.lean:3`), while `HpkePanicFree`, `HpkeHacl`, and `HpkeWitnesses` are copied from `X86_64` to `Aarch64` via `proofs/copies.toml:267,282`. In addition, `Checks/ChaChaWitnesses.lean` currently reaches `x25519_shared_secret`, `p256_shared_secret`, `p384_shared_secret`, and `MlKemCoding.from_message_bits_spec` (`proofs/Rind/X86_64/Checks/ChaChaWitnesses.lean:36-38,74` and `proofs/Rind/Aarch64/Checks/ChaChaWitnesses.lean:35-37,40`) transitively through `ChaCha20Poly1305Audit` → `HpkeWitnesses`.
- `proofs/Rind/X86_64/AnyKeyWitness.lean:2-3` is imported only by `proofs/Rind/X86_64/Checks/AgreementWitnesses.lean:3` and is not on the HPKE → ChaCha audit chain.

Implementation steps:

1. **Measure a genuinely cold 8-thread `slean` build after `#3258` + `#3294`:**
   - Download the nightly `prove / lean` log once (`gh api repos/kixel-ai/rind/actions/runs/<id>/logs > run.zip`) and record how many modules were actually built vs restored from the synced `artifacts.kixel.quest` Lake cache (since [PR #3258](https://github.com/kixel-ai/rind/pull/3258) also syncs `slean`'s cache on the persistent `azure-x64` runner), along with total `slean` wall time, sum of module times, effective thread utilization out of 8, and the tail-module build timeline.
   - Only base the decision on a run that actually rebuilt the HPKE/ChaCha witness chain from scratch; if the first post-`#3258` nightly had warm cache hits on those modules, time a cold 8-thread build with an empty `slean` `LAKE_CACHE_DIR` on `azure-x64` (or wait for an uncached weekly `mode: full` run).
   - Separate shared-host CPU contention (`async.slice` `CPUWeight=20` on `azure-x64`) from Lean DAG serialization: compare the observed nightly per-module and total `slean` wall time against an unloaded 8-thread cold build on `azure-x64` (or check concurrent runner load during the nightly window). If host CPU sharing dominates rather than the Lean import DAG, file an infra follow-up issue instead of churning Lean proof modules.
2. **Decide whether decoupling is justified:**
   - Note that `Checks/HpkeWitnesses` will still import both `HpkeWitnesses` (waiting on `HpkeHacl` → `HpkeWitnesses`) and `ChaCha20Poly1305Audit` on both architectures (`proofs/Rind/X86_64/Checks/HpkeWitnesses.lean:9`, `proofs/Rind/Aarch64/Checks/HpkeWitnesses.lean:2`); decoupling lets `ChaCha20Poly1305Audit` build in parallel with (overlap) the HPKE chain instead of serializing after `HpkeWitnesses` (so `ChaCha20Poly1305Audit` leaves the HPKE critical path only to the extent it overlaps and finishes no later than `HpkeWitnesses`), and lets `Checks/ChaChaWitnesses` build without waiting on HPKE.
   - If the measured cold 8-thread wall time of `ChaCha20Poly1305Audit` and `Checks/ChaChaWitnesses` no longer materially bottlenecks the tail, retire this quest (delete this file in a PR closing `#3302`) and record the measured numbers in the PR body.
3. **If `ChaCha20Poly1305Audit` / `Checks/ChaChaWitnesses` still materially bottleneck the tail, decouple `ChaCha20Poly1305Audit` from `HpkeWitnesses`:**
   - Move the 6 one-line `witness.hpke.*` wrappers (`sender_seal_spec`, `sender_seal_separate_spec`, `recipient_open_spec`, `recipient_open_separate_spec`, `first_seal`, `first_open`) out of `proofs/Rind/X86_64/ChaCha20Poly1305Audit.lean:141-161` and `proofs/Rind/Aarch64/ChaCha20Poly1305Audit.lean:154-173` into `Checks/HpkeWitnesses.lean` (or a thin HPKE-audit bridge module imported only by `Checks/HpkeWitnesses.lean`, respecting `proofs/copies.toml:267,282`), add `import Rind.*.HpkeWitnesses` directly to `Checks/HpkeWitnesses.lean`, and drop `public import Rind.*.HpkeWitnesses` from both `ChaCha20Poly1305Audit.lean` files.
   - Move the four unrelated `#check_witness` lines (`x25519_shared_secret`, `p256_shared_secret`, `p384_shared_secret`, and `MlKemCoding.from_message_bits_spec`) out of `proofs/Rind/X86_64/Checks/ChaChaWitnesses.lean:36-38,74` and `proofs/Rind/Aarch64/Checks/ChaChaWitnesses.lean:35-37,40` into the corresponding agreement and ML-KEM check files so `Checks/ChaChaWitnesses` does not re-import agreement or ML-KEM proofs.
   - Verify identical `#check_witness` and audit coverage across both `X86_64` and `Aarch64` (`admin/audit`, `just prove lean --changed`, and `just ci`).
   - Record before/after cold 8-thread `slean` wall times and tail-module durations in the PR body.

## Hosts

- linux - runs `slean` cold builds and Lean verification on `azure-x64`
- x86_64 - matches the nightly `prove / lean` runner (`azure-x64`)

## Required

- [Fix nightly prove/lean 6-hour timeout and partial verdict persistence](/quest/m0/proof-speed/fix-nightly-prove-lean-timeout.md) - wait for [PR #3294](https://github.com/kixel-ai/rind/pull/3294) to land so post-`#3294` nightly replay and `slean` build timings are measured together

## Scheduled

- 2027-01-02 - wait for the first post-[#3258](https://github.com/kixel-ai/rind/pull/3258) nightly `prove / lean` run on `main` (8 `slean` threads) before measuring

## Closes

- [#3302](https://github.com/kixel-ai/rind/issues/3302)

## Related

- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - parent proof-speed epic tracking nightly `prove / lean` wall times
- [Eliminate repeated lake env startups and per-module .olean reloads across Lean replay and audits](/quest/m0/proof-speed/eliminate-replay-lake-env-and-olean-reloads.md) - sibling quest covering replay/audit startup overhead
- [Profile per-module kernel-replay term blowups after per-module replay lands](/quest/m0/proof-speed/profile-kernel-replay-term-blowup.md) - sibling quest covering post-`#3294` per-module replay profiling
