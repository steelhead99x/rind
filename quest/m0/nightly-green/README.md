# rind's scheduled CI on main passes on every run

## Goal

Every suite that rind's scheduled batches run on `main` passes, so a red suite means a new break, not a known one. Batches are signal, and each red suite alerts on its own through `alert.yml`, which stays rind's alerting; releases gate on their own candidates' release checks ([release-checks](/quest/m0/release-checks/README.md)), not on batches. There is no quarantine list, so each failure below is fixed or its job deliberately removed. Once every child and requirement lands, this epic's own PR shows seven consecutive days in which every suite run that completed on `main` passed, listing each workflow's (or, once [one-nightly](/quest/m0/nightly-green/one-nightly.md) lands, each suite's) runs and conclusions. It counts only runs that tested something: the batch step's self-cancelled skips and pending runs a newer tick replaced are listed apart and are neither passes nor failures, while a job cancelled by its time limit counts as a failure. It files a quest for any new red run instead of closing over it.

Non-goals: making the suites faster beyond what fitting their time limits needs, and changing what any suite checks.

## Plan

Planned 2026-11-30 (`/quest-plan`, unattended), from the maintainer's cross-repo CI planning session in kixel-ai/dotfiles the same day, and reworked 2026-12-01 to the maintainer's release model ([kixel-ai/quest#1154](https://github.com/kixel-ai/quest/pull/1154)): ✅ suites run on `main` in 6-hour batches scoped to what changed, as signal and per-suite alerts; ✅ each release candidate runs its own release checks, which is how a red suite now blocks a release.

Scheduled runs on `main`, 2026-11-23 to 2026-11-30, and what each failure was (failing jobs from `gh api .../actions/runs/<id>/jobs`, errors from `gh run view --job <id> --log-failed`):

- `asan` 0/2: gone. [kixel-ai/rind#974](https://github.com/kixel-ai/rind/pull/974) folded it into `sanitizers` on 2026-11-25.
- `mutants` 0/1 (cancelled, about 2,600 job-minutes a run): gone. [kixel-ai/rind#1208](https://github.com/kixel-ai/rind/pull/1208) deleted mutation testing on 2026-11-29.
- `dart-libraries` 5/7 and `python` 5/7: fixed. Both were red every day from 2026-11-13 to 2026-11-25 because the bindings no longer compiled against rind's renamed modules (`unresolved import rind::ecdsa`, `maturin failed ... cargo metadata`), and build's `dart-ios` failed the same way on 2026-11-25. [kixel-ai/rind#1028](https://github.com/kixel-ai/rind/pull/1028) fixed them; both passed every run since 2026-11-26. One `python` wheel (`x86_64-apple-darwin`, [run 45323492446](https://github.com/kixel-ai/rind/actions/runs/45323492446)) also failed on crates.io downloads over SecureTransport, once in 30 days.
- `sanitizers` 3/5, and `build`'s `ubuntu-24.04-arm` row on 2026-11-27 and 2026-11-28: fixed. `rind-openssl`'s `ctgrind::ml_dsa` failed on the runner's OpenSSL older than 3.5 ([run 46090578148](https://github.com/kixel-ai/rind/actions/runs/46090578148)), from [kixel-ai/rind#1053](https://github.com/kixel-ai/rind/pull/1053); [kixel-ai/rind#1173](https://github.com/kixel-ai/rind/pull/1173) fixed it, and both passed on 2026-11-28 and 2026-11-29.
- `build` on 2026-11-25: fixed. `heap_scratch::rsa_oaep` failed on `windows-latest`, `qemu (s390x)` and `qemu (armv6)` ([run 45529048180](https://github.com/kixel-ai/rind/actions/runs/45529048180)); [kixel-ai/rind#1014](https://github.com/kixel-ai/rind/pull/1014), which landed as that run started, fixed it.
- `prove` on 2026-11-25: fixed. A `spec-tests` row hit its 90-minute limit before the five-way split; the rows now take 27 to 41 minutes.
- `prove` pushes on 2026-11-30: fixed, but noted here because the nightly runs the same jobs. `lean` failed on Aeneas's translation of the derived `Clone` from [kixel-ai/rind#1227](https://github.com/kixel-ai/rind/pull/1227) ([run 46332910918](https://github.com/kixel-ai/rind/actions/runs/46332910918)), fixed by [kixel-ai/rind#1256](https://github.com/kixel-ai/rind/pull/1256). `keys` failed in `admin/apple-bytes` on an `X86_64_RELOC_SIGNED_1` relocation from 03:25 to 15:37 ([run 46452526891](https://github.com/kixel-ai/rind/actions/runs/46452526891)), fixed by [kixel-ai/rind#1277](https://github.com/kixel-ai/rind/pull/1277).

Still red, on causes this epic's quests and requirements own:

- `build` 3/7, latest [run 46324616672](https://github.com/kixel-ai/rind/actions/runs/46324616672): `i686-windows` fails `zeroing::mlkem` on X-Wing, and `build (windows-latest, stable)` and `build (ubuntu-latest, nightly)` kill `voprf::tests::largest_batch` at nextest's 900-second bound on the AVX-512-denied tier.
- `coverage` 2/7: the `gate` job has failed against the baseline since 2026-11-26, and since 2026-11-29 the `measure (ubuntu-24.04-arm, armv7)` row fails X-Wing's zeroing too ([run 46325235411](https://github.com/kixel-ai/rind/actions/runs/46325235411)).
- `prove`: `cosim` hit its 45-minute limit in 5 of 19 runs on `main` since 2026-11-27.

## Required

- [coverage-gate-baseline](/quest/m0/coverage-gate-baseline.md) - the coverage gate's baseline failure

## Related

- [hol-light-parallel](/quest/m0/proof-speed/hol-light-parallel.md) - fixes `hol-light-armv7`'s 75-minute time-limit failure ([kixel-ai/rind#1630](https://github.com/kixel-ai/rind/issues/1630)) by parallelizing HOL Light across cores
- [release-checks](/quest/m0/release-checks/README.md) - what gates releases now
- [merge-gate-batching](/quest/m0/ci-speed/merge-gate-batching.md) - moves checks off the merge queue into the batched runs this epic keeps green
