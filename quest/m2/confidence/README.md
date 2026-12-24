# Every primitive is tested as thoroughly as the best libraries test theirs

## Goal

Every primitive, on every backend and CPU tier, has published test vectors, a differential fuzz target, a differential test, and a constant-time check that also catches variable-time instructions. Mechanical checks guard what those cannot see: the assembly boundary, wiping, the portable backend, and the adapters' promises.

## Plan

Decided with the maintainer on 2026-11-07, in m3. Moved to m2 with the maintainer on 2026-11-09, after an audit of the whole tree: ✅ m2 (rejected: redefine m3 to hold assurance, move only the security check). Rescoped 2026-12-22 (maintainer, `/quest-plan` verification-first backlog audit): non-verification assurance tooling moved to `m4` (`coverage-gate-blame.md` moved immediately; `oss-fuzz.md` stays here only while open draft PR #1422 holds its claim, then moves to `m4`).

rind already has these:
- differential fuzz targets against aws-lc-rs, run weekly;
- Wycheproof and cross-checks against aws-lc-rs;
- Intel SDE CPU models for every x86_64 dispatch path;
- ctgrind, `admin/ct-sde`, and `admin/ct-qemu` for secret-dependent branches and addresses;
- `admin/ct-vartime`, in `just ci`, for variable-time instructions, which those three can't see.

[OSS-Fuzz](/quest/m2/confidence/oss-fuzz.md) moved here from m4 on 2026-11-21 (maintainer, /quest-plan), beside the 2026-11-21 audit's new fuzzing, sanitizer, constant-time, zeroing, and coverage children. Pure-Rust adapter fuzzers and a periodic full-workspace mutation sweep were considered and left out (rejected: low risk over already-fuzzed primitives; high host cost vs. the weekly diff sweep).

The 2026-11-09 audit found no exploitable bug and no panic reachable from public input, and planned the eleven children from the hostile-input fuzz target down: each is a hole it confirmed in the code that no test, fuzzer, or proof sees today.

Three coverage children joined on 2026-11-12, with the maintainer, from the nightly `coverage.yml` report: it measures only published code under the tests that call it, rind-aws-lc-rs runs aws-lc-rs's own tests, and every published function then runs under a test.

Two constant-time children joined on 2026-11-12, with the maintainer, from reading pyca/verified-garbage: Intel's MXCSR-dependent timing and DOITM, and Apple's DIT barrier.

Two children joined on 2026-11-14 from [the upstream-updates run](/quest/m1/upstream-updates.md): secret-branch checks for the portable-only targets, after libsodium's and RUSTSEC-2026-0426's compiler-inserted branches, and the HPKE revision's edge-case vectors.

Four children joined on 2026-11-18, with the maintainer (/quest-plan), after a survey of how other libraries verify themselves:
- an oracle sharing no code with rind, one quest for the differential tests and one for the fuzz targets, since aws-lc-rs runs the same s2n-bignum, mlkem-native, and mldsa-native code on the hot tiers;
- tests of the Lean specs against vectors and against rind;
- the removal of dudect, which adds noise and no signal.

[A one-off timing test on real Zen 5 and Zen 5c silicon](/quest/m4/ct-timing-zen5.md) joined on 2026-12-05 (contributor, /quest-plan); the maintainer confirmed it on 2026-12-09: one run by hand plus an ad hoc `admin/timing dudect` harness, with no workflow job.

Three proof-trust children joined on 2026-12-04 (maintainer, `/quest-plan`), ahead of the correctness blog post:
- independent Lean kernel checking beside `admin/kernel-replay.lean` (landed in [kixel-ai/rind#1543](https://github.com/kixel-ai/rind/pull/1543)). Rind now runs [kixel-ai/nanoda](https://github.com/kixel-ai/nanoda) weekly as an independent recheck (not a foundation) on Rind roots outside the VG audits and their importers.
- replacing `opaque rfcx25519` with a concrete, spec-tested RFC 7748 definition (landed in [kixel-ai/rind#1544](https://github.com/kixel-ai/rind/pull/1544));
- differentially testing `Rind/Core.lean`'s hand-written stdlib models against a checked-arithmetic `rustc` oracle and guarding where its definitions live through an elaborated `.olean` inventory (landed).

- Fix what a check finds in its own quest's PR when it's small; otherwise plan a follow-up.
- Slow suites run in their own workflows, not in `just ci`.
