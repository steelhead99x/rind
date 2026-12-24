# [M] Constant time holds on real Zen 5 and Zen 5c silicon

## Goal

Once, on real hardware, a statistical timing test measures rind's AVX-512, VAES, and IFMA constant-time paths and their portable counterparts on a mobile Zen 5 CPU. It runs on a full Zen 5 core and on a Zen 5c core, with A/A controls that show its false-positive rate. A leak that reproduces is reported privately, as [SECURITY.md](/SECURITY.md) says, and fixed through that advisory. This is not a CI job. The SDE, QEMU, valgrind, and BINSEC trace checks stay as they are.

## Plan

Decided 2026-12-05 (contributor steelhead99x, /quest-plan; the maintainer confirmed it on 2026-12-09, below; later moved to `m4/` as a contributor-hardware wait): ✅ plan it in confidence (rejected: verified-garbage, whose leakage contracts replace trace harnesses with proofs instead of measuring hardware; drop).

This reopens a maintainer decision, which the 2026-12-09 decision below settles. On 2026-11-18 the maintainer removed dudect ([kixel-ai/rind#915](https://github.com/kixel-ai/rind/pull/915), "dudect is removed; Marvin stays"; this epic's README calls it "noise and no signal"). The reasons given:

- it was statistical on shared GitHub runners, and no commit showed it finding anything;
- ctgrind, BINSEC, `admin/ct-sde`, `admin/ct-qemu`, and `admin/ct-vartime` already check deterministically for the leaks rind's constant-time rule names.

The same decision named what the removal gave up: "a measurement on real hardware, which could catch a timing effect outside those models, such as a microarchitectural one". This quest asks for that measurement, scoped to avoid the noise that ended dudect:

- one run, by hand, on dedicated cores, not a weekly job on shared runners;
- A/A controls, so noise shows up as noise rather than as a finding.

Mobile Zen 5 is a new microarchitectural case, since it splits each 512-bit instruction into two 256-bit halves (see [the companion speed quest](/quest/m5/speed/zen5-mobile-512.md)). SDE traces cannot see effects inside the core, such as data-dependent timing in the split execution or in IFMA's multipliers. `admin/ct-vartime` lists only the instructions vendors document as variable-time.

Host and isolation: the same laptop and reservation as the speed quest, an AMD Ryzen AI 9 HX 470. Take two whole Zen 5 cores (for example CPUs 2-3/14-15) and two whole Zen 5c cores (10-11/22-23), reserved locally by the laptop's owner with the cgroup method `admin/bench-report collect` uses ([kixel-ai/rind#1103](https://github.com/kixel-ai/rind/pull/1103), with E-core reservation per [kixel-ai/rind#1234](https://github.com/kixel-ai/rind/pull/1234)). Pin the timed thread to one logical CPU and leave its SMT sibling idle. Record the frequency, the platform profile, and the load with each run.

Method: dudect's fixed-vs-random Welch t-test, using the harness from git history. `rind-timing/src/dudect.rs` and `cases.rs` at `227f8119d^` were added in [kixel-ai/rind#483](https://github.com/kixel-ai/rind/pull/483). Use the cycle counter `rind-timing/src/clock.rs` already keeps for Marvin.

- For each case, run an A/A control (both classes the same fixed secret) on the same core, before and after the A/B run.
- Report |t| against dudect's 4.5 threshold, with percentile cropping.
- A case counts as a leak only if it crosses the threshold on two separate runs while its A/A controls stay below it.
- Run each case on both core types.

Primitives. Only operations whose secret the API lets the test set, as before #915. Key generation and encapsulation are out.

- AVX-512/VAES: AES-GCM seal and open on the 512-bit VAES short-record kernel and on VG's ≥ 9 KB kernel (the key is the secret class; the nonce, AAD, and length stay fixed, since they are public). The old harness's AES-GCM cases use 1347 B, below `VG_FROM` (9216 B, `rind/src/low/x86_64/aes_gcm.rs`), so also run them at 9216 B or more to reach VG's kernel.
- AVX-512 IFMA: ChaCha20-Poly1305 open (VG's IFMA path); X25519 shared secret and Ed25519 signing; RSA-2048 signing (VG's IFMA CRT). RSA-OAEP decryption stays Marvin's (`admin/timing marvin`), run once on each core type as part of this quest.
- ML-KEM-768 decapsulation on VG's AVX-512 path, in two cases: the ciphertext varied (valid against invalid, for the implicit-rejection branch); and the rejection secret `z` fixed against random, with `d` and so the public key held fixed (`DecapsulationKey::from_seed` takes `d || z`) and an invalid ciphertext held fixed.
- Portable: the same operations in a separate build with `--cfg rind_portable` (TESTING.md's portable row), so the portable backend is measured on the same silicon. `RIND_CPU_DISABLE_*` alone would leave the x86_64 backend's assembly in place, such as RSA's Montgomery multiplication.

Deliverable, one PR:

- the results (|t| per case per core type, with A/A controls) in a short section of docs/audit/overview.md's timing-tests paragraph, plus TESTING.md's matching text;
- the restored harness (from `227f8119d^`) as an ad hoc `admin/timing dudect` subcommand with no workflow job, so anyone can rerun it on a new CPU.

Decided 2026-12-09 (maintainer, /quest-run): run once and keep the ad hoc harness (rejected: commit only the results; drop the quest). With no scheduled run, the noise that ended dudect in [kixel-ai/rind#915](https://github.com/kixel-ai/rind/pull/915) costs nothing.

If a leak reproduces, report it privately through the repository's Security tab, as [SECURITY.md](/SECURITY.md) says, before anything public. Keep its details out of docs/audit/overview.md, TESTING.md, quests, issues, and pull requests until the advisory is coordinated, and fix it through that advisory. A clean result is recorded as a clean result on this one CPU, not as a general guarantee.

Recurrence: none. A rerun on another microarchitecture is a new quest, planned only if this run finds something or the maintainer asks for one.

## Waiting

- steelhead99x: run the one-off Zen 5 and Zen 5c dudect and Marvin timing measurements on their AMD Ryzen AI 9 HX 470 laptop with owner-reserved cores, and post the results (or report privately via SECURITY.md if a leak reproduces). Check for a PR implementing `admin/timing dudect` and the `docs/audit/overview.md` results.

## Related

- [Mobile Zen 5 measures its 512-bit kernels and both core types](/quest/m5/speed/zen5-mobile-512.md) - same host, core reservation, and kernel list
