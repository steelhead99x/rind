# [M] Cortex-A72 runs s2n-bignum's alt2 Keccak-f for lone states, if it measures faster

## Goal

On Cortex-A72 (the Raspberry Pi 4 and CM4), a lone Keccak-f1600 state runs s2n-bignum's proven `sha3_keccak_f1600_alt2` instead of `sha3_keccak_f1600`, if the A72 check in the Plan shows `main` still loses to aws-lc-rs on SHA3-256 there and `_alt2` closes it. Every other core keeps the routine it runs now, the SHA-3 ✓ keeps covering every core, and docs/benchmarks.md's numbers show no regression. If the check shows [kixel-ai/rind#884](https://github.com/kixel-ai/rind/pull/884) and [kixel-ai/rind#851](https://github.com/kixel-ai/rind/pull/851) already cover it, this quest's PR records the measurement in ALGORITHMS.md and deletes the quest.

## Plan

[steelhead99x/rind#223](https://github.com/steelhead99x/rind/pull/223) (`perf/a72-keccak-alt2`, a fork PR) carries the work. It was written against a base that has #884's four-way hybrid, but the evidence below predates a rerun on `main` with #851, so the first step is a measurement, not a merge.

Measured in #223, ns per permutation, median of 5 rounds, a standalone harness linking each routine:

| core | `sha3_keccak_f1600` | `_alt2` | aws-lc `KeccakF1600_hw` |
|---|---|---|---|
| Cortex-A72 (Pi 4) | 1322.5 | 884.9 | 867.0 |
| Cortex-A76 (Pi 5) | 389.0 | 484.0 | 444.9 |
| Cortex-A78AE (Jetson Orin) | 485.9 | 555.6 | 554.9 |

`_alt2` is 1.49x faster on the A72 and 1.24x and 1.14x slower on the A76 and A78AE, so only the A72 can take it. End to end on the Pi 4 (before = #223's base, after = its head, one pinned core, interleaved, median of 5, µs; the ratio is rind's time over aws-lc-rs's): SHA3-256 of 16 KB 163.14 to 110.27 (1.511x to 1.021x), of 32 B 1.444 to 1.013 (1.205x to 0.844x), ML-KEM-768 key generation 66.70 to 59.60 (1.069x to 0.954x), encapsulation 67.34 to 60.38 (1.012x to 0.907x), decapsulation 42.84 to 36.71 (0.581x to 0.496x).

Why #884 and #851 may not cover it: #884's hybrid takes four states at once, and #851 made SHA-3 run rind's code off Apple's cores, but the sponge absorbs and squeezes one state at a time (a SHA3-256 of 16 KB runs about 120 permutations, so 0.44 µs saved each is about 52 of the 55 µs gap to aws-lc-rs), and one to three states still run one at a time on the scalar routine. Why they might: if the "before" column above already included both, it is settled; if it was taken before #851 or #884 merged, `main` may differ.

Decided 2026-11-29 (maintainer, /quest-run): the threshold and scope after the check: ✅ A, a 5% bar on the A72 only (rejected: B a 10% bar, C widening to unmeasured cores after measuring each).

Decision rule, measured on a Cortex-A72 at `main` and at `main` plus only #223's Keccak change (not its ML-KEM SHAKE batching or its SHA-3 harness, which would otherwise be credited to `_alt2`), ported onto the exact `main` commit used for the control, both variants through the same harness, interleaved, one pinned core, a same-run aws-lc-rs baseline, `bench` run for `sha3` and `mlkem` only (`gh workflow run bench --ref <branch> -f benches='sha3 mlkem'` where a runner exists, else by hand on the Pi 4):

- Take it if, on the A72, SHA3-256 of 16 KB at `main` is at least 5% slower than with `_alt2`, and no ML-KEM-768 operation or SHA3-256 of 32 B gets slower. #223's numbers are 32%, 30%, and 10 to 14%.
- Refuse it, delete this quest, and record the numbers in ALGORITHMS.md's Keccak-f list otherwise, such as when `main` is within 5% of `_alt2` on SHA3-256 of 16 KB or an ML-KEM-768 operation or SHA3-256 of 32 B gets slower: the weight of a MIDR-keyed dispatch, a second Lean branch, and an axiom is not worth less than that.
- Either way the A76 and A78AE rows stay as they are: neither runs `_alt2`.

If taken, #223's Keccak change lands as it carries it, without its ML-KEM SHAKE batching or SHA-3 harness:

- `admin/parse-asm` imports `sha3_keccak_f1600_alt2` into `rind/src/low/aarch64/`. It is scalar base Armv8, compiled for the A72, and already vendored. s2n-bignum proves it correct (`SHA3_KECCAK_F1600_ALT2_SUBROUTINE_CORRECT`) and constant time (`SHA3_KECCAK_F1600_ALT2_SUBROUTINE_SAFE`); under PR #2560's rules, because aarch64 SHA-3 is a live `✓` row, landing `_alt2` requires **local HOL Light proof replay** for `SHA3_KECCAK_F1600_ALT2_SUBROUTINE_CORRECT` ([replayed upstream proofs](/proofs/docs/hol-light.md#replayed-upstream-proofs)), `admin/prove bytes`, and tracking `_SAFE` under the separate CT badge/column. aws-lc's `keccak1600-armv8` is 2% faster on the A72 but unverified, so it is not taken.
- `cpu::keccak_alt2` picks it only when `MIDR_EL1` names Cortex-A72 on a host known homogeneous (a mixed A72 and A53 host such as an RK3399 keeps the existing routine, since a process can migrate off the core it was identified on), cached, with `RIND_CPU_DISABLE_keccak_alt2` and `RIND_CPU_FORCE_keccak_alt2` as for the other overrides and `RIND_TEST_MIDR=a72` as a fixture. `sha3_keccak_f1600_mux` dispatches to it and `sha3_keccak_nof4_f1600` runs one to three states through that dispatch; four states keep #884's hybrid.
- Lean, so the ✓ keeps covering every core (note the extra TCB cost for an unbenchmarked stepping; confirm the win is worth adding a 7th live `✓` HOL axiom): generate the `_alt2` axiom via `admin/hol-axioms`, keep `KeccakDispatch.lean`/`FunsExternal.lean` changes minimal, refresh transitive-closure hash-pinned CODEOWNERS review in `HUMAN_REVIEWED_FOUNDATIONS` (so the new generated axiom and dispatch branch appear verbatim on `aarch64 sha3`'s audit page), and verify `admin/prove lean --changed` passes with the axiom list growing by that one generated contract only.
- `admin/ctgrind` forces `_alt2` in its narrow pass and each pass asserts which kernel ran (`detects_the_expected_cpu`). ct-qemu and BINSEC do not force it; ctgrind covers it because valgrind runs it natively on an A72.
- ALGORITHMS.md's Keccak-f list, docs/platforms.md, and docs/benchmarks.md say the A72 runs it, with the table above.

## Waiting

- steelhead99x: the A72 check, on the Raspberry Pi 4 they hold, since an agent has no A72 host. Options: (A) run the decision rule's interleaved comparison of `main` against `main` plus only #223's Keccak change, on the exact control commit and through the same harness and post both tables in the quest's PR; (B) lend the maintainer SSH access to the Pi 4 for the run. Recommendation: A, because #223's base is not `main` and the rule needs the `main` column; without it the quest could land a dispatch that #884 and #851 already made redundant. Check: the PR body holds the two tables.
