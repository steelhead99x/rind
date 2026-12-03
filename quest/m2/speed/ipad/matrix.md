# [M] The iPad A/B/C/D matrix says which gaps are DIT, which are the harness, and which are the kernels

## Goal

One clean Full run per build on both iPads (iPad Pro M4 and iPad mini A17 Pro) of `main`'s RindBench: rind's default build (A), the SHA-3 extension denied (B), DIT denied (C), both (D), and the sticky-DIT build (S), each with the `dit-toggle/*` and `dit-per-call/*` rows and every row steelhead99x/rind#259 to #266 cite, on a RindBench whose run thread no longer differs from the catalog's, recorded in `benchmarks/ipad-dit-matrix.md` with the routine each row took. It re-baselines those rows on `main` (the issues measured `0d907ec7`, before verified-garbage's SHA-512 routine and the DIT work landed) and answers, per row, whether the gap is the per-call toggle, the harness, DIT slowing the instructions, or the kernel.

## Plan

- RindBench, the app and its matrix script, moved to steelhead99x/moq-bench-game (`rindbench/`) on 2026-12-03. Its quest `quest/m2/rindbench/ipad-matrix.md` there brings the harness up to `main`: the run thread at `QOS_CLASS_USER_INITIATED` on iOS (`benchmarks/ipad-opt-leads.md` section 0 found the plain `std::thread` and file order alternating only between rounds), `rindbench/tools/ipad-dit-matrix.sh` building `origin/main` with S as a fifth build (`RIND_DEVBENCH_DIT=sticky`), the row IDs #259 to #266 cite checked in every run, and the missing `dit-per-call/*` twins.
- Here (agent, one PR): have the report record, once per run, whether `HaveSha3::check()` and `check_keccak()` selected the SHA-3 routines, through a probe here that compiles only under a measuring-only cfg (as `rind_cpu_disable` gates the deny variables), never in rind's default public API. Building RindBench with that cfg, recording the probe in its report, and moving its rind pin are the harness quest's, in moq-bench-game. And bring `admin/hw/ab devbench`, which reads the captures, up to `main`, where it still follows closed steelhead99x/rind#277:
  - read `main`'s row naming (RindBench's README, "DIT and SHA-3"): `rind` rows hold DIT, `dit-per-call/*` rows pay one toggle per call, and there are no `rind-dit-held` rows. The per-call toggle is a `dit-per-call/*` row minus the `rind` row it repeats in the same run; A's `rind` minus C's `rind` is DIT's own cost on the instructions;
  - accept `dit-toggle/hold-drop/rind` missing from C and D, which make no guard, and keep refusing any other row missing from a run;
  - take S (`--denies S=`, sticky) as a fifth label.
- Then the owner's run (only the owner has the iPads and the signing account): `RIND_DIR=<this checkout> HW_COLLECTOR_HOST=<Mac LAN address> rindbench/tools/ipad-dit-matrix.sh` from a steelhead99x/moq-bench-game checkout, on this PR's merged head, once that repository's harness quest has landed (see Waiting; only this run waits on it). The PR waits on it in its `## Waiting` as `Maintainer (PC):`, and the agent writes `benchmarks/ipad-dit-matrix.md` from the captured reports: per row the A, B, C, D, and S medians, the per-call twin where one exists, the per-round spread, and the fastest other library.
- Readings, with matched controls so no kernel is blamed for DIT or the reverse: the per-call toggle is the per-call twin minus the held row, and S's per-call twin should meet A's held row. DIT's cost on the instructions is A against C (with the SHA-3 routines) and B against D (scalar), so C near the fastest library only implicates the SHA-3 instructions if A against C shows a gap B against D does not. The SHA-3 routines' worth is A against B and C against D. Before a kernel quest attributes a gap to a routine, it times that routine directly (`benchmarks/ipad-opt-leads.md` section 5 step 2).
- If the QoS change alone closes a gap (A on the new harness against A on the old one, same device and day), say so in the doc and in the affected quests rather than tuning kernels for a harness effect.

## Hosts

- macos - Xcode builds of the five RindBench IPAs; the owner installs and runs them on the iPad Pro M4 (port 9101) and the iPad mini A17 Pro (port 9102)

## Waiting

- steelhead99x/moq-bench-game: only the owner's run waits: [steelhead99x/moq-bench-game#146](https://github.com/steelhead99x/moq-bench-game/pull/146), which adds RindBench and the harness quest `quest/m2/rindbench/ipad-matrix.md`, is merged, and then a later PR there deleting that quest is merged (check both with `gh pr view`); the probe and `admin/hw/ab devbench` work here can start before
