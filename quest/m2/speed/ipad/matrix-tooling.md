# [S] The iPad matrix tooling reads main: the SHA-3 routine probe and ab devbench

## Goal

The iPad matrix's captures can be read on `main`: a probe here records, once per run, whether `HaveSha3::check()` and `check_keccak()` selected the SHA-3 routines, and `admin/hw/ab devbench` reads RindBench's current rows and builds. The probe compiles only under a measuring-only cfg (as `rind_cpu_disable` gates the deny variables), never in rind's default public API.

## Plan

- RindBench, the app and its matrix script, lives in steelhead99x/moq-bench-game (`rindbench/`). Building RindBench with the probe's cfg, recording the probe in its report, and moving its rind pin past this quest's PR are that repository's harness quest's (`quest/m2/rindbench/ipad-matrix.md`), so this quest lands first and waits on nothing there.
- Bring `admin/hw/ab devbench` up to `main`, where it still follows closed steelhead99x/rind#277:
  - read `main`'s row naming (RindBench's README, "DIT and SHA-3"): `rind` rows hold DIT, `dit-per-call/*` rows pay one toggle per call, and there are no `rind-dit-held` rows. The per-call toggle is a `dit-per-call/*` row minus the `rind` row it repeats in the same run; A's `rind` minus C's `rind` is DIT's own cost on the instructions;
  - accept `dit-toggle/hold-drop/rind` missing from C and D, which make no guard, and keep refusing any other row missing from a run;
  - take S (`--denies S=`, sticky) as a fifth label.
- Test `admin/hw/ab devbench` on a synthetic capture with C and D missing `dit-toggle/hold-drop/rind`, and on one missing another row (refused). The owner's run is the [iPad matrix](/quest/m2/speed/ipad/matrix.md)'s.
