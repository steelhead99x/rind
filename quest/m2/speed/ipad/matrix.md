# [M] The iPad A/B/C/D matrix says which gaps are DIT, which are the harness, and which are the kernels

## Goal

One clean Full run per build on both iPads (iPad Pro M4 and iPad mini A17 Pro) of `main`'s RindBench: rind's default build (A), the SHA-3 extension denied (B), DIT denied (C), both (D), and the sticky-DIT build (S), each with the `dit-toggle/*` and `dit-per-call/*` rows and every row steelhead99x/rind#259 to #266 cite, on a RindBench whose run thread no longer differs from the catalog's, recorded in `benchmarks/ipad-dit-matrix.md` with the routine each row took. It re-baselines those rows on `main` (the issues measured `0d907ec7`, before verified-garbage's SHA-512 routine and the DIT work landed) and answers, per row, whether the gap is the per-call toggle, the harness, DIT slowing the instructions, or the kernel.

## Plan

- Harness first (agent, one PR): `benchmarks/ipad-opt-leads.md` section 0 found two differences that could make iPadOS M4 disagree with macOS M4 (`kixtop`, where `sha512/16KB` is 1.03× and `mlkem768-keygen` ties): the run thread (`rind-devbench/src/lib.rs`, `start`) is a plain `std::thread` with no QoS class while the catalog runs at `QOS_CLASS_USER_INITIATED`, and file order alternates only between rounds. Run the bench thread at `QOS_CLASS_USER_INITIATED` on iOS (`pthread_set_qos_class_self_np`, failing loud if it is refused). Have the report record, once per run, whether `HaveSha3::check()` and `check_keccak()` selected the SHA-3 routines, through a probe that compiles only under a devbench-only cfg (as `rind_cpu_disable` gates the deny variables), never in rind's default public API.
- Bring `admin/hw/ipad-dit-matrix.sh` and `admin/hw/ab devbench` up to `main`, where they still follow closed steelhead99x/rind#277:
  - build `origin/main` by default (keep `HW_PR_REV`), and copy the IPA path the builder prints rather than a hard-coded `RindBenchAll-v14.1-…` name;
  - add S as a fifth build through `RIND_DEVBENCH_DIT=sticky`, which gives it its own target directory and IPA name, and say five builds in the header;
  - read `main`'s row naming (`rind-devbench/README.md`, "DIT and SHA-3"): `rind` rows hold DIT, `dit-per-call/*` rows pay one toggle per call, and there are no `rind-dit-held` rows. The per-call toggle is a `dit-per-call/*` row minus the `rind` row it repeats in the same run; A's `rind` minus C's `rind` is DIT's own cost on the instructions;
  - accept `dit-toggle/hold-drop/rind` missing from C and D, which make no guard, and keep refusing any other row missing from a run;
  - list the row IDs the epic's quests need (the tables in #259 to #266, QUIC header protection and rustls bulk included), check every run reports them, and give the picker instructions the sections the app names today (`ML-KEM`, `ML-DSA`, and the rest, as `rind-devbench/src/ops.rs` lists them);
  - where a row #259, #264, #265, or #266 cites has no `dit-per-call/*` twin (SHA-1, MD5, the 1350 B digests and HMAC, SPAKE2+ verifier finish, ChaCha20-Poly1305 at 1350 B and 16 KB), add one in `rind-devbench/criterion-benches/`, the copy the app runs;
  - replace the printed next steps, which post on #277 and the issues, with: copy the run into rind-results' diag layout, and hand the captured reports to the agent for `benchmarks/ipad-dit-matrix.md`.
- Then the owner's run (only the owner has the iPads and the signing account): `HW_COLLECTOR_HOST=<Mac LAN address> admin/hw/ipad-dit-matrix.sh` on the merged head. The PR waits on it in its `## Waiting` as `Maintainer (PC):`, and the agent writes `benchmarks/ipad-dit-matrix.md` from the captured reports: per row the A, B, C, D, and S medians, the per-call twin where one exists, the per-round spread, and the fastest other library.
- Readings, with matched controls so no kernel is blamed for DIT or the reverse: the per-call toggle is the per-call twin minus the held row, and S's per-call twin should meet A's held row. DIT's cost on the instructions is A against C (with the SHA-3 routines) and B against D (scalar), so C near the fastest library only implicates the SHA-3 instructions if A against C shows a gap B against D does not. The SHA-3 routines' worth is A against B and C against D. Before a kernel quest attributes a gap to a routine, it times that routine directly (`benchmarks/ipad-opt-leads.md` section 5 step 2).
- If the QoS change alone closes a gap (A on the new harness against A on the old one, same device and day), say so in the doc and in the affected quests rather than tuning kernels for a harness effect.

## Hosts

- macos - Xcode builds of the five RindBench IPAs; the owner installs and runs them on the iPad Pro M4 (port 9101) and the iPad mini A17 Pro (port 9102)

## Related

- [rind-devbench times swole's benches](/quest/m2/bench/devbench-swole.md) - if it lands first, the matrix runs swole's rows under the same IDs, and the per-call twins go into rind-bench instead of the criterion copy
