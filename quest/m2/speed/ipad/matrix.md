# [M] The iPad A/B/C/D matrix says which gaps are DIT, which are the harness, and which are the kernels

## Goal

One clean Full run per configuration on both iPads (iPad Pro M4 and iPad mini A17 Pro) of rind's default build (A), with the SHA-3 extension denied (B), with DIT denied (C), and both (D), plus `dit-toggle/*` and every `rind-dit-held` row, on a RindBench build whose run thread no longer differs from the catalog's, recorded in `benchmarks/ipad-dit-matrix.md` with the routine each row took. It answers, per row of steelhead99x/rind#259 to #266, whether the gap is the per-call toggle, the harness, DIT slowing the instructions, or the kernel.

## Plan

- Harness first (agent, one PR): `benchmarks/ipad-opt-leads.md` section 0 found two differences that could make iPadOS M4 disagree with macOS M4 (`kixtop`, where `sha512/16KB` is 1.03× and `mlkem768-keygen` ties): the run thread (`rind-devbench/src/lib.rs`, `start`) is a plain `std::thread` with no QoS class while the catalog runs at `QOS_CLASS_USER_INITIATED`, and file order alternates only between rounds. Run the bench thread at `QOS_CLASS_USER_INITIATED` on iOS (`pthread_set_qos_class_self_np`, failing loud if it is refused), and have the report record, once per run, whether `HaveSha3::check()` and `check_keccak()` selected the SHA-3 routines and whether FEAT_SB is present (the device block already lists FEAT_SB; the routine choice needs a public probe or a devbench-only cfg, not a new public rind API).
- `admin/hw/ipad-dit-matrix.sh` builds `refs/pull/277/head` by default, a closed PR whose rows landed through steelhead99x/rind#305. Default it to `origin/main` (keep `HW_PR_REV`), and add a fifth build, `RUSTFLAGS='--cfg rind_dit_sticky'`, so sticky against held separates the toggle from the rest on the same device, as the comment on steelhead99x/rind#259 of 2026-11-23 asks.
- Then the owner's run (only the owner has the iPads and the signing account): `HW_COLLECTOR_HOST=<Mac LAN address> admin/hw/ipad-dit-matrix.sh` on the merged head. The PR waits on it in its `## Waiting` as `Maintainer (PC):`, and the agent writes `benchmarks/ipad-dit-matrix.md` from the captured reports: per row the A, B, C, D, sticky, and held medians, per-round spread, the other libraries' fastest, and the reading the issues' comments set out (C near the fastest: DIT slows the instructions; B faster than A: the SHA-3 routine loses to scalar on Apple; A near B: the hardware path may not run; sticky equal to held: the gap is the toggle alone).
- If the QoS change alone closes a gap (A after it against A before it, same device and day), say so in the doc and in the affected quests rather than tuning kernels for a harness effect.
- The PR comments its result on nothing; the quests that need it read `benchmarks/ipad-dit-matrix.md`.

## Hosts

- macos - Xcode build of the four RindBench IPAs; the owner installs and runs them on the iPad Pro M4 (port 9101) and the iPad mini A17 Pro (port 9102)

## Related

- [rind-devbench times swole's benches](/quest/m2/bench/devbench-swole.md) - if it lands first, the matrix runs swole's rows under the same IDs
