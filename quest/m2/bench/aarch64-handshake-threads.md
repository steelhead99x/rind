# [S] The threaded handshake rows scale the same way every run on Neoverse-N2

## Goal

The weekly bench's `rustls-*-handshake-threads` rows on aarch64 measure how each provider's handshakes scale across the runner's CPUs, so `rustls-full-handshake-threads/*` either closes its gap to aws-lc-rs on the aarch64 and no crypto tiers or records why it stays, and `benchmarks/gaps.toml`'s entry pointing here goes.

## Plan

- Decided 2026-11-29 (maintainer, [kixel-ai/rind#1217](https://github.com/kixel-ai/rind/pull/1217#issuecomment-7264947023)): ✅ keep this quest (rejected: record the threaded handshake rows as a harness artifact in `benchmarks/gaps.toml` with a reason).
- Found by the weekly bench's first swole run, [run 46185734689](https://github.com/kixel-ai/rind/actions/runs/46185734689), and reproduced by the dispatched [run 46236457564](https://github.com/kixel-ai/rind/actions/runs/46236457564): on the 4-CPU Neoverse-N2 runners rind's threaded full handshake took 149 to 167 µs against aws-lc-rs's 97 to 110 (1.50 to 1.55×), though its single-thread full handshake is 0.80× aws-lc-rs's (273 against 340 µs).
- The pattern looks like the harness, not rind: several rows run at about half of four-way scaling, a different set each library. rind's full handshake scales 1.8× and ring's 1.9×, while aws-lc-rs's scales 3.5×; aws-lc-rs's resumed handshake scales 1.9× while rind's and ring's scale 3.6×. Criterion's run before swole scaled rind's full handshake 3.9× on the same runner type. Other tiers are no cleaner, only free of a gap: on armv7 every library's threaded full handshake took its single-thread time (rind 1458 against 1442 µs, aws-lc-rs 2554 against 2547), so none scaled at all, and the threaded resumed rows scale 1.8 to 3.8× across x86_64, aarch64, and armv7, with no library consistently ahead. Compare every tier's threaded rows, not aarch64's alone.
- Start with how swole schedules a threaded benchmark (`Reservation::spread` and its narrow and widen passes in `crates/cargo-swole/src/bench.rs`) against `rind-bench/benches/rustls.rs`'s `Pool`, which sizes itself from `available_parallelism()` at setup and splits each sample's iterations across its threads: log each sample's iteration count and the CPUs each thread ran on. Fix whichever side is wrong, in swole upstream if it is there.
- If the scaling turns out real, find what serializes rind's full handshake across threads on aarch64 (the system RNG and the DIT guard each thread holds are where rind and aws-lc-rs differ) and fix it or record the reason in the gap's entry.
