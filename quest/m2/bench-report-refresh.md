# [S] Benchmark report refresh, before rind 0.6.0 is released

## Goal

`BENCHMARKS.md`, and with it the README's heatmap, is regenerated on every host in `admin/bench-report`'s `HOSTS` shortly before `rind` 0.6.0 is released, and every new gap is triaged, unblocking the `rind` 0.6.0 minor release PR.

## Plan

Decided with the maintainer on 2026-11-09: ✅ refresh the benchmark report once before each minor release (rejected: at the end of each milestone; leaving it stale). `CONTRIBUTING.md`'s Releases section holds the `rind` 0.6.0 minor-version release PR until this refresh lands. Carried forward from the 0.5.0 refresh ([kixel-ai/rind#1480](https://github.com/kixel-ai/rind/pull/1480)).

- Run `admin/bench-report collect` for every host in `admin/bench-report`'s `HOSTS`, including both core types on `desktop`, then `admin/bench-report render --from DIR`. Review the diff for regressions and triage gaps above 10% into follow-up issues or recorded reasons in `benchmarks/gaps.toml`, which `render` requires.
- Before triaging a gap or regression on a shared host (`fedora`, `nixos`, `desktop`, `mini`), compare it with a second collection of the same commit: in the 0.5.0 refresh, `fedora`'s first run, with 16 other CPUs busy, showed VRF-P256 1.5 to 1.6× slower and three gaps that its quieter second run did not.
- Drop each `benchmarks/gaps.toml` entry that says the next refresh measures or rechecks it once this run's data shows it closed.
- Every host except `kixtop` must give a quiet, successful result: rerun any noisy, busy, failed, or unreachable host until it does, since `render --from` preserves stale data for missing hosts. If `kixtop` stays offline, note it in the PR and keep its last data.
- Settled rules (do not reopen): each host on its native path; libraries rind, aws-lc-rs, ring, RustCrypto with dalek, graviola, libcrux, OpenSSL, and pyca/verified-garbage; a ✓ only where a published proof covers the whole computation run on that host; speed bar of the fastest permissively licensed source usable from Rust at symmetric sizes 32 B, 128 B, 256 B, 512 B, 1200 B, 1350 B, and 16 KB (plus 64 B and 8 KB for hashes); 1.10x threshold for `gaps.toml` triage.
- Recheck `README.md`'s opening performance claims against the new results.
- One-off for this refresh: add the `since`-gated full `benchmarks/verified.toml` entries that [kixel-ai/rind#1740](https://github.com/kixel-ai/rind/pull/1740)'s notes promise, with `since` naming its squash commit on `main`, for ML-KEM-512 and ML-KEM-1024 encapsulation (x86_64 AVX2 and `!avx2`, aarch64) and aarch64 `!sha3` ML-KEM-768 and X-Wing encapsulation, keeping the `assumed` entries for older results; drop this bullet from the rewritten file.
- Recurrence: when this PR finishes, rewrite this file for the next minor release at this same path (`quest/m2/bench-report-refresh.md`), carrying forward this Plan, recurring before every minor release while `rind` ships minor versions.
