# [S] Benchmark report refresh, before rind 0.5.0 is released

## Goal

`BENCHMARKS.md`, and with it the README's heatmap, is regenerated on every host in `admin/bench-report`'s `HOSTS` shortly before `rind` 0.5.0 is released, and every new gap (including the Apple M5 Pro Mini's 32-byte ChaCha20-Poly1305 gap from [kixel-ai/rind#1426](https://github.com/kixel-ai/rind/pull/1426)) is triaged, unblocking the `rind` 0.5.0 minor release (currently [kixel-ai/rind#1212](https://github.com/kixel-ai/rind/pull/1212), or the `stable` `release-plz` 0.5.0 PR once [release-gate](/quest/m0/release-checks/release-gate.md) cuts over), [kixel-ai/rind#1302](https://github.com/kixel-ai/rind/pull/1302), and [kixel-ai/rind#1426](https://github.com/kixel-ai/rind/pull/1426).

## Plan

Decided with the maintainer on 2026-11-09: ✅ refresh the benchmark report once before each minor release (rejected: at the end of each milestone; leaving it stale). `CONTRIBUTING.md`'s Releases section holds the `rind` 0.5.0 minor-version release PR (currently [kixel-ai/rind#1212](https://github.com/kixel-ai/rind/pull/1212) on `main`, or the corresponding `release-plz` PR on `stable` after [release-gate](/quest/m0/release-checks/release-gate.md) lands) until this refresh lands. Carried forward from `quest/m2/bench/report-refresh.md` at `2cd5bd023^` (deleted by [kixel-ai/rind#991](https://github.com/kixel-ai/rind/pull/991) after the 0.4 refresh).

- Run `admin/bench-report collect` for every host in `admin/bench-report`'s `HOSTS` (`nixos`, `desktop` P-cores and E-cores, `fedora`, `mini` via background-band isolation, `kixtop`, `ovh-iad`, `ovh-sea`), then `admin/bench-report render --from DIR`. Review the diff for regressions and triage gaps above 10% into follow-up issues or recorded reasons in `benchmarks/gaps.toml`, which `render` requires.
- Reproduce and classify the Apple M5 Pro Mini's 32-byte ChaCha20-Poly1305 gap exposed during [kixel-ai/rind#1426](https://github.com/kixel-ai/rind/pull/1426) (149.24 ns vs ring's 129.98 ns = 1.15x, compared to 151.19 vs 149.37 ns = 1.01x previously; check whether [602f497c](https://github.com/kixel-ai/rind/commit/602f497c2ab1151adea9647e53c9e0086a9a3aa3)'s benchmark buffer alignment change accounts for ring's speedup) and record its disposition (decided 2026-12-02, maintainer, [kixel-ai/rind#1426#issuecomment-7355299671](https://github.com/kixel-ai/rind/pull/1426#issuecomment-7355299671)).
- Drop each `benchmarks/gaps.toml` entry that says the next refresh measures or rechecks it once this run's data shows it closed.
- Every host except `kixtop` must give a quiet, successful result: rerun any noisy, busy, failed, or unreachable host until it does, since `render --from` preserves stale data for missing hosts. If `kixtop` stays offline, note it in the PR and keep its last data.
- Settled rules (do not reopen): each host on its native path; libraries rind, aws-lc-rs, ring, RustCrypto with dalek, graviola, libcrux, OpenSSL, and pyca/verified-garbage; a ✓ only where a published proof covers the whole computation run on that host; speed bar of the fastest permissively licensed source usable from Rust at symmetric sizes 32 B, 128 B, 256 B, 512 B, 1200 B, 1350 B, and 16 KB (plus 64 B and 8 KB for hashes); 1.10x threshold for `gaps.toml` triage.
- Recheck `README.md`'s opening performance claims against the new results and update `CONTRIBUTING.md:153` if needed so future refreshes reference both git history and `BENCHMARKS.md#updating-this-report`.
- Recurrence: when this PR finishes, delete this file with `quest rm`; the next run goes at this same path (`quest/m2/bench/report-refresh.md`), gated on the next breaking minor release PR (0.6.0), carrying forward this Plan (settled rules, host list, and gap-triage process) from git history, and recurring before every minor release while `rind` ships minor versions.

## Closes

- [#1374](https://github.com/kixel-ai/rind/issues/1374)
