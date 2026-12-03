# [S] Audit what full unmarked Wycheproof runs add under ctgrind

## Goal

`admin/ctgrind` and `.github/workflows/ctgrind.yml` either run Wycheproof with secret marking (`--features __ctgrind`) where it adds constant-time coverage, or trim/drop redundant unmarked Memcheck Wycheproof runs whose memory-safety paths native sanitizers already cover, cutting weekly CI time without losing real coverage.

## Plan

`admin/ctgrind:97-104` runs `cargo nextest run -p rind --test wycheproof` without `--features __ctgrind` because the Wycheproof harness compares secret outputs directly. Without `__ctgrind`, all `secret_slice`/`into_secret` calls in `rind` compile as no-ops, so Valgrind performs zero constant-time taint checking and only runs slow Memcheck (on weekly portable debug, PKCS#1 verify took 1,692 s and OAEP decrypt took 1,630 s in [run 46164017862](https://github.com/kixel-ai/rind/actions/runs/46164017862/job/141037425334), plus dedicated `armv7 (wycheproof, debug/release)` jobs in `ctgrind.yml`).

- Audit what malformed input classes, refusal paths, cleanup paths, and memory-access paths unmarked Wycheproof under Valgrind catches that `sanitizers.yml` (ASan/MSan/UBSan), Miri, and the marked unit tests under `admin/ctgrind` do not already cover.
- Evaluate two improvements based on the audit:
  - Marking selected Wycheproof operations under `--features __ctgrind` with explicit declassification of public output comparisons (only if Wycheproof vectors exercise secret-dependent code paths the marked unit tests miss).
  - Keeping only minimal representative refusal/cleanup vectors under Memcheck (or removing unmarked Wycheproof from `ctgrind.yml` altogether if sanitizers already cover every memory-safety path) while retaining the full Wycheproof corpus in native functional and sanitizer runs.
- Measure before-and-after runtime on the portable debug and armv7 `ctgrind.yml` jobs, and update `TESTING.md` to match.

## Closes

- [#1344](https://github.com/kixel-ai/rind/issues/1344)
