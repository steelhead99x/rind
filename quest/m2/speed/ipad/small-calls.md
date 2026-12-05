# [S] The iPads' small-call gaps are measured as the DIT toggle, and the barrier and coalescing decisions are taken on those numbers

## Goal

For the rows that close when DIT is held (32 B and 64 B AEAD, digests, HMAC, HKDF, and QUIC header protection from steelhead99x/rind#259; SHA-256, SHA-1, and HMAC-SHA256 at 1350 B from #264; SPAKE2+ verifier finish from #265; ChaCha20-Poly1305 and XChaCha20-Poly1305 from #266), BENCHMARKS.md or `benchmarks/apple-dit-barrier.md` states the measured cost of one toggle on each iPad, shows that the sticky or held build meets the fastest library on each row, and records the owner's decision on the barrier sequence and on `rind_dit_autohold`; any row the toggle does not explain gets its own cause.

## Plan

- Read `benchmarks/ipad-dit-matrix.md`, on `main`'s naming: `rind` rows hold DIT and `dit-per-call/*` rows pay one toggle per call. One toggle with no work is `dit-per-call/dit-toggle/verify-empty` minus `dit-toggle/verify-empty` (35.3 ns on the M1 Pro, against 31 to 56 ns derived on the iPads by subtraction). Each listed row's per-call twin minus its held row should be that times its number of entries (one per public call since steelhead99x/rind#305; a 1350 B digest through `Context` pays two, `update` and `finish`, against one for the one-shot rows of #288). The sticky build's per-call twins should meet the held rows, if the toggle is all there is. The held rows against the fastest library say what is left once the toggle is gone.
- The decisions the epic keeps open until device numbers exist (owner, 2026-11-23: Apple's barrier sequence and the guard API as the only cross-call coalescing stand until then), which this quest puts to the owner with the numbers in its PR's `## Waiting`:
  - the barrier: keep Apple's `sb` / `dsb nsh; isb sy` (the default since steelhead99x/rind#306) or change it, from the default against RindBench's `RIND_DEVBENCH_DIT=nobarrier` and `isb` builds (steelhead99x/moq-bench-game's `rindbench/`), which the owner runs on both iPads beside the matrix's A (the `dit-toggle/*` and per-call rows are enough);
  - coalescing: the guard API stays the only cross-call answer, or `rind_dit_autohold` becomes the default on Apple, from autohold against sticky and a pointer-heavy caller workload, as `benchmarks/apple-dit-coalescing.md` sets out.
- Document `Dit::batch` / `Dit::with` for many small calls (QUIC packets, per-record AEAD) where BENCHMARKS.md lists these rows, with the held numbers beside them.
- Residuals to check, not assume: QUIC AES header protection with DIT held on the M4 was 3.7 ns against aws-lc-rs's 2.7 ns (A17 Pro level). If the matrix confirms a gap over 10% on both iPads, revive the deleted plan of `quest/m2/speed/aarch64-quic-hp-direct.md` (dropped in `b870d7352` when the report hosts stopped showing it): a direct call to the AES routine instead of the indirect one. SHA-256 at 64 B with DIT held was 4.8% behind graviola on the M4. ChaCha20-Poly1305 at 16 KB on the A17 Pro was 12% behind OpenSSL with DIT held, and rustls bulk 6.5%: not the toggle; if the matrix's clean run keeps it over 10%, file it as an issue with the numbers rather than widening this quest.

## Hosts

- macos - reads the owner's iPad Pro M4 and iPad mini A17 Pro runs; any barrier change is re-measured there

## Required

- [The iPad matrix](/quest/m2/speed/ipad/matrix.md) - the toggle, sticky, and held numbers per row

## Closes

- [#259](https://github.com/steelhead99x/rind/issues/259)
- [#264](https://github.com/steelhead99x/rind/issues/264)
- [#265](https://github.com/steelhead99x/rind/issues/265)
- [#266](https://github.com/steelhead99x/rind/issues/266)
