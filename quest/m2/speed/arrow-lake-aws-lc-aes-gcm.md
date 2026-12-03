# [S] Compare aws-lc-rs and rind AES-GCM kernels on Arrow Lake P-cores and E-cores

## Goal

Paired P-core and E-core measurements on `desktop` (Arrow Lake) identify the AES-GCM kernel `aws-lc-rs` dispatches on Arrow Lake and compare it directly against rind's BoringSSL VAES AVX2 kernel under identical rind glue (at 32 B, 1350 B, 16 KB, and full 16 KiB rustls bulk transfers), establishing whether any kernel change preserves P-core and short-message wins.

Non-goal: re-evaluating verified-garbage's AES-GCM kernel on Arrow Lake P-cores (handled separately in [arrow-lake-vg-aes-gcm](/quest/m2/speed/arrow-lake-vg-aes-gcm.md) and [kixel-ai/rind#1181](https://github.com/kixel-ai/rind/pull/1181)).

## Plan

Found by the dual-core-type desktop collection in [kixel-ai/rind#1413](https://github.com/kixel-ai/rind/pull/1413) (at `af913bd0`): on Arrow Lake E-cores, rind takes 1.14 to 1.15x `aws-lc-rs` for AES-256-GCM seal/open at 1350 B, 1.23 to 1.36x for AES-128/256-GCM seal/open at 16 KB, and 1.22 to 1.25x for rustls bulk transfers, while rind beats `aws-lc-rs` on P-cores.

Decided 2026-12-02 (maintainer, [kixel-ai/rind#1413#issuecomment-7354973938](https://github.com/kixel-ai/rind/pull/1413#issuecomment-7354973938)): ✅ compare the `aws-lc-rs` and rind AES-GCM kernels on both core types, including full 16 KiB TLS records (rejected: keeping the recorded gap reason without comparison).

- Identify the exact AES-GCM assembly kernel `aws-lc-rs` dispatches on Arrow Lake (VAES + VPCLMULQDQ, no AVX-512).
- Benchmark that kernel against rind's BoringSSL `aes_gcm_{enc,dec}_update_vaes_avx2` kernel under identical rind glue on `desktop`'s reserved P-cores and E-cores: AES-128 and AES-256 seal and open at 32 B (short-message control), 1350 B, and 16 KB, plus end-to-end rustls bulk transfers using full 16 KiB TLS records (checking in-place behavior and record boundaries).
- Record per-core-type, per-operation, and per-size timings and evaluate whether adopting another kernel (or keeping BoringSSL) preserves P-core and short-message wins without disproportionate dispatch or proof cost; update `benchmarks/gaps.toml` with the outcome (or file a follow-up switch issue if warranted).

## Hosts

- linux - `desktop` is the Arrow Lake hybrid host

## Related

- [arrow-lake-vg-aes-gcm](/quest/m2/speed/arrow-lake-vg-aes-gcm.md) - separate verified-garbage comparison on Arrow Lake P-cores

## Closes

- [#1469](https://github.com/kixel-ai/rind/issues/1469)
