# [S] A/B test OpenSSL AVX-IFMA for RSA-2048 signing on Arrow Lake

## Goal

A controlled `OPENSSL_ia32cap` A/B measurement on `desktop` (Arrow Lake) establishes whether AVX-IFMA accounts for OpenSSL 3.5.9's E-core lead in RSA-2048 PKCS#1 and PSS signing (1.41 to 1.42x faster than rind on E-cores, while rind leads 0.86 to 0.89x on P-cores), before considering a new AVX-IFMA RSA tier in rind.

Non-goal: implementing an AVX-IFMA RSA tier without first confirming AVX-IFMA attribution and P-core neutrality.

## Plan

Found by the dual-core-type desktop collection in [kixel-ai/rind#1413](https://github.com/kixel-ai/rind/pull/1413) (at `af913bd0`), supplying the new E-core evidence that [the speed epic's README](/quest/m2/speed/README.md) asked for before revisiting an Arrow Lake AVX-IFMA RSA tier. On Arrow Lake (`AVX-IFMA` without `AVX-512`), rind skips `IfmaCrt` and `RsazAvx512` (`rind/src/low/x86_64/cpu.rs:307-310`) and runs 5-bit windowed BMI2+ADX Karatsuba Montgomery exponentiation.

Decided 2026-12-02 (maintainer, [kixel-ai/rind#1413#issuecomment-7354973938](https://github.com/kixel-ai/rind/pull/1413#issuecomment-7354973938)): ✅ run the OpenSSL AVX-IFMA capability A/B for RSA-2048 signing on both core types (rejected: keeping the recorded reason without A/B attribution).

- Using the same OpenSSL 3.5.9 build, key, and benchmark inputs on `desktop`'s reserved P-cores and E-cores, compare OpenSSL's native dispatch against `OPENSSL_ia32cap` with AVX-IFMA disabled, measuring both RSA-2048 PKCS#1 and PSS signing alongside rind as a reference.
- Verify which private-operation implementation OpenSSL actually selects in both configurations (and confirm the `OPENSSL_ia32cap` mask does not inadvertently disable unrelated features such as ADX, BMI2, or AVX2; if it does, report the comparison as mixed rather than attributing the full delta to IFMA).
- Record the capability masks, selected paths, and per-core-type timings in the PR / `benchmarks/gaps.toml`, and file a follow-up implementation issue only if AVX-IFMA cleanly accounts for a reproducible E-core win without regressing P-cores.

## Hosts

- linux - `desktop` is the Arrow Lake hybrid host

## Closes

- [#1470](https://github.com/kixel-ai/rind/issues/1470)
