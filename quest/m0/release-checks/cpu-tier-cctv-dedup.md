# [S] Run million-case ML-KEM CCTV once per distinct CPU tier

## Goal

Release and build CPU-tier loops run the million-case `cctv_accumulated` ML-KEM-768 test and adapter suites only on `RIND_CPU_DISABLE_*` masks that actually select a distinct implementation, keeping the short 10,000-case vector and CPU-dispatch assertion on every tier.

## Plan

- `.github/workflows/build.yml:108` currently runs `SLOW_TESTS=1 ... sh/cpu-tiers.sh cargo nextest run --release -p rind --lib cctv_accumulated detects_the_expected_cpu` on every mask (8 x86_64 masks + undenied, 2 aarch64 masks + undenied).
- Map each CPU mask to the actual ML-KEM arithmetic, sampling, and SHAKE implementation selected:
  - On x86_64 (`mlkem768_vg.rs`, `mlkem.rs`, `sha3_keccak4_f1600_shim.rs`), only four combinations exist (`AVX-512`, `AVX2`, `AVX`, `Base`); 4 of the 8 masks (`sha+intel`, `avxifma`, `adx`, `aes+pclmulqdq+avx+sse41`) are redundant for ML-KEM-768, and on an AVX-512 host `ssse3`-denied keeps VG AVX-512 ML-KEM while switching key wipe to SSE2 (compare dispatch on each host and verify whether the short 10,000-case test gives sufficient coverage when only the wipe implementation changes).
  - On aarch64 (`mlkem768_vg.rs`, `sha3_keccak_f1600_mux.rs`), only `HaveSha3` changes ML-KEM-768; `aes+pmull+sha2` is redundant.
- Similarly, audit `build.yml:107`'s workspace adapter runs across CPU masks so adapters whose behavior does not depend on a mask are not repeated unnecessarily, while preserving `rind-rustls`, `rind-dimpl`, and `rind-str0m` DTLS coverage where `no-aes` changes cipher suite preference.
- Measure before and after wall time on the Linux and Windows CPU-tier legs.

## Related

- [speed](/quest/m0/release-checks/speed.md) - release-check 20-minute aim, where Windows/Linux tier loops are long poles
- [Scope x86 coverage reruns to the code each CPU mask exercises](/quest/m0/nightly-green/x86-coverage-scope.md) - shares the same CPU-mask-to-implementation map

## Closes

- [#1342](https://github.com/kixel-ai/rind/issues/1342)
