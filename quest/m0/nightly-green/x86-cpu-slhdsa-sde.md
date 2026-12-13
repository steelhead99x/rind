# [S] x86-cpu SLH-DSA SDE runs finish within BINARY_TIMEOUT

## Goal

`.github/workflows/x86-cpu.yml`'s SLH-DSA SDE runs on Cannon Lake, Ice Lake server, and Granite Rapids finish well within `admin/x86-cpu`'s `BINARY_TIMEOUT`, without dropping SLH-DSA ACVP test coverage.

Non-goals: dropping CPU models from `x86-cpu.yml` or weakening SLH-DSA ACVP vectors.

## Plan

- On the 0.5.1 release check (`run 47599339210`), `mid::slhdsa::tests::*` exceeded `BINARY_TIMEOUT` (2700 s) under SDE on `-cnl`, `-icx`, and `-gnr`, while `-dmr` finished in 42.8 s.
- Note that the issue's initial explanation (Diamond Rapids `sha512`/`avx10.2` dispatch) does not hold: `rind/src/low/x86_64/cpu.rs:707-731` checks neither feature, and `admin/x86-cpu:142-144` confirms `-gnr` and `-dmr` execute identical dispatch paths.
- First check the logged host CPUs for `-cnl`, `-icx`, `-gnr`, and `-dmr` in `run 47599339210` (GitHub mixes EPYC 7763 runners without native AVX-512 and newer EPYC runners with AVX-512), and bisect `mid::slhdsa::tests::acvp_key_gen` under `sde -cnl` on one pinned x86_64 host across [kixel-ai/rind#1523](https://github.com/kixel-ai/rind/pull/1523) and [kixel-ai/rind#1615](https://github.com/kixel-ai/rind/pull/1615) (`sha3_keccak8_f1600.rs` / `mid/slhdsa.rs`) to separate runner heterogeneity from any real AVX-512 codegen regression (such as ZMM spills or helper calls multiplying SDE emulation cost).
- Fix any confirmed codegen regression in `rind` (re-verifying Lean quotes/proofs if touched); if the slowdown is purely non-AVX-512 runner emulation of the AVX-512 SDE models, fix `x86-cpu.yml`/`admin/x86-cpu` scheduling or parallelism so every model in the matrix completes reliably inside `BINARY_TIMEOUT`.

## Hosts

- linux - `admin/x86-cpu` and Intel SDE require x86_64 Linux

## Closes

- [#1607](https://github.com/kixel-ai/rind/issues/1607)
