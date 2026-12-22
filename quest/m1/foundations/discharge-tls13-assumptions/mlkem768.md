# [M] Discharge open assumptions on ML-KEM-768 theorems

## Goal

Every pinned theorem behind TLS 1.3 ML-KEM-768 rows in `benchmarks/verified.toml` (`mlkem768-keygen`, `mlkem768-encaps`, and `mlkem768-decaps` across `x86_64`, `aarch64`, `armv7`, and `portable`) leaves no open `VgKeyPairChecks`, `VgEncapsChecks`, `mid.mlkem.vg_encaps`, or `MlKemApi` carrier/statement assumption under `#2494`'s checker, without loosening the checker.

Non-goals: X-Wing rows (`xwing-*`), retiring `KemModel.lean` (tracked in [thin-rust-hand-models](/quest/m1/foundations/thin-rust-hand-models.md)), or proving `SampleNTT` terminates unconditionally on arbitrary hostile inputs (FIPS 203 rejection sampling is inherently probabilistic and already stated via the `Halts` / divergence split).

## Plan

Decided 2026-12-21 (maintainer, `/quest-import`, [kixel-ai/rind#2512](https://github.com/kixel-ai/rind/issues/2512)): ✅ focus on TLS 1.3 primitives first and keep `#2494`'s checker strict — compose closed theorems in Lean and reduce CPU-only checks to reviewed `ENVIRONMENT` checks (rejected: all `verified.toml` entries at once; loosening the Python checker).

- **Reduce `VgKeyPairChecks` and `VgEncapsChecks` to reviewed `ENVIRONMENT` checks / Lean proofs**:
  - `proofs/Rind/X86_64/MlKemApi.lean:155` (`VgKeyPairChecks`) and `proofs/Rind/X86_64/MlKemKem.lean:551` (`VgEncapsChecks`) only say a CPU check returns when `kU ps = 3#usize` (ML-KEM-768; ML-KEM-512 and ML-KEM-1024 are vacuously true inside the definitions).
  - On `aarch64`, compose `vgKeyPairChecks` and `vgEncapsChecks` from `proofs/Rind/Aarch64/XWingDispatch.lean:16,28` (where `vgEncapsChecks` takes `RunsSha3`, already `ENVIRONMENT` + entry checks) into closed ML-KEM-768 theorems.
  - On `x86_64`, `armv7`, and `portable`, unfold `mid.mlkem.vg_key_pair` / `mid.mlkem.vg_encaps` in Lean down to the reviewed `ENVIRONMENT` probes (`low.x86_64.mlkem768_vg.{KeyPair,Encaps}.check` on `x86_64`, already in `ENVIRONMENT`, and constant `ok none` on `armv7`/`portable`) so both predicates discharge outright in Lean.
- **Discharge the open `mid.mlkem.vg_encaps` and `MlKemApi` statement claims**:
  - Under `#2494`'s checker, `MlKemApi.encapsulation_key_new_fips` leaves `a claim about ...mid.mlkem.vg_encaps` open (from the `mid.mlkem.vg_encaps (base ps) = ok none → ...` premise inside its conjunction), and `MlKemApi.{generate,from_seed,new,decapsulate,encapsulation_key_new,encapsulate,message_encapsulate}_fips` leave `a claim about ...CoreConvertFromKeyFormatError.from and 19/20 more` open (from how `statementOf` walks `alg ps` / `params ps` inside the theorem statements' premises/carriers).
  - Inspect the exact `assumes` JSON produced by `#2494`'s `admin/kernel-replay.lean` for each ML-KEM-768 theorem and compose/restate closed ML-KEM-768 wrapper theorems in Lean (specializing `ps = .ML_KEM_768`, discharging `mid.mlkem.vg_encaps` against the CPU check, and avoiding reducible `alg ps` / `params ps` expansion inside implication premises) so Lean's kernel checks the exact same FIPS 203 functional + divergence contract with zero open assumptions.
- **Pin and verify**:
  - Pin the closed ML-KEM-768 theorems in `benchmarks/verified.toml` across `x86_64`, `aarch64`, `armv7`, and `portable`.
  - Replay on Linux (`admin/prove lean`), refresh `benchmarks/lean-proofs.json` and `docs/benchmarks.md`, confirm zero open assumptions on all `mlkem768-*` rows, and run `admin/test-lean-dependencies`, `admin/bench-report-test`, and `just ci`.

## Hosts

- linux - `admin/prove lean` runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Thin non-SIMD LLM-written Rust hand-models and fuzz remaining models against Rust](/quest/m1/foundations/thin-rust-hand-models.md) - retires `KemModel.lean` once `kixel-ai/aeneas#1` is pinned
- [Replace x86_64 and aarch64 parallel SHA-256, SHAKE256, and ML-KEM SIMD intrinsics with assembly](/quest/m1/foundations/simd-to-asm/parallel-hash-and-mlkem.md) - coordinates ML-KEM SIMD proof work
