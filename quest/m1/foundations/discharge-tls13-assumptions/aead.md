# [M] Discharge open assumptions on AES-GCM and ChaCha20-Poly1305 theorems

## Goal

Every pinned theorem behind TLS 1.3 AES-GCM and ChaCha20-Poly1305 rows in `benchmarks/verified.toml` (`aes128-gcm/*`, `aes128-gcm-open/*`, `aes256-gcm/*`, `aes256-gcm-open/*`, `aes128-gcm-sealer/*`, `aes256-gcm-sealer/*` on `x86_64`; `chacha20poly1305/*` and `chacha20poly1305-sealer/*` on `x86_64`, `aarch64`, and `armv7`) leaves no open assumption under `#2494`'s checker, without loosening the checker.

Non-goals: retiring `ChaChaSealerModel` or SIMD hand-models (tracked in [thin-rust-hand-models](/quest/m1/foundations/thin-rust-hand-models.md) and [simd-to-asm](/quest/m1/foundations/simd-to-asm/README.md)), or proving Apple's x86_64 SSSE3 ChaCha20 copy (`os = "macos"`, `cpu = ["!sse4.1", "ssse3"]` remains `partial`).

## Plan

Decided 2026-12-21 (maintainer, `/quest-import`, [kixel-ai/rind#2512](https://github.com/kixel-ai/rind/issues/2512)): ✅ focus on TLS 1.3 primitives first and keep `#2494`'s checker strict — compose closed theorems in Lean, pin constructor theorems, reduce CPU checks to reviewed `ENVIRONMENT` checks, and reserve `INPUT_PRECONDITIONS` for documented caller limits such as armv7's `JointInputs` (rejected: all `verified.toml` entries at once; loosening the Python checker).

- **x86_64 AES-GCM (`RunsVaesAesGcm`)**:
  - `proofs/Rind/X86_64/AesGcmVaes.lean:27` (`RunsVaesAesGcm`) is currently open on `aes_gcm_new` (`proofs/Rind/X86_64/AesGcmApi.lean:22`, establishing `KeyReady`) and `aes_gcm_sealer`.
  - Most of `RunsVaesAesGcm` is pure CPU-feature probing: add the missing pure CPU token check `low.x86_64.cpu.HaveVaesAvx2ForAesGcm.avx_movbe` to `ENVIRONMENT` in `admin/lean_foundations.py` after reviewing its definition.
  - Because `low.x86_64.aes_gcm_vg.LazyVgKey.with` is currently `opaque` (`proofs/Rind/X86_64/Aes/FunsExternal.lean:39`), replace it with a quote-checked `def` (following `low.aarch64.aes_gcm_vg.LazyVgKey.new` in `proofs/Rind/Aarch64/Aes/FunsExternal.lean:742`, with its `admin/prove` quote check) so Lean can prove and compose the `LazyVgKey.with` / `VgCellEmpty` constructor theorem (and compose narrower non-VAES tier theorems on `!vaes` rows that do not need `RunsVaesAesGcm`), leaving `aes_gcm_new` and `aes_gcm_sealer` with no open assumption.
- **x86_64 & aarch64 ChaCha20-Poly1305 (`PolyChecks`, `RunsCipher`, `RunsSeparateSeal`, `RunsSeparateOpen`)**:
  - `PolyChecks` (`proofs/Rind/X86_64/Poly1305Unbounded.lean:35`) checks only `HaveIfmaForVgPoly1305.check` and `HaveAvx2.check`; add `low.x86_64.cpu.HaveIfmaForVgPoly1305.check` to reviewed `ENVIRONMENT` in `admin/lean_foundations.py` (`HaveAvx2.check` and `HaveSve2.check` are already in `ENVIRONMENT`).
  - `RunsCipher` (`proofs/Rind/Aarch64/VgChaCha20.lean:323`, `proofs/Rind/X86_64/ChaCha20Cipher.lean:167`), `RunsSeparateSeal`, and `RunsSeparateOpen` (`proofs/Rind/X86_64/ChaCha20Poly1305Separate.lean:427,442`) remain open because `VgState.uninit` is declared `opaque` (`proofs/Rind/X86_64/ChaCha20/FunsExternal.lean:46`, `proofs/Rind/Aarch64/ChaCha20/FunsExternal.lean:44`) and, on x86_64, because of the conditional `¬(a.isSome ∨ b.isSome) → s.isSome → LinuxBuild` clause (where `LinuxBuild` is `build.isLinuxGnu = ok true`, `proofs/Rind/X86_64/LinuxBuild.lean:21`, and `build.isLinuxGnu` is already in `ENVIRONMENT`).
  - Replace `VgState.uninit` on `x86_64` and `aarch64` with a quote-checked `def` (returning `ok` of an uninitialized `VgState`, checked by `admin/prove` just like `LazyVgKey.new`), then discharge `∃ s, VgState.uninit = ok s` in Lean via closed wrappers in the audit modules (`ChaCha20Audit.lean` on x86_64, matching `admin/prove:5622`, and aarch64's audit module) without adding any axiom or listing code in `ENVIRONMENT`.
  - On x86_64 tiers that never execute the Linux-only SSSE3 routine (`!ssse3` one-shot/sealer and `avx2` sealer), compose specialized tier theorems where the `LinuxBuild` implication is vacuously discharged; on `os = "linux"` rows, supply `LinuxBuild` directly (avoiding the conditional `isSome` wrapper that prevents `environmental()` from recognizing it) without relaxing macOS rows.
- **armv7 ChaCha20-Poly1305 (`JointInputs`, `disjoint`)**:
  - `proofs/Rind/Armv7/ChaCha20Poly1305Api.lean:20` (`JointInputs`) documents a genuine 32-bit address-space caller limit (AAD, in-place message, and HACL*'s 200-byte block state occupy disjoint live ranges within `2^32`, ensuring `MacFits`).
  - Inline `disjoint` into `JointInputs` (or keep `disjoint` private/unexposed) and register `chacha20poly1305.JointInputs` in `admin/lean_foundations.py`'s `INPUT_PRECONDITIONS` with its exact caller-limit rationale, verifying `admin/test-lean-dependencies` still refuses code claims in `INPUT_PRECONDITIONS`.
- **Verify**:
  - Replay on Linux (`admin/prove lean`), refresh `benchmarks/lean-proofs.json` and `docs/benchmarks.md`, confirm zero open assumptions on all TLS 1.3 AES-GCM and ChaCha20-Poly1305 rows, and run `admin/test-lean-dependencies`, `admin/bench-report-test`, and `just ci`.

## Hosts

- linux - `admin/prove lean` runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Replace x86_64 Rust AES, CBC, CTR, AES-GCM, and GHASH intrinsics with assembly](/quest/m1/foundations/simd-to-asm/x86-aes-gcm.md) - touches x86_64 AES-GCM proofs
- [Thin non-SIMD LLM-written Rust hand-models and fuzz remaining models against Rust](/quest/m1/foundations/thin-rust-hand-models.md) - tracks `ChaChaSealerModel` retirement
- [Share closed ABI axioms by calling convention and assembly family](/quest/m1/foundations/unify-ffi-axioms.md) - owns `ChaCha20Audit` ABI wiring
