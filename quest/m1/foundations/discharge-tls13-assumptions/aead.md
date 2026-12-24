# [S] Discharge open assumptions on x86_64 AES-GCM theorems

## Goal

Every pinned theorem behind x86_64's TLS 1.3 AES-GCM rows in `benchmarks/verified.toml` (`aes128-gcm/*`, `aes128-gcm-open/*`, `aes256-gcm/*`, `aes256-gcm-open/*`, `aes128-gcm-sealer/*`, `aes256-gcm-sealer/*`) leaves no open assumption, without loosening the checker.

Non-goals: retiring hand models (tracked in [thin-rust-hand-models](/quest/m1/foundations/thin-rust-hand-models.md) and [simd-to-asm](/quest/m1/foundations/simd-to-asm/README.md)).

## Plan

Decided 2026-12-21 (maintainer, `/quest-import`, [kixel-ai/rind#2512](https://github.com/kixel-ai/rind/issues/2512)): ✅ keep [#2494](https://github.com/kixel-ai/rind/pull/2494)'s checker strict: compose closed theorems in Lean, pin constructor theorems, and reduce CPU checks to reviewed `ENVIRONMENT` checks (rejected: loosening the Python checker).

One assumption is left, `RunsVaesAesGcm` (`proofs/Rind/X86_64/AesGcmVaes.lean`), on `aes_gcm_new` and `aes_gcm_sealer`. The seals and opens list `KeyReady` only because `aes_gcm_new`, which establishes it, is open. Two parts of `RunsVaesAesGcm` are more than CPU checks:

- **`LazyVgKey.with`** is `opaque` (`proofs/Rind/X86_64/Aes/FunsExternal.lean`), so nothing proves the cell it makes is `VgCellEmpty`. A `def` of it alone proves nothing, since the `LazyVgKey` type and its `cached` are `opaque` too: model the type as what `cached` reads, an `Option` of a `VgKey`, and `with` as the empty one, both quote-checked in `admin/check-hand-model-quotes`. Then drop the clause from `RunsVaesAesGcm` and prove it.
- **`HaveVaesAvx2ForAesGcm.avx_movbe`** returns a token and reads nothing: a quote-checked `def`, or an `ENVIRONMENT` entry the maintainer approves.

If a disjunction over tiers still leaves `RunsAesGcm` open, pin a theorem per tier that proves it, as `RunsCipher.linux`, `.avx2` and `.no_ssse3` (`proofs/Rind/X86_64/ChaCha20Cipher.lean`) do for ChaCha20's entries.

Verify with `admin/prove lean --changed`, refresh `benchmarks/lean-proofs.json` [as its rules say](/CONTRIBUTING.md#benchmark-proof-marks) and `docs/benchmarks.md`, and run `admin/test-lean-dependencies`, `admin/bench-report-test` and `just ci`.

## Hosts

- linux - `admin/prove lean` runs on Linux (`azure-x64` or `azure-arm`)

## Waiting

- rind: https://github.com/kixel-ai/rind/pull/2620 lands. It rewrites the GHASH under these theorems.

## Related

- [Replace x86_64 Rust AES, CBC, CTR, AES-GCM, and GHASH intrinsics with assembly](/quest/m1/foundations/simd-to-asm/x86-aes-gcm.md) - owns these proofs' code and also isolates `LazyVgKey`
- [Thin non-SIMD LLM-written Rust hand-models and fuzz remaining models against Rust](/quest/m1/foundations/thin-rust-hand-models.md) - retires the non-SIMD hand models these theorems reach
