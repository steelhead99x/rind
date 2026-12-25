# [L] Replace high-level fn-pointer dispatch and internal &dyn shims so Aeneas translates them

## Goal

Retire Rind's ~6,500 LOC of hand-rolled Rust dispatch and wrapper models (`Dispatch`, `DigestDispatch`, `DigestAlgorithm`, `HmacDispatch`, `AeadDispatch`, `QuicDispatch`, `AesQuicDispatch`, `EcdsaDispatch`, `RsaDispatch`, `RsaOaepApi`, `RsaOaepLoad`, `AnyKey`, and HPKE's `Setup`/`Constructors` dispatch shims) by restructuring the Rust so Aeneas translates the high-level API directly: replace function-pointer dispatch in `high/` (`digest`, `hmac`, `aead`, `aead/quic`, `agreement`, `signature/{ecdsa,rsa,any}`, `oaep`, `hpke`) with `pub const` algorithm descriptors + `#[inline]` `AlgorithmId` `match` (keeping `&SHA256`, `&AES_128_GCM`, `&X25519` call-site syntax; 0.7 semver break for `static` → `const`).

Delete every retired hand-model file, its quote check in `admin/check-hand-model-quotes`, and its entries in `admin/foundation-sources.toml`, `proofs/docs/hand-models.md`, and `HUMAN_REVIEWED_FOUNDATIONS`.

Non-goals: waiting on upstream `AeneasVerif/aeneas#1500`, changing callers' `&ALGORITHM` syntax to generic type parameters, or retiring truly upstream-blocked models (`ReuseCache` atomics, `Entry` `Cell`, raw-pointer `zeroise`, remaining `Core.lean` items — tracked in [aeneas-fn-pointers](/quest/m4/aeneas-fn-pointers.md)).

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` hand-rolled axioms/models audit, superseding the 2026-12-06 `#1584` decision to hold dispatch models in `m4`):
- ✅ Adopt `pub const` + `#[inline]` `AlgorithmId` `match` across `high/` in `m1` to delete ~5,562 LOC of `*Dispatch.lean` hand-models and hundreds of manual `@kixelated` foundation signatures (rejected: keeping fn-pointer dispatch in `m4`; partial enum dispatch on `digest`/`quic`/`hmac`/`aead` only; breaking public API to generic trait dispatch).

**Empirical binary-size spike (`admin/build-cost-fixtures/rind`, default `cargo build --release`, no LTO, 2026-12-24):**
- Baseline (fn pointers + `Ops<C>`): `1,160,504` B stripped (`text = 1,141,750`).
- `pub static` + `#[inline]` enum `match`: `2,153,048` B (+992 KB / +85.5%; `pub static` is opaque across crates without LTO).
- `pub const` + `#[inline]` enum `match`: `1,543,176` B (+382 KB / +32.9%; **100% dead-strips MD5, SHA-1, SHA-3, SHA-512, P-384/P-521 keygen, and ChaCha20 key setup**; remaining +382 KB is `p384`/`p521` `diffie_hellman` + `chacha20` `seal`/`open` because multi-KB `Drop` enums lose their tag across `sret`; real `rind-rustls` / MoQ binaries link all TLS algorithms anyway so delta there is ~0 KB).

**Execution slices (parallelizable by module family; each lands as its own PR; slice 1, the internal refactors, landed in [PR #2838](https://github.com/kixel-ai/rind/pull/2838)):**
2. **Symmetric & hash dispatch (`digest`, `hmac`, `aead`, `aead/quic`)**:
   - Switch public `Algorithm` descriptors to `pub const` and replace `Algorithm` / `Hashing` / `Expanded` / `Masker` function pointers with `#[inline]` `match` on `AlgorithmId`.
   - Keep `Sealer` (`GcmSealer` / `ChaCha20Poly1305Sealer`) translated via `State` as today; delete `DigestDispatch.lean`, `DigestAlgorithm.lean`, `HmacDispatch.lean`, `QuicDispatch.lean`, `AesQuicDispatch.lean`, and `AeadDispatch.lean` (or shrink `AeadDispatch.lean` to only `Sealer` if Aeneas still rejects held `&'a Key` borrows across `&mut self`).
   - Confirm `aead` / `quic` Aeneas translations do not cross-taint ChaCha20-Poly1305 with AES-GCM models (coordinating with [decouple-clean-theorems](/quest/m1/foundations/decouple-clean-theorems.md)).
3. **Key agreement & HPKE dispatch (`agreement`, `hpke`)**:
   - Switch `agreement::{X25519, ECDH_P256, ECDH_P384, ECDH_P521}` to `pub const` and replace `Algorithm` / `Keyed::Ops` function pointers with `#[inline]` `match`; delete `Dispatch.lean`.
   - Replace HPKE's boxed `PrivateOps` / `PublicOps` and KEM `Ops` function-pointer tables with enum dispatch; delete `Setup/FunsExternal.lean` and `Constructors/FunsExternal.lean` dispatch shims.
4. **Signature & OAEP dispatch (`ecdsa`, `rsa`, `oaep`, `any`)**:
   - Switch ECDSA, RSA, and OAEP `VerificationAlgorithm` / `SigningAlgorithm` / `OaepAlgorithm` descriptors to `pub const` and replace `VerifyOps` / `EcdsaOps` / `Rsa` / `Oaep` / `AnyKey` function pointers with `#[inline]` `match`; delete `EcdsaDispatch.lean`, `RsaDispatch.lean`, `RsaOaepApi.lean`, `RsaOaepLoad.lean`, and `AnyKey.lean`.
5. **Validation per slice**:
   - Mark the first `static` → `const` PR with `!` (breaking semver for 0.7; verify all workspace adapters compile cleanly with `&ALGORITHM` syntax unchanged, updating any `std::ptr::eq` or `static` signature checks if present).
   - Run `just prove lean --changed`, `admin/ledger check`, `admin/check-hand-model-quotes`, and `just ci`; verify no published benchmark row regresses beyond `AGENTS.md`'s budget.

## Hosts

- linux - Aeneas extraction and Lean proof checking run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Every hand model of untranslated Rust is retired](/quest/m4/aeneas-fn-pointers.md) - retains only upstream-blocked remnants (`ReuseCache`, `Cell`, raw pointers, `Sealer` borrows, remaining `Core.lean`)
- [Decouple cross-tier and cross-algorithm theorem tainting](/quest/m1/foundations/decouple-clean-theorems.md) - ensures translated dispatch units do not pull unrelated unaudited models into clean rows
- [Trim unused and avoidable stdlib hand-models from Rind/Core.lean](/quest/m1/foundations/trim-core-hand-models.md) - shrinks the remaining `core-or-shim` signing surface
- [Maintainer reviews and hash-pins the remaining foundations wave](/quest/m1/foundations/maintainer-review-tiny-foundations.md) - avoids signing thousands of lines of `*Dispatch.lean` hand-models
