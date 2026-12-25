# [XL] Every hand model of untranslated Rust is retired

## Goal

Aeneas translates the Rust that `proofs/` models by hand today, so each hand model, its quote check in `admin/prove`, and each hypothesis that stands in for Rust the translation leaves opaque is deleted, and the theorems are proven over the translation. A model whose limitation upstream has not lifted stays, listed in `proofs/README.md` with the issue that blocks it.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` hand-rolled axioms/models audit, superseding the 2026-12-06 `#1584` fn-pointer hold): ✅ pull high-level dispatch models (`*Dispatch.lean`, `DigestAlgorithm`, `Setup`/`Constructors` dispatch shims) and avoidable `Rind/Core.lean` stdlib models out of `m4` into `m1` ([enum-dispatch-retire-models](/quest/m1/foundations/enum-dispatch-retire-models.md), [trim-core-hand-models](/quest/m1/foundations/trim-core-hand-models.md)) so they are eliminated before release via `pub const` + `#[inline]` enum dispatch and internal Rust refactors instead of waiting on `AeneasVerif/aeneas#1500` and `#727` (rejected: keeping ~6,500 LOC of hand-rolled dispatch models in `m4` for manual sign-off).

This `m4` quest now tracks ONLY the upstream-Aeneas-blocked remnants that cannot be cleanly restructured in Rust:
- `ReuseCache` atomics & `UnsafeCell` (`proofs/Rind/ReuseCache/TypesExternal.lean`) and `Entry`'s thread-local `Cell` ([AeneasVerif/aeneas#1525](https://github.com/AeneasVerif/aeneas/issues/1525));
- Raw-pointer `zeroise` (`X86_64/FunsExternal.lean`, [AeneasVerif/aeneas#1428](https://github.com/AeneasVerif/aeneas/pull/1428)); Argon2's `Argon2Memory` is removed with Argon2id in [PR #2737](https://github.com/kixel-ai/rind/pull/2737);
- `Sealer`'s held `&'a Key` borrow across `&mut self` calls (`AeadDispatch.lean`'s `Sealer` slice, if Aeneas still cannot translate it);
- AArch64 ML-KEM's 4096-byte rejection-table literal (`Aarch64/MlKem/AssemblyExternal.lean`);
- Unavoidable `core`/`alloc` stdlib models retained in `proofs/Rind/Core.lean` after [trim-core-hand-models](/quest/m1/foundations/trim-core-hand-models.md).

The models, each quoting the Rust it models, which `admin/prove`'s `check_quote` calls check against the source, by the limitation that blocks them:

- Function pointers ([AeneasVerif/aeneas#1500](https://github.com/AeneasVerif/aeneas/issues/1500), open: "Function pointers are not supported yet"), the dispatch every API reaches its algorithms through:
  - `proofs/Rind/X86_64/Dispatch.lean`: `agreement::Algorithm`'s `generate` and `load` and `Keyed`'s `Ops` (`rind/src/high/agreement.rs:20`, `:253`), and `QuicDispatch.lean`: `quic::Algorithm`'s `new` and `Masker` (`rind/src/aead/quic.rs:17`, `:100`);
  - `Setup/FunsExternal.lean`, shared with aarch64, connects HPKE's boxed `PrivateOps` and `PublicOps` dispatch to `KemModel` and agreement's public-key and scalar callbacks to the translated curve operations (`rind/src/high/hpke.rs` and `rind/src/high/agreement.rs`);
  - `Constructors/FunsExternal.lean` dispatches HPKE generation, derivation, loading and parsing through each KEM’s `Ops` table on both targets.
  - `DigestDispatch.lean` and `DigestAlgorithm.lean`: `digest::Algorithm`'s `hash` and `start` (`rind/src/high/digest.rs:20`);
  - `HmacDispatch.lean`: `hmac::Algorithm`'s `key` and the key and tag `Ops` (`rind/src/high/hmac.rs:114`, `:430`);
  - `AeadDispatch.lean`: `aead::Algorithm`'s `expand` and `Expanded`'s `Ops` (`rind/src/aead.rs:62`, `:245`);
  - `RsaDispatch.lean`: `rsa::VerificationAlgorithm`'s `verify`, `SigningAlgorithm`'s code, `KeyPair`'s loaders and `sign`, and the PKCS#1 and PSS signing and verification statics for SHA-256, SHA-384 and SHA-512, plus the `verify::*_ANY_SALT` and `verify::legacy` statics (`rind/src/high/signature/rsa.rs:156`, `:226`, `:474`, `:534`, `:570`);
  - `RsaOaepApi.lean` models `OaepAlgorithm`'s `encrypt` and `decrypt` pointers and the four OAEP statics (`rind/src/high/oaep.rs:23`). `RsaOaepLoad.lean` models the loaders that bind a key to an algorithm.
  - `proofs/Rind/X86_64/EcdsaDispatch.lean`, which `admin/prove` also writes for aarch64 and armv7: `ecdsa::VerificationAlgorithm`'s `parse`, `SigningAlgorithm`'s code, the `mod sign` descriptors, and the ECDSA statics (`rind/src/high/signature/ecdsa.rs:301`, `:497`, `:733`).
  - `EcdsaPublicKey.lean` and `HpkeSetup.lean` project the curve identifiers and parsers from the ECDSA and agreement descriptors for `PublicKey::from_spki`.
  - `proofs/Rind/X86_64/AnyKey.lean` models the `rind::KeyPair::from_pkcs8` dispatcher (`rind/src/high/signature/any.rs`) and reuses `EcdsaDispatch.lean`'s `sign::*_ASN1` descriptors, which [parsers-and-entries](/quest/m2/tcb/panic-freedom/parsers-and-entries.md) adds (maintainer, 2026-12-13, [kixel-ai/rind#1851](https://github.com/kixel-ai/rind/pull/1851#issuecomment-7680121875)).
- Raw-pointer loads and stores: `proofs/Rind/X86_64/FunsExternal.lean` models the wipe `zeroise` (`rind/src/low/generic/zeroise.rs:10`), and `proofs/Rind/Argon2/FunsExternal.lean:279-327` models Argon2's raw-pointer memory (`Argon2Memory`). Aeneas's raw-pointer model is merged only into a side branch ([AeneasVerif/aeneas#1428](https://github.com/AeneasVerif/aeneas/pull/1428)).
- A borrow held across mutable calls: the `Sealer` section of `Rind/X86_64/AeadDispatch.lean` quotes incremental AES-GCM's `GcmSealer` and ChaCha20-Poly1305's `ChaCha20Poly1305Sealer` on both targets, each a key in a `ZeroableBorrow` beside the translated `State` of `rind/src/mid/{gcm_sealer,chacha20poly1305}.rs`, whose steps take the key by argument. See the [Aeneas failures](/UPSTREAM.md#aeneas-cannot-translate-several-kinds-of-rust).
- Atomics and interior mutability (no request for support found; [AeneasVerif/aeneas#1525](https://github.com/AeneasVerif/aeneas/issues/1525), open, reports `Cell::set` and `Atomic*::fetch_add` modelled as pure):
  - `proofs/Rind/ReuseCache/TypesExternal.lean` states a contract, no model, for the six `ReuseCache` methods over its `AtomicU32` and `UnsafeCell`, which `admin/loom` checks of the Rust;
  - the `Held` hypothesis (`P256Ecdsa.lean:1435`) and the `new_secret` half of each `Runs` hypothesis: the entry guard's thread-local `Cell` (`rind/src/low/entry.rs:8`).
- A literal too long for Lean to elaborate: `proofs/Rind/Aarch64/MlKem/AssemblyExternal.lean` quotes aarch64's rejection sampler wrapper (`rind/src/low/aarch64/mlkem.rs:32`), which passes the 4096-byte table; x86_64 translates its wrapper and leaves only the table opaque.
- Opaque by `admin/prove`'s choice, not a limitation: `proofs/Rind/X86_64/MlKem/AssemblyExternal.lean`'s `mlkem_keygen_interleaves` (`rind/src/low/mod.rs:413`), since the translation leaves `crate::low` opaque, and `proofs/Rind/X86_64/FunsExternal.lean`'s P-256 and P-384 `Curve::oid` (`rind/src/high/curve.rs`), which it takes from DER's own translation. P-521's signing theorem still takes `Drbg`. `Rind/X86_64/Rfc6979.lean` proves it for the translated `Rfc6979::new` and `RandomSource::fill`, including the deferred update on retry. Discharge that premise with `drbg_spec` over SHA-512, as `drbg_sha256` and `drbg_sha384` do for P-256 and P-384.
- Standard-library items Aeneas's library has no model of: the `core` and `alloc` items in `proofs/Rind/Core.lean`, modelled after the standard library. These retire as Aeneas's library gains each.

Not this quest's, and they stay or move elsewhere:

- `proofs/Rind/X86_64/Simd.lean`, `Argon2Simd.lean`, and the `low/{x86_64,aarch64}` SIMD-intrinsic kernel hand-models (`AesGcmModel.lean`): retired by moving those SIMD kernels to assembly in [simd-to-asm](/quest/m1/foundations/simd-to-asm/README.md) rather than waiting on Aeneas raw-pointer or `transmute` support (maintainer, 2026-12-18).
- Removable computing hand models retired by restructuring Rust or binding proven assembly rather than waiting on upstream Aeneas (maintainer, 2026-12-22, [PR #2527](https://github.com/kixel-ai/rind/pull/2527#issuecomment-7956171276)): `Aarch64/Aes/FunsExternal.lean`'s result-restating AES block/key-setup/inversion/CTR/CBC models (bound to proven assembly) in [PR #2580](https://github.com/kixel-ai/rind/pull/2580).
- `getrandom.Returns` (`Rind/Core.lean`), that the system source returns on the zeroed buffer of the requested length, and the dispatch half of `Runs`, `RunsSha512`, `RunsValeAesGcm`, `RunsHmac`, and `RunsDigest`, which CPU the code is on: facts about the machine, not Rust.
- `ShaBlocks`, retired by its own quest.

Route:

- For the rest, retire each model once Aeneas translates its Rust; rind asks Aeneas and Charon for no features it needs, as AGENTS.md says (maintainer, 2026-12-04, [#1516](https://github.com/kixel-ai/rind/pull/1516)). Decided 2026-12-03 (maintainer, `/quest-run`, [#1516](https://github.com/kixel-ai/rind/pull/1516)): ✅ the hand models are rind's fork, so rind is never blocked on upstream and this quest only tracks the Aeneas issues under Waiting to know when each model can retire (rejected: vendoring an Aeneas fork; exempting proof tools from AGENTS.md's fork rule).
- Where a model's limitation stays, report the options, such as restructuring rind's dispatch into something Aeneas translates without losing speed, and let the maintainer pick. The AES-NI key expansion and block cipher retired that way rather than waiting on Aeneas's raw-pointer model, which is merged only into a side branch ([AeneasVerif/aeneas#1428](https://github.com/AeneasVerif/aeneas/pull/1428)): they load through `u128::from_le_bytes` and fill a local array over indexed loops, and their key setup measured as fast as before.
- `asn1::Any`'s derived `PartialEq`, which compares the slices both sides borrow through a borrow of each, retired the same way ([#1584](https://github.com/kixel-ai/rind/pull/1584)): `pkcs8::Key::decode` and `spki::decode` compare a key's algorithm parameters through `asn1::same_any`, which takes both by value and hands the found one back, and `proofs/Rind/Der/Keys.lean` proves key loading over its translation.
- Decided 2026-12-06 (maintainer, `/quest-run`, [#1584](https://github.com/kixel-ai/rind/pull/1584#issuecomment-7467164924)): ✅ keep the dispatch hand models until [AeneasVerif/aeneas#1500](https://github.com/AeneasVerif/aeneas/issues/1500) lifts, keeping the binary-size property the function pointers exist for: `digest.rs` says they are the only paths to each algorithm's code, so a binary links only the algorithms it names (rejected: piloting a `match` dispatch on `digest`, which would reach every digest's code from each call).
- Retire each model as its limitation lifts: move the Aeneas pin, translate the Rust, re-prove the theorems over it, delete the model and its `check_quote`, `only_quoted`, and `HUMAN_REVIEWED_FOUNDATIONS` entries (under [signed foundations](/CONTRIBUTING.md#signed-foundations); note that computing/stateful hand models such as `Argon2Memory` and `LazyVgKey` hold their rows at `?` until retired or restructured, whereas minimal non-computing dispatch shims are hash-pinned while waiting on upstream Aeneas), and update `proofs/README.md`'s trust base and `benchmarks/verified.toml`'s entries. Moved from `m2/verified/` to `m4/` on 2026-12-22 so upstream Aeneas waits live in `m4` rather than stalling `m2/verified/` and `correctness-announcement.md` (which documents any remaining upstream-blocked `?` rows honestly).

## Waiting

- AeneasVerif/aeneas: function pointers translate. Check `gh issue view 1500 --repo AeneasVerif/aeneas`; open on 2026-11-09.
- AeneasVerif/aeneas: `Cell::set` and `Atomic*::fetch_add` through `&self` are modelled as effects, not pure. Check `gh issue view 1525 --repo AeneasVerif/aeneas`; open on 2026-12-06.
- AeneasVerif/aeneas: the raw-pointer heap model ([#1428](https://github.com/AeneasVerif/aeneas/pull/1428)) reaches Aeneas's main or a release. It is merged only into `cezar/std_reorg`, whose merge into main ([#1430](https://github.com/AeneasVerif/aeneas/pull/1430)) left it out. Check `gh api 'repos/AeneasVerif/aeneas/git/trees/main?recursive=1' --jq '.tree[].path' | grep Std/Heap`; on 2026-12-06 it printed nothing, main holding only the placeholder `Std/RawPtr.lean`.

## Related

- [Monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey](/quest/m4/api-cleanup/monomorphic-aead.md) - retires `AeadDispatch`'s fn-pointer dispatch and `QuicDispatch` directly instead of waiting on `aeneas#1500`
- [Monomorphic typed digest, HMAC, HKDF, and PBKDF2 APIs](/quest/m4/api-cleanup/monomorphic-digest-hmac-hkdf.md) - retires `DigestDispatch`, `DigestAlgorithm`, and `HmacDispatch` directly instead of waiting on `aeneas#1500`
